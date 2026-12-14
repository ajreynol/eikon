//! Port of src/parser/sym_manager.{h,cpp}.
//!
//! The symbol manager.
//!
//! eikon: its methods take `&self`, with its flags in cells; `getLogic` and
//! `getLastSynthName` return the string, which cvc5 lends. Its `Trace`
//! statements are not ported (docs/porting.md, "Not built"). The members
//! are dropped in Rust's order, which the parser has not yet been audited
//! for (docs/porting.md, "Order of destruction").

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::Rc;

use eikon::context::cdhashmap::CDHashMap;
use eikon::context::cdhashset::CDHashSet;
use eikon::context::cdlist::CDList;
use eikon::context::cdo::CDO;
use eikon::context::context::Context;
use eikon::include::cvc5::cvc5::{Sort, Term, TermManager};
use eikon::include::cvc5::cvc5_kind::Kind;
use eikon::{Assert, throw};

use crate::symbol_table::{ScopeException, SymbolTable};

/// Represents the result of a call to `setExpressionName()`.
#[allow(non_camel_case_types)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NamingResult {
    /// The expression name was set successfully.
    SUCCESS,
    /// The expression already has a name.
    ERROR_ALREADY_NAMED,
    /// The expression is in a binder.
    ERROR_IN_BINDER,
}

/// Symbol manager, which manages:
/// (1) The symbol table used by the parser,
/// (2) Information related to the (! ... :named s) feature in SMT-LIB version 2.
pub struct SymManager {
    /// The API Solver object.
    d_tm: TermManager,
    /// The implementation of the symbol manager
    d_implementation: Box<Implementation>,
    /// Whether the global declarations option is enabled. This corresponds to the
    /// SMT-LIB option :global-declarations. By default, its value is false.
    d_globalDeclarations: Cell<bool>,
    /// Whether the fresh declarations option is enabled. By default, its value is
    /// true.
    d_freshDeclarations: Cell<bool>,
    /// Whether --term-sort-overload is enabled
    d_termSortOverload: Cell<bool>,
    /// Whether the logic has been forced with --force-logic.
    d_logicIsForced: Cell<bool>,
    /// Whether the logic has been set
    d_logicIsSet: Cell<bool>,
    /// The logic.
    d_logic: RefCell<String>,
    /// Whether we have pushed the outermost scope, see pushOutermostScope.
    d_outermostScopePushed: Cell<bool>,
}

// ---------------------------------------------- SymManager::Implementation

struct Implementation {
    /// The declaration scope that is "owned" by this symbol manager.
    d_symtabAllocated: SymbolTable,
    /// The context manager for the scope maps.
    d_context: Rc<Context>,
    /// Map terms to names
    d_names: CDHashMap<Term, String>,
    /// The set of terms with assertion names
    d_namedAsserts: CDHashSet<Term>,
    /// Declared sorts (for model printing)
    d_declareSorts: CDList<Sort>,
    /// Declared terms (for model printing)
    d_declareTerms: CDList<Term>,
    /// Functions to synthesize (for response to check-synth)
    d_funToSynth: CDList<Term>,
    /// Have we pushed a scope (e.g. a let or quantifier) in the current context?
    d_hasPushedScope: CDO<bool>,
    /// The last abduct or interpolant to synthesize name
    d_lastSynthName: CDO<String>,
}

impl Implementation {
    fn new() -> Implementation {
        let d_context = Context::new();
        let this = Implementation {
            d_symtabAllocated: SymbolTable::new(),
            d_names: CDHashMap::new(&d_context),
            d_namedAsserts: CDHashSet::new(&d_context),
            d_declareSorts: CDList::new(&d_context, None, None),
            d_declareTerms: CDList::new(&d_context, None, None),
            d_funToSynth: CDList::new(&d_context, None, None),
            d_hasPushedScope: CDO::new(&d_context, Some(&false)),
            d_lastSynthName: CDO::new(&d_context, None),
            d_context,
        };
        // use an outermost push, to be able to clear all definitions
        this.d_context.push();
        this
    }

    fn getSymbolTable(&self) -> &SymbolTable {
        &self.d_symtabAllocated
    }

    /// set expression name
    fn setExpressionName(&self, t: &Term, name: &str, isAssertion: bool) -> NamingResult {
        if *self.d_hasPushedScope.get() {
            // cannot name subexpressions under binders
            return NamingResult::ERROR_IN_BINDER;
        }
        if isAssertion {
            self.d_namedAsserts.insert(t);
        }
        if self.d_names.find(t).is_some() {
            // already named assertion
            return NamingResult::ERROR_ALREADY_NAMED;
        }
        self.d_names.insert(t, &name.to_string());
        NamingResult::SUCCESS
    }

    /// get expression name
    fn getExpressionName(&self, t: &Term, name: &mut String, isAssertion: bool) -> bool {
        let Some(it) = self.d_names.find(t) else {
            return false;
        };
        if isAssertion {
            // must be an assertion name
            if !self.d_namedAsserts.contains(t) {
                return false;
            }
        }
        *name = it.get().clone();
        true
    }

    /// get expression names
    fn getExpressionNames(&self, ts: &[Term], names: &mut Vec<String>, areAssertions: bool) {
        for t in ts {
            let mut name = String::new();
            if self.getExpressionName(t, &mut name, areAssertions) {
                names.push(name);
            }
        }
    }

    /// get expression names
    fn getExpressionNames_map(&self, areAssertions: bool) -> BTreeMap<Term, String> {
        let mut emap = BTreeMap::new();
        for it in self.d_names.begin() {
            let t = it.getKey().clone();
            if areAssertions && !self.d_namedAsserts.contains(&t) {
                continue;
            }
            emap.insert(t, it.get().clone());
        }
        emap
    }

    /// get model declare sorts
    fn getDeclaredSorts(&self) -> Vec<Sort> {
        self.d_declareSorts.begin().map(|s| s.clone()).collect()
    }

    /// get model declare terms
    fn getDeclaredTerms(&self) -> Vec<Term> {
        self.d_declareTerms.begin().map(|t| t.clone()).collect()
    }

    /// get functions to synthesize
    fn getFunctionsToSynthesize(&self) -> Vec<Term> {
        self.d_funToSynth.begin().map(|t| t.clone()).collect()
    }

    /// Add declared sort to the list of model declarations.
    fn addModelDeclarationSort(&self, s: &Sort) {
        self.d_declareSorts.push_back(s);
    }

    /// Add declared term to the list of model declarations.
    fn addModelDeclarationTerm(&self, t: &Term) {
        self.d_declareTerms.push_back(t);
    }

    /// Add function to the list of functions to synthesize.
    fn addFunctionToSynthesize(&self, f: &Term) {
        self.d_funToSynth.push_back(f);
    }

    /// reset
    fn reset(&self) {
        // clear all names
        self.resetAssertions(true);
        // reset resets the symbol table even when global declarations are true
        self.d_symtabAllocated.reset();
    }

    /// Reset assertions. If clearAll is true, this clears all names and resets
    /// the assertions of the symbol table, otherwise it only clears the names
    /// that were added in user or scope contexts.
    fn resetAssertions(&self, clearAll: bool) {
        // clear names by popping to context level 0 or 1. Note that we cannot
        // assume that the names to clear are above context level 1, since the
        // outermost scope is not pushed again after the first reset-assertions.
        let level = if clearAll { 0 } else { 1 };
        while self.d_context.getLevel() > level {
            self.d_context.pop();
        }
        if clearAll {
            // push the outermost context
            self.d_context.push();
            self.d_symtabAllocated.resetAssertions();
        }
    }

    /// Push a scope in the expression names.
    fn pushScope(&self, isUserContext: bool) {
        Assert!(
            !*self.d_hasPushedScope.get() || !isUserContext,
            "cannot push a user context within a scope context"
        );
        self.d_context.push();
        if !isUserContext {
            self.d_hasPushedScope.set(&true);
        }
        self.d_symtabAllocated.pushScope();
    }

    /// Pop a scope in the expression names.
    fn popScope(&self) {
        self.d_symtabAllocated.popScope();
        if self.d_context.getLevel() == 0 {
            throw!(ScopeException::default());
        }
        self.d_context.pop();
    }

    /// Have we pushed a scope (e.g. let or quantifier) in the current context?
    fn hasPushedScope(&self) -> bool {
        *self.d_hasPushedScope.get()
    }

    /// Set the last abduct-to-synthesize had the given name.
    fn setLastSynthName(&self, name: &str) {
        self.d_lastSynthName.set(&name.to_string());
    }

    /// Get the name of the last abduct-to-synthesize
    fn getLastSynthName(&self) -> String {
        self.d_lastSynthName.get().clone()
    }
}

impl Drop for Implementation {
    fn drop(&mut self) {
        self.d_context.pop();
    }
}

// ---------------------------------------------- SymManager

impl SymManager {
    pub fn new(tm: &TermManager) -> SymManager {
        SymManager {
            d_tm: tm.clone(),
            d_implementation: Box::new(Implementation::new()),
            d_globalDeclarations: Cell::new(false),
            d_freshDeclarations: Cell::new(true),
            d_termSortOverload: Cell::new(true),
            d_logicIsForced: Cell::new(false),
            d_logicIsSet: Cell::new(false),
            d_logic: RefCell::new(String::new()),
            d_outermostScopePushed: Cell::new(false),
        }
    }

    /// Get the underlying symbol table
    pub fn getSymbolTable(&self) -> &SymbolTable {
        self.d_implementation.getSymbolTable()
    }

    /// Bind an expression to a name in the current scope level in the underlying
    /// symbol table.
    ///
    /// When doOverload is false:
    /// if <code>name</code> is already bound to an expression in the current
    /// level, then the binding is replaced. If <code>name</code> is bound
    /// in a previous level, then the binding is "covered" by this one
    /// until the current scope is popped.
    /// If levelZero is true the name shouldn't be already bound.
    ///
    /// When doOverload is true:
    /// if <code>name</code> is already bound to an expression in the current
    /// level, then we mark the previous bound expression and obj as overloaded
    /// functions.
    ///
    /// @param name an identifier
    /// @param obj the expression to bind to <code>name</code>
    /// @param doOverload set if the binding can overload the function name.
    /// @return false if the binding was invalid.
    pub fn bind(&self, name: &str, obj: &Term, doOverload: Option<bool>) -> bool {
        self.d_implementation
            .getSymbolTable()
            .bind(name, obj, doOverload)
    }

    /// Bind a type to a name in the current scope.  If <code>name</code>
    /// is already bound to a type in the current level, then the binding
    /// is replaced. If <code>name</code> is bound in a previous level,
    /// then the binding is "covered" by this one until the current scope
    /// is popped.
    ///
    /// @param name an identifier
    /// @param t the type to bind to <code>name</code>
    /// @param isUser does this correspond to a user sort?
    /// @return false if the binding was invalid.
    pub fn bindType(&self, name: &str, t: &Sort, isUser: bool) -> bool {
        if isUser && !self.d_termSortOverload.get() {
            // if a user sort and d_termSortOverload is false, we bind a dummy constant
            // to the term symbol table.
            let dummyType = self.d_tm.mkUninterpretedSort(Some("Type"));
            let ts = self.d_tm.mkConst(&dummyType, Some(name));
            if !self
                .d_implementation
                .getSymbolTable()
                .bindDummySortTerm(name, &ts)
            {
                return false;
            }
        }
        self.d_implementation.getSymbolTable().bindType(name, t);
        true
    }

    /// Binds the sorts, constructors, and selectors of a list of
    /// mutually-recursive datatype declarations. Testers are accessed via indexed
    /// symbols (_ is C).
    ///
    /// If bindTesters is true, we additionally bind the testers of this datatype
    /// to the (legacy) names `is-C` where `C` is the name of the constructor for
    /// that tester.
    pub fn bindMutualDatatypeTypes(&self, datatypes: &[Sort], bindTesters: Option<bool>) -> bool {
        let bindTesters = bindTesters.unwrap_or(true);
        for t in datatypes {
            let dt = t.getDatatype();
            let name = dt.getName();
            if dt.isParametric() {
                let paramTypes = dt.getParameters();
                if !self.bindType_params(&name, &paramTypes, t, true) {
                    return false;
                }
            } else if !self.bindType(&name, t, true) {
                return false;
            }
            for j in 0..dt.getNumConstructors() {
                let ctor = dt.index(j);
                let mut constructor = ctor.getTerm();
                let constructorName = ctor.getName();
                // A zero argument constructor is actually APPLY_CONSTRUCTOR for the
                // constructor.
                if ctor.getNumSelectors() == 0 {
                    constructor = self.d_tm.mkTerm(Kind::APPLY_CONSTRUCTOR, &[constructor]);
                }
                // always do overloading
                if !self.bind(&constructorName, &constructor, Some(true)) {
                    return false;
                }
                if bindTesters {
                    let testerName = format!("is-{constructorName}");
                    let tester = ctor.getTesterTerm();
                    // always do overloading
                    if !self.bind(&testerName, &tester, Some(true)) {
                        return false;
                    }
                }
                for k in 0..ctor.getNumSelectors() {
                    let sel = ctor.index(k);
                    let selector = sel.getTerm();
                    let selectorName = sel.getName();
                    // always do overloading
                    if !self.bind(&selectorName, &selector, Some(true)) {
                        return false;
                    }
                }
            }
        }
        true
    }

    /// Bind a type to a name in the current scope.  If <code>name</code>
    /// is already bound to a type or type constructor in the current
    /// level, then the binding is replaced. If <code>name</code> is
    /// bound in a previous level, then the binding is "covered" by this
    /// one until the current scope is popped.
    ///
    /// @param name an identifier
    /// @param params the parameters to the type
    /// @param t the type to bind to <code>name</code>
    /// @param isUser does this correspond to a user sort?
    /// @return false if the binding was invalid.
    pub fn bindType_params(&self, name: &str, params: &[Sort], t: &Sort, isUser: bool) -> bool {
        if isUser && !self.d_termSortOverload.get() {
            // if a user sort and d_termSortOverload is false, we bind a dummy symbol
            // to the term symbol table.
            let dummyType = self.d_tm.mkUninterpretedSort(Some("Type"));
            let ts = self.d_tm.mkConst(&dummyType, Some(name));
            if !self
                .d_implementation
                .getSymbolTable()
                .bindDummySortTerm(name, &ts)
            {
                return false;
            }
        }
        self.d_implementation
            .getSymbolTable()
            .bindType_params(name, params, t);
        true
    }

    //---------------------------- named expressions
    /// Set name of term t to name
    ///
    /// @param t The term to name
    /// @param name The given name
    /// @param isAssertion Whether t is being given a name in an assertion
    /// context. In particular, this is true if and only if there was an assertion
    /// command of the form (assert (! t :named name)).
    /// @return true if the name was set. This method may return false if t
    /// already has a name.
    pub fn setExpressionName(
        &self,
        t: &Term,
        name: &str,
        isAssertion: Option<bool>,
    ) -> NamingResult {
        self.d_implementation
            .setExpressionName(t, name, isAssertion.unwrap_or(false))
    }

    /// Get name for term t
    ///
    /// @param t The term
    /// @param name The argument to update with the name of t
    /// @param isAssertion Whether we only wish to get the assertion name of t
    /// @return true if t has a name. If so, name is updated to that name.
    /// Otherwise, name is unchanged.
    pub fn getExpressionName(
        &self,
        t: &Term,
        name: &mut String,
        isAssertion: Option<bool>,
    ) -> bool {
        self.d_implementation
            .getExpressionName(t, name, isAssertion.unwrap_or(false))
    }

    /// Convert list of terms to list of names. This adds to names the names of
    /// all terms in ts that has names. Terms that do not have names are not
    /// included.
    ///
    /// Notice that we do not distinguish what terms among those in ts have names.
    /// If the caller of this method wants more fine-grained information about what
    /// specific terms had names, then use the more fine grained interface above,
    /// per term.
    ///
    /// @param ts The terms
    /// @param names The name list
    /// @param areAssertions Whether we only wish to include assertion names
    pub fn getExpressionNames(
        &self,
        ts: &[Term],
        names: &mut Vec<String>,
        areAssertions: Option<bool>,
    ) {
        self.d_implementation
            .getExpressionNames(ts, names, areAssertions.unwrap_or(false))
    }

    /// Get a mapping of all expression names.
    ///
    /// @param areAssertions Whether we only wish to include assertion names
    /// @return the mapping containing all expression names.
    pub fn getExpressionNames_map(&self, areAssertions: Option<bool>) -> BTreeMap<Term, String> {
        self.d_implementation
            .getExpressionNames_map(areAssertions.unwrap_or(false))
    }

    /// @return The sorts we have declared that should be printed in the model.
    pub fn getDeclaredSorts(&self) -> Vec<Sort> {
        self.d_implementation.getDeclaredSorts()
    }

    /// @return The terms we have declared that should be printed in the model.
    pub fn getDeclaredTerms(&self) -> Vec<Term> {
        self.d_implementation.getDeclaredTerms()
    }

    /// @return The functions we have declared that should be printed in a response
    /// to check-synth.
    pub fn getFunctionsToSynthesize(&self) -> Vec<Term> {
        self.d_implementation.getFunctionsToSynthesize()
    }

    /// Add declared sort to the list of model declarations.
    pub fn addModelDeclarationSort(&self, s: &Sort) {
        self.d_implementation.addModelDeclarationSort(s);
    }

    /// Add declared term to the list of model declarations.
    pub fn addModelDeclarationTerm(&self, t: &Term) {
        self.d_implementation.addModelDeclarationTerm(t);
    }

    /// Add a function to synthesize. This ensures the solution for f is printed
    /// in a successful response to check-synth.
    pub fn addFunctionToSynthesize(&self, f: &Term) {
        self.d_implementation.addFunctionToSynthesize(f);
    }
    //---------------------------- end named expressions

    /// Get the scope level of the symbol table.
    pub fn scopeLevel(&self) -> usize {
        self.d_implementation.getSymbolTable().getLevel()
    }

    /// Push a scope in the symbol table.
    ///
    /// @param isUserContext If true, this push is denoting a push of the user
    /// context, e.g. via an smt2 push/pop command. Otherwise, this push is
    /// due to a let/quantifier binding.
    pub fn pushScope(&self, isUserContext: bool) {
        // we do not push user contexts when global declarations is true. This
        // policy applies both to the symbol table and to the symbol manager.
        if self.d_globalDeclarations.get() && isUserContext {
            return;
        }
        self.d_implementation.pushScope(isUserContext);
    }

    /// Pop a scope in the symbol table.
    pub fn popScope(&self) {
        // If global declarations is true, then if d_hasPushedScope is false, then
        // the pop corresponds to a user context, which we did not push. Note this
        // additionally relies on the fact that user contexts cannot be pushed
        // within scope contexts. Hence, since we did not push the context, we
        // do not pop a context here.
        if self.d_globalDeclarations.get() && !self.d_implementation.hasPushedScope() {
            return;
        }
        self.d_implementation.popScope();
    }

    /// Set global declarations to the value flag.
    pub fn setGlobalDeclarations(&self, flag: bool) {
        self.d_globalDeclarations.set(flag);
    }

    /// Get global declarations flag.
    pub fn getGlobalDeclarations(&self) -> bool {
        self.d_globalDeclarations.get()
    }

    /// Set fresh declarations to the value flag.
    pub fn setFreshDeclarations(&self, flag: bool) {
        self.d_freshDeclarations.set(flag);
    }

    /// Get fresh declarations flag.
    pub fn getFreshDeclarations(&self) -> bool {
        self.d_freshDeclarations.get()
    }

    /// Set term sort overloading to the value flag.
    pub fn setTermSortOverload(&self, flag: bool) {
        self.d_termSortOverload.set(flag);
    }

    /// Get term sort overloading flag.
    pub fn getTermSortOverload(&self) -> bool {
        self.d_termSortOverload.get()
    }

    /// Set the last abduct or interpolant to synthesize had the given name. This
    /// is required since e.g. get-abduct-next must know the name of the
    /// abduct-to-synthesize to print its result. For example, the sequence:
    ///   (get-abduct A <conjecture>)
    ///   (get-abduct-next)
    /// The latter command must know the symbol "A".
    pub fn setLastSynthName(&self, name: &str) {
        self.d_implementation.setLastSynthName(name);
    }

    /// Get the name of the last abduct or interpolant to synthesize
    pub fn getLastSynthName(&self) -> String {
        self.d_implementation.getLastSynthName()
    }

    /// Reset this symbol manager, which resets the symbol table. This also
    /// unsets the logic, unless it was forced.
    pub fn reset(&self) {
        self.d_implementation.reset();
        // the outermost scope must be pushed again
        self.d_outermostScopePushed.set(false);
        // a forced logic persists across resets, otherwise the logic must be set
        // again
        if !self.d_logicIsForced.get() {
            self.d_logicIsSet.set(false);
            self.d_logic.borrow_mut().clear();
        }
    }

    /// Reset assertions for this symbol manager, which resets the symbol table.
    pub fn resetAssertions(&self) {
        // if global declarations is false, all declarations are removed
        self.d_implementation
            .resetAssertions(!self.d_globalDeclarations.get());
    }

    /// Push the outermost user scope if it has not already been pushed since
    /// this symbol manager was constructed or last reset. This is called after
    /// the builtin symbols of the logic are declared, so that they are not
    /// removed by reset-assertions.
    pub fn pushOutermostScope(&self) {
        if !self.d_outermostScopePushed.get() {
            self.pushScope(true);
            self.d_outermostScopePushed.set(true);
        }
    }

    /// Force the logic to the given string. Note that this information is
    /// context-independent.
    ///
    /// @param logic The string of the logic
    /// @param isForced If true, the logic is set and we ignore subsequent calls
    /// to this method where isForced is false.
    pub fn setLogic(&self, logic: &str, isForced: Option<bool>) {
        let isForced = isForced.unwrap_or(false);
        // if already forced and this isn't forced, ignore
        if !self.d_logicIsForced.get() || isForced {
            self.d_logicIsForced.set(isForced);
            *self.d_logic.borrow_mut() = logic.to_string();
        }
        self.d_logicIsSet.set(true);
    }

    /// Have we called the above method with isForced=true?
    pub fn isLogicForced(&self) -> bool {
        self.d_logicIsForced.get()
    }

    /// Has the logic been set?
    pub fn isLogicSet(&self) -> bool {
        self.d_logicIsSet.get()
    }

    /// Get the last string in an above call
    pub fn getLogic(&self) -> String {
        self.d_logic.borrow().clone()
    }
}
