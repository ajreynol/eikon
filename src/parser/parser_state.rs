//! Port of src/parser/parser_state.{h,cpp}.
//!
//! The parser state, which holds the declarations made so far and the
//! state shared by the smt2 parser's parts.
//!
//! eikon: `ParserState` is a trait with its data in [`ParserState_data`]
//! (docs/porting.md, "Inheritance and virtual methods"), as `Smt2State`
//! overrides some of its methods, which its own methods call. It borrows
//! the solver and the term manager (`'a`), and keeps `Weak` pointers to the
//! callback (the parser) and to the symbol manager, which it does not own
//! (docs/porting.md, "Mutual references"). cvc5's `d_symtab` is the symbol
//! manager's table, reached through `d_symman`.
//!
//! Not ported: `ParsingMode::LENIENT` and `lenientModeEnabled()`, as the
//! mode is set by `--parsing-mode`, an expert option (only
//! `--strict-parsing`, which is common, sets a mode other than the default),
//! and `stripQuotes`, which only the values of the channel settings reach,
//! expert options (src/parser/smt2/smt2_cmd_parser.rs);
//! the branches for strings beyond SMT-LIB's alphabet are kept, as
//! `--strings-alpha-card` is common. Also not ported, as nothing reaches
//! them (docs/cvc5-changes.md, "Code that nothing reaches"):
//! `getForcedLogic()` and `logicIsForced()`, declared but defined nowhere;
//! `enableChecks()`, `disableChecks()`, `enableStrictMode()`,
//! `disableStrictMode()` and `unimplementedFeature()`, which nothing calls,
//! so that `d_checksEnabled` is always true and `d_parsingMode` is fixed at
//! construction; and `d_commandQueue`, which nothing uses. The `Trace`
//! statements are not ported (docs/porting.md, "Not built").

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::rc::{Rc, Weak};

use eikon::base::exception::{Exception, ExceptionClass, catch, rethrow};
use eikon::base::ostream::endl;
use eikon::base::pointer::Pointer;
use eikon::include::cvc5::cvc5::{
    CVC5ApiRecoverableException, DatatypeDecl, Solver, Sort, Term, TermManager,
};
use eikon::include::cvc5::cvc5_kind::Kind;
use eikon::util::string::String as InternalString;
use eikon::{Assert, Unreachable, Warning, throw};

use crate::commands::Cmd;
use crate::include::cvc5::cvc5_parser::ParserException;
use crate::parser_utils::{
    CHECK_DECLARED, CHECK_NONE, CHECK_UNDECLARED, DeclarationCheck, SYM_SORT, SYM_VARIABLE,
    SYM_VERBATIM, SymbolType,
};
use crate::sym_manager::SymManager;

/// The parsing mode, defines how strict we are on accepting non-conforming
/// inputs.
#[allow(non_camel_case_types)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParsingMode {
    /// reasonably strict
    DEFAULT,
    /// more strict
    STRICT,
}

/// Callback from the parser state to the parser, for command preemption
/// and error handling.
pub trait ParserStateCallback {
    /// Issue a warning to the user.
    fn warning(&self, msg: &str);
    /// Raise a parse error with the given message.
    fn parseError(&self, msg: &str) -> !;
    /// Unexpectedly encountered an EOF
    fn unexpectedEOF(&self, msg: &str) -> !;
}

/// The data members of [`ParserState`].
pub struct ParserState_data<'a> {
    /// The API Solver object.
    pub d_solver: &'a Solver,
    /// The term manager associated to the associated solver instance.
    pub d_tm: &'a TermManager,
    /// The callback
    d_psc: Weak<dyn ParserStateCallback + 'a>,
    /// Reference to the symbol manager, which manages the symbol table used by
    /// this parser.
    d_symman: Weak<SymManager>,
    /// Are semantic checks enabled during parsing?
    d_checksEnabled: bool,
    /// Are we parsing in strict mode?
    d_parsingMode: ParsingMode,
    /// Are we in parse-only mode?
    d_parseOnly: bool,
    /// The set of operators available in the current logic.
    d_logicOperators: RefCell<BTreeSet<Kind>>,
    /// The set of attributes already warned about.
    d_attributesWarnedAbout: RefCell<BTreeSet<String>>,
    /// A cache of variables, for implementing bindBoundVar when fresh is false
    d_varCache: RefCell<BTreeMap<(String, Sort), Term>>,
}

impl<'a> ParserState_data<'a> {
    /// Create a parser state.
    ///
    /// @param psc The callback for implementing parser-specific methods.
    /// @param solver The solver API object.
    /// @param symm The symbol manager.
    /// @param parsingMode The parsing mode.
    pub fn new(
        psc: Weak<dyn ParserStateCallback + 'a>,
        solver: &'a Solver,
        sm: &Rc<SymManager>,
        parsingMode: Option<ParsingMode>,
    ) -> ParserState_data<'a> {
        ParserState_data {
            d_solver: solver,
            d_tm: solver.getTermManager(),
            d_psc: psc,
            d_symman: Rc::downgrade(sm),
            d_checksEnabled: true,
            d_parsingMode: parsingMode.unwrap_or(ParsingMode::DEFAULT),
            d_parseOnly: solver.getOptionInfo("parse-only").boolValue(),
            d_logicOperators: RefCell::new(BTreeSet::new()),
            d_attributesWarnedAbout: RefCell::new(BTreeSet::new()),
            d_varCache: RefCell::new(BTreeMap::new()),
        }
    }
}

/// This class encapsulates all of the state of a parser, including the
/// name of the file, line number and column information, and in-scope
/// declarations.
pub trait ParserState<'a> {
    /// The data members of the base class.
    fn ParserState_data(&self) -> &ParserState_data<'a>;

    /// Get the associated solver.
    fn getSolver(&self) -> &'a Solver {
        self.ParserState_data().d_solver
    }

    fn strictModeEnabled(&self) -> bool {
        self.ParserState_data().d_parsingMode == ParsingMode::STRICT
    }

    /// Expose the functionality from SMT/SMT2 parsers, while making
    /// implementation optional by returning false by default.
    fn logicIsSet(&self) -> bool {
        false
    }

    /// Gets the variable currently bound to name.
    ///
    /// @param name the name of the variable
    /// @return the variable expression
    /// Only returns a variable if its name is not overloaded, returns null
    /// otherwise.
    fn getVariable(&self, name: &str) -> Term {
        let ret = self.getSymbolManager().getSymbolTable().lookup(name);
        // if the lookup failed, throw an error
        if ret.isNull() {
            self.checkDeclaration(name, CHECK_DECLARED, Some(SYM_VARIABLE), None);
        }
        ret
    }

    /// Returns the expression that name should be interpreted as, based on the
    /// current binding.
    ///
    /// This is the same as above but where the name has been type cast to t.
    fn getExpressionForNameAndType(&self, name: &str, t: &Sort) -> Term {
        Assert!(self.isDeclared(name, None));
        // first check if the variable is declared and not overloaded
        let mut expr = self.getVariable(name);
        if expr.isNull() {
            // the variable is overloaded, try with type if the type exists
            if !t.isNull() {
                // if we decide later to support annotations for function types, this will
                // update to separate t into ( argument types, return type )
                expr = self.getOverloadedConstantForType(name, t);
                if expr.isNull() {
                    self.parseError("Cannot get overloaded constant for type ascription.");
                }
            } else {
                self.parseError("Overloaded constants must be type cast.");
            }
        }
        Assert!(!expr.isNull());
        expr
    }

    /// Returns the kind that should be used for applications of expression fun.
    /// This is a generalization of ExprManager::operatorToKind that also
    /// handles variables whose types are "function-like", i.e. where
    /// checkFunctionLike(fun) returns true.
    ///
    /// For examples of the latter, this function returns
    ///   APPLY_UF if fun has function type,
    ///   APPLY_CONSTRUCTOR if fun has constructor type.
    fn getKindForFunction(&self, fun: &Term) -> Kind {
        let t = fun.getSort();
        if t.isFunction() {
            return Kind::APPLY_UF;
        } else if t.isDatatypeConstructor() {
            return Kind::APPLY_CONSTRUCTOR;
        } else if t.isDatatypeSelector() {
            return Kind::APPLY_SELECTOR;
        } else if t.isDatatypeTester() {
            return Kind::APPLY_TESTER;
        } else if t.isDatatypeUpdater() {
            return Kind::APPLY_UPDATER;
        }
        Kind::UNDEFINED_KIND
    }

    /// Returns a sort, given a name.
    /// @param sort_name the name to look up
    fn getSort(&self, name: &str) -> Sort {
        let t = self.getSymbolManager().getSymbolTable().lookupType(name);
        // if we fail, throw an error
        if t.isNull() {
            self.checkDeclaration(name, CHECK_DECLARED, Some(SYM_SORT), None);
        }
        t
    }

    /// Returns a (parameterized) sort, given a name and args.
    fn getParametricSort(&self, name: &str, params: &[Sort]) -> Sort {
        ParserState_getParametricSort(self, name, params)
    }

    /// Checks if a symbol has been declared.
    /// @param name the symbol name
    /// @param type the symbol type
    /// @return true iff the symbol has been declared with the given type
    fn isDeclared(&self, name: &str, r#type: Option<SymbolType>) -> bool {
        match r#type.unwrap_or(SYM_VARIABLE) {
            SYM_VARIABLE => self.getSymbolManager().getSymbolTable().isBound(name),
            SYM_SORT => self.getSymbolManager().getSymbolTable().isBoundType(name),
            SYM_VERBATIM => Unreachable!(),
        }
    }

    /// Checks if the declaration policy we want to enforce holds
    /// for the given symbol.
    /// @param name the symbol to check
    /// @param check the kind of check to perform
    /// @param type the type of the symbol
    /// @param notes notes to add to a parse error (if one is generated)
    /// @throws ParserException if checks are enabled and the check fails
    fn checkDeclaration(
        &self,
        varName: &str,
        check: DeclarationCheck,
        r#type: Option<SymbolType>,
        notes: Option<&str>,
    ) {
        let r#type = r#type.unwrap_or(SYM_VARIABLE);
        let notes = notes.unwrap_or("");
        if !self.ParserState_data().d_checksEnabled {
            return;
        }
        let what = if r#type == SYM_VARIABLE {
            "variable"
        } else {
            "type"
        };
        let notes = if notes.is_empty() {
            String::new()
        } else {
            format!("\n{notes}")
        };
        match check {
            CHECK_DECLARED => {
                if !self.isDeclared(varName, Some(r#type)) {
                    self.parseError(&format!(
                        "Symbol '{varName}' not declared as a {what}{notes}"
                    ));
                }
            }
            CHECK_UNDECLARED => {
                if self.isDeclared(varName, Some(r#type)) {
                    self.parseError(&format!(
                        "Symbol '{varName}' previously declared as a {what}{notes}"
                    ));
                }
            }
            CHECK_NONE => {}
        }
    }

    /// Checks whether the given expression is function-like, i.e.
    /// it expects arguments. This is checked by looking at the type
    /// of fun. Examples of function types are function, constructor,
    /// selector, tester.
    /// @param fun the expression to check
    /// @throws ParserException if checks are enabled and fun is not
    /// a function
    fn checkFunctionLike(&self, fun: &Term) {
        if self.ParserState_data().d_checksEnabled && !self.isFunctionLike(fun) {
            let ss = format!("Expecting function-like symbol, found '{fun}'");
            self.parseError(&ss);
        }
    }

    /// Create a new cvc5 variable expression of the given type.
    ///
    /// If a symbol with name already exists,
    ///  then if doOverload is true, we create overloaded operators.
    ///  else if doOverload is false, the existing expression is shadowed by the
    /// new expression.
    fn bindVar(&self, name: &str, r#type: &Sort, doOverload: Option<bool>) -> Term {
        let expr = self.ParserState_data().d_tm.mkConst(r#type, Some(name));
        self.defineVar(name, &expr, doOverload);
        expr
    }

    /// Create a (possibly) new cvc5 bound variable expression of the given type.
    /// This binds the symbol name to that variable in the current scope.
    ///
    /// @param name The name of the variable
    /// @param type The type of the variable
    /// @param fresh If true, the variable is always new. If false, we lookup the
    /// variable in a cache and return a.
    fn bindBoundVar(&self, name: &str, r#type: &Sort, fresh: Option<bool>) -> Term {
        let d = self.ParserState_data();
        let key = (name.to_string(), r#type.clone());
        let expr;
        if fresh.unwrap_or(true) {
            expr = d.d_tm.mkVar(r#type, Some(name));
        } else {
            let cached = d.d_varCache.borrow().get(&key).cloned();
            match cached {
                Some(itv) => expr = itv,
                None => {
                    expr = d.d_tm.mkVar(r#type, Some(name));
                    d.d_varCache.borrow_mut().insert(key, expr.clone());
                }
            }
        }
        self.defineVar(name, &expr, None);
        expr
    }

    /// Create new cvc5 bound variable expressions of the given names and types.
    /// Like the method above, this binds these names to those variables in the
    /// current scope.
    ///
    /// @param sortedVarNames The names and types of the variables.
    /// @param fresh If true, the variables are always new. If false, we lookup
    /// each variable in the cache.
    fn bindBoundVars(&self, sortedVarNames: &[(String, Sort)], fresh: Option<bool>) -> Vec<Term> {
        let mut vars = Vec::new();
        for i in sortedVarNames {
            vars.push(self.bindBoundVar(&i.0, &i.1, fresh));
        }
        vars
    }

    /// Same as above, but ensure that the shadowing is compatible with current
    /// let bindings.
    ///
    /// @param sortedVarNames The names and types of the variables.
    /// @param letBinders The current let binders in scope that may contain
    /// the shadowed variables we bind in this call.
    /// @param fresh If true, the variables are always new. If false, we lookup
    /// each variable in the cache.
    fn bindBoundVarsCtx(
        &self,
        sortedVarNames: &[(String, Sort)],
        letBinders: &[Vec<(String, Term)>],
        fresh: Option<bool>,
    ) -> Vec<Term> {
        let fresh = fresh.unwrap_or(true);
        if fresh || letBinders.is_empty() {
            // does not matter if let binders are empty or if we are constructing fresh
            return self.bindBoundVars(sortedVarNames, Some(fresh));
        }
        let d = self.ParserState_data();
        let mut vars = Vec::new();
        for i in sortedVarNames {
            let itv = d.d_varCache.borrow().get(i).cloned();
            let v = match itv {
                Some(v) if self.isDeclared(&i.0, None) => v,
                _ => {
                    // haven't created this variable yet, or its not declared
                    let v = self.bindBoundVar(&i.0, &i.1, Some(fresh));
                    vars.push(v);
                    continue;
                }
            };
            // If we are here, then:
            // (1) we are not using fresh declarations
            // (2) there are let binders present,
            // (3) the current variable was shadowed.
            // We must check whether the variable is present in the let bindings.
            let mut reqFresh = false;
            // a dummy variable used for checking containment below
            let vr = d.d_tm.mkVar(&v.getSort(), Some("dummy"));
            // check if it is contained in a let binder, if so, we require making a
            // fresh variable, despite fresh-binders being false.
            'outer: for lbs in letBinders {
                for lb in lbs {
                    // To test containment, we use Term::substitute.
                    // If the substitution does anything at all, then we will throw a
                    // warning. We expect this warning to be very rare.
                    let slbt =
                        lb.1.substitute_vec(std::slice::from_ref(&v), std::slice::from_ref(&vr));
                    if slbt != lb.1 {
                        reqFresh = true;
                        break 'outer;
                    }
                }
            }
            if reqFresh {
                // Note that if this warning is thrown:
                // 1. proof reference checking will not be accurate in settings where
                // variables are parsed as canonical.
                // 2. the parser will not be deterministic for the same input even when
                // fresh-binders is false, since we are constructing a fresh variable
                // below.
                // eikon: cvc5's warning also says "Set fresh-binders to true
                // or", an expert option that safe mode refuses (cvc5-changes.md,
                // "Safe-mode errors suggest options that safe mode refuses").
                Warning!(
                    "Constructing a fresh variable for ",
                    i.0,
                    " since this symbol occurs in a let term that is present in \
                     the current context. Use -q to avoid this warning.",
                    endl
                );
            }
            let v = if reqFresh {
                // eikon: the fresh variable is named apart, as the first of
                // `x@1`, `x@2`, ... whose name and sort no variable of the
                // cache has, and joins the cache under that name, so that no
                // other bound variable has its name and sort. cvc5 names it
                // x, so that a CPC proof prints it and the variable it
                // shadows as the same `(@var "x" T)` (docs/cvc5-changes.md,
                // "Two bound variables of one name and sort are one in a CPC
                // proof").
                let mut k = 1usize;
                let key = loop {
                    let key = (format!("{}@{}", i.0, k), i.1.clone());
                    if !d.d_varCache.borrow().contains_key(&key) {
                        break key;
                    }
                    k += 1;
                };
                let v = d.d_tm.mkVar(&i.1, Some(&key.0));
                d.d_varCache.borrow_mut().insert(key, v.clone());
                self.defineVar(&i.0, &v, None);
                v
            } else {
                self.bindBoundVar(&i.0, &i.1, Some(false))
            };
            vars.push(v);
        }
        vars
    }

    /// Create a set of new cvc5 bound variable expressions of the given type.
    ///
    /// For each name, if a symbol with name already exists,
    ///  then if doOverload is true, we create overloaded operators.
    ///  else if doOverload is false, the existing expression is shadowed by the
    /// new expression.
    fn bindBoundVars_names(&self, names: &[String], r#type: &Sort) -> Vec<Term> {
        let mut vars = Vec::new();
        for name in names {
            vars.push(self.bindBoundVar(name, r#type, None));
        }
        vars
    }

    /// Create a new variable definition (e.g., from a let binding).
    /// If a symbol with name already exists,
    ///  then if doOverload is true, we create overloaded operators.
    ///  else if doOverload is false, the existing expression is shadowed by the
    /// new expression.
    fn defineVar(&self, name: &str, val: &Term, doOverload: Option<bool>) {
        if !self
            .getSymbolManager()
            .getSymbolTable()
            .bind(name, val, doOverload)
        {
            let ss = format!(
                "Cannot bind {name} to symbol of type {}, maybe the symbol has already been defined?",
                val.getSort()
            );
            self.parseError(&ss);
        }
        Assert!(self.isDeclared(name, None));
    }

    /// Create a new type definition.
    ///
    /// @param name The name of the type
    /// @param type The type that should be associated with the name
    /// @param isUser does this correspond to a user sort
    fn defineType(&self, name: &str, r#type: &Sort, isUser: bool) {
        if !isUser && self.isDeclared(name, Some(SYM_SORT)) {
            Assert!(self.getSymbolManager().getSymbolTable().lookupType(name) == *r#type);
            return;
        }
        self.getSymbolManager().bindType(name, r#type, isUser);
        Assert!(self.isDeclared(name, Some(SYM_SORT)));
    }

    /// Create a new (parameterized) type definition.
    ///
    /// @param name The name of the type
    /// @param params The type parameters
    /// @param type The type that should be associated with the name
    /// @param isUser does this correspond to a user sort
    fn defineType_params(&self, name: &str, params: &[Sort], r#type: &Sort, isUser: bool) {
        self.getSymbolManager()
            .bindType_params(name, params, r#type, isUser);
        Assert!(self.isDeclared(name, Some(SYM_SORT)));
    }

    /// Creates a new sort with the given name.
    fn mkSort(&self, name: &str) -> Sort {
        let r#type = self.ParserState_data().d_tm.mkUninterpretedSort(Some(name));
        self.defineType(name, &r#type, true);
        r#type
    }

    /// Creates a new sort constructor with the given name and arity.
    fn mkSortConstructor(&self, name: &str, arity: usize) -> Sort {
        let r#type = self
            .ParserState_data()
            .d_tm
            .mkUninterpretedSortConstructorSort(arity, Some(name));
        self.defineType_params(name, &vec![Sort::default(); arity], &r#type, true);
        r#type
    }

    /// Creates a new "unresolved type," used only during parsing.
    fn mkUnresolvedType(&self, name: &str) -> Sort {
        let unresolved = self
            .ParserState_data()
            .d_tm
            .mkUnresolvedDatatypeSort(name, None);
        self.defineType(name, &unresolved, true);
        unresolved
    }

    /// Creates a new unresolved (parameterized) type constructor of the given
    /// arity.
    fn mkUnresolvedTypeConstructor(&self, name: &str, arity: usize) -> Sort {
        let unresolved = self
            .ParserState_data()
            .d_tm
            .mkUnresolvedDatatypeSort(name, Some(arity));
        self.defineType_params(name, &vec![Sort::default(); arity], &unresolved, true);
        unresolved
    }

    /// Creates a new unresolved (parameterized) type constructor given the type
    /// parameters.
    fn mkUnresolvedTypeConstructor_params(&self, name: &str, params: &[Sort]) -> Sort {
        let unresolved = self
            .ParserState_data()
            .d_tm
            .mkUnresolvedDatatypeSort(name, Some(params.len()));
        self.defineType_params(name, params, &unresolved, true);
        let _t = self.getParametricSort(name, params);
        unresolved
    }

    /// Creates a new unresolved (parameterized) type constructor of the given
    /// arity. Calls either mkUnresolvedType or mkUnresolvedTypeConstructor
    /// depending on the arity.
    fn mkUnresolvedType_arity(&self, name: &str, arity: usize) -> Sort {
        if arity == 0 {
            return self.mkUnresolvedType(name);
        }
        self.mkUnresolvedTypeConstructor(name, arity)
    }

    /// Creates sorts of a list of mutually-recursive datatype declarations.
    ///
    /// For each symbol defined by the datatype, it checks whether the binding
    /// will succeed. However, it does not actually implement the binding yet,
    /// as this is only done when the command is executed.
    fn mkMutualDatatypeTypes(&self, datatypes: &[DatatypeDecl]) -> Vec<Sort> {
        let r = catch(|| {
            let types = self.ParserState_data().d_tm.mkDatatypeSorts(datatypes);
            Assert!(datatypes.len() == types.len());
            for t in &types {
                let dt = t.getDatatype();
                let name = dt.getName();
                if self.isDeclared(&name, Some(SYM_SORT)) {
                    throw!(ParserException::new(format!("{name} already declared")));
                }
                let mut consNames: HashSet<String> = HashSet::new();
                let mut selNames: HashSet<String> = HashSet::new();
                for j in 0..dt.getNumConstructors() {
                    let ctor = dt.index(j);
                    let constructorName = ctor.getName();
                    if !consNames.contains(&constructorName) {
                        consNames.insert(constructorName);
                    } else {
                        throw!(ParserException::new(format!(
                            "{constructorName} already declared in this datatype"
                        )));
                    }
                    for k in 0..ctor.getNumSelectors() {
                        let sel = ctor.index(k);
                        let selectorName = sel.getName();
                        if !selNames.contains(&selectorName) {
                            selNames.insert(selectorName);
                        } else {
                            throw!(ParserException::new(format!(
                                "{selectorName} already declared in this datatype"
                            )));
                        }
                    }
                }
            }
            types
        });
        match r {
            Ok(types) => types,
            Err(e) => match e.get::<eikon::base::exception::IllegalArgumentException>() {
                // `ie.getMessage()`, which is `what()`
                Some(ie) => throw!(ParserException::new(ie.what())),
                None => rethrow(e),
            },
        }
    }

    /// flatten function type
    ///
    /// Computes the "flat" function type corresponding to the function taking
    /// argument types "sorts" and range type "range".  A flat function type is
    /// one whose range is not a function. Notice that if sorts is empty and range
    /// is not a function, then this function returns range itself.
    ///
    /// If range is a function type, we add its function argument sorts to sorts
    /// and consider its function range as the new range. For each sort S added
    /// to sorts in this process, we add a new bound variable of sort S to
    /// flattenVars.
    ///
    /// For example:
    /// flattenFunctionType( { Int, (-> Real Real) }, (-> Int Bool), {} ):
    /// - returns the the function type Bool
    /// - updates sorts to { Int, (-> Real Real), Int },
    /// - updates flattenVars to { x }, where x is bound variable of type Int.
    ///
    /// Notice that this method performs only one level of flattening, for example,
    /// mkFlattenFunctionType({ Int, (-> Real Real) }, (-> Int (-> Int Bool)), {}):
    /// - returns the the function type (-> Int Bool)
    /// - updates sorts to { Int, (-> Real Real), Int },
    /// - updates flattenVars to { x }, where x is bound variable of type Int.
    ///
    /// This method is required so that we do not return functions
    /// that have function return type (these give an unhandled exception
    /// in the ExprManager). For examples of the equivalence between function
    /// definitions in the proposed higher-order extension of the smt2 language,
    /// see page 3 of http://matryoshka.gforge.inria.fr/pubs/PxTP2017.pdf.
    ///
    /// The argument flattenVars is needed in the case of defined functions
    /// with function return type. These have implicit arguments, for instance:
    ///    (define-fun Q ((x Int)) (-> Int Int) (lambda y (P x)))
    /// is equivalent to the command:
    ///    (define-fun Q ((x Int) (z Int)) Int (@ (lambda y (P x)) z))
    /// where @ is (higher-order) application. In this example, z is added to
    /// flattenVars.
    fn flattenFunctionType_vars(
        &self,
        sorts: &mut Vec<Sort>,
        range: &Sort,
        flattenVars: &mut Vec<Term>,
    ) -> Sort {
        let mut range = range.clone();
        if range.isFunction() {
            let domainTypes = range.getFunctionDomainSorts();
            for (i, domainType) in domainTypes.iter().enumerate() {
                sorts.push(domainType.clone());
                // the introduced variable is internal (not parsable)
                let ss = format!("__flatten_var_{i}");
                let v = self.ParserState_data().d_tm.mkVar(domainType, Some(&ss));
                flattenVars.push(v);
            }
            range = range.getFunctionCodomainSort();
        }
        range
    }

    /// flatten function type
    ///
    /// Same as above, but does not take argument flattenVars.
    /// This is used when the arguments of the function are not important (for
    /// instance, if we are only using this type in a declare-fun). Also, in
    /// contrast to the above method, we flatten arbitrary nestings of function
    /// symbols in range.
    fn flattenFunctionType(&self, sorts: &mut Vec<Sort>, range: &Sort) -> Sort {
        let mut range = range.clone();
        while range.isFunction() {
            let domainTypes = range.getFunctionDomainSorts();
            sorts.extend(domainTypes);
            range = range.getFunctionCodomainSort();
        }
        range
    }

    /// Calls the above method and returns the (possibly) function type for
    /// the return range and updated vector sorts.
    fn mkFlatFunctionType(&self, sorts: &mut Vec<Sort>, range: &Sort) -> Sort {
        // Note we require this flattening since the API explicitly checks that
        // the range of functions is not a function.
        let newRange = self.flattenFunctionType(sorts, range);
        if !sorts.is_empty() {
            return self
                .ParserState_data()
                .d_tm
                .mkFunctionSort(sorts, &newRange);
        }
        newRange
    }

    /// make higher-order apply
    ///
    /// This returns the left-associative curried application of (function) expr to
    /// the arguments in args.
    ///
    /// For example, mkHoApply( f, { a, b }, 0 ) returns
    ///  (HO_APPLY (HO_APPLY f a) b)
    ///
    /// If args is non-empty, the expected type of expr is (-> T0 ... Tn T), where
    ///    args[i].getType() = Ti
    /// for each i where 0 <= i < args.size(). If expr is not of this
    /// type, the expression returned by this method will not be well typed.
    fn mkHoApply(&self, expr: &Term, args: &[Term]) -> Term {
        let mut expr = expr.clone();
        for arg in args {
            expr = self
                .ParserState_data()
                .d_tm
                .mkTerm(Kind::HO_APPLY, &[expr, arg.clone()]);
        }
        expr
    }

    /// Apply type ascription
    ///
    /// Return term t with a type ascription applied to it. This is used for
    /// syntax like (as t T) in smt2 and t::T in the CVC language. This includes:
    /// - (as set.empty (Set T))
    /// - (cons T)
    /// - ((as cons T) t1 ... tn) where cons is a parametric datatype constructor.
    ///
    /// The term to ascribe t is a term whose kind and children (but not type)
    /// are equivalent to that of the term returned by this method.
    ///
    /// Notice that method is not necessarily a cast. In actuality, the above terms
    /// should be understood as symbols indexed by types. However, SMT-LIB does not
    /// permit types as indices, so we must use, e.g. (as set.empty (Set T))
    /// instead of (_ set.empty (Set T)).
    ///
    /// eikon: without the cases of what safe mode excludes, `(as emptybag
    /// (Bag T))`, `(as univset (Set T))`, `(as sep.nil T)` and
    /// `(as nullable.null (Nullable T))` (docs/porting.md, "Safe mode decides
    /// the scope").
    ///
    /// @param t The term to ascribe a type
    /// @param s The sort to ascribe
    /// @return Term t with sort s ascribed.
    fn applyTypeAscription(&self, t: &Term, s: &Sort) -> Term {
        let d_tm = self.ParserState_data().d_tm;
        let mut t = t.clone();
        let k = t.getKind();
        if k == Kind::SET_EMPTY {
            t = d_tm.mkEmptySet(s);
        } else if k == Kind::CONST_SEQUENCE {
            if !s.isSequence() {
                let ss = format!("Type ascription on empty sequence must be a sequence, got {s}");
                self.parseError(&ss);
            }
            if !t.getSequenceValue().is_empty() {
                self.parseError("Cannot apply a type ascription to a non-empty sequence");
            }
            t = d_tm.mkEmptySequence(&s.getSequenceElementSort());
        } else if k == Kind::APPLY_CONSTRUCTOR {
            let mut children: Vec<Term> = t.into_iter().collect();
            // apply type ascription to the operator and reconstruct
            children[0] = self.applyTypeAscription(&children[0], s);
            t = d_tm.mkTerm(Kind::APPLY_CONSTRUCTOR, &children);
        }
        let etype = t.getSort();
        if etype.isDatatypeConstructor() {
            // Type ascriptions only have an effect on the node structure if this is a
            // parametric datatype.
            // get the datatype that t belongs to
            let etyped = etype.getDatatypeConstructorCodomainSort();
            let d = etyped.getDatatype();
            // Note that we check whether the datatype is parametric, and not whether
            // etyped is a parametric datatype, since e.g. the smt2 parser constructs
            // an arbitrary instantitated constructor term before it is resolved.
            // Hence, etyped is an instantiated datatype type, but we correctly
            // check if its datatype is parametric.
            if d.isParametric() {
                // lookup by name, using the raw symbol since toString() may print
                // the name as a quoted symbol, e.g. |C,|
                let dc = d.getConstructor(&if t.hasSymbol() {
                    t.getSymbol()
                } else {
                    t.toString()
                });
                // ask the constructor for the specialized constructor term
                t = dc.getInstantiatedTerm(s);
            }
            // the type of t does not match the sort s by design (constructor type
            // vs datatype type), thus we use an alternative check here.
            if t.getSort().getDatatypeConstructorCodomainSort() != *s {
                let ss = format!(
                    "Type ascription on constructor not satisfied, term {t} expected sort {s} but has sort {etyped}"
                );
                self.parseError(&ss);
            }
            return t;
        }
        // Otherwise, check that the type is correct. Type ascriptions in SMT-LIB 2.6
        // referred to the range of function sorts. Note that this is only a check
        // and does not impact the returned term.
        let mut checkSort = t.getSort();
        if checkSort.isFunction() {
            checkSort = checkSort.getFunctionCodomainSort();
        }
        if checkSort != *s {
            let ss = format!(
                "Type ascription not satisfied, term {t} expected (codomain) sort {s} but has sort {}",
                t.getSort()
            );
            self.parseError(&ss);
        }
        t
    }

    /// Add an operator to the current legal set.
    ///
    /// @param kind the built-in operator to add
    fn addOperator(&self, kind: Kind) {
        self.ParserState_data()
            .d_logicOperators
            .borrow_mut()
            .insert(kind);
    }

    /// Is fun a function (or function-like thing)?
    /// Currently this means its type is either a function, constructor, tester, or
    /// selector.
    fn isFunctionLike(&self, fun: &Term) -> bool {
        if fun.isNull() {
            return false;
        }
        let r#type = fun.getSort();
        r#type.isFunction()
            || r#type.isDatatypeConstructor()
            || r#type.isDatatypeTester()
            || r#type.isDatatypeSelector()
    }

    //-------------------- callbacks to parser
    /// Issue a warning to the user.
    fn warning(&self, msg: &str) {
        self.ParserState_data().d_psc.get().warning(msg);
    }

    /// Raise a parse error with the given message.
    fn parseError(&self, msg: &str) -> ! {
        self.ParserState_data().d_psc.get().parseError(msg)
    }

    /// Unexpectedly encountered an EOF
    fn unexpectedEOF(&self, msg: &str) -> ! {
        self.ParserState_data().d_psc.get().unexpectedEOF(msg)
    }
    //-------------------- end callbacks to parser

    /// Issue a warning to the user, but only once per attribute.
    fn attributeNotSupported(&self, attr: &str) {
        let warned = self
            .ParserState_data()
            .d_attributesWarnedAbout
            .borrow()
            .contains(attr);
        if !warned {
            let ss = format!(
                "warning: Attribute '{attr}' not supported (ignoring this and all following uses)"
            );
            self.warning(&ss);
            self.ParserState_data()
                .d_attributesWarnedAbout
                .borrow_mut()
                .insert(attr.to_string());
        }
    }

    /// Gets the current declaration level.
    fn scopeLevel(&self) -> usize {
        self.getSymbolManager().scopeLevel()
    }

    /// Pushes a scope. All subsequent symbol declarations made are only valid in
    /// this scope, i.e. they are deleted on the next call to popScope.
    ///
    /// The argument isUserContext is true, when we are pushing a user context
    /// e.g. via the smt2 command (push n). This may also include one initial
    /// pushScope when the parser is initialized. User-context pushes and pops
    /// have an impact on both expression names and the symbol table, whereas
    /// other pushes and pops only have an impact on the symbol table.
    fn pushScope(&self, isUserContext: Option<bool>) {
        self.getSymbolManager()
            .pushScope(isUserContext.unwrap_or(false));
    }

    /// Push scope for get-value
    ///
    /// This pushes a scope by a call to pushScope that binds all relevant bindings
    /// required for parsing the SMT-LIB command `get-value`. This includes
    /// all uninterpreted constant values in user-defined uninterpreted sorts.
    fn pushGetValueScope(&self) {
        self.pushScope(None);
        // We cannot ask for the model domain elements if we are in parse-only mode.
        // Hence, we do nothing here.
        if self.ParserState_data().d_parseOnly {
            return;
        }
        // we must bind all relevant uninterpreted constants, which coincide with
        // the set of uninterpreted constants that are printed in the definition
        // of a model.
        let declareSorts = self.getSymbolManager().getDeclaredSorts();
        let r = catch(|| {
            for s in &declareSorts {
                let elements = self.ParserState_data().d_solver.getModelDomainElements(s);
                for e in &elements {
                    if e.getKind() == Kind::UNINTERPRETED_SORT_VALUE {
                        self.defineVar(&e.getUninterpretedSortValue(), e, None);
                    } else {
                        eikon::DebugUnhandled!(
                            "model domain element is not an uninterpreted sort value: {}",
                            e
                        );
                    }
                }
            }
        });
        if let Err(e) = r {
            // Let the get-value command report recoverable model-state errors itself
            // instead of turning them into fatal parse errors while binding @U_i names.
            if !e.is::<CVC5ApiRecoverableException>() {
                rethrow(e);
            }
        }
    }

    fn popScope(&self) {
        self.getSymbolManager().popScope();
    }

    fn reset(&self) {}

    /// Return the symbol manager used by this parser.
    fn getSymbolManager(&self) -> Rc<SymManager> {
        self.ParserState_data().d_symman.get()
    }

    //------------------------ operator overloading
    /// is this function overloaded?
    fn isOverloadedFunction(&self, fun: &Term) -> bool {
        self.getSymbolManager()
            .getSymbolTable()
            .isOverloadedFunction(fun)
    }

    /// Get overloaded constant for type.
    /// If possible, it returns a defined symbol with name
    /// that has type t. Otherwise returns null expression.
    fn getOverloadedConstantForType(&self, name: &str, t: &Sort) -> Term {
        self.getSymbolManager()
            .getSymbolTable()
            .getOverloadedConstantForType(name, t)
    }

    /// If possible, returns a defined function for a name
    /// and a vector of expected argument types. Otherwise returns
    /// null expression.
    fn getOverloadedFunctionForTypes(&self, name: &str, argTypes: &[Sort]) -> Term {
        self.getSymbolManager()
            .getSymbolTable()
            .getOverloadedFunctionForTypes(name, argTypes)
    }
    //------------------------ end operator overloading

    /// Make string constant from a single character in hex representation
    ///
    /// This makes the string constant based on the character from the strings,
    /// represented as a hexadecimal code point.
    fn mkCharConstant(&self, s: &str) -> Term {
        let maxCodePoint = self.getStringsMaxCodePoint();
        // the number of digits permitted, which is 6 only if the alphabet is larger
        // than the one of SMT-LIB and requires it
        let maxDigits = if maxCodePoint > 0xFFFFF { 6 } else { 5 };
        if !(s.chars().all(|c| c.is_ascii_hexdigit()) && s.len() <= maxDigits && !s.is_empty()) {
            self.parseError(&format!(
                "Unexpected string for hexadecimal character: `{s}'"
            ));
        }
        let val = u32::from_str_radix(s, 16).expect("at most six hexadecimal digits");
        // as for escape sequences, the code point must be at most the maximum code
        // point, which is the one of SMT-LIB unless --strings-alpha-card is larger
        if val > maxCodePoint {
            self.parseError(&format!(
                "Expected unicode string whose characters are less than code point {}",
                maxCodePoint as u64 + 1
            ));
        }
        <dyn Cmd>::mkStringTerm(self.ParserState_data().d_tm, &[val])
    }

    /// Make string constant from the (unquoted) string literal s, processing
    /// unicode escape sequences.
    ///
    /// As specified by SMT-LIB, an escape sequence is valid only if it denotes a
    /// code point at most 0x2FFFF. If --strings-alpha-card=N is given for
    /// N > 196608, then escape sequences may denote code points up to N-1, and
    /// escape sequences of the form \u{d_5 d_4 d_3 d_2 d_1 d_0} are permitted if
    /// N-1 has 6 hexadecimal digits.
    fn mkStringLiteral(&self, s: &str) -> Term {
        let d_tm = self.ParserState_data().d_tm;
        // If there are no escape sequences or the maximum code point is the one of
        // SMT-LIB, we use the API method directly.
        if !s.contains("\\u") {
            return d_tm.mkString(s, Some(true));
        }
        let maxCodePoint = self.getStringsMaxCodePoint();
        if maxCodePoint == s_smtlibMaxCodePoint {
            return d_tm.mkString(s, Some(true));
        }
        // Otherwise, we process the escape sequences with the larger maximum code
        // point.
        let r = catch(|| InternalString::decodeEscapes(s, maxCodePoint));
        let str = match r {
            Ok(str) => str,
            Err(e) => match e.get::<Exception>() {
                Some(e) => self.parseError(&e.getMessage()),
                None => rethrow(e),
            },
        };
        <dyn Cmd>::mkStringTerm(d_tm, &str)
    }

    /// Get the maximum code point that escape sequences in string literals may
    /// denote, which is 0x2FFFF unless a larger alphabet was given by the option
    /// --strings-alpha-card.
    fn getStringsMaxCodePoint(&self) -> u32 {
        let card: u64 = self
            .ParserState_data()
            .d_solver
            .getOption("strings-alpha-card")
            .parse()
            .expect("strings-alpha-card is a number");
        // the alphabet assumed by the string theory may be smaller than the one of
        // SMT-LIB, in which case we still parse escape sequences according to
        // SMT-LIB. Characters outside of the alphabet lead to a logic exception if
        // they are used by the string solver.
        if card > s_smtlibMaxCodePoint as u64 + 1 {
            (card - 1) as u32
        } else {
            s_smtlibMaxCodePoint
        }
    }

    /// Parse a non-negative numeral that must fit in uint32_t.
    /// Otherwise an exception is thrown.
    /// @param str The string to parse.
    /// @return the corresponding uint32_t if successful.
    fn parseStringToUnsigned(&self, str: &str) -> u32 {
        let mut result = 0;
        if !stringToUnsigned(str, &mut result, None) {
            let mut ss = String::from("Failed to parse numeral.");
            stringToUnsigned(str, &mut result, Some(&mut ss));
            self.parseError(&ss);
        }
        result
    }
}

/// `ParserState::getParametricSort`, which `Smt2State`'s override calls
/// (docs/porting.md, "Inheritance and virtual methods").
pub fn ParserState_getParametricSort<'a, P: ParserState<'a> + ?Sized>(
    this: &P,
    name: &str,
    params: &[Sort],
) -> Sort {
    let t = this
        .getSymbolManager()
        .getSymbolTable()
        .lookupType_params(name, params);
    // if we fail, throw an error
    if t.isNull() {
        this.checkDeclaration(name, CHECK_DECLARED, Some(SYM_SORT), None);
    }
    t
}

/// The maximum code point of characters in SMT-LIB, which is 3*16^4-1.
#[allow(non_upper_case_globals)]
const s_smtlibMaxCodePoint: u32 = InternalString::smtlibNumCodes() - 1;

/// @param str The string to check.
/// @return true if str is a non-empty sequence of decimal digits.
pub fn isNumeral(str: &str) -> bool {
    !str.is_empty() && str.bytes().all(|c| c.is_ascii_digit())
}

/// Parse a non-negative numeral that must fit in uint32_t.
/// @param str The string to parse.
/// @param result The result of parsing str to a uint32_t if successful.
/// @param os If provided, errors are written on this stream.
/// @return true if the parsing was successful.
pub fn stringToUnsigned(str: &str, result: &mut u32, os: Option<&mut String>) -> bool {
    if !isNumeral(str) {
        if let Some(os) = os {
            os.push_str(" String is not a numeral.");
        }
        return false;
    }
    // std::stoull fails only when the numeral is out of range, as it is a
    // numeral
    let parsed: u64 = match str.parse() {
        Ok(parsed) => parsed,
        Err(_) => {
            if let Some(os) = os {
                os.push_str(" Exception encountered in std::stoull.");
            }
            return false;
        }
    };
    if parsed > u32::MAX as u64 {
        if let Some(os) = os {
            os.push_str(" Numerals must fit into 32-bit unsigned integers.");
        }
        return false;
    }
    *result = parsed as u32;
    true
}
