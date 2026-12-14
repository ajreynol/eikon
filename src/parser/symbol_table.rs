//! Port of src/parser/symbol_table.{h,cpp}.
//!
//! Convenience class for scoping variable and type declarations.
//!
//! cvc5 declares these classes in namespace `cvc5::internal::parser`. Its
//! `Trace` statements are not ported (docs/porting.md, "Not built"). The
//! members are dropped in Rust's order, which the parser has not yet been
//! audited for (docs/porting.md, "Order of destruction").
//!
//! eikon: `bindExcluded` stands for the terms cvc5's parser binds to the
//! constants of the theories and extensions that safe mode excludes
//! (`real.pi`, `RNE`, `sep.nil`, ...), which eikon cannot build; the names
//! behave as in cvc5, except that a lookup finds no term (docs/porting.md,
//! "What must match").

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

use eikon::base::exception::Exception;
use eikon::context::cdhashmap::CDHashMap;
use eikon::context::cdhashset::CDHashSet;
use eikon::context::context::Context;
use eikon::include::cvc5::cvc5::{Sort, Term};
use eikon::{Assert, exception_class, throw};

#[derive(Clone, Debug, Default)]
pub struct ScopeException {
    pub base: Exception,
}

exception_class!(ScopeException: Exception, base);

/// Overloaded type trie.
///
/// This data structure stores a trie of expressions with
/// the same name, and must be distinguished by their argument types.
/// It is context-dependent.
///
/// Using the argument allowFunVariants,
/// it may either be configured to allow function variants or not,
/// where a function variant is function that expects the same
/// argument types as another.
///
/// For example, the following definitions introduce function
/// variants for the symbol f:
///
/// 1. (declare-fun f (Int) Int) and
///    (declare-fun f (Int) Bool)
///
/// 2. (declare-fun f (Int) Int) and
///    (declare-fun f (Int) Int)
///
/// 3. (declare-datatypes ((Tup 0)) ((f (data Int)))) and
///    (declare-fun f (Int) Tup)
///
/// 4. (declare-datatypes ((Tup 0)) ((mkTup (f Int)))) and
///    (declare-fun f (Tup) Bool)
///
/// If function variants is set to true, we allow function variants
/// but not function redefinition. In examples 2 and 3, f is
/// declared twice as a symbol of identical argument and range
/// types. We never accept these definitions. However, we do
/// allow examples 1 and 4 above when allowFunVariants is true.
///
/// For 0-argument functions (constants), we always allow
/// function variants.  That is, we always accept these examples:
///
/// 5.  (declare-fun c () Int)
///     (declare-fun c () Bool)
///
/// 6.  (declare-datatypes ((Enum 0)) ((c)))
///     (declare-fun c () Int)
///
/// and always reject constant redefinition such as:
///
/// 7. (declare-fun c () Int)
///    (declare-fun c () Int)
///
/// 8. (declare-datatypes ((Enum 0)) ((c))) and
///    (declare-fun c () Enum)
struct OverloadedTypeTrie {
    /// the null expression
    d_nullTerm: Term,
    /// for each string with operator overloading, this stores the data structure
    /// above.
    d_overload_type_arg_trie: RefCell<HashMap<String, TypeArgTrie>>,
    /// The set of overloaded symbols.
    d_overloaded_symbols: CDHashSet<Term>,
    /// allow function variants
    /// This is true if we allow overloading (non-constant) functions that expect
    /// the same argument types.
    d_allowFunctionVariants: bool,
}

// The (context-independent) trie storing that maps expected argument
// vectors to symbols. All expressions stored in d_symbols are only
// interpreted as active if they also appear in the context-dependent
// set d_overloaded_symbols.
#[derive(Default)]
struct TypeArgTrie {
    // children of this node
    d_children: BTreeMap<Sort, TypeArgTrie>,
    // symbols at this node
    d_symbols: BTreeMap<Sort, Term>,
}

impl OverloadedTypeTrie {
    fn new(c: &Context, allowFunVariants: Option<bool>) -> OverloadedTypeTrie {
        OverloadedTypeTrie {
            d_nullTerm: Term::default(),
            d_overload_type_arg_trie: RefCell::new(HashMap::new()),
            d_overloaded_symbols: CDHashSet::new(c),
            d_allowFunctionVariants: allowFunVariants.unwrap_or(false),
        }
    }

    /// is this function overloaded?
    fn isOverloadedFunction(&self, fun: &Term) -> bool {
        self.d_overloaded_symbols.contains(fun)
    }

    /// Get overloaded constant for type.
    /// If possible, it returns a defined symbol with name
    /// that has type t. Otherwise returns null expression.
    fn getOverloadedConstantForType(&self, name: &str, t: &Sort) -> Term {
        let trie = self.d_overload_type_arg_trie.borrow();
        if let Some(it) = trie.get(name)
            && let Some(its) = it.d_symbols.get(t)
        {
            let expr = its.clone();
            // must be an active symbol
            if self.isOverloadedFunction(&expr) {
                return expr;
            }
        }
        self.d_nullTerm.clone()
    }

    /// If possible, returns a defined function for a name
    /// and a vector of expected argument types. Otherwise returns
    /// null expression.
    fn getOverloadedFunctionForTypes(&self, name: &str, argTypes: &[Sort]) -> Term {
        let trie = self.d_overload_type_arg_trie.borrow();
        if let Some(it) = trie.get(name) {
            let mut tat = it;
            for argType in argTypes {
                match tat.d_children.get(argType) {
                    Some(itc) => tat = itc,
                    None => {
                        // no functions match
                        return self.d_nullTerm.clone();
                    }
                }
            }
            // we ensure that there is *only* one active symbol at this node
            return self.getOverloadedFunctionAt(tat, None);
        }
        self.d_nullTerm.clone()
    }

    /// called when obj is bound to name, and prev_bound_obj was already bound to
    /// name Returns false if the binding is invalid.
    fn bind(&self, name: &str, prev_bound_obj: &Term, obj: &Term) -> bool {
        Assert!(prev_bound_obj != obj);
        let mut retprev = true;
        if !self.isOverloadedFunction(prev_bound_obj) {
            // mark previous as overloaded
            retprev = self.markOverloaded(name, prev_bound_obj);
        }
        // mark this as overloaded
        let retobj = self.markOverloaded(name, obj);
        retprev && retobj
    }

    /// Marks expression obj with name as overloaded.
    /// Adds relevant information to the type arg trie data structure.
    /// It returns false if there is already an expression bound to that name
    /// whose type expects the same arguments as the type of obj but is not
    /// identical to the type of obj.  For example, if we declare :
    ///
    /// (declare-datatypes () ((List (cons (hd Int) (tl List)) (nil))))
    /// (declare-fun cons (Int List) List)
    ///
    /// cons : constructor_type( Int, List, List )
    /// cons : function_type( Int, List, List )
    ///
    /// These are put in the same place in the trie but do not have identical type,
    /// hence we return false.
    fn markOverloaded(&self, name: &str, obj: &Term) -> bool {
        // get the argument types
        let t = obj.getSort();
        let mut rangeType = t.clone();
        let mut argTypes: Vec<Sort> = Vec::new();
        if t.isFunction() {
            argTypes = t.getFunctionDomainSorts();
            rangeType = t.getFunctionCodomainSort();
        } else if t.isDatatypeConstructor() {
            argTypes = t.getDatatypeConstructorDomainSorts();
            rangeType = t.getDatatypeConstructorCodomainSort();
        } else if t.isDatatypeSelector() {
            argTypes.push(t.getDatatypeSelectorDomainSort());
            rangeType = t.getDatatypeSelectorCodomainSort();
        }
        // add to the trie
        let mut trie = self.d_overload_type_arg_trie.borrow_mut();
        let mut tat = trie.entry(name.to_string()).or_default();
        for argType in &argTypes {
            tat = tat.d_children.entry(argType.clone()).or_default();
        }
        // check if function variants are allowed here
        if self.d_allowFunctionVariants || argTypes.is_empty() {
            // they are allowed, check for redefinition
            if let Some(prev_obj) = tat.d_symbols.get(&rangeType) {
                // if there is already an active function with the same name and expects
                // the same argument types and has the same return type, we reject the
                // re-declaration here.
                if self.isOverloadedFunction(prev_obj) {
                    return false;
                }
            }
        } else {
            // they are not allowed, we cannot have any function defined here.
            let existingFun = self.getOverloadedFunctionAt(tat, Some(false));
            if !existingFun.isNull() {
                return false;
            }
        }
        // otherwise, update the symbols
        self.d_overloaded_symbols.insert(obj);
        tat.d_symbols.insert(rangeType, obj.clone());
        true
    }

    /// get unique overloaded function
    /// If tat->d_symbols contains an active overloaded function, it
    /// returns that function, where that function must be unique
    /// if reqUnique=true.
    /// Otherwise, it returns the null expression.
    fn getOverloadedFunctionAt(&self, tat: &TypeArgTrie, reqUnique: Option<bool>) -> Term {
        let reqUnique = reqUnique.unwrap_or(true);
        let mut retExpr = Term::default();
        for expr in tat.d_symbols.values() {
            if self.isOverloadedFunction(expr) {
                if retExpr.isNull() {
                    if !reqUnique {
                        return expr.clone();
                    } else {
                        retExpr = expr.clone();
                    }
                } else {
                    // multiple functions match
                    return self.d_nullTerm.clone();
                }
            }
        }
        retExpr
    }
}

/// A convenience class for handling scoped declarations. Implements the usual
/// nested scoping rules for declarations, with separate bindings for expressions
/// and types.
pub struct SymbolTable {
    /// The implementation of the symbol table
    d_implementation: RefCell<Box<Implementation>>,
}

/// A map for types.
type TypeMap = CDHashMap<String, (Vec<Sort>, Sort)>;

struct Implementation {
    /// The context manager for the scope maps.
    d_context: Rc<Context>,
    /// The set of dummy sort terms we have bound.
    d_dummySortTerms: CDHashSet<Term>,
    /// A map for expressions.
    d_exprMap: CDHashMap<String, Term>,
    /// A map for types.
    d_typeMap: TypeMap,
    /// eikon only: the names bound by `bindExcluded`, with the sort of cvc5's
    /// term where eikon has that sort.
    d_excludedMap: CDHashMap<String, Option<Sort>>,
    //------------------------ operator overloading
    /// the null term
    d_nullTerm: Term,
    /// The null sort
    d_nullSort: Sort,
    // overloaded type trie, stores all information regarding overloading
    d_overload_trie: OverloadedTypeTrie,
}

impl Implementation {
    fn new() -> Implementation {
        let d_context = Context::new();
        Implementation {
            d_dummySortTerms: CDHashSet::new(&d_context),
            d_exprMap: CDHashMap::new(&d_context),
            d_typeMap: CDHashMap::new(&d_context),
            d_excludedMap: CDHashMap::new(&d_context),
            d_nullTerm: Term::default(),
            d_nullSort: Sort::default(),
            d_overload_trie: OverloadedTypeTrie::new(&d_context, None),
            d_context,
        }
    }

    fn bind(&self, name: &str, obj: &Term, doOverload: bool) -> bool {
        Assert!(!obj.isNull(), "cannot bind to a null Term");
        if doOverload && !self.bindWithOverloading(name, obj) {
            return false;
        }
        self.d_exprMap.insert(&name.to_string(), obj);
        true
    }

    fn bindDummySortTerm(&self, name: &str, t: &Term) -> bool {
        if !self.bind(name, t, false) {
            return false;
        }
        // remember that it is a dummy sort term
        self.d_dummySortTerms.insert(t);
        true
    }

    fn isBound(&self, name: &str) -> bool {
        self.d_exprMap.find(&name.to_string()).is_some()
            || self.d_excludedMap.find(&name.to_string()).is_some()
    }

    fn bindExcluded(&self, name: &str, sort: Option<Sort>) {
        self.d_excludedMap.insert(&name.to_string(), &sort);
    }

    fn isExcluded(&self, name: &str) -> bool {
        self.d_exprMap.find(&name.to_string()).is_none()
            && self.d_excludedMap.find(&name.to_string()).is_some()
    }

    fn lookup(&self, name: &str) -> Term {
        let Some(it) = self.d_exprMap.find(&name.to_string()) else {
            return self.d_nullTerm.clone();
        };
        let expr = it.get().clone();
        if self.isOverloadedFunction(&expr) {
            return self.d_nullTerm.clone();
        }
        expr
    }

    fn bindType(&self, name: &str, t: &Sort) {
        self.d_typeMap
            .insert(&name.to_string(), &(Vec::new(), t.clone()));
    }

    fn bindType_params(&self, name: &str, params: &[Sort], t: &Sort) {
        self.d_typeMap
            .insert(&name.to_string(), &(params.to_vec(), t.clone()));
    }

    fn isBoundType(&self, name: &str) -> bool {
        self.d_typeMap.find(&name.to_string()).is_some()
    }

    fn lookupType(&self, name: &str) -> Sort {
        let Some(it) = self.d_typeMap.find(&name.to_string()) else {
            return self.d_nullSort.clone();
        };
        let p = it.get().clone();
        if !p.0.is_empty() {
            let ss = format!(
                "type constructor arity is wrong: `{name}' requires {} parameters but was provided 0",
                p.0.len()
            );
            throw!(Exception::new(ss));
        }
        p.1
    }

    fn lookupType_params(&self, name: &str, params: &[Sort]) -> Sort {
        let Some(it) = self.d_typeMap.find(&name.to_string()) else {
            return self.d_nullSort.clone();
        };
        let p = it.get().clone();
        if p.0.len() != params.len() {
            let ss = format!(
                "type constructor arity is wrong: `{name}' requires {} parameters but was provided {}",
                p.0.len(),
                params.len()
            );
            throw!(Exception::new(ss));
        }
        if p.0.is_empty() {
            Assert!(p.1.isUninterpretedSort());
            return p.1;
        }
        if p.1.isDatatype() {
            Assert!(
                p.1.getDatatype().isParametric(),
                "expected parametric datatype"
            );
            return p.1.instantiate(params);
        }
        let isUninterpretedSortConstructor = p.1.isUninterpretedSortConstructor();
        if isUninterpretedSortConstructor {
            p.1.instantiate(params)
        } else {
            p.1.substitute_vec(&p.0, params)
        }
    }

    fn lookupArity(&self, name: &str) -> usize {
        let p = self
            .d_typeMap
            .find(&name.to_string())
            .expect("lookupArity of an unbound type")
            .get()
            .clone();
        p.0.len()
    }

    fn popScope(&self) {
        // should not pop beyond level one
        if self.d_context.getLevel() == 0 {
            throw!(ScopeException::default());
        }
        self.d_context.pop();
    }

    fn pushScope(&self) {
        self.d_context.push();
    }

    fn getLevel(&self) -> usize {
        self.d_context.getLevel() as usize
    }

    fn resetAssertions(&self) {
        // pop all contexts
        while self.d_context.getLevel() > 0 {
            self.d_context.pop();
        }
        self.d_context.push();
    }

    fn isOverloadedFunction(&self, fun: &Term) -> bool {
        self.d_overload_trie.isOverloadedFunction(fun)
    }

    fn getOverloadedConstantForType(&self, name: &str, t: &Sort) -> Term {
        self.d_overload_trie.getOverloadedConstantForType(name, t)
    }

    fn getOverloadedFunctionForTypes(&self, name: &str, argTypes: &[Sort]) -> Term {
        self.d_overload_trie
            .getOverloadedFunctionForTypes(name, argTypes)
    }

    /// bind with overloading
    /// This is called whenever obj is bound to name where overloading symbols is
    /// allowed. If a symbol is previously bound to that name, it marks both as
    /// overloaded. Returns false if the binding was invalid.
    fn bindWithOverloading(&self, name: &str, obj: &Term) -> bool {
        if let Some(it) = self.d_exprMap.find(&name.to_string()) {
            let prev_bound_obj = it.get().clone();
            // Only bind if the object is different. Note this means we don't
            // catch errors due to repeated function symbols when using
            // --no-fresh-declarations.
            // Note this is currently necessary to avoid rebinding symbols in
            // the symbol manager.
            if prev_bound_obj != *obj {
                // If the previous overloaded symbol was a dummy symbol denoting a sort
                // (as tracked by d_dummySortTerms), we fail unconditionally
                // in this case.
                if self.d_dummySortTerms.contains(&prev_bound_obj) {
                    return false;
                }
                // eikon: cvc5's term for an excluded constant was marked
                // overloaded along with the first binding below, so one of
                // its sort is refused.
                if self.hasExcludedSort(name, obj) {
                    return false;
                }
                return self.d_overload_trie.bind(name, &prev_bound_obj, obj);
            }
        } else if self.d_excludedMap.find(&name.to_string()).is_some() {
            // eikon: cvc5's term for an excluded constant is bound to name
            // (`bindExcluded`), and d_overload_trie.bind(name, <that term>, obj)
            // marks both as overloaded; it refuses obj if it has that term's
            // sort.
            if self.hasExcludedSort(name, obj) {
                return false;
            }
            return self.d_overload_trie.markOverloaded(name, obj);
        }
        true
    }

    /// eikon only: was name bound by `bindExcluded` to cvc5's term of obj's
    /// sort?
    fn hasExcludedSort(&self, name: &str, obj: &Term) -> bool {
        self.d_excludedMap
            .find(&name.to_string())
            .is_some_and(|it| it.get().as_ref() == Some(&obj.getSort()))
    }
}

impl SymbolTable {
    /// is this function overloaded?
    pub fn isOverloadedFunction(&self, fun: &Term) -> bool {
        self.d_implementation.borrow().isOverloadedFunction(fun)
    }

    /// Get overloaded constant for type.
    /// If possible, it returns the defined symbol with name
    /// that has type t. Otherwise returns null expression.
    pub fn getOverloadedConstantForType(&self, name: &str, t: &Sort) -> Term {
        self.d_implementation
            .borrow()
            .getOverloadedConstantForType(name, t)
    }

    /// If possible, returns the unique defined function for a name
    /// that expects arguments with types "argTypes".
    /// For example, if argTypes = (T1, ..., Tn), then this may return an
    /// expression with type function(T1, ..., Tn), or constructor(T1, ...., Tn).
    ///
    /// If there is not a unique defined function for the name and argTypes,
    /// this returns the null expression. This can happen either if there are
    /// no functions with name and expected argTypes, or alternatively there is
    /// more than one function with name and expected argTypes.
    pub fn getOverloadedFunctionForTypes(&self, name: &str, argTypes: &[Sort]) -> Term {
        self.d_implementation
            .borrow()
            .getOverloadedFunctionForTypes(name, argTypes)
    }

    /// Create a symbol table.
    pub fn new() -> SymbolTable {
        SymbolTable {
            d_implementation: RefCell::new(Box::new(Implementation::new())),
        }
    }

    /// Bind an expression to a name in the current scope level.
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
    ///
    /// Returns false if the binding was invalid.
    pub fn bind(&self, name: &str, obj: &Term, doOverload: Option<bool>) -> bool {
        self.d_implementation
            .borrow()
            .bind(name, obj, doOverload.unwrap_or(false))
    }

    /// This binds a "dummy" constant t to the given name for a user sort. This
    /// ensures that this name is reserved for this sort. If it is already bound,
    /// we throw an error. If any later term is given the name of t, we throw
    /// an error.
    /// @param name an identifier for a sort
    /// @param t the expression to bind to <code>name</code>
    /// @returns true iff name is successfully bound to t.
    ///
    /// Returns false if the binding was invalid.
    pub fn bindDummySortTerm(&self, name: &str, t: &Term) -> bool {
        self.d_implementation.borrow().bindDummySortTerm(name, t)
    }

    /// eikon only: where cvc5's parser binds a constant of a theory or
    /// extension that safe mode excludes, which eikon cannot build, this
    /// binds its name in the current scope without a term: the name is bound
    /// (`isBound`), a lookup finds nothing, and a binding with overloading
    /// overloads it as it would cvc5's term, and is refused if it has the
    /// sort of cvc5's term (`sort`, where eikon has that sort; `None`
    /// otherwise). A binding without overloading covers it, as it would cvc5's
    /// term.
    ///
    /// cvc5 refuses a binding of its term's sort only while that term is
    /// overloaded, which it is not while a binding without overloading covers
    /// it; eikon refuses one whenever the name is excluded. At command level
    /// the only binding without overloading is the dummy term of a sort, after
    /// which cvc5 refuses every binding with overloading, so the two agree.
    pub fn bindExcluded(&self, name: &str, sort: Option<Sort>) {
        self.d_implementation.borrow().bindExcluded(name, sort)
    }

    /// eikon only: is name bound by `bindExcluded`, and by nothing that
    /// covers it?
    pub fn isExcluded(&self, name: &str) -> bool {
        self.d_implementation.borrow().isExcluded(name)
    }

    /// Bind a type to a name in the current scope.  If <code>name</code>
    /// is already bound to a type in the current level, then the binding
    /// is replaced. If <code>name</code> is bound in a previous level,
    /// then the binding is "covered" by this one until the current scope
    /// is popped.
    ///
    /// @param name an identifier
    /// @param t the type to bind to <code>name</code>
    /// @returns true iff name is successfully bound to t.
    pub fn bindType(&self, name: &str, t: &Sort) {
        self.d_implementation.borrow().bindType(name, t)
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
    pub fn bindType_params(&self, name: &str, params: &[Sort], t: &Sort) {
        self.d_implementation
            .borrow()
            .bindType_params(name, params, t)
    }

    /// Check whether a name is bound to an expression with bind().
    ///
    /// @param name the identifier to check.
    /// @returns true iff name is bound in the current scope.
    pub fn isBound(&self, name: &str) -> bool {
        self.d_implementation.borrow().isBound(name)
    }

    /// Check whether a name is bound to a type (or type constructor).
    ///
    /// @param name the identifier to check.
    /// @returns true iff name is bound to a type in the current scope.
    pub fn isBoundType(&self, name: &str) -> bool {
        self.d_implementation.borrow().isBoundType(name)
    }

    /// Lookup a bound expression.
    ///
    /// @param name the identifier to lookup
    /// @returns the unique expression bound to <code>name</code> in the current
    /// scope.
    /// It returns the null expression if there is not a unique expression bound to
    /// <code>name</code> in the current scope (i.e. if there is not exactly one).
    pub fn lookup(&self, name: &str) -> Term {
        self.d_implementation.borrow().lookup(name)
    }

    /// Lookup a bound type.
    ///
    /// @param name the type identifier to lookup
    /// @returns the type bound to <code>name</code> in the current scope.
    pub fn lookupType(&self, name: &str) -> Sort {
        self.d_implementation.borrow().lookupType(name)
    }

    /// Lookup a bound parameterized type.
    ///
    /// @param name the type-constructor identifier to lookup
    /// @param params the types to use to parameterize the type
    /// @returns the type bound to <code>name(<i>params</i>)</code> in
    /// the current scope.
    pub fn lookupType_params(&self, name: &str, params: &[Sort]) -> Sort {
        self.d_implementation
            .borrow()
            .lookupType_params(name, params)
    }

    /// Lookup the arity of a bound parameterized type.
    pub fn lookupArity(&self, name: &str) -> usize {
        self.d_implementation.borrow().lookupArity(name)
    }

    /// Pop a scope level, deletes all bindings since the last call to pushScope,
    /// and decreases the level by 1.
    ///
    /// @throws ScopeException if the scope level is 0.
    pub fn popScope(&self) {
        self.d_implementation.borrow().popScope()
    }

    /// Push a scope level and increase the scope level by 1.
    pub fn pushScope(&self) {
        self.d_implementation.borrow().pushScope()
    }

    /// Get the current level of this symbol table.
    pub fn getLevel(&self) -> usize {
        self.d_implementation.borrow().getLevel()
    }

    /// Reset everything.
    pub fn reset(&self) {
        // cvc5 destroys the implementation and constructs it again in place;
        // here the new one is made before the old one is dropped, which
        // changes nothing, as making one makes no term.
        **self.d_implementation.borrow_mut() = Implementation::new();
    }

    /// Reset assertions.
    pub fn resetAssertions(&self) {
        self.d_implementation.borrow().resetAssertions()
    }
}

impl Default for SymbolTable {
    fn default() -> Self {
        Self::new()
    }
}
