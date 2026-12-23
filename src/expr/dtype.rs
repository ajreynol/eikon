//! Port of src/expr/dtype.{h,cpp}.
//!
//! A class representing a datatype definition.
//!
//! eikon: the NodeManager owns the DTypes of its datatype types as `Rc`s,
//! and `TypeNode::getDType`, `NodeManager::getDTypeFor` and `datatypeOf`
//! return a clone of one where cvc5 returns `const DType&`. A DType's
//! constructors are `Rc<DTypeConstructor>`s where cvc5 has
//! `std::shared_ptr`s, shared between copies of the DType as in cvc5. What
//! cvc5 sets through a pointer or a `const_cast` (its constructors, the sygus
//! and tuple flags, what resolution sets) and its `mutable` caches are in
//! `Cell`s and `RefCell`s, so its methods take `&self` (docs/porting.md,
//! "Conventions to confirm"). `operator[]` returns the constructor's `Rc`,
//! as the method `index`, and `getConstructors` lends the vector. Its friends
//! DTypeConstructor and NodeManager reach its private methods, which are
//! `pub(crate)`. The constructor with parameters is `new_params`, and
//! `getTypeNode(params)` is `getTypeNode_params`. Trace output is not
//! ported.
//!
//! In `getAlienSubfieldTypes`, cvc5 iterates over `types` while the
//! recursive calls insert into it; eikon iterates over the types it had
//! when the loop started. Each recursive call ends with the same loop over
//! everything it added, and only adds, so the set reached is the same.
//!
//! Not ported, because safe mode excludes nullables and codatatypes
//! (docs/porting.md, "Safe mode decides the scope"): `setNullable`,
//! `isNullable` and `d_isNullable`; `isCodatatype`, `d_isCo` and the
//! constructors' parameter `isCo`, so that a datatype here is never a
//! codatatype, and `computeWellFounded` finds a datatype it is processing
//! not well founded. cvc5 makes a codatatype only for `declare-codatatypes`
//! and the API, and safe mode lets some inputs with one through
//! (docs/cvc5-changes.md, "Codatatypes get past safe mode").
//!
//! The overloads that take no type, and use the datatype's own type
//! (`d_self`), have the suffix `_self`: `getCardinality_self()` is cvc5's
//! `getCardinality()`, beside `getCardinality(t)`, which the type properties
//! call. Likewise `getCardinalityClass_self`, `isFinite_self` and
//! `isRecursiveSingleton_self`.
//!
//! Since no datatype is a codatatype (above), no datatype is a recursive
//! singleton, which cvc5 computes only for codatatypes: `isRecursiveSingleton`
//! returns false, and what only a recursive singleton reaches is not ported
//! (`getNumRecursiveSingletonArgTypes`, `getRecursiveSingletonArgType`,
//! `computeCardinalityRecSingleton`, the caches `d_cardRecSingleton` and
//! `d_cardUAssume`, and the cases of a recursive singleton in
//! `computeCardinality` and `getCardinalityClass`).
//!
//! `std::hash<DType>` is `DTypeHashFunction::hash`, which hashes the name
//! with Rust's default hasher where cvc5 uses the C++ standard library's
//! `std::hash<std::string>`, as nothing depends on the value.

use std::cell::{Cell, Ref, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use crate::base::ostream::{StreamOut, ostream, stringstream};
use crate::expr;
use crate::expr::dtype_cons::DTypeConstructor;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::expr::sort_to_term::SortToTerm;
use crate::expr::type_matcher::TypeMatcher;
use crate::expr::type_node::TypeNode;
use crate::include::cvc5::cvc5_skolem_id::SkolemId;
use crate::util::cardinality::Cardinality;
use crate::util::cardinality_class::{
    CardinalityClass, isCardinalityClassFinite, maxCardinalityClass,
};
use crate::util::hash::HashSet;
use crate::util::rational::Rational;
use crate::{Assert, Unhandled, attribute};

// ----------------------- datatype attributes

pub struct DTypeIndexTag;
attribute!(
    /// Attribute for the index of an expression within a datatype, which is either:
    /// (1) If the expression is a constructor, then its index refers to its
    /// placement in the constructor list of the datatype that owns it, (2) If the
    /// expression is a selector, then its index refers to its placement in the
    /// argument list of the constructor that owns it.
    pub DTypeIndexAttr = Attribute<DTypeIndexTag, usize>
);

pub struct DTypeConsIndexTag;
attribute!(
    /// Attribute for the constructor index of a selector. This indicates the index
    /// (DTypeIndexAttr) of the constructor that owns this selector.
    pub DTypeConsIndexAttr = Attribute<DTypeConsIndexTag, usize>
);

// ----------------------- end datatype attributes

/// The Node-level representation of an inductive datatype, which currently
/// resides within the Expr-level Datatype class (expr/datatype.h).
///
/// Notice that this class is a specification for a datatype, and is not
/// itself a type. The type that this specification corresponds to can be
/// retrieved (after resolution as described in the following) via getTypeNode.
///
/// This is far more complicated than it first seems.  Consider this
/// datatype definition:
///
///   DATATYPE nat =
///     succ(pred: nat)
///   | zero
///   END;
///
/// You cannot define "nat" until you have a Type for it, but you
/// cannot have a Type for it until you fill in the type of the "pred"
/// selector, which needs the Type.  So we have a chicken-and-egg
/// problem.  It's even more complicated when we have mutual recursion
/// between datatypes, since the CVC presentation language does not
/// require forward-declarations.  Here, we define trees of lists that
/// contain trees of lists (etc):
///
///   DATATYPE
///     tree = node(left: tree, right: tree) | leaf(list),
///     list = cons(car: tree, cdr: list) | nil
///   END;
///
/// We build DType objects to describe "tree" and "list", and their constructors
/// and constructor arguments, but leave any unknown types (including
/// self-references) in an "unresolved" state.  After parsing the whole DATATYPE
/// block, we create a TypeNode through ExprManager::mkMutualDatatypeTypes().
/// The ExprManager creates a Type for each, but before "releasing" this type
/// into the wild, it does a round of in-place "resolution" on each DType by
/// calling DType::resolve() with a map of string -> TypeNode to
/// allow the datatype to construct the necessary testers and selectors.
///
/// An additional point to make is that we want to ease the burden on
/// both the parser AND the users of the cvc5 API, so this class takes
/// on the task of generating its own selectors and testers, for
/// instance.  That means that, after reifying the DType with the
/// NodeManager, the parser needs to go through the (now-resolved)
/// DType and request the constructor, selector, and tester terms.
/// See src/parser/parser.cpp for how this is done.  For API usage
/// ideas, see test/unit/util/datatype_black.h.
///
/// DTypes may also be defined parametrically, such as this example:
///
///  DATATYPE
///    list[T] = cons(car : T, cdr : list[T]) | null,
///    tree = node(children : list[tree]) | leaf
///  END;
///
/// Here, the definition of the parametric datatype list, where T is a type
/// variable. In other words, this defines a family of types list[C] where C is
/// any concrete type.  DTypes can be parameterized over multiple type variables
/// using the syntax sym[ T1, ..., Tn ] = ...,
#[derive(Clone)]
pub struct DType {
    /// name of this datatype
    d_name: std::string::String,
    /// the type parameters of this datatype (if this is a parametric datatype)
    d_params: Vec<TypeNode>,
    /// whether the datatype is a tuple
    d_isTuple: Cell<bool>,
    /// whether the datatype is a record
    d_isRecord: Cell<bool>,
    /// the constructors of this datatype
    d_constructors: RefCell<Vec<Rc<DTypeConstructor>>>,
    /// whether this datatype has been resolved
    d_resolved: Cell<bool>,
    /// self type
    d_self: RefCell<TypeNode>,
    /// cache for involves external type
    d_involvesExt: Cell<bool>,
    /// cache for involves uninterpreted type
    d_involvesUt: Cell<bool>,
    /// the builtin type that this sygus type encodes
    d_sygusType: RefCell<TypeNode>,
    /// the variable list for the sygus function to synthesize
    d_sygusBvl: RefCell<Node>,
    /// whether all constants are allowed as solutions
    d_sygusAllowConst: Cell<bool>,
    /// whether all terms are allowed as solutions
    d_sygusAllowAll: Cell<bool>,
    /// Cache of whether this datatype is well-founded, where 0 means we have
    /// not computed this information, 1 means it is well-founded, -1 means it is
    /// not.
    d_wellFounded: Cell<i32>,
    /// Cache of whether this datatype has nested recursion, where 0 means we have
    /// not computed this information, 1 means it has nested recursion, -1 means it
    /// does not.
    d_nestedRecursion: Cell<i32>,
    /// cache for whether this datatype is regular
    d_regular: Cell<i32>,
    /// cache of ground term for this datatype
    d_groundTerm: RefCell<BTreeMap<TypeNode, Node>>,
    /// cache of ground values for this datatype
    d_groundValue: RefCell<BTreeMap<TypeNode, Node>>,
    /// cache of shared selectors for this datatype
    d_sharedSel: RefCell<BTreeMap<TypeNode, BTreeMap<TypeNode, BTreeMap<u32, Node>>>>,
    ///  A cache for getCardinalityClass.
    d_cardClass: RefCell<BTreeMap<TypeNode, CardinalityClass>>,
    /// cache for the cardinality of instances of this datatype
    d_card: RefCell<BTreeMap<TypeNode, Cardinality>>,
}

impl DType {
    /// Create a new DType of the given name.
    pub fn new(name: impl Into<std::string::String>) -> DType {
        DType::new_params(name, &[])
    }

    /// Create a new DType of the given name, with the given
    /// parameterization.
    pub fn new_params(name: impl Into<std::string::String>, params: &[TypeNode]) -> DType {
        DType {
            d_name: name.into(),
            d_params: params.to_vec(),
            d_isTuple: Cell::new(false),
            d_isRecord: Cell::new(false),
            d_constructors: RefCell::new(Vec::new()),
            d_resolved: Cell::new(false),
            d_self: RefCell::new(TypeNode::null()),
            d_involvesExt: Cell::new(false),
            d_involvesUt: Cell::new(false),
            d_sygusType: RefCell::new(TypeNode::null()),
            d_sygusBvl: RefCell::new(Node::null()),
            d_sygusAllowConst: Cell::new(false),
            d_sygusAllowAll: Cell::new(false),
            d_wellFounded: Cell::new(0),
            d_nestedRecursion: Cell::new(0),
            d_regular: Cell::new(0),
            d_groundTerm: RefCell::new(BTreeMap::new()),
            d_groundValue: RefCell::new(BTreeMap::new()),
            d_sharedSel: RefCell::new(BTreeMap::new()),
            d_cardClass: RefCell::new(BTreeMap::new()),
            d_card: RefCell::new(BTreeMap::new()),
        }
    }

    /// Get the name of this DType.
    pub fn getName(&self) -> std::string::String {
        self.d_name.clone()
    }

    /// Get the number of constructors (so far) for this DType.
    pub fn getNumConstructors(&self) -> usize {
        self.d_constructors.borrow().len()
    }

    /// Is this datatype parametric?
    pub fn isParametric(&self) -> bool {
        !self.d_params.is_empty()
    }

    /// Get the number of type parameters
    pub fn getNumParameters(&self) -> usize {
        self.d_params.len()
    }

    /// Get parameter
    pub fn getParameter(&self, i: usize) -> TypeNode {
        Assert!(self.isParametric());
        Assert!(i < self.d_params.len());
        self.d_params[i].clone()
    }

    /// Get parameters
    pub fn getParameters(&self) -> Vec<TypeNode> {
        Assert!(self.isParametric());
        self.d_params.clone()
    }

    /// is this a sygus datatype?
    pub fn isSygus(&self) -> bool {
        !self.d_sygusType.borrow().isNull()
    }

    /// is this a tuple datatype?
    pub fn isTuple(&self) -> bool {
        self.d_isTuple.get()
    }

    /// is this a record datatype?
    pub fn isRecord(&self) -> bool {
        self.d_isRecord.get()
    }

    /// Return true iff this DType has already been resolved.
    pub fn isResolved(&self) -> bool {
        self.d_resolved.get()
    }

    /// Get the datatype of a constructor, selector, or tester operator.
    pub fn datatypeOf(item: &TNode) -> Rc<DType> {
        let t = item.getType(None);
        match t.getKind() {
            Kind::CONSTRUCTOR_TYPE => t.index(t.getNumChildren() - 1).getDType(),
            Kind::SELECTOR_TYPE | Kind::TESTER_TYPE | Kind::UPDATER_TYPE => t.index(0).getDType(),
            _ => Unhandled!("arg must be a datatype constructor, selector, or tester"),
        }
    }

    /// Get the index of a constructor or tester in its datatype, or the
    /// index of a selector in its constructor.  (Zero is always the
    /// first index.)
    pub fn indexOf(item: &TNode) -> usize {
        Assert!(
            item.getType(None).isDatatypeConstructor()
                || item.getType(None).isDatatypeTester()
                || item.getType(None).isDatatypeSelector()
                || item.getType(None).isDatatypeUpdater()
        );
        Self::indexOfInternal(item)
    }

    /// Same as above, but without checks. These methods should be used by
    /// internal (Node-level) code.
    pub fn indexOfInternal(item: &TNode) -> usize {
        if item.getKind() == Kind::APPLY_TYPE_ASCRIPTION {
            return Self::indexOf(&item[0]);
        }
        Assert!(item.hasAttribute(DTypeIndexAttr));
        item.getAttribute(DTypeIndexAttr)
    }

    /// Get the index of constructor corresponding to selector.  (Zero is
    /// always the first index.)
    pub fn cindexOf(item: &TNode) -> usize {
        Assert!(item.getType(None).isDatatypeSelector() || item.getType(None).isDatatypeUpdater());
        Self::cindexOfInternal(item)
    }

    /// Same as above, but without checks.
    pub fn cindexOfInternal(item: &TNode) -> usize {
        if item.getKind() == Kind::APPLY_TYPE_ASCRIPTION {
            return Self::cindexOf(&item[0]);
        }
        Assert!(item.hasAttribute(DTypeConsIndexAttr));
        item.getAttribute(DTypeConsIndexAttr)
    }

    /// Collect unresolved datatype types. This is called by NodeManager when
    /// constructing datatypes from datatype declarations. This adds all
    /// unresolved datatype types to unresTypes, which are then considered
    /// when constructing the datatype (for details, see
    /// NodeManager::mkMutualDatatypeTypesInternal).
    pub(crate) fn collectUnresolvedDatatypeTypes(&self, unresTypes: &mut BTreeSet<TypeNode>) {
        // Scan the arguments of all constructors and collect their types. To be
        // robust to datatypes with nested recursion, we collect the *component*
        // types of all subfield types and store them in csfTypes. In other words, we
        // search for unresolved datatypes that occur possibly as parameters to
        // other parametric types.
        let mut csfTypes: HashSet<TypeNode> = HashSet::default();
        for ctor in self.d_constructors.borrow().iter() {
            for i in 0..ctor.getNumArgs() {
                let sel = ctor.index(i).d_selector.borrow().clone();
                if sel.isNull() {
                    // we currently permit null selector for representing self selectors,
                    // skip these.
                    continue;
                }
                // The selector has *not* been initialized to a variable of selector type,
                // which is done during resolve. Instead, we get the raw type of sel
                // and compute its component types.
                expr::getComponentTypes(&sel.getType(None), &mut csfTypes);
            }
        }
        // Now, process each component type
        for arg in &csfTypes {
            if arg.isUnresolvedDatatype() {
                // it is an unresolved datatype
                unresTypes.insert(arg.clone());
            } else if arg.isInstantiatedUninterpretedSort() {
                // it might be an instantiated sort constructor corresponding to a
                // unresolved parametric datatype, in which case we extract its operator
                let argc = arg.getUninterpretedSortConstructor();
                if argc.isUnresolvedDatatype() {
                    unresTypes.insert(argc);
                }
            }
        }
    }

    /// DTypes refer to themselves, recursively, and we have a
    /// chicken-and-egg problem.  The TypeNode around the DType
    /// cannot exist until the DType is finalized, and the DType
    /// cannot refer to the TypeNode representing itself until it
    /// exists.  resolve() is called by the NodeManager when a type is
    /// ultimately requested of the DType specification (that is, when
    /// NodeManager::mkTypeNode() or NodeManager::mkMutualTypeNodes()
    /// is called).  Has the effect of freezing the object, too; that is,
    /// addConstructor() will fail after a call to resolve().
    ///
    /// The basic goal of resolution is to assign constructors, selectors,
    /// and testers.  To do this, any UnresolvedType/SelfType references
    /// must be cleared up.  This is the purpose of the "resolutions" map;
    /// it includes any mutually-recursive datatypes that are currently
    /// under resolution.  The four vectors come in two pairs (so, really
    /// they are two maps).  placeholders->replacements give type variables
    /// that should be resolved in the case of parametric datatypes.
    ///
    /// @param em the NodeManager at play
    /// @param resolutions a map of strings to TypeNodes currently under
    /// resolution
    /// @param placeholders the types in these DTypes under resolution that must
    /// be replaced
    /// @param replacements the corresponding replacements
    /// @param paramTypes the sort constructors in these DTypes under resolution
    /// that must be replaced
    /// @param paramReplacements the corresponding (parametric) TypeNodes
    pub(crate) fn resolve(
        &self,
        resolutions: &BTreeMap<std::string::String, TypeNode>,
        placeholders: &[TypeNode],
        replacements: &[TypeNode],
        paramTypes: &[TypeNode],
        paramReplacements: &[TypeNode],
    ) -> bool {
        Assert!(!self.d_resolved.get());
        Assert!(resolutions.contains_key(&self.d_name));
        Assert!(placeholders.len() == replacements.len());
        Assert!(paramTypes.len() == paramReplacements.len());
        Assert!(self.getNumConstructors() > 0);
        let self_ = resolutions[&self.d_name].clone();
        Assert!(std::ptr::eq(&*self_.getDType(), self));
        self.d_resolved.set(true);
        let d_constructors: Vec<Rc<DTypeConstructor>> = self.d_constructors.borrow().clone();
        for (index, ctor) in d_constructors.into_iter().enumerate() {
            if !ctor.resolve(
                &self_,
                resolutions,
                placeholders,
                replacements,
                paramTypes,
                paramReplacements,
                index,
            ) {
                return false;
            }
            ctor.d_constructor
                .borrow()
                .setAttribute(DTypeIndexAttr, index);
            ctor.d_tester.borrow().setAttribute(DTypeIndexAttr, index);
            Assert!(ctor.isResolved());
        }
        let old = self.d_self.replace(self_);
        drop(old);

        self.d_involvesExt.set(false);
        self.d_involvesUt.set(false);
        for ctor in self.d_constructors.borrow().iter() {
            if ctor.involvesExternalType() {
                self.d_involvesExt.set(true);
            }
            if ctor.involvesUninterpretedType() {
                self.d_involvesUt.set(true);
            }
        }

        if self.isSygus() {
            // all datatype constructors should be sygus and have sygus operators whose
            // free variables are subsets of sygus bound var list.
            let mut svs: HashSet<Node> = HashSet::default();
            let d_sygusBvl = self.d_sygusBvl.borrow().clone();
            for sv in &d_sygusBvl {
                svs.insert(Node::from(sv));
            }
            let ncons = self.d_constructors.borrow().len();
            for i in 0..ncons {
                let sop = self.d_constructors.borrow()[i].getSygusOp();
                Assert!(
                    !sop.isNull(),
                    "Sygus datatype contains a non-sygus constructor"
                );
                let mut fvs: HashSet<Node> = HashSet::default();
                expr::getFreeVariables(&sop, &mut fvs);
                for v in &fvs {
                    if !svs.contains(v) {
                        // return false, indicating we should abort, since this datatype is
                        // not well formed.
                        return false;
                    }
                }
            }
        }
        true
    }

    /// Add a constructor to this DType.
    ///
    /// Notice that constructor names need not
    /// be unique; they are for convenience and pretty-printing only.
    pub fn addConstructor(&self, c: Rc<DTypeConstructor>) {
        Assert!(!self.d_resolved.get());
        self.d_constructors.borrow_mut().push(c);
    }

    /// add sygus constructor
    ///
    /// This adds a sygus constructor to this datatype, where
    /// this datatype should be currently unresolved. Note this method is
    /// syntactic sugar for adding a normal constructor and setting it to be a
    /// sygus constructor, and following a naming convention that avoids
    /// constructors with the same name.
    ///
    /// @param op : the builtin operator, constant, or variable that this
    /// constructor encodes
    /// @param cname the name of the constructor (for printing only)
    /// @param cargs the arguments of the constructor.
    /// It should be the case that cargs are sygus datatypes that
    /// encode the arguments of op. For example, a sygus constructor
    /// with op = ADD should be such that cargs.size()>=2 and
    /// the sygus type of cargs[i] is Real/Int for each i.
    /// @param weight denotes the value added by the constructor when computing the
    /// size of datatype terms. Passing a value < 0 denotes the default weight for
    /// the constructor, which is 0 for nullary constructors and 1 for non-nullary
    /// constructors.
    pub fn addSygusConstructor(
        &self,
        op: &Node,
        cname: &str,
        cargs: &[TypeNode],
        weight: Option<i32>,
    ) {
        let weight = weight.unwrap_or(-1);
        // avoid name clashes
        let name = format!("{}_{}_{}", self.getName(), self.getNumConstructors(), cname);
        let cweight: u32 = if weight >= 0 {
            weight as u32
        } else if cargs.is_empty() {
            0
        } else {
            1
        };
        let c = Rc::new(DTypeConstructor::new(name.clone(), Some(cweight)));
        c.setSygus(op);
        for (j, carg) in cargs.iter().enumerate() {
            let sname = format!("{}_{}", name, j);
            c.addArg(sname, carg);
        }
        self.addConstructor(c);
    }

    /// set sygus
    ///
    /// This marks this datatype as a sygus datatype.
    /// A sygus datatype is one that represents terms of type st
    /// via a deep embedding described in Section 4 of
    /// Reynolds et al. CAV 2015. We say that this sygus datatype
    /// "encodes" its sygus type st in the following.
    ///
    /// st : the type this datatype encodes (this can be Int, Bool, etc.),
    /// bvl : the list of arguments for the synth-fun
    /// allow_const : whether all constants are (implicitly) allowed by the
    /// datatype
    /// allow_all : whether all terms are (implicitly) allowed by the datatype
    ///
    /// Notice that allow_const/allow_all do not reflect the constructors
    /// for this datatype, and instead are used solely for relaxing constraints
    /// when doing solution reconstruction (Figure 5 of Reynolds et al.
    /// CAV 2015).
    pub fn setSygus(&self, st: &TypeNode, bvl: &Node, allowConst: bool, allowAll: bool) {
        Assert!(!self.d_resolved.get());
        // We can be in a case where the only rule specified was
        // (Constant T), in which case we have not yet added a constructor. We
        // ensure an arbitrary constant is added in this case. We additionally
        // add a constant if the grammar has only non-nullary constructors, since this
        // ensures the datatype is well-founded (see 3423).
        // Notice we only want to do this for sygus datatypes that are user-provided.
        // At the moment, the condition !allow_all implies the grammar is
        // user-provided and hence may require a default constant.
        // For the SyGuS API, we could consider requiring the user to explicitly add
        // the "any constant" constructor with a call instead of passing a flag. This
        // would make the block of code unnecessary.
        if allowConst && !allowAll {
            // if I don't already have a constant (0-ary constructor)
            let mut hasConstant = false;
            for i in 0..self.getNumConstructors() {
                if self.index(i).getNumArgs() == 0 {
                    hasConstant = true;
                    break;
                }
            }
            if !hasConstant {
                // add an arbitrary one
                let op = NodeManager::mkGroundTerm(st);
                // use same naming convention as SygusDatatype
                let mut ss = stringstream::new();
                crate::stream!(
                    &mut ss,
                    self.getName(),
                    "_",
                    self.getNumConstructors(),
                    "_",
                    op
                );
                // it has zero weight
                let c = Rc::new(DTypeConstructor::new(ss.str(), Some(0)));
                c.setSygus(&op);
                self.addConstructor(c);
            }
        }

        let old = self.d_sygusType.replace(st.clone());
        drop(old);
        let old = self.d_sygusBvl.replace(bvl.clone());
        drop(old);
        self.d_sygusAllowConst.set(allowConst || allowAll);
        self.d_sygusAllowAll.set(allowAll);
    }

    /// set that this datatype is a tuple
    pub fn setTuple(&self) {
        Assert!(!self.d_resolved.get());
        self.d_isTuple.set(true);
    }

    /// set that this datatype is a record
    pub fn setRecord(&self) {
        Assert!(!self.d_resolved.get());
        self.d_isRecord.set(true);
    }

    /// Return the cardinality of this datatype.
    /// The DType must be resolved.
    /// The version of this method that takes type t is required
    /// for parametric datatypes, where t is an instantiated
    /// parametric datatype type whose datatype is this class.
    pub fn getCardinality(&self, t: &TypeNode) -> Cardinality {
        Assert!(self.isResolved());
        Assert!(t.isDatatype() && t.getDType().getTypeNode() == *self.d_self.borrow());
        let mut processing: Vec<TypeNode> = Vec::new();
        let mut minRecIndex = usize::MAX;
        self.computeCardinality(t, &mut processing, &mut minRecIndex)
    }

    pub fn getCardinality_self(&self) -> Cardinality {
        Assert!(!self.isParametric());
        let d_self = self.d_self.borrow().clone();
        self.getCardinality(&d_self)
    }

    /// Compute the cardinality of t, which is an instance of this datatype.
    /// The vector processing contains the types whose cardinality we are
    /// currently computing, which is used to detect recursion. If a type in
    /// processing is encountered, minRecIndex is updated to the minimum of
    /// its index and its current value.
    pub(crate) fn computeCardinality(
        &self,
        t: &TypeNode,
        processing: &mut Vec<TypeNode>,
        minRecIndex: &mut usize,
    ) -> Cardinality {
        Assert!(self.isResolved());
        Assert!(t.isDatatype() && t.getDType().getTypeNode() == *self.d_self.borrow());
        if let Some(itc) = self.d_card.borrow().get(t) {
            return itc.clone();
        }
        // We check for recursion based on the (instantiated) type t, not on this
        // datatype, since e.g. (Option (Option Bool)) is not recursive.
        if let Some(index) = processing.iter().position(|p| p == t) {
            *minRecIndex = (*minRecIndex).min(index);
            return Cardinality::INTEGERS;
        }
        let index = processing.len();
        processing.push(t.clone());
        let mut cminRecIndex = usize::MAX;
        let mut c = Cardinality::new(0);
        let d_constructors: Vec<Rc<DTypeConstructor>> = self.d_constructors.borrow().clone();
        for ctor in d_constructors {
            c += &ctor.computeCardinality(t, processing, &mut cminRecIndex);
        }
        processing.pop();
        if cminRecIndex >= index {
            // The computation did not depend on a type we are still processing,
            // other than t itself, hence c is the cardinality of t and can be cached.
            self.d_card
                .borrow_mut()
                .entry(t.clone())
                .or_insert_with(|| c.clone());
        } else {
            // Otherwise, c may be incomplete, e.g. for A = a(B) | d(Array Real Real)
            // and B = b(A), computing B within A does not consider the second
            // constructor of A.
            *minRecIndex = (*minRecIndex).min(cminRecIndex);
        }
        c
    }

    /// is recursive singleton
    /// Return true iff this datatype is a recursive singleton
    /// (a recursive singleton is a recursive datatype with only
    /// one infinite value). For details, see Reynolds et al. CADE 2015.
    /// The versions of these methods that takes type t is required
    /// for parametric datatypes, where t is an instantiated
    /// parametric datatype type whose datatype is this class.
    pub fn isRecursiveSingleton(&self, t: &TypeNode) -> bool {
        Assert!(self.isResolved());
        Assert!(t.isDatatype() && t.getDType().getTypeNode() == *self.d_self.borrow());
        // eikon: cvc5 computes this only for a codatatype; for any other
        // datatype it caches -1 in d_cardRecSingleton and returns false
        // (above).
        false
    }

    pub fn isRecursiveSingleton_self(&self) -> bool {
        Assert!(!self.isParametric());
        let d_self = self.d_self.borrow().clone();
        self.isRecursiveSingleton(&d_self)
    }

    /// Return the cardinality class of the datatype. The
    /// DType must be resolved or an assertion is violated.
    /// The version of this method that takes type t is required
    /// for parametric datatypes, where t is an instantiated
    /// parametric datatype type whose datatype is this class.
    pub fn getCardinalityClass(&self, t: &TypeNode) -> CardinalityClass {
        Assert!(self.isResolved());
        Assert!(t.isDatatype() && t.getDType().getTypeNode() == *self.d_self.borrow());

        // is this already in the cache ?
        if let Some(it) = self.d_cardClass.borrow().get(t) {
            return *it;
        }
        // it is the max cardinality class of a constructor, with base case ONE
        // if we have one constructor and FINITE otherwise.
        let mut c = if self.d_constructors.borrow().len() == 1 {
            CardinalityClass::ONE
        } else {
            CardinalityClass::FINITE
        };
        let d_constructors: Vec<Rc<DTypeConstructor>> = self.d_constructors.borrow().clone();
        for ctor in d_constructors {
            let cc = ctor.getCardinalityClass(t);
            c = maxCardinalityClass(c, cc);
        }
        self.d_cardClass.borrow_mut().insert(t.clone(), c);
        c
    }

    pub fn getCardinalityClass_self(&self) -> CardinalityClass {
        Assert!(self.isResolved() && !self.isParametric());
        let d_self = self.d_self.borrow().clone();
        self.getCardinalityClass(&d_self)
    }

    /// Return true iff this DType has finite cardinality. If the
    /// datatype is not well-founded, this method returns false. The
    /// DType must be resolved or an assertion is violated.
    /// The version of this method that takes type t is required
    /// for parametric datatypes, where t is an instantiated
    /// parametric datatype type whose datatype is this class.
    /// @param t The (instantiated) datatype type we are computing finiteness for
    /// @param fmfEnabled Whether finite model finding is enabled
    /// @return true if finite model finding is enabled
    pub fn isFinite(&self, t: &TypeNode, fmfEnabled: Option<bool>) -> bool {
        isCardinalityClassFinite(self.getCardinalityClass(t), fmfEnabled.unwrap_or(false))
    }

    pub fn isFinite_self(&self, fmfEnabled: Option<bool>) -> bool {
        let d_self = self.d_self.borrow().clone();
        self.isFinite(&d_self, fmfEnabled)
    }

    /// is well-founded
    ///
    /// Return true iff this datatype is well-founded (there exist finite
    /// values of this type). This datatype must be resolved or an assertion is
    /// violated.
    pub fn isWellFounded(&self) -> bool {
        Assert!(self.isResolved());
        if self.d_wellFounded.get() != 0 {
            // already computed
            return self.d_wellFounded.get() == 1;
        }
        let mut processing: Vec<TypeNode> = Vec::new();
        if !self.computeWellFounded(&mut processing) {
            // not well-founded since no ground term can be constructed
            self.d_wellFounded.set(-1);
            return false;
        }
        self.d_wellFounded.set(1);
        true
    }

    /// compute whether this datatype is well-founded
    pub(crate) fn computeWellFounded(&self, processing: &mut Vec<TypeNode>) -> bool {
        Assert!(self.isResolved());
        let d_self = self.d_self.borrow().clone();
        if processing.contains(&d_self) {
            // eikon: cvc5 returns d_isCo, which is false (no codatatypes)
            return false;
        }
        processing.push(d_self);
        let d_constructors: Vec<Rc<DTypeConstructor>> = self.d_constructors.borrow().clone();
        for ctor in d_constructors {
            if ctor.computeWellFounded(processing) {
                processing.pop();
                return true;
            }
        }
        processing.pop();
        false
    }

    /// Construct and return a ground term of this DType.  The
    /// DType must be both resolved and well-founded, or else an
    /// exception is thrown.
    /// This method takes a type t, which is a datatype type whose
    /// datatype is this class, which may be an instantiated datatype
    /// type if this datatype is parametric.
    pub fn mkGroundTerm(&self, t: &TypeNode) -> Node {
        Assert!(self.isResolved());
        self.mkGroundTermInternal(t, false)
    }

    /// Make ground value
    /// Same as above, but constructs a constant value instead of a ground term.
    /// These two notions typically coincide. However, for uninterpreted sorts,
    /// they do not: mkGroundTerm returns a fresh variable whereas mkValue returns
    /// an uninterpreted constant. The motivation for mkGroundTerm is that
    /// unintepreted constants should never appear in lemmas. The motivation for
    /// mkGroundValue is for things like type enumeration and model construction.
    pub fn mkGroundValue(&self, t: &TypeNode) -> Node {
        Assert!(self.isResolved());
        self.mkGroundTermInternal(t, true)
    }

    /// Helper for mkGroundTerm and mkGroundValue above.
    fn mkGroundTermInternal(&self, t: &TypeNode, isValue: bool) -> Node {
        // is this already in the cache ?
        let cache = if isValue {
            &self.d_groundValue
        } else {
            &self.d_groundTerm
        };
        if let Some(it) = cache.borrow().get(t) {
            return it.clone();
        }
        let mut processing: Vec<TypeNode> = Vec::new();
        let groundTerm = self.computeGroundTerm(t, &mut processing, isValue);
        if !groundTerm.isNull() {
            // we found a ground-term-constructing constructor!
            cache.borrow_mut().insert(t.clone(), groundTerm.clone());
        }
        // if ground term is null, we are not well-founded
        groundTerm
    }

    /// This method is used to get alien subfield types of this datatype.
    ///
    /// A subfield type T of a datatype type D is a type such that a value of
    /// type T may appear as a subterm of a value of type D.
    ///
    /// An *alien* subfield type T of a datatype type D is a type such that a
    /// value v of type T may appear as a subterm of a value of D, and moreover
    /// v occurs as a strict subterm of a non-datatype term in that value.
    ///
    /// For example, the alien subfield types of T in:
    ///   T -> Emp | Container(s : (Set List))
    ///   List -> nil | cons( head : Int, tail: List)
    /// are { List, Int }. Notice that Int is an alien subfield type since it
    /// appears as a subfield type of List, and List is an alien subfield type
    /// of T. In other words, Int is an alien subfield type due to the above
    /// definition due to the term (Container (singleton (cons 0 nil))), where
    /// 0 occurs as a subterm of (singleton (cons 0 nil)). The non-strict
    /// subfield types of T in this example are { (Set List) }.
    ///
    /// For example, the alien subfield types of T in:
    ///   T -> Emp | Container(s : List)
    ///   List -> nil | cons( head : (Set T), tail: List)
    /// are { T, List, (Set T) }. Notice that T is an alien subfield type of itself
    /// since List is a subfield type of T and T is an alien subfield type of List.
    /// Furthermore, List and (Set T) are also alien subfield types of T since
    /// List is a subfield type of T and T is an alien subfield type of itself.
    ///
    /// For example, the alien subfield types of T in:
    ///   T -> Emp | Container(s : (Array Int T))
    /// are { T, Int }, where we assume that values of (Array U1 U2) are
    /// constructed from values of U1 and U2, for all types U1, U2. The non-strict
    /// subfield types of T in this example are { (Array Int T) }.
    ///
    /// @param types The set of types to append the alien subfield types to,
    /// @param processed The datatypes (cached using d_self) we have processed. If
    /// the range of this map is true, we have processed the datatype with
    /// isAlienPos = true.
    /// @param isAlienPos Whether we are in an alien subfield type position. This
    /// flag is true if we have traversed beneath a non-datatype type constructor.
    fn getAlienSubfieldTypes(
        &self,
        types: &mut HashSet<TypeNode>,
        processed: &mut BTreeMap<TypeNode, bool>,
        isAlienPos: bool,
    ) {
        let d_self = self.d_self.borrow().clone();
        if let Some(&it) = processed.get(&d_self)
            && (it || (!isAlienPos && !it))
        {
            // already processed as an alien subfield type, or already processed
            // as a non-alien subfield type and isAlienPos is false.
            return;
        }
        processed.insert(d_self, isAlienPos);
        let d_constructors: Vec<Rc<DTypeConstructor>> = self.d_constructors.borrow().clone();
        for ctor in d_constructors {
            for j in 0..ctor.getNumArgs() {
                let tn = ctor.getArgType(j);
                if tn.isDatatype() {
                    // special case for datatypes, we must recurse to collect subfield types
                    if !isAlienPos {
                        // since we aren't adding it to types below, we add its alien
                        // subfield types here.
                        let dt = tn.getDType();
                        dt.getAlienSubfieldTypes(types, processed, false);
                    }
                    if tn.isParametricDatatype() && !isAlienPos {
                        // (instantiated) parametric datatypes have an AST structure:
                        //  (PARAMETRIC_DATATYPE D T1 ... Tn)
                        // where D is the uninstantiated datatype type.  We should not view D
                        // as an alien subfield type of tn. Thus, we need a special case here
                        // which ignores the first child, when isAlienPos is false.
                        for i in 1..tn.getNumChildren() {
                            expr::getComponentTypes(&tn.index(i), types);
                        }
                        continue;
                    }
                }
                // we are in a case where tn is not a datatype, we add all (alien)
                // component types to types below.
                let hasTn = types.contains(&tn);
                expr::getComponentTypes(&tn, types);
                if !isAlienPos && !hasTn {
                    // the top-level type is added by getComponentTypes, so remove it if it
                    // was not already listed in types
                    Assert!(types.contains(&tn));
                    types.remove(&tn);
                }
            }
        }
        // Now, go back and add all alien subfield types from datatypes if
        // not done so already. This is because getComponentTypes does not
        // recurse into subfield types of datatypes.
        //
        // eikon: over the types there are now (see the top of this file).
        let current: Vec<TypeNode> = types.iter().cloned().collect();
        for sstn in &current {
            if sstn.isDatatype() {
                let dt = sstn.getDType();
                dt.getAlienSubfieldTypes(types, processed, true);
            }
        }
    }
}

/// Does the definition of datatype dt depend on the datatype whose type is
/// dself? Note that we identify datatypes by their type, since a DType may be
/// a copy of the one owned by the node manager.
fn dependsOn(dt: Rc<DType>, dself: &TypeNode) -> bool {
    let mut visited: HashSet<TypeNode> = HashSet::default();
    let mut toVisit: Vec<Rc<DType>> = vec![dt];
    while let Some(curr) = toVisit.pop() {
        let cself = curr.getTypeNode();
        if cself == *dself {
            return true;
        }
        if !visited.insert(cself) {
            continue;
        }
        let mut ctypes: HashSet<TypeNode> = HashSet::default();
        for st in &curr.getSubfieldTypes() {
            expr::getComponentTypes(st, &mut ctypes);
        }
        for ct in &ctypes {
            if ct.isDatatype() {
                toVisit.push(ct.getDType());
            }
        }
    }
    false
}

impl DType {
    /// Is this datatype regular? This datatype must be resolved.
    ///
    /// We say a datatype D with type parameters X1 ... Xk is regular if for each
    /// field type T of a constructor of D, for each subterm of T of the form
    /// (D' T1 ... Tn) where D' is a parametric datatype that is mutually
    /// recursive with D (i.e. D' is D or the definition of D' depends on D), each
    /// Ti is either a type parameter Xj or a ground type, i.e. a type not
    /// containing X1 ... Xk. For example, (N X) whose constructors are nil and
    /// cons with fields of type X and (N (Option X)) is not regular, whereas it
    /// is regular if the latter field instead has type (N X) or (N (Option Int)).
    /// Non-parametric datatypes are always regular.
    ///
    /// If all datatypes in a block of mutually recursive datatypes are regular,
    /// then instantiating them leads to finitely many instances of the datatypes
    /// in the block. Note this requires checking each datatype in the block, as
    /// is done when constructing datatypes in the API. In contrast, (N Int) in
    /// the example above depends on (N (Option Int)), (N (Option (Option Int))),
    /// and so on. We do not support datatypes that are not regular, since many
    /// procedures (e.g. computing cardinality) do not terminate on them.
    pub fn isRegular(&self) -> bool {
        Assert!(self.isResolved());
        if !self.isParametric() {
            // all arguments of datatypes in field types are ground
            return true;
        }
        if self.d_regular.get() != 0 {
            return self.d_regular.get() == 1;
        }
        self.d_regular.set(1);
        let params = self.getParameters();
        let d_self = self.d_self.borrow().clone();
        let mut ctypes: HashSet<TypeNode> = HashSet::default();
        for st in &self.getSubfieldTypes() {
            expr::getComponentTypes(st, &mut ctypes);
        }
        for ct in &ctypes {
            if !ct.isParametricDatatype() || !dependsOn(ct.getDType(), &d_self) {
                continue;
            }
            // Note that ct may be the uninstantiated datatype, so we do not use
            // TypeNode::getInstantiatedParamTypes here. The first child of ct is its
            // datatype type.
            for i in 1..ct.getNumChildren() {
                let arg = ct.index(i);
                if params.contains(&arg) {
                    continue;
                }
                let mut atypes: HashSet<TypeNode> = HashSet::default();
                expr::getComponentTypes(&arg, &mut atypes);
                for p in &params {
                    if atypes.contains(p) {
                        self.d_regular.set(-1);
                        return false;
                    }
                }
            }
        }
        true
    }

    /// Does this datatype have nested recursion? This is true if this datatype
    /// definition contains itself as an alien subfield type, or a variant
    /// of itself as an alien subfield type (if this datatype is parametric).
    /// For details see getAlienSubfieldTypes below.
    ///
    /// Notice that a type having no nested recursion may have a subfield type that
    /// has nested recursion.
    pub fn hasNestedRecursion(&self) -> bool {
        if self.d_nestedRecursion.get() != 0 {
            return self.d_nestedRecursion.get() == 1;
        }
        // get the alien subfield types of this datatype
        let mut types: HashSet<TypeNode> = HashSet::default();
        let mut processed: BTreeMap<TypeNode, bool> = BTreeMap::new();
        self.getAlienSubfieldTypes(&mut types, &mut processed, false);
        let d_self = self.d_self.borrow().clone();
        // does types contain self?
        if types.contains(&d_self) {
            // has nested recursion since it has itself as an alien subfield type.
            self.d_nestedRecursion.set(1);
            return true;
        }
        // If it is parametric, this type may match with an alien subfield type (e.g.
        // we may have a field (T Int) for parametric datatype (T x) where x
        // is a type parameter). Thus, we check whether the self type matches any
        // alien subfield type using the TypeMatcher utility.
        if self.isParametric() {
            for t in &types {
                let mut m = TypeMatcher::new(&d_self);
                if m.doMatching(&d_self, t) {
                    self.d_nestedRecursion.set(1);
                    return true;
                }
            }
        }
        self.d_nestedRecursion.set(-1);
        false
    }
}

fn getSubtermWithType(e: &Node, t: &TypeNode, isTop: bool) -> Node {
    if !isTop && e.getType(None) == *t {
        return e.clone();
    }
    for ei in e {
        let ei = Node::from(ei);
        let se = getSubtermWithType(&ei, t, false);
        if !se.isNull() {
            return se;
        }
    }
    Node::null()
}

impl DType {
    /// compute ground term
    ///
    /// This method checks if there is a term of this datatype whose type is t
    /// that is finitely constructable. As needed, it traverses its subfield types.
    ///
    /// The argument processing is the set of datatype types we are currently
    /// traversing.
    ///
    /// The argument isValue is whether we are constructing a constant value. If
    /// this flag is false, we are constructing a canonical ground term that is
    /// not necessarily constant.
    pub(crate) fn computeGroundTerm(
        &self,
        t: &TypeNode,
        processing: &mut Vec<TypeNode>,
        isValue: bool,
    ) -> Node {
        if processing.contains(t) {
            return Node::null();
        }
        processing.push(t.clone());
        let gtCache = if isValue {
            &self.d_groundValue
        } else {
            &self.d_groundTerm
        };
        for r in 0..2 {
            let d_constructors: Vec<Rc<DTypeConstructor>> = self.d_constructors.borrow().clone();
            for ctor in d_constructors {
                // do nullary constructors first
                if (ctor.getNumArgs() == 0) != (r == 0) {
                    continue;
                }
                let mut e = ctor.computeGroundTerm(t, processing, gtCache, isValue);
                if !e.isNull() {
                    // must check subterms for the same type to avoid infinite loops in
                    // type enumeration
                    let se = getSubtermWithType(&e, t, true);
                    if !se.isNull() {
                        e = se;
                    }
                    processing.pop();
                    return e;
                }
            }
        }
        processing.pop();
        Node::null()
    }

    /// Get the TypeNode associated to this DType.  Can only be
    /// called post-resolution.
    pub fn getTypeNode(&self) -> TypeNode {
        Assert!(self.isResolved());
        let d_self = self.d_self.borrow().clone();
        Assert!(!d_self.isNull());
        d_self
    }

    /// Get the TypeNode associated to this (parameterized) DType.  Can only be
    /// called post-resolution.
    pub fn getTypeNode_params(&self, params: &[TypeNode]) -> TypeNode {
        Assert!(self.isResolved());
        let d_self = self.d_self.borrow().clone();
        Assert!(!d_self.isNull() && d_self.isParametricDatatype());
        d_self.instantiate(params)
    }

    /// Get the ith DTypeConstructor.
    ///
    /// eikon: `operator[]`, which returns a reference, returns the
    /// constructor's `Rc`.
    pub fn index(&self, index: usize) -> Rc<DTypeConstructor> {
        Assert!(index < self.getNumConstructors());
        Rc::clone(&self.d_constructors.borrow()[index])
    }

    /// Get the shared selector
    ///
    /// This returns the index^th (constructor-agnostic)
    /// selector for type t. The type dtt is the datatype
    /// type whose datatype is this class, where this may
    /// be an instantiated parametric datatype.
    ///
    /// In the terminology of "DTypes with Shared Selectors",
    /// this returns the term sel_{dtt}^{t,index}.
    pub(crate) fn getSharedSelector(&self, dtt: &TypeNode, t: &TypeNode, index: usize) -> Node {
        Assert!(self.isResolved());
        if let Some(s) = self
            .d_sharedSel
            .borrow()
            .get(dtt)
            .and_then(|its| its.get(t))
            .and_then(|it| it.get(&(index as u32)))
        {
            return s.clone();
        }
        // make the shared selector
        //
        // eikon: cvc5 also writes the name "sel_<index>" to a stream that it
        // never reads.
        let nm = dtt.getNodeManager();
        let sm = nm.getSkolemManager();
        let cacheVals = vec![
            nm.mkConst(&SortToTerm::new(dtt)),
            nm.mkConst(&SortToTerm::new(t)),
            nm.mkConstInt(&Rational::from(index as u64)),
        ];
        let s = sm.mkSkolemFunction_cacheVals(SkolemId::SHARED_SELECTOR, &cacheVals);
        self.d_sharedSel
            .borrow_mut()
            .entry(dtt.clone())
            .or_default()
            .entry(t.clone())
            .or_default()
            .insert(index as u32, s.clone());
        s
    }

    /// get sygus type
    /// This gets the built-in type associated with
    /// this sygus datatype, i.e. the type of the
    /// term that this sygus datatype encodes.
    pub fn getSygusType(&self) -> TypeNode {
        self.d_sygusType.borrow().clone()
    }

    /// get sygus var list
    /// This gets the variable list of the function
    /// to synthesize using this sygus datatype.
    /// For example, if we are synthesizing a binary
    /// function f where solutions are of the form:
    ///   f = (lambda (xy) t[x,y])
    /// In this case, this method returns the
    /// bound variable list containing x and y.
    pub fn getSygusVarList(&self) -> Node {
        self.d_sygusBvl.borrow().clone()
    }

    /// get sygus allow constants
    ///
    /// Does this sygus datatype allow constants?
    /// Notice that this is not a property of the
    /// constructors of this datatype. Instead, it is
    /// an auxiliary flag (provided in the call
    /// to setSygus).
    pub fn getSygusAllowConst(&self) -> bool {
        self.d_sygusAllowConst.get()
    }

    /// get sygus allow all
    ///
    /// Does this sygus datatype allow all terms?
    /// Notice that this is not a property of the
    /// constructors of this datatype. Instead, it is
    /// an auxiliary flag (provided in the call
    /// to setSygus).
    pub fn getSygusAllowAll(&self) -> bool {
        self.d_sygusAllowAll.get()
    }

    /// involves external type
    /// Get whether this datatype has a subfield
    /// in any constructor that is not a datatype type.
    pub fn involvesExternalType(&self) -> bool {
        self.d_involvesExt.get()
    }

    /// involves uninterpreted type
    /// Get whether this datatype has a subfield
    /// in any constructor that is an uninterpreted type.
    pub fn involvesUninterpretedType(&self) -> bool {
        self.d_involvesUt.get()
    }

    /// Get the list of constructors.
    pub fn getConstructors(&self) -> Ref<'_, Vec<Rc<DTypeConstructor>>> {
        self.d_constructors.borrow()
    }

    /// Return the subfield types of this datatype. This is the set of all types T
    /// for which there exists an argument to a constructor of type T.
    pub fn getSubfieldTypes(&self) -> HashSet<TypeNode> {
        let mut subFieldTypes: HashSet<TypeNode> = HashSet::default();
        for ctor in self.d_constructors.borrow().iter() {
            for i in 0..ctor.getNumArgs() {
                subFieldTypes.insert(ctor.getArgType(i));
            }
        }
        subFieldTypes
    }

    /// prints this datatype to stream
    pub fn toStream(&self, out: &mut dyn ostream) {
        let _ = write!(out, "DATATYPE {}", self.getName());
        if self.isParametric() {
            let _ = write!(out, "[");
            for i in 0..self.getNumParameters() {
                if i > 0 {
                    let _ = write!(out, ",");
                }
                crate::stream!(out, self.getParameter(i));
            }
            let _ = write!(out, "]");
        }
        let _ = writeln!(out, " = ");
        let mut firstTime = true;
        for ctor in self.d_constructors.borrow().iter() {
            if !firstTime {
                let _ = write!(out, " | ");
            }
            firstTime = false;
            crate::stream!(out, **ctor);
        }
        let _ = writeln!(out, " END;");
    }
}

/// `std::ostream& operator<<(std::ostream& os, const DType& dt)`: printed
/// with the stream's settings, since it prints types (docs/porting.md,
/// "Streams").
impl StreamOut for DType {
    fn stream_out(&self, out: &mut dyn ostream) {
        self.toStream(out);
    }
}

/// `std::hash<DType>`
pub struct DTypeHashFunction;

impl DTypeHashFunction {
    pub fn hash(dt: &DType) -> usize {
        use std::hash::{Hash, Hasher};
        let mut h = std::collections::hash_map::DefaultHasher::new();
        dt.getName().hash(&mut h);
        h.finish() as usize
    }
}
