// Port of src/expr/node_manager_template.{h,cpp}: the template that
// mkmetakind.py fills to make node_manager.rs. It is not compiled as it
// stands; build.rs writes the filled template to
// $OUT_DIR/src/expr/node_manager.rs, which src/expr/mod.rs includes.
//
// A manager for Nodes.
//
// Differences forced by Rust:
// - A NodeManager lives in an `Rc` (`NodeManager::new`), which its
//   NodeValues reach through a `Weak` (docs/porting.md, "Shared terms"). Its
//   state is behind `Cell`s and `RefCell`s, since nodes reach it while it is
//   in use. A `Node` is never dropped while one of those `RefCell`s is
//   borrowed: dropping a `Node` may make a zombie and reclaim the zombies.
// - The overloads of `mkNode` are one generic method, applied to a kind or
//   an operator (`MkNodeHead`) and to children as `NodeBuilder::append`
//   takes them; those of `mkTypeNode` likewise. cvc5's static `mkNode`s use
//   the NodeManager of their first argument; eikon calls them on it.
// - The specializations of `mkConst<T>(const T&)` and `mkConst(Kind, const
//   T&)` are impls of `MkConst` and `MkConstKind`, which mkmetakind.py
//   generates; `mkConst(Kind, const T&)` is `mkConst_kind`.
// - Other overloads keep their cvc5 name for the one declared first; the
//   others have a suffix (`mkSort_name`, `mkSort_ctor`).
// - `poolLookup` of a constant takes its kind and payload, which cvc5 puts
//   in a "non-inlined" NodeValue on the stack (`NVStorage`).
// - The destructor frees the NodeValues by dropping the pool: while a
//   NodeManager is dropped, its NodeValues no longer reach it, so no
//   reference count that drops to zero makes a zombie, and cvc5's loop over
//   the zombies and the maxed-out values (`TopologicalSort`) has nothing to
//   do.
// - Trace output (`Trace("gc")`, ...) is not ported: the reference build
//   has no tracing.
// - The NodeManager owns its DTypes as `Rc`s (`d_dtypes`), and
//   `getDTypeForIndex` and `getDTypeFor` return a clone of one where cvc5
//   returns `const DType&` (docs/porting.md, "Conventions to confirm");
//   `getDTypeFor(Node)` is `getDTypeFor_node`. `mkDatatypeType` takes
//   `&DType` where cvc5 takes `DType&`, which it only copies, and
//   `mkRecordType` takes the slice of a `Record`. The children of the tuple
//   and record type caches are `Rc`s, so that no borrow of a cache is held
//   while a child makes its type, which calls `mkDatatypeType`.
// - The names that the tuple and record type caches give their datatypes,
//   constructors and selectors contain the printed types, which differ from
//   cvc5's until printer/printer is ported (see `impl Display for
//   TypeNode`). No node depends on them.
//
// Not ported, because safe mode excludes what they make
// (docs/porting.md, "Safe mode decides the scope"): `roundingModeType`,
// `mkFloatingPointType`, `mkFiniteFieldType`, `mkBagType`,
// `mkNullableType` and its cache `d_nt_cache`, the nullable cases of
// `getDTypeFor` and `mkMutualDatatypeTypesInternal`, oracles (`mkOracle`,
// `getOracleFor`, `d_oracles`), and the floating-point, finite-field and bag
// cases of `isSortKindAbstractable` and `mkAbstractType`.
//
// `mkTypeConst` is declared in cvc5 but never defined.


use std::cell::{Cell, OnceCell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fmt::Write as _;
use std::rc::{Rc, Weak};

use crate::base::exception::Exception;
use crate::expr::attribute::{AttrIdVec, AttributeManager};
use crate::expr::bound_var_manager::BoundVarManager;
use crate::expr::dtype::DType;
use crate::expr::dtype_cons::DTypeConstructor;
use crate::expr::kind::TypeConstant::*;
use crate::expr::kind::{self, Kind, TypeConstant};
use crate::expr::metakind::metakind::{self, NodeValueCompare};
use crate::expr::metakind::{metaKindOf, MetaKind, NodeValuePoolEq};
use crate::expr::node::{Node, TNode};
use crate::expr::node_builder::{NodeBuilder, NodeBuilderArg, NodeBuilderArgs};
use crate::expr::node_manager_attributes::{
    DatatypeIndexAttr, SortArityAttr, TupleDatatypeAttr, TypeAttr, TypeCheckedAttr,
    UnresolvedDatatypeAttr, VarNameAttr,
};
use crate::expr::internal_skolem_id::SkolemFlags;
use crate::expr::node_value::NodeValue;
use crate::expr::skolem_manager::SkolemManager;
use crate::expr::type_checker::TypeChecker;
use crate::expr::type_node::TypeNode;
use crate::util::hash::HashMap;
use crate::*;
use crate::{attribute, throw, AlwaysAssert, Assert, AssertArgument, Unhandled};
use crate::base::ostream::{ostream, stringstream};

/// `using Record = std::vector<std::pair<std::string, TypeNode>>;`
pub type Record = Vec<(std::string::String, TypeNode)>;

mod detail {
    use std::cell::{Cell, RefCell};
    use std::rc::Rc;

    use crate::expr::node_value::NodeValue;

    /// This class sets it reference argument to true and ensures that it gets
    /// set to false on destruction. This can be used to make sure a flag gets
    /// toggled in a function even on exceptional exit (e.g., see
    /// reclaimZombies()).
    pub struct ScopedBool<'a> {
        d_value: &'a Cell<bool>,
    }

    impl<'a> ScopedBool<'a> {
        pub fn new(value: &'a Cell<bool>) -> ScopedBool<'a> {
            value.set(true);
            ScopedBool { d_value: value }
        }
    }

    impl Drop for ScopedBool<'_> {
        fn drop(&mut self) {
            self.d_value.set(false);
        }
    }

    /// Similarly, ensure d_nodeUnderDeletion gets set to NULL even on
    /// exceptional exit from NodeManager::reclaimZombies().
    pub struct NVReclaim<'a> {
        d_deletionField: &'a RefCell<Option<Rc<NodeValue>>>,
    }

    impl<'a> NVReclaim<'a> {
        pub fn new(deletionField: &'a RefCell<Option<Rc<NodeValue>>>) -> NVReclaim<'a> {
            NVReclaim {
                d_deletionField: deletionField,
            }
        }
    }

    impl Drop for NVReclaim<'_> {
        fn drop(&mut self) {
            let nv = self.d_deletionField.borrow_mut().take();
            drop(nv);
        }
    }
}

use detail::{NVReclaim, ScopedBool};

/// eikon: a payload class `T` for which cvc5 specializes `mkConst<T>(const
/// T&)`, with the kind of its constants.
pub trait MkConst: MkConstKind {
    const KIND: Kind;
}

/// eikon: a payload class `T` for which cvc5 specializes `mkConst(Kind,
/// const T&)`.
pub trait MkConstKind: Clone + PartialEq + 'static {}

// clang-format off
${metakind_mkConst}
// clang-format on

pub mod attr {
    pub struct LambdaBoundVarListTag;
}

// attribute that stores the canonical bound variable list for function types
attribute!(pub LambdaBoundVarListAttr = Attribute<attr::LambdaBoundVarListTag, Node>);

/// eikon: what `mkNode` applies to its children: a kind (`mkNode(Kind kind,
/// ...)`) or an operator (`mkNode(TNode opNode, ...)`).
pub trait MkNodeHead {
    /// The NodeBuilder that `mkNode` appends the children to.
    fn nodeBuilder(self, nm: &NodeManager) -> NodeBuilder;
}

impl MkNodeHead for Kind {
    fn nodeBuilder(self, nm: &NodeManager) -> NodeBuilder {
        NodeBuilder::new(nm, Some(self))
    }
}

impl MkNodeHead for &TNode {
    fn nodeBuilder(self, nm: &NodeManager) -> NodeBuilder {
        let mut nb = NodeBuilder::new(nm, Some(NodeManager::operatorToKind(self)));
        if self.getKind() != Kind::BUILTIN {
            nb <<= self;
        }
        nb
    }
}

impl MkNodeHead for &Node {
    fn nodeBuilder(self, nm: &NodeManager) -> NodeBuilder {
        let opNode: &TNode = self;
        opNode.nodeBuilder(nm)
    }
}

/// eikon: the `NodeClass` of `mkConstInternal<NodeClass, T>`: `Node` or
/// `TypeNode`.
pub trait NodeClass {
    fn fromNodeValue(nv: &Rc<NodeValue>) -> Self;
}

impl NodeClass for Node {
    fn fromNodeValue(nv: &Rc<NodeValue>) -> Node {
        Node::new_nv(nv)
    }
}

impl NodeClass for TypeNode {
    fn fromNodeValue(nv: &Rc<NodeValue>) -> TypeNode {
        TypeNode::new_nv(nv)
    }
}

/// `typedef std::unordered_set<expr::NodeValue*,
/// expr::NodeValuePoolHashFunction, expr::NodeValuePoolEq> NodeValuePool;`
///
/// eikon: the values by `poolHash`, each bucket compared with
/// `NodeValuePoolEq`.
type NodeValuePool = HashMap<usize, Vec<Rc<NodeValue>>>;

/// `typedef std::unordered_set<expr::NodeValue*,
/// expr::NodeValueIDHashFunction, expr::NodeValueIDEquality> NodeValueIDSet;`
type NodeValueIDSet = HashMap<u64, Rc<NodeValue>>;

/// A map of tuple types to their corresponding datatype type, which are
/// TypeNode of kind TUPLE_TYPE.
///
/// eikon: a child is an `Rc`, so that no borrow of `d_children` is held while
/// it makes its type (see the top of this file).
#[derive(Default)]
struct TupleTypeCache {
    d_children: RefCell<BTreeMap<TypeNode, Rc<TupleTypeCache>>>,
    d_data: RefCell<TypeNode>,
}

impl TupleTypeCache {
    fn getTupleType(&self, nm: &NodeManager, types: &[TypeNode], index: Option<usize>) -> TypeNode {
        let index = index.unwrap_or(0);
        if index == types.len() {
            if self.d_data.borrow().isNull() {
                let mut sst = stringstream::new();
                crate::stream!(&mut sst, "__cvc5_tuple");
                for t in types {
                    crate::stream!(&mut sst, "_", t);
                }
                let dt = DType::new(sst.str());
                dt.setTuple();
                let ssc = format!("{}_ctor", sst.as_str());
                let c = Rc::new(DTypeConstructor::new(ssc, None));
                for (i, t) in types.iter().enumerate() {
                    let ss = format!("{}_stor_{}", sst.as_str(), i);
                    c.addArg(ss, t);
                }
                dt.addConstructor(c);
                let d_data = nm.mkDatatypeType(&dt);
                let old = self.d_data.replace(d_data);
                drop(old);
                Assert!(self.d_data.borrow().isTuple());
            }
            return self.d_data.borrow().clone();
        }
        let child = self.d_children.borrow().get(&types[index]).cloned();
        let child = match child {
            Some(child) => child,
            None => {
                let child = Rc::new(TupleTypeCache::default());
                self.d_children
                    .borrow_mut()
                    .insert(types[index].clone(), child.clone());
                child
            }
        };
        child.getTupleType(nm, types, Some(index + 1))
    }
}

/// Same as above, for records
#[derive(Default)]
struct RecTypeCache {
    d_children: RefCell<BTreeMap<TypeNode, BTreeMap<std::string::String, Rc<RecTypeCache>>>>,
    d_data: RefCell<TypeNode>,
}

impl RecTypeCache {
    fn getRecordType(
        &self,
        nm: &NodeManager,
        rec: &[(std::string::String, TypeNode)],
        index: Option<usize>,
    ) -> TypeNode {
        let index = index.unwrap_or(0);
        if index == rec.len() {
            if self.d_data.borrow().isNull() {
                let mut sst = stringstream::new();
                crate::stream!(&mut sst, "__cvc5_record");
                for i in rec {
                    crate::stream!(&mut sst, "_", i.0, "_", i.1);
                }
                let dt = DType::new(sst.str());
                dt.setRecord();
                let ssc = format!("{}_ctor", sst.as_str());
                let c = Rc::new(DTypeConstructor::new(ssc, None));
                for i in rec {
                    c.addArg(i.0.clone(), &i.1);
                }
                dt.addConstructor(c);
                let d_data = nm.mkDatatypeType(&dt);
                let old = self.d_data.replace(d_data);
                drop(old);
                Assert!(self.d_data.borrow().isRecord());
            }
            return self.d_data.borrow().clone();
        }
        let child = self
            .d_children
            .borrow()
            .get(&rec[index].1)
            .and_then(|m| m.get(&rec[index].0))
            .cloned();
        let child = match child {
            Some(child) => child,
            None => {
                let child = Rc::new(RecTypeCache::default());
                self.d_children
                    .borrow_mut()
                    .entry(rec[index].1.clone())
                    .or_default()
                    .insert(rec[index].0.clone(), child.clone());
                child
            }
        };
        child.getRecordType(nm, rec, Some(index + 1))
    }
}

/// The node manager.
pub struct NodeManager {
    /// eikon: this NodeManager, which its NodeValues and NodeBuilders refer
    /// to (`this`).
    pub(crate) d_self: Weak<NodeManager>,

    /// The skolem manager
    ///
    /// eikon: an `Option` for cvc5's `std::unique_ptr`, which the destructor
    /// resets first.
    d_skManager: Option<SkolemManager>,

    /// The bound variable manager
    ///
    /// eikon: an `Option` for cvc5's `std::unique_ptr`, as above.
    d_bvManager: Option<BoundVarManager>,

    d_nodeValuePool: RefCell<NodeValuePool>,

    /// The next node identifier
    d_nextId: Cell<u64>,

    pub(crate) d_attrManager: AttributeManager,

    /// The node value we're currently freeing.  This unique node value
    /// is permitted to have outstanding TNodes to it (in "soft"
    /// contexts, like as a key in attribute tables), even though
    /// normally it's an error to have a TNode to a node value with a
    /// reference count of 0.  Being "under deletion" also enables
    /// assertions that inc() is not called on it.
    d_nodeUnderDeletion: RefCell<Option<Rc<NodeValue>>>,

    /// True iff we are in reclaimZombies().  This avoids unnecessary
    /// recursion; a NodeValue being deleted might zombify other
    /// NodeValues, but these shouldn't trigger a (recursive) call to
    /// reclaimZombies().
    d_inReclaimZombies: Cell<bool>,

    /// The set of zombie nodes.  We may want to revisit this design, as
    /// we might like to delete nodes in least-recently-used order.  But
    /// we also need to avoid processing a zombie twice.
    d_zombies: RefCell<NodeValueIDSet>,

    /// NodeValues with maxed out reference counts. These live as long as the
    /// NodeManager. They have a custom deallocation procedure at the very end.
    d_maxedOut: RefCell<Vec<Rc<NodeValue>>>,

    /// A set of operator singletons (w.r.t.  to this NodeManager
    /// instance) for operators.  Conceptually, Nodes with kind, say,
    /// ADD, are APPLYs of a ADD operator to arguments.  This array
    /// holds the set of operators for these things.  A ADD operator is
    /// a Node with kind "BUILTIN", and if you call
    /// plusOperator->getConst<cvc5::internal::Kind>(), you get Kind::ADD back.
    ///
    /// eikon: set once, by `new`.
    d_operators: OnceCell<Vec<Node>>,

    /// unique vars per (Kind,Type)
    d_unique_vars: RefCell<BTreeMap<Kind, BTreeMap<TypeNode, Node>>>,

    /// A list of datatypes owned by this node manager
    d_dtypes: RefCell<Vec<Rc<DType>>>,

    /// A mapping for sorts allocated by mkSortConstructor where fresh is false
    d_nfreshSorts: RefCell<BTreeMap<(std::string::String, usize), TypeNode>>,

    /// A mapping for variables constructed when fresh is false
    d_nfreshVars: RefCell<BTreeMap<(std::string::String, TypeNode), Node>>,

    d_tt_cache: TupleTypeCache,
    d_rt_cache: RecTypeCache,
}

impl NodeManager {
    /// Construct a node manager.
    pub fn new() -> Rc<NodeManager> {
        let nm = Rc::new_cyclic(|this| NodeManager {
            d_self: this.clone(),
            d_skManager: Some(SkolemManager::new(this.clone())),
            d_bvManager: Some(BoundVarManager::new()),
            d_nodeValuePool: RefCell::new(NodeValuePool::default()),
            d_nextId: Cell::new(0),
            d_attrManager: AttributeManager::new(),
            d_nodeUnderDeletion: RefCell::new(None),
            d_inReclaimZombies: Cell::new(false),
            d_zombies: RefCell::new(NodeValueIDSet::default()),
            d_maxedOut: RefCell::new(Vec::new()),
            d_operators: OnceCell::new(),
            d_unique_vars: RefCell::new(BTreeMap::new()),
            d_dtypes: RefCell::new(Vec::new()),
            d_nfreshSorts: RefCell::new(BTreeMap::new()),
            d_nfreshVars: RefCell::new(BTreeMap::new()),
            d_tt_cache: TupleTypeCache::default(),
            d_rt_cache: RecTypeCache::default(),
        });

        nm.poolInsert(&NodeValue::null());

        let mut d_operators = Vec::with_capacity(Kind::LAST_KIND as usize);
        for i in 0..(Kind::LAST_KIND as i32) {
            let k = Kind::new(i);

            if Self::hasOperator(k) {
                d_operators.push(nm.mkConst(&k));
            } else {
                d_operators.push(Node::null());
            }
        }
        let _ = nm.d_operators.set(d_operators);
        nm
    }

    /// eikon: `this`, counted.
    pub(crate) fn this(&self) -> Rc<NodeManager> {
        self.d_self
            .upgrade()
            .expect("the NodeManager is being destroyed")
    }

    /// eikon: `d_nextId++`.
    pub(crate) fn nextId(&self) -> u64 {
        let id = self.d_nextId.get();
        self.d_nextId.set(id + 1);
        id
    }

    /// Return true if given kind is n-ary. The test is based on n-ary kinds
    /// having their maximal arity as the maximal possible number of children
    /// of a node.
    pub fn isNAryKind(k: Kind) -> bool {
        metakind::getMaxArityForKind(k) == NodeValue::MAX_CHILDREN
    }

    /// Get a Kind from an operator expression
    pub fn operatorToKind(n: &TNode) -> Kind {
        crate::expr::metakind::operatorToKind(&n.d_nv)
    }

    /// Get corresponding application kind for function
    ///
    /// Different functional nodes are applied differently, according to their
    /// type. For example, uninterpreted functions (of FUNCTION_TYPE) are applied
    /// via APPLY_UF, while constructors (of CONSTRUCTOR_TYPE) via
    /// APPLY_CONSTRUCTOR. This method provides the correct application according
    /// to which functional type fun has.
    ///
    /// @param fun The functional node
    /// @return the correct application kind for fun. If fun's type is not function
    /// like (see TypeNode::isFunctionLike), then UNDEFINED_KIND is returned.
    pub fn getKindForFunction(fun: &TNode) -> Kind {
        let tn = fun.getType(None);
        if tn.isFunction() {
            Kind::APPLY_UF
        } else if tn.isDatatypeConstructor() {
            Kind::APPLY_CONSTRUCTOR
        } else if tn.isDatatypeSelector() {
            Kind::APPLY_SELECTOR
        } else if tn.isDatatypeTester() {
            Kind::APPLY_TESTER
        } else if tn.isDatatypeUpdater() {
            Kind::APPLY_UPDATER
        } else {
            Kind::UNDEFINED_KIND
        }
    }

    /// Determine whether Nodes of a particular Kind have operators.
    /// @returns true if Nodes of Kind k have operators.
    pub fn hasOperator(k: Kind) -> bool {
        let mk = metaKindOf(k);
        match mk {
            metakind::INVALID | metakind::VARIABLE | metakind::NULLARY_OPERATOR => false,

            metakind::OPERATOR | metakind::PARAMETERIZED => true,

            metakind::CONSTANT => false,
        }
    }

    /// get the canonical bound variable list for function type tn
    pub fn getBoundVarListForFunctionType(tn: &TypeNode) -> Node {
        Assert!(tn.isFunction());
        let mut bvl = tn.getAttribute(LambdaBoundVarListAttr);
        if bvl.isNull() {
            let mut vars: Vec<Node> = Vec::new();
            for i in 0..tn.getNumChildren() - 1 {
                vars.push(Self::mkBoundVar_type(&tn.index(i)));
            }
            bvl = tn.getNodeManager().mkNode(Kind::BOUND_VAR_LIST, &vars);
            tn.setAttribute(LambdaBoundVarListAttr, bvl.clone());
        }
        bvl
    }

    /// Get this node manager's skolem manager
    pub fn getSkolemManager(&self) -> &SkolemManager {
        self.d_skManager
            .as_ref()
            .expect("the NodeManager is being destroyed")
    }
    /// Get this node manager's bound variable manager
    pub fn getBoundVarManager(&self) -> &BoundVarManager {
        self.d_bvManager
            .as_ref()
            .expect("the NodeManager is being destroyed")
    }

    /// Return the datatype at the given index owned by this class. Type nodes are
    /// associated with datatypes through the DatatypeIndexAttr attribute. The
    /// argument index is intended to be a value taken from that class.
    ///
    /// Type nodes must access their DTypes through a level of indirection to
    /// prevent cycles in the Node AST (as DTypes themselves contain Nodes), which
    /// would lead to memory leaks. Thus TypeNode are given a DatatypeIndexAttr
    /// attribute which is used as an index to retrieve the DType via this call.
    pub fn getDTypeForIndex(&self, index: usize) -> Rc<DType> {
        // if this assertion fails, it is likely due to not managing datatypes
        // properly w.r.t. multiple NodeManagers.
        let d_dtypes = self.d_dtypes.borrow();
        Assert!(index < d_dtypes.len());
        d_dtypes[index].clone()
    }

    /// Get the DType for a type. If tn is a datatype type, then we retrieve its
    /// internal index and use the above method to lookup its datatype.
    ///
    /// If it is a tuple, then we lookup its datatype representation and call
    /// this method on it.
    pub fn getDTypeFor(&self, tn: &TypeNode) -> Rc<DType> {
        let k = tn.getKind();
        if k == Kind::DATATYPE_TYPE {
            let index = tn.getAttribute(DatatypeIndexAttr) as usize;
            return self.getDTypeForIndex(index);
        } else if k == Kind::TUPLE_TYPE {
            // lookup its datatype encoding
            let dtt = self.getAttribute(tn, TupleDatatypeAttr);
            Assert!(!dtt.isNull());
            return self.getDTypeFor(&dtt);
        }
        Assert!(k == Kind::PARAMETRIC_DATATYPE);
        self.getDTypeFor(&tn.index(0))
    }

    /// Same as above, for node
    pub fn getDTypeFor_node(&self, n: &TNode) -> Rc<DType> {
        self.getDTypeFor(&TypeNode::from(n))
    }

    /// Get the (singleton) operator of an OPERATOR-kinded kind.  The
    /// returned node n will have kind BUILTIN, and calling
    /// n.getConst<cvc5::internal::Kind>() will yield k.
    pub fn operatorOf(&self, k: Kind) -> TNode {
        AssertArgument!(
            metaKindOf(k) == metakind::OPERATOR,
            k,
            "Kind is not an OPERATOR-kinded kind in NodeManager::operatorOf()"
        );
        TNode::from(&self.d_operators.get().expect("the operators are made by new")[k as i32 as usize])
    }

    /// Deletes a list of attributes from the NM's AttributeManager.
    pub fn deleteAttributes(&self, ids: &AttrIdVec) {
        self.d_attrManager.deleteAttributes(ids);
    }

    /// Returns the type for the given node. If check is true, a
    /// type check is performed as well, and an error is written to errOut if
    /// the node is ill-typed. If check is false, the type is
    /// computed with the minimum checking required, and the null type may
    /// be returned when no type can be computed.
    ///
    /// Note that type computation is constant-time if `check` is false, as
    /// the result is cached. Once computed (with or without checking), a
    /// node's type is constant and will be cached.
    ///
    /// @param n the Node for which we want a type
    /// @param check whether we should check the type as we compute it
    /// (default: false)
    /// @param errOut An (optional) output stream to print type checking errors
    ///
    /// eikon: `std::ostream* errOut` is `Option<&mut dyn ostream>`, and
    /// cvc5's do-while loop over `visit` is a `while let`, which is the same
    /// loop since `visit` starts with `n`.
    pub fn getType(n: &TNode, check: Option<bool>, mut errOut: Option<&mut dyn ostream>) -> TypeNode {
        let check = check.unwrap_or(false);
        let mut typeNode = TypeNode::null();
        let ta = TypeAttr;
        let tca = TypeCheckedAttr;
        let nm = n.getNodeManager();
        let hasType = nm.getAttribute_ret(n, ta, &mut typeNode);
        let needsCheck = check && !nm.getAttribute(n, tca);
        if hasType && !needsCheck {
            return typeNode;
        }
        let mut visited: HashMap<TNode, bool> = HashMap::default();
        let mut visit: Vec<TNode> = Vec::new();
        visit.push(n.clone());
        while let Some(cur) = visit.pop() {
            // already computed (and checked, if necessary) this type
            if !nm.getAttribute(&cur, ta).isNull() && (!check || nm.getAttribute(&cur, tca)) {
                continue;
            }
            let it = visited.get(&cur).copied();
            // we have yet to visit children
            match it {
                None => {
                    // See if it has a type inferrable at pre traversal. We only do this
                    // if we are not checking, since preComputeType by design does not
                    // check the children types.
                    if !check {
                        typeNode = TypeChecker::preComputeType(&nm, &cur);
                        if !typeNode.isNull() {
                            visited.insert(cur.clone(), true);
                            nm.setAttribute(&cur, ta, typeNode.clone());
                            // note that the result of preComputeType is not cached
                            continue;
                        }
                    }
                    // we are checking, or pre-compute type is not available
                    visited.insert(cur.clone(), false);
                    visit.push(cur.clone());
                    visit.extend(cur.begin().cloned());
                }
                Some(false) => {
                    visited.insert(cur.clone(), true);
                    // children now have types assigned
                    typeNode = TypeChecker::computeType(
                        &nm,
                        &cur,
                        Some(check),
                        errOut.as_mut().map(|e| &mut **e as &mut dyn ostream),
                    );
                    // if null, immediately return without further caching
                    if typeNode.isNull() {
                        return typeNode;
                    }
                    nm.setAttribute(&cur, ta, typeNode.clone());
                    let tc = check || nm.getAttribute(&cur, tca);
                    nm.setAttribute(&cur, tca, tc);
                }
                Some(true) => {}
            }
        }

        /* The type should be have been computed and stored. */
        Assert!(n.hasAttribute(ta));
        /* The check should have happened, if we asked for it. */
        Assert!(!check || n.getAttribute(tca));
        // should be the last type computed in the above loop
        typeNode
    }

    /// Get the (singleton) type for Booleans.
    pub fn booleanType(&self) -> TypeNode {
        self.mkConstInternal::<TypeNode, TypeConstant>(Kind::TYPE_CONSTANT, &BOOLEAN_TYPE)
    }

    /// Get the (singleton) type for integers.
    pub fn integerType(&self) -> TypeNode {
        self.mkConstInternal::<TypeNode, TypeConstant>(Kind::TYPE_CONSTANT, &INTEGER_TYPE)
    }

    /// Get the (singleton) type for reals.
    pub fn realType(&self) -> TypeNode {
        self.mkConstInternal::<TypeNode, TypeConstant>(Kind::TYPE_CONSTANT, &REAL_TYPE)
    }

    /// Get the (singleton) type for strings.
    pub fn stringType(&self) -> TypeNode {
        self.mkConstInternal::<TypeNode, TypeConstant>(Kind::TYPE_CONSTANT, &STRING_TYPE)
    }

    /// Get the (singleton) type for RegExp.
    pub fn regExpType(&self) -> TypeNode {
        self.mkConstInternal::<TypeNode, TypeConstant>(Kind::TYPE_CONSTANT, &REGEXP_TYPE)
    }

    /// Get the bound var list type.
    pub fn boundVarListType(&self) -> TypeNode {
        self.mkConstInternal::<TypeNode, TypeConstant>(Kind::TYPE_CONSTANT, &BOUND_VAR_LIST_TYPE)
    }

    /// Get the instantiation pattern type.
    pub fn instPatternType(&self) -> TypeNode {
        self.mkConstInternal::<TypeNode, TypeConstant>(Kind::TYPE_CONSTANT, &INST_PATTERN_TYPE)
    }

    /// Get the instantiation pattern type.
    pub fn instPatternListType(&self) -> TypeNode {
        self.mkConstInternal::<TypeNode, TypeConstant>(Kind::TYPE_CONSTANT, &INST_PATTERN_LIST_TYPE)
    }

    /// Get the (singleton) type for builtin operators (that is, the type
    /// of the Node returned from Node::getOperator() when the operator
    /// is built-in, like EQUAL).
    pub fn builtinOperatorType(&self) -> TypeNode {
        self.mkConstInternal::<TypeNode, TypeConstant>(Kind::TYPE_CONSTANT, &BUILTIN_OPERATOR_TYPE)
    }

    /// Make a function type from domain to range.
    ///
    /// @param domain the domain type
    /// @param range the range type
    /// @returns the functional type domain -> range
    pub fn mkFunctionType(&self, domain: &TypeNode, range: &TypeNode) -> TypeNode {
        let sorts = vec![domain.clone(), range.clone()];
        self.mkFunctionType_sorts(&sorts)
    }

    /// Make a function type with input types from
    /// argTypes. <code>argTypes</code> must have at least one element.
    ///
    /// @param argTypes the domain is a tuple (argTypes[0], ..., argTypes[n])
    /// @param range the range type
    /// @returns the functional type (argTypes[0], ..., argTypes[n]) -> range
    pub fn mkFunctionType_args(&self, argTypes: &[TypeNode], range: &TypeNode) -> TypeNode {
        Assert!(!argTypes.is_empty());
        let mut sorts = argTypes.to_vec();
        sorts.push(range.clone());
        self.mkFunctionType_sorts(&sorts)
    }

    /// Make a function type with input types from
    /// <code>sorts[0..sorts.size()-2]</code> and result type
    /// <code>sorts[sorts.size()-1]</code>. <code>sorts</code> must have
    /// at least 2 elements.
    ///
    /// @param sorts The argument and range sort of the function type, where the
    /// range type is the last in this vector.
    /// @return the function type
    pub fn mkFunctionType_sorts(&self, sorts: &[TypeNode]) -> TypeNode {
        Assert!(sorts.len() >= 2);
        // we always ensure that the function is "flat", i.e. it does not
        // return a function. We turn (-> T (-> U V)) into (-> T U V).
        let mut rangeType = sorts[sorts.len() - 1].clone();
        let mut flattenArgTypes: Vec<TypeNode> = Vec::new();
        while rangeType.isFunction() {
            let argTypes = rangeType.getArgTypes();
            flattenArgTypes.extend(argTypes);
            rangeType = rangeType.getRangeType();
        }
        if !flattenArgTypes.is_empty() {
            let mut newSorts: Vec<TypeNode> = sorts.to_vec();
            newSorts.pop();
            newSorts.extend(flattenArgTypes);
            newSorts.push(rangeType);
            return self.mkTypeNode(Kind::FUNCTION_TYPE, &newSorts);
        }
        self.mkTypeNode(Kind::FUNCTION_TYPE, sorts)
    }

    /// Make a predicate type with input types from
    /// <code>sorts</code>. The result with be a function type with range
    /// <code>BOOLEAN</code>. <code>sorts</code> must have at least one
    /// element.
    pub fn mkPredicateType(&self, sorts: &[TypeNode]) -> TypeNode {
        Assert!(!sorts.is_empty());
        let mut sortNodes: Vec<TypeNode> = Vec::new();
        sortNodes.extend(sorts.iter().cloned());
        sortNodes.push(self.booleanType());
        self.mkFunctionType_sorts(&sortNodes)
    }

    /// Make a tuple type with types from
    /// <code>types</code>. <code>types</code> must have at least one
    /// element.
    ///
    /// @param types a vector of types
    /// @returns the tuple type (types[0], ..., types[n])
    pub fn mkTupleType(&self, types: &[TypeNode]) -> TypeNode {
        self.d_tt_cache.getTupleType(self, types, None)
    }

    /// Make a record type with the description from rec.
    ///
    /// @param rec a description of the record
    /// @returns the record type
    pub fn mkRecordType(&self, rec: &[(std::string::String, TypeNode)]) -> TypeNode {
        self.d_rt_cache.getRecordType(self, rec, None)
    }

    /// @returns the symbolic expression type
    pub fn sExprType(&self) -> TypeNode {
        self.mkConstInternal::<TypeNode, TypeConstant>(Kind::TYPE_CONSTANT, &SEXPR_TYPE)
    }

    /// Make the type of bitvectors of size <code>size</code>
    pub fn mkBitVectorType(&self, size: u32) -> TypeNode {
        self.mkConstInternal::<TypeNode, BitVectorSize>(Kind::BITVECTOR_TYPE, &BitVectorSize::new(size))
    }

    /// Make the type of arrays with the given parameterization
    pub fn mkArrayType(indexType: &TypeNode, constituentType: &TypeNode) -> TypeNode {
        Assert!(!indexType.isNull(), "unexpected NULL index type");
        Assert!(!constituentType.isNull(), "unexpected NULL constituent type");
        let nm = indexType.getNodeManager();
        nm.mkTypeNode(Kind::ARRAY_TYPE, (indexType, constituentType))
    }

    /// Make the type of set with the given parameterization
    pub fn mkSetType(&self, elementType: &TypeNode) -> TypeNode {
        Assert!(!elementType.isNull(), "unexpected NULL element type");
        self.mkTypeNode(Kind::SET_TYPE, elementType)
    }

    /// Make the type of sequences with the given parameterization
    pub fn mkSequenceType(&self, elementType: &TypeNode) -> TypeNode {
        Assert!(!elementType.isNull(), "unexpected NULL element type");
        self.mkTypeNode(Kind::SEQUENCE_TYPE, elementType)
    }

    /// @return True if `k` is an abstractable sort kind, i.e., a valid argument to
    /// `mkAbstractType`.
    pub fn isSortKindAbstractable(k: Kind) -> bool {
        k == Kind::ABSTRACT_TYPE
            || k == Kind::ARRAY_TYPE
            || k == Kind::BITVECTOR_TYPE
            || k == Kind::TUPLE_TYPE
            || k == Kind::FUNCTION_TYPE
            || k == Kind::SEQUENCE_TYPE
            || k == Kind::SET_TYPE
    }

    /// Make the abstract type with the given kind
    pub fn mkAbstractType(&self, k: Kind) -> TypeNode {
        Assert!(Self::isSortKindAbstractable(k));
        if k == Kind::ARRAY_TYPE {
            // ?Array -> (Array ? ?)
            let a = self.mkAbstractType(Kind::ABSTRACT_TYPE);
            return Self::mkArrayType(&a, &a);
        }
        if k == Kind::SET_TYPE {
            // ?Set -> (Set ?)
            let a = self.mkAbstractType(Kind::ABSTRACT_TYPE);
            return self.mkSetType(&a);
        }
        if k == Kind::SEQUENCE_TYPE {
            // ?Seq -> (Seq ?)
            let a = self.mkAbstractType(Kind::ABSTRACT_TYPE);
            return self.mkSequenceType(&a);
        }
        self.mkConstInternal::<TypeNode, AbstractType>(Kind::ABSTRACT_TYPE, &AbstractType::new(k))
    }

    /// Make a type representing the given datatype.
    pub fn mkDatatypeType(&self, datatype: &DType) -> TypeNode {
        // Not worth a special implementation; this doesn't need to be fast
        // code anyway.
        let datatypes: Vec<DType> = vec![datatype.clone()];
        let result = self.mkMutualDatatypeTypes(&datatypes);
        Assert!(result.len() == 1);
        result[0].clone()
    }

    /// Make a set of types representing the given datatypes, which may be
    /// mutually recursive.
    pub fn mkMutualDatatypeTypes(&self, datatypes: &[DType]) -> Vec<TypeNode> {
        let mut unresolvedTypes: BTreeSet<TypeNode> = BTreeSet::new();
        // scan the list of datatypes to find unresolved datatypes
        for dt in datatypes {
            dt.collectUnresolvedDatatypeTypes(&mut unresolvedTypes);
        }
        self.mkMutualDatatypeTypesInternal(datatypes, &unresolvedTypes)
    }

    /// Make a type representing a constructor with the given argument (subfield)
    /// types and return type range.
    pub fn mkConstructorType(&self, args: &[TypeNode], range: &TypeNode) -> TypeNode {
        let mut sorts = args.to_vec();
        sorts.push(range.clone());
        self.mkTypeNode(Kind::CONSTRUCTOR_TYPE, &sorts)
    }

    /// Make a type representing a selector with the given parameterization
    pub fn mkSelectorType(&self, domain: &TypeNode, range: &TypeNode) -> TypeNode {
        Assert!(domain.isDatatype(), "cannot create non-datatype selector type");
        self.mkTypeNode(Kind::SELECTOR_TYPE, (domain, range))
    }

    /// Make a type representing a tester with given parameterization
    pub fn mkTesterType(&self, domain: &TypeNode) -> TypeNode {
        Assert!(domain.isDatatype(), "cannot create non-datatype tester");
        self.mkTypeNode(Kind::TESTER_TYPE, domain)
    }

    /// Make a type representing an updater with the given parameterization
    pub fn mkDatatypeUpdateType(&self, domain: &TypeNode, range: &TypeNode) -> TypeNode {
        Assert!(domain.isDatatype(), "cannot create non-datatype updater type");
        // It is a function type domain x range -> domain, we store only the
        // arguments
        self.mkTypeNode(Kind::UPDATER_TYPE, (domain, range))
    }

    /* General expression-builders ------------------------------------------ */

    /// Create a node with the given kind, or by applying the given operator,
    /// and the given children: `mkNode(k)`, `mkNode(k, child1)`, ...,
    /// `mkNode(k, children)`, `mkNode(opNode, ...)`.
    pub fn mkNode<H: MkNodeHead, A: NodeBuilderArgs>(&self, head: H, children: A) -> Node {
        let mut nb = head.nodeBuilder(self);
        nb.append(children);
        nb.constructNode()
    }

    /// Create an AND node with arbitrary number of children. This returns the
    /// true node if children is empty, or the single node in children if
    /// it contains only one node.
    ///
    /// We define construction of AND as a special case here since it is widely
    /// used for e.g. constructing explanations.
    pub fn mkAnd<T: AsRef<TNode>>(&self, children: &[T]) -> Node
    where
        for<'a> &'a T: NodeBuilderArg,
    {
        if children.is_empty() {
            return self.mkConst(&true);
        } else if children.len() == 1 {
            return Node::from(children[0].as_ref());
        }
        self.mkNode(Kind::AND, children)
    }

    /// Create an OR node with arbitrary number of children. This returns the
    /// false node if children is empty, or the single node in children if
    /// it contains only one node.
    ///
    /// We define construction of OR as a special case here since it is widely
    /// used for e.g. constructing explanations or lemmas.
    pub fn mkOr<T: AsRef<TNode>>(&self, children: &[T]) -> Node
    where
        for<'a> &'a T: NodeBuilderArg,
    {
        if children.is_empty() {
            return self.mkConst(&false);
        } else if children.len() == 1 {
            return Node::from(children[0].as_ref());
        }
        self.mkNode(Kind::OR, children)
    }

    /// @param name The name.
    /// @param tn The type.
    /// @return a bound variable of that type and name.
    pub fn mkBoundVar(name: &str, r#type: &TypeNode) -> Node {
        let n = Self::mkBoundVar_type(r#type);
        n.setAttribute(VarNameAttr, name.to_string());
        n
    }

    /// @param tn The type.
    /// @return a bound variable of that type and a default name.
    pub fn mkBoundVar_type(r#type: &TypeNode) -> Node {
        let n: Node = NodeBuilder::new(&r#type.getNodeManager(), Some(Kind::BOUND_VARIABLE)).into();
        n.setAttribute(TypeAttr, r#type.clone());
        n.setAttribute(TypeCheckedAttr, true);
        n
    }

    /// Construct and return a ground term of a given type. If the type is not
    /// well founded, this function throws an exception.
    ///
    /// @param tn The type
    /// @return a ground term of the type
    pub fn mkGroundTerm(tn: &TypeNode) -> Node {
        crate::kind::mkGroundTerm(tn)
    }

    /// Construct and return a ground value of a given type. If the type is not
    /// well founded, this function throws an exception.
    ///
    /// @param tn The type
    /// @return a ground value of the type
    pub fn mkGroundValue(tn: &TypeNode) -> Node {
        let mut te = crate::theory::TypeEnumerator::new(tn, None);
        te.star()
    }

    /// Create a skolem constant with the given name, type, and comment. This
    /// should only be used if the definition of the skolem does not matter.
    /// The definition of a skolem matters e.g. when the skolem is used in a
    /// proof.
    ///
    /// @param prefix the name of the new skolem variable is the prefix
    /// appended with a unique ID.  This way a family of skolem variables
    /// can be made with unique identifiers, used in dump, tracing, and
    /// debugging output.  Use SKOLEM_EXACT_NAME flag if you don't want
    /// a unique ID appended and use prefix as the name.
    /// @param type the type of the skolem variable to create
    /// @param flags an optional mask of bits from SkolemFlags to control
    /// skolem behavior
    pub fn mkDummySkolem(prefix: &str, r#type: &TypeNode, flags: Option<SkolemFlags>) -> Node {
        let nm = r#type.getNodeManager();
        nm.getSkolemManager().mkDummySkolem(prefix, r#type, flags)
    }

    /// Create an Node by applying an associative operator to the children.
    /// If <code>children.size()</code> is greater than the max arity for
    /// <code>kind</code>, then the expression will be broken up into
    /// suitably-sized chunks, taking advantage of the associativity of
    /// <code>kind</code>. For example, if kind <code>FOO</code> has max arity
    /// 2, then calling <code>mkAssociative(FOO,a,b,c)</code> will return
    /// <code>(FOO (FOO a b) c)</code> or <code>(FOO a (FOO b c))</code>.
    /// The order of the arguments will be preserved in a left-to-right
    /// traversal of the resulting tree.
    pub fn mkAssociative(&self, kind: Kind, children: &[Node]) -> Node {
        AlwaysAssert!(kind::isAssociative(kind), "Illegal kind in mkAssociative");

        let max = metakind::getMaxArityForKind(kind) as usize;
        let mut numChildren = children.len();

        /* If the number of children is within bounds, then there's nothing to do. */
        if numChildren <= max {
            return self.mkNode(kind, children);
        }
        let min = metakind::getMinArityForKind(kind) as usize;

        let mut it = 0;
        let end = children.len();

        /* The new top-level children and the children of each sub node */
        let mut newChildren: Vec<Node> = Vec::new();
        let mut subChildren: Vec<Node> = Vec::new();

        while it != end && numChildren > max {
            /* Grab the next max children and make a node for them. */
            let next = it + max;
            while it != next {
                subChildren.push(children[it].clone());
                it += 1;
                numChildren -= 1;
            }
            let subNode = self.mkNode(kind, &subChildren);
            newChildren.push(subNode);

            subChildren.clear();
        }

        // add the leftover children
        if numChildren > 0 {
            while it != end {
                newChildren.push(children[it].clone());
                it += 1;
            }
        }

        /* It would be really weird if this happened (it would require
         * min > 2, for one thing), but let's make sure. */
        AlwaysAssert!(newChildren.len() >= min, "Too few new children in mkAssociative");

        // recurse
        self.mkAssociative(kind, &newChildren)
    }

    /// Create an Node by applying an binary left-associative operator to the
    /// children. For example, mkLeftAssociative( f, { a, b, c } ) returns
    /// f( f( a, b ), c ).
    pub fn mkLeftAssociative(&self, kind: Kind, children: &[Node]) -> Node {
        let mut n = children[0].clone();
        for child in &children[1..] {
            n = self.mkNode(kind, (&n, child));
        }
        n
    }

    /// Create an Node by applying an binary right-associative operator to the
    /// children. For example, mkRightAssociative( f, { a, b, c } ) returns
    /// f( a, f( b, c ) ).
    pub fn mkRightAssociative(&self, kind: Kind, children: &[Node]) -> Node {
        let mut n = children[children.len() - 1].clone();
        let mut i = children.len() - 1;
        while i > 0 {
            i -= 1;
            n = self.mkNode(kind, (&children[i], &n));
        }
        n
    }

    /// make chain
    ///
    /// Given a kind k and arguments t_1, ..., t_n, this returns the
    /// conjunction of:
    ///  (k t_1 t_2) .... (k t_{n-1} t_n)
    /// It is expected that k is a kind denoting a predicate, and args is a list
    /// of terms of size >= 2 such that the terms above are well-typed.
    pub fn mkChain(&self, kind: Kind, children: &[Node]) -> Node {
        if children.len() == 2 {
            // if this is the case exactly 1 pair will be generated so the
            // AND is not required
            return self.mkNode(kind, (&children[0], &children[1]));
        }
        let mut cchildren: Vec<Node> = Vec::new();
        for i in 0..children.len() - 1 {
            cchildren.push(self.mkNode(kind, (&children[i], &children[i + 1])));
        }
        self.mkNode(Kind::AND, &cchildren)
    }

    /// Create a instantiation constant with the given type.
    pub fn mkInstConstant(r#type: &TypeNode) -> Node {
        let n: Node = NodeBuilder::new(&r#type.getNodeManager(), Some(Kind::INST_CONSTANT)).into();
        n.setAttribute(TypeAttr, r#type.clone());
        n.setAttribute(TypeCheckedAttr, true);
        n
    }

    /// Create a raw symbol with the given type.
    pub fn mkRawSymbol(name: &str, r#type: &TypeNode) -> Node {
        let n: Node = NodeBuilder::new(&r#type.getNodeManager(), Some(Kind::RAW_SYMBOL)).into();
        n.setAttribute(TypeAttr, r#type.clone());
        n.setAttribute(TypeCheckedAttr, true);
        n.setAttribute(VarNameAttr, name.to_string());
        n
    }

    /// make unique (per Type,Kind) variable.
    pub fn mkNullaryOperator(&self, r#type: &TypeNode, k: Kind) -> Node {
        let found = self
            .d_unique_vars
            .borrow()
            .get(&k)
            .and_then(|m| m.get(r#type))
            .cloned();
        match found {
            None => {
                let n = NodeBuilder::new(self, Some(k)).constructNode();
                self.setAttribute(&n, TypeAttr, r#type.clone());
                // setAttribute(n, TypeCheckedAttr(), true);
                let old = self
                    .d_unique_vars
                    .borrow_mut()
                    .entry(k)
                    .or_default()
                    .insert(r#type.clone(), n.clone());
                drop(old);
                Assert!(n.getMetaKind() == metakind::NULLARY_OPERATOR);
                n
            }
            Some(n) => n,
        }
    }

    /// Create a constant of type T.  It will have the appropriate
    /// CONST_* kind defined for T.
    pub fn mkConst<T: MkConst>(&self, val: &T) -> Node {
        self.mkConstInternal::<Node, T>(T::KIND, val)
    }

    /// Create a constant of type `T` with an explicit kind `k`.
    pub fn mkConst_kind<T: MkConstKind>(&self, k: Kind, val: &T) -> Node {
        self.mkConstInternal::<Node, T>(k, val)
    }

    pub fn mkConstInternal<NC: NodeClass, T: Clone + PartialEq + 'static>(&self, k: Kind, val: &T) -> NC {
        // eikon: cvc5 looks val up with a "non-inlined" NodeValue on the
        // stack, whose child points at val.
        if let Some(nv) = self.poolLookupConst(k, val) {
            return NC::fromNodeValue(&nv);
        }

        let mut nv = NodeValue::new(k, self.d_self.clone(), Box::new([]));
        nv.d_id = self.nextId();

        *nv.d_const.get_mut() = Some(Box::new(val.clone()));
        let nv = Rc::new(nv);

        self.poolInsert(&nv);

        NC::fromNodeValue(&nv)
    }

    /// Make the string constant for s. This is equivalent to calling mkConst for
    /// String(s), but is exported so that it can be used by the parser.
    ///
    /// @param s The string, whose characters may be any unicode character.
    /// @return The string constant.
    pub fn mkConstString(&self, s: &[u32]) -> Node {
        self.mkConst(&String::new_u32string(s))
    }

    /// Make constant real. Returns constant of kind CONST_RATIONAL with Rational
    /// payload.
    pub fn mkConstReal(&self, r: &Rational) -> Node {
        // works with (r.isIntegral() ? Kind::CONST_INTEGER : Kind::CONST_RATIONAL)
        self.mkConst_kind(Kind::CONST_RATIONAL, r)
    }

    /// Make constant real. Returns constant of kind CONST_INTEGER with Rational
    /// payload.
    ///
    /// !!! Note until subtypes are eliminated, this returns a constant of kind
    /// CONST_RATIONAL.
    pub fn mkConstInt(&self, r: &Rational) -> Node {
        Assert!(r.isIntegral());
        self.mkConst_kind(Kind::CONST_INTEGER, r)
    }

    /// Make constant real or int, which calls one of the above methods based
    /// on whether r is integral.
    pub fn mkConstRealOrInt(&self, r: &Rational) -> Node {
        if r.isIntegral() {
            return self.mkConstInt(r);
        }
        self.mkConstReal(r)
    }

    /// Make constant real or int, which calls one of the above methods based
    /// on the type tn.
    pub fn mkConstRealOrInt_type(tn: &TypeNode, r: &Rational) -> Node {
        Assert!(tn.isRealOrInt(), "Expected real or int for mkConstRealOrInt");
        let nm = tn.getNodeManager();
        if tn.isInteger() {
            return nm.mkConstInt(r);
        }
        nm.mkConstReal(r)
    }

    /// Make a real algebraic number node from a RealAlgebraicNumber, which is
    /// rational: this method returns a node of kind CONST_RATIONAL (or
    /// CONST_INTEGER).
    ///
    /// eikon: without libpoly every RealAlgebraicNumber is rational, so the
    /// kind REAL_ALGEBRAIC_NUMBER and the loop that builds it are not ported.
    pub fn mkRealAlgebraicNumber(&self, ran: &RealAlgebraicNumber) -> Node {
        Assert!(ran.isRational());
        // may generate an integer it is it integral
        self.mkConstRealOrInt(&ran.toRational())
    }

    /// Create a node with children.
    pub fn mkTypeNode<A: NodeBuilderArgs>(&self, kind: Kind, children: A) -> TypeNode {
        let mut nb = NodeBuilder::new(self, Some(kind));
        nb.append(children);
        nb.constructTypeNode()
    }

    /// Make a new (anonymous) sort of arity 0.
    pub fn mkSort(&self) -> TypeNode {
        let mut nb = NodeBuilder::new(self, Some(Kind::SORT_TYPE));
        nb.constructTypeNode()
    }

    /// Make a new sort with the given name of arity 0.
    pub fn mkSort_name(&self, name: &str, fresh: Option<bool>) -> TypeNode {
        self.mkSortConstructor(name, 0, fresh)
    }

    /// Make a type that prints as the given raw symbol.
    pub fn mkRawSymbolType(&self, symbol: &str) -> TypeNode {
        let mut nb = NodeBuilder::new(self, Some(Kind::RAW_SYMBOL_TYPE));
        let r#type = nb.constructTypeNode();
        self.setAttribute(&r#type, VarNameAttr, symbol.to_string());
        r#type
    }

    /// Make a new sort by parameterizing the given sort constructor.
    pub fn mkSort_ctor(&self, constructor: &TypeNode, children: &[TypeNode]) -> TypeNode {
        Assert!(
            constructor.getKind() == Kind::SORT_TYPE && constructor.getNumChildren() == 0,
            "expected a sort constructor"
        );
        Assert!(!children.is_empty(), "expected non-zero # of children");
        Assert!(
            self.hasAttribute(&*constructor.d_nv, SortArityAttr)
                && self.hasAttribute(&*constructor.d_nv, VarNameAttr),
            "expected a sort constructor"
        );
        Assert!(
            self.getAttribute(&*constructor.d_nv, SortArityAttr) == children.len() as u64,
            "arity mismatch in application of sort constructor"
        );
        let mut nb = NodeBuilder::new(self, Some(Kind::INSTANTIATED_SORT_TYPE));
        nb <<= constructor;
        nb.append(children);
        nb.constructTypeNode()
    }

    /// Make a new sort with the given name and arity.
    pub fn mkSortConstructor(&self, name: &str, arity: usize, fresh: Option<bool>) -> TypeNode {
        let fresh = fresh.unwrap_or(true);
        if !fresh {
            let key = (name.to_string(), arity);
            let found = self.d_nfreshSorts.borrow().get(&key).cloned();
            if let Some(t) = found {
                return t;
            }
            // allocate a new one
            let t = self.mkSortConstructorInternal(name, arity);
            let old = self.d_nfreshSorts.borrow_mut().insert(key, t.clone());
            drop(old);
            return t;
        }
        self.mkSortConstructorInternal(name, arity)
    }

    /// Make an unresolved datatype sort
    pub fn mkUnresolvedDatatypeSort(&self, name: &str, arity: Option<usize>) -> TypeNode {
        let arity = arity.unwrap_or(0);
        let usort = if arity > 0 {
            self.mkSortConstructor(name, arity, None)
        } else {
            self.mkSort_name(name, None)
        };
        // mark that it is an unresolved sort
        self.setAttribute(&usort, UnresolvedDatatypeAttr, true);
        usort
    }

    /// Make a set of types representing the given datatypes, which may
    /// be mutually recursive.  unresolvedTypes is a set of SortTypes
    /// that were used as placeholders in the Datatypes for the Datatypes
    /// of the same name.  This is just a more complicated version of the
    /// above mkMutualDatatypeTypes() function, but is required to handle
    /// complex types.
    ///
    /// For example, unresolvedTypes might contain the single sort "list"
    /// (with that name reported from SortType::getName()).  The
    /// datatypes list might have the single datatype
    ///
    ///   DATATYPE
    ///     list = cons(car:ARRAY INT OF list, cdr:list) | nil;
    ///   END;
    ///
    /// To represent the Type of the array, the user had to create a
    /// placeholder type (an uninterpreted sort) to stand for "list" in
    /// the type of "car".  It is this placeholder sort that should be
    /// passed in unresolvedTypes.  If the datatype was of the simpler
    /// form:
    ///
    ///   DATATYPE
    ///     list = cons(car:list, cdr:list) | nil;
    ///   END;
    ///
    /// then no complicated Type needs to be created, and the above,
    /// simpler form of mkMutualDatatypeTypes() is enough.
    fn mkMutualDatatypeTypesInternal(
        &self,
        datatypes: &[DType],
        unresolvedTypes: &BTreeSet<TypeNode>,
    ) -> Vec<TypeNode> {
        let mut nameResolutions: BTreeMap<std::string::String, TypeNode> = BTreeMap::new();
        let mut dtts: Vec<TypeNode> = Vec::new();

        // First do some sanity checks, set up the final Type to be used for
        // each datatype, and set up the "named resolutions" used to handle
        // simple self- and mutual-recursion, for example in the definition
        // "nat = succ(pred:nat) | zero", a named resolution can handle the
        // pred selector.
        for dt in datatypes {
            Assert!(!dt.isResolved(), "datatype is already resolved");
            let index = self.d_dtypes.borrow().len();
            self.d_dtypes.borrow_mut().push(Rc::new(dt.clone()));
            let dtp = self.getDTypeForIndex(index);

            let mut dtnb = NodeBuilder::new(self, Some(Kind::DATATYPE_TYPE));
            let mut typeNode = dtnb.constructTypeNode();
            typeNode.setAttribute(DatatypeIndexAttr, index as u64);
            if dtp.getNumParameters() == 0 {
                // if the datatype is a tuple, the type will be (TUPLE_TYPE ...)
                if dt.isTuple() {
                    let dtt = typeNode.clone();
                    let dc = dt.index(0);
                    let mut tupleTypes: Vec<TypeNode> = Vec::new();
                    for i in 0..dc.getNumArgs() {
                        // selector should be initialized to the range type, it is not null
                        // or unresolved since tuples are not recursive
                        tupleTypes.push(dc.index(i).getType());
                    }
                    // Set its datatype representation
                    typeNode = self.mkTypeNode(Kind::TUPLE_TYPE, &tupleTypes);
                    typeNode.setAttribute(TupleDatatypeAttr, dtt);
                }
            } else {
                let cons = typeNode.clone();
                let mut params: Vec<TypeNode> = Vec::new();
                params.push(cons);
                for ip in 0..dtp.getNumParameters() {
                    params.push(dtp.getParameter(ip));
                }
                typeNode = self.mkTypeNode(Kind::PARAMETRIC_DATATYPE, &params);
            }
            if nameResolutions.contains_key(&dtp.getName()) {
                throw!(Exception::new(format!(
                    "cannot construct two datatypes at the same time with the same name ({})",
                    dtp.getName()
                )));
            }
            nameResolutions.insert(dtp.getName(), typeNode.clone());
            dtts.push(typeNode);
        }

        // Second, set up the type substitution map for complex type
        // resolution (e.g. if "list" is the type we're defining, and it has
        // a selector of type "ARRAY INT OF list", this can't be taken care
        // of using the named resolutions that we set up above.  A
        // preliminary array type was set up, and now needs to have "list"
        // substituted in it for the correct type.
        //
        // @TODO get rid of named resolutions altogether and handle
        // everything with these resolutions?
        let mut paramTypes: Vec<TypeNode> = Vec::new();
        let mut paramReplacements: Vec<TypeNode> = Vec::new();
        let mut placeholders: Vec<TypeNode> = Vec::new(); // to hold the "unresolved placeholders"
        let mut replacements: Vec<TypeNode> = Vec::new(); // to hold our final, resolved types
        for ut in unresolvedTypes {
            let name = ut.getName();
            let Some(resolver) = nameResolutions.get(&name) else {
                throw!(Exception::new(format!(
                    "cannot resolve type {}; it's not among the datatypes being defined",
                    name
                )));
            };
            // We will instruct the Datatype to substitute "ut" (the
            // unresolved SortType used as a placeholder in complex types)
            // with "(*resolver).second" (the TypeNode we created in the
            // first step, above).
            if ut.isUninterpretedSort() {
                placeholders.push(ut.clone());
                replacements.push(resolver.clone());
            } else {
                Assert!(ut.isUninterpretedSortConstructor());
                paramTypes.push(ut.clone());
                paramReplacements.push(resolver.clone());
            }
        }

        // Lastly, perform the final resolutions and checks.
        for ut in &dtts {
            let dt = ut.getDType();
            if !dt.isResolved() {
                dt.resolve(
                    &nameResolutions,
                    &placeholders,
                    &replacements,
                    &paramTypes,
                    &paramReplacements,
                );
            }
            // Check the datatype has been resolved properly.
            for i in 0..dt.getNumConstructors() {
                let c = dt.index(i);
                let testerType = c.getTester().getType(None);
                Assert!(c.isResolved(), "constructor not resolved");
                Assert!(
                    testerType.isDatatypeTester(),
                    "malformed tester in datatype post-resolution"
                );
                Assert!(
                    testerType.index(0) == *ut,
                    "mismatched tester in datatype post-resolution"
                );
                let ctorType = c.getConstructor().getType(None);
                Assert!(
                    ctorType.isDatatypeConstructor()
                        && ctorType.getNumChildren() == c.getNumArgs() + 1
                        && ctorType.getRangeType() == *ut,
                    "malformed constructor in datatype post-resolution"
                );
                // for all selectors...
                for j in 0..c.getNumArgs() {
                    let a = c.index(j);
                    let selectorType = a.getType();
                    Assert!(
                        a.isResolved()
                            && selectorType.isDatatypeSelector()
                            && selectorType.index(0) == *ut,
                        "malformed selector in datatype post-resolution"
                    );
                    // This next one's a "hard" check, performed in non-debug builds
                    // as well; the other ones should all be guaranteed by the
                    // cvc5::internal::DType class, but this actually needs to be checked.
                    if !selectorType.getRangeType().isFirstClass() {
                        throw!(Exception::new(
                            "cannot use fields in datatypes that are not first class types"
                        ));
                    }
                }
            }
        }

        dtts
    }

    /// Look up a NodeValue in the pool associated to this NodeManager.
    /// The NodeValue argument need not be a "completely-constructed"
    /// NodeValue.
    ///
    /// For non-CONSTANT metakinds, nv's d_kind and d_nchildren should be
    /// correctly set, and d_children[0..n-1] should be valid (extant)
    /// NodeValues for lookup.
    ///
    /// eikon: constants are looked up with `poolLookupConst`.
    pub(crate) fn poolLookup(&self, nv: &NodeValue) -> Option<Rc<NodeValue>> {
        let pool = self.d_nodeValuePool.borrow();
        pool.get(&nv.poolHash())
            .and_then(|bucket| bucket.iter().find(|x| NodeValuePoolEq::eq(x, nv)))
            .cloned()
    }

    /// eikon: `poolLookup` of the "non-inlined" NodeValue of kind `k` whose
    /// payload is `val`.
    fn poolLookupConst<T: PartialEq + 'static>(&self, k: Kind, val: &T) -> Option<Rc<NodeValue>> {
        let pool = self.d_nodeValuePool.borrow();
        pool.get(&NodeValueCompare::constHashOf(k, val))
            .and_then(|bucket| {
                bucket
                    .iter()
                    .find(|x| x.d_kind == k && *x.getConst::<T>() == *val)
            })
            .cloned()
    }

    /// Insert a NodeValue into the NodeManager's pool.
    ///
    /// It is an error to insert a NodeValue already in the pool.
    /// Enquire first with poolLookup().
    pub(crate) fn poolInsert(&self, nv: &Rc<NodeValue>) {
        Assert!(self.poolLookup(nv).is_none(), "NodeValue already in the pool!");
        self.d_nodeValuePool
            .borrow_mut()
            .entry(nv.poolHash())
            .or_default()
            .push(Rc::clone(nv));
    }

    /// Remove a NodeValue from the NodeManager's pool.
    ///
    /// It is an error to request the removal of a NodeValue from the
    /// pool that is not in the pool.
    fn poolRemove(&self, nv: &NodeValue) {
        let removed = {
            let mut pool = self.d_nodeValuePool.borrow_mut();
            let hash = nv.poolHash();
            let bucket = pool.get_mut(&hash);
            let i = bucket
                .as_ref()
                .and_then(|b| b.iter().position(|x| std::ptr::eq(&**x, nv)));
            Assert!(i.is_some(), "NodeValue is not in the pool!");
            match (bucket, i) {
                (Some(bucket), Some(i)) => {
                    let removed = bucket.swap_remove(i);
                    if bucket.is_empty() {
                        pool.remove(&hash);
                    }
                    Some(removed)
                }
                _ => None,
            }
        };
        drop(removed);
    }

    /// Register a NodeValue as a zombie.
    pub(crate) fn markForDeletion(&self, nv: &Rc<NodeValue>) {
        Assert!(nv.d_rc.get() == 0);

        // if d_reclaiming is set, make sure we don't call
        // reclaimZombies(), because it's already running.

        // `d_zombies` uses the node id to hash and compare nodes. If `d_zombies`
        // already contains a node value with the same id as `nv`, but the pointers
        // are different, then the wrong `NodeManager` was in scope for one of the
        // two nodes when it reached refcount zero.
        Assert!(
            self.d_zombies
                .borrow()
                .get(&nv.d_id)
                .is_none_or(|z| Rc::ptr_eq(z, nv))
        );

        let old = self.d_zombies.borrow_mut().insert(nv.d_id, Rc::clone(nv));
        drop(old);

        if self.safeToReclaimZombies() && self.d_zombies.borrow().len() > 5000 {
            self.reclaimZombies();
        }
    }

    /// Register a NodeValue as having a maxed out reference count. This NodeValue
    /// will live as long as its containing NodeManager.
    pub(crate) fn markRefCountMaxedOut(&self, nv: &Rc<NodeValue>) {
        Assert!(nv.HasMaximizedReferenceCount());
        self.d_maxedOut.borrow_mut().push(Rc::clone(nv));
    }

    /// Reclaim all zombies.
    fn reclaimZombies(&self) {
        Assert!(!self.d_attrManager.inGarbageCollection());

        // during reclamation, reclaimZombies() is never supposed to be called
        Assert!(
            !self.d_inReclaimZombies.get(),
            "NodeManager::reclaimZombies() not re-entrant!"
        );

        // whether exit is normal or exceptional, the Reclaim dtor is called
        // and ensures that d_inReclaimZombies is set back to false.
        let _r = ScopedBool::new(&self.d_inReclaimZombies);

        // Reclaiming a zombie decrements the reference counts of its children and
        // of its attribute values, which may turn them into zombies (see
        // markForDeletion()).  Since this inserts into d_zombies, we cannot iterate
        // over d_zombies directly.  Instead, each round swaps the current zombies
        // into a local set, reclaims them, and collects the newly created zombies
        // in the (now empty) d_zombies.  We repeat until no zombies are left, so
        // that dead DAGs are reclaimed completely rather than one layer per call
        // (see issue #12984).

        while !self.d_zombies.borrow().is_empty() {
            // Only reclaim nodes that are zombies at the start of this round. A node
            // in d_zombies may have been resurrected (reference count > 0) and become
            // a zombie again while reclaiming this round, in which case it is added
            // to the new d_zombies and must only be reclaimed from there.
            let zombies: Vec<Rc<NodeValue>> = {
                let current = std::mem::take(&mut *self.d_zombies.borrow_mut());
                current
                    .into_values()
                    .filter(|nv| nv.d_rc.get() == 0)
                    .collect()
            };

            for nv in &zombies {
                // collect ONLY IF still zero
                if nv.d_rc.get() == 0 {
                    self.reclaimZombie(nv);
                }
            }
        }
    }

    /// Reclaim the given zombie (reference count 0): remove it from the pool,
    /// delete its attributes, decrement the reference counts of its children
    /// (which may zombify them), and free it. Only called from reclaimZombies().
    fn reclaimZombie(&self, nv: &Rc<NodeValue>) {
        Assert!(self.d_inReclaimZombies.get());
        Assert!(nv.d_rc.get() == 0);

        // remove from the pool
        let mk = nv.getMetaKind();
        if mk != metakind::VARIABLE && mk != metakind::NULLARY_OPERATOR {
            self.poolRemove(nv);
        }

        // whether exit is normal or exceptional, the NVReclaim dtor is
        // called and ensures that d_nodeUnderDeletion is set back to
        // NULL.
        let _rc = NVReclaim::new(&self.d_nodeUnderDeletion);
        *self.d_nodeUnderDeletion.borrow_mut() = Some(Rc::clone(nv));

        // remove attributes
        {
            // notify listeners of deleted node
            nv.d_rc.set(1); // so that TNode doesn't assert-fail
            // this would mean that one of the listeners stowed away
            // a reference to this node!
            Assert!(nv.d_rc.get() == 1);
        }
        nv.d_rc.set(0);
        self.d_attrManager.deleteAllAttributes(nv);

        // decr ref counts of children
        nv.decrRefCounts();
        if mk == metakind::CONSTANT {
            // Destroy (call the destructor for) the C++ type representing
            // the constant in this NodeValue.  This is needed for
            // e.g. cvc5::internal::Rational, since it has a gmp internal
            // representation that mallocs memory and should be cleaned
            // up.  (This won't delete a pointer value if used as a
            // constant, but then, you should probably use a smart-pointer
            // type for a constant payload.)
            metakind::deleteNodeValueConstant(nv);
        }
        // eikon: `free(nv)`: the memory goes with the last `Rc`.
    }

    /// It is safe to collect zombies.
    fn safeToReclaimZombies(&self) -> bool {
        !self.d_inReclaimZombies.get() && !self.d_attrManager.inGarbageCollection()
    }

    /// Create a variable with the given name and type.
    ///
    /// @note If `fresh` is true, no lookup is done on the name.  If you
    ///       mkVar("a", type) and then mkVar("a", type) again, you have will
    ///       have two variables.
    ///
    /// @warning This function is private to avoid internal uses of mkVar() from
    ///          within cvc5. Instead, the SkolemManager submodule is the
    ///          interface for constructing internal variables (see
    ///          expr/skolem_manager.h).
    ///
    /// @param name  The symbol of the variable.
    /// @param type  The type of the variable.
    /// @param fresh True to return a fresh variable. If false, it returns the
    ///              same variable for the given type and name.
    #[allow(dead_code)] // for SkolemManager and TermManager, its friends
    pub(crate) fn mkVar(&self, name: &str, r#type: &TypeNode, fresh: Option<bool>) -> Node {
        let fresh = fresh.unwrap_or(true);
        if fresh {
            let n: Node = NodeBuilder::new(self, Some(Kind::VARIABLE)).into();
            self.setAttribute(&n, TypeAttr, r#type.clone());
            self.setAttribute(&n, TypeCheckedAttr, true);
            self.setAttribute(&n, VarNameAttr, name.to_string());
            return n;
        }
        // Note that the constructed variable must have kind VARIABLE, not SKOLEM,
        // which is why this is not implemented as a case inside SkolemManager.
        let key = (name.to_string(), r#type.clone());
        let found = self.d_nfreshVars.borrow().get(&key).cloned();
        if let Some(v) = found {
            return v;
        }
        let n: Node = NodeBuilder::new(self, Some(Kind::VARIABLE)).into();
        self.setAttribute(&n, TypeAttr, r#type.clone());
        self.setAttribute(&n, TypeCheckedAttr, true);
        self.setAttribute(&n, VarNameAttr, name.to_string());
        let v = n;
        let old = self.d_nfreshVars.borrow_mut().insert(key, v.clone());
        drop(old);
        v
    }

    /// Create a variable with the given type.
    #[allow(dead_code)] // for SkolemManager and TermManager, its friends
    pub(crate) fn mkVar_type(r#type: &TypeNode) -> Node {
        let n: Node = NodeBuilder::new(&r#type.getNodeManager(), Some(Kind::VARIABLE)).into();
        n.setAttribute(TypeAttr, r#type.clone());
        n.setAttribute(TypeCheckedAttr, true);
        n
    }

    /// Make a new sort with the given name and arity.
    fn mkSortConstructorInternal(&self, name: &str, arity: usize) -> TypeNode {
        let mut nb = NodeBuilder::new(self, Some(Kind::SORT_TYPE));
        let r#type = nb.constructTypeNode();
        self.setAttribute(&r#type, VarNameAttr, name.to_string());
        if arity > 0 {
            self.setAttribute(&r#type, SortArityAttr, arity as u64);
        }
        r#type
    }
}

impl Drop for NodeManager {
    /// Destruct the node manager
    ///
    /// eikon: see the top of this file. The tables are cleared in cvc5's
    /// order; the NodeValues go with the pool.
    fn drop(&mut self) {
        // Destroy skolem and bound var manager before cleaning up attributes and
        // zombies
        self.d_skManager = None;
        self.d_bvManager = None;

        {
            let _dontGC = ScopedBool::new(&self.d_inReclaimZombies);
            // By this point, all SolverEngines should have been deleted, along with
            // all their attributes
            self.d_attrManager.deleteAllAttributes_all();
        }

        self.d_operators.take();

        self.d_unique_vars.borrow_mut().clear();

        self.d_tt_cache.d_children.borrow_mut().clear();
        *self.d_tt_cache.d_data.borrow_mut() = TypeNode::null();
        self.d_rt_cache.d_children.borrow_mut().clear();
        *self.d_rt_cache.d_data.borrow_mut() = TypeNode::null();

        // clear the datatypes and declared sorts
        self.d_dtypes.borrow_mut().clear();
        self.d_nfreshSorts.borrow_mut().clear();
        self.d_nfreshVars.borrow_mut().clear();

        Assert!(!self.d_attrManager.inGarbageCollection());

        self.d_maxedOut.borrow_mut().clear();
        self.d_zombies.borrow_mut().clear();
        self.d_nodeValuePool.borrow_mut().clear();
    }
}

// clang-format off
${metakind_mkConstDelete}
// clang-format off
