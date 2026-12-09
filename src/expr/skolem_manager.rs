//! Port of src/expr/skolem_manager.{h,cpp}.
//!
//! Utility for constructing and maintaining skolems.
//!
//! eikon: overloads told apart by their parameters take a suffix named for
//! the parameter (docs/porting.md): `mkSkolemFunction(id, cacheVal)` and
//! `mkSkolemFunction_cacheVals(id, cacheVals)`, `mkSkolemFunctionTyped` and
//! `mkSkolemFunctionTyped_cacheVals`, and `isSkolemFunction(k)` and
//! `isSkolemFunction_id(k, id, cacheVal)`, whose output parameters are
//! `&mut`. A default `Node::null()` is `None`. `getTypeFor` and
//! `getNumIndicesForSkolemId` leave out the identifiers that safe mode
//! excludes (include/cvc5/cvc5_skolem_id.rs), and `isCommutativeSkolemId`
//! leaves out `BAGS_DEQ_DIFF`. Trace output is not ported.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::expr::internal_skolem_id::{InternalSkolemId, SkolemFlags};
use crate::expr::kind::Kind;
use crate::expr::metakind::metakind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_builder::NodeBuilder;
use crate::expr::node_manager::NodeManager;
use crate::expr::node_manager_attributes::{TypeAttr, TypeCheckedAttr, VarNameAttr};
use crate::expr::sort_to_term::SortToTerm;
use crate::expr::type_node::TypeNode;
use crate::include::cvc5::cvc5_skolem_id::SkolemId;
use crate::util::hash::HashSet;
use crate::util::rational::Rational;
use crate::{Assert, Unimplemented, attribute};

struct OriginalFormAttributeId;
attribute!(OriginalFormAttribute = Attribute<OriginalFormAttributeId, Node>);

struct UnpurifiedFormAttributeId;
attribute!(UnpurifiedFormAttribute = Attribute<UnpurifiedFormAttributeId, Node>);

/// A manager for skolems that can be used in proofs. This is designed to be
/// a trusted interface for constructing variables of SKOLEM type, where one
/// must provide information that characterizes the skolem. This information
/// may either be:
/// (1) the term that the skolem purifies (`mkPurifySkolem`)
/// (2) an identifier (`mkSkolemFunction`) and a set of "cache values", which
/// can be seen as arguments to the skolem function. These are typically used for
/// implementing theory-specific inferences that introduce symbols that
/// are not interpreted by the theory (see SkolemId enum).
///
/// Note that (1) is a special instance of (2), where the purification skolem
/// for t is equivalent to calling mkSkolemFunction on SkolemId::PURIFY
/// and t.
///
/// If a variable cannot be associated with any of the above information,
/// the method `mkDummySkolem` may be used, which always constructs a fresh
/// skolem variable.
///
/// It is implemented by mapping terms to an attribute corresponding to their
/// "original form" as described below. Hence, this class does not impact the
/// reference counting of skolem variables which may be deleted if they are not
/// used.
///
/// To handle purification of witness terms, notice that the purification
/// skolem for (witness ((x T)) P) is equivalent to the skolem function:
///    (QUANTIFIERS_SKOLEMIZE (exists ((x T)) P) 0)
/// In other words, the purification for witness terms are equivalent to
/// the skolemization of their corresponding existential. This is currently only
/// used for eliminating witness terms coming from algorithms that introduce
/// them, e.g. BV/set instantiation. Unifying these two skolems is required
/// for ensuring proof checking succeeds for term formula removal on witness
/// terms.
///
/// The use of purification skolems and skolem functions avoid having to reason
/// about witness terms. This avoids several complications. In particular,
/// witness terms in most contexts should be seen as black boxes, converting
/// something to a witness term may have unintended consequences e.g. variable
/// shadowing. In contrast, converting to original form does not have these
/// complications. Furthermore, having original form greatly simplifies
/// reasoning in the proof in certain external proof formats, in particular, it
/// avoids the need to reason about identifiers for introduced variables for
/// the binders of witness terms.
pub struct SkolemManager {
    /// The associated node manager.
    ///
    /// eikon: a `Weak`, since the NodeManager owns this SkolemManager.
    d_nm: Weak<NodeManager>,
    /// Cache of skolem functions for mkSkolemFunction above.
    d_skolemFuns: RefCell<BTreeMap<(SkolemId, TypeNode, Node), Node>>,
    /// Backwards mapping of above
    d_skolemFunMap: RefCell<BTreeMap<Node, (SkolemId, TypeNode, Node)>>,
    /// A counter used to produce unique skolem names.
    ///
    /// Note that it is NOT incremented when skolems are created using
    /// SKOLEM_EXACT_NAME, so it is NOT a count of the skolems produced
    /// by this node manager.
    d_skolemCounter: Cell<usize>,
}

impl SkolemManager {
    pub fn new(nm: Weak<NodeManager>) -> SkolemManager {
        SkolemManager {
            d_nm: nm,
            d_skolemFuns: RefCell::new(BTreeMap::new()),
            d_skolemFunMap: RefCell::new(BTreeMap::new()),
            d_skolemCounter: Cell::new(0),
        }
    }

    /// eikon: `d_nm`, which a `Weak` holds.
    fn d_nm(&self) -> Rc<NodeManager> {
        self.d_nm
            .upgrade()
            .expect("the NodeManager is being destroyed")
    }

    /// Make purification skolem. This skolem is unique for each t, which we
    /// implement via an attribute on t. This attribute is used to ensure to
    /// associate a unique skolem for each t.
    ///
    /// Notice that a purification skolem is trivial to justify (via
    /// SKOLEM_INTRO), and hence it does not require a proof generator.
    ///
    /// Notice that we do not convert t to original form in this call. Thus,
    /// in very rare cases, two Skolems may be introduced that have the same
    /// original form. For example, let k be the skolem introduced to eliminate
    /// (ite A B C). Then, asking for the purify skolem for:
    ///  (ite (ite A B C) D E) and (ite k D E)
    /// will return two different Skolems.
    ///
    /// @param t The term to purify
    /// @return The purification skolem for t
    pub fn mkPurifySkolem(t: &Node) -> Node {
        let nm = t.getNodeManager();
        let skm = nm.getSkolemManager();
        // We do not recursively compute the original form of t here
        //
        // eikon: t is the one cache value. cvc5's `{t}` calls the overload
        // with one cache value, which splits an SEXPR into its children
        // (docs/cvc5-changes.md, "`mkPurifySkolem` splits a symbolic
        // expression").
        skm.mkSkolemFunction_cacheVals(SkolemId::PURIFY, std::slice::from_ref(t))
    }

    /// Make skolem function. This method should be used for creating fixed
    /// skolem functions of the forms described in SkolemId. The user of this
    /// method is responsible for providing a proper type for the identifier that
    /// matches the description of id.
    /// This can be done from the function
    /// `SkolemManager::getTypeFor`.
    /// Skolem functions are useful for modelling
    /// the behavior of partial functions, or for theory-specific inferences that
    /// introduce fresh variables.
    ///
    /// A skolem function is not given a formal semantics in terms of a witness
    /// term, nor is it a purification skolem, thus it does not fall into the two
    /// categories of skolems above. This method is motivated by convenience, as
    /// the user of this method does not require constructing canonical variables
    /// for witness terms.
    ///
    /// The returned skolem is an ordinary skolem variable that can be used
    /// e.g. in APPLY_UF terms when tn is a function type.
    ///
    /// Notice that we do not insist that tn is a function type. A user of this
    /// method may construct a canonical (first-order) skolem using this method
    /// as well.
    ///
    /// @param id The identifier of the skolem function
    /// @param cacheVal A cache value. The returned skolem function will be
    /// unique to the pair (id, cacheVal). This value is required, for instance,
    /// for skolem functions that are in fact families of skolem functions,
    /// e.g. the wrongly applied case of selectors.
    /// @return The skolem function.
    pub fn mkSkolemFunction(&self, id: SkolemId, cacheVal: Option<&Node>) -> Node {
        let mut cvals: Vec<Node> = Vec::new();
        if let Some(cacheVal) = cacheVal
            && !cacheVal.isNull()
        {
            if cacheVal.getKind() == Kind::SEXPR {
                cvals.extend(cacheVal.begin().map(Node::from));
            } else {
                cvals.push(cacheVal.clone());
            }
        }
        self.mkSkolemFunction_cacheVals(id, &cvals)
    }

    /// Same as above, with multiple cache values.
    /// @param id The identifier of the skolem function
    /// @param cacheVals A vector of cache values.
    /// @return The skolem function.
    pub fn mkSkolemFunction_cacheVals(&self, id: SkolemId, cacheVals: &[Node]) -> Node {
        let ctn = self.getTypeFor(id, cacheVals);
        Assert!(!ctn.isNull());
        self.mkSkolemFunctionTyped_cacheVals(id, &ctn, cacheVals)
    }

    /// Same as above, with multiple cache values and an internal skolem id.
    /// This will call mkSkolemFunction where the (external) id is
    /// SkolemId::INTERNAL. The type is provided explicitly.
    pub fn mkInternalSkolemFunction(
        &self,
        id: InternalSkolemId,
        tn: &TypeNode,
        cacheVals: Option<&[Node]>,
    ) -> Node {
        let cacheVals = cacheVals.unwrap_or(&[]);
        let mut cvals: Vec<Node> = Vec::new();
        cvals.push(self.d_nm().mkConstInt(&Rational::from(id as u32)));
        cvals.extend(cacheVals.iter().cloned());
        self.mkSkolemFunctionTyped_cacheVals(SkolemId::INTERNAL, tn, &cvals)
    }

    /// Is the given skolem identifier commutative, in the sense that its
    /// arguments can be reordered? If this method returns true, then
    /// we sort the arguments to the skolem upon construction via the API.
    pub fn isCommutativeSkolemId(id: SkolemId) -> bool {
        matches!(
            id,
            SkolemId::ARRAY_DEQ_DIFF | SkolemId::SETS_DEQ_DIFF | SkolemId::STRINGS_DEQ_DIFF
        )
    }

    /// Same as mkSkolemFunction, with explicit type
    fn mkSkolemFunctionTyped(&self, id: SkolemId, tn: &TypeNode, cacheVal: Option<&Node>) -> Node {
        let cacheVal: Node = cacheVal.cloned().unwrap_or_else(Node::null);
        let key = (id, tn.clone(), cacheVal.clone());
        let found = self.d_skolemFuns.borrow().get(&key).cloned();
        match found {
            None => {
                // We use @ as a prefix, which follows the SMT-LIB standard indicating
                // internal symbols starting with @ or . are reserved for internal use.
                //
                // Print internal skolems by the internal identifier, otherwise all would
                // be @INTERNAL_*.
                let ss = if id == SkolemId::INTERNAL {
                    let cval = if cacheVal.getKind() == Kind::SEXPR {
                        Node::from(&cacheVal[0])
                    } else {
                        cacheVal.clone()
                    };
                    Assert!(cval.getKind() == Kind::CONST_INTEGER);
                    let r: Rational = cval.getConst::<Rational>().clone();
                    Assert!(r.sgn() >= 0 && r.getNumerator().fitsUnsignedInt());
                    format!(
                        "@{}",
                        InternalSkolemId::new(r.getNumerator().toUnsignedInt())
                    )
                } else {
                    format!("@{}", id)
                };
                let k = self.mkSkolemNode(Kind::SKOLEM, &ss, tn, None);
                if id == SkolemId::PURIFY {
                    Assert!(cacheVal.getType(None) == *tn);
                    // set unpurified form attribute for k
                    k.setAttribute(UnpurifiedFormAttribute, cacheVal.clone());
                    // the original form of k can be computed by calling getOriginalForm, but
                    // it is not computed here
                }
                self.d_skolemFuns
                    .borrow_mut()
                    .insert(key.clone(), k.clone());
                self.d_skolemFunMap.borrow_mut().insert(k.clone(), key);
                k
            }
            Some(k) => k,
        }
    }

    /// Same as above, with multiple cache values and explicit Type
    fn mkSkolemFunctionTyped_cacheVals(
        &self,
        id: SkolemId,
        tn: &TypeNode,
        cacheVals: &[Node],
    ) -> Node {
        let mut cacheVal = Node::null();
        // use null node if cacheVals is empty
        if !cacheVals.is_empty() {
            cacheVal = if cacheVals.len() == 1 {
                cacheVals[0].clone()
            } else {
                self.d_nm().mkNode(Kind::SEXPR, cacheVals)
            };
        }
        self.mkSkolemFunctionTyped(id, tn, Some(&cacheVal))
    }

    /// Is k a skolem function? Returns true if k was generated by the above
    /// call.
    pub fn isSkolemFunction(k: &TNode) -> bool {
        k.getKind() == Kind::SKOLEM
    }

    /// Is k a skolem function? Returns true if k was generated by the above
    /// call. Updates the arguments to the values used when constructing it.
    pub fn isSkolemFunction_id(k: &TNode, id: &mut SkolemId, cacheVal: &mut Node) -> bool {
        let nm = k.getNodeManager();
        let skm = nm.getSkolemManager();
        if k.getKind() != Kind::SKOLEM {
            return false;
        }
        let map = skm.d_skolemFunMap.borrow();
        let it = map.get(&Node::from(k));
        Assert!(it.is_some());
        let (i, _, c) = it.unwrap();
        *id = *i;
        *cacheVal = c.clone();
        true
    }

    /// @param k The skolem.
    /// @return skolem function id for k.
    pub fn getId(&self, k: &TNode) -> SkolemId {
        let mut id = SkolemId::NONE;
        let mut cacheVal = Node::null();
        if SkolemManager::isSkolemFunction_id(k, &mut id, &mut cacheVal) {
            return id;
        }
        SkolemId::NONE
    }

    /// @param k The skolem.
    /// @return The list of skolem indices for k.
    pub fn getIndices(&self, k: &TNode) -> Vec<Node> {
        let mut vec: Vec<Node> = Vec::new();
        let mut id = SkolemId::NONE;
        let mut cacheVal = Node::null();
        if SkolemManager::isSkolemFunction_id(k, &mut id, &mut cacheVal) && !cacheVal.isNull() {
            if cacheVal.getKind() == Kind::SEXPR {
                vec.extend(cacheVal.begin().map(Node::from));
            } else {
                vec.push(cacheVal);
            }
        }
        vec
    }

    /// @param k The skolem.
    /// @return the internal skolem function id, for skolem k whose id is
    /// SkolemId::INTERNAL.
    pub fn getInternalId(&self, k: &TNode) -> InternalSkolemId {
        let mut id = SkolemId::NONE;
        let mut cacheVal = Node::null();
        // if its an internal skolem
        if SkolemManager::isSkolemFunction_id(k, &mut id, &mut cacheVal) && id == SkolemId::INTERNAL
        {
            Assert!(!cacheVal.isNull());
            let cval = if cacheVal.getKind() == Kind::SEXPR {
                Node::from(&cacheVal[0])
            } else {
                cacheVal.clone()
            };
            Assert!(cval.getKind() == Kind::CONST_INTEGER);
            let r: Rational = cval.getConst::<Rational>().clone();
            Assert!(r.sgn() >= 0 && r.getNumerator().fitsUnsignedInt());
            return InternalSkolemId::new(r.getNumerator().toUnsignedInt());
        }
        InternalSkolemId::NONE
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
    pub fn mkDummySkolem(
        &self,
        prefix: &str,
        r#type: &TypeNode,
        flags: Option<SkolemFlags>,
    ) -> Node {
        self.mkSkolemNode(Kind::DUMMY_SKOLEM, prefix, r#type, flags)
    }

    /// Returns true if n is a skolem that stands for an abstract value
    pub fn isAbstractValue(&self, n: &TNode) -> bool {
        self.getInternalId(n) == InternalSkolemId::ABSTRACT_VALUE
    }

    /// Convert to original form, which recursively replaces all skolems terms in
    /// n by the term they purify.
    ///
    /// @param n The term or formula to convert to original form described above
    /// @return n in original form.
    pub fn getOriginalForm(n: &Node) -> Node {
        if n.isNull() {
            return n.clone();
        }
        let ofa = OriginalFormAttribute;
        let ufa = UnpurifiedFormAttribute;
        let nm = n.getNodeManager();
        let mut visited: HashSet<TNode> = HashSet::default();
        let mut visit: Vec<TNode> = Vec::new();
        let mut cur: TNode;
        visit.push(TNode::from(n));
        // eikon: cvc5's `do { ... } while (!visit.empty());`, as a `while`,
        // since `visit` is not empty here; a `continue` goes to the condition
        // in both.
        while !visit.is_empty() {
            cur = visit.last().unwrap().clone();
            if cur.hasAttribute(ofa) {
                visit.pop();
                continue;
            } else if cur.hasAttribute(ufa) {
                // if it has an unpurified form, compute the original form of it
                let ucur: Node = cur.getAttribute(ufa);
                if ucur.hasAttribute(ofa) {
                    // Already computed, set. This always happens after cur is visited
                    // again after computing the original form of its unpurified form.
                    let ucuro: Node = ucur.getAttribute(ofa);
                    cur.setAttribute(ofa, ucuro);
                    visit.pop();
                } else {
                    // visit ucur then visit cur again
                    visit.push(TNode::from(&ucur));
                }
                continue;
            } else if cur.getNumChildren() == 0 {
                cur.setAttribute(ofa, Node::from(&cur));
                visit.pop();
                continue;
            }
            if !visited.contains(&cur) {
                visited.insert(cur.clone());
                if cur.getMetaKind() == metakind::PARAMETERIZED {
                    visit.push(TNode::from(&cur.getOperator()));
                }
                visit.extend(cur.begin().cloned());
                continue;
            }
            visit.pop();
            let mut ret = Node::from(&cur);
            let mut childChanged = false;
            let mut children: Vec<Node> = Vec::new();
            if cur.getMetaKind() == metakind::PARAMETERIZED {
                let oon: Node = cur.getOperator().getAttribute(ofa);
                Assert!(!oon.isNull());
                childChanged = childChanged || cur.getOperator() != oon;
                children.push(oon);
            }
            for cn in &cur {
                let ocn: Node = cn.getAttribute(ofa);
                Assert!(!ocn.isNull());
                childChanged = childChanged || *cn != *ocn;
                children.push(ocn);
            }
            if childChanged {
                ret = nm.mkNode(cur.getKind(), &children);
            }
            cur.setAttribute(ofa, ret);
        }
        let on: Node = n.getAttribute(ofa);
        on
    }

    /// Convert to unpurified form, which returns the term that k purifies. This
    /// is literally the term that was passed as an argument to mkPurify on the
    /// call that created k. In contrast to getOriginalForm, this is not
    /// recursive w.r.t. skolems, so that the term purified by k may itself
    /// contain purification skolems that are not expanded.
    ///
    /// @param k The skolem to convert to unpurified form
    /// @return the unpurified form of k.
    pub fn getUnpurifiedForm(k: &Node) -> Node {
        let ufa = UnpurifiedFormAttribute;
        if k.hasAttribute(ufa) {
            return k.getAttribute(ufa);
        }
        k.clone()
    }

    /// Create a skolem constant with the given name, type, and comment.
    ///
    /// This method is intentionally private. To create skolems, one should
    /// call a public method from SkolemManager for allocating a skolem in a
    /// proper way, or otherwise use SkolemManager::mkDummySkolem.
    fn mkSkolemNode(
        &self,
        k: Kind,
        prefix: &str,
        r#type: &TypeNode,
        flags: Option<SkolemFlags>,
    ) -> Node {
        let flags = flags.unwrap_or(SkolemFlags::SKOLEM_DEFAULT);
        let n: Node = NodeBuilder::new(&self.d_nm(), Some(k)).into();
        if (flags & SkolemFlags::SKOLEM_EXACT_NAME) == SkolemFlags::SKOLEM_EXACT_NAME {
            n.setAttribute(VarNameAttr, prefix.to_string());
        } else {
            let counter = self.d_skolemCounter.get() + 1;
            self.d_skolemCounter.set(counter);
            let name = format!("{}_{}", prefix, counter);
            n.setAttribute(VarNameAttr, name);
        }
        n.setAttribute(TypeAttr, r#type.clone());
        n.setAttribute(TypeCheckedAttr, true);
        n
    }

    /// Get type for skolem
    fn getTypeFor(&self, id: SkolemId, cacheVals: &[Node]) -> TypeNode {
        let d_nm = self.d_nm();
        match id {
            // Type(cacheVals[0]), i.e skolems that return same type as first argument
            SkolemId::PURIFY => {
                Assert!(!cacheVals.is_empty());
                cacheVals[0].getType(None)
            }
            SkolemId::GROUND_TERM
            | SkolemId::ARITH_VTS_INFINITY
            | SkolemId::ARITH_VTS_INFINITY_FREE => {
                Assert!(cacheVals[0].getKind() == Kind::SORT_TO_TERM);
                cacheVals[0].getConst::<SortToTerm>().getType().clone()
            }
            // real -> real function
            SkolemId::DIV_BY_ZERO => {
                let rtype = d_nm.realType();
                d_nm.mkFunctionType(&rtype, &rtype)
            }
            // real skolems
            SkolemId::ARITH_VTS_DELTA | SkolemId::ARITH_VTS_DELTA_FREE => d_nm.realType(),
            // int -> int function
            SkolemId::INT_DIV_BY_ZERO
            | SkolemId::MOD_BY_ZERO
            | SkolemId::STRINGS_OCCUR_INDEX
            | SkolemId::STRINGS_OCCUR_INDEX_RE
            | SkolemId::STRINGS_STOI_RESULT
            | SkolemId::STRINGS_ITOS_RESULT => {
                let itype = d_nm.integerType();
                d_nm.mkFunctionType(&itype, &itype)
            }
            SkolemId::BV_EMPTY => d_nm.mkBitVectorType(0),
            // int -> Type(args[0])
            SkolemId::STRINGS_REPLACE_ALL_RESULT | SkolemId::STRINGS_REPLACE_RE_ALL_RESULT => {
                Assert!(cacheVals.len() == 3);
                let itype = d_nm.integerType();
                d_nm.mkFunctionType(&itype, &cacheVals[0].getType(None))
            }
            // integer skolems
            SkolemId::STRINGS_NUM_OCCUR
            | SkolemId::STRINGS_NUM_OCCUR_RE
            | SkolemId::STRINGS_DEQ_DIFF
            | SkolemId::STRINGS_STOI_NON_DIGIT => d_nm.integerType(),
            // string skolems
            SkolemId::RE_UNFOLD_POS_COMPONENT => d_nm.stringType(),
            SkolemId::ARRAY_DEQ_DIFF => {
                Assert!(cacheVals.len() == 2);
                let atype = cacheVals[0].getType(None);
                Assert!(atype.isArray());
                atype.getArrayIndexType()
            }
            SkolemId::QUANTIFIERS_SKOLEMIZE => {
                Assert!(cacheVals.len() == 2);
                Assert!(cacheVals[0].getKind() == Kind::FORALL);
                Assert!(cacheVals[1].getKind() == Kind::CONST_INTEGER);
                let r = cacheVals[1].getConst::<Rational>();
                Assert!(r.getNumerator().fitsUnsignedInt());
                let i = r.getNumerator().toUnsignedInt() as usize;
                Assert!(i < cacheVals[0][0].getNumChildren());
                cacheVals[0][0][i].getType(None)
            }
            SkolemId::WITNESS_STRING_LENGTH => {
                Assert!(cacheVals.len() == 3);
                Assert!(cacheVals[0].getKind() == Kind::SORT_TO_TERM);
                Assert!(cacheVals[1].getKind() == Kind::CONST_INTEGER);
                Assert!(cacheVals[2].getKind() == Kind::CONST_INTEGER);
                cacheVals[0].getConst::<SortToTerm>().getType().clone()
            }
            SkolemId::WITNESS_INV_CONDITION => {
                Assert!(cacheVals.len() == 1);
                Assert!(cacheVals[0].getKind() == Kind::EXISTS);
                Assert!(cacheVals[0][0].getNumChildren() == 1);
                cacheVals[0][0][0].getType(None)
            }
            // skolems that return the set element type
            SkolemId::SETS_DEQ_DIFF => {
                Assert!(!cacheVals.is_empty());
                let stype = cacheVals[0].getType(None);
                Assert!(stype.getNumChildren() == 1);
                stype.index(0)
            }
            SkolemId::SHARED_SELECTOR => {
                Assert!(cacheVals.len() == 3);
                Assert!(cacheVals[0].getKind() == Kind::SORT_TO_TERM);
                Assert!(cacheVals[1].getKind() == Kind::SORT_TO_TERM);
                let dtt = cacheVals[0].getConst::<SortToTerm>().getType().clone();
                let t = cacheVals[1].getConst::<SortToTerm>().getType().clone();
                d_nm.mkSelectorType(&dtt, &t)
            }
            //
            _ => TypeNode::null(),
        }
    }

    /// Get the number of indices for a skolem id.
    /// @param id The skolem id.
    /// @return The number of indices for the skolem id.
    pub fn getNumIndicesForSkolemId(&self, id: SkolemId) -> usize {
        match id {
            // Number of skolem indices: 0
            SkolemId::ARITH_VTS_DELTA
            | SkolemId::ARITH_VTS_DELTA_FREE
            | SkolemId::BV_EMPTY
            | SkolemId::DIV_BY_ZERO
            | SkolemId::INT_DIV_BY_ZERO
            | SkolemId::MOD_BY_ZERO => 0,

            // Number of skolem indices: 1
            SkolemId::PURIFY
            | SkolemId::GROUND_TERM
            | SkolemId::ARITH_VTS_INFINITY
            | SkolemId::ARITH_VTS_INFINITY_FREE
            | SkolemId::WITNESS_INV_CONDITION
            | SkolemId::STRINGS_ITOS_RESULT
            | SkolemId::STRINGS_STOI_RESULT
            | SkolemId::STRINGS_STOI_NON_DIGIT => 1,

            // Number of skolem indices: 2
            SkolemId::ARRAY_DEQ_DIFF
            | SkolemId::QUANTIFIERS_SKOLEMIZE
            | SkolemId::STRINGS_NUM_OCCUR
            | SkolemId::STRINGS_OCCUR_INDEX
            | SkolemId::STRINGS_NUM_OCCUR_RE
            | SkolemId::STRINGS_OCCUR_INDEX_RE
            | SkolemId::STRINGS_DEQ_DIFF
            | SkolemId::SETS_DEQ_DIFF => 2,

            // Number of skolem indices: 3
            SkolemId::SHARED_SELECTOR
            | SkolemId::WITNESS_STRING_LENGTH
            | SkolemId::STRINGS_REPLACE_ALL_RESULT
            | SkolemId::STRINGS_REPLACE_RE_ALL_RESULT
            | SkolemId::RE_UNFOLD_POS_COMPONENT => 3,

            _ => Unimplemented!("Unknown skolem kind {}", id),
        }
    }
}
