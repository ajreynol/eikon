//! Port of src/theory/sets/solver_state.{h,cpp}.
//!
//! SolverState derives from TheoryState, so it holds that class's members
//! (`base`) and implements its trait (docs/porting.md, "Inheritance and
//! virtual methods"). What cvc5 keeps in `std::map`s is in `BTreeMap`s, which
//! iterate in the same order, behind `RefCell`s, as the methods take `&self`.
//! The getters that return a reference in cvc5 return a copy, since their
//! callers send lemmas while they iterate, and a lemma can come back here
//! (its terms are preregistered, and their merges update the membership
//! lists).
//!
//! Left out, as safe mode never reaches them (docs/porting.md, "Safe mode
//! decides the scope"):
//! - the cases of `registerTerm` for the kinds that safe mode excludes
//!   (the universe set, `set.filter`, `set.map`, `rel.group` and set
//!   comprehension), with what they fill and the getters that read it:
//!   `d_eqc_univset` and `getUnivSetEqClass`, `d_filterTerms` and
//!   `getFilterTerms`, `d_mapTerms`, `d_mapSkolemElements`, `getMapTerms`,
//!   `getMapSkolemElements` and `registerMapSkolemElement`, `d_groupTerms`,
//!   `d_partElementSkolems`, `getGroupTerms`, `registerPartElementSkolem` and
//!   `getPartElementSkolems`, and `d_compSets`, `d_allCompSets` and both
//!   `getComprehensionSets`;
//! - what only the cardinality solver, the relations solver and the
//!   universe set read: `d_congruent` with `getCongruent` and `isCongruent`,
//!   `d_var_set` with `getVariableSet`, `getBinaryOpTerm`, `hasMembers`,
//!   `getBinaryOpIndex(Kind)`, `getSetsEqClasses(TypeNode)`, and
//!   `getSingletonEqClass`, which otherwise only trace output reads. Without
//!   `d_var_set`, the case of `registerTerm` for leaves only lists `set.choose`
//!   terms, and the skolem cache, which it asks whether a leaf is one of its
//!   skolems, is not kept (`d_skCache`).
//!
//! Trace output is omitted, as in the safe build.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::collections::btree_map::Entry;
use std::rc::Rc;

use crate::context::cdhashmap::CDHashMap;
use crate::expr::node::{Node, TNode};
use crate::expr::type_node::TypeNode;
use crate::smt::env::Env;
use crate::theory::theory_state::{TheoryState, TheoryState_data};
use crate::theory::valuation::Valuation;
use crate::{Assert, DebugUnhandled, Kind};

type NodeIntMap = CDHashMap<Node, usize>;

/// Sets state
///
/// The purpose of this class is to maintain information concerning the
/// current set of assertions during a full effort check.
///
/// During a full effort check, the solver for theory of sets should call:
///   reset; ( registerEqc | registerTerm )*
/// to initialize the information in this class regarding full effort checks.
/// Other query calls are then valid for the remainder of the full effort
/// check.
pub struct SolverState {
    base: TheoryState_data,
    /// constants
    d_true: Node,
    d_false: Node,
    /// The list of all equivalence classes of type set in the current context
    d_set_eqc: RefCell<Vec<Node>>,
    /// Maps types to the equivalence class containing empty set of that type
    d_eqc_emptyset: RefCell<BTreeMap<TypeNode, Node>>,
    /// Maps equivalence classes to a singleton set that exists in it.
    d_eqc_singleton: RefCell<BTreeMap<Node, Node>>,
    /// Map from equivalence classes to the list of non-variable sets in it
    d_nvar_sets: RefCell<BTreeMap<Node, Vec<Node>>>,
    /// polarity memberships
    ///
    /// d_pol_mems[0] maps equivalence class to their positive membership list
    /// with explanations (see getMembers), d_pol_mems[1] maps equivalence
    /// classes to their negative memberships.
    d_pol_mems: [RefCell<BTreeMap<Node, BTreeMap<Node, Node>>>; 2],
    // -------------------------------- term indices
    /// Term index for SET_MEMBER
    ///
    /// A term index maps equivalence class representatives to the
    /// representative of their congruence class.
    ///
    /// For example, the term index for member may contain an entry
    /// [ r1 -> r2 -> (member t1 t2) ] where r1 and r2 are representatives of
    /// their equivalence classes, (member t1 t2) is the representative of its
    /// congruence class, and r1=t1 and r2=t2 hold in the current context.
    d_members_index: RefCell<BTreeMap<Node, BTreeMap<Node, Node>>>,
    /// Term index for SET_SINGLETON
    d_singleton_index: RefCell<BTreeMap<Node, Node>>,
    /// Indices for the binary kinds INTERSECT, SET_MINUS and SET_UNION.
    d_bop_index: RefCell<BTreeMap<Kind, BTreeMap<Node, BTreeMap<Node, Node>>>>,
    // -------------------------------- end term indices
    /// List of operators per kind
    d_op_list: RefCell<BTreeMap<Kind, Vec<Node>>>,
    //--------------------------------- SAT-context-dependent member list
    /// Map from representatives r of set equivalence classes to atoms of the
    /// form (member x s) where s is in the equivalence class of r.
    d_members_data: RefCell<BTreeMap<Node, Vec<Node>>>,
    /// A (SAT-context-dependent) number of members in the above map
    d_members: NodeIntMap,
    //--------------------------------- end
}

impl SolverState {
    pub fn new(env: &Rc<Env>, val: &Valuation) -> Self {
        let base = TheoryState_data::new(env, val);
        let d_members = CDHashMap::new(&base.base.context());
        let nm = base.base.nodeManager();
        Self {
            d_true: nm.mkConst(&true),
            d_false: nm.mkConst(&false),
            base,
            d_set_eqc: RefCell::new(Vec::new()),
            d_eqc_emptyset: RefCell::new(BTreeMap::new()),
            d_eqc_singleton: RefCell::new(BTreeMap::new()),
            d_nvar_sets: RefCell::new(BTreeMap::new()),
            d_pol_mems: [RefCell::new(BTreeMap::new()), RefCell::new(BTreeMap::new())],
            d_members_index: RefCell::new(BTreeMap::new()),
            d_singleton_index: RefCell::new(BTreeMap::new()),
            d_bop_index: RefCell::new(BTreeMap::new()),
            d_op_list: RefCell::new(BTreeMap::new()),
            d_members_data: RefCell::new(BTreeMap::new()),
            d_members,
        }
    }

    //-------------------------------- initialize per check
    /// reset, clears the data structures maintained by this class.
    pub fn reset(&self) {
        self.d_set_eqc.borrow_mut().clear();
        self.d_eqc_emptyset.borrow_mut().clear();
        self.d_eqc_singleton.borrow_mut().clear();
        self.d_nvar_sets.borrow_mut().clear();
        self.d_pol_mems[0].borrow_mut().clear();
        self.d_pol_mems[1].borrow_mut().clear();
        self.d_members_index.borrow_mut().clear();
        self.d_singleton_index.borrow_mut().clear();
        self.d_bop_index.borrow_mut().clear();
        self.d_op_list.borrow_mut().clear();
    }

    /// register equivalence class whose type is tn
    pub fn registerEqc(&self, tn: &TypeNode, r: &Node) {
        if tn.isSet() {
            self.d_set_eqc.borrow_mut().push(r.clone());
        }
    }

    /// register term n of type tnn in the equivalence class of r
    pub fn registerTerm(&self, r: &Node, tnn: &TypeNode, n: &Node) {
        let nk = n.getKind();
        let polarityIndex: i32 = if *r == self.d_true {
            0
        } else if *r == self.d_false {
            1
        } else {
            -1
        };
        let ee = self.base.ee();
        if nk == Kind::SET_MEMBER {
            if r.isConst() {
                let s = Node::from(&ee.getRepresentative(&n[1]));
                let x = Node::from(&ee.getRepresentative(&n[0]));
                if polarityIndex != -1 {
                    self.d_pol_mems[polarityIndex as usize]
                        .borrow_mut()
                        .entry(s.clone())
                        .or_default()
                        .entry(x.clone())
                        .or_insert_with(|| n.clone());
                    let mut mi = self.d_members_index.borrow_mut();
                    if let Entry::Vacant(e) = mi.entry(s).or_default().entry(x) {
                        e.insert(n.clone());
                        self.d_op_list
                            .borrow_mut()
                            .entry(Kind::SET_MEMBER)
                            .or_default()
                            .push(n.clone());
                    }
                } else {
                    DebugUnhandled!();
                }
            }
        } else if nk == Kind::SET_SINGLETON
            || nk == Kind::SET_UNION
            || nk == Kind::SET_INTER
            || nk == Kind::SET_MINUS
            || nk == Kind::SET_EMPTY
        {
            if nk == Kind::SET_SINGLETON {
                let re = Node::from(&ee.getRepresentative(&n[0]));
                if let Entry::Vacant(e) = self.d_singleton_index.borrow_mut().entry(re) {
                    e.insert(n.clone());
                    self.d_eqc_singleton
                        .borrow_mut()
                        .insert(r.clone(), n.clone());
                    self.d_op_list
                        .borrow_mut()
                        .entry(Kind::SET_SINGLETON)
                        .or_default()
                        .push(n.clone());
                }
                // eikon: cvc5 records n as congruent to the indexed
                // singleton here (d_congruent, see the header)
            } else if nk == Kind::SET_EMPTY {
                self.d_eqc_emptyset
                    .borrow_mut()
                    .insert(tnn.clone(), r.clone());
            } else {
                let r1 = Node::from(&ee.getRepresentative(&n[0]));
                let r2 = Node::from(&ee.getRepresentative(&n[1]));
                let mut boi = self.d_bop_index.borrow_mut();
                let bk = boi.entry(nk).or_default();
                let added = if let Entry::Vacant(e) = bk.entry(r1).or_default().entry(r2) {
                    e.insert(n.clone());
                    true
                } else {
                    false
                };
                if added {
                    self.d_op_list
                        .borrow_mut()
                        .entry(nk)
                        .or_default()
                        .push(n.clone());
                } else {
                    // eikon: cvc5 records n as congruent to the indexed term
                    // here (d_congruent, see the header)
                    // consider it regardless of whether congruent
                    bk.entry(Node::from(&n[0]))
                        .or_default()
                        .insert(Node::from(&n[1]), n.clone());
                }
            }
            self.d_nvar_sets
                .borrow_mut()
                .entry(r.clone())
                .or_default()
                .push(n.clone());
        } else if nk == Kind::SET_CHOOSE {
            // for computing the care graph
            self.d_op_list
                .borrow_mut()
                .entry(nk)
                .or_default()
                .push(n.clone());
            // eikon: cvc5 records the first leaf or set.choose term of a set
            // equivalence class as its variable set here (d_var_set, see the
            // header)
        }
    }
    //-------------------------------- end initialize per check

    /// add equality to explanation
    ///
    /// This adds a = b to exp if a and b are syntactically disequal. The
    /// equality a = b should hold in the current context.
    pub fn addEqualityToExp(&self, a: &Node, b: &Node, exp: &mut Vec<Node>) {
        if a != b {
            Assert!(self.areEqual(&TNode::from(a), &TNode::from(b)));
            exp.push(a.eqNode(b));
        }
    }

    /// Is formula n entailed to have polarity pol in the current context?
    pub fn isEntailed(&self, n: &Node, polarity: bool) -> bool {
        if n.getKind() == Kind::NOT {
            return self.isEntailed(&Node::from(&n[0]), !polarity);
        } else if n.getKind() == Kind::EQUAL {
            if polarity {
                return self.areEqual(&n[0], &n[1]);
            }
            return self.areDisequal(&n[0], &n[1]);
        } else if n.getKind() == Kind::SET_MEMBER {
            let pv = if polarity {
                &self.d_true
            } else {
                &self.d_false
            };
            if self.areEqual(&TNode::from(n), &TNode::from(pv)) {
                return true;
            }
            // check members cache
            let ee = self.base.ee();
            if polarity && ee.hasTerm(&n[1]) {
                let r = ee.getRepresentative(&n[1]);
                if self.isMember(&n[0], &r) {
                    return true;
                }
            }
        } else if n.getKind() == Kind::AND || n.getKind() == Kind::OR {
            let conj = (n.getKind() == Kind::AND) == polarity;
            for nc in n.begin() {
                let isEnt = self.isEntailed(&Node::from(nc), polarity);
                if isEnt != conj {
                    return !conj;
                }
            }
            return conj;
        } else if n.isConst() {
            return (polarity && *n == self.d_true) || (!polarity && *n == self.d_false);
        }
        false
    }

    /// Is the disequality between sets s and t entailed in the current
    /// context?
    pub fn isSetDisequalityEntailed(&self, r1: &Node, r2: &Node) -> bool {
        Assert!(
            self.base.ee().hasTerm(&TNode::from(r1))
                && self.base.ee().getRepresentative(&TNode::from(r1)) == *r1
        );
        Assert!(
            self.base.ee().hasTerm(&TNode::from(r2))
                && self.base.ee().getRepresentative(&TNode::from(r2)) == *r2
        );
        let tn = r1.getType(None);
        let re = self.getEmptySetEqClass(&tn);
        for e in 0..2 {
            let a = if e == 0 { r1 } else { r2 };
            let b = if e == 0 { r2 } else { r1 };
            if self.isSetDisequalityEntailedInternal(a, b, &re) {
                return true;
            }
        }
        false
    }

    /// Get the equivalence class of the empty set of type tn, or null if it
    /// does not exist as a term in the current context.
    pub fn getEmptySetEqClass(&self, tn: &TypeNode) -> Node {
        self.d_eqc_emptyset
            .borrow()
            .get(tn)
            .cloned()
            .unwrap_or_else(Node::null)
    }

    /// Get the list of all equivalence classes of set terms
    pub fn getSetsEqClasses(&self) -> Vec<Node> {
        self.d_set_eqc.borrow().clone()
    }

    /// Get the list of non-variable sets that exists in the equivalence
    /// class whose representative is r.
    pub fn getNonVariableSets(&self, r: &Node) -> Vec<Node> {
        self.d_nvar_sets
            .borrow()
            .get(r)
            .cloned()
            .unwrap_or_default()
    }

    /// Get (positive) members of the set equivalence class r
    ///
    /// The members are return as a map, which maps members to their
    /// explanation. For example, if x = y, (member 5 y), (member 6 x), then
    /// getMembers(x) returns the map [ 5 -> (member 5 y), 6 -> (member 6 x)].
    pub fn getMembers(&self, r: &Node) -> BTreeMap<Node, Node> {
        Assert!(*r == self.getRepresentative(&TNode::from(r)));
        self.getMembersInternal(r, 0)
    }

    /// Get negative members of the set equivalence class r, similar to above
    pub fn getNegativeMembers(&self, r: &Node) -> BTreeMap<Node, Node> {
        Assert!(*r == self.getRepresentative(&TNode::from(r)));
        self.getMembersInternal(r, 1)
    }

    /// Get binary operator index
    ///
    /// This returns a mapping from binary operator kinds (INTERSECT,
    /// SET_MINUS, SET_UNION) to index of terms of that kind. Each kind k maps
    /// to a map whose entries are of the form [r1 -> r2 -> t], where t is a
    /// term in the current context, and t is of the form <k>(t1,t2) where
    /// t1=r1 and t2=r2 hold in the current context. The term t is the
    /// representative of its congruence class.
    pub fn getBinaryOpIndex(&self) -> BTreeMap<Kind, BTreeMap<Node, BTreeMap<Node, Node>>> {
        self.d_bop_index.borrow().clone()
    }

    /// get operator list
    ///
    /// This returns a mapping from set kinds to a list of terms of that kind
    /// that exist in the current context. Each of the terms in the range of
    /// this map is a representative of its congruence class.
    pub fn getOperatorList(&self) -> BTreeMap<Kind, Vec<Node>> {
        self.d_op_list.borrow().clone()
    }

    /// Is x entailed to be a member of set s in the current context?
    pub fn isMember(&self, x: &TNode, s: &TNode) -> bool {
        Assert!(self.hasTerm(s) && self.getRepresentative(s) == *s);
        let s = Node::from(s);
        if let Some(mem_i) = self.d_members.find(&s) {
            let nmem = *mem_i.get();
            let members: Vec<Node> = {
                let data = self.d_members_data.borrow();
                let itd = data.get(&s);
                Assert!(itd.is_some());
                let members = itd.expect("the members of a set");
                Assert!(nmem <= members.len());
                members[..nmem].to_vec()
            };
            for m in &members {
                if self.areEqual(&m[0], x) {
                    return true;
                }
            }
        }
        false
    }

    /// Add member, called when atom is of the form (member x s) where s is in
    /// the equivalence class of r.
    pub fn addMember(&self, r: &TNode, atom: &TNode) {
        let r = Node::from(r);
        let n_members = self.d_members.find(&r).map_or(0, |m| *m.get());
        self.d_members.insert(&r, &(n_members + 1));
        let mut data = self.d_members_data.borrow_mut();
        let dr = data.entry(r).or_default();
        if n_members < dr.len() {
            dr[n_members] = Node::from(atom);
        } else {
            dr.push(Node::from(atom));
        }
    }

    /// Called when equivalence classes t1 and t2 merge. This updates the
    /// membership lists, adding members of t2 into t1.
    ///
    /// If cset is non-null, then this is a singleton or empty set in the
    /// equivalence class of t1 where moreover t2 has no singleton or empty
    /// sets. When this is the case, notice that all members of t2 should be
    /// made equal to the element that cset contains, or we are in conflict if
    /// cset is the empty set. These conclusions are added to facts.
    ///
    /// This method returns false if a (single) conflict was added to facts,
    /// and true otherwise.
    pub fn merge(&self, t1: &TNode, t2: &TNode, facts: &mut Vec<Node>, cset: &TNode) -> bool {
        let t1 = Node::from(t1);
        let t2 = Node::from(t2);
        let Some(mem_i2) = self.d_members.find(&t2) else {
            // no members in t2, we are done
            return true;
        };
        let mut n_members = self.d_members.find(&t1).map_or(0, |m| *m.get());
        let nmem2 = *mem_i2.get();
        for i in 0..nmem2 {
            let m2 = {
                let data = self.d_members_data.borrow();
                Assert!(i < data[&t2].len() && data[&t2][i].getKind() == Kind::SET_MEMBER);
                data[&t2][i].clone()
            };
            // check if redundant
            let mut add = true;
            let t1mems: Vec<Node> = self
                .d_members_data
                .borrow()
                .get(&t1)
                .map_or_else(Vec::new, |d| d[..n_members].to_vec());
            for m1 in &t1mems {
                Assert!(m1.getKind() == Kind::SET_MEMBER);
                if self.areEqual(&m2[0], &m1[0]) {
                    add = false;
                    break;
                }
            }
            if add {
                // if there is a concrete set in t1, propagate new facts or
                // conflicts
                if !cset.isNull() {
                    let nm = self.base.base.nodeManager();
                    Assert!(self.areEqual(&m2[1], cset));
                    let exp = nm.mkNode(Kind::AND, (&m2[1].eqNode(cset), &m2));
                    if cset.getKind() == Kind::SET_SINGLETON {
                        if cset[0] != m2[0] {
                            let eq = cset[0].eqNode(&m2[0]);
                            let fact = nm.mkNode(Kind::IMPLIES, (&exp, &eq));
                            facts.push(fact);
                        }
                    } else {
                        // conflict
                        Assert!(facts.is_empty());
                        facts.push(exp);
                        return false;
                    }
                }
                let mut data = self.d_members_data.borrow_mut();
                let d1 = data.entry(t1.clone()).or_default();
                if n_members < d1.len() {
                    d1[n_members] = m2;
                } else {
                    d1.push(m2);
                }
                n_members += 1;
            }
        }
        self.d_members.insert(&t1, &n_members);
        true
    }

    /// is set disequality entailed internal
    ///
    /// This returns true if disequality between sets a and b is entailed in
    /// the current context. We use an incomplete test based on equality and
    /// membership information.
    ///
    /// re is the representative of the equivalence class of the empty set
    /// whose type is the same as a and b.
    fn isSetDisequalityEntailedInternal(&self, a: &Node, b: &Node, re: &Node) -> bool {
        // if there are members in a
        let Some(itpma) = self.d_pol_mems[0].borrow().get(a).cloned() else {
            // no positive members, continue
            return false;
        };
        // if b is empty
        if b == re {
            if !itpma.is_empty() {
                return true;
            } else {
                // a should not be singleton
                Assert!(!self.d_eqc_singleton.borrow().contains_key(a));
            }
            return false;
        }
        let itsb = self.d_eqc_singleton.borrow().get(b).cloned();
        let itpmb = self.d_pol_mems[1].borrow().get(b).cloned();
        let mut prev: Vec<Node> = Vec::new();
        for x in itpma.keys() {
            // if b is a singleton
            if let Some(sb) = &itsb {
                if self.areDisequal(&TNode::from(x), &sb[0]) {
                    return true;
                }
                // or disequal with another member
                for p in &prev {
                    if self.areDisequal(&TNode::from(x), &TNode::from(p)) {
                        return true;
                    }
                }
                // if a has positive member that is negative member in b
            } else if let Some(pmb) = &itpmb {
                for nx in pmb.keys() {
                    if self.areEqual(&TNode::from(x), &TNode::from(nx)) {
                        return true;
                    }
                }
            }
            prev.push(x.clone());
        }
        false
    }

    /// Get members internal, returns the positive members if i=0, or
    /// negative members if i=1.
    fn getMembersInternal(&self, r: &Node, i: usize) -> BTreeMap<Node, Node> {
        self.d_pol_mems[i]
            .borrow()
            .get(r)
            .cloned()
            .unwrap_or_default()
    }
}

impl TheoryState for SolverState {
    fn TheoryState_data(&self) -> &TheoryState_data {
        &self.base
    }
}
