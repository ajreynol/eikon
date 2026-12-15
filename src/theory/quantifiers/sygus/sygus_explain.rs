//! Port of src/theory/quantifiers/sygus/sygus_explain.{h,cpp}.
//!
//! Techniques for explaining sygus terms.
//!
//! eikon: the overloads are named by the rule for suffixes
//! (docs/porting.md): `getExplanationForEquality`, whose overload with the
//! map `cexc` is the same function with an optional last argument; the two
//! that return a node, `getExplanationForEquality_node`;
//! `getExplanationFor_vnr`, the one with `vnr` and `var_count`;
//! `getExplanationFor` and `getExplanationFor_count`, with and without
//! `var_count`; and the private recursion, `getExplanationFor_trb`. The
//! overload with `vnr` but without `var_count` is left out: nothing calls it.
//! `SygusExplain` points back to the `TermDbSygus` that owns it by a `Weak`
//! (docs/porting.md, "Mutual references").

use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::expr::metakind::MetaKind;
use crate::expr::node::Node;
use crate::expr::type_node::TypeNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::datatypes::sygus_datatype_utils as dt_sygus_utils;
use crate::theory::datatypes::theory_datatypes_utils as dt_utils;
use crate::theory::quantifiers::sygus::sygus_invariance::SygusInvarianceTest;
use crate::theory::quantifiers::sygus::term_database_sygus::TermDbSygus;
use crate::{Assert, AssertEqual, Kind, NodeManager};

/// Recursive term builder
///
/// This is a utility used to generate variants
/// of a term n, where subterms of n can be replaced
/// by others via calls to replaceChild(...).
///
/// This class maintains a "context", which indicates
/// a position in term n. Below, we call the subterm of
/// the initial term n at this position the "active term".
pub struct TermRecBuild {
    /// reference to the node manager
    d_nm: Rc<NodeManager>,
    /// stack of active terms
    d_term: Vec<Node>,
    /// stack of children of active terms
    /// Notice that these may be modified with calls to replaceChild(...).
    d_children: Vec<Vec<Node>>,
    /// stack the kinds of active terms
    d_kind: Vec<Kind>,
    /// stack of whether the active terms had an operator
    d_has_op: Vec<bool>,
    /// stack of positions that were pushed via calls to push(...)
    d_pos: Vec<u32>,
}

impl TermRecBuild {
    pub fn new(nm: &NodeManager) -> Self {
        TermRecBuild {
            d_nm: nm.this(),
            d_term: Vec::new(),
            d_children: Vec::new(),
            d_kind: Vec::new(),
            d_has_op: Vec::new(),
            d_pos: Vec::new(),
        }
    }

    /// add term to the context stack
    fn addTerm(&mut self, n: &Node) {
        self.d_term.push(n.clone());
        let mut currc: Vec<Node> = Vec::new();
        self.d_kind.push(n.getKind());
        if n.getMetaKind() == MetaKind::PARAMETERIZED {
            currc.push(n.getOperator());
            self.d_has_op.push(true);
        } else {
            self.d_has_op.push(false);
        }
        for i in 0..n.getNumChildren() {
            currc.push(Node::from(&n[i]));
        }
        self.d_children.push(currc);
    }

    /// Initialize this class, n is the initial term.
    pub fn init(&mut self, n: &Node) {
        Assert!(self.d_term.is_empty());
        self.addTerm(n);
    }

    /// Push the context
    ///
    /// This updates the context so that the
    /// active term is updated to curr[p], where
    /// curr is the previously active term.
    pub fn push(&mut self, p: u32) {
        Assert!(!self.d_term.is_empty());
        let curr = self.d_term.len() - 1;
        Assert!(self.d_pos.len() == curr);
        Assert!(self.d_pos.len() + 1 == self.d_children.len());
        Assert!((p as usize) < self.d_term[curr].getNumChildren());
        let t = Node::from(&self.d_term[curr][p as usize]);
        self.addTerm(&t);
        self.d_pos.push(p);
    }

    /// Pop the context
    pub fn pop(&mut self) {
        Assert!(!self.d_pos.is_empty());
        self.d_pos.pop();
        self.d_kind.pop();
        self.d_has_op.pop();
        self.d_children.pop();
        self.d_term.pop();
    }

    /// Indicates that the i^th child of the active
    /// term should be replaced by r in calls to build().
    pub fn replaceChild(&mut self, i: u32, r: &Node) {
        Assert!(!self.d_term.is_empty());
        let curr = self.d_term.len() - 1;
        let o = if self.d_has_op[curr] { 1 } else { 0 };
        self.d_children[curr][i as usize + o] = r.clone();
    }

    /// Get the i^th child of the active term
    pub fn getChild(&self, i: u32) -> Node {
        let curr = self.d_term.len() - 1;
        let o = if self.d_has_op[curr] { 1 } else { 0 };
        self.d_children[curr][i as usize + o].clone()
    }

    /// Build the (modified) version of the term
    /// we initialized via the call to init().
    ///
    /// eikon: `build(p = 0)`, with `None` for the default.
    pub fn build(&self, d: Option<u32>) -> Node {
        let d = d.unwrap_or(0) as usize;
        Assert!(self.d_pos.len() + 1 == self.d_term.len());
        Assert!(d < self.d_term.len());
        let p: i64 = if d < self.d_pos.len() {
            self.d_pos[d] as i64
        } else {
            -2
        };
        let mut children: Vec<Node> = Vec::new();
        let o: i64 = if self.d_has_op[d] { 1 } else { 0 };
        for i in 0..self.d_children[d].len() {
            let nc = if p + o == i as i64 {
                self.build(Some(d as u32 + 1))
            } else {
                self.d_children[d][i].clone()
            };
            children.push(nc);
        }
        self.d_nm.mkNode(self.d_kind[d], &children)
    }
}

/// SygusExplain
///
/// This class contains techniques for explaining sygus terms
/// that are useful for e.g. conflict analysis in the SyGuS
/// enumerative solver.
pub struct SygusExplain {
    base: EnvObj,
    /// sygus term database associated with this utility
    d_tdb: Weak<TermDbSygus>,
}

impl SygusExplain {
    pub fn new(env: &Rc<Env>, tdb: Weak<TermDbSygus>) -> Self {
        SygusExplain {
            base: EnvObj::new(env),
            d_tdb: tdb,
        }
    }

    fn tdb(&self) -> Rc<TermDbSygus> {
        self.d_tdb
            .upgrade()
            .expect("the sygus term database is gone")
    }

    /// Get explanation for equality
    ///
    /// This function constructs an explanation, stored in exp, such that:
    /// - All formulas in exp are of the form ((_ is C) ns), where ns
    ///   is a chain of selectors applied to n, and
    /// - exp => ( n = vn )
    ///
    /// eikon: the overload with `cexc`, the same function with `cexc` given.
    /// It is the same as the above function, but we also include in
    /// cexc the children of vn that should be excluded from the explanation:
    /// for each i in cexc, the explanation does not concern the i^th child.
    pub fn getExplanationForEquality(
        &self,
        n: &Node,
        vn: &Node,
        exp: &mut Vec<Node>,
        cexc: Option<&BTreeMap<u32, bool>>,
    ) {
        let empty = BTreeMap::new();
        let cexc = cexc.unwrap_or(&empty);
        // since builtin types occur in grammar, types are comparable but not
        // necessarily equal
        AssertEqual!(n.getType(None), vn.getType(None));
        if n == vn {
            return;
        }
        let tn = n.getType(None);
        if !tn.isDatatype() {
            // sygus datatype fields that are not sygus datatypes are treated as
            // abstractions only, hence we disregard this field
            return;
        }
        Assert!(vn.getKind() == Kind::APPLY_CONSTRUCTOR);
        let dt = tn.getDType();
        let i = dt_utils::indexOf(&vn.getOperator());
        let tst = dt_utils::mkTester(n, i as i32, &dt);
        exp.push(tst);
        let shareSel = self.base.options().borrow().datatypes().dtSharedSelectors;
        for j in 0..vn.getNumChildren() {
            if !cexc.contains_key(&(j as u32)) {
                let sel = dt_utils::applySelector(&dt.index(i), j, shareSel, n);
                self.getExplanationForEquality(&sel, &Node::from(&vn[j]), exp, None);
            }
        }
    }

    /// Returns the conjunction of the explanation for equality of n and vn.
    ///
    /// eikon: the two overloads that return a node, with an optional `cexc`.
    pub fn getExplanationForEquality_node(
        &self,
        n: &Node,
        vn: &Node,
        cexc: Option<&BTreeMap<u32, bool>>,
    ) -> Node {
        let mut exp: Vec<Node> = Vec::new();
        self.getExplanationForEquality(n, vn, &mut exp, cexc);
        Assert!(!exp.is_empty());
        if exp.len() == 1 {
            exp[0].clone()
        } else {
            self.base.nodeManager().mkNode(Kind::AND, &exp)
        }
    }

    /// recursive helper function for getExplanationFor
    /// var_count is the number of free variables we have introduced,
    ///   per type, for the purposes of generalizing subterms of n.
    /// vnr_exp stores the explanation, if one exists, for
    ///   n != vn_r.
    ///
    /// we have ( n = vn => eval( n ) = bvr ) ^ vn != vnr , returns exp such
    /// that exp => ( eval( n ) = bvr ^ vn != vnr )
    #[allow(clippy::too_many_arguments)]
    fn getExplanationFor_trb(
        &self,
        trb: &mut TermRecBuild,
        n: &Node,
        vn: &Node,
        exp: &mut Vec<Node>,
        var_count: &mut BTreeMap<TypeNode, usize>,
        et: &mut dyn SygusInvarianceTest,
        vnr: &Node,
        vnr_exp: &mut Node,
        sz: &mut i32,
    ) {
        let mut vnr = vnr.clone();
        Assert!(vnr.isNull() || *vn != vnr);
        AssertEqual!(n.getType(None), vn.getType(None));
        let ntn = n.getType(None);
        if !ntn.isDatatype() {
            // SyGuS datatype fields that are not sygus datatypes are treated as
            // abstractions only, hence we disregard this field. It is important
            // that users of this method pay special attention to any constants,
            // otherwise the explanation n.eqNode(vn) is necessary here. For
            // example, any lemma schema that blocks the current value of an
            // enumerator should not make any assumptions about the value of the
            // arguments of its any constant constructors, since their
            // explanation is not included here.
            return;
        }
        Assert!(vn.getKind() == Kind::APPLY_CONSTRUCTOR);
        Assert!(vnr.isNull() || vnr.getKind() == Kind::APPLY_CONSTRUCTOR);
        let mut cexc: BTreeMap<u32, bool> = BTreeMap::new();
        let tdb = self.tdb();
        // for each child,
        // check whether replacing that child by a fresh variable
        // also satisfies the invariance test.
        for i in 0..vn.getNumChildren() {
            let xtn = vn[i].getType(None);
            let x = Node::from(&tdb.getFreeVarInc(&xtn, var_count));
            trb.replaceChild(i as u32, &x);
            let nvn = trb.build(None);
            Assert!(nvn.getKind() == Kind::APPLY_CONSTRUCTOR);
            if et.is_invariant(&tdb, &nvn, &x) {
                cexc.insert(i as u32, true);
                // we are tracking term size if positive
                if *sz >= 0 {
                    let s = dt_sygus_utils::getSygusTermSize(&Node::from(&vn[i])) as i32;
                    *sz -= s;
                }
            } else {
                // revert
                trb.replaceChild(i as u32, &Node::from(&vn[i]));
            }
        }
        let dt = ntn.getDType();
        let cindex = dt_utils::indexOf(&vn.getOperator());
        Assert!(cindex < dt.getNumConstructors());
        let tst = dt_utils::mkTester(n, cindex as i32, &dt);
        exp.push(tst);
        // if the operator of vn is different than vnr, then disunification
        // obligation is met
        if !vnr.isNull() && vnr.getOperator() != vn.getOperator() {
            vnr = Node::null();
            *vnr_exp = self.base.nodeManager().mkConst(&true);
        }
        let shareSel = self.base.options().borrow().datatypes().dtSharedSelectors;
        for i in 0..vn.getNumChildren() {
            let sel = dt_utils::applySelector(&dt.index(cindex), i, shareSel, n);
            let vnr_c = if vnr.isNull() {
                vnr.clone()
            } else if vn[i] == vnr[i] {
                Node::null()
            } else {
                Node::from(&vnr[i])
            };
            if !cexc.contains_key(&(i as u32)) {
                trb.push(i as u32);
                let mut vnr_exp_c = Node::null();
                self.getExplanationFor_trb(
                    trb,
                    &sel,
                    &Node::from(&vn[i]),
                    exp,
                    var_count,
                    et,
                    &vnr_c,
                    &mut vnr_exp_c,
                    sz,
                );
                trb.pop();
                if !vnr_c.isNull() {
                    Assert!(!vnr_exp_c.isNull());
                    if vnr_exp_c.isConst() || vnr_exp.isNull() {
                        // recursively satisfied the disunification obligation
                        if vnr_exp_c.isConst() {
                            // was successful, don't consider further
                            vnr = Node::null();
                        }
                        *vnr_exp = vnr_exp_c;
                    }
                }
            } else {
                // if excluded, we may need to add the explanation for this
                if vnr_exp.isNull() && !vnr_c.isNull() {
                    *vnr_exp =
                        self.getExplanationForEquality_node(&sel, &Node::from(&vnr[i]), None);
                }
            }
        }
    }

    /// Get explanation for
    ///
    /// This function constructs an explanation, stored in exp, such that:
    /// - All formulas in exp are of the form ((_ is C) ns), where ns
    ///   is a chain of selectors applied to n, and
    /// - The test et holds for all terms that satisfy exp.
    ///
    /// For example, given a term of the form
    ///   C_and(C_x(), C_y()) with the invariance test "is false"
    /// this method may return the explanation
    ///   { ((_ is C_and) n), ((_ is C_x) n.0) }
    /// since all terms of the form C_and(C_x(), z) are false.
    ///
    /// If vnr is non-null, then additionally the explanation ensures that
    /// n != vnr.
    ///
    /// The argument sz is a term size bound. If set to a positive value, the
    /// size of the term n is reduced by the size of the subterms that are
    /// excluded from the explanation.
    ///
    /// var_count is the number of free variables we have introduced,
    /// per type, for the purposes of generalizing subterms of n.
    #[allow(clippy::too_many_arguments)]
    pub fn getExplanationFor_vnr(
        &self,
        n: &Node,
        vn: &Node,
        exp: &mut Vec<Node>,
        et: &mut dyn SygusInvarianceTest,
        vnr: &Node,
        var_count: &mut BTreeMap<TypeNode, usize>,
        sz: &mut u32,
    ) {
        // naive :
        // return getExplanationForEquality( n, vn, exp );

        // set up the recursion object;
        let mut trb = TermRecBuild::new(&self.base.nodeManager());
        trb.init(vn);
        let mut vnr_exp = Node::null();
        let mut sz_use = *sz as i32;
        self.getExplanationFor_trb(
            &mut trb,
            n,
            vn,
            exp,
            var_count,
            et,
            vnr,
            &mut vnr_exp,
            &mut sz_use,
        );
        Assert!(sz_use >= 0);
        *sz = sz_use as u32;
        Assert!(vnr.isNull() || !vnr_exp.isNull());
        if !vnr_exp.isNull() && !vnr_exp.isConst() {
            exp.push(vnr_exp.negate());
        }
    }

    /// The same as `getExplanationFor_count`, with no free variables
    /// introduced yet.
    ///
    /// eikon: `strict = true` is the default, `None`.
    pub fn getExplanationFor(
        &self,
        n: &Node,
        vn: &Node,
        exp: &mut Vec<Node>,
        et: &mut dyn SygusInvarianceTest,
        strict: Option<bool>,
    ) {
        let mut var_count: BTreeMap<TypeNode, usize> = BTreeMap::new();
        self.getExplanationFor_count(n, vn, exp, et, &mut var_count, strict);
    }

    /// The same as `getExplanationFor_vnr`, with no disunification
    /// obligation and no size bound. If strict is false, then the explanation
    /// may be empty, if the test holds for every term of the type of vn.
    ///
    /// eikon: `strict = true` is the default, `None`.
    pub fn getExplanationFor_count(
        &self,
        n: &Node,
        vn: &Node,
        exp: &mut Vec<Node>,
        et: &mut dyn SygusInvarianceTest,
        var_count: &mut BTreeMap<TypeNode, usize>,
        strict: Option<bool>,
    ) {
        let strict = strict.unwrap_or(true);
        if !strict {
            // check if it is invariant over the entire node
            let vtn = vn.getType(None);
            let tdb = self.tdb();
            let x = Node::from(&tdb.getFreeVarInc(&vtn, var_count));
            if et.is_invariant(&tdb, &x, &x) {
                return;
            }
            *var_count.get_mut(&vtn).expect("counted above") -= 1;
        }
        let mut sz: i32 = -1;
        let mut trb = TermRecBuild::new(&self.base.nodeManager());
        trb.init(vn);
        let vnr = Node::null();
        let mut vnr_exp = Node::null();
        self.getExplanationFor_trb(
            &mut trb,
            n,
            vn,
            exp,
            var_count,
            et,
            &vnr,
            &mut vnr_exp,
            &mut sz,
        );
    }
}
