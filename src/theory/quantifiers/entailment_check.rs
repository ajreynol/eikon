//! Port of src/theory/quantifiers/entailment_check.{h,cpp}.
//!
//! Entailment check class.
//!
//! The quantifiers state and the term database, which the quantifiers theory
//! and the term registry own, are `Weak`s. The overloads without a
//! substitution are `evaluateTerm` and `getEntailedTerm`; those with one are
//! `evaluateTerm_subs`, `getEntailedTerm_subs` and `isEntailed_subs`.

use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::Assert;
use crate::base::pointer::Pointer;
use crate::expr::kind::Kind;
use crate::expr::metakind::MetaKind;
use crate::expr::node::{Node, TNode};
use crate::options::TheoryOfMode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::term_database::TermDb;
use crate::theory::theory_state::TheoryState;

/// Entailment check utility, which determines whether formulas are entailed
/// in the current context. The main focus of this class is on UF formulas.
/// It works by looking at the term argument trie data structures in term
/// database. For details, see e.g. Section 4.1 of Reynolds et al TACAS 2018.
pub struct EntailmentCheck {
    base: EnvObj,
    /// The quantifiers state object
    d_qstate: Weak<QuantifiersState>,
    /// Reference to the term database
    d_tdb: Weak<TermDb>,
    /// boolean terms
    d_true: Node,
    d_false: Node,
}

impl EntailmentCheck {
    pub fn new(env: &Rc<Env>, qs: &Weak<QuantifiersState>, tdb: &Weak<TermDb>) -> Self {
        let base = EnvObj::new(env);
        let nm = base.nodeManager();
        Self {
            d_qstate: qs.clone(),
            d_tdb: tdb.clone(),
            d_true: nm.mkConst(&true),
            d_false: nm.mkConst(&false),
            base,
        }
    }

    /// evaluate term
    /// Returns a term n' such that n * subs = n' is entailed based on the
    /// current set of equalities, where ( n * subs ) is term n under the
    /// substitution subs.
    /// This function may generate new terms. In particular, we typically
    /// rewrite subterms of n of maximal size (in terms of the AST) to terms
    /// that exist in the equality engine.
    /// useEntailmentTests is whether to call the theory engine's
    /// entailmentTest on literals n for which this call fails to find a term
    /// n' that is equivalent to n, for increased precision. This is not
    /// frequently used.
    /// If reqHasTerm, then we require that the returned term is a Boolean
    /// combination of terms that exist in the equality engine used by this
    /// call. If no such term is constructable, this call returns null. The
    /// motivation for setting this to true is to "fail fast" if we require
    /// the return value of this function to only involve existing terms. This
    /// is used e.g. in the "propagating instances" portion of conflict-based
    /// instantiation (quant_conflict_find.h).
    /// @param n The term under consideration
    /// @param subs The substitution under consideration
    /// @param subsRep Whether the range of subs are representatives in the
    /// current equality engine
    /// @param useEntailmentTests Whether to use entailment tests to show
    /// n * subs is equivalent to true/false.
    /// @param reqHasTerm Whether we require the returned term to be a Boolean
    /// combination of terms known to the current equality engine
    /// @return the term n * subs evaluates to
    pub fn evaluateTerm_subs(
        &self,
        n: &TNode,
        subs: &BTreeMap<TNode, TNode>,
        subsRep: bool,
        useEntailmentTests: Option<bool>,
        reqHasTerm: Option<bool>,
    ) -> Node {
        let mut visited: BTreeMap<TNode, Node> = BTreeMap::new();
        self.evaluateTerm2(
            n,
            &mut visited,
            subs,
            subsRep,
            useEntailmentTests.unwrap_or(false),
            reqHasTerm.unwrap_or(false),
        )
    }

    /// Same as above, without a substitution
    pub fn evaluateTerm(
        &self,
        n: &TNode,
        useEntailmentTests: Option<bool>,
        reqHasTerm: Option<bool>,
    ) -> Node {
        let mut visited: BTreeMap<TNode, Node> = BTreeMap::new();
        let subs: BTreeMap<TNode, TNode> = BTreeMap::new();
        self.evaluateTerm2(
            n,
            &mut visited,
            &subs,
            false,
            useEntailmentTests.unwrap_or(false),
            reqHasTerm.unwrap_or(false),
        )
    }

    /// get entailed term
    /// If possible, returns a term n' such that:
    /// (1) n' exists in the current equality engine (as specified by the
    /// state),
    /// (2) n = n' is entailed in the current context.
    /// It returns null if no such term can be found.
    /// Wrt evaluateTerm, this version does not construct new terms, and
    /// thus is less aggressive.
    pub fn getEntailedTerm(&self, n: &TNode) -> TNode {
        let subs: BTreeMap<TNode, TNode> = BTreeMap::new();
        self.getEntailedTerm2(n, &subs, false)
    }

    /// get entailed term
    /// If possible, returns a term n' such that:
    /// (1) n' exists in the current equality engine (as specified by the
    /// state),
    /// (2) n * subs = n' is entailed in the current context, where * denotes
    /// substitution application.
    /// It returns null if no such term can be found.
    /// subsRep is whether the substitution maps to terms that are
    /// representatives according to the quantifiers state.
    /// Wrt evaluateTerm, this version does not construct new terms, and
    /// thus is less aggressive.
    pub fn getEntailedTerm_subs(
        &self,
        n: &TNode,
        subs: &BTreeMap<TNode, TNode>,
        subsRep: bool,
    ) -> TNode {
        self.getEntailedTerm2(n, subs, subsRep)
    }

    /// is entailed
    /// Checks whether the current context entails n with polarity pol, based
    /// on the equality information in the quantifiers state. Returns true if
    /// the entailment can be successfully shown.
    pub fn isEntailed(&self, n: &TNode, pol: bool) -> bool {
        let subs: BTreeMap<TNode, TNode> = BTreeMap::new();
        self.isEntailed2(n, &subs, false, pol)
    }

    /// is entailed
    /// Checks whether the current context entails ( n * subs ) with polarity
    /// pol, based on the equality information in the quantifiers state,
    /// where * denotes substitution application.
    /// subsRep is whether the substitution maps to terms that are
    /// representatives according to in the quantifiers state.
    pub fn isEntailed_subs(
        &self,
        n: &TNode,
        subs: &BTreeMap<TNode, TNode>,
        subsRep: bool,
        pol: bool,
    ) -> bool {
        self.isEntailed2(n, subs, subsRep, pol)
    }

    fn qstate(&self) -> Rc<QuantifiersState> {
        self.d_qstate.get()
    }

    /// helper for evaluate term
    fn evaluateTerm2(
        &self,
        n: &TNode,
        visited: &mut BTreeMap<TNode, Node>,
        subs: &BTreeMap<TNode, TNode>,
        subsRep: bool,
        useEntailmentTests: bool,
        mut reqHasTerm: bool,
    ) -> Node {
        if let Some(r) = visited.get(n) {
            return r.clone();
        }
        let qstate = self.qstate();
        let mut ret = Node::from(n);
        let k = n.getKind();
        if k == Kind::FORALL {
            // do nothing
        } else if k == Kind::BOUND_VARIABLE {
            if let Some(it) = subs.get(n) {
                if !subsRep {
                    ret = Node::from(qstate.getRepresentative(it));
                } else {
                    ret = Node::from(it);
                }
            }
        } else if qstate.hasTerm(n) {
            ret = Node::from(qstate.getRepresentative(n));
            reqHasTerm = false;
        } else if n.hasOperator() {
            let mut args: Vec<Node> = Vec::new();
            let mut ret_set = false;
            for i in 0..n.getNumChildren() {
                let c = self.evaluateTerm2(
                    &n[i],
                    visited,
                    subs,
                    subsRep,
                    useEntailmentTests,
                    reqHasTerm,
                );
                if c.isNull() {
                    ret = Node::null();
                    ret_set = true;
                    break;
                } else if c == self.d_true || c == self.d_false {
                    // short-circuiting
                    if (k == Kind::AND && c == self.d_false) || (k == Kind::OR && c == self.d_true)
                    {
                        ret = c;
                        ret_set = true;
                        reqHasTerm = false;
                        break;
                    } else if k == Kind::ITE && i == 0 {
                        ret = self.evaluateTerm2(
                            &n[if c == self.d_true { 1 } else { 2 }],
                            visited,
                            subs,
                            subsRep,
                            useEntailmentTests,
                            reqHasTerm,
                        );
                        ret_set = true;
                        reqHasTerm = false;
                        break;
                    }
                }
                args.push(c);
            }
            if !ret_set {
                let tdb = self.d_tdb.get();
                // get the (indexed) operator of n, if it exists
                let f = tdb.getMatchOperator(n);
                // if it is an indexed term, return the congruent term
                if !f.isNull() {
                    // if f is congruent to a term indexed by this class
                    let targs: Vec<TNode> = args.iter().map(TNode::from).collect();
                    let nn = tdb.getCongruentTerm_args(&f, &targs);
                    if !nn.isNull() {
                        ret = Node::from(qstate.getRepresentative(&nn));
                        ret_set = true;
                        reqHasTerm = false;
                        Assert!(!ret.isNull());
                    }
                }
                if !ret_set {
                    // a theory symbol or a new UF term
                    if n.getMetaKind() == MetaKind::PARAMETERIZED {
                        args.insert(0, n.getOperator());
                    }
                    ret = self.base.nodeManager().mkNode(n.getKind(), &args);
                    ret = self.base.rewrite(&ret);
                    if ret.getKind() == Kind::EQUAL && qstate.areDisequal(&ret[0], &ret[1]) {
                        ret = self.d_false.clone();
                    }
                    if useEntailmentTests
                        && (ret.getKind() == Kind::EQUAL || ret.getKind() == Kind::GEQ)
                    {
                        let val = qstate.getValuation();
                        for j in 0..2 {
                            let lit = if j == 0 { ret.clone() } else { ret.negate() };
                            let et = val.entailmentCheck(TheoryOfMode::THEORY_OF_TYPE_BASED, &lit);
                            if et.0 {
                                ret = if j == 0 {
                                    self.d_true.clone()
                                } else {
                                    self.d_false.clone()
                                };
                                break;
                            }
                        }
                    }
                }
            }
        }
        // must have the term
        if reqHasTerm && !ret.isNull() {
            let rk = ret.getKind();
            if rk != Kind::OR
                && rk != Kind::AND
                && rk != Kind::EQUAL
                && rk != Kind::ITE
                && rk != Kind::NOT
                && rk != Kind::FORALL
                && !qstate.hasTerm(&ret)
            {
                ret = Node::null();
            }
        }
        visited.insert(n.clone(), ret.clone());
        ret
    }

    /// helper for get entailed term
    fn getEntailedTerm2(&self, n: &TNode, subs: &BTreeMap<TNode, TNode>, subsRep: bool) -> TNode {
        let qstate = self.qstate();
        if qstate.hasTerm(n) {
            return n.clone();
        } else if n.getKind() == Kind::BOUND_VARIABLE {
            if let Some(it) = subs.get(n) {
                if subsRep {
                    Assert!(qstate.hasTerm(it));
                    Assert!(qstate.getRepresentative(it) == *it);
                    return it.clone();
                }
                return self.getEntailedTerm2(it, subs, subsRep);
            }
        } else if n.getKind() == Kind::ITE {
            for i in 0..2 {
                if self.isEntailed2(&n[0], subs, subsRep, i == 0) {
                    return self.getEntailedTerm2(&n[if i == 0 { 1 } else { 2 }], subs, subsRep);
                }
            }
        } else if n.hasOperator() {
            let tdb = self.d_tdb.get();
            let f = tdb.getMatchOperator(n);
            if !f.isNull() {
                let mut args: Vec<TNode> = Vec::new();
                for i in 0..n.getNumChildren() {
                    let c = self.getEntailedTerm2(&n[i], subs, subsRep);
                    if c.isNull() {
                        return TNode::null();
                    }
                    let c = qstate.getRepresentative(&c);
                    args.push(c);
                }
                return tdb.getCongruentTerm_args(&f, &args);
            }
        }
        TNode::null()
    }

    /// helper for is entailed
    fn isEntailed2(
        &self,
        n: &TNode,
        subs: &BTreeMap<TNode, TNode>,
        subsRep: bool,
        pol: bool,
    ) -> bool {
        Assert!(n.getType(None).isBoolean());
        let qstate = self.qstate();
        let k = n.getKind();
        if k == Kind::EQUAL && !n[0].getType(None).isBoolean() {
            let n1 = if n[0].isConst() {
                n[0].clone()
            } else {
                self.getEntailedTerm2(&n[0], subs, subsRep)
            };
            if !n1.isNull() {
                let n2 = if n[1].isConst() {
                    n[1].clone()
                } else {
                    self.getEntailedTerm2(&n[1], subs, subsRep)
                };
                if !n2.isNull() {
                    if pol {
                        // must check for equality here
                        return qstate.areEqual(&n1, &n2);
                    }
                    return qstate.areDisequal(&n1, &n2);
                }
            }
        } else if k == Kind::NOT {
            return self.isEntailed2(&n[0], subs, subsRep, !pol);
        } else if k == Kind::OR || k == Kind::AND {
            let simPol = (pol && k == Kind::OR) || (!pol && k == Kind::AND);
            for i in 0..n.getNumChildren() {
                if self.isEntailed2(&n[i], subs, subsRep, pol) {
                    if simPol {
                        return true;
                    }
                } else if !simPol {
                    return false;
                }
            }
            return !simPol;
            // Boolean equality here
        } else if k == Kind::EQUAL || k == Kind::ITE {
            Assert!(n[0].getType(None).isBoolean());
            for i in 0..2 {
                if self.isEntailed2(&n[0], subs, subsRep, i == 0) {
                    let ch = if k == Kind::EQUAL || i == 0 { 1 } else { 2 };
                    let reqPol = if k == Kind::ITE || i == 0 { pol } else { !pol };
                    return self.isEntailed2(&n[ch], subs, subsRep, reqPol);
                }
            }
        } else if k == Kind::FORALL {
            if !pol {
                return self.isEntailed2(&n[1], subs, subsRep, pol);
            }
        } else if k == Kind::BOUND_VARIABLE || k == Kind::APPLY_UF {
            // handles APPLY_UF, Boolean variable cases
            let n1 = self.getEntailedTerm2(n, subs, subsRep);
            if !n1.isNull() {
                Assert!(qstate.hasTerm(&n1));
                let n1 = qstate.getRepresentative(&n1);
                if n1.isConst() {
                    return *n1.getConst::<bool>() == pol;
                }
            }
        }
        false
    }
}
