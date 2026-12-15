//! Port of src/theory/quantifiers/ieval/term_evaluator.{h,cpp}.
//!
//! Term evaluator class.
//!
//! TermEvaluator declares virtual methods, so it is a trait whose members are
//! in `TermEvaluator_data`. Its methods return `Node`s where cvc5 returns
//! `TNode`s: some of the values are made in the call (`not` of a constant),
//! and a `Node` keeps them alive however the caller keeps them. The
//! quantifiers state and term database are `Weak`s.

use std::rc::{Rc, Weak};

use crate::Assert;
use crate::base::pointer::Pointer;
use crate::expr::kind::Kind;
use crate::expr::metakind::MetaKind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm::hasBoundVar;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::quantifiers::ieval::state::State;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::term_database::TermDb;
use crate::theory::theory_state::TheoryState;

/// The evaluator to use
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TermEvaluatorMode {
    // do not use an evaluator
    NONE,
    // we are looking for conflicts
    CONFLICT,
    // we are looking for propagating instances
    PROP,
    // we are looking for instances that are not entailed
    NO_ENTAIL,
    // model evaluator
    MODEL,
}

/// The members of TermEvaluator.
pub struct TermEvaluator_data {
    pub base: EnvObj,
    /// The mode
    pub d_tevMode: TermEvaluatorMode,
}

impl TermEvaluator_data {
    pub fn new(env: &Rc<Env>, tev: TermEvaluatorMode) -> Self {
        Self {
            base: EnvObj::new(env),
            d_tevMode: tev,
        }
    }
}

pub trait TermEvaluator {
    fn TermEvaluator_data(&self) -> &TermEvaluator_data;

    /// Evaluate base child
    /// Called on nodes n with no children, or for terms that we treat as
    /// black boxes, e.g. closures.
    fn evaluateBase(&self, s: &State, n: &TNode) -> Node;

    /// Partial evaluate child.
    /// Called when a given child of n has been assigned val.
    /// Return the evaluation of n, if possible, or null otherwise.
    /// If returning non-null, exp may be set to a child of n that was the
    /// reason for the evaluation. This can be used for explanations.
    fn partialEvaluateChild(
        &self,
        s: &State,
        n: &TNode,
        child: &TNode,
        val: &TNode,
        exp: &mut Node,
    ) -> Node;

    /// Evaluate term
    /// Called when all children of n have been assigned values childValues.
    fn evaluate(&self, s: &State, n: &TNode, childValues: &[TNode]) -> Node;
}

/// A term evaluator based on entailment utilities in the term database.
/// According to this evaluator, a term t may evaluate to a term s
/// such that t = s is entailed by the current set of equalities known to the
/// term database, where s is a term occurring in the current set of
/// assertions.
pub struct TermEvaluatorEntailed {
    base: TermEvaluator_data,
    /// Quantifiers state
    d_qs: Weak<QuantifiersState>,
    /// Pointer to the term database
    d_tdb: Weak<TermDb>,
    /// Whether we are using an optimization for checking the relevant domain
    d_checkRelDom: bool,
}

impl TermEvaluatorEntailed {
    pub fn new(
        env: &Rc<Env>,
        tev: TermEvaluatorMode,
        qs: &Weak<QuantifiersState>,
        tdb: &Weak<TermDb>,
    ) -> Self {
        Self {
            base: TermEvaluator_data::new(env, tev),
            d_qs: qs.clone(),
            d_tdb: tdb.clone(),
            // check relevant domain during partial evaluation
            d_checkRelDom: tev == TermEvaluatorMode::CONFLICT || tev == TermEvaluatorMode::PROP,
        }
    }
}

impl TermEvaluator for TermEvaluatorEntailed {
    fn TermEvaluator_data(&self) -> &TermEvaluator_data {
        &self.base
    }

    fn evaluateBase(&self, s: &State, n: &TNode) -> Node {
        if n.getKind() == Kind::FORALL {
            return Node::from(s.getSome());
        }
        // if unknown, it is none
        let qs = self.d_qs.get();
        if qs.hasTerm(n) {
            Node::from(qs.getRepresentative(n))
        } else {
            Node::from(s.getNone())
        }
    }

    fn partialEvaluateChild(
        &self,
        s: &State,
        n: &TNode,
        child: &TNode,
        val: &TNode,
        exp: &mut Node,
    ) -> Node {
        // if a Boolean connective, handle short circuiting
        let k = n.getKind();
        // Implies and xor are eliminated from the propositional skeleton of
        // quantifier bodies, so we don't check for them here. They still may
        // occur e.g. as arguments to parameteric operators involving Bool.
        if k == Kind::AND || k == Kind::OR {
            if val.isConst() && *val.getConst::<bool>() == (k == Kind::OR) {
                // the value determines the value of this
                *exp = Node::from(child);
                return Node::from(val);
            }
        } else if k == Kind::NOT {
            if val.isConst() {
                let nm = self.base.base.nodeManager();
                return nm.mkConst(&!*val.getConst::<bool>());
            }
            return Node::from(val);
        } else if k == Kind::ITE {
            // if the condition is being set, and the branch already has a
            // value, then this has the value of the branch.
            if n[0] == *child {
                if val.isConst() {
                    let pol = *val.getConst::<bool>();
                    let vbranch = s.getValue(&n[if pol { 1 } else { 2 }]);
                    if !vbranch.isNull() {
                        return vbranch;
                    }
                }
            } else {
                // if the branch is being set, the condition is determined, and
                // it is the relevant branch, then this value is val.
                let vcond = s.getValue(&n[0]);
                if !vcond.isNull()
                    && vcond.isConst()
                    && *child == n[if *vcond.getConst::<bool>() { 1 } else { 2 }]
                {
                    return Node::from(val);
                }
            }
            return Node::null();
        } else if s.isNone(val) {
            // none on either side of equality, or for any child of any other
            // operator is automatic none
            *exp = Node::from(child);
            return Node::from(val);
        }
        // if we are not in the relevant domain, we are immediately "none". We
        // only do this if we are in conflict/prop mode
        if self.d_checkRelDom {
            let tdb = self.d_tdb.get();
            let mop = tdb.getMatchOperator(n);
            if !mop.isNull() {
                // scan the argument list of n to find occurrences of the child
                for i in 0..n.getNumChildren() {
                    if n[i] == *child && !tdb.inRelevantDomain(&mop, i, val) {
                        *exp = Node::from(child);
                        return Node::from(s.getNone());
                    }
                }
            }
        }
        // NOTE: could do other short circuiting like zero for mult, this is
        // omitted for the sake of simplicity.
        Node::null()
    }

    fn evaluate(&self, s: &State, n: &TNode, childValues: &[TNode]) -> Node {
        let qs = self.d_qs.get();
        // set to unknown, handle cases
        let mut ret = Node::from(s.getNone());
        // if an existing ground term, just return representative
        if !hasBoundVar(n) && qs.hasTerm(n) {
            return Node::from(qs.getRepresentative(n));
        }
        let tdb = self.d_tdb.get();
        let mop = tdb.getMatchOperator(n);
        if !mop.isNull() {
            // see if we are congruent to a term known by the term database
            let eval = tdb.getCongruentTerm_args(&mop, childValues);
            if !eval.isNull() {
                ret = Node::from(qs.getRepresentative(&eval));
                // Note that ret may be an (unassigned, non-constant) Boolean.
                // We do not turn this into "none" here yet.
            }
            return ret;
        }

        let k = n.getKind();
        let nm = self.base.base.nodeManager();
        Assert!(k != Kind::NOT);
        if k == Kind::AND || k == Kind::OR {
            let mut hasSome = false;
            for cvalue in childValues {
                if s.isSome(cvalue) {
                    hasSome = true;
                } else if !cvalue.isConst() {
                    // unknown (possibly none), we are done
                    return ret;
                }
            }
            // if any child is some, we are some as well
            ret = if hasSome {
                Node::from(s.getSome())
            } else {
                nm.mkConst(&(k == Kind::AND))
            };
        } else if k == Kind::EQUAL {
            // this handles any type EQUAL. If either side is none, we should
            // have short circuited above.
            // Otherwise, we handle cases below.
            for cvalue in childValues {
                Assert!(!s.isNone(cvalue));
                if s.isSome(cvalue) {
                    // (= some t) --> some, where we assume that t is not none.
                    return Node::from(cvalue);
                }
            }
            // if both side evaluate, we evaluate to true if both sides are
            // equal, false the values are disequal (which includes checking
            // if cval1 and cval2 are distinct constants), and do not evaluate
            // otherwise.
            if qs.areEqual(&childValues[0], &childValues[1]) {
                ret = nm.mkConst(&true);
            } else if qs.areDisequal(&childValues[0], &childValues[1]) {
                ret = nm.mkConst(&false);
            } else {
                // otherwise we don't evaluate. This is different from marking
                // it as "none", since we want to propagate equalities between
                // known terms.
                return Node::from(s.getSome());
            }
        } else if k == Kind::ITE {
            let cval1 = &childValues[0];
            Assert!(!cval1.isNull());
            if cval1.isConst() {
                // if condition evaluates, get value of branch
                ret = Node::from(&childValues[if *cval1.getConst::<bool>() { 1 } else { 2 }]);
            } else {
                // otherwise, we only are known if the branches are equal
                let cval2 = &childValues[1];
                let cval3 = &childValues[2];
                Assert!(!cval2.isNull());
                Assert!(!cval3.isNull());
                // this handles any type ITE
                if cval2 == cval3 {
                    // if the conditions are equal, take their value except
                    // that (ite none some some) ---> none.
                    if !s.isNone(cval1) || !s.isSome(cval2) {
                        // (ite none t t) ---> t
                        // (ite some t t) ---> t
                        // (ite some some some) ---> some
                        ret = Node::from(cval2);
                    }
                } else if !s.isNone(cval1) && !s.isNone(cval2) && !s.isNone(cval3) {
                    // (ite some t some) ---> some
                    // (ite some some t) ---> some
                    // (ite some t1 t2) ---> some
                    ret = Node::from(s.getSome());
                }
            }
        } else {
            for cvalue in childValues {
                Assert!(!cvalue.isNull());
                if s.isSome(cvalue) {
                    return ret;
                }
            }
            // see if we can rewrite?
            let preTerm = if n.getMetaKind() == MetaKind::PARAMETERIZED {
                let mut pcv: Vec<Node> = vec![n.getOperator()];
                pcv.extend(childValues.iter().map(Node::from));
                nm.mkNode(n.getKind(), &pcv)
            } else {
                let pcv: Vec<Node> = childValues.iter().map(Node::from).collect();
                nm.mkNode(n.getKind(), &pcv)
            };
            let npr = s.doRewrite(&preTerm);
            ret = self.evaluateBase(s, &npr);
        }
        // NOTE: could do theory entailment checks here, although this is
        // omitted for the sake of performance.
        ret
    }
}
