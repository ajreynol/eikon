//! Equality-engine regressions for congruence, explanations and backtracking.

use std::cell::{Cell, RefCell};
use std::rc::{Rc, Weak};

use eikon::smt::env::Env;
use eikon::theory::booleans::theory_bool_rewriter::TheoryBoolRewriter;
use eikon::theory::uf::equality_engine::EqualityEngine;
use eikon::theory::uf::equality_engine_iterator::{EqClassIterator, EqClassesIterator};
use eikon::theory::uf::equality_engine_notify::EqualityEngineNotify;
use eikon::theory::uf::equality_engine_types::MergeReasonType::*;
use eikon::theory::{THEORY_ARRAYS, THEORY_BOOL, THEORY_UF, TheoryId};
use eikon::{Kind, Node, NodeManager, Rational, TNode};

#[test]
fn curried_congruence_disequality_and_nested_backtracking() {
    let nm = NodeManager::new();
    let env = Env::new(&nm, None);
    let context = env.getContext();
    let ee = EqualityEngine::new(&env, &context, "eq", None, false, true);
    ee.addFunctionKind(Kind::APPLY_UF, false, false);
    let u = nm.mkSort();
    let f = NodeManager::mkDummySkolem(
        "f",
        &nm.mkFunctionType_args(&[u.clone(), u.clone()], &u),
        None,
    );
    let [a, b, c, d, e] =
        ["a", "b", "c", "d", "e"].map(|name| NodeManager::mkDummySkolem(name, &u, None));
    let fab = nm.mkNode(Kind::APPLY_UF, (&f, &a, &b));
    let fcd = nm.mkNode(Kind::APPLY_UF, (&f, &c, &d));
    let fce = nm.mkNode(Kind::APPLY_UF, (&f, &c, &e));
    let ac = a.eqNode(&c);
    let bd = b.eqNode(&d);
    let ab = a.eqNode(&b);
    let not_ab = ab.notNode();
    let eq_apps = fab.eqNode(&fcd);
    let not_eq_apps = eq_apps.notNode();
    ee.addTerm(&fab);
    ee.addTerm(&fcd);
    assert!(!ee.areEqual(&fab, &fcd));

    context.push();
    assert!(ee.assertEquality(&ac, true, &ac));
    assert_eq!(ee.getRepresentative(&c), a);
    assert!(ee.assertEquality(&ab, false, &not_ab));
    assert!(ee.areDisequal(&c, &b, false));
    let deq = c.eqNode(&b).notNode();
    let mut assumptions = Vec::new();
    ee.explainLit(&deq, &mut assumptions);
    assert_eq!(assumptions, [TNode::from(&ac), TNode::from(&not_ab)]);
    let mut proofAssumptions = Vec::new();
    let proof = ee.explainEquality_proof(&c, &b, false, &mut proofAssumptions);
    assert_eq!(proofAssumptions, assumptions);
    assert_eq!(proof.d_id, MERGED_THROUGH_TRANS);
    assert_eq!(proof.d_node, deq);
    assert_eq!(proof.d_children[0].d_node, ac);
    assert_eq!(proof.d_children[1].d_node, nm.mkConst(&false).eqNode(&ab));
    let mut reversed = Vec::new();
    ee.explainLit(&b.eqNode(&c).notNode(), &mut reversed);
    assert_eq!(reversed, assumptions);

    context.push();
    ee.addTerm(&fce);
    assert!(ee.hasTerm(&e));
    assert!(ee.assertEquality(&bd, true, &bd));
    assert!(!ee.assertEquality(&eq_apps, true, &eq_apps));
    let mut assumptions = Vec::new();
    ee.explainLit(&eq_apps, &mut assumptions);
    assert_eq!(assumptions, [TNode::from(&ac), TNode::from(&bd)]);
    let mut proofAssumptions = Vec::new();
    let proof = ee.explainEquality_proof(&fab, &fcd, true, &mut proofAssumptions);
    assert_eq!(proofAssumptions, assumptions);
    assert_eq!(proof.d_id, MERGED_THROUGH_CONGRUENCE);
    assert_eq!(proof.d_node, eq_apps);
    assert_eq!(proof.d_children[0].d_id, MERGED_THROUGH_CONGRUENCE);
    assert!(proof.d_children[0].d_node.isNull());
    assert_eq!(proof.d_children[1].d_node, d.eqNode(&b));
    assert!(ee.assertEquality(&eq_apps, false, &not_eq_apps));
    assert!(!ee.consistent());
    context.pop();
    assert!(ee.consistent());
    assert!(!ee.hasTerm(&fce) && !ee.hasTerm(&e));
    assert!(!ee.areEqual(&fab, &fcd));
    assert!(ee.areDisequal(&c, &b, false));

    context.pop();
    assert!(!ee.areEqual(&a, &c) && !ee.areDisequal(&c, &b, false));
    ee.addTerm(&fce);
    assert!(ee.hasTerm(&fce) && ee.hasTerm(&e));
    assert!(!ee.areEqual(&fce, &fcd));
}

#[derive(Default)]
struct ConflictNotify {
    engine: RefCell<Weak<EqualityEngine>>,
    conflict: RefCell<Option<Node>>,
}

impl EqualityEngineNotify for ConflictNotify {
    fn eqNotifyTriggerPredicate(&self, _: &TNode, _: bool) -> bool {
        true
    }

    fn eqNotifyTriggerTermEquality(&self, _: TheoryId, _: &TNode, _: &TNode, _: bool) -> bool {
        true
    }

    fn eqNotifyConstantTermMerge(&self, t1: &TNode, t2: &TNode) {
        let ee = self.engine.borrow().upgrade().unwrap();
        assert!(!ee.consistent());
        let lit = t1.eqNode(t2);
        *self.conflict.borrow_mut() = Some(ee.mkExplainLit(&lit));
    }

    fn eqNotifyNewClass(&self, _: &TNode) {}

    fn eqNotifyMerge(&self, _: &TNode, _: &TNode) {}

    fn eqNotifyDisequal(&self, _: &TNode, _: &TNode, _: &TNode) {}
}

#[test]
fn constant_merge_notification_can_explain_the_live_graph() {
    let nm = NodeManager::new();
    let env = Env::new(&nm, None);
    let context = env.getContext();
    let notify = Rc::new(ConflictNotify::default());
    let callback: Rc<dyn EqualityEngineNotify> = notify.clone();
    let ee = EqualityEngine::new(&env, &context, "eq", Some(&callback), false, true);
    *notify.engine.borrow_mut() = Rc::downgrade(&ee);
    let p = NodeManager::mkDummySkolem("p", &nm.booleanType(), None);
    let np = p.notNode();
    ee.assertPredicate(&p, true, &p);
    context.push();
    ee.assertPredicate(&p, false, &np);
    assert_eq!(*notify.conflict.borrow(), Some(nm.mkAnd(&[np, p.clone()])));
    context.pop();
    assert!(ee.consistent());
    assert_eq!(ee.getRepresentative(&p), nm.mkConst(&true));
}

#[test]
fn interpreted_applications_evaluate_again_after_pop() {
    let nm = NodeManager::new();
    let env = Env::new(&nm, None);
    env.getRewriter()
        .registerTheoryRewriter(THEORY_BOOL, Some(Rc::new(TheoryBoolRewriter::new(&nm))));
    let context = env.getContext();
    let ee = EqualityEngine::new(&env, &context, "eq", None, false, true);
    ee.addFunctionKind(Kind::NOT, true, false);
    let p = NodeManager::mkDummySkolem("p", &nm.booleanType(), None);
    let np = p.notNode();
    let truth = nm.mkConst(&true);
    let falsity = nm.mkConst(&false);
    ee.addTerm(&np);

    context.push();
    assert!(ee.assertPredicate(&p, true, &p));
    assert!(ee.areEqual(&np, &falsity));
    assert_eq!(ee.mkExplainLit(&np.notNode()), p);
    let mut proofAssumptions = Vec::new();
    let proof = ee.explainPredicate_proof(&np, false, &mut proofAssumptions);
    assert_eq!(proof.d_id, MERGED_THROUGH_CONSTANTS);
    assert_eq!(proof.d_node, np.eqNode(&falsity));
    assert_eq!(proofAssumptions, [TNode::from(&p)]);
    context.pop();
    assert!(!ee.areEqual(&np, &falsity));

    context.push();
    assert!(ee.assertPredicate(&p, false, &np));
    assert!(ee.areEqual(&np, &truth));
    assert_eq!(ee.mkExplainLit(&np), np);
    context.pop();
    assert!(!ee.areEqual(&np, &truth));
}

#[derive(PartialEq, Eq, Debug)]
enum TriggerEvent {
    Predicate(Node, bool),
    Term(TheoryId, Node, Node, bool),
}

#[derive(Default)]
struct TriggerNotify {
    engine: RefCell<Weak<EqualityEngine>>,
    events: RefCell<Vec<TriggerEvent>>,
    explanations: RefCell<Vec<Node>>,
    reject: Cell<bool>,
}

impl TriggerNotify {
    fn explain(&self, fact: Node, value: bool) {
        let ee = self.engine.borrow().upgrade().unwrap();
        let literal = if value { fact } else { fact.notNode() };
        self.explanations
            .borrow_mut()
            .push(ee.mkExplainLit(&literal));
    }

    fn takeEvents(&self) -> Vec<TriggerEvent> {
        self.events.take()
    }
}

impl EqualityEngineNotify for TriggerNotify {
    fn eqNotifyTriggerPredicate(&self, predicate: &TNode, value: bool) -> bool {
        self.events
            .borrow_mut()
            .push(TriggerEvent::Predicate(Node::from(predicate), value));
        self.explain(Node::from(predicate), value);
        !self.reject.get()
    }

    fn eqNotifyTriggerTermEquality(
        &self,
        tag: TheoryId,
        t1: &TNode,
        t2: &TNode,
        value: bool,
    ) -> bool {
        assert!(t1 <= t2);
        self.events.borrow_mut().push(TriggerEvent::Term(
            tag,
            Node::from(t1),
            Node::from(t2),
            value,
        ));
        self.explain(t1.eqNode(t2), value);
        !self.reject.get()
    }

    fn eqNotifyConstantTermMerge(&self, _: &TNode, _: &TNode) {}

    fn eqNotifyNewClass(&self, _: &TNode) {}

    fn eqNotifyMerge(&self, _: &TNode, _: &TNode) {}

    fn eqNotifyDisequal(&self, _: &TNode, _: &TNode, _: &TNode) {}
}

fn withTriggers(
    env: &Rc<Env>,
    constants: bool,
    anyTerm: bool,
) -> (Rc<EqualityEngine>, Rc<TriggerNotify>) {
    let recorder = Rc::new(TriggerNotify::default());
    let callback: Rc<dyn EqualityEngineNotify> = recorder.clone();
    let ee = EqualityEngine::new(
        env,
        &env.getContext(),
        "eq",
        Some(&callback),
        constants,
        anyTerm,
    );
    *recorder.engine.borrow_mut() = Rc::downgrade(&ee);
    (ee, recorder)
}

#[test]
fn predicate_triggers_fire_in_merge_order_and_backtrack() {
    use TriggerEvent::Predicate;
    let nm = NodeManager::new();
    let env = Env::new(&nm, None);
    let ctx = env.getContext();
    let (ee, notify) = withTriggers(&env, false, true);
    ee.addFunctionKind(Kind::APPLY_UF, false, false);
    let u = nm.mkSort();
    let p = NodeManager::mkDummySkolem("P", &nm.mkFunctionType(&u, &nm.booleanType()), None);
    let a = NodeManager::mkDummySkolem("a", &u, None);
    let b = NodeManager::mkDummySkolem("b", &u, None);
    let ab = a.eqNode(&b);
    let nab = ab.notNode();
    let pa = nm.mkNode(Kind::APPLY_UF, (&p, &a));
    let npa = pa.notNode();

    ee.addTriggerPredicate(&ab);
    ee.addTriggerPredicate(&ab);
    ctx.push();
    ee.addTriggerPredicate(&pa);
    ee.assertPredicate(&pa, false, &npa);
    ee.assertEquality(&ab, false, &nab);
    assert_eq!(
        notify.takeEvents(),
        [Predicate(pa.clone(), false), Predicate(ab.clone(), false)]
    );
    assert_eq!(*notify.explanations.borrow(), [npa, nab]);
    ctx.pop();

    ctx.push();
    ee.assertPredicate(&pa, true, &pa);
    assert!(notify.takeEvents().is_empty());
    ee.addTriggerPredicate(&pa);
    ee.assertEquality(&ab, true, &ab);
    assert_eq!(
        notify.takeEvents(),
        [
            Predicate(pa, true),
            Predicate(ab.clone(), true),
            Predicate(ab.clone(), true)
        ]
    );
    ctx.pop();

    ctx.push();
    notify.reject.set(true);
    ee.assertEquality(&ab, true, &ab);
    assert_eq!(notify.takeEvents(), [Predicate(ab, true)]);
    assert!(!ee.consistent());
    ctx.pop();
    assert!(ee.consistent());
}

#[test]
fn term_triggers_discover_disequalities_and_restore_their_representatives() {
    use TriggerEvent::{Predicate, Term};
    let nm = NodeManager::new();
    let env = Env::new(&nm, None);
    let ctx = env.getContext();
    let (ee, notify) = withTriggers(&env, false, true);
    let u = nm.mkSort();
    let [a, b, c] = ["a", "b", "c"].map(|name| NodeManager::mkDummySkolem(name, &u, None));
    let ac = a.eqNode(&c);
    let bc = b.eqNode(&c);
    let nbc = bc.notNode();
    let ab = a.eqNode(&b);
    let nab = ab.notNode();

    ee.addTriggerTerm(&a, THEORY_UF);
    ee.addTriggerTerm(&b, THEORY_UF);
    ee.addTriggerTerm(&b, THEORY_ARRAYS);
    ee.assertEquality(&bc, false, &nbc);
    assert!(notify.takeEvents().is_empty());

    ctx.push();
    ee.addTriggerTerm(&c, THEORY_ARRAYS);
    assert_eq!(
        notify.takeEvents(),
        [Term(THEORY_ARRAYS, b.clone(), c.clone(), false)]
    );
    ee.assertEquality(&ac, true, &ac);
    assert_eq!(
        notify.takeEvents(),
        [Term(THEORY_UF, a.clone(), b.clone(), false)]
    );
    assert_eq!(
        *notify.explanations.borrow(),
        [nbc.clone(), nm.mkAnd(&[ac, nbc])]
    );
    assert_eq!(ee.getTriggerTermRepresentative(&a, THEORY_ARRAYS), c);
    assert_eq!(ee.getTriggerTermRepresentative(&c, THEORY_UF), a);
    ctx.pop();
    assert!(!ee.isTriggerTerm(&c, THEORY_ARRAYS));
    assert!(!ee.areDisequal(&a, &b, false));

    ctx.push();
    ee.addTriggerPredicate(&ab);
    ee.assertEquality(&ab, false, &nab);
    assert_eq!(
        notify.takeEvents(),
        [
            Predicate(ab.clone(), false),
            Term(THEORY_UF, a.clone(), b.clone(), false)
        ]
    );
    ctx.pop();
    assert!(!ee.areDisequal(&a, &b, false));

    ctx.push();
    ee.assertEquality(&ab, true, &ab);
    assert_eq!(
        notify.takeEvents(),
        [Term(THEORY_UF, a.clone(), b.clone(), true)]
    );
    assert_eq!(ee.getTriggerTermRepresentative(&b, THEORY_UF), a);
    assert_eq!(ee.getTriggerTermRepresentative(&a, THEORY_ARRAYS), b);
    ctx.pop();
    assert!(!ee.isTriggerTerm(&a, THEORY_ARRAYS));
}

#[test]
fn constant_triggers_keep_their_tags_when_explicit_triggers_are_disabled() {
    let nm = NodeManager::new();
    let env = Env::new(&nm, None);
    let ctx = env.getContext();
    let (ee, notify) = withTriggers(&env, true, false);
    let n = NodeManager::mkDummySkolem("n", &nm.integerType(), None);
    let one = nm.mkConstInt(&Rational::from(1));
    let eq = n.eqNode(&one);
    ee.addTriggerTerm(&n, THEORY_UF);
    assert!(ee.hasTerm(&n));
    assert!(!ee.isTriggerTerm(&n, THEORY_UF));
    ctx.push();
    ee.assertEquality(&eq, true, &eq);
    assert_eq!(ee.getTriggerTermRepresentative(&n, THEORY_UF), one);
    assert_eq!(ee.getTriggerTermRepresentative(&n, THEORY_ARRAYS), one);
    assert!(notify.takeEvents().is_empty());
    ctx.pop();
    assert!(!ee.isTriggerTerm(&n, THEORY_UF));
    assert!(!ee.hasTerm(&one));
}

#[test]
fn master_receives_proper_terms_and_merges_at_the_same_context_level() {
    let nm = NodeManager::new();
    let env = Env::new(&nm, None);
    let ctx = env.getContext();
    let master = EqualityEngine::new(&env, &ctx, "master", None, false, false);
    let local = EqualityEngine::new(&env, &ctx, "local", None, false, true);
    local.setMasterEqualityEngine(Some(&master));
    local.addFunctionKind(Kind::APPLY_UF, false, false);
    let u = nm.mkSort();
    let f = NodeManager::mkDummySkolem("f", &nm.mkFunctionType(&u, &u), None);
    let a = NodeManager::mkDummySkolem("a", &u, None);
    let b = NodeManager::mkDummySkolem("b", &u, None);
    let fa = nm.mkNode(Kind::APPLY_UF, (&f, &a));
    let fb = nm.mkNode(Kind::APPLY_UF, (&f, &b));
    let ab = a.eqNode(&b);

    local.addTerm(&fa);
    assert!(local.hasTerm(&f));
    assert!(master.hasTerm(&a) && master.hasTerm(&fa));
    assert!(!master.hasTerm(&f));
    ctx.push();
    local.addTerm(&fb);
    local.assertEquality(&ab, true, &ab);
    assert!(master.areEqual(&a, &b) && master.areEqual(&fa, &fb));
    ctx.pop();
    assert!(master.hasTerm(&fa) && !master.hasTerm(&fb));
    assert!(!master.hasTerm(&b));
}

#[test]
fn class_iterators_follow_registration_and_circular_member_order() {
    let nm = NodeManager::new();
    let env = Env::new(&nm, None);
    let ctx = env.getContext();
    let ee = EqualityEngine::new(&env, &ctx, "eq", None, false, false);
    ee.addFunctionKind(Kind::APPLY_UF, false, false);
    let u = nm.mkSort();
    let f = NodeManager::mkDummySkolem("f", &nm.mkFunctionType(&u, &u), None);
    let [a, b, c] = ["a", "b", "c"].map(|n| NodeManager::mkDummySkolem(n, &u, None));
    let fa = nm.mkNode(Kind::APPLY_UF, (&f, &a));
    let ab = a.eqNode(&b);
    let ac = a.eqNode(&c);
    ee.addTerm(&fa);
    ee.addTerm(&b);
    ee.addTerm(&c);

    let truth = nm.mkConst(&true);
    let falsity = nm.mkConst(&false);
    assert_eq!(
        EqClassesIterator::new(&ee).collect::<Vec<_>>(),
        [
            truth.clone(),
            falsity.clone(),
            a.clone(),
            fa.clone(),
            b.clone(),
            c.clone()
        ]
    );
    ctx.push();
    ee.assertEquality(&ab, true, &ab);
    ee.assertEquality(&ac, true, &ac);
    assert_eq!(
        EqClassesIterator::new(&ee).collect::<Vec<_>>(),
        [truth, falsity, a.clone(), fa]
    );
    let mut members = EqClassIterator::new(&a, &ee);
    assert_eq!(members.next(), Some(a.clone()));
    assert_eq!(members.clone().collect::<Vec<_>>(), [c, b]);
    assert_eq!(members.count(), 2);
    ctx.pop();
    assert_eq!(EqClassIterator::new(&a, &ee).collect::<Vec<_>>(), [a]);
}

#[test]
fn explains_disequality_against_a_constant_with_both_required_steps() {
    let nm = NodeManager::new();
    let env = Env::new(&nm, None);
    let ee = EqualityEngine::new(&env, &env.getContext(), "eq", None, false, false);
    let x = NodeManager::mkDummySkolem("x", &nm.integerType(), None);
    let one = nm.mkConstInt(&Rational::from(1));
    let two = nm.mkConstInt(&Rational::from(2));
    let xIsOne = x.eqNode(&one);
    ee.assertEquality(&xIsOne, true, &xIsOne);
    ee.addTerm(&two);
    assert!(ee.areDisequal(&x, &two, true));
    let mut reasons = Vec::new();
    let proof = ee.explainEquality_proof(&x, &two, false, &mut reasons);
    assert_eq!(reasons, [TNode::from(&xIsOne)]);
    assert_eq!(proof.d_id, MERGED_THROUGH_TRANS);
    assert_eq!(proof.d_node, x.eqNode(&two).notNode());
    assert_eq!(proof.d_children[0].d_node, one.eqNode(&x));
    assert_eq!(proof.d_children[1].d_id, MERGED_THROUGH_CONSTANTS);
    assert_eq!(
        proof.d_children[1].d_node,
        two.eqNode(&one).eqNode(&nm.mkConst(&false))
    );
}

#[test]
fn reconstructs_nary_prefix_conclusions_when_they_are_well_formed() {
    let nm = NodeManager::new();
    let env = Env::new(&nm, None);
    let ee = EqualityEngine::new(&env, &env.getContext(), "eq", None, false, false);
    ee.addFunctionKind(Kind::OR, false, false);
    let [p, q, r, s, t] = ["p", "q", "r", "s", "t"]
        .map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));
    let left = nm.mkOr(&[p.clone(), q.clone(), r.clone()]);
    let right = nm.mkOr(&[p.clone(), s.clone(), t.clone()]);
    let qs = q.eqNode(&s);
    let rt = r.eqNode(&t);
    ee.addTerm(&left);
    ee.addTerm(&right);
    ee.assertEquality(&qs, true, &qs);
    ee.assertEquality(&rt, true, &rt);
    let mut reasons = Vec::new();
    let proof = ee.explainEquality_proof(&left, &right, true, &mut reasons);
    assert_eq!(reasons, [TNode::from(&qs), TNode::from(&rt)]);
    assert_eq!(proof.d_id, MERGED_THROUGH_CONGRUENCE);
    assert_eq!(proof.d_node, left.eqNode(&right));
    assert_eq!(
        proof.d_children[0].d_node,
        nm.mkOr(&[p.clone(), q]).eqNode(&nm.mkOr(&[p, s]))
    );
    assert!(proof.d_children[0].d_children[0].d_node.isNull());
}
