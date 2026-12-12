//! Equality-engine regressions for congruence, explanations and backtracking.

use std::cell::RefCell;
use std::rc::{Rc, Weak};

use eikon::smt::env::Env;
use eikon::theory::THEORY_BOOL;
use eikon::theory::booleans::theory_bool_rewriter::TheoryBoolRewriter;
use eikon::theory::uf::equality_engine::EqualityEngine;
use eikon::theory::uf::equality_engine_notify::EqualityEngineNotify;
use eikon::{Kind, Node, NodeManager, TNode};

#[test]
fn curried_congruence_disequality_and_nested_backtracking() {
    let nm = NodeManager::new();
    let env = Env::new(&nm, None);
    let context = env.getContext();
    let ee = EqualityEngine::new(&env, &context, "eq", None);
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
    let ee = EqualityEngine::new(&env, &context, "eq", Some(&callback));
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
    let ee = EqualityEngine::new(&env, &context, "eq", None);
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
    context.pop();
    assert!(!ee.areEqual(&np, &falsity));

    context.push();
    assert!(ee.assertPredicate(&p, false, &np));
    assert!(ee.areEqual(&np, &truth));
    assert_eq!(ee.mkExplainLit(&np), np);
    context.pop();
    assert!(!ee.areEqual(&np, &truth));
}
