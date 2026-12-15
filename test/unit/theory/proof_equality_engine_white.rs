use std::rc::Rc;

use eikon::options::proof_options::ProofCheckMode;
use eikon::proof::proof::CDProof;
use eikon::proof::proof_checker::ProofChecker;
use eikon::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use eikon::proof::proof_node::Pf;
use eikon::proof::proof_node_manager::ProofNodeManager;
use eikon::proof::proof_rule_checker::ProofRuleChecker;
use eikon::proof::proof_step_buffer::ProofStepBuffer;
use eikon::proof::trust_id::{TrustId, mkTrustId};
use eikon::proof::trust_node::{TrustNode, TrustNodeKind};
use eikon::smt::env::Env;
use eikon::theory::booleans::proof_checker::BoolProofRuleChecker;
use eikon::theory::booleans::theory_bool_rewriter::TheoryBoolRewriter;
use eikon::theory::builtin::proof_checker::BuiltinProofRuleChecker;
use eikon::theory::builtin::theory_builtin_rewriter::TheoryBuiltinRewriter;
use eikon::theory::uf::equality_engine::EqualityEngine;
use eikon::theory::uf::proof_checker::UfProofRuleChecker;
use eikon::theory::uf::proof_equality_engine::ProofEqEngine;
use eikon::theory::uf::theory_uf_rewriter::TheoryUfRewriter;
use eikon::theory::{THEORY_BOOL, THEORY_BUILTIN, THEORY_UF};
use eikon::{Kind, Node, NodeManager, ProofRule};

struct Fixture {
    pfee: ProofEqEngine,
    ee: Rc<EqualityEngine>,
    manager: Rc<ProofNodeManager>,
    env: Rc<Env>,
    nm: Rc<NodeManager>,
}

impl Fixture {
    fn new() -> Self {
        let nm = NodeManager::new();
        let env = Env::new(&nm, None);
        let opts = env.getOptions();
        opts.borrow_mut().write_proof().proofCheck = ProofCheckMode::EAGER;
        let pc = Rc::new(ProofChecker::new(
            &env.getStatisticsRegistry(),
            ProofCheckMode::EAGER,
            None,
        ));
        Rc::new(BuiltinProofRuleChecker::new(&nm, &env.getRewriter(), &env)).registerTo(&pc);
        Rc::new(BoolProofRuleChecker::new(&nm)).registerTo(&pc);
        Rc::new(UfProofRuleChecker::new(&nm)).registerTo(&pc);
        let rew = env.getRewriter();
        rew.registerTheoryRewriter(THEORY_BOOL, Some(Rc::new(TheoryBoolRewriter::new(&nm))));
        rew.registerTheoryRewriter(
            THEORY_BUILTIN,
            Some(Rc::new(TheoryBuiltinRewriter::new(&nm))),
        );
        rew.registerTheoryRewriter(THEORY_UF, Some(Rc::new(TheoryUfRewriter::new(&nm))));
        let manager = Rc::new(ProofNodeManager::new(&nm, &opts, &rew, &pc));
        env.finishInit_pnm(Some(&manager));
        let ee = EqualityEngine::new(&env, &env.getContext(), "eq", None, false, false);
        ee.addFunctionKind(Kind::APPLY_UF, false, false);
        let pfee = ProofEqEngine::new(&env, &ee);
        Self {
            pfee,
            ee,
            manager,
            env,
            nm,
        }
    }

    fn terms(&self) -> [Node; 3] {
        let sort = self.nm.mkSort();
        ["a", "b", "c"].map(|name| NodeManager::mkDummySkolem(name, &sort, None))
    }
}

fn checked(trust: &TrustNode, kind: TrustNodeKind) -> Pf {
    assert_eq!(trust.getKind(), kind);
    let proof = trust.toProofNode().expect("scoped proof");
    assert_eq!(proof.getResult(), trust.getProven());
    assert!(proof.isClosed());
    proof
}

fn throughSymmetry(mut proof: Pf) -> Pf {
    while proof.getRule() == ProofRule::SYMM {
        proof = proof.getChildren()[0].clone();
    }
    proof
}

fn checkAssumptions(trust: &TrustNode, expected: &[Node]) {
    let explanation = trust.getNode();
    let actual: Vec<_> = if explanation.getKind() == Kind::AND {
        explanation.begin().map(Node::from).collect()
    } else {
        vec![explanation]
    };
    assert_eq!(actual.len(), expected.len());
    assert!(expected.iter().all(|premise| actual.contains(premise)));
}

#[test]
fn fact_and_propagation_proofs_follow_different_contexts() {
    let s = Fixture::new();
    let [a, b, c] = s.terms();
    let ac = a.eqNode(&c);
    let premises = [a.eqNode(&b), b.eqNode(&c)];
    let sat = s.env.getContext();
    let user = s.env.getUserContext();
    user.push();
    sat.push();
    assert!(s.pfee.assertFact(&ac, ProofRule::TRANS, &premises, &[]));
    assert!(!s.pfee.assertFact(&ac, ProofRule::TRANS, &premises, &[]));
    let prop = s.pfee.explain(&ac);
    let proof = checked(&prop, TrustNodeKind::PROP_EXP);
    checkAssumptions(&prop, &premises);
    assert_eq!(
        throughSymmetry(proof.getChildren()[0].clone()).getRule(),
        ProofRule::TRANS
    );
    sat.pop();
    assert!(!s.ee.hasTerm(&a) && !s.ee.hasTerm(&c));
    assert!(s.pfee.explain(&ac).isNull());
    assert!(Rc::ptr_eq(&checked(&prop, TrustNodeKind::PROP_EXP), &proof));
    user.pop();
    assert!(prop.toProofNode().is_none());

    let d = NodeManager::mkDummySkolem("d", &a.getType(None), None);
    let alternate = [a.eqNode(&d), d.eqNode(&c)];
    let reason = s.nm.mkAnd(&alternate);
    assert!(s.pfee.assertFact_exp(&ac, ProofRule::TRANS, &reason, &[]));
    let prop = s.pfee.explain(&ac);
    checked(&prop, TrustNodeKind::PROP_EXP);
    checkAssumptions(&prop, &alternate);

    let refl = a.eqNode(&a);
    let prop = s.pfee.explain(&refl);
    assert_eq!(prop.getNode(), s.nm.mkConst(&true));
    let proof = checked(&prop, TrustNodeKind::PROP_EXP);
    assert_eq!(proof.getChildren()[0].getRule(), ProofRule::REFL);
}

#[test]
fn buffered_fact_proof_connects_its_helper_steps() {
    let s = Fixture::new();
    let [a, b, _] = s.terms();
    let sort = a.getType(None);
    let f = NodeManager::mkDummySkolem("f", &s.nm.mkFunctionType(&sort, &sort), None);
    let [fa, fb] = [&a, &b].map(|x| s.nm.mkNode(Kind::APPLY_UF, (&f, x)));
    let [ffa, ffb] = [&fa, &fb].map(|x| s.nm.mkNode(Kind::APPLY_UF, (&f, x)));
    let input = a.eqNode(&b);
    let intermediate = fa.eqNode(&fb);
    let conclusion = ffa.eqNode(&ffb);
    let buffer = ProofStepBuffer::new(Some(&s.manager.getChecker()), true, true);
    assert!(buffer.addStep(
        ProofRule::CONG,
        std::slice::from_ref(&intermediate),
        &[ffa],
        &conclusion
    ));
    assert!(buffer.addStep(
        ProofRule::CONG,
        std::slice::from_ref(&input),
        &[fa],
        &intermediate
    ));
    assert!(s.pfee.assertFact_buffer(&conclusion, &input, &buffer));
    let prop = s.pfee.explain(&conclusion);
    let scoped = checked(&prop, TrustNodeKind::PROP_EXP);
    checkAssumptions(&prop, &[input]);
    let outer = throughSymmetry(scoped.getChildren()[0].clone());
    assert_eq!(outer.getRule(), ProofRule::CONG);
    assert_eq!(
        throughSymmetry(outer.getChildren()[0].clone()).getRule(),
        ProofRule::CONG
    );
}

#[test]
fn lemma_can_leave_an_external_premise_unexplained() {
    let s = Fixture::new();
    let [a, b, c] = s.terms();
    let ac = a.eqNode(&c);
    let [ab, bc] = [a.eqNode(&b), b.eqNode(&c)];
    let premises = [ab.clone(), bc.clone()];
    assert!(s.ee.assertEquality(&ab, true, &ab));
    let noExplain = std::slice::from_ref(&bc);
    let lemma = s
        .pfee
        .assertLemma(&ac, ProofRule::TRANS, &premises, noExplain, &[]);
    checked(&lemma, TrustNodeKind::LEMMA);
    assert_eq!(lemma.getProven().getKind(), Kind::IMPLIES);
    assert_eq!(lemma.getProven()[1], ac);
    let db = Rc::new(CDProof::new(&s.manager, None, "fixture", true));
    assert!(db.addStep(
        &ac,
        ProofRule::TRANS,
        &premises,
        &[],
        false,
        CDPOverwrite::ASSUME_ONLY
    ));
    let pg: Rc<dyn ProofGenerator> = db;
    let generated = s.pfee.assertLemma_generator(&ac, &premises, noExplain, &pg);
    checked(&generated, TrustNodeKind::LEMMA);
    assert_eq!(generated.getProven(), lemma.getProven());

    let reason = s.nm.mkAnd(&premises);
    assert!(s.pfee.assertFact_generator(&ac, &reason, &pg));
    let prop = s.pfee.explain(&ac);
    checked(&prop, TrustNodeKind::PROP_EXP);
    checkAssumptions(&prop, &premises);
}

#[test]
fn refuting_lemma_keeps_the_negation_of_its_assumption() {
    let s = Fixture::new();
    let p = NodeManager::mkDummySkolem("p", &s.nm.booleanType(), None);
    let np = p.notNode();
    let args = [
        mkTrustId(&s.nm, TrustId::THEORY_LEMMA),
        s.nm.mkConst(&false),
    ];
    let premises = std::slice::from_ref(&np);
    let lemma = s.pfee.assertLemma(
        &s.nm.mkConst(&false),
        ProofRule::TRUST,
        premises,
        premises,
        &args,
    );
    // The pinned build publishes p with a proof of (not (not p)).
    checked(&lemma, TrustNodeKind::LEMMA);
    assert_eq!(lemma.getProven(), np.notNode());
}

#[test]
fn literal_conflict_rewrites_the_constant_merge_to_false() {
    let s = Fixture::new();
    let p = NodeManager::mkDummySkolem("p", &s.nm.booleanType(), None);
    let np = p.notNode();
    let truth = s.nm.mkConst(&true);
    let falsehood = s.nm.mkConst(&false);
    assert!(s.ee.assertPredicate(&p, true, &p));
    assert!(s.ee.assertPredicate(&p, false, &np));
    assert!(!s.ee.consistent());
    let conflict = s.pfee.assertConflict(&falsehood.eqNode(&truth));
    let proof = checked(&conflict, TrustNodeKind::CONFLICT);
    checkAssumptions(&conflict, &[p, np]);
    assert_eq!(
        proof.getChildren()[0].getRule(),
        ProofRule::MACRO_SR_PRED_ELIM
    );
}

#[test]
fn unconditional_conflict_proof_has_its_published_conclusion() {
    let s = Fixture::new();
    let args = [
        mkTrustId(&s.nm, TrustId::THEORY_LEMMA),
        s.nm.mkConst(&false),
    ];
    let conflict = s.pfee.assertConflict_step(ProofRule::TRUST, &[], &args);
    assert_eq!(conflict.getNode(), s.nm.mkConst(&true));
    let proof = checked(&conflict, TrustNodeKind::CONFLICT);
    assert_eq!(proof.getRule(), ProofRule::SCOPE);
    assert_eq!(proof.getChildren()[0].getResult(), s.nm.mkConst(&false));
}
