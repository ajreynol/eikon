//! Port of test/unit/theory/theory_strings_infer_proof_cons_black.cpp.
//!
//! eikon: the fixture makes its own `SolverEngine`, as `TestSmtNoFinishInit`
//! is not ported (test/unit/test_smt.rs).

use std::rc::Rc;

use eikon::proof::proof::CDProof;
use eikon::proof::proof_node::Pf;
use eikon::proof::proof_node_algorithm::{getFreeAssumptions, getSubproofRule};
use eikon::smt::env::Env;
use eikon::smt::solver_engine::SolverEngine;
use eikon::theory::inference_id::InferenceId;
use eikon::theory::strings::infer_proof_cons::InferProofCons;
use eikon::{Kind, Node, NodeManager, ProofRule, String};

/// `class TestTheoryBlackStringsInferProofCons : public TestSmtNoFinishInit`
struct TestTheoryBlackStringsInferProofCons {
    d_nodeManager: Rc<NodeManager>,
    d_slvEngine: Rc<SolverEngine>,
    d_a: Node,
    d_b: Node,
    d_c: Node,
    d_d: Node,
    d_x: Node,
    d_y: Node,
    d_emp: Node,
}

impl TestTheoryBlackStringsInferProofCons {
    fn SetUp() -> Self {
        let d_nodeManager = NodeManager::new();
        let d_slvEngine = SolverEngine::new(&d_nodeManager, None);
        d_slvEngine.setOption("produce-proofs", "true", None);
        d_slvEngine.setOption("proof-check", "eager", None);
        d_slvEngine.finishInit();
        let st = d_nodeManager.stringType();
        let d_a = NodeManager::mkDummySkolem("a", &st, None);
        let d_b = NodeManager::mkDummySkolem("b", &st, None);
        let d_c = NodeManager::mkDummySkolem("c", &st, None);
        let d_d = NodeManager::mkDummySkolem("d", &st, None);
        let d_x = NodeManager::mkDummySkolem("x", &st, None);
        let d_y = NodeManager::mkDummySkolem("y", &st, None);
        let d_emp = d_nodeManager.mkConst(&String::new_str("", None));
        Self {
            d_nodeManager,
            d_slvEngine,
            d_a,
            d_b,
            d_c,
            d_d,
            d_x,
            d_y,
            d_emp,
        }
    }

    fn concat(&self, children: &[&Node], reverse: bool) -> Node {
        let mut cs: Vec<Node> = children.iter().map(|c| (*c).clone()).collect();
        if reverse {
            cs.reverse();
        }
        self.d_nodeManager.mkNode(Kind::STRING_CONCAT, &cs)
    }

    fn str(&self, s: &str) -> Node {
        self.d_nodeManager.mkConst(&String::new_str(s, None))
    }

    fn check(&self, id: InferenceId, conc: &Node, exp: &[Node], reverse: bool) {
        let env: Rc<Env> = self.d_slvEngine.getEnv();
        let pnm = env.getProofNodeManager().unwrap();
        let cdp = Rc::new(CDProof::new(&pnm, None, "CDProof", true));
        assert!(InferProofCons::convert(&env, id, reverse, conc, exp, &cdp));
        let pf: Pf = cdp.getProofFor(conc);
        assert_eq!(pf.getResult(), *conc);
        let mut trusted: Vec<Pf> = Vec::new();
        getSubproofRule(&pf, ProofRule::TRUST, &mut trusted);
        assert!(trusted.is_empty());
        let mut assumptions: Vec<Node> = Vec::new();
        getFreeAssumptions(&pf, &mut assumptions);
        for a in &assumptions {
            assert!(exp.contains(a), "{}", a.toString());
        }
    }
}

#[test]
fn cycle_variable_representative() {
    let t = TestTheoryBlackStringsInferProofCons::SetUp();
    let n = t.concat(&[&t.d_a, &t.d_b], false);
    t.check(
        InferenceId::STRINGS_I_CYCLE,
        &t.d_b.eqNode(&t.d_emp),
        &[t.d_a.eqNode(&t.d_x), t.d_x.eqNode(&n)],
        false,
    );
}

#[test]
fn cycle_concat_representative() {
    let t = TestTheoryBlackStringsInferProofCons::SetUp();
    let n = t.concat(&[&t.d_a, &t.d_b], false);
    t.check(
        InferenceId::STRINGS_I_CYCLE,
        &t.d_b.eqNode(&t.d_emp),
        &[t.d_a.eqNode(&n), n.eqNode(&n)],
        false,
    );
}

#[test]
fn cycle_component_representative() {
    let t = TestTheoryBlackStringsInferProofCons::SetUp();
    let n = t.concat(&[&t.d_a, &t.d_b], false);
    t.check(
        InferenceId::STRINGS_I_CYCLE,
        &t.d_b.eqNode(&t.d_emp),
        &[t.d_a.eqNode(&t.d_a), t.d_a.eqNode(&n)],
        false,
    );
}

#[test]
fn cycle_multiple_edges() {
    let t = TestTheoryBlackStringsInferProofCons::SetUp();
    let n = t.concat(&[&t.d_a, &t.d_b], false);
    let m = t.concat(&[&t.d_c, &t.d_d], false);
    t.check(
        InferenceId::STRINGS_I_CYCLE,
        &t.d_b.eqNode(&t.d_emp),
        &[
            t.d_c.eqNode(&t.d_x),
            t.d_y.eqNode(&m),
            t.d_a.eqNode(&t.d_y),
            t.d_x.eqNode(&n),
        ],
        false,
    );
}

#[test]
fn cycle_repeated_component() {
    let t = TestTheoryBlackStringsInferProofCons::SetUp();
    let n = t.concat(&[&t.d_a, &t.d_b, &t.d_a], false);
    t.check(
        InferenceId::STRINGS_I_CYCLE,
        &t.d_b.eqNode(&t.d_emp),
        &[t.d_a.eqNode(&t.d_x), t.d_x.eqNode(&n)],
        false,
    );
}

#[test]
fn flat_endpoint_repeated_component() {
    let t = TestTheoryBlackStringsInferProofCons::SetUp();
    for reverse in [false, true] {
        let n = t.concat(&[&t.d_a, &t.d_a], reverse);
        let m = t.concat(&[&t.d_b, &t.d_c], reverse);
        t.check(
            InferenceId::STRINGS_F_ENDPOINT_EQ,
            &t.d_a.eqNode(&t.d_c),
            &[t.d_a.eqNode(&t.d_b), n.eqNode(&m)],
            reverse,
        );
    }
}

#[test]
fn flat_unify_repeated_component() {
    let t = TestTheoryBlackStringsInferProofCons::SetUp();
    let nm = &t.d_nodeManager;
    let len = nm
        .mkNode(Kind::STRING_LENGTH, (&t.d_a,))
        .eqNode(&nm.mkNode(Kind::STRING_LENGTH, (&t.d_c,)));
    for reverse in [false, true] {
        let n = t.concat(&[&t.d_a, &t.d_a, &t.d_x], reverse);
        let m = t.concat(&[&t.d_b, &t.d_c, &t.d_y], reverse);
        t.check(
            InferenceId::STRINGS_F_UNIFY,
            &t.d_a.eqNode(&t.d_c),
            &[
                t.d_a.eqNode(&t.d_b),
                t.d_b.eqNode(&t.d_d),
                n.eqNode(&m),
                len.clone(),
            ],
            reverse,
        );
    }
}

#[test]
fn flat_empty_component() {
    let t = TestTheoryBlackStringsInferProofCons::SetUp();
    for reverse in [false, true] {
        let n = t.concat(&[&t.d_a, &t.d_x, &t.d_a], reverse);
        let m = t.concat(&[&t.d_b, &t.d_c], reverse);
        t.check(
            InferenceId::STRINGS_F_ENDPOINT_EQ,
            &t.d_a.eqNode(&t.d_c),
            &[t.d_a.eqNode(&t.d_b), t.d_x.eqNode(&t.d_emp), n.eqNode(&m)],
            reverse,
        );
    }
}

#[test]
fn flat_const_duplicate_lhs() {
    let t = TestTheoryBlackStringsInferProofCons::SetUp();
    let b = t.str("b");
    let c = t.str("c");
    for reverse in [false, true] {
        let n = t.concat(&[&t.d_a, &t.d_a], reverse);
        let m = t.concat(&[&t.d_b, &c], reverse);
        t.check(
            InferenceId::STRINGS_F_CONST,
            &t.d_nodeManager.mkConst(&false),
            &[t.d_a.eqNode(&b), t.d_a.eqNode(&t.d_b), n.eqNode(&m)],
            reverse,
        );
    }
}

#[test]
fn flat_const_concat() {
    let t = TestTheoryBlackStringsInferProofCons::SetUp();
    let a = t.str("a");
    let b = t.str("b");
    let c = t.str("c");
    for reverse in [false, true] {
        let n = t.concat(&[&t.d_x, &t.d_x], reverse);
        let m = t.concat(&[&t.d_y, &c], reverse);
        t.check(
            InferenceId::STRINGS_F_CONST,
            &t.d_nodeManager.mkConst(&false),
            &[
                t.d_a.eqNode(&a),
                t.d_b.eqNode(&b),
                t.d_x.eqNode(&t.concat(&[&t.d_a, &t.d_b], false)),
                t.d_x.eqNode(&t.d_y),
                n.eqNode(&m),
            ],
            reverse,
        );
    }
}

#[test]
fn flat_const_overlapping_equalities() {
    let t = TestTheoryBlackStringsInferProofCons::SetUp();
    let b = t.str("b");
    let c = t.str("c");
    for reverse in [false, true] {
        let n = t.concat(&[&t.d_a, &t.d_a, &t.d_c, &t.d_d], reverse);
        let m = t.concat(&[&t.d_b, &t.d_c, &t.d_b, &c], reverse);
        t.check(
            InferenceId::STRINGS_F_CONST,
            &t.d_nodeManager.mkConst(&false),
            &[
                t.d_d.eqNode(&b),
                t.d_a.eqNode(&t.d_b),
                t.d_a.eqNode(&t.d_c),
                t.d_c.eqNode(&t.d_b),
                n.eqNode(&m),
            ],
            reverse,
        );
    }
}
