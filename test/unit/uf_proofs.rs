//! UF proof-rule regressions; no upstream unit-test counterpart.
use std::rc::Rc;
use std::slice::from_ref;

use eikon::options::proof_options::ProofCheckMode;
use eikon::proof::proof_checker::ProofChecker;
use eikon::proof::proof_node_algorithm::getCongRule;
use eikon::proof::proof_node_manager::ProofNodeManager;
use eikon::proof::proof_rule_checker::ProofRuleChecker;
use eikon::theory::evaluator::Evaluator;
use eikon::theory::uf::proof_checker::UfProofRuleChecker;
use eikon::util::statistics_registry::StatisticsRegistry;
use eikon::{BitVector, BitVectorExtract, Integer, Kind, Node, NodeManager, ProofRule, Rational};

fn var(nm: &NodeManager, name: &str) -> Node {
    NodeManager::mkDummySkolem(name, &nm.integerType(), None)
}

#[test]
fn equality_steps_dispatch_through_the_proof_manager() {
    use ProofRule::*;
    let nm = NodeManager::new();
    let sr = StatisticsRegistry::new(None, None, None);
    let checker = Rc::new(UfProofRuleChecker::new(&nm));
    let pc = Rc::new(ProofChecker::new(&sr, ProofCheckMode::EAGER, None));
    checker.clone().registerTo(&pc);
    let rr = super::proof_foundations::rewriter(&nm);
    let pnm = ProofNodeManager::new(&nm, &Rc::default(), &rr, &pc);
    let (x, y, z) = (var(&nm, "x"), var(&nm, "y"), var(&nm, "z"));
    let refl = pnm.mkNode(REFL, &[], from_ref(&x), &Node::null()).unwrap();
    assert_eq!(refl.getResult(), x.eqNode(&x));
    let xy = pnm.mkAssume(&x.eqNode(&y));
    let yz = pnm.mkAssume(&y.eqNode(&z));
    let trans = pnm
        .mkNode(TRANS, &[xy.clone(), yz], &[], &Node::null())
        .unwrap();
    assert_eq!(trans.getResult(), x.eqNode(&z));
    let symm = pnm.mkNode(SYMM, from_ref(&xy), &[], &Node::null()).unwrap();
    assert_eq!(symm.getResult(), y.eqNode(&x));
    assert_eq!(
        checker.check(SYMM, &[x.eqNode(&y).notNode()], &[]),
        y.eqNode(&x).notNode()
    );
    assert_eq!(checker.check(TRANS, &[x.eqNode(&y)], &[]), x.eqNode(&y));
    assert!(
        checker
            .check(TRANS, &[x.eqNode(&y), z.eqNode(&y)], &[])
            .isNull()
    );
    assert!(
        checker
            .check(TRANS, &[x.eqNode(&y), y.eqNode(&z).notNode()], &[])
            .isNull()
    );
    assert!(checker.check(SYMM, &[nm.mkConst(&true)], &[]).isNull());
    for rule in [
        REFL,
        SYMM,
        TRANS,
        CONG,
        NARY_CONG,
        PAIRWISE_CONG,
        TRUE_INTRO,
        TRUE_ELIM,
        FALSE_INTRO,
        FALSE_ELIM,
        HO_CONG,
        UBV_TO_INT_RANGE,
    ] {
        assert!(pc.getCheckerFor(rule).is_some());
        assert_eq!(pc.getPedanticLevel(rule), 0);
    }
}

#[test]
fn congruence_preserves_operators_and_closure_binders() {
    use ProofRule::*;
    let nm = NodeManager::new();
    let c = UfProofRuleChecker::new(&nm);
    let (x, y, z) = (var(&nm, "x"), var(&nm, "y"), var(&nm, "z"));
    let eqs = [x.eqNode(&y), y.eqNode(&z), z.eqNode(&x)];
    let f = NodeManager::mkDummySkolem(
        "f",
        &nm.mkFunctionType_args(
            &[nm.integerType(), nm.integerType(), nm.integerType()],
            &nm.integerType(),
        ),
        None,
    );
    let bvx = NodeManager::mkDummySkolem("bvx", &nm.mkBitVectorType(8), None);
    let bvy = NodeManager::mkDummySkolem("bvy", &nm.mkBitVectorType(8), None);
    let op = nm.mkConst(&BitVectorExtract::new(6, 2));
    for (left, right, premises, rule) in [
        (
            nm.mkNode(Kind::ADD, (&x, &y, &z)),
            nm.mkNode(Kind::ADD, (&y, &z, &x)),
            eqs.to_vec(),
            NARY_CONG,
        ),
        (
            nm.mkNode(Kind::DISTINCT, (&x, &y, &z)),
            nm.mkNode(Kind::DISTINCT, (&y, &z, &x)),
            eqs.to_vec(),
            PAIRWISE_CONG,
        ),
        (
            nm.mkNode(Kind::APPLY_UF, (&f, &x, &y, &z)),
            nm.mkNode(Kind::APPLY_UF, (&f, &y, &z, &x)),
            eqs.to_vec(),
            CONG,
        ),
        (
            nm.mkNode(&op, &bvx),
            nm.mkNode(&op, &bvy),
            vec![bvx.eqNode(&bvy)],
            CONG,
        ),
    ] {
        let mut args = Vec::new();
        assert_eq!(getCongRule(&left, &mut args), rule);
        assert_eq!(c.check(rule, &premises, &args), left.eqNode(&right));
        assert!(c.check(rule, &[nm.mkConst(&true)], &args).isNull());
        assert!(c.check(rule, &premises, &[]).isNull());
    }
    let p = NodeManager::mkBoundVar("p", &nm.booleanType());
    let vars = nm.mkNode(Kind::BOUND_VAR_LIST, &p);
    let body = p.orNode(&p.notNode());
    let pattern = nm.mkNode(Kind::INST_PATTERN_LIST, nm.mkNode(Kind::INST_PATTERN, &p));
    let left = nm.mkNode(Kind::FORALL, (&vars, &body, &pattern));
    let right = nm.mkNode(Kind::FORALL, (&vars, &p, &pattern));
    assert_eq!(
        c.check(
            CONG,
            &[body.eqNode(&p), pattern.eqNode(&pattern)],
            from_ref(&left)
        ),
        left.eqNode(&right)
    );
    assert_eq!(right[0], vars);
}

#[test]
fn function_operator_congruence_and_boolean_equality_bridges() {
    use ProofRule::*;
    let nm = NodeManager::new();
    let c = UfProofRuleChecker::new(&nm);
    let ty = nm.mkFunctionType(&nm.integerType(), &nm.integerType());
    let f = NodeManager::mkDummySkolem("f", &ty, None);
    let g = NodeManager::mkDummySkolem("g", &ty, None);
    let (x, y) = (var(&nm, "x"), var(&nm, "y"));
    let premises = [f.eqNode(&g), x.eqNode(&y)];
    for kind in [Kind::HO_APPLY, Kind::APPLY_UF] {
        let args = if kind == Kind::HO_APPLY {
            vec![]
        } else {
            vec![<dyn ProofRuleChecker>::mkKindNode(&nm, kind)]
        };
        let left = nm.mkNode(kind, (&f, &x));
        let right = nm.mkNode(kind, (&g, &y));
        assert_eq!(c.check(HO_CONG, &premises, &args), left.eqNode(&right));
    }
    assert!(c.check(HO_CONG, &premises, &[nm.mkConst(&true)]).isNull());
    assert!(c.check(HO_CONG, &[nm.mkConst(&true)], &[]).isNull());
    let p = NodeManager::mkDummySkolem("p", &nm.booleanType(), None);
    let yes = nm.mkConst(&true);
    let no = nm.mkConst(&false);
    let introduced = c.check(TRUE_INTRO, from_ref(&p), &[]);
    assert_eq!(c.check(TRUE_ELIM, from_ref(&introduced), &[]), p);
    let introduced = c.check(FALSE_INTRO, &[p.notNode()], &[]);
    assert_eq!(c.check(FALSE_ELIM, from_ref(&introduced), &[]), p.notNode());
    assert!(c.check(TRUE_ELIM, &[p.eqNode(&no)], &[]).isNull());
    assert!(c.check(TRUE_ELIM, &[yes.eqNode(&p)], &[]).isNull());
    assert!(c.check(FALSE_ELIM, &[p.eqNode(&yes)], &[]).isNull());
    assert!(c.check(FALSE_ELIM, &[no.eqNode(&p)], &[]).isNull());
    assert!(c.check(FALSE_INTRO, from_ref(&p), &[]).isNull());
}

#[test]
fn unsigned_conversion_bounds_are_exclusive_and_arbitrary_precision() {
    let nm = NodeManager::new();
    let c = UfProofRuleChecker::new(&nm);
    let evaluator = Evaluator::new(None, None);
    let yes = nm.mkConst(&true);
    for width in [1, 2, 4, 8, 65, 129] {
        let x = NodeManager::mkDummySkolem("bv", &nm.mkBitVectorType(width), None);
        let conversion = nm.mkNode(Kind::BITVECTOR_UBV_TO_INT, &x);
        let range = c.check(ProofRule::UBV_TO_INT_RANGE, &[], from_ref(&conversion));
        let upper = Integer::from(2).pow(width);
        assert_eq!(range.getKind(), Kind::AND);
        assert_eq!(range[0].getKind(), Kind::LEQ);
        assert_eq!(range[1].getKind(), Kind::LT);
        assert_eq!(
            *range[1][1].getConst::<Rational>(),
            Rational::from(upper.clone())
        );
        let max = nm.mkConst(&BitVector::new(width, upper - Integer::from(1)));
        let zero = nm.mkConst(&BitVector::new(width, 0));
        for value in [zero, max] {
            assert_eq!(evaluator.eval(&range, from_ref(&x), &[value], None), yes);
        }
        if width <= 4 {
            for value in 0..1u32 << width {
                let value = nm.mkConst(&BitVector::new(width, value));
                assert_eq!(evaluator.eval(&range, from_ref(&x), &[value], None), yes);
            }
        }
    }
    assert!(
        c.check(
            ProofRule::UBV_TO_INT_RANGE,
            &[],
            &[nm.mkConstInt(&Rational::from(0))]
        )
        .isNull()
    );
}
