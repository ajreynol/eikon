//! Safe-mode BV equality-inversion regressions; no upstream file counterpart.

use eikon::theory::booleans::theory_bool_rewriter::TheoryBoolRewriter;
use eikon::theory::quantifiers::bv_inverter::BvInverter;
use eikon::theory::theory_rewriter::{TheoryRewriteCtx, TheoryRewriter};
use eikon::util::hash::HashSet;
use eikon::{
    BitVector, BitVectorExtract, BitVectorSignExtend, Kind, Node, NodeManager, ProofRewriteRule,
};

fn solve(nm: &NodeManager, lit: &Node, v: &Node) -> Node {
    let mut disallowed = HashSet::default();
    disallowed.insert(Kind::BITVECTOR_CONCAT);
    TheoryBoolRewriter::getBvInvertSolve(nm, lit, v, &mut disallowed, None)
}

#[test]
fn exact_inverses_preserve_equality_over_all_small_values() {
    let nm = NodeManager::new();
    let ty = nm.mkBitVectorType(3);
    let x = NodeManager::mkBoundVar("x", &ty);
    let s = NodeManager::mkBoundVar("s", &ty);
    let t = NodeManager::mkBoundVar("t", &ty);
    let three = nm.mkConst(&BitVector::new(3, 3u32));
    let forms = vec![
        x.clone(),
        nm.mkNode(Kind::BITVECTOR_NOT, &x),
        nm.mkNode(Kind::BITVECTOR_NEG, &x),
        nm.mkNode(Kind::BITVECTOR_ADD, (&s, &x)),
        nm.mkNode(Kind::BITVECTOR_ADD, (&s, &x, &s)),
        nm.mkNode(Kind::BITVECTOR_XOR, (&x, &s)),
        nm.mkNode(Kind::BITVECTOR_XOR, (&s, &x, &s)),
        nm.mkNode(Kind::BITVECTOR_MULT, (&three, &x)),
        nm.mkNode(
            Kind::BITVECTOR_NEG,
            nm.mkNode(Kind::BITVECTOR_ADD, (&s, &x)),
        ),
        // The helper preserves equivalence even if it does not eliminate x.
        // Quantifier rewriting separately rejects solutions that still use x.
        nm.mkNode(Kind::BITVECTOR_ADD, (&x, &x)),
    ];
    let values: Vec<Node> = (0..8u32)
        .map(|v| nm.mkConst(&BitVector::new(3, v)))
        .collect();
    let (_rr, eval) = super::bv_inverter_utils_white::evaluator(&nm);
    for lhs in forms {
        for reverse in [false, true] {
            let lit = if reverse {
                t.eqNode(&lhs)
            } else {
                lhs.eqNode(&t)
            };
            let result = solve(&nm, &lit, &x);
            assert!(!result.isNull());
            assert_eq!(result.getType(Some(true)), ty);
            let solved = x.eqNode(&result);
            for xv in &values {
                for sv in &values {
                    for tv in &values {
                        let vars = [x.clone(), s.clone(), t.clone()];
                        let vals = [xv.clone(), sv.clone(), tv.clone()];
                        assert_eq!(
                            eval.eval(&lit, &vars, &vals, None),
                            eval.eval(&solved, &vars, &vals, None)
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn witness_requiring_paths_return_null() {
    let nm = NodeManager::new();
    let ty = nm.mkBitVectorType(8);
    let x = NodeManager::mkBoundVar("x", &ty);
    let s = NodeManager::mkBoundVar("s", &ty);
    let t = NodeManager::mkBoundVar("t", &ty);
    let two = nm.mkConst(&BitVector::new(8, 2u32));
    for k in [
        Kind::BITVECTOR_MULT,
        Kind::BITVECTOR_SHL,
        Kind::BITVECTOR_UREM,
        Kind::BITVECTOR_UDIV,
        Kind::BITVECTOR_AND,
        Kind::BITVECTOR_OR,
        Kind::BITVECTOR_LSHR,
        Kind::BITVECTOR_ASHR,
    ] {
        for reverse in [false, true] {
            let lhs = if reverse {
                nm.mkNode(k, (&s, &x))
            } else {
                nm.mkNode(k, (&x, &s))
            };
            assert!(solve(&nm, &lhs.eqNode(&t), &x).isNull());
        }
    }
    assert!(
        solve(
            &nm,
            &nm.mkNode(Kind::BITVECTOR_MULT, (&x, &two)).eqNode(&t),
            &x
        )
        .isNull()
    );
    let ext = nm.mkNode(&nm.mkConst(&BitVectorSignExtend::new(1)), &x);
    let target = NodeManager::mkBoundVar("e", &nm.mkBitVectorType(9));
    assert!(solve(&nm, &ext.eqNode(&target), &x).isNull());
}

#[test]
fn path_search_appends_reversed_indices_and_solving_consumes_them() {
    let nm = NodeManager::new();
    let ty = nm.mkBitVectorType(8);
    let x = NodeManager::mkBoundVar("x", &ty);
    let s = NodeManager::mkBoundVar("s", &ty);
    let t = NodeManager::mkBoundVar("t", &ty);
    let lhs = nm.mkNode(
        Kind::BITVECTOR_ADD,
        (&s, &nm.mkNode(Kind::BITVECTOR_NEG, &x)),
    );
    let lit = t.eqNode(&lhs);
    let mut inv = BvInverter::new();
    let mut path = vec![17];
    assert_eq!(inv.getPathToPv(&lit, &x, &mut path), lit);
    assert_eq!(path, vec![17, 0, 1, 1]);
    path.clear();
    inv.getPathToPv(&lit, &x, &mut path);
    assert!(!inv.solveBvLit(&x, &lit, &mut path).isNull());
    assert!(path.is_empty());
    let inner = nm.mkNode(
        Kind::BITVECTOR_AND,
        (&nm.mkNode(Kind::BITVECTOR_NEG, &x), &s),
    );
    let bad = nm.mkNode(Kind::BITVECTOR_ADD, (&s, &inner)).eqNode(&t);
    inv.getPathToPv(&bad, &x, &mut path);
    assert!(inv.solveBvLit(&x, &bad, &mut path).isNull());
    assert_eq!(path, vec![0]);
}

#[test]
fn concat_and_noninvertible_paths_are_rejected() {
    let nm = NodeManager::new();
    let x = NodeManager::mkBoundVar("x", &nm.mkBitVectorType(8));
    let y = NodeManager::mkBoundVar("y", &nm.mkBitVectorType(8));
    let concat = nm.mkNode(Kind::BITVECTOR_CONCAT, (&x, &y));
    let t = NodeManager::mkBoundVar("t", &nm.mkBitVectorType(16));
    let lit = concat.eqNode(&t);
    assert!(solve(&nm, &lit, &x).isNull());
    let extraction = nm.mkNode(&nm.mkConst(&BitVectorExtract::new(3, 0)), &x);
    let target = NodeManager::mkBoundVar("u", &nm.mkBitVectorType(4));
    let mut path = vec![9];
    assert!(
        BvInverter::new()
            .getPathToPv(&extraction.eqNode(&target), &x, &mut path)
            .isNull()
    );
    assert_eq!(path, vec![9]);
    assert!(solve(&nm, &x.eqNode(&y), &target).isNull());
}

#[test]
fn solve_variables_are_cached_per_type_and_instance() {
    let nm = NodeManager::new();
    let mut a = BvInverter::new();
    let mut b = BvInverter::new();
    let av = a.getSolveVariable(&nm.mkBitVectorType(8));
    assert_eq!(av, a.getSolveVariable(&nm.mkBitVectorType(8)));
    assert_ne!(av, a.getSolveVariable(&nm.mkBitVectorType(16)));
    assert_ne!(av, b.getSolveVariable(&nm.mkBitVectorType(8)));
}

#[test]
fn boolean_inversion_rule_is_registered_only_after_dsl() {
    let nm = NodeManager::new();
    let boolrw = TheoryBoolRewriter::new(&nm);
    let ty = nm.mkBitVectorType(8);
    let x = NodeManager::mkBoundVar("x", &ty);
    let s = NodeManager::mkBoundVar("s", &ty);
    let t = NodeManager::mkBoundVar("t", &ty);
    let lit = nm.mkNode(Kind::BITVECTOR_ADD, (&x, &s)).eqNode(&t);
    let solved = x.eqNode(&nm.mkNode(Kind::BITVECTOR_SUB, (&t, &s)));
    let goal = lit.eqNode(&solved);
    let rule = ProofRewriteRule::MACRO_BOOL_BV_INVERT_SOLVE;
    let yes = nm.mkConst(&true);
    assert_eq!(boolrw.rewriteViaRule(rule, &goal), yes);
    assert_eq!(
        boolrw.findRule(&goal, &yes, TheoryRewriteCtx::POST_DSL),
        rule
    );
    assert_eq!(
        boolrw.findRule(&goal, &yes, TheoryRewriteCtx::PRE_DSL),
        ProofRewriteRule::NONE
    );
    assert_eq!(
        boolrw.findRule(&goal, &yes, TheoryRewriteCtx::DSL_SUBCALL),
        ProofRewriteRule::NONE
    );
    assert!(
        boolrw
            .rewriteViaRule(rule, &lit.eqNode(&x.eqNode(&s)))
            .isNull()
    );
    assert!(boolrw.rewriteViaRule(rule, &lit).isNull());
}
