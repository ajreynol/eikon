//! Invertibility-condition regressions; no upstream test-file counterpart.

use std::rc::Rc;

use eikon::expr::node_algorithm::hasSubterm;
use eikon::theory::booleans::theory_bool_rewriter::TheoryBoolRewriter;
use eikon::theory::builtin::theory_builtin_rewriter::TheoryBuiltinRewriter;
use eikon::theory::bv::theory_bv_rewriter::TheoryBVRewriter;
use eikon::theory::evaluator::Evaluator;
use eikon::theory::quantifiers::bv_inverter_utils as bi;
use eikon::theory::rewriter::Rewriter;
use eikon::theory::theory_id::*;
use eikon::theory::uf::theory_uf_rewriter::TheoryUfRewriter;
use eikon::{BitVector, BitVectorSignExtend, Kind, Node, NodeManager};

const RELATIONS: [Kind; 5] = [
    Kind::EQUAL,
    Kind::BITVECTOR_ULT,
    Kind::BITVECTOR_UGT,
    Kind::BITVECTOR_SLT,
    Kind::BITVECTOR_SGT,
];

fn evaluator(nm: &NodeManager) -> (Rc<Rewriter>, Evaluator) {
    let rr = Rewriter::new(nm);
    let builtin = Rc::new(TheoryBuiltinRewriter::new(nm));
    for i in 0..THEORY_LAST.0 {
        rr.registerTheoryRewriter(TheoryId(i), Some(builtin.clone()));
    }
    rr.registerTheoryRewriter(THEORY_BOOL, Some(Rc::new(TheoryBoolRewriter::new(nm))));
    rr.registerTheoryRewriter(THEORY_BV, Some(Rc::new(TheoryBVRewriter::new(nm))));
    rr.registerTheoryRewriter(THEORY_UF, Some(Rc::new(TheoryUfRewriter::new(nm))));
    let eval = Evaluator::new(Some(&rr), None);
    (rr, eval)
}

fn signed(value: u64, w: u32) -> i64 {
    ((value << (64 - w)) as i64) >> (64 - w)
}

fn relation(k: Kind, a: u64, b: u64, w: u32) -> bool {
    match k {
        Kind::EQUAL => a == b,
        Kind::BITVECTOR_ULT => a < b,
        Kind::BITVECTOR_UGT => a > b,
        Kind::BITVECTOR_SLT => signed(a, w) < signed(b, w),
        Kind::BITVECTOR_SGT => signed(a, w) > signed(b, w),
        _ => unreachable!(),
    }
}

fn operation(k: Kind, a: u64, b: u64, w: u32) -> u64 {
    let mask = (1u64 << w) - 1;
    match k {
        Kind::BITVECTOR_MULT => (a * b) & mask,
        Kind::BITVECTOR_UREM => a.checked_rem(b).unwrap_or(a),
        Kind::BITVECTOR_UDIV => a.checked_div(b).unwrap_or(mask),
        Kind::BITVECTOR_AND => a & b,
        Kind::BITVECTOR_OR => a | b,
        Kind::BITVECTOR_LSHR => {
            if b >= u64::from(w) {
                0
            } else {
                a >> b
            }
        }
        Kind::BITVECTOR_SHL => {
            if b >= u64::from(w) {
                0
            } else {
                (a << b) & mask
            }
        }
        Kind::BITVECTOR_ASHR => ((signed(a, w) >> b.min(u64::from(w - 1))) as u64) & mask,
        _ => unreachable!(),
    }
}

fn condition(nm: &NodeManager, ic: &Node, x: &Node) -> Node {
    assert!(ic.getType(Some(true)).isBoolean());
    let cond = if ic.getKind() == Kind::IMPLIES {
        Node::from(&ic[0])
    } else {
        nm.mkConst(&true)
    };
    assert!(!hasSubterm(&cond, x, None));
    cond
}

type Builder = fn(bool, Kind, Kind, usize, &Node, &Node, &Node) -> Node;

#[test]
fn binary_conditions_match_existence_over_all_small_bitvectors() {
    let nm = NodeManager::new();
    let (_rr, eval) = evaluator(&nm);
    let builders: [(Kind, Builder); 8] = [
        (Kind::BITVECTOR_MULT, bi::getICBvMult),
        (Kind::BITVECTOR_UREM, bi::getICBvUrem),
        (Kind::BITVECTOR_UDIV, bi::getICBvUdiv),
        (Kind::BITVECTOR_AND, bi::getICBvAndOr),
        (Kind::BITVECTOR_OR, bi::getICBvAndOr),
        (Kind::BITVECTOR_LSHR, bi::getICBvLshr),
        (Kind::BITVECTOR_ASHR, bi::getICBvAshr),
        (Kind::BITVECTOR_SHL, bi::getICBvShl),
    ];
    for w in 1..=3 {
        let ty = nm.mkBitVectorType(w);
        let x = NodeManager::mkBoundVar("x", &ty);
        let s = NodeManager::mkBoundVar("s", &ty);
        let t = NodeManager::mkBoundVar("t", &ty);
        let values: Vec<Node> = (0..1u64 << w)
            .map(|v| nm.mkConst(&BitVector::new(w, v)))
            .collect();
        for (k, build) in builders {
            for litk in RELATIONS {
                for pol in [false, true] {
                    for idx in [0, 1] {
                        let ic = build(pol, litk, k, idx, &x, &s, &t);
                        let cond = condition(&nm, &ic, &x);
                        for (sv, sn) in values.iter().enumerate() {
                            for (tv, tn) in values.iter().enumerate() {
                                let test = |xv: u64| {
                                    let (a, b) = if idx == 0 {
                                        (xv, sv as u64)
                                    } else {
                                        (sv as u64, xv)
                                    };
                                    relation(litk, operation(k, a, b, w), tv as u64, w) == pol
                                };
                                let exists = (0..1u64 << w).any(test);
                                let result = eval.eval(
                                    &cond,
                                    &[s.clone(), t.clone()],
                                    &[sn.clone(), tn.clone()],
                                    None,
                                );
                                assert_eq!(
                                    *result.getConst::<bool>(),
                                    exists,
                                    "k:{k:?} relation:{litk:?} pol:{pol} idx:{idx} w:{w} s:{sv} t:{tv}"
                                );
                                let xv = (sv + tv) % values.len();
                                let result = eval.eval(
                                    &ic,
                                    &[x.clone(), s.clone(), t.clone()],
                                    &[values[xv].clone(), sn.clone(), tn.clone()],
                                    None,
                                );
                                assert_eq!(*result.getConst::<bool>(), !exists || test(xv as u64));
                            }
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn comparison_conditions_match_signed_and_unsigned_extrema() {
    let nm = NodeManager::new();
    let (_rr, eval) = evaluator(&nm);
    for w in 1..=4 {
        let ty = nm.mkBitVectorType(w);
        let x = NodeManager::mkBoundVar("x", &ty);
        let t = NodeManager::mkBoundVar("t", &ty);
        for k in RELATIONS.into_iter().skip(1) {
            for pol in [false, true] {
                let ic = if matches!(k, Kind::BITVECTOR_ULT | Kind::BITVECTOR_UGT) {
                    bi::getICBvUltUgt(pol, k, &x, &t)
                } else {
                    bi::getICBvSltSgt(pol, k, &x, &t)
                };
                let cond = condition(&nm, &ic, &x);
                for tv in 0..1u64 << w {
                    let tn = nm.mkConst(&BitVector::new(w, tv));
                    let exists = (0..1u64 << w).any(|xv| relation(k, xv, tv, w) == pol);
                    let result = eval.eval(
                        &cond,
                        std::slice::from_ref(&t),
                        std::slice::from_ref(&tn),
                        None,
                    );
                    assert_eq!(*result.getConst::<bool>(), exists);
                    for xv in 0..1u64 << w {
                        let xn = nm.mkConst(&BitVector::new(w, xv));
                        let result =
                            eval.eval(&ic, &[x.clone(), t.clone()], &[xn, tn.clone()], None);
                        assert_eq!(
                            *result.getConst::<bool>(),
                            !exists || (relation(k, xv, tv, w) == pol)
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn concatenation_conditions_cover_first_middle_and_last_operands() {
    let nm = NodeManager::new();
    let (_rr, eval) = evaluator(&nm);
    for n in 2..=4usize {
        let vars: Vec<Node> = (0..n)
            .map(|_| NodeManager::mkBoundVar_type(&nm.mkBitVectorType(1)))
            .collect();
        let sv_t = nm.mkNode(Kind::BITVECTOR_CONCAT, &vars);
        let t = NodeManager::mkBoundVar("t", &nm.mkBitVectorType(n as u32));
        for idx in 0..n {
            let x = &vars[idx];
            for litk in RELATIONS {
                for pol in [false, true] {
                    let ic = bi::getICBvConcat(pol, litk, idx, x, &sv_t, &t);
                    let cond = condition(&nm, &ic, x);
                    for packed in 0..1u64 << n {
                        let mut args = vars.clone();
                        args.push(t.clone());
                        let mut vals: Vec<Node> = (0..n)
                            .map(|i| nm.mkConst(&BitVector::new(1, (packed >> (n - 1 - i)) & 1)))
                            .collect();
                        for tv in 0..1u64 << n {
                            vals.push(nm.mkConst(&BitVector::new(n as u32, tv)));
                            let test = |xv| {
                                let bits = (packed & !(1 << (n - 1 - idx))) | (xv << (n - 1 - idx));
                                relation(litk, bits, tv, n as u32) == pol
                            };
                            let exists = (0..2).any(test);
                            let result = eval.eval(&cond, &args, &vals, None);
                            assert_eq!(
                                *result.getConst::<bool>(),
                                exists,
                                "relation:{litk:?} pol:{pol} idx:{idx} n:{n} packed:{packed} t:{tv}"
                            );
                            let result = eval.eval(&ic, &args, &vals, None);
                            assert_eq!(
                                *result.getConst::<bool>(),
                                !exists || test((packed >> (n - 1 - idx)) & 1)
                            );
                            vals.pop();
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn sign_extension_conditions_match_every_small_signed_input() {
    let nm = NodeManager::new();
    let (_rr, eval) = evaluator(&nm);
    for wx in 1..=3 {
        let x = NodeManager::mkBoundVar("x", &nm.mkBitVectorType(wx));
        for ws in 1..=2 {
            let w = wx + ws;
            let t = NodeManager::mkBoundVar("t", &nm.mkBitVectorType(w));
            let op = nm.mkConst(&BitVectorSignExtend::new(ws));
            let sv_t = nm.mkNode(&op, &x);
            for litk in RELATIONS {
                for pol in [false, true] {
                    let ic = bi::getICBvSext(pol, litk, 0, &x, &sv_t, &t);
                    let cond = condition(&nm, &ic, &x);
                    for tv in 0..1u64 << w {
                        let tn = nm.mkConst(&BitVector::new(w, tv));
                        let test = |xv| {
                            relation(litk, (signed(xv, wx) as u64) & ((1 << w) - 1), tv, w) == pol
                        };
                        let exists = (0..1u64 << wx).any(test);
                        let result = eval.eval(
                            &cond,
                            std::slice::from_ref(&t),
                            std::slice::from_ref(&tn),
                            None,
                        );
                        assert_eq!(
                            *result.getConst::<bool>(),
                            exists,
                            "relation:{litk:?} pol:{pol} xwidth:{wx} extend:{ws} t:{tv}"
                        );
                        for xv in 0..1u64 << wx {
                            let xn = nm.mkConst(&BitVector::new(wx, xv));
                            let result =
                                eval.eval(&ic, &[x.clone(), t.clone()], &[xn, tn.clone()], None);
                            assert_eq!(*result.getConst::<bool>(), !exists || test(xv));
                        }
                    }
                }
            }
        }
    }
}
