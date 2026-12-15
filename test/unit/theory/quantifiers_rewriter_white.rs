//! Quantifier-rewriter regressions; no upstream test-file counterpart.

use std::cell::RefCell;
use std::rc::Rc;

use eikon::expr::node_algorithm::{getFreeVariables, hasBoundVar_fvs, hasClosure};
use eikon::options::options::Options;
use eikon::options::quantifiers_options::{MiniscopeQuantMode, UserPatMode};
use eikon::theory::arith::arith_rewriter::ArithRewriter;
use eikon::theory::evaluator::Evaluator;
use eikon::theory::quantifiers::quantifiers_attributes::{QAttributes, QuantAttributes};
use eikon::theory::quantifiers::quantifiers_rewriter::QuantifiersRewriter;
use eikon::theory::theory_id::{THEORY_ARITH, THEORY_QUANTIFIERS};
use eikon::theory::theory_rewriter::{TheoryRewriteCtx, TheoryRewriter};
use eikon::util::hash::HashSet;
use eikon::{BitVector, Kind, Node, NodeManager, ProofRewriteRule, Rational};

fn quant(nm: &NodeManager, vars: &[Node], body: &Node) -> Node {
    nm.mkNode(Kind::FORALL, (&nm.mkNode(Kind::BOUND_VAR_LIST, vars), body))
}

// An independent finite-domain interpretation, including nested quantifiers.
fn truth(n: &Node, eval: &Evaluator) -> bool {
    match n.getKind() {
        Kind::FORALL | Kind::EXISTS => {
            fn values(n: &Node, i: usize, body: &Node, eval: &Evaluator) -> bool {
                if i == n[0].getNumChildren() {
                    return truth(body, eval);
                }
                let nm = n.getNodeManager();
                let v = &n[0][i];
                let tn = v.getType(None);
                let domain = if tn.isBoolean() {
                    vec![nm.mkConst(&false), nm.mkConst(&true)]
                } else {
                    assert!(tn.isBitVector());
                    (0..1u32 << tn.getBitVectorSize())
                        .map(|x| nm.mkConst(&BitVector::new(tn.getBitVectorSize(), x)))
                        .collect()
                };
                let mut vals = domain
                    .iter()
                    .map(|c| values(n, i + 1, &body.substitute(v, c, None), eval));
                if n.getKind() == Kind::FORALL {
                    vals.all(|b| b)
                } else {
                    vals.any(|b| b)
                }
            }
            values(n, 0, &Node::from(&n[1]), eval)
        }
        Kind::NOT => !truth(&Node::from(&n[0]), eval),
        Kind::AND => n.begin().all(|c| truth(&Node::from(c), eval)),
        Kind::OR => n.begin().any(|c| truth(&Node::from(c), eval)),
        Kind::IMPLIES => !truth(&Node::from(&n[0]), eval) || truth(&Node::from(&n[1]), eval),
        Kind::XOR => truth(&Node::from(&n[0]), eval) != truth(&Node::from(&n[1]), eval),
        Kind::EQUAL if n[0].getType(None).isBoolean() => {
            truth(&Node::from(&n[0]), eval) == truth(&Node::from(&n[1]), eval)
        }
        Kind::ITE if n.getType(None).isBoolean() => truth(
            &Node::from(
                &n[if truth(&Node::from(&n[0]), eval) {
                    1
                } else {
                    2
                }],
            ),
            eval,
        ),
        _ => {
            let value = eval.eval(n, &[], &[], None);
            assert!(!value.isNull(), "cannot evaluate {}", n.toString());
            *value.getConst::<bool>()
        }
    }
}

#[test]
fn finite_boolean_and_bv_quantifiers_preserve_truth() {
    for mode in [
        MiniscopeQuantMode::OFF,
        MiniscopeQuantMode::CONJ,
        MiniscopeQuantMode::FV,
        MiniscopeQuantMode::CONJ_AND_FV,
        MiniscopeQuantMode::AGG,
    ] {
        let nm = NodeManager::new();
        let opts = Rc::new(RefCell::new(Options::default()));
        opts.borrow_mut().write_quantifiers().miniscopeQuant = mode;
        let qr = Rc::new(QuantifiersRewriter::new(&nm, &opts));
        let (rr, eval) = super::bv_inverter_utils_white::evaluator(&nm);
        rr.registerTheoryRewriter(THEORY_QUANTIFIERS, Some(qr));
        let p = NodeManager::mkBoundVar("p", &nm.booleanType());
        let q = NodeManager::mkBoundVar("q", &nm.booleanType());
        let atoms = [
            p.clone(),
            q.clone(),
            p.notNode(),
            q.notNode(),
            nm.mkConst(&true),
            nm.mkConst(&false),
        ];
        for a in &atoms {
            for b in &atoms {
                for k in [Kind::AND, Kind::OR, Kind::EQUAL, Kind::IMPLIES, Kind::XOR] {
                    let body = nm.mkNode(k, (a, b));
                    for kq in [Kind::FORALL, Kind::EXISTS] {
                        let n = nm.mkNode(kq, (&nm.mkNode(Kind::BOUND_VAR_LIST, (&p, &q)), &body));
                        let r = rr.rewrite(&n);
                        assert_eq!(
                            truth(&n, &eval),
                            truth(&r, &eval),
                            "{} -> {}",
                            n.toString(),
                            r.toString()
                        );
                        assert_eq!(r.getType(Some(true)), nm.booleanType());
                    }
                }
            }
        }
        let tn = nm.mkBitVectorType(3);
        let x = NodeManager::mkBoundVar("x", &tn);
        let y = NodeManager::mkBoundVar("y", &tn);
        let three = nm.mkConst(&BitVector::new(3, 3u32));
        for k in [
            Kind::BITVECTOR_ADD,
            Kind::BITVECTOR_XOR,
            Kind::BITVECTOR_MULT,
            Kind::BITVECTOR_AND,
            Kind::BITVECTOR_SHL,
        ] {
            let lhs = nm.mkNode(k, (&x, &three));
            let eq = lhs.eqNode(&y);
            for body in [
                eq.clone(),
                eq.notNode(),
                nm.mkNode(Kind::OR, (&eq.notNode(), &x.eqNode(&y))),
                nm.mkNode(Kind::ITE, (&eq, &x.eqNode(&three), &y.eqNode(&three))),
            ] {
                let n = quant(&nm, &[x.clone(), y.clone()], &body);
                let r = rr.rewrite(&n);
                assert_eq!(
                    truth(&n, &eval),
                    truth(&r, &eval),
                    "{} -> {}",
                    n.toString(),
                    r.toString()
                );
            }
        }
    }
}

#[test]
fn capture_checks_include_nested_binders_and_operators() {
    let nm = NodeManager::new();
    let opts = Rc::default();
    let qr = QuantifiersRewriter::new(&nm, &opts);
    let x = NodeManager::mkBoundVar("x", &nm.integerType());
    let y = NodeManager::mkBoundVar("y", &nm.integerType());
    let zero = nm.mkConstInt(&Rational::from(0));
    let inner = quant(&nm, std::slice::from_ref(&y), &x.eqNode(&y));
    let body = nm.mkNode(Kind::OR, (&x.eqNode(&y).notNode(), &inner));
    assert!(!QuantifiersRewriter::isSafeSubsTerm(&body, &y));
    assert!(QuantifiersRewriter::isSafeSubsTerm(&body, &zero));
    let mut vars = vec![x.clone()];
    assert!(!qr.getVarElim(
        &body,
        &mut vars,
        &mut Vec::new(),
        &mut Vec::new(),
        &mut Vec::new(),
        None
    ));
    assert_eq!(vars, vec![x.clone()]);
    let lam = nm.mkNode(Kind::LAMBDA, (&nm.mkNode(Kind::BOUND_VAR_LIST, &y), &x));
    let app = nm.mkNode(Kind::APPLY_UF, (&lam, &zero));
    assert!(hasClosure(&app));
    let mut fvs = HashSet::default();
    fvs.insert(y);
    assert!(hasBoundVar_fvs(&app, &fvs));
    fvs.clear();
    assert!(!hasBoundVar_fvs(&app, &fvs));
}

#[test]
fn prenexing_reuses_cached_names_but_separates_repeated_subformulas() {
    let nm = NodeManager::new();
    let qr = QuantifiersRewriter::new(&nm, &Rc::default());
    let x = NodeManager::mkBoundVar("x", &nm.integerType());
    let y = NodeManager::mkBoundVar("y", &nm.integerType());
    let inner = quant(&nm, std::slice::from_ref(&y), &x.eqNode(&y));
    let body = nm.mkNode(Kind::OR, (&inner, &inner));
    let outer = quant(&nm, std::slice::from_ref(&x), &body);
    let mut first = Vec::new();
    let result = qr.computePrenex(&outer, &body, &mut first, true);
    assert_eq!(first.len(), 2);
    assert_ne!(first[0], first[1]);
    assert!(first.iter().all(|v| *v != y));
    let mut again = Vec::new();
    assert_eq!(qr.computePrenex(&outer, &body, &mut again, true), result);
    assert_eq!(first, again);
    let mut negative = Vec::new();
    assert_eq!(qr.computePrenex(&outer, &body, &mut negative, false), body);
    assert!(negative.is_empty());
}

#[test]
fn eager_merging_preserves_an_inner_pattern_before_unused_var_elimination() {
    let nm = NodeManager::new();
    let opts = Rc::new(RefCell::new(Options::default()));
    let qr = QuantifiersRewriter::new(&nm, &opts);
    let x = NodeManager::mkBoundVar("x", &nm.integerType());
    let y = NodeManager::mkBoundVar("y", &nm.integerType());
    let f = NodeManager::mkDummySkolem(
        "f",
        &nm.mkFunctionType(&nm.integerType(), &nm.booleanType()),
        None,
    );
    let px = nm.mkNode(Kind::APPLY_UF, (&f, &x));
    let pattern = nm.mkNode(Kind::INST_PATTERN_LIST, nm.mkNode(Kind::INST_PATTERN, &px));
    let inner = nm.mkNode(
        Kind::FORALL,
        (&nm.mkNode(Kind::BOUND_VAR_LIST, &y), &px, &pattern),
    );
    let outer = quant(&nm, std::slice::from_ref(&x), &inner);
    let merged = qr.preRewrite(&outer).d_node;
    assert_eq!(merged[2], pattern);
    assert_eq!(merged[0].getNumChildren(), 2);
    let mut qa = QAttributes::new();
    QuantAttributes::computeQuantAttributes(&merged, &mut qa);
    opts.borrow_mut().write_quantifiers().userPatternsQuant = UserPatMode::STRICT;
    assert!(!QuantifiersRewriter::isStandard(&merged, &opts.borrow()));
    let reduced = qr.computeMiniscoping(&merged, &qa, false, false);
    assert_eq!(reduced[0].getNumChildren(), 1);
    assert_eq!(reduced[0][0], x);
    assert_eq!(reduced[2], pattern);
    assert!(qa.d_hasPattern);
}

#[test]
fn infinite_projection_respects_other_occurrences_and_annotations() {
    let nm = NodeManager::new();
    let qr = QuantifiersRewriter::new(&nm, &Rc::default());
    let x = NodeManager::mkBoundVar("x", &nm.integerType());
    let y = NodeManager::mkBoundVar("y", &nm.integerType());
    let zero = nm.mkConstInt(&Rational::from(0));
    let geq = nm.mkNode(Kind::GEQ, (&x, &y));
    let body = nm.mkNode(Kind::OR, (&geq, &x.eqNode(&zero)));
    let mut args = vec![x.clone()];
    assert_eq!(
        qr.getVarElimIneq(&body, &mut args, &QAttributes::new()),
        nm.mkConst(&false)
    );
    assert!(args.is_empty());
    for blocked in [
        nm.mkNode(Kind::OR, (&geq, &nm.mkNode(Kind::GEQ, (&zero, &x)))),
        nm.mkNode(
            Kind::OR,
            (
                &geq,
                &nm.mkNode(Kind::EQUAL, (&nm.mkNode(Kind::MULT, (&x, &x)), &y)),
            ),
        ),
    ] {
        let mut args = vec![x.clone()];
        assert!(
            qr.getVarElimIneq(&blocked, &mut args, &QAttributes::new())
                .isNull()
        );
        assert_eq!(args, vec![x.clone()]);
    }
    let mut qa = QAttributes::new();
    qa.d_ipl = nm.mkNode(Kind::INST_PATTERN_LIST, nm.mkNode(Kind::INST_PATTERN, &x));
    assert!(qr.getVarElimIneq(&body, &mut vec![x], &qa).isNull());
}

#[test]
fn arithmetic_bv_elimination_and_primitive_rule_registration() {
    let nm = NodeManager::new();
    let opts = Rc::new(RefCell::new(Options::default()));
    let qr = QuantifiersRewriter::new(&nm, &opts);
    let (rr, _) = super::bv_inverter_utils_white::evaluator(&nm);
    rr.registerTheoryRewriter(
        THEORY_ARITH,
        Some(Rc::new(ArithRewriter::new(&nm, &std::rc::Weak::new()))),
    );
    let x = NodeManager::mkBoundVar("x", &nm.realType());
    let y = NodeManager::mkBoundVar("y", &nm.realType());
    let two = nm.mkConstReal(&Rational::from(2));
    let lit = nm.mkNode(Kind::MULT, (&two, &x)).eqNode(&y);
    let mut var = Node::null();
    let slv = qr.getVarElimEq(&lit, std::slice::from_ref(&x), &mut var, None);
    assert_eq!(var, x);
    assert!(!slv.isNull());
    assert!(QuantifiersRewriter::isVarElim(&x, &slv));
    let half = nm.mkConstReal(&Rational::new_str("1/2", None));
    assert_eq!(
        rr.rewrite(&slv),
        rr.rewrite(&nm.mkNode(Kind::MULT, (&half, &y)))
    );
    let bx = NodeManager::mkBoundVar("bx", &nm.mkBitVectorType(3));
    let three = nm.mkConst(&BitVector::new(3, 3u32));
    let cycle = nm.mkNode(Kind::BITVECTOR_ADD, (&bx, &bx)).eqNode(&three);
    assert!(
        qr.getVarElimEq(&cycle, std::slice::from_ref(&bx), &mut Node::null(), None)
            .isNull()
    );
    let n = quant(&nm, std::slice::from_ref(&x), &x.eqNode(&y).notNode());
    let r = qr.rewriteViaRule(ProofRewriteRule::QUANT_VAR_ELIM_EQ, &n);
    assert_eq!(r, nm.mkConst(&false));
    assert_eq!(
        qr.findRule(&n, &r, TheoryRewriteCtx::PRE_DSL),
        ProofRewriteRule::NONE
    );
    opts.borrow_mut().write_quantifiers().varElimQuant = false;
    assert!(
        qr.rewriteViaRule(ProofRewriteRule::MACRO_QUANT_VAR_ELIM_EQ, &n)
            .isNull()
    );
    assert_eq!(
        qr.rewriteViaRule(ProofRewriteRule::QUANT_VAR_ELIM_EQ, &n),
        r
    );
    let mut fvs = HashSet::default();
    getFreeVariables(&r, &mut fvs);
    assert!(fvs.is_empty());
}
