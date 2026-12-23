//! Datatype-rewriter regressions; no upstream test-file counterpart.

use std::cell::RefCell;
use std::rc::Rc;

use eikon::expr::dtype::DType;
use eikon::expr::dtype_cons::DTypeConstructor;
use eikon::expr::sygus_grammar::SygusGrammar;
use eikon::options::options::Options;
use eikon::theory::arith::arith_rewriter::ArithRewriter;
use eikon::theory::booleans::theory_bool_rewriter::TheoryBoolRewriter;
use eikon::theory::builtin::theory_builtin_rewriter::TheoryBuiltinRewriter;
use eikon::theory::datatypes::datatypes_rewriter::DatatypesRewriter;
use eikon::theory::datatypes::project_op::ProjectOp;
use eikon::theory::datatypes::tuple_utils::TupleUtils;
use eikon::theory::evaluator::Evaluator;
use eikon::theory::rewriter::Rewriter;
use eikon::theory::theory_id::*;
use eikon::theory::theory_rewriter::{REWRITE_DONE, TheoryRewriteCtx, TheoryRewriter};
use eikon::{Kind, NodeManager, ProofRewriteRule, Rational, TypeNode};

fn with_rewriter(
    f: impl FnOnce(&NodeManager, &DatatypesRewriter, &Rewriter, &Rc<RefCell<Options>>),
) {
    let nm = NodeManager::new();
    let rr = Rewriter::new(&nm);
    let builtin = Rc::new(TheoryBuiltinRewriter::new(&nm));
    for i in 0..THEORY_LAST.0 {
        rr.registerTheoryRewriter(TheoryId(i), Some(builtin.clone()));
    }
    rr.registerTheoryRewriter(THEORY_BOOL, Some(Rc::new(TheoryBoolRewriter::new(&nm))));
    rr.registerTheoryRewriter(
        THEORY_ARITH,
        Some(Rc::new(ArithRewriter::new(&nm, &std::rc::Weak::new()))),
    );
    let opts = Rc::new(RefCell::new(Options::default()));
    let eval = Rc::new(Evaluator::new(None, None));
    let dt = Rc::new(DatatypesRewriter::new(&nm, Some(&eval), &opts));
    rr.registerTheoryRewriter(THEORY_DATATYPES, Some(dt.clone()));
    f(&nm, &dt, &rr, &opts);
}

fn list(nm: &NodeManager) -> TypeNode {
    let dt = DType::new("List");
    dt.addConstructor(Rc::new(DTypeConstructor::new("nil", None)));
    let cons = Rc::new(DTypeConstructor::new("cons", None));
    cons.addArg("head", &nm.integerType());
    cons.addArgSelf("tail");
    dt.addConstructor(cons);
    nm.mkDatatypeType(&dt)
}

#[test]
fn selectors_testers_updaters_and_constructor_clashes() {
    with_rewriter(|nm, dt, rr, _| {
        let tn = list(nm);
        let def = tn.getDType();
        let nil = nm.mkNode(Kind::APPLY_CONSTRUCTOR, def.index(0).getConstructor());
        let one = nm.mkConstInt(&Rational::from(1));
        let two = nm.mkConstInt(&Rational::from(2));
        let cons = nm.mkNode(
            Kind::APPLY_CONSTRUCTOR,
            (&def.index(1).getConstructor(), &one, &nil),
        );
        let head = nm.mkNode(Kind::APPLY_SELECTOR, (&def.index(1).getSelector(0), &cons));
        assert_eq!(rr.rewrite(&head), one);
        let wrong = nm.mkNode(Kind::APPLY_SELECTOR, (&def.index(1).getSelector(0), &nil));
        assert_eq!(rr.rewrite(&wrong), wrong);
        for (c, expected) in [(0, false), (1, true)] {
            let tester = nm.mkNode(Kind::APPLY_TESTER, (&def.index(c).getTester(), &cons));
            assert_eq!(rr.rewrite(&tester), nm.mkConst(&expected));
        }
        let updater = def.index(1).index(0).getUpdater();
        let update = nm.mkNode(Kind::APPLY_UPDATER, (&updater, &cons, &two));
        let expected = nm.mkNode(
            Kind::APPLY_CONSTRUCTOR,
            (&def.index(1).getConstructor(), &two, &nil),
        );
        assert_eq!(rr.rewrite(&update), expected);
        assert_eq!(rr.rewrite(&dt.expandUpdater(&update)), expected);
        let wrong_update = nm.mkNode(Kind::APPLY_UPDATER, (&updater, &nil, &two));
        assert_eq!(rr.rewrite(&wrong_update), nil);
        assert_eq!(
            rr.rewrite(&nm.mkNode(Kind::EQUAL, (&cons, &nil))),
            nm.mkConst(&false)
        );
        assert_eq!(DatatypesRewriter::normalizeConstant(&cons), cons);
        assert_eq!(rr.rewrite(&rr.rewrite(&cons)), cons);
    });
}

#[test]
fn parametric_constructors_are_ascribed_before_rewriting() {
    with_rewriter(|nm, dt, rr, _| {
        let param = nm.mkSort_name("T", None);
        let list = DType::new_params("ParamList", std::slice::from_ref(&param));
        list.addConstructor(Rc::new(DTypeConstructor::new("pnil", None)));
        let cons = Rc::new(DTypeConstructor::new("pcons", None));
        cons.addArg("phead", &param);
        cons.addArgSelf("ptail");
        list.addConstructor(cons);
        let generic = nm.mkDatatypeType(&list);
        let tn = generic.instantiate(&[nm.integerType()]);
        let def = tn.getDType();
        let nil = nm.mkNode(
            Kind::APPLY_CONSTRUCTOR,
            def.index(0).getInstantiatedConstructor(&tn),
        );
        let one = nm.mkConstInt(&Rational::from(1));
        let raw = nm.mkNode(
            Kind::APPLY_CONSTRUCTOR,
            (&def.index(1).getConstructor(), &one, &nil),
        );
        assert_eq!(raw.getType(None), tn);
        let pre = dt.preRewrite(&raw);
        assert_eq!(pre.d_status, REWRITE_DONE);
        assert_eq!(
            pre.d_node.getOperator().getKind(),
            Kind::APPLY_TYPE_ASCRIPTION
        );
        assert_eq!(pre.d_node.getType(None), tn);
        assert_eq!(rr.rewrite(&raw), pre.d_node);
        let update = nm.mkNode(
            Kind::APPLY_UPDATER,
            (&def.index(1).index(0).getUpdater(), &raw, &one),
        );
        let expanded = dt.expandUpdater(&update);
        assert_eq!(expanded.getType(None), tn);
        assert_eq!(rr.rewrite(&expanded), rr.rewrite(&raw));
    });
}

/// Selectors are shared only for SyGuS datatypes (cvc5 #13320): a selector
/// applied to a term built by another constructor has an unspecified value,
/// which a shared selector does not preserve.
#[test]
fn shared_selector_expansion_uses_live_options_and_keeps_rewrite_caches_valid() {
    with_rewriter(|nm, dt, rr, opts| {
        let choice = DType::new("Choice");
        for name in ["left", "right"] {
            let c = Rc::new(DTypeConstructor::new(name, None));
            c.addArg(format!("{name}_value"), &nm.integerType());
            choice.addConstructor(c);
        }
        let ctn = nm.mkDatatypeType(&choice);
        let cdef = ctn.getDType();
        let c = NodeManager::mkBoundVar("c", &ctn);
        let plain = nm.mkNode(Kind::APPLY_SELECTOR, (&cdef.index(0).getSelector(0), &c));

        let int = nm.integerType();
        let x = NodeManager::mkBoundVar("x", &int);
        let start = NodeManager::mkBoundVar("Start", &int);
        let mut grammar = SygusGrammar::new(std::slice::from_ref(&x), std::slice::from_ref(&start));
        grammar.addRules(
            &start,
            &[
                x.clone(),
                nm.mkNode(Kind::ADD, (&start, &start)),
                nm.mkNode(Kind::SUB, (&start, &start)),
            ],
        );
        let tn = grammar.resolve(None);
        let def = tn.getDType();
        assert!(def.isSygus());
        let y = NodeManager::mkBoundVar("y", &tn);
        let external = nm.mkNode(Kind::APPLY_SELECTOR, (&def.index(1).getSelector(0), &y));
        let cached = rr.rewrite(&external);
        assert!(dt.expandDefinition(&external).isNull());
        opts.borrow_mut().write_datatypes().dtSharedSelectors = true;
        assert!(dt.expandDefinition(&plain).isNull());
        let expanded = dt.expandDefinition(&external);
        assert!(!expanded.isNull());
        assert_eq!(
            expanded.getOperator(),
            def.index(1).getSharedSelector(&tn, 0)
        );
        assert_eq!(rr.rewrite(&external), cached);
        let formal = nm.mkNode(Kind::APPLY_CONSTRUCTOR, def.index(0).getConstructor());
        let difference = nm.mkNode(
            Kind::APPLY_CONSTRUCTOR,
            (&def.index(2).getConstructor(), &formal, &formal),
        );
        let shared = nm.mkNode(Kind::APPLY_SELECTOR, (&expanded.getOperator(), &difference));
        assert_eq!(rr.rewrite(&shared), formal);
        assert!(
            dt.rewriteViaRule(ProofRewriteRule::DT_COLLAPSE_SELECTOR, &shared)
                .isNull()
        );
        assert!(dt.expandDefinition(&expanded).isNull());
        opts.borrow_mut().write_datatypes().dtSharedSelectors = false;
        assert!(dt.expandDefinition(&external).isNull());
        assert_eq!(rr.rewrite(&external), cached);
    });
}

#[test]
fn constructor_equalities_and_cycle_rules_dispatch_and_register() {
    with_rewriter(|nm, dt, rr, _| {
        use ProofRewriteRule::*;
        let tn = list(nm);
        let def = tn.getDType();
        let tail = NodeManager::mkBoundVar("tail", &tn);
        let x = NodeManager::mkBoundVar("x", &nm.integerType());
        let y = NodeManager::mkBoundVar("y", &nm.integerType());
        let op = def.index(1).getConstructor();
        let left = nm.mkNode(Kind::APPLY_CONSTRUCTOR, (&op, &x, &tail));
        let right = nm.mkNode(Kind::APPLY_CONSTRUCTOR, (&op, &y, &tail));
        let equality = nm.mkNode(Kind::EQUAL, (&left, &right));
        assert_eq!(dt.rewriteViaRule(MACRO_DT_CONS_EQ, &equality), x.eqNode(&y));
        let primitive = dt.rewriteViaRule(DT_CONS_EQ, &equality);
        assert_eq!(rr.rewrite(&primitive), rr.rewrite(&x.eqNode(&y)));
        let cycle = tail.eqNode(&left);
        assert_eq!(rr.rewriteViaRule(DT_CYCLE, &cycle), nm.mkConst(&false));
        let head = nm.mkNode(Kind::APPLY_SELECTOR, (&def.index(1).getSelector(0), &left));
        for ctx in [
            TheoryRewriteCtx::PRE_DSL,
            TheoryRewriteCtx::DSL_SUBCALL,
            TheoryRewriteCtx::POST_DSL,
        ] {
            let expected = if ctx == TheoryRewriteCtx::PRE_DSL {
                DT_COLLAPSE_SELECTOR
            } else {
                NONE
            };
            assert_eq!(dt.findRule(&head, &x, ctx), expected);
            assert_eq!(rr.findRule(&head, &x, ctx), expected);
        }
        assert!(dt.rewriteViaRule(DT_CYCLE, &tail.eqNode(&tail)).isNull());
        assert!(
            dt.rewriteViaRule(DT_COLLAPSE_SELECTOR, &nm.mkConst(&true))
                .isNull()
        );
    });
}

#[test]
fn datatype_sizes_and_height_bounds_count_only_datatype_fields() {
    with_rewriter(|nm, _, rr, _| {
        let tn = list(nm);
        let def = tn.getDType();
        let nil = nm.mkNode(Kind::APPLY_CONSTRUCTOR, def.index(0).getConstructor());
        let value = nm.mkConstInt(&Rational::from(7));
        let cons = nm.mkNode(
            Kind::APPLY_CONSTRUCTOR,
            (&def.index(1).getConstructor(), &value, &nil),
        );
        assert_eq!(
            rr.rewrite(&nm.mkNode(Kind::DT_SIZE, &nil)),
            nm.mkConstInt(&Rational::from(1))
        );
        assert_eq!(
            rr.rewrite(&nm.mkNode(Kind::DT_SIZE, &cons)),
            nm.mkConstInt(&Rational::from(2))
        );
        for (kind, bound, expected) in [
            (Kind::DT_HEIGHT_BOUND, 0, false),
            (Kind::DT_HEIGHT_BOUND, 1, true),
            (Kind::DT_SIZE_BOUND, 1, false),
            (Kind::DT_SIZE_BOUND, 2, true),
        ] {
            let bound = nm.mkConstInt(&Rational::from(bound));
            assert_eq!(
                rr.rewrite(&nm.mkNode(kind, (&cons, &bound))),
                nm.mkConst(&expected)
            );
        }
    });
}

#[test]
fn tuple_projection_preserves_repeated_fields_and_eliminates_tuple_updaters() {
    with_rewriter(|nm, dt, rr, _| {
        let tn = nm.mkTupleType(&[nm.integerType(), nm.booleanType()]);
        let def = tn.getDType();
        let c = def.index(0);
        let one = nm.mkConstInt(&Rational::from(1));
        let t = nm.mkConst(&true);
        let f = nm.mkConst(&false);
        let tuple = nm.mkNode(Kind::APPLY_CONSTRUCTOR, (&c.getConstructor(), &one, &t));
        let projection = TupleUtils::getTupleProjection(&[1, 0, 1], &tuple);
        let normal = rr.rewrite(&projection);
        assert_eq!(normal.getNumChildren(), 3);
        assert_eq!(normal[0], *t);
        assert_eq!(normal[1], *one);
        assert_eq!(normal[2], *t);
        let op = nm.mkConst_kind(Kind::TUPLE_PROJECT_OP, &ProjectOp::new(vec![1, 0, 1]));
        assert_eq!(
            rr.rewrite(&nm.mkNode(Kind::TUPLE_PROJECT, (&op, &tuple))),
            normal
        );
        let empty = rr.rewrite(&TupleUtils::getTupleProjection(&[], &tuple));
        assert_eq!(empty.getNumChildren(), 0);
        assert!(empty.getType(None).isTuple());
        let updater = c.index(1).getUpdater();
        let update = nm.mkNode(Kind::APPLY_UPDATER, (&updater, &tuple, &f));
        let expansion = dt.expandUpdater(&update);
        assert_eq!(expansion.getKind(), Kind::APPLY_CONSTRUCTOR);
        let result = rr.rewrite(&expansion);
        assert_eq!(result[0], *one);
        assert_eq!(result[1], *f);
    });
}

#[test]
fn sygus_evaluation_unfolds_partial_terms_and_substitutes_formals() {
    with_rewriter(|nm, _, rr, _| {
        let int = nm.integerType();
        let x = NodeManager::mkBoundVar("x", &int);
        let start = NodeManager::mkBoundVar("Start", &int);
        let zero = nm.mkConstInt(&Rational::from(0));
        let three = nm.mkConstInt(&Rational::from(3));
        let mut grammar = SygusGrammar::new(std::slice::from_ref(&x), std::slice::from_ref(&start));
        grammar.addRules(
            &start,
            &[
                zero.clone(),
                x.clone(),
                nm.mkNode(Kind::ADD, (&start, &start)),
                nm.mkNode(Kind::ADD, (&start, &x)),
            ],
        );
        grammar.addAnyConstant(&start, &int);
        let ty = grammar.resolve(None);
        let def = ty.getDType();
        let formal = nm.mkNode(Kind::APPLY_CONSTRUCTOR, def.index(1).getConstructor());
        let sum = nm.mkNode(
            Kind::APPLY_CONSTRUCTOR,
            (&def.index(2).getConstructor(), &formal, &formal),
        );
        let eval = nm.mkNode(Kind::DT_SYGUS_EVAL, (&sum, &three));
        assert_eq!(rr.rewrite(&eval), nm.mkConstInt(&Rational::from(6)));
        let unknown = NodeManager::mkBoundVar("s", &ty);
        let partial = nm.mkNode(
            Kind::APPLY_CONSTRUCTOR,
            (&def.index(3).getConstructor(), &unknown),
        );
        let term = nm.mkNode(Kind::DT_SYGUS_EVAL, (&partial, &three));
        let inner = nm.mkNode(Kind::DT_SYGUS_EVAL, (&unknown, &three));
        let expected = nm.mkNode(Kind::ADD, (&inner, &three));
        assert_eq!(rr.rewrite(&term), rr.rewrite(&expected));
        let arbitrary = nm.mkNode(
            Kind::APPLY_CONSTRUCTOR,
            (&def.index(4).getConstructor(), &three),
        );
        assert_eq!(
            rr.rewrite(&nm.mkNode(Kind::DT_SYGUS_EVAL, (&arbitrary, &zero))),
            three
        );
        assert_eq!(
            rr.rewrite(&nm.mkNode(Kind::DT_SYGUS_EVAL, (&formal, &x))),
            x
        );
    });
}

#[test]
fn sygus_testers_remain_on_symbolic_values_even_with_one_constructor() {
    with_rewriter(|nm, dt, rr, _| {
        let start = NodeManager::mkBoundVar("Only", &nm.integerType());
        let zero = nm.mkConstInt(&Rational::from(0));
        let mut grammar = SygusGrammar::new(&[], std::slice::from_ref(&start));
        grammar.addRule(&start, &zero);
        let ty = grammar.resolve(None);
        let def = ty.getDType();
        assert_eq!(def.getNumConstructors(), 1);
        let value = NodeManager::mkBoundVar("value", &ty);
        let tester = nm.mkNode(Kind::APPLY_TESTER, (&def.index(0).getTester(), &value));
        assert_eq!(rr.rewrite(&tester), tester);
        assert_eq!(
            dt.rewriteViaRule(ProofRewriteRule::DT_COLLAPSE_TESTER_SINGLETON, &tester),
            nm.mkConst(&true)
        );
    });
}
