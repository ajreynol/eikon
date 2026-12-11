//! Quantifier-utility regressions; no upstream test-file counterpart.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

use eikon::expr::dtype::DType;
use eikon::expr::dtype_cons::DTypeConstructor;
use eikon::expr::node_algorithm::hasSubterm;
use eikon::options::options::Options;
use eikon::theory::QuantPhaseReq;
use eikon::theory::booleans::theory_bool_rewriter::TheoryBoolRewriter;
use eikon::theory::builtin::theory_builtin_rewriter::TheoryBuiltinRewriter;
use eikon::theory::datatypes::datatypes_rewriter::DatatypesRewriter;
use eikon::theory::datatypes::utils;
use eikon::theory::quantifiers::quant_split::QuantDSplit;
use eikon::theory::quantifiers::term_util::InstConstantAttribute;
use eikon::theory::rewriter::Rewriter;
use eikon::theory::theory_id::*;
use eikon::{Kind, Node, NodeManager, Rational, TypeNode};

#[test]
fn phases_require_each_literal_of_a_falsified_disjunction() {
    let nm = NodeManager::new();
    let p = NodeManager::mkBoundVar("p", &nm.booleanType());
    let q = NodeManager::mkBoundVar("q", &nm.booleanType());
    let body = nm.mkNode(Kind::OR, (&p.notNode(), &q));
    let req = QuantPhaseReq::new_node(&body, None);
    assert!(req.isPhaseReq(&p) && req.getPhaseReq(&p));
    assert!(req.isPhaseReq(&q) && !req.getPhaseReq(&q));
    assert!(!req.isPhaseReq(&body) && !req.getPhaseReq(&body));
    let conflict = nm.mkNode(Kind::OR, (&p, &p.notNode(), &q));
    let req = QuantPhaseReq::new_node(&conflict, None);
    assert!(!req.isPhaseReq(&p));
    assert!(req.isPhaseReq(&q));
    let opaque = nm.mkNode(Kind::AND, (&p, &q));
    assert!(
        QuantPhaseReq::new_node(&opaque, None)
            .d_phase_reqs
            .is_empty()
    );
    let req = QuantPhaseReq::new_node(&opaque.notNode(), None);
    assert!(req.getPhaseReq(&p) && req.getPhaseReq(&q));
    let implication = nm.mkNode(Kind::IMPLIES, (&p, &q));
    let req = QuantPhaseReq::new_node(&implication, None);
    assert!(req.getPhaseReq(&p) && req.isPhaseReq(&q) && !req.getPhaseReq(&q));
}

#[test]
fn equality_requirements_follow_instantiation_constants_and_purification() {
    let nm = NodeManager::new();
    let x = NodeManager::mkBoundVar("x", &nm.integerType());
    let q = nm.mkNode(
        Kind::FORALL,
        (&nm.mkNode(Kind::BOUND_VAR_LIST, &x), &nm.mkConst(&true)),
    );
    let a = NodeManager::mkInstConstant(&nm.integerType());
    let b = NodeManager::mkInstConstant(&nm.integerType());
    a.setAttribute(InstConstantAttribute, q.clone());
    b.setAttribute(InstConstantAttribute, q);
    let one = nm.mkConstInt(&Rational::from(1));
    let sum = nm.mkNode(Kind::ADD, (&a, &one));
    let purified = eikon::SkolemManager::mkPurifySkolem(&sum);
    let eq1 = a.eqNode(&one);
    let eq2 = one.eqNode(&purified);
    let both = a.eqNode(&b);
    let body = nm.mkNode(Kind::OR, (&eq1.notNode(), &eq2, &both));
    let req = QuantPhaseReq::new_node(&body, Some(true));
    assert_eq!(req.d_phase_reqs_equality_term.get(&a), Some(&one));
    assert_eq!(req.d_phase_reqs_equality.get(&a), Some(&true));
    assert_eq!(req.d_phase_reqs_equality_term.get(&purified), Some(&one));
    assert_eq!(req.d_phase_reqs_equality.get(&purified), Some(&false));
    assert!(!req.d_phase_reqs_equality.contains_key(&b));
    let req = QuantPhaseReq::new_node(&body, Some(false));
    assert!(req.d_phase_reqs_equality_term.is_empty());
}

#[test]
fn ordinary_and_entailed_polarity_have_different_contracts() {
    let nm = NodeManager::new();
    let p = NodeManager::mkBoundVar("p", &nm.booleanType());
    let q = NodeManager::mkBoundVar("q", &nm.booleanType());
    let or = nm.mkNode(Kind::OR, (&p, &q));
    let ite = nm.mkNode(Kind::ITE, (&p, &q, &p));
    let forall = nm.mkNode(Kind::FORALL, (&nm.mkNode(Kind::BOUND_VAR_LIST, &p), &q));
    let mut has = false;
    let mut pol = false;
    QuantPhaseReq::getPolarity(&or, 0, true, true, &mut has, &mut pol);
    assert!(has && pol);
    QuantPhaseReq::getEntailPolarity(&or, 0, true, true, &mut has, &mut pol);
    assert!(!has && pol);
    QuantPhaseReq::getEntailPolarity(&or, 0, true, false, &mut has, &mut pol);
    assert!(has && !pol);
    QuantPhaseReq::getPolarity(&ite, 0, true, true, &mut has, &mut pol);
    assert!(!has && pol);
    QuantPhaseReq::getPolarity(&ite, 1, true, false, &mut has, &mut pol);
    assert!(has && !pol);
    QuantPhaseReq::getPolarity(&forall, 0, true, true, &mut has, &mut pol);
    assert!(!has && pol);
    QuantPhaseReq::getPolarity(&forall, 1, true, true, &mut has, &mut pol);
    assert!(has && pol);
    QuantPhaseReq::getEntailPolarity(&forall, 1, true, true, &mut has, &mut pol);
    assert!(!has && !pol);
    QuantPhaseReq::getPolarity(&or, 0, false, true, &mut has, &mut pol);
    assert!(!has && pol);
}

fn finite_type(nm: &NodeManager) -> TypeNode {
    let dt = DType::new("Choice");
    dt.addConstructor(Rc::new(DTypeConstructor::new("none", None)));
    let one = Rc::new(DTypeConstructor::new("one", None));
    one.addArg("value", &nm.booleanType());
    dt.addConstructor(one);
    let pair = Rc::new(DTypeConstructor::new("pair", None));
    pair.addArg("first", &nm.booleanType());
    pair.addArg("second", &nm.booleanType());
    dt.addConstructor(pair);
    nm.mkDatatypeType(&dt)
}

#[test]
fn splitting_substitutes_annotations_and_caches_distinct_constructor_fields() {
    let nm = NodeManager::new();
    let tn = finite_type(&nm);
    let x = NodeManager::mkBoundVar("x", &tn);
    let b = NodeManager::mkBoundVar("b", &nm.booleanType());
    let bvl = nm.mkNode(Kind::BOUND_VAR_LIST, (&b, &x));
    let body = nm.mkNode(Kind::OR, (&x.eqNode(&x), &b));
    let pattern = nm.mkNode(Kind::INST_PATTERN, &x);
    let ipl = nm.mkNode(Kind::INST_PATTERN_LIST, &pattern);
    let q = nm.mkNode(Kind::FORALL, (&bvl, &body, &ipl));
    let result = QuantDSplit::split(&nm, &q, 1);
    assert_eq!(result, QuantDSplit::split(&nm, &q, 1));
    assert_eq!(result.getKind(), Kind::AND);
    assert_eq!(result.getNumChildren(), 3);
    let mut fields = Vec::new();
    for (i, branch) in result.begin().enumerate() {
        assert_eq!(branch.getKind(), Kind::FORALL);
        assert_eq!(branch[0][0], *b);
        assert_eq!(branch[0].getNumChildren(), i + 1);
        assert!(!hasSubterm(branch, &x, None));
        let constructor = &branch[2][0][0];
        assert_eq!(constructor.getKind(), Kind::APPLY_CONSTRUCTOR);
        assert_eq!(
            constructor.getOperator(),
            tn.getDType().index(i).getConstructor()
        );
        for v in branch[0].begin().skip(1) {
            assert!(!fields.contains(&Node::from(v)));
            fields.push(Node::from(v));
        }
    }
    assert_eq!(fields.len(), 3);
    assert!(result.getType(Some(true)).isBoolean());
    let different_annotations = nm.mkNode(Kind::FORALL, (&bvl, &body));
    let reused = QuantDSplit::split(&nm, &different_annotations, 1);
    for i in 0..3 {
        assert_eq!(reused[i][0], result[i][0]);
    }
}

#[test]
fn parametric_splitting_ascribes_nullary_and_recursive_constructors() {
    let nm = NodeManager::new();
    let t = nm.mkSort_name("T", None);
    let dt = DType::new_params("List", std::slice::from_ref(&t));
    dt.addConstructor(Rc::new(DTypeConstructor::new("nil", None)));
    let cons = Rc::new(DTypeConstructor::new("cons", None));
    cons.addArg("head", &t);
    cons.addArgSelf("tail");
    dt.addConstructor(cons);
    let generic = nm.mkDatatypeType(&dt);
    let ty = generic.instantiate(&[nm.integerType()]);
    let x = NodeManager::mkBoundVar("x", &ty);
    let q = nm.mkNode(
        Kind::FORALL,
        (&nm.mkNode(Kind::BOUND_VAR_LIST, &x), &x.eqNode(&x)),
    );
    let split = QuantDSplit::split(&nm, &q, 0);
    assert_eq!(split[0].getKind(), Kind::EQUAL);
    let nil = &split[0][0];
    assert_eq!(nil.getOperator().getKind(), Kind::APPLY_TYPE_ASCRIPTION);
    assert_eq!(nil.getType(None), ty);
    assert_eq!(split[1][0][0].getType(None), nm.integerType());
    assert_eq!(split[1][0][1].getType(None), ty);
    assert_eq!(
        split[1][1][0].getOperator().getKind(),
        Kind::APPLY_TYPE_ASCRIPTION
    );
    assert!(split.getType(Some(true)).isBoolean());
}

fn finite_eval(n: &Node, domains: &BTreeMap<TypeNode, Vec<Node>>, rr: &Rewriter) -> bool {
    fn forall(
        body: &Node,
        bvs: &[Node],
        domains: &BTreeMap<TypeNode, Vec<Node>>,
        rr: &Rewriter,
    ) -> bool {
        if bvs.is_empty() {
            return finite_eval(body, domains, rr);
        }
        domains[&bvs[0].getType(None)]
            .iter()
            .all(|v| forall(&body.substitute(&bvs[0], v, None), &bvs[1..], domains, rr))
    }
    match n.getKind() {
        Kind::FORALL => forall(
            &Node::from(&n[1]),
            &n[0].begin().map(Node::from).collect::<Vec<_>>(),
            domains,
            rr,
        ),
        Kind::AND => n.begin().all(|c| finite_eval(&Node::from(c), domains, rr)),
        Kind::OR => n.begin().any(|c| finite_eval(&Node::from(c), domains, rr)),
        Kind::NOT => !finite_eval(&Node::from(&n[0]), domains, rr),
        _ => *rr.rewrite(n).getConst::<bool>(),
    }
}

#[test]
fn splitting_preserves_truth_over_every_value_of_a_finite_datatype() {
    let nm = NodeManager::new();
    let rr = Rewriter::new(&nm);
    let builtin = Rc::new(TheoryBuiltinRewriter::new(&nm));
    for i in 0..THEORY_LAST.0 {
        rr.registerTheoryRewriter(TheoryId(i), Some(builtin.clone()));
    }
    rr.registerTheoryRewriter(THEORY_BOOL, Some(Rc::new(TheoryBoolRewriter::new(&nm))));
    rr.registerTheoryRewriter(
        THEORY_DATATYPES,
        Some(Rc::new(DatatypesRewriter::new(
            &nm,
            None,
            &Rc::new(RefCell::new(Options::default())),
        ))),
    );
    let ty = finite_type(&nm);
    let bools = vec![nm.mkConst(&false), nm.mkConst(&true)];
    let mut values = vec![utils::mkApplyCons(&ty, &ty.getDType(), 0, &[])];
    for a in &bools {
        values.push(utils::mkApplyCons(
            &ty,
            &ty.getDType(),
            1,
            std::slice::from_ref(a),
        ));
        for b in &bools {
            values.push(utils::mkApplyCons(
                &ty,
                &ty.getDType(),
                2,
                &[a.clone(), b.clone()],
            ));
        }
    }
    let domains = BTreeMap::from([(ty.clone(), values), (nm.booleanType(), bools)]);
    let x = NodeManager::mkBoundVar("x", &ty);
    let b = NodeManager::mkBoundVar("b", &nm.booleanType());
    let tests: Vec<Node> = (0..3)
        .map(|i| {
            nm.mkNode(
                Kind::APPLY_TESTER,
                (&ty.getDType().index(i).getTester(), &x),
            )
        })
        .collect();
    let mut bodies = tests.clone();
    bodies.push(nm.mkNode(Kind::OR, &tests));
    bodies.push(nm.mkNode(Kind::OR, (&tests[0], &b)));
    bodies.push(x.eqNode(&x));
    for body in bodies {
        for extra in [false, true] {
            let vars = if extra {
                vec![b.clone(), x.clone()]
            } else {
                vec![x.clone()]
            };
            let body = if extra {
                body.clone()
            } else {
                body.substitute(&b, &nm.mkConst(&false), None)
            };
            let q = nm.mkNode(
                Kind::FORALL,
                (&nm.mkNode(Kind::BOUND_VAR_LIST, &vars), &body),
            );
            let split = QuantDSplit::split(&nm, &q, usize::from(extra));
            assert_eq!(
                finite_eval(&q, &domains, &rr),
                finite_eval(&split, &domains, &rr)
            );
        }
    }
}
