//! Quantifier-attribute regressions; no upstream test-file counterpart.

use eikon::expr::internal_skolem_id::SkolemFlags;
use eikon::theory::quantifiers::fmf::bounded_integers::BoundedIntegers;
use eikon::theory::quantifiers::quantifiers_attributes::{
    QAttributes, QuantAttributes, mkNamedQuant,
};
use eikon::theory::quantifiers::term_util::{QuantIdNumAttribute, QuantInstLevelAttribute};
use eikon::theory::{SygusAttribute, SygusSideConditionAttribute};
use eikon::util::string::String as CvcString;
use eikon::{Kind, Node, NodeManager, Rational};

fn attribute(nm: &NodeManager, name: &str, values: &[Node]) -> Node {
    let mut children = vec![nm.mkConst(&CvcString::new_str(name, None))];
    children.extend_from_slice(values);
    nm.mkNode(Kind::INST_ATTRIBUTE, children)
}

fn quant(nm: &NodeManager, annotations: &[Node]) -> Node {
    let x = NodeManager::mkBoundVar("x", &nm.integerType());
    let bvl = nm.mkNode(Kind::BOUND_VAR_LIST, &x);
    let body = nm.mkNode(Kind::GEQ, (&x, &nm.mkConstInt(&Rational::from(0))));
    if annotations.is_empty() {
        nm.mkNode(Kind::FORALL, (&bvl, &body))
    } else {
        let ipl = nm.mkNode(Kind::INST_PATTERN_LIST, annotations);
        nm.mkNode(Kind::FORALL, (&bvl, &body, &ipl))
    }
}

#[test]
fn defaults_and_internal_elimination_markers() {
    let nm = NodeManager::new();
    let plain = quant(&nm, &[]);
    let mut qa = QAttributes::new();
    QuantAttributes::computeQuantAttributes(&plain, &mut qa);
    assert!(qa.isStandard());
    assert_eq!(qa.d_qinstLevel, -1);
    assert!(qa.d_ipl.isNull());
    let preserve = QuantAttributes::mkAttrPreserveStructure(&nm);
    let elim = QuantAttributes::mkAttrQuantifierElimination(&nm);
    assert_eq!(preserve, QuantAttributes::mkAttrPreserveStructure(&nm));
    assert_eq!(elim, QuantAttributes::mkAttrQuantifierElimination(&nm));
    assert_ne!(preserve, elim);
    for (attr, is_elim) in [(preserve, false), (elim, true)] {
        let q = quant(&nm, &[attr]);
        let mut qa = QAttributes::new();
        QuantAttributes::computeQuantAttributes(&q, &mut qa);
        assert!(qa.d_preserveStructure);
        assert_eq!(qa.d_quant_elim, is_elim);
        assert!(!qa.d_quant_elim_partial);
        assert!(!qa.isStandard());
    }
}

#[test]
fn user_annotations_accumulate_and_last_values_win() {
    let nm = NodeManager::new();
    let level = |i| nm.mkConstInt(&Rational::from(i));
    let q = quant(
        &nm,
        &[
            attribute(&nm, "quant-inst-max-level", &[level(3)]),
            attribute(&nm, "quant-elim-partial", &[]),
            attribute(&nm, "quant-inst-max-level", &[level(0)]),
            attribute(&nm, "ignored", &[]),
        ],
    );
    let mut qa = QAttributes::new();
    QuantAttributes::computeQuantAttributes(&q, &mut qa);
    assert_eq!(qa.d_qinstLevel, 0);
    assert!(qa.d_quant_elim && qa.d_quant_elim_partial && qa.d_preserveStructure);
    let ipl = qa.d_ipl.clone();
    QuantAttributes::computeQuantAttributes(&quant(&nm, &[]), &mut qa);
    assert_eq!(qa.d_ipl, ipl);
    assert_eq!(qa.d_qinstLevel, 0);
    assert!(qa.d_quant_elim_partial);
}

#[test]
fn sygus_side_conditions_and_direct_detection() {
    let nm = NodeManager::new();
    let marker = NodeManager::mkBoundVar("sygus", &nm.booleanType());
    marker.setAttribute(SygusAttribute, true);
    let side = nm.mkConst(&false);
    marker.setAttribute(SygusSideConditionAttribute, side.clone());
    marker.setAttribute(QuantIdNumAttribute, 0);
    marker.setAttribute(QuantInstLevelAttribute, u64::MAX);
    let attr = nm.mkNode(Kind::INST_ATTRIBUTE, &marker);
    let q = quant(&nm, &[attr]);
    let mut qa = QAttributes::new();
    QuantAttributes::computeQuantAttributes(&q, &mut qa);
    assert!(qa.d_sygus && !qa.isStandard());
    assert_eq!(qa.d_sygusSideCondition, side);
    assert_eq!(qa.d_qid_num, marker);
    assert_eq!(qa.d_qinstLevel, -1);
    assert!(QuantAttributes::checkSygusConjecture(&q));
    assert!(!QuantAttributes::checkSygusConjectureAnnotation(
        &Node::null()
    ));
    let exists = nm.mkNode(Kind::EXISTS, (&q[0], &q[1], &q[2]));
    assert!(!QuantAttributes::checkSygusConjecture(&exists));
    marker.setAttribute(SygusAttribute, false);
    assert!(!QuantAttributes::checkSygusConjecture(&q));
}

#[test]
fn patterns_preserve_standardness_and_pools_disable_it() {
    let nm = NodeManager::new();
    let x = NodeManager::mkBoundVar("x", &nm.integerType());
    for k in [Kind::INST_PATTERN, Kind::INST_NO_PATTERN] {
        let q = quant(&nm, &[nm.mkNode(k, &x)]);
        let mut qa = QAttributes::new();
        QuantAttributes::computeQuantAttributes(&q, &mut qa);
        assert!(qa.d_hasPattern && qa.isStandard());
        assert!(QuantAttributes::hasPattern(&q));
    }
    let pool = NodeManager::mkBoundVar("pool", &nm.mkSetType(&nm.integerType()));
    for k in [
        Kind::INST_POOL,
        Kind::INST_ADD_TO_POOL,
        Kind::SKOLEM_ADD_TO_POOL,
    ] {
        let ann = if k == Kind::INST_POOL {
            nm.mkNode(k, &pool)
        } else {
            nm.mkNode(k, (&x, &pool))
        };
        let q = quant(&nm, &[ann]);
        let mut qa = QAttributes::new();
        QuantAttributes::computeQuantAttributes(&q, &mut qa);
        assert!(qa.d_hasPool && !qa.isStandard());
        assert!(!QuantAttributes::hasPattern(&q));
    }
}

#[test]
fn names_and_cache_values_are_explicitly_computed() {
    let nm = NodeManager::new();
    let q = quant(&nm, &[]);
    let named = mkNamedQuant(
        Kind::FORALL,
        &Node::from(&q[0]),
        &Node::from(&q[1]),
        "a name",
    );
    let mut cache = QuantAttributes::new();
    assert_eq!(cache.quantToString(&named), named.toString());
    assert_eq!(cache.getQuantInstLevel(&named), -1);
    assert_eq!(cache.getQuantIdNum(&named), -1);
    assert!(cache.getQuantName(&named).isNull());
    assert!(cache.getQuantIdNumNode(&named).isNull());
    assert!(!cache.isSygus(&named) && !cache.isQuantElim(&named));
    assert!(!cache.isQuantElimPartial(&named) && !cache.isQuantBounded(&named));
    cache.computeAttributes(&named);
    let name = cache.getQuantName(&named);
    assert_eq!(name.getKind(), Kind::BOUND_VARIABLE);
    assert_eq!(name.getName(), "a name");
    assert_eq!(cache.quantToString(&named), "|a name|");
    cache.computeAttributes(&named);
    assert_ne!(cache.getQuantName(&named), name);
    assert_eq!(cache.quantToString(&named), "|a name|");

    let marker = NodeManager::mkDummySkolem(
        "id",
        &nm.booleanType(),
        Some(SkolemFlags::SKOLEM_EXACT_NAME),
    );
    marker.setAttribute(QuantIdNumAttribute, u64::from(u32::MAX));
    let identified = quant(&nm, &[nm.mkNode(Kind::INST_ATTRIBUTE, &marker)]);
    cache.computeAttributes(&identified);
    assert_eq!(cache.getQuantIdNum(&identified), -1);
    assert_eq!(cache.getQuantIdNumNode(&identified), marker);
}

#[test]
fn bounded_formulas_and_instantiation_levels() {
    let nm = NodeManager::new();
    let plain = quant(&nm, &[]);
    let bounded =
        BoundedIntegers::mkBoundedForall(&nm, &Node::from(&plain[0]), &Node::from(&plain[1]));
    let mut cache = QuantAttributes::new();
    cache.computeAttributes(&bounded);
    assert!(cache.isQuantBounded(&bounded));
    let mut qa = QAttributes::new();
    QuantAttributes::computeQuantAttributes(&bounded, &mut qa);
    assert!(!qa.isStandard());
    let mut level = 91;
    assert!(!QuantAttributes::getInstantiationLevel(&plain, &mut level));
    assert_eq!(level, 91);
    let body = Node::from(&plain[1]);
    QuantAttributes::setInstantiationLevelAttr(&body, 7);
    QuantAttributes::setInstantiationLevelAttr(&plain, 3);
    assert!(QuantAttributes::getInstantiationLevel(&plain, &mut level));
    assert_eq!(level, 3);
    assert!(QuantAttributes::getInstantiationLevel(&body, &mut level));
    assert_eq!(level, 7);
    QuantAttributes::setInstantiationLevelAttr(&plain, 11);
    assert!(QuantAttributes::getInstantiationLevel(&plain, &mut level));
    assert_eq!(level, 3);
    let f = NodeManager::mkBoundVar(
        "f",
        &nm.mkFunctionType(&nm.integerType(), &nm.integerType()),
    );
    let app = nm.mkNode(Kind::APPLY_UF, (&f, &plain[0][0]));
    QuantAttributes::setInstantiationLevelAttr(&app, u64::MAX);
    assert!(!QuantAttributes::getInstantiationLevel(&f, &mut level));
    assert_eq!(level, 3);
}
