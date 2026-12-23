//! Port of src/theory/quantifiers/quantifiers_attributes.{h,cpp}.
//!
//! Attributes for the theory of quantifiers.
//!
//! Safe mode excludes recursive function definitions and oracles, including
//! their attributes, queries, and the context-dependent function-definition
//! set. With no context-dependent state, the constructor needs no context.
//! `AbsTypeFunDefAttribute` belongs to expert finite-model finding for recursive
//! definitions and is excluded too. `PoolAttribute` is left out: only
//! `TermPools::registerPool` sets it, for `declare-pool`, which safe mode
//! refuses (`SolverEngine::declarePool`), and only the sets solver reads it
//! (src/theory/sets/theory_sets_private.rs).

use std::collections::BTreeMap;

use crate::expr::internal_skolem_id::{InternalSkolemId, SkolemFlags};
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::smt::print_benchmark::PrintBenchmark;
use crate::theory::quantifiers::fmf::bounded_integers::BoundedIntegers;
use crate::theory::quantifiers::term_util::{QuantIdNumAttribute, QuantInstLevelAttribute};
use crate::util::rational::Rational;
use crate::util::string::String;
use crate::{Assert, Kind, Warning, attribute};

pub struct QuantElimPartialAttributeId;
attribute!(
    /// Attribute true for quantifiers on which we do partial elimination.
    pub QuantElimPartialAttribute = Attribute<QuantElimPartialAttributeId, bool>
);

pub struct SygusAttributeId;
attribute!(
    /// Attribute true for quantifiers that are SyGuS conjectures.
    pub SygusAttribute = Attribute<SygusAttributeId, bool>
);

pub struct QuantNameAttributeId;
attribute!(pub QuantNameAttribute = Attribute<QuantNameAttributeId, bool>);

pub struct SygusPrintProxyAttributeId;
attribute!(
    /// Printing a SyGuS variable with this attribute prints its value instead.
    pub SygusPrintProxyAttribute = Attribute<SygusPrintProxyAttributeId, Node>
);

pub struct SygusSideConditionAttributeId;
attribute!(
    /// Side condition C[f] of a conjecture exists f. C[f] and forall x. P[f,x].
    pub SygusSideConditionAttribute = Attribute<SygusSideConditionAttributeId, Node>
);

pub struct SygusVarToTermAttributeId;
attribute!(
    /// Indicates that a SyGuS variable encodes a term, e.g. during abduction.
    pub SygusVarToTermAttribute = Attribute<SygusVarToTermAttributeId, Node>
);

/// Attributes for a single quantified formula.
#[derive(Clone)]
pub struct QAttributes {
    pub d_hasPattern: bool,
    pub d_hasPool: bool,
    pub d_sygus: bool,
    pub d_sygusSideCondition: Node,
    pub d_qinstLevel: i64,
    pub d_preserveStructure: bool,
    pub d_quant_elim: bool,
    pub d_quant_elim_partial: bool,
    pub d_isQuantBounded: bool,
    pub d_ipl: Node,
    pub d_name: Node,
    pub d_qid_num: Node,
}

impl Default for QAttributes {
    fn default() -> Self {
        Self::new()
    }
}

impl QAttributes {
    pub fn new() -> Self {
        Self {
            d_hasPattern: false,
            d_hasPool: false,
            d_sygus: false,
            d_sygusSideCondition: Node::null(),
            d_qinstLevel: -1,
            d_preserveStructure: false,
            d_quant_elim: false,
            d_quant_elim_partial: false,
            d_isQuantBounded: false,
            d_ipl: Node::null(),
            d_name: Node::null(),
            d_qid_num: Node::null(),
        }
    }

    /// Can destructive updates such as variable elimination and miniscoping
    /// be applied to this quantified formula?
    pub fn isStandard(&self) -> bool {
        !self.d_sygus && !self.d_preserveStructure && !self.d_isQuantBounded && !self.d_hasPool
    }
}

#[derive(Default)]
pub struct QuantAttributes {
    d_qattr: BTreeMap<Node, QAttributes>,
}

enum AttrType {
    ATTR_PRESERVE_STRUCTURE,
    ATTR_QUANT_ELIM,
}

struct InstLevelAttributeId;
attribute!(InstLevelAttribute = Attribute<InstLevelAttributeId, u64>);

struct QuantElimAttributeId;
attribute!(QuantElimAttribute = Attribute<QuantElimAttributeId, bool>);

struct PreserveStructureAttributeId;
attribute!(PreserveStructureAttribute = Attribute<PreserveStructureAttributeId, bool>);

impl QuantAttributes {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn setUserAttribute(attr: &str, n: &TNode, nodeValues: &[Node]) {
        match attr {
            "qid" => n.setAttribute(QuantNameAttribute, true),
            "quant-inst-max-level" => {
                Assert!(nodeValues.len() == 1);
                let lvl = nodeValues[0]
                    .getConst::<Rational>()
                    .getNumerator()
                    .getLong() as u64;
                n.setAttribute(QuantInstLevelAttribute, lvl);
            }
            "quant-elim" => n.setAttribute(QuantElimAttribute, true),
            "quant-elim-partial" => n.setAttribute(QuantElimPartialAttribute, true),
            _ => {}
        }
    }

    pub fn checkSygusConjecture(q: &Node) -> bool {
        q.getKind() == Kind::FORALL
            && q.getNumChildren() == 3
            && Self::checkSygusConjectureAnnotation(&Node::from(&q[2]))
    }

    pub fn checkSygusConjectureAnnotation(ipl: &Node) -> bool {
        if !ipl.isNull() {
            for ip in ipl {
                if ip.getKind() == Kind::INST_ATTRIBUTE && ip[0].getAttribute(SygusAttribute) {
                    return true;
                }
            }
        }
        false
    }

    pub fn hasPattern(q: &Node) -> bool {
        Assert!(q.getKind() == Kind::FORALL);
        q.getNumChildren() == 3
            && q[2]
                .begin()
                .any(|qc| matches!(qc.getKind(), Kind::INST_PATTERN | Kind::INST_NO_PATTERN))
    }

    pub fn computeAttributes(&mut self, q: &Node) {
        Self::computeQuantAttributes(q, self.d_qattr.entry(q.clone()).or_default());
    }

    /// Accumulate attributes into qa, as cvc5 does; this does not clear prior
    /// values when reusing an existing QAttributes.
    pub fn computeQuantAttributes(q: &Node, qa: &mut QAttributes) {
        if q.getNumChildren() == 3 {
            let nm = q.getNodeManager();
            qa.d_ipl = Node::from(&q[2]);
            for ip in &q[2] {
                match ip.getKind() {
                    Kind::INST_PATTERN | Kind::INST_NO_PATTERN => qa.d_hasPattern = true,
                    Kind::INST_POOL | Kind::INST_ADD_TO_POOL | Kind::SKOLEM_ADD_TO_POOL => {
                        qa.d_hasPool = true;
                    }
                    Kind::INST_ATTRIBUTE => {
                        let avar = if ip[0].getKind() == Kind::CONST_STRING {
                            let avar = NodeManager::mkBoundVar_type(&nm.booleanType());
                            let nodeValues: Vec<Node> =
                                ip.begin().skip(1).map(Node::from).collect();
                            Self::setUserAttribute(
                                &ip[0].getConst::<String>().toString(None),
                                &avar,
                                &nodeValues,
                            );
                            avar
                        } else {
                            Node::from(&ip[0])
                        };
                        if avar.getAttribute(SygusAttribute) {
                            qa.d_sygus = true;
                        }
                        if avar.hasAttribute(SygusSideConditionAttribute) {
                            qa.d_sygusSideCondition =
                                avar.getAttribute(SygusSideConditionAttribute);
                        }
                        if avar.getAttribute(QuantNameAttribute) {
                            if ip.getNumChildren() > 1 {
                                let name = ip[1].getName();
                                let sym = Node::from(&ip[1]);
                                PrintBenchmark::markNoPrint(&sym);
                                qa.d_name = NodeManager::mkBoundVar(&name, &nm.booleanType());
                            } else {
                                Warning!("Missing name for qid attribute");
                            }
                        }
                        if avar.hasAttribute(QuantInstLevelAttribute) {
                            qa.d_qinstLevel = avar.getAttribute(QuantInstLevelAttribute) as i64;
                        }
                        if avar.getAttribute(PreserveStructureAttribute) {
                            qa.d_preserveStructure = true;
                        }
                        if avar.getAttribute(QuantElimAttribute) {
                            qa.d_preserveStructure = true;
                            qa.d_quant_elim = true;
                        }
                        if avar.getAttribute(QuantElimPartialAttribute) {
                            qa.d_preserveStructure = true;
                            qa.d_quant_elim = true;
                            qa.d_quant_elim_partial = true;
                        }
                        if BoundedIntegers::isBoundedForallAttribute(&avar) {
                            qa.d_isQuantBounded = true;
                        }
                        if avar.hasAttribute(QuantIdNumAttribute) {
                            qa.d_qid_num = avar;
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    pub fn isSygus(&self, q: &Node) -> bool {
        self.d_qattr.get(q).is_some_and(|qa| qa.d_sygus)
    }

    pub fn getQuantInstLevel(&self, q: &Node) -> i64 {
        self.d_qattr.get(q).map_or(-1, |qa| qa.d_qinstLevel)
    }

    pub fn isQuantElim(&self, q: &Node) -> bool {
        self.d_qattr.get(q).is_some_and(|qa| qa.d_quant_elim)
    }

    pub fn isQuantElimPartial(&self, q: &Node) -> bool {
        self.d_qattr
            .get(q)
            .is_some_and(|qa| qa.d_quant_elim_partial)
    }

    pub fn isQuantBounded(&self, q: &Node) -> bool {
        self.d_qattr.get(q).is_some_and(|qa| qa.d_isQuantBounded)
    }

    pub fn getQuantName(&self, q: &Node) -> Node {
        self.d_qattr
            .get(q)
            .map_or_else(Node::null, |qa| qa.d_name.clone())
    }

    pub fn quantToString(&self, q: &Node) -> std::string::String {
        let name = self.getQuantName(q);
        if name.isNull() {
            q.toString()
        } else {
            name.toString()
        }
    }

    pub fn getQuantIdNum(&self, q: &Node) -> i32 {
        if let Some(qa) = self.d_qattr.get(q)
            && !qa.d_qid_num.isNull()
        {
            return qa.d_qid_num.getAttribute(QuantIdNumAttribute) as i32;
        }
        -1
    }

    pub fn getQuantIdNumNode(&self, q: &Node) -> Node {
        self.d_qattr
            .get(q)
            .map_or_else(Node::null, |qa| qa.d_qid_num.clone())
    }

    pub fn mkAttrPreserveStructure(nm: &NodeManager) -> Node {
        let nattr = Self::mkAttrInternal(nm, AttrType::ATTR_PRESERVE_STRUCTURE);
        nattr[0].setAttribute(PreserveStructureAttribute, true);
        nattr
    }

    pub fn mkAttrQuantifierElimination(nm: &NodeManager) -> Node {
        let nattr = Self::mkAttrInternal(nm, AttrType::ATTR_QUANT_ELIM);
        nattr[0].setAttribute(QuantElimAttribute, true);
        nattr
    }

    fn mkAttrInternal(nm: &NodeManager, at: AttrType) -> Node {
        let id = nm.mkConstInt(&Rational::from(at as u32));
        let nattr = nm.getSkolemManager().mkInternalSkolemFunction(
            InternalSkolemId::QUANTIFIERS_ATTRIBUTE_INTERNAL,
            &nm.booleanType(),
            Some(&[id]),
        );
        nm.mkNode(Kind::INST_ATTRIBUTE, &nattr)
    }

    pub fn setInstantiationLevelAttr(n: &Node, level: u64) {
        if !n.hasAttribute(InstLevelAttribute) {
            n.setAttribute(InstLevelAttribute, level);
            for nc in n {
                Self::setInstantiationLevelAttr(&Node::from(nc), level);
            }
        }
    }

    pub fn getInstantiationLevel(n: &Node, level: &mut u64) -> bool {
        if n.hasAttribute(InstLevelAttribute) {
            *level = n.getAttribute(InstLevelAttribute);
            return true;
        }
        false
    }
}

pub fn mkNamedQuant(k: Kind, bvl: &Node, body: &Node, name: &str) -> Node {
    let nm = bvl.getNodeManager();
    let v = NodeManager::mkDummySkolem(
        name,
        &nm.booleanType(),
        Some(SkolemFlags::SKOLEM_EXACT_NAME),
    );
    let attr = nm.mkConst(&String::new_str("qid", None));
    let ip = nm.mkNode(Kind::INST_ATTRIBUTE, (&attr, &v));
    let ipl = nm.mkNode(Kind::INST_PATTERN_LIST, &ip);
    nm.mkNode(k, (bvl, body, &ipl))
}
