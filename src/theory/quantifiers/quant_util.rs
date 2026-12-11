//! Port of src/theory/quantifiers/quant_util.{h,cpp}.
//!
//! Quantifier utilities. `QuantPhaseReq` is ported; the `QuantifiersUtil`
//! interface waits for `EnvObj` and the solver's effort/incompleteness types.
//! Separation logic's `SEP_STAR` is excluded by safe mode.

use std::collections::BTreeMap;

use crate::Kind;
use crate::expr::node::Node;
use crate::theory::quantifiers::term_util::TermUtil;

#[derive(Default)]
pub struct QuantPhaseReq {
    /// Required phases of literals when the input formula is false.
    pub d_phase_reqs: BTreeMap<Node, bool>,
    /// Required equality phases for terms containing instantiation constants.
    pub d_phase_reqs_equality: BTreeMap<Node, bool>,
    /// The corresponding terms without instantiation constants.
    pub d_phase_reqs_equality_term: BTreeMap<Node, Node>,
}

impl QuantPhaseReq {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn new_node(n: &Node, computeEq: Option<bool>) -> Self {
        let mut ret = Self::new();
        ret.initialize(n, computeEq.unwrap_or(false));
        ret
    }

    pub fn initialize(&mut self, n: &Node, computeEq: bool) {
        let mut phaseReqs2 = BTreeMap::new();
        self.computePhaseReqs(n, false, &mut phaseReqs2);
        for (lit, phase) in &phaseReqs2 {
            if *phase == 1 {
                self.d_phase_reqs.insert(lit.clone(), true);
            } else if *phase == -1 {
                self.d_phase_reqs.insert(lit.clone(), false);
            }
        }
        if computeEq {
            for (lit, phase) in &self.d_phase_reqs {
                if lit.getKind() == Kind::EQUAL {
                    if TermUtil::hasInstConstAttr(&Node::from(&lit[0])) {
                        if !TermUtil::hasInstConstAttr(&Node::from(&lit[1])) {
                            self.d_phase_reqs_equality_term
                                .insert(Node::from(&lit[0]), Node::from(&lit[1]));
                            self.d_phase_reqs_equality
                                .insert(Node::from(&lit[0]), *phase);
                        }
                    } else if TermUtil::hasInstConstAttr(&Node::from(&lit[1])) {
                        self.d_phase_reqs_equality_term
                            .insert(Node::from(&lit[1]), Node::from(&lit[0]));
                        self.d_phase_reqs_equality
                            .insert(Node::from(&lit[1]), *phase);
                    }
                }
            }
        }
    }

    fn computePhaseReqs(&self, n: &Node, polarity: bool, phaseReqs: &mut BTreeMap<Node, i32>) {
        let newPolarity = match n.getKind() {
            Kind::NOT => Some(!polarity),
            Kind::OR | Kind::IMPLIES if !polarity => Some(false),
            Kind::AND if polarity => Some(true),
            Kind::OR | Kind::IMPLIES | Kind::AND => None,
            _ => {
                let val = if polarity { 1 } else { -1 };
                let entry = phaseReqs.entry(n.clone()).or_insert(val);
                if *entry != val {
                    *entry = 0;
                }
                None
            }
        };
        if let Some(newPolarity) = newPolarity {
            for (i, nc) in n.begin().enumerate() {
                let pol = if n.getKind() == Kind::IMPLIES && i == 0 {
                    !newPolarity
                } else {
                    newPolarity
                };
                self.computePhaseReqs(&Node::from(nc), pol, phaseReqs);
            }
        }
    }

    pub fn isPhaseReq(&self, lit: &Node) -> bool {
        self.d_phase_reqs.contains_key(lit)
    }

    pub fn getPhaseReq(&self, lit: &Node) -> bool {
        self.d_phase_reqs.get(lit).copied().unwrap_or(false)
    }

    pub fn getPolarity(
        n: &Node,
        child: usize,
        hasPol: bool,
        pol: bool,
        newHasPol: &mut bool,
        newPol: &mut bool,
    ) {
        match n.getKind() {
            Kind::AND | Kind::OR => {
                *newHasPol = hasPol;
                *newPol = pol;
            }
            Kind::IMPLIES => {
                *newHasPol = hasPol;
                *newPol = if child == 0 { !pol } else { pol };
            }
            Kind::NOT => {
                *newHasPol = hasPol;
                *newPol = !pol;
            }
            Kind::ITE => {
                *newHasPol = child != 0 && hasPol;
                *newPol = pol;
            }
            Kind::FORALL => {
                *newHasPol = child == 1 && hasPol;
                *newPol = pol;
            }
            _ => {
                *newHasPol = false;
                *newPol = false;
            }
        }
    }

    pub fn getEntailPolarity(
        n: &Node,
        child: usize,
        hasPol: bool,
        pol: bool,
        newHasPol: &mut bool,
        newPol: &mut bool,
    ) {
        match n.getKind() {
            Kind::AND | Kind::OR => {
                *newHasPol = hasPol && pol != (n.getKind() == Kind::OR);
                *newPol = pol;
            }
            Kind::IMPLIES => {
                *newHasPol = hasPol && !pol;
                *newPol = if child == 0 { !pol } else { pol };
            }
            Kind::NOT => {
                *newHasPol = hasPol;
                *newPol = !pol;
            }
            _ => {
                *newHasPol = false;
                *newPol = false;
            }
        }
    }
}
