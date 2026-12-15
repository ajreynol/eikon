//! Port of src/theory/quantifiers/quant_util.{h,cpp}.
//!
//! Quantifier utilities.
//!
//! `QuantifiersUtil` declares virtual methods, so it is a trait; its only
//! member is its base `EnvObj`, which each implementation holds itself
//! (docs/porting.md, "Inheritance and virtual methods"). Separation logic's
//! `SEP_STAR` is excluded by safe mode.

use std::collections::BTreeMap;

use crate::Kind;
use crate::expr::node::Node;
use crate::theory::incomplete_id::IncompleteId;
use crate::theory::quantifiers::term_util::TermUtil;
use crate::theory::theory::Effort;

/// Quantifiers utility
///
/// This is a lightweight class for setting up hooks for when quantifiers
/// are registered or the engine is reset. It is used by the quantifiers
/// engine, for example, to reset the term database before E-matching.
pub trait QuantifiersUtil {
    /// Called at the beginning of check-sat call.
    fn presolve(&self) {}
    /// Reset
    /// Called at the beginning of an instantiation round
    /// Returns false if the reset failed. When reset fails, the utility should
    /// have added a lemma via a call to d_qim.addPendingLemma.
    fn reset(&self, _e: Effort) -> bool {
        true
    }
    /// Called for new quantifiers
    fn registerQuantifier(&self, _q: &Node) {}
    /// Identify this module (for debugging, dynamic configuration, etc..)
    fn identify(&self) -> String;
    /// Check complete?
    ///
    /// Returns false if the utility's reasoning was globally incomplete
    /// (e.g. "sat" must be replaced with "incomplete").
    ///
    /// This is called just before the quantifiers engine will return
    /// with no lemmas added during a LAST_CALL effort check.
    fn checkComplete(&self, _incId: &mut IncompleteId) -> bool {
        true
    }
}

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
