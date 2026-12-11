//! Port of src/proof/proof_checker.{h,cpp}.
//!
//! Rule dispatch, trusted registrations, check modes and statistics. Safe mode
//! fixes proof-pedantic to zero, so pedantic failures and diagnostics are
//! omitted; registered rule levels remain queryable. Tracing is omitted.
//! The rewrite-database link waits for RewriteDb. Rule-specific checkers are
//! registered separately; this framework does not validate an SMT refutation.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::Rc;

use crate::ProofRule;
use crate::expr::node::Node;
use crate::options::proof_options::ProofCheckMode;
use crate::proof::proof_node::{Pf, ProofNode};
use crate::proof::proof_rule_checker::ProofRuleChecker;
use crate::util::statistics_registry::StatisticsRegistry;
use crate::util::statistics_stats::{HistogramStat, IntStat};
use crate::{AlwaysAssert, Assert, Unreachable};

pub struct ProofCheckerStatistics {
    pub d_ruleChecks: HistogramStat<ProofRule>,
    pub d_totalRuleChecks: IntStat,
}
impl ProofCheckerStatistics {
    pub fn new(sr: &StatisticsRegistry) -> Self {
        Self {
            d_ruleChecks: sr.registerHistogram("ProofCheckerStatistics::ruleChecks", None),
            d_totalRuleChecks: sr.registerInt("ProofCheckerStatistics::totalRuleChecks", None),
        }
    }
}

pub struct ProofChecker {
    d_stats: ProofCheckerStatistics,
    d_checker: RefCell<BTreeMap<ProofRule, Option<Rc<dyn ProofRuleChecker>>>>,
    d_plevel: RefCell<BTreeMap<ProofRule, u32>>,
    d_pcMode: Cell<ProofCheckMode>,
}
impl ProofChecker {
    pub fn new(sr: &StatisticsRegistry, pcMode: ProofCheckMode) -> Self {
        Self {
            d_stats: ProofCheckerStatistics::new(sr),
            d_checker: RefCell::default(),
            d_plevel: RefCell::default(),
            d_pcMode: Cell::new(pcMode),
        }
    }
    pub fn reset(&self) {
        self.d_checker.borrow_mut().clear();
        self.d_plevel.borrow_mut().clear();
    }
    pub fn check(&self, pn: &ProofNode, expected: &Node) -> Node {
        self.check_rule(
            pn.getRule(),
            &pn.getChildren(),
            &pn.getArguments(),
            expected,
        )
    }
    pub fn check_rule(
        &self,
        id: ProofRule,
        children: &[Pf],
        args: &[Node],
        expected: &Node,
    ) -> Node {
        if id == ProofRule::ASSUME {
            Assert!(children.is_empty());
            Assert!(args.len() == 1 && args[0].getType(None).isBoolean());
            Assert!(expected.isNull() || *expected == args[0]);
            return expected.clone();
        }
        self.d_stats.d_ruleChecks.add(id);
        self.d_stats.d_totalRuleChecks.inc();
        let mut cchildren = Vec::new();
        for pc in children {
            let cres = pc.getResult();
            if cres.isNull() {
                Unreachable!("ProofChecker::check: child proof has null conclusion");
            }
            cchildren.push(cres);
        }
        let res = self.checkInternal(id, &cchildren, args, expected, true);
        if res.isNull() {
            Unreachable!("ProofChecker::check: rule {id} failed");
        }
        res
    }
    pub fn checkDebug(
        &self,
        id: ProofRule,
        children: &[Node],
        args: &[Node],
        expected: &Node,
    ) -> Node {
        self.checkInternal(id, children, args, expected, false)
    }
    pub fn setProofCheckMode(&self, pcMode: ProofCheckMode) {
        self.d_pcMode.set(pcMode);
    }
    fn checkInternal(
        &self,
        id: ProofRule,
        children: &[Node],
        args: &[Node],
        expected: &Node,
        useTrustedChecker: bool,
    ) -> Node {
        let Some(checker) = self.d_checker.borrow().get(&id).cloned() else {
            return Node::null();
        };
        let Some(checker) = checker else {
            return if useTrustedChecker {
                expected.clone()
            } else {
                Node::null()
            };
        };
        if self.d_pcMode.get() == ProofCheckMode::NONE && !expected.isNull() {
            return expected.clone();
        }
        let res = checker.check(id, children, args);
        if !expected.isNull() && res != *expected {
            return Node::null();
        }
        res
    }
    pub fn registerChecker(&self, id: ProofRule, psc: Option<Rc<dyn ProofRuleChecker>>) {
        self.d_checker.borrow_mut().entry(id).or_insert(psc);
    }
    pub fn registerTrustedChecker(
        &self,
        id: ProofRule,
        psc: Option<Rc<dyn ProofRuleChecker>>,
        plevel: u32,
    ) {
        AlwaysAssert!(plevel <= 10, "pedantic level must be 0-10");
        self.registerChecker(id, psc);
        self.d_plevel.borrow_mut().insert(id, plevel);
    }
    pub fn getCheckerFor(&self, id: ProofRule) -> Option<Rc<dyn ProofRuleChecker>> {
        self.d_checker.borrow().get(&id).cloned().flatten()
    }
    pub fn getPedanticLevel(&self, id: ProofRule) -> u32 {
        self.d_plevel.borrow().get(&id).copied().unwrap_or(0)
    }
    pub fn isPedanticFailure(&self, _id: ProofRule) -> bool {
        false
    }
}
