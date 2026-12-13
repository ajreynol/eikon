//! Port of src/decision/justification_strategy.{h,cpp}. Safe mode considers
//! active skolem definitions first and uses the assertions' insertion order.

use std::rc::Rc;

use crate::context::cdo::CDO;
use crate::decision::assertion_list::AssertionList;
use crate::decision::decision_engine::DecisionEngine;
use crate::decision::justify_cache::JustifyCache;
use crate::decision::justify_info::{JustifyInfo, JustifyNode};
use crate::decision::justify_stack::JustifyStack;
use crate::decision::justify_stats::JustifyStatistics;
use crate::expr::node_algorithm::isTheoryAtom;
use crate::options::decision_options::DecisionMode;
use crate::prop::cnf_stream::CnfStream;
use crate::prop::sat_solver::SatSolver;
use crate::prop::sat_solver_types::{
    SAT_VALUE_FALSE, SAT_VALUE_TRUE, SAT_VALUE_UNKNOWN, SatLiteral, SatValue, undefSatLiteral,
};
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::util::statistics_stats::CodeTimer;
use crate::{Assert, Kind, Node, TNode};

/// Chooses literals by walking the relevant assertions toward their desired
/// values. The traversal and the values it has justified backtrack with SAT.
pub struct JustificationStrategy {
    base: EnvObj,
    d_assertions: AssertionList,
    d_localAssertions: AssertionList,
    d_jcache: JustifyCache,
    d_stack: JustifyStack,
    d_lastDecisionLit: CDO<TNode>,
    d_decisionStopOnly: bool,
    d_stats: JustifyStatistics,
}

impl JustificationStrategy {
    pub fn new(env: &Rc<Env>, ss: &Rc<dyn SatSolver>, cs: &Rc<CnfStream>) -> Self {
        let sat = env.getContext();
        Self {
            base: EnvObj::new(env),
            d_assertions: AssertionList::new(&env.getUserContext(), &sat),
            d_localAssertions: AssertionList::new(&sat, &sat),
            d_jcache: JustifyCache::new(&sat, ss, cs),
            d_stack: JustifyStack::new(&sat),
            d_lastDecisionLit: CDO::new(&sat, None),
            d_decisionStopOnly: env.getOptions().borrow().decision().decisionMode
                == DecisionMode::STOPONLY,
            d_stats: JustifyStatistics::new(&env.getStatisticsRegistry()),
        }
    }

    fn getNextJustifyNode(
        &self,
        ji: &JustifyInfo,
        lastChildVal: &mut SatValue,
    ) -> Option<JustifyNode> {
        let (node, parentDesired) = ji.getNode();
        let negated = node.getKind() == Kind::NOT;
        let curr = if negated { &node[0] } else { &node };
        let ck = curr.getKind();
        Assert!(!isTheoryAtom(curr));
        let mut i = ji.getNextChildIndex();
        Assert!(i > 0 || *lastChildVal == SAT_VALUE_UNKNOWN);

        let currDesiredVal = if negated {
            !parentDesired
        } else {
            parentDesired
        };
        let mut value = SAT_VALUE_UNKNOWN;
        let mut desiredVal = SAT_VALUE_UNKNOWN;
        match ck {
            Kind::AND | Kind::OR => {
                // For a false AND or a true OR, a single child can give us
                // the desired value. Look for one before asking SAT to decide.
                let forcing = if ck == Kind::AND {
                    SAT_VALUE_FALSE
                } else {
                    SAT_VALUE_TRUE
                };
                if i == 0 {
                    if currDesiredVal == forcing
                        && curr
                            .begin()
                            .any(|c| self.d_jcache.lookupValue(c) == forcing)
                    {
                        value = forcing;
                    }
                    desiredVal = currDesiredVal;
                } else if *lastChildVal == forcing || i == curr.getNumChildren() {
                    value = *lastChildVal;
                } else {
                    desiredVal = currDesiredVal;
                }
            }
            Kind::IMPLIES => match i {
                0 => {
                    if self.d_jcache.lookupValue(&curr[1]) == SAT_VALUE_TRUE {
                        value = SAT_VALUE_TRUE;
                    } else {
                        desiredVal = !currDesiredVal;
                    }
                }
                1 => {
                    if *lastChildVal == SAT_VALUE_FALSE {
                        value = SAT_VALUE_TRUE;
                    } else {
                        desiredVal = currDesiredVal;
                    }
                }
                _ => value = *lastChildVal,
            },
            Kind::ITE => match i {
                0 => {
                    let then_value = self.d_jcache.lookupValue(&curr[1]);
                    let else_value = self.d_jcache.lookupValue(&curr[2]);
                    if then_value == else_value {
                        value = then_value;
                    }
                    desiredVal = if then_value == !currDesiredVal || else_value == currDesiredVal {
                        SAT_VALUE_FALSE
                    } else {
                        SAT_VALUE_TRUE
                    };
                }
                1 => {
                    Assert!(*lastChildVal != SAT_VALUE_UNKNOWN);
                    if *lastChildVal == SAT_VALUE_FALSE {
                        i = ji.getNextChildIndex();
                    }
                    desiredVal = currDesiredVal;
                }
                _ => value = *lastChildVal,
            },
            Kind::XOR | Kind::EQUAL => {
                Assert!(curr[0].getType(None).isBoolean());
                let want_same = (ck == Kind::EQUAL) == (currDesiredVal == SAT_VALUE_TRUE);
                match i {
                    0 => {
                        let rhs = self.d_jcache.lookupValue(&curr[1]);
                        desiredVal = if rhs == SAT_VALUE_UNKNOWN {
                            SAT_VALUE_TRUE
                        } else if want_same {
                            rhs
                        } else {
                            !rhs
                        };
                    }
                    1 => {
                        Assert!(*lastChildVal != SAT_VALUE_UNKNOWN);
                        desiredVal = if want_same {
                            *lastChildVal
                        } else {
                            !*lastChildVal
                        };
                    }
                    _ => {
                        let lhs = self.d_jcache.lookupValue(&curr[0]);
                        Assert!(lhs != SAT_VALUE_UNKNOWN && *lastChildVal != SAT_VALUE_UNKNOWN);
                        value = if (lhs == *lastChildVal) == (ck == Kind::EQUAL) {
                            SAT_VALUE_TRUE
                        } else {
                            SAT_VALUE_FALSE
                        };
                    }
                }
            }
            _ => crate::Unreachable!("non-connective on the justification stack"),
        }
        if value != SAT_VALUE_UNKNOWN {
            self.d_jcache.setValue(&Node::from(curr), value);
            *lastChildVal = if negated { !value } else { value };
            return None;
        }
        Assert!(i < curr.getNumChildren() && desiredVal != SAT_VALUE_UNKNOWN);
        Some((curr[i].clone(), desiredVal))
    }

    fn insertToAssertionList(&self, lems: &[TNode], local: bool) {
        let mut toProcess: Vec<_> = lems.iter().map(Node::from).collect();
        let (al, sizeStat) = if local {
            (&self.d_localAssertions, &self.d_stats.d_maxSkolemDefsSize)
        } else {
            (&self.d_assertions, &self.d_stats.d_maxAssertionsSize)
        };
        let mut index = 0;
        // Flatten conjunctions and negated disjunctions in input order.
        while index < toProcess.len() {
            let curr = &toProcess[index];
            let negated = curr.getKind() == Kind::NOT;
            let atom = if negated { &curr[0] } else { &**curr };
            index += 1;
            match (atom.getKind(), negated) {
                (Kind::AND, false) => {
                    let children: Vec<_> = atom.begin().map(Node::from).collect();
                    toProcess.splice(index..index, children);
                }
                (Kind::OR, true) => {
                    let children: Vec<_> = atom.begin().map(TNode::negate).collect();
                    toProcess.splice(index..index, children);
                }
                _ if !isTheoryAtom(atom) => {
                    al.addAssertion(curr);
                    sizeStat.maxAssign(al.size() as i64);
                }
                // Top-level literals are already propagated by SAT.
                _ => {}
            }
        }
    }

    fn refreshCurrentAssertion(&self) -> bool {
        self.d_stack.hasCurrentAssertion()
            || self.refreshCurrentAssertionFromList(&self.d_localAssertions)
            || self.refreshCurrentAssertionFromList(&self.d_assertions)
    }

    fn refreshCurrentAssertionFromList(&self, al: &AssertionList) -> bool {
        loop {
            let curr = al.getNextAssertion();
            if curr.isNull() {
                return false;
            }
            let value = self.d_jcache.lookupValue(&curr);
            if value != SAT_VALUE_TRUE {
                self.d_stack.reset(&curr);
                self.d_lastDecisionLit.set(&TNode::null());
                if value == SAT_VALUE_FALSE {
                    self.d_stack.popStack();
                    self.d_stats.d_numFalseAssertion.inc();
                }
                return true;
            }
        }
    }
}

impl DecisionEngine for JustificationStrategy {
    fn envObj(&self) -> &EnvObj {
        &self.base
    }

    fn presolve(&self) {
        self.d_lastDecisionLit.set(&TNode::null());
        self.d_assertions.presolve();
        self.d_localAssertions.presolve();
        self.d_stack.clear();
    }

    fn getNextInternal(&self, stopSearch: &mut bool) -> SatLiteral {
        let _timer = CodeTimer::new(&self.d_stats.d_time, None);
        if !self.refreshCurrentAssertion() {
            *stopSearch = true;
            return undefSatLiteral;
        }

        let last = self.d_lastDecisionLit.get().clone();
        let mut lastChildVal = SAT_VALUE_UNKNOWN;
        if !last.isNull() {
            lastChildVal = self.d_jcache.lookupValue(&last);
            if lastChildVal == SAT_VALUE_UNKNOWN {
                self.d_stack.reset(&self.d_stack.getCurrentAssertion());
            }
        }
        self.d_lastDecisionLit.set(&TNode::null());
        loop {
            if self.d_stack.size() == 0 {
                // The current assertion is false. Let SAT find the conflict;
                // backtracking will restore the stack.
                Assert!(
                    self.d_jcache
                        .lookupValue(&self.d_stack.getCurrentAssertion())
                        == SAT_VALUE_FALSE
                );
                return undefSatLiteral;
            }
            let next = loop {
                let Some(ji) = self.d_stack.getCurrent() else {
                    break None;
                };
                if let Some(next) = self.getNextJustifyNode(&ji, &mut lastChildVal) {
                    break Some(next);
                }
                self.d_stack.popStack();
            };
            let Some((child, desired)) = next else {
                Assert!(lastChildVal != SAT_VALUE_UNKNOWN);
                if lastChildVal == SAT_VALUE_FALSE {
                    self.d_stats.d_numFalseAssertion.inc();
                    return undefSatLiteral;
                }
                self.d_stack.clear();
                if !self.refreshCurrentAssertion() {
                    *stopSearch = true;
                    return undefSatLiteral;
                }
                lastChildVal = SAT_VALUE_UNKNOWN;
                continue;
            };

            lastChildVal = self.d_jcache.lookupValue(&child);
            if lastChildVal != SAT_VALUE_UNKNOWN {
                continue;
            }
            let negated = child.getKind() == Kind::NOT;
            let atom = if negated { &child[0] } else { &child };
            if isTheoryAtom(atom) {
                let nsl = self.d_jcache.cnfStream().getLiteral(atom);
                let atomDesired = if negated { !desired } else { desired };
                self.d_lastDecisionLit.set(&child);
                if self.d_decisionStopOnly {
                    return undefSatLiteral;
                }
                return if atomDesired == SAT_VALUE_FALSE {
                    !nsl
                } else {
                    nsl
                };
            }
            self.d_stack.pushToStack(&child, desired);
            self.d_stats
                .d_maxStackSize
                .maxAssign(self.d_stack.size() as i64);
        }
    }

    fn isDone(&self) -> bool {
        !self.refreshCurrentAssertion()
    }

    fn addAssertions(&self, lems: &[TNode]) {
        self.insertToAssertionList(lems, false);
    }

    fn addLocalAssertions(&self, lems: &[TNode]) {
        self.insertToAssertionList(lems, true);
    }
}
