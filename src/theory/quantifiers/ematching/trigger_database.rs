//! Port of src/theory/quantifiers/ematching/trigger_database.{h,cpp}.
//!
//! trigger database class
//!
//! eikon: the triggers are made only as `Trigger`s: cvc5 makes a
//! `HigherOrderTrigger` when the trigger has applications of a variable
//! (`HO_APPLY`), which only higher-order logic has, and safe mode refuses it
//! (`ematching/ho_trigger` is not ported). The trie is in a `RefCell`, as
//! the strategies that make triggers share the database; the state,
//! inference manager and registries are `Weak`s. The anonymous enum of
//! trigger options is a set of associated constants.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::Assert;
use crate::expr::node::Node;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::quantifiers::ematching::trigger::Trigger;
use crate::theory::quantifiers::ematching::trigger_trie::TriggerTrie;
use crate::theory::quantifiers::quantifiers_inference_manager::QuantifiersInferenceManager;
use crate::theory::quantifiers::quantifiers_registry::QuantifiersRegistry;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::term_registry::TermRegistry;
use crate::theory::quantifiers::term_util::TermUtil;

/// A database of triggers, which manages how triggers are constructed.
pub struct TriggerDatabase {
    base: EnvObj,
    /// The trigger trie, containing the triggers
    d_trie: RefCell<TriggerTrie>,
    /// Reference to the quantifiers state
    d_qs: Weak<QuantifiersState>,
    /// Reference to the quantifiers inference manager
    d_qim: Weak<QuantifiersInferenceManager>,
    /// The quantifiers registry
    d_qreg: Weak<QuantifiersRegistry>,
    /// Reference to the term registry
    d_treg: Weak<TermRegistry>,
}

impl TriggerDatabase {
    // make new trigger even if it already may exist
    pub const TR_MAKE_NEW: i32 = 0;
    // return a previous trigger if it had already been created
    pub const TR_GET_OLD: i32 = 1;
    // return null if a duplicate is found
    pub const TR_RETURN_NULL: i32 = 2;

    pub fn new(
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        qim: &Weak<QuantifiersInferenceManager>,
        qr: &Weak<QuantifiersRegistry>,
        tr: &Weak<TermRegistry>,
    ) -> Self {
        Self {
            base: EnvObj::new(env),
            d_trie: RefCell::new(TriggerTrie::new()),
            d_qs: qs.clone(),
            d_qim: qim.clone(),
            d_qreg: qr.clone(),
            d_treg: tr.clone(),
        }
    }

    /// mkTrigger method
    ///
    /// This makes an instance of a trigger object.
    /// @param qe Pointer to the quantifier engine;
    /// @param q The quantified formula we are making a trigger for
    /// @param nodes The nodes comprising the (multi-)trigger
    /// @param keepAll Don't remove unneeded patterns;
    /// @param trOption Policy for dealing with triggers that already exist (see
    /// below)
    /// @param useNVars Number of variables that should be bound by the trigger
    /// typically, the number of variables in q (0 defaults to the number of
    /// variables in q).
    /// @param isUser Whether this is a user trigger (for output trace).
    pub fn mkTrigger(
        &self,
        q: &Node,
        nodes: &[Node],
        keepAll: Option<bool>,
        trOption: Option<i32>,
        useNVars: Option<usize>,
        isUser: Option<bool>,
    ) -> Option<Rc<Trigger>> {
        let keepAll = keepAll.unwrap_or(true);
        let trOption = trOption.unwrap_or(Self::TR_MAKE_NEW);
        let useNVars = useNVars.unwrap_or(0);
        let isUser = isUser.unwrap_or(false);
        let mut trNodes: Vec<Node> = Vec::new();
        if !keepAll {
            let nvars = if useNVars == 0 {
                q[0].getNumChildren()
            } else {
                useNVars
            };
            if !Self::mkTriggerTerms(q, nodes, nvars, &mut trNodes) {
                return None;
            }
        } else {
            trNodes.extend(nodes.iter().cloned());
        }

        // check for duplicate?
        if trOption != Self::TR_MAKE_NEW {
            let t = self.d_trie.borrow().getTrigger(&trNodes);
            if let Some(t) = t {
                if trOption == Self::TR_GET_OLD {
                    // just return old trigger
                    return Some(t);
                }
                return None;
            }
        }

        // eikon: no higher-order triggers (see the header).
        let t = Trigger::new(
            &self.base.env(),
            &self.d_qs,
            &self.d_qim,
            &self.d_qreg,
            &self.d_treg,
            q,
            &trNodes,
            Some(isUser),
        );
        self.d_trie.borrow_mut().addTrigger(&trNodes, t.clone());
        Some(t)
    }

    /// single trigger version that calls the above function
    pub fn mkTrigger_node(
        &self,
        q: &Node,
        n: &Node,
        keepAll: Option<bool>,
        trOption: Option<i32>,
        useNVars: Option<usize>,
        isUser: Option<bool>,
    ) -> Option<Rc<Trigger>> {
        let nodes = vec![n.clone()];
        self.mkTrigger(q, &nodes, keepAll, trOption, useNVars, isUser)
    }

    /// make trigger terms
    ///
    /// This takes a set of eligible trigger terms and stores a subset of them in
    /// trNodes, such that :
    ///   (1) the terms in trNodes contain at least n_vars of the quantified
    ///       variables in quantified formula q, and
    ///   (2) the set trNodes is minimal, i.e. removing one term from trNodes
    ///       always violates (1).
    pub fn mkTriggerTerms(q: &Node, nodes: &[Node], nvars: usize, trNodes: &mut Vec<Node>) -> bool {
        // only take nodes that contribute variables to the trigger when added
        let mut vars: BTreeMap<Node, bool> = BTreeMap::new();
        let mut patterns: BTreeMap<Node, Vec<Node>> = BTreeMap::new();
        let mut varCount: usize = 0;
        let mut varContains: BTreeMap<Node, Vec<Node>> = BTreeMap::new();
        for pat in nodes {
            TermUtil::computeInstConstContainsForQuant(
                q,
                pat,
                varContains.entry(pat.clone()).or_default(),
            );
        }
        for t in nodes {
            let vct = varContains.entry(t.clone()).or_default().clone();
            let mut foundVar = false;
            for v in &vct {
                Assert!(TermUtil::getInstConstAttr(v) == *q);
                if !vars.contains_key(v) {
                    varCount += 1;
                    vars.insert(v.clone(), true);
                    foundVar = true;
                }
            }
            if foundVar {
                trNodes.push(t.clone());
                for v in &vct {
                    patterns.entry(v.clone()).or_default().push(t.clone());
                }
            }
            if varCount == nvars {
                break;
            }
        }
        if varCount < nvars {
            // do not generate multi-trigger if it does not contain all variables
            return false;
        }
        // now, minimize the trigger
        let mut i: usize = 0;
        while i < trNodes.len() {
            let mut keepPattern = false;
            let n = trNodes[i].clone();
            let vcn = varContains.entry(n.clone()).or_default().clone();
            for v in &vcn {
                if patterns.entry(v.clone()).or_default().len() == 1 {
                    keepPattern = true;
                    break;
                }
            }
            if !keepPattern {
                // remove from pattern vector
                for v in &vcn {
                    let pv = patterns.entry(v.clone()).or_default();
                    if let Some(k) = pv.iter().position(|p| *p == n) {
                        pv.remove(k);
                    }
                }
                // remove from trigger nodes
                trNodes.remove(i);
            } else {
                i += 1;
            }
        }
        true
    }
}
