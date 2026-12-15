//! Port of src/theory/quantifiers/ematching/inst_match_generator_multi.{h,cpp}.
//!
//! multi inst match generator class
//!
//! eikon: the children are `Rc<RefCell<dyn InstMatchGenerator>>`, as every
//! inst match generator is (ematching/inst_match_generator). The variable
//! orderings are `Rc`s, which the ordered tries share; dropping them does
//! what the destructor does. Left out: the local `newMatches` of
//! `addInstantiations`, which nothing uses (see "Code that nothing reaches"
//! in docs/cvc5-changes.md).

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

use crate::Assert;
use crate::base::pointer::Pointer;
use crate::expr::node::{Node, TNode};
use crate::smt::env::Env;
use crate::theory::inference_id::InferenceId;
use crate::theory::quantifiers::ematching::im_generator::{IMGenerator, IMGenerator_data};
use crate::theory::quantifiers::ematching::inst_match_generator::{
    InstMatchGenerator, InstMatchGenerator_data,
};
use crate::theory::quantifiers::ematching::trigger::Trigger;
use crate::theory::quantifiers::inst_match::InstMatch;
use crate::theory::quantifiers::inst_match_trie::{
    ImtIndexOrder, InstMatchTrie, InstMatchTrieOrdered,
};
use crate::theory::quantifiers::term_util::{InstVarNumAttribute, TermUtil};
use crate::theory::theory_state::TheoryState;

/// InstMatchGeneratorMulti
///
/// This is an earlier implementation of multi-triggers that is enabled by
/// --multi-trigger-cache. This generator takes the product of instantiations
/// found by single trigger matching, and does not have the guarantee that the
/// number of instantiations is polynomial wrt the number of ground terms.
pub struct InstMatchGeneratorMulti {
    base: IMGenerator_data,
    /// Map from pattern nodes to indices of variables they contain.
    #[allow(dead_code)]
    d_var_contains: BTreeMap<Node, Vec<u64>>,
    /// Map from variable indices to pattern nodes that contain them.
    #[allow(dead_code)]
    d_var_to_node: BTreeMap<u64, Vec<Node>>,
    /// quantified formula we are producing matches for
    d_quant: Node,
    /// children generators
    /// These are inst match generators for each term in the multi trigger.
    d_children: Vec<Rc<RefCell<dyn InstMatchGenerator>>>,
    /// variable orderings
    /// Stores a heuristically determined variable ordering (unique
    /// variables first) for each term in the multi trigger.
    #[allow(dead_code)]
    d_imtio: BTreeMap<usize, Rc<ImtIndexOrder>>,
    /// inst match tries for each child node
    /// This data structure stores all InstMatch objects generated
    /// by matching for each term in the multi trigger.
    d_children_trie: Vec<InstMatchTrieOrdered>,
}

impl InstMatchGeneratorMulti {
    /// constructors
    pub fn new(env: &Rc<Env>, tparent: &Rc<Trigger>, q: &Node, pats: &[Node]) -> Self {
        let base = IMGenerator_data::new(env, tparent);
        let mut var_contains: BTreeMap<Node, Vec<Node>> = BTreeMap::new();
        for pat in pats {
            TermUtil::computeInstConstContainsForQuant(
                q,
                pat,
                var_contains.entry(pat.clone()).or_default(),
            );
        }
        let mut d_var_contains: BTreeMap<Node, Vec<u64>> = BTreeMap::new();
        let mut d_var_to_node: BTreeMap<u64, Vec<Node>> = BTreeMap::new();
        // convert to indicies
        for (vcFirst, vcSecond) in &var_contains {
            for vcn in vcSecond {
                let index = vcn.getAttribute(InstVarNumAttribute);
                d_var_contains
                    .entry(vcFirst.clone())
                    .or_default()
                    .push(index);
                d_var_to_node
                    .entry(index)
                    .or_default()
                    .push(vcFirst.clone());
            }
        }
        let mut d_children: Vec<Rc<RefCell<dyn InstMatchGenerator>>> = Vec::new();
        let mut d_imtio: BTreeMap<usize, Rc<ImtIndexOrder>> = BTreeMap::new();
        let mut d_children_trie: Vec<InstMatchTrieOrdered> = Vec::new();
        let patsSize = pats.len();
        for i in 0..patsSize {
            let n = &pats[i];
            // make the match generator
            let img = InstMatchGenerator_data::mkInstMatchGenerator(env, tparent, q, n);
            img.borrow_mut().setActiveAdd(false);
            d_children.push(img);
            // compute unique/shared variables
            let mut unique_vars: Vec<u64> = Vec::new();
            let mut shared_vars: BTreeMap<u64, bool> = BTreeMap::new();
            let mut numSharedVars: u32 = 0;
            let vctn = d_var_contains.entry(n.clone()).or_default().clone();
            for v in &vctn {
                if d_var_to_node.entry(*v).or_default().len() == 1 {
                    unique_vars.push(*v);
                } else {
                    shared_vars.insert(*v, true);
                    numSharedVars += 1;
                }
            }
            // we use the latest shared variables, then unique variables
            let mut vars: Vec<u64> = Vec::new();
            let mut index = if i == 0 { pats.len() - 1 } else { i - 1 };
            while numSharedVars > 0 && index != i {
                let keys: Vec<u64> = shared_vars.keys().copied().collect();
                for sv in keys {
                    if shared_vars[&sv] {
                        let vctni = d_var_contains.entry(pats[index].clone()).or_default();
                        if vctni.contains(&sv) {
                            vars.push(sv);
                            shared_vars.insert(sv, false);
                            numSharedVars -= 1;
                        }
                    }
                }
                index = if index == 0 { patsSize - 1 } else { index - 1 };
            }
            vars.extend(unique_vars.iter().copied());
            // make ordered inst match trie
            let imtio = Rc::new(ImtIndexOrder {
                d_order: vars.iter().map(|v| *v as u32).collect(),
            });
            d_children_trie.push(InstMatchTrieOrdered::new(&imtio));
            d_imtio.insert(i, imtio);
        }
        Self {
            base,
            d_var_contains,
            d_var_to_node,
            d_quant: q.clone(),
            d_children,
            d_imtio,
            d_children_trie,
        }
    }

    /// process new match
    ///
    /// Called during addInstantiations(...).
    /// Indicates we produced a match m for child fromChildIndex
    /// addedLemmas is how many instantiations we successfully send
    /// via IMGenerator::sendInstantiation(...) calls.
    fn processNewMatch(&mut self, m: &mut InstMatch, fromChildIndex: usize, addedLemmas: &mut u64) {
        // see if these produce new matches
        let q = self.d_quant.clone();
        self.d_children_trie[fromChildIndex].addInstMatch(&q, m.get_all());
        // possibly only do the following if we know that new matches will be
        // produced? the issue is that instantiations are filtered in quantifiers
        // engine, and so there is no guarentee that
        // we can safely skip the following lines, even when we have already produced
        // this match.
        // process new instantiations
        let childIndex = (fromChildIndex + 1) % self.d_children.len();
        self.processNewInstantiations(
            m,
            addedLemmas,
            self.d_children_trie[childIndex].getTrie(),
            0,
            childIndex,
            fromChildIndex,
            true,
        );
    }

    /// helper for process new match
    /// tr is the inst match trie (term index) we are currently traversing.
    /// trieIndex is depth we are in trie tr.
    /// childIndex is the index of the term in the multi trigger we are currently
    ///               processing.
    /// endChildIndex is the index of the term in the multi trigger that generated
    ///                  a new term, and hence we will end when the product
    ///                  computed by this function returns to.
    /// modEq is whether we are matching modulo equality.
    #[allow(clippy::too_many_arguments)]
    fn processNewInstantiations(
        &self,
        m: &mut InstMatch,
        addedLemmas: &mut u64,
        tr: &InstMatchTrie,
        trieIndex: usize,
        childIndex: usize,
        endChildIndex: usize,
        modEq: bool,
    ) {
        let qs = self.base.d_qstate.get();
        Assert!(!qs.isInConflict());
        if childIndex == endChildIndex {
            // m is an instantiation
            let mut mc: Vec<Node> = m.get_all().clone();
            if self.sendInstantiation(&mut mc) {
                *addedLemmas += 1;
            }
            return;
        }
        let iio = self.d_children_trie[childIndex].getOrdering();
        if trieIndex < iio.d_order.len() {
            let curr_index = iio.d_order[trieIndex] as usize;
            let n = m.get(curr_index);
            if n.isNull() {
                // add to InstMatch
                for (dFirst, dSecond) in &tr.d_data {
                    // try to set
                    if !m.set(curr_index, &TNode::from(dFirst)) {
                        continue;
                    }
                    self.processNewInstantiations(
                        m,
                        addedLemmas,
                        dSecond,
                        trieIndex + 1,
                        childIndex,
                        endChildIndex,
                        modEq,
                    );
                    m.reset(curr_index);
                    if qs.isInConflict() {
                        break;
                    }
                }
            }
            // shared and set variable, try to merge
            if let Some(it) = tr.d_data.get(&n) {
                self.processNewInstantiations(
                    m,
                    addedLemmas,
                    it,
                    trieIndex + 1,
                    childIndex,
                    endChildIndex,
                    modEq,
                );
            }
            if !modEq {
                return;
            }
            // check modulo equality for other possible instantiations
            let nT = TNode::from(&n);
            if !qs.hasTerm(&nT) {
                return;
            }
            for (dFirst, dSecond) in &tr.d_data {
                if *dFirst != n && qs.areEqual(&TNode::from(dFirst), &nT) {
                    self.processNewInstantiations(
                        m,
                        addedLemmas,
                        dSecond,
                        trieIndex + 1,
                        childIndex,
                        endChildIndex,
                        modEq,
                    );
                    if qs.isInConflict() {
                        break;
                    }
                }
            }
        } else {
            let newChildIndex = (childIndex + 1) % self.d_children.len();
            self.processNewInstantiations(
                m,
                addedLemmas,
                self.d_children_trie[newChildIndex].getTrie(),
                0,
                newChildIndex,
                endChildIndex,
                modEq,
            );
        }
    }
}

impl IMGenerator for InstMatchGeneratorMulti {
    fn IMGenerator_data(&self) -> &IMGenerator_data {
        &self.base
    }

    /// Reset instantiation round.
    fn resetInstantiationRound(&mut self) {
        for c in &self.d_children {
            c.borrow_mut().resetInstantiationRound();
        }
    }

    /// Reset.
    fn reset(&mut self, eqc: &Node) -> bool {
        for c in &self.d_children {
            if !c.borrow_mut().reset(eqc) {
                // do not return false here
            }
        }
        true
    }

    /// Add instantiations.
    fn addInstantiations(&mut self, m: &mut InstMatch) -> u64 {
        let qs = self.base.d_qstate.get();
        let mut addedLemmas: u64 = 0;
        for i in 0..self.d_children.len() {
            loop {
                let child = self.d_children[i].clone();
                if child.borrow_mut().getNextMatch(m) <= 0 {
                    break;
                }
                self.processNewMatch(m, i, &mut addedLemmas);
                if qs.isInConflict() {
                    return addedLemmas;
                }
                m.resetAll();
            }
        }
        addedLemmas
    }

    /// Get the inference id, for statistics.
    fn getInferenceId(&self) -> InferenceId {
        InferenceId::QUANTIFIERS_INST_E_MATCHING_MT
    }
}
