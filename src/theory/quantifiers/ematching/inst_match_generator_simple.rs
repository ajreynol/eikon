//! Port of src/theory/quantifiers/ematching/inst_match_generator_simple.{h,cpp}.
//!
//! simple inst match generator class
//!
//! eikon: the private overload of `addInstantiations` that traverses a term
//! index is `addInstantiations_tat`. It is given the index the term database
//! lends (`TNodeTrieRef`), which holds the index while it is traversed.
//! `getActiveScore` is left out: only `--trigger-active-sel` other than `all`
//! (expert) asks for it.

use std::collections::BTreeMap;
use std::rc::Rc;

use crate::Assert;
use crate::base::pointer::Pointer;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_trie::TNodeTrie;
use crate::expr::type_node::TypeNode;
use crate::smt::env::Env;
use crate::theory::inference_id::InferenceId;
use crate::theory::quantifiers::ematching::im_generator::{IMGenerator, IMGenerator_data};
use crate::theory::quantifiers::ematching::trigger::Trigger;
use crate::theory::quantifiers::ematching::trigger_term_info::TriggerTermInfo;
use crate::theory::quantifiers::inst_match::InstMatch;
use crate::theory::quantifiers::term_util::{InstVarNumAttribute, TermUtil};
use crate::theory::theory_state::TheoryState;

/// InstMatchGeneratorSimple class
///
/// This is the default generator class for simple single triggers.
/// For example, { f( x, a ) }, { f( x, x ) } and { f( x, y ) } are simple single
/// triggers. In practice, around 70-90% of triggers are simple single triggers.
///
/// Notice that simple triggers also can have an attached polarity.
/// For example, { P( x ) = false }, { f( x, y ) = a } and { ~f( a, x ) = b } are
/// simple single triggers.
///
/// The implementation traverses the term indices in TermDatabase for adding
/// instantiations, which is more efficient than the techniques required for
/// handling non-simple single triggers.
pub struct InstMatchGeneratorSimple {
    base: IMGenerator_data,
    /// quantified formula for the trigger term
    d_quant: Node,
    /// the trigger term
    d_match_pattern: Node,
    /// equivalence class polarity information
    ///
    /// This stores the required polarity/equivalence class with this trigger.
    /// If d_eqc is non-null, we only produce matches { x->t } such that
    /// our context does not entail
    ///   ( d_match_pattern*{ x->t } = d_eqc) if d_pol = true, or
    ///   ( d_match_pattern*{ x->t } != d_eqc) if d_pol = false.
    /// where * denotes application of substitution.
    d_pol: bool,
    d_eqc: Node,
    /// Match pattern arg types.
    /// Cached values of d_match_pattern[i].getType().
    d_match_pattern_arg_types: Vec<TypeNode>,
    /// The match operator d_match_pattern (see TermDb::getMatchOperator).
    d_op: Node,
    /// Map from child number of d_match_pattern to variable index, or -1 if the
    /// child is not a variable.
    d_var_num: BTreeMap<usize, i32>,
}

impl InstMatchGeneratorSimple {
    /// constructors
    pub fn new(env: &Rc<Env>, tparent: &Rc<Trigger>, q: &Node, pat: &Node) -> Self {
        let base = IMGenerator_data::new(env, tparent);
        let mut d_match_pattern = pat.clone();
        let d_pol;
        if d_match_pattern.getKind() == Kind::NOT {
            d_match_pattern = Node::from(&d_match_pattern[0]);
            d_pol = false;
        } else {
            d_pol = true;
        }
        let mut d_eqc = Node::null();
        if d_match_pattern.getKind() == Kind::EQUAL {
            d_eqc = Node::from(&d_match_pattern[1]);
            d_match_pattern = Node::from(&d_match_pattern[0]);
            Assert!(!TermUtil::hasInstConstAttr(&d_eqc));
        }
        Assert!(TriggerTermInfo::isSimpleTrigger(&d_match_pattern));
        let mut d_var_num: BTreeMap<usize, i32> = BTreeMap::new();
        let mut d_match_pattern_arg_types: Vec<TypeNode> = Vec::new();
        for i in 0..d_match_pattern.getNumChildren() {
            let child = Node::from(&d_match_pattern[i]);
            if child.getKind() == Kind::INST_CONSTANT {
                // check independent of options
                if TermUtil::getInstConstAttr(&child) == *q {
                    d_var_num.insert(i, child.getAttribute(InstVarNumAttribute) as i32);
                } else {
                    d_var_num.insert(i, -1);
                }
            }
            d_match_pattern_arg_types.push(child.getType(None));
        }
        let tdb = base.d_treg.get().getTermDatabase();
        let d_op = tdb.getMatchOperator(&TNode::from(&d_match_pattern));
        Self {
            base,
            d_quant: q.clone(),
            d_match_pattern,
            d_pol,
            d_eqc,
            d_match_pattern_arg_types,
            d_op,
            d_var_num,
        }
    }

    /// add instantiations, helper function.
    ///
    /// @param m the current match we are building,
    /// @param addedLemmas the number of lemmas we have added via calls to
    /// Instantiate::addInstantiation(...),
    /// @param argIndex the argument index in d_match_pattern we are currently
    /// matching,
    /// @param tat the term index we are currently traversing.
    fn addInstantiations_tat(
        &mut self,
        m: &mut InstMatch,
        addedLemmas: &mut u64,
        argIndex: usize,
        tat: &TNodeTrie,
    ) {
        let qstate = self.base.d_qstate.get();
        if argIndex == self.d_match_pattern.getNumChildren() {
            Assert!(!tat.d_data.is_empty());
            let t = tat.getData();
            // convert to actual used terms
            let mut terms: Vec<Node> = vec![Node::null(); self.d_quant[0].getNumChildren()];
            for (&vfirst, &vsecond) in &self.d_var_num {
                if vsecond >= 0 {
                    Assert!(vfirst < t.getNumChildren());
                    terms[vsecond as usize] = Node::from(&t[vfirst]);
                }
            }
            // we do not need the trigger parent for simple triggers (no post-processing
            // required)
            if self.sendInstantiation(&mut terms) {
                *addedLemmas += 1;
            }
            return;
        }
        if self.d_match_pattern[argIndex].getKind() == Kind::INST_CONSTANT {
            let v = *self.d_var_num.entry(argIndex).or_insert(0);
            if v != -1 {
                let v = v as usize;
                // For f(x, c), follow the edge for c before binding x. This
                // avoids calling the instantiation evaluator for every f(a, b)
                // with b != c.
                let mut next = argIndex + 1;
                let mut ground = TNode::null();
                if next < self.d_match_pattern.getNumChildren()
                    && self.d_match_pattern[next].getKind() != Kind::INST_CONSTANT
                {
                    ground = qstate.getRepresentative(&self.d_match_pattern[next]);
                    next += 1;
                }
                for (ttFirst, ttSecond) in &tat.d_data {
                    let mut child = ttSecond;
                    if !ground.isNull() {
                        let Some(c) = child.d_data.get(&ground) else {
                            continue;
                        };
                        child = c;
                    }
                    let t = ttFirst.clone();
                    // using representatives, just check if equal
                    Assert!(t.getType(None) == self.d_match_pattern_arg_types[argIndex]);
                    let wasSet = !m.get(v).isNull();
                    if !m.set(v, &t) {
                        continue;
                    }
                    if qstate.isInConflict() {
                        break;
                    }
                    self.addInstantiations_tat(m, addedLemmas, next, child);
                    if !wasSet {
                        m.reset(v);
                    }
                    if qstate.isInConflict() {
                        break;
                    }
                }
                return;
            }
            // inst constant from another quantified formula, treat as ground term?
        }
        let r = qstate.getRepresentative(&self.d_match_pattern[argIndex]);
        if let Some(child) = tat.d_data.get(&r) {
            self.addInstantiations_tat(m, addedLemmas, argIndex + 1, child);
        }
    }
}

impl IMGenerator for InstMatchGeneratorSimple {
    fn IMGenerator_data(&self) -> &IMGenerator_data {
        &self.base
    }

    /// Reset instantiation round.
    fn resetInstantiationRound(&mut self) {}

    /// Add instantiations.
    fn addInstantiations(&mut self, m: &mut InstMatch) -> u64 {
        let qstate = self.base.d_qstate.get();
        let mut addedLemmas: u64 = 0;
        let tdb = self.base.d_treg.get().getTermDatabase();
        let tat = if self.d_eqc.isNull() {
            tdb.getTermArgTrie(&self.d_op)
        } else if self.d_pol {
            tdb.getTermArgTrie_eqc(&self.d_eqc, &self.d_op)
        } else {
            // iterate over all classes except r
            let tat = tdb.getTermArgTrie_eqc(&Node::null(), &self.d_op);
            if let Some(tat) = &tat
                && !qstate.isInConflict()
            {
                let r = qstate.getRepresentative(&TNode::from(&self.d_eqc));
                for (tFirst, tSecond) in &tat.d_data {
                    if *tFirst != r {
                        m.resetAll();
                        self.addInstantiations_tat(m, &mut addedLemmas, 0, tSecond);
                        if qstate.isInConflict() {
                            break;
                        }
                    }
                }
            }
            None
        };
        if let Some(tat) = &tat
            && !qstate.isInConflict()
        {
            m.resetAll();
            self.addInstantiations_tat(m, &mut addedLemmas, 0, tat);
        }
        addedLemmas
    }

    /// Get the inference id, for statistics.
    fn getInferenceId(&self) -> InferenceId {
        InferenceId::QUANTIFIERS_INST_E_MATCHING_SIMPLE
    }
}
