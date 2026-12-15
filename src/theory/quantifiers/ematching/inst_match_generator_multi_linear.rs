//! Port of src/theory/quantifiers/ematching/inst_match_generator_multi_linear.{h,cpp}.
//!
//! multi-linear inst match generator class
//!
//! The generator holds InstMatchGenerator's members as `base`; it calls
//! InstMatchGenerator's versions of the methods it does not override
//! (docs/porting.md, "Inheritance and virtual methods").
//!
//! Left out: the constructor's vector `pats_ordered_independent`, which it
//! fills and nothing reads (see "Code that nothing reaches" in
//! docs/cvc5-changes.md).

use std::collections::BTreeMap;
use std::rc::Rc;

use crate::Assert;
use crate::expr::node::Node;
use crate::smt::env::Env;
use crate::theory::inference_id::InferenceId;
use crate::theory::quantifiers::ematching::im_generator::{IMGenerator, IMGenerator_data};
use crate::theory::quantifiers::ematching::inst_match_generator::{
    InstMatchGenerator, InstMatchGenerator_addInstantiations, InstMatchGenerator_data,
    InstMatchGenerator_resetInstantiationRound,
};
use crate::theory::quantifiers::ematching::trigger::Trigger;
use crate::theory::quantifiers::inst_match::InstMatch;
use crate::theory::quantifiers::term_util::TermUtil;

/// InstMatchGeneratorMultiLinear class
///
/// This is the default implementation of multi-triggers.
///
/// Handling multi-triggers using this class is done by constructing a linked
/// list of InstMatchGenerator classes (see mkInstMatchGeneratorMulti), with one
/// InstMatchGeneratorMultiLinear at the head and a list of trailing
/// InstMatchGenerators.
///
/// cvc5 employs techniques that ensure that the number of instantiations
/// is worst-case polynomial wrt the number of ground terms, where this class
/// lifts this policy to multi-triggers. In particular consider
///
///  multi-trigger : { f( x1 ), f( x2 ), f( x3 ), f( x4 ) }
///
/// For this multi-trigger, we insist that for each i=1...4, and each ground term
/// t, there is at most 1 instantiation added as a result of matching
///    ( f( x1 ), f( x2 ), f( x3 ), f( x4 ) )
/// against ground terms of the form
///    ( s_1, s_2, s_3, s_4 ) where t = s_i for i=1,...,4.
/// Meaning we add instantiations for the multi-trigger
/// ( f( x1 ), f( x2 ), f( x3 ), f( x4 ) ) based on matching pairwise against:
///   ( f( c_i11 ), f( c_i21 ), f( c_i31 ), f( c_i41 ) )
///   ( f( c_i12 ), f( c_i22 ), f( c_i32 ), f( c_i42 ) )
///   ( f( c_i13 ), f( c_i23 ), f( c_i33 ), f( c_i43 ) )
/// Where we require c_i{jk} != c_i{jl} for each i=1...4, k != l.
///
/// For example, we disallow adding instantiations based on matching against both
/// ( f( c_1 ), f( c_2 ), f( c_4 ), f( c_6 ) ) and
/// ( f( c_1 ), f( c_3 ), f( c_5 ), f( c_7 ) )
/// against ( f( x1 ), f( x2 ), f( x3 ), f( x4 ) ), since f( c_1 ) is matched
/// against f( x1 ) twice.
///
/// This policy can be disabled by --no-multi-trigger-linear.
pub struct InstMatchGeneratorMultiLinear {
    base: InstMatchGenerator_data,
}

impl InstMatchGeneratorMultiLinear {
    /// constructor
    pub(crate) fn new(env: &Rc<Env>, tparent: &Rc<Trigger>, q: &Node, pats: &[Node]) -> Self {
        let mut base = InstMatchGenerator_data::new(env, tparent, &Node::null());
        // order patterns to maximize eager matching failures
        let mut var_contains: BTreeMap<Node, Vec<Node>> = BTreeMap::new();
        for pat in pats {
            TermUtil::computeInstConstContainsForQuant(
                q,
                pat,
                var_contains.entry(pat.clone()).or_default(),
            );
        }
        let mut var_to_node: BTreeMap<Node, Vec<Node>> = BTreeMap::new();
        for (vcFirst, vcSecond) in &var_contains {
            for n in vcSecond {
                var_to_node
                    .entry(n.clone())
                    .or_default()
                    .push(vcFirst.clone());
            }
        }
        let mut pats_ordered: Vec<Node> = Vec::new();
        // eikon: pats_ordered_independent is left out (see the header).
        let mut var_bound: BTreeMap<Node, bool> = BTreeMap::new();
        let patsSize = pats.len();
        while pats_ordered.len() < patsSize {
            // score is lexographic ( bound vars, shared vars )
            let mut score_max_1: i32 = -1;
            let mut score_max_2: i32 = -1;
            let mut score_index: usize = 0;
            let mut set_score_index = false;
            for (i, p) in pats.iter().enumerate() {
                if !pats_ordered.contains(p) {
                    let mut score_1 = 0;
                    let mut score_2 = 0;
                    for v in var_contains.entry(p.clone()).or_default().iter() {
                        if var_bound.contains_key(v) {
                            score_1 += 1;
                        } else if var_to_node.entry(v.clone()).or_default().len() > 1 {
                            score_2 += 1;
                        }
                    }
                    if !set_score_index
                        || score_1 > score_max_1
                        || (score_1 == score_max_1 && score_2 > score_max_2)
                    {
                        score_index = i;
                        set_score_index = true;
                        score_max_1 = score_1;
                        score_max_2 = score_2;
                    }
                }
            }
            Assert!(set_score_index);
            // update the variable bounds
            let mp = pats[score_index].clone();
            for vc in var_contains.entry(mp.clone()).or_default().iter() {
                var_bound.insert(vc.clone(), true);
            }
            pats_ordered.push(mp);
        }

        for (i, po) in pats_ordered.iter().enumerate() {
            let cimg = InstMatchGenerator_data::getInstMatchGenerator(env, tparent, q, po);
            // this could be improved
            if i == 0 {
                cimg.borrow_mut().setIndependent();
            }
            base.d_children.push(cimg);
        }
        Self { base }
    }

    /// reset the children of this generator
    fn resetChildren(&mut self) -> i32 {
        for c in &self.base.d_children {
            if !c.borrow_mut().reset(&Node::null()) {
                return -2;
            }
        }
        1
    }

    fn multiTriggerLinear(&self) -> bool {
        self.base
            .base
            .base
            .options()
            .borrow()
            .quantifiers()
            .multiTriggerLinear
    }
}

impl IMGenerator for InstMatchGeneratorMultiLinear {
    fn IMGenerator_data(&self) -> &IMGenerator_data {
        &self.base.base
    }

    fn resetInstantiationRound(&mut self) {
        InstMatchGenerator_resetInstantiationRound(self);
    }

    /// Reset.
    fn reset(&mut self, eqc: &Node) -> bool {
        Assert!(eqc.isNull());
        if self.multiTriggerLinear() {
            return true;
        }
        self.resetChildren() > 0
    }

    /// Get the next match.
    fn getNextMatch(&mut self, m: &mut InstMatch) -> i32 {
        if self.multiTriggerLinear() {
            // reset everyone
            let rc_ret = self.resetChildren();
            if rc_ret < 0 {
                return rc_ret;
            }
        }
        Assert!(self.base.d_next.is_some());
        let ret_val = self.continueNextMatch(m);
        if ret_val > 0 && self.multiTriggerLinear() {
            // now, restrict everyone
            for c in &self.base.d_children {
                let mut c = c.borrow_mut();
                let mi = c.getCurrentMatch();
                c.excludeMatch(&mi);
            }
        }
        ret_val
    }

    fn addInstantiations(&mut self, m: &mut InstMatch) -> u64 {
        InstMatchGenerator_addInstantiations(self, m)
    }

    /// Get the inference id, for statistics.
    fn getInferenceId(&self) -> InferenceId {
        InferenceId::QUANTIFIERS_INST_E_MATCHING_MTL
    }
}

impl InstMatchGenerator for InstMatchGeneratorMultiLinear {
    fn InstMatchGenerator_data(&self) -> &InstMatchGenerator_data {
        &self.base
    }
    fn InstMatchGenerator_data_mut(&mut self) -> &mut InstMatchGenerator_data {
        &mut self.base
    }
}
