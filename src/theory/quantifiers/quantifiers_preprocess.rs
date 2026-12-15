//! Port of src/theory/quantifiers/quantifiers_preprocess.{h,cpp}.
//!
//! Preprocessor for the theory of quantifiers.
//!
//! `preprocess` does something only with pre-skolemization
//! (`--pre-skolem-quant`, a regular option that does not support proofs, so
//! that safe mode refuses it, and which cvc5 turns on internally only for
//! `--cegqi-nested-qe`, refused alike, and `--sygus-inference`, an expert
//! option) or aggressive prenexing (`--prenex-quant=norm`, an expert option,
//! which cvc5 sets internally only to `none`). Safe mode has neither, so it
//! returns null, and `computePrenexAgg` and `preSkolemizeQuantifiers`, which
//! only it calls, are left out (docs/porting.md, "Safe mode decides the
//! scope").

use std::rc::Rc;

use crate::expr::node::Node;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;

/// This class is used to preprocess quantified formulas.
pub struct QuantifiersPreprocess {
    // eikon: read by what safe mode leaves out (see the header).
    #[allow(dead_code)]
    base: EnvObj,
}

impl QuantifiersPreprocess {
    pub fn new(env: &Rc<Env>) -> Self {
        Self {
            base: EnvObj::new(env),
        }
    }

    /// Preprocess quantifiers.
    ///
    /// This applies pre-skolemization and aggressive prenexing, neither of
    /// which safe mode turns on (see the header), so it returns null.
    pub fn preprocess(&self, _n: &Node, _isInst: Option<bool>) -> TrustNode {
        TrustNode::null()
    }
}
