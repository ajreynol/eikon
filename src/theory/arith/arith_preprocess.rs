//! Port of src/theory/arith/arith_preprocess.{h,cpp}.
//!
//! This module can be used for (on demand) elimination of extended
//! arithmetic operators like div, mod, to_int, is_int, sqrt, and so on. It
//! uses the operator elimination utility for determining how to reduce
//! formulas. It extends that utility with the ability to generate lemmas on
//! demand via the provided inference manager.
//!
//! eikon leaves out `reduceAssertion` and `isReduced`, which nothing calls,
//! and with them `d_im` and `d_reduced`, which only they use
//! (docs/cvc5-changes.md, "Code that nothing reaches").

use std::rc::Rc;

use crate::expr::node::{Node, TNode};
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::arith::operator_elim::OperatorElim;
use crate::theory::skolem_lemma::SkolemLemma;

pub struct ArithPreprocess {
    #[allow(dead_code)]
    base: EnvObj,
    /// Reference to operator elimination utility
    d_opElim: Rc<OperatorElim>,
}

impl ArithPreprocess {
    pub fn new(env: &Rc<Env>, oe: &Rc<OperatorElim>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_opElim: oe.clone(),
        }
    }

    /// Call eliminate operators on formula n, return the resulting trust
    /// node, which is of TrustNodeKind REWRITE and whose node is the result
    /// of eliminating extended operators from n.
    ///
    /// @param n The node to eliminate operators from
    /// @param lems The lemmas that we wish to add concerning n. It is the
    /// responsbility of the caller to process these lemmas.
    /// @param partialOnly Whether we only want to eliminate partial
    /// operators.
    /// @return the trust node proving (= n nr) where nr is the return of
    /// eliminating operators in n, or the null trust node if n was
    /// unchanged.
    pub fn eliminate(
        &self,
        n: &TNode,
        lems: &mut Vec<SkolemLemma>,
        partialOnly: bool,
    ) -> TrustNode {
        self.d_opElim.eliminate(&Node::from(n), lems, partialOnly)
    }
}
