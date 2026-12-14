//! Port of src/expr/term_context.{h,cpp}: TermContext's interface, default
//! operator propagation, RtfTermContext, which the term conversion proof
//! generator is made with by its users, BoolSkeletonTermContext, which proof
//! reconstruction uses (rewriter/basic_rewrite_rcons), and
//! WithinKindTermContext, which the RARE term processor uses
//! (rewriter/rewrite_db_term_process). The other term-context
//! implementations wait for their users; ArithSubsTermContext is in
//! theory/arith/arith_subs. InQuantTermContext is left out: nothing in cvc5
//! uses it (see "Code that nothing reaches" in docs/cvc5-changes.md).

use crate::Kind;
use crate::expr::kind::kindToTheoryId;
use crate::expr::node::TNode;
use crate::expr::node_algorithm::isBooleanConnective;
use crate::theory::theory_id::THEORY_BOOL;

pub trait TermContext {
    fn initialValue(&self) -> u32;
    fn computeValue(&self, t: &TNode, tval: u32, index: usize) -> u32;
    fn computeValueOp(&self, _t: &TNode, tval: u32) -> u32 {
        // default is no change
        tval
    }
}

/// Remove term formulas (rtf) term context: whether a term is beneath a
/// quantifier (bit 0) and beneath a term-position child (bit 1).
#[derive(Default)]
pub struct RtfTermContext;

impl RtfTermContext {
    pub fn new() -> Self {
        Self
    }

    pub fn getValue(inQuant: bool, inTerm: bool) -> u32 {
        (if inQuant { 1 } else { 0 }) + 2 * (if inTerm { 1 } else { 0 })
    }

    pub fn getFlags(val: u32, inQuant: &mut bool, inTerm: &mut bool) {
        *inQuant = val % 2 == 1;
        *inTerm = val >= 2;
    }

    fn hasNestedTermChildren(t: &TNode) -> bool {
        let k = t.getKind();
        // dont' worry about FORALL or EXISTS, these are part of inQuant.
        // cvc5 also excludes SEP_STAR, SEP_WAND and SEP_LABEL, whose theory
        // safe mode excludes.
        kindToTheoryId(k) != THEORY_BOOL && k != Kind::EQUAL && k != Kind::BITVECTOR_EAGER_ATOM
    }
}

impl TermContext for RtfTermContext {
    fn initialValue(&self) -> u32 {
        // by default, not in a term context or a quantifier
        0
    }

    fn computeValue(&self, t: &TNode, tval: u32, _child: usize) -> u32 {
        if t.isClosure() {
            if tval.is_multiple_of(2) {
                return tval + 1;
            }
        } else if Self::hasNestedTermChildren(t) && tval < 2 {
            return tval + 2;
        }
        tval
    }
}

/// Boolean skeleton term context.
/// Returns 0 for terms that are part of a Boolean skeleton, 1 otherwise.
#[derive(Default)]
pub struct BoolSkeletonTermContext;

impl BoolSkeletonTermContext {
    pub fn new() -> Self {
        Self
    }
}

impl TermContext for BoolSkeletonTermContext {
    /// The initial value: assumed to be 0, i.e. in the Boolean skeleton.
    fn initialValue(&self) -> u32 {
        0
    }

    /// Compute the value of the index^th child of t whose hash is tval
    fn computeValue(&self, t: &TNode, tval: u32, _child: usize) -> u32 {
        if tval == 0 {
            if !isBooleanConnective(t) {
                return 1;
            }
            return 0;
        }
        1
    }
}

/// Returns 1 if we are in a term of Kind k, 0 otherwise.
pub struct WithinKindTermContext {
    /// The kind
    d_kind: Kind,
}

impl WithinKindTermContext {
    pub fn new(k: Kind) -> Self {
        Self { d_kind: k }
    }
}

impl TermContext for WithinKindTermContext {
    /// The initial value: not within kind.
    fn initialValue(&self) -> u32 {
        0
    }

    /// Compute the value of the index^th child of t whose hash is tval
    fn computeValue(&self, t: &TNode, tval: u32, _index: usize) -> u32 {
        if tval == 0 {
            if t.getKind() == self.d_kind {
                return 1;
            }
            return 0;
        }
        1
    }
}
