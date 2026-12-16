//! Port of src/expr/term_context.{h,cpp}: TermContext's interface, default
//! operator propagation, RtfTermContext, which the term conversion proof
//! generator is made with by its users, PolarityTermContext, which the
//! relevant domain (theory/quantifiers/relevant_domain) and the relevance
//! manager (theory/relevance_manager) use,
//! TheoryLeafTermContext, which the
//! proof bit-blaster uses (theory/bv/bitblast/proof_bitblaster),
//! BoolSkeletonTermContext, which proof
//! reconstruction uses (rewriter/basic_rewrite_rcons), and
//! WithinKindTermContext, which the RARE term processor uses
//! (rewriter/rewrite_db_term_process), and WithinPathTermContext, which DSL
//! proof reconstruction uses (rewriter/rewrite_db_proof_cons). The other
//! term-context
//! implementations wait for their users; ArithSubsTermContext is in
//! theory/arith/arith_subs. InQuantTermContext is left out: nothing in cvc5
//! uses it (see "Code that nothing reaches" in docs/cvc5-changes.md).

use crate::expr::kind::kindToTheoryId;
use crate::expr::node::TNode;
use crate::expr::node_algorithm::isBooleanConnective;
use crate::theory::theory::Theory;
use crate::theory::theory_id::{THEORY_BOOL, TheoryId};
use crate::{Assert, Kind};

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

/// Polarity term context.
///
/// This class computes the polarity of a term-context-sensitive term, which is
/// one of {true, false, none}. This corresponds to the value that can be
/// assigned to that term while preservering satisfiability of the overall
/// formula, or none if such a value does not exist. If not "none", this
/// typically corresponds to whether the number of NOT the formula is beneath is
/// even, although special cases exist (e.g. the first child of IMPLIES).
///
/// For example, given the formula:
///   (and P (not (= (f x) 0)))
/// assuming the root of this formula has true polarity, we have that:
///   P @ [0] -> true
///   (not (= (f x) 0)) @ [1] -> true
///   (= (f x) 0) @ [1,0] -> false
///   (f x) @ [1,0,0]), x @ [1,0,0,0]), 0 @ [1,0,1] -> none
///
/// Notice that a term-context-sensitive Node is not one-to-one with Node.
/// In particular, given the formula:
///   (and P (not P))
/// We have that the P at path [0] has polarity true and the P at path [1,0] has
/// polarity false.
///
/// Finally, notice that polarity does not correspond to a value that the
/// formula entails. Thus, for the formula:
///   (or P Q)
/// we have that
///   P @ [0] -> true
///   Q @ [1] -> true
/// although neither is entailed.
///
/// Notice that the hash of a child can be computed from the parent's hash only.
///
/// eikon: `getValue`, which nothing calls, is left out (see "Code that
/// nothing reaches" in docs/cvc5-changes.md).
#[derive(Default)]
pub struct PolarityTermContext;

impl PolarityTermContext {
    pub fn new() -> Self {
        Self
    }

    /// get flags from the hash value. If we have no polarity, both hasPol and pol
    /// are set to false.
    pub fn getFlags(val: u32, hasPol: &mut bool, pol: &mut bool) {
        *hasPol = val != 0;
        *pol = val == 2;
    }
}

impl TermContext for PolarityTermContext {
    /// The initial value: true polarity.
    fn initialValue(&self) -> u32 {
        // by default, we have true polarity
        2
    }

    /// Compute the value of the index^th child of t whose hash is tval
    fn computeValue(&self, t: &TNode, tval: u32, index: usize) -> u32 {
        match t.getKind() {
            // cvc5 also preserves the polarity of SEP_STAR, whose theory safe
            // mode excludes.
            Kind::AND | Kind::OR => {
                // polarity preserved
                return tval;
            }
            Kind::IMPLIES => {
                // first child reverses, otherwise we preserve
                return if index == 0 {
                    if tval == 0 { 0 } else { 3 - tval }
                } else {
                    tval
                };
            }
            Kind::NOT => {
                // polarity reversed
                return if tval == 0 { 0 } else { 3 - tval };
            }
            Kind::ITE => {
                // head has no polarity, branches preserve
                return if index == 0 { 0 } else { tval };
            }
            Kind::FORALL => {
                // body preserves, others have no polarity.
                return if index == 1 { tval } else { 0 };
            }
            _ => {
                // no polarity
            }
        }
        0
    }
}

/// Theory leaf term context.
/// Returns 1 for terms that are theory leafs of the given theory.
pub struct TheoryLeafTermContext {
    d_theoryId: TheoryId,
}

impl TheoryLeafTermContext {
    pub fn new(id: TheoryId) -> Self {
        Self { d_theoryId: id }
    }
}

impl TermContext for TheoryLeafTermContext {
    /// The initial value: not beneath a theory leaf.
    fn initialValue(&self) -> u32 {
        0
    }

    /// Compute the value of the index^th child of t whose hash is tval
    fn computeValue(&self, t: &TNode, tval: u32, _index: usize) -> u32 {
        if <dyn Theory>::isLeafOf(t, self.d_theoryId, None) {
            1
        } else {
            tval
        }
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

/// Increments value if we are on (repeated) traversals of the given path.
/// The context value is 0 if the term context is not on the path, or
/// 1 + depth otherwise.
pub struct WithinPathTermContext {
    /// The path
    d_path: Vec<usize>,
}

impl WithinPathTermContext {
    pub fn new(path: &[usize]) -> Self {
        Self {
            d_path: path.to_vec(),
        }
    }
}

impl TermContext for WithinPathTermContext {
    /// The initial value: value 1.
    fn initialValue(&self) -> u32 {
        1
    }

    /// Compute the value of the index^th child of t whose hash is tval
    fn computeValue(&self, _t: &TNode, tval: u32, index: usize) -> u32 {
        if tval == 0 {
            return 0;
        }
        Assert!(!self.d_path.is_empty());
        let cc = (tval as usize - 1) % self.d_path.len();
        if index == self.d_path[cc] {
            return tval + 1;
        }
        0
    }
}
