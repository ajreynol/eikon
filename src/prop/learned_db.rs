//! Port of src/prop/learned_db.{h,cpp}.
//!
//! Stores learned literals.
//!
//! eikon: `getNumLearnedLiterals` is not ported: only the deep restart, whose
//! option is expert, counts the literals. Neither are `toStringDebug` and
//! `toStringDebugType`, which only a trace prints (the safe build has no
//! tracing). Of the const and non-const `getLiteralSet`, only the const one
//! is ported (docs/porting.md): a `CDHashSet` inserts through a shared
//! reference.

use crate::context::cdhashset::CDHashSet;
use crate::context::context::Context;
use crate::include::cvc5::cvc5_types::modes::LearnedLitType;
use crate::{Assert, Node};

type NodeSet = CDHashSet<Node>;

/// This class stores high-level information learned during a run of the
/// PropEngine. This includes the set of learned literals for each category
/// (modes::LearnedLitType).
pub struct LearnedDb {
    /// preprocess solved lits
    d_preprocessSolvedLits: NodeSet,
    /// preprocess lits
    d_preprocessLits: NodeSet,
    /// Input lits
    d_inputLits: NodeSet,
    /// Solvable lits
    d_solvableLits: NodeSet,
    /// Constant propagation lits
    d_cpropLits: NodeSet,
    /// Internal lits
    d_internalLits: NodeSet,
}

impl LearnedDb {
    pub fn new(c: &Context) -> LearnedDb {
        LearnedDb {
            d_preprocessSolvedLits: NodeSet::new(c),
            d_preprocessLits: NodeSet::new(c),
            d_inputLits: NodeSet::new(c),
            d_solvableLits: NodeSet::new(c),
            d_cpropLits: NodeSet::new(c),
            d_internalLits: NodeSet::new(c),
        }
    }

    /// Add learned literal of the given type
    pub fn addLearnedLiteral(&self, lit: &Node, ltype: LearnedLitType) {
        let lset = self.getLiteralSet(ltype);
        lset.insert(lit);
    }

    /// Get the learned literals for the given type, `INPUT` by default. They
    /// come in the order in which the set iterates, which is not cvc5's
    /// (docs/porting.md, "Hash tables iterate in their own order").
    pub fn getLearnedLiterals(&self, ltype: Option<LearnedLitType>) -> Vec<Node> {
        let lset = self.getLiteralSet(ltype.unwrap_or(LearnedLitType::INPUT));
        let mut ret = Vec::new();
        for n in lset.begin().keys() {
            ret.push(n.clone());
        }
        ret
    }

    /// Get literal set
    fn getLiteralSet(&self, ltype: LearnedLitType) -> &NodeSet {
        match ltype {
            LearnedLitType::PREPROCESS_SOLVED => return &self.d_preprocessSolvedLits,
            LearnedLitType::PREPROCESS => return &self.d_preprocessLits,
            LearnedLitType::INPUT => return &self.d_inputLits,
            LearnedLitType::SOLVABLE => return &self.d_solvableLits,
            LearnedLitType::CONSTANT_PROP => return &self.d_cpropLits,
            _ => Assert!(ltype == LearnedLitType::INTERNAL),
        }
        &self.d_internalLits
    }
}
