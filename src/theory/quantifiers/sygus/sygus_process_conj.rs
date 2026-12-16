//! Port of src/theory/quantifiers/sygus/sygus_process_conj.{h,cpp}.
//!
//! Techniques for static preprocessing and analysis of sygus conjectures.
//!
//! eikon: what safe mode reaches of it. Its work is behind two expert
//! options, which safe mode refuses and which cvc5 never sets:
//! `--sygus-qe-preproc` (the quantifier elimination of `preSimplify`, and
//! with it `SygusQePreproc`, which nothing else uses) and
//! `--sygus-arg-relevant` (the analysis of `postSimplify`, which fills
//! `d_sf_info`). Without them `preSimplify` and `postSimplify` return the
//! conjecture, `d_sf_info` stays empty, so `getIrrelevantArgs` finds no
//! function and `isArgRelevant` would answer true; and so the classes
//! `SynthConjectureProcessArg` and `SynthConjectureProcessFun`, the member
//! `d_sf_info` and the helpers `processConjunct`, `flatten`,
//! `getFreeVariables` and `getComponentVector` are left out
//! (docs/porting.md, "Safe mode decides the scope"). Also left out:
//! `isArgRelevant`, which nothing calls, and `debugPrint`, which does nothing
//! (cvc5-changes.md, "Code that nothing reaches").

use std::rc::Rc;

use crate::expr::node::Node;
use crate::expr::type_node::TypeNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::util::hash::HashSet;
use crate::{Assert, Kind};

/// Ceg Conjecture Process
///
/// This class implements static techniques for preprocessing and analysis of
/// sygus conjectures.
///
/// It is used as a back-end to SynthConjecture, which calls it using the
/// following interface: (1) When a sygus conjecture is asserted, we call
/// SynthConjectureProcess::simplify( q ),
///     where q is the sygus conjecture in original form.
///
/// (2) After a sygus conjecture is simplified and converted to deep
/// embedding form, we call SynthConjectureProcess::initialize( n, candidates ).
///
/// (3) During enumerative SyGuS search, calls may be made by
/// the extension of the quantifier-free datatypes decision procedure for
/// sygus to SynthConjectureProcess::getSymmetryBreakingPredicate(...), which are
/// used for pruning search space based on conjecture-specific analysis.
pub struct SynthConjectureProcess {
    #[allow(dead_code)]
    base: EnvObj,
}

impl SynthConjectureProcess {
    pub fn new(env: &Rc<Env>) -> Self {
        SynthConjectureProcess {
            base: EnvObj::new(env),
        }
    }

    /// simplify the synthesis conjecture q
    /// Returns a formula that is equivalent to q.
    /// This simplification pass is called before all others
    /// in SynthConjecture::assign.
    ///
    /// This function is intended for simplifications that
    /// impact whether or not the synthesis conjecture is
    /// single-invocation.
    ///
    /// eikon: without `--sygus-qe-preproc` (see the header).
    pub fn preSimplify(&self, q: &Node) -> Node {
        q.clone()
    }

    /// simplify the synthesis conjecture q
    /// Returns a formula that is equivalent to q.
    /// This simplification pass is called after all others
    /// in SynthConjecture::assign.
    ///
    /// eikon: without `--sygus-arg-relevant` (see the header).
    pub fn postSimplify(&self, q: &Node) -> Node {
        Assert!(q.getKind() == Kind::FORALL);
        q.clone()
    }

    /// initialize
    ///
    /// n is the "base instantiation" of the deep-embedding version of
    ///   the synthesis conjecture under "candidates".
    ///   (see SynthConjecture::d_base_inst)
    pub fn initialize(&self, _n: &Node, _candidates: &[Node]) {}

    /// get irrelevant arguments for function-to-synthesize f
    /// returns true if f is a function-to-synthesize.
    ///
    /// eikon: `d_sf_info` is always empty (see the header), so no function is
    /// one.
    pub fn getIrrelevantArgs(&self, _f: &Node, _args: &mut HashSet<u32>) -> bool {
        false
    }

    /// get symmetry breaking predicate
    ///
    /// Returns a formula that restricts the enumerative search space (for a
    /// given depth) for a term x of sygus type tn whose top symbol is the
    /// tindex^{th} constructor, where x is a subterm of enumerator e.
    pub fn getSymmetryBreakingPredicate(
        &self,
        _x: &Node,
        _e: &Node,
        _tn: &TypeNode,
        _tindex: u32,
        _depth: u32,
    ) -> Node {
        Node::null()
    }
}
