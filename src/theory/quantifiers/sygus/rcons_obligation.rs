//! Port of src/theory/quantifiers/sygus/rcons_obligation.{h,cpp}.
//!
//! Utility class for Sygus Reconstruct module.
//!
//! eikon: the reconstruction of solutions owns the obligations, and the
//! reconstruction information of each sygus type and the reconstruction
//! itself point to them, so they live in `Rc`s and their methods take
//! `&self`, with their sets in `RefCell`s (docs/porting.md, "Mutual
//! references"). The accessors of the sets return `Ref`s.
//!
//! Left out, as only the tracing (not ported) reads them: `printCandSols`
//! and `operator<<`, and what only they read: `getType`,
//! `getCandidateSolutions` and the set of candidate solutions `d_candSols`
//! that it returns, with `addCandidateSolution`, which fills it. Every
//! candidate solution is also a key of the reconstruction's `d_parentOb`,
//! which outlives the obligations, so no node is freed differently.

use std::cell::{Ref, RefCell};

use crate::expr::node::Node;
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::util::hash::HashSet;

/// A class for holding Sygus Reconstruct obligations. An obligation is a
/// builtin term t and a SyGuS type T, and indicates that we are trying to
/// build a term of type T whose builtin analog is equivalent to t. This class
/// encodes each obligation (T, t) as a skolem k of type T to embed
/// obligations in candidate solutions. Notice that the
/// SyGuS type T of an obligation is not stored in this class as it can be
/// inferred from the type of the skolem k.
pub struct RConsObligation {
    /// Skolem representing this obligation used to embed obligations in
    /// candidate solutions.
    d_k: Node,
    /// Equivalent builtin terms for this obligation.
    ///
    /// To solve the obligation, one of these builtin terms must be
    /// reconstructed in the specified grammar (sygus datatype type) of the
    /// obligation.
    d_ts: RefCell<HashSet<Node>>,
    /// A set of candidate solutions waiting for this obligation to be solved.
    ///
    /// For example, given:
    ///   d_ts = {(+ x y)}
    /// and the candidate solutions:
    ///   {(c_+ k1 k2), (c_+ c_x k2), (c_+ k1 c_y), (c_+ c_x c_y)}
    /// where k1 and k2 are skolems, (c_+ k1 k2) and (c_+ c_x k2) are in the
    /// watch-set of k2. Similarly, (c_+ k1 k2) and (c_+ k1 c_y) are in the
    /// watch-set of k1.
    d_watchSet: RefCell<HashSet<Node>>,
}

impl RConsObligation {
    /// Constructor. Default value needed for maps.
    ///
    /// @param stn sygus datatype type to reconstruct `t` into
    /// @param t builtin term to reconstruct
    pub fn new(stn: &TypeNode, t: &Node) -> Self {
        let mut d_ts = HashSet::default();
        d_ts.insert(t.clone());
        Self {
            d_k: NodeManager::mkDummySkolem("sygus_rcons", stn, None),
            d_ts: RefCell::new(d_ts),
            d_watchSet: RefCell::new(HashSet::default()),
        }
    }

    /// @return skolem representing this obligation
    pub fn getSkolem(&self) -> Node {
        self.d_k.clone()
    }

    /// Add `t` to the set of equivalent builtins this obligation solves.
    ///
    /// \note `t` MUST be equivalent to the builtin terms in `d_ts`
    ///
    /// @param t builtin term to add
    pub fn addBuiltin(&self, builtin: &Node) {
        self.d_ts.borrow_mut().insert(builtin.clone());
    }

    /// @return equivalent builtin terms to reconstruct for this obligation
    pub fn getBuiltins(&self) -> Ref<'_, HashSet<Node>> {
        self.d_ts.borrow()
    }

    /// Add candidate solution to the set of candidate solutions waiting for
    /// the corresponding obligation to be solved.
    ///
    /// @param candSol the candidate solution to add to watch set
    pub fn addCandidateSolutionToWatchSet(&self, candSol: &Node) {
        self.d_watchSet.borrow_mut().insert(candSol.clone());
    }

    /// @return set of candidate solutions waiting for this obligation to be
    /// solved
    pub fn getWatchSet(&self) -> Ref<'_, HashSet<Node>> {
        self.d_watchSet.borrow()
    }
}
