//! Port of src/prop/opt_clauses_manager.{h,cpp}.
//!
//! Utilities for managing clause proofs inserted at context levels below the
//! one in which their proofs are generated.
//!
//! eikon: the manager points at members of its owner, which hold them in an
//! `Rc` (docs/porting.md, "Where Rust forces a difference"): the maps of
//! levels are `Rc<RefCell<BTreeMap>>`s, and the parent proof, a `CDProof` or
//! a class that derives from it (and so dereferences to it), is a
//! `Weak<dyn Deref<Target = CDProof>>`. Traces are not ported.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::ops::Deref;
use std::rc::{Rc, Weak};

use crate::context::cdhashset::CDHashSet;
use crate::context::context::{Context, ContextNotifyObj, ContextNotifyObj_data};
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::CDPOverwrite;
use crate::proof::proof_node::Pf;
use crate::{Assert, Node};

/// A manager for the proofs of clauses that are stored in the SAT solver in a
/// context level below the one in which its proof is generated.
///
/// Due to the above, when popping the context in which the proof was
/// generated the respective clause, if ever needed in a subsequent (lower
/// than generated) context, would be proofless. To prevent the issue this
/// manager allows, for a given context, storing a proof in a given level
/// and, when the the respective context pops, proofs of level no greater
/// than the new one are reinserted in the proof marked to be notified.
///
/// This is needed because the SAT solver attaches a clause derived during
/// search to the user level its literals depend on, which may be below the
/// level in which the clause's proof was generated. It is used by
/// SatProofManager, which is MiniSat-specific, and by PropPfManager, which
/// covers the CaDiCaL path (PropPfManager instantiates one unconditionally,
/// but it stays empty under MiniSat, where SatProofManager does the
/// tracking).
pub struct OptimizedClausesManager {
    #[allow(dead_code)]
    base: ContextNotifyObj_data,
    /// The context being tracked.
    d_context: Weak<Context>,
    /// Map from levels to proof nodes.
    d_optProofs: Weak<RefCell<BTreeMap<i32, Vec<Pf>>>>,
    /// Proof to be updated when context pops.
    d_parentProof: Weak<dyn Deref<Target = CDProof>>,
    /// Node hash set to be updated when context pops, if such a set is
    /// tracked
    d_nodeHashSet: RefCell<Option<Weak<CDHashSet<Node>>>>,
    /// Map from levels to proof nodes.
    d_nodeLevels: RefCell<Option<Weak<RefCell<BTreeMap<i32, Vec<Node>>>>>>,
}

impl OptimizedClausesManager {
    /// Constructor for OptimizedClausesManager
    ///
    /// @param context The context generating notifications
    /// @param parentProof The proof to be updated when context pops
    /// @param optProofs A mapping from context levels (note it has to be
    /// `int`) to proof nodes to be reinserted at these levels
    pub fn new(
        context: &Context,
        parentProof: &Rc<dyn Deref<Target = CDProof>>,
        optProofs: &Rc<RefCell<BTreeMap<i32, Vec<Pf>>>>,
    ) -> Rc<OptimizedClausesManager> {
        Rc::new_cyclic(
            |this: &Weak<OptimizedClausesManager>| OptimizedClausesManager {
                base: ContextNotifyObj_data::new(context, this.clone(), None),
                d_context: Rc::downgrade(&context.this()),
                d_optProofs: Rc::downgrade(optProofs),
                d_parentProof: Rc::downgrade(parentProof),
                d_nodeHashSet: RefCell::new(None),
                d_nodeLevels: RefCell::new(None),
            },
        )
    }

    /// Adds a hash set of nodes to be tracked and updated when popping
    ///
    /// This method can be used when it is necessary to track, in a
    /// context-dependent manner, other information, in a node hash set,
    /// beyond the proofs associated with given clauses. For example, the SAT
    /// proof manager needs to bookeep the current assumptions of the SAT
    /// solver, which are stored in a node hash set.
    ///
    /// @param nodeHashSet the node hash set to be updated when context pops
    /// @param nodeLevels a mapping from context levels to nodes to be
    /// reinserted at these levels
    pub fn trackNodeHashSet(
        &self,
        nodeHashSet: &Rc<CDHashSet<Node>>,
        nodeLevels: &Rc<RefCell<BTreeMap<i32, Vec<Node>>>>,
    ) {
        *self.d_nodeHashSet.borrow_mut() = Some(Rc::downgrade(nodeHashSet));
        *self.d_nodeLevels.borrow_mut() = Some(Rc::downgrade(nodeLevels));
    }
}

/// Erase the entries of a map above `newLvl`, in the order of the map, each
/// vector's elements from the back, as libc++ destroys them (docs/porting.md,
/// "Order of destruction").
fn eraseAbove<T>(map: &mut BTreeMap<i32, Vec<T>>, newLvl: i32) {
    let above = map.split_off(&(newLvl + 1));
    for (_, mut v) in above {
        while v.pop().is_some() {}
    }
}

impl ContextNotifyObj for OptimizedClausesManager {
    /// Event triggered by the tracked contexting popping
    ///
    /// When the context pops, every proof node associated with a level up to
    /// new level is reinsented in `d_parentProof`. Proof nodes with levels
    /// above the current one are discarded.
    fn contextNotifyPop(&self) {
        let context = self.d_context.upgrade().expect("the tracked context");
        let newLvl = context.getLevel() as i32;
        let optProofs = self.d_optProofs.upgrade().expect("the proofs by level");
        let parentProof = self.d_parentProof.upgrade().expect("the proof to update");
        let mut optProofs = optProofs.borrow_mut();
        for (_, pfs) in optProofs.range(..=newLvl) {
            for pf in pfs {
                let processedPropgation = pf.getResult();
                // Note that this proof may have already been added in a
                // previous pop. For example, if a proof associated with level
                // 1 was added when going down from 2 to 1, but then we went
                // up to 2 again, when we go back to 1 the proof will still be
                // there. Note that if say we had a proof of level 1 that was
                // added at level 2 when we were going down from 3, we'd still
                // need to add it again when going to level 1, since it'd be
                // popped in that case.
                if !parentProof.hasStep(&processedPropgation) {
                    parentProof.addProof(pf, CDPOverwrite::ASSUME_ONLY, false);
                }
            }
        }
        eraseAbove(&mut optProofs, newLvl);
        drop(optProofs);
        let nodeHashSet = self.d_nodeHashSet.borrow().clone();
        if let Some(nodeHashSet) = nodeHashSet {
            let nodeHashSet = nodeHashSet.upgrade().expect("the tracked set");
            let nodeLevels = self.d_nodeLevels.borrow().clone();
            Assert!(nodeLevels.is_some());
            let nodeLevels = nodeLevels
                .and_then(|l| l.upgrade())
                .expect("the nodes by level");
            let mut nodeLevels = nodeLevels.borrow_mut();
            // traverse mapping from context levels to nodes so that we can
            // reinsert the nodes that are below the current level being
            // popped. The entries in the map at or above this level are
            // deleted.
            for (_, assumptions) in nodeLevels.range(..=newLvl) {
                for assumption in assumptions {
                    // Note that since it's a hash set we do not care about
                    // repetitions
                    nodeHashSet.insert(assumption);
                }
            }
            eraseAbove(&mut nodeLevels, newLvl);
        }
    }
}
