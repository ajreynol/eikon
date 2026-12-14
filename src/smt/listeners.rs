//! Port of src/smt/listeners.{h,cpp}.
//!
//! Implements listener classes for SMT engine.
//!
//! eikon: the SolverEngine, which cvc5's listener refers to, is a `Weak`
//! (docs/porting.md, "Mutual references"). It does not lead to the engine
//! while the engine is being made or destroyed, and the listener then does
//! nothing: cvc5's engine is not yet initialized then, so that its
//! `interrupt` does nothing, or has destroyed its resource manager, which
//! notifies the listener.

use std::rc::Weak;

use crate::base::listener::Listener;
use crate::smt::solver_engine::SolverEngine;

/// A listener for resource outs
pub struct ResourceOutListener {
    /// Reference to the SolverEngine
    d_slv: Weak<SolverEngine>,
}

impl ResourceOutListener {
    pub fn new(slv: &Weak<SolverEngine>) -> Self {
        Self {
            d_slv: Weak::clone(slv),
        }
    }
}

impl Listener for ResourceOutListener {
    /// notify method, interupts SolverEngine
    fn notify(&self) {
        if let Some(slv) = self.d_slv.upgrade() {
            slv.interrupt();
        }
    }
}
