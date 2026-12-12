//! Port of src/proof/proof_set.h: a context-dependent set of proofs, which
//! keeps the proofs it allocates alive in a context.
//!
//! cvc5's `allocateProof(Args&&... args)` forwards its arguments to T's
//! constructor, between the environment and the name it makes. Here the
//! caller passes that constructor as a closure, which allocateProof calls
//! with the environment and the name (docs/porting.md, "Conventions").

use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::context::cdlist::CDList;
use crate::context::context::Context;
use crate::smt::env::Env;

/// A (context-dependent) set of proofs, which is used for memory
/// management purposes.
pub struct CDProofSet<T: 'static> {
    /// Reference to env
    d_env: Weak<Env>,
    /// A context-dependent list of lazy proofs.
    d_proofs: CDList<Rc<T>>,
    /// The name prefix of the lazy proofs
    d_namePrefix: String,
}

impl<T: 'static> CDProofSet<T> {
    pub fn new(env: &Rc<Env>, c: &Context, namePrefix: Option<&str>) -> Self {
        Self {
            d_env: Rc::downgrade(env),
            d_proofs: CDList::new(c, None, None),
            d_namePrefix: namePrefix.unwrap_or("Proof").to_owned(),
        }
    }

    /// Allocate a new proof.
    ///
    /// This returns a fresh proof object that remains alive in the context
    /// given to this class. Internally, this adds a new proof of type T to a
    /// context-dependent list of proofs, made by `make` from the environment
    /// and a name, which is the namePrefix with an appended index.
    pub fn allocateProof(&self, make: impl FnOnce(&Rc<Env>, &str) -> T) -> Rc<T> {
        let name = format!("{}_{}", self.d_namePrefix, self.d_proofs.size());
        self.d_proofs
            .emplace_back(Rc::new(make(&self.d_env.get(), &name)));
        self.d_proofs.back().clone()
    }
}
