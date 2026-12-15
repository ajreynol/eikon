//! Port of src/theory/arith/linear/constraint_forward.h.
//!
//! Forward declarations of the Constraint and ConstraintDatabase classes.
//! This is the type a pointer to a constraint has: a `ConstraintP`.
//!
//! eikon: a constraint is owned by the ValueCollection that holds it in its
//! variable's map in the ConstraintDatabase, in an `Rc`; everything else
//! points to it with a `Weak` (docs/porting.md, "Mutual references").
//! `ConstraintP` is that pointer: `Option<Weak<Constraint>>`, null being
//! `None`, which compares and hashes by address as a C++ pointer does, and
//! `get()` follows. `ConstraintCP`, the pointer to a `const` constraint, is
//! the same type, as constraints change only through cells. A
//! `RationalVectorCP` or `RationalVectorP` parameter, which the callee
//! reads or fills and does not keep, is an `Option<&RationalVector>` or
//! `Option<&mut RationalVector>`, the sentinel being `None`; the copy that a
//! ConstraintRule keeps is an `Option<Rc<RationalVector>>`.

use std::fmt;
use std::hash::{Hash, Hasher};
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::theory::arith::linear::constraint::Constraint;
use crate::util::rational::Rational;

/// `Constraint*`
#[derive(Clone, Default)]
pub struct ConstraintP(Option<Weak<Constraint>>);

impl ConstraintP {
    /// A pointer to `c`.
    pub fn new(c: &Rc<Constraint>) -> ConstraintP {
        ConstraintP(Some(Rc::downgrade(c)))
    }

    /// `c == NullConstraint`
    pub fn isNull(&self) -> bool {
        self.0.is_none()
    }

    /// `*c`: the constraint pointed to, which must exist.
    #[track_caller]
    pub fn get(&self) -> Rc<Constraint> {
        self.0.as_ref().expect("NullConstraint dereferenced").get()
    }

    /// The address, for comparing and hashing.
    pub fn as_ptr(&self) -> *const Constraint {
        match &self.0 {
            None => std::ptr::null(),
            Some(w) => w.as_ptr(),
        }
    }
}

impl PartialEq for ConstraintP {
    fn eq(&self, other: &ConstraintP) -> bool {
        std::ptr::eq(self.as_ptr(), other.as_ptr())
    }
}

impl Eq for ConstraintP {}

impl Hash for ConstraintP {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_ptr().hash(state);
    }
}

impl fmt::Debug for ConstraintP {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:p}", self.as_ptr())
    }
}

/// `const Constraint*`
pub type ConstraintCP = ConstraintP;

pub const NullConstraint: ConstraintP = ConstraintP(None);

pub type ConstraintCPVec = Vec<ConstraintCP>;

pub type RationalVector = Vec<Rational>;
