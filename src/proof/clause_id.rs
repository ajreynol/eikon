//! Port of src/proof/clause_id.h.

/// An identifier shared between the SAT solver and the resolution proof.
pub type ClauseId = u32;

/// The empty clause.
pub const ClauseIdEmpty: ClauseId = ClauseId::MAX;
/// Adding the clause was a no-op.
pub const ClauseIdUndef: ClauseId = ClauseId::MAX - 1;
/// Adding the clause failed.
pub const ClauseIdError: ClauseId = ClauseId::MAX - 2;
