//! Port of src/theory/datatypes/project_op.{h,cpp}.
//!
//! A class for project operators.

use std::fmt;

/// class for projection operators
///
/// `operator==` compares the indices.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ProjectOp {
    d_indices: Vec<u32>,
}

impl ProjectOp {
    pub fn new(indices: Vec<u32>) -> ProjectOp {
        ProjectOp { d_indices: indices }
    }

    /// return the indices of the projection
    pub fn getIndices(&self) -> &Vec<u32> {
        &self.d_indices
    }
}

impl fmt::Display for ProjectOp {
    /// `std::ostream& operator<<(std::ostream& out, const ProjectOp& op)`
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        // should only be used for debugging, not in the smt2 printer.
        let indices = self.getIndices();
        if indices.is_empty() {
            write!(out, "ProjectOp")?;
        } else {
            write!(out, "(ProjectOp ")?;
            for index in self.getIndices() {
                write!(out, " {}", index)?;
            }
            write!(out, ")")?;
        }
        Ok(())
    }
}

/// Hash function for the ProjectOpHashFunction objects.
pub struct ProjectOpHashFunction;

impl ProjectOpHashFunction {
    pub fn hash(op: &ProjectOp) -> usize {
        // we expect most tuples to have length < 10.
        // Therefore we can implement a simple hash function
        let mut hash: usize = 0;
        for &index in op.getIndices() {
            hash = hash.wrapping_mul(10).wrapping_add(index as usize);
        }
        hash
    }
}
