//! Port of src/theory/bv/theory_bv_utils.{h,cpp}.
//!
//! Util functions for theory BV.
//!
//! eikon: cvc5's namespace `bv::utils` is the module `utils` here, which
//! `crate::theory::bv` re-exports.
//!
//! Not yet ported: all but `mkConst`, which the bit-vector enumerator uses.
//! Of the overloads of `mkConst`, the two that take a size and a value are
//! one function, generic over the value, as `BitVector::new` is.

pub mod utils {
    use crate::expr::node::Node;
    use crate::expr::node_manager::NodeManager;
    use crate::util::bitvector::BitVector;
    use crate::util::integer::Integer;

    /// Create bit-vector constant of given size and value.
    pub fn mkConst(nm: &NodeManager, size: u32, value: impl Into<Integer>) -> Node {
        nm.mkConst(&BitVector::new(size, value))
    }
}
