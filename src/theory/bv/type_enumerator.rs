//! Port of src/theory/bv/type_enumerator.h.
//!
//! An enumerator for bitvectors.

use std::rc::Rc;

use crate::expr::node::Node;
use crate::expr::type_node::TypeNode;
use crate::theory::bv::utils;
use crate::theory::type_enumerator::{
    NoMoreValuesException, TypeEnumeratorInterface, TypeEnumeratorInterface_data,
    TypeEnumeratorProperties,
};
use crate::throw;
use crate::util::integer::Integer;

#[derive(Clone)]
pub struct BitVectorEnumerator {
    base: TypeEnumeratorInterface_data,
    d_size: usize,
    d_bits: Integer,
}

impl BitVectorEnumerator {
    pub fn new(
        r#type: &TypeNode,
        _tep: Option<&Rc<TypeEnumeratorProperties>>,
    ) -> BitVectorEnumerator {
        BitVectorEnumerator {
            base: TypeEnumeratorInterface_data::new(r#type),
            d_size: r#type.getBitVectorSize() as usize,
            d_bits: Integer::from(0),
        }
    }
}

impl TypeEnumeratorInterface for BitVectorEnumerator {
    fn TypeEnumeratorInterface_data(&self) -> &TypeEnumeratorInterface_data {
        &self.base
    }

    fn star(&mut self) -> Node {
        if self.d_bits != self.d_bits.modByPow2(self.d_size as u32) {
            throw!(NoMoreValuesException::new(&self.getType()));
        }
        utils::mkConst(
            &self.getType().getNodeManager(),
            self.d_size as u32,
            self.d_bits.clone(),
        )
    }

    fn inc(&mut self) -> &mut dyn TypeEnumeratorInterface {
        self.d_bits += Integer::from(1);
        self
    }

    fn isFinished(&mut self) -> bool {
        self.d_bits != self.d_bits.modByPow2(self.d_size as u32)
    }
}
