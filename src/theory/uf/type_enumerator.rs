//! Port of src/theory/uf/type_enumerator.{h,cpp}.
//!
//! Enumerator for uninterpreted sorts and functions.

use std::rc::Rc;

use crate::expr::function_array_const::FunctionArrayConst;
use crate::expr::kind::Kind;
use crate::expr::node::Node;
use crate::expr::type_node::TypeNode;
use crate::theory::type_enumerator::{
    NoMoreValuesException, TypeEnumerator, TypeEnumeratorInterface, TypeEnumeratorInterface_data,
    TypeEnumeratorProperties,
};
use crate::theory::uf::FunctionConst;
use crate::{Assert, throw};

/// FunctionEnumerator
/// This enumerates function values, based on the enumerator for the
/// array type corresponding to the given function type.
#[derive(Clone)]
pub struct FunctionEnumerator {
    base: TypeEnumeratorInterface_data,
    /// Enumerates arrays, which we convert to functions.
    d_arrayEnum: TypeEnumerator,
}

impl FunctionEnumerator {
    pub fn new(
        r#type: &TypeNode,
        tep: Option<&Rc<TypeEnumeratorProperties>>,
    ) -> FunctionEnumerator {
        let this = FunctionEnumerator {
            base: TypeEnumeratorInterface_data::new(r#type),
            d_arrayEnum: TypeEnumerator::new(
                &FunctionConst::getArrayTypeForFunctionType(r#type),
                tep,
            ),
        };
        Assert!(r#type.getKind() == Kind::FUNCTION_TYPE);
        this
    }
}

impl TypeEnumeratorInterface for FunctionEnumerator {
    fn TypeEnumeratorInterface_data(&self) -> &TypeEnumeratorInterface_data {
        &self.base
    }

    /// Get the current term of the enumerator.
    fn star(&mut self) -> Node {
        if self.isFinished() {
            throw!(NoMoreValuesException::new(&self.getType()));
        }
        let a = self.d_arrayEnum.star();
        a.getNodeManager()
            .mkConst(&FunctionArrayConst::new(&self.getType(), &a))
    }

    /// Increment the enumerator.
    fn inc(&mut self) -> &mut dyn TypeEnumeratorInterface {
        self.d_arrayEnum.inc();
        self
    }

    /// is the enumerator finished?
    fn isFinished(&mut self) -> bool {
        self.d_arrayEnum.isFinished()
    }
}
