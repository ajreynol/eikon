//! Port of src/theory/booleans/type_enumerator.h.
//!
//! An enumerator for Booleans.

use std::rc::Rc;

use crate::expr::kind::{Kind, TypeConstant};
use crate::expr::node::Node;
use crate::expr::type_node::TypeNode;
use crate::theory::type_enumerator::{
    NoMoreValuesException, TypeEnumeratorInterface, TypeEnumeratorInterface_data,
    TypeEnumeratorProperties,
};
use crate::{Assert, throw};

/// eikon: the type of `d_value`, an anonymous `enum` in cvc5.
#[derive(Clone, Copy, PartialEq, Eq)]
enum BooleanEnumerator_value {
    FALSE,
    TRUE,
    DONE,
}

#[derive(Clone)]
pub struct BooleanEnumerator {
    base: TypeEnumeratorInterface_data,
    d_value: BooleanEnumerator_value,
}

impl BooleanEnumerator {
    pub fn new(
        r#type: &TypeNode,
        _tep: Option<&Rc<TypeEnumeratorProperties>>,
    ) -> BooleanEnumerator {
        Assert!(
            r#type.getKind() == Kind::TYPE_CONSTANT
                && *r#type.getConst::<TypeConstant>() == TypeConstant::BOOLEAN_TYPE
        );
        BooleanEnumerator {
            base: TypeEnumeratorInterface_data::new(r#type),
            d_value: BooleanEnumerator_value::FALSE,
        }
    }
}

impl TypeEnumeratorInterface for BooleanEnumerator {
    fn TypeEnumeratorInterface_data(&self) -> &TypeEnumeratorInterface_data {
        &self.base
    }

    fn star(&mut self) -> Node {
        match self.d_value {
            BooleanEnumerator_value::FALSE => self.getType().getNodeManager().mkConst(&false),
            BooleanEnumerator_value::TRUE => self.getType().getNodeManager().mkConst(&true),
            _ => throw!(NoMoreValuesException::new(&self.getType())),
        }
    }

    fn inc(&mut self) -> &mut dyn TypeEnumeratorInterface {
        // sequence is FALSE, TRUE
        if self.d_value == BooleanEnumerator_value::FALSE {
            self.d_value = BooleanEnumerator_value::TRUE;
        } else {
            self.d_value = BooleanEnumerator_value::DONE;
        }
        self
    }

    fn isFinished(&mut self) -> bool {
        self.d_value == BooleanEnumerator_value::DONE
    }
}
