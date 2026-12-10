//! Port of src/theory/theory.h: the static theoryOf(TypeNode) function.
//!
//! Not yet ported: the rest of Theory and theory.cpp, which wait for the
//! environment and theory engine. The term overload waits too. The type
//! overload's optional uninterpreted-sort owner defaults to THEORY_UF.

use crate::expr::kind::{Kind, TypeConstant, kindToTheoryId, typeConstantToTheoryId};
use crate::expr::type_node::TypeNode;
use crate::theory::theory_id::*;

pub struct Theory;

impl Theory {
    pub fn theoryOf(typeNode: &TypeNode, usortOwner: Option<TheoryId>) -> TheoryId {
        let id = if typeNode.getKind() == Kind::TYPE_CONSTANT {
            typeConstantToTheoryId(*typeNode.getConst::<TypeConstant>())
        } else {
            kindToTheoryId(typeNode.getKind())
        };
        if id == THEORY_BUILTIN {
            usortOwner.unwrap_or(THEORY_UF)
        } else {
            id
        }
    }
}
