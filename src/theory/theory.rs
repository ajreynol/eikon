//! Port of src/theory/theory.{h,cpp}: the static functions theoryOf, for types
//! and for terms (`theoryOf_node`), `isLeafOf`, and theory check efforts.
//!
//! Not yet ported: the rest of Theory, which waits for the environment and
//! theory engine. The optional owner of uninterpreted sorts defaults to
//! THEORY_UF, and the optional mode to THEORY_OF_TYPE_BASED.

use crate::expr::kind::{Kind, TypeConstant, kindToTheoryId, typeConstantToTheoryId};
use crate::expr::node::TNode;
use crate::expr::type_node::TypeNode;
use crate::options::TheoryOfMode;
use crate::theory::theory_id::*;

pub struct Theory;

/// The efforts a theory proxy requests during SAT search.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u16)]
pub enum Effort {
    EFFORT_STANDARD = 50,
    EFFORT_FULL = 100,
}

impl Theory {
    /// Return the ID of the theory responsible for the given type.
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

    /// Returns the ID of the theory responsible for the given node.
    ///
    /// Note this method does not take into account "Boolean term skolem".
    /// Boolean term skolems always belong to THEORY_UF. This case is handled in
    /// Env::theoryOf.
    ///
    /// @param node The node in question.
    /// @param mode The theoryof mode, which impacts which theory owns e.g.
    /// variables.
    /// @param usortOwner The theory that owns uninterpreted sorts.
    /// @return The theory that owns node.
    pub fn theoryOf_node(
        node: &TNode,
        mode: Option<TheoryOfMode>,
        usortOwner: Option<TheoryId>,
    ) -> TheoryId {
        match mode.unwrap_or(TheoryOfMode::THEORY_OF_TYPE_BASED) {
            TheoryOfMode::THEORY_OF_TYPE_BASED => {
                // Constants, variables, 0-ary constructors
                if node.isVar() {
                    Self::theoryOf(&node.getType(None), usortOwner)
                } else if node.getKind() == Kind::EQUAL {
                    // Equality is owned by the theory that owns the domain
                    Self::theoryOf(&node[0].getType(None), usortOwner)
                } else {
                    // Regular nodes are owned by the kind. Notice that constants are a
                    // special case here, where the theory of the kind of a constant
                    // always coincides with the type of that constant.
                    kindToTheoryId(node.getKind())
                }
            }
            TheoryOfMode::THEORY_OF_TERM_BASED => {
                // Variables
                if node.isVar() {
                    if Self::theoryOf(&node.getType(None), usortOwner) != THEORY_BOOL {
                        // We treat the variables as uninterpreted
                        THEORY_UF
                    } else {
                        // Other Boolean variables are Bool
                        THEORY_BOOL
                    }
                } else if node.getKind() == Kind::EQUAL {
                    // Equality
                    let l = &node[0];
                    let r = &node[1];
                    let ltype = l.getType(None);
                    let rtype = r.getType(None);
                    // If the types are different, we must assign based on type due
                    // to handling subtypes (limited to arithmetic). Also, if we are
                    // a Boolean equality, we must assign THEORY_BOOL.
                    if ltype != rtype || ltype.isBoolean() {
                        return Self::theoryOf(&ltype, usortOwner);
                    }
                    // If both sides belong to the same theory the choice is easy
                    let T1 = Self::theoryOf_node(l, mode, usortOwner);
                    let T2 = Self::theoryOf_node(r, mode, usortOwner);
                    if T1 == T2 {
                        return T1;
                    }
                    let T3 = Self::theoryOf(&ltype, usortOwner);
                    // This is a case of
                    // * x*y = f(z) -> UF
                    // * x = c      -> UF
                    // * f(x) = read(a, y) -> either UF or ARRAY
                    // at least one of the theories has to be parametric, i.e. theory
                    // of the type is different from the theory of the term
                    if T1 == T3 {
                        T2
                    } else if T2 == T3 || T1 < T2 {
                        // If both are parametric, we take the smaller one (arbitrary)
                        T1
                    } else {
                        T2
                    }
                } else {
                    // Regular nodes are owned by the kind, which includes constants as a
                    // special case.
                    kindToTheoryId(node.getKind())
                }
            }
        }
    }

    /// Checks if the node is a leaf node of a theory.
    pub fn isLeafOf(node: &TNode, theoryId: TheoryId, mode: Option<TheoryOfMode>) -> bool {
        // variables have 0 children thus theoryOf is not impacted by whether
        // node is a Boolean term skolem.
        node.getNumChildren() == 0 || Self::theoryOf_node(node, mode, None) != theoryId
    }
}
