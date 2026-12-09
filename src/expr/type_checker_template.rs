// Port of src/expr/type_checker.h and src/expr/type_checker_template.cpp:
// the template that mkexpr.py fills to make type_checker.rs. It is not
// compiled as it stands; build.rs writes the filled template to
// $OUT_DIR/src/expr/type_checker.rs, which src/expr/mod.rs includes.
//
// Template: ${template_file_path}
//
// Differences forced by Rust:
// - `std::ostream* errOut` is `Option<&mut dyn ostream>`.
// - A `case` of the switch is a match arm; cvc5's fall-through from the
//   variable kinds to one body is an or-pattern.
// - Trace output (`Trace("getType")`) is not ported: eikon has no tracing.

use std::fmt;

use crate::expr::kind::Kind;
use crate::expr::metakind::metakind;
use crate::expr::node::TNode;
use crate::expr::node_manager::NodeManager;
use crate::expr::node_manager_attributes::TypeAttr;
use crate::expr::type_checker_util::*;
use crate::expr::type_node::TypeNode;
use crate::{Assert, Unhandled};
use crate::base::ostream::ostream;

// eikon: cvc5 includes each theory's type checker header here; Rust names
// the type rules by path.
// clang-format off
${typechecker_includes}
// clang-format on

pub struct TypeChecker;

impl TypeChecker {
    /// Precompute type.
    ///
    /// This returns the type of n if it can be determined *without* looking
    /// at the types of its children. For example, the preComputeType rule
    /// for AND may return Boolean type, since AND always has type Boolean
    /// regardless of its children. Returning a type for this method does not
    /// ensure that n is a well-sorted type.
    ///
    /// Notice that by convention, the method preComputeType is not be given
    /// for kinds that have no children. Instead, the method computeType
    /// should be implemented instead.
    ///
    /// @return the type tn (if can be inferred) for n. If TypeNode::null,
    /// then we did not infer the type of n, and will call computeType.
    pub fn preComputeType(nodeManager: &NodeManager, n: &TNode) -> TypeNode {
        let mut typeNode = TypeNode::null();

        // Infer the type
        match n.getKind() {
            Kind::VARIABLE | Kind::SKOLEM | Kind::BOUND_VARIABLE | Kind::INST_CONSTANT | Kind::RAW_SYMBOL => {
                // variable kinds have their type marked as an attribute upon construction
                typeNode = nodeManager.getAttribute(n, TypeAttr);
            }
            Kind::BUILTIN => {
                typeNode = nodeManager.builtinOperatorType();
            }

            // clang-format off
${pretyperules}
            // clang-format on

            _ => {
                // not handled
            }
        }
        typeNode
    }

    /// Compute type.
    ///
    /// Return the type of n. This method can assume that the types of the
    /// children of n are available (via Node::getType()).
    ///
    /// @param nodeManager The current node manager
    /// @param n The node to type check
    /// @param check If this is true, we ensure that n is a well-formed term.
    /// If it is not, then we return TypeNode::null and write an error message
    /// on errOut (if provided)
    /// @param errOut (if non-null) an output stream to write error
    /// information to. Note that a user of this method may wish to provide a
    /// null stream for performance reasons, in the case we are internally
    /// constructing a node for the purposes of checking whether it is
    /// well-typed, but do not care about reporting an error message.
    /// @return the type tn for n, or TypeNode::null if we determined that n
    /// is not well-sorted.
    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: Option<bool>,
        errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        let check = check.unwrap_or(false);
        let typeNode;

        // Infer the type
        match n.getKind() {
            // clang-format off
${typerules}
            // clang-format on

            _ => {
                Unhandled!(" {}", n.getKind().toString());
            }
        }

        typeNode
    }

    pub fn computeIsConst(nodeManager: &NodeManager, n: &TNode) -> bool {
        Assert!(
            n.getMetaKind() == metakind::OPERATOR
                || n.getMetaKind() == metakind::PARAMETERIZED
                || n.getMetaKind() == metakind::NULLARY_OPERATOR
        );

        match n.getKind() {
            // clang-format off
${construles}
            // clang-format on

            _ => {}
        }

        false
    }
}
