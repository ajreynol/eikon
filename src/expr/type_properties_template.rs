// Port of src/expr/type_properties_template.{h,cpp}: the template that
// mkkind.py fills to make type_properties.rs. It is not compiled as it
// stands; build.rs writes the filled template to
// $OUT_DIR/src/expr/type_properties.rs, which src/expr/mod.rs includes.
//
// The functions are in cvc5's namespace `kind`, whose module (`crate::kind`)
// re-exports them. Each is overloaded on `TypeConstant` and `TypeNode`. As
// `kind::toString(tc)` is `tc.toString()`, the overload that takes a
// `TypeConstant` is a method of `TypeConstant`: `tc.getCardinality()`,
// `tc.isWellFounded()`, and `tc.mkGroundTerm(nm)` for
// `mkGroundTerm(NodeManager*, TypeConstant)`. The overload that takes a
// `TypeNode` keeps its name: `kind::getCardinality(&tn)`, which
// `TypeNode::getCardinality` calls, as in cvc5.
//
// cvc5 defines `getCardinality` and `isWellFounded` inline in
// type_properties.h and `mkGroundTerm` in type_properties.cpp; here they are
// in that order.

use crate::expr::kind::TypeConstant::*;
use crate::expr::kind::{Kind, TypeConstant};
use crate::expr::node::Node;
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::util::cardinality::Cardinality;
use crate::util::rational::Rational;
use crate::{AssertArgument, InternalError, Unhandled};

// eikon: cvc5 includes the headers that the kinds files name here; Rust
// names the computers by path.
// clang-format off
${type_properties_includes}
// clang-format on

impl TypeConstant {
  /// Return the cardinality of the type constant represented by the
  /// TypeConstant argument.  This function is auto-generated from Theory
  /// "kinds" files, so includes contributions from each theory regarding
  /// that theory's types.
  pub fn getCardinality(self) -> Cardinality {
    let tc = self;
    match tc {
      // clang-format off
${type_constant_cardinalities}
      // clang-format on
      _ => InternalError!("No cardinality known for type constant {}", tc),
    }
  } /* getCardinality(TypeConstant) */
}

/// Return the cardinality of the type represented by the TypeNode
/// argument.  This function is auto-generated from Theory "kinds"
/// files, so includes contributions from each theory regarding that
/// theory's types.
pub fn getCardinality(typeNode: &TypeNode) -> Cardinality {
  AssertArgument!(!typeNode.isNull(), typeNode);
  let k = typeNode.getKind();
  match k {
    Kind::TYPE_CONSTANT => {
      return (*typeNode.getConst::<TypeConstant>()).getCardinality();
    }
      // clang-format off
${type_cardinalities}
      // clang-format on
    _ => InternalError!(
      "A theory kinds file did not provide a cardinality or cardinality computer for type:\n{}\nof kind {}",
      typeNode.toString(),
      k.toString()
    ),
  }
} /* getCardinality(TypeNode) */

impl TypeConstant {
  pub fn isWellFounded(self) -> bool {
    let tc = self;
    match tc {
      // clang-format off
${type_constant_wellfoundednesses}
      // clang-format on
      _ => InternalError!("No well-foundedness status known for type constant: {}", tc),
    }
  } /* isWellFounded(TypeConstant) */
}

pub fn isWellFounded(typeNode: &TypeNode) -> bool {
  AssertArgument!(!typeNode.isNull(), typeNode);
  let k = typeNode.getKind();
  match k {
    Kind::TYPE_CONSTANT => {
      return (*typeNode.getConst::<TypeConstant>()).isWellFounded();
    }
      // clang-format off
${type_wellfoundednesses}
      // clang-format on
    _ => InternalError!(
      "A theory kinds file did not provide a well-foundedness or well-foundedness computer for type:\n{}\nof kind {}",
      typeNode.toString(),
      k.toString()
    ),
  }
} /* isWellFounded(TypeNode) */

impl TypeConstant {
  pub fn mkGroundTerm(self, nm: &NodeManager) -> Node {
    let tc = self;
    match tc {
      // clang-format off
${type_constant_groundterms}
      // clang-format on
      _ => InternalError!("No ground term known for type constant: {}", tc),
    }
  }
}

pub fn mkGroundTerm(typeNode: &TypeNode) -> Node {
  AssertArgument!(!typeNode.isNull(), typeNode);
  let k = typeNode.getKind();
  match k {
    Kind::TYPE_CONSTANT => {
      return (*typeNode.getConst::<TypeConstant>()).mkGroundTerm(&typeNode.getNodeManager());
    }
      // clang-format off
${type_groundterms}
      // clang-format on
    _ => InternalError!(
      "A theory kinds file did not provide a ground term or ground term computer for type:\n{}\nof kind {}",
      typeNode.toString(),
      k.toString()
    ),
  }
}
