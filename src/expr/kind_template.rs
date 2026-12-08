// Port of src/expr/kind_template.{h,cpp}: the template that mkkind.py fills
// to make kind.rs. It is not compiled as it stands; build.rs writes the filled
// template to $OUT_DIR/src/expr/kind.rs, which src/expr/mod.rs includes.
//
// `std::ostream& operator<<(std::ostream&, Kind)` prints through
// printer/printer, which is not yet ported. Until it is, `Display` writes the
// kind's name (`toString`), which only error messages use.

use crate::base::exception::IllegalArgumentException;
#[allow(unused_imports)]
use crate::theory::theory_id::*;
use crate::{function_name, throw};

/// `enum class Kind_t`
#[repr(i32)]
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Kind_t {
  /// undefined
  UNDEFINED_KIND = -1,
  /// Null kind
  NULL_EXPR,
${kind_decls}  /// marks the upper-bound of this enumeration
  LAST_KIND,
}

/// import Kind into the "cvc5" namespace but keep the individual kind
/// constants under kind::
pub type Kind = Kind_t;

impl Kind_t {
  /// Converts an kind to a string. Note: This function is also used in
  /// `safe_print()`.
  ///
  /// @param k The kind
  /// @return The name of the kind
  pub fn toString(self) -> &'static str {
    match self {
    /* special cases */
    Kind::UNDEFINED_KIND => "UNDEFINED_KIND",
    Kind::NULL_EXPR => "NULL",
${kind_printers}
    Kind::LAST_KIND => "LAST_KIND",
    }
  }

  /// eikon: `Kind(i)`, the kind whose value is `i`, from -1
  /// (`UNDEFINED_KIND`) to `LAST_KIND`.
  pub fn new(i: i32) -> Kind {
    static kinds: &[Kind] = &[
      Kind::UNDEFINED_KIND,
      Kind::NULL_EXPR,
${kind_values}      Kind::LAST_KIND,
    ];
    kinds[(i + 1) as usize]
  }
}

/// Returns true if the given kind is associative. This is used by ExprManager
/// to decide whether it's safe to modify big expressions by changing the
/// grouping of the arguments.
/* TODO: This could be generated. */
pub fn isAssociative(k: Kind) -> bool {
  matches!(k, Kind::AND | Kind::OR | Kind::MULT | Kind::ADD)
}

pub fn kindToString(k: Kind) -> String {
  k.toString().to_string()
}

impl std::fmt::Display for Kind {
  /// `std::ostream& operator<<(std::ostream& out, Kind k)`
  ///
  /// eikon: until printer/printer is ported, the kind's name (above).
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    f.write_str(self.toString())
  }
}

/// Return true if k is a closure kind.
///
/// eikon: not `SET_COMPREHENSION` or `MATCH_BIND_CASE`, which safe mode
/// excludes.
pub fn isClosureKind(k: Kind) -> bool {
  matches!(k, Kind::LAMBDA | Kind::EXISTS | Kind::FORALL | Kind::WITNESS)
}

/// `struct KindHashFunction`
pub struct KindHashFunction;

impl KindHashFunction {
  pub fn hash(k: &Kind) -> usize {
    *k as i32 as usize
  }
}

/// The enumeration for the built-in atomic types.
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum TypeConstant {
${type_constant_list}  LAST_TYPE,
}

pub use self::TypeConstant::*;

/// We hash the constants with their values.
pub struct TypeConstantHashFunction;

impl TypeConstantHashFunction {
  pub fn hash(tc: &TypeConstant) -> usize {
    *tc as usize
  }
}

impl TypeConstant {
  /// `const char* toString(TypeConstant tc)`
  pub fn toString(self) -> &'static str {
    #[allow(unreachable_patterns)]
    match self {
${type_constant_descriptions}
        _ => "UNKNOWN_TYPE_CONSTANT",
    }
  }
}

impl std::fmt::Display for TypeConstant {
  /// `std::ostream& operator<<(std::ostream& out, TypeConstant typeConstant)`
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    f.write_str(self.toString())
  }
}

/// `theory::kindToTheoryId`
pub fn kindToTheoryId(k: Kind) -> TheoryId {
  match k {
    Kind::UNDEFINED_KIND | Kind::NULL_EXPR => {}
${kind_to_theory_id}
    Kind::LAST_KIND => {}
  }
  throw!(IllegalArgumentException::new("", "k", function_name!(), Some("bad kind")))
}

/// `theory::typeConstantToTheoryId`
pub fn typeConstantToTheoryId(typeConstant: TypeConstant) -> TheoryId {
  match typeConstant {
${type_constant_to_theory_id}
    LAST_TYPE => {}
  }
  throw!(IllegalArgumentException::new(
    "",
    "k",
    function_name!(),
    Some("bad type constant")
  ))
}
