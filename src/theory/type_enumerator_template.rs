// Port of src/theory/type_enumerator_template.cpp: the template that
// mktheorytraits.py fills to make type_enumerator.rs. It is not compiled as
// it stands; build.rs writes the filled template to
// $OUT_DIR/src/theory/type_enumerator.rs, which src/theory/type_enumerator.rs
// includes, so it sees that file's imports.
//
// eikon: cvc5 includes the headers that the kinds files name here; Rust
// names the enumerators by path. cvc5's `Unreachable();` after each switch
// is left out: every case returns or stops.
// clang-format off
${type_enumerator_includes}
// clang-format on

// The generated code keeps the `return` in each case of cvc5's.
#[allow(clippy::needless_return)]
impl TypeEnumerator {
  fn mkTypeEnumerator(
    r#type: &TypeNode,
    tep: Option<&Rc<TypeEnumeratorProperties>>,
  ) -> Box<dyn TypeEnumeratorInterface> {
    use crate::expr::kind::TypeConstant::*;
    use crate::expr::kind::{Kind, TypeConstant};
    match r#type.getKind() {
      Kind::TYPE_CONSTANT => {
        let tc = *r#type.getConst::<TypeConstant>();
        match tc {
        // clang-format off
${mk_type_enumerator_type_constant_cases}
          // clang-format on
          _ => crate::Unhandled!("No type enumerator for type `{}'", r#type.toString()),
        }
      }
      // clang-format off
${mk_type_enumerator_cases}
      // clang-format on
      _ => crate::Unhandled!("No type enumerator for type `{}'", r#type.toString()),
    }
  }
}
