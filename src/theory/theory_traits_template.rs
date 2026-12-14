// Port of src/theory/theory_traits_template.h: the template that
// mktheorytraits.py fills to make theory_traits.rs. It is not compiled as it
// stands; build.rs writes the filled template to
// $OUT_DIR/src/theory/theory_traits.rs, which src/theory/theory_traits.rs
// includes, so it sees that file's imports.
//
// eikon: cvc5 includes the headers that the kinds files name here; Rust
// names the theory classes by path. `TheoryTraits<theoryId>` takes the
// theory's integer as a const generic, as `RewriteAttibute` does, and each
// specialization is an inherent impl whose `static const bool`s are
// associated constants. `rewriter_class`, which nothing reads, is a comment
// like `theory_class`: an inherent impl has no associated types.
// clang-format off
${theory_includes}
// clang-format on

pub struct TheoryTraits<const THEORY_ID: u32>;

// clang-format off
${theory_traits}
// clang-format on

pub struct TheoryConstructor;

// The generated code keeps the `return` in each case of cvc5's.
#[allow(clippy::needless_return)]
impl TheoryConstructor {
  pub fn addTheory(engine: &Rc<TheoryEngine>, id: TheoryId) {
    match id {
      // clang-format off
${theory_constructors}
        // clang-format on
      _ => crate::Unhandled!("{}", id),
    }
  }
} /* struct cvc5::internal::theory::TheoryConstructor */
