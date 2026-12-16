// Port of src/options/options_template.{h,cpp}: the template that
// mkoptions.py fills to make options.rs. It is not compiled as it stands;
// build.rs writes the filled template to $OUT_DIR/src/options/options.rs,
// which src/options/mod.rs includes.
//
// Global (command-line, set-option, ...) parameters for SMT.
//
// eikon: each reference member that cvc5 binds to a holder
// (`const options::HolderARITH& arith;`) is an accessor (`arith()`), since a
// Rust struct cannot hold a reference to its own field (docs/porting.md). The
// holders need no forward declarations. There is no `d_handler`:
// `handler()` makes an OptionsHandler that borrows the options while it is
// used, where cvc5's Options owns one that points back to it
// (docs/porting.md, "Mutual references").

use crate::options;
use crate::options::options_handler::OptionsHandler;

pub struct Options {
${holder_mem_decls}$
}

impl Default for Options {
  /// `Options()`
  fn default() -> Self {
    // CVC5_SAFE_MODE: eikon is a safe build. cvc5 sets --safe-mode, an
    // expert option, to safe here; eikon has no expert option, and its code
    // is that of safe mode (docs/porting.md, "Safe mode decides the scope").
    Options {
${holder_mem_inits}$
    }
  }
}

impl Options {
  // Options cannot be copied or assigned (`Options(const Options&)` and
  // `operator=` are deleted), as they are given an explicit list of
  // Listeners to respond to: Options is not `Clone`.

${holder_ref_decls}$

  /// `options::OptionsHandler& handler() const`: a handler of these options,
  /// which borrows them while it is used.
  pub fn handler(&mut self) -> OptionsHandler<'_> {
    OptionsHandler::new(self)
  }

${write_functions}$

  /// Copies the value of the options stored in OptionsHolder into the current
  /// Options object.
  ///
  /// eikon: cvc5 copies only `if (this != &options)`; Rust's borrows make
  /// `self` and `options` different objects.
  pub fn copyValues(&mut self, options: &Options) {
${holder_mem_copy}$
  }
}
