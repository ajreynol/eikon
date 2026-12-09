// Port of src/options/module_template.{h,cpp}: the template that mkoptions.py
// fills for each <module>_options.toml configuration file, to make
// <module>_options.rs. It is not compiled as it stands; build.rs writes the
// filled template to $OUT_DIR/src/options/<module>_options.rs, which
// src/options/mod.rs includes.
//
// Contains code for handling command-line options.
//
// eikon: the header (the long names, the modes and the holder) comes first,
// then the source (each mode's `operator<<` and `stringTo<mode>`). A
// switch's `default: Unreachable();` is left out, as a `match` on a mode
// names all its values. `std::cerr << ...; std::exit(1);` is
// `eprint!(...); std::process::exit(1);`.

#[allow(unused_imports)]
use std::fmt;

#[allow(unused_imports)]
use crate::options::option_exception::OptionException;
#[allow(unused_imports)]
use crate::throw;

${includes}$

pub mod ${id}$ {
  pub mod longName {
    ${long_name_decl}$
  }
}

${modes_decl}$

/// `DO_SEMANTIC_CHECKS_BY_DEFAULT`: false in a muzzled or competition build,
/// which eikon, a safe build, is not.
#[allow(dead_code)]
const DO_SEMANTIC_CHECKS_BY_DEFAULT: bool = true;

#[derive(Clone, Debug)]
pub struct Holder${id_cap}$ {
  ${holder_decl}$
}

impl Default for Holder${id_cap}$ {
  fn default() -> Self {
    Holder${id_cap}$ {
      ${holder_init}$
    }
  }
}

${modes_impl}$
