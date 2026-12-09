// Port of src/options/options_public.h and src/options/options_public_template.cpp:
// the template that mkoptions.py fills to make options_public.rs. It is not
// compiled as it stands; build.rs writes the filled template to
// $OUT_DIR/src/options/options_public.rs, which src/options/mod.rs includes.
//
// Implements a basic options API intended to be used by the external API:
// - list option names (`getNames()`)
// - get option value by name (`get()`)
// - set option value by name (`set()`)
// - get more detailed option information (`getInfo()`)
//
// eikon: the header (`OptionInfo`) comes first, then the source.
// `OptionInfo`'s nested types sit beside it (`Category`, `VoidInfo`,
// `ValueInfo`, `NumberInfo`, `ModeInfo`), and its `std::variant` is
// `ValueInfoVariant`, whose variants are named for their types
// (`NumberInfo_i64` for `NumberInfo<int64_t>`). `NAME_TO_ENUM` is a
// `HashMap` made on first use. `handlers::handleOption<T>`, a template that
// cvc5 specializes for each type it handles, is a function generic over the
// trait `HandleOption`, which those types implement, so that a type it does
// not handle is a compile error, as cvc5's primary template makes it.
// `std::numeric_limits<T>::is_signed` is the trait `numeric_limits`. The
// option modules are glob imports, as the headers they replace declare
// everything; the `Trace("options")` statements are not ported (eikon is not
// a tracing build). The `throw` after `get`'s switch, and the empty
// `OptionInfo` returned after `getInfo`'s, are left out: a `match` names
// every option, and `get`'s ends in the one for the options it cannot get.
//
// Not ported, as safe mode reaches them only through expert options that it
// refuses to set and that nothing sets internally (docs/porting.md, "Safe
// mode decides the scope"): `handleOption<double>` (all of the double
// options are expert), and `handleOption` of `ManagedIn`, `ManagedErr` and
// `ManagedOut`, which open files (src/options/managed_streams.rs). The cases
// of `set` that would call them, or the handlers left out of
// options_handler.rs, are `Unreachable!`.

#[allow(unused_imports)]
use std::collections::HashMap;
use std::fmt;
use std::sync::LazyLock;

#[allow(unused_imports)]
use crate::base::ostream::stringstream;
#[allow(unused_imports)]
use crate::base::std_string;
#[allow(unused_imports)]
use crate::options::io_utils;
use crate::options::options_handler::OptionsHandler;
#[allow(unused_imports)]
use crate::options::*;
#[allow(unused_imports)]
use crate::{Language, OptionException, Options, Unreachable, stream, throw};

/// Get a (sorted) list of all option names that are available.
pub fn getNames() -> Vec<String> {
  [
    ${getnames_impl}$
  ]
  .iter()
  .map(|s| s.to_string())
  .collect()
}

/// Represents information we can provide about a particular option. It contains
/// its name and aliases, the current value and the default value as well as
/// type-specific information like its range (if it is a number) or the choices
/// (if it is a mode option).
#[derive(Clone, Debug, PartialEq)]
pub struct OptionInfo {
  /// The option name
  pub name: String,
  /// The option name aliases
  pub aliases: Vec<String>,
  /// The features this option does not support
  pub noSupports: Vec<String>,
  /// Whether the option was explicitly set by the user
  pub setByUser: bool,
  /// The category of this option
  pub category: Category,
  /// A variant over all possible option value information
  pub valueInfo: ValueInfoVariant,
}

/// `OptionInfo::Category`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Category {
  COMMON,
  EXPERT,
  REGULAR,
  UNDOCUMENTED,
}

/// `OptionInfo::VoidInfo`: No information about the options value
#[derive(Clone, Debug, PartialEq)]
pub struct VoidInfo {}

/// `OptionInfo::ValueInfo<T>`: Default value and current value
#[derive(Clone, Debug, PartialEq)]
pub struct ValueInfo<T> {
  pub defaultValue: T,
  pub currentValue: T,
}

/// `OptionInfo::NumberInfo<T>`: Default value, current value, minimum and
/// maximum of a numeric value
#[derive(Clone, Debug, PartialEq)]
pub struct NumberInfo<T> {
  pub defaultValue: T,
  pub currentValue: T,
  pub minimum: Option<T>,
  pub maximum: Option<T>,
}

/// `OptionInfo::ModeInfo`: Default value, current value and choices of a mode
/// option
#[derive(Clone, Debug, PartialEq)]
pub struct ModeInfo {
  pub defaultValue: String,
  pub currentValue: String,
  pub modes: Vec<String>,
}

impl ModeInfo {
  /// `template <typename T> ModeInfo(const std::string& def, T cur,
  /// const std::vector<std::string>& m)`
  pub fn new(def: &str, cur: impl fmt::Display, m: &[&str]) -> ModeInfo {
    let mut ss = stringstream::new();
    stream!(&mut ss, cur);
    ModeInfo {
      defaultValue: def.to_string(),
      currentValue: ss.str(),
      modes: m.iter().map(|s| s.to_string()).collect(),
    }
  }
}

/// The `std::variant` of `OptionInfo::valueInfo`.
#[derive(Clone, Debug, PartialEq)]
pub enum ValueInfoVariant {
  VoidInfo(VoidInfo),
  ValueInfo_bool(ValueInfo<bool>),
  ValueInfo_String(ValueInfo<String>),
  NumberInfo_i64(NumberInfo<i64>),
  NumberInfo_u64(NumberInfo<u64>),
  NumberInfo_f64(NumberInfo<f64>),
  ModeInfo(ModeInfo),
}

// The enum of the options and the map from their names to it.
${option_enum_and_table}$

// Contains the default option handlers (i.e. parsers)
pub mod handlers {
  use super::*;
  use crate::base::exception::{catch, rethrow};
  use crate::base::stdexcept;

  /// What `parseNumber` reads of `std::numeric_limits<T>`.
  pub trait numeric_limits {
    const is_signed: bool;
  }

  impl numeric_limits for i64 {
    const is_signed: bool = true;
  }

  impl numeric_limits for u64 {
    const is_signed: bool = false;
  }

  /// Utility function for handling numeric options. Takes care of checking for
  /// unsignedness, parsing and handling parsing exceptions. Expects `conv` to be
  /// a conversion function like `std::stod`, accepting a `std::string` and a
  /// `size_t*`. The argument `type` is only used to generate proper error
  /// messages and should be the string representation of `T`. If `T` is
  /// unsigned, checks that `optionarg` contains no minus. Then `conv` is called
  /// and the error conditions are handled: `conv` may throw an exception or
  /// `pos` may be smaller than the size of `optionarg`, indicating that not the
  /// entirety of `optionarg` was parsed.
  pub fn parseNumber<T: numeric_limits>(
    flag: &str,
    optionarg: &str,
    conv: impl FnOnce(&str, &mut usize) -> T,
    r#type: &str,
  ) -> T {
    if !T::is_signed && optionarg.contains('-') {
      let mut ss = stringstream::new();
      stream!(&mut ss, "Argument '", optionarg, "' for ", r#type, " option ", flag, " is negative");
      throw!(OptionException::new(ss.str()));
    }
    let mut pos = 0;
    let res = match catch(|| conv(optionarg, &mut pos)) {
      Ok(res) => res,
      Err(e) if e.is::<stdexcept::exception>() => {
        let mut ss = stringstream::new();
        stream!(
          &mut ss,
          "Argument '",
          optionarg,
          "' for ",
          r#type,
          " option ",
          flag,
          " did not parse as ",
          r#type
        );
        throw!(OptionException::new(ss.str()));
      }
      Err(e) => rethrow(e),
    };
    if pos < optionarg.len() {
      let mut ss = stringstream::new();
      stream!(
        &mut ss,
        "Argument '",
        optionarg,
        "' for ",
        r#type,
        " option ",
        flag,
        " did parse only partially as ",
        r#type,
        ", leaving '",
        &optionarg[pos..],
        "'"
      );
      throw!(OptionException::new(ss.str()));
    }
    res
  }

  /// The types that `handleOption` handles, each with its handler: the
  /// specializations of cvc5's `handleOption<T>`.
  pub trait HandleOption: Sized {
    fn handleOption(flag: &str, optionarg: &str) -> Self;
  }

  /// `template <typename T> T handleOption(const std::string& flag, const
  /// std::string& optionarg)`: the handler of `T`. A type without one is a
  /// compile error, as cvc5's primary template makes it.
  pub fn handleOption<T: HandleOption>(flag: &str, optionarg: &str) -> T {
    T::handleOption(flag, optionarg)
  }

  impl HandleOption for String {
    /// Handle a string option by returning it as is.
    fn handleOption(_flag: &str, optionarg: &str) -> String {
      optionarg.to_string()
    }
  }

  impl HandleOption for bool {
    /// Handle a bool option, recognizing "true" or "false".
    fn handleOption(flag: &str, optionarg: &str) -> bool {
      if optionarg == "true" {
        return true;
      }
      if optionarg == "false" {
        return false;
      }
      throw!(OptionException::new(format!(
        "Argument '{optionarg}' for bool option {flag} is not a bool constant"
      )));
    }
  }

  impl HandleOption for i64 {
    /// Handle a int64_t option, using `parseNumber` with `std::stoll`.
    fn handleOption(flag: &str, optionarg: &str) -> i64 {
      parseNumber::<i64>(flag, optionarg, |s, p| std_string::stoll(s, Some(p)), "int64_t")
    }
  }

  impl HandleOption for u64 {
    /// Handle a uint64_t option, using `parseNumber` with `std::stoull`.
    fn handleOption(flag: &str, optionarg: &str) -> u64 {
      parseNumber::<u64>(flag, optionarg, |s, p| std_string::stoull(s, Some(p)), "uint64_t")
    }
  }
}

/// Retrieve an option value by name (as given in key) from the Options object
/// opts as a string.
pub fn get(options: &Options, name: &str) -> String {
  ${get_impl}$
}

/// Update the Options object opts, set the value of the option specified by key
/// to the value parsed from optionarg.
pub fn set(opts: &mut Options, name: &str, optionarg: &str) {
  ${set_impl}$
}

/// `DO_SEMANTIC_CHECKS_BY_DEFAULT`: false in a muzzled or competition build,
/// which eikon, a safe build, is not.
#[allow(dead_code)]
const DO_SEMANTIC_CHECKS_BY_DEFAULT: bool = true;

/// Retrieves information about an option specified by its name from an options
/// object. Note that `opts` is only used to retrieve the current value.
pub fn getInfo(opts: &Options, name: &str) -> OptionInfo {
  ${getinfo_impl}$
}
