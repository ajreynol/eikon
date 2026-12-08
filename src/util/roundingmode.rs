//! Port of src/util/roundingmode.{h,cpp}.
//!
//! The definition of rounding mode values.
//!
//! cvc5 gives the rounding modes the values of `<fenv.h>`'s rounding
//! directions, which depend on the architecture. They are the hashes of the
//! modes and decide their order, so eikon gives them the same values, which
//! module `fenv` below takes from the C libraries of the architectures cvc5
//! is built for.

use std::fmt;

/// `#define CVC5_NUM_ROUNDING_MODES 5`
pub const CVC5_NUM_ROUNDING_MODES: u32 = 5;

/// eikon only: the rounding directions of `<fenv.h>` on this architecture, as
/// the C libraries of macOS and Linux define them (and MinGW's, on x86).
mod fenv {
    #[cfg(target_arch = "aarch64")]
    mod values {
        pub const FE_TONEAREST: i32 = 0x00000000;
        pub const FE_UPWARD: i32 = 0x00400000;
        pub const FE_DOWNWARD: i32 = 0x00800000;
        pub const FE_TOWARDZERO: i32 = 0x00C00000;
    }

    #[cfg(all(
        any(target_arch = "x86_64", target_arch = "x86"),
        not(target_env = "msvc")
    ))]
    mod values {
        pub const FE_TONEAREST: i32 = 0x0000;
        pub const FE_DOWNWARD: i32 = 0x0400;
        pub const FE_UPWARD: i32 = 0x0800;
        pub const FE_TOWARDZERO: i32 = 0x0c00;
    }

    #[cfg(not(any(
        target_arch = "aarch64",
        all(
            any(target_arch = "x86_64", target_arch = "x86"),
            not(target_env = "msvc")
        )
    )))]
    compile_error!(
        "the values of <fenv.h>'s rounding directions are not known for this architecture"
    );

    pub use values::*;
}

use fenv::{FE_DOWNWARD, FE_TONEAREST, FE_TOWARDZERO, FE_UPWARD};

/// A concrete instance of the rounding mode sort
///
/// `RoundingMode()` is the mode whose value is 0, which is
/// `ROUND_NEAREST_TIES_TO_EVEN` since `FE_TONEAREST` is 0.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
#[repr(i32)]
pub enum RoundingMode {
    #[default]
    ROUND_NEAREST_TIES_TO_EVEN = FE_TONEAREST,
    ROUND_TOWARD_POSITIVE = FE_UPWARD,
    ROUND_TOWARD_NEGATIVE = FE_DOWNWARD,
    ROUND_TOWARD_ZERO = FE_TOWARDZERO,
    // Initializes this to the diagonalization of the 4 other values.
    ROUND_NEAREST_TIES_TO_AWAY = ((!FE_TONEAREST) & 0x1)
        | ((!FE_UPWARD) & 0x2)
        | ((!FE_DOWNWARD) & 0x4)
        | ((!FE_TOWARDZERO) & 0x8),
}

/// Hash function for rounding mode values.
pub struct RoundingModeHashFunction;

impl RoundingModeHashFunction {
    pub fn hash(rm: &RoundingMode) -> usize {
        *rm as usize
    }
}

impl fmt::Display for RoundingMode {
    /// `std::ostream& operator<<(std::ostream& os, RoundingMode s)`
    ///
    /// cvc5's `default: Unreachable();` has no counterpart: a Rust enum has no
    /// other values.
    fn fmt(&self, os: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RoundingMode::ROUND_NEAREST_TIES_TO_EVEN => os.write_str("ROUND_NEAREST_TIES_TO_EVEN"),
            RoundingMode::ROUND_TOWARD_POSITIVE => os.write_str("ROUND_TOWARD_POSITIVE"),
            RoundingMode::ROUND_TOWARD_NEGATIVE => os.write_str("ROUND_TOWARD_NEGATIVE"),
            RoundingMode::ROUND_TOWARD_ZERO => os.write_str("ROUND_TOWARD_ZERO"),
            RoundingMode::ROUND_NEAREST_TIES_TO_AWAY => os.write_str("ROUND_NEAREST_TIES_TO_AWAY"),
        }
    }
}
