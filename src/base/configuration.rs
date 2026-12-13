//! Port of src/base/configuration.{h,cpp} and src/base/configuration_private.h.
//!
//! Interface to a public class that provides compile-time information
//! about the cvc5 library.
//!
//! eikon: the facts are those of eikon's build. Its features are those of
//! cvc5's safe build: safe mode and statistics, and the Cargo features
//! `debug` and `assertions` for `CVC5_DEBUG` and `CVC5_ASSERTIONS`
//! (docs/porting.md, "Where a cvc5 file is in eikon"); it is not built with
//! tracing, which is not ported. eikon is linked against none of the
//! optional libraries that cvc5 reports, and so reports each as absent,
//! GMP and MPFR included (its numbers are malachite's). Its identity is
//! eikon's, which `--version` and `--copyright` print in place of cvc5's:
//! the name `eikon`, the version of its package, the commit of cvc5 it
//! ports, the Rust compiler, and the time build.rs last ran; build.rs
//! writes them as cvc5's CMake writes `cvc5config.h` and the git
//! information. eikon's build records no git information, so `isGitBuild()`
//! is false. Not ported: `licenseIsGpl()`, as eikon is linked against no GPL
//! library; `getGitInfo()`, which is called only when `isGitBuild()`; and
//! `getTraceTags()` and `isTraceTag()`, as eikon is not a tracing build.

use crate::base::ostream::stringstream;
use crate::stream;

pub mod configuration {
    /// `static constexpr bool isStatisticsBuild()`: `CVC5_STATISTICS_ON`, which
    /// the safe build defines.
    pub const fn isStatisticsBuild() -> bool {
        true
    }
}

/// Represents the (static) configuration of cvc5.
pub struct Configuration;

impl Configuration {
    /// `CVC5_PACKAGE_NAME`
    pub fn getName() -> String {
        "eikon".to_string()
    }

    /// `IS_SAFE_BUILD`: `CVC5_SAFE_MODE`.
    pub fn isSafeBuild() -> bool {
        true
    }

    /// `IS_STABLE_BUILD`: `CVC5_STABLE_MODE`, which a safe build does not
    /// define.
    pub fn isStableBuild() -> bool {
        false
    }

    /// `IS_DEBUG_BUILD`: `CVC5_DEBUG`, the feature `debug`.
    pub fn isDebugBuild() -> bool {
        cfg!(feature = "debug")
    }

    /// `IS_TRACING_BUILD`: `CVC5_TRACING`, which the safe build does not
    /// define.
    pub fn isTracingBuild() -> bool {
        false
    }

    /// `IS_MUZZLED_BUILD`: `CVC5_MUZZLE`.
    pub fn isMuzzledBuild() -> bool {
        false
    }

    /// `IS_ASSERTIONS_BUILD`: `CVC5_ASSERTIONS`, the feature `assertions`.
    pub fn isAssertionBuild() -> bool {
        cfg!(feature = "assertions")
    }

    /// `IS_COVERAGE_BUILD`: `CVC5_COVERAGE`.
    pub fn isCoverageBuild() -> bool {
        false
    }

    /// `IS_PROFILING_BUILD`: `CVC5_PROFILING`.
    pub fn isProfilingBuild() -> bool {
        false
    }

    /// `IS_ASAN_BUILD`: the address sanitizer, which a Rust build without
    /// unsafe code does not need.
    pub fn isAsanBuild() -> bool {
        false
    }

    /// `IS_UBSAN_BUILD`: `CVC5_USE_UBSAN`.
    pub fn isUbsanBuild() -> bool {
        false
    }

    /// `IS_TSAN_BUILD`: the thread sanitizer.
    pub fn isTsanBuild() -> bool {
        false
    }

    /// `IS_COMPETITION_BUILD`: `CVC5_COMPETITION_MODE`.
    pub fn isCompetitionBuild() -> bool {
        false
    }

    /// `CVC5_STATIC_BUILD`: a Rust binary is linked statically against the
    /// crates it uses.
    pub fn isStaticBuild() -> bool {
        true
    }

    /// `CVC5_PACKAGE_NAME`
    pub fn getPackageName() -> String {
        "eikon".to_string()
    }

    /// `CVC5_FULL_VERSION`: the version of eikon's package.
    pub fn getVersionString() -> String {
        env!("CARGO_PKG_VERSION").to_string()
    }

    /// eikon: the libraries are eikon's, as licenses/THIRD-PARTY.md lists
    /// them: crates under permissive licenses, and Malachite, under the
    /// LGPLv3, whose copyright notice this prints with the licenses, as the
    /// LGPL asks of a program that prints copyright notices. eikon's licence
    /// is in LICENSE.
    pub fn copyright() -> String {
        let mut ss = stringstream::new();
        stream!(
            &mut ss,
            "Copyright (c) 2026 by the authors of eikon and their institutional\n",
            "affiliations. eikon is a port of cvc5, which is copyright (c)\n",
            "2009-2026 by the authors and their institutional affiliations\n",
            "listed at https://cvc5.github.io/people.html\n\n"
        );

        stream!(
            &mut ss,
            "eikon is open-source and is covered by the BSD license (modified).",
            "\n\n"
        );

        stream!(
            &mut ss,
            "THIS SOFTWARE IS PROVIDED AS-IS, WITHOUT ANY WARRANTIES.\n",
            "USE AT YOUR OWN RISK.\n\n"
        );

        stream!(
            &mut ss,
            "This version of eikon is linked against the following non-(L)GPL'ed\n",
            "third party libraries (Rust crates).\n\n"
        );
        stream!(
            &mut ss,
            "  either, hashbrown, itertools, libm - under the MIT license\n",
            "  bytemuck, foldhash, wide - under the zlib license\n"
        );
        if cfg!(any(target_arch = "x86", target_arch = "x86_64")) {
            stream!(&mut ss, "  safe_arch - under the zlib license\n");
        }
        stream!(
            &mut ss,
            "  ryu - under the Boost Software License 1.0\n",
            "  See licenses/THIRD-PARTY.md for copyright information.\n\n"
        );

        stream!(
            &mut ss,
            "eikon includes code ported from MiniSat, under the MIT license.\n",
            "Copyright (c) 2003-2006 Niklas Een and Niklas Sorensson, and\n",
            "2007-2010 Niklas Sorensson. See licenses/minisat-LICENSE.\n\n"
        );

        stream!(
            &mut ss,
            "This version of eikon is linked against the following third party\n",
            "libraries covered by the LGPLv3 license.\n",
            "See licenses/lgpl-3.0.txt and licenses/gpl-3.0.txt for more information.\n\n"
        );
        stream!(
            &mut ss,
            "  Malachite - Arbitrary-precision arithmetic\n",
            "  Copyright (c) 2026 Mikhail Hogrefe, and the other authors named\n",
            "  in its source files\n",
            "  See https://github.com/mhogrefe/malachite for copyright information.\n\n"
        );
        if Self::isStaticBuild() {
            stream!(
                &mut ss,
                "eikon is statically linked against these libraries. To recompile\n",
                "this version of eikon with different versions of these libraries,\n",
                "build it from its source code with Cargo, as licenses/THIRD-PARTY.md\n",
                "describes.\n\n"
            );
        }

        stream!(
            &mut ss,
            "See the file LICENSE (distributed with the source code) for the\n",
            "full eikon copyright, licensing, and (lack of) warranty information.\n"
        );
        ss.str()
    }

    /// eikon: names eikon, and the release and commit of cvc5 it ports.
    pub fn about() -> String {
        let mut ss = stringstream::new();
        stream!(&mut ss, "eikon ", Self::getVersionString());
        stream!(
            &mut ss,
            ", a port of cvc5 ",
            env!("EIKON_CVC5_RELEASE"),
            " at commit ",
            env!("EIKON_CVC5_COMMIT")
        );
        stream!(&mut ss, "\n");
        stream!(
            &mut ss,
            "compiled as a ",
            Self::getBuildType(),
            " build ",
            "with ",
            Self::getCompiler(),
            " on ",
            Self::getCompiledDateTime()
        );
        ss.str()
    }

    pub fn aboutAndCopyright() -> String {
        let mut ss = stringstream::new();
        stream!(&mut ss, Self::about());
        stream!(&mut ss, "\n", "\n");
        stream!(&mut ss, Self::copyright());
        ss.str()
    }

    /// `IS_GMP_BUILD`: eikon's integers are malachite's.
    pub fn isBuiltWithGmp() -> bool {
        false
    }

    /// `IS_MPFR_BUILD`
    pub fn isBuiltWithMpfr() -> bool {
        false
    }

    /// `IS_CLN_BUILD`
    pub fn isBuiltWithCln() -> bool {
        false
    }

    /// `IS_GLPK_BUILD`
    pub fn isBuiltWithGlpk() -> bool {
        false
    }

    /// `IS_CRYPTOMINISAT_BUILD`
    pub fn isBuiltWithCryptominisat() -> bool {
        false
    }

    /// `IS_KISSAT_BUILD`
    pub fn isBuiltWithKissat() -> bool {
        false
    }

    /// `IS_EDITLINE_BUILD`
    pub fn isBuiltWithEditline() -> bool {
        false
    }

    /// `IS_POLY_BUILD`: the safe build is configured without libpoly.
    pub fn isBuiltWithPoly() -> bool {
        false
    }

    /// `IS_COCOA_BUILD`
    pub fn isBuiltWithCoCoA() -> bool {
        false
    }

    /// `IS_NORMALIZ_BUILD`
    pub fn isBuiltWithNormaliz() -> bool {
        false
    }

    /// `IS_PORTFOLIO_BUILD`: the portfolio is the driver's, which eikon has
    /// not ported.
    pub fn isBuiltWithPortfolio() -> bool {
        false
    }

    /// `GIT_BUILD`
    pub fn isGitBuild() -> bool {
        false
    }

    /// `"GCC version " __VERSION__` in cvc5: the Rust compiler that build.rs
    /// was run with (`rustc --version`).
    pub fn getCompiler() -> String {
        let mut ss = stringstream::new();
        stream!(&mut ss, "rustc");
        stream!(&mut ss, " version ", env!("EIKON_RUSTC_VERSION"));
        ss.str()
    }

    /// `__DATE__ " " __TIME__` in cvc5: when build.rs was last run, in UTC
    /// (or at `SOURCE_DATE_EPOCH`), in the same form.
    pub fn getCompiledDateTime() -> String {
        env!("EIKON_COMPILED_DATE_TIME").to_string()
    }

    /// eikon: a safe build, as it is neither a stable nor an unrestricted
    /// one.
    pub fn getBuildType() -> String {
        let mut ss = stringstream::new();
        stream!(&mut ss, "safe");
        if Self::isDebugBuild() {
            stream!(&mut ss, " debug");
        }
        ss.str()
    }
}
