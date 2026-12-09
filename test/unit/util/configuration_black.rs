//! Port of test/unit/util/configuration_black.cpp.
//!
//! Black box testing of cvc5::Configuration.
//!
//! eikon: the package is named `eikon`, where cvc5's test expects `cvc5`
//! (docs/porting.md, "eikon reports itself, not cvc5"). `CVC5_TRACING`,
//! `CVC5_MUZZLE`, `CVC5_COVERAGE` and `CVC5_PROFILING` are never defined in
//! eikon, so those flags are false; `CVC5_DEBUG` and `CVC5_ASSERTIONS` are
//! the features `debug` and `assertions`.

use eikon::base::configuration::Configuration;

#[test]
fn static_flags() {
    let debug = cfg!(feature = "debug");
    let tracing = false;
    let muzzled = false;
    let assertions = cfg!(feature = "assertions");
    let coverage = false;
    let profiling = false;

    assert_eq!(Configuration::isDebugBuild(), debug);
    assert_eq!(Configuration::isTracingBuild(), tracing);
    assert_eq!(Configuration::isMuzzledBuild(), muzzled);
    assert_eq!(Configuration::isAssertionBuild(), assertions);
    assert_eq!(Configuration::isCoverageBuild(), coverage);
    assert_eq!(Configuration::isProfilingBuild(), profiling);
}

#[test]
fn package_name() {
    assert_eq!(Configuration::getPackageName(), "eikon");
}

#[test]
fn versions() {
    // just test that the functions exist
    Configuration::getVersionString();
}

#[test]
fn about() {
    // just test that the functions exists
    Configuration::about();
    Configuration::copyright();
    Configuration::aboutAndCopyright();
}
