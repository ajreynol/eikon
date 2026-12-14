//! The build script of the driver's package: the part of cvc5's CMake build
//! that generates main/options.cpp (src/CMakeLists.txt, which runs
//! mkoptions.py). It runs mkoptions.py as the root package's build script
//! does, with the same inputs, which it takes from that script, and the
//! package includes $OUT_DIR/src/main/options.rs. mkoptions.py writes the
//! files of src/options too, which only the root package uses.

use std::env;
use std::path::PathBuf;

/// The root package's build script, for its `generate_options`, the list of
/// options files and the choice of Python.
#[allow(dead_code)]
#[path = "../../build.rs"]
mod root_build;

fn main() {
    let manifest = PathBuf::from(env::var("CARGO_MANIFEST_DIR").unwrap());
    let root = manifest.join("../..").canonicalize().unwrap();
    let out = PathBuf::from(env::var("OUT_DIR").unwrap());
    let python = root_build::python();
    root_build::check_python(&python);
    root_build::generate_options(&python, &root, &out);
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-changed={}", root.join("build.rs").display());
}
