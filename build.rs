//! eikon's build script: the part of cvc5's CMake build that generates
//! sources (src/CMakeLists.txt, src/expr/CMakeLists.txt and
//! src/theory/CMakeLists.txt). It runs the ported generators over the same
//! inputs, and writes their output under $OUT_DIR/src, where cvc5 writes it
//! under build/src.
//!
//! The generators are Python, as in cvc5: set PYTHON to choose the
//! interpreter (default `python3`). It needs Python 3.11 or later, or the
//! `tomli` package.

use std::env;
use std::path::{Path, PathBuf};
use std::process::Command;

/// `KINDS_TOML_FILES` in src/CMakeLists.txt, in its order, which is the
/// order of `Kind`; without the theories safe mode disables (ff, fp, sep,
/// bags).
const KINDS_TOML_FILES: &[&str] = &[
    "src/theory/builtin/kinds.toml",
    "src/theory/booleans/kinds.toml",
    "src/theory/uf/kinds.toml",
    "src/theory/arith/kinds.toml",
    "src/theory/bv/kinds.toml",
    "src/theory/arrays/kinds.toml",
    "src/theory/datatypes/kinds.toml",
    "src/theory/sets/kinds.toml",
    "src/theory/strings/kinds.toml",
    "src/theory/quantifiers/kinds.toml",
];

/// `options_toml_files` in src/CMakeLists.txt, in its order; without the
/// modules of the theories safe mode disables (bags, ff, fp, sep), all of
/// whose options are expert and which set_defaults.cpp turns off in safe mode.
const OPTIONS_TOML_FILES: &[&str] = &[
    "src/options/arith_options.toml",
    "src/options/arrays_options.toml",
    "src/options/base_options.toml",
    "src/options/booleans_options.toml",
    "src/options/builtin_options.toml",
    "src/options/bv_options.toml",
    "src/options/datatypes_options.toml",
    "src/options/decision_options.toml",
    "src/options/expr_options.toml",
    "src/options/main_options.toml",
    "src/options/parallel_options.toml",
    "src/options/parser_options.toml",
    "src/options/printer_options.toml",
    "src/options/proof_options.toml",
    "src/options/prop_options.toml",
    "src/options/quantifiers_options.toml",
    "src/options/sets_options.toml",
    "src/options/smt_options.toml",
    "src/options/strings_options.toml",
    "src/options/theory_options.toml",
    "src/options/uf_options.toml",
];

fn python() -> String {
    println!("cargo:rerun-if-env-changed=PYTHON");
    env::var("PYTHON").unwrap_or_else(|_| "python3".to_string())
}

fn check_python(python: &str) {
    let ok = Command::new(python)
        .args([
            "-c",
            "import sys\ntry:\n    import tomllib\nexcept ImportError:\n    import tomli",
        ])
        .status()
        .map(|s| s.success())
        .unwrap_or(false);
    if !ok {
        panic!(
            "eikon's build runs cvc5's generators, ported, with `{python}`, which \
             needs Python 3.11 or later or the `tomli` package. Set PYTHON to such \
             an interpreter."
        );
    }
}

/// One `add_custom_command` of cvc5's CMake: run `script` over the kinds
/// files with `template`, writing `output`.
fn generate(python: &str, root: &Path, out: &Path, script: &str, template: &str, output: &str) {
    let output = out.join(output);
    std::fs::create_dir_all(output.parent().unwrap()).unwrap();
    let mut cmd = Command::new(python);
    cmd.current_dir(root)
        .arg(script)
        .arg("--template")
        .arg(template)
        .arg("--output")
        .arg(&output)
        .arg("--kinds")
        .args(KINDS_TOML_FILES);
    let status = cmd.status().expect("could not run the generator");
    assert!(status.success(), "{script} failed for {template}");
    for input in [script, template] {
        println!("cargo:rerun-if-changed={input}");
    }
}

/// The `add_custom_command` of src/CMakeLists.txt that runs mkoptions.py:
/// `mkoptions.py <src> <build> <dst> <toml>+`, with OUT_DIR as the build
/// directory (it has no docs directory, so no documentation is written).
fn generate_options(python: &str, root: &Path, out: &Path) {
    let dst = out.join("src");
    std::fs::create_dir_all(dst.join("options")).unwrap();
    let script = "src/options/mkoptions.py";
    let status = Command::new(python)
        .current_dir(root)
        .arg(script)
        .arg("src")
        .arg(out)
        .arg(&dst)
        .args(OPTIONS_TOML_FILES)
        .status()
        .expect("could not run the generator");
    assert!(status.success(), "{script} failed");
    for input in [
        script,
        "src/options/module_template.rs",
        "src/options/options_template.rs",
        "src/options/io_utils_template.rs",
    ]
    .iter()
    .chain(OPTIONS_TOML_FILES)
    {
        println!("cargo:rerun-if-changed={input}");
    }
}

fn main() {
    let root = PathBuf::from(env::var("CARGO_MANIFEST_DIR").unwrap());
    let out = PathBuf::from(env::var("OUT_DIR").unwrap());
    let python = python();
    check_python(&python);

    for f in KINDS_TOML_FILES {
        println!("cargo:rerun-if-changed={f}");
    }
    for helper in ["src/expr/theory_validator.py", "src/expr/rust_expr.py"] {
        println!("cargo:rerun-if-changed={helper}");
    }

    // src/expr/CMakeLists.txt
    generate(
        &python,
        &root,
        &out,
        "src/expr/mkkind.py",
        "src/expr/kind_template.rs",
        "src/expr/kind.rs",
    );
    generate(
        &python,
        &root,
        &out,
        "src/expr/mkkind.py",
        "src/expr/type_properties_template.rs",
        "src/expr/type_properties.rs",
    );
    generate(
        &python,
        &root,
        &out,
        "src/expr/mkmetakind.py",
        "src/expr/metakind_template.rs",
        "src/expr/metakind.rs",
    );
    generate(
        &python,
        &root,
        &out,
        "src/expr/mkmetakind.py",
        "src/expr/node_manager_template.rs",
        "src/expr/node_manager.rs",
    );
    generate(
        &python,
        &root,
        &out,
        "src/expr/mkexpr.py",
        "src/expr/type_checker_template.rs",
        "src/expr/type_checker.rs",
    );

    // src/CMakeLists.txt
    generate_options(&python, &root, &out);

    // src/theory/CMakeLists.txt
    generate(
        &python,
        &root,
        &out,
        "src/theory/mktheorytraits.py",
        "src/theory/type_enumerator_template.rs",
        "src/theory/type_enumerator.rs",
    );
}
