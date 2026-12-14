//! eikon's build script: the part of cvc5's CMake build that generates
//! sources (src/CMakeLists.txt, src/expr/CMakeLists.txt and
//! src/theory/CMakeLists.txt). It runs the ported generators over the same
//! inputs, and writes their output under $OUT_DIR/src, where cvc5 writes it
//! under build/src.
//!
//! The generators are Python, as in cvc5: set PYTHON to choose the
//! interpreter (default `python3`). It needs Python 3.11 or later, or the
//! `tomli` package, and the `pyparsing` package (for the RARE rules, as
//! cvc5's build).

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

/// `REWRITES_FILES` in src/CMakeLists.txt, in its order, which is the order
/// of the RARE rules in `ProofRewriteRule`, before those of
/// `REWRITES_FILES_EXPERT`.
const REWRITES_FILES: &[&str] = &[
    "src/theory/arith/rewrites",
    "src/theory/arrays/rewrites",
    "src/theory/booleans/rewrites",
    "src/theory/builtin/rewrites",
    "src/theory/bv/rewrites",
    "src/theory/bv/rewrites-elimination",
    "src/theory/bv/rewrites-simplification",
    "src/theory/sets/rewrites",
    "src/theory/strings/rewrites",
    "src/theory/strings/rewrites-regexp-membership",
    "src/theory/uf/rewrites",
];

/// `REWRITES_FILES_EXPERT` in src/CMakeLists.txt, whose rules have the
/// expert level; without arith/rewrites-transcendentals and bags/rewrites,
/// whose rules are about what safe mode excludes (transcendental functions
/// and bags). Bounded integers build `set.card`, which sets/rewrites-card is
/// about.
const REWRITES_FILES_EXPERT: &[&str] = &["src/theory/sets/rewrites-card"];

pub(crate) fn python() -> String {
    println!("cargo:rerun-if-env-changed=PYTHON");
    env::var("PYTHON").unwrap_or_else(|_| "python3".to_string())
}

pub(crate) fn check_python(python: &str) {
    let ok = Command::new(python)
        .args([
            "-c",
            "import sys\ntry:\n    import tomllib\nexcept ImportError:\n    import tomli\n\
             import pyparsing",
        ])
        .status()
        .map(|s| s.success())
        .unwrap_or(false);
    if !ok {
        panic!(
            "eikon's build runs cvc5's generators, ported, with `{python}`, which \
             needs Python 3.11 or later or the `tomli` package, and the `pyparsing` \
             package. Set PYTHON to such an interpreter."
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
/// It writes main/options.rs too, which the package in src/main includes;
/// that package's build script runs this function with its own OUT_DIR.
pub(crate) fn generate_options(python: &str, root: &Path, out: &Path) {
    let dst = out.join("src");
    // eikon: mkoptions.py writes all of options/, so a module whose TOML
    // file was removed must not outlive it in an output directory that
    // Cargo reuses.
    let _ = std::fs::remove_dir_all(dst.join("options"));
    std::fs::create_dir_all(dst.join("options")).unwrap();
    std::fs::create_dir_all(dst.join("main")).unwrap();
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
        "src/options/options_public_template.rs",
        "src/main/options_template.rs",
    ]
    .iter()
    .chain(OPTIONS_TOML_FILES)
    {
        println!("cargo:rerun-if-changed={}", root.join(input).display());
    }
}

/// The `add_custom_command` of src/rewriter/CMakeLists.txt that runs
/// mkrewrites.py: `mkrewrites.py rewrite-db --src_dir <src> --bin_dir <build>
/// --rewrites_files <file>+ --rewrites_files_expert <file>+`, with OUT_DIR as
/// the build directory. It writes
/// src/rewriter/rewrites.rs and one rewrites-<theory>-<file>.rs for each
/// RARE file, which src/rewriter/mod.rs includes, and the RARE rules of
/// `ProofRewriteRule` into include/cvc5/cvc5_proof_rule.rs and
/// src/api/cpp/cvc5_proof_rule.rs.
fn generate_rewrites(python: &str, root: &Path, out: &Path) {
    let script = "src/rewriter/mkrewrites.py";
    let status = Command::new(python)
        .current_dir(root)
        .arg(script)
        .arg("rewrite-db")
        .arg("--src_dir")
        .arg(root)
        .arg("--bin_dir")
        .arg(out)
        .arg("--rewrites_files")
        .args(REWRITES_FILES)
        .arg("--rewrites_files_expert")
        .args(REWRITES_FILES_EXPERT)
        .status()
        .expect("could not run the generator");
    assert!(status.success(), "{script} failed");
    for input in [
        script,
        "src/rewriter/node.py",
        "src/rewriter/rule.py",
        "src/rewriter/rw_parser.py",
        "src/rewriter/util.py",
        "src/rewriter/theory_rewrites_template.rs",
        "src/rewriter/rewrites_template.rs",
        "src/api/cpp/cvc5_proof_rule_template.rs",
        "include/cvc5/cvc5_proof_rule.rs",
    ]
    .iter()
    .chain(REWRITES_FILES)
    .chain(REWRITES_FILES_EXPERT)
    {
        println!("cargo:rerun-if-changed={}", root.join(input).display());
    }
}

/// The facts that cvc5's CMake writes into `cvc5config.h` and
/// `git_versioninfo.cpp` for `Configuration` (src/base/configuration.rs), as
/// environment variables of the crate's compilation: the release and commit
/// of cvc5 that eikon ports (scripts/deps.lock), the Rust compiler, and the
/// time of this build (`__DATE__ " " __TIME__`), in UTC, or at
/// `SOURCE_DATE_EPOCH` if it is set.
fn configuration(root: &Path) {
    let lock_file = "scripts/deps.lock";
    println!("cargo:rerun-if-changed={lock_file}");
    let lock = std::fs::read_to_string(root.join(lock_file)).expect("could not read the pin");
    for (key, var) in [
        ("release", "EIKON_CVC5_RELEASE"),
        ("commit", "EIKON_CVC5_COMMIT"),
    ] {
        let field = format!("\"{key}\":");
        let rest = &lock[lock.find(&field).expect("the pin has no such field") + field.len()..];
        let value = rest
            .split('"')
            .nth(1)
            .expect("the pin's field is not a string");
        // The release is a tag of cvc5's, `cvc5-1.5.0`.
        let value = value.strip_prefix("cvc5-").unwrap_or(value);
        println!("cargo:rustc-env={var}={value}");
    }

    let rustc = env::var("RUSTC").unwrap_or_else(|_| "rustc".to_string());
    let version = Command::new(&rustc)
        .arg("--version")
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_default();
    let version = version
        .strip_prefix("rustc ")
        .unwrap_or(&version)
        .to_string();
    println!(
        "cargo:rustc-env=EIKON_RUSTC_VERSION={}",
        if version.is_empty() {
            "unknown"
        } else {
            &version
        }
    );

    println!("cargo:rerun-if-env-changed=SOURCE_DATE_EPOCH");
    let secs = env::var("SOURCE_DATE_EPOCH")
        .ok()
        .and_then(|s| s.trim().parse::<u64>().ok())
        .unwrap_or_else(|| {
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map(|d| d.as_secs())
                .unwrap_or(0)
        });
    println!(
        "cargo:rustc-env=EIKON_COMPILED_DATE_TIME={}",
        date_time(secs)
    );
}

/// `secs` since the epoch as `__DATE__ " " __TIME__` writes it:
/// `Dec  9 2026 17:02:11`.
fn date_time(secs: u64) -> String {
    // The civil date of a count of days since 1970-01-01 (Howard Hinnant's
    // `civil_from_days`).
    let z = (secs / 86400) as i64 + 719468;
    let era = z.div_euclid(146097);
    let doe = z - era * 146097;
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + i64::from(month <= 2);
    const MONTHS: [&str; 12] = [
        "Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec",
    ];
    let t = secs % 86400;
    format!(
        "{} {:>2} {} {:02}:{:02}:{:02}",
        MONTHS[(month - 1) as usize],
        day,
        year,
        t / 3600,
        t / 60 % 60,
        t % 60
    )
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
    configuration(&root);

    // src/rewriter/CMakeLists.txt
    generate_rewrites(&python, &root, &out);

    // src/theory/CMakeLists.txt
    generate(
        &python,
        &root,
        &out,
        "src/theory/mkrewriter.py",
        "src/theory/rewriter_tables_template.rs",
        "src/theory/rewriter_tables.rs",
    );
    generate(
        &python,
        &root,
        &out,
        "src/theory/mktheorytraits.py",
        "src/theory/type_enumerator_template.rs",
        "src/theory/type_enumerator.rs",
    );
    generate(
        &python,
        &root,
        &out,
        "src/theory/mktheorytraits.py",
        "src/theory/theory_traits_template.rs",
        "src/theory/theory_traits.rs",
    );
}
