//! eikon: no counterpart in cvc5. licenses/THIRD-PARTY.md lists the crates
//! that Cargo links into eikon, with their licenses, and `--copyright`
//! (`Configuration::copyright()`) names them; these check both against
//! Cargo.lock, so that a dependency added, removed or moved to another
//! version shows up here until the list is brought up to date.

use std::path::Path;

use eikon::base::configuration::Configuration;

fn read(path: &str) -> String {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    std::fs::read_to_string(root.join(path)).unwrap_or_else(|e| panic!("{path}: {e}"))
}

/// The packages of Cargo.lock other than eikon's own, with their versions.
/// eikon's own, the packages of its workspace, have no `source`.
fn locked_packages() -> Vec<(String, String)> {
    let lock = read("Cargo.lock");
    let mut packages = Vec::new();
    for package in lock.split("[[package]]").skip(1) {
        if !package.lines().any(|l| l.starts_with("source = ")) {
            continue;
        }
        let field = |key: &str| {
            package
                .lines()
                .find_map(|l| l.strip_prefix(&format!("{key} = \"")))
                .and_then(|v| v.strip_suffix('"'))
                .unwrap_or_else(|| panic!("a package without {key} in Cargo.lock"))
                .to_string()
        };
        packages.push((field("name"), field("version")));
    }
    packages
}

/// The rows of THIRD-PARTY.md's tables: their first two cells.
fn listed_packages() -> Vec<(String, String)> {
    read("licenses/THIRD-PARTY.md")
        .lines()
        .filter_map(|l| {
            let cells: Vec<&str> = l.split('|').map(str::trim).collect();
            (cells.len() > 3 && cells[2].starts_with(|c: char| c.is_ascii_digit()))
                .then(|| (cells[1].to_string(), cells[2].to_string()))
        })
        .collect()
}

#[test]
fn every_locked_crate_is_listed() {
    let mut locked = locked_packages();
    let mut listed = listed_packages();
    locked.sort();
    listed.sort();
    assert_eq!(
        listed, locked,
        "licenses/THIRD-PARTY.md must list each package of Cargo.lock at its version"
    );
}

#[test]
fn every_license_file_exists() {
    let list = read("licenses/THIRD-PARTY.md");
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("licenses");
    for target in list.split("](").skip(1).filter_map(|s| s.split(')').next()) {
        if !target.starts_with("http") {
            assert!(root.join(target).exists(), "licenses/{target} is missing");
        }
    }
}

#[test]
fn copyright_names_every_crate() {
    let copyright = Configuration::copyright();
    for (name, _) in locked_packages() {
        if name == "safe_arch" && !cfg!(any(target_arch = "x86", target_arch = "x86_64")) {
            // Linked only on x86 and x86-64.
            assert!(!copyright.contains(&name));
            continue;
        }
        let shown = if name.starts_with("malachite") {
            "Malachite"
        } else {
            &name
        };
        assert!(
            copyright.contains(shown),
            "--copyright does not name {name}"
        );
    }
    for license in ["licenses/lgpl-3.0.txt", "licenses/gpl-3.0.txt"] {
        assert!(copyright.contains(license));
        assert!(Path::new(env!("CARGO_MANIFEST_DIR")).join(license).exists());
    }
}
