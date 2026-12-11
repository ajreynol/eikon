//! Port of test/unit/theory/strings_rewriter_white.cpp.

use super::sequences_rewriter_white::with_rewriter;
use eikon::util::string::String;
use eikon::{Kind, NodeManager};

#[test]
fn rewrite_leq() {
    with_rewriter(|t, nm| {
        let strType = nm.stringType();

        let a = nm.mkConst(&String::new_str("A", None));
        let bc = nm.mkConst(&String::new_str("BC", None));
        let x = NodeManager::mkBoundVar("x", &strType);
        let y = NodeManager::mkBoundVar("y", &strType);

        let ax = nm.mkNode(Kind::STRING_CONCAT, (&a, &x));
        let bcy = nm.mkNode(Kind::STRING_CONCAT, (&bc, &y));

        {
            let leq = nm.mkNode(Kind::STRING_LEQ, (&ax, &bcy));
            assert_eq!(t.rr.rewrite(&leq), nm.mkConst(&true));
        }

        {
            let leq = nm.mkNode(Kind::STRING_LEQ, (&bcy, &ax));
            assert_eq!(t.rr.rewrite(&leq), nm.mkConst(&false));
        }
    });
}
