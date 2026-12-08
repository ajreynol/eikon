//! Port of test/unit/theory/theory_sets_type_rules_white.cpp.
//!
//! - Not yet ported: the test of `TestTheoryWhiteSetsTypeRuleApi`
//!   (`singleton_term`), which builds its terms through the API
//!   (`TestApi`), not yet ported.
//! - The type of a rational constant waits for the type rules of arithmetic
//!   (theory/arith/theory_arith_type_rules), so `singleton_node` does not
//!   check the type of the singleton it builds.

use eikon::{Kind, Rational};

use crate::ASSERT_NO_THROW;
use crate::test_node::TestNode;

#[test]
fn singleton_node() {
    let t = TestNode::SetUp();
    let intConstant = t.d_nodeManager.mkConstReal(&Rational::from(1));
    let _realConstant = t.d_nodeManager.mkConstReal(&Rational::new_frac(1, 5));
    // (singleton (singleton_op Real) 1)
    ASSERT_NO_THROW!(t.d_nodeManager.mkNode(Kind::SET_SINGLETON, &intConstant));

    let n = t.d_nodeManager.mkNode(Kind::SET_SINGLETON, &intConstant);
    // the type of (singleton (singleton_op Real) 1) is (Set Real)
    // eikon: waits for the type rules of arithmetic.
    // assert!(n.getType(None) == t.d_nodeManager.mkSetType(&t.d_nodeManager.realType()));
    // (singleton (singleton_op Real) 1) is a constant in normal form
    assert!(n.isConst());
}
