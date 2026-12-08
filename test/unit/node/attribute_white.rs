//! Port of test/unit/node/attribute_white.cpp.
//!
//! - cvc5 gives each attribute its id at static initialization; eikon gives
//!   it the first time `getId()` is asked (src/expr/attribute_internals.rs).
//!   `attribute_ids` therefore asks for the ids before it reads the next id
//!   to be assigned, which cvc5's test reads first. It reads the private
//!   `s_id` through `getId()`, which returns it.
//! - Not yet ported: `attributes`, which makes its variables with the private
//!   `NodeManager::mkVar(const TypeNode&)`. cvc5 compiles its white tests
//!   with `-fno-access-control`; how eikon's reach private members is open
//!   (docs/porting.md, "Where Rust forces a difference").

use eikon::TypeNode;
use eikon::attribute;
use eikon::expr::attribute_internals::{AttrKind, AttrValue, LastAttributeId};
use eikon::expr::{TypeAttr, VarNameAttr};

#[allow(dead_code)]
struct Test1;
#[allow(dead_code)]
struct Test2;
#[allow(dead_code)]
struct Test3;
#[allow(dead_code)]
struct Test4;
#[allow(dead_code)]
struct Test5;

attribute!(TestStringAttr1 = Attribute<Test1, String>);
attribute!(TestStringAttr2 = Attribute<Test2, String>);

attribute!(TestFlag1 = Attribute<Test1, bool>);
attribute!(TestFlag2 = Attribute<Test2, bool>);
attribute!(TestFlag3 = Attribute<Test3, bool>);
attribute!(TestFlag4 = Attribute<Test4, bool>);
attribute!(TestFlag5 = Attribute<Test5, bool>);

#[test]
fn attribute_ids() {
    // Test that IDs for (a subset of) attributes in the system are
    // unique and that the LastAttributeId (which would be the next ID
    // to assign) is greater than all attribute IDs.

    // We used to check ID assignments explicitly.  However, between
    // compilation modules, you don't get a strong guarantee
    // (initialization order is somewhat implementation-specific, and
    // anyway you'd have to change the tests anytime you add an
    // attribute).  So we back off, and just test that they're unique
    // and that the next ID to be assigned is strictly greater than
    // those that have already been assigned.

    // eikon: assign the ids, which cvc5 has assigned before the test runs.
    let (varName, string1, string2) = (
        VarNameAttr::getId(),
        TestStringAttr1::getId(),
        TestStringAttr2::getId(),
    );
    let flags = [
        TestFlag1::getId(),
        TestFlag2::getId(),
        TestFlag3::getId(),
        TestFlag4::getId(),
        TestFlag5::getId(),
    ];
    let typeAttr = TypeAttr::getId();

    let mut lastId = LastAttributeId::getId(<String as AttrValue>::lastAttributeId());
    assert!(varName < lastId);
    assert!(string1 < lastId);
    assert!(string2 < lastId);

    assert_ne!(varName, string1);
    assert_ne!(varName, string2);
    assert_ne!(string1, string2);

    lastId = LastAttributeId::getId(<bool as AttrValue>::lastAttributeId());
    for f in flags {
        assert!(f < lastId);
    }
    for i in 0..flags.len() {
        for j in i + 1..flags.len() {
            assert_ne!(flags[i], flags[j]);
        }
    }

    lastId = LastAttributeId::getId(<TypeNode as AttrValue>::lastAttributeId());
    assert!(typeAttr < lastId);
}
