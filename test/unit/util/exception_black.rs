//! Port of test/unit/util/exception_black.cpp.

use eikon::base::exception::Exception;

// cvc5::Exception is a simple class, just test it all at once.
#[test]
fn exceptions() {
    let mut e1 = Exception::default();
    let mut e2 = Exception::new(String::from("foo!"));
    let mut e3 = Exception::new("bar!");

    assert_eq!(e1.toString(), "Unknown exception");
    assert_eq!(e2.toString(), "foo!");
    assert_eq!(e3.toString(), "bar!");

    e1.setMessage("blah");
    e2.setMessage("another");
    e3.setMessage("three of 'em!");

    let s1 = format!("{e1}");
    let s2 = format!("{e2}");
    let s3 = format!("{e3}");

    assert_eq!(s1, "blah");
    assert_eq!(s2, "another");
    assert_eq!(s3, "three of 'em!");
}
