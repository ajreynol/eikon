//! cvc5's unit tests (test/unit), ported. cvc5 builds one executable per
//! test file; eikon builds them all into this one, whose modules mirror the
//! paths of the files. This file has no cvc5 counterpart.

mod test;

mod util {
    mod assert_white;
    mod bitvector_black;
    mod cardinality_black;
    mod check_white;
    mod exception_black;
    mod integer_black;
    mod integer_white;
    mod rational_black;
    mod rational_white;
}
