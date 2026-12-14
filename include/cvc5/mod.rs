//! include/cvc5. Not yet ported: the parser's header (cvc5_parser.h), which
//! comes with the parser.

pub mod cvc5;
pub mod cvc5_kind;
/// include/cvc5/cvc5_proof_rule.h, filled by mkrewrites.py from the template
/// cvc5_proof_rule.rs.
pub mod cvc5_proof_rule {
    include!(concat!(env!("OUT_DIR"), "/include/cvc5/cvc5_proof_rule.rs"));
}
pub mod cvc5_skolem_id;
pub mod cvc5_types;
