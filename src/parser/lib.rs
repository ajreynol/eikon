//! eikon's port of cvc5's `cvc5parser` library: cvc5's `src/parser/` and
//! the parser's API (`include/cvc5/cvc5_parser.h`,
//! `src/api/cpp/cvc5_parser.cpp`), in safe mode. See docs/porting.md.
//!
//! This file has no cvc5 counterpart; every Rust crate needs a root. The
//! parser's API keeps its paths, outside this directory, and is mounted
//! here as the modules `include` and `api`, as in the `eikon` crate. cvc5's
//! namespace `cvc5::parser` is this crate: what the API's header declares
//! is re-exported here, so that `eikon_parser::InputParser` names
//! `cvc5::parser::InputParser`. Two files declare their classes in other
//! namespaces: parse_op.h (`cvc5::ParseOp`) and symbol_table.h
//! (`cvc5::internal::parser`).

#[path = "../api"]
pub mod api {
    //! cvc5's `src/api/`, the part of it that the parser library builds.
    pub mod cpp {
        pub mod cvc5_parser;
    }
}
pub mod command_status;
pub mod commands;
#[path = "../../include"]
pub mod include {
    //! cvc5's `include/`, the header of the parser library.
    pub mod cvc5 {
        pub mod cvc5_parser;
    }
}
pub mod input;
pub mod lexer;
pub mod parse_op;
pub mod parser;
pub mod parser_state;
pub mod parser_utils;
pub mod smt2;
pub mod sym_manager;
pub mod symbol_table;
pub mod tokens;

pub use crate::include::cvc5::cvc5_parser::{
    Command, InputParser, ParserEndOfFileException, ParserException, SymbolManager,
};
