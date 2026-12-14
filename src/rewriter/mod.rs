//! src/rewriter.
pub mod basic_rewrite_rcons;
pub mod rewrite_db;
pub mod rewrite_db_proof_cons;
pub mod rewrite_db_term_process;
pub mod rewrite_proof_rule;
pub mod rewrite_proof_status;
/// rewrites.h and the rewrites.cpp that mkrewrites.py generates from
/// rewrites_template.rs (build.rs).
pub mod rewrites {
    include!(concat!(env!("OUT_DIR"), "/src/rewriter/rewrites.rs"));
}
