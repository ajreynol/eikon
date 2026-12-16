//! cvc5's `src/theory/strings/`, and its namespace
//! `cvc5::internal::theory::strings`.
//!
//! eikon: `regexp_elim` (RegExpElimination) is not ported, as safe mode never
//! reaches it (docs/porting.md, "Safe mode decides the scope"): its one user,
//! `TheoryStrings::ppRewrite`, calls it only when `--re-elim` is not `off`,
//! and the option does not support proofs, so safe mode refuses it from the
//! user, and nothing in cvc5 sets it. Its constructor, which TheoryStrings
//! runs, makes no node.

pub mod arith_entail;
pub mod base_solver;
pub mod code_point_solver;
pub mod core_solver;
pub mod eager_solver;
pub mod eqc_info;
pub mod extf_solver;
pub mod infer_info;
pub mod infer_proof_cons;
pub mod inference_manager;
pub mod macro_rewrite_elaborator;
pub mod model_cons;
pub mod model_cons_default;
pub mod normal_form;
pub mod proof_checker;
pub mod regexp_entail;
pub mod regexp_enumerator;
pub mod regexp_eval;
pub mod regexp_operation;
pub mod regexp_solver;
pub mod rewrites;
pub mod sequences_rewriter;
pub mod sequences_stats;
pub mod skolem_cache;
pub mod solver_state;
pub mod strategy;
pub mod strings_entail;
pub mod strings_fmf;
pub mod strings_rewriter;
pub mod term_registry;
pub mod theory_strings;
pub mod theory_strings_preprocess;
pub mod theory_strings_type_rules;
pub mod theory_strings_utils;
pub mod type_enumerator;
pub mod word;

pub use self::regexp_enumerator::*;
pub use self::theory_strings_type_rules::*;
pub use self::theory_strings_utils::*;
pub use self::type_enumerator::*;
pub use self::word::*;
