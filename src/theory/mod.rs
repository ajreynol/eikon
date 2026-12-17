//! cvc5's `src/theory/`, and its namespace `cvc5::internal::theory`.

pub mod arith;
pub mod arrays;
pub mod assertion;
pub mod atom_requests;
pub mod booleans;
pub mod builtin;
pub mod bv;
pub mod care_graph;
pub mod care_pair_argument_callback;
pub mod combination_care_graph;
pub mod combination_engine;
pub mod datatypes;
pub mod decision_manager;
pub mod decision_strategy;
pub mod difficulty_manager;
pub mod ee_manager;
pub mod ee_manager_central;
pub mod ee_manager_distributed;
pub mod ee_setup_info;
pub mod evaluator;
pub mod ext_theory;
pub mod incomplete_id;
pub mod inference_id;
pub mod inference_manager_buffered;
pub mod interrupted;
pub mod lemma_property;
pub mod logic_info;
pub mod model_manager;
pub mod model_manager_distributed;
pub mod output_channel;
pub mod quantifiers;
pub mod quantifiers_engine;
pub mod relevance_manager;
pub mod rep_set;
pub mod rep_set_iterator;
pub mod rewriter;
pub mod rewriter_attributes;
pub mod sets;
pub mod shared_solver;
pub mod shared_solver_distributed;
pub mod shared_terms_database;
pub mod skolem_lemma;
pub mod smt_engine_subsolver;
pub mod step;
pub mod strategy;
pub mod strings;
pub mod subs_minimize;
pub mod substitutions;
pub mod term_registration_visitor;
pub mod theory;
pub mod theory_engine;
pub mod theory_engine_module;
pub mod theory_engine_proof_generator;
pub mod theory_engine_statistics;
pub mod theory_eq_notify;
pub mod theory_id;
pub mod theory_inference;
pub mod theory_inference_manager;
pub mod theory_model;
pub mod theory_model_builder;
pub mod theory_preprocessor;
pub mod theory_rewriter;
pub mod theory_state;
pub mod theory_traits;
pub mod trust_substitutions;
pub mod type_enumerator;
pub mod type_set;
pub mod uf;
pub mod valuation;

/// The namespace `theory::boolean`, whose files are in `src/theory/booleans/`.
pub use self::booleans as boolean;

pub use self::theory_id::*;
pub use self::type_enumerator::*;

// Declared in theory/quantifiers/quant_util.h, in namespace theory.
pub use self::quantifiers::quant_util::QuantPhaseReq;

// Declared in theory/quantifiers/quantifiers_attributes.h, in namespace theory.
pub use self::quantifiers::quantifiers_attributes::{
    QuantElimPartialAttribute, QuantElimPartialAttributeId, QuantNameAttribute,
    QuantNameAttributeId, SygusAttribute, SygusAttributeId, SygusPrintProxyAttribute,
    SygusPrintProxyAttributeId, SygusSideConditionAttribute, SygusSideConditionAttributeId,
    SygusVarToTermAttribute, SygusVarToTermAttributeId,
};

// Declared in theory/arith/arith_msum.h, in namespace theory.
pub use self::arith::arith_msum::ArithMSum;

// Declared in theory/datatypes/sygus_datatype_utils.h, in namespace theory.
pub use self::datatypes::sygus_datatype_utils::{
    SygusSymBreakOkAttribute, SygusSymBreakOkAttributeId, SygusVarFreeAttribute,
    SygusVarFreeAttributeId, SygusVarNumAttribute, SygusVarNumAttributeId,
};

// Declared in expr/kind.h, in namespace theory.
pub use crate::expr::kind::{kindToTheoryId, typeConstantToTheoryId};
