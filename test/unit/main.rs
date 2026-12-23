//! cvc5's unit tests (test/unit), ported. cvc5 builds one executable per
//! test file; eikon builds them all into this one, whose modules mirror the
//! paths of the files. This file has no cvc5 counterpart.

mod test;
mod test_context;
mod test_node;
mod test_smt;

mod base {
    mod std_map;
    mod std_random;
    mod third_party;
}

mod context {
    mod cdhashmap_black;
    mod cdhashmap_white;
    mod cdlist_black;
    mod cdo_black;
    mod context_black;
}

mod decision {
    mod justification;
    mod justification_strategy;
    mod justify_cache;
}

mod expr {
    mod subs_erase_white;
}

mod node {
    mod aci_norm_white;
    mod attribute_black;
    mod attribute_white;
    mod kind_map_black;
    mod node_black;
    mod node_builder_black;
    mod node_converter_white;
    mod node_manager_black;
    mod node_manager_white;
    mod node_traversal_black;
    mod node_type_rules;
    mod subs_white;
    mod type_cardinality_black;
}

mod options {
    mod generated_options;
    mod io_utils;
    mod options_public;
}

mod printer {
    mod model_black;
    mod printer_differences;
    mod smt2_printer_black;
    mod sygus_grammar_black;
}

mod prop {
    mod cnf_stream_white;
    mod minisat;
    mod sat_solver_types;
    mod skolem_def_manager;
    mod theory_preregistrar;
    mod theory_proxy;
}

mod theory {
    mod arith_addition_white;
    mod arith_msum_white;
    mod arith_node_utils_white;
    mod arith_normal_form_white;
    mod arith_ordering_white;
    mod arith_poly_norm_white;
    mod arith_rewrite_atom_white;
    mod arith_rewriter_white;
    mod arith_subs_white;
    mod arith_tableau_white;
    mod bv_inverter_utils_white;
    mod bv_inverter_white;
    mod datatypes_rewriter_white;
    mod ee_manager_central;
    mod equality_engine_white;
    mod evaluator_white;
    mod extended_rewrite_white;
    mod inference_id_black;
    mod logic_info_white;
    mod proof_equality_engine_white;
    mod quantifiers_attributes_white;
    mod quantifiers_rewriter_white;
    mod quantifiers_utils_white;
    mod regexp_operation_black;
    mod rewriter_white;
    mod sequences_rewriter_white;
    mod strings_arith_entail_white;
    mod strings_rewriter_white;
    mod theory_arrays_rewriter_white;
    mod theory_sets_rewriter_white;
    mod theory_sets_type_enumerator_white;
    mod theory_sets_type_rules_white;
    mod theory_strings_infer_proof_cons_black;
    mod theory_strings_skolem_cache_black;
    mod theory_strings_utils_white;
    mod theory_strings_word_white;
    mod type_enumerator_white;
}

mod util {
    mod assert_white;
    mod binary_heap_black;
    mod bitvector_black;
    mod cardinality_black;
    mod check_white;
    mod configuration_black;
    mod datatype_black;
    mod didyoumean_black;
    mod exception_black;
    mod integer_black;
    mod integer_white;
    mod rational_black;
    mod rational_white;
    mod resource_manager_black;
    mod stats_black;
}

mod boolean_proofs;
mod builtin_proofs;
mod preprocessing_proofs;
mod proof_foundations;

mod lazy_proofs;
mod proof_database;
mod rewrite_proofs;
mod set_defaults;
mod solver_environment;
mod trust_proofs;
mod uf_proofs;
