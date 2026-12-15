//! cvc5's `src/theory/datatypes/`, and its namespace
//! `cvc5::internal::theory::datatypes`.

pub mod datatypes_rewriter;
pub mod infer_proof_cons;
pub mod inference;
pub mod inference_manager;
pub mod project_op;
pub mod proof_checker;
pub mod sygus_datatype_utils;
pub mod sygus_extension;
pub mod sygus_simple_sym;
pub mod theory_datatypes;
pub mod theory_datatypes_type_rules;
pub mod theory_datatypes_utils;
pub mod tuple_utils;
pub mod type_enumerator;

/// The namespace `theory::datatypes::utils`, whose items are in
/// theory_datatypes_utils.rs and sygus_datatype_utils.rs.
pub mod utils {
    pub use super::sygus_datatype_utils::{
        applySygusArgs, builtinVarToSygus, generalizeSygusType, getExpandedDefinitionForm,
        getFreeSymbolsSygusType, getFreeVariablesSygusType, getOperatorKindForSygusBuiltin,
        getSygusTermSize, mkSygusTerm, mkSygusTerm_op, substituteAndGeneralizeSygusType,
        sygusToBuiltin,
    };
    pub use super::theory_datatypes_utils::*;
}

pub use self::theory_datatypes_type_rules::*;
pub use self::tuple_utils::TupleUtils;
pub use self::type_enumerator::*;
