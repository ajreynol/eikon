//! eikon's port of cvc5's `cvc5` library: everything under cvc5's `src/`
//! except `parser/` and `main/`, in safe mode. See docs/porting.md.
//!
//! This file has no cvc5 counterpart; every Rust crate needs a root. Each
//! directory of cvc5's `src/`, once ported, is declared here as a module of
//! the same name. Items of cvc5's namespace `cvc5::internal` are re-exported
//! here, so that `crate::Kind` names what `cvc5::internal::Kind` does.
//! cvc5's public headers (`include/cvc5/`) are the module `include`, mounted
//! from outside `src/`; what they declare in namespace `cvc5`, which
//! `cvc5::internal` sees unqualified, is re-exported here too.

pub mod api;
pub mod base;
pub mod context;
pub mod decision;
pub mod expr;
#[path = "../include/mod.rs"]
pub mod include;
pub mod options;
pub mod preprocessing;
pub mod printer;
pub mod proof;
pub mod prop;
pub mod rewriter;
pub mod smt;
pub mod theory;
pub mod util;

// pathos's verified checker, which is to give eikon's `unsat` (docs/porting.md,
// "The rule for `unsat`"); not yet called, as the proof manager is not yet
// ported.
use pathos_compiled_checker as _;

pub use crate::expr::array_store_all::{ArrayStoreAll, ArrayStoreAllHashFunction};
pub use crate::expr::ascription_type::{AscriptionType, AscriptionTypeHashFunction};
pub use crate::expr::cardinality_constraint::{
    CardinalityConstraint, CardinalityConstraintHashFunction, CombinedCardinalityConstraint,
    CombinedCardinalityConstraintHashFunction,
};
pub use crate::expr::emptyset::{EmptySet, EmptySetHashFunction};
pub use crate::expr::function_array_const::{FunctionArrayConst, FunctionArrayConstHashFunction};
pub use crate::expr::internal_skolem_id::{InternalSkolemId, SkolemFlags};
pub use crate::expr::kind::{Kind, TypeConstant, TypeConstantHashFunction};
pub use crate::expr::kind_map::KindMap;
pub use crate::expr::node::{Node, NodeHashFunction, TNode, TNodePairHashFunction};
pub use crate::expr::node_builder::NodeBuilder;
pub use crate::expr::node_manager::NodeManager;
pub use crate::expr::sequence::{Sequence, SequenceHashFunction};
pub use crate::expr::skolem_manager::SkolemManager;
pub use crate::expr::sort_to_term::{SortToTerm, SortToTermHashFunction};
pub use crate::expr::subs::Subs;
pub use crate::expr::term_context::TermContext;
pub use crate::expr::type_node::{TypeNode, TypeNodeHashFunction};
pub use crate::include::cvc5::cvc5_proof_rule::{AnnotationId, ProofRewriteRule, ProofRule};
pub use crate::include::cvc5::cvc5_skolem_id::{SkolemId, SkolemIdHashFunction};
pub use crate::include::cvc5::cvc5_types::{UnknownExplanation, modes};
pub use crate::options::language::{Language, language};
pub use crate::options::managed_streams::{ManagedErr, ManagedIn, ManagedOut, ManagedStream};
pub use crate::options::option_exception::{FatalOptionException, OptionException};
pub use crate::options::options::Options;
pub use crate::proof::unsat_core::UnsatCore;
pub use crate::theory::builtin::abstract_type::{AbstractType, AbstractTypeHashFunction};
pub use crate::theory::builtin::generic_op::{GenericOp, GenericOpHashFunction};
pub use crate::theory::datatypes::project_op::{ProjectOp, ProjectOpHashFunction};
pub use crate::theory::logic_info::LogicInfo;
pub use crate::util::bitvector::{
    BitVector, BitVectorBit, BitVectorBitHashFunction, BitVectorExtract,
    BitVectorExtractHashFunction, BitVectorHashFunction, BitVectorRepeat, BitVectorRotateLeft,
    BitVectorRotateRight, BitVectorSignExtend, BitVectorSize, BitVectorZeroExtend, IntToBitVector,
    UnsignedHashFunction,
};
pub use crate::util::bool::BoolHashFunction;
pub use crate::util::cardinality::{
    Cardinality, CardinalityBeth, CardinalityComparison, CardinalityUnknown,
};
pub use crate::util::cardinality_class::{
    CardinalityClass, isCardinalityClassFinite, maxCardinalityClass,
};
pub use crate::util::didyoumean::DidYouMean;
pub use crate::util::divisible::{Divisible, DivisibleHashFunction};
pub use crate::util::integer::Integer;
pub use crate::util::random::Random;
pub use crate::util::rational::{Rational, RationalHashFunction};
pub use crate::util::real_algebraic_number::{
    RealAlgebraicNumber, RealAlgebraicNumberHashFunction,
};
pub use crate::util::regexp::{
    RegExpLoop, RegExpLoopHashFunction, RegExpRepeat, RegExpRepeatHashFunction,
};
pub use crate::util::smt2_quote_string::{quoteString, quoteSymbol};
pub use crate::util::string::{String, strings};
pub use crate::util::uninterpreted_sort_value::{
    UninterpretedSortValue, UninterpretedSortValueHashFunction,
};

/// cvc5's namespace `cvc5::internal::kind`, whose items are declared in
/// expr/kind.h, expr/metakind.h and expr/type_properties.h.
pub mod kind {
    pub use crate::expr::kind::{KindHashFunction, isAssociative, isClosureKind, kindToString};
    pub use crate::expr::metakind::{MetaKind, metaKindOf, metakind, operatorToKind};
    pub use crate::expr::type_properties::{getCardinality, isWellFounded, mkGroundTerm};
}
