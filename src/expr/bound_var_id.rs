//! Port of src/expr/bound_var_id.{h,cpp}.
//!
//! Bound variable id.
//!
//! eikon: not the identifiers of what safe mode excludes (docs/porting.md,
//! "Safe mode decides the scope"): `REAL_ALGEBRAIC_NUMBER_WITNESS` (real
//! algebraic numbers, which only libpoly makes), `ARITH_TR_PURIFY`
//! (transcendental functions), `BAGS_*` (bags and tables) and
//! `SETS_FIRST_INDEX` (`set.fold` and relational aggregation); nor `NONE`,
//! `STRINGS_VALUE_FOR_LENGTH` and `QUANT_DT_EXPAND`, which nothing uses
//! (docs/cvc5-changes.md, "Code that nothing reaches"). The identifiers are
//! numbered without them. cvc5's `default: return "?"`, which only `NONE`
//! reached, is left out.

use std::fmt;

/// Bound variable identifiers. These are identifiers for constructing
/// canonical free variables internally.
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum BoundVarId {
    /// Attributes used for constructing unique bound variables. The following
    /// attributes are used to construct (deterministic) bound variables for
    /// eliminations within eliminateConcat and eliminateStar respectively.
    STRINGS_RE_ELIM_CONCAT_INDEX,
    STRINGS_RE_ELIM_STAR_INDEX,
    /// A bound variable corresponding to the universally quantified integer
    /// variable used to range over the valid positions in a string, used
    /// for axiomatizing the behavior of some term.
    STRINGS_INDEX,
    /// A bound variable corresponding to the universally quantified integer
    /// variable used to range over the valid lengths of a string, used for
    /// axiomatizing the behavior of some term.
    STRINGS_LENGTH,
    /// A bound variable quantifying over all strings to reduce a regular
    /// expression equality.
    STRINGS_REG_EXP_EQ,

    /// A unique (bound variable) which corresponds to
    /// unique element values used in sequence models. See use in
    /// TheoryStrings::collectModelValues.
    STRINGS_SEQ_MODEL,
    /// Constructing a unique bound variable list for a lambda
    /// corresponding to an array constant.
    FUN_BOUND_VAR_LIST,
    /// Cached on (q, q', v), which is used to replace a
    /// shadowed variable v, which is quantified by a subformula q' of
    /// quantified formula q. Shadowed variables may be introduced when e.g.
    /// quantified formulas appear on the right hand sides of substitutions in
    /// preprocessing. They are eliminated by the rewriter.
    ELIM_SHADOW,
    /// Cached on (q, v, i) where QuantDSplit::split is called
    /// to split the variable v of q. We introduce bound variables, where the
    /// i^th variable created in that method is cached based on i.
    QUANT_DT_SPLIT,
    /// Cached on (v, q, i) where q is being miniscoped
    /// for F_i in its body (and F_1 ... F_n), and v is one of the bound
    /// variables that q binds.
    QUANT_REW_MINISCOPE,
    /// Cached on (v, body) where we are prenexing bound
    /// variable v in a nested quantified formula within the given body.
    QUANT_REW_PRENEX,
    /// Mapping sygus variables to builtin variables
    QUANT_SYGUS_BUILTIN_FV,
    /// Cached on a canonical variable index and type class, used by
    /// expr::TermCanonize when building alpha-invariant representative terms.
    TERM_CANONIZE,
    /// A variable used by the valid witness proof generator. This is cached
    /// based on the skolem that witnesses the variable, whose skolem
    /// identifier is one of WITNESS_*.
    VALID_WITNESS_VAR,
}

impl BoundVarId {
    /// Converts a bound variable identifier to a string.
    pub fn toString(self) -> &'static str {
        match self {
            BoundVarId::STRINGS_RE_ELIM_CONCAT_INDEX => "STRINGS_RE_ELIM_CONCAT_INDEX",
            BoundVarId::STRINGS_RE_ELIM_STAR_INDEX => "STRINGS_RE_ELIM_STAR_INDEX",
            BoundVarId::STRINGS_INDEX => "STRINGS_INDEX",
            BoundVarId::STRINGS_LENGTH => "STRINGS_LENGTH",
            BoundVarId::STRINGS_REG_EXP_EQ => "STRINGS_REG_EXP_EQ",
            BoundVarId::STRINGS_SEQ_MODEL => "STRINGS_SEQ_MODEL",
            BoundVarId::FUN_BOUND_VAR_LIST => "FUN_BOUND_VAR_LIST",
            BoundVarId::ELIM_SHADOW => "ELIM_SHADOW",
            BoundVarId::QUANT_DT_SPLIT => "QUANT_DT_SPLIT",
            BoundVarId::QUANT_REW_MINISCOPE => "QUANT_REW_MINISCOPE",
            BoundVarId::QUANT_REW_PRENEX => "QUANT_REW_PRENEX",
            BoundVarId::QUANT_SYGUS_BUILTIN_FV => "QUANT_SYGUS_BUILTIN_FV",
            BoundVarId::TERM_CANONIZE => "TERM_CANONIZE",
            BoundVarId::VALID_WITNESS_VAR => "VALID_WITNESS_VAR",
        }
    }
}

impl fmt::Display for BoundVarId {
    /// Writes a bound variable identifier to a stream.
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(self.toString())
    }
}
