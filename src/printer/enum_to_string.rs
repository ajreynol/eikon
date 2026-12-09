//! Port of src/printer/enum_to_string.{h,cpp}.
//!
//! Utilities for printing API enum values.
//!
//! In particular, we require `toString(...)` to be defined for any identifier
//! that may appear in statistics, for safe printing (src/util/safe_print.h).
//!
//! These print methods should also be used for printing enums at the API
//! level, where `std::string to_string(...)` should be declared for that enum
//! and call `toString(...)` as defined in this file.
//!
//! eikon: `toString(id)` is the method `id.toString()` (docs/porting.md). It
//! leaves out the identifiers that safe mode excludes
//! (include/cvc5/cvc5_skolem_id.rs), and cvc5's `default: return "?"`, which
//! no value of the enumeration reaches.

use crate::include::cvc5::cvc5_skolem_id::SkolemId;

impl SkolemId {
    /// Converts a skolem identifier to a string. Note: This function is also used in
    /// `safe_print()`. Changing this function name or signature will result in
    /// `safe_print()` printing "<unsupported>" instead of the proper strings for
    /// the enum values.
    ///
    /// @param id The proof rule
    /// @return The name of the proof rule
    pub fn toString(self) -> &'static str {
        match self {
            SkolemId::INTERNAL => "internal",
            SkolemId::PURIFY => "purify",
            SkolemId::GROUND_TERM => "ground_term",
            SkolemId::ARRAY_DEQ_DIFF => "array_deq_diff",
            SkolemId::BV_EMPTY => "bv_empty",
            SkolemId::DIV_BY_ZERO => "div_by_zero",
            SkolemId::INT_DIV_BY_ZERO => "int_div_by_zero",
            SkolemId::MOD_BY_ZERO => "mod_by_zero",
            SkolemId::ARITH_VTS_DELTA => "arith_vts_delta",
            SkolemId::ARITH_VTS_DELTA_FREE => "arith_vts_delta_free",
            SkolemId::ARITH_VTS_INFINITY => "arith_vts_infinity",
            SkolemId::ARITH_VTS_INFINITY_FREE => "arith_vts_infinity_free",
            SkolemId::SHARED_SELECTOR => "shared_selector",
            SkolemId::QUANTIFIERS_SKOLEMIZE => "quantifiers_skolemize",
            SkolemId::WITNESS_STRING_LENGTH => "witness_string_length",
            SkolemId::WITNESS_INV_CONDITION => "witness_inv_condition",
            SkolemId::STRINGS_NUM_OCCUR => "strings_num_occur",
            SkolemId::STRINGS_NUM_OCCUR_RE => "strings_num_occur_re",
            SkolemId::STRINGS_OCCUR_INDEX => "strings_occur_index",
            SkolemId::STRINGS_OCCUR_INDEX_RE => "strings_occur_index_re",
            SkolemId::STRINGS_DEQ_DIFF => "strings_deq_diff",
            SkolemId::STRINGS_REPLACE_ALL_RESULT => "strings_replace_all_result",
            SkolemId::STRINGS_REPLACE_RE_ALL_RESULT => "strings_replace_re_all_result",
            SkolemId::STRINGS_ITOS_RESULT => "strings_itos_result",
            SkolemId::STRINGS_STOI_RESULT => "strings_stoi_result",
            SkolemId::STRINGS_STOI_NON_DIGIT => "strings_stoi_non_digit",
            SkolemId::RE_UNFOLD_POS_COMPONENT => "re_unfold_pos_component",
            SkolemId::SETS_DEQ_DIFF => "sets_deq_diff",
            SkolemId::NONE => "none",
        }
    }
}
