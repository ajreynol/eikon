//! Port of include/cvc5/cvc5_skolem_id.h.
//!
//! Skolem identifier enumeration.
//!
//! The header declares the enumeration for both the C++ and the C API; the C
//! API's names (`CVC5_SKOLEM_ID_*`, `LAST`, `cvc5_skolem_id_to_string`,
//! `cvc5_skolem_id_hash`) are not ported, with the C bindings. The functions
//! the header declares for C++, `operator<<`, `std::hash<cvc5::SkolemId>` and
//! `std::to_string`, are defined in src/api/cpp/cvc5_skolem_id.rs, as in
//! cvc5. The enumeration is in namespace `cvc5`, which `cvc5::internal` sees,
//! so the crate root re-exports it.
//!
//! eikon: not the identifiers of what safe mode excludes: those of
//! transcendental functions (`TRANSCENDENTAL_PURIFY`,
//! `TRANSCENDENTAL_PURIFY_ARG`, `TRANSCENDENTAL_SINE_PHASE_SHIFT`),
//! higher-order logic (`HO_DEQ_DIFF`), bags and tables (`BAGS_*`,
//! `TABLES_*`), relations (`RELATIONS_GROUP_PART`,
//! `RELATIONS_GROUP_PART_ELEMENT`), `set.fold` and `set.map`
//! (`SETS_FOLD_*`, `SETS_MAP_DOWN_ELEMENT`), floating point (`FP_*`), and
//! `--solve-bv-as-int`, which does not support proofs (`BV_TO_INT_UF`). The
//! identifiers after them are numbered without them. The continuation lines
//! of the lists in the doc comments are indented as Markdown requires.

/// `std::hash<cvc5::SkolemId>`, defined in src/api/cpp/cvc5_skolem_id.rs.
pub struct SkolemIdHashFunction;

/// The kind of a cvc5 skolem. A skolem is a (family of) internal functions or
/// constants that are introduced by cvc5. These symbols are treated as
/// uninterpreted internally. We track their definition for the purposes of
/// formal bookkeeping for the user of features like proofs, lemma exporting,
/// simplification and so on.
///
/// A skolem has an identifier and a set of "skolem indices". The skolem
/// indices are *not* children of the skolem function, but rather should
/// be seen as the way of distinguishing skolems from the same family.
///
/// For example, the family of "array diff" skolems ``ARRAY_DEQ_DIFF`` witness
/// the disequality between two arrays, which are its skolem indices.
///
/// Say that skolem k witnesses the disequality between two arrays A and B
/// of type ``(Array Int Int)``. Then, k is a term whose skolem identifier is
/// ``ARRAY_DEQ_DIFF``, skolem indices are A and B, and whose type is ``Int``.
///
/// Note the type of k is not ``(-> (Array Int Int) (Array Int Int) Int)``.
/// Intuitively, this is due to the fact that cvc5 does not reason about array
/// diff skolem as a function symbol. Furthermore, the array diff skolem that
/// witnesses the disequality of arrays C and D is a separate skolem function k2
/// from this family, also of type ``Int``, where internally k2 has no relation
/// to k apart from having the same skolem identifier.
///
/// In contrast, cvc5 reasons about division-by-zero using a single skolem
/// function whose identifier is ``DIV_BY_ZERO``. This means its skolem indices
/// are empty and the skolem has a functional type ``(-> Real Real)``.
///
/// \internal
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum SkolemId {
    /// The identifier of the skolem is not exported. These skolems should not
    /// appear in any user-level API calls.
    INTERNAL,
    /// The purification skolem for a term. This is a variable that is semantically
    /// equivalent to the indexed term t.
    ///
    /// - Number of skolem indices: ``1``
    ///   - ``1:`` The term t that this skolem purifies.
    /// - Sort: The sort of t.
    ///
    /// The term `(@purify t)` is equivalent to `t`.
    PURIFY,
    /// An arbitrary ground term of a given sort.
    ///
    /// - Number of skolem indices: ``1``
    ///   - ``1:`` A term that represents the sort of the term.
    /// - Sort: The sort given by the index.
    ///
    /// The term `(@ground_term T)` is totally unconstrained.
    GROUND_TERM,
    /// The array diff skolem, which is the witness k for the inference
    /// ``(=> (not (= A B)) (not (= (select A k) (select B k))))``.
    ///
    /// - Number of skolem indices: ``2``
    ///   - ``1:`` The first array of sort ``(Array T1 T2)``.
    ///   - ``2:`` The second array of sort ``(Array T1 T2)``.
    /// - Sort: ``T1``
    ARRAY_DEQ_DIFF,
    /// The empty bitvector.
    ///
    /// - Number of skolem indices: ``0``
    /// - Type: ``(_ BitVec 0)``
    ///
    /// The term `@bv_empty` is equivalent to the empty bit-vector.
    BV_EMPTY,
    /// The function for division by zero.
    ///
    /// - Number of skolem indices: ``0``
    /// - Sort: ``(-> Real Real)``
    ///
    /// The term `@div_by_zero` is equivalent to `(lambda ((x Real)) (/ x 0.0))`.
    DIV_BY_ZERO,
    /// The function for integer division by zero.
    ///
    /// - Number of skolem indices: ``0``
    /// - Sort: ``(-> Int Int)``
    ///
    /// The term `@int_div_by_zero` is equivalent to `(lambda ((x Int)) (div x 0))`.
    INT_DIV_BY_ZERO,
    /// The function for integer modulus by zero.
    ///
    /// - Number of skolem indices: ``0``
    /// - Sort: ``(-> Int Int)``
    ///
    /// The term `@int_mod_by_zero` is equivalent to `(lambda ((x Int)) (mod x 0))`.
    MOD_BY_ZERO,
    /// Used to reason about virtual term substitution. This term represents
    /// an infinitesimal. This skolem is expected to appear in instantiations
    /// and immediately be rewritten via virtual term substitution.
    ///
    /// - Number of skolem indices: ``0``
    /// - Sort: ``Real``
    ARITH_VTS_DELTA,
    /// Used to reason about virtual term substitution. This term represents
    /// an infinitesimal. Unlike ARITH_VTS_DELTA, this skolem may appear in
    /// lemmas.
    ///
    /// - Number of skolem indices: ``0``
    /// - Sort: ``Real``
    ARITH_VTS_DELTA_FREE,
    /// Used to reason about virtual term substitution. This term represents
    /// infinity.  This skolem is expected to appear in instantiations
    /// and immediately be rewritten via virtual term substitution.
    ///
    /// - Number of skolem indices: ``1``
    ///   - ``1:`` A term that represents an arithmetic sort (Int or Real).
    /// - Sort: The sort given by the index.
    ARITH_VTS_INFINITY,
    /// Used to reason about virtual term substitution. This term represents
    /// infinity. Unlike ARITH_VTS_INFINITY, this skolem may appear in
    /// lemmas.
    ///
    /// - Number of skolem indices: ``1``
    ///   - ``1:`` A term that represents an arithmetic sort (Int or Real).
    /// - Sort: The sort given by the index.
    ARITH_VTS_INFINITY_FREE,
    /// A shared datatype selector, see Reynolds et al. "Datatypes with Shared
    /// Selectors", IJCAR 2018. Represents a selector that can extract fields
    /// of multiple constructors.
    ///
    /// - Number of skolem indices: ``3``
    ///   - ``1:`` A term that represents the datatype we are extracting from.
    ///   - ``2:`` A term that represents the sort of field we are extracting.
    ///   - ``3:`` An integer n such that this shared selector returns the n^th
    ///     subfield term of the given sort.
    /// - Sort: A selector sort whose domain is given by first index,
    ///   and whose codomain is the given by the second index.
    SHARED_SELECTOR,
    /// The n^th skolem for the negation of universally quantified formula Q.
    ///
    /// - Number of skolem indices: ``2``
    ///   - ``1:`` The universally quantified formula Q.
    ///   - ``2:`` The index of the variable in the binder of Q to skolemize.
    /// - Sort: The type of the variable referenced by the second index.
    QUANTIFIERS_SKOLEMIZE,
    /// A witness for a string or sequence of a given length. Skolems in this family can
    /// be assumed to be distinct if their identifiers (given by their third index) are
    /// distinct modulo :math:`A` to the power of their length (given by their second index),
    /// where :math:`A` is the cardinality of the characters of their sort.
    ///
    /// - Number of skolem indices: ``3``
    ///   - ``1:`` A term that represents the sort of the term.
    ///   - ``2:`` The assumed length of this term, expected to be a non-negative integer.
    ///   - ``3:`` A numeral identifier.
    /// - Sort: The sort given by the first index.
    WITNESS_STRING_LENGTH,
    /// A witness for an invertibility condition.
    ///
    /// - Number of skolem indices: ``1``
    ///   - ``1:`` A formula of the form ``(exists x. (x <op> s) <rel> t)``
    ///     or ``(exists x. x <rel> t)``, where s and t are ground
    ///     (bitvector) terms.
    /// - Sort: The sort of x is given by the formula in the first index.
    WITNESS_INV_CONDITION,
    /// An integer corresponding to the number of times a string occurs in another
    /// string. This is used to reason about str.replace_all.
    ///
    /// - Number of skolem indices: ``2``
    ///   - ``1:`` The first string.
    ///   - ``2:`` The second string.
    /// - Sort: ``Int``
    STRINGS_NUM_OCCUR,
    /// A function k such that for x = 0...n, (k x) is the end
    /// index of the x^th occurrence of a string b in string a, where n is the
    /// number of occurrences of b in a, and ``(= (k 0) 0)``. This is used to
    /// reason about str.replace_all.
    ///
    /// - Number of skolem indices: ``2``
    ///   - ``1:`` The first string.
    ///   - ``2:`` The second string.
    /// - Sort: ``(-> Int Int)``
    STRINGS_OCCUR_INDEX,
    /// Analogous to STRINGS_NUM_OCCUR, but for regular expressions.
    /// An integer corresponding to the number of times a regular expression can
    /// be matched in a string.  This is used to reason about str.replace_all_re.
    ///
    /// - Number of skolem indices: ``2``
    ///   - ``1:`` The string to match.
    ///   - ``2:`` The regular expression to find.
    /// - Sort: ``Int``
    STRINGS_NUM_OCCUR_RE,
    /// Analogous to STRINGS_OCCUR_INDEX, but for regular expressions.
    /// A function k such that for x = 0...n, (k x) is the end
    /// index of the x^th occurrence of a regular expression R in string a, where
    /// n is the number of occurrences of R in a, and ``(= (k 0) 0)``. This is used
    /// to reason about str.replace_all_re.
    ///
    /// - Number of skolem indices: ``2``
    ///   - ``1:`` The string to match.
    ///   - ``2:`` The regular expression to find.
    /// - Sort: ``(-> Int Int)``
    STRINGS_OCCUR_INDEX_RE,
    /// Difference index for string disequalities, such that k is the witness for
    /// the inference
    ///  ``(=> (not (= a b)) (not (= (substr a k 1) (substr b k 1))))``
    /// where note that `k` may be out of bounds for at most one of `a` and `b`.
    ///
    /// - Number of skolem indices: ``2``
    ///   - ``1:`` The first string.
    ///   - ``2:`` The second string.
    /// - Sort: ``Int``
    STRINGS_DEQ_DIFF,
    /// A function used to define intermediate results of str.replace_all
    /// applications. This denotes a function that denotes the result of processing
    /// the string or sequence after processing the n^th occurrence of the string
    /// in the given replace_all term.
    ///
    /// - Number of skolem indices: ``3``
    ///   - ``1:`` The string or sequence to process.
    ///   - ``2:`` The string or sequence to replace.
    ///   - ``3:`` The replacement string or sequence.
    /// - Sort: ``(-> Int S)`` where S is either ``String`` or ``(Seq T)`` for
    ///   some ``T``.
    STRINGS_REPLACE_ALL_RESULT,
    /// A function used to define intermediate results of str.replace_re_all
    /// applications. This denotes a function that denotes the result of processing
    /// the string after processing the n^th match of the regular expression in the
    /// given replace_re_all term.
    ///
    /// - Number of skolem indices: ``3``
    ///   - ``1:`` The string to process.
    ///   - ``2:`` The regular expression to match.
    ///   - ``3:`` The replacement string.
    /// - Sort: ``(-> Int String)``
    STRINGS_REPLACE_RE_ALL_RESULT,
    /// A function used to define intermediate results of str.from_int
    /// applications. This is a function k denoting the result
    /// of processing the first n digits of the argument.
    ///
    /// - Number of skolem indices: ``1``
    ///   - ``1:`` The argument to str.from_int.
    /// - Sort: ``(-> Int Int)``
    ///
    /// The term `(@strings_itos_result n)` is equivalent to
    /// `(lambda ((x Int)) (ite (= x 0) 0 (str.to_int (str.substr (str.from_int n) 0 x))))`.
    STRINGS_ITOS_RESULT,
    /// A function used to define intermediate results of str.to_int
    /// applications. This is a function k of type ``(-> Int Int)`` denoting the
    /// result of processing the first n characters of the argument.
    ///
    /// - Number of skolem indices: ``1``
    ///   - ``1:`` The argument to str.to_int.
    /// - Sort: ``(-> Int Int)``
    ///
    /// The term `(@strings_stoi_result s)` is equivalent to
    /// `(lambda ((x Int)) (ite (= x 0) 0 (str.to_int (str.substr s 0 x))))`.
    STRINGS_STOI_RESULT,
    /// A position containing a non-digit in a string, used when ``(str.to_int a)``
    /// is equal to -1. This is an integer that returns a position for which the
    /// argument string is not a digit if one exists, or -1 otherwise.
    ///
    /// - Number of skolem indices: ``1``
    ///   - ``1:`` The argument to str.to_int.
    /// - Sort: ``Int``
    ///
    /// The term `(@strings_stoi_non_digit s)` is equivalent to
    /// `(str.indexof_re s (re.comp (re.range "0" "9")) 0)`.
    STRINGS_STOI_NON_DIGIT,
    /// Regular expression unfold component: if ``(str.in_re a R)``, where R is
    /// ``(re.++ R0 ... Rn)``, then the ``RE_UNFOLD_POS_COMPONENT`` for indices
    /// (a,R,i) is a string ki such that ``(= a (str.++ k0 ... kn))`` and
    /// ``(str.in_re k0 R0)`` for i = 0, ..., n.
    ///
    /// - Number of skolem indices: ``3``
    ///   - ``1:`` The string.
    ///   - ``2:`` The regular expression.
    ///   - ``3:`` The index of the skolem.
    /// - Sort: ``String``
    RE_UNFOLD_POS_COMPONENT,
    /// The set diff skolem, which is the witness k for the inference
    /// ``(=> (not (= A B)) (not (= (set.member k A) (set.member k B))))``.
    ///
    /// - Number of skolem indices: ``2``
    ///   - ``1:`` The first set of type ``(Set E)``.
    ///   - ``2:`` The second set of type ``(Set E)``.
    /// - Sort: ``E``
    SETS_DEQ_DIFF,
    //================================================= Unknown rule
    /// Indicates this is not a skolem.
    NONE,
}
