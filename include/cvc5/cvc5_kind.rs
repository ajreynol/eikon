//! Port of include/cvc5/cvc5_kind.h.
//!
//! The term kinds of the cvc5 C++ and C APIs.
//!
//! The header declares the enumerations for both the C++ and the C API; the
//! C API's names (`CVC5_KIND_*`, `CVC5_SORT_KIND_*`, `cvc5_kind_to_string`,
//! `cvc5_kind_hash` and their sort-kind counterparts) are not ported, with the
//! C bindings. The functions the header declares for C++, `operator<<`,
//! `std::to_string` and `std::hash`, are defined in src/api/cpp/cvc5.rs, as
//! in cvc5 (cvc5.cpp defines them). The enumerations are in namespace `cvc5`,
//! but the crate root does not re-export them: their names are those of
//! `cvc5::internal::Kind`, which `cvc5::internal` sees first.
//!
//! eikon: not the kinds of what safe mode excludes, which have no internal
//! kind in eikon (docs/porting.md): `IAND`, `PIAND`, `POW` and
//! the other 107 kinds of `iand`, transcendental functions, `^`, `sqrt`,
//! `int.star-contains` (normaliz), finite fields, floating point, `match`,
//! nullables, separation logic, the extended and higher-order set operators,
//! relations, bags and tables; and the sort kinds `BAG_SORT`,
//! `FINITE_FIELD_SORT`, `FLOATINGPOINT_SORT`, `ROUNDINGMODE_SORT`,
//! `NULLABLE_SORT`. The kinds after them are numbered without them. The
//! `\rst` blocks of the doc comments are fenced as text.

/* -------------------------------------------------------------------------- */
/* Kind                                                                       */
/* -------------------------------------------------------------------------- */

/// The kind of a cvc5 Term.
///
/// \internal
///
/// Note that the API type `cvc5::Kind` roughly corresponds to
/// `cvc5::internal::Kind`, but is a different type. It hides internal kinds
/// that should not be exported to the API, and maps all kinds that we want to
/// export to its corresponding internal kinds. The underlying type of
/// `cvc5::Kind` must be signed (to enable range checks for validity). The size
/// of this type depends on the size of `cvc5::internal::Kind`
/// (`NodeValue::NBITS_KIND`, currently 10 bits, see expr/node_value.h).
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Kind {
    /// Internal kind.
    ///
    /// This kind serves as an abstraction for internal kinds that are not exposed
    /// via the API but may appear in terms returned by API functions, e.g.,
    /// when querying the simplified form of a term.
    ///
    /// ```text
    /// .. note:: Should never be created via the API.
    /// ```
    INTERNAL_KIND = -2,
    /// Undefined kind.
    ///
    /// ```text
    /// .. note:: Should never be exposed or created via the API.
    /// ```
    UNDEFINED_KIND = -1,
    /// Null kind.
    ///
    /// The kind of a null term (Term::Term()).
    ///
    /// ```text
    /// .. note::
    ///
    ///     May not be explicitly created via API functions other than
    ///     :cpp:func:`Term::Term()`.
    /// ```
    NULL_TERM,

    /* Builtin --------------------------------------------------------------- */
    /// The value of an uninterpreted constant.
    ///
    /// ```text
    /// .. note::
    ///
    ///     May be returned as the result of an API call, but terms of this kind
    ///     may not be created explicitly via the API and may not appear in
    ///     assertions.
    /// ```
    UNINTERPRETED_SORT_VALUE,
    /// Equality, chainable.
    ///
    /// - Arity: ``n > 1``
    ///
    ///   - ``1..n:`` Terms of the same Sort
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    EQUAL,
    /// Disequality.
    ///
    /// - Arity: ``n > 1``
    ///
    ///   - ``1..n:`` Terms of the same Sort
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    DISTINCT,
    /// Free constant symbol.
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkConst(const Sort&, const std::optional<std::string>&)
    ///
    /// ```text
    /// .. note::
    ///
    ///     Not permitted in bindings (e.g., :cpp:enumerator:`FORALL`,
    ///     :cpp:enumerator:`EXISTS`).
    /// ```
    CONSTANT,
    /// (Bound) variable.
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkVar(const Sort&, const std::optional<std::string>&)
    ///
    /// ```text
    /// .. note:: Only permitted in bindings and in lambda and quantifier bodies.
    /// ```
    VARIABLE,
    /// A Skolem.
    ///
    /// ```text
    /// .. note::
    ///
    ///     Represents an internally generated term. Information on the skolem is
    ///     available via the calls :cpp:func:`Term::getSkolemId` and
    ///     :cpp:func:`Term::getSkolemIndices`.
    /// ```
    SKOLEM,
    /// Symbolic expression.
    ///
    /// - Arity: ``n > 0``
    ///
    ///   - ``1..n:`` Terms with same sorts
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    ///
    /// ```text
    /// .. warning::
    ///
    ///     This kind is experimental and may be changed or removed in future
    ///     versions.
    /// ```
    SEXPR,
    /// Lambda expression.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1:`` Term of kind :cpp:enumerator:`VARIABLE_LIST`
    ///   - ``2:`` Term of any Sort (the body of the lambda)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    LAMBDA,
    /// Witness.
    ///
    /// The syntax of a witness term is similar to a quantified formula except that
    /// only one variable is allowed.
    /// For example, the term
    /// ```text
    /// .. code:: smtlib
    ///
    ///     (witness ((x S)) F)
    ///
    /// returns an element :math:`x` of Sort :math:`S` and asserts formula
    /// :math:`F`.
    ///
    /// The witness operator behaves like the description operator
    /// (see https://planetmath.org/hilbertsvarepsilonoperator) if there is
    /// no :math:`x` that satisfies :math:`F`. But if such :math:`x` exists, the
    /// witness operator does not enforce the following axiom which ensures
    /// uniqueness up to logical equivalence:
    ///
    /// .. math::
    ///
    ///     \forall x. F \equiv G \Rightarrow witness~x. F =  witness~x. G
    ///
    /// For example, if there are two elements of Sort :math:`S` that satisfy
    /// formula :math:`F`, then the following formula is satisfiable:
    ///
    /// .. code:: smtlib
    ///
    ///     (distinct
    ///        (witness ((x Int)) F)
    ///        (witness ((x Int)) F))
    ///
    /// ```
    ///
    /// - Arity: ``3``
    ///
    ///   - ``1:`` Term of kind :cpp:enumerator:`VARIABLE_LIST`
    ///   - ``2:`` Term of Sort Bool (the body of the witness)
    ///   - ``3:`` (optional) Term of kind :cpp:enumerator:`INST_PATTERN_LIST`
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    ///
    /// ```text
    /// .. note::
    ///
    ///     This kind is primarily used internally, but may be returned in
    ///     models (e.g., for arithmetic terms in non-linear queries). However,
    ///     it is not supported by the parser. Moreover, the user of the API
    ///     should be cautious when using this operator. In general, all witness
    ///     terms ``(witness ((x Int)) F)`` should be such that ``(exists ((x Int))
    ///     F)`` is a valid formula. If this is not the case, then the semantics
    ///     in formulas that use witness terms may be unintuitive. For example,
    ///     the following formula is unsatisfiable:
    ///     ``(or (= (witness ((x Int)) false) 0) (not (= (witness ((x Int))
    ///     false) 0))``, whereas notice that ``(or (= z 0) (not (= z 0)))`` is
    ///     true for any :math:`z`.
    /// ```
    WITNESS,

    /* Boolean --------------------------------------------------------------- */
    /// Boolean constant.
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTrue()
    ///   - TermManager::mkFalse()
    ///   - TermManager::mkBoolean(bool)
    CONST_BOOLEAN,
    /// Logical negation.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of Sort Bool
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    NOT,
    /// Logical conjunction.
    ///
    /// - Arity: ``n > 1``
    ///
    ///   - ``1..n:`` Terms of Sort Bool
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    AND,
    /// Logical implication.
    ///
    /// - Arity: ``n > 1``
    ///
    ///   - ``1..n:`` Terms of Sort Bool
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    IMPLIES,
    /// Logical disjunction.
    ///
    /// - Arity: ``n > 1``
    ///
    ///   - ``1..n:`` Terms of Sort Bool
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    OR,
    /// Logical exclusive disjunction, left associative.
    ///
    /// - Arity: ``n > 1``
    ///
    ///   - ``1..n:`` Terms of Sort Bool
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    XOR,
    /// If-then-else.
    ///
    /// - Arity: ``3``
    ///
    ///   - ``1:`` Term of Sort Bool
    ///   - ``2:`` The 'then' term, Term of any Sort
    ///   - ``3:`` The 'else' term, Term of the same sort as second argument
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    ITE,

    /* UF -------------------------------------------------------------------- */
    /// Application of an uninterpreted function.
    ///
    /// - Arity: ``n > 1``
    ///
    ///   - ``1:`` Function Term
    ///   - ``2..n:`` Function argument instantiation Terms of any first-class Sort
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    APPLY_UF,
    /// Cardinality constraint on uninterpreted sort.
    ///
    /// ```text
    /// Interpreted as a predicate that is true when the cardinality of
    /// uinterpreted Sort :math:`S` is less than or equal to an upper bound.
    /// ```
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkCardinalityConstraint(const Sort&, uint32_t)
    ///
    /// ```text
    /// .. warning:
    ///
    ///     This kind is experimental and may be changed or removed in future
    ///     versions.
    /// ```
    CARDINALITY_CONSTRAINT,
    /// Higher-order applicative encoding of function application, left
    /// associative.
    ///
    /// - Arity: ``n = 2``
    ///
    ///   - ``1:`` Function Term
    ///   - ``2:`` Argument Term of the domain Sort of the function
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    HO_APPLY,

    /* Arithmetic ------------------------------------------------------------ */
    /// Arithmetic addition.
    ///
    /// - Arity: ``n > 1``
    ///
    ///   - ``1..n:`` Terms of Sort Int or Real (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    ADD,
    /// Arithmetic multiplication.
    ///
    /// - Arity: ``n > 1``
    ///
    ///   - ``1..n:`` Terms of Sort Int or Real (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    MULT,
    /// Power of two.
    ///
    /// Operator for raising ``2`` to a non-negative integer power.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of Sort Int
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    POW2,
    /// Log of base two.
    ///
    /// Operator for the inverse of raising ``2`` to a non-negative integer power.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of Sort Int
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    LOG2,
    /// Arithmetic subtraction, left associative.
    ///
    /// - Arity: ``n > 1``
    ///
    ///   - ``1..n:`` Terms of Sort Int or Real (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    SUB,
    /// Arithmetic negation.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of Sort Int or Real
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    NEG,
    /// Real division, division by 0 undefined, left associative.
    ///
    /// - Arity: ``n > 1``
    ///
    ///   - ``1..n:`` Terms of Sort Real
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    DIVISION,
    /// Real division, division by 0 defined to be 0, left associative.
    ///
    /// - Arity: ``n > 1``
    ///
    ///   - ``1..n:`` Terms of Sort Real
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    ///
    /// ```text
    /// .. warning::
    ///
    ///     This kind is experimental and may be changed or removed in future
    ///     versions.
    /// ```
    DIVISION_TOTAL,
    /// Integer division, division by 0 undefined, left associative.
    ///
    /// - Arity: ``n > 1``
    ///
    ///   - ``1..n:`` Terms of Sort Int
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    INTS_DIVISION,
    /// Integer division, division by 0 defined to be 0, left associative.
    ///
    /// - Arity: ``n > 1``
    ///
    ///   - ``1..n:`` Terms of Sort Int
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    ///
    /// ```text
    /// .. warning::
    ///
    ///     This kind is experimental and may be changed or removed in future
    ///     versions.
    /// ```
    INTS_DIVISION_TOTAL,
    /// Integer modulus, modulus by 0 undefined.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1:`` Term of Sort Int
    ///   - ``2:`` Term of Sort Int
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    INTS_MODULUS,
    /// Integer modulus, t modulus by 0 defined to be t.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1:`` Term of Sort Int
    ///   - ``2:`` Term of Sort Int
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    ///
    /// ```text
    /// .. warning::
    ///
    ///     This kind is experimental and may be changed or removed in future
    ///     versions.
    /// ```
    INTS_MODULUS_TOTAL,
    /// Absolute value.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of Sort Int or Real
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    ABS,
    /// ```text
    /// Operator for the divisibility-by-:math:`k` predicate.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of Sort Int
    ///
    /// - Indices: ``1``
    ///
    ///   - ``1:`` The integer :math:`k` to divide by.
    /// ```
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    DIVISIBLE,
    /// Arbitrary-precision rational constant.
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkReal(const std::string&)
    ///   - TermManager::mkReal(int64_t)
    ///   - TermManager::mkReal(int64_t, int64_t)
    CONST_RATIONAL,
    /// Arbitrary-precision integer constant.
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkInteger(const std::string&)
    ///   - TermManager::mkInteger(int64_t)
    CONST_INTEGER,
    /// Less than, chainable.
    ///
    /// - Arity: ``n > 1``
    ///
    ///   - ``1..n:`` Terms of Sort Int or Real (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    LT,
    /// Less than or equal, chainable.
    ///
    /// - Arity: ``n > 1``
    ///
    ///   - ``1..n:`` Terms of Sort Int or Real (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    LEQ,
    /// Greater than, chainable.
    ///
    /// - Arity: ``n > 1``
    ///
    ///   - ``1..n:`` Terms of Sort Int or Real (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    GT,
    /// Greater than or equal, chainable.
    ///
    /// - Arity: ``n > 1``
    ///
    ///   - ``1..n:`` Terms of Sort Int or Real (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    GEQ,
    /// Is-integer predicate.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of Sort Int or Real
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    IS_INTEGER,
    /// Convert Term of sort Int or Real to Int via the floor function.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of Sort Int or Real
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    TO_INTEGER,
    /// Convert Term of Sort Int or Real to Real.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of Sort Int or Real
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    TO_REAL,

    /* BV -------------------------------------------------------------------- */
    /// Fixed-size bit-vector constant.
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkBitVector(uint32_t, uint64_t)
    ///   - TermManager::mkBitVector(uint32_t, const std::string&, uint32_t)
    CONST_BITVECTOR,
    /// Concatenation of two or more bit-vectors.
    ///
    /// - Arity: ``n > 1``
    ///
    ///   - ``1..n:`` Terms of bit-vector Sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_CONCAT,
    /// Bit-wise and.
    ///
    /// - Arity: ``n > 1``
    ///
    ///   - ``1..n:`` Terms of bit-vector Sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_AND,
    /// Bit-wise or.
    ///
    /// - Arity: ``n > 1``
    ///
    ///   - ``1..n:`` Terms of bit-vector Sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_OR,
    /// Bit-wise xor.
    ///
    /// - Arity: ``n > 1``
    ///
    ///   - ``1..n:`` Terms of bit-vector Sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_XOR,
    /// Bit-wise negation.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of bit-vector Sort
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_NOT,
    /// Bit-wise nand.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of bit-vector Sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_NAND,
    /// Bit-wise nor.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of bit-vector Sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_NOR,
    /// Bit-wise xnor, left associative.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of bit-vector Sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_XNOR,
    /// Equality comparison (returns bit-vector of size ``1``).
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of bit-vector Sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_COMP,
    /// Multiplication of two or more bit-vectors.
    ///
    /// - Arity: ``n > 1``
    ///
    ///   - ``1..n:`` Terms of bit-vector Sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_MULT,
    /// Addition of two or more bit-vectors.
    ///
    /// - Arity: ``n > 1``
    ///
    ///   - ``1..n:`` Terms of bit-vector Sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_ADD,
    /// Subtraction of two bit-vectors.
    ///
    /// - Arity: ``n > 1``
    ///
    ///   - ``1..n:`` Terms of bit-vector Sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_SUB,
    /// Negation of a bit-vector (two's complement).
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of bit-vector Sort
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_NEG,
    /// Unsigned bit-vector division.
    ///
    /// Truncates towards ``0``. If the divisor is zero, the result is all ones.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of bit-vector Sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_UDIV,
    /// Unsigned bit-vector remainder.
    ///
    /// Remainder from unsigned bit-vector division. If the modulus is zero, the
    /// result is the dividend.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of bit-vector Sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_UREM,
    /// Signed bit-vector division.
    ///
    /// Two's complement signed division of two bit-vectors. If the divisor is
    /// zero and the dividend is positive, the result is all ones. If the divisor
    /// is zero and the dividend is negative, the result is one.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of bit-vector Sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_SDIV,
    /// Signed bit-vector remainder (sign follows dividend).
    ///
    /// Two's complement signed remainder of two bit-vectors where the sign
    /// follows the dividend. If the modulus is zero, the result is the dividend.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of bit-vector Sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_SREM,
    /// Signed bit-vector remainder (sign follows divisor).
    ///
    /// Two's complement signed remainder where the sign follows the divisor. If
    /// the modulus is zero, the result is the dividend.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of bit-vector Sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_SMOD,
    /// Bit-vector shift left.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of bit-vector Sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_SHL,
    /// Bit-vector logical shift right.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of bit-vector Sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_LSHR,
    /// Bit-vector arithmetic shift right.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of bit-vector Sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_ASHR,
    /// Bit-vector unsigned less than.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of bit-vector Sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_ULT,
    /// Bit-vector unsigned less than or equal.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of bit-vector Sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_ULE,
    /// Bit-vector unsigned greater than.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of bit-vector Sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_UGT,
    /// Bit-vector unsigned greater than or equal.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of bit-vector Sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_UGE,
    /// Bit-vector signed less than.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of bit-vector Sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_SLT,
    /// Bit-vector signed less than or equal.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of bit-vector Sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_SLE,
    /// Bit-vector signed greater than.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of bit-vector Sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_SGT,
    /// Bit-vector signed greater than or equal.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of bit-vector Sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_SGE,
    /// Bit-vector unsigned less than returning a bit-vector of size 1.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of bit-vector Sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_ULTBV,
    /// Bit-vector signed less than returning a bit-vector of size ``1``.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of bit-vector Sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_SLTBV,
    /// Bit-vector if-then-else.
    ///
    /// Same semantics as regular ITE, but condition is bit-vector of size ``1``.
    ///
    /// - Arity: ``3``
    ///
    ///   - ``1:`` Term of bit-vector Sort of size `1`
    ///   - ``1..3:`` Terms of bit-vector sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_ITE,
    /// Bit-vector redor.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of bit-vector Sort
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_REDOR,
    /// Bit-vector redand.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of bit-vector Sort
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_REDAND,
    /// Bit-vector negation overflow detection.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of bit-vector Sort
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_NEGO,
    /// Bit-vector unsigned addition overflow detection.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of bit-vector Sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_UADDO,
    /// Bit-vector signed addition overflow detection.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of bit-vector Sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_SADDO,
    /// Bit-vector unsigned multiplication overflow detection.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of bit-vector Sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_UMULO,
    /// Bit-vector signed multiplication overflow detection.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of bit-vector Sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_SMULO,
    /// Bit-vector unsigned subtraction overflow detection.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of bit-vector Sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_USUBO,
    /// Bit-vector signed subtraction overflow detection.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of bit-vector Sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_SSUBO,
    /// Bit-vector signed division overflow detection.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of bit-vector Sort (sorts must match)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_SDIVO,
    /// Bit-vector extract.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of bit-vector Sort
    ///
    /// - Indices: ``2``
    ///
    ///   - ``1:`` The upper bit index.
    ///   - ``2:`` The lower bit index.
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_EXTRACT,
    /// Bit-vector repeat.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of bit-vector Sort
    ///
    /// - Indices: ``1``
    ///
    ///   - ``1:`` The number of times to repeat the given term.
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_REPEAT,
    /// Bit-vector zero extension.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of bit-vector Sort
    ///
    /// - Indices: ``1``
    ///
    ///   - ``1:`` The number of zeroes to extend the given term with.
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_ZERO_EXTEND,
    /// Bit-vector sign extension.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of bit-vector Sort
    ///
    /// - Indices: ``1``
    ///
    ///   - ``1:`` The number of bits (of the value of the sign bit) to extend the given term with.
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_SIGN_EXTEND,
    /// Bit-vector rotate left.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of bit-vector Sort
    ///
    /// - Indices: ``1``
    ///
    ///   - ``1:`` The number of bits to rotate the given term left.
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_ROTATE_LEFT,
    /// Bit-vector rotate right.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of bit-vector Sort
    ///
    /// - Indices: ``1``
    ///
    ///   - ``1:`` The number of bits to rotate the given term right.
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_ROTATE_RIGHT,
    /// Conversion from Int to bit-vector.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of Sort Int
    ///
    /// - Indices: ``1``
    ///
    ///   - ``1:`` The size of the bit-vector to convert to.
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    INT_TO_BITVECTOR,
    /// Bit-vector conversion to (non-negative) integer.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of bit-vector Sort
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    ///
    /// ```text
    /// .. note::  This kind is deprecated and replaced by
    ///            :cpp:enumerator:`BITVECTOR_UBV_TO_INT`.
    ///            It will be removed in a future
    ///            release.
    /// ```
    BITVECTOR_TO_NAT,
    /// Bit-vector conversion, unsigned bit-vector to integer.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of bit-vector Sort
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_UBV_TO_INT,
    /// Bit-vector conversion, signed bit-vector to integer.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of bit-vector Sort
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    BITVECTOR_SBV_TO_INT,
    /// Converts a list of Bool terms to a bit-vector.
    ///
    /// - Arity: ``n > 0``
    ///
    ///   - ``1..n:`` Terms of Sort Bool
    ///
    /// ```text
    /// .. note::
    ///
    ///     May be returned as the result of an API call, but terms of this kind
    ///     may not be created explicitly via the API and may not appear in
    ///     assertions.
    /// ```
    BITVECTOR_FROM_BOOLS,
    /// Retrieves the bit at the given index from a bit-vector as a Bool term.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of bit-vector Sort
    ///
    /// - Indices: ``1``
    ///
    ///   - ``1:`` The bit index
    ///
    /// ```text
    /// .. note::
    ///
    ///     May be returned as the result of an API call, but terms of this kind
    ///     may not be created explicitly via the API and may not appear in
    ///     assertions.
    /// ```
    BITVECTOR_BIT,

    /* Arrays ---------------------------------------------------------------- */
    /// Array select.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1:`` Term of array Sort
    ///   - ``2:`` Term of array index Sort
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    SELECT,
    /// Array store.
    ///
    /// - Arity: ``3``
    ///
    ///   - ``1:`` Term of array Sort
    ///   - ``2:`` Term of array index Sort
    ///   - ``3:`` Term of array element Sort
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    STORE,
    /// Constant array.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1:`` Term of array Sort
    ///   - ``2:`` Term of array element Sort (value)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    CONST_ARRAY,

    /* Datatypes ------------------------------------------------------------- */
    /// Datatype constructor application.
    ///
    /// - Arity: ``n > 0``
    ///
    ///   - ``1:`` DatatypeConstructor Term (see DatatypeConstructor::getTerm() const)
    ///   - ``2..n:`` Terms of the Sorts of the selectors of the constructor (the arguments to the constructor)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    APPLY_CONSTRUCTOR,
    /// Datatype selector application.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1:`` DatatypeSelector Term (see DatatypeSelector::getTerm() const)
    ///   - ``2:`` Term of the codomain Sort of the selector
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    ///
    /// ```text
    /// .. note:: Undefined if misapplied.
    /// ```
    APPLY_SELECTOR,
    /// Datatype tester application.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1:`` Datatype tester Term (see DatatypeConstructor::getTesterTerm() const)
    ///   - ``2:`` Term of Datatype Sort (DatatypeConstructor must belong to this Datatype Sort)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    APPLY_TESTER,
    /// Datatype update application.
    ///
    /// - Arity: ``3``
    ///
    ///   - ``1:`` Datatype updater Term (see DatatypeSelector::getUpdaterTerm() const)
    ///   - ``2:`` Term of Datatype Sort (DatatypeSelector of the updater must belong to a constructor of this Datatype Sort)
    ///   - ``3:`` Term of the codomain Sort of the selector (the Term to update the field of the datatype term with)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    ///
    /// ```text
    /// .. note:: Does not change the datatype argument if misapplied.
    /// ```
    APPLY_UPDATER,
    /// Tuple projection.
    ///
    /// This operator takes a tuple as an argument and returns a tuple obtained by
    /// concatenating components of its argument at the provided indices.
    ///
    /// For example,
    /// ```text
    /// .. code:: smtlib
    ///
    ///     ((_ tuple.project 1 2 2 3 1) (tuple 10 20 30 40))
    /// ```
    /// yields
    /// ```text
    /// .. code:: smtlib
    ///
    ///     (tuple 20 30 30 40 20)
    /// ```
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of tuple Sort
    ///
    /// - Indices: ``n``
    ///
    ///   - ``1..n:`` The tuple indices to project
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    TUPLE_PROJECT,

    /* Sets ------------------------------------------------------------------ */
    /// Empty set.
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkEmptySet(const Sort&)
    SET_EMPTY,
    /// Set union.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of set Sort
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    SET_UNION,
    /// Set intersection.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of set Sort
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    SET_INTER,
    /// Set subtraction.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of set Sort
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    SET_MINUS,
    /// Subset predicate.
    ///
    /// Determines if the first set is a subset of the second set.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of set Sort
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    SET_SUBSET,
    /// Set membership predicate.
    ///
    /// Determines if the given set element is a member of the second set.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1:`` Term of any Sort (must match the element Sort of the given set Term)
    ///   - ``2:`` Term of set Sort
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    SET_MEMBER,
    /// Singleton set.
    ///
    /// Construct a singleton set from an element given as a parameter.
    /// The returned set has the same Sort as the element.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of any Sort (the set element)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    SET_SINGLETON,
    /// The set obtained by inserting elements, right associative.
    ///
    /// - Arity: ``n > 1``
    ///
    ///   - ``1..n-1:`` Terms of any Sort (must match the element sort of the given set Term)
    ///   - ``n:`` Term of set Sort
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    ///
    /// ```text
    /// .. note::
    ///
    ///     Similar to :cpp:enumerator:`IMPLIES`, terms of this kind with more
    ///     than two arguments are constructed as nested binary applications,
    ///     e.g. ``(set.insert a b S)`` is constructed as
    ///     ``(set.insert a (set.insert b S))``.
    /// ```
    SET_INSERT,
    /// Set cardinality.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of set Sort
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    SET_CARD,
    /// Set choose.
    ///
    /// ```text
    /// Select an element from a given set. For a set :math:`A = \{x\}`, the term
    /// (set.choose :math:`A`) is equivalent to the term :math:`x_1`. For an empty
    /// set, it is an arbitrary value. For a set with cardinality > 1, it will
    /// deterministically return an element in :math:`A`.
    /// ```
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of set Sort
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    ///
    /// ```text
    /// .. warning::
    ///
    ///     This kind is experimental and may be changed or removed in future
    ///     versions.
    /// ```
    SET_CHOOSE,
    /// Set is empty tester.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of set Sort
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    ///
    /// ```text
    /// .. warning::
    ///
    ///     This kind is experimental and may be changed or removed in future
    ///     versions.
    /// ```
    SET_IS_EMPTY,
    /// Set is singleton tester.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of set Sort
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    ///
    /// ```text
    /// .. warning::
    ///
    ///     This kind is experimental and may be changed or removed in future
    ///     versions.
    /// ```
    SET_IS_SINGLETON,

    /* Strings --------------------------------------------------------------- */
    /// String concat.
    ///
    /// - Arity: ``n > 1``
    ///
    ///   - ``1..n:`` Terms of Sort String
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    STRING_CONCAT,
    /// String membership.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1:`` Term of Sort String
    ///   - ``2:`` Term of Sort RegLan
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    STRING_IN_REGEXP,
    /// String length.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of Sort String
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    STRING_LENGTH,
    /// String substring.
    ///
    /// ```text
    /// Extracts a substring, starting at index :math:`i` and of length :math:`l`,
    /// from a string :math:`s`.  If the start index is negative, the start index
    /// is greater than the length of the string, or the length is negative, the
    /// result is the empty string.
    ///
    /// - Arity: ``3``
    ///
    ///   - ``1:`` Term of Sort String
    ///   - ``2:`` Term of Sort Int (index :math:`i`)
    ///   - ``3:`` Term of Sort Int (length :math:`l`)
    /// ```
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    STRING_SUBSTR,
    /// String update.
    ///
    /// ```text
    /// Updates a string :math:`s` by replacing its context starting at an index
    /// with string :math:`t`. If the start index is negative, the start index is
    /// greater than the length of the string, the result is :math:`s`. Otherwise,
    /// the length of the original string is preserved.
    ///
    /// - Arity: ``3``
    ///
    ///   - ``1:`` Term of Sort String
    ///   - ``2:`` Term of Sort Int (index :math:`i`)
    ///   - ``3:`` Term of Sort Strong (replacement string :math:`t`)
    /// ```
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    STRING_UPDATE,
    /// String character at.
    ///
    /// ```text
    /// Returns the character at index :math:`i` from a string :math:`s`. If the
    /// index is negative or the index is greater than the length of the string,
    /// the result is the empty string. Otherwise the result is a string of
    /// length 1.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1:`` Term of Sort String (string :math:`s`)
    ///   - ``2:`` Term of Sort Int (index :math:`i`)
    /// ```
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    STRING_CHARAT,
    /// String contains.
    ///
    /// ```text
    /// Determines whether a string :math:`s_1` contains another string
    /// :math:`s_2`. If :math:`s_2` is empty, the result is always ``true``.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1:`` Term of Sort String (the string :math:`s_1`)
    ///   - ``2:`` Term of Sort String (the string :math:`s_2`)
    /// ```
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    STRING_CONTAINS,
    /// String index-of.
    ///
    /// ```text
    /// Returns the index of a substring :math:`s_2` in a string :math:`s_1`
    /// starting at index :math:`i`. If the index is negative or greater than the
    /// length of string :math:`s_1` or the substring :math:`s_2` does not appear
    /// in string :math:`s_1` after index :math:`i`, the result is -1.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1:`` Term of Sort String (substring :math:`s_1`)
    ///   - ``2:`` Term of Sort String (substring :math:`s_2`)
    ///   - ``3:`` Term of Sort Int (index :math:`i`)
    /// ```
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    STRING_INDEXOF,
    /// String index-of regular expression match.
    ///
    /// ```text
    /// Returns the first match of a regular expression :math:`r` in a
    /// string :math:`s`. If the index is negative or greater than the length of
    /// string :math:`s_1`, or :math:`r` does not match a substring in :math:`s`
    /// after index :math:`i`, the result is -1.
    ///
    /// - Arity: ``3``
    ///
    ///   - ``1:`` Term of Sort String (string :math:`s`)
    ///   - ``2:`` Term of Sort RegLan (regular expression :math:`r`)
    ///   - ``3:`` Term of Sort Int (index :math:`i`)
    /// ```
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    STRING_INDEXOF_RE,
    /// String replace.
    ///
    /// ```text
    /// Replaces a string :math:`s_2` in a string :math:`s_1` with string
    /// :math:`s_3`. If :math:`s_2` does not appear in :math:`s_1`, :math:`s_1` is
    /// returned unmodified.
    ///
    /// - Arity: ``3``
    ///
    ///   - ``1:`` Term of Sort String (string :math:`s_1`)
    ///   - ``2:`` Term of Sort String (string :math:`s_2`)
    ///   - ``3:`` Term of Sort String (string :math:`s_3`)
    /// ```
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    STRING_REPLACE,
    /// String replace all.
    ///
    /// ```text
    /// Replaces all occurrences of a string :math:`s_2` in a string :math:`s_1`
    /// with string :math:`s_3`. If :math:`s_2` does not appear in :math:`s_1`,
    /// :math:`s_1` is returned unmodified.
    ///
    /// - Arity: ``3``
    ///
    ///   - ``1:`` Term of Sort String (:math:`s_1`)
    ///   - ``2:`` Term of Sort String (:math:`s_2`)
    ///   - ``3:`` Term of Sort String (:math:`s_3`)
    /// ```
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    STRING_REPLACE_ALL,
    /// String replace regular expression match.
    ///
    /// ```text
    /// Replaces the first match of a regular expression :math:`r` in
    /// string :math:`s_1` with string :math:`s_2`. If :math:`r` does not match a
    /// substring of :math:`s_1`, :math:`s_1` is returned unmodified.
    ///
    /// - Arity: ``3``
    ///
    ///   - ``1:`` Term of Sort String (:math:`s_1`)
    ///   - ``2:`` Term of Sort RegLan
    ///   - ``3:`` Term of Sort String (:math:`s_2`)
    /// ```
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    STRING_REPLACE_RE,
    /// String replace all regular expression matches.
    ///
    /// ```text
    /// Replaces all matches of a regular expression :math:`r` in string
    /// :math:`s_1` with string :math:`s_2`. If :math:`r` does not match a
    /// substring of :math:`s_1`, string :math:`s_1` is returned unmodified.
    ///
    /// - Arity: ``3``
    ///
    ///   - ``1:`` Term of Sort String (:math:`s_1`)
    ///   - ``2:`` Term of Sort RegLan
    ///   - ``3:`` Term of Sort String (:math:`s_2`)
    /// ```
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    STRING_REPLACE_RE_ALL,
    /// String to lower case.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of Sort String
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    STRING_TO_LOWER,
    /// String to upper case.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of Sort String
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    STRING_TO_UPPER,
    /// String reverse.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of Sort String
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    STRING_REV,
    /// String to code.
    ///
    /// Returns the code point of a string if it has length one, or returns `-1`
    /// otherwise.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of Sort String
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    STRING_TO_CODE,
    /// String from code.
    ///
    /// Returns a string containing a single character whose code point matches
    /// the argument to this function, or the empty string if the argument is
    /// out-of-bounds.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of Sort Int
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    STRING_FROM_CODE,
    /// String less than.
    ///
    /// ```text
    /// Returns true if string :math:`s_1` is (strictly) less than :math:`s_2`
    /// based on a lexiographic ordering over code points.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1:`` Term of Sort String (:math:`s_1`)
    ///   - ``2:`` Term of Sort String (:math:`s_2`)
    /// ```
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    STRING_LT,
    /// String less than or equal.
    ///
    /// ```text
    /// Returns true if string :math:`s_1` is less than or equal to :math:`s_2`
    /// based on a lexiographic ordering over code points.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1:`` Term of Sort String (:math:`s_1`)
    ///   - ``2:`` Term of Sort String (:math:`s_2`)
    /// ```
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    STRING_LEQ,
    /// String prefix-of.
    ///
    /// ```text
    /// Determines whether a string :math:`s_1` is a prefix of string :math:`s_2`.
    /// If string s1 is empty, this operator returns ``true``.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1:`` Term of Sort String (:math:`s_1`)
    ///   - ``2:`` Term of Sort String (:math:`s_2`)
    /// ```
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    STRING_PREFIX,
    /// String suffix-of.
    ///
    /// ```text
    /// Determines whether a string :math:`s_1` is a suffix of the second string.
    /// If string :math:`s_1` is empty, this operator returns ``true``.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1:`` Term of Sort String (:math:`s_1`)
    ///   - ``2:`` Term of Sort String (:math:`s_2`)
    /// ```
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    STRING_SUFFIX,
    /// String is-digit.
    ///
    /// Returns true if given string is a digit (it is one of ``"0"``, ...,
    /// ``"9"``).
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of Sort String
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    STRING_IS_DIGIT,
    /// Conversion from Int to String.
    ///
    /// If the integer is negative this operator returns the empty string.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of Sort Int
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    STRING_FROM_INT,
    /// String to integer (total function).
    ///
    /// If the string does not contain an integer or the integer is negative, the
    /// operator returns `-1`.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of Sort Int
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    STRING_TO_INT,
    /// Constant string.
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkString(const std::string&, bool)
    ///   - TermManager::mkString(const std::u32string&)
    CONST_STRING,
    /// Conversion from string to regexp.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of Sort String
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    STRING_TO_REGEXP,
    /// Regular expression concatenation.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of Sort RegLan
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    REGEXP_CONCAT,
    /// Regular expression union.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of Sort RegLan
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    REGEXP_UNION,
    /// Regular expression intersection.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of Sort RegLan
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    REGEXP_INTER,
    /// Regular expression difference.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1..2:`` Terms of Sort RegLan
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    REGEXP_DIFF,
    /// Regular expression \*.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of Sort RegLan
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    REGEXP_STAR,
    /// Regular expression +.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of Sort RegLan
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    REGEXP_PLUS,
    /// Regular expression ?.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of Sort RegLan
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    REGEXP_OPT,
    /// Regular expression range.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1:`` Term of Sort String (lower bound character for the range)
    ///   - ``2:`` Term of Sort String (upper bound character for the range)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    REGEXP_RANGE,
    /// Operator for regular expression repeat.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of Sort RegLan
    ///
    /// - Indices: ``1``
    ///
    ///   - ``1:`` The number of repetitions
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    REGEXP_REPEAT,
    /// Regular expression loop.
    ///
    /// Regular expression loop from lower bound to upper bound number of
    /// repetitions.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of Sort RegLan
    ///
    /// - Indices: ``1``
    ///
    ///   - ``1:`` The lower bound
    ///   - ``2:`` The upper bound
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    REGEXP_LOOP,
    /// Regular expression none.
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkRegexpNone()
    REGEXP_NONE,
    /// Regular expression all.
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkRegexpAll()
    REGEXP_ALL,
    /// Regular expression all characters.
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkRegexpAllchar()
    REGEXP_ALLCHAR,
    /// Regular expression complement.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of Sort RegLan
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    REGEXP_COMPLEMENT,
    /// Sequence concat.
    ///
    /// - Arity: ``n > 1``
    ///
    ///   - ``1..n:`` Terms of sequence Sort
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    SEQ_CONCAT,
    /// Sequence length.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of sequence Sort
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    SEQ_LENGTH,
    /// Sequence extract.
    ///
    /// ```text
    /// Extracts a subsequence, starting at index :math:`i` and of length :math:`l`,
    /// from a sequence :math:`s`.  If the start index is negative, the start index
    /// is greater than the length of the sequence, or the length is negative, the
    /// result is the empty sequence.
    ///
    /// - Arity: ``3``
    ///
    ///   - ``1:`` Term of sequence Sort
    ///   - ``2:`` Term of Sort Int (index :math:`i`)
    ///   - ``3:`` Term of Sort Int (length :math:`l`)
    /// ```
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    SEQ_EXTRACT,
    /// Sequence update.
    ///
    /// ```text
    /// Updates a sequence :math:`s` by replacing its context starting at an index
    /// with string :math:`t`. If the start index is negative, the start index is
    /// greater than the length of the sequence, the result is :math:`s`.
    /// Otherwise, the length of the original sequence is preserved.
    ///
    /// - Arity: ``3``
    ///
    ///   - ``1:`` Term of sequence Sort
    ///   - ``2:`` Term of Sort Int (index :math:`i`)
    ///   - ``3:`` Term of sequence Sort (replacement sequence :math:`t`)
    /// ```
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    SEQ_UPDATE,
    /// Sequence element at.
    ///
    /// ```text
    /// Returns the element at index :math:`i` from a sequence :math:`s`. If the index
    /// is negative or the index is greater or equal to the length of the
    /// sequence, the result is the empty sequence. Otherwise the result is a
    /// sequence of length ``1``.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1:`` Term of sequence Sort
    ///   - ``2:`` Term of Sort Int (index :math:`i`)
    /// ```
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    SEQ_AT,
    /// Sequence contains.
    ///
    /// ```text
    /// Checks whether a sequence :math:`s_1` contains another sequence
    /// :math:`s_2`. If :math:`s_2` is empty, the result is always ``true``.
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1:`` Term of sequence Sort (:math:`s_1`)
    ///   - ``2:`` Term of sequence Sort (:math:`s_2`)
    /// ```
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    SEQ_CONTAINS,
    /// Sequence index-of.
    ///
    /// ```text
    /// Returns the index of a subsequence :math:`s_2` in a sequence :math:`s_1`
    /// starting at index :math:`i`. If the index is negative or greater than the
    /// length of sequence :math:`s_1` or the subsequence :math:`s_2` does not
    /// appear in sequence :math:`s_1` after index :math:`i`, the result is -1.
    ///
    /// - Arity: ``3``
    ///
    ///   - ``1:`` Term of sequence Sort (:math:`s_1`)
    ///   - ``2:`` Term of sequence Sort (:math:`s_2`)
    ///   - ``3:`` Term of Sort Int (:math:`i`)
    /// ```
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    SEQ_INDEXOF,
    /// Sequence replace.
    ///
    /// ```text
    /// Replaces the first occurrence of a sequence :math:`s_2` in a
    /// sequence :math:`s_1` with sequence :math:`s_3`. If :math:`s_2` does not
    /// appear in :math:`s_1`, :math:`s_1` is returned unmodified.
    ///
    /// - Arity: ``3``
    ///
    ///   - ``1:`` Term of sequence Sort (:math:`s_1`)
    ///   - ``2:`` Term of sequence Sort (:math:`s_2`)
    ///   - ``3:`` Term of sequence Sort (:math:`s_3`)
    /// ```
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    SEQ_REPLACE,
    /// Sequence replace all.
    ///
    /// ```text
    /// Replaces all occurrences of a sequence :math:`s_2` in a sequence
    /// :math:`s_1` with sequence :math:`s_3`. If :math:`s_2` does not appear in
    /// :math:`s_1`, sequence :math:`s_1` is returned unmodified.
    ///
    /// - Arity: ``3``
    ///
    ///   - ``1:`` Term of sequence Sort (:math:`s_1`)
    ///   - ``2:`` Term of sequence Sort (:math:`s_2`)
    ///   - ``3:`` Term of sequence Sort (:math:`s_3`)
    /// ```
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    SEQ_REPLACE_ALL,
    /// Sequence reverse.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of sequence Sort
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    SEQ_REV,
    /// Sequence prefix-of.
    ///
    /// ```text
    /// Checks whether a sequence :math:`s_1` is a prefix of sequence :math:`s_2`.
    /// If sequence :math:`s_1` is empty, this operator returns ``true``.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of sequence Sort (:math:`s_1`)
    ///   - ``2:`` Term of sequence Sort (:math:`s_2`)
    /// ```
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    SEQ_PREFIX,
    /// Sequence suffix-of.
    ///
    /// ```text
    /// Checks whether a sequence :math:`s_1` is a suffix of sequence :math:`s_2`.
    /// If sequence :math:`s_1` is empty, this operator returns ``true``.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of sequence Sort (:math:`s_1`)
    ///   - ``2:`` Term of sequence Sort (:math:`s_2`)
    /// ```
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    SEQ_SUFFIX,
    /// Constant sequence.
    ///
    /// A constant sequence is a term that is equivalent to:
    /// ```text
    /// .. code:: smtlib
    ///
    ///     (seq.++ (seq.unit c1) ... (seq.unit cn))
    ///
    /// where :math:`n \leq 0` and :math:`c_1, \dots, c_n` are constants of some
    /// sort. The elements can be extracted with Term::getSequenceValue().
    /// ```
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkEmptySequence(const Sort&)
    CONST_SEQUENCE,
    /// Sequence unit.
    ///
    /// Corresponds to a sequence of length one with the given term.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of any Sort (the element term)
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    SEQ_UNIT,
    /// Sequence nth.
    ///
    /// Corresponds to the nth element of a sequence.
    ///
    /// ```text
    /// - Arity: ``2``
    ///
    ///   - ``1:`` Term of sequence Sort
    ///   - ``2:`` Term of Sort Int (:math:`n`)
    /// ```
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    SEQ_NTH,

    /* Quantifiers ----------------------------------------------------------- */
    /// Universally quantified formula.
    ///
    /// ```text
    /// - Arity: ``3``
    ///
    ///   - ``1:`` Term of Kind :cpp:enumerator:`VARIABLE_LIST`
    ///   - ``2:`` Term of Sort Bool (the quantifier body)
    ///   - ``3:`` (optional) Term of Kind :cpp:enumerator:`INST_PATTERN`
    /// ```
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    FORALL,
    /// Existentially quantified formula.
    ///
    /// ```text
    /// - Arity: ``3``
    ///
    ///   - ``1:`` Term of Kind :cpp:enumerator:`VARIABLE_LIST`
    ///   - ``2:`` Term of Sort Bool (the quantifier body)
    ///   - ``3:`` (optional) Term of Kind :cpp:enumerator:`INST_PATTERN`
    /// ```
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    EXISTS,
    /// Variable list.
    ///
    /// A list of variables (used to bind variables under a quantifier)
    ///
    /// ```text
    /// - Arity: ``n > 0``
    ///
    ///   - ``1..n:`` Terms of Kind :cpp:enumerator:`VARIABLE`
    /// ```
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    VARIABLE_LIST,
    /// Instantiation pattern.
    ///
    /// Specifies a (list of) terms to be used as a pattern for quantifier
    /// instantiation.
    ///
    /// - Arity: ``n > 0``
    ///
    ///   - ``1..n:`` Terms of any Sort
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    ///
    /// ```text
    /// .. note::
    ///
    ///     Should only be used as a child of :cpp:enumerator:`INST_PATTERN_LIST`.
    /// ```
    INST_PATTERN,
    /// Instantiation no-pattern.
    ///
    /// Specifies a term that should not be used as a pattern for quantifier
    /// instantiation.
    ///
    /// - Arity: ``1``
    ///
    ///   - ``1:`` Term of any Sort
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    ///
    /// ```text
    /// .. note::
    ///
    ///     Should only be used as a child of :cpp:enumerator:`INST_PATTERN_LIST`.
    /// ```
    INST_NO_PATTERN,
    /// Instantiation pool annotation.
    ///
    /// Specifies an annotation for pool based instantiation.
    ///
    /// In detail, pool symbols can be declared via the method
    ///  - Solver::declarePool(const std::string&, const Sort&, const std::vector<Term>&) const
    ///
    /// A pool symbol represents a set of terms of a given sort. An instantiation
    /// pool annotation should either:
    /// (1) have child sets matching the types of the quantified formula,
    /// (2) have a child set of tuple type whose component types match the types
    /// of the quantified formula.
    ///
    /// For an example of (1), for a quantified formula:
    ///
    /// ```text
    /// .. code:: lisp
    ///
    ///     (FORALL (VARIABLE_LIST x y) F (INST_PATTERN_LIST (INST_POOL p q)))
    ///
    /// if :math:`x` and :math:`y` have Sorts :math:`S_1` and :math:`S_2`, then
    /// pool symbols :math:`p` and :math:`q` should have Sorts (Set :math:`S_1`)
    /// and (Set :math:`S_2`), respectively. This annotation specifies that the
    /// quantified formula above should be instantiated with the product of all
    /// terms that occur in the sets :math:`p` and :math:`q`.
    /// ```
    ///
    /// Alternatively, as an example of (2), for a quantified formula:
    ///
    /// ```text
    /// .. code:: lisp
    ///
    ///     (FORALL (VARIABLE_LIST x y) F (INST_PATTERN_LIST (INST_POOL s)))
    ///
    /// :math:`s` should have Sort (Set (Tuple :math:`S_1` :math:`S_2`)). This
    /// annotation specifies that the quantified formula above should be
    /// instantiated with the pairs of values in :math:`s`.
    ///
    /// - Arity: ``n > 0``
    ///
    ///   - ``1..n:`` Terms that comprise the pools, which are one-to-one with the variables of the quantified formula to be instantiated
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    ///
    /// .. warning::
    ///
    ///     This kind is experimental and may be changed or removed in future
    ///     versions.
    ///
    /// .. note::
    ///
    ///     Should only be used as a child of :cpp:enumerator:`INST_PATTERN_LIST`.
    /// ```
    INST_POOL,
    /// A instantantiation-add-to-pool annotation.
    ///
    /// An instantantiation-add-to-pool annotation indicates that when a quantified
    /// formula is instantiated, the instantiated version of a term should be
    /// added to the given pool.
    ///
    /// For example, consider a quantified formula:
    ///
    /// ```text
    /// .. code:: lisp
    ///
    ///     (FORALL (VARIABLE_LIST x) F
    ///             (INST_PATTERN_LIST (INST_ADD_TO_POOL (ADD x 1) p)))
    ///
    /// where assume that :math:`x` has type Int. When this quantified formula is
    /// instantiated with, e.g., the term :math:`t`, the term ``(ADD t 1)`` is
    /// added to pool :math:`p`.
    /// ```
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1:`` The Term whose free variables are bound by the quantified formula.
    ///   - ``2:`` The pool to add to, whose Sort should be a set of elements that match the Sort of the first argument.
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    ///
    /// ```text
    /// .. warning::
    ///
    ///     This kind is experimental and may be changed or removed in future
    ///     versions.
    ///
    /// .. note::
    ///
    ///     Should only be used as a child of :cpp:enumerator:`INST_PATTERN_LIST`.
    /// ```
    INST_ADD_TO_POOL,
    /// A skolemization-add-to-pool annotation.
    ///
    /// An skolemization-add-to-pool annotation indicates that when a quantified
    /// formula is skolemized, the skolemized version of a term should be added to
    /// the given pool.
    ///
    /// For example, consider a quantified formula:
    ///
    /// ```text
    /// .. code:: lisp
    ///
    ///     (FORALL (VARIABLE_LIST x) F
    ///             (INST_PATTERN_LIST (SKOLEM_ADD_TO_POOL (ADD x 1) p)))
    ///
    /// where assume that :math:`x` has type Int. When this quantified formula is
    /// skolemized, e.g., with :math:`k` of type Int, then the term ``(ADD k 1)``
    /// is added to the pool :math:`p`.
    /// ```
    ///
    /// - Arity: ``2``
    ///
    ///   - ``1:`` The Term whose free variables are bound by the quantified formula.
    ///   - ``2:`` The pool to add to, whose Sort should be a set of elements that match the Sort of the first argument.
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    ///
    /// ```text
    /// .. warning::
    ///
    ///     This kind is experimental and may be changed or removed in future
    ///     versions.
    ///
    /// .. note::
    ///
    ///     Should only be used as a child of :cpp:enumerator:`INST_PATTERN_LIST`.
    /// ```
    SKOLEM_ADD_TO_POOL,
    /// Instantiation attribute.
    ///
    /// Specifies a custom property for a quantified formula given by a
    /// term that is ascribed a user attribute.
    ///
    /// - Arity: ``n > 0``
    ///
    ///   - ``1:`` Term of Kind :cpp:enumerator:`CONST_STRING` (the keyword of the attribute)
    ///   - ``2...n:`` Terms representing the values of the attribute
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    ///
    /// ```text
    /// .. note::
    ///
    ///     Should only be used as a child of :cpp:enumerator:`INST_PATTERN_LIST`.
    /// ```
    INST_ATTRIBUTE,
    /// A list of instantiation patterns, attributes or annotations.
    ///
    /// ```text
    /// - Arity: ``n > 1``
    ///
    ///   - ``1..n:`` Terms of Kind :cpp:enumerator:`INST_PATTERN`, :cpp:enumerator:`INST_NO_PATTERN`, :cpp:enumerator:`INST_POOL`, :cpp:enumerator:`INST_ADD_TO_POOL`, :cpp:enumerator:`SKOLEM_ADD_TO_POOL`, :cpp:enumerator:`INST_ATTRIBUTE`
    /// ```
    ///
    /// - Create Term of this Kind with:
    ///
    ///   - TermManager::mkTerm(Kind, const std::vector<Term>&)
    ///   - TermManager::mkTerm(const Op&, const std::vector<Term>&)
    ///
    /// - Create Op of this kind with:
    ///
    ///   - TermManager::mkOp(Kind, const std::vector<uint32_t>&)
    INST_PATTERN_LIST,

    /* ----------------------------------------------------------------------- */
    /// Marks the upper-bound of this enumeration.
    LAST_KIND,
}

/// `std::hash<cvc5::Kind>`, defined in src/api/cpp/cvc5.rs.
pub struct KindHashFunction;

/* -------------------------------------------------------------------------- */
/* SortKind */
/* -------------------------------------------------------------------------- */

/// The kind of a cvc5 Sort.
///
/// \internal
///
/// Note that the API type `cvc5::SortKind` roughly corresponds to
/// `cvc5::internal::Kind`, but is a different type. It hides internal kinds
/// that should not be exported to the API, and maps all kinds that we want to
/// export to its corresponding internal kinds. The underlying type of
/// `cvc5::Kind` must be signed (to enable range checks for validity). The size
/// of this type depends on the size of `cvc5::internal::Kind`
/// (`NodeValue::NBITS_KIND`, currently 10 bits, see expr/node_value.h).
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum SortKind {
    /// Internal kind.
    ///
    /// This kind serves as an abstraction for internal kinds that are not exposed
    /// via the API but may appear in terms returned by API functions, e.g.,
    /// when querying the simplified form of a term.
    ///
    /// ```text
    /// .. note:: Should never be created via the API.
    /// ```
    INTERNAL_SORT_KIND = -2,
    /// Undefined kind.
    ///
    /// ```text
    /// .. note:: Should never be exposed or created via the API.
    /// ```
    UNDEFINED_SORT_KIND = -1,
    /// Null kind.
    ///
    /// The kind of a null sort (Sort::Sort()).
    ///
    /// ```text
    /// .. note::
    ///
    ///     May not be explicitly created via API functions other than
    ///     :cpp:func:`Sort::Sort()`.
    /// ```
    NULL_SORT,

    /* Sort Kinds ------------------------------------------------------------ */
    /// An abstract sort.
    ///
    /// An abstract sort represents a sort whose parameters or argument sorts are
    /// unspecified. For example, `mkAbstractSort(BITVECTOR_SORT)` returns a
    /// sort that represents the sort of bit-vectors whose bit-width is
    /// unspecified.
    ///
    /// - Create Sort of this Kind with:
    ///
    ///   - TermManager::mkAbstractSort(SortKind)
    ABSTRACT_SORT,
    /// An array sort, whose argument sorts are the index and element sorts of the
    /// array.
    ///
    /// - Create Sort of this Kind with:
    ///
    ///   - TermManager::mkArraySort(Sort, Sort)
    ARRAY_SORT,
    /// The Boolean sort.
    ///
    /// - Create Sort of this Kind with:
    ///
    ///   - TermManager::getBooleanSort()
    BOOLEAN_SORT,
    /// A bit-vector sort, parameterized by an integer denoting its bit-width.
    ///
    /// - Create Sort of this Kind with:
    ///
    ///   - TermManager::mkBitVectorSort(uint32_t)
    BITVECTOR_SORT,
    /// A datatype sort.
    ///
    /// - Create Sort of this Kind with:
    ///
    ///   - TermManager::mkDatatypeSort(DatatypeDecl)
    ///   - TermManager::mkDatatypeSorts(const std::vector<DatatypeDecl>&)
    DATATYPE_SORT,
    /// A function sort with given domain sorts and codomain sort.
    ///
    /// - Create Sort of this Kind with:
    ///
    ///   - TermManager::mkFunctionSort(const std::vector<Sort>&, Sort)
    FUNCTION_SORT,
    /// The integer sort.
    ///
    /// - Create Sort of this Kind with:
    ///
    ///   - TermManager::getIntegerSort()
    INTEGER_SORT,
    /// The real sort.
    ///
    /// - Create Sort of this Kind with:
    ///
    ///   - TermManager::getRealSort()
    REAL_SORT,
    /// The regular language sort.
    ///
    /// - Create Sort of this Kind with:
    ///
    ///   - TermManager::getRegExpSort()
    REGLAN_SORT,
    /// A sequence sort, whose argument sort is the element sort of the sequence.
    ///
    /// - Create Sort of this Kind with:
    ///
    ///   - TermManager::mkSequenceSort(Sort)
    SEQUENCE_SORT,
    /// A set sort, whose argument sort is the element sort of the set.
    ///
    /// - Create Sort of this Kind with:
    ///
    ///   - TermManager::mkSetSort(Sort)
    SET_SORT,
    /// The string sort.
    ///
    /// - Create Sort of this Kind with:
    ///
    ///   - TermManager::getStringSort()
    STRING_SORT,
    /// A tuple sort, whose argument sorts denote the sorts of the direct children
    /// of the tuple.
    ///
    /// - Create Sort of this Kind with:
    ///
    ///   - TermManager::mkTupleSort(const std::vector<Sort>&)
    TUPLE_SORT,
    /// An uninterpreted sort.
    ///
    /// - Create Sort of this Kind with:
    ///
    ///   - TermManager::mkUninterpretedSort(const std::optional<std::string>&)
    UNINTERPRETED_SORT,

    /* ----------------------------------------------------------------------- */
    /// Marks the upper-bound of this enumeration.
    LAST_SORT_KIND,
}

/// `std::hash<cvc5::SortKind>`, defined in src/api/cpp/cvc5.rs.
pub struct SortKindHashFunction;
