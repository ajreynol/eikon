//! Port of include/cvc5/cvc5_types.h.
//!
//! Common cvc5 types.
//!
//! The header declares the enumerations for both the C++ and the C API; the
//! C API's names (`CVC5_UNKNOWN_EXPLANATION_*`, the `LAST` values, the
//! `cvc5_*_to_string` functions) are not ported, with the C bindings. The
//! functions the header declares for C++, `operator<<` and `std::to_string`,
//! are defined in src/api/cpp/cvc5_types.rs, as in cvc5. `UnknownExplanation`
//! is in namespace `cvc5` and the others in `cvc5::modes`, which
//! `cvc5::internal` sees, so the crate root re-exports `UnknownExplanation`
//! and `modes`.
//!
//! eikon: not `RoundingMode`, the rounding modes of floating-point
//! arithmetic, which safe mode excludes (docs/porting.md, "Safe mode decides
//! the scope"); and not the proof formats `DOT` and `ALETHE`, which safe mode
//! refuses as values of the expert option `--proof-format-mode`, but which
//! cvc5's `Solver::proofToString` takes from the API (docs/cvc5-changes.md,
//! "The API prints proofs in the formats that safe mode refuses").

/* -------------------------------------------------------------------------- */
/* UnknownExplanation                                                         */
/* -------------------------------------------------------------------------- */

/// The different reasons for returning an "unknown" result.
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum UnknownExplanation {
    /// Full satisfiability check required (e.g., if only preprocessing was
    /// performed).
    REQUIRES_FULL_CHECK = 0,
    /// Incomplete theory solver.
    INCOMPLETE,
    /// Time limit reached.
    TIMEOUT,
    /// Resource limit reached.
    RESOURCEOUT,
    /// Memory limit reached.
    MEMOUT,
    /// Solver was interrupted (e.g., via a terminator).
    INTERRUPTED,
    /// Unsupported feature encountered.
    UNSUPPORTED,
    /// Other reason.
    OTHER,
    /// Requires another satisfiability check
    REQUIRES_CHECK_AGAIN,
    /// No specific reason given.
    UNKNOWN_REASON,
}

/// `namespace cvc5::modes`
pub mod modes {
    /* ---------------------------------------------------------------------- */
    /* BlockModelsMode                                                        */
    /* ---------------------------------------------------------------------- */

    /// Mode for blocking models.
    ///
    /// Specifies how models are blocked in Solver::blockModel and
    /// Solver::blockModelValues.
    #[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
    pub enum BlockModelsMode {
        /// Block models based on the SAT skeleton.
        LITERALS = 0,
        /// Block models based on the concrete model values for the free
        /// variables.
        VALUES,
    }

    /* ---------------------------------------------------------------------- */
    /* LearnedLitType                                                         */
    /* ---------------------------------------------------------------------- */

    /// Types of learned literals.
    ///
    /// Specifies categories of literals learned for the method
    /// Solver::getLearnedLiterals.
    ///
    /// Note that a literal may conceptually belong to multiple categories. We
    /// classify literals based on the first criteria in this list that they
    /// meet.
    #[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
    pub enum LearnedLitType {
        /// An equality that was turned into a substitution during
        /// preprocessing.
        ///
        /// In particular, literals in this category are of the form (= x t)
        /// where x does not occur in t.
        PREPROCESS_SOLVED = 0,
        /// A top-level literal (unit clause) from the preprocessed set of
        /// input formulas.
        PREPROCESS,
        /// A literal from the preprocessed set of input formulas that does
        /// not occur at top-level after preprocessing.
        ///
        /// Typically), this is the most interesting category of literals to
        /// learn.
        INPUT,
        /// An internal literal that is solvable for an input variable.
        ///
        /// In particular, literals in this category are of the form (= x t)
        /// where x does not occur in t, the preprocessed set of input
        /// formulas contains the term x, but not the literal (= x t).
        ///
        /// Note that solvable literals can be turned into substitutions
        /// during preprocessing.
        SOLVABLE,
        /// An internal literal that can be made into a constant propagation
        /// for an input term.
        ///
        /// In particular, literals in this category are of the form (= t c)
        /// where c is a constant, the preprocessed set of input formulas
        /// contains the term t, but not the literal (= t c).
        CONSTANT_PROP,
        /// Any internal literal that does not fall into the above categories.
        INTERNAL,
        /// Special case for when produce-learned-literals is not set.
        UNKNOWN,
    }

    /* ---------------------------------------------------------------------- */
    /* ProofComponent                                                         */
    /* ---------------------------------------------------------------------- */

    /// Components to include in a proof.
    #[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
    pub enum ProofComponent {
        /// Proofs of G1 ... Gn whose free assumptions are a subset of
        /// F1, ... Fm, where:
        /// - G1, ... Gn are the preprocessed input formulas,
        /// - F1, ... Fm are the input formulas.
        ///
        /// Note that G1 ... Gn may be arbitrary formulas, not necessarily
        /// clauses.
        RAW_PREPROCESS = 0,
        /// Proofs of Gu1 ... Gun whose free assumptions are Fu1, ... Fum,
        /// where:
        /// - Gu1, ... Gun are clauses corresponding to input formulas used in
        ///   the SAT proof,
        /// - Fu1, ... Fum is the subset of the input formulas that are used
        ///   in the SAT proof (i.e. the unsat core).
        ///
        /// Note that Gu1 ... Gun are clauses that are added to the SAT solver
        /// before its main search.
        ///
        /// Only valid immediately after an unsat response.
        PREPROCESS,
        /// A proof of false whose free assumptions are Gu1, ... Gun, L1 ...
        /// Lk, where:
        /// - Gu1, ... Gun, is a set of clauses corresponding to input
        ///   formulas,
        /// - L1, ..., Lk is a set of clauses corresponding to theory lemmas.
        ///
        /// Only valid immediately after an unsat response.
        SAT,
        /// Proofs of L1 ... Lk where:
        /// - L1, ..., Lk are clauses corresponding to theory lemmas used in
        ///   the SAT proof.
        ///
        /// In contrast to proofs given for preprocess, L1 ... Lk are clauses
        /// that are added to the SAT solver after its main search.
        ///
        /// Only valid immediately after an unsat response.
        THEORY_LEMMAS,
        /// A proof of false whose free assumptions are a subset of the input
        /// formulas F1), ... Fm.
        ///
        /// Only valid immediately after an unsat response.
        FULL,
    }

    /* ---------------------------------------------------------------------- */
    /* ProofFormat                                                            */
    /* ---------------------------------------------------------------------- */

    /// Proof format used for proof printing.
    #[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
    pub enum ProofFormat {
        /// Do not translate proof output.
        NONE = 0,
        /// Output Cooperating Proof Calculus proof based on Eunoia
        /// signatures.
        CPC,
        /// Use the proof format mode set in the solver options.
        DEFAULT,
    }

    /* ---------------------------------------------------------------------- */
    /* FindSynthTarget                                                        */
    /* ---------------------------------------------------------------------- */

    /// Find synthesis targets, used as an argument to Solver::findSynth.
    /// These specify various kinds of terms that can be found by this method.
    #[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
    pub enum FindSynthTarget {
        /// Find the next term in the enumeration of the target grammar.
        ENUM = 0,
        /// Find a pair of terms (t,s) in the target grammar which are
        /// equivalent but do not rewrite to the same term in the given
        /// rewriter (--sygus-rewrite=MODE). If so, the equality (= t s) is
        /// returned by findSynth.
        ///
        /// This can be used to synthesize rewrite rules. Note if the rewriter
        /// is set to none (--sygus-rewrite=none), this indicates a possible
        /// rewrite when implementing a rewriter from scratch.
        REWRITE,
        /// Find a term t in the target grammar which rewrites to a term s
        /// that is not equivalent to it. If so, the equality (= t s) is
        /// returned by findSynth.
        ///
        /// This can be used to test the correctness of the given rewriter.
        /// Any returned rewrite indicates an unsoundness in the given
        /// rewriter.
        REWRITE_UNSOUND,
        /// Find a rewrite between pairs of terms (t,s) that are matchable
        /// with terms in the input assertions where t and s are equivalent
        /// but do not rewrite to the same term in the given rewriter
        /// (--sygus-rewrite=MODE).
        ///
        /// This can be used to synthesize rewrite rules that apply to the
        /// current problem.
        REWRITE_INPUT,
        /// Find a query over the given grammar. If the given grammar
        /// generates terms that are not Boolean, we consider equalities over
        /// terms from the given grammar.
        ///
        /// The algorithm for determining which queries to generate is
        /// configured by --sygus-query-gen=MODE. Queries that are internally
        /// solved can be filtered by the option
        /// --sygus-query-gen-filter-solved.
        ///
        /// eikon: these options are expert, so eikon does not have them, and
        /// generates queries with the default algorithm.
        QUERY,
    }

    /* ---------------------------------------------------------------------- */
    /* OptionCategory                                                         */
    /* ---------------------------------------------------------------------- */

    /// Option category enumeration.
    /// Specifies the category of an option for user interface purposes.
    #[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
    pub enum OptionCategory {
        /// Option available to regular users
        REGULAR = 0,
        // eikon: not EXPERT, as eikon has no expert option (docs/porting.md,
        // "Safe mode decides the scope").
        /// Common options
        COMMON,
        /// Undocumented options
        UNDOCUMENTED,
    }

    /* ---------------------------------------------------------------------- */
    /* InputLanguage                                                          */
    /* ---------------------------------------------------------------------- */

    /// The input languages supported by the parser.
    #[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
    pub enum InputLanguage {
        /// The SMT-LIB version 2.6 language
        SMT_LIB_2_6 = 0,
        /// The SyGuS version 2.1 language.
        SYGUS_2_1,
        /// No language given.
        UNKNOWN,
    }
}
