//! Port of src/parser/smt2/smt2_state.{h,cpp}.
//!
//! Definitions of SMT2 constants.
//!
//! eikon: `Smt2State` implements the trait [`ParserState`] with its data in
//! `base`, and overrides `logicIsSet`, `reset` and `getParametricSort`. Its
//! own `addOperator`, `checkDeclaration` and `setLogic`, which hide the base
//! class's in cvc5, are inherent methods; a call of the base class's is
//! written `ParserState::addOperator(self, ...)`.
//!
//! Not ported, as safe mode excludes what they declare (docs/porting.md,
//! "Safe mode decides the scope"): the symbols and sorts of floating point
//! (`addFloatingPointOperators`, `RoundingMode`, `Float32`, `RNE`, ...,
//! `(_ FloatingPoint e s)`, `(_ +oo e s)` and the other indexed constants,
//! `fp`, `to_fp`), finite fields (`addFiniteFieldOperators`,
//! `(_ FiniteField p)` and the literals `ffN`), separation logic
//! (`addSepOperators`), bags and tables (`bag.*`, `table.*`, `Bag`,
//! `Table`), nullables (`nullable.*`, `Nullable`), transcendental functions
//! (`addTranscendentalOperators`, `real.pi`), `^`, `iand`, `piand`,
//! `int.star-contains`, relations (`rel.*`; the sort `Relation`, a set of
//! tuples, is kept), the extended and higher-order set operators
//! (`set.universe`, `set.complement`, `set.comprehension`, `set.map`,
//! `set.filter`, `set.all`, `set.some`, `set.fold`), higher-order logic
//! (`isHoEnabled`, `@`, `lambda`, `->`, partial applications, equality of
//! functions), whose logic names eikon's `LogicInfo` refuses, and
//! cardinality constraints (`hasCardinalityConstraints`, `fmf.card`), likewise.
//! Where cvc5 declares one of the others, its name alone stays reserved,
//! so that a declaration that cvc5 refuses as shadowing it is refused too:
//! the names of non-indexed operators (`addExcludedOperator`, which
//! `checkUserSymbol` reads), of sorts (`defineExcludedType`, which
//! `checkDeclaration` reads) and of constants (`defineExcludedVar`, which
//! binds the name in the symbol table without a term), under cvc5's
//! conditions, with `LogicInfo::isExcludedTheoryEnabled` for the theories
//! eikon does not have; the functions that declare them keep cvc5's names.
//! Also not ported: the skolem symbols (`addSkolemSymbols`, `addSkolemId`,
//! `d_skolemMap` and the case of `Kind::SKOLEM` in `applyParseOp`), which
//! only `--parse-skolem-definitions`, an expert option, declares; the check
//! of `lenientModeEnabled()` in `checkReservedSymbol` (see parser_state.rs);
//! `isConstBv`, which only floating point uses; and `isConstInt`, `mkAnd`,
//! `isIndexedOperatorEnabled` and `hasGrammars`, which nothing calls
//! (docs/cvc5-changes.md, "Code that nothing reaches");
//! and `d_allocGrammars`, as a grammar shares its internal grammar with its
//! copies, so `mkGrammar` returns one. The `Trace` statements are not ported
//! (docs/porting.md, "Not built").

use std::cell::{Cell, Ref, RefCell};
use std::collections::{HashMap, HashSet};
use std::rc::{Rc, Weak};

use eikon::include::cvc5::cvc5::{Grammar, Op, Solver, Sort, Term};
use eikon::include::cvc5::cvc5_kind::Kind;
use eikon::include::cvc5::cvc5_types::modes;
use eikon::theory::logic_info::{
    EXCLUDED_THEORY_BAGS, EXCLUDED_THEORY_FF, EXCLUDED_THEORY_FP, EXCLUDED_THEORY_SEP, LogicInfo,
};
use eikon::theory::theory_id::*;
use eikon::{Assert, DebugUnhandled};

use crate::commands::{Cmd, PopCommand, PushCommand, SygusInvConstraintCommand};
use crate::parse_op::ParseOp;
use crate::parser_state::{
    ParserState, ParserState_data, ParserState_getParametricSort, ParserStateCallback, ParsingMode,
    isNumeral,
};
use crate::parser_utils::{
    CHECK_DECLARED, CHECK_UNDECLARED, DeclarationCheck, SYM_SORT, SYM_VARIABLE, SymbolType,
};
use crate::sym_manager::{NamingResult, SymManager};

/// The state information when parsing smt2 inputs.
pub struct Smt2State<'a> {
    base: ParserState_data<'a>,
    /// Are we parsing a sygus file?
    d_isSygus: bool,
    /// are we using fresh binders?
    d_freshBinders: bool,
    /// Has the logic been set (either by forcing it or a set-logic command)?
    d_logicSet: Cell<bool>,
    /// The current logic
    d_logic: RefCell<LogicInfo>,
    /// Maps strings to the operator it is bound to
    d_operatorKindMap: RefCell<HashMap<String, Kind>>,
    /// Maps indexed symbols to the kind of the operator (e.g. "extract" to
    /// BITVECTOR_EXTRACT).
    d_indexedOpKindMap: RefCell<HashMap<String, Kind>>,
    /// Closure map
    d_closureKindMap: RefCell<HashMap<String, Kind>>,
    /// The last named term and its name
    d_lastNamedTerm: RefCell<(Term, String)>,
    /// eikon only: the names cvc5's `addOperator` gives here to the operators
    /// of the theories and extensions that safe mode excludes, which
    /// `checkUserSymbol` refuses as it does those of `d_operatorKindMap`.
    d_excludedOperators: RefCell<HashSet<String>>,
    /// eikon only: the names of the sorts cvc5 defines here for them, which
    /// `checkDeclaration` refuses to declare again.
    d_excludedTypes: RefCell<HashSet<String>>,
}

impl<'a> Smt2State<'a> {
    pub fn new(
        psc: Weak<dyn ParserStateCallback + 'a>,
        solver: &'a Solver,
        sm: &Rc<SymManager>,
        parsingMode: Option<ParsingMode>,
        isSygus: Option<bool>,
    ) -> Smt2State<'a> {
        let base = ParserState_data::new(psc, solver, sm, parsingMode);
        let d_freshBinders = base.d_solver.getOption("fresh-binders") == "true";
        Smt2State {
            base,
            d_isSygus: isSygus.unwrap_or(false),
            d_freshBinders,
            d_logicSet: Cell::new(false),
            d_logic: RefCell::new(LogicInfo::new()),
            d_operatorKindMap: RefCell::new(HashMap::new()),
            d_indexedOpKindMap: RefCell::new(HashMap::new()),
            d_closureKindMap: RefCell::new(HashMap::new()),
            d_lastNamedTerm: RefCell::new((Term::default(), String::new())),
            d_excludedOperators: RefCell::new(HashSet::new()),
            d_excludedTypes: RefCell::new(HashSet::new()),
        }
    }

    fn addArithmeticOperators(&self) {
        self.addOperator(Kind::ADD, "+");
        self.addOperator(Kind::SUB, "-");
        // SUB is converted to NEG if there is only a single operand
        ParserState::addOperator(self, Kind::NEG);
        self.addOperator(Kind::MULT, "*");
        self.addOperator(Kind::LT, "<");
        self.addOperator(Kind::LEQ, "<=");
        self.addOperator(Kind::GT, ">");
        self.addOperator(Kind::GEQ, ">=");
        self.addExcludedOperator("int.star-contains");

        if !self.strictModeEnabled() {
            // NOTE: this operator is non-standard
            self.addExcludedOperator("^");
        }
    }

    /// eikon: safe mode excludes these operators; their names stay reserved.
    fn addTranscendentalOperators(&self) {
        for name in [
            "exp", "sin", "cos", "tan", "csc", "sec", "cot", "arcsin", "arccos", "arctan",
            "arccsc", "arcsec", "arccot", "sqrt",
        ] {
            self.addExcludedOperator(name);
        }
    }

    fn addQuantifiersOperators(&self) {}

    fn addBitvectorOperators(&self) {
        self.addOperator(Kind::BITVECTOR_CONCAT, "concat");
        self.addOperator(Kind::BITVECTOR_NOT, "bvnot");
        self.addOperator(Kind::BITVECTOR_AND, "bvand");
        self.addOperator(Kind::BITVECTOR_OR, "bvor");
        self.addOperator(Kind::BITVECTOR_NEG, "bvneg");
        self.addOperator(Kind::BITVECTOR_ADD, "bvadd");
        self.addOperator(Kind::BITVECTOR_MULT, "bvmul");
        self.addOperator(Kind::BITVECTOR_UDIV, "bvudiv");
        self.addOperator(Kind::BITVECTOR_UREM, "bvurem");
        self.addOperator(Kind::BITVECTOR_SHL, "bvshl");
        self.addOperator(Kind::BITVECTOR_LSHR, "bvlshr");
        self.addOperator(Kind::BITVECTOR_ULT, "bvult");
        self.addOperator(Kind::BITVECTOR_NAND, "bvnand");
        self.addOperator(Kind::BITVECTOR_NOR, "bvnor");
        self.addOperator(Kind::BITVECTOR_XOR, "bvxor");
        self.addOperator(Kind::BITVECTOR_XNOR, "bvxnor");
        self.addOperator(Kind::BITVECTOR_COMP, "bvcomp");
        self.addOperator(Kind::BITVECTOR_SUB, "bvsub");
        self.addOperator(Kind::BITVECTOR_SDIV, "bvsdiv");
        self.addOperator(Kind::BITVECTOR_SREM, "bvsrem");
        self.addOperator(Kind::BITVECTOR_SMOD, "bvsmod");
        self.addOperator(Kind::BITVECTOR_ASHR, "bvashr");
        self.addOperator(Kind::BITVECTOR_ULE, "bvule");
        self.addOperator(Kind::BITVECTOR_UGT, "bvugt");
        self.addOperator(Kind::BITVECTOR_UGE, "bvuge");
        self.addOperator(Kind::BITVECTOR_SLT, "bvslt");
        self.addOperator(Kind::BITVECTOR_SLE, "bvsle");
        self.addOperator(Kind::BITVECTOR_SGT, "bvsgt");
        self.addOperator(Kind::BITVECTOR_SGE, "bvsge");
        self.addOperator(Kind::BITVECTOR_REDOR, "bvredor");
        self.addOperator(Kind::BITVECTOR_REDAND, "bvredand");
        self.addOperator(Kind::BITVECTOR_NEGO, "bvnego");
        self.addOperator(Kind::BITVECTOR_UADDO, "bvuaddo");
        self.addOperator(Kind::BITVECTOR_SADDO, "bvsaddo");
        self.addOperator(Kind::BITVECTOR_UMULO, "bvumulo");
        self.addOperator(Kind::BITVECTOR_SMULO, "bvsmulo");
        self.addOperator(Kind::BITVECTOR_USUBO, "bvusubo");
        self.addOperator(Kind::BITVECTOR_SSUBO, "bvssubo");
        self.addOperator(Kind::BITVECTOR_SDIVO, "bvsdivo");
        if !self.strictModeEnabled() {
            self.addOperator(Kind::BITVECTOR_ITE, "bvite");
        }

        self.addIndexedOperator(Kind::BITVECTOR_EXTRACT, "extract");
        self.addIndexedOperator(Kind::BITVECTOR_REPEAT, "repeat");
        self.addIndexedOperator(Kind::BITVECTOR_ZERO_EXTEND, "zero_extend");
        self.addIndexedOperator(Kind::BITVECTOR_SIGN_EXTEND, "sign_extend");
        self.addIndexedOperator(Kind::BITVECTOR_ROTATE_LEFT, "rotate_left");
        self.addIndexedOperator(Kind::BITVECTOR_ROTATE_RIGHT, "rotate_right");
    }

    /// eikon: safe mode excludes finite fields; their names stay reserved.
    fn addFiniteFieldOperators(&self) {
        for name in ["ff.add", "ff.mul", "ff.neg", "ff.bitsum"] {
            self.addExcludedOperator(name);
        }
    }

    fn addDatatypesOperators(&self) {
        let d_tm = self.base.d_tm;
        ParserState::addOperator(self, Kind::APPLY_CONSTRUCTOR);
        ParserState::addOperator(self, Kind::APPLY_TESTER);
        ParserState::addOperator(self, Kind::APPLY_SELECTOR);

        self.addIndexedOperator(Kind::APPLY_TESTER, "is");
        if !self.strictModeEnabled() {
            ParserState::addOperator(self, Kind::APPLY_UPDATER);
            self.addIndexedOperator(Kind::APPLY_UPDATER, "update");
            // Tuple projection is both indexed and non-indexed (when indices are empty)
            self.addOperator(Kind::TUPLE_PROJECT, "tuple.project");
            self.addIndexedOperator(Kind::TUPLE_PROJECT, "tuple.project");
            // Notice that tuple operators, we use the UNDEFINED_KIND kind.
            // These are processed based on the context in which they are parsed, e.g.
            // when parsing identifiers.
            // For the tuple constructor "tuple", this is both a nullary operator
            // (for the 0-ary tuple), and a operator, hence we call both addOperator
            // and defineVar here.
            self.addOperator(Kind::APPLY_CONSTRUCTOR, "tuple");
            self.defineVar("tuple.unit", &d_tm.mkTuple(&[]), None);
            self.addIndexedOperator(Kind::UNDEFINED_KIND, "tuple.select");
            self.addIndexedOperator(Kind::UNDEFINED_KIND, "tuple.update");
            // eikon: safe mode excludes nullables; their names stay reserved.
            self.defineExcludedVar("nullable.null", None);
            for name in [
                "nullable.some",
                "nullable.val",
                "nullable.lift",
                "nullable.is_null",
                "nullable.is_some",
            ] {
                self.addExcludedOperator(name);
            }
        }
    }

    fn addStringOperators(&self) {
        let d_tm = self.base.d_tm;
        self.defineVar("re.all", &d_tm.mkRegexpAll(), None);
        self.addOperator(Kind::STRING_CONCAT, "str.++");
        self.addOperator(Kind::STRING_LENGTH, "str.len");
        self.addOperator(Kind::STRING_SUBSTR, "str.substr");
        self.addOperator(Kind::STRING_CONTAINS, "str.contains");
        self.addOperator(Kind::STRING_CHARAT, "str.at");
        self.addOperator(Kind::STRING_INDEXOF, "str.indexof");
        self.addOperator(Kind::STRING_REPLACE, "str.replace");
        self.addOperator(Kind::STRING_PREFIX, "str.prefixof");
        self.addOperator(Kind::STRING_SUFFIX, "str.suffixof");
        self.addOperator(Kind::STRING_FROM_CODE, "str.from_code");
        self.addOperator(Kind::STRING_IS_DIGIT, "str.is_digit");
        self.addOperator(Kind::STRING_REPLACE_RE, "str.replace_re");
        self.addOperator(Kind::STRING_REPLACE_RE_ALL, "str.replace_re_all");
        if !self.strictModeEnabled() {
            self.addOperator(Kind::STRING_INDEXOF_RE, "str.indexof_re");
            self.addOperator(Kind::STRING_UPDATE, "str.update");
            self.addOperator(Kind::STRING_TO_LOWER, "str.to_lower");
            self.addOperator(Kind::STRING_TO_UPPER, "str.to_upper");
            self.addOperator(Kind::STRING_REV, "str.rev");
            // sequence versions
            self.addOperator(Kind::SEQ_CONCAT, "seq.++");
            self.addOperator(Kind::SEQ_LENGTH, "seq.len");
            self.addOperator(Kind::SEQ_EXTRACT, "seq.extract");
            self.addOperator(Kind::SEQ_UPDATE, "seq.update");
            self.addOperator(Kind::SEQ_AT, "seq.at");
            self.addOperator(Kind::SEQ_CONTAINS, "seq.contains");
            self.addOperator(Kind::SEQ_INDEXOF, "seq.indexof");
            self.addOperator(Kind::SEQ_REPLACE, "seq.replace");
            self.addOperator(Kind::SEQ_PREFIX, "seq.prefixof");
            self.addOperator(Kind::SEQ_SUFFIX, "seq.suffixof");
            self.addOperator(Kind::SEQ_REV, "seq.rev");
            self.addOperator(Kind::SEQ_REPLACE_ALL, "seq.replace_all");
            self.addOperator(Kind::SEQ_UNIT, "seq.unit");
            self.addOperator(Kind::SEQ_NTH, "seq.nth");
        }
        self.addOperator(Kind::STRING_FROM_INT, "str.from_int");
        self.addOperator(Kind::STRING_TO_INT, "str.to_int");
        self.addOperator(Kind::STRING_IN_REGEXP, "str.in_re");
        self.addOperator(Kind::STRING_TO_REGEXP, "str.to_re");
        self.addOperator(Kind::STRING_TO_CODE, "str.to_code");
        self.addOperator(Kind::STRING_REPLACE_ALL, "str.replace_all");

        self.addOperator(Kind::REGEXP_CONCAT, "re.++");
        self.addOperator(Kind::REGEXP_UNION, "re.union");
        self.addOperator(Kind::REGEXP_INTER, "re.inter");
        self.addOperator(Kind::REGEXP_STAR, "re.*");
        self.addOperator(Kind::REGEXP_PLUS, "re.+");
        self.addOperator(Kind::REGEXP_OPT, "re.opt");
        self.addIndexedOperator(Kind::REGEXP_REPEAT, "re.^");
        self.addIndexedOperator(Kind::REGEXP_LOOP, "re.loop");
        self.addOperator(Kind::REGEXP_RANGE, "re.range");
        self.addOperator(Kind::REGEXP_COMPLEMENT, "re.comp");
        self.addOperator(Kind::REGEXP_DIFF, "re.diff");
        self.addOperator(Kind::STRING_LT, "str.<");
        self.addOperator(Kind::STRING_LEQ, "str.<=");
    }

    /// Add core theory symbols to the parser state.
    /// eikon: safe mode excludes floating point. The names of its
    /// non-indexed operators stay reserved; the indexed ones (`to_fp`,
    /// `fp.to_ubv`, ...) need not be.
    fn addFloatingPointOperators(&self) {
        for name in [
            "fp",
            "fp.eq",
            "fp.abs",
            "fp.neg",
            "fp.add",
            "fp.sub",
            "fp.mul",
            "fp.div",
            "fp.fma",
            "fp.sqrt",
            "fp.rem",
            "fp.roundToIntegral",
            "fp.min",
            "fp.max",
            "fp.leq",
            "fp.lt",
            "fp.geq",
            "fp.gt",
            "fp.isNormal",
            "fp.isSubnormal",
            "fp.isZero",
            "fp.isInfinite",
            "fp.isNaN",
            "fp.isNegative",
            "fp.isPositive",
            "fp.to_real",
        ] {
            self.addExcludedOperator(name);
        }
    }

    /// eikon: safe mode excludes separation logic; its names stay reserved.
    fn addSepOperators(&self) {
        let d_tm = self.base.d_tm;
        self.defineExcludedVar("sep.emp", Some(d_tm.getBooleanSort()));
        // the Boolean sort is a placeholder here since we don't have type info
        // without type annotation
        self.defineExcludedVar("sep.nil", Some(d_tm.getBooleanSort()));
        for name in ["sep", "pto", "wand"] {
            self.addExcludedOperator(name);
        }
    }

    pub fn addCoreSymbols(&self) {
        let d_tm = self.base.d_tm;
        self.defineType("Bool", &d_tm.getBooleanSort(), false);
        let tupleSort = d_tm.mkTupleSort(&[]);
        self.defineType("Relation", &d_tm.mkSetSort(&tupleSort), false);
        // eikon: safe mode excludes bags, so the sort of tables; its name
        // stays reserved.
        self.defineExcludedType("Table");
        self.defineVar("true", &d_tm.mkTrue(), Some(true));
        self.defineVar("false", &d_tm.mkFalse(), Some(true));
        self.addOperator(Kind::AND, "and");
        self.addOperator(Kind::DISTINCT, "distinct");
        self.addOperator(Kind::EQUAL, "=");
        self.addOperator(Kind::IMPLIES, "=>");
        self.addOperator(Kind::ITE, "ite");
        self.addOperator(Kind::NOT, "not");
        self.addOperator(Kind::OR, "or");
        self.addOperator(Kind::XOR, "xor");
        self.addClosureKind(Kind::FORALL, "forall");
        self.addClosureKind(Kind::EXISTS, "exists");
    }

    pub fn addOperator(&self, kind: Kind, name: &str) {
        ParserState::addOperator(self, kind);
        self.d_operatorKindMap
            .borrow_mut()
            .insert(name.to_owned(), kind);
    }

    /// Registers an indexed function symbol.
    ///
    /// @param tKind The kind of the term that uses the operator kind (e.g.
    ///              BITVECTOR_EXTRACT). If an indexed function symbol is
    ///              overloaded (e.g., `to_fp`), this argument should
    ///              be`UNDEFINED_KIND`.
    /// @param name The name of the symbol (e.g. "extract")
    pub fn addIndexedOperator(&self, tKind: Kind, name: &str) {
        ParserState::addOperator(self, tKind);
        self.d_indexedOpKindMap
            .borrow_mut()
            .insert(name.to_owned(), tKind);
    }

    /// Registers a closure kind
    ///
    /// @param tKind The kind of the term that uses the operator kind (e.g.
    ///              LAMBDA).
    /// @param name The name of the symbol (e.g. "lambda")
    pub fn addClosureKind(&self, tKind: Kind, name: &str) {
        // also include it as a normal operator
        self.addOperator(tKind, name);
        self.d_closureKindMap
            .borrow_mut()
            .insert(name.to_owned(), tKind);
    }

    /// eikon only: where cvc5 declares an operator that safe mode excludes,
    /// keeps its name reserved for `checkUserSymbol`. Only names of
    /// non-indexed operators are reserved, as cvc5's `checkUserSymbol` does
    /// not look at indexed ones.
    fn addExcludedOperator(&self, name: &str) {
        self.d_excludedOperators
            .borrow_mut()
            .insert(name.to_owned());
    }

    /// eikon only: where cvc5 defines a sort that safe mode excludes, keeps
    /// its name reserved for `checkDeclaration`.
    fn defineExcludedType(&self, name: &str) {
        self.d_excludedTypes.borrow_mut().insert(name.to_owned());
    }

    /// eikon only: where cvc5 defines a constant that safe mode excludes,
    /// binds its name without a term (`SymbolTable::bindExcluded`). sort is
    /// the sort of cvc5's constant, where eikon has that sort.
    fn defineExcludedVar(&self, name: &str, sort: Option<Sort>) {
        self.getSymbolManager()
            .getSymbolTable()
            .bindExcluded(name, sort);
    }

    pub fn getOperatorKind(&self, name: &str) -> Kind {
        // precondition: isOperatorEnabled(name)
        self.d_operatorKindMap.borrow()[name]
    }

    pub fn isOperatorEnabled(&self, name: &str) -> bool {
        self.d_operatorKindMap.borrow().contains_key(name)
    }

    /// Parse block models mode
    pub fn getBlockModelsMode(&self, mode: &str) -> modes::BlockModelsMode {
        if mode == "literals" {
            return modes::BlockModelsMode::LITERALS;
        } else if mode == "values" {
            return modes::BlockModelsMode::VALUES;
        }
        self.parseError(&format!("Unknown block models mode `{mode}'"));
    }

    /// Parse learned literal type
    pub fn getLearnedLitType(&self, mode: &str) -> modes::LearnedLitType {
        if mode == "preprocess_solved" {
            return modes::LearnedLitType::PREPROCESS_SOLVED;
        } else if mode == "preprocess" {
            return modes::LearnedLitType::PREPROCESS;
        } else if mode == "input" {
            return modes::LearnedLitType::INPUT;
        } else if mode == "solvable" {
            return modes::LearnedLitType::SOLVABLE;
        } else if mode == "constant_prop" {
            return modes::LearnedLitType::CONSTANT_PROP;
        } else if mode == "internal" {
            return modes::LearnedLitType::INTERNAL;
        }
        self.parseError(&format!("Unknown learned literal type `{mode}'"));
    }

    /// Parse proof component
    pub fn getProofComponent(&self, pc: &str) -> modes::ProofComponent {
        if pc == "raw_preprocess" {
            return modes::ProofComponent::RAW_PREPROCESS;
        } else if pc == "preprocess" {
            return modes::ProofComponent::PREPROCESS;
        } else if pc == "sat" {
            return modes::ProofComponent::SAT;
        } else if pc == "theory_lemmas" {
            return modes::ProofComponent::THEORY_LEMMAS;
        } else if pc == "full" {
            return modes::ProofComponent::FULL;
        }
        self.parseError(&format!("Unknown proof component `{pc}'"));
    }

    /// Parse find synth target
    pub fn getFindSynthTarget(&self, fst: &str) -> modes::FindSynthTarget {
        if fst == "enum" {
            return modes::FindSynthTarget::ENUM;
        } else if fst == "rewrite" {
            return modes::FindSynthTarget::REWRITE;
        } else if fst == "rewrite_unsound" {
            return modes::FindSynthTarget::REWRITE_UNSOUND;
        } else if fst == "rewrite_input" {
            return modes::FindSynthTarget::REWRITE_INPUT;
        } else if fst == "query" {
            return modes::FindSynthTarget::QUERY;
        }
        self.parseError(&format!("Unknown find synth target `{fst}'"));
    }

    pub fn isTheoryEnabled(&self, theory: TheoryId) -> bool {
        self.d_logic.borrow().isTheoryEnabled(theory)
    }

    /// Creates an indexed constant, e.g. (_ bv5 8).
    ///
    /// @param name The name of the constant (e.g. "bv5")
    /// @param numerals The parameters for the constant (e.g. [8])
    /// @return The term corresponding to the constant or a parse error if name is
    ///         not valid.
    pub fn mkIndexedConstant(&self, name: &str, numerals: &[u32]) -> Term {
        if self.isTheoryEnabled(THEORY_BV) && name.starts_with("bv") {
            if numerals.len() != 1 {
                self.parseError("Unexpected number of numerals for bit-vector constant.");
            }
            let bvStr = &name[2..];
            if !isNumeral(bvStr) {
                self.parseError(&format!(
                    "Expected a numeral in bit-vector constant `{name}'"
                ));
            }
            return self.base.d_tm.mkBitVector_str(numerals[0], bvStr, 10);
        }

        // NOTE: Theory parametric constants go here

        self.parseError(&format!("Unknown indexed literal `{name}'"));
    }

    /// Same as above, for constants indexed by symbols.
    pub fn mkIndexedConstant_symbols(&self, name: &str, symbols: &[String]) -> Term {
        if self.isTheoryEnabled(THEORY_STRINGS) && name == "char" {
            if symbols.len() != 1 {
                self.parseError("Unexpected number of indices for char");
            }
            if symbols[0].len() <= 2 || !symbols[0].starts_with("#x") {
                self.parseError(&format!("Unexpected index for char: `{}'", symbols[0]));
            }
            return self.mkCharConstant(&symbols[0][2..]);
        }
        self.parseError(&format!("Unknown indexed literal `{name}'"));
    }

    /// Make the operator for kind k that is indexed by the given symbols.
    /// The arguments are passed for the purposes of resolving overloading.
    /// For example, this method is used to construct the proper tester. This
    /// requires knowing the type of the (first) argument in args.
    pub fn mkIndexedOp(&self, k: Kind, symbols: &[String], args: &[Term]) -> Term {
        if k == Kind::APPLY_TESTER || k == Kind::APPLY_UPDATER {
            Assert!(symbols.len() == 1);
            if args.is_empty() {
                self.parseError("Expected argument to tester/updater");
            }
            let cname = &symbols[0];
            // must be declared
            self.checkDeclaration(cname, CHECK_DECLARED, Some(SYM_VARIABLE), None);
            let mut f = self.getExpressionForNameAndType(cname, &args[0].getSort());
            if f.getKind() == Kind::APPLY_CONSTRUCTOR && f.getNumChildren() == 1 {
                // for nullary constructors, must get the operator
                f = f.index(0);
            }
            if k == Kind::APPLY_TESTER {
                if !f.getSort().isDatatypeConstructor() {
                    self.parseError("Bad syntax for (_ is X), X must be a constructor.");
                }
                // get the datatype that f belongs to
                let sf = f.getSort().getDatatypeConstructorCodomainSort();
                if sf.isTuple() {
                    self.parseError("Bad syntax for (_ is X), X cannot be a tuple constructor.");
                }
                let d = sf.getDatatype();
                // lookup by name, using the raw symbol since toString() may print
                // the name as a quoted symbol, e.g. |C,|
                let dc = d.getConstructor(&if f.hasSymbol() {
                    f.getSymbol()
                } else {
                    f.toString()
                });
                return dc.getTesterTerm();
            } else {
                Assert!(k == Kind::APPLY_UPDATER);
                if !f.getSort().isDatatypeSelector() {
                    self.parseError("Bad syntax for (_ update X), X must be a selector.");
                }
                // use the raw symbol since toString() may print the name as a quoted
                // symbol, e.g. |fst,|
                let sname = if f.hasSymbol() {
                    f.getSymbol()
                } else {
                    f.toString()
                };
                // get the datatype that f belongs to
                let sf = f.getSort().getDatatypeSelectorDomainSort();
                let d = sf.getDatatype();
                // find the selector
                let ds = d.getSelector(&sname);
                // get the updater term
                return ds.getUpdaterTerm();
            }
        }
        self.parseError(&format!("Unknown indexed op kind {k}"));
    }

    /// Creates an indexed operator kind, e.g. BITVECTOR_EXTRACT for "extract".
    ///
    /// @param name The name of the operator (e.g. "extract")
    /// @return The kind corresponding to the indexed operator or a parse
    ///         error if the name is not valid.
    pub fn getIndexedOpKind(&self, name: &str) -> Kind {
        let k = self.d_indexedOpKindMap.borrow().get(name).copied();
        if let Some(k) = k {
            return k;
        }
        self.parseError(&format!("Unknown indexed function `{name}'"));
    }

    /// Creates the closure kind, e.g. FORALL for "forall".
    ///
    /// @param name The name of the operator (e.g. "forall")
    /// @return The kind corresponding to the closure or a parse
    ///         error if the name is not valid.
    pub fn getClosureKind(&self, name: &str) -> Kind {
        let k = self.d_closureKindMap.borrow().get(name).copied();
        if let Some(k) = k {
            return k;
        }
        self.parseError(&format!("Unknown closure `{name}'"));
    }

    /// Make function defined by a define-fun(s)-rec command and bind it.
    ///
    /// fname : the name of the function.
    /// sortedVarNames : the list of variable arguments for the function.
    /// t : the range type of the function we are defining.
    ///
    /// This function will create a bind a new function term to name fname.
    /// The type of this function is
    /// ParserState::mkFlatFunctionType(sorts,t,flattenVars),
    /// where sorts are the types in the second components of sortedVarNames.
    /// As descibed in ParserState::mkFlatFunctionType, new bound variables may be
    /// added to flattenVars in this function if the function is given a function
    /// range type.
    pub fn setupDefineFunRecScope(
        &self,
        fname: &str,
        sortedVarNames: &[(String, Sort)],
        t: &Sort,
        flattenVars: &mut Vec<Term>,
    ) -> Term {
        let mut sorts: Vec<Sort> = sortedVarNames.iter().map(|svn| svn.1.clone()).collect();

        // make the flattened function type, add bound variables
        // to flattenVars if the defined function was given a function return type.
        let mut ft = self.flattenFunctionType_vars(&mut sorts, t, flattenVars);

        if !sorts.is_empty() {
            ft = self.base.d_tm.mkFunctionSort(&sorts, &ft);
        }
        // bind now, with overloading
        self.bindVar(fname, &ft, Some(true))
    }

    /// Push scope for define-fun-rec
    ///
    /// This calls ParserState::pushScope() and sets up
    /// initial information for reading a body of a function definition
    /// in the define-fun-rec and define-funs-rec command.
    /// The input parameter flattenVars is the result
    /// of a call to mkDefineRec above.
    ///
    /// sortedVarNames : the list of variable arguments for the function.
    /// flattenVars : the implicit variables introduced when defining func.
    ///
    /// This function:
    /// (1) Calls ParserState::pushScope().
    /// (2) Computes the bound variable list for the quantified formula
    ///     that defined this definition and stores it in bvs and binds it.
    pub fn pushDefineFunRecScope(
        &self,
        sortedVarNames: &[(String, Sort)],
        flattenVars: &[Term],
        bvs: &mut Vec<Term>,
    ) {
        self.pushScope(None);
        // bound variables are those that are explicitly named in the preamble
        // of the define-fun(s)-rec command, we define them here
        for svn in sortedVarNames {
            let v = self.bindBoundVar(&svn.0, &svn.1, Some(self.d_freshBinders));
            bvs.push(v);
        }

        bvs.extend_from_slice(flattenVars);
    }

    /// Creates a command that adds an invariant constraint.
    ///
    /// @param names Name of four symbols corresponding to the
    ///              function-to-synthesize, precondition, postcondition,
    ///              transition relation.
    /// @return The command that adds an invariant constraint
    pub fn invConstraint(&self, names: &[String]) -> Box<dyn Cmd> {
        self.checkThatLogicIsSet();

        if names.len() != 4 {
            self.parseError(
                "Bad syntax for inv-constraint: expected 4 \
                 arguments.",
            );
        }

        let mut terms: Vec<Term> = Vec::new();
        for name in names {
            if !self.isDeclared(name, None) {
                self.parseError(&format!(
                    "Function {name} in inv-constraint is not defined."
                ));
            }

            let t = self.getVariable(name);
            // getVariable returns null if the symbol is overloaded
            if t.isNull() {
                self.parseError("Overloaded constants must be type cast.");
            }
            terms.push(t);
        }

        Box::new(SygusInvConstraintCommand::new(&terms))
    }

    /// Sets the logic for the current benchmark. Declares any logic and
    /// theory symbols.
    ///
    /// @param name the name of the logic (e.g., QF_UF, AUFLIA)
    pub fn setLogic(&self, name: &str) {
        let d_tm = self.base.d_tm;
        // if logic is already set, this is an error
        if self.d_logicSet.get() {
            self.parseError("Only one set-logic is allowed.");
        }
        self.d_logicSet.set(true);
        *self.d_logic.borrow_mut() = LogicInfo::fromLogicString(name);
        let d_logic = self.d_logic.borrow().clone();

        // if sygus is enabled, we must enable UF, datatypes, and integer arithmetic
        if self.sygus() && !d_logic.isQuantified() {
            self.warning("Logics in sygus are assumed to contain quantifiers.");
            self.warning("Omit QF_ from the logic to avoid this warning.");
        }

        // Core theory belongs to every logic
        self.addCoreSymbols();

        if d_logic.isTheoryEnabled(THEORY_UF) {
            ParserState::addOperator(self, Kind::APPLY_UF);
        }

        if d_logic.isTheoryEnabled(THEORY_ARITH) {
            if d_logic.areIntegersUsed() {
                self.defineType("Int", &d_tm.getIntegerSort(), false);
                self.addArithmeticOperators();
                if !self.strictModeEnabled() || !d_logic.isLinear() {
                    self.addOperator(Kind::INTS_DIVISION, "div");
                    self.addOperator(Kind::INTS_MODULUS, "mod");
                    self.addOperator(Kind::ABS, "abs");
                }
                if !self.strictModeEnabled() {
                    self.addOperator(Kind::INTS_DIVISION_TOTAL, "div_total");
                    self.addOperator(Kind::INTS_MODULUS_TOTAL, "mod_total");
                }
                self.addIndexedOperator(Kind::DIVISIBLE, "divisible");
            }

            if d_logic.areRealsUsed() {
                self.defineType("Real", &d_tm.getRealSort(), false);
                self.addArithmeticOperators();
                self.addOperator(Kind::DIVISION, "/");
                if !self.strictModeEnabled() {
                    self.addOperator(Kind::ABS, "abs");
                    self.addOperator(Kind::DIVISION_TOTAL, "/_total");
                }
            }

            if d_logic.areIntegersUsed() && d_logic.areRealsUsed() {
                self.addOperator(Kind::TO_INTEGER, "to_int");
                self.addOperator(Kind::IS_INTEGER, "is_int");
                self.addOperator(Kind::TO_REAL, "to_real");
            }

            if d_logic.areTranscendentalsUsed() {
                // eikon: safe mode excludes pi; its name stays reserved.
                self.defineExcludedVar("real.pi", Some(d_tm.getRealSort()));
                self.addTranscendentalOperators();
            }
            if !self.strictModeEnabled() {
                // eikon: safe mode excludes `iand`, an indexed operator, and
                // `piand`, whose name stays reserved.
                self.addExcludedOperator("piand");
                // pow2
                self.addOperator(Kind::POW2, "int.pow2");
                // log2
                self.addOperator(Kind::LOG2, "int.log2");
            }
        }

        if d_logic.isTheoryEnabled(THEORY_ARRAYS) {
            self.addOperator(Kind::SELECT, "select");
            self.addOperator(Kind::STORE, "store");
        }

        if d_logic.isTheoryEnabled(THEORY_BV) {
            self.addBitvectorOperators();

            if d_logic.isTheoryEnabled(THEORY_ARITH) && d_logic.areIntegersUsed() {
                // Conversions between bit-vectors and integers
                if !self.strictModeEnabled() {
                    // For the sake of backwards compatability at the moment we support
                    // the old syntax, which in the case of bv2nat maps directly to
                    // Kind::BITVECTOR_UBV_TO_INT.
                    self.addOperator(Kind::BITVECTOR_UBV_TO_INT, "bv2nat");
                    self.addIndexedOperator(Kind::INT_TO_BITVECTOR, "int2bv");
                }
                self.addIndexedOperator(Kind::INT_TO_BITVECTOR, "int_to_bv");
                self.addOperator(Kind::BITVECTOR_UBV_TO_INT, "ubv_to_int");
                self.addOperator(Kind::BITVECTOR_SBV_TO_INT, "sbv_to_int");
            }
        }

        if d_logic.isTheoryEnabled(THEORY_DATATYPES) {
            self.defineType("UnitTuple", &d_tm.mkTupleSort(&[]), false);
            self.addDatatypesOperators();
        }

        if d_logic.isTheoryEnabled(THEORY_SETS) {
            // the Boolean sort is a placeholder here since we don't have type info
            // without type annotation
            let btype = d_tm.getBooleanSort();
            self.defineVar("set.empty", &d_tm.mkEmptySet(&d_tm.mkSetSort(&btype)), None);
            // eikon: safe mode excludes the universe set, the complement and
            // the higher-order set operators, relations and set
            // comprehensions; their names stay reserved.
            self.defineExcludedVar("set.universe", Some(btype));

            self.addOperator(Kind::SET_UNION, "set.union");
            self.addOperator(Kind::SET_INTER, "set.inter");
            self.addOperator(Kind::SET_MINUS, "set.minus");
            self.addOperator(Kind::SET_SUBSET, "set.subset");
            self.addOperator(Kind::SET_MEMBER, "set.member");
            self.addOperator(Kind::SET_SINGLETON, "set.singleton");
            self.addOperator(Kind::SET_INSERT, "set.insert");
            self.addOperator(Kind::SET_CARD, "set.card");
            self.addExcludedOperator("set.complement");
            self.addOperator(Kind::SET_CHOOSE, "set.choose");
            self.addOperator(Kind::SET_IS_EMPTY, "set.is_empty");
            self.addOperator(Kind::SET_IS_SINGLETON, "set.is_singleton");
            for name in [
                "set.map",
                "set.filter",
                "set.all",
                "set.some",
                "set.fold",
                "rel.join",
                "rel.table_join",
                "rel.product",
                "rel.transpose",
                "rel.tclosure",
                "rel.join_image",
                "rel.iden",
                "rel.group",
                "rel.aggr",
                "rel.project",
                "set.comprehension",
            ] {
                self.addExcludedOperator(name);
            }
        }

        if d_logic.isExcludedTheoryEnabled(EXCLUDED_THEORY_BAGS) {
            // eikon: safe mode excludes bags and tables; their names stay
            // reserved.
            self.defineExcludedVar("bag.empty", None);
            for name in [
                "bag.union_max",
                "bag.union_disjoint",
                "bag.inter_min",
                "bag.difference_subtract",
                "bag.difference_remove",
                "bag.subbag",
                "bag.count",
                "bag.member",
                "bag.setof",
                "bag",
                "bag.card",
                "bag.choose",
                "bag.map",
                "bag.filter",
                "bag.all",
                "bag.some",
                "bag.fold",
                "bag.partition",
                "table.product",
                "table.group",
                "table.project",
                "table.aggr",
                "table.join",
            ] {
                self.addExcludedOperator(name);
            }
        }

        if d_logic.isTheoryEnabled(THEORY_STRINGS) {
            self.defineType("String", &d_tm.getStringSort(), false);
            self.defineType("RegLan", &d_tm.getRegExpSort(), false);
            self.defineType("Int", &d_tm.getIntegerSort(), false);

            self.defineVar("re.none", &d_tm.mkRegexpNone(), None);
            self.defineVar("re.allchar", &d_tm.mkRegexpAllchar(), None);

            // Boolean is a placeholder
            self.defineVar(
                "seq.empty",
                &d_tm.mkEmptySequence(&d_tm.getBooleanSort()),
                None,
            );

            self.addStringOperators();
        }

        if d_logic.isQuantified() {
            self.addQuantifiersOperators();
        }

        if d_logic.isExcludedTheoryEnabled(EXCLUDED_THEORY_FP) {
            // eikon: safe mode excludes floating point; the names of its
            // sorts, rounding modes and operators stay reserved.
            for name in ["RoundingMode", "Float16", "Float32", "Float64", "Float128"] {
                self.defineExcludedType(name);
            }
            for name in [
                "RNE",
                "roundNearestTiesToEven",
                "RNA",
                "roundNearestTiesToAway",
                "RTP",
                "roundTowardPositive",
                "RTN",
                "roundTowardNegative",
                "RTZ",
                "roundTowardZero",
            ] {
                self.defineExcludedVar(name, None);
            }
            self.addFloatingPointOperators();
        }

        if d_logic.isExcludedTheoryEnabled(EXCLUDED_THEORY_FF) {
            self.addFiniteFieldOperators();
        }

        if d_logic.isExcludedTheoryEnabled(EXCLUDED_THEORY_SEP) {
            self.addSepOperators();
        }

        // Builtin symbols of the logic are declared at context level zero, hence
        // we push the outermost scope in the symbol manager here, if it was not
        // already pushed (in which case this method redeclares the symbols which
        // does not impact the symbol manager). Note we cannot check whether the
        // logic of the symbol manager is set instead, since a forced logic is set
        // in the symbol manager before this method is called.
        // TODO (cvc5-projects #693): refactor this so that this method is moved to
        // the symbol manager and only called once per symbol manager.
        self.getSymbolManager().pushOutermostScope();
    }

    /// Get the logic.
    pub fn getLogic(&self) -> Ref<'_, LogicInfo> {
        self.d_logic.borrow()
    }

    /// Create a Sygus grammar.
    /// @param boundVars the parameters to corresponding synth-fun/synth-inv
    /// @param ntSymbols the pre-declaration of the non-terminal symbols
    /// @return the grammar
    ///
    /// eikon: the grammar, which shares its internal grammar with the
    /// command that it is given to, rather than a pointer to a grammar that
    /// the state keeps (cvc5's `d_allocGrammars`).
    pub fn mkGrammar(&self, boundVars: &[Term], ntSymbols: &[Term]) -> Grammar {
        self.base.d_tm.mkGrammar(boundVars, ntSymbols)
    }

    /// Are we using a sygus language?
    pub fn sygus(&self) -> bool {
        self.d_isSygus
    }

    /// Are we using fresh binders? If this returns true, then every binder
    /// is assumed to refer to fresh variables. If this returns false, then
    /// variables are assumed to be globally unique up to their name and type.
    pub fn usingFreshBinders(&self) -> bool {
        self.d_freshBinders
    }

    pub fn checkThatLogicIsSet(&self) {
        if !self.logicIsSet() {
            if self.strictModeEnabled() {
                self.parseError("set-logic must appear before this point.");
            } else {
                let sm = self.getSymbolManager();
                // the calls to setLogic below set the logic on the solver directly
                if sm.isLogicForced() {
                    self.setLogic(&sm.getLogic());
                } else {
                    self.warning("No set-logic command was given before this point.");
                    self.warning("cvc5 will make all theories available.");
                    self.warning(
                        "Consider setting a stricter logic for (likely) better \
                         performance.",
                    );
                    self.warning("To suppress this warning in the future use (set-logic ALL).");

                    self.setLogic("ALL");
                }
                // Set the logic directly in the solver, without a command. Notice this is
                // important since we do not want to enqueue a set-logic command and
                // fully initialize the underlying SolverEngine in the meantime before the
                // command has a chance to execute, which would lead to an error.
                let logic = self.d_logic.borrow().getLogicString();
                self.base.d_solver.setLogic(&logic);
                // set the logic on the symbol manager as well, non-forced
                sm.setLogic(&logic, None);
            }
        }
    }

    /// Checks whether the current logic allows free sorts. If the logic does not
    /// support free sorts, the function triggers a parse error.
    pub fn checkLogicAllowsFreeSorts(&self) {
        if !self.isTheoryEnabled(THEORY_UF)
            && !self.isTheoryEnabled(THEORY_ARRAYS)
            && !self.isTheoryEnabled(THEORY_DATATYPES)
            && !self.isTheoryEnabled(THEORY_SETS)
        {
            self.parseErrorLogic("Free sort symbols not allowed in ");
        }
    }

    /// Checks whether the current logic allows functions of non-zero arity. If
    /// the logic does not support such functions, the function triggers a parse
    /// error.
    pub fn checkLogicAllowsFunctions(&self) {
        if !self.isTheoryEnabled(THEORY_UF) {
            // eikon: without cvc5's "or adding the prefix HO_", which safe
            // mode refuses (docs/cvc5-changes.md, "Safe-mode errors suggest
            // options that safe mode refuses").
            let logic = self.d_logic.borrow().getLogicString();
            self.parseError(&format!(
                "Functions (of non-zero arity) cannot be declared in logic {logic}. Try including UF."
            ));
        }
    }

    /// Checks that name is not reserved for solver use in SMT-LIB, i.e. that it
    /// does not start with `.` or `@`. Triggers a parse error if it does.
    ///
    /// This is the part of checkUserSymbol that applies to every user symbol,
    /// including the ones that are permitted to shadow a theory function symbol,
    /// such as datatype constructors and selectors.
    pub fn checkReservedSymbol(&self, name: &str) {
        if name.starts_with('.') || name.starts_with('@') {
            self.parseError(&format!(
                "cannot declare or define symbol `{name}'; symbols starting with . and @ are reserved in SMT-LIB"
            ));
        }
    }

    pub fn checkUserSymbol(&self, name: &str) {
        self.checkReservedSymbol(name);
        // eikon: and the names of the operators safe mode excludes
        if self.isOperatorEnabled(name) || self.d_excludedOperators.borrow().contains(name) {
            self.parseError(&format!(
                "Symbol `{name}' is shadowing a theory function symbol"
            ));
        }
    }

    pub fn setLastNamedTerm(&self, e: &Term, name: &str) {
        *self.d_lastNamedTerm.borrow_mut() = (e.clone(), name.to_owned());
    }

    pub fn clearLastNamedTerm(&self) {
        *self.d_lastNamedTerm.borrow_mut() = (Term::default(), String::new());
    }

    pub fn lastNamedTerm(&self) -> (Term, String) {
        self.d_lastNamedTerm.borrow().clone()
    }

    /// Does name denote an abstract value? (of the form '@n' for numeral n).
    pub fn isAbstractValue(&self, name: &str) -> bool {
        let b = name.as_bytes();
        b.len() >= 2 && b[0] == b'@' && b[1] != b'0' && b[1..].iter().all(u8::is_ascii_digit)
    }

    /// Make real or int from numeral string.
    ///
    /// In particular, if arithmetic is enabled, but integers are disabled, then
    /// we construct a real. Otherwise, we construct an integer.
    pub fn mkRealOrIntFromNumeral(&self, str: &str) -> Term {
        // if arithmetic is enabled, and integers are disabled
        let realOnly = {
            let d_logic = self.d_logic.borrow();
            d_logic.isTheoryEnabled(THEORY_ARITH) && !d_logic.areIntegersUsed()
        };
        if realOnly {
            return self.base.d_tm.mkReal(str);
        }
        self.base.d_tm.mkInteger(str)
    }

    /// Smt2 parser provides its own checkDeclaration, which does the
    /// same as the base, but with some more helpful errors.
    pub fn checkDeclaration(
        &self,
        name: &str,
        check: DeclarationCheck,
        r#type: Option<SymbolType>,
        notes: Option<&str>,
    ) {
        let notes = notes.unwrap_or("");
        // eikon: cvc5 has defined the sorts that safe mode excludes.
        if check == CHECK_UNDECLARED
            && r#type == Some(SYM_SORT)
            && self.d_excludedTypes.borrow().contains(name)
        {
            let notes = if notes.is_empty() {
                String::new()
            } else {
                format!("\n{notes}")
            };
            self.parseError(&format!(
                "Symbol '{name}' previously declared as a type{notes}"
            ));
        }
        // if the symbol is something like "-1", we'll give the user a helpful
        // syntax hint.  (-1 is a valid identifier in SMT-LIB, NOT unary minus.)
        let b = name.as_bytes();
        if b.len() > 1 && b[0] == b'-' && b[1..].iter().all(u8::is_ascii_digit) {
            let ss = format!(
                "{notes}You may have intended to apply unary minus: `(- {})'\n",
                &name[1..]
            );
            ParserState::checkDeclaration(self, name, check, r#type, Some(&ss));
            return;
        }
        ParserState::checkDeclaration(self, name, check, r#type, Some(notes));
    }

    /// Notify that expression expr was given name std::string via a :named
    /// attribute.
    pub fn notifyNamedExpression(&self, expr: &Term, name: &str) {
        self.checkUserSymbol(name);
        // remember the expression name in the symbol manager
        let nr = self
            .getSymbolManager()
            .setExpressionName(expr, name, Some(false));
        if nr == NamingResult::ERROR_IN_BINDER {
            self.parseError("Cannot name a term in a binder (e.g., quantifiers, definitions)");
        }
        // define the variable. This needs to be done here so that in the rest of the
        // command we can use this name, which is required by the semantics of :named.
        //
        // Note that as we are defining the name to the expression here, names never
        // show up in "-o raw-benchmark" nor in proofs. To be able to do it it'd be
        // necessary to not define this variable here and create a
        // DefineFunctionCommand with the binding, so that names are handled as
        // defined functions. However, these commands would need to be processed
        // *before* the rest of the command in which the :named attribute appears, so
        // the name can be defined in the rest of the command. This would greatly
        // complicate the design of the parser and provide little gain, so we opt to
        // handle :named as a macro processed directly in the parser.
        self.defineVar(name, expr, None);
        // set the last named term, which ensures that we catch when assertions are
        // named
        self.setLastNamedTerm(expr, name);
    }

    /// Throw a ParserException with msg appended with the current logic.
    pub fn parseErrorLogic(&self, msg: &str) -> ! {
        let withLogic = format!("{msg}{}", self.d_logic.borrow().getLogicString());
        self.parseError(&withLogic);
    }

    //------------------------- processing parse operators
    /// Given a parse operator p, apply a type ascription to it. This method is run
    /// when we encounter "(as t type)" and information regarding t has been stored
    /// in p.
    ///
    /// This updates p to take into account the ascription. This may include:
    /// - Converting an (pre-ascribed) array constant specification "const" to
    ///   an ascribed array constant specification (as const type) where type is
    ///   (Array T1 T2) for some T1, T2.
    /// - Converting a (nullary or non-nullary) parametric datatype constructor to
    ///   the specialized constructor for the given type.
    /// - Converting an empty set to the term of the given type.
    /// - If p's expression field is set, then we leave p unchanged, check if
    ///   that expression has the given type and throw a parse error otherwise.
    pub fn parseOpApplyTypeAscription(&self, p: &mut ParseOp, r#type: &Sort) {
        if p.d_expr.isNull() {
            // get the variable expression for the type
            if self.isDeclared(&p.d_name, Some(SYM_VARIABLE)) {
                p.d_expr = self.getExpressionForNameAndType(&p.d_name, r#type);
                p.d_name = String::new();
            }
            if p.d_name == "const" {
                // We use a placeholder as a way to store the type of the constant array.
                // Since ParseOp only contains a Term field, it is stored as a constant
                // of the given type. The kind INTERNAL_KIND is used to mark that we
                // are a placeholder.
                p.d_kind = Kind::INTERNAL_KIND;
                p.d_expr = self.base.d_tm.mkConst(r#type, Some("_placeholder_"));
                return;
            }
            // eikon: not cvc5's case of the finite-field literals `ffN`
            // (docs/porting.md, "Safe mode decides the scope").
            if p.d_expr.isNull() {
                self.parseError(&format!(
                    "Could not resolve expression with name {} and type {}\n",
                    p.d_name, r#type
                ));
            }
        }
        // otherwise, we process the type ascription
        p.d_expr = self.applyTypeAscription(&p.d_expr, r#type);
    }

    /// Apply parse operator to list of arguments, and return the resulting
    /// expression.
    ///
    /// This method involves two phases.
    /// (1) Processing the operator represented by p,
    /// (2) Applying that operator to the set of arguments.
    ///
    /// For (1), this involves determining the kind of the overall expression. We
    /// may be in one the following cases:
    /// - If p's expression field is set, we may choose to prepend it to args, or
    ///   otherwise determine the appropriate kind of the overall expression based on
    ///   this expression.
    /// - If p's name field is set, then we get the appropriate symbol for that
    ///   name, which may involve disambiguating that name if it is overloaded based
    ///   on the types of args. We then determine the overall kind of the return
    ///   expression based on that symbol.
    /// - p's kind field may be already set.
    ///
    /// For (2), we construct the overall expression, which may involve the
    /// following:
    /// - If p is an array constant specification (as const (Array T1 T2)), then
    ///   we return the appropriate array constant based on args[0].
    /// - If p represents a tuple selector, then we infer the appropriate tuple
    ///   selector expression based on the type of args[0].
    /// - If the overall kind of the expression is chainable, we may convert it
    ///   to a left- or right-associative chain.
    /// - If the overall kind is SUB and args has size 1, then we return an
    ///   application of NEG.
    pub fn applyParseOp(&self, p: &ParseOp, args: &mut Vec<Term>) -> Term {
        let d_tm = self.base.d_tm;
        let mut isBuiltinOperator = false;
        // the builtin kind of the overall return expression
        let mut kind = Kind::NULL_TERM;
        // First phase: process the operator
        if !p.d_indices.is_empty() {
            let op: Op;
            let k = self.getIndexedOpKind(&p.d_name);
            if k == Kind::UNDEFINED_KIND {
                // Resolve indexed symbols that cannot be resolved without knowing the
                // type of the arguments. This is currently limited to `tuple.select`
                // and `tuple.update` (eikon: cvc5 also has `to_fp`).
                if p.d_name == "tuple.select" || p.d_name == "tuple.update" {
                    let isSelect = p.d_name == "tuple.select";
                    if p.d_indices.len() != 1 {
                        self.parseError("wrong number of indices for tuple select or update");
                    }
                    let n = p.d_indices[0] as usize;
                    if args.len() != (if isSelect { 1 } else { 2 }) {
                        self.parseError("wrong number of arguments for tuple select or update");
                    }
                    let t = args[0].getSort();
                    if !t.isTuple() {
                        self.parseError("tuple select or update applied to non-tuple");
                    }
                    let length = t.getTupleLength();
                    if n >= length {
                        self.parseError(&format!(
                            "tuple is of length {length}; cannot access index {n}"
                        ));
                    }
                    let dt = t.getDatatype();
                    let ret = if isSelect {
                        d_tm.mkTerm(
                            Kind::APPLY_SELECTOR,
                            &[dt.index(0).index(n).getTerm(), args[0].clone()],
                        )
                    } else {
                        d_tm.mkTerm(
                            Kind::APPLY_UPDATER,
                            &[
                                dt.index(0).index(n).getUpdaterTerm(),
                                args[0].clone(),
                                args[1].clone(),
                            ],
                        )
                    };
                    return ret;
                } else {
                    DebugUnhandled!("Failed to resolve indexed operator {}", p.d_name);
                    op = Op::default();
                }
            } else {
                // otherwise, an ordinary operator
                op = d_tm.mkOp(k, &p.d_indices);
            }
            return d_tm.mkTerm_op(&op, args);
        } else if p.d_kind != Kind::NULL_TERM {
            // It is a special case, e.g. tuple.select or array constant specification.
            // We have to wait until the arguments are parsed to resolve it.
        } else if !p.d_expr.isNull() {
            // An explicit operator, e.g. an apply function
            let fkind = self.getKindForFunction(&p.d_expr);
            if fkind != Kind::UNDEFINED_KIND {
                // Some operators may require a specific kind.
                // Testers are handled differently than other indexed operators,
                // since they require a kind.
                kind = fkind;
            }
            args.insert(0, p.d_expr.clone());
        } else {
            isBuiltinOperator = self.isOperatorEnabled(&p.d_name);
            if isBuiltinOperator {
                // a builtin operator, convert to kind
                kind = self.getOperatorKind(&p.d_name);
                // special case: indexed operators with zero arguments
                if kind == Kind::TUPLE_PROJECT {
                    let op = d_tm.mkOp(kind, &[]);
                    return d_tm.mkTerm_op(&op, args);
                } else if kind == Kind::APPLY_CONSTRUCTOR {
                    if p.d_name == "tuple" {
                        // tuple application
                        return d_tm.mkTuple(args);
                    } else {
                        self.parseError(&format!(
                            "Unknown APPLY_CONSTRUCTOR symbol '{}'",
                            p.d_name
                        ));
                    }
                }
            } else {
                // A non-built-in function application, get the expression
                self.checkDeclaration(&p.d_name, CHECK_DECLARED, Some(SYM_VARIABLE), None);
                let v = self.getVariable(&p.d_name);
                if !v.isNull() {
                    self.checkFunctionLike(&v);
                    kind = self.getKindForFunction(&v);
                    args.insert(0, v);
                } else {
                    // Overloaded symbol?
                    // Could not find the expression. It may be an overloaded symbol,
                    // in which case we may find it after knowing the types of its
                    // arguments.
                    let argTypes: Vec<Sort> = args.iter().map(Term::getSort).collect();
                    let fop = self.getOverloadedFunctionForTypes(&p.d_name, &argTypes);
                    if !fop.isNull() {
                        self.checkFunctionLike(&fop);
                        kind = self.getKindForFunction(&fop);
                        args.insert(0, fop);
                    } else {
                        self.parseError(
                            "Cannot find unambiguous overloaded function for argument \
                             types.",
                        );
                    }
                }
            }
        }
        // handle special cases
        // If we marked the operator as "INTERNAL_KIND", then the name/expr
        // determine the operator. This handles constant arrays.
        if p.d_kind == Kind::INTERNAL_KIND {
            // (as const (Array T1 T2))
            if !self.strictModeEnabled()
                && p.d_name == "const"
                && self.isTheoryEnabled(THEORY_ARRAYS)
            {
                if args.len() != 1 {
                    self.parseError("Too many arguments to array constant.");
                }
                let constVal = &args[0];

                Assert!(!p.d_expr.isNull());
                let sort = p.d_expr.getSort();
                if !sort.isArray() {
                    self.parseError(&format!(
                        "expected array constant term, but cast is not of array type\ncast type: {sort}"
                    ));
                }
                if sort.getArrayElementSort() != constVal.getSort() {
                    self.parseError(&format!(
                        "type mismatch inside array constant term:\n\
                         array type:          {sort}\n\
                         expected const type: {}\n\
                         computed const type: {}",
                        sort.getArrayElementSort(),
                        constVal.getSort()
                    ));
                }
                return d_tm.mkConstArray(&sort, constVal);
            } else {
                // should never happen
                self.parseError("Could not process internal parsed operator");
            }
        } else if p.d_kind == Kind::APPLY_TESTER || p.d_kind == Kind::APPLY_UPDATER {
            let iop = self.mkIndexedOp(p.d_kind, std::slice::from_ref(&p.d_name), args);
            kind = p.d_kind;
            args.insert(0, iop);
        } else if p.d_kind != Kind::NULL_TERM {
            // it should not have an expression or type specified at this point
            if !p.d_expr.isNull() {
                self.parseError(&format!(
                    "Could not process parsed qualified identifier kind {}",
                    p.d_kind
                ));
            }
            // otherwise it is a simple application
            kind = p.d_kind;
        } else if isBuiltinOperator {
            if kind == Kind::EQUAL || kind == Kind::DISTINCT {
                let mut isReal = false;
                // need hol if these operators are applied over function args
                for i in args.iter() {
                    let s = i.getSort();
                    if s.isFunction() {
                        // eikon: without cvc5's "unless logic is prefixed by
                        // HO_", which safe mode refuses (docs/cvc5-changes.md,
                        // "Safe-mode errors suggest options that safe mode
                        // refuses").
                        self.parseError("Cannot apply equality to functions.");
                    }
                    if s.isReal() {
                        isReal = true;
                    }
                }
                // If strict mode is not enabled, we are permissive for Int and Real
                // subtyping. Note that other arithmetic operators and relations are
                // already permissive, e.g. <=, +.
                if isReal && !self.strictModeEnabled() {
                    for i in args.iter_mut() {
                        let s = i.getSort();
                        if s.isInteger() {
                            *i = d_tm.mkTerm(Kind::TO_REAL, std::slice::from_ref(i));
                        }
                    }
                }
            }
            if self.strictModeEnabled() {
                // Catch cases of mixed arithmetic, which our internal type checker is
                // lenient for. In particular, any case that is ill-typed according to
                // the SMT standard but not in our internal type checker are handled
                // here.
                let mut sreq = Sort::default(); // if applicable, the sort which all arguments must be.
                let mut sameType = false;
                if kind == Kind::ADD
                    || kind == Kind::MULT
                    || kind == Kind::SUB
                    || kind == Kind::GEQ
                    || kind == Kind::GT
                    || kind == Kind::LEQ
                    || kind == Kind::LT
                {
                    // no mixed arithmetic
                    sreq = args[0].getSort();
                    sameType = true;
                } else if kind == Kind::DIVISION
                    || kind == Kind::TO_INTEGER
                    || kind == Kind::IS_INTEGER
                {
                    // must apply division, to_int, is_int to real only
                    sreq = d_tm.getRealSort();
                } else if kind == Kind::TO_REAL || kind == Kind::ABS {
                    // must apply to_real, abs to integer only
                    sreq = d_tm.getIntegerSort();
                }
                if !sreq.isNull() {
                    for i in args.iter() {
                        let s = i.getSort();
                        if s != sreq {
                            let mut ss = format!(
                                "Due to strict parsing, we require the arguments of {kind}"
                            );
                            if sameType {
                                ss.push_str(" to have the same type");
                            } else {
                                ss.push_str(&format!(" to have type {sreq}"));
                            }
                            self.parseError(&ss);
                        }
                    }
                }
            }
            if !self.strictModeEnabled()
                && (kind == Kind::AND || kind == Kind::OR)
                && args.len() == 1
            {
                // Unary AND/OR can be replaced with the argument.
                return args[0].clone();
            } else if kind == Kind::SUB && args.len() == 1 {
                return d_tm.mkTerm(Kind::NEG, &[args[0].clone()]);
            }
            return d_tm.mkTerm(kind, args);
        }

        if args.len() >= 2 {
            // may be partially applied function
            let argt = args[0].getSort();
            if argt.isFunction() {
                let arity = argt.getFunctionArity();
                if args.len() - 1 < arity {
                    // eikon: cvc5 makes an application of HO_APPLY in a
                    // higher-order logic, which safe mode refuses, and
                    // otherwise says "unless logic is prefixed by HO_"
                    // (docs/cvc5-changes.md, "Safe-mode errors suggest
                    // options that safe mode refuses").
                    self.parseError("Cannot partially apply functions.");
                }
            }
        }
        if kind == Kind::NULL_TERM {
            // should never happen in the new API
            self.parseError("do not know how to process parse op");
        }
        d_tm.mkTerm(kind, args)
    }

    /// Returns a (indexed) sort, given a name and numeric indices.
    pub fn getIndexedSort(&self, name: &str, numerals: &[String]) -> Sort {
        if name == "BitVec" {
            if numerals.len() != 1 {
                self.parseError("Illegal bitvector type.");
            }
            let n0 = self.parseStringToUnsigned(&numerals[0]);
            if n0 == 0 {
                self.parseError("Illegal bitvector size: 0");
            }
            return self.base.d_tm.mkBitVectorSort(n0);
        }
        // eikon: not cvc5's `FiniteField` and `FloatingPoint` (docs/porting.md,
        // "Safe mode decides the scope").
        self.parseError(&format!("unknown indexed sort symbol `{name}'"));
    }

    /// is closure?
    pub fn isClosure(&self, name: &str) -> bool {
        self.d_closureKindMap.borrow().contains_key(name)
    }
    //------------------------- end processing parse operators

    /// Handles a push command.
    ///
    /// @return An instance of `PushCommand`
    pub fn handlePush(&self, nscopes: Option<u32>) -> Box<dyn Cmd> {
        self.checkThatLogicIsSet();

        let nscopes = match nscopes {
            Some(n) => n,
            None => {
                if self.strictModeEnabled() {
                    self.parseError(
                        "Strict compliance mode demands an integer to be provided to \
                         (push).  Maybe you want (push 1)?",
                    );
                }
                1
            }
        };

        for _ in 0..nscopes {
            self.pushScope(Some(true));
        }
        Box::new(PushCommand::new(nscopes))
    }

    /// Handles a pop command.
    ///
    /// @return An instance of `PopCommand`
    pub fn handlePop(&self, nscopes: Option<u32>) -> Box<dyn Cmd> {
        self.checkThatLogicIsSet();

        let nscopes = match nscopes {
            Some(n) => n,
            None => {
                if self.strictModeEnabled() {
                    self.parseError(
                        "Strict compliance mode demands an integer to be provided to \
                         (pop).  Maybe you want (pop 1)?",
                    );
                }
                1
            }
        };

        for _ in 0..nscopes {
            self.popScope();
        }
        Box::new(PopCommand::new(nscopes))
    }
}

impl<'a> ParserState<'a> for Smt2State<'a> {
    fn ParserState_data(&self) -> &ParserState_data<'a> {
        &self.base
    }

    fn logicIsSet(&self) -> bool {
        self.d_logicSet.get()
    }

    fn reset(&self) {
        self.d_logicSet.set(false);
        *self.d_logic.borrow_mut() = LogicInfo::new();
        self.d_operatorKindMap.borrow_mut().clear();
        self.d_excludedOperators.borrow_mut().clear();
        self.d_excludedTypes.borrow_mut().clear();
        *self.d_lastNamedTerm.borrow_mut() = (Term::default(), String::new());
    }

    /// Returns a (parameterized) sort, given a name and args.
    fn getParametricSort(&self, name: &str, args: &[Sort]) -> Sort {
        let d_tm = self.base.d_tm;
        if args.is_empty() {
            self.parseError(
                "Extra parentheses around sort name not \
                 permitted in SMT-LIB",
            );
        }
        // builtin parametric sorts are handled manually
        if name == "Array" && self.isTheoryEnabled(THEORY_ARRAYS) {
            if args.len() != 2 {
                self.parseError("Illegal array type.");
            }
            d_tm.mkArraySort(&args[0], &args[1])
        } else if name == "Set" && self.isTheoryEnabled(THEORY_SETS) {
            if args.len() != 1 {
                self.parseError("Illegal set type.");
            }
            d_tm.mkSetSort(&args[0])
        } else if name == "Seq" && !self.strictModeEnabled() && self.isTheoryEnabled(THEORY_STRINGS)
        {
            if args.len() != 1 {
                self.parseError("Illegal sequence type.");
            }
            d_tm.mkSequenceSort(&args[0])
        } else if name == "Tuple" && !self.strictModeEnabled() {
            d_tm.mkTupleSort(args)
        } else if name == "Relation" && !self.strictModeEnabled() {
            let tupleSort = d_tm.mkTupleSort(args);
            d_tm.mkSetSort(&tupleSort)
        } else {
            // eikon: not cvc5's `Bag`, `Nullable`, `Table` and `->`
            // (docs/porting.md, "Safe mode decides the scope").
            ParserState_getParametricSort(self, name, args)
        }
    }
}
