//! Port of include/cvc5/cvc5.h.
//!
//! The cvc5 C++ API.
//!
//! eikon: this file declares the API's classes, their members and what the
//! header defines inline; src/api/cpp/cvc5.rs defines the rest, as
//! cvc5.cpp does (docs/porting.md, "Where a cvc5 file is in eikon"). The
//! classes are in namespace `cvc5`, but the crate root does not re-export
//! them, as several have the names of internal classes (`Result`,
//! `SynthResult`, `Kind`, `Options`'s `OptionInfo`). How the classes hold
//! what they wrap is decided in docs/porting.md ("The API's objects"): a
//! `NodeManagerSharedPtr` is an `Option<Rc<NodeManager>>`, `None` for null,
//! and a `std::shared_ptr` to what an object wraps is an `Rc`, so that an
//! internal node lives exactly as long as in cvc5. A class's nested classes
//! sit beside it; where two classes nest one of the same name, the nested
//! one takes its class's name as a prefix (`Term_const_iterator`,
//! `Datatype_const_iterator`, `Statistics_iterator`). The members of a class
//! that its friends read are `pub(crate)`.
//!
//! Not ported, as safe mode excludes what they make or read
//! (docs/porting.md, "Safe mode decides the scope"): the methods of floating
//! point (`Sort::isFloatingPoint`, `TermManager::mkFloatingPoint*`,
//! `getRoundingModeSort`, `mkRoundingMode`, `Term::isFloatingPoint*`,
//! `isRoundingModeValue`, ...), finite fields (`isFiniteField`,
//! `mkFiniteFieldSort`, `mkFiniteFieldElem`, `getFiniteFieldValue`, ...),
//! bags (`isBag`, `mkBagSort`, `mkEmptyBag`, `getBagElementSort`), nullables
//! (`isNullable`, `mkNullableSort`, `mkNullable*`, `getNullableElementSort`),
//! separation logic (`mkSepEmp`, `mkSepNil`, `declareSepHeap`,
//! `getValueSepHeap`, `getValueSepNil`), transcendental functions
//! (`mkPi`), `set.universe` (`mkUniverseSet`), real algebraic numbers, which
//! need libpoly (`isRealAlgebraicNumber` and its accessors), oracles
//! (`declareOracleFun`), and codatatypes (the parameter `isCoDatatype` of
//! `mkDatatypeDecl` and of `DatatypeDecl`'s constructors, which is false in
//! every datatype eikon makes, and `Datatype::isCodatatype`). Not ported
//! yet: `Plugin` and `Solver::addPlugin` (they wait for the theory engine's
//! plugins), `printStatisticsSafe`, which writes to a file descriptor from a
//! signal handler, which eikon does not install (src/main/signal_handlers.rs). `Solver::getInstantiations` and
//! `Proof::getArgumentToString` stop with `Unimplemented!`: they wait for
//! `SolverEngine::printInstantiations` and `ProofNodeToSExpr`.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

use crate as internal;
use crate::base::exception::ExceptionClass;
use crate::base::stdexcept;
use crate::exception_class;
use crate::include::cvc5::cvc5_kind::Kind;
use crate::include::cvc5::cvc5_types::modes;
use crate::util::statistics_value::StatExportData;

/// `std::shared_ptr<internal::NodeManager>`, null when `None`.
pub type NodeManagerSharedPtr = Option<Rc<internal::NodeManager>>;

/* -------------------------------------------------------------------------- */
/* Exception                                                                  */
/* -------------------------------------------------------------------------- */

/// Base class for all API exceptions.
/// If thrown, all API objects may be in an unsafe state.
#[derive(Clone, Debug)]
pub struct CVC5ApiException {
    pub(crate) base: stdexcept::exception,
    /// The stored error message.
    d_msg: String,
}

impl CVC5ApiException {
    /// Construct with message from a string.
    ///
    /// eikon: and from a `std::stringstream`, whose `str()` the caller
    /// passes.
    pub fn new(str: impl Into<String>) -> Self {
        CVC5ApiException {
            base: stdexcept::exception,
            d_msg: str.into(),
        }
    }
    /// Retrieve the message from this exception.
    pub fn getMessage(&self) -> &String {
        &self.d_msg
    }
}

impl ExceptionClass for CVC5ApiException {
    /// Retrieve the message as a C-style array.
    fn what(&self) -> &str {
        &self.d_msg
    }
    fn upcast(&self, t: std::any::TypeId) -> Option<&dyn std::any::Any> {
        if t == std::any::TypeId::of::<CVC5ApiException>() {
            Some(self)
        } else {
            self.base.upcast(t)
        }
    }
    /// Printing: feel free to redefine toStream().  When overridden in
    /// a derived class, it's recommended that this method print the
    /// type of exception before the actual message.
    fn toStream(&self, os: &mut dyn internal::base::ostream::ostream) -> std::fmt::Result {
        os.write_str(&self.d_msg)
    }
}

impl std::fmt::Display for CVC5ApiException {
    /// `std::ostream& operator<<(std::ostream& os, const CVC5ApiException& e)`
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.toStream(&mut internal::base::ostream::formatter_stream::new(f))
    }
}

/// A recoverable API exception.
/// If thrown, API objects can still be used.
#[derive(Clone, Debug)]
pub struct CVC5ApiRecoverableException {
    pub(crate) base: CVC5ApiException,
}

exception_class!(CVC5ApiRecoverableException: CVC5ApiException, base);

impl CVC5ApiRecoverableException {
    /// Construct with message from a string.
    pub fn new(str: impl Into<String>) -> Self {
        CVC5ApiRecoverableException {
            base: CVC5ApiException::new(str),
        }
    }
    pub fn getMessage(&self) -> &String {
        self.base.getMessage()
    }
}

/// Exception for unsupported command arguments.
/// If thrown, API objects can still be used.
#[derive(Clone, Debug)]
pub struct CVC5ApiUnsupportedException {
    pub(crate) base: CVC5ApiRecoverableException,
}

exception_class!(CVC5ApiUnsupportedException: CVC5ApiRecoverableException, base);

impl CVC5ApiUnsupportedException {
    /// Construct with message from a string.
    pub fn new(str: impl Into<String>) -> Self {
        CVC5ApiUnsupportedException {
            base: CVC5ApiRecoverableException::new(str),
        }
    }
    pub fn getMessage(&self) -> &String {
        self.base.getMessage()
    }
}

/// An option-related API exception.
/// If thrown, API objects can still be used.
#[derive(Clone, Debug)]
pub struct CVC5ApiOptionException {
    pub(crate) base: CVC5ApiRecoverableException,
}

exception_class!(CVC5ApiOptionException: CVC5ApiRecoverableException, base);

impl CVC5ApiOptionException {
    /// Construct with message from a string.
    pub fn new(str: impl Into<String>) -> Self {
        CVC5ApiOptionException {
            base: CVC5ApiRecoverableException::new(str),
        }
    }
    pub fn getMessage(&self) -> &String {
        self.base.getMessage()
    }
}

/* -------------------------------------------------------------------------- */
/* Result                                                                     */
/* -------------------------------------------------------------------------- */

/// Encapsulation of a three-valued solver result, with explanations.
#[derive(Clone)]
pub struct Result {
    /// The internal result wrapped by this result.
    pub(crate) d_result: Rc<internal::util::result::Result>,
}

/// `std::hash<cvc5::Result>`, defined in src/api/cpp/cvc5.rs.
pub struct ResultHashFunction;

/* -------------------------------------------------------------------------- */
/* SynthResult                                                                */
/* -------------------------------------------------------------------------- */

/// Encapsulation of a solver synth result.
///
/// This is the return value of the API functions:
///   - Solver::checkSynth()
///   - Solver::checkSynthNext()
///
/// which we call "synthesis queries".  This class indicates whether the
/// synthesis query has a solution, has no solution, or is unknown.
#[derive(Clone)]
pub struct SynthResult {
    /// The internal result wrapped by this result.
    pub(crate) d_result: Rc<internal::util::synth_result::SynthResult>,
}

/// `std::hash<cvc5::SynthResult>`, defined in src/api/cpp/cvc5.rs.
pub struct SynthResultHashFunction;

/* -------------------------------------------------------------------------- */
/* Sort                                                                       */
/* -------------------------------------------------------------------------- */

/// The sort of a cvc5 term.
#[derive(Clone)]
pub struct Sort {
    /// The associated node manager.
    pub(crate) d_nm: NodeManagerSharedPtr,
    /// The internal type wrapped by this sort.
    ///
    /// @note This is a ``std::shared_ptr`` rather than a ``std::unique_ptr`` to
    ///       avoid overhead due to memory allocation (``internal::Type`` is
    /// already ref counted, so this could be a ``std::unique_ptr`` instead).
    pub(crate) d_type: Rc<internal::TypeNode>,
}

/// `std::hash<cvc5::Sort>`, defined in src/api/cpp/cvc5.rs.
pub struct SortHashFunction;

/* -------------------------------------------------------------------------- */
/* Op                                                                     */
/* -------------------------------------------------------------------------- */

/// A cvc5 operator.
///
/// An operator is a term that represents certain operators, instantiated
/// with its required parameters, e.g., a Term of kind
/// Kind::BITVECTOR_EXTRACT.
#[derive(Clone)]
pub struct Op {
    /// The associated node manager.
    pub(crate) d_nm: NodeManagerSharedPtr,
    /// The kind of this operator.
    pub(crate) d_kind: Kind,
    /// The internal node wrapped by this operator.
    ///
    /// @note This is a ``std::shared_ptr`` rather than a ``std::unique_ptr`` to
    ///       avoid overhead due to memory allocation (``internal::Node`` is
    /// already ref counted, so this could be a ``std::unique_ptr`` instead).
    pub(crate) d_node: Rc<internal::Node>,
}

/// `std::hash<cvc5::Op>`, defined in src/api/cpp/cvc5.rs.
pub struct OpHashFunction;

/* -------------------------------------------------------------------------- */
/* Term                                                                       */
/* -------------------------------------------------------------------------- */

/// A cvc5 Term.
#[derive(Clone)]
pub struct Term {
    /// The associated node manager.
    /// eikon: `pub` for its friend `parser::Cmd`, in another package.
    #[doc(hidden)]
    pub d_nm: NodeManagerSharedPtr,
    /// The internal node wrapped by this term.
    /// @note This is a ``std::shared_ptr`` rather than a ``std::unique_ptr`` to
    ///       avoid overhead due to memory allocation (``internal::Node`` is
    /// already ref counted, so this could be a ``std::unique_ptr`` instead).
    pub(crate) d_node: Rc<internal::Node>,
}

/// `Term::const_iterator`: iterator for the children of a Term.
/// @note This treats uninterpreted functions as Term just like any other term
///       for example, the term ``f(x, y)`` will have Kind ``APPLY_UF`` and
///       three children: ``f``, ``x``, and ``y``
///
/// eikon: also a Rust iterator, whose `next()` returns what `operator*`
/// returns and then increments.
#[derive(Clone, Default)]
pub struct Term_const_iterator {
    /// The associated node manager.
    pub(crate) d_nm: NodeManagerSharedPtr,
    /// The original node to be iterated over.
    pub(crate) d_origNode: Option<Rc<internal::Node>>,
    /// Keeps track of the iteration position.
    pub(crate) d_pos: u32,
}

/// `std::hash<cvc5::Term>`, defined in src/api/cpp/cvc5.rs.
pub struct TermHashFunction;

/* -------------------------------------------------------------------------- */
/* Datatypes                                                                  */
/* -------------------------------------------------------------------------- */

/// A cvc5 datatype constructor declaration. A datatype constructor
/// declaration is a specification used for creating a datatype constructor.
#[derive(Clone)]
pub struct DatatypeConstructorDecl {
    /// The associated node manager.
    pub(crate) d_nm: NodeManagerSharedPtr,
    /// The internal (intermediate) datatype constructor wrapped by this
    /// datatype constructor declaration.
    /// @note This is a ``std::shared_ptr`` rather than a ``std::unique_ptr``
    ///       since ``internal::DTypeConstructor`` is not ref counted.
    pub(crate) d_ctor: Option<Rc<internal::expr::dtype_cons::DTypeConstructor>>,
}

/// `std::hash<cvc5::DatatypeConstructorDecl>`, defined in
/// src/api/cpp/cvc5.rs.
pub struct DatatypeConstructorDeclHashFunction;

/// A cvc5 datatype declaration. A datatype declaration is not itself a
/// datatype (see Datatype), but a specification for creating a datatype
/// sort.
///
/// The interface for a datatype declaration coincides with the syntax for the
/// SMT-LIB 2.6 command `declare-datatype`, or a single datatype within the
/// `declare-datatypes` command.
///
/// Datatype sorts can be constructed from a DatatypeDecl using:
///   - TermManager::mkDatatypeSort()
///   - TermManager::mkDatatypeSorts()
#[derive(Clone)]
pub struct DatatypeDecl {
    /// The associated node manager.
    pub(crate) d_nm: NodeManagerSharedPtr,
    /// The internal (intermediate) datatype wrapped by this datatype
    /// declaration.
    /// @note This is a ``std::shared_ptr`` rather than a ``std::unique_ptr``
    ///       since ``internal::DType`` is not ref counted.
    pub(crate) d_dtype: Option<Rc<internal::expr::dtype::DType>>,
}

/// `std::hash<cvc5::DatatypeDecl>`, defined in src/api/cpp/cvc5.rs.
pub struct DatatypeDeclHashFunction;

/// A cvc5 datatype selector.
#[derive(Clone)]
pub struct DatatypeSelector {
    /// The associated node manager.
    pub(crate) d_nm: NodeManagerSharedPtr,
    /// The internal datatype selector wrapped by this datatype selector.
    /// @note This is a ``std::shared_ptr`` rather than a ``std::unique_ptr``
    ///       since ``internal::DType`` is not ref counted.
    pub(crate) d_stor: Option<Rc<internal::expr::dtype_selector::DTypeSelector>>,
}

/// `std::hash<cvc5::DatatypeSelector>`, defined in src/api/cpp/cvc5.rs.
pub struct DatatypeSelectorHashFunction;

/// A cvc5 datatype constructor.
#[derive(Clone)]
pub struct DatatypeConstructor {
    /// The associated node manager.
    pub(crate) d_nm: NodeManagerSharedPtr,
    /// The internal datatype constructor wrapped by this datatype constructor.
    /// @note This is a ``std::shared_ptr`` rather than a ``std::unique_ptr``
    ///       since ``internal::DType`` is not ref counted.
    pub(crate) d_ctor: Option<Rc<internal::expr::dtype_cons::DTypeConstructor>>,
}

/// `DatatypeConstructor::const_iterator`: iterator for the selectors of a
/// datatype constructor.
///
/// eikon: `d_int_stors`, the address of the internal selectors that tells
/// two iterators of the same constructor apart, is the constructor's `Rc`.
#[derive(Clone, Default)]
pub struct DatatypeConstructor_const_iterator {
    /// The associated node manager.
    pub(crate) d_nm: NodeManagerSharedPtr,
    /// A pointer to the list of selectors of the internal datatype
    /// constructor to iterate over.
    /// This pointer is maintained for operators == and != only.
    pub(crate) d_int_stors: Option<Rc<internal::expr::dtype_cons::DTypeConstructor>>,
    /// The list of datatype selector (wrappers) to iterate over.
    pub(crate) d_stors: Vec<DatatypeSelector>,
    /// The current index of the iterator.
    pub(crate) d_idx: usize,
}

/// `std::hash<cvc5::DatatypeConstructor>`, defined in src/api/cpp/cvc5.rs.
pub struct DatatypeConstructorHashFunction;

/// A cvc5 datatype.
#[derive(Clone)]
pub struct Datatype {
    /// The associated node manager.
    pub(crate) d_nm: NodeManagerSharedPtr,
    /// The internal datatype wrapped by this datatype.
    /// @note This is a ``std::shared_ptr`` rather than a ``std::unique_ptr``
    ///       since ``internal::DType`` is not ref counted.
    pub(crate) d_dtype: Option<Rc<internal::expr::dtype::DType>>,
}

/// `Datatype::const_iterator`: iterator for the constructors of a datatype.
///
/// eikon: `d_int_ctors`, the address of the internal constructors that
/// tells two iterators of the same datatype apart, is the datatype's `Rc`.
#[derive(Clone, Default)]
pub struct Datatype_const_iterator {
    /// The associated node manager.
    pub(crate) d_nm: NodeManagerSharedPtr,
    /// A pointer to the list of constructors of the internal datatype
    /// to iterate over.
    /// This pointer is maintained for operators == and != only.
    pub(crate) d_int_ctors: Option<Rc<internal::expr::dtype::DType>>,
    /// The list of datatype constructor (wrappers) to iterate over.
    pub(crate) d_ctors: Vec<DatatypeConstructor>,
    /// The current index of the iterator.
    pub(crate) d_idx: usize,
}

/// `std::hash<cvc5::Datatype>`, defined in src/api/cpp/cvc5.rs.
pub struct DatatypeHashFunction;

/* -------------------------------------------------------------------------- */
/* Grammar                                                                    */
/* -------------------------------------------------------------------------- */

/// A Sygus Grammar. This class can be used to define a context-free grammar
/// of terms. Its interface coincides with the definition of grammars
/// (``GrammarDef``) in the SyGuS IF 2.1 standard.
///
/// eikon: the internal grammar, which the grammar's methods change through
/// the shared pointer, is in a `RefCell`.
#[derive(Clone)]
pub struct Grammar {
    /// The associated node manager.
    pub(crate) d_nm: NodeManagerSharedPtr,
    /// The internal representation of this grammar.
    pub(crate) d_grammar: Option<Rc<RefCell<internal::expr::sygus_grammar::SygusGrammar>>>,
}

/// `std::hash<cvc5::Grammar>`, defined in src/api/cpp/cvc5.rs.
pub struct GrammarHashFunction;

/* -------------------------------------------------------------------------- */
/* Options                                                                    */
/* -------------------------------------------------------------------------- */

/// This class provides type-safe access to a few options that frontends are
/// likely to use, but can not be not be communicated appropriately via the
/// regular `Solver::getOption()` or `Solver::getOptionInfo()` functions. This
/// includes, e.g., the input and output streams that can be configured via
/// `err`, `in` and `out`. This class does not store the options itself, but
/// only acts as a wrapper to the solver object. It can thus no longer be used
/// after the solver object has been destroyed.
pub struct DriverOptions<'a> {
    /// The underlying solver
    ///
    /// eikon: not read, as the streams are the standard ones: `err`, `in`
    /// and `out` are expert (src/api/cpp/cvc5.rs).
    #[allow(dead_code)]
    pub(crate) d_solver: &'a Solver,
}

/// `OptionInfo::VoidInfo`: Has no value information.
#[derive(Clone, Debug, PartialEq)]
pub struct VoidInfo {}

/// `OptionInfo::ValueInfo<T>`: Has the current and the default value.
#[derive(Clone, Debug, PartialEq)]
pub struct ValueInfo<T> {
    /// The default value.
    pub defaultValue: T,
    /// The current value.
    pub currentValue: T,
}

/// `OptionInfo::NumberInfo<T>`: Default value, current value, minimum and
/// maximum.
#[derive(Clone, Debug, PartialEq)]
pub struct NumberInfo<T> {
    /// The default value.
    pub defaultValue: T,
    /// The current value.
    pub currentValue: T,
    /// The optional minimum value.
    pub minimum: Option<T>,
    /// The optional maximum value.
    pub maximum: Option<T>,
}

/// `OptionInfo::ModeInfo`: Default value, current value and choices of a mode
/// option.
#[derive(Clone, Debug, PartialEq)]
pub struct ModeInfo {
    /// The default value.
    pub defaultValue: String,
    /// The current value.
    pub currentValue: String,
    /// The possible modes.
    pub modes: Vec<String>,
}

/// `OptionInfo::OptionInfoVariant`: the `std::variant` over the value
/// information, whose variants are named for their types
/// (`NumberInfo_i64` for `NumberInfo<int64_t>`).
#[derive(Clone, Debug, PartialEq)]
pub enum OptionInfoVariant {
    VoidInfo(VoidInfo),
    ValueInfo_bool(ValueInfo<bool>),
    ValueInfo_string(ValueInfo<String>),
    NumberInfo_i64(NumberInfo<i64>),
    NumberInfo_u64(NumberInfo<u64>),
    NumberInfo_f64(NumberInfo<f64>),
    ModeInfo(ModeInfo),
}

/// Holds information about a specific option, including its name, its
/// aliases, whether the option was explicitly set by the user, and information
/// concerning its value. It can be obtained via `Solver::getOptionInfo()` and
/// allows for a more detailed inspection of options than
/// `Solver::getOption()`. The `valueInfo` member holds any of the following
/// alternatives:
///
/// - `VoidInfo` if the option holds no value (or the value has no native type)
/// - `ValueInfo` if the option is of type `bool` or `std::string`, holds the
///   current value and the default value.
/// - `NumberInfo` if the option is of type `int64_t`, `uint64_t` or `double`,
///   holds the current and default value, as well as the minimum and maximum.
/// - `ModeInfo` if the option is a mode option, holds the current and default
///   values, as well as a list of valid modes.
///
/// Additionally, this class provides convenience functions to obtain the
/// current value of an option in a type-safe manner using `boolValue()`,
/// `stringValue()`, `intValue()`, `uintValue()` and `doubleValue()`. They
/// assert that the option has the respective type and return the current
/// value.
///
/// If the option has a special type that is not covered by the above
/// alternatives, the `valueInfo` holds a `VoidInfo`. Some options, that are
/// expected to be used by frontends (e.g., input and output streams) can also
/// be accessed using `Solver::getDriverOptions()`.
#[derive(Clone, Debug, PartialEq)]
pub struct OptionInfo {
    /// The option name
    pub name: String,
    /// The option name aliases
    pub aliases: Vec<String>,
    /// The features this option does not support
    pub noSupports: Vec<String>,
    /// Whether the option was explicitly set by the user
    pub setByUser: bool,
    /// The category of this option
    pub category: modes::OptionCategory,
    /// The option value information
    pub valueInfo: OptionInfoVariant,
}

/* -------------------------------------------------------------------------- */
/* Statistics                                                                 */
/* -------------------------------------------------------------------------- */

/// `Stat::HistogramData`: representation of a histogram: maps names to
/// frequencies.
pub type HistogramData = BTreeMap<String, u64>;

/// `Stat::StatData`: the variant of what a statistic holds.
pub(crate) struct StatData {
    pub(crate) data: StatExportData,
}

/// Represents a snapshot of a single statistic value. See [Statistics] for
/// how statistics can be used.
/// A value can be of type `int64_t`, `double`, `std::string` or a histogram
/// (`std::map<std::string, uint64_t>`).
/// The value type can be queried (using `isInt()`, `isDouble()`, etc.) and
/// the stored value can be accessed (using `getInt()`, `getDouble()`, etc.).
/// It is possible to query whether this statistic is an internal statistic by
/// `isInternal()` and whether its value is the default value by `isDefault()`.
///
/// eikon: the copy constructor and copy assignment, which copy the data, are
/// `Clone`; `Stat()` is `Default`.
#[derive(Default)]
pub struct Stat {
    /// Whether this statistic is only meant for internal use
    pub(crate) d_internal: bool,
    /// Whether this statistic has the default value
    pub(crate) d_default: bool,
    /// The actual value
    pub(crate) d_data: Option<Box<StatData>>,
}

/// `Statistics::BaseType`: how the statistics are stored internally.
pub type BaseType = BTreeMap<String, Stat>;

/// Represents a snapshot of the solver statistics. See [Statistics] for how
/// statistics can be used.
/// Statistics can be queried from the Solver via `Solver::getStatistics()`,
/// and from the TermManager via `TermManager::getStatistics()`. An statistics
/// instance obtained from either call is independent of the `Solver` (and
/// its associated `TermManager` object: it will not change when new terms are
/// created or the solver's internal statistics do. It will also not be
/// invalidated if the solver/term manageris destroyed.
/// Iterating over this class (via `begin()` and `end()`) shows only public
/// statistics that have been changed. By passing appropriate flags to
/// `begin()`, statistics that are internal, defaulted, or both, can be
/// included as well. A single statistic value is represented as `Stat`.
#[derive(Default)]
pub struct Statistics {
    /// Internal data
    pub(crate) d_stats: BaseType,
}

/// `Statistics::iterator`: custom iterator to hide certain statistics from
/// regular iteration.
///
/// eikon: the position in the map is the index of an entry in the map's
/// order, which `d_base` lends; also a Rust iterator over the visible
/// entries.
#[derive(Clone)]
pub struct Statistics_iterator<'a> {
    pub(crate) d_it: usize,
    pub(crate) d_base: &'a BaseType,
    pub(crate) d_showInternal: bool,
    pub(crate) d_showDefault: bool,
}

/* -------------------------------------------------------------------------- */
/* Plugin                                                                     */
/* -------------------------------------------------------------------------- */

// eikon: `Plugin` is not ported yet (above).

/* -------------------------------------------------------------------------- */
/* Terminator                                                                 */
/* -------------------------------------------------------------------------- */

/// A cvc5 solver terminator.
///
/// This class can be connected to a cvc5 solver via
/// `Solver::setTerminator()` to provide a custom termination criterion.
/// If set, the solver will query `terminate()` regularly and terminate if
/// it returns true.
pub trait Terminator {
    /// Determine if the solver should terminate.
    fn terminate(&self) -> bool;
}

/* -------------------------------------------------------------------------- */
/* Proof                                                                      */
/* -------------------------------------------------------------------------- */

/// A cvc5 proof.  Proofs are trees and every proof object corresponds to the
/// root step of a proof.  The branches of the root step are the premises of
/// the step.
#[derive(Clone, Default)]
pub struct Proof {
    /// The associated node manager.
    pub(crate) d_nm: NodeManagerSharedPtr,
    /// The internal proof node wrapped by this proof object.
    pub(crate) d_proofNode: Option<Rc<internal::proof::proof_node::ProofNode>>,
}

/// `std::hash<cvc5::Proof>`, defined in src/api/cpp/cvc5.rs.
pub struct ProofHashFunction;

/* -------------------------------------------------------------------------- */
/* TermManager                                                                */
/* -------------------------------------------------------------------------- */

/// A cvc5 term manager.
///
/// eikon: a copy shares the node manager and the statistics, as a copy of
/// the `std::shared_ptr`s does (`Solver` keeps one).
#[derive(Clone)]
pub struct TermManager {
    /// The associated node manager.
    pub(crate) d_nm: Rc<internal::NodeManager>,
    /// The statistics collected on the Api level.
    pub(crate) d_stats: Option<Rc<crate::api::cpp::cvc5::APIStatistics>>,
    /// The statistics registry (independent from any Solver's registry).
    pub(crate) d_statsReg: Option<Rc<internal::util::statistics_registry::StatisticsRegistry>>,
}

/* -------------------------------------------------------------------------- */
/* Solver                                                                     */
/* -------------------------------------------------------------------------- */

/// A cvc5 solver.
///
/// eikon: the members that a reset replaces (`resetInternal`) are in
/// `RefCell`s, as the solver's methods are `const` and the solver is lent
/// to the parser and the driver, which keep it.
pub struct Solver {
    /// The associated term manager.
    pub(crate) d_tm: TermManager,
    /// Keep a copy of the original option settings (for resets).
    /// eikon: `pub` for its friend `main::CommandExecutor`, in another
    /// package.
    #[doc(hidden)]
    pub d_originalOptions: RefCell<Box<internal::Options>>,
    /// The SMT engine of this solver.
    /// eikon: `pub` for its friend `main::CommandExecutor`, in another
    /// package.
    #[doc(hidden)]
    pub d_slv: RefCell<Option<Rc<internal::smt::solver_engine::SolverEngine>>>,
    /// The random number generator of this solver.
    pub(crate) d_rng: RefCell<Option<Rc<internal::util::random::Random>>>,
    /// The connected terminator, if any, which stays connected on reset.
    pub(crate) d_terminator: RefCell<Option<Rc<dyn Terminator>>>,
}
