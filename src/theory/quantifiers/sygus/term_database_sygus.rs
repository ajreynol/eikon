//! Port of src/theory/quantifiers/sygus/term_database_sygus.{h,cpp}.
//!
//! Term database sygus class.
//!
//! eikon: `TermDbSygus` is made by `Rc::new_cyclic`, so that its explanation
//! and evaluation-unfolding utilities point back to it by a `Weak`, as cvc5's
//! do by `this` (docs/porting.md, "Mutual references"). Its members are in
//! `Cell`s and `RefCell`s, so that its methods take `&self`; its type
//! information is in `Rc`s, so that initializing one, which registers the
//! types of its subfields, holds no borrow of the map. The overloads of
//! `mkGeneric` are `mkGeneric` (with `var_count`), `mkGeneric_pre` and
//! `mkGeneric_simple`; those of `canonizeBuiltin` are one function with an
//! optional `var_count`; those of `sygusToBuiltin` are `sygusToBuiltin` and
//! `sygusToBuiltin_self`, which uses the node's own type. The `Trace`
//! statements are not ported.
//!
//! Left out: the oracle checker (`getOracleChecker`, and its use in
//! `rewriteNode`), as safe mode refuses oracles; the overload of
//! `toStreamSygus` that prints to a trace; `getMinTypeDepth`, `computeMinTypeDepthInternal`,
//! `getSygusNormalized` and `getNormalized`, which cvc5 declares without
//! defining, or defines without a caller (cvc5-changes.md, "Code that
//! nothing reaches"); and `d_enum_to_using_sym_cons`, which nothing writes,
//! so that `usingSymbolicConsForEnumerator` returns false.
//!
//! The conjecture of an enumerator, which owns the term database's owner's
//! modules, is a `Weak`; `None` is cvc5's null pointer, which `SygusInst`
//! registers its enumerators with.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::fmt;
use std::rc::{Rc, Weak};

use crate::base::ostream::{endl, ostream};
use crate::base::pointer::Pointer;
use crate::expr::bound_var_id::BoundVarId;
use crate::expr::dtype::DType;
use crate::expr::dtype_cons::DTypeConstructor;
use crate::expr::free_var_cache::FreeVarCache;
use crate::expr::internal_skolem_id::InternalSkolemId;
use crate::expr::node::{Node, TNode};
use crate::expr::type_node::TypeNode;
use crate::options::base_options::OutputTag;
use crate::options::datatypes_options::{SygusRewriterMode, SygusSimpleSymBreakMode};
use crate::options::quantifiers_options::SygusEnumMode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::datatypes::sygus_datatype_utils as dt_sygus_utils;
use crate::theory::datatypes::theory_datatypes_utils as dt_utils;
use crate::theory::incomplete_id::IncompleteId;
use crate::theory::inference_id::InferenceId;
use crate::theory::quantifiers::fun_def_evaluator::FunDefEvaluator;
use crate::theory::quantifiers::quantifiers_attributes::SygusPrintProxyAttribute;
use crate::theory::quantifiers::quantifiers_inference_manager::QuantifiersInferenceManager;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::sygus::sygus_eval_unfold::SygusEvalUnfold;
use crate::theory::quantifiers::sygus::sygus_explain::SygusExplain;
use crate::theory::quantifiers::sygus::synth_conjecture::SynthConjecture;
use crate::theory::quantifiers::sygus::type_info::SygusTypeInfo;
use crate::theory::theory::Effort;
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::theory::theory_state::TheoryState;
use crate::{
    AlwaysAssert, Assert, AssertEqual, Kind, NodeManager, Unreachable, Warning, attribute, stream,
};

/// Information about an enumerator.
///
/// We say an enumerator is a master enumerator if it is the variable that
/// we use to encode a function to synthesize, e.g. f in an enumerative
/// approach. The other enumerators are typically auxiliary enumerators.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EnumeratorRole {
    /// The enumerator populates a pool of terms (e.g. for PBE).
    ROLE_ENUM_POOL,
    /// The enumerator is the single solution of the problem.
    ROLE_ENUM_SINGLE_SOLUTION,
    /// The enumerator is part of the solution of the problem (e.g. multiple
    /// functions to synthesize).
    ROLE_ENUM_MULTI_SOLUTION,
    /// The enumerator must satisfy some set of constraints.
    ROLE_ENUM_CONSTRAINED,
}

impl fmt::Display for EnumeratorRole {
    fn fmt(&self, os: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EnumeratorRole::ROLE_ENUM_POOL => write!(os, "POOL"),
            EnumeratorRole::ROLE_ENUM_SINGLE_SOLUTION => write!(os, "SINGLE_SOLUTION"),
            EnumeratorRole::ROLE_ENUM_MULTI_SOLUTION => write!(os, "MULTI_SOLUTION"),
            EnumeratorRole::ROLE_ENUM_CONSTRAINED => write!(os, "CONSTRAINED"),
        }
    }
}

/// Term Database SyGuS
pub struct TermDbSygus {
    base: EnvObj,
    //------------------------------utilities
    /// Reference to the quantifiers state
    d_qstate: Weak<QuantifiersState>,
    /// Pointer to the quantifiers inference manager
    d_qim: RefCell<Option<Weak<QuantifiersInferenceManager>>>,
    /// sygus explanation
    d_syexp: SygusExplain,
    /// evaluator for recursive function definitions
    d_funDefEval: FunDefEvaluator,
    /// evaluation function unfolding utility
    d_eval_unfold: SygusEvalUnfold,
    //------------------------------end utilities

    //------------------------------enumerators
    /// mapping from enumerator terms to the conjecture they are associated
    /// with
    d_enum_to_conjecture: RefCell<BTreeMap<Node, Option<Weak<SynthConjecture>>>>,
    /// mapping from enumerator terms to the function-to-synthesize they are
    /// associated with
    d_enum_to_synth_fun: RefCell<BTreeMap<Node, Node>>,
    /// mapping from enumerator terms to the guard they are associated with
    /// The guard G for an enumerator e has the semantics
    ///   if G is true, then there are more values of e to enumerate".
    d_enum_to_active_guard: RefCell<BTreeMap<Node, Node>>,
    /// Mapping from enumerators to symmetry breaking clauses for them
    d_enum_to_sb_lemmas: RefCell<BTreeMap<Node, Vec<Node>>>,
    /// Mapping from symmetry breaking lemmas to type
    d_sb_lemma_to_type: RefCell<BTreeMap<Node, TypeNode>>,
    /// Mapping from symmetry breaking lemmas to size
    d_sb_lemma_to_size: RefCell<BTreeMap<Node, u32>>,
    /// Mapping from symmetry breaking lemmas to whether they are templates
    d_sb_lemma_to_isTempl: RefCell<BTreeMap<Node, bool>>,
    /// enumerators to whether they are actively-generated
    d_enum_active_gen: RefCell<BTreeMap<Node, bool>>,
    /// enumerators to whether they are variable agnostic
    d_enum_var_agnostic: RefCell<BTreeMap<Node, bool>>,
    /// enumerators to whether they are basic
    d_enum_basic: RefCell<BTreeMap<Node, bool>>,
    //------------------------------end enumerators
    /// Cache of getFreeVar
    d_fv: RefCell<FreeVarCache>,
    /// cache of getProxyVariable
    d_proxy_vars: RefCell<BTreeMap<TypeNode, BTreeMap<Node, Node>>>,

    pub d_true: Node,
    pub d_false: Node,

    // -----------------------------------type information
    /// mapping from sygus types to whether they have been registered
    d_registerStatus: RefCell<BTreeMap<TypeNode, bool>>,
    /// the type information for each sygus datatype type that has been
    /// registered with this class.
    d_tinfo: RefCell<BTreeMap<TypeNode, Rc<SygusTypeInfo>>>,
    /// a map from selectors to the weight of their constructor, minimal over
    /// the constructors of a type that have it
    d_sel_weight: RefCell<BTreeMap<TypeNode, BTreeMap<Node, u32>>>,
}

struct CanonizeBuiltinAttributeId;
attribute!(CanonizeBuiltinAttribute = Attribute<CanonizeBuiltinAttributeId, Node>);

struct SygusToBuiltinAttributeId;
attribute!(SygusToBuiltinAttribute = Attribute<SygusToBuiltinAttributeId, Node>);

impl TermDbSygus {
    pub fn new(env: &Rc<Env>, qs: &Weak<QuantifiersState>) -> Rc<Self> {
        Rc::new_cyclic(|this: &Weak<TermDbSygus>| {
            let base = EnvObj::new(env);
            let nm = base.nodeManager();
            let d_syexp = SygusExplain::new(env, this.clone());
            let d_funDefEval = FunDefEvaluator::new(env);
            let d_eval_unfold = SygusEvalUnfold::new(env, this.clone());
            let d_true = nm.mkConst(&true);
            let d_false = nm.mkConst(&false);
            TermDbSygus {
                base,
                d_qstate: qs.clone(),
                d_qim: RefCell::new(None),
                d_syexp,
                d_funDefEval,
                d_eval_unfold,
                d_enum_to_conjecture: RefCell::new(BTreeMap::new()),
                d_enum_to_synth_fun: RefCell::new(BTreeMap::new()),
                d_enum_to_active_guard: RefCell::new(BTreeMap::new()),
                d_enum_to_sb_lemmas: RefCell::new(BTreeMap::new()),
                d_sb_lemma_to_type: RefCell::new(BTreeMap::new()),
                d_sb_lemma_to_size: RefCell::new(BTreeMap::new()),
                d_sb_lemma_to_isTempl: RefCell::new(BTreeMap::new()),
                d_enum_active_gen: RefCell::new(BTreeMap::new()),
                d_enum_var_agnostic: RefCell::new(BTreeMap::new()),
                d_enum_basic: RefCell::new(BTreeMap::new()),
                d_fv: RefCell::new(FreeVarCache::default()),
                d_proxy_vars: RefCell::new(BTreeMap::new()),
                d_true,
                d_false,
                d_registerStatus: RefCell::new(BTreeMap::new()),
                d_tinfo: RefCell::new(BTreeMap::new()),
                d_sel_weight: RefCell::new(BTreeMap::new()),
            }
        })
    }

    /// Finish init, which sets the inference manager
    pub fn finishInit(&self, qim: &Weak<QuantifiersInferenceManager>) {
        *self.d_qim.borrow_mut() = Some(qim.clone());
    }

    /// Reset
    pub fn reset(&self, _e: Effort) -> bool {
        true
    }

    /// Identify this utility
    pub fn identify(&self) -> String {
        "TermDbSygus".to_string()
    }

    /// register the sygus type
    ///
    /// This initializes this database for sygus datatype type tn. This may
    /// throw an assertion failure if the sygus grammar has type errors.
    /// Otherwise, after registering a sygus type, the query functions of this
    /// class (isKindArg, getConsNumKind, etc.) can be called for tn. It
    /// returns true if tn is a sygus datatype type.
    pub fn registerSygusType(&self, tn: &TypeNode) -> bool {
        if let Some(it) = self.d_registerStatus.borrow().get(tn) {
            // already registered
            return *it;
        }
        self.d_registerStatus.borrow_mut().insert(tn.clone(), false);
        // it must be a sygus datatype
        if !tn.isDatatype() {
            return false;
        }
        let dt = tn.getDType();
        if !dt.isSygus() {
            return false;
        }
        self.d_registerStatus.borrow_mut().insert(tn.clone(), true);
        let sti = Rc::new(SygusTypeInfo::new());
        self.d_tinfo.borrow_mut().insert(tn.clone(), sti.clone());
        sti.initialize(self, tn);
        true
    }

    //------------------------------utilities
    /// get the explanation utility
    pub fn getExplain(&self) -> &SygusExplain {
        &self.d_syexp
    }
    /// get the evaluator for recursive function definitions
    pub fn getFunDefEvaluator(&self) -> &FunDefEvaluator {
        &self.d_funDefEval
    }
    /// evaluation unfolding utility
    pub fn getEvalUnfold(&self) -> &SygusEvalUnfold {
        &self.d_eval_unfold
    }
    //------------------------------end utilities

    //------------------------------enumerators
    /// Register the sygus term e as an enumerator.
    ///
    /// This allocates information for e. The argument f is the function
    /// to synthesize that e is associated with, and erole is its role.
    ///
    pub fn registerEnumerator(
        &self,
        e: &Node,
        f: &Node,
        conj: Option<&Weak<SynthConjecture>>,
        erole: EnumeratorRole,
    ) {
        if self.d_enum_to_conjecture.borrow().contains_key(e) {
            // already registered
            return;
        }
        // register its type
        let et = e.getType(None);
        self.registerSygusType(&et);
        self.d_enum_to_conjecture
            .borrow_mut()
            .insert(e.clone(), conj.cloned());
        self.d_enum_to_synth_fun
            .borrow_mut()
            .insert(e.clone(), f.clone());
        let nm = self.base.nodeManager();

        // depending on if we are using symbolic constructors, introduce
        // symmetry breaking lemma templates for each relevant subfield type of
        // the grammar
        let eti = self.getTypeInfo(&et);
        let mut sf_types: Vec<TypeNode> = Vec::new();
        eti.getSubfieldTypes(&mut sf_types);
        let (sharedSel, sygusEnumMode, sygusStream, sygusRepairConst) = {
            let opts = self.base.options();
            let opts = opts.borrow();
            (
                opts.datatypes().dtSharedSelectors,
                opts.quantifiers().sygusEnumMode,
                opts.quantifiers().sygusStream,
                opts.quantifiers().sygusRepairConst,
            )
        };
        // whether this enumerator relies on any-constant constructors
        let mut usingAnyConst = false;
        // for each type of subfield type of this enumerator
        for stn in &sf_types {
            let mut rm_indices: Vec<u32> = Vec::new();
            Assert!(stn.isDatatype());
            let sti = self.getTypeInfo(stn);
            let dt = stn.getDType();
            let anyC = sti.getAnyConstantConsNum();
            if anyC != -1 {
                usingAnyConst = true;
                for j in 0..dt.getNumConstructors() as u32 {
                    let isAnyC = j as i32 == anyC;
                    if !isAnyC {
                        // if we are using the any constant constructor, do not
                        // use any concrete constant
                        let c_op = sti.getConsNumConst(j);
                        if !c_op.isNull() {
                            rm_indices.push(j);
                        }
                    }
                }
            }
            for &rindex in &rm_indices {
                // make the apply-constructor corresponding to an application
                // of the constant or "any constant" constructor
                // we call getInstCons since in the case of any constant
                // constructors, it is necessary to generate a term of the form
                // any_constant( x.0 ) for a fresh variable x.0.
                let fv = Node::from(&self.getFreeVar(stn, 0));
                let exc_val = dt_utils::getInstCons(&fv, &dt, rindex as usize, sharedSel);
                // should not include the constuctor in any subterm
                let x = Node::from(&self.getFreeVar(stn, 0));
                let mut lem = self
                    .getExplain()
                    .getExplanationForEquality_node(&x, &exc_val, None);
                lem = lem.negate();
                // the size of the subterm we are blocking is the weight of the
                // constructor (usually zero)
                self.registerSymBreakLemma(
                    e,
                    &lem,
                    stn,
                    dt.index(rindex as usize).getWeight(),
                    None,
                );
            }
        }

        // determine if we are actively-generated
        let mut isActiveGen = false;
        if sygusEnumMode != SygusEnumMode::SMART {
            if erole == EnumeratorRole::ROLE_ENUM_MULTI_SOLUTION
                || erole == EnumeratorRole::ROLE_ENUM_CONSTRAINED
            {
                // If the enumerator is a solution for a conjecture with
                // multiple functions, we do not use active generation. If we
                // did, we would have to generate a "product" of two
                // actively-generated enumerators. That is, given a conjecture
                // with two functions-to-synthesize with enumerators e_f and
                // e_g, and if these enumerators generated:
                // e_f -> t1, ..., tn
                // e_g -> s1, ..., sm
                // The sygus module in charge of this conjecture would expect
                // constructCandidates calls of the form
                //   (e_f,e_g) -> (ti, sj)
                // for each i,j. We instead use passive enumeration in this
                // case.
                //
                // If the enumerator is constrained, it cannot be actively
                // generated.
            } else if erole == EnumeratorRole::ROLE_ENUM_POOL {
                // If the enumerator is used for generating a pool of values,
                // we always use active generation.
                isActiveGen = true;
            } else if erole == EnumeratorRole::ROLE_ENUM_SINGLE_SOLUTION {
                // If the enumerator is the single function-to-synthesize, if
                // auto is enabled, we infer whether it is better to enable
                // active generation.
                if sygusEnumMode == SygusEnumMode::AUTO {
                    // We use active generation if the grammar of the
                    // enumerator does not have ITE and does not have Boolean
                    // connectives. Experimentally, it is better to use passive
                    // generation for these cases since it enables useful
                    // search space pruning techniques, e.g. evaluation
                    // unfolding, conjecture-specific symmetry breaking. Also,
                    // if sygus-stream is enabled, we always use active
                    // generation, since the use cases of sygus stream are to
                    // find many solutions to an easy problem, where the
                    // bottleneck often becomes the large number of "exclude
                    // the current solution" clauses.
                    if sygusStream || (!eti.hasIte() && !eti.hasBoolConnective()) {
                        isActiveGen = true;
                    }
                } else {
                    isActiveGen = true;
                }
            } else {
                Unreachable!("Unknown enumerator mode in registerEnumerator");
            }
        }
        // Currently, actively-generated enumerators are either basic or
        // variable agnostic.
        let isVarAgnostic = isActiveGen && sygusEnumMode == SygusEnumMode::VAR_AGNOSTIC;
        self.d_enum_var_agnostic
            .borrow_mut()
            .insert(e.clone(), isVarAgnostic);
        if isVarAgnostic {
            // requires variable subclasses
            eti.initializeVarSubclasses();
            // If no subclass has more than one variable, do not use variable
            // agnostic enumeration
            let useVarAgnostic = !eti.isSubclassVarTrivial();
            if !useVarAgnostic {
                self.d_enum_var_agnostic
                    .borrow_mut()
                    .insert(e.clone(), false);
                isActiveGen = false;
            }
        }
        // When we are using smart enumeration, we often do not consider model
        // values for arguments of any-constant constructors (in
        // sygus_explain.cpp), hence those blocking lemmas are refutation
        // unsound. For simplicity, we mark unsound once and for all at the
        // beginning, meaning we do not answer "infeasible" when using smart
        // enumeration + any-constant constructors. Using --sygus-repair-const
        // on the other hand avoids this incompleteness, which is checked here.
        if !isActiveGen && usingAnyConst && !sygusRepairConst {
            let qim = self.qim();
            qim.setRefutationUnsound(IncompleteId::QUANTIFIERS_SYGUS_SMART_BLOCK_ANY_CONSTANT);
            Warning!(
                "Warning: The SyGuS solver is incomplete when symbolic constants ",
                "are used in grammars and --sygus-repair-const is disabled.",
                "\n"
            );
        }
        self.d_enum_active_gen
            .borrow_mut()
            .insert(e.clone(), isActiveGen);
        self.d_enum_basic
            .borrow_mut()
            .insert(e.clone(), isActiveGen && !isVarAgnostic);
        // We make an active guard if we will be explicitly blocking solutions
        // for the enumerator. This is the case if the role of the enumerator is
        // to populate a pool of terms, or (some cases) of when it is actively
        // generated.
        if isActiveGen || erole == EnumeratorRole::ROLE_ENUM_POOL {
            // make the guard
            let mut ag = NodeManager::mkDummySkolem("eG", &nm.booleanType(), None);
            // must ensure it is a literal immediately here
            ag = self.d_qstate.get().getValuation().ensureLiteral(&ag);
            // must ensure that it is asserted as a literal before we begin
            // solving
            let lem = nm.mkNode(Kind::OR, (&ag, &ag.negate()));
            let qim = self.qim();
            qim.preferPhase(&ag, true);
            qim.lemma(
                &lem,
                InferenceId::QUANTIFIERS_SYGUS_ENUM_ACTIVE_GUARD_SPLIT,
                None,
            );
            self.d_enum_to_active_guard
                .borrow_mut()
                .insert(e.clone(), ag);
        }
        // for debugging
        if self.base.isOutputOn(OutputTag::SYGUS_ENUMERATOR) {
            let out = self.base.output(OutputTag::SYGUS_ENUMERATOR);
            let out = &mut *out.borrow_mut();
            stream!(out, "(sygus-enumerator");
            if !f.isNull() {
                Assert!(f.getInternalSkolemId() == InternalSkolemId::QUANTIFIERS_SYNTH_FUN_EMBED);
                let ski = f.getSkolemIndices();
                // get the argument, which is stored after the internal
                // identifier
                Assert!(ski.len() == 2);
                stream!(out, " :synth-fun ", ski[1]);
            }
            stream!(out, " :role ", erole);
            let ty = if isActiveGen {
                if self.d_enum_var_agnostic.borrow()[e] {
                    "VAR_AGNOSTIC"
                } else {
                    "FAST"
                }
            } else {
                "SMART"
            };
            stream!(out, " :type ", ty);
            stream!(out, ")", endl);
        }
    }

    /// is e an enumerator registered with this class?
    pub fn isEnumerator(&self, e: &Node) -> bool {
        self.d_enum_to_conjecture.borrow().contains_key(e)
    }
    /// return the conjecture e is associated with
    pub fn getConjectureForEnumerator(&self, e: &Node) -> Option<Rc<SynthConjecture>> {
        self.d_enum_to_conjecture
            .borrow()
            .get(e)
            .and_then(|c| c.as_ref().map(|c| c.get()))
    }
    /// return the function-to-synthesize e is associated with
    pub fn getSynthFunForEnumerator(&self, e: &Node) -> Node {
        self.d_enum_to_synth_fun
            .borrow()
            .get(e)
            .cloned()
            .unwrap_or_else(Node::null)
    }
    /// get active guard for enumerator e
    pub fn getActiveGuardForEnumerator(&self, e: &Node) -> Node {
        self.d_enum_to_active_guard
            .borrow()
            .get(e)
            .cloned()
            .unwrap_or_else(Node::null)
    }
    /// are we using symbolic constructors for enumerator e?
    ///
    /// eikon: false, as in cvc5, whose map for it nothing writes (above).
    pub fn usingSymbolicConsForEnumerator(&self, _e: &Node) -> bool {
        false
    }
    /// is this enumerator agnostic to variables?
    pub fn isVariableAgnosticEnumerator(&self, e: &Node) -> bool {
        self.d_enum_var_agnostic
            .borrow()
            .get(e)
            .copied()
            .unwrap_or(false)
    }
    /// is this a "basic" enumerator.
    ///
    /// A basic enumerator is one that does not rely on the sygus extension
    /// for symmetry breaking. This is the case for actively-generated
    /// enumerators that are not variable agnostic.
    pub fn isBasicEnumerator(&self, e: &Node) -> bool {
        self.d_enum_basic.borrow().get(e).copied().unwrap_or(false)
    }
    /// is this a "passively-generated" enumerator?
    ///
    /// A passively-generated enumerator is one for which the terms it
    /// enumerates are obtained by looking at its model value only. For
    /// passively-generated enumerators, it is the responsibility of the user
    /// of that enumerator (say a SygusModule) to block the current model value
    /// of it before asking for another value. By default, the Cegis module
    /// uses passively-generated enumerators and "conjecture-specific
    /// refinement" to rule out models for passively-generated enumerators.
    ///
    /// On the other hand, an actively-generated enumerator is one for which
    /// the terms it enumerates are not necessarily a subset of the model
    /// values the enumerator takes. Actively-generated enumerators are
    /// centrally managed by SynthConjecture. The user of actively-generated
    /// enumerators are prohibited from influencing its model value. For
    /// example, conjecture-specific refinement in Cegis is not applied to
    /// actively-generated enumerators.
    pub fn isPassiveEnumerator(&self, e: &Node) -> bool {
        self.d_enum_active_gen
            .borrow()
            .get(e)
            .map(|b| !*b)
            .unwrap_or(true)
    }
    /// get all registered enumerators
    pub fn getEnumerators(&self, mts: &mut Vec<Node>) {
        mts.extend(self.d_enum_to_conjecture.borrow().keys().cloned());
    }
    /// Register symmetry breaking lemma
    ///
    /// This function adds the sygus symmetry breaking lemma template lem for
    /// enumerator e. This lemma is associated with a sygus type tn, and
    /// a size sz, which is the minimum size of the term it blocks (see
    /// SygusExtension::registerSymBreakLemma).
    ///
    /// The argument isTempl is whether this lemma is a template; templates
    /// are instantiated for each subterm of e of type tn.
    ///
    /// eikon: `isTempl = true` is the default, `None`.
    pub fn registerSymBreakLemma(
        &self,
        e: &Node,
        lem: &Node,
        tn: &TypeNode,
        sz: u32,
        isTempl: Option<bool>,
    ) {
        let isTempl = isTempl.unwrap_or(true);
        self.d_enum_to_sb_lemmas
            .borrow_mut()
            .entry(e.clone())
            .or_default()
            .push(lem.clone());
        self.d_sb_lemma_to_type
            .borrow_mut()
            .insert(lem.clone(), tn.clone());
        self.d_sb_lemma_to_size.borrow_mut().insert(lem.clone(), sz);
        self.d_sb_lemma_to_isTempl
            .borrow_mut()
            .insert(lem.clone(), isTempl);
    }
    /// Has symmetry breaking lemmas been added for any enumerator?
    pub fn hasSymBreakLemmas(&self, enums: &mut Vec<Node>) -> bool {
        let sbl = self.d_enum_to_sb_lemmas.borrow();
        if !sbl.is_empty() {
            enums.extend(sbl.keys().cloned());
            return true;
        }
        false
    }
    /// Get symmetry breaking lemmas
    ///
    /// Returns the set of symmetry breaking lemmas that have been registered
    /// for enumerator e. It adds these to lemmas.
    pub fn getSymBreakLemmas(&self, e: &Node, lemmas: &mut Vec<Node>) {
        if let Some(sb) = self.d_enum_to_sb_lemmas.borrow().get(e) {
            lemmas.extend(sb.iter().cloned());
        }
    }
    /// Get the type of the symmetry breaking lemma lem
    pub fn getTypeForSymBreakLemma(&self, lem: &Node) -> TypeNode {
        let m = self.d_sb_lemma_to_type.borrow();
        let it = m.get(lem);
        Assert!(it.is_some());
        it.cloned().unwrap_or_else(TypeNode::null)
    }
    /// Get the size of the symmetry breaking lemma lem
    pub fn getSizeForSymBreakLemma(&self, lem: &Node) -> u32 {
        let m = self.d_sb_lemma_to_size.borrow();
        let it = m.get(lem);
        Assert!(it.is_some());
        it.copied().unwrap_or(0)
    }
    /// Returns true if lem is a lemma template, false if lem is a lemma
    pub fn isSymBreakLemmaTemplate(&self, lem: &Node) -> bool {
        let m = self.d_sb_lemma_to_isTempl.borrow();
        let it = m.get(lem);
        Assert!(it.is_some());
        it.copied().unwrap_or(false)
    }
    /// Clear information about symmetry breaking lemmas for enumerator e
    pub fn clearSymBreakLemmas(&self, e: &Node) {
        self.d_enum_to_sb_lemmas.borrow_mut().remove(e);
    }
    //------------------------------end enumerators

    //-----------------------------conversion from sygus to builtin
    /// get free variable
    ///
    /// This class caches a list of free variables for each type, which are
    /// used, for instance, for constructing canonical forms of terms with free
    /// variables. This function returns the i^th free variable for type tn.
    pub fn getFreeVar(&self, tn: &TypeNode, i: usize) -> TNode {
        self.d_fv.borrow_mut().getFreeVar(tn, i)
    }
    /// get free variable and increment
    ///
    /// This function returns the next free variable for type tn, and
    /// increments the counter in var_count for that type.
    pub fn getFreeVarInc(&self, tn: &TypeNode, var_count: &mut BTreeMap<TypeNode, usize>) -> TNode {
        self.d_fv.borrow_mut().getFreeVarInc(tn, var_count)
    }
    /// Get sygus proxy variable
    ///
    /// Returns a fresh variable of type tn with the SygusPrintProxyAttribute set
    /// to constant c. The type tn should be a sygus datatype type, and the type
    /// of c should be the analog type of tn. The semantics of the returned node
    /// is "the variable of sygus datatype tn that encodes constant c".
    pub fn getProxyVariable(&self, tn: &TypeNode, c: &Node) -> Node {
        Assert!(tn.isDatatype());
        Assert!(tn.getDType().isSygus());
        Assert!(tn.getDType().getSygusType() == c.getType(None));

        if let Some(k) = self.d_proxy_vars.borrow().get(tn).and_then(|m| m.get(c)) {
            return k.clone();
        }
        let ti = self.getTypeInfo(tn);
        let anyC = ti.getAnyConstantConsNum();
        let nm = self.base.nodeManager();
        let k;
        if anyC == -1 {
            k = NodeManager::mkDummySkolem("sy", tn, None);
            k.setAttribute(SygusPrintProxyAttribute, c.clone());
        } else {
            let dt = tn.getDType();
            k = nm.mkNode(
                Kind::APPLY_CONSTRUCTOR,
                (&dt.index(anyC as usize).getConstructor(), c),
            );
        }
        self.d_proxy_vars
            .borrow_mut()
            .entry(tn.clone())
            .or_default()
            .insert(c.clone(), k.clone());
        k
    }
    /// make generic
    ///
    /// This function returns a builtin term f( t1, ..., tn ) where f is the
    /// builtin op of the sygus datatype constructor specified by datatype dt
    /// and index c. The mapping pre maps child indices to the term for that
    /// index in the term we are constructing. That is, for each i = 1,...,n:
    ///   If i is in the domain of pre, then ti = pre[i].
    ///   If i is not in the domain of pre, then ti = d_fv[1][ var_count[Ti ] ],
    ///   and var_count[Ti] is incremented.
    /// If doBetaRed is true, then lambda operators are eagerly eliminated via
    /// beta reduction.
    ///
    /// eikon: `doBetaRed = true` is the default, `None`.
    pub fn mkGeneric(
        &self,
        dt: &DType,
        c: u32,
        var_count: &mut BTreeMap<TypeNode, usize>,
        pre: &BTreeMap<i32, Node>,
        doBetaRed: Option<bool>,
    ) -> Node {
        let doBetaRed = doBetaRed.unwrap_or(true);
        Assert!((c as usize) < dt.getNumConstructors());
        Assert!(dt.isSygus());
        Assert!(!dt.index(c as usize).getSygusOp().isNull());
        let mut children: Vec<Node> = Vec::new();
        let dc = dt.index(c as usize);
        for i in 0..dc.getNumArgs() {
            let a = if let Some(a) = pre.get(&(i as i32)) {
                a.clone()
            } else {
                let tna = dc.getArgType(i);
                let mut a = Node::from(&self.getFreeVarInc(&tna, var_count));
                if tna.isSygusDatatype() {
                    a = self.getBuiltinFreeVarFor(&a);
                }
                a
            };
            Assert!(!a.isNull());
            children.push(a);
        }
        dt_sygus_utils::mkSygusTerm(dt, c, &children, Some(doBetaRed), None)
    }
    /// same as above, but with empty var_count
    ///
    /// eikon: `doBetaRed = true` is the default, `None`.
    pub fn mkGeneric_pre(
        &self,
        dt: &DType,
        c: i32,
        pre: &BTreeMap<i32, Node>,
        doBetaRed: Option<bool>,
    ) -> Node {
        let mut var_count: BTreeMap<TypeNode, usize> = BTreeMap::new();
        self.mkGeneric(dt, c as u32, &mut var_count, pre, doBetaRed)
    }
    /// same as above, but with empty pre
    ///
    /// eikon: `doBetaRed = true` is the default, `None`.
    pub fn mkGeneric_simple(&self, dt: &DType, c: i32, doBetaRed: Option<bool>) -> Node {
        let pre: BTreeMap<i32, Node> = BTreeMap::new();
        self.mkGeneric_pre(dt, c, &pre, doBetaRed)
    }
    /// makes a symbolic term concrete
    ///
    /// Given a sygus datatype term n of type tn with holes (symbolic
    /// constructor applications), this function returns a term in which holes
    /// are replaced by unique variables. To track counts of type variables,
    /// var_count is used.
    ///
    /// eikon: the overload without `var_count` is this function with `None`,
    /// which counts from no variable.
    pub fn canonizeBuiltin(
        &self,
        n: &Node,
        var_count: Option<&mut BTreeMap<TypeNode, usize>>,
    ) -> Node {
        let mut fresh: BTreeMap<TypeNode, usize> = BTreeMap::new();
        let var_count = var_count.unwrap_or(&mut fresh);
        // has it already been computed?
        if var_count.is_empty() && n.hasAttribute(CanonizeBuiltinAttribute) {
            return n.getAttribute(CanonizeBuiltinAttribute);
        }
        let mut ret = n.clone();
        // it is symbolic if it represents "any constant"
        if n.getKind() == Kind::APPLY_SELECTOR {
            let tn = n[0].getType(None);
            ret = Node::from(&self.getFreeVarInc(&tn, var_count));
            if tn.isSygusDatatype() {
                ret = self.getBuiltinFreeVarFor(&ret);
            }
        } else if n.getKind() != Kind::APPLY_CONSTRUCTOR {
            ret = n.clone();
        } else {
            Assert!(n.getKind() == Kind::APPLY_CONSTRUCTOR);
            let mut childChanged = false;
            let mut children: Vec<Node> = vec![n.getOperator()];
            for j in 0..n.getNumChildren() {
                let child = self.canonizeBuiltin(&Node::from(&n[j]), Some(&mut *var_count));
                childChanged = childChanged || child != n[j];
                children.push(child);
            }
            if childChanged {
                ret = self
                    .base
                    .nodeManager()
                    .mkNode(Kind::APPLY_CONSTRUCTOR, &children);
            }
        }
        // cache if we had a fresh variable count
        if var_count.is_empty() {
            n.setAttribute(CanonizeBuiltinAttribute, ret.clone());
        }
        AssertEqual!(ret.getType(None), n.getType(None));
        ret
    }

    /// sygus to builtin
    ///
    /// Given a sygus datatype term n of type tn, this function returns its
    /// analog, that is, the term that n encodes.
    pub fn sygusToBuiltin(&self, n: &Node, tn: &TypeNode) -> Node {
        if n.isConst() {
            // if its a constant, we use the datatype utility version
            return dt_sygus_utils::sygusToBuiltin(n, None);
        }
        Assert!(n.getType(None) == *tn);
        if !tn.isDatatype() {
            return n.clone();
        }
        // has it already been computed?
        if n.hasAttribute(SygusToBuiltinAttribute) {
            return n.getAttribute(SygusToBuiltinAttribute);
        }
        let dt = tn.getDType();
        if !dt.isSygus() {
            return n.clone();
        }
        if n.getKind() == Kind::APPLY_CONSTRUCTOR {
            let i = dt_utils::indexOf(&n.getOperator());
            let dc = dt.index(i);
            Assert!(n.getNumChildren() == dc.getNumArgs());
            let mut pre: BTreeMap<i32, Node> = BTreeMap::new();
            for j in 0..n.getNumChildren() {
                pre.insert(
                    j as i32,
                    self.sygusToBuiltin(&Node::from(&n[j]), &dc.getArgType(j)),
                );
            }
            let ret = self.mkGeneric_pre(&dt, i as i32, &pre, None);
            // cache
            n.setAttribute(SygusToBuiltinAttribute, ret.clone());
            return ret;
        }
        if n.hasAttribute(SygusPrintProxyAttribute) {
            // this variable was associated by an attribute to a builtin node
            return n.getAttribute(SygusPrintProxyAttribute);
        }
        // It should be a free variable allocated by this class.
        Assert!(self.d_fv.borrow().isFreeVar(n));
        self.getBuiltinFreeVarFor(n)
    }
    /// same as above, but without tn
    pub fn sygusToBuiltin_self(&self, n: &Node) -> Node {
        self.sygusToBuiltin(n, &n.getType(None))
    }
    /// Evaluate builtin
    ///
    /// bn is a term of some sygus datatype tn. This function returns the rewritten
    /// form of bn [ args / vars(tn) ], where vars(tn) is the sygus variable
    /// list for type tn (see DatatypeDeclaration::setSygus).
    ///
    /// If tryEval is true, we first try to evaluate the term (which may fail).
    ///
    /// eikon: `tryEval = true` is the default, `None`.
    pub fn evaluateBuiltin(
        &self,
        tn: &TypeNode,
        bn: &Node,
        args: &[Node],
        tryEval: Option<bool>,
    ) -> Node {
        let tryEval = tryEval.unwrap_or(true);
        if args.is_empty() {
            return self.base.rewrite(bn);
        }
        Assert!(self.isRegistered(tn));
        let ti = self.getTypeInfo(tn);
        let varlist = ti.getVarList().clone();
        Assert!(varlist.len() == args.len());

        let mut res = Node::null();
        if tryEval {
            // Try evaluating, which is much faster than substitution+rewriting.
            // This may fail if there is a subterm of bn under the
            // substitution that is not constant, or if an operator in bn is not
            // supported by the evaluator
            res = self.base.evaluate(bn, &varlist, args, true);
        }
        if res.isNull() {
            // must do substitution
            res = bn.substitute_iter(&varlist, args, None);
        }
        // Call the rewrite node function, which may involve recursive function
        // evaluation.
        self.rewriteNode(&res)
    }
    /// Is evaluation point?
    ///
    /// Returns true if n is of the form eval( x, c1...cn ) for some variable x
    /// and constants c1...cn.
    pub fn isEvaluationPoint(&self, n: &Node) -> bool {
        if n.getKind() != Kind::DT_SYGUS_EVAL {
            return false;
        }
        if !n[0].isVar() {
            return false;
        }
        for i in 1..n.getNumChildren() {
            if !n[i].isConst() {
                return false;
            }
        }
        true
    }
    /// Get the builtin type of a sygus datatype type tn. That is, the type
    /// the sygus datatype tn encodes.
    pub fn sygusToBuiltinType(&self, tn: &TypeNode) -> TypeNode {
        let m = self.d_tinfo.borrow();
        let it = m.get(tn);
        Assert!(it.is_some());
        it.expect("registered sygus type").getBuiltinType()
    }
    //-----------------------------end conversion from sygus to builtin

    /// get type information for sygus type tn
    pub fn getTypeInfo(&self, tn: &TypeNode) -> Rc<SygusTypeInfo> {
        let m = self.d_tinfo.borrow();
        AlwaysAssert!(m.contains_key(tn));
        m[tn].clone()
    }
    /// Rewrite the given node using the utilities in this class. This may
    /// perform (standard) rewriting, unfolding of recursive functions, and
    /// evaluation of oracles.
    pub fn rewriteNode(&self, n: &Node) -> Node {
        let (sygusRewriter, sygusRecFun) = {
            let opts = self.base.options();
            let opts = opts.borrow();
            (
                opts.datatypes().sygusRewriter,
                opts.quantifiers().sygusRecFun,
            )
        };
        let mut res = if sygusRewriter == SygusRewriterMode::EXTENDED {
            self.base.extendedRewrite(n, None)
        } else {
            self.base.rewrite(n)
        };
        if res.isConst() {
            // constant, we are done
            return res;
        }
        if sygusRecFun && self.d_funDefEval.hasDefinitions() {
            // If recursive functions are enabled, then we use the recursive
            // function evaluation utility.
            let fres = self.d_funDefEval.evaluateDefinitions(&res);
            if !fres.isNull() {
                res = fres;
            }
            // It may have failed, in which case there are undefined symbols in
            // res or we reached the limit of evaluations. In this case, we
            // revert to the result of rewriting in the return statement below.
        }
        res
    }

    /// print to sygus stream n on output out
    pub fn toStreamSygus(out: &mut dyn ostream, n: &Node) {
        if n.isNull() {
            stream!(out, n);
            return;
        }
        // use external conversion
        stream!(out, dt_sygus_utils::sygusToBuiltin(n, Some(true)));
    }

    /// get the inference manager, which `finishInit` sets
    fn qim(&self) -> Rc<QuantifiersInferenceManager> {
        self.d_qim
            .borrow()
            .as_ref()
            .expect("TermDbSygus without an inference manager")
            .get()
    }

    /// Get the builtin free variable for a sygus free variable v. This returns
    /// the bound variable of the analog type of the sygus type of v whose
    /// bound variable id is QUANT_SYGUS_BUILTIN_FV, indexed by v.
    fn getBuiltinFreeVarFor(&self, v: &Node) -> Node {
        Assert!(self.d_fv.borrow().isFreeVar(v));
        let tn = v.getType(None);
        Assert!(tn.isSygusDatatype());
        let vtn = tn.getDType().getSygusType();
        let nm = self.base.nodeManager();
        let bvm = nm.getBoundVarManager();
        bvm.mkBoundVar(BoundVarId::QUANT_SYGUS_BUILTIN_FV, v, &vtn)
    }

    //-----------------------------general sygus utilities
    /// is tn a registered sygus type?
    pub fn isRegistered(&self, tn: &TypeNode) -> bool {
        self.d_tinfo.borrow().contains_key(tn)
    }
    /// get the weight of the selector, where tn is the domain of sel
    pub fn getSelectorWeight(&self, tn: &TypeNode, sel: &Node) -> u32 {
        if !self.d_sel_weight.borrow().contains_key(tn) {
            self.d_sel_weight
                .borrow_mut()
                .insert(tn.clone(), BTreeMap::new());
            let dt = tn.getDType();
            let sharedSel = self.base.options().borrow().datatypes().dtSharedSelectors;
            for i in 0..dt.getNumConstructors() {
                let dc = dt.index(i);
                let cw = dc.getWeight();
                for j in 0..dc.getNumArgs() {
                    let csel = dt_utils::getSelector(tn, &dc, j, sharedSel);
                    let mut sw = self.d_sel_weight.borrow_mut();
                    let itsw = sw.get_mut(tn).expect("inserted above");
                    match itsw.get(&csel) {
                        Some(w) if cw >= *w => {}
                        _ => {
                            itsw.insert(csel, cw);
                        }
                    }
                }
            }
        }
        let mut sw = self.d_sel_weight.borrow_mut();
        let itsw = sw.get_mut(tn).expect("computed above");
        Assert!(itsw.contains_key(sel));
        *itsw.entry(sel.clone()).or_insert(0)
    }
    /// get arg type
    pub fn getArgType(&self, c: &DTypeConstructor, i: u32) -> TypeNode {
        Assert!((i as usize) < c.getNumArgs());
        c.getArgType(i as usize)
    }
    /// Do constructors c1 and c2 have the same type?
    pub fn isTypeMatch(&self, c1: &DTypeConstructor, c2: &DTypeConstructor) -> bool {
        if c1.getNumArgs() != c2.getNumArgs() {
            return false;
        }
        for i in 0..c1.getNumArgs() as u32 {
            if self.getArgType(c1, i) != self.getArgType(c2, i) {
                return false;
            }
        }
        true
    }
    /// return whether n is an application of a symbolic constructor.
    ///
    /// A symbolic constructor is a constructor whose argument is a builtin
    /// term, which is used to represent "any constant" of a type.
    pub fn isSymbolicConsApp(&self, n: &Node) -> bool {
        if n.getKind() != Kind::APPLY_CONSTRUCTOR {
            return false;
        }
        let tn = n.getType(None);
        Assert!(tn.isDatatype());
        let dt = tn.getDType();
        Assert!(dt.isSygus());
        let cindex = dt_utils::indexOf(&n.getOperator());
        // it is symbolic if it represents "any constant"
        dt.index(cindex).isSygusAnyConstant()
    }
    /// Can construct kind.
    ///
    /// Returns true if there is a term of sygus type tn whose builtin analog
    /// has kind k, possibly via rewriting. If this method returns true, then
    /// argts are the sygus types of the arguments of such a term.
    pub fn canConstructKind(&self, tn: &TypeNode, k: Kind, argts: &mut Vec<TypeNode>) -> bool {
        Assert!(self.isRegistered(tn));
        let ti = self.getTypeInfo(tn);
        let c = ti.getKindConsNum(k);
        let dt = tn.getDType();
        if c != -1 {
            let dc = dt.index(c as usize);
            for i in 0..dc.getNumArgs() {
                argts.push(dc.getArgType(i));
            }
            return true;
        }
        if self.base.options().borrow().datatypes().sygusSimpleSymBreak
            != SygusSimpleSymBreakMode::AGG
        {
            return false;
        }
        if self.sygusToBuiltinType(tn).isBoolean() && k == Kind::ITE {
            // ite( b1, b2, b3 ) <---- and( or( ~b1, b2 ), or( b1, b3 ) )
            let mut conj_types: Vec<TypeNode> = Vec::new();
            if self.canConstructKind(tn, Kind::AND, &mut conj_types) && conj_types.len() == 2 {
                let mut success = true;
                let mut disj_types: [Vec<TypeNode>; 2] = [Vec::new(), Vec::new()];
                for cc in 0..2 {
                    if !self.canConstructKind(&conj_types[cc], Kind::OR, &mut disj_types[cc])
                        || disj_types[cc].len() != 2
                    {
                        success = false;
                        break;
                    }
                }
                if success {
                    for r in 0..2 {
                        for d in 0..disj_types[r].len() {
                            let dtn = disj_types[r][d].clone();
                            // must have negation that occurs in the other
                            // conjunct
                            let mut ntypes: Vec<TypeNode> = Vec::new();
                            if self.canConstructKind(&dtn, Kind::NOT, &mut ntypes)
                                && ntypes.len() == 1
                            {
                                let ntn = &ntypes[0];
                                for dd in 0..disj_types[1 - r].len() {
                                    if disj_types[1 - r][dd] == *ntn {
                                        argts.push(ntn.clone());
                                        argts.push(disj_types[r][d].clone());
                                        argts.push(disj_types[1 - r][1 - dd].clone());
                                        return true;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        // could try aggressive inferences here, such as
        // (and b1 b2) <---- (not (or (not b1) (not b2)))
        // (or b1 b2)  <---- (not (and (not b1) (not b2)))
        false
    }

    /// Get anchor, returns the anchor of a shared selector chain, i.e. the
    /// term x in (sel_1 ... (sel_n x)).
    pub fn getAnchor(n: &Node) -> Node {
        if n.getKind() == Kind::APPLY_SELECTOR {
            Self::getAnchor(&Node::from(&n[0]))
        } else {
            n.clone()
        }
    }
    /// Get anchor depth, returns the number of selectors applied to the
    /// anchor of n.
    pub fn getAnchorDepth(n: &Node) -> u32 {
        if n.getKind() == Kind::APPLY_SELECTOR {
            1 + Self::getAnchorDepth(&Node::from(&n[0]))
        } else {
            0
        }
    }
}
