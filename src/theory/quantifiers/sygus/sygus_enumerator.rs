//! Port of src/theory/quantifiers/sygus/sygus_enumerator.{h,cpp}.
//!
//! sygus_enumerator
//!
//! eikon: `SygusEnumerator` implements the trait `EnumValGenerator`. Its
//! term enumerators point back to it, and a slave enumerator points to the
//! master enumerator of its type, which the enumerator owns; so the
//! enumerator is made by `Rc::new_cyclic`, the masters and the term caches
//! are in `Rc`s in its maps, and the pointers to them are `Weak`s
//! (docs/porting.md, "Mutual references"). Its nested classes sit beside it
//! (docs/porting.md, "Conventions"): `TermCache`, `ConstructorClass`, the
//! trait `TermEnum` with its members in `TermEnum_data`, and the
//! enumerators `TermEnumSlave`, `TermEnumMaster`, `TermEnumMasterInterp`
//! and `TermEnumMasterFv`. Their methods take `&self`, with their state in
//! `Cell`s and `RefCell`s, as incrementing a master increments the slaves it
//! owns, which may increment (or initialize) the masters of other types, and
//! these the slaves of the first type. For the same reason a master's slaves
//! are in `Rc`s, so that incrementing one holds no borrow of the map, as
//! TermDbSygus does with its type information. Where cvc5 indexes a map with
//! `operator[]`, which inserts a default value, eikon does the same
//! (`tcache`). The callback, which the enumerator does not own unless it
//! makes the default one (`d_secd`), is kept by a `Weak`. The `Trace`
//! statements are not ported.
//!
//! Left out: `TermCache::d_enum`, which `initialize` sets and nothing reads,
//! and `TermCache::d_cToCIndices`, which nothing uses (cvc5-changes.md, "Code
//! that nothing reaches").
//! The statistics, which cvc5 passes by a possibly null pointer, are an
//! `Option<Rc<_>>`.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::free_var_cache::FreeVarCache;
use crate::expr::kind::Kind;
use crate::expr::metakind::metakind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm as expr;
use crate::expr::sygus_term_enumerator::SygusTermEnumeratorCallback;
use crate::expr::type_node::TypeNode;
use crate::options::datatypes_options::SygusRewriterMode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::logic_exception::LogicException;
use crate::theory::datatypes::theory_datatypes_utils as dt_utils;
use crate::theory::quantifiers::sygus::enum_val_generator::EnumValGenerator;
use crate::theory::quantifiers::sygus::sygus_enumerator_callback::SygusEnumeratorCallback_data;
use crate::theory::quantifiers::sygus::sygus_stats::SygusStatistics;
use crate::theory::quantifiers::sygus::term_database_sygus::TermDbSygus;
use crate::theory::quantifiers::sygus::type_node_id_trie::TypeNodeIdTrie;
use crate::theory::type_enumerator::TypeEnumerator;
use crate::util::cardinality_class::isCardinalityClassFinite;
use crate::util::hash::{HashMap, HashSet};
use crate::util::rational::Rational;
use crate::{AlwaysAssert, Assert, throw};

/// SygusEnumerator
///
/// This class is used for enumerating all terms of a sygus datatype type. At
/// a high level, it is used as an alternative approach to sygus datatypes
/// solver as a candidate generator in a synthesis loop. It filters terms
/// based on redundancy criteria, for instance, it does not generate two terms
/// whose builtin terms (TermDb::sygusToBuiltin) can be shown to be equivalent
/// via rewriting. It enumerates terms in order of sygus term size
/// (TermDb::getSygusTermSize).
///
/// It also can be configured to enumerates sygus terms with free variables,
/// (as opposed to variables bound in the formal arguments list of the
/// function-to-synthesize), where each free variable appears in exactly one
/// subterm. For grammar:
///   S -> 0 | 1 | x | S+S
/// this enumerator will generate the stream:
///   z1, C_0, C_1, C_x, C_+(z1, z2), C_+(z1, C_1), C_+(C_1, C_1) ...
/// and so on, where z1 and z2 are variables of sygus datatype type S. We call
/// these "shapes". This feature can be enabled by setting enumShapes to true
/// in the constructor below.
pub struct SygusEnumerator {
    base: EnvObj,
    /// eikon: this enumerator, which its term enumerators point back to
    d_this: Weak<SygusEnumerator>,
    /// pointer to term database sygus
    d_tds: Option<Weak<TermDbSygus>>,
    /// pointer to the enumerator callback we are using (if any)
    d_sec: RefCell<Option<Weak<dyn SygusTermEnumeratorCallback>>>,
    /// if we allocated a default sygus enumerator callback
    d_secd: RefCell<Option<Rc<dyn SygusTermEnumeratorCallback>>>,
    /// pointer to the statistics
    d_stats: Option<Rc<SygusStatistics>>,
    /// Whether we are enumerating shapes
    d_enumShapes: bool,
    /// Whether we are enumerating free variables as arguments to any-constant
    /// constructors
    d_enumAnyConstHoles: bool,
    /// The number of interpreted constants to consider for each size
    d_enumNumConsts: usize,
    /// above cache for each sygus type
    d_tcache: RefCell<BTreeMap<TypeNode, Rc<TermCache>>>,
    /// the master enumerator for each sygus type
    d_masterEnum: RefCell<BTreeMap<TypeNode, Rc<TermEnumMaster>>>,
    /// the master enumerator for each non-sygus type
    d_masterEnumFv: RefCell<BTreeMap<TypeNode, Rc<TermEnumMasterFv>>>,
    /// the master enumerator for each non-sygus type
    d_masterEnumInt: RefCell<BTreeMap<TypeNode, Rc<TermEnumMasterInterp>>>,
    /// the sygus enumerator this class is for
    d_enum: RefCell<Node>,
    /// the type of d_enum
    d_etype: RefCell<TypeNode>,
    /// pointer to the master enumerator of type d_etype
    d_tlEnum: RefCell<Option<Weak<dyn TermEnum>>>,
    /// the abort size, caches the value of --sygus-abort-size
    d_abortSize: Cell<i32>,
    //-------------------------------- externally specified symmetry breaking
    /// set of constructors we disallow at top level
    ///
    /// A constructor C is disallowed at the top level if a symmetry breaking
    /// lemma that entails ~is-C( d_enum ) was registered to
    /// TermDbSygus::registerSymBreakLemma.
    d_sbExcTlCons: RefCell<HashSet<Node>>,
    //-------------------------------- end externally specified symmetry breaking
}

impl SygusEnumerator {
    /// @param env Reference to the environment
    /// @param tds Pointer to the term database, required if we want to include
    /// symmetry breaking from lemmas stored in the sygus term database,
    /// @param sec Pointer to the callback, required e.g. if we wish to do
    /// conjecture-specific symmetry breaking
    /// @param s Pointer to the statistics
    /// @param enumShapes If true, this enumerator will generate terms having
    /// any number of free variables
    /// @param enumAnyConstHoles If true, this enumerator will generate terms
    /// where free variables are the arguments to any-constant constructors.
    /// @param numConstants The number of interpreted constants to consider for
    /// each size
    pub fn new(
        env: &Rc<Env>,
        tds: Option<&Rc<TermDbSygus>>,
        sec: Option<&Rc<dyn SygusTermEnumeratorCallback>>,
        s: Option<&Rc<SygusStatistics>>,
        enumShapes: Option<bool>,
        enumAnyConstHoles: Option<bool>,
        numConstants: Option<usize>,
    ) -> Rc<Self> {
        Rc::new_cyclic(|this| SygusEnumerator {
            base: EnvObj::new(env),
            d_this: this.clone(),
            d_tds: tds.map(Rc::downgrade),
            d_sec: RefCell::new(sec.map(Rc::downgrade)),
            d_secd: RefCell::new(None),
            d_stats: s.cloned(),
            d_enumShapes: enumShapes.unwrap_or(false),
            d_enumAnyConstHoles: enumAnyConstHoles.unwrap_or(false),
            d_enumNumConsts: numConstants.unwrap_or(5),
            d_tcache: RefCell::new(BTreeMap::new()),
            d_masterEnum: RefCell::new(BTreeMap::new()),
            d_masterEnumFv: RefCell::new(BTreeMap::new()),
            d_masterEnumInt: RefCell::new(BTreeMap::new()),
            d_enum: RefCell::new(Node::null()),
            d_etype: RefCell::new(TypeNode::null()),
            d_tlEnum: RefCell::new(None),
            d_abortSize: Cell::new(-1),
            d_sbExcTlCons: RefCell::new(HashSet::default()),
        })
    }

    /// eikon: the `Rc` that holds this enumerator.
    fn this(&self) -> Rc<SygusEnumerator> {
        self.d_this.get()
    }

    /// Are we enumerating shapes?
    pub fn isEnumShapes(&self) -> bool {
        self.d_enumShapes
    }

    /// eikon: `d_tcache[tn]`, which inserts an empty cache for a type that
    /// has none.
    fn tcache(&self, tn: &TypeNode) -> Rc<TermCache> {
        self.d_tcache
            .borrow_mut()
            .entry(tn.clone())
            .or_default()
            .clone()
    }

    /// The master enumerator of type d_etype, if it is set.
    fn tlEnum(&self) -> Option<Rc<dyn TermEnum>> {
        self.d_tlEnum.borrow().as_ref().map(Pointer::get)
    }

    /// initialize term cache for type tn
    fn initializeTermCache(&self, tn: &TypeNode) {
        // initialize the term cache
        let sec = self.d_sec.borrow().clone();
        self.tcache(tn).initialize(
            self.d_stats.as_ref(),
            &self.d_enum.borrow().clone(),
            tn,
            sec.as_ref(),
        );
    }

    /// get master enumerator for type tn
    fn getMasterEnumForType(&self, tn: &TypeNode) -> Rc<dyn TermEnum> {
        if tn.isSygusDatatype() {
            let it = self.d_masterEnum.borrow().get(tn).cloned();
            if let Some(it) = it {
                return it;
            }
            self.initializeTermCache(tn);
            // initialize the master enumerator
            let m = Rc::new(TermEnumMaster::new());
            self.d_masterEnum.borrow_mut().insert(tn.clone(), m.clone());
            let ret = m.initialize(&self.this(), tn);
            AlwaysAssert!(ret);
            return m;
        }
        if self.d_enumAnyConstHoles {
            let it = self.d_masterEnumFv.borrow().get(tn).cloned();
            if let Some(it) = it {
                return it;
            }
            self.initializeTermCache(tn);
            // initialize the master enumerator
            let m = Rc::new(TermEnumMasterFv::new());
            self.d_masterEnumFv
                .borrow_mut()
                .insert(tn.clone(), m.clone());
            let ret = m.initialize(&self.this(), tn);
            AlwaysAssert!(ret);
            return m;
        }
        let it = self.d_masterEnumInt.borrow().get(tn).cloned();
        if let Some(it) = it {
            return it;
        }
        self.initializeTermCache(tn);
        // create the master enumerator
        let temi = Rc::new(TermEnumMasterInterp::new(tn, self.d_enumNumConsts));
        self.d_masterEnumInt
            .borrow_mut()
            .insert(tn.clone(), temi.clone());
        // initialize the master enumerator
        let ret = temi.initialize(&self.this(), tn);
        AlwaysAssert!(ret);
        temi
    }
}

impl EnumValGenerator for SygusEnumerator {
    /// initialize this class with enumerator e
    fn initialize(&self, e: &Node) {
        *self.d_enum.borrow_mut() = e.clone();
        // allocate the default callback
        if self.d_sec.borrow().is_none()
            && self.base.options().borrow().datatypes().sygusRewriter != SygusRewriterMode::NONE
        {
            let tds = self.d_tds.as_ref().map(Pointer::get);
            let secd: Rc<dyn SygusTermEnumeratorCallback> =
                Rc::new(SygusEnumeratorCallback_data::new(
                    &self.base.env(),
                    tds.as_ref(),
                    self.d_stats.as_ref(),
                    None,
                ));
            *self.d_sec.borrow_mut() = Some(Rc::downgrade(&secd));
            *self.d_secd.borrow_mut() = Some(secd);
        }
        let etype = e.getType(None);
        *self.d_etype.borrow_mut() = etype.clone();
        Assert!(etype.isDatatype());
        Assert!(etype.getDType().isSygus());
        let tlEnum = self.getMasterEnumForType(&etype);
        *self.d_tlEnum.borrow_mut() = Some(Rc::downgrade(&tlEnum));
        self.d_abortSize
            .set(self.base.options().borrow().datatypes().sygusAbortSize as i32);

        // if we don't have a term database, we don't register symmetry breaking
        // lemmas
        let Some(tds) = &self.d_tds else {
            return;
        };
        let tds = tds.get();
        // Get the statically registered symmetry breaking clauses for e, see if
        // they can be used for speeding up the enumeration.
        let nm = self.base.nodeManager();
        let mut sbl: Vec<Node> = Vec::new();
        tds.getSymBreakLemmas(e, &mut sbl);
        let ag = tds.getActiveGuardForEnumerator(e);
        let truen = nm.mkConst(&true);
        // use TNode for substitute below
        let agt = TNode::from(&ag);
        let truent = TNode::from(&truen);
        Assert!(self.d_tcache.borrow().contains_key(&etype));
        let dt = etype.getDType();
        for lem in &sbl {
            if !tds.isSymBreakLemmaTemplate(lem) {
                // substitute its active guard by true and rewrite
                let mut slem = lem.substitute(&agt, &truent, None);
                slem = self.base.rewrite(&slem);
                // break into conjuncts
                let mut sblc: Vec<Node> = Vec::new();
                if slem.getKind() == Kind::AND {
                    for slemc in slem.begin() {
                        sblc.push(Node::from(slemc));
                    }
                } else {
                    sblc.push(slem);
                }
                for sblemma in &sblc {
                    // if its a negation of a unit top-level tester, then this
                    // specifies that we should not enumerate terms whose top
                    // symbol is that constructor
                    if sblemma.getKind() == Kind::NOT {
                        let mut a = Node::null();
                        let tst = dt_utils::isTester(&Node::from(&sblemma[0]), &mut a);
                        if tst >= 0 && a == *e {
                            let cons = dt.index(tst as usize).getConstructor();
                            self.d_sbExcTlCons.borrow_mut().insert(cons);
                        }
                    }
                    // other symmetry breaking lemmas such as disjunctions are not used
                }
            }
        }
    }

    /// Inform this generator that abstract value v was enumerated.
    fn addValue(&self, _v: &Node) {
        // do nothing
    }

    /// increment
    fn increment(&self) -> bool {
        self.tlEnum()
            .expect("initialize sets the master")
            .increment()
    }

    /// Get the next concrete value generated by this class.
    fn getCurrent(&self) -> Node {
        let tlEnum = self.tlEnum().expect("initialize sets the master");
        if self.d_abortSize.get() >= 0 {
            let cs = tlEnum.getCurrentSize() as i32;
            if cs > self.d_abortSize.get() {
                throw!(LogicException::new(format!(
                    "Maximum term size ({}) for enumerative SyGuS exceeded.",
                    self.base.options().borrow().datatypes().sygusAbortSize
                )));
            }
        }
        let mut ret = tlEnum.getCurrent();
        if !ret.isNull() && !self.d_sbExcTlCons.borrow().is_empty() {
            Assert!(ret.hasOperator());
            // might be excluded by an externally provided symmetry breaking
            // clause
            if self.d_sbExcTlCons.borrow().contains(&ret.getOperator()) {
                ret = Node::null();
            }
        }
        ret
    }
}

/// Information for each constructor class
#[derive(Default)]
struct ConstructorClass {
    /// The indices of the constructors in this constructor class
    d_cons: Vec<u32>,
    /// The argument types of the constructor class
    d_types: Vec<TypeNode>,
    /// Constructor weight
    d_weight: u32,
}

/// Term cache
///
/// This stores a list of terms for a given sygus type. The key features of
/// this data structure are that terms are stored in order of size,
/// indices can be recorded that indicate where terms of size n begin for each
/// natural number n, and redundancy criteria are used for discarding terms
/// that are not relevant. This includes discarding terms whose builtin
/// version is the same up to T-rewriting with another, or is equivalent under
/// examples, if the conjecture in question is in examples form and
/// sygusSymBreakPbe is enabled.
///
/// This class also computes static information about sygus types that is
/// relevant for enumeration. Primarily, this includes mapping constructors
/// to "constructor classes". Two sygus constructors can be placed in the same
/// constructor class if their constructor weight is equal, and the tuple
/// of their argument types are the same. For example, for:
///   A -> A+B | A-B | A*B | A+A | A | x
/// The first three constructors above can be placed in the same constructor
/// class, assuming they have identical weights. Constructor classes are used
/// as an optimization when enumerating terms, since they expect the same
/// tuple of argument terms for constructing a term of a fixed size.
///
/// Constructor classes are allocated such that the constructor weights are
/// in ascending order. This allows us to avoid constructors whose weight
/// is greater than n while we are trying to enumerate terms of sizes strictly
/// less than n.
///
/// Constructor class 0 is reserved for nullary operators with weight 0. This
/// is an optimization so that such constructors can be skipped for sizes
/// greater than 0, since we know all terms generated by these constructors
/// have size 0.
#[derive(Default)]
struct TermCache {
    /// reference to the statistics of parent
    d_stats: RefCell<Option<Rc<SygusStatistics>>>,
    /// the sygus type of terms in this cache
    d_tn: RefCell<TypeNode>,
    /// Pointer to the callback (used for symmetry breaking).
    d_sec: RefCell<Option<Weak<dyn SygusTermEnumeratorCallback>>>,
    //-------------------------static information about type
    /// is d_tn a sygus type?
    d_isSygusType: Cell<bool>,
    /// number of constructor classes
    d_numConClasses: Cell<u32>,
    /// Map from weights to the starting constructor class for that weight.
    d_weightToCcIndex: RefCell<BTreeMap<u32, u32>>,
    d_cclass: RefCell<BTreeMap<u32, ConstructorClass>>,
    //-------------------------end static information about type
    /// the list of sygus terms we have enumerated
    d_terms: RefCell<Vec<Node>>,
    /// the set of builtin terms corresponding to the above list
    d_bterms: RefCell<HashSet<Node>>,
    /// The index of first term whose size is greater than or equal to that
    /// size, if it exists.
    d_sizeStartIndex: RefCell<BTreeMap<u32, u32>>,
    /// the maximum size of terms we have stored in this cache so far
    d_sizeEnum: Cell<u32>,
    /// whether this term cache is complete
    d_isComplete: Cell<bool>,
}

impl TermCache {
    /// initialize this cache
    ///
    /// eikon: the enumerator `e`, which cvc5 stores and never reads, is not
    /// kept (see the header).
    fn initialize(
        &self,
        s: Option<&Rc<SygusStatistics>>,
        _e: &Node,
        tn: &TypeNode,
        sec: Option<&Weak<dyn SygusTermEnumeratorCallback>>,
    ) {
        *self.d_stats.borrow_mut() = s.cloned();
        *self.d_tn.borrow_mut() = tn.clone();
        *self.d_sec.borrow_mut() = sec.cloned();
        self.d_sizeStartIndex.borrow_mut().insert(0, 0);
        self.d_isSygusType.set(false);

        // compute static information about tn
        if !tn.isDatatype() {
            // not a datatype, finish
            return;
        }
        let dt = tn.getDType();
        if !dt.isSygus() {
            // not a sygus datatype, finish
            return;
        }

        self.d_isSygusType.set(true);

        // get argument types for all constructors
        let mut argTypes: BTreeMap<u32, Vec<TypeNode>> = BTreeMap::new();
        // map weights to constructors
        let mut weightsToIndices: BTreeMap<u32, Vec<u32>> = BTreeMap::new();

        let mut d_cclass = BTreeMap::new();
        let mut d_weightToCcIndex = BTreeMap::new();
        // constructor class 0 is reserved for nullary operators with 0 weight
        // this is an optimization so that we always skip them for sizes >= 1
        d_cclass
            .entry(0)
            .or_insert_with(ConstructorClass::default)
            .d_weight = 0;
        let mut d_numConClasses: u32 = 1;
        // we must indicate that we should process zero weight constructor
        // classes
        weightsToIndices.entry(0).or_default().clear();
        for i in 0..dt.getNumConstructors() as u32 {
            let c = dt.index(i as usize);
            // record weight information
            let w = c.getWeight();
            weightsToIndices.entry(w).or_default().push(i);
            // record type information
            for j in 0..c.getNumArgs() {
                let r#type = c.getArgType(j);
                argTypes.entry(i).or_default().push(r#type);
            }
        }
        let nm = tn.getNodeManager();
        for (&w, wp) in &weightsToIndices {
            // assign constructors to constructor classes
            let mut tnit = TypeNodeIdTrie::default();
            let mut nToC: BTreeMap<Node, u32> = BTreeMap::new();
            for &i in wp {
                let argTypesi = argTypes.entry(i).or_default();
                if argTypesi.is_empty() && w == 0 {
                    d_cclass.get_mut(&0).expect("made above").d_cons.push(i);
                } else {
                    // we merge those whose argument types are the same
                    // We could, but choose not to, order these types, which
                    // would lead to more aggressive merging of constructor
                    // classes. On the negative side, this adds another level
                    // of indirection to remember which argument positions the
                    // argument types occur in, for each constructor.
                    let n = nm.mkConstInt(&Rational::from(i));
                    nToC.insert(n.clone(), i);
                    tnit.add(&n, argTypesi);
                }
            }
            let mut assign: BTreeMap<Node, u32> = BTreeMap::new();
            tnit.assignIds(&mut assign, &mut d_numConClasses);
            for (cpf, &cps) in &assign {
                // determine which constructor class this goes into using tnit
                let cclassi = cps;
                let i = nToC[cpf];
                // initialize the constructor class
                let cc = d_cclass.entry(cclassi).or_insert_with(|| ConstructorClass {
                    d_cons: Vec::new(),
                    d_types: argTypes.get(&i).cloned().unwrap_or_default(),
                    d_weight: w,
                });
                // add to constructor class
                cc.d_cons.push(i);
            }
            d_weightToCcIndex.insert(w, d_numConClasses);
        }
        *self.d_cclass.borrow_mut() = d_cclass;
        *self.d_weightToCcIndex.borrow_mut() = d_weightToCcIndex;
        self.d_numConClasses.set(d_numConClasses);
    }

    /// get last constructor class index for weight
    ///
    /// This returns a minimal index n such that all constructor classes at
    /// index < n have weight at most w.
    fn getLastConstructorClassIndexForWeight(&self, w: u32) -> u32 {
        match self.d_weightToCcIndex.borrow().get(&w) {
            None => self.d_numConClasses.get(),
            Some(&i) => i,
        }
    }

    /// get num constructor classes
    fn getNumConstructorClasses(&self) -> u32 {
        self.d_numConClasses.get()
    }

    /// get the constructor indices for constructor class i
    fn getConstructorClass(&self, i: u32, cclass: &mut Vec<u32>) {
        let d_cclass = self.d_cclass.borrow();
        let it = d_cclass.get(&i);
        Assert!(it.is_some());
        cclass.extend(it.expect("a constructor class").d_cons.iter().copied());
    }

    /// get argument types for constructor class i
    fn getTypesForConstructorClass(&self, i: u32, types: &mut Vec<TypeNode>) {
        let d_cclass = self.d_cclass.borrow();
        let it = d_cclass.get(&i);
        Assert!(it.is_some());
        types.extend(it.expect("a constructor class").d_types.iter().cloned());
    }

    /// get constructor weight for constructor class i
    fn getWeightForConstructorClass(&self, i: u32) -> u32 {
        let d_cclass = self.d_cclass.borrow();
        let it = d_cclass.get(&i);
        Assert!(it.is_some());
        it.expect("a constructor class").d_weight
    }

    /// Add sygus term n to this cache, return true if the term was unique
    /// based on the redundancy criteria used by this class.
    fn addTerm(&self, n: &Node) -> bool {
        if !self.d_isSygusType.get() {
            // non-sygus terms generated by TermEnumMasterInterp/TermEnumMasterFv
            // enumeration are unique by construction
            self.d_terms.borrow_mut().push(n.clone());
            return true;
        }
        Assert!(!n.isNull());
        let sec = self.d_sec.borrow().as_ref().map(Pointer::get);
        if let Some(sec) = sec {
            // eikon: the set is taken out while the callback runs, so that no
            // borrow is held across the call.
            let mut bterms = self.d_bterms.take();
            let keep = sec.addTerm(n, &mut bterms);
            *self.d_bterms.borrow_mut() = bterms;
            if !keep {
                return false;
            }
        }
        if let Some(stats) = self.d_stats.borrow().as_ref() {
            stats.d_enumTerms.add(1);
        }
        self.d_terms.borrow_mut().push(n.clone());
        true
    }

    /// Indicate to this cache that we are finished enumerating terms of the
    /// current size.
    fn pushEnumSizeIndex(&self) {
        self.d_sizeEnum.set(self.d_sizeEnum.get() + 1);
        let nterms = self.d_terms.borrow().len() as u32;
        self.d_sizeStartIndex
            .borrow_mut()
            .insert(self.d_sizeEnum.get(), nterms);
    }

    /// Get the current size of terms that we are enumerating
    fn getEnumSize(&self) -> u32 {
        self.d_sizeEnum.get()
    }

    /// get the index at which size s terms start, where s <= getEnumSize()
    fn getIndexForSize(&self, s: u32) -> u32 {
        Assert!(s <= self.d_sizeEnum.get());
        let d_sizeStartIndex = self.d_sizeStartIndex.borrow();
        let it = d_sizeStartIndex.get(&s);
        Assert!(it.is_some());
        *it.expect("an index for the size")
    }

    /// get the index^th term successfully added to this cache
    fn getTerm(&self, index: u32) -> Node {
        Assert!((index as usize) < self.d_terms.borrow().len());
        self.d_terms.borrow()[index as usize].clone()
    }

    /// get the number of terms successfully added to this cache
    fn getNumTerms(&self) -> u32 {
        self.d_terms.borrow().len() as u32
    }

    /// are we finished enumerating terms?
    fn isComplete(&self) -> bool {
        self.d_isComplete.get()
    }

    /// set that we are finished enumerating terms
    fn setComplete(&self) {
        self.d_isComplete.set(true);
    }
}

/// The members of TermEnum.
struct TermEnum_data {
    /// pointer to the sygus enumerator class
    d_se: RefCell<Option<Weak<SygusEnumerator>>>,
    /// the (sygus) type of terms we are enumerating
    d_tn: RefCell<TypeNode>,
    /// the current size of terms we are enumerating
    d_currSize: Cell<u32>,
}

impl TermEnum_data {
    fn new() -> Self {
        TermEnum_data {
            d_se: RefCell::new(None),
            d_tn: RefCell::new(TypeNode::null()),
            d_currSize: Cell::new(0),
        }
    }

    /// eikon: follows d_se.
    fn se(&self) -> Rc<SygusEnumerator> {
        self.d_se
            .borrow()
            .as_ref()
            .expect("initialize sets the enumerator")
            .get()
    }

    /// eikon: reads d_tn.
    fn tn(&self) -> TypeNode {
        self.d_tn.borrow().clone()
    }
}

/// virtual class for term enumerators
trait TermEnum {
    fn TermEnum_data(&self) -> &TermEnum_data;
    /// get the current size of terms we are enumerating
    fn getCurrentSize(&self) -> u32 {
        self.TermEnum_data().d_currSize.get()
    }
    /// get the current term of the enumerator
    fn getCurrent(&self) -> Node;
    /// increment the enumerator, return false if the enumerator is finished
    fn increment(&self) -> bool;
}

/// A "slave" enumerator
///
/// A slave enumerator simply iterates over an index in a given term cache,
/// and relies on a pointer to a "master" enumerator to generate new terms
/// whenever necessary.
///
/// This class maintains the following invariants, for
/// tc=d_se->d_tcache[d_tn]:
/// (1) d_index < tc.getNumTerms(),
/// (2) d_currSize is the term size of tc.getTerm( d_index ),
/// (3) d_hasIndexNextEnd is (d_currSize < tc.getEnumSize()),
/// (4) If d_hasIndexNextEnd is true, then
///       d_indexNextEnd = tc.getIndexForSize(d_currSize+1), and
///       d_indexNextEnd > d_index.
///
/// Intuitively, these invariants say (1) d_index is a valid index in the
/// term cache, (2) d_currSize is the sygus term size of getCurrent(), (3)
/// d_hasIndexNextEnd indicates whether d_indexNextEnd is valid, and (4)
/// d_indexNextEnd is the index in the term cache where terms of the current
/// size end, if such an index exists.
struct TermEnumSlave {
    base: TermEnum_data,
    /// the maximum size of terms this enumerator should enumerate
    d_sizeLim: Cell<u32>,
    /// is the index valid?
    d_indexValid: Cell<bool>,
    /// the current index in the term cache we are considering
    d_index: Cell<u32>,
    /// the index in the term cache where terms of the current size end
    d_indexNextEnd: Cell<u32>,
    /// whether d_indexNextEnd refers to a valid index
    d_hasIndexNextEnd: Cell<bool>,
    /// pointer to the master enumerator of type d_tn
    d_master: RefCell<Option<Weak<dyn TermEnum>>>,
}

impl TermEnumSlave {
    fn new() -> Self {
        TermEnumSlave {
            base: TermEnum_data::new(),
            d_sizeLim: Cell::new(0),
            d_indexValid: Cell::new(false),
            d_index: Cell::new(0),
            d_indexNextEnd: Cell::new(0),
            d_hasIndexNextEnd: Cell::new(false),
            d_master: RefCell::new(None),
        }
    }

    /// eikon: follows d_master.
    fn master(&self) -> Rc<dyn TermEnum> {
        self.d_master
            .borrow()
            .as_ref()
            .expect("initialize sets the master")
            .get()
    }

    /// Initialize this enumerator to enumerate terms of type tn whose size is
    /// in the range [sizeMin, sizeMax], inclusive. If this function returns
    /// true, then getCurrent() will return the first term in the stream,
    /// which is non-empty. Further terms are generated by
    /// increment()/getCurrent().
    fn initialize(
        &self,
        se: &Rc<SygusEnumerator>,
        tn: &TypeNode,
        sizeMin: u32,
        sizeMax: u32,
    ) -> bool {
        *self.base.d_se.borrow_mut() = Some(Rc::downgrade(se));
        *self.base.d_tn.borrow_mut() = tn.clone();
        self.d_sizeLim.set(sizeMax);
        // must have pointer to the master
        let master = se.getMasterEnumForType(tn);
        *self.d_master.borrow_mut() = Some(Rc::downgrade(&master));

        let tc = se.tcache(tn);
        // if the size is exact, we start at the limit
        self.base.d_currSize.set(sizeMin);
        // initialize the index
        while self.base.d_currSize.get() > tc.getEnumSize() {
            // increment the master until we have enough terms
            if !master.increment() {
                return false;
            }
        }
        self.d_indexValid.set(false);
        self.d_index
            .set(tc.getIndexForSize(self.base.d_currSize.get()));
        // initialize the next end index (marks where size increments)
        self.validateIndexNextEnd();
        // ensure that indexNextEnd is valid (it must be greater than d_index)
        self.validateIndex()
    }

    /// validate invariants on d_index, d_indexNextEnd, d_hasIndexNextEnd
    fn validateIndex(&self) -> bool {
        self.d_indexValid.set(false);
        let se = self.base.se();
        let tc = se.tcache(&self.base.tn());
        // ensure that index is in the range
        if self.d_index.get() >= tc.getNumTerms() {
            Assert!(self.d_index.get() == tc.getNumTerms());
            let master = self.master();
            // if the size of the master is larger than the size limit, then
            // there is no use continuing, since there are no more terms that
            // this slave enumerator can return.
            if master.getCurrentSize() > self.d_sizeLim.get() {
                return false;
            }
            // must push the master index
            if !master.increment() {
                return false;
            }
            if self.d_index.get() >= tc.getNumTerms() {
                // will try this index again
                self.d_index.set(self.d_index.get() - 1);
                // The master may have incremented successfully but did not add
                // any terms to the database, in the case it returns null and
                // breaks. In this case, we break as well. We return "true"
                // with d_indexValid false to indicate that we are done, but
                // will return the null term.
                return true;
            }
        }
        // always validate the next index end here
        self.validateIndexNextEnd();
        // if we are at the beginning of the next size, increment current size
        while self.d_hasIndexNextEnd.get() && self.d_index.get() == self.d_indexNextEnd.get() {
            self.base.d_currSize.set(self.base.d_currSize.get() + 1);
            // if we've hit the size limit, return false
            if self.base.d_currSize.get() > self.d_sizeLim.get() {
                return false;
            }
            self.validateIndexNextEnd();
        }
        self.d_indexValid.set(true);
        true
    }

    /// validate invariants on  d_indexNextEnd, d_hasIndexNextEnd
    fn validateIndexNextEnd(&self) {
        let se = self.base.se();
        let tc = se.tcache(&self.base.tn());
        // update the next end index
        self.d_hasIndexNextEnd
            .set(self.base.d_currSize.get() < tc.getEnumSize());
        if self.d_hasIndexNextEnd.get() {
            self.d_indexNextEnd
                .set(tc.getIndexForSize(self.base.d_currSize.get() + 1));
        }
    }
}

impl TermEnum for TermEnumSlave {
    fn TermEnum_data(&self) -> &TermEnum_data {
        &self.base
    }

    /// get the current term of the enumerator
    fn getCurrent(&self) -> Node {
        if !self.d_indexValid.get() {
            return Node::null();
        }
        let se = self.base.se();
        let tc = se.tcache(&self.base.tn());
        // lookup in the cache
        tc.getTerm(self.d_index.get())
    }

    /// increment the enumerator
    fn increment(&self) -> bool {
        // increment index
        self.d_index.set(self.d_index.get() + 1);
        // ensure that index is valid
        self.validateIndex()
    }
}

/// Class for "master" enumerators
///
/// This enumerator is used to generate new terms of a given type d_tn. It
/// generates all terms of type d_tn that are not redundant based on the
/// current criteria.
///
/// To enumerate terms, this class performs the following steps as necessary
/// during a call to increment():
/// - Fix the size of terms "d_currSize" we are currently enumerating,
/// - Set the constructor class "d_consClassNum" whose constructors are the
///   top symbol of the current term we are constructing. All constructors
///   from this class have the same weight, which we store in d_ccWeight,
/// - Initialize the current children "d_children" so that the sum of their
///   current sizes is exactly (d_currSize - d_ccWeight),
/// - Increment the current set of children until a new tuple of terms is
///   considered,
/// - Set the constructor "d_consNum" from within the constructor class,
/// - Build the current term and check whether it is not redundant according
///   to the term cache of its type.
///
/// We say this enumerator is active if initialize(...) returns true, and the
/// last call (if any) to increment returned true.
///
/// This class maintains the following invariants, for
/// tc=d_se->d_tcache[d_tn], if it is active:
/// (1) getCurrent() is tc.getTerm(tc.getNumTerms()-1),
/// (2) tc.pushEnumSizeIndex() has been called by this class exactly
/// getCurrentSize() times.
/// In other words, (1) getCurrent() is always the last term in the term cache
/// of the type of this enumerator tc, and (2) the size counter of tc is in
/// sync with the current size of this enumerator, that is, the master
/// enumerator is responsible for communicating size boundaries to its term
/// cache.
struct TermEnumMaster {
    base: TermEnum_data,
    /// are we enumerating shapes?
    d_enumShapes: Cell<bool>,
    /// have we initialized the shape enumeration?
    d_enumShapesInit: Cell<bool>,
    /// A free variable cache
    d_enumShapesFv: RefCell<FreeVarCache>,
    /// are we currently inside a increment() call?
    d_isIncrementing: Cell<bool>,
    /// cache for getCurrent()
    d_currTerm: RefCell<Node>,
    /// is d_currTerm set
    d_currTermSet: Cell<bool>,
    //----------------------------- current constructor class information
    /// the next constructor class we are using
    d_consClassNum: Cell<u32>,
    /// the constructors in the current constructor class
    d_ccCons: RefCell<Vec<u32>>,
    /// the types of the current constructor class
    d_ccTypes: RefCell<Vec<TypeNode>>,
    /// the operator weight for the constructor class
    d_ccWeight: Cell<u32>,
    //----------------------------- end current constructor class information
    /// If >0, 1 + the index in d_ccCons we are considering
    d_consNum: Cell<u32>,
    /// the child enumerators for this enumerator
    d_children: RefCell<BTreeMap<u32, Rc<TermEnumSlave>>>,
    /// the current sum of current sizes of the enumerators in d_children
    d_currChildSize: Cell<u32>,
    /// The number of indices, starting from zero, in d_children that point to
    /// initialized slave enumerators.
    d_childrenValid: Cell<u32>,
}

impl TermEnumMaster {
    fn new() -> Self {
        TermEnumMaster {
            base: TermEnum_data::new(),
            d_enumShapes: Cell::new(false),
            d_enumShapesInit: Cell::new(false),
            d_enumShapesFv: RefCell::new(FreeVarCache::default()),
            d_isIncrementing: Cell::new(false),
            d_currTerm: RefCell::new(Node::null()),
            d_currTermSet: Cell::new(false),
            d_consClassNum: Cell::new(0),
            d_ccCons: RefCell::new(Vec::new()),
            d_ccTypes: RefCell::new(Vec::new()),
            d_ccWeight: Cell::new(0),
            d_consNum: Cell::new(0),
            d_children: RefCell::new(BTreeMap::new()),
            d_currChildSize: Cell::new(0),
            d_childrenValid: Cell::new(0),
        }
    }

    /// eikon: `d_children[i]`, which inserts a new slave enumerator if there
    /// is none at i.
    fn child(&self, i: u32) -> Rc<TermEnumSlave> {
        self.d_children
            .borrow_mut()
            .entry(i)
            .or_insert_with(|| Rc::new(TermEnumSlave::new()))
            .clone()
    }

    /// Initialize this enumerator to enumerate (all) terms of type tn, modulo
    /// the redundancy criteria used by this class.
    fn initialize(&self, se: &Rc<SygusEnumerator>, tn: &TypeNode) -> bool {
        *self.base.d_se.borrow_mut() = Some(Rc::downgrade(se));
        *self.base.d_tn.borrow_mut() = tn.clone();

        self.base.d_currSize.set(0);
        // we will start with constructor class zero
        self.d_consClassNum.set(0);
        self.d_currChildSize.set(0);
        self.d_ccCons.borrow_mut().clear();
        self.d_enumShapes.set(se.isEnumShapes());
        self.d_enumShapesInit.set(false);
        self.d_isIncrementing.set(false);
        self.d_currTermSet.set(false);
        self.increment()
    }

    /// increment internal, helper for increment()
    fn incrementInternal(&self) -> bool {
        let se = self.base.se();
        let tn = self.base.tn();
        let tc = se.tcache(&tn);
        if tc.isComplete() {
            return false;
        }
        // the maximum index of a constructor class to consider
        let ncc = tc.getLastConstructorClassIndexForWeight(self.base.d_currSize.get());
        // If we are enumerating shapes, the first enumerated term is a free
        // variable.
        if self.d_enumShapes.get() && !self.d_enumShapesInit.get() {
            let fv = Node::from(&self.d_enumShapesFv.borrow_mut().getFreeVar(&tn, 0));
            self.d_enumShapesInit.set(true);
            self.d_currTermSet.set(true);
            *self.d_currTerm.borrow_mut() = fv.clone();
            // must add to term cache
            tc.addTerm(&fv);
            return true;
        }

        // have we initialized the current constructor class?
        while self.d_ccCons.borrow().is_empty() && self.d_consClassNum.get() < ncc {
            Assert!(self.d_ccTypes.borrow().is_empty());
            // get the list of constructors in the constructor class
            let mut cclass: Vec<u32> = Vec::new();
            tc.getConstructorClass(self.d_consClassNum.get(), &mut cclass);
            self.d_ccCons.borrow_mut().extend(cclass);
            // if there are any...
            if !self.d_ccCons.borrow().is_empty() {
                // successfully initialized the constructor class
                self.d_consNum.set(0);
                // we will populate the children
                Assert!(self.d_children.borrow().is_empty());
                Assert!(self.d_ccTypes.borrow().is_empty());
                let mut types: Vec<TypeNode> = Vec::new();
                tc.getTypesForConstructorClass(self.d_consClassNum.get(), &mut types);
                self.d_ccTypes.borrow_mut().extend(types);
                self.d_ccWeight
                    .set(tc.getWeightForConstructorClass(self.d_consClassNum.get()));
                self.d_childrenValid.set(0);
                // initialize the children into their initial state
                if !self.initializeChildren() {
                    // didn't work (due to size), we will try the next class
                    self.d_ccCons.borrow_mut().clear();
                    self.d_ccTypes.borrow_mut().clear();
                }
            }
            // else: No constructors in constructor class. This can happen for
            // class 0 if a type has no nullary constructors with weight 0.

            // increment the next constructor class we will try
            self.d_consClassNum.set(self.d_consClassNum.get() + 1);
        }

        // have we run out of constructor classes for this size?
        if self.d_ccCons.borrow().is_empty() {
            // check whether we should terminate, which notice always treats
            // uninterpreted sorts as infinite, since we do not put bounds on
            // them in our enumeration.
            if isCardinalityClassFinite(tn.getCardinalityClass(), false)
                && ncc == tc.getNumConstructorClasses()
            {
                let mut doTerminate = true;
                for i in 1..ncc {
                    // The maximum size of terms from a constructor class can be
                    // determined if all of its argument types are finished
                    // enumerating. If this maximum size is less than or equal
                    // to d_currSize for each constructor class, we are done.
                    let mut sum = tc.getWeightForConstructorClass(i);
                    let mut cctns: Vec<TypeNode> = Vec::new();
                    tc.getTypesForConstructorClass(i, &mut cctns);
                    for tnc in &cctns {
                        let tcc = se.tcache(tnc);
                        if !tcc.isComplete() {
                            // maximum size of this constructor class cannot be
                            // determined
                            doTerminate = false;
                            break;
                        } else {
                            sum += tcc.getEnumSize();
                            if sum > self.base.d_currSize.get() {
                                // maximum size of this constructor class is
                                // greater than size
                                doTerminate = false;
                                break;
                            }
                        }
                    }
                    if !doTerminate {
                        break;
                    }
                }
                if doTerminate {
                    tc.setComplete();
                    return false;
                }
            }

            // increment the size bound
            self.base.d_currSize.set(self.base.d_currSize.get() + 1);

            // push the bound
            tc.pushEnumSizeIndex();

            // restart with constructor class one (skip nullary constructors)
            self.d_consClassNum.set(1);

            // We break for a round: return the null term when we cross a size
            // boundary. This ensures that the necessary breaks are taken, e.g.
            // in slave enumerators who may instead want to abandon this call
            // to increment master when the size of the master makes their
            // increment infeasible.
            self.d_currTermSet.set(true);
            *self.d_currTerm.borrow_mut() = Node::null();
            return true;
        }

        let mut incSuccess;
        loop {
            // the children should be initialized by here
            Assert!(self.d_childrenValid.get() as usize == self.d_ccTypes.borrow().len());

            // do we have more constructors for the given children?
            if (self.d_consNum.get() as usize) < self.d_ccCons.borrow().len() {
                // increment constructor index
                // we will build for the current constructor and the given
                // children
                self.d_consNum.set(self.d_consNum.get() + 1);
                self.d_currTermSet.set(false);
                *self.d_currTerm.borrow_mut() = Node::null();
                let c = self.getCurrent();
                if !c.isNull() && !tc.addTerm(&c) {
                    // the term was not unique based on rewriting
                    // we will return null (d_currTermSet is true at this point)
                    Assert!(self.d_currTermSet.get());
                    *self.d_currTerm.borrow_mut() = Node::null();
                }
                return true;
            }

            // finished constructors for this set of children, must increment
            // children

            // reset the constructor number
            self.d_consNum.set(0);

            // try incrementing the last child until we find one that works
            incSuccess = false;
            while !incSuccess && self.d_childrenValid.get() > 0 {
                let i = self.d_childrenValid.get() - 1;
                let child = self.child(i);
                Assert!(child.getCurrentSize() <= self.d_currChildSize.get());
                // track the size
                self.d_currChildSize
                    .set(self.d_currChildSize.get() - child.getCurrentSize());
                if child.increment() {
                    self.d_currChildSize
                        .set(self.d_currChildSize.get() + child.getCurrentSize());
                    // must see if we can initialize the remaining children
                    // here if not, there is no use continuing.
                    if self.initializeChildren() {
                        Assert!(
                            self.d_currChildSize.get() + self.d_ccWeight.get()
                                <= self.base.d_currSize.get()
                        );
                        incSuccess = true;
                    } else {
                        // failed to initialize the remaining children (likely
                        // due to a child having a non-zero minimum size bound).
                        self.d_currChildSize
                            .set(self.d_currChildSize.get() - child.getCurrentSize());
                    }
                }
                if !incSuccess {
                    // current child is out of values
                    self.d_children.borrow_mut().remove(&i);
                    self.d_childrenValid.set(self.d_childrenValid.get() - 1);
                }
            }
            if !incSuccess {
                break;
            }
        }
        // restart with the next constructor class
        self.d_ccCons.borrow_mut().clear();
        self.d_ccTypes.borrow_mut().clear();
        self.incrementInternal()
    }

    /// initialize children
    ///
    /// Initialize all the remaining uninitialized children of this
    /// enumerator. If this method returns true, then each of d_children are
    /// initialized to be slave enumerators of the argument types indicated by
    /// d_ccTypes, and the sum of their current sizes (d_currChildSize) is
    /// exactly (d_currSize - d_ccWeight). If this method returns false, then
    /// it was not possible to initialize the children such that they meet the
    /// size requirements, and such that the assignments from children to size
    /// has not already been considered. In this case, all updates to
    /// d_children are reverted and d_currChildSize and d_childrenValid are
    /// reset to their values prior to this call.
    fn initializeChildren(&self) -> bool {
        let currChildren = self.d_childrenValid.get();
        let mut sizeMin: u32 = 0;
        // while we need to initialize the current child
        while (self.d_childrenValid.get() as usize) < self.d_ccTypes.borrow().len() {
            if !self.initializeChild(self.d_childrenValid.get(), sizeMin) {
                if self.d_childrenValid.get() == currChildren {
                    // we are back to the child we started with, we terminate
                    // now.
                    return false;
                }
                // we failed in this size configuration
                // reinitialize with the next size up
                let last = self.d_childrenValid.get() - 1;
                let currSize = self.child(last).getCurrentSize();
                self.d_currChildSize
                    .set(self.d_currChildSize.get() - currSize);
                sizeMin = currSize + 1;
                self.d_children.borrow_mut().remove(&last);
                self.d_childrenValid.set(self.d_childrenValid.get() - 1);
            } else {
                sizeMin = 0;
                self.d_childrenValid.set(self.d_childrenValid.get() + 1);
            }
        }
        // initialized all children
        true
    }

    /// initialize child
    ///
    /// Initialize child i to enumerate terms whose size is at least sizeMin,
    /// and whose maximum size is the largest size such that we can still
    /// construct terms for the given constructor class and the current
    /// children whose size is not more than the current size d_currSize.
    /// Additionally, if i is the last child, we modify sizeMin such that it is
    /// exactly the size of terms needed for the children to sum up to size
    /// d_currSize.
    fn initializeChild(&self, i: u32, sizeMin: u32) -> bool {
        let se = self.base.se();
        let currSize = self.base.d_currSize.get();
        let ccWeight = self.d_ccWeight.get();
        Assert!(ccWeight <= currSize);
        Assert!(self.d_currChildSize.get() + ccWeight <= currSize);
        let sizeMax = (currSize - ccWeight) - self.d_currChildSize.get();
        // size should be bound by the size of the top-level enumerator
        Assert!(match se.tlEnum() {
            None => true,
            Some(tl) => sizeMax <= tl.getCurrentSize(),
        });
        if sizeMin > sizeMax {
            return false;
        }
        // initialize the child to enumerate exactly the terms that sum to size
        let ntypes = self.d_ccTypes.borrow().len();
        let sizeMin = if (i as usize) + 1 == ntypes {
            sizeMax
        } else {
            sizeMin
        };
        let te = self.child(i);
        let ti = self.d_ccTypes.borrow()[i as usize].clone();
        let init = te.initialize(&se, &ti, sizeMin, sizeMax);
        if !init {
            // failed to initialize
            self.d_children.borrow_mut().remove(&i);
            return false;
        }
        let teSize = te.getCurrentSize();
        // fail if the initial children size does not fit d_currSize-d_ccWeight
        if teSize + self.d_currChildSize.get() + ccWeight > currSize {
            self.d_children.borrow_mut().remove(&i);
            return false;
        }
        self.d_currChildSize
            .set(self.d_currChildSize.get() + teSize);
        true
    }

    /// The vector children is a set of terms given to
    ///    NodeManager::mkNode(APPLY_CONSTRUCTOR, children)
    /// This converts children so that all sygus free variables are unique.
    /// Note that the first child is a constructor operator and should be
    /// skipped.
    fn childrenToShape(&self, children: &mut [Node]) {
        if children.len() <= 2 {
            // don't need to convert constants and unary applications
            return;
        }
        let mut vcounter: BTreeMap<TypeNode, usize> = BTreeMap::new();
        // Buffered child, so that we only compute vcounter if there are more
        // than one children with free variables, since otherwise there is no
        // change. For example, if we are given { C, (+ x1 x2), 1 }, we buffer
        // child (+ x1 x2) noting that it has free variables. We proceed with
        // processing the remaining children, and note that no other child
        // contains free variables, and hence no change is necessary (since by
        // construction, all children have the property of having unique
        // variable subterms). On the other hand if the last child above was
        // x1, then this would trigger us to convert (+ x1 x2) while computing
        // vcounter, and subsequently update x1 to x3 to obtain
        // { C, (+ x1 x2), x3 }.
        // Have we set the buffer child index
        let mut bufferChildSet = false;
        // Have we processed the buffer child index
        let mut bufferChildProcessed = false;
        // The buffer child index
        let mut bufferChild: usize = 0;
        for i in 1..children.len() {
            if !expr::hasBoundVar(&children[i]) {
                // don't need to care about expressions with no bound variables
                continue;
            } else if !bufferChildSet {
                bufferChild = i;
                bufferChildSet = true;
                continue;
            } else if !bufferChildProcessed {
                // process the buffer child
                children[bufferChild] = self.convertShape(&children[bufferChild], &mut vcounter);
                bufferChildProcessed = true;
            }
            children[i] = self.convertShape(&children[i], &mut vcounter);
        }
    }

    /// Convert n into shape based on the variable counters. For example if
    /// vcounter is { Int -> 7 }, then (+ x1 x2) is converted to (+ x7 x8) and
    /// vouncter is updated to { Int -> 9 }.
    fn convertShape(&self, n: &Node, vcounter: &mut BTreeMap<TypeNode, usize>) -> Node {
        let nm = n.getNodeManager();
        let mut visited: HashMap<TNode, Node> = HashMap::default();
        let mut visit: Vec<TNode> = vec![TNode::from(n)];
        while let Some(cur) = visit.pop() {
            match visited.get(&cur).cloned() {
                None => {
                    if cur.isVar() {
                        // do the conversion
                        let v = Node::from(
                            &self
                                .d_enumShapesFv
                                .borrow_mut()
                                .getFreeVarInc(&cur.getType(None), vcounter),
                        );
                        visited.insert(cur, v);
                    } else if !expr::hasBoundVar(&cur) {
                        // no bound variables, no change
                        let c = Node::from(&cur);
                        visited.insert(cur, c);
                    } else {
                        visited.insert(cur.clone(), Node::null());
                        visit.push(cur.clone());
                        for cn in cur.begin() {
                            visit.push(cn.clone());
                        }
                    }
                }
                Some(it) if it.isNull() => {
                    let mut ret = Node::from(&cur);
                    let mut childChanged = false;
                    let mut children: Vec<Node> = Vec::new();
                    if cur.getMetaKind() == metakind::PARAMETERIZED {
                        children.push(cur.getOperator());
                    }
                    for cn in cur.begin() {
                        let it = visited.get(cn);
                        Assert!(it.is_some());
                        let it = it.expect("visited child").clone();
                        Assert!(!it.isNull());
                        childChanged = childChanged || *cn != *it;
                        children.push(it);
                    }
                    if childChanged {
                        ret = nm.mkNode(cur.getKind(), &children);
                    }
                    visited.insert(cur, ret);
                }
                Some(_) => {}
            }
        }
        Assert!(visited.contains_key(&TNode::from(n)));
        Assert!(!visited[&TNode::from(n)].isNull());
        visited[&TNode::from(n)].clone()
    }
}

impl TermEnum for TermEnumMaster {
    fn TermEnum_data(&self) -> &TermEnum_data {
        &self.base
    }

    /// get the current term of the enumerator
    fn getCurrent(&self) -> Node {
        if self.d_currTermSet.get() {
            return self.d_currTerm.borrow().clone();
        }
        self.d_currTermSet.set(true);
        // construct based on the children
        let mut children: Vec<Node> = Vec::new();
        let tn = self.base.tn();
        let dt = tn.getDType();
        let consNum = self.d_consNum.get() as usize;
        Assert!(consNum > 0 && consNum <= self.d_ccCons.borrow().len());
        // get the current constructor number
        let cnum = self.d_ccCons.borrow()[consNum - 1] as usize;
        let c = dt.index(cnum);
        children.push(c.getConstructor());
        // add the current of each child to children
        for i in 0..c.getNumArgs() as u32 {
            Assert!(self.d_children.borrow().contains_key(&i));
            let cc = self.child(i).getCurrent();
            if cc.isNull() {
                *self.d_currTerm.borrow_mut() = cc.clone();
                return cc;
            }
            children.push(cc);
        }
        if self.d_enumShapes.get() {
            // ensure all variables are unique
            self.childrenToShape(&mut children);
        }
        let t = tn
            .getNodeManager()
            .mkNode(Kind::APPLY_CONSTRUCTOR, &children);
        *self.d_currTerm.borrow_mut() = t.clone();
        t
    }

    /// increment the enumerator
    ///
    /// Returns true if there are more terms to enumerate, in which case a
    /// subsequent call to getCurrent() returns the next enumerated term. This
    /// method returns false if the last call to increment() has yet to
    /// terminate. This can happen for recursive datatypes where a slave
    /// enumerator may request that this class increment the next term. We
    /// avoid an infinite loop by guarding this with the d_isIncrementing flag
    /// and return false.
    fn increment(&self) -> bool {
        // Am I already incrementing? If so, fail.
        // This is to break infinite loops for slave enumerators who request an
        // increment() from the master enumerator of their type that is also
        // their parent. This ensures we do not loop on a grammar like:
        //   A -> -( A ) | B+B
        //   B -> x | y
        // where we require the first term enumerated to be over B+B.
        // Set that we are incrementing
        if self.d_isIncrementing.get() {
            return false;
        }
        self.d_isIncrementing.set(true);
        let ret = self.incrementInternal();
        self.d_isIncrementing.set(false);
        ret
    }
}

/// an interpreted value enumerator
///
/// This enumerator uses the builtin type enumerator for a given type. It
/// is used to fill in concrete holes into "any constant" constructors
/// when sygus-repair-const is not enabled. The number of terms of size n
/// is m^n, where m is configurable via --sygus-active-gen-enum-cfactor=m.
struct TermEnumMasterInterp {
    base: TermEnum_data,
    /// the type enumerator
    d_te: RefCell<TypeEnumerator>,
    /// the current number of terms we are enumerating for the given size
    d_currNumConsts: Cell<u32>,
    /// the next end threshold
    d_nextIndexEnd: Cell<u32>,
    /// The number of interpreted constants to consider for each size
    d_enumNumConsts: usize,
}

impl TermEnumMasterInterp {
    fn new(tn: &TypeNode, numConstants: usize) -> Self {
        TermEnumMasterInterp {
            base: TermEnum_data::new(),
            d_te: RefCell::new(TypeEnumerator::new(tn, None)),
            d_currNumConsts: Cell::new(0),
            d_nextIndexEnd: Cell::new(0),
            d_enumNumConsts: numConstants,
        }
    }

    /// initialize this enumerator
    fn initialize(&self, se: &Rc<SygusEnumerator>, tn: &TypeNode) -> bool {
        *self.base.d_se.borrow_mut() = Some(Rc::downgrade(se));
        *self.base.d_tn.borrow_mut() = tn.clone();
        self.base.d_currSize.set(0);
        self.d_currNumConsts.set(1);
        self.d_nextIndexEnd.set(1);
        true
    }
}

impl TermEnum for TermEnumMasterInterp {
    fn TermEnum_data(&self) -> &TermEnum_data {
        &self.base
    }

    /// get the current term of the enumerator
    fn getCurrent(&self) -> Node {
        self.d_te.borrow_mut().star()
    }

    /// increment the enumerator
    fn increment(&self) -> bool {
        if self.d_te.borrow_mut().isFinished() {
            return false;
        }
        let se = self.base.se();
        let tc = se.tcache(&self.base.tn());
        let curr = self.getCurrent();
        tc.addTerm(&curr);
        if tc.getNumTerms() == self.d_nextIndexEnd.get() {
            tc.pushEnumSizeIndex();
            self.base.d_currSize.set(self.base.d_currSize.get() + 1);
            // eikon: an unsigned times a size_t, stored in an unsigned, as in
            // cvc5.
            self.d_currNumConsts.set(
                (self.d_currNumConsts.get() as usize).wrapping_mul(self.d_enumNumConsts) as u32,
            );
            self.d_nextIndexEnd.set(
                self.d_nextIndexEnd
                    .get()
                    .wrapping_add(self.d_currNumConsts.get()),
            );
        }
        self.d_te.borrow_mut().inc();
        !self.d_te.borrow_mut().isFinished()
    }
}

/// a free variable enumerator
///
/// This enumerator enumerates canonical free variables for a given type.
/// The n^th variable in this stream is assigned size n. This enumerator is
/// used in conjunction with sygus-repair-const to generate solutions with
/// constant holes. In this approach, free variables are arguments to
/// any-constant constructors. This is required so that terms with holes are
/// unique up to rewriting when appropriate.
struct TermEnumMasterFv {
    base: TermEnum_data,
    /// A free variable cache
    d_fv: RefCell<FreeVarCache>,
}

impl TermEnumMasterFv {
    fn new() -> Self {
        TermEnumMasterFv {
            base: TermEnum_data::new(),
            d_fv: RefCell::new(FreeVarCache::default()),
        }
    }

    /// initialize this enumerator
    fn initialize(&self, se: &Rc<SygusEnumerator>, tn: &TypeNode) -> bool {
        *self.base.d_se.borrow_mut() = Some(Rc::downgrade(se));
        *self.base.d_tn.borrow_mut() = tn.clone();
        self.base.d_currSize.set(0);
        let ret = self.getCurrent();
        AlwaysAssert!(!ret.isNull());
        let tc = se.tcache(tn);
        tc.addTerm(&ret);
        true
    }
}

impl TermEnum for TermEnumMasterFv {
    fn TermEnum_data(&self) -> &TermEnum_data {
        &self.base
    }

    /// get the current term of the enumerator
    fn getCurrent(&self) -> Node {
        Node::from(
            &self
                .d_fv
                .borrow_mut()
                .getFreeVar(&self.base.tn(), self.base.d_currSize.get() as usize),
        )
    }

    /// increment the enumerator
    fn increment(&self) -> bool {
        let se = self.base.se();
        let tc = se.tcache(&self.base.tn());
        // size increments at a constant rate
        self.base.d_currSize.set(self.base.d_currSize.get() + 1);
        tc.pushEnumSizeIndex();
        let curr = self.getCurrent();
        let ret = tc.addTerm(&curr);
        AlwaysAssert!(ret);
        true
    }
}
