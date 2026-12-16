//! Port of src/theory/quantifiers/term_tuple_enumerator.{h,cpp}.
//!
//! Implementation of an enumeration of tuples of terms for the purpose
//! of quantifier instantiation.
//!
//! TermTupleEnumeratorInterface is a trait, and the functions that make an
//! enumerator return it in a `Box`. TermTupleEnumeratorBase declares pure
//! virtual methods, so it is a trait whose members are in
//! `TermTupleEnumeratorBase_data` (docs/porting.md, "Inheritance and virtual
//! methods"); it provides the interface's methods, and implements the
//! interface for every enumerator. An enumerator keeps a copy of the
//! TermTupleEnumeratorEnv it is given, where cvc5 keeps a pointer to it: the
//! caller makes it before the enumerator, does not change it, and outlives
//! the enumerator, so the copy reads the same. Its term registry is a
//! `Weak`, and so is the quantifiers state of the term database's
//! enumerator.
//!
//! The enumerator of the relevant domain keeps a `Weak` to it.
//!
//! The operator `<<` on vectors and `traceMaskedVector` only trace, and are
//! left out.

use std::collections::BTreeMap;
use std::rc::Weak;

use crate::base::pointer::Pointer;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::type_node::TypeNode;
use crate::theory::quantifiers::index_trie::IndexTrie;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::relevant_domain::RelevantDomain;
use crate::theory::quantifiers::term_database::TermDb;
use crate::theory::quantifiers::term_registry::TermRegistry;
use crate::theory::quantifiers::term_util::TermUtil;
use crate::theory::theory_state::TheoryState;
use crate::{Assert, AssertEqual};

/// Interface for enumeration of tuples of terms.
///
/// The interface should be used as follows. Firstly, init is called, then,
/// repeatedly, verify if there are any combinations left by calling hasNext
/// and obtaining the next combination by calling next.
///
///  Optionally, if the  most recent combination is determined to be undesirable
/// (for whatever reason), the method failureReason is used to indicate which
///  positions of the tuple are responsible for the said failure.
pub trait TermTupleEnumeratorInterface {
    /// Initialize the enumerator.
    fn init(&mut self);
    /// Test if there are any more combinations.
    fn hasNext(&mut self) -> bool;
    /// Obtain the next combination, meaningful only if hasNext Returns true.
    fn next(&mut self, terms: &mut Vec<Node>);
    /// Record which of the terms obtained by the last call of next should not be
    /// explored again.
    fn failureReason(&mut self, mask: &[bool]);
}

/// A struct bundling up parameters for term tuple enumerator.
#[derive(Clone)]
pub struct TermTupleEnumeratorEnv {
    /// Whether we should put full effort into finding an instantiation. If this
    /// is false, then we allow for incompleteness, e.g. the tuple enumerator
    /// may heuristically give up before it has generated all tuples.
    pub d_fullEffort: bool,
    /// Whether we increase tuples based on sum instead of max (see below)
    pub d_increaseSum: bool,
    /// Term registry
    pub d_tr: Weak<TermRegistry>,
}

/// The members of TermTupleEnumeratorBase.
pub struct TermTupleEnumeratorBase_data {
    /// the quantifier whose variables are being instantiated
    d_quantifier: Node,
    /// number of variables in the quantifier
    d_variableCount: usize,
    /// env of structures with a longer lifespan
    d_env: TermTupleEnumeratorEnv,
    /// type for each variable
    d_typeCache: Vec<TypeNode>,
    /// number of candidate terms for each variable
    d_termsSizes: Vec<usize>,
    /// tuple of indices of the current terms
    d_termIndex: Vec<usize>,
    /// total number of steps of the enumerator
    d_stepCounter: u32,

    /// a data structure storing disabled combinations of terms
    d_disabledCombinations: IndexTrie,

    /// current sum/max  of digits, depending on the strategy
    d_currentStage: usize,
    ///total number of stages
    d_stageCount: usize,
    ///becomes false once the enumerator runs out of options
    d_hasNext: bool,
    /// the length of the prefix that has to be changed in the next
    /// combination, i.e.  the number of the most significant digits that need to be
    /// changed in order to escape a  useless instantiation
    d_changePrefix: usize,
}

impl TermTupleEnumeratorBase_data {
    /// Initialize the class with the quantifier to be instantiated.
    pub fn new(quantifier: &Node, env: &TermTupleEnumeratorEnv) -> Self {
        let d_variableCount = quantifier[0].getNumChildren();
        Self {
            d_quantifier: quantifier.clone(),
            d_variableCount,
            d_env: env.clone(),
            d_typeCache: Vec::new(),
            d_termsSizes: Vec::new(),
            d_termIndex: Vec::new(),
            d_stepCounter: 0,
            // do not record combinations with no blanks
            d_disabledCombinations: IndexTrie::new(Some(true)),
            d_currentStage: 0,
            d_stageCount: 0,
            d_hasNext: false,
            d_changePrefix: d_variableCount,
        }
    }
}

/// Base class for enumerators of tuples of terms for the purpose of
/// quantification instantiation. The tuples are represented as tuples of
/// indices of  terms, where the tuple has as many elements as there are
/// quantified variables in the considered quantifier.
///
/// Like so, we see a tuple as a number, where the digits may have different
/// ranges. The most significant digits are stored first.
///
/// Tuples are enumerated  in a lexicographic order in stages. There are 2
/// possible strategies, either  all tuples in a given stage have the same sum of
/// digits, or, the maximum  over these digits is the same.
pub trait TermTupleEnumeratorBase {
    fn TermTupleEnumeratorBase_data(&mut self) -> &mut TermTupleEnumeratorBase_data;

    /// Set up terms for given variable.
    fn prepareTerms(&mut self, variableIx: usize) -> usize;
    /// Get a given term for a given variable.
    #[must_use]
    fn getTerm(&mut self, variableIx: usize, term_index: usize) -> Node;

    // implementation of the TermTupleEnumeratorInterface
    fn init_base(&mut self) {
        let d = self.TermTupleEnumeratorBase_data();
        d.d_currentStage = 0;
        d.d_hasNext = true;
        d.d_stageCount = 1; // in the case of full effort we do at least one stage

        if d.d_variableCount == 0 {
            d.d_hasNext = false;
            return;
        }

        // prepare a sequence of terms for each quantified variable
        // additionally initialize the cache for variable types
        let variableCount = d.d_variableCount;
        for variableIx in 0..variableCount {
            let d = self.TermTupleEnumeratorBase_data();
            let tn = d.d_quantifier[0][variableIx].getType(None);
            d.d_typeCache.push(tn);
            let termsSize = self.prepareTerms(variableIx);
            let d = self.TermTupleEnumeratorBase_data();
            if termsSize == 0 && !d.d_env.d_fullEffort {
                d.d_hasNext = false;
                return; // give up on an empty dommain
            }
            d.d_termsSizes.push(termsSize);
            d.d_stageCount = std::cmp::max(d.d_stageCount, termsSize);
        }

        let d = self.TermTupleEnumeratorBase_data();
        d.d_termIndex.resize(variableCount, 0);
    }

    fn hasNext_base(&mut self) -> bool {
        let d = self.TermTupleEnumeratorBase_data();
        if !d.d_hasNext {
            return false;
        }

        let stepCounter = d.d_stepCounter;
        d.d_stepCounter += 1;
        if stepCounter == 0 {
            // TODO:any (nice)  way of avoiding this special if?
            Assert!(d.d_currentStage == 0);
            return true;
        }

        // try to find the next combination
        let hasNext = self.nextCombination();
        self.TermTupleEnumeratorBase_data().d_hasNext = hasNext;
        hasNext
    }

    fn next_base(&mut self, terms: &mut Vec<Node>) {
        let variableCount = self.TermTupleEnumeratorBase_data().d_variableCount;
        terms.resize(variableCount, Node::null());
        for (variableIx, term) in terms.iter_mut().enumerate() {
            let d = self.TermTupleEnumeratorBase_data();
            let t = if d.d_termsSizes[variableIx] == 0 {
                d.d_env
                    .d_tr
                    .get()
                    .getTermForType(&d.d_quantifier[0][variableIx].getType(None))
            } else {
                let termIndex = d.d_termIndex[variableIx];
                self.getTerm(variableIx, termIndex)
            };
            Assert!(!t.isNull());
            AssertEqual!(
                t.getType(None),
                self.TermTupleEnumeratorBase_data().d_quantifier[0][variableIx].getType(None)
            );
            *term = t;
        }
    }

    fn failureReason_base(&mut self, mask: &[bool]) {
        let mut tti = Vec::new();
        self.next_base(&mut tti);
        let d = self.TermTupleEnumeratorBase_data();
        d.d_disabledCombinations.add(mask, &tti); // record failure
        // update change prefix accordingly
        d.d_changePrefix = mask.len();
        while d.d_changePrefix != 0 && !mask[d.d_changePrefix - 1] {
            d.d_changePrefix -= 1;
        }
    }
    // end of implementation of the TermTupleEnumeratorInterface

    /// Move onto the next stage
    fn increaseStage(&mut self) -> bool {
        let d = self.TermTupleEnumeratorBase_data();
        d.d_changePrefix = d.d_variableCount; // simply reset upon increase stage
        if d.d_env.d_increaseSum {
            self.increaseStageSum()
        } else {
            self.increaseStageMax()
        }
    }

    /// Move onto the next stage, sum strategy.
    fn increaseStageSum(&mut self) -> bool {
        let d = self.TermTupleEnumeratorBase_data();
        let lowerBound = d.d_currentStage + 1;
        d.d_currentStage = 0;
        let mut digit = d.d_termIndex.len();
        while d.d_currentStage < lowerBound && digit != 0 {
            digit -= 1;
            let missing = lowerBound - d.d_currentStage;
            let maxValue = if d.d_termsSizes[digit] != 0 {
                d.d_termsSizes[digit] - 1
            } else {
                0
            };
            d.d_termIndex[digit] = std::cmp::min(missing, maxValue);
            d.d_currentStage += d.d_termIndex[digit];
        }
        d.d_currentStage >= lowerBound
    }

    /// Move onto the next stage, max strategy.
    fn increaseStageMax(&mut self) -> bool {
        let d = self.TermTupleEnumeratorBase_data();
        d.d_currentStage += 1;
        if d.d_currentStage >= d.d_stageCount {
            return false;
        }
        // skipping some elements that have already been definitely seen
        // find the least significant digit that can be set to the current stage
        // TODO: should we skip all?
        d.d_termIndex.fill(0);
        let mut found = false;
        let mut digit = d.d_termIndex.len();
        while !found && digit != 0 {
            digit -= 1;
            if d.d_termsSizes[digit] > d.d_currentStage {
                found = true;
                d.d_termIndex[digit] = d.d_currentStage;
            }
        }
        Assert!(found);
        found
    }

    /// Move on in the current stage
    fn nextCombination(&mut self) -> bool {
        loop {
            if !self.nextCombinationInternal() && !self.increaseStage() {
                return false; // ran out of combinations
            }
            let mut tti = Vec::new();
            self.next_base(&mut tti);
            let d = self.TermTupleEnumeratorBase_data();
            if !d.d_disabledCombinations.find(&tti, &mut d.d_changePrefix) {
                return true; // current combination vetted by disabled combinations
            }
        }
    }

    /// Move onto the next combination, depending on the strategy.
    fn nextCombinationInternal(&mut self) -> bool {
        if self.TermTupleEnumeratorBase_data().d_env.d_increaseSum {
            self.nextCombinationSum()
        } else {
            self.nextCombinationMax()
        }
    }

    /// Find the next lexicographically smallest combination of terms that change
    /// on the change prefix and their sum is equal to d_currentStage.
    fn nextCombinationMax(&mut self) -> bool {
        let d = self.TermTupleEnumeratorBase_data();
        // look for the least significant digit, within change prefix,
        // that can be increased
        let mut found = false;
        let mut increaseDigit = d.d_changePrefix;
        while !found && increaseDigit != 0 {
            increaseDigit -= 1;
            let new_value = d.d_termIndex[increaseDigit] + 1;
            if new_value < d.d_termsSizes[increaseDigit] && new_value <= d.d_currentStage {
                d.d_termIndex[increaseDigit] = new_value;
                // send everything after the increased digit to 0
                d.d_termIndex[increaseDigit + 1..].fill(0);
                found = true;
            }
        }
        if !found {
            return false; // nothing to increase
        }
        // check if the combination has at least one digit in the current stage,
        // since at least one digit was increased, no need for this in stage 1
        let mut inStage = d.d_currentStage <= 1;
        let mut i = increaseDigit + 1;
        while !inStage && i != 0 {
            i -= 1;
            inStage = d.d_termIndex[i] >= d.d_currentStage;
        }
        if !inStage {
            // look for a digit that can increase to current stage
            increaseDigit = d.d_variableCount;
            found = false;
            while !found && increaseDigit != 0 {
                increaseDigit -= 1;
                found = d.d_termsSizes[increaseDigit] > d.d_currentStage;
            }
            if !found {
                return false; // nothing to increase to the current stage
            }
            Assert!(
                d.d_termsSizes[increaseDigit] > d.d_currentStage
                    && d.d_termIndex[increaseDigit] < d.d_currentStage
            );
            d.d_termIndex[increaseDigit] = d.d_currentStage;
            // send everything after the increased digit to 0
            d.d_termIndex[increaseDigit + 1..].fill(0);
        }
        true
    }

    /// Find the next lexicographically smallest combination of terms that change
    /// on the change prefix, each digit is within the current state,  and there is
    /// at least one digit not in the previous stage.
    fn nextCombinationSum(&mut self) -> bool {
        let d = self.TermTupleEnumeratorBase_data();
        let mut suffixSum: usize = 0;
        let mut found = false;
        let mut increaseDigit = d.d_termIndex.len();
        while increaseDigit != 0 {
            increaseDigit -= 1;
            let newValue = d.d_termIndex[increaseDigit] + 1;
            found = suffixSum > 0
                && newValue < d.d_termsSizes[increaseDigit]
                && increaseDigit < d.d_changePrefix;
            if found {
                // digit can be increased and suffix can be decreased
                d.d_termIndex[increaseDigit] = newValue;
                break;
            }
            suffixSum += d.d_termIndex[increaseDigit];
            d.d_termIndex[increaseDigit] = 0;
        }
        if !found {
            return false;
        }
        Assert!(suffixSum > 0);
        // increaseDigit went up by one, hence, distribute (suffixSum - 1) in the
        // least significant digits
        suffixSum -= 1;
        let mut digit = d.d_termIndex.len();
        while suffixSum > 0 && digit != 0 {
            digit -= 1;
            let maxValue = if d.d_termsSizes[digit] != 0 {
                d.d_termsSizes[digit] - 1
            } else {
                0
            };
            d.d_termIndex[digit] = std::cmp::min(suffixSum, maxValue);
            suffixSum -= d.d_termIndex[digit];
        }
        Assert!(suffixSum == 0); // everything should have been distributed
        true
    }
}

impl<T: TermTupleEnumeratorBase> TermTupleEnumeratorInterface for T {
    fn init(&mut self) {
        self.init_base();
    }
    fn hasNext(&mut self) -> bool {
        self.hasNext_base()
    }
    fn next(&mut self, terms: &mut Vec<Node>) {
        self.next_base(terms);
    }
    fn failureReason(&mut self, mask: &[bool]) {
        self.failureReason_base(mask);
    }
}

/// Enumerate ground terms as they come from the term database.
pub struct TermTupleEnumeratorBasic {
    base: TermTupleEnumeratorBase_data,
    ///  a list of terms for each type
    d_termDbList: BTreeMap<TypeNode, Vec<Node>>,
    /// Reference to quantifiers state
    d_qs: Weak<QuantifiersState>,
    /// Pointer to term database
    d_tdb: Weak<TermDb>,
}

impl TermTupleEnumeratorBasic {
    pub fn new(
        quantifier: &Node,
        env: &TermTupleEnumeratorEnv,
        qs: &Weak<QuantifiersState>,
    ) -> Self {
        let d_tdb = std::rc::Rc::downgrade(&env.d_tr.get().getTermDatabase());
        Self {
            base: TermTupleEnumeratorBase_data::new(quantifier, env),
            d_termDbList: BTreeMap::new(),
            d_qs: qs.clone(),
            d_tdb,
        }
    }
}

impl TermTupleEnumeratorBase for TermTupleEnumeratorBasic {
    fn TermTupleEnumeratorBase_data(&mut self) -> &mut TermTupleEnumeratorBase_data {
        &mut self.base
    }

    fn prepareTerms(&mut self, variableIx: usize) -> usize {
        let type_node = self.base.d_typeCache[variableIx].clone();
        if !self.d_termDbList.contains_key(&type_node) {
            let tdb = self.d_tdb.get();
            let qs = self.d_qs.get();
            let ground_terms_count = tdb.getNumTypeGroundTerms(&type_node);
            let mut repsFound: BTreeMap<Node, Node> = BTreeMap::new();
            for j in 0..ground_terms_count {
                let gt = tdb.getTypeGroundTerm(&type_node, j);
                if !TermUtil::hasInstConstAttr(&gt) {
                    let rep = Node::from(&qs.getRepresentative(&TNode::from(&gt)));
                    if let std::collections::btree_map::Entry::Vacant(e) = repsFound.entry(rep) {
                        e.insert(gt.clone());
                        self.d_termDbList
                            .entry(type_node.clone())
                            .or_default()
                            .push(gt);
                    }
                }
            }
        }

        self.d_termDbList.entry(type_node).or_default().len()
    }

    fn getTerm(&mut self, variableIx: usize, term_index: usize) -> Node {
        let type_node = &self.base.d_typeCache[variableIx];
        let terms = &self.d_termDbList[type_node];
        Assert!(term_index < terms.len());
        terms[term_index].clone()
    }
}

/// Enumerate ground terms according to the relevant domain class.
pub struct TermTupleEnumeratorRD {
    base: TermTupleEnumeratorBase_data,
    /// The relevant domain
    d_rd: Weak<RelevantDomain>,
}

impl TermTupleEnumeratorRD {
    pub fn new(quantifier: &Node, env: &TermTupleEnumeratorEnv, rd: &Weak<RelevantDomain>) -> Self {
        Self {
            base: TermTupleEnumeratorBase_data::new(quantifier, env),
            d_rd: rd.clone(),
        }
    }
}

impl TermTupleEnumeratorBase for TermTupleEnumeratorRD {
    fn TermTupleEnumeratorBase_data(&mut self) -> &mut TermTupleEnumeratorBase_data {
        &mut self.base
    }

    fn prepareTerms(&mut self, variableIx: usize) -> usize {
        let rd = self.d_rd.get();
        let r = rd.getRDomain(&self.base.d_quantifier, variableIx, true);
        rd.getRDomainTerms(r).len()
    }

    fn getTerm(&mut self, variableIx: usize, term_index: usize) -> Node {
        let rd = self.d_rd.get();
        let r = rd.getRDomain(&self.base.d_quantifier, variableIx, true);
        rd.getRDomainTerms(r)[term_index].clone()
    }
}

/// Enumerate ground terms as they come from a user-provided term pool
pub struct TermTupleEnumeratorPool {
    base: TermTupleEnumeratorBase_data,
    /// The pool annotation
    d_pool: Node,
    ///  a list of terms for each id
    d_poolList: BTreeMap<usize, Vec<Node>>,
}

impl TermTupleEnumeratorPool {
    pub fn new(quantifier: &Node, env: &TermTupleEnumeratorEnv, pool: &Node) -> Self {
        Assert!(pool.getKind() == Kind::INST_POOL);
        Self {
            base: TermTupleEnumeratorBase_data::new(quantifier, env),
            d_pool: pool.clone(),
            d_poolList: BTreeMap::new(),
        }
    }
}

impl TermTupleEnumeratorBase for TermTupleEnumeratorPool {
    fn TermTupleEnumeratorBase_data(&mut self) -> &mut TermTupleEnumeratorBase_data {
        &mut self.base
    }

    /// gets the terms from the pool
    fn prepareTerms(&mut self, variableIx: usize) -> usize {
        Assert!(self.d_pool.getNumChildren() > variableIx);
        // prepare terms from pool
        let list = self.d_poolList.entry(variableIx).or_default();
        list.clear();
        self.base
            .d_env
            .d_tr
            .get()
            .getTermsForPool(&Node::from(&self.d_pool[variableIx]), list);
        list.len()
    }

    fn getTerm(&mut self, variableIx: usize, term_index: usize) -> Node {
        let terms = self.d_poolList.entry(variableIx).or_default();
        Assert!(term_index < terms.len());
        terms[term_index].clone()
    }
}

/// A function to construct a tuple enumerator.
///
/// In the methods below, we support the enumerators based on the following idea.
/// The tuples are represented as tuples of
/// indices of  terms, where the tuple has as many elements as there are
/// quantified variables in the considered quantifier q.
///
/// Like so, we see a tuple as a number, where the digits may have different
/// ranges. The most significant digits are stored first.
///
/// Tuples are enumerated in a lexicographic order in stages. There are 2
/// possible strategies, either all tuples in a given stage have the same sum of
/// digits, or, the maximum over these digits is the same (controlled by
/// TermTupleEnumeratorEnv::d_increaseSum).
///
/// In this method, the returned enumerator draws ground terms from the term
/// database (provided by td). The quantifiers state (qs) is used to eliminate
/// duplicates modulo equality.
pub fn mkTermTupleEnumerator(
    q: &Node,
    env: &TermTupleEnumeratorEnv,
    qs: &Weak<QuantifiersState>,
) -> Box<dyn TermTupleEnumeratorInterface> {
    Box::new(TermTupleEnumeratorBasic::new(q, env, qs))
}

/// Same as above, but draws terms from the relevant domain utility (rd).
pub fn mkTermTupleEnumeratorRd(
    q: &Node,
    env: &TermTupleEnumeratorEnv,
    rd: &Weak<RelevantDomain>,
) -> Box<dyn TermTupleEnumeratorInterface> {
    Box::new(TermTupleEnumeratorRD::new(q, env, rd))
}

/// Make term pool enumerator
pub fn mkTermTupleEnumeratorPool(
    q: &Node,
    env: &TermTupleEnumeratorEnv,
    p: &Node,
) -> Box<dyn TermTupleEnumeratorInterface> {
    Box::new(TermTupleEnumeratorPool::new(q, env, p))
}
