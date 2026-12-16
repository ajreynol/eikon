//! Port of src/smt/timeout_core_manager.{h,cpp}.
//!
//! The module for computing a timeout core.
//!
//! eikon: the symbols of the current candidate core, `d_asymbols`, are a
//! `std::unordered_set` in cvc5, which `getActiveDefinitions` iterates to
//! add skolem definitions to the next assertions; eikon iterates its own
//! hash set, so the definitions can come in another order (docs/porting.md,
//! "Hash tables iterate in their own order"). Trace output is omitted, as
//! in the safe build. The subsolver inherits the options of this solver, so
//! with proofs checked (eikon's default) its `unsat` is checked by pathos as
//! any check-sat's is; the preprocessing of this solver's assertions, which
//! it is given, is not part of that check (docs/porting.md, "The rule for
//! `unsat`").

use std::collections::BTreeMap;
use std::rc::Rc;

use crate::base::ostream::{endl, stringstream};
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm as expr;
use crate::include::cvc5::cvc5_types::UnknownExplanation;
use crate::options::base_options::OutputTag;
use crate::printer::printer::Printer;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::print_benchmark::PrintBenchmark;
use crate::smt::solver_engine::SolverEngine;
use crate::theory::smt_engine_subsolver::initializeSubsolver_env;
use crate::util::hash::{HashMap, HashSet};
use crate::util::random::Random;
use crate::util::result::{Result, Status};
use crate::{Assert, stream};

/// Information about an assertion.
#[derive(Default)]
struct AssertInfo {
    /// Number of models we cover
    d_coverModels: usize,
}

/// A module for computing a timeout core.
///
/// The algorithm it uses maintains a set of formulas C and a set of models M,
/// both initially empty.
/// In each iteration of the loop:
///   If C is unsat, return <unsat, C>
///   If C is timeout, return <unknown, C>
///   If C is sat or unknown with model m:
///     If m satisfies all input formulas, return <sat, {}>
///     Otherwise, add m to M.
///     Update C to C' such that C'^m' = false for all models m' in M and
///     repeat.
///
/// The selection of C' is done by adding to C a single new assertion from our
/// input that is falsified by m, and then removing from C any assertions that
/// are not falsified by another assertion already in C'. In detail, each
/// model in M is "owned" by an assertion in C. When a new assertion is added
/// to C, it takes ownership of all models that it is falsified by.
///
/// In the worst case, this algorithm runs N check-sat calls, where N is the
/// number of assertions, since assertions are added one at a time and if
/// an assertion is ever removed from C, it is never readded.
///
/// On average, it is expected that timeout cores are similar in size to unsat
/// cores, so the average number of check-sat calls is roughly 25% of N
/// typically, as a very rough estimate.
///
/// However, it is important to note that all check-sat which do not lead to
/// termination are *not* timeouts. When we encounter the first timeout, our
/// set is already minimal covering of the models we have accumulated so far.
/// This is important for performance since there is at most one *timeout*
/// call to check-sat.
pub struct TimeoutCoreManager {
    base: EnvObj,
    /// Subsolver
    d_subSolver: Option<Rc<SolverEngine>>,
    /// Common nodes
    d_true: Node,
    d_false: Node,
    /// The preprocessed assertions which are candidates for the timeout core
    /// that we are working with.
    d_ppAsserts: Vec<Node>,
    /// A vector of the same size as above that we should report as the
    /// timeout core.
    d_ppAssertsOrig: Vec<Node>,
    /// Number of non-skolem definitions, a prefix of d_ppAsserts
    d_numAssertsNsk: usize,
    /// Mapping from skolem variables to their skolem definitions included in
    /// the assertions.
    d_skolemToAssert: BTreeMap<Node, Node>,
    /// The cache of models, we store a model as the model value of each
    /// assertion in d_ppAsserts.
    d_modelValues: Vec<Vec<Node>>,
    /// Set of indices in d_modelValues that only had unknown (but no false)
    /// values of assertions.
    d_unkModels: HashSet<usize>,
    /// Mapping from indices in d_modelToAssert to index of the assertion that
    /// covers them
    d_modelToAssert: HashMap<usize, usize>,
    /// The current indices in d_ppAsserts we are considering. The assertions
    /// whose indices are in the domain of this map are the current candidate
    /// timeout core.
    d_ainfo: BTreeMap<usize, AssertInfo>,
    /// The current set of free variables of the current candidate core.
    d_asymbols: HashSet<Node>,
    /// Free symbols of each assertion
    d_syms: BTreeMap<usize, HashSet<Node>>,
    /// Globally included assertions
    d_globalInclude: Vec<Node>,
}

impl TimeoutCoreManager {
    pub fn new(env: &Rc<Env>) -> Self {
        let base = EnvObj::new(env);
        let nm = base.nodeManager();
        Self {
            d_subSolver: None,
            d_true: nm.mkConst(&true),
            d_false: nm.mkConst(&false),
            d_ppAsserts: Vec::new(),
            d_ppAssertsOrig: Vec::new(),
            d_numAssertsNsk: 0,
            d_skolemToAssert: BTreeMap::new(),
            d_modelValues: Vec::new(),
            d_unkModels: HashSet::default(),
            d_modelToAssert: HashMap::default(),
            d_ainfo: BTreeMap::new(),
            d_asymbols: HashSet::default(),
            d_syms: BTreeMap::new(),
            d_globalInclude: Vec::new(),
            base,
        }
    }

    /// Get timeout core for the current set of assertions stored in
    /// ppAsserts.
    ///
    /// Returns a pair containing a result and a list of formulas C. For
    /// details, see Solver::getTimeoutCore.
    ///
    /// If assumptions is non-empty, the timeout core is a subset of formulas
    /// in assumptions.
    ///
    /// Otherwise, the timeout core is a subset of formulas in ppAsserts.
    ///
    /// @param ppAsserts The preprocessed assertions
    /// @param ppSkolemMap Mapping from indices in ppAsserts to skolem it
    /// defined, if applicable.
    /// @param assumptions The assumptions, if non-empty
    pub fn getTimeoutCore(
        &mut self,
        ppAsserts: &[Node],
        ppSkolemMap: &BTreeMap<usize, Node>,
        assumptions: &[Node],
    ) -> (Result, Vec<Node>) {
        self.d_ppAsserts.clear();
        self.d_ppAssertsOrig.clear();
        self.d_skolemToAssert.clear();
        self.d_modelValues.clear();
        self.d_modelToAssert.clear();
        self.d_unkModels.clear();
        self.d_ainfo.clear();
        self.d_asymbols.clear();
        self.d_syms.clear();
        self.d_globalInclude.clear();
        self.initializeAssertions(ppAsserts, ppSkolemMap, assumptions);
        let mut nextInclude: Vec<usize> = Vec::new();
        let mut result;
        let mut checkAgain = true;
        loop {
            let mut assertions: Vec<Node> = Vec::new();
            // get the next assertions, store in d_ap
            self.getNextAssertions(&nextInclude, &mut assertions);
            nextInclude.clear();
            // check sat based on the driver strategy
            result = self.checkSatNext(&assertions, &mut nextInclude);
            // if we were asked to check again
            if result.getStatus() != Status::UNKNOWN
                || result.getUnknownExplanation() != UnknownExplanation::REQUIRES_CHECK_AGAIN
            {
                checkAgain = false;
            }
            if !checkAgain {
                break;
            }
        }
        let mut toCore: Vec<Node> = Vec::new();
        for a in self.d_ainfo.keys() {
            Assert!(*a < self.d_ppAssertsOrig.len());
            toCore.push(self.d_ppAssertsOrig[*a].clone());
        }
        // include the skolem definitions
        if assumptions.is_empty() {
            self.getActiveDefinitions(&mut toCore);
        }
        (result, toCore)
    }

    /// Get the SMT solver
    pub fn getSubSolver(&self) -> Option<Rc<SolverEngine>> {
        self.d_subSolver.clone()
    }

    /// initialize assertions
    fn initializeAssertions(
        &mut self,
        ppAsserts: &[Node],
        ppSkolemMap: &BTreeMap<usize, Node>,
        assumptions: &[Node],
    ) {
        let hasAssumptions = !assumptions.is_empty();
        let mut skDefs: Vec<Node> = Vec::new();
        let input = if hasAssumptions {
            assumptions
        } else {
            ppAsserts
        };
        let tls = self.base.env().getTopLevelSubstitutions();
        for (i, pa) in input.iter().enumerate() {
            let par = self.base.rewrite(&tls.get().apply(&TNode::from(pa), None));
            if pa.isConst() {
                if *pa.getConst::<bool>() {
                    // ignore true assertions
                    continue;
                } else {
                    // false assertion, we are done
                    self.d_ppAsserts.clear();
                    self.d_ppAsserts.push(par);
                    self.d_ppAssertsOrig.push(pa.clone());
                    break;
                }
            }
            if hasAssumptions {
                self.d_ppAsserts.push(par);
                self.d_ppAssertsOrig.push(pa.clone());
            } else {
                match ppSkolemMap.get(&i) {
                    None => {
                        self.d_ppAsserts.push(par);
                        self.d_ppAssertsOrig.push(pa.clone());
                    }
                    Some(sk) => {
                        self.d_skolemToAssert.insert(sk.clone(), pa.clone());
                        skDefs.push(pa.clone());
                    }
                }
            }
        }
        if hasAssumptions {
            self.d_globalInclude = ppAsserts.to_vec();
        }
        // remember the size of the prefix of non-skolem definitions
        self.d_numAssertsNsk = self.d_ppAsserts.len();
        // now, append the skolem definitions to the end of the assertion list
        self.d_ppAsserts.extend(skDefs.iter().cloned());
        self.d_ppAssertsOrig.extend(skDefs);
        for i in 0..self.d_ppAsserts.len() {
            let syms = self.d_syms.entry(i).or_default();
            expr::getSymbols(&TNode::from(&self.d_ppAsserts[i]), syms);
        }
    }

    /// Get next assertions
    ///
    /// @param nextInclude The indices of assertions to include. Note that
    /// during this method, we may refine the current set of assertions we are
    /// considering based on what is included.
    /// @param nextAssertions The assertions for the next checkSat call, which
    /// are populated during this call. Note this may include auxiliary
    /// definitions not directly referenced in nextInclude.
    fn getNextAssertions(&mut self, nextInclude: &[usize], nextAsserts: &mut Vec<Node>) {
        if self.d_modelValues.is_empty() {
            // empty initially
            return;
        }
        let mut removedAssertion = false;
        // include each assertion, which may trigger other formulas to be
        // removed from our active set (given by d_ainfo).
        for &i in nextInclude {
            self.includeAssertion(i, &mut removedAssertion);
        }
        // now have a list of assertions to include
        for (a, ai) in &self.d_ainfo {
            Assert!(*a < self.d_ppAsserts.len());
            Assert!(ai.d_coverModels > 0);
            let pa = self.d_ppAsserts[*a].clone();
            nextAsserts.push(pa);
        }
        if removedAssertion {
            // we have to recompute symbols from scratch
            self.d_asymbols.clear();
            for a in self.d_ainfo.keys() {
                let syms = self.d_syms.entry(*a).or_default();
                self.d_asymbols.extend(syms.iter().cloned());
            }
        } else {
            // otherwise, add to current symbols
            for i in nextInclude {
                let syms = self.d_syms.entry(*i).or_default();
                self.d_asymbols.extend(syms.iter().cloned());
            }
        }
        // include the skolem definitions
        self.getActiveDefinitions(nextAsserts);
    }

    /// Check sat next
    /// @param nextAssertions The assertions to check on this call
    /// @param nextInclude The indices of assertions to add for the next call,
    /// which are populated during this call.
    /// @return The result of the checkSatNext.
    fn checkSatNext(&mut self, nextAssertions: &[Node], nextInclude: &mut Vec<usize>) -> Result {
        let verbose = self.base.verbose(1);
        stream!(
            &mut *verbose.borrow_mut(),
            "TimeoutCoreManager::checkSatNext, #assertions=",
            nextAssertions.len(),
            ", #models=",
            self.d_modelValues.len(),
            endl
        );
        self.d_subSolver = None;
        let toCoreTimeout = self.base.options().borrow().smt().toCoreTimeout;
        initializeSubsolver_env(
            &mut self.d_subSolver,
            &self.base.env(),
            Some(true),
            Some(toCoreTimeout),
        );
        let subSolver = self.d_subSolver.clone().expect("made above");
        subSolver.setOption("produce-models", "true", None);
        for a in nextAssertions {
            subSolver.assertFormula(a);
        }
        let result = subSolver.checkSat();
        if result.getStatus() == Status::UNKNOWN
            && result.getUnknownExplanation() == UnknownExplanation::TIMEOUT
        {
            if self.base.isOutputOn(OutputTag::TIMEOUT_CORE_BENCHMARK) {
                let bench: Vec<Node> = nextAssertions.to_vec();
                let mut ss = stringstream::new();
                let printer = <dyn Printer>::getPrinter(&mut ss);
                let pb = PrintBenchmark::new(&self.base.nodeManager(), &printer, None, None);
                pb.printBenchmark(
                    &mut ss,
                    &self.base.env().getLogicInfo().getLogicString(),
                    &[],
                    &bench,
                );
                let out = self.base.output(OutputTag::TIMEOUT_CORE_BENCHMARK);
                let out = &mut *out.borrow_mut();
                stream!(out, ";; timeout core", endl);
                stream!(out, ss.str());
                stream!(out, ";; end timeout core", endl);
            }
            // will terminate with unknown (timeout)
            return result;
        }
        // if termination was requested, we are done
        if result.getStatus() == Status::UNKNOWN
            && result.getUnknownExplanation() == UnknownExplanation::INTERRUPTED
        {
            // core is discarded if we were interrupted
            self.d_ainfo.clear();
            return result;
        }
        // if UNSAT, we are done
        if result.getStatus() == Status::UNSAT {
            // keep core, which is an unsat core?
            return result;
        }
        let mut allAssertsSat = false;
        if self.recordCurrentModel(&mut allAssertsSat, nextInclude) {
            return Result::new_unknown(
                Status::UNKNOWN,
                UnknownExplanation::REQUIRES_CHECK_AGAIN,
                None,
            );
        } else if allAssertsSat {
            // core is discarded if we terminate with sat
            self.d_ainfo.clear();
            // a model happened to satisfy every assertion
            return Result::new(Status::SAT, None);
        }
        // core is discarded if we terminate with sat/unknown
        self.d_ainfo.clear();
        // Otherwise, we take the current result (likely unknown).
        // If result happens to be sat, then we are in a case where the model
        // doesnt satisfy an assertion that was included, in which case we
        // trust the checkSatInternal result.
        result
    }

    /// Record current model, return true if nextInclude is non-empty, which
    /// contains the list of indices of new assertions that we would like to
    /// add for the next check-sat call.
    ///
    /// @param allAssertsSat set to true if the current model satisfies all
    /// assertions.
    fn recordCurrentModel(
        &mut self,
        allAssertsSat: &mut bool,
        nextInclude: &mut Vec<usize>,
    ) -> bool {
        nextInclude.clear();
        // allocate the model value vector
        self.d_modelValues.push(Vec::new());
        *allAssertsSat = true;
        let mut indexScore: usize = 0;
        let nasserts = self.d_ppAsserts.len();
        let startIndex = if nasserts == 0 {
            0
        } else {
            Random::getRandom().pick::<usize>(0, nasserts - 1)
        };
        self.d_modelValues
            .last_mut()
            .expect("pushed above")
            .resize(nasserts, Node::null());
        let subSolver = self.d_subSolver.clone().expect("made by checkSatNext");
        let mut hadFalseAssert = false;
        for i in 0..nasserts {
            let ii = (i + startIndex) % nasserts;
            let a = self.d_ppAsserts[ii].clone();
            let mut av = subSolver.getValue(&a, None);
            av = if av.isConst() { av } else { Node::null() };
            self.d_modelValues.last_mut().expect("pushed above")[ii] = av.clone();
            if av == self.d_true {
                continue;
            }
            *allAssertsSat = false;
            let isFalse = av == self.d_false;
            hadFalseAssert = hadFalseAssert || isFalse;
            // if its already included in our assertions
            if self.d_ainfo.contains_key(&ii) {
                // we were unable to satisfy this assertion; the result from
                // the last check-sat was likely "unknown", we skip this
                // assertion and look for a different one
                continue;
            }
            // 7 is the max value for indexScore as computed below
            if indexScore == 7 || (!nextInclude.is_empty() && i >= self.d_numAssertsNsk) {
                // already max score, or we found a normal assertion
                continue;
            }
            // prefer false over unknown, shared symbols over no shared symbols
            let currScore = (if isFalse { 1 } else { 0 })
                + (if self.hasCurrentSharedSymbol(ii) {
                    2
                } else {
                    0
                })
                + (if i >= self.d_numAssertsNsk { 0 } else { 4 });
            if !nextInclude.is_empty() && indexScore >= currScore {
                continue;
            }
            // include this one, remembering if it is false or not
            indexScore = currScore;
            nextInclude.clear();
            nextInclude.push(ii);
        }
        // if we did not find a false assertion, remember it
        //
        // eikon: as in cvc5, the index remembered is `d_modelValues.len()`,
        // one past the current model's, while includeAssertion looks up the
        // index of a model; this reads as an off-by-one, but it is matched
        // until an input shows that it changes a core.
        if !*allAssertsSat && !hadFalseAssert {
            self.d_unkModels.insert(self.d_modelValues.len());
        }
        // Note we could consider updating d_asymbols to contain only the
        // symbols in the relevant assertions of the subsolver here as a
        // heuristic.
        // we are successful if we have a new assertion to include
        !nextInclude.is_empty()
    }

    /// Include the i^th assertion
    fn includeAssertion(&mut self, index: usize, removedAssertion: &mut bool) {
        // should have set index which is not already included
        Assert!(index < self.d_ppAsserts.len());
        Assert!(!self.d_ainfo.contains_key(&index));
        // initialize the assertion info
        self.d_ainfo.entry(index).or_default();
        // we assume it takes the current model
        let currModelIndex = self.d_modelValues.len() - 1;
        self.d_modelToAssert.insert(currModelIndex, index);
        self.d_ainfo
            .get_mut(&index)
            .expect("made above")
            .d_coverModels += 1;
        // iterate over previous models
        for i in 0..currModelIndex {
            Assert!(self.d_modelValues[i].len() == self.d_ppAsserts.len());
            let vic = &self.d_modelValues[i][index];
            // determine if this assertion should take ownership of the i^th
            // model
            let mut coverModel = false;
            if *vic == self.d_false {
                // we take all models we were false on
                coverModel = true;
            } else if vic.isNull() && self.d_unkModels.contains(&i) {
                // we take models we were unknown on that did not have a false
                // assertion
                coverModel = true;
            }
            if coverModel {
                // decrement the count of the assertion that previously owned it
                let itp = *self
                    .d_modelToAssert
                    .get(&i)
                    .expect("each model is owned by an assertion");
                Assert!(itp != index);
                let ita = self
                    .d_ainfo
                    .get_mut(&itp)
                    .expect("the owner of a model is in the core");
                ita.d_coverModels -= 1;
                if ita.d_coverModels == 0 {
                    // a previous assertion no longer is necessary
                    self.d_ainfo.remove(&itp);
                    *removedAssertion = true;
                }
                self.d_modelToAssert.insert(i, index);
                self.d_ainfo
                    .get_mut(&index)
                    .expect("made above")
                    .d_coverModels += 1;
            }
        }
    }

    /// Does the i^th assertion have a current shared symbol (a free symbol in
    /// d_asymbols).
    fn hasCurrentSharedSymbol(&self, i: usize) -> bool {
        let Some(syms) = self.d_syms.get(&i) else {
            return false;
        };
        for n in syms {
            if self.d_asymbols.contains(n) {
                return true;
            }
        }
        false
    }

    /// Get active definitions
    fn getActiveDefinitions(&self, nextAsserts: &mut Vec<Node>) {
        if !self.d_skolemToAssert.is_empty() {
            for s in &self.d_asymbols {
                // avoid duplicates, as a skolem definition may have been added
                // as an ordinary assertion
                if let Some(def) = self.d_skolemToAssert.get(s)
                    && !nextAsserts.contains(def)
                {
                    nextAsserts.push(def.clone());
                }
            }
        }
        nextAsserts.extend(self.d_globalInclude.iter().cloned());
    }
}
