//! Port of src/smt/unsat_core_manager.{h,cpp}.
//!
//! The unsat core manager of the SolverEngine. Tracing is omitted.
//!
//! eikon: `getRelevantQuantTermVectors`, which reads the instantiations and
//! skolemizations of a refutation (for `get-instantiations` and
//! `--dump-instantiations`), reports the skolemizations, which cvc5's never
//! does, as docs/cvc5-changes.md suggests ("Instantiations dumped from a
//! proof leave out the skolemizations"). Its parameter `getDebugInfo`, true
//! only with `--dump-instantiations-debug`, which is expert, so safe mode
//! never sets it, is left out, with the inference ids and proof arguments
//! it reads (docs/porting.md, "Safe mode decides the scope").

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use crate::base::ostream::{endl, stringstream};
use crate::options::base_options::OutputTag;
use crate::printer::printer::Printer;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::CDPOverwrite;
use crate::proof::proof_node::{Pf, ProofNode};
use crate::proof::proof_node_algorithm as expr;
use crate::smt::assertions::Assertions;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::print_benchmark::PrintBenchmark;
use crate::smt::proof_manager::{PfManager, ProofScopeMode};
use crate::smt::set_defaults::SetDefaults;
use crate::smt::smt_solver::SmtSolver;
use crate::theory::quantifiers::instantiation_list::{InstantiationList, InstantiationVec};
use crate::theory::quantifiers::skolemize::Skolemize;
use crate::theory::smt_engine_subsolver::{assertToSubsolver, initializeSubsolver_env};
use crate::util::hash::HashSet;
use crate::util::result::Status;
use crate::{Assert, Kind, Node, ProofRule, stream};

/// This class is responsible for managing the proof output of SolverEngine, as
/// well as setting up the global proof checker and proof node manager.
pub struct UnsatCoreManager {
    base: EnvObj,
    /// Reference to the SMT solver
    d_slv: Rc<SmtSolver>,
    /// Reference to the proof manager
    d_pfm: Rc<PfManager>,
}

impl UnsatCoreManager {
    pub fn new(env: &Rc<Env>, slv: &Rc<SmtSolver>, pfm: &Rc<PfManager>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_slv: slv.clone(),
            d_pfm: pfm.clone(),
        }
    }

    /// Convert preprocessed assertions to the input formulas that imply them. In
    /// detail, this converts a set of preprocessed assertions to a set of input
    /// assertions based on the proof of preprocessing. It is used for unsat cores
    /// and timeout cores.
    ///
    /// @param ppa The preprocessed assertions to convert
    /// @param isInternal Used for debug printing unsat cores, i.e. when isInternal
    /// is false, we print debug information.
    pub fn convertPreprocessedToInput(&self, ppa: &[Node], isInternal: bool) -> Vec<Node> {
        let mut core: Vec<Node> = Vec::new();
        let env = self.base.env();
        let pnm = env
            .getProofNodeManager()
            .expect("unsat cores from proofs need the proof node manager");
        let cdp = CDProof::new(&pnm, None, "CDProof", true);
        let fnode = self.base.nodeManager().mkConst(&false);
        cdp.addStep(
            &fnode,
            ProofRule::SAT_REFUTATION,
            ppa,
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        // eikon: never null, which cvc5 asserts
        let pepf = cdp.getProofFor(&fnode);
        let pfn = {
            let r#as = self.d_slv.getAssertions();
            self.d_pfm
                .connectProofToAssertions(&pepf, &r#as, Some(ProofScopeMode::UNIFIED))
        };
        self.getUnsatCoreInternal(&pfn, &mut core, isInternal);
        core
    }

    /// Get the unsat core in the current context. Should be called only when in
    /// UNSAT mode.
    /// Calls convertPreprocessedToInput on the unsat core of the underyling prop
    /// engine.
    /// @param isInternal Used for debug printing unsat cores, i.e. when isInternal
    /// is false, we print debug information.
    /// @return the unsat core
    pub fn getUnsatCore(&self, isInternal: bool) -> Vec<Node> {
        let pe = self.d_slv.getPropEngine();
        // first get the unsat core from the prop engine
        let mut pcore: Vec<Node> = Vec::new();
        pe.getUnsatCore(&mut pcore);
        // convert to input
        self.convertPreprocessedToInput(&pcore, isInternal)
    }

    /// Get the lemmas that are included in the unsat core. Should be called only
    /// when in UNSAT mode. Gets the unsat core of lemmas as computed by the
    /// underlying prop engine.
    /// @param isInternal Used for debug printing, i.e. when isInternal is false,
    /// we print debug information.
    /// @return the unsat core of lemmas
    pub fn getUnsatCoreLemmas(&self, isInternal: bool) -> Vec<Node> {
        let pe = self.d_slv.getPropEngine();
        let coreLemmas = pe.getUnsatCoreLemmas();
        // output benchmark if specified
        if !isInternal && self.base.isOutputOn(OutputTag::UNSAT_CORE_LEMMAS_BENCHMARK) {
            // also must compute the unsat core of input
            let core = self.getUnsatCore(true);
            let mut coreAsserts: Vec<Node> = Vec::new();
            let mut coreDefs: Vec<Node> = Vec::new();
            self.partitionUnsatCore(&core, &mut coreDefs, &mut coreAsserts);
            coreAsserts.extend(coreLemmas.iter().cloned());
            let mut ss = stringstream::new();
            let pb = PrintBenchmark::new(
                &self.base.nodeManager(),
                &<dyn Printer>::getPrinter(&mut ss),
                None,
                None,
            );
            pb.printBenchmark(
                &mut ss,
                &self.base.logicInfo().getLogicString(),
                &coreDefs,
                &coreAsserts,
            );
            let out = self.base.output(OutputTag::UNSAT_CORE_LEMMAS_BENCHMARK);
            let out = &mut *out.borrow_mut();
            stream!(out, ";; unsat core + lemmas", endl);
            stream!(out, ss.str());
            stream!(out, ";; end unsat core + lemmas", endl);
        }
        coreLemmas
    }

    /// Gets the unsat core.
    ///
    /// The unsat core is the intersection of the assertions of the underlying
    /// solver and the free assumptions of the refutation proof pfn. Note that pfn
    /// must be a "final proof", which means that it's a proof of false under a
    /// scope containing all assertions.
    ///
    /// The unsat core is stored in the core argument.
    ///
    /// @param pfn The refutation proof
    /// @param core The unsat core, which is populated in this call
    /// @param isInternal Whether this call was made internally (not by the user).
    /// This impacts whether the unsat core is post-processed.
    fn getUnsatCoreInternal(&self, pfn: &Pf, core: &mut Vec<Node>, isInternal: bool) {
        let r#as = self.d_slv.getAssertions();
        Assert!(pfn.getRule() == ProofRule::SCOPE);
        let mut fassumps: Vec<Node> = Vec::new();
        expr::getFreeAssumptions(&pfn.getChildren()[0], &mut fassumps);
        let al = r#as.getAssertionList();
        let mut coreSet: BTreeSet<Node> = BTreeSet::new();
        for a in al {
            // function definitions may be used via their quantified formula
            let q = r#as.getDefinitionQuant(&a);
            if fassumps.contains(&a) || (!q.isNull() && fassumps.contains(&q)) {
                coreSet.insert(a.clone());
            }
        }
        core.extend(coreSet);
        // reduce it if specified
        if self.base.options().borrow().smt().minimalUnsatCores {
            *core = self.reduceUnsatCore(&r#as, core);
        }
        // don't postprocess if this was an internal call
        if isInternal {
            return;
        }
        // output benchmark if specified
        if self.base.isOutputOn(OutputTag::UNSAT_CORE_BENCHMARK) {
            let mut coreAsserts: Vec<Node> = Vec::new();
            let mut coreDefs: Vec<Node> = Vec::new();
            Self::partitionUnsatCore_as(&r#as, core, &mut coreDefs, &mut coreAsserts);
            let mut ss = stringstream::new();
            let pb = PrintBenchmark::new(
                &self.base.nodeManager(),
                &<dyn Printer>::getPrinter(&mut ss),
                None,
                None,
            );
            pb.printBenchmark(
                &mut ss,
                &self.base.logicInfo().getLogicString(),
                &coreDefs,
                &coreAsserts,
            );
            let out = self.base.output(OutputTag::UNSAT_CORE_BENCHMARK);
            let out = &mut *out.borrow_mut();
            stream!(out, ";; unsat core", endl);
            stream!(out, ss.str());
            stream!(out, ";; end unsat core", endl);
        }
    }

    /// Get relevant quantifier term vectors. Should be called only when in
    /// UNSAT mode. This returns the instantiations and skolemizations used in
    /// the refutation, as given by the proof of the prop engine.
    ///
    /// @param insts The instantiations of each quantified formula used in the
    /// refutation
    /// @param sks The skolems of each quantified formula skolemized in the
    /// refutation
    pub fn getRelevantQuantTermVectors(
        &self,
        insts: &mut BTreeMap<Node, InstantiationList>,
        sks: &mut BTreeMap<Node, Vec<Node>>,
    ) {
        // note that we don't have to connect the SAT proof to the input
        // assertions, and preprocessing proofs don't impact what
        // instantiations are used
        let pe = self.d_slv.getPropEngine();
        let pfn = pe
            .getProof(None)
            .expect("the prop engine has a proof after unsat");
        let mut visited: HashSet<*const ProofNode> = HashSet::default();
        let mut visit: Vec<Pf> = vec![pfn];
        while let Some(cur) = visit.pop() {
            if !visited.insert(Rc::as_ptr(&cur)) {
                continue;
            }
            let cs = cur.getChildren();
            let r = cur.getRule();
            if r == ProofRule::INSTANTIATE {
                let tlist = cur.getArguments()[0].clone();
                Assert!(cs.len() == 1);
                let q = cs[0].getResult();
                let instTerms: Vec<Node> = tlist.begin().map(Node::from).collect();
                Assert!(instTerms.len() == q[0].getNumChildren());
                // the instantiation is a prefix of the arguments up to the
                // number of variables
                let ilq = insts.entry(q.clone()).or_insert_with(|| {
                    let mut ilq = InstantiationList::default();
                    ilq.initialize(&q);
                    ilq
                });
                ilq.d_inst.push(InstantiationVec::new(&instTerms));
            } else if r == ProofRule::SKOLEMIZE {
                // eikon: cvc5 tests `q.getKind() == Kind::NOT && q.getKind()
                // == Kind::FORALL`, which is never true, and then whether q is
                // an EXISTS, which the premise of SKOLEMIZE never is, so it
                // reports no skolemization (docs/cvc5-changes.md,
                // "Instantiations dumped from a proof leave out the
                // skolemizations").
                let q = cs[0].getResult();
                Assert!(q.getKind() == Kind::NOT && q[0].getKind() == Kind::FORALL);
                let fq = Node::from(&q[0]);
                sks.insert(fq.clone(), Skolemize::getSkolemConstants(&fq));
            }
            visit.extend(cs);
        }
    }

    /// Reduce an unsatisfiable core to make it minimal.
    fn reduceUnsatCore(&self, r#as: &Assertions, core: &[Node]) -> Vec<Node> {
        Assert!(
            self.base.options().borrow().smt().produceUnsatCores,
            "cannot reduce unsat core if unsat cores are turned off"
        );

        {
            let verbose = self.base.env().verbose(1);
            stream!(
                &mut *verbose.borrow_mut(),
                "SolverEngine::reduceUnsatCore(): reducing unsat core",
                endl
            );
        }
        let mut removed: HashSet<Node> = HashSet::default();
        let adefs = r#as.getCurrentAssertionListDefitions();
        for skip in core {
            let mut coreChecker = None;
            initializeSubsolver_env(&mut coreChecker, &self.base.env(), None, None);
            let coreChecker = coreChecker.expect("made by initializeSubsolver");
            coreChecker.setLogic(&self.base.logicInfo());
            // disable all proof options
            SetDefaults::disableChecking(&mut coreChecker.getOptions().borrow_mut());
            // add to removed set?
            removed.insert(skip.clone());
            // assert everything to the subsolver
            assertToSubsolver(&coreChecker, core, &adefs, &removed);
            let r = coreChecker.checkSat();

            if r.getStatus() != Status::UNSAT {
                removed.remove(skip);
                if r.isUnknown() {
                    let warning = self.base.env().warning();
                    stream!(
                        &mut *warning.borrow_mut(),
                        "SolverEngine::reduceUnsatCore(): could not reduce unsat core due to \
                         unknown result."
                    );
                }
            }
        }

        if removed.is_empty() {
            return core.to_vec();
        }
        core.iter()
            .filter(|n| !removed.contains(*n))
            .cloned()
            .collect()
    }

    /// Parition core into ordinary assertions and definitions. This method is
    /// only used for printing output traces.
    fn partitionUnsatCore(
        &self,
        core: &[Node],
        coreDefs: &mut Vec<Node>,
        coreAsserts: &mut Vec<Node>,
    ) {
        let r#as = self.d_slv.getAssertions();
        Self::partitionUnsatCore_as(&r#as, core, coreDefs, coreAsserts);
    }

    /// eikon: `partitionUnsatCore` on the assertions `as`, which
    /// `getUnsatCoreInternal` holds borrowed when it partitions.
    fn partitionUnsatCore_as(
        r#as: &Assertions,
        core: &[Node],
        coreDefs: &mut Vec<Node>,
        coreAsserts: &mut Vec<Node>,
    ) {
        let defs = r#as.getCurrentAssertionListDefitions();
        for c in core {
            if defs.contains(c) {
                coreDefs.push(c.clone());
            } else {
                coreAsserts.push(c.clone());
            }
        }
    }
}
