//! Port of src/smt/proof_manager.{h,cpp}.
//!
//! The proof manager of the SolverEngine. Tracing is omitted.
//!
//! eikon: the fields are in the order in which cvc5's destructor destroys
//! them. cvc5's finalizer, a `ProofNodeUpdater` member over the final
//! callback, is made when `checkFinalProof` runs it (docs/porting.md,
//! "Proof updaters and their callbacks"). The proof postprocessor is made
//! on its first use, not in the constructor: its generators take the proof
//! node manager when they are made (docs/porting.md, "Proof assembly"), and
//! the environment has it only once `Env::finishInit` is given this manager,
//! after it is constructed. The proof logger (`--proof-log`) is left out, as
//! safe mode refuses that expert option: `startProofLogging`,
//! `getProofLogger` and `d_plog` (docs/porting.md, "Safe mode decides the
//! scope"). Not yet ported, and stopping with `Unimplemented!` where they are
//! reached: printing a proof in DOT (proof/dot) and Alethe (proof/alethe).
//! These formats clone the proof before printing it. `d_false`, which cvc5 sets
//! and never reads, is left out (docs/cvc5-changes.md, "Code that nothing
//! reaches").

use std::cell::{RefCell, RefMut};
use std::collections::BTreeMap;
use std::rc::Rc;

use crate::base::ostream::ostream;
use crate::expr::node_converter::NodeConverter;
use crate::expr::subtype_elim_node_converter::SubtypeElimNodeConverter;
use crate::options::base_options::OutputTag;
use crate::options::proof_options::ProofGranularityMode;
use crate::proof::eo::eo_node_converter::{BaseEoNodeConverter, EoNodeConverter};
use crate::proof::eo::eo_pathos_channel::checkRefutation;
use crate::proof::eo::eo_printer::EoPrinter;
use crate::proof::proof::CDProof;
use crate::proof::proof_checker::ProofChecker;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node::{Pf, ProofNode};
use crate::proof::proof_node_manager::ProofNodeManager;
use crate::proof::proof_node_updater::ProofNodeUpdater;
use crate::rewriter::rewrite_db::RewriteDb;
use crate::rewriter::rewrite_proof_rule::Level;
use crate::smt::assertions::Assertions;
use crate::smt::difficulty_post_processor::DifficultyPostprocessCallback;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::preprocess_proof_generator::PreprocessProofGenerator;
use crate::smt::proof_final_callback::ProofFinalCallback;
use crate::smt::proof_post_processor::ProofPostprocess;
use crate::util::hash::HashSet;
use crate::{AlwaysAssert, Assert, Kind, Node, ProofRule, Unimplemented, Unreachable};

/// eikon: `options::ProofFormatMode`, which cvc5 generates for the option
/// `--proof-format-mode`. That option is expert, so eikon does not have it
/// (docs/porting.md, "Safe mode decides the scope"): proofs are printed in
/// its default format, `CPC`, unless the API asks for another.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ProofFormatMode {
    /// Do not translate proof output
    NONE,
    /// Output DOT proof
    DOT,
    /// Output Alethe proof
    ALETHE,
    /// Output Cooperating Proof Calculus proof
    CPC,
}

/// Modes for global Proof scopes introducing definitions and assertions.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ProofScopeMode {
    /// No global scopes. Open proof.
    NONE,
    /// Proof closed by a unified scope introducing definitions and
    /// assertions.
    UNIFIED,
    /// Proof closed by 2 nested scopes introducing definitions and
    /// assertions.
    DEFINITIONS_AND_ASSERTIONS,
}

/// This class is responsible for managing the proof output of SolverEngine,
/// as well as setting up the global proof checker and proof node manager.
///
/// The proof production of an SolverEngine is directly impacted by whether,
/// and how, we are producing unsat cores:
///
/// - If we are producing unsat cores using the old proof infrastructure,
///   then SolverEngine will not have proofs in the sense of this proof
///   manager.
///
/// - If we are producing unsat cores using this proof infrastructure, then
///   the SolverEngine will have proofs using this proof manager, but they
///   are only used to generate unsat cores.
pub struct PfManager {
    /// The post process callback for finalization
    d_finalCb: RefCell<ProofFinalCallback>,
    /// The preprocess proof generator.
    d_pppg: Rc<PreprocessProofGenerator>,
    /// The proof post-processor, made on its first use (above)
    d_pfpp: RefCell<Option<ProofPostprocess>>,
    /// A proof node manager based on the above checker
    d_pnm: Rc<ProofNodeManager>,
    /// For the new proofs module
    d_pchecker: Rc<ProofChecker>,
    /// The rewrite proof database.
    d_rewriteDb: Option<Rc<RewriteDb>>,
    base: EnvObj,
}

impl PfManager {
    pub fn new(env: &Rc<Env>) -> Rc<Self> {
        let base = EnvObj::new(env);
        let opts = base.options();
        let granularity = opts.borrow().proof().proofGranularityMode;
        let mut d_rewriteDb = None;
        // The checker needs the rewrite database when reconstructing a
        // coarse proof for pathos, even if the printed proof omits DSL steps.
        let useDsl = granularity >= ProofGranularityMode::DSL_REWRITE;
        if useDsl || opts.borrow().smt().checkProofs {
            d_rewriteDb = Some(Rc::new(RewriteDb::new(&base.nodeManager())));
        }
        if useDsl {
            // maybe output rare rules?
            let isNormalOut = base.isOutputOn(OutputTag::RARE_DB);
            let isExpertOut = base.isOutputOn(OutputTag::RARE_DB_EXPERT);
            if isNormalOut || isExpertOut {
                // eikon: cvc5 warns here if --proof-format-mode, which is
                // expert, is not cpc, which it is.
                let atp: Rc<dyn BaseEoNodeConverter> =
                    Rc::new(EoNodeConverter::new(&base.nodeManager()));
                let eop = EoPrinter::new(env, &atp, d_rewriteDb.as_ref(), None);
                let rdb = d_rewriteDb.as_ref().expect("the rewrite database");
                for (r, rpr) in rdb.getAllRules() {
                    // only output if the signature level is what we want
                    let l = rpr.getSignatureLevel();
                    if l == Level::NORMAL && isNormalOut {
                        let os = base.output(OutputTag::RARE_DB);
                        eop.printDslRule(&mut *os.borrow_mut(), *r);
                    } else if l == Level::EXPERT && isExpertOut {
                        let os = base.output(OutputTag::RARE_DB_EXPERT);
                        eop.printDslRule(&mut *os.borrow_mut(), *r);
                    }
                }
            }
        }

        // enable the proof checker and the proof node manager
        let d_pchecker = Rc::new(ProofChecker::new(
            &base.statisticsRegistry(),
            opts.borrow().proof().proofCheck,
            d_rewriteDb.as_ref(),
        ));
        let d_pnm = Rc::new(ProofNodeManager::new(
            &env.getNodeManager(),
            &env.getOptions(),
            &env.getRewriter(),
            &d_pchecker,
        ));
        let d_pppg = Rc::new(PreprocessProofGenerator::new(
            &d_pnm,
            Some(&base.userContext()),
            Some("smt::PreprocessProofGenerator"),
        ));
        Rc::new(Self {
            d_finalCb: RefCell::new(ProofFinalCallback::new(env)),
            d_pppg,
            d_pfpp: RefCell::new(None),
            d_pnm,
            d_pchecker,
            d_rewriteDb,
            base,
        })
    }

    /// The proof post-processor, made on its first use with what cvc5's
    /// constructor gives it.
    fn pfpp(&self) -> RefMut<'_, ProofPostprocess> {
        let mut pfpp = self.d_pfpp.borrow_mut();
        if pfpp.is_none() {
            let granularity = self.base.options().borrow().proof().proofGranularityMode;
            *pfpp = Some(self.mkPostprocess(granularity));
        }
        RefMut::map(pfpp, |p| p.as_mut().expect("made above"))
    }

    /// The part of cvc5's constructor that makes the proof post-processor.
    fn mkPostprocess(&self, granularity: ProofGranularityMode) -> ProofPostprocess {
        let env = self.base.env();
        let opts = self.base.options();
        let opts = opts.borrow();
        // Now, initialize the proof postprocessor with the environment.
        // By default the post-processor will update all assumptions, which
        // can lead to SCOPE subproofs of the form
        //   A
        //  ...
        //   B1    B2
        //  ...   ...
        // ------------
        //      C
        // ------------- SCOPE [B1, B2]
        // B1 ^ B2 => C
        //
        // where A is an available assumption from outside the scope (note
        // that B1 was an assumption of this SCOPE subproof but since it could
        // be inferred from A, it was updated). This shape is problematic for
        // the Alethe reconstruction, so we disable the update of scoped
        // assumptions (which would disable the update of B1 in this case).
        //
        // We also disable it in incremental mode. Proof nodes are updated in
        // place, and SCOPE subproofs (e.g. of theory lemmas) may be shared
        // with proofs that outlive the current user context. Updating B1
        // with a proof from A, where A is an assertion of the current user
        // context, would make these proofs depend on A after A is popped.
        // Note that incremental mode is enabled by default for API users,
        // hence this applies to them even if they never call push, similar
        // to setting the assertions in connectProofToAssertions.
        // eikon: cvc5 also disables it for Alethe proofs, which
        // --proof-format-mode selects; that option is expert, and cpc.
        let mut pfpp = ProofPostprocess::new(
            &env,
            self.d_rewriteDb.as_ref(),
            Some(!opts.base().incrementalSolving),
        );

        // add rules to eliminate here
        if granularity != ProofGranularityMode::MACRO {
            pfpp.setEliminateRule(ProofRule::MACRO_SR_EQ_INTRO);
            pfpp.setEliminateRule(ProofRule::MACRO_SR_PRED_INTRO);
            pfpp.setEliminateRule(ProofRule::MACRO_SR_PRED_ELIM);
            pfpp.setEliminateRule(ProofRule::MACRO_SR_PRED_TRANSFORM);
            // Alethe does not require chain multiset resolution to be
            // expanded.
            // eikon: the format is not Alethe (see above).
            if !opts.proof().proofChainMRes {
                pfpp.setEliminateRule(ProofRule::CHAIN_M_RESOLUTION);
            }
            // The Alethe translation handles this macro directly via
            // la_generic
            pfpp.setEliminateRule(ProofRule::MACRO_ARITH_SCALE_SUM_UB);
            if granularity != ProofGranularityMode::REWRITE {
                pfpp.setEliminateRule(ProofRule::SUBS);
                pfpp.setEliminateRule(ProofRule::MACRO_REWRITE);
                // if in a DSL rewrite mode
                if granularity != ProofGranularityMode::THEORY_REWRITE {
                    // this eliminates theory rewriting steps with
                    // finer-grained DSL rules
                    pfpp.setEliminateAllTrustedRules();
                }
            }
            // theory-specific lazy proof reconstruction
            pfpp.setEliminateRule(ProofRule::MACRO_STRING_INFERENCE);
            pfpp.setEliminateRule(ProofRule::MACRO_BV_BITBLAST);
            // we only try to eliminate TRUST if not macro level
            pfpp.setEliminateRule(ProofRule::TRUST);
        }
        pfpp
    }

    /// Print the proof on the given output stream in the given format.
    ///
    /// @param out The output stream.
    /// @param fp The proof to print.
    /// @param mode The format (e.g. cpc, alethe) to print.
    /// @param scopeMode The expected form of fp (see ProofScopeMode).
    /// @param assertionNames The named assertions of the input.
    pub fn printProof(
        &self,
        out: &mut dyn ostream,
        fp: &Pf,
        mode: ProofFormatMode,
        scopeMode: ProofScopeMode,
        _assertionNames: &BTreeMap<Node, String>,
    ) {
        // We don't want to invalidate the proof nodes in fp, since these may
        // be reused in further check-sat calls, or they may be used again if
        // the user asks for the proof again (in non-incremental mode). We
        // don't need to clone if the printing below does not modify the
        // proof, which is the case for proof formats Eunoia and NONE.
        // eikon: no format that is ported modifies the proof, so none
        // clones it yet.
        // according to the proof format, post process and print the proof
        // node
        match mode {
            ProofFormatMode::DOT => {
                Unimplemented!("PfManager::printProof: the DOT printer is not yet ported")
            }
            ProofFormatMode::CPC => {
                let atp: Rc<dyn BaseEoNodeConverter> =
                    Rc::new(EoNodeConverter::new(&self.base.nodeManager()));
                let mut eop =
                    EoPrinter::new(&self.base.env(), &atp, self.d_rewriteDb.as_ref(), None);
                eop.print(out, fp, Some(scopeMode));
            }
            ProofFormatMode::ALETHE => {
                Unimplemented!("PfManager::printProof: the Alethe printer is not yet ported")
            }
            _ => {
                // otherwise, print using default printer
                // we call the printing method explicitly because we may
                // want to print the final proof node with conclusions
                fp.printDebug(
                    out,
                    self.base.options().borrow().proof().proofPrintConclusion,
                );
            }
        }
    }

    /// eikon only: check with pathos's checker that `pfn`, the proof that
    /// `connectProofToAssertions` closed with a scope over the input `as`
    /// (`ProofScopeMode::UNIFIED`), refutes the input (docs/porting.md, "The
    /// rule for `unsat`"). The result is `Ok` only when pathos answers
    /// `correct`; otherwise it says why the proof was not accepted.
    pub fn checkWithPathos(&self, pfn: &Pf, r#as: &Assertions) -> Result<(), String> {
        let mut assertions = Vec::new();
        Self::getAssertions(r#as, &mut assertions);
        let env = self.base.env();
        let opts = self.base.options();
        let granularity = opts.borrow().proof().proofGranularityMode;
        let mixed = !opts.borrow().proof().proofElimSubtypes;
        if !mixed && granularity >= ProofGranularityMode::DSL_REWRITE {
            return checkRefutation(&env, self.d_rewriteDb.as_ref(), pfn, &assertions);
        }
        // Preserve the requested granularity for printing. On a copy, run
        // the missing stages of DSL postprocessing in their usual order.
        let mut pf = ProofNode::clone(pfn);
        let mut pp = self.mkPostprocess(granularity.max(ProofGranularityMode::DSL_REWRITE));
        let expand = granularity < ProofGranularityMode::THEORY_REWRITE;
        if expand {
            let pppg: Rc<dyn ProofGenerator> = self.d_pppg.clone();
            pp.expand(&pf, Some(&pppg));
        }
        // Internal subsolvers keep mixed arithmetic in both assertions and
        // proofs. Make casts explicit on both sides of the scope check.
        if mixed {
            let senc = SubtypeElimNodeConverter::new(&self.base.nodeManager());
            for a in &mut assertions {
                *a = senc.convert(a, None);
            }
        }
        if mixed || expand {
            pf = pp
                .eliminateSubtypes(&pf)
                .ok_or("failed to eliminate arithmetic subtypes from the proof")?;
        }
        pp.reconstructTrusted(&pf);
        checkRefutation(&env, self.d_rewriteDb.as_ref(), &pf, &assertions)
    }

    /// Translate difficulty map. This takes a mapping dmap from preprocessed
    /// assertions to values estimating their difficulty. It translates this
    /// map so that dmap contains a mapping from *input* assertions to values
    /// estimating their difficulty.
    ///
    /// It does this translation by constructing a proof of preprocessing for
    /// all preprocessed assertions marked as having a difficulty, traversing
    /// those proofs, and conditionally incrementing the difficulty of the
    /// input assertion on which they depend. This is based on whether the
    /// free assumption is the "source" of an assertion.
    ///
    /// @param dmap Map estimating the difficulty of preprocessed assertions
    /// @param smt The SMT solver that owns the assertions and the preprocess
    /// proof generator.
    pub fn translateDifficultyMap(&self, dmap: &mut BTreeMap<Node, Node>, r#as: &Assertions) {
        if dmap.is_empty() {
            return;
        }
        let mut dmapp: BTreeMap<Node, Node> = BTreeMap::new();
        let mut ppAsserts: Vec<Node> = Vec::new();
        let nm = self.base.nodeManager();
        let senc = SubtypeElimNodeConverter::new(&nm);
        let proofElimSubtypes = self.base.options().borrow().proof().proofElimSubtypes;
        for (first, second) in dmap.iter() {
            let mut assertion = first.clone();
            // proof may eliminate mixed arithmetic from the assertion
            if proofElimSubtypes {
                assertion = senc.convert(first, None);
            }
            dmapp.insert(assertion, second.clone());
            // The difficulty manager should only report difficulty for
            // preprocessed assertions, or we will get an open proof below.
            // This is ensured internally by the difficuly manager.
            ppAsserts.push(first.clone());
        }
        dmap.clear();
        // assume a SAT refutation from all input assertions that were marked
        // as having a difficulty
        let env = self.base.env();
        let cdp = CDProof::new(&self.d_pnm, None, "CDProof", false);
        let fnode = nm.mkConst(&false);
        cdp.addStep(
            &fnode,
            ProofRule::SAT_REFUTATION,
            &ppAsserts,
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        let pf = cdp.getProofFor(&fnode);
        let mut fpf = self.connectProofToAssertions(&pf, r#as, None);
        // We are typically a SCOPE here, although if we are not, then the
        // proofs have no free assumptions. If this is the case, then the
        // only difficulty was incremented on auxiliary lemmas added during
        // preprocessing. Since there are no dependencies, then the
        // difficulty map is empty.
        if fpf.getRule() != ProofRule::SCOPE {
            return;
        }
        fpf = fpf.getChildren()[0].clone();
        // analyze proof
        Assert!(fpf.getRule() == ProofRule::SAT_REFUTATION);
        let children = fpf.getChildren();
        let mut dpc = DifficultyPostprocessCallback::new();
        // For each child of SAT_REFUTATION, we increment the difficulty on
        // all "source" free assumptions (see DifficultyPostprocessCallback)
        // by the difficulty of the preprocessed assertion.
        for c in &children {
            let res = c.getResult();
            Assert!(
                dmapp.contains_key(&res),
                "Could not find assumption {}",
                res.toString()
            );
            let d = dmapp.entry(res).or_insert_with(Node::null).clone();
            if !dpc.setCurrentDifficulty(&d) {
                continue;
            }
            let mut dpnu = ProofNodeUpdater::new(&env, &mut dpc, None, None);
            dpnu.process(c);
        }
        // get the accumulated difficulty map from the callback
        dpc.getDifficultyMap(&nm, dmap);
    }

    /// Connect proof to assertions
    ///
    /// Replaces the free assumptions of pfn that correspond to preprocessed
    /// assertions maintained by smt with their corresponding proof of
    /// preprocessing, which is obtained from the preprocessor of smt.
    ///
    /// Throws an assertion failure if pg cannot provide a closed proof with
    /// respect to assertions in as. Note this includes equalities of the
    /// form (= f (lambda (...) t)) which originate from define-fun commands
    /// for f. These are considered assertions in the final proof.
    ///
    /// @param pfn The proof.
    /// @param as Reference to the assertions.
    /// @param scopeMode The expected form of fp (see ProofScopeMode), by
    /// default UNIFIED.
    pub fn connectProofToAssertions(
        &self,
        pfn: &Pf,
        r#as: &Assertions,
        scopeMode: Option<ProofScopeMode>,
    ) -> Pf {
        let scopeMode = scopeMode.unwrap_or(ProofScopeMode::UNIFIED);
        // Note this assumes that connectProofToAssertions is only called
        // once per unsat response. This method would need to cache its
        // result otherwise.
        let mut assertions = Vec::new();
        Self::getAssertions(r#as, &mut assertions);

        let incrementalSolving = self.base.options().borrow().base().incrementalSolving;
        // eikon: --proof-prune-input is expert, and false.
        let proofPruneInput = false;
        {
            let mut pfpp = self.pfpp();
            // Note that in incremental mode, we cannot set assertions here, as
            // it permits the postprocessor to merge subproofs at a higher
            // user context level into proofs that are used in a lower user
            // context level.
            if !incrementalSolving {
                pfpp.setAssertions(&assertions);
            }
            let pppg: Rc<dyn ProofGenerator> = self.d_pppg.clone();
            pfpp.process(pfn, Some(&pppg));
        }

        match scopeMode {
            ProofScopeMode::NONE => pfn.clone(),
            // Now make the final scope(s), which ensure(s) that the only open
            // leaves of the proof are the assertions (and definitions). If we
            // are pruning the input, we will try to minimize the used
            // assertions (and definitions).
            ProofScopeMode::UNIFIED => self
                .d_pnm
                .mkScope(pfn, &mut assertions, true, proofPruneInput, &Node::null())
                .unwrap_or_else(|| Unreachable!("PfManager: the final scope does not check")),
            ProofScopeMode::DEFINITIONS_AND_ASSERTIONS => {
                // To support proof pruning for nested scopes, we need to:
                // 1. Minimize assertions of closed unified scope.
                let mut unifiedAssertions = Vec::new();
                Self::getAssertions(r#as, &mut unifiedAssertions);
                let pf = self
                    .d_pnm
                    .mkScope(
                        pfn,
                        &mut unifiedAssertions,
                        true,
                        proofPruneInput,
                        &Node::null(),
                    )
                    .unwrap_or_else(|| Unreachable!("PfManager: the final scope does not check"));
                // if this is violated, there is unsoundness since we have
                // shown false that does not depend on the input.
                AlwaysAssert!(pf.getRule() == ProofRule::SCOPE);
                // 2. Extract minimum unified assertions from the scope node.
                let minUnifiedAssertions: HashSet<Node> = pf.getArguments().into_iter().collect();
                // 3. Split those assertions into minimized definitions and
                // assertions.
                let mut minDefinitions = Vec::new();
                let mut minAssertions = Vec::new();
                Self::getDefinitionsAndAssertions(r#as, &mut minDefinitions, &mut minAssertions);
                minDefinitions.retain(|n| minUnifiedAssertions.contains(n));
                minAssertions.retain(|n| minUnifiedAssertions.contains(n));
                // 4. Extract proof from unified scope and encapsulate it with
                // split scopes introducing minimized definitions and
                // assertions.
                let inner = self
                    .d_pnm
                    .mkNode(
                        ProofRule::SCOPE,
                        &pf.getChildren(),
                        &minAssertions,
                        &Node::null(),
                    )
                    .unwrap_or_else(|| Unreachable!("PfManager: the inner scope does not check"));
                self.d_pnm
                    .mkNode(ProofRule::SCOPE, &[inner], &minDefinitions, &Node::null())
                    .unwrap_or_else(|| Unreachable!("PfManager: the outer scope does not check"))
            }
        }
    }

    /// Check proof. This call runs the final proof callback, which checks
    /// for pedantic failures and takes statistics.
    /// @param pfn The proof to check.
    pub fn checkFinalProof(&self, pfn: &Pf) {
        let env = self.base.env();
        let mut finalCb = self.d_finalCb.borrow_mut();
        // take stats and check pedantic
        finalCb.initializeUpdate();
        {
            let mut finalizer = ProofNodeUpdater::new(&env, &mut *finalCb, None, None);
            finalizer.process(pfn);
        }

        let mut serr = crate::base::ostream::stringstream::new();
        let wasPedanticFailure = finalCb.wasPedanticFailure(&mut serr);
        if wasPedanticFailure {
            AlwaysAssert!(
                !wasPedanticFailure,
                "ProofPostprocess::process: pedantic failure:\n{}",
                serr.str()
            );
        }
    }

    //--------------------------- access to utilities
    /// Get a pointer to the ProofChecker owned by this.
    pub fn getProofChecker(&self) -> Rc<ProofChecker> {
        Rc::clone(&self.d_pchecker)
    }
    /// Get a pointer to the ProofNodeManager owned by this.
    pub fn getProofNodeManager(&self) -> Rc<ProofNodeManager> {
        Rc::clone(&self.d_pnm)
    }
    /// Get the rewrite database, containing definitions of rewrites from
    /// DSL.
    pub fn getRewriteDatabase(&self) -> Option<Rc<RewriteDb>> {
        self.d_rewriteDb.clone()
    }
    /// Get the preprocess proof generator
    pub fn getPreprocessProofGenerator(&self) -> Rc<PreprocessProofGenerator> {
        Rc::clone(&self.d_pppg)
    }
    //--------------------------- end access to utilities

    /// Get assertions from the assertions
    fn getAssertions(r#as: &Assertions, assertions: &mut Vec<Node>) {
        // note that the assertion list is always available
        for a in r#as.getAssertionList() {
            // use the quantified formula of the definition, if applicable
            let q = r#as.getDefinitionQuant(&a);
            assertions.push(if q.isNull() { a.clone() } else { q });
        }
    }

    /// Get definitions and assertions from the assertions
    fn getDefinitionsAndAssertions(
        r#as: &Assertions,
        definitions: &mut Vec<Node>,
        assertions: &mut Vec<Node>,
    ) {
        for d in r#as.getAssertionListDefinitions() {
            // Keep treating (mutually) recursive functions as declarations +
            // assertions.
            if d.getKind() == Kind::EQUAL && r#as.getDefinitionQuant(&d).isNull() {
                definitions.push(d.clone());
            }
        }
        for a in r#as.getAssertionList() {
            if !definitions.contains(&a) {
                let q = r#as.getDefinitionQuant(&a);
                assertions.push(if q.isNull() { a.clone() } else { q });
            }
        }
    }
}
