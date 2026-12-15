//! Port of src/smt/process_assertions.{h,cpp}.
//!
//! The module for processing assertions for an SMT engine.
//!
//! eikon: without what safe mode cannot reach (docs/porting.md, "Safe mode
//! decides the scope"). The passes whose options safe mode fixes to the
//! value that skips them are not applied, and their branches are deleted:
//! - expert options that the user cannot set and that cvc5 sets, if at
//!   all, only to their default: `bvGaussElim` (bv-gauss), `globalNegate`
//!   (global-negate), `nlExtPurify` (nl-ext-purify), `solveIntAsBV`
//!   (int-to-bv), `extRewPrep` (ext-rew-pre), `bvIntroducePow2`
//!   (bv-intro-pow2), `foreignTheoryRewrite` (foreign-theory-rewrite),
//!   `distinctElimThreshold` set by the user (distinct-elim),
//!   `fmfFunWellDefined` (fun-def-fmf), `sortInference` (sort-inference),
//!   `pbRewrites` (pseudo-boolean-processor), `sygusInference`
//!   (sygus-infer), `earlyIteRemoval` (ite-removal, set only under
//!   `doITESimp`), `arithMLTrick` (miplib-trick) and `doITESimp`
//!   (ite-simp);
//! - options without proof support, which safe mode refuses from the user
//!   and which cvc5 sets, if at all, only to their default or off:
//!   `bitvectorToBool` (bv-to-bool), `solveBVAsInt` (bv-to-int),
//!   `boolToBitvector` (bool-to-bv), `preSkolemQuant`, `stringLazyPreproc`
//!   (strings-eager-pp) and `learnedRewrite` (learned-rewrite);
//! - the theories and logics safe mode disables: separation logic
//!   (sep-skolem-emp), finite fields (ff-disjunctive-bit, ff-bitsum) and
//!   higher-order logic (ho-elim).
//!
//! `printDefs` is expert, never set, and so true: the output tags print the
//! top-level substitutions as definitions. Tracing is not built
//! (docs/porting.md, "Not built"), so `dumpAssertions`, which prints only to
//! trace tags, is left out with the `Trace` statements.
//!
//! Not yet ported, and where eikon stops with `Unimplemented!` instead: the
//! pass normalize (`-o normalize`).
//!
//! The statistics, which cvc5's module refers to without owning, are a
//! `Weak`. The passes are `Rc`s, so that applying one holds no borrow of
//! the map.

use std::cell::{Cell, RefCell};
use std::rc::{Rc, Weak};

use crate::base::exception::{catch, rethrow};
use crate::base::ostream::ostream;
use crate::base::pointer::Pointer;
use crate::expr::beta_reduce_converter::BetaReduceNodeConverter;
use crate::expr::node::TypeCheckingExceptionPrivate;
use crate::expr::node_converter::NodeConverter;
use crate::options::base_options::OutputTag;
use crate::options::{BitblastMode, SimplificationMode};
use crate::preprocessing::assertion_pipeline::AssertionPipeline;
use crate::preprocessing::preprocessing_pass::{PreprocessingPass, PreprocessingPassResult};
use crate::preprocessing::preprocessing_pass_context::PreprocessingPassContext;
use crate::preprocessing::preprocessing_pass_registry::PreprocessingPassRegistry;
use crate::printer::printer::Printer;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::print_benchmark::PrintBenchmark;
use crate::smt::solver_engine_stats::SolverEngineStatistics;
use crate::theory::bv::theory_bv_utils as bv;
use crate::util::hash::HashMap;
use crate::util::rational::Rational;
use crate::util::resource_manager::Resource;
use crate::{Assert, InternalError, Node, TNode, Unimplemented, stream};

/// Useful for counting the number of recursive calls.
struct ScopeCounter<'a> {
    d_depth: &'a Cell<u32>,
}

impl<'a> ScopeCounter<'a> {
    fn new(d: &'a Cell<u32>) -> Self {
        d.set(d.get() + 1);
        Self { d_depth: d }
    }
}

impl Drop for ScopeCounter<'_> {
    fn drop(&mut self) {
        self.d_depth.set(self.d_depth.get() - 1);
    }
}

/// Module in charge of processing assertions for an SMT engine.
///
/// Its main features are:
/// (1) apply(AssertionsPipeline&), which updates the assertions based on our
/// preprocessing steps,
/// (2) expandDefinitions(TNode, ...), which returns the expanded formula of a
/// term.
/// The method finishInit(...) must be called before these methods are called.
///
/// It is designed to be agnostic to whether we are in incremental mode. That
/// is, it processes assertions in a way that assumes that apply(...) could be
/// applied multiple times to different sets of assertions.
pub struct ProcessAssertions {
    base: EnvObj,
    /// Reference to the SMT stats
    d_slvStats: Weak<SolverEngineStatistics>,
    /// The preprocess context
    d_preprocessingPassContext: RefCell<Option<Weak<PreprocessingPassContext>>>,
    /// True node
    d_true: Node,
    /// Map of preprocessing pass instances, mapping from names to
    /// preprocessing pass instance
    d_passes: RefCell<HashMap<String, Rc<dyn PreprocessingPass>>>,
    /// eikon: the constants that the constructors of two passes that safe
    /// mode leaves out make and keep, which `finishInit` makes in their
    /// place (docs/porting.md, "Nodes that left-out code makes").
    d_leftOutPassNodes: RefCell<Vec<Node>>,
    /// Number of calls of simplify assertions active.
    d_simplifyAssertionsDepth: Cell<u32>,
}

impl ProcessAssertions {
    pub fn new(env: &Rc<Env>, stats: &Rc<SolverEngineStatistics>) -> Self {
        let base = EnvObj::new(env);
        let d_true = base.nodeManager().mkConst(&true);
        Self {
            base,
            d_slvStats: Rc::downgrade(stats),
            d_preprocessingPassContext: RefCell::new(None),
            d_true,
            d_passes: RefCell::new(HashMap::default()),
            d_leftOutPassNodes: RefCell::new(Vec::new()),
            d_simplifyAssertionsDepth: Cell::new(0),
        }
    }

    /// Finish initialize
    ///
    /// This initializes the preprocessing passes owned by this module.
    pub fn finishInit(&self, pc: &Rc<PreprocessingPassContext>) {
        // note that we may be replacing a stale preprocessing pass context here
        *self.d_preprocessingPassContext.borrow_mut() = Some(Rc::downgrade(pc));

        let ppReg = PreprocessingPassRegistry::getInstance();
        // TODO: this will likely change when we add support for actually
        // assembling preprocessing pipelines. For now, we just create an
        // instance of each available preprocessing pass.
        let passNames = ppReg.getAvailablePasses();
        let mut passes = self.d_passes.borrow_mut();
        for passName in passNames {
            let pass: Rc<dyn PreprocessingPass> = Rc::from(ppReg.createPass(pc, &passName));
            passes.insert(passName, pass);
        }
        // eikon: cvc5 creates the passes that safe mode leaves out here too,
        // in the order of their names, and two of their constructors make
        // constants that they keep until `cleanup`: bv-to-bool the
        // bit-vectors 1 and 0 of width 1 (`BVToBool::d_one`, `d_zero`), and
        // bv-to-int the integers 0, 1 and 2 (`IntBlaster::d_iandUtils`, then
        // its own `d_zero` and `d_one`). Reachable code makes these again, so
        // eikon makes them at the same moment, which gives them cvc5's order
        // among other terms. No other pass's constructor makes a node, except
        // the sort constructors of fun-def-fmf and ho-elim, which nothing in
        // safe mode makes again (measured on cvc5 at the pin), so making these
        // after the loop gives cvc5's order.
        let nm = self.base.nodeManager();
        *self.d_leftOutPassNodes.borrow_mut() = vec![
            bv::utils::mkOne(&nm, 1),
            bv::utils::mkZero(&nm, 1),
            nm.mkConstInt(&Rational::from(0)),
            nm.mkConstInt(&Rational::from(1)),
            nm.mkConstInt(&Rational::from(2)),
        ];
    }

    /// Cleanup
    ///
    /// This deletes the processing passes owned by this module.
    pub fn cleanup(&self) {
        self.d_passes.borrow_mut().clear();
        self.d_leftOutPassNodes.borrow_mut().clear();
    }

    /// Process the formulas in ap. Returns true if there was no conflict when
    /// processing the assertions.
    ///
    /// @param ap The assertions to preprocess.
    pub fn apply(&self, ap: &mut AssertionPipeline) -> bool {
        Assert!(self.d_preprocessingPassContext.borrow().is_some());
        // Dump the assertions
        if self.base.isOutputOn(OutputTag::PRE_ASSERTS) {
            let outPA = self.base.env().output(OutputTag::PRE_ASSERTS);
            let outPA = &mut *outPA.borrow_mut();
            stream!(&mut *outPA, ";; pre-asserts start\n");
            self.dumpAssertionsToStream(outPA, ap, None);
            stream!(&mut *outPA, ";; pre-asserts end\n");
        }

        if ap.size() == 0 {
            // nothing to do
            return true;
        }

        // Add dummy assertion in last position - to be used as a
        // placeholder for any new assertions to get added
        ap.push_back(&self.d_true, false, None, None, false);

        // Assertions are NOT guaranteed to be rewritten by this point

        if self.base.isOutputOn(OutputTag::NORMALIZE) {
            // For normalization, apply substitutions WITHOUT rewriting, then
            // beta reduction This preserves the exact structure for
            // normalization purposes
            let bnc = BetaReduceNodeConverter::new(&self.base.nodeManager());
            let tls = self.preprocContext().getTopLevelSubstitutions();
            let sm = tls.get();

            for i in 0..ap.size() {
                let mut ar = sm.apply(&TNode::from(&ap[i]), None);
                ar = bnc.convert(&ar, None);
                ap.replace(i, &ar, None, None);
            }

            // Now apply the normalize pass for variable renaming and sorting
            self.applyPass("normalize", ap);

            let outPA = self.base.env().output(OutputTag::NORMALIZE);
            let outPA = &mut *outPA.borrow_mut();
            stream!(&mut *outPA, ";; normalize start\n");
            self.dumpAssertionsToStream(outPA, ap, Some(false));
            stream!(&mut *outPA, ";; normalize end\n");
            return true;
        }

        // Apply substitutions first. If we are non-incremental, this has only
        // the effect of replacing defined functions with their definitions.
        // We do not call theory-specific expand definitions here, since we
        // want to give the opportunity to rewrite/preprocess terms before
        // expansion.
        self.applyPass("apply-substs", ap);

        let opts = self.base.options();

        if opts.borrow().smt().solveRealAsInt {
            self.applyPass("real-to-int", ap);
        }

        if opts.borrow().smt().ackermann {
            self.applyPass("ackermann", ap);
        }

        let mut noConflict;

        // Unconstrained simplification
        if opts.borrow().smt().unconstrainedSimp {
            self.applyPass("rewrite", ap);
            self.applyPass("unconstrained-simplifier", ap);
        }

        // Assertions MUST BE guaranteed to be rewritten by this point
        self.applyPass("rewrite", ap);

        if self.base.logicInfo().isQuantified() {
            // remove rewrite rules, apply pre-skolemization to existential
            // quantifiers
            self.applyPass("quantifiers-preprocess", ap);
        }

        let verbose = self.base.verbose(2);
        stream!(&mut *verbose.borrow_mut(), "simplifying assertions...\n");
        noConflict = self.simplifyAssertions(ap);
        if !noConflict {
            self.d_slvStats.get().d_simplifiedToFalse.inc();
        }

        if opts.borrow().smt().staticLearning {
            self.applyPass("static-learning", ap);
        }

        if opts.borrow().smt().repeatSimp {
            stream!(&mut *verbose.borrow_mut(), "re-simplifying assertions...\n");
            let _depth = ScopeCounter::new(&self.d_simplifyAssertionsDepth);
            noConflict &= self.simplifyAssertions(ap);
        }

        // begin: INVARIANT to maintain: no reordering of assertions or
        // introducing new ones

        // ensure rewritten
        self.applyPass("rewrite", ap);

        // Note the two passes below are very similar. Ideally, they could be
        // done in a single traversal, e.g. do both static (ppStaticRewrite)
        // and normal (ppRewrite) in one pass. However, we do
        // theory-preprocess separately since it is cached in
        // TheoryPreprocessor, which is subsequently used for theory
        // preprocessing lemmas as well, whereas a combined pass could not be
        // used for this purpose.

        // rewrite terms based on static theory-specific rewriting
        self.applyPass("static-rewrite", ap);
        // apply theory preprocess, which includes ITE removal
        self.applyPass("theory-preprocess", ap);
        // notice that we do not apply substitutions as a last step here,
        // since the range of substitutions is not theory-preprocessed.

        if opts.borrow().bv().bitblastMode == BitblastMode::EAGER {
            self.applyPass("bv-eager-atoms", ap);
        }

        if self.base.isOutputOn(OutputTag::POST_ASSERTS) {
            let outPA = self.base.env().output(OutputTag::POST_ASSERTS);
            let outPA = &mut *outPA.borrow_mut();
            stream!(&mut *outPA, ";; post-asserts start\n");
            self.dumpAssertionsToStream(outPA, ap, None);
            stream!(&mut *outPA, ";; post-asserts end\n");
        }

        noConflict
    }

    /// The preprocess context, which finishInit must have set.
    fn preprocContext(&self) -> Rc<PreprocessingPassContext> {
        self.d_preprocessingPassContext
            .borrow()
            .as_ref()
            .expect("ProcessAssertions::finishInit was called")
            .get()
    }

    /// Spend resource r by the resource manager of this class.
    fn spendResource(&self, r: Resource) {
        self.base.resourceManager().spendResource(r);
    }

    /// Perform non-clausal simplification of a Node.  This involves
    /// Theory implementations, but does NOT involve the SAT solver in
    /// any way.
    ///
    /// Returns false if the formula simplifies to "false"
    fn simplifyAssertions(&self, ap: &mut AssertionPipeline) -> bool {
        self.spendResource(Resource::PreprocessStep);
        let result = catch(|| {
            let _depth = ScopeCounter::new(&self.d_simplifyAssertionsDepth);

            let opts = self.base.options();
            if opts.borrow().smt().simplificationMode != SimplificationMode::NONE {
                // Perform non-clausal simplification
                let res = self.applyPass("non-clausal-simp", ap);
                if res == PreprocessingPassResult::CONFLICT {
                    return false;
                }
            }

            // Unconstrained simplification
            if opts.borrow().smt().unconstrainedSimp {
                self.applyPass("unconstrained-simplifier", ap);
            }

            let repeatSimp = {
                let o = opts.borrow();
                o.smt().repeatSimp && o.smt().simplificationMode != SimplificationMode::NONE
            };
            if repeatSimp {
                let res = self.applyPass("non-clausal-simp", ap);
                if res == PreprocessingPassResult::CONFLICT {
                    return false;
                }
            }
            true
        });
        match result {
            Ok(noConflict) => noConflict,
            Err(t) => {
                if t.is::<TypeCheckingExceptionPrivate>() {
                    // Calls to this function should have already weeded out
                    // any typechecking exceptions via (e.g.)
                    // ensureBoolean().  But a theory could still create a
                    // new expression that isn't well-typed, and we don't
                    // want the C++ runtime to abort our process without any
                    // error notice.
                    InternalError!(
                        "A bad expression was produced.  Original exception follows:\n{}",
                        t.toString()
                    );
                }
                rethrow(t)
            }
        }
    }

    /// Dump assertions to stream os using the print benchmark utility.
    fn dumpAssertionsToStream(
        &self,
        os: &mut dyn ostream,
        ap: &AssertionPipeline,
        printDefs: Option<bool>,
    ) {
        let printDefs = printDefs.unwrap_or(true);
        let printer: Rc<dyn Printer> = <dyn Printer>::getPrinter(os);
        let pb = PrintBenchmark::new(&self.base.nodeManager(), &printer, None, None);
        let mut assertions: Vec<Node> = Vec::new();
        // Notice that users may define ordinary and recursive functions. The
        // latter get added to the list of assertions as quantified formulas.
        // Since we are interested in printing the result of preprocessed
        // quantified formulas corresponding to recursive function definitions
        // and not the original definitions, we do not explicitly record
        // recursive function definitions.
        //
        // Furthermore, we may have eliminated user variables from the
        // preprocessed input, often via solving an equality (= x t) and adding
        // x -> t to the top-level substitutions. We include these in the
        // output as well. Note that ordinary define-fun are also included in
        // this substitution.
        //
        // In summary, this means that define-fun-rec are expanded to
        // (declare-fun ...) + (assert (forall ...)) in the printing below,
        // whereas define-fun are preserved. Further inferred top-level
        // substitutions are also printed as define-fun.
        let mut defs: Vec<Node> = Vec::new();
        let tls = self.base.env().getTopLevelSubstitutions();
        let ss = tls.get().getSubstitutions();

        if printDefs {
            for (k, v) in &ss {
                defs.push(k.eqNode(&TNode::from(v)));
            }
        }
        for i in 0..ap.size() {
            assertions.push(ap[i].clone());
        }
        pb.printBenchmark(
            os,
            &self.base.logicInfo().getLogicString(),
            &defs,
            &assertions,
        );
    }

    /// apply pass
    fn applyPass(&self, pname: &str, ap: &mut AssertionPipeline) -> PreprocessingPassResult {
        // note we do not apply preprocessing passes if we are already in
        // conflict
        if !ap.isInConflict() {
            let pass = self.d_passes.borrow().get(pname).cloned();
            let Some(pass) = pass else {
                Unimplemented!("the preprocessing pass {} is not ported yet", pname);
            };
            pass.apply(ap)
        } else {
            PreprocessingPassResult::CONFLICT
        }
    }
}
