//! Port of src/theory/output_channel.{h,cpp}.
//!
//! OutputChannel declares virtual methods, so it is a trait whose members
//! are in `OutputChannel_data`; the theory engine makes objects of the class
//! itself, so `OutputChannel_data` implements the trait with cvc5's methods
//! (docs/porting.md, "Inheritance and virtual methods").

use std::rc::{Rc, Weak};

use crate::base::ostream::endl;
use crate::base::pointer::Pointer;
use crate::options::base_options::OutputTag;
use crate::proof::trust_node::{TrustNode, TrustNodeKind};
use crate::theory::incomplete_id::IncompleteId;
use crate::theory::inference_id::InferenceId;
use crate::theory::interrupted::Interrupted;
use crate::theory::lemma_property::{LemmaProperty, isLemmaPropertySendAtoms};
use crate::theory::theory_engine::TheoryEngine;
use crate::theory::theory_id::{THEORY_NONE, TheoryId, getStatsPrefix};
use crate::util::resource_manager::Resource;
use crate::util::statistics_registry::StatisticsRegistry;
use crate::util::statistics_stats::IntStat;
use crate::{Assert, TNode, stream, throw};

/// An output channel for Theory that passes messages back to a TheoryEngine
/// for a given Theory.
///
/// Notice that it has interfaces trustedConflict and trustedLemma which are
/// used for ensuring that proof generators are associated with the lemmas
/// and conflicts sent on this output channel.
pub trait OutputChannel {
    fn OutputChannel_data(&self) -> &OutputChannel_data;

    /// With safePoint(), the theory signals that it is at a safe point
    /// and can be interrupted.
    ///
    /// @throws Interrupted if the theory can be safely interrupted.
    fn safePoint(&self, r: Resource) {
        self.spendResource(r);
        if self.OutputChannel_data().engine().d_interrupted.get() {
            throw!(Interrupted::default());
        }
    }

    /// Indicate a theory conflict has arisen.
    ///
    /// @param n - a conflict at the current decision level.  This should
    /// be an AND-kinded node of literals that are TRUE in the current
    /// assignment and are in conflict (i.e., at least one must be
    /// assigned false), or else a literal by itself (in the case of a
    /// unit conflict) which is assigned TRUE (and T-conflicting) in the
    /// current assignment.
    fn conflict(&self, conflictNode: &TNode, id: InferenceId) {
        let d = self.OutputChannel_data();
        d.d_statistics.conflicts.inc();
        let engine = d.engine();
        engine.d_outputChannelUsed.set(true);
        let tConf = TrustNode::mkTrustConflict(&conflictNode.into(), None);
        engine.conflict(&tConf, id, d.d_theory);
    }

    /// Propagate a theory literal.
    ///
    /// @param n - a theory consequence at the current decision level
    /// @return false if an immediate conflict was encountered
    fn propagate(&self, literal: &TNode) -> bool {
        let d = self.OutputChannel_data();
        d.d_statistics.propagations.inc();
        let engine = d.engine();
        engine.d_outputChannelUsed.set(true);
        engine.propagate(literal, d.d_theory)
    }

    /// Tell the core that a valid theory lemma at decision level 0 has
    /// been detected.  (This requests a split.)
    ///
    /// @param n - a theory lemma valid at decision level 0
    /// @param p The properties of the lemma
    fn lemma(&self, lemma: &TNode, id: InferenceId, p: Option<LemmaProperty>) {
        self.trustedLemma(&TrustNode::mkTrustLemma(&lemma.into(), None), id, p);
    }

    /// If a decision is made on n that is not requested from a theory, it must be
    /// in the phase specified. Note that this is enforced *globally*, i.e., it is
    /// completely context-INdependent.  If you ever preferPhase() on a literal,
    /// it is phase-locked forever and ever.  If it is to ever have the
    /// other phase as its assignment, it will be because it has been
    /// propagated that way (or it's a unit, at decision level 0).
    ///
    /// @param n - a theory atom with a SAT literal assigned; must have
    /// been pre-registered
    /// @param phase - the phase to decide on n
    fn preferPhase(&self, n: &TNode, phase: bool) {
        let d = self.OutputChannel_data();
        d.d_statistics.preferPhase.inc();
        let engine = d.engine();
        if engine.base.isOutputOn(OutputTag::THEORY_EVENTS) {
            let out = engine.base.output(OutputTag::THEORY_EVENTS);
            let out = &mut *out.borrow_mut();
            stream!(
                out,
                "(phase ",
                engine.base.context().getLevel(),
                " ",
                n,
                " ",
                if phase { "true" } else { "false" },
                ")",
                endl
            );
        }
        engine.getPropEngine().preferPhase(n, phase);
    }

    /// Notification from a theory that it realizes it is model unsound at
    /// this SAT context level.  If SAT is later determined by the
    /// TheoryEngine, it should actually return an UNKNOWN result.
    fn setModelUnsound(&self, id: IncompleteId) {
        let d = self.OutputChannel_data();
        d.engine().setModelUnsound_theory(d.d_theory, id);
    }

    /// Notification from a theory that it realizes it is refutation unsound at
    /// this user context level.  If UNSAT is later determined by the
    /// TheoryEngine, it should actually return an UNKNOWN result.
    fn setRefutationUnsound(&self, id: IncompleteId) {
        let d = self.OutputChannel_data();
        d.engine().setRefutationUnsound_theory(d.d_theory, id);
    }

    /// "Spend" a "resource."  The meaning is specific to the context in
    /// which the theory is operating, and may even be ignored.  The
    /// intended meaning is that if the user has set a limit on the "units
    /// of resource" that can be expended in a search, and that limit is
    /// exceeded, then the search is terminated.  Note that the check for
    /// termination occurs in the main search loop, so while theories
    /// should call OutputChannel::spendResource() during particularly
    /// long-running operations, they cannot rely on resource() to break
    /// out of infinite or intractable computations.
    fn spendResource(&self, r: Resource) {
        self.OutputChannel_data().engine().spendResource(r);
    }

    /// Let pconf be the pair (Node conf, ProofGenerator * pfg). This method
    /// sends conf on the output channel of this class whose proof can be generated
    /// by the generator pfg. Apart from pfg, the interface for this method is
    /// the same as calling OutputChannel::lemma on conf.
    fn trustedConflict(&self, pconf: &TrustNode, id: InferenceId) {
        Assert!(pconf.getKind() == TrustNodeKind::CONFLICT);
        let d = self.OutputChannel_data();
        if pconf.getGenerator().is_some() {
            d.d_statistics.trustedConflicts.inc();
        }
        d.d_statistics.conflicts.inc();
        let engine = d.engine();
        engine.d_outputChannelUsed.set(true);
        engine.conflict(pconf, id, d.d_theory);
    }

    /// Let plem be the pair (Node lem, ProofGenerator * pfg).
    /// Send lem on the output channel of this class whose proof can be generated
    /// by the generator pfg. Apart from pfg, the interface for this method is
    /// the same as calling OutputChannel::lemma on lem.
    fn trustedLemma(&self, plem: &TrustNode, id: InferenceId, p: Option<LemmaProperty>) {
        let p = p.unwrap_or(LemmaProperty::NONE);
        Assert!(plem.getKind() == TrustNodeKind::LEMMA);
        let d = self.OutputChannel_data();
        if plem.getGenerator().is_some() {
            d.d_statistics.trustedLemmas.inc();
        }
        d.d_statistics.lemmas.inc();
        let engine = d.engine();
        engine.d_outputChannelUsed.set(true);
        if isLemmaPropertySendAtoms(p) {
            engine.ensureLemmaAtoms(&TNode::from(&plem.getNode()), d.d_theory);
        }
        // now, call the normal interface for lemma
        engine.lemma(plem, id, p, Some(d.d_theory));
    }

    /// Mark used. Called when we wish to mark that the output channel is used,
    /// for example, if we wish to manually call check again, even if no lemmas
    /// are sent. Note that theory engine determines whether to recheck
    /// (TheoryEngine::needsCheck) if lemmas were sent or if the output channel
    /// is marked as used.
    fn markUsed(&self) {
        self.OutputChannel_data()
            .engine()
            .d_outputChannelUsed
            .set(true);
    }

    /// Get the theory identifier
    fn getId(&self) -> TheoryId {
        self.OutputChannel_data().d_theory
    }
}

/// Statistics for a particular theory.
pub struct Statistics {
    /// Number of calls to conflict, propagate, lemma, preferPhase
    pub conflicts: IntStat,
    pub propagations: IntStat,
    pub lemmas: IntStat,
    pub preferPhase: IntStat,
    pub trustedConflicts: IntStat,
    pub trustedLemmas: IntStat,
}

impl Statistics {
    pub fn new(sr: &StatisticsRegistry, statPrefix: &str) -> Self {
        Self {
            conflicts: sr.registerInt(&format!("{statPrefix}conflicts"), None),
            propagations: sr.registerInt(&format!("{statPrefix}propagations"), None),
            lemmas: sr.registerInt(&format!("{statPrefix}lemmas"), None),
            preferPhase: sr.registerInt(&format!("{statPrefix}preferPhase"), None),
            trustedConflicts: sr.registerInt(&format!("{statPrefix}trustedConflicts"), None),
            trustedLemmas: sr.registerInt(&format!("{statPrefix}trustedLemmas"), None),
        }
    }
}

/// The members of OutputChannel, and the objects of the class itself.
pub struct OutputChannel_data {
    /// The theory engine we're communicating with.
    pub(crate) d_engine: Weak<TheoryEngine>,
    /// The statistics of the theory interractions.
    pub(crate) d_statistics: Statistics,
    /// The theory owning this channel.
    pub(crate) d_theory: TheoryId,
}

impl OutputChannel_data {
    /// Constructor for use by theory
    pub fn new(sr: &StatisticsRegistry, engine: &Rc<TheoryEngine>, theory: TheoryId) -> Self {
        Self {
            d_engine: Rc::downgrade(engine),
            d_statistics: Statistics::new(sr, &getStatsPrefix(theory)),
            d_theory: theory,
        }
    }

    /// Constructor for use by non-theory
    pub fn new_name(
        sr: &StatisticsRegistry,
        engine: &Rc<TheoryEngine>,
        name: &str,
        id: Option<usize>,
    ) -> Self {
        Self {
            d_engine: Rc::downgrade(engine),
            d_statistics: Statistics::new(sr, &format!("{name}::")),
            d_theory: TheoryId(THEORY_NONE.0 + id.unwrap_or(0) as u32),
        }
    }

    fn engine(&self) -> Rc<TheoryEngine> {
        self.d_engine.get()
    }
}

impl OutputChannel for OutputChannel_data {
    fn OutputChannel_data(&self) -> &OutputChannel_data {
        self
    }
}
