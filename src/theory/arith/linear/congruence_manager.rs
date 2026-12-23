//! Port of src/theory/arith/linear/congruence_manager.{h,cpp}.
//!
//! The manager keeps the constraint database and the variables of the
//! TheoryArithPrivate that owns it, and the equality engine, as `Weak`s
//! (docs/porting.md, "Mutual references"). Its two proof generators, which
//! cvc5 builds whatever the options, are built only when there is a proof
//! node manager, which eikon's EagerProofGenerator needs; cvc5 uses them
//! only when proofs are enabled. The three `pushBack` overloads are one,
//! whose further nodes are `Option`s; the second `watchedVariableIsZero` and
//! `equalsConstant` are `_pair`.
//!
//! Left out: `watchedVariableCannotBeZero(ConstraintCP, ConstraintCP)`,
//! which is declared and never defined (docs/cvc5-changes.md, "Code that
//! nothing reaches"), and the destructor, which does nothing.

use std::cell::RefCell;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::context::cdhashmap::CDHashMap;
use crate::context::cdlist::CDList;
use crate::context::cdmaybe::CDRaised;
use crate::context::cdtrail_queue::CDTrailQueue;
use crate::expr::node::{Node, TNode};
use crate::expr::node_builder::NodeBuilder;
use crate::expr::node_manager::NodeManager;
use crate::expr::term_context::TermContext;
use crate::proof::conv_proof_generator::{TConvCachePolicy, TConvPolicy, TConvProofGenerator};
use crate::proof::eager_proof_generator::EagerProofGenerator;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node::Pf;
use crate::proof::proof_node_manager::ProofNodeManager;
use crate::proof::trust_node::{TrustNode, TrustNodeKind};
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::arith::arith_poly_norm::PolyNorm;
use crate::theory::arith::arith_proof_utilities::{ensurePredTransform, getMacroSumUbCoeff};
use crate::theory::arith::arith_subs::{ArithSubs, ArithSubsTermContext};
use crate::theory::arith::arith_utilities::{flattenAnd_node, mkAndFromBuilder, mkSameType};
use crate::theory::arith::linear::arithvar::ArithVar;
use crate::theory::arith::linear::arithvar_node_map::ArithVarToNodeMap;
use crate::theory::arith::linear::callbacks::{
    RaiseEqualityEngineConflict, SetupLiteralCallBack, TNodeCallBack,
};
use crate::theory::arith::linear::constraint::{Constraint, ConstraintDatabase, ConstraintType};
use crate::theory::arith::linear::constraint_forward::{ConstraintCP, ConstraintP, NullConstraint};
use crate::theory::arith::linear::partial_model::ArithVariables;
use crate::theory::uf::equality_engine::EqualityEngine;
use crate::theory::uf::proof_equality_engine::ProofEqEngine;
use crate::util::dense_map::DenseSet;
use crate::util::rational::Rational;
use crate::util::statistics_stats::IntStat;
use crate::{AlwaysAssert, Assert, Kind, ProofRule};

/// eikon: a proof that cvc5 would dereference, which must not be null.
fn nonNull(pf: Option<Pf>) -> Pf {
    pf.expect("a null proof dereferenced")
}

fn andComponents(nm: &NodeManager, an: &TNode) -> Vec<Node> {
    if *an == nm.mkConst(&true) {
        Vec::new()
    } else if an.getKind() != Kind::AND {
        vec![Node::from(an)]
    } else {
        an.begin().map(Node::from).collect()
    }
}

struct Statistics {
    d_watchedVariables: IntStat,
    d_watchedVariableIsZero: IntStat,
    d_watchedVariableIsNotZero: IntStat,
    d_equalsConstantCalls: IntStat,
    d_propagations: IntStat,
    d_propagateConstraints: IntStat,
    d_conflicts: IntStat,
}

impl Statistics {
    fn new(sr: &crate::util::statistics_registry::StatisticsRegistry) -> Statistics {
        Statistics {
            d_watchedVariables: sr.registerInt("theory::arith::congruence::watchedVariables", None),
            d_watchedVariableIsZero: sr
                .registerInt("theory::arith::congruence::watchedVariableIsZero", None),
            d_watchedVariableIsNotZero: sr
                .registerInt("theory::arith::congruence::watchedVariableIsNotZero", None),
            d_equalsConstantCalls: sr
                .registerInt("theory::arith::congruence::equalsConstantCalls", None),
            d_propagations: sr.registerInt("theory::arith::congruence::propagations", None),
            d_propagateConstraints: sr
                .registerInt("theory::arith::congruence::propagateConstraints", None),
            d_conflicts: sr.registerInt("theory::arith::congruence::conflicts", None),
        }
    }
}

/// This maps the node a theory engine will request on an explain call to
/// to its corresponding PropUnit.
/// This is node is potentially both the propagation or
/// rewrite(propagation).
type ExplainMap = CDHashMap<Node, usize>;

pub struct ArithCongruenceManager {
    base: EnvObj,

    d_inConflict: CDRaised,
    d_raiseConflict: RaiseEqualityEngineConflict,

    /// The set of ArithVars equivalent to a pair of terms.
    /// If this is 0 or cannot be 0, this can be signalled.
    /// The pair of terms for the congruence is stored in watched equalities.
    d_watchedVariables: RefCell<DenseSet>,
    /// d_watchedVariables |-> (= x y)
    d_watchedEqualities: RefCell<ArithVarToNodeMap>,

    d_keepAlive: CDList<Node>,

    /// Store the propagations.
    d_propagatations: CDTrailQueue<Node>,

    d_explanationMap: ExplainMap,

    d_constraintDatabase: Weak<ConstraintDatabase>,
    d_setupLiteral: SetupLiteralCallBack,

    d_avariables: Weak<ArithVariables>,

    /// The equality engine being used by this class
    d_ee: RefCell<Option<Weak<EqualityEngine>>>,
    /// proof manager
    d_pnm: Option<Weak<ProofNodeManager>>,
    /// A proof generator for storing proofs of facts that are asserted to the
    /// EQ engine. Note that these proofs **are not closed**; they may contain
    /// literals from the explanation of their fact as unclosed assumptions.
    /// This makes these proofs SAT-context depdent.
    ///
    /// This is why this generator is separate from the TheoryArithPrivate
    /// generator, which stores closed proofs.
    d_pfGenEe: Option<Rc<EagerProofGenerator>>,
    /// A proof generator for TrustNodes sent to TheoryArithPrivate.
    ///
    /// When TheoryArithPrivate requests an explanation from
    /// ArithCongruenceManager, it can request a TrustNode for that
    /// explanation. This proof generator is the one used in that TrustNode:
    /// it stores the (closed) proofs of implications proved by the
    /// ArithCongruenceManager/EqualityEngine.
    ///
    /// It is insufficient to just use the ProofGenerator from the
    /// ProofEqEngine, since sometimes the ArithCongruenceManager needs to add
    /// some arith-specific reasoning to extend the proof (e.g. rewriting the
    /// result into a normal form).
    d_pfGenExplain: Option<Rc<EagerProofGenerator>>,

    /// Pointer to the proof equality engine of TheoryArith
    d_pfee: RefCell<Option<Weak<ProofEqEngine>>>,

    d_statistics: Statistics,
}

impl ArithCongruenceManager {
    pub fn new(
        env: &Rc<Env>,
        cd: &Rc<ConstraintDatabase>,
        setup: SetupLiteralCallBack,
        avars: &Rc<ArithVariables>,
        raiseConflict: RaiseEqualityEngineConflict,
    ) -> ArithCongruenceManager {
        let base = EnvObj::new(env);
        let context = base.context();
        let userContext = base.userContext();
        let pnm = env.getProofNodeManager();
        ArithCongruenceManager {
            d_inConflict: CDRaised::new(&context),
            d_raiseConflict: raiseConflict,
            d_watchedVariables: RefCell::new(DenseSet::default()),
            d_watchedEqualities: RefCell::new(ArithVarToNodeMap::default()),
            d_keepAlive: CDList::new(&context, None, None),
            d_propagatations: CDTrailQueue::new(&context),
            d_explanationMap: CDHashMap::new(&context),
            d_constraintDatabase: Rc::downgrade(cd),
            d_setupLiteral: setup,
            d_avariables: Rc::downgrade(avars),
            d_ee: RefCell::new(None),
            d_pnm: if env.isTheoryProofProducing() {
                pnm.as_ref().map(Rc::downgrade)
            } else {
                None
            },
            // Construct d_pfGenEe with the SAT context, since its proof
            // include unclosed assumptions of theory literals.
            d_pfGenEe: pnm.as_ref().map(|pnm| {
                Rc::new(EagerProofGenerator::new(
                    pnm,
                    Some(&context),
                    "ArithCongruenceManager::pfGenEe",
                ))
            }),
            // Construct d_pfGenEe with the USER context, since its proofs are
            // closed.
            d_pfGenExplain: pnm.as_ref().map(|pnm| {
                Rc::new(EagerProofGenerator::new(
                    pnm,
                    Some(&userContext),
                    "ArithCongruenceManager::pfGenExplain",
                ))
            }),
            d_pfee: RefCell::new(None),
            d_statistics: Statistics::new(&base.statisticsRegistry()),
            base,
        }
    }

    /// eikon: `d_pnm`, followed.
    fn pnm(&self) -> Rc<ProofNodeManager> {
        self.d_pnm.as_ref().expect("proofs are not enabled").get()
    }

    /// eikon: `d_ee`, followed.
    fn ee(&self) -> Rc<EqualityEngine> {
        self.d_ee
            .borrow()
            .as_ref()
            .expect("no equality engine")
            .get()
    }

    /// eikon: `d_pfee`, followed.
    fn pfee(&self) -> Rc<ProofEqEngine> {
        self.d_pfee
            .borrow()
            .as_ref()
            .expect("no proof equality engine")
            .get()
    }

    //--------------------------------- initialization
    /// Finish initialize. This class is instructed by TheoryArithPrivate to
    /// use the equality engine ee.
    pub fn finishInit(&self, ee: &Rc<EqualityEngine>) {
        // otherwise, we use the official one
        *self.d_ee.borrow_mut() = Some(Rc::downgrade(ee));
        // the congruence kinds are already set up
        // the proof equality engine is the one from the equality engine
        let pfee = ee.getProofEqualityEngine();
        // have proof equality engine only if proofs are enabled
        Assert!(self.isProofEnabled() == pfee.is_some());
        *self.d_pfee.borrow_mut() = pfee.as_ref().map(Rc::downgrade);
    }
    //--------------------------------- end initialization

    /// Raise a conflict node `conflict` to the theory of arithmetic.
    ///
    /// When proofs are enabled, a (closed) proof of the conflict should be
    /// provided.
    fn raiseConflict(&self, conflict: &Node, pf: Option<Pf>) {
        Assert!(!self.inConflict());
        self.d_inConflict.raise();
        self.d_raiseConflict.raiseEEConflict(conflict, pf);
    }

    pub fn inConflict(&self) -> bool {
        self.d_inConflict.isRaised()
    }

    pub fn hasMorePropagations(&self) -> bool {
        !self.d_propagatations.empty()
    }

    pub fn getNextPropagation(&self) -> Node {
        Assert!(self.hasMorePropagations());
        let prop = self.d_propagatations.front().clone();
        self.d_propagatations.dequeue();
        prop
    }

    pub fn canExplain(&self, n: &TNode) -> bool {
        self.d_explanationMap.find(&Node::from(n)).is_some()
    }

    fn externalToInternal(&self, n: &TNode) -> Node {
        Assert!(self.canExplain(n));
        let pos = *self.d_explanationMap.find(&Node::from(n)).unwrap().get();
        self.d_propagatations.index(pos).clone()
    }

    /// The overloads `pushBack(n)`, `pushBack(n, r)` and `pushBack(n, r, w)`.
    fn pushBack(&self, n: &TNode, r: Option<&TNode>, w: Option<&TNode>) {
        let size = self.d_propagatations.size();
        if let Some(w) = w {
            self.d_explanationMap.insert(&Node::from(w), &size);
        }
        if let Some(r) = r {
            self.d_explanationMap.insert(&Node::from(r), &size);
        }
        self.d_explanationMap.insert(&Node::from(n), &size);
        self.d_propagatations.enqueue(&Node::from(n));

        self.d_statistics.d_propagations.inc();
    }

    /// Add n as an additional node that is explained by the most recent
    /// propagation that was pushed back. This is used for nodes that we may
    /// propagate but that are not the propagation itself, nor its rewritten
    /// form.
    fn pushBackAlias(&self, n: &TNode) {
        Assert!(self.d_propagatations.size() > 0);
        self.d_explanationMap
            .insert(&Node::from(n), &(self.d_propagatations.size() - 1));
    }

    /// Assert a conjunction from lb and ub.
    pub fn watchedVariableIsZero_pair(&self, lb: &ConstraintCP, ub: &ConstraintCP) {
        let lbc = lb.get();
        let ubc = ub.get();
        Assert!(lbc.isLowerBound());
        Assert!(ubc.isUpperBound());
        Assert!(lbc.getVariable() == ubc.getVariable());
        Assert!(lbc.getValue().sgn() == 0);
        Assert!(ubc.getValue().sgn() == 0);

        self.d_statistics.d_watchedVariableIsZero.inc();

        let s = lbc.getVariable();
        let eq = self.d_watchedEqualities.borrow()[s].clone();
        let eqC = self.d_constraintDatabase.get().getConstraint(
            s,
            ConstraintType::Equality,
            lbc.getValue(),
        );
        let nm = self.base.nodeManager();
        let mut reasonBuilder = NodeBuilder::new(&nm, Some(Kind::AND));
        let pfLb = lbc.externalExplainByAssertions(&mut reasonBuilder);
        let pfUb = ubc.externalExplainByAssertions(&mut reasonBuilder);
        let reason = mkAndFromBuilder(&nm, &mut reasonBuilder);
        let mut pf: Option<Pf> = None;
        if self.isProofEnabled() {
            let pnm = self.pnm();
            pf = pnm.mkNode(
                ProofRule::ARITH_TRICHOTOMY,
                &[nonNull(pfLb), nonNull(pfUb)],
                &[],
                &eqC.get().getProofLiteral(),
            );
            pf = ensurePredTransform(&pnm, &nonNull(pf), &eq);
        }

        self.d_keepAlive.push_back(&reason);
        self.assertionToEqualityEngine(true, s, &TNode::from(&reason), pf);
    }

    /// Assert an equality.
    pub fn watchedVariableIsZero(&self, eq: &ConstraintCP) {
        let eqc = eq.get();
        Assert!(eqc.isEquality());
        Assert!(eqc.getValue().sgn() == 0);

        self.d_statistics.d_watchedVariableIsZero.inc();

        let s = eqc.getVariable();

        // Explain for conflict is correct as these proofs are generated
        // and stored eagerly
        // These will be safe for propagation later as well
        let nm = self.base.nodeManager();
        let mut nb = NodeBuilder::new(&nm, Some(Kind::AND));
        // An open proof of eq from literals now in reason.
        let mut pf = eqc.externalExplainByAssertions(&mut nb);
        if self.isProofEnabled() {
            let watched = self.d_watchedEqualities.borrow()[s].clone();
            pf = ensurePredTransform(&self.pnm(), &nonNull(pf), &watched);
        }
        let reason = mkAndFromBuilder(&nm, &mut nb);

        self.d_keepAlive.push_back(&reason);
        self.assertionToEqualityEngine(true, s, &TNode::from(&reason), pf);
    }

    /// Assert that the value cannot be zero.
    pub fn watchedVariableCannotBeZero(&self, c: &ConstraintCP) {
        self.d_statistics.d_watchedVariableIsNotZero.inc();

        let cc = c.get();
        let s = cc.getVariable();
        let disEq = self.d_watchedEqualities.borrow()[s].negate();

        // Explain for conflict is correct as these proofs are generated and
        // stored eagerly These will be safe for propagation later as well
        let nm = self.base.nodeManager();
        let mut nb = NodeBuilder::new(&nm, Some(Kind::AND));
        // An open proof of eq from literals now in reason.
        let mut pf = cc.externalExplainByAssertions(&mut nb);
        let reason = mkAndFromBuilder(&nm, &mut nb);
        if self.isProofEnabled() {
            let pnm = self.pnm();
            if cc.getType() == ConstraintType::Disequality {
                // Note that the literal of c may differ from the negation of
                // the watched equality, since multiple atoms may correspond
                // to the same constraint, e.g. (= x 0) and
                // (= (to_real x) 0.0). This is accounted for by the call
                // below.
                // We have to prove equivalence to the watched disequality.
                pf = ensurePredTransform(&pnm, &nonNull(pf), &disEq);
            } else {
                // Four cases:
                //   c has form x_i = d, d > 0     => multiply c by -1 in Farkas proof
                //   c has form x_i = d, d > 0     => multiply c by 1 in Farkas proof
                //   c has form x_i <= d, d < 0     => multiply c by 1 in Farkas proof
                //   c has form x_i >= d, d > 0     => multiply c by -1 in Farkas proof
                let scaleCNegatively = cc.getType() == ConstraintType::LowerBound
                    || (cc.getType() == ConstraintType::Equality && cc.getValue().sgn() > 0);
                let cSign = if scaleCNegatively { -1 } else { 1 };
                let isZero = self.d_watchedEqualities.borrow()[s].clone();
                let isZeroPf = pnm.mkAssume(&isZero);
                let pfs = vec![isZeroPf, nonNull(pf)];
                // Trick for getting correct, opposing signs.
                let coeff = vec![
                    nm.mkConstInt(&Rational::from(-cSign)),
                    nm.mkConstInt(&Rational::from(cSign)),
                ];
                let coeffUse = getMacroSumUbCoeff(&nm, &pfs, &coeff);
                let sumPf = nonNull(pnm.mkNode(
                    ProofRule::MACRO_ARITH_SCALE_SUM_UB,
                    &pfs,
                    &coeffUse,
                    &Node::null(),
                ));
                let fn_ = nm.mkConst(&false);
                let botPf = nonNull(ensurePredTransform(&pnm, &sumPf, &fn_));
                let mut assumption = vec![isZero];
                pf = pnm.mkScope(&botPf, &mut assumption, false, false, &Node::null());
            }
            Assert!(nonNull(pf.clone()).getResult() == disEq);
        }
        self.d_keepAlive.push_back(&reason);
        self.assertionToEqualityEngine(false, s, &TNode::from(&reason), pf);
    }

    /// Propagate. Called when the equality engine has inferred literal x.
    pub fn propagate(&self, x: &TNode) -> bool {
        if self.inConflict() {
            return true;
        }

        let rewritten = self.base.rewrite(x);

        // Need to still propagate this!
        if rewritten.getKind() == Kind::CONST_BOOLEAN {
            self.pushBack(x, None, None);

            if *rewritten.getConst::<bool>() {
                return true;
            } else {
                // x rewrites to false.
                self.d_statistics.d_conflicts.inc();
                let trn = self.explainInternal(x);
                let conf = flattenAnd_node(&trn.getNode());
                if self.isProofEnabled() {
                    let pf = trn
                        .getGenerator()
                        .expect("a trust node without a generator")
                        .getProofFor(&trn.getProven());
                    let confPf = ensurePredTransform(&self.pnm(), &nonNull(pf), &conf.negate());
                    self.raiseConflict(&conf, confPf);
                } else {
                    self.raiseConflict(&conf, None);
                }
                return false;
            }
        }

        Assert!(rewritten.getKind() != Kind::CONST_BOOLEAN);

        let cdb = self.d_constraintDatabase.get();
        let mut c: ConstraintP = cdb.lookup(&rewritten);
        if c == NullConstraint {
            // using setup as there may not be a corresponding congruence
            // literal yet
            self.d_setupLiteral.call(&rewritten);
            c = cdb.lookup(&rewritten);
            Assert!(c != NullConstraint);
        }
        let cc = c.get();

        if cc.negationHasProof() {
            let texpC = self.explainInternal(x);
            let expC = texpC.getNode();
            let negC: ConstraintCP = cc.getNegation();
            let nm = self.base.nodeManager();
            let neg = Constraint::externalExplainByAssertions_vec(&nm, &vec![negC]);
            let conf = expC.andNode(&neg);
            let finalPf = flattenAnd_node(&conf);

            self.d_statistics.d_conflicts.inc();
            if self.isProofEnabled() {
                // we have a proof of (=> C L1) and need a proof of
                // (not (and C L2)), where L1 and L2 are contradictory literals,
                // stored in proven[1] and neg respectively below.
                let env = self.base.env();
                let pnm = env
                    .getProofNodeManager()
                    .expect("proofs without a proof node manager");
                let conj: Vec<Node> = finalPf.begin().map(Node::from).collect();
                let cdp = Rc::new(CDProof::new(&pnm, None, "CDProof", true));
                let falsen = nm.mkConst(&false);
                let finalPfNeg = finalPf.notNode();
                let pc = pnm.getChecker();
                cdp.addProof(
                    &nonNull(texpC.toProofNode()),
                    CDPOverwrite::ASSUME_ONLY,
                    false,
                );
                let proven = texpC.getProven();
                let antec = Node::from(&proven[0]);
                let mut antecc: Vec<Node> = Vec::new();
                if antec.getKind() == Kind::AND {
                    antecc.extend(antec.begin().map(Node::from));
                    cdp.addStep(
                        &antec,
                        ProofRule::AND_INTRO,
                        &antecc,
                        &[],
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                } else {
                    antecc.push(antec.clone());
                }
                let proven1 = Node::from(&proven[1]);
                cdp.addStep(
                    &proven1,
                    ProofRule::MODUS_PONENS,
                    &[antec.clone(), proven.clone()],
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                let mut pf: Option<Pf> = None;
                let mut success = false;
                for i in 0..2 {
                    let lit1 = if i == 0 { neg.clone() } else { proven1.clone() };
                    let lit2 = if i == 0 { proven1.clone() } else { neg.clone() };
                    let mut rx = Rational::default();
                    let mut ry = Rational::default();
                    // We are robust to cases where proven[1] and neg[0] are
                    // equivalent via arith poly norm here, where in most cases neg[0]
                    // is proven[1]
                    if lit1.getKind() == Kind::NOT
                        && PolyNorm::isArithPolyNormRel(&lit2, &lit1[0], &mut rx, &mut ry)
                    {
                        let lit10 = Node::from(&lit1[0]);
                        if CDProof::isSame(&lit10, &lit2) {
                            // If lit1[0] and lit2 are symmetric equalities, we
                            // must use SYMM. Since cdp treats symmetric
                            // equalities as the same fact, deriving lit1[0]
                            // from lit2 by EQ_RESOLVE would lead cdp to prove
                            // lit2 by SYMM of lit1[0] when lit2 is an
                            // assumption, which is cyclic.
                            if lit10 != lit2 {
                                cdp.addStep(
                                    &lit10,
                                    ProofRule::SYMM,
                                    std::slice::from_ref(&lit2),
                                    &[],
                                    false,
                                    CDPOverwrite::ASSUME_ONLY,
                                );
                            }
                        } else {
                            let eqa = lit2.eqNode(&lit10);
                            let premise =
                                PolyNorm::getArithPolyNormRelPremise(&lit2, &lit10, &rx, &ry);
                            cdp.addStep(
                                &premise,
                                ProofRule::ARITH_POLY_NORM,
                                &[],
                                std::slice::from_ref(&premise),
                                false,
                                CDPOverwrite::ASSUME_ONLY,
                            );
                            cdp.addStep(
                                &eqa,
                                ProofRule::ARITH_POLY_NORM_REL,
                                std::slice::from_ref(&premise),
                                std::slice::from_ref(&eqa),
                                false,
                                CDPOverwrite::ASSUME_ONLY,
                            );
                            cdp.addStep(
                                &lit10,
                                ProofRule::EQ_RESOLVE,
                                &[lit2.clone(), eqa.clone()],
                                &[],
                                false,
                                CDPOverwrite::ASSUME_ONLY,
                            );
                        }
                        // L1 and L2 are negation of one another, just use CONTRA
                        cdp.addStep(
                            &falsen,
                            ProofRule::CONTRA,
                            &[lit10, lit1.clone()],
                            &[],
                            false,
                            CDPOverwrite::ASSUME_ONLY,
                        );
                        success = true;
                        break;
                    }
                }
                if !success && proven1.getKind() == Kind::NOT && proven1[0].getKind() == Kind::EQUAL
                {
                    // The equality engine proved a disequality while arithmetic
                    // proved bounds implying the corresponding equality.
                    let peq = Node::from(&proven1[0]);
                    let mut triEq = peq.clone();
                    if triEq[0].isConst() && !triEq[1].isConst() {
                        triEq = triEq[1].eqNode(&triEq[0]);
                    }
                    if triEq[0].getKind() == Kind::TO_REAL
                        && triEq[1].isConst()
                        && triEq[1].getConst::<Rational>().isIntegral()
                    {
                        let ic = nm.mkConstInt(&triEq[1].getConst::<Rational>());
                        triEq = triEq[0][0].eqNode(&ic);
                    } else if triEq[1].getKind() == Kind::TO_REAL
                        && triEq[0].isConst()
                        && triEq[0].getConst::<Rational>().isIntegral()
                    {
                        let ic = nm.mkConstInt(&triEq[0].getConst::<Rational>());
                        triEq = triEq[1][0].eqNode(&ic);
                    }
                    let t0 = triEq[0].getType(None);
                    let t1 = triEq[1].getType(None);
                    if t0.isRealOrInt() && t1.isRealOrInt() && t0 == t1 {
                        let negc = andComponents(&nm, &TNode::from(&neg));
                        let mut triChildren: Vec<Node> = Vec::new();
                        let targets = vec![
                            nm.mkNode(Kind::GEQ, (&triEq[0], &triEq[1])),
                            nm.mkNode(Kind::LEQ, (&triEq[0], &triEq[1])),
                        ];
                        for target in &targets {
                            let mut source = Node::null();
                            for nc in &negc {
                                if nc == target {
                                    source = nc.clone();
                                    break;
                                }
                                let res = pc.checkDebug(
                                    ProofRule::MACRO_SR_PRED_TRANSFORM,
                                    std::slice::from_ref(nc),
                                    std::slice::from_ref(target),
                                    target,
                                );
                                if !res.isNull() {
                                    source = nc.clone();
                                    break;
                                }
                            }
                            if source.isNull() {
                                triChildren.clear();
                                break;
                            }
                            if source != *target {
                                cdp.addStep(
                                    target,
                                    ProofRule::MACRO_SR_PRED_TRANSFORM,
                                    &[source],
                                    std::slice::from_ref(target),
                                    false,
                                    CDPOverwrite::ASSUME_ONLY,
                                );
                            }
                            triChildren.push(target.clone());
                        }
                        if triChildren.len() == 2 {
                            cdp.addStep(
                                &triEq,
                                ProofRule::ARITH_TRICHOTOMY,
                                &triChildren,
                                &[],
                                false,
                                CDPOverwrite::ASSUME_ONLY,
                            );
                            if triEq != peq {
                                let res = pc.checkDebug(
                                    ProofRule::MACRO_SR_PRED_TRANSFORM,
                                    std::slice::from_ref(&triEq),
                                    std::slice::from_ref(&peq),
                                    &peq,
                                );
                                if !res.isNull() {
                                    cdp.addStep(
                                        &peq,
                                        ProofRule::MACRO_SR_PRED_TRANSFORM,
                                        std::slice::from_ref(&triEq),
                                        std::slice::from_ref(&peq),
                                        false,
                                        CDPOverwrite::ASSUME_ONLY,
                                    );
                                }
                            }
                            if triEq == peq || cdp.hasStep(&peq) {
                                cdp.addStep(
                                    &falsen,
                                    ProofRule::CONTRA,
                                    &[peq.clone(), proven1.clone()],
                                    &[],
                                    false,
                                    CDPOverwrite::ASSUME_ONLY,
                                );
                                success = true;
                            }
                        }
                    }
                }
                if !success && proven1.getKind() == Kind::EQUAL {
                    // otherwise typically proven[1] is of the form (= t c) or (= c t)
                    // where neg is the (negation of) a relation involving t.
                    let mut peq = if proven1[0].isConst() {
                        proven1[1].eqNode(&proven1[0])
                    } else {
                        proven1.clone()
                    };
                    Assert!(peq.getKind() == Kind::EQUAL);
                    // Prefer the side that occurs in the contradictory literal.
                    if peq[0].getKind() == Kind::TO_REAL
                        && !peq[1].isConst()
                        && !ArithSubs::hasArithSubterm(&neg, &peq[0], Some(false))
                        && ArithSubs::hasArithSubterm(&neg, &peq[1], Some(false))
                    {
                        peq = peq[1].eqNode(&peq[0]);
                    }
                    if peq[0].getKind() == Kind::TO_REAL {
                        // if we have (= (to_real t) c) where c is a rational, we do:
                        //                     -------------------------- ARITH_POLY_NORM_REL
                        // (= (to_real t) c)   (= (= (to_real t) c) (= t c'))
                        // ------------------------------------------------- EQ_RESOLVE
                        // (= t c')
                        // where c' is integer equivalent of c.
                        Assert!(peq[1].isConst() && peq[1].getConst::<Rational>().isIntegral());
                        let ic = nm.mkConstInt(&peq[1].getConst::<Rational>());
                        let peqi = peq[0][0].eqNode(&ic);
                        let equiv = peq.eqNode(&peqi);
                        let mut cx = Rational::default();
                        let mut cy = Rational::default();
                        // Compute the coefficients relating the two sides. Note that
                        // ARITH_POLY_NORM_REL requires these to be non-zero.
                        let isPolyNorm =
                            PolyNorm::isArithPolyNormRel(&peq, &peqi, &mut cx, &mut cy);
                        Assert!(isPolyNorm, "{:?} and {:?} not poly norm", peq, peqi);
                        AlwaysAssert!(isPolyNorm);
                        let premise = PolyNorm::getArithPolyNormRelPremise(&peq, &peqi, &cx, &cy);
                        cdp.addStep(
                            &premise,
                            ProofRule::ARITH_POLY_NORM,
                            &[],
                            std::slice::from_ref(&premise),
                            false,
                            CDPOverwrite::ASSUME_ONLY,
                        );
                        cdp.addStep(
                            &equiv,
                            ProofRule::ARITH_POLY_NORM_REL,
                            std::slice::from_ref(&premise),
                            std::slice::from_ref(&equiv),
                            false,
                            CDPOverwrite::ASSUME_ONLY,
                        );
                        cdp.addStep(
                            &peqi,
                            ProofRule::EQ_RESOLVE,
                            &[peq.clone(), equiv.clone()],
                            &[],
                            false,
                            CDPOverwrite::ASSUME_ONLY,
                        );
                        peq = peqi;
                    }
                    // We substitute t -> c within the arithmetic context of neg.
                    // In particular using an arithmetic context ensures that this
                    // rewrite should be locally handled as an ARITH_POLY_NORM step.
                    // Otherwise, we may require the full rewriter. For example:
                    // (= x f(x)) => (not (>= (+ x (* -1 f(x))) 0)) would otherwise
                    // fail if we applied at general substitution
                    // (not (>= (+ f(x) (* -1 f(f(x)))) 0)),
                    // whereas since x in f(x) is not in an arithmetic context, we want
                    // (not (>= (+ f(x) (* -1 f(x))) 0)).
                    // Furthermore note that we should not traverse non-linear
                    // multiplication here, as this inference was inferred via linear
                    // arithmetic which treats non-linear arithmetic as an
                    // abstraction.
                    let astc: Rc<dyn TermContext> = Rc::new(ArithSubsTermContext::new(Some(false)));
                    let tcnv = TConvProofGenerator::new(
                        &env,
                        None,
                        Some(TConvPolicy::FIXPOINT),
                        Some(TConvCachePolicy::NEVER),
                        Some("ArithRConsTConv"),
                        Some(&astc),
                        None,
                    );
                    let cdpg: Rc<dyn ProofGenerator> = cdp.clone();
                    tcnv.addRewriteStep(
                        &Node::from(&peq[0]),
                        &Node::from(&peq[1]),
                        Some(&cdpg),
                        None,
                        None,
                        None,
                        None,
                    );
                    let pfna = tcnv.getProofForRewriting(&neg);
                    let negr = Node::from(&pfna.getResult()[1]);
                    let res = pc.checkDebug(
                        ProofRule::MACRO_SR_PRED_TRANSFORM,
                        std::slice::from_ref(&negr),
                        std::slice::from_ref(&falsen),
                        &falsen,
                    );
                    Assert!(!res.isNull());
                    if !res.isNull() {
                        cdp.addStep(
                            &falsen,
                            ProofRule::MACRO_SR_PRED_TRANSFORM,
                            std::slice::from_ref(&negr),
                            std::slice::from_ref(&falsen),
                            false,
                            CDPOverwrite::ASSUME_ONLY,
                        );
                        success = true;
                        if negr != neg {
                            cdp.addProof(&pfna, CDPOverwrite::ASSUME_ONLY, false);
                            cdp.addStep(
                                &negr,
                                ProofRule::EQ_RESOLVE,
                                &[neg.clone(), pfna.getResult()],
                                &[],
                                false,
                                CDPOverwrite::ASSUME_ONLY,
                            );
                        }
                    }
                }
                if success {
                    cdp.addStep(
                        &finalPfNeg,
                        ProofRule::SCOPE,
                        std::slice::from_ref(&falsen),
                        &conj,
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                    pf = Some(cdp.getProofFor(&finalPfNeg));
                }
                Assert!(pf.is_some(), "Failed from {:?} {:?}", neg, proven1);
                self.raiseConflict(&finalPf, pf);
            } else {
                self.raiseConflict(&finalPf, None);
            }
            return false;
        }

        // Cases for propagation
        // C : c has a proof
        // S : x == rewritten
        // P : c can be propagated
        //
        // CSP
        // 000 : propagate x, and mark C it as being explained
        // 001 : propagate x, and propagate c after marking it as being explained
        // 01* : propagate x, mark c but do not propagate c
        // 10* : propagate x, do not mark c and do not propagate c
        // 11* : drop the constraint, do not propagate x or c

        if !cc.hasProof() && *x != rewritten {
            if cc.assertedToTheTheory() {
                self.pushBack(x, Some(&rewritten), Some(&cc.getWitness()));
            } else {
                self.pushBack(x, Some(&rewritten), None);
            }

            cc.setEqualityEngineProof();
            // Note that c is explained in terms of its literal, which may be
            // distinct from rewritten. This is the case when several atoms
            // correspond to c, in which case the first one that was set up is
            // its literal, see Constraint::setLiteral. We thus ensure that the
            // literal of c can be explained by this class as well, since
            // otherwise we would explain it (trivially) by itself, see
            // Constraint::externalExplain. This is required both when c is
            // propagated below and when c is used in the explanation of a
            // conflict or propagation.
            self.pushBackAlias(&cc.getLiteral());
            if cc.canBePropagated() && !cc.assertedToTheTheory() {
                self.d_statistics.d_propagateConstraints.inc();
                cc.propagate();
            }
        } else if !cc.hasProof() && *x == rewritten {
            if cc.assertedToTheTheory() {
                self.pushBack(x, Some(&cc.getWitness()), None);
            } else {
                self.pushBack(x, None, None);
            }
            cc.setEqualityEngineProof();
            // As above, the literal of c may be distinct from x.
            self.pushBackAlias(&cc.getLiteral());
        } else if cc.hasProof() && *x != rewritten {
            self.pushBack(x, None, None);
        } else {
            Assert!(cc.hasProof() && *x == rewritten);
        }
        true
    }

    /// Determine an explaination for `internal`. That is a conjunction of
    /// theory literals which imply `internal`.
    ///
    /// The TrustNode here is a trusted propagation.
    fn explainInternal(&self, internal: &TNode) -> TrustNode {
        if self.isProofEnabled() {
            return self.pfee().explain(&Node::from(internal));
        }
        // otherwise, explain without proof generator
        let exp = self.ee().mkExplainLit(internal);
        TrustNode::mkTrustPropExp(&Node::from(internal), &exp, None)
    }

    /// Return the trust node for the explanation of literal. The returned
    /// trust node is generated by the proof equality engine of this class.
    pub fn explain(&self, external: &TNode) -> TrustNode {
        let internal = self.externalToInternal(external);
        let trn = self.explainInternal(&TNode::from(&internal));
        if self.isProofEnabled() && trn.getProven()[1] != *external {
            Assert!(trn.getKind() == TrustNodeKind::PROP_EXP);
            Assert!(trn.getProven().getKind() == Kind::IMPLIES);
            Assert!(trn.getGenerator().is_some());
            let pnm = self.pnm();
            let nm = self.base.nodeManager();
            let mut assumptionPfs: Vec<Pf> = Vec::new();
            let mut assumptions = andComponents(&nm, &TNode::from(&trn.getNode()));
            assumptionPfs.push(nonNull(trn.toProofNode()));
            for a in &assumptions {
                assumptionPfs.push(nonNull(pnm.mkNode(
                    ProofRule::TRUE_INTRO,
                    &[pnm.mkAssume(a)],
                    &[],
                    &Node::null(),
                )));
            }
            // uses substitution to true, which proves the internal form of
            // the fact
            let internalp = Node::from(&trn.getProven()[1]);
            let litPf = nonNull(pnm.mkNode(
                ProofRule::MACRO_SR_PRED_TRANSFORM,
                &assumptionPfs,
                std::slice::from_ref(&internalp),
                &internalp,
            ));
            // The internal and external forms may differ by more than
            // rewriting, e.g. when external is an equality that is not in
            // normal form, since the rewriter does not normalize equalities,
            // see rewriter::normalizeEquality. We thus relate the two by
            // polynomial normalization if necessary.
            let external = Node::from(external);
            let litPf = nonNull(ensurePredTransform(&pnm, &litPf, &external));
            let extPf = pnm.mkScope(&litPf, &mut assumptions, true, false, &Node::null());
            return self.d_pfGenExplain.as_ref().unwrap().mkTrustedPropagation(
                &external,
                &trn.getNode(),
                extPf.as_ref(),
            );
        }
        trn
    }

    pub fn addWatchedPair(&self, s: ArithVar, x: &TNode, y: &TNode) {
        Assert!(!self.isWatchedVariable(s));

        self.d_statistics.d_watchedVariables.inc();

        self.d_watchedVariables.borrow_mut().add(s);
        // must ensure types are correct, thus, add TO_REAL if necessary here
        let p = mkSameType(&Node::from(x), &Node::from(y));
        let eq = p.0.eqNode(&p.1);
        self.d_watchedEqualities.borrow_mut().set(s, &eq);
    }

    pub fn isWatchedVariable(&self, s: ArithVar) -> bool {
        self.d_watchedVariables.borrow().isMember(s)
    }

    /// Assert this literal to the eq engine. Common functionality for
    ///   * assertionToEqualityEngine(..)
    ///   * equalsConstant(c)
    ///   * equalsConstant(lb, ub)
    ///
    /// If proof is off, then just asserts.
    fn assertLitToEqualityEngine(&self, lit: &Node, reason: &TNode, pf: Option<Pf>) {
        let isEquality = lit.getKind() != Kind::NOT;
        let eq = if isEquality {
            lit.clone()
        } else {
            Node::from(&lit[0])
        };
        Assert!(eq.getKind() == Kind::EQUAL);

        if self.isProofEnabled() {
            if CDProof::isSame(lit, reason) {
                // The equality engine doesn't ref-count for us...
                self.d_keepAlive.push_back(&eq);
                self.d_keepAlive.push_back(&Node::from(reason));
                self.ee().assertEquality(&eq, isEquality, reason);
            } else if self.hasProofFor(lit) {
                // Skipping b/c already done
            } else {
                self.setProofFor(lit, &nonNull(pf));
                // The proof equality engine *does* ref-count for us...
                let pg: Rc<dyn ProofGenerator> = self.d_pfGenEe.as_ref().unwrap().clone();
                self.pfee()
                    .assertFact_generator(lit, &Node::from(reason), &pg);
            }
        } else {
            // The equality engine doesn't ref-count for us...
            self.d_keepAlive.push_back(&eq);
            self.d_keepAlive.push_back(&Node::from(reason));
            self.ee().assertEquality(&eq, isEquality, reason);
        }
    }

    /// This sends a shared term to the uninterpreted equality engine.
    fn assertionToEqualityEngine(
        &self,
        isEquality: bool,
        s: ArithVar,
        reason: &TNode,
        pf: Option<Pf>,
    ) {
        Assert!(self.isWatchedVariable(s));

        let eq = self.d_watchedEqualities.borrow()[s].clone();
        Assert!(eq.getKind() == Kind::EQUAL);

        let lit = if isEquality { eq } else { eq.notNode() };
        self.assertLitToEqualityEngine(&lit, reason, pf);
    }

    /// Check for proof for this or a symmetric fact
    ///
    /// The proof submitted to this method are stored in `d_pfGenEe`, and
    /// should have closure properties consistent with the documentation for
    /// that member.
    ///
    /// @returns whether this or a symmetric fact has a proof.
    fn hasProofFor(&self, f: &TNode) -> bool {
        Assert!(self.isProofEnabled());
        let pfGenEe = self.d_pfGenEe.as_ref().unwrap();
        if pfGenEe.hasProofFor(&Node::from(f)) {
            return true;
        }
        let sym = CDProof::getSymmFact(f);
        Assert!(!sym.isNull());
        pfGenEe.hasProofFor(&sym)
    }

    /// Sets the proof for this fact and the symmetric one.
    ///
    /// The proof submitted to this method are stored in `d_pfGenEe`, and
    /// should have closure properties consistent with the documentation for
    /// that member.
    fn setProofFor(&self, f: &TNode, pf: &Pf) {
        Assert!(!self.hasProofFor(f));
        let pfGenEe = self.d_pfGenEe.as_ref().unwrap();
        pfGenEe.mkTrustNode(&Node::from(f), Some(pf), false);
        let symF = CDProof::getSymmFact(f);
        let symPf = nonNull(self.pnm().mkNode(
            ProofRule::SYMM,
            std::slice::from_ref(pf),
            &[],
            &Node::null(),
        ));
        pfGenEe.mkTrustNode(&symF, Some(&symPf), false);
    }

    /// Assert that the value is congruent to a constant.
    pub fn equalsConstant(&self, c: &ConstraintCP) {
        let cc = c.get();
        Assert!(cc.isEquality());

        self.d_statistics.d_equalsConstantCalls.inc();

        let x = cc.getVariable();
        let xAsNode = self.d_avariables.get().asNode(x);
        let asRational = NodeManager::mkConstRealOrInt_type(
            &xAsNode.getType(None),
            cc.getValue().getNoninfinitesimalPart(),
        );

        // No guarentee this is in normal form!
        // Note though, that it happens to be in proof normal form!
        let eq = xAsNode.eqNode(&asRational);
        self.d_keepAlive.push_back(&eq);

        let nm = self.base.nodeManager();
        let mut nb = NodeBuilder::new(&nm, Some(Kind::AND));
        let pf = cc.externalExplainByAssertions(&mut nb);
        let reason = mkAndFromBuilder(&nm, &mut nb);
        self.d_keepAlive.push_back(&reason);

        self.assertLitToEqualityEngine(&eq, &TNode::from(&reason), pf);
    }

    /// The overload `equalsConstant(ConstraintCP lb, ConstraintCP ub)`.
    pub fn equalsConstant_pair(&self, lb: &ConstraintCP, ub: &ConstraintCP) {
        let lbc = lb.get();
        let ubc = ub.get();
        Assert!(lbc.isLowerBound());
        Assert!(ubc.isUpperBound());
        Assert!(lbc.getVariable() == ubc.getVariable());

        self.d_statistics.d_equalsConstantCalls.inc();

        let x = lbc.getVariable();
        let nm = self.base.nodeManager();
        let mut nb = NodeBuilder::new(&nm, Some(Kind::AND));
        let pfLb = lbc.externalExplainByAssertions(&mut nb);
        let pfUb = ubc.externalExplainByAssertions(&mut nb);
        let reason = mkAndFromBuilder(&nm, &mut nb);

        let xAsNode = self.d_avariables.get().asNode(x);
        let asRational = NodeManager::mkConstRealOrInt_type(
            &xAsNode.getType(None),
            lbc.getValue().getNoninfinitesimalPart(),
        );

        // No guarentee this is in normal form!
        // Note though, that it happens to be in proof normal form!
        let eq = xAsNode.eqNode(&asRational);
        let mut pf: Option<Pf> = None;
        if self.isProofEnabled() {
            pf = self.pnm().mkNode(
                ProofRule::ARITH_TRICHOTOMY,
                &[nonNull(pfLb), nonNull(pfUb)],
                &[],
                &eq,
            );
        }
        self.d_keepAlive.push_back(&eq);
        self.d_keepAlive.push_back(&reason);

        self.assertLitToEqualityEngine(&eq, &TNode::from(&reason), pf);
    }

    /// Are proofs enabled? This is true if a non-null proof manager was
    /// provided to the constructor of this class.
    fn isProofEnabled(&self) -> bool {
        self.d_pnm.is_some()
    }
}
