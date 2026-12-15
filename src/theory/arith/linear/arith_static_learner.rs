//! Port of src/theory/arith/linear/arith_static_learner.{h,cpp}.
//!
//! The learner gives itself as the proof generator of the lemmas it learns,
//! so it is shared (`Rc`), built with `Rc::new_cyclic`, and gives itself out
//! with `this()` (docs/porting.md, "Mutual references").
//!
//! Left out: `listToSet`, which nothing calls (docs/cvc5-changes.md, "Code
//! that nothing reaches").

use std::collections::{BTreeMap, HashSet};
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::context::cdhashmap::CDHashMap;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm;
use crate::expr::node_builder::NodeBuilder;
use crate::expr::node_manager::NodeManager;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node::Pf;
use crate::proof::proof_node_algorithm::getCongRule;
use crate::proof::trust_id::TrustId;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::arith::arith_proof_utilities::getMacroSumUbCoeff_premises;
use crate::theory::arith::arith_utilities::{
    isRelationOperator, negateKind, oldSimplifiedKind, reverseRelationKind,
};
use crate::theory::arith::delta_rational::DeltaRational;
use crate::util::rational::Rational;
use crate::util::statistics_registry::StatisticsRegistry;
use crate::util::statistics_stats::IntStat;
use crate::{Assert, DebugUnhandled, Kind, ProofRule, Unhandled, Unreachable};

/// Map from a node to it's minimum and maximum.
type CDNodeToMinMaxMap = CDHashMap<Node, DeltaRational>;

pub struct ArithStaticLearner {
    base: EnvObj,
    d_this: Weak<ArithStaticLearner>,

    d_minMap: CDNodeToMinMaxMap,
    d_maxMap: CDNodeToMinMaxMap,

    d_statistics: Statistics,
}

impl ArithStaticLearner {
    pub fn new(env: &Rc<Env>) -> Rc<ArithStaticLearner> {
        let base = EnvObj::new(env);
        let uc = base.userContext();
        let d_statistics = Statistics::new(&base.statisticsRegistry());
        Rc::new_cyclic(|this| ArithStaticLearner {
            d_this: this.clone(),
            d_minMap: CDHashMap::new(&uc),
            d_maxMap: CDHashMap::new(&uc),
            d_statistics,
            base,
        })
    }

    /// eikon: this learner, as a proof generator.
    fn this(&self) -> Rc<dyn ProofGenerator> {
        self.d_this.get()
    }

    pub fn staticLearning(&self, n: &TNode, learned: &mut Vec<TrustNode>) {
        let mut workList: Vec<TNode> = vec![n.clone()];
        let mut processed: HashSet<TNode> = HashSet::new();

        // Contains an underapproximation of nodes that must hold.
        let mut defTrue: HashSet<TNode> = HashSet::new();
        defTrue.insert(n.clone());

        while !workList.is_empty() {
            let n = workList.last().unwrap().clone();

            let mut unprocessedChildren = false;
            for i in &n {
                if !processed.contains(i) {
                    // unprocessed child
                    workList.push(i.clone());
                    unprocessedChildren = true;
                }
            }
            if n.getKind() == Kind::AND && defTrue.contains(&n) {
                for i in &n {
                    defTrue.insert(i.clone());
                }
            }

            if unprocessedChildren {
                continue;
            }

            workList.pop();
            // has node n been processed in the meantime ?
            if processed.contains(&n) {
                continue;
            }
            processed.insert(n.clone());

            self.process(&n, learned);
        }
    }

    pub fn addBound(&self, n: &TNode) {
        let key = Node::from(&n[0]);
        let minFind = self.d_minMap.find(&key);
        let maxFind = self.d_maxMap.find(&key);

        let constant = n[1].getConst::<Rational>().clone();
        let mut bound = DeltaRational::from(&constant);

        let k = n.getKind();
        match k {
            Kind::LT | Kind::LEQ => {
                if k == Kind::LT {
                    bound = DeltaRational::new(&constant, &Rational::from(-1));
                }
                if maxFind.is_none_or(|f| *f.get() > bound) {
                    self.d_maxMap.insert(&key, &bound);
                }
            }
            Kind::GT | Kind::GEQ => {
                if k == Kind::GT {
                    bound = DeltaRational::new(&constant, &Rational::from(1));
                }
                if minFind.is_none_or(|f| *f.get() < bound) {
                    self.d_minMap.insert(&key, &bound);
                }
            }
            _ => Unhandled!("{:?}", k),
        }
    }

    fn process(&self, n: &TNode, learned: &mut Vec<TrustNode>) {
        match n.getKind() {
            Kind::ITE => {
                if node_algorithm::hasBoundVar(n) {
                    // Unsafe with non-ground ITEs; do nothing
                    return;
                }

                if n[0].getKind() != Kind::EQUAL && isRelationOperator(n[0].getKind()) {
                    self.iteMinMax(n, learned);
                }

                let n1 = Node::from(&n[1]);
                let n2 = Node::from(&n[2]);
                if (self.d_minMap.find(&n1).is_some() && self.d_minMap.find(&n2).is_some())
                    || (self.d_maxMap.find(&n1).is_some() && self.d_maxMap.find(&n2).is_some())
                {
                    self.iteConstant(n, learned);
                }
            }
            Kind::CONST_RATIONAL | Kind::CONST_INTEGER => {
                // Mark constants as minmax
                let key = Node::from(n);
                let c = DeltaRational::from(&*n.getConst::<Rational>());
                self.d_minMap.insert(&key, &c);
                self.d_maxMap.insert(&key, &c);
            }
            _ => {
                // Do nothing
            }
        }
    }

    fn iteMinMax(&self, n: &TNode, learned: &mut Vec<TrustNode>) {
        Assert!(n.getKind() == Kind::ITE);
        Assert!(n[0].getKind() != Kind::EQUAL);
        Assert!(isRelationOperator(n[0].getKind()));

        let nm = self.base.nodeManager();

        let c = n[0].clone();
        let mut k = oldSimplifiedKind(&c);
        let mut t = n[1].clone();
        let mut e = n[2].clone();
        let cleft = if c.getKind() == Kind::NOT {
            c[0][0].clone()
        } else {
            c[0].clone()
        };
        let cright = if c.getKind() == Kind::NOT {
            c[0][1].clone()
        } else {
            c[1].clone()
        };

        if t == cright && e == cleft {
            std::mem::swap(&mut t, &mut e);
            k = reverseRelationKind(k);
        }
        //(ite (< x y) x y)
        //(ite (x < y) x y)
        //(ite (x - y < 0) x y)
        // ----------------
        // (ite (x - y < -c) )

        if t == cleft && e == cright {
            // t == cleft && e == cright
            Assert!(t == cleft);
            Assert!(e == cright);
            match k {
                // (ite (< x y) x y)
                // (ite (<= x y) x y)
                Kind::LT | Kind::LEQ => {
                    let nLeqX = NodeBuilder::new(&nm, Some(Kind::LEQ))
                        .append(n)
                        .append(&t)
                        .constructNode();
                    let nLeqY = NodeBuilder::new(&nm, Some(Kind::LEQ))
                        .append(n)
                        .append(&e)
                        .constructNode();
                    self.addLearnedLemma(&nLeqX, learned);
                    self.addLearnedLemma(&nLeqY, learned);
                    self.d_statistics.d_iteMinMaxApplications.inc();
                }
                // (ite (> x y) x y)
                // (ite (>= x y) x y)
                Kind::GT | Kind::GEQ => {
                    let nGeqX = NodeBuilder::new(&nm, Some(Kind::GEQ))
                        .append(n)
                        .append(&t)
                        .constructNode();
                    let nGeqY = NodeBuilder::new(&nm, Some(Kind::GEQ))
                        .append(n)
                        .append(&e)
                        .constructNode();
                    self.addLearnedLemma(&nGeqX, learned);
                    self.addLearnedLemma(&nGeqY, learned);
                    self.d_statistics.d_iteMinMaxApplications.inc();
                }
                _ => Unreachable!(),
            }
        }
    }

    fn iteConstant(&self, n: &TNode, learned: &mut Vec<TrustNode>) {
        Assert!(n.getKind() == Kind::ITE);

        let n1 = Node::from(&n[1]);
        let n2 = Node::from(&n[2]);
        let key = Node::from(n);

        if self.d_minMap.find(&n1).is_some() && self.d_minMap.find(&n2).is_some() {
            let first = self.d_minMap.index(&n1).get().clone();
            let second = self.d_minMap.index(&n2).get().clone();
            let min = if second < first {
                second.clone()
            } else {
                first.clone()
            };

            let minFind = self.d_minMap.find(&key);
            if minFind.is_none_or(|f| *f.get() < min) {
                self.d_minMap.insert(&key, &min);
                let nm = self.base.nodeManager();
                let mut nGeqMin = nm.mkNode(
                    if min.getInfinitesimalPart().isZero() {
                        Kind::GEQ
                    } else {
                        Kind::GT
                    },
                    (
                        n,
                        &NodeManager::mkConstRealOrInt_type(
                            &n.getType(None),
                            min.getNoninfinitesimalPart(),
                        ),
                    ),
                );
                // To ensure that proofs and unsat cores can be used with this
                // class, we require the assertions added by this class are
                // valid. Thus, if c > 5 is a top-level assertion, instead of
                // adding:
                //   (ite A c 4) >= 4
                // noting that c is entailed greater than 4, we add the valid
                // fact:
                //   (c > 5) => (ite A c 4) >= 4
                // The latter is slightly less efficient since it requires e.g.
                // resolving the disjunction with c > 5, but is preferred to
                // make this compatible with proofs and unsat cores.
                let mut conj: Vec<Node> = Vec::new();
                if !n[1].isConst() {
                    conj.push(nm.mkNode(
                        if first.getInfinitesimalPart().isZero() {
                            Kind::GEQ
                        } else {
                            Kind::GT
                        },
                        (
                            &n[1],
                            &NodeManager::mkConstRealOrInt_type(
                                &n.getType(None),
                                first.getNoninfinitesimalPart(),
                            ),
                        ),
                    ));
                }
                if !n[2].isConst() {
                    conj.push(nm.mkNode(
                        if second.getInfinitesimalPart().isZero() {
                            Kind::GEQ
                        } else {
                            Kind::GT
                        },
                        (
                            &n[2],
                            &NodeManager::mkConstRealOrInt_type(
                                &n.getType(None),
                                second.getNoninfinitesimalPart(),
                            ),
                        ),
                    ));
                }
                nGeqMin = if conj.is_empty() {
                    nGeqMin
                } else {
                    nm.mkNode(Kind::IMPLIES, (&nm.mkAnd(&conj), &nGeqMin))
                };
                self.addLearnedLemma(&nGeqMin, learned);
                self.d_statistics.d_iteConstantApplications.inc();
            }
        }

        if self.d_maxMap.find(&n1).is_some() && self.d_maxMap.find(&n2).is_some() {
            let first = self.d_maxMap.index(&n1).get().clone();
            let second = self.d_maxMap.index(&n2).get().clone();
            let max = if first < second {
                second.clone()
            } else {
                first.clone()
            };

            let maxFind = self.d_maxMap.find(&key);
            if maxFind.is_none_or(|f| *f.get() > max) {
                self.d_maxMap.insert(&key, &max);
                let nm = self.base.nodeManager();
                let mut nLeqMax = nm.mkNode(
                    if max.getInfinitesimalPart().isZero() {
                        Kind::LEQ
                    } else {
                        Kind::LT
                    },
                    (
                        n,
                        &NodeManager::mkConstRealOrInt_type(
                            &n.getType(None),
                            max.getNoninfinitesimalPart(),
                        ),
                    ),
                );
                // Similar to above, we ensure the assertion we are adding is
                // valid for the purposes of proofs and unsat cores.
                let mut conj: Vec<Node> = Vec::new();
                if !n[1].isConst() {
                    conj.push(nm.mkNode(
                        if first.getInfinitesimalPart().isZero() {
                            Kind::LEQ
                        } else {
                            Kind::LT
                        },
                        (
                            &n[1],
                            &NodeManager::mkConstRealOrInt_type(
                                &n.getType(None),
                                first.getNoninfinitesimalPart(),
                            ),
                        ),
                    ));
                }
                if !n[2].isConst() {
                    conj.push(nm.mkNode(
                        if second.getInfinitesimalPart().isZero() {
                            Kind::LEQ
                        } else {
                            Kind::LT
                        },
                        (
                            &n[2],
                            &NodeManager::mkConstRealOrInt_type(
                                &n.getType(None),
                                second.getNoninfinitesimalPart(),
                            ),
                        ),
                    ));
                }
                nLeqMax = if conj.is_empty() {
                    nLeqMax
                } else {
                    nm.mkNode(Kind::IMPLIES, (&nm.mkAnd(&conj), &nLeqMax))
                };
                self.addLearnedLemma(&nLeqMax, learned);
                self.d_statistics.d_iteConstantApplications.inc();
            }
        }
    }

    /// Add learned lemma n to learned, no proofs currently
    fn addLearnedLemma(&self, n: &Node, learned: &mut Vec<TrustNode>) {
        let trn = TrustNode::mkTrustLemma(n, Some(&self.this()));
        learned.push(trn);
    }
}

impl ProofGenerator for ArithStaticLearner {
    /// Get proof for fact, which was a lemma constructed by this class
    /// (added to the learned vector in a call to staticLearning). We expect
    /// fact to be roughly one of these forms, modulo rewriting:
    ///
    /// 1. (<r> (ite (<r> t s) t s) t)
    /// 2. (<r> (ite (<r> t s) t s) s)
    /// 3. (=> (and (<r> t c) (<r> s c)) (<r> (ite C t s) c)) where c is a
    ///    value.
    ///
    /// for some arithmetic inequality relation <r>.
    fn getProofFor(&self, fact: &Node) -> Option<Pf> {
        let mut antec: Vec<Node> = Vec::new();
        let mut conc = fact.clone();
        // maps arithmetic variables to their constraints in the antecedant
        let mut amap: BTreeMap<Node, Node> = BTreeMap::new();
        if fact.getKind() == Kind::IMPLIES {
            if fact[0].getKind() == Kind::AND {
                antec.extend((&fact[0]).into_iter().map(Node::from));
            } else {
                antec.push(Node::from(&fact[0]));
            }
            conc = Node::from(&fact[1]);
            for a in &antec {
                Assert!(a.getNumChildren() == 2 && a[1].isConst());
                amap.insert(Node::from(&a[0]), a.clone());
            }
        }
        let ck = conc.getKind();
        Assert!(conc.getNumChildren() == 2 && conc[0].getKind() == Kind::ITE);
        let nm = self.base.nodeManager();
        let pnm = self
            .base
            .env()
            .getProofNodeManager()
            .expect("proofs asked of the static learner without proofs");
        let cdp = CDProof::new(&pnm, None, "CDProof", true);
        let cond = Node::from(&conc[0][0]);
        let truen = nm.mkConst(&true);
        // Lemmas from iteMinMax have no antecedant and have the form
        // (<rel1> (ite (<rel2> s t) s t) r) where r is s|t, rel2 is not
        // EQUAL, and rel1 is LEQ if rel2 is LT|LEQ (a min term) or GEQ if
        // rel2 is GT|GEQ (a max term), or similarly
        // (<rel1> (ite (<rel2> s t) t s) r) where rel2 is negated. Lemmas
        // from iteConstant may have the same shape but with other relations
        // (e.g. (>= (ite (>= z 0) 0 z) 0) under the antecedant (>= z 1)),
        // which are proven by case splitting below.
        let condk = cond.getKind();
        let isRelCond = isRelationOperator(condk)
            && condk != Kind::EQUAL
            && cond.getNumChildren() == 2
            && antec.is_empty()
            && (conc[1] == conc[0][1] || conc[1] == conc[0][2]);
        let mut isFlipped = isRelCond && cond[0] == conc[0][2] && cond[1] == conc[0][1];
        let mut isMinMax =
            isRelCond && !isFlipped && cond[0] == conc[0][1] && cond[1] == conc[0][2];
        if isFlipped || isMinMax {
            let mmk = if isFlipped { negateKind(condk) } else { condk };
            let expectk = if mmk == Kind::LT || mmk == Kind::LEQ {
                Kind::LEQ
            } else {
                Kind::GEQ
            };
            if ck != expectk {
                isFlipped = false;
                isMinMax = false;
            }
        }
        // if we are (<rel1> (ite (<rel2> s t) t s) r) where r is s|t.
        if isFlipped {
            // flip relation, likely a min/max term.
            // the transformation below turns e.g.
            // (>= (ite (< s t) t s) t) into (>= (ite (>= s t) s t) t)
            let crk = negateKind(cond.getKind());
            let iteFlip = nm.mkNode(
                Kind::ITE,
                (
                    &nm.mkNode(crk, (&cond[0], &cond[1])),
                    &conc[0][2],
                    &conc[0][1],
                ),
            );
            let iteFlipN = nm.mkNode(Kind::ITE, (&cond.negate(), &conc[0][2], &conc[0][1]));
            let eq1 = conc[0].eqNode(&iteFlipN);
            // shown by RARE rule ite-not-cond
            cdp.addTrustedStep(
                &eq1,
                TrustId::ARITH_STATIC_LEARN,
                &[],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            let eq2 = iteFlipN.eqNode(&iteFlip);
            if self.base.rewrite(&eq2) == truen {
                // shown by rewriting
                cdp.addStep(
                    &eq2,
                    ProofRule::MACRO_SR_PRED_INTRO,
                    &[],
                    std::slice::from_ref(&eq2),
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                let eqt = conc[0].eqNode(&iteFlip);
                // ------------------------------------ ite-not-cond, MACRO_SR_PRED_INTRO
                // (ite (< s t) t s) = (ite (not (< s t)) s t) = (ite (>= s t) s t)
                // ---------------------------------------------------------------- TRANS
                // (ite (< s t) t s) = (ite (>= s t) s t)
                cdp.addStep(
                    &eqt,
                    ProofRule::TRANS,
                    &[eq1, eq2],
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                let eqrefl = conc[1].eqNode(&conc[1]);
                cdp.addStep(
                    &eqrefl,
                    ProofRule::REFL,
                    &[],
                    &[Node::from(&conc[1])],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                let congPremises = vec![eqt, eqrefl];
                let npred = nm.mkNode(conc.getKind(), (&iteFlip, &conc[1]));
                let mut cargs: Vec<Node> = Vec::new();
                let cr = getCongRule(&conc, &mut cargs);
                let equiv = conc.eqNode(&npred);
                // ------------------------------------- from above  ------ REFL
                // (ite (< s t) t s) = (ite (>= s t) s t)             t = t
                // -------------------------------------------------------- CONG
                // (>= (ite (< s t) t s) t) = (>= (ite (>= s t) s t) t)
                cdp.addStep(
                    &equiv,
                    cr,
                    &congPremises,
                    &cargs,
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                let equivs = npred.eqNode(&conc);
                cdp.addStep(
                    &equivs,
                    ProofRule::SYMM,
                    std::slice::from_ref(&equiv),
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                // npred can be shown by a RARE rule arith-{min,max}-*
                cdp.addTrustedStep(
                    &npred,
                    TrustId::ARITH_STATIC_LEARN,
                    &[],
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                //                          -------------------------- from above
                //                          (>= (ite (< s t) t s) t) = (>= I t)
                // ------ arith-{min,max}-* ----------------------------------- SYMM
                // (>= I t)                 (>= I t) = (>= (ite (< s t) t s) t)
                // ---------------------------------------------------- EQ_RESOLVE
                // (>= (ite (< s t) t s) t)
                // where I is (ite (>= s t) s t).
                cdp.addStep(
                    &conc,
                    ProofRule::EQ_RESOLVE,
                    &[npred, equivs],
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
            } else {
                // this should always hold unless the rewriter for ITE changes
                DebugUnhandled!("...failed rewrite {:?}", eq2);
                cdp.addTrustedStep(
                    fact,
                    TrustId::ARITH_STATIC_LEARN,
                    &[],
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                return Some(cdp.getProofFor(fact));
            }
        } else if isMinMax {
            // if we are (<rel1> (ite (<rel2> s t) s t) r) where r is s|t.
            // conc can be shown by a RARE rule arith-{min,max}-*
            cdp.addTrustedStep(
                &conc,
                TrustId::ARITH_STATIC_LEARN,
                &[],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        } else {
            // otherwise we are (=> (and R1? R2?) (<rel> (ite C s t) c))
            // where either
            // - R1 is not provided and s is a value such that (<rel> s c) is
            //   true
            // - R1 is provided and implies (<rel> s c).
            // Similarly for t and R2.
            let mut branches: Vec<Node> = Vec::new();
            let mut congPremises: Vec<Node> = Vec::new();
            let ceq = cond.eqNode(&cond);
            congPremises.push(ceq.clone());
            cdp.addStep(
                &ceq,
                ProofRule::REFL,
                &[],
                std::slice::from_ref(&cond),
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            // prove the branches
            for i in 1..=2 {
                let b = nm.mkNode(ck, (&conc[0][i], &conc[1]));
                branches.push(b.clone());
                let beval = self.base.evaluate(&b, &[], &[], false);
                let eq = b.eqNode(&truen);
                congPremises.push(eq.clone());
                if beval == truen {
                    cdp.addStep(
                        &eq,
                        ProofRule::EVALUATE,
                        &[],
                        std::slice::from_ref(&b),
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                } else {
                    if let Some(ita) = amap.get(&Node::from(&conc[0][i])) {
                        // after lifting, the branch may be an antecedant
                        if *ita == b {
                            cdp.addStep(
                                &eq,
                                ProofRule::TRUE_INTRO,
                                std::slice::from_ref(ita),
                                &[],
                                false,
                                CDPOverwrite::ASSUME_ONLY,
                            );
                            continue;
                        }
                        // To weaken a bound, we do the following:
                        //          ---------- EVALUATE, TRUE_ELIM
                        // c >= n1  n1-n2 >= 0
                        // ------------------- MACRO_ARITH_SCALE_SUM_UB
                        // c + (n1-n2) >= n1
                        // ------------------ MACRO_SR_PRED_TRANSFORM
                        // (c >= n2) = true
                        // where n1, n2 are numeral constants such that
                        // n1 >= n2. The same goes for the other relations.
                        let diff = nm.mkNode(Kind::SUB, (&ita[1], &b[1]));
                        let diffRel = nm.mkNode(
                            ck,
                            (
                                &diff,
                                &NodeManager::mkConstRealOrInt_type(
                                    &diff.getType(None),
                                    &Rational::from(0),
                                ),
                            ),
                        );
                        let dreval = self.base.evaluate(&diffRel, &[], &[], false);
                        if dreval == truen {
                            let dreq = diffRel.eqNode(&dreval);
                            cdp.addStep(
                                &dreq,
                                ProofRule::EVALUATE,
                                &[],
                                std::slice::from_ref(&diffRel),
                                false,
                                CDPOverwrite::ASSUME_ONLY,
                            );
                            cdp.addStep(
                                &diffRel,
                                ProofRule::TRUE_ELIM,
                                std::slice::from_ref(&dreq),
                                &[],
                                false,
                                CDPOverwrite::ASSUME_ONLY,
                            );
                            // by convention, macro sum ub requires negative
                            // coefficients for upper bounds
                            let one = nm.mkConstInt(&Rational::from(
                                if ck == Kind::GEQ || ck == Kind::GT {
                                    -1
                                } else {
                                    1
                                },
                            ));
                            let premises = vec![ita.clone(), diffRel.clone()];
                            let cpre = vec![one.clone(), one];
                            let coeff = getMacroSumUbCoeff_premises(&nm, &premises, &cpre);
                            let pc = pnm.getChecker();
                            let meq = pc.checkDebug(
                                ProofRule::MACRO_ARITH_SCALE_SUM_UB,
                                &premises,
                                &coeff,
                                &Node::null(),
                            );
                            cdp.addStep(
                                &meq,
                                ProofRule::MACRO_ARITH_SCALE_SUM_UB,
                                &premises,
                                &coeff,
                                false,
                                CDPOverwrite::ASSUME_ONLY,
                            );
                            cdp.addStep(
                                &eq,
                                ProofRule::MACRO_SR_PRED_TRANSFORM,
                                std::slice::from_ref(&meq),
                                std::slice::from_ref(&eq),
                                false,
                                CDPOverwrite::ASSUME_ONLY,
                            );
                            continue;
                        }
                    }
                    cdp.addTrustedStep(
                        fact,
                        TrustId::ARITH_STATIC_LEARN,
                        &[],
                        &[],
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                    return Some(cdp.getProofFor(fact));
                }
            }
            let pullc = nm.mkNode(Kind::ITE, (&conc[0][0], &branches[0], &branches[1]));
            let equiv = conc.eqNode(&pullc);
            cdp.addTrustedStep(
                &equiv,
                TrustId::ARITH_STATIC_LEARN,
                &[],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            let trueIte = nm.mkNode(Kind::ITE, (&conc[0][0], &truen, &truen));
            let equiv2 = pullc.eqNode(&trueIte);
            let mut cargs: Vec<Node> = Vec::new();
            let cr = getCongRule(&pullc, &mut cargs);
            cdp.addStep(
                &equiv2,
                cr,
                &congPremises,
                &cargs,
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            let equiv3 = trueIte.eqNode(&truen);
            cdp.addTrustedStep(
                &equiv3,
                TrustId::ARITH_STATIC_LEARN,
                &[],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            let concEqTrue = conc.eqNode(&truen);
            cdp.addStep(
                &concEqTrue,
                ProofRule::TRANS,
                &[equiv, equiv2, equiv3],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            cdp.addStep(
                &conc,
                ProofRule::TRUE_ELIM,
                std::slice::from_ref(&concEqTrue),
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
        if !antec.is_empty() {
            cdp.addStep(
                fact,
                ProofRule::SCOPE,
                std::slice::from_ref(&conc),
                &antec,
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
        Some(cdp.getProofFor(fact))
    }

    /// identify this proof generator
    fn identify(&self) -> String {
        "ArithStaticLearner".to_string()
    }
}

/// These fields are designed to be accessible to ArithStaticLearner
/// methods.
struct Statistics {
    d_iteMinMaxApplications: IntStat,
    d_iteConstantApplications: IntStat,
}

impl Statistics {
    fn new(sr: &StatisticsRegistry) -> Statistics {
        Statistics {
            d_iteMinMaxApplications: sr.registerInt("theory::arith::iteMinMaxApplications", None),
            d_iteConstantApplications: sr
                .registerInt("theory::arith::iteConstantApplications", None),
        }
    }
}
