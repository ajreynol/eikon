//! Port of src/theory/arith/operator_elim.{h,cpp}.
//!
//! Operator elimination for arithmetic.
//!
//! eikon leaves out the cases for kinds that safe mode excludes, which
//! eikon does not have (docs/porting.md, "Safe mode decides the scope"): the
//! inverse transcendental functions and `SQRT`, and `REAL_ALGEBRAIC_NUMBER`,
//! which only libpoly builds create; and the check in `eliminate` that
//! returns null for a transcendental kind when `--arith-exp` is off. It
//! leaves out `d_arithSkolem`, which nothing reads or writes
//! (docs/cvc5-changes.md, "Code that nothing reaches").

use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::context::cdhashmap::CDHashMap;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::expr::skolem_manager::SkolemManager;
use crate::include::cvc5::cvc5_skolem_id::SkolemId;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node::Pf;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::logic_exception::LogicException;
use crate::theory::arith::arith_utilities::{mkInRange, mkZero};
use crate::theory::skolem_lemma::SkolemLemma;
use crate::{Assert, DebugUnhandled, Kind, ProofRule, Rational, throw};

pub struct OperatorElim {
    base: EnvObj,
    /// eikon: `this`, for the trust nodes it is the generator of.
    d_this: Weak<OperatorElim>,
    /// Map from the lemmas we sent to the term that they were introduced
    /// for. This is tracked only for proofs.
    d_lemmaMap: CDHashMap<Node, Node>,
}

impl OperatorElim {
    pub fn new(env: &Rc<Env>) -> Rc<Self> {
        Rc::new_cyclic(|this: &Weak<OperatorElim>| {
            let base = EnvObj::new(env);
            let d_lemmaMap = CDHashMap::new(&base.userContext());
            Self {
                base,
                d_this: this.clone(),
                d_lemmaMap,
            }
        })
    }

    /// Eliminate operators in this term.
    ///
    /// Eliminate operators in term n. If n has top symbol that is not a core
    /// one (including division, int division, mod, to_int, is_int, syntactic
    /// sugar transcendental functions), then we replace it by a form that
    /// eliminates that operator. This may involve the introduction of witness
    /// terms.
    ///
    /// @param n The node to eliminate
    /// @param lems The lemmas that we wish to add concerning n. It is the
    /// responsbility of the caller to process these lemmas.
    /// @param partialOnly Whether we only want to eliminate partial operators.
    /// @return the trust node of kind REWRITE encapsulating the eliminated
    /// form of n and a proof generator for proving this equivalence.
    pub fn eliminate(&self, n: &Node, lems: &mut Vec<SkolemLemma>, partialOnly: bool) -> TrustNode {
        Assert!(self.base.rewrite(&TNode::from(n)) == *n);
        let nm = self.base.nodeManager();
        let mut klems: Vec<(Node, Node)> = Vec::new();
        let mut wasNonLinear = false;
        let nn = Self::eliminateOperators(&nm, n, &mut klems, partialOnly, &mut wasNonLinear);
        if nn == *n {
            return TrustNode::null();
        }
        // logic exception if non-linear
        if wasNonLinear && self.base.logicInfo().isLinear() {
            let mut serr = String::new();
            serr.push_str("A non-linear fact was asserted to arithmetic in a linear logic.\n");
            serr.push_str(&format!("The fact in question: {}\n", n.toString()));
            throw!(LogicException::new(serr));
        }
        // eikon: cvc5 returns null here for a transcendental kind when
        // --arith-exp is off; eikon has no transcendental kinds.
        // should only be a single lemma, if there is one
        Assert!(klems.len() <= 1);
        for (lem, k) in &klems {
            // each skolem lemma can be justified by this class
            lems.push(self.mkSkolemLemma(lem, k, n));
        }
        // we can provide a proof for the rewrite as well
        let pg: Rc<dyn ProofGenerator> = self.d_this.get();
        TrustNode::mkTrustRewrite(n, &nn, Some(&pg))
    }

    /// Get axiom for term n. This returns the axiom that this class uses to
    /// eliminate the term n, which is determined by its top-most symbol.
    pub fn getAxiomFor(nm: &NodeManager, n: &Node) -> Node {
        let mut klems: Vec<(Node, Node)> = Vec::new();
        let mut wasNonLinear = false;
        let nn = Self::eliminateOperators(nm, n, &mut klems, false, &mut wasNonLinear);
        if nn == *n {
            return Node::null();
        }
        let eqLem = n.eqNode(&nn);
        let lemmas: Vec<Node> = klems.into_iter().map(|(lem, _)| lem).collect();
        if !lemmas.is_empty() {
            let axiom = nm.mkAnd(&lemmas);
            return nm.mkNode(Kind::AND, (&eqLem, &axiom));
        }
        eqLem
    }

    /// Eliminate operators in term n. If n has top symbol that is not a core
    /// one (including division, int division, mod, to_int, is_int, syntactic
    /// sugar transcendental functions), then we replace it by a form that
    /// eliminates that operator. This may involve the introduction of witness
    /// terms.
    ///
    /// One exception to the above rule is that we may leave certain
    /// applications like (/ 4 1) unchanged, since replacing this by 4 changes
    /// its type from real to int. This is important for some subtyping issues
    /// during expandDefinition. Moreover, applications like this can be
    /// eliminated trivially later by rewriting.
    ///
    /// This method is called both during expandDefinition and during
    /// ppRewrite.
    ///
    /// @param nm Pointer to the node manager
    /// @param n The node to eliminate operators from.
    /// @param lems The lemmas storing (L, k) where L is the lemma and k is
    /// the attached skolem it is associated with.
    /// @param partialOnly Whether we are only eliminating partial operators.
    /// @param wasNonLinear Set to true if n requires a non-linear logic.
    /// @return The (single step) eliminated form of n.
    fn eliminateOperators(
        nm: &NodeManager,
        node: &Node,
        lems: &mut Vec<(Node, Node)>,
        partialOnly: bool,
        wasNonLinear: &mut bool,
    ) -> Node {
        let k = node.getKind();
        match k {
            Kind::TO_INTEGER | Kind::IS_INTEGER => {
                if partialOnly {
                    // not eliminating total operators
                    return node.clone();
                }
                // node[0] - 1 < toIntSkolem <= node[0]
                // -1 < toIntSkolem - node[0] <= 0
                // 0 <= node[0] - toIntSkolem < 1
                let pterm = nm.mkNode(Kind::TO_INTEGER, &node[0]);
                let v = SkolemManager::mkPurifySkolem(&pterm);
                let vr = nm.mkNode(Kind::TO_REAL, &v);
                let one = nm.mkConstReal(&Rational::from(1));
                let zero = nm.mkConstReal(&Rational::from(0));
                let diff = nm.mkNode(Kind::SUB, (&node[0], &vr));
                let lem = mkInRange(&diff, &zero, &one);
                lems.push((lem, v.clone()));
                if k == Kind::IS_INTEGER {
                    return nm.mkNode(Kind::EQUAL, (&node[0], &vr));
                }
                Assert!(k == Kind::TO_INTEGER);
                v
            }
            Kind::INTS_LOG2 => {
                if partialOnly {
                    // not eliminating total operators
                    return node.clone();
                }
                // for a fresh skolem v, the elimination is:
                // (int.log2 x) --> v, with lemmas:
                // (=> (> x 0) (and (<= (int.pow2 v) x) (< x (* 2 (int.pow2 v)))))
                // (=> (<= x 0) (= v 0))
                let zero = nm.mkConstInt(&Rational::from(0));
                let one = nm.mkConstInt(&Rational::from(1));
                let x = Node::from(&node[0]);
                let v = SkolemManager::mkPurifySkolem(node);
                let sv = nm.mkNode(Kind::ADD, (&v, &one));
                let ptv = nm.mkNode(Kind::POW2, &v);
                let ptv1 = nm.mkNode(Kind::POW2, &sv);
                let pos_assumption = nm.mkNode(Kind::LT, (&zero, &x));
                let pos_prop1 = nm.mkNode(Kind::LEQ, (&ptv, &x));
                let pos_prop2 = nm.mkNode(Kind::LT, (&x, &ptv1));
                let pos_prop = nm.mkNode(Kind::AND, (&pos_prop1, &pos_prop2));
                let pos_lem = nm.mkNode(Kind::IMPLIES, (&pos_assumption, &pos_prop));

                let neg_assumption = nm.mkNode(Kind::NOT, &pos_assumption);
                let neg_prop = nm.mkNode(Kind::EQUAL, (&v, &zero));
                let neg_lem = nm.mkNode(Kind::IMPLIES, (&neg_assumption, &neg_prop));
                let lem = nm.mkNode(Kind::AND, (&pos_lem, &neg_lem));
                lems.push((lem, v.clone()));
                v
            }
            Kind::INTS_DIVISION_TOTAL | Kind::INTS_MODULUS_TOTAL => {
                if partialOnly {
                    // not eliminating total operators
                    return node.clone();
                }
                // we use the purification skolem for div
                let den = Node::from(&node[1]);
                let num = Node::from(&node[0]);
                let pterm = nm.mkNode(Kind::INTS_DIVISION_TOTAL, (&node[0], &node[1]));
                let v = SkolemManager::mkPurifySkolem(&pterm);
                // make the corresponding lemma
                let leqNum = nm.mkNode(Kind::LEQ, (&nm.mkNode(Kind::MULT, (&den, &v)), &num));
                let lem = if den.isConst() {
                    let rat = den.getConst::<Rational>();
                    Assert!(!num.isConst() && rat.sgn() != 0);
                    let c = nm.mkConstInt(&Rational::from(if rat.sgn() > 0 { 1 } else { -1 }));
                    nm.mkNode(
                        Kind::AND,
                        (
                            &leqNum,
                            &nm.mkNode(
                                Kind::LT,
                                (
                                    &num,
                                    &nm.mkNode(Kind::MULT, (&den, &nm.mkNode(Kind::ADD, (&v, &c)))),
                                ),
                            ),
                        ),
                    )
                } else {
                    *wasNonLinear = true;
                    let zero = nm.mkConstInt(&Rational::from(0));
                    let ub = |c: i64| {
                        let c = nm.mkConstInt(&Rational::from(c));
                        nm.mkNode(
                            Kind::AND,
                            (
                                &leqNum,
                                &nm.mkNode(
                                    Kind::LT,
                                    (
                                        &num,
                                        &nm.mkNode(
                                            Kind::MULT,
                                            (&den, &nm.mkNode(Kind::ADD, (&v, &c))),
                                        ),
                                    ),
                                ),
                            ),
                        )
                    };
                    nm.mkNode(
                        Kind::AND,
                        (
                            &nm.mkNode(
                                Kind::IMPLIES,
                                (&nm.mkNode(Kind::GT, (&den, &zero)), &ub(1)),
                            ),
                            &nm.mkNode(
                                Kind::IMPLIES,
                                (&nm.mkNode(Kind::LT, (&den, &zero)), &ub(-1)),
                            ),
                        ),
                    )
                };
                // add the skolem lemma to lems
                lems.push((lem, v.clone()));
                if k == Kind::INTS_MODULUS_TOTAL {
                    return nm.mkNode(Kind::SUB, (&num, &nm.mkNode(Kind::MULT, (&den, &v))));
                }
                v
            }
            Kind::DIVISION_TOTAL => {
                if partialOnly {
                    // not eliminating total operators
                    return node.clone();
                }
                let mut num = Node::from(&node[0]);
                let mut den = Node::from(&node[1]);
                if den.isConst() {
                    // No need to eliminate here, can eliminate via rewriting
                    // later. Moreover, rewriting may change the type of this
                    // node from real to int, which impacts certain issues
                    // with subtyping.
                    return node.clone();
                }
                *wasNonLinear = true;
                let rw = nm.mkNode(k, (&num, &den));
                let v = SkolemManager::mkPurifySkolem(&rw);
                if num.getType(None).isInteger() {
                    num = nm.mkNode(Kind::TO_REAL, &num);
                }
                if den.getType(None).isInteger() {
                    den = nm.mkNode(Kind::TO_REAL, &den);
                }
                let lem = nm.mkNode(
                    Kind::IMPLIES,
                    (
                        &den.eqNode(&mkZero(&den.getType(None))).negate(),
                        &nm.mkNode(Kind::EQUAL, (&nm.mkNode(Kind::MULT, (&den, &v)), &num)),
                    ),
                );
                lems.push((lem, v.clone()));
                v
            }
            Kind::DIVISION => {
                let num = Node::from(&node[0]);
                let den = Node::from(&node[1]);
                let mut ret = nm.mkNode(Kind::DIVISION_TOTAL, (&num, &den));
                if !den.isConst() || den.getConst::<Rational>().sgn() == 0 {
                    *wasNonLinear = true;
                    let divByZeroNum = Self::getArithSkolemApp(nm, &num, SkolemId::DIV_BY_ZERO);
                    let denEq0 = nm.mkNode(Kind::EQUAL, (&den, &mkZero(&den.getType(None))));
                    ret = nm.mkNode(Kind::ITE, (&denEq0, &divByZeroNum, &ret));
                }
                ret
            }
            Kind::INTS_DIVISION => {
                // partial function: integer div
                let num = Node::from(&node[0]);
                let den = Node::from(&node[1]);
                let mut ret = nm.mkNode(Kind::INTS_DIVISION_TOTAL, (&num, &den));
                if !den.isConst() || den.getConst::<Rational>().sgn() == 0 {
                    *wasNonLinear = true;
                    let intDivByZeroNum =
                        Self::getArithSkolemApp(nm, &num, SkolemId::INT_DIV_BY_ZERO);
                    let denEq0 = nm.mkNode(Kind::EQUAL, (&den, &nm.mkConstInt(&Rational::from(0))));
                    ret = nm.mkNode(Kind::ITE, (&denEq0, &intDivByZeroNum, &ret));
                }
                ret
            }
            Kind::INTS_MODULUS => {
                // partial function: mod
                let num = Node::from(&node[0]);
                let den = Node::from(&node[1]);
                let mut ret = nm.mkNode(Kind::INTS_MODULUS_TOTAL, (&num, &den));
                if !den.isConst() || den.getConst::<Rational>().sgn() == 0 {
                    *wasNonLinear = true;
                    let modZeroNum = Self::getArithSkolemApp(nm, &num, SkolemId::MOD_BY_ZERO);
                    let denEq0 = nm.mkNode(Kind::EQUAL, (&den, &nm.mkConstInt(&Rational::from(0))));
                    ret = nm.mkNode(Kind::ITE, (&denEq0, &modZeroNum, &ret));
                }
                ret
            }
            Kind::ABS => nm.mkNode(
                Kind::ITE,
                (
                    &nm.mkNode(
                        Kind::LT,
                        (
                            &node[0],
                            &NodeManager::mkConstRealOrInt_type(
                                &node[0].getType(None),
                                &Rational::from(0),
                            ),
                        ),
                    ),
                    &nm.mkNode(Kind::NEG, &node[0]),
                    &node[0],
                ),
            ),
            // these are handled by rewriting
            _ => node.clone(),
        }
    }

    /// Get the skolem lemma for lem, based on whether we are proof
    /// producing. A skolem lemma is a wrapper around lem that also tracks its
    /// associated skolem k.
    ///
    /// @param lem The lemma that axiomatizes the behavior of k
    /// @param k The skolem
    /// @param n The term we introduced the skolem for
    /// @return the skolem lemma corresponding to lem, annotated with k.
    fn mkSkolemLemma(&self, lem: &Node, k: &Node, n: &Node) -> SkolemLemma {
        let tlem = if self.base.env().isTheoryProofProducing() {
            let pg: Rc<dyn ProofGenerator> = self.d_this.get();
            self.d_lemmaMap.insert(lem, n);
            TrustNode::mkTrustLemma(lem, Some(&pg))
        } else {
            TrustNode::mkTrustLemma(lem, None)
        };
        SkolemLemma::new(tlem, k.clone())
    }

    /// get arithmetic skolem application
    ///
    /// By default, this returns the term f( n ), where f is the Skolem
    /// function for the identifier asi.
    fn getArithSkolemApp(nm: &NodeManager, n: &Node, id: SkolemId) -> Node {
        let sm = nm.getSkolemManager();
        let skolem = sm.mkSkolemFunction(id, None);
        Assert!(skolem.getType(None).isFunction() && skolem.getType(None).getNumChildren() == 2);
        let argType = skolem.getType(None).index(0);
        let mut n = n.clone();
        if !argType.isInteger() && n.getType(None).isInteger() {
            n = nm.mkNode(Kind::TO_REAL, &n);
        }
        nm.mkNode(Kind::APPLY_UF, (&skolem, &n))
    }
}

impl ProofGenerator for OperatorElim {
    /// Get proof for formula f, which should have been generated as a lemma
    /// via eliminate above, or as a rewrite performed by eliminate.
    fn getProofFor(&self, f: &Node) -> Option<Pf> {
        // This class provides proofs for two things:
        // (1) rewrites n --> nn during preprocessing,
        // (2) the axioms A added when rewriting n ---> nn.
        // The proof rule ARITH_REDUCTION proves things of the form:
        //    (and (= n nn) A)
        // where A may be omitted. We first determine which case we are in
        // (whether being asked for a proof of a preprocessing rewrite or an
        // axiom) and store the target term (n above) into tgt.
        let tgt = match self.d_lemmaMap.find(f) {
            None => {
                if f.getKind() != Kind::EQUAL {
                    DebugUnhandled!("arith::OperatorElim could not prove {:?}", f);
                    return None;
                }
                // target is the left hand side.
                Node::from(&f[0])
            }
            // target was stored in d_lemmaMap for an axiom.
            Some(it) => it.get().clone(),
        };
        let pnm = self.base.env().getProofNodeManager().unwrap();
        let cdp = CDProof::new(&pnm, None, "CDProof", true);
        let nm = self.base.nodeManager();
        let res = Self::getAxiomFor(&nm, &tgt);
        cdp.addStep(
            &res,
            ProofRule::ARITH_REDUCTION,
            &[],
            std::slice::from_ref(&tgt),
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        let mut success = false;
        // If the axiom was an AND, then the fact in question should be one of
        // the conjuncts, in which case we do an AND_ELIM step.
        if res.getKind() == Kind::AND {
            Assert!(res.getNumChildren() == 2);
            for i in 0..2 {
                if res[i] == *f {
                    let ni = nm.mkConstInt(&Rational::from(i as u64));
                    cdp.addStep(
                        f,
                        ProofRule::AND_ELIM,
                        std::slice::from_ref(&res),
                        &[ni],
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                    success = true;
                    break;
                }
            }
        } else {
            success = res == *f;
        }
        Assert!(success, "arith::OperatorElim could not prove {:?}", f);
        if !success {
            return None;
        }
        Some(cdp.getProofFor(f))
    }

    /// Identify this, for proof generator interface
    fn identify(&self) -> String {
        String::from("arith::OperatorElim")
    }
}
