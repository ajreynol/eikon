//! Port of src/theory/quantifiers/skolemize.{h,cpp}.
//!
//! Utilities for skolemization.
//!
//! Safe mode never strengthens a skolemization by induction: `--dt-stc-ind`
//! and `--int-wf-ind` are expert, so they keep their default, false, and
//! isInductionTerm is false for every variable. The skolemized body is then
//! always the standard one, justified by SKOLEMIZE. So isInductionTerm,
//! getSelfSel, getSkolemConstantsInduction (whose caller, the conjecture
//! generator, is expert) and the trusted step for induction are left out,
//! and mkSkolemizedBodyInduction keeps what is left of it: the body with the
//! variables replaced by skolems. Its argument fvs is empty but for
//! pre-skolemization, which safe mode refuses (quantifiers_preprocess.rs),
//! so it is left out too, and with it the skolem functions of the free
//! variables. The sort inference, which `--sort-inference` (expert) makes,
//! is never there to inform. getSkolemizationLemma, which nothing calls, is
//! left out (docs/cvc5-changes.md, "Code that nothing reaches").
//!
//! The term registry is a `Weak`; the maps that cvc5 changes in non-`const`
//! methods are in `RefCell`s.

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap};
use std::rc::{Rc, Weak};

use crate::Assert;
use crate::ProofRule;
use crate::SkolemId;
use crate::base::pointer::Pointer;
use crate::context::cdhashmap::CDHashMap;
use crate::expr::kind::Kind;
use crate::expr::node::Node;
use crate::proof::eager_proof_generator::EagerProofGenerator;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::CDPOverwrite;
use crate::proof::proof_generator::ProofGenerator;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::quantifiers::quantifiers_attributes::QuantAttributes;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::term_registry::TermRegistry;
use crate::util::rational::Rational;

/// Skolemization utility
///
/// This class constructs Skolemization lemmas.
/// Given a quantified formula q = (forall x. P),
/// its skolemization lemma is of the form:
///   (~ forall x. P ) => ~P * { x -> d_skolem_constants[q] }
///
/// This class also incorporates techniques for
/// skolemization with "inductive strenghtening", see
/// Section 2 of Reynolds et al., "Induction for SMT
/// Solvers", VMCAI 2015. In the case that x is an inductive
/// datatype or an integer, then we may strengthen the conclusion
/// based on weak well-founded induction. For example, for
/// quantification on lists, a skolemization with inductive
/// strengthening is a lemma of this form:
///   (~ forall x : List. P( x ) ) =>
///   ~P( k ) ^ ( is-cons( k ) => P( tail( k ) ) )
/// For the integers it is:
///   (~ forall x : Int. P( x ) ) =>
///   ~P( k ) ^ ( x>0 => P( x-1 ) )
///
///
/// Inductive strenghtening is not enabled by default and can be enabled by
/// option:
///   --quant-ind
pub struct Skolemize {
    base: EnvObj,
    /// Reference to the term registry
    d_treg: Weak<TermRegistry>,
    /// quantified formulas that have been skolemized
    d_skolemized: CDHashMap<Node, Node>,
    /// map from quantified formulas to the list of skolem constants
    d_skolem_constants: RefCell<HashMap<Node, Vec<Node>>>,
    /// map from quantified formulas to their skolemized body
    d_skolem_body: RefCell<HashMap<Node, Node>>,
    /// Eager proof generator for skolemization lemmas
    d_epg: Option<Rc<EagerProofGenerator>>,
}

impl Skolemize {
    pub fn new(env: &Rc<Env>, _qs: &Weak<QuantifiersState>, tr: &Weak<TermRegistry>) -> Self {
        let base = EnvObj::new(env);
        let d_epg = if env.isTheoryProofProducing() {
            let pnm = env
                .getProofNodeManager()
                .expect("proofs without a proof node manager");
            Some(Rc::new(EagerProofGenerator::new(
                &pnm,
                Some(&base.userContext()),
                "Skolemize::epg",
            )))
        } else {
            None
        };
        Self {
            d_treg: tr.clone(),
            d_skolemized: CDHashMap::new(&base.userContext()),
            d_skolem_constants: RefCell::new(HashMap::new()),
            d_skolem_body: RefCell::new(HashMap::new()),
            d_epg,
            base,
        }
    }

    /// skolemize quantified formula q
    /// If the return value ret of this function is non-null, then ret is a
    /// trust node corresponding to a new skolemization lemma we generated for
    /// q. These lemmas are constructed once per user-context.
    pub fn process(&self, q: &Node) -> TrustNode {
        Assert!(q.getKind() == Kind::FORALL);
        // do skolemization
        if self.d_skolemized.find(q).is_some() {
            return TrustNode::null();
        }
        // We always use the skolemization with inductive strengthening, which
        // coincides with standard skolemization if no variables of q are
        // induction terms. Whether proofs are enabled does not impact the
        // lemma we return.
        let body = self.getSkolemizedBodyInduction(q);
        let qnot = q.notNode();
        let res = body.notNode();
        let nm = self.base.nodeManager();
        let lem = nm.mkNode(Kind::IMPLIES, (&qnot, &res));
        let mut pg: Option<Rc<dyn ProofGenerator>> = None;
        if self.isProofEnabled() {
            let env = self.base.env();
            let pnm = env
                .getProofNodeManager()
                .expect("proofs without a proof node manager");
            // the body corresponds to standard skolemization, i.e. it is
            // justified by the SKOLEMIZE proof rule
            let cdp = CDProof::new(&pnm, None, "CDProof", true);
            cdp.addStep(
                &res,
                ProofRule::SKOLEMIZE,
                std::slice::from_ref(&qnot),
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            let pf = cdp.getProofFor(&res);
            let mut assumps: Vec<Node> = vec![qnot];
            let pfs = pnm
                .mkScope(&pf, &mut assumps, true, false, &Node::null())
                .expect("a closed proof");
            let epg = self.d_epg.as_ref().expect("an eager proof generator");
            epg.setProofFor(&lem, &pfs);
            pg = Some(epg.clone() as Rc<dyn ProofGenerator>);
        }
        self.d_skolemized.insert(q, &lem);
        // triggered when skolemizing
        let sks = self
            .d_skolem_constants
            .borrow()
            .get(q)
            .cloned()
            .unwrap_or_default();
        self.d_treg.get().processSkolemization(q, &sks);
        TrustNode::mkTrustLemma(&lem, pg.as_ref())
    }

    /// Get skolem constants for quantified formula q.
    pub fn getSkolemConstants(q: &Node) -> Vec<Node> {
        Assert!(q.getKind() == Kind::FORALL);
        (0..q[0].getNumChildren())
            .map(|i| Self::getSkolemConstant(q, i))
            .collect()
    }

    /// Get the i^th skolem constant for quantified formula q.
    pub fn getSkolemConstant(q: &Node, i: usize) -> Node {
        Assert!(q.getKind() == Kind::FORALL);
        Assert!(i < q[0].getNumChildren());
        let nm = q.getNodeManager();
        let sm = nm.getSkolemManager();
        let cacheVals: Vec<Node> = vec![q.clone(), nm.mkConstInt(&Rational::from(i as i64))];
        sm.mkSkolemFunction_cacheVals(SkolemId::QUANTIFIERS_SKOLEMIZE, &cacheVals)
    }

    /// make skolemized body
    ///
    /// This returns the skolemized body n of a quantified formula q with
    /// bound variables q[0], where sk are the skolems that replace them
    /// (made if sk is empty).
    pub fn mkSkolemizedBodyInduction(f: &Node, n: &Node, sk: &mut Vec<Node>) -> Node {
        Assert!(f.getKind() == Kind::FORALL);
        Assert!(sk.is_empty() || sk.len() == f[0].getNumChildren());
        // calculate the variables and substitution
        let mut vars: Vec<Node> = Vec::new();
        let skc = Self::getSkolemConstants(f);
        for i in 0..f[0].getNumChildren() {
            vars.push(Node::from(&f[0][i]));
            // make the new function symbol or use existing
            if i >= sk.len() {
                sk.push(skc[i].clone());
            } else {
                crate::AssertEqual!(sk[i].getType(None), f[0][i].getType(None));
            }
        }
        let ret = if vars.is_empty() {
            n.clone()
        } else {
            n.substitute_iter(&vars, sk, None)
        };
        // if it has an instantiation level, set the skolemized body to that
        // level
        let mut level: u64 = 0;
        if QuantAttributes::getInstantiationLevel(f, &mut level) {
            QuantAttributes::setInstantiationLevelAttr(&ret, level);
        }
        ret
    }

    /// Get the skolemized body for quantified formula q.
    pub fn getSkolemizedBodyInduction(&self, f: &Node) -> Node {
        Assert!(f.getKind() == Kind::FORALL);
        if let Some(b) = self.d_skolem_body.borrow().get(f) {
            return b.clone();
        }
        let mut sk = self
            .d_skolem_constants
            .borrow()
            .get(f)
            .cloned()
            .unwrap_or_default();
        let ret = Self::mkSkolemizedBodyInduction(f, &Node::from(&f[1]), &mut sk);
        Assert!(sk.len() == f[0].getNumChildren());
        self.d_skolem_constants.borrow_mut().insert(f.clone(), sk);
        self.d_skolem_body
            .borrow_mut()
            .insert(f.clone(), ret.clone());
        ret
    }

    /// Get all skolem terms
    pub fn getSkolemTermVectors(&self, sks: &mut BTreeMap<Node, Vec<Node>>) {
        let consts = self.d_skolem_constants.borrow();
        for e in &self.d_skolemized {
            let q = e.getKey();
            let itk = consts.get(q);
            Assert!(itk.is_some());
            if let Some(itk) = itk {
                sks.entry(q.clone())
                    .or_default()
                    .extend(itk.iter().cloned());
            }
        }
    }

    /// Are proofs enabled?
    fn isProofEnabled(&self) -> bool {
        self.base.env().isTheoryProofProducing()
    }
}
