//! Port of src/proof/conv_proof_generator.{h,cpp}: the term conversion proof
//! generator, which proves t = t' for t' the result of applying registered
//! pre- and post-rewrite steps to t, fixpoint or once, optionally in a term
//! context.
//!
//! The overloads of addRewriteStep are addRewriteStep (by a generator),
//! addRewriteStep_step (by a proof step) and addRewriteStep_rule (by a rule
//! and its premises and arguments); the internal getProofForRewriting is
//! getProofForRewriting_pf. The term context is a nonowning link, like a lazy
//! proof's generators: its owner keeps it in an Rc. Tracing is not ported,
//! and the error for a mismatched conclusion does not suggest the trace that
//! would list the rewrite steps.

use std::cell::RefCell;
use std::fmt;
use std::rc::{Rc, Weak};

use crate::context::cdhashmap::CDHashMap;
use crate::context::context::Context;
use crate::expr::metakind::metakind;
use crate::expr::node::{Node, TNode};
use crate::expr::term_context::TermContext;
use crate::expr::term_context_stack::TCtxStack;
use crate::proof::lazy_proof::LazyCDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node::Pf;
use crate::proof::proof_node_algorithm::getCongRule;
use crate::proof::proof_node_manager::ProofNodeManager;
use crate::proof::proof_rule_checker::ProofRuleChecker;
use crate::proof::proof_step_buffer::ProofStep;
use crate::proof::trust_id::TrustId;
use crate::rewriter::rewrites::mkRewriteRuleNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::util::hash::HashMap;
use crate::util::rational::Rational;
use crate::{Assert, Kind, ProofRewriteRule, ProofRule, Unhandled};

/// A policy for how rewrite steps are applied in TConvProofGenerator.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum TConvPolicy {
    /// steps are applied to fix-point, common use case is PfRule::REWRITE
    FIXPOINT,
    /// steps are applied once at pre-rewrite, common use case is
    /// PfRule::SUBS
    ONCE,
}

/// Represent a term and its context identifier by a single cache key.
fn computeNodeHash(n: &Node, val: u32) -> Node {
    let nm = n.getNodeManager();
    nm.mkNode(Kind::SEXPR, (n, &nm.mkConstInt(&Rational::from(val))))
}

impl fmt::Display for TConvPolicy {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TConvPolicy::FIXPOINT => write!(out, "FIXPOINT"),
            TConvPolicy::ONCE => write!(out, "ONCE"),
        }
    }
}

/// A policy for how proofs are cached in TConvProofGenerator.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum TConvCachePolicy {
    /// proofs are statically cached
    STATIC,
    /// proofs are dynamically cached, cleared when a new rewrite is added
    DYNAMIC,
    /// proofs are never cached
    NEVER,
}

impl fmt::Display for TConvCachePolicy {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TConvCachePolicy::STATIC => write!(out, "STATIC"),
            TConvCachePolicy::DYNAMIC => write!(out, "DYNAMIC"),
            TConvCachePolicy::NEVER => write!(out, "NEVER"),
        }
    }
}

pub struct TConvProofGenerator {
    d_env: EnvObj,
    /// A dummy context used by this class if none is provided
    #[allow(dead_code)]
    d_context: Rc<Context>,
    /// The (lazy) context dependent proof object.
    d_proof: Rc<LazyCDProof>,
    /// map to rewritten forms, pre-rewrite
    d_preRewriteMap: CDHashMap<Node, Node>,
    /// map to rewritten forms, post-rewrite
    d_postRewriteMap: CDHashMap<Node, Node>,
    /// Policy for how rewrites are applied
    d_policy: TConvPolicy,
    /// The cache policy
    d_cpolicy: TConvCachePolicy,
    /// Name identifier
    d_name: String,
    /// The cache for terms
    d_cache: RefCell<HashMap<Node, Pf>>,
    /// An (optional) term context object
    d_tcontext: Option<Weak<dyn TermContext>>,
    /// Whether we rewrite operators
    d_rewriteOps: bool,
}

impl TConvProofGenerator {
    pub fn new(
        env: &Rc<Env>,
        c: Option<&Context>,
        pol: Option<TConvPolicy>,
        cpol: Option<TConvCachePolicy>,
        name: Option<&str>,
        tccb: Option<&Rc<dyn TermContext>>,
        rewriteOps: Option<bool>,
    ) -> Self {
        let name = name.unwrap_or("TConvProofGenerator");
        let context = Context::new();
        let d_proof = Rc::new(LazyCDProof::new(
            &Self::proofNodeManager(env),
            None,
            c,
            &format!("{name}::LazyCDProof"),
            true,
            true,
        ));
        let d_preRewriteMap = CDHashMap::new(c.unwrap_or(&context));
        let d_postRewriteMap = CDHashMap::new(c.unwrap_or(&context));
        Self {
            d_env: EnvObj::new(env),
            d_context: context,
            d_proof,
            d_preRewriteMap,
            d_postRewriteMap,
            d_policy: pol.unwrap_or(TConvPolicy::FIXPOINT),
            d_cpolicy: cpol.unwrap_or(TConvCachePolicy::NEVER),
            d_name: name.to_owned(),
            d_cache: RefCell::new(HashMap::default()),
            d_tcontext: tccb.map(Rc::downgrade),
            d_rewriteOps: rewriteOps.unwrap_or(false),
        }
    }

    fn proofNodeManager(env: &Env) -> Rc<ProofNodeManager> {
        env.getProofNodeManager()
            .expect("TConvProofGenerator needs a proof node manager")
    }

    /// Add rewrite step t --> s based on proof generator pg, or by a trusted
    /// step trustId when pg is null.
    #[allow(clippy::too_many_arguments)]
    pub fn addRewriteStep(
        &self,
        t: &Node,
        s: &Node,
        pg: Option<&Rc<dyn ProofGenerator>>,
        isPre: Option<bool>,
        trustId: Option<TrustId>,
        isClosed: Option<bool>,
        tctx: Option<u32>,
    ) {
        let eq = self.registerRewriteStep(t, s, tctx.unwrap_or(0), isPre.unwrap_or(false));
        if !eq.isNull() {
            self.d_proof.addLazyStep_trusted(
                &eq,
                pg,
                trustId.unwrap_or(TrustId::NONE),
                isClosed.unwrap_or(false),
                "LazyCDProof::addLazyStep",
                false,
            );
        }
    }

    /// Same as above, with a proof step
    pub fn addRewriteStep_step(
        &self,
        t: &Node,
        s: &Node,
        ps: &ProofStep,
        isPre: Option<bool>,
        tctx: Option<u32>,
    ) {
        let eq = self.registerRewriteStep(t, s, tctx.unwrap_or(0), isPre.unwrap_or(false));
        if !eq.isNull() {
            self.d_proof
                .addStep_step(&eq, ps, false, CDPOverwrite::ASSUME_ONLY);
        }
    }

    /// Same as above, with explicit arguments
    #[allow(clippy::too_many_arguments)]
    pub fn addRewriteStep_rule(
        &self,
        t: &Node,
        s: &Node,
        id: ProofRule,
        children: &[Node],
        args: &[Node],
        isPre: Option<bool>,
        tctx: Option<u32>,
    ) {
        let eq = self.registerRewriteStep(t, s, tctx.unwrap_or(0), isPre.unwrap_or(false));
        if !eq.isNull() {
            self.d_proof
                .addStep(&eq, id, children, args, false, CDPOverwrite::ASSUME_ONLY);
        }
    }

    /// Add a theory rewrite step
    pub fn addTheoryRewriteStep(
        &self,
        t: &Node,
        s: &Node,
        id: ProofRewriteRule,
        isPre: Option<bool>,
        tctx: Option<u32>,
    ) {
        let sargs = vec![
            mkRewriteRuleNode(&self.d_env.nodeManager(), id),
            t.eqNode(&TNode::from(s)),
        ];
        self.addRewriteStep_rule(t, s, ProofRule::THEORY_REWRITE, &[], &sargs, isPre, tctx);
    }

    /// Has rewrite step for term t
    pub fn hasRewriteStep(&self, t: &Node, tctx: Option<u32>, isPre: Option<bool>) -> bool {
        !self.getRewriteStep(t, tctx, isPre).isNull()
    }

    /// Get rewrite step for term t, or null if t has none
    pub fn getRewriteStep(&self, t: &Node, tctx: Option<u32>, isPre: Option<bool>) -> Node {
        let mut thash = t.clone();
        if self.d_tcontext.is_some() {
            thash = computeNodeHash(t, tctx.unwrap_or(0));
        }
        self.getRewriteStepInternal(&thash, isPre.unwrap_or(false))
    }

    fn registerRewriteStep(&self, t: &Node, s: &Node, tctx: u32, isPre: bool) -> Node {
        Assert!(!t.isNull());
        Assert!(!s.isNull());

        if t == s {
            return Node::null();
        }
        let mut thash = t.clone();
        if self.d_tcontext.is_some() {
            thash = computeNodeHash(t, tctx);
        } else {
            // don't use term context ids if not using term context
            Assert!(tctx == 0);
        }
        // should not rewrite term to two different things
        if !self.getRewriteStepInternal(&thash, isPre).isNull() {
            Assert!(
                self.getRewriteStepInternal(&thash, isPre) == *s,
                "{} rewriting {} to both {} and {}",
                self.identify(),
                t.toString(),
                s.toString(),
                self.getRewriteStepInternal(&thash, isPre).toString()
            );
            return Node::null();
        }
        let rm = if isPre {
            &self.d_preRewriteMap
        } else {
            &self.d_postRewriteMap
        };
        rm.insert(&thash, s);
        if self.d_cpolicy == TConvCachePolicy::DYNAMIC {
            // clear the cache
            self.d_cache.borrow_mut().clear();
        }
        t.eqNode(&TNode::from(s))
    }

    /// The term context, which its owner keeps while this generator is used.
    fn termContext(&self) -> Option<Rc<dyn TermContext>> {
        self.d_tcontext
            .as_ref()
            .map(|w| w.upgrade().expect("term context outlived its owner"))
    }

    /// A new lazy proof whose default generator is d_proof.
    fn mkLazyProof(&self, name: &str) -> LazyCDProof {
        let env = self.d_env.env();
        let dpg: Rc<dyn ProofGenerator> = self.d_proof.clone();
        LazyCDProof::new(
            &Self::proofNodeManager(&env),
            Some(&dpg),
            None,
            name,
            true,
            true,
        )
    }

    /// Get the proof of n = n', where n' is the result of rewriting n.
    pub fn getProofForRewriting(&self, n: &Node) -> Pf {
        let lpf = self.mkLazyProof(&format!("{}::LazyCDProofRew", self.d_name));
        let tc = self.termContext();
        let conc = self.getProofForRewriting_pf(n, &lpf, tc.as_deref());
        if conc[1] == *n {
            lpf.addStep(
                &conc,
                ProofRule::REFL,
                &[],
                std::slice::from_ref(n),
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
        lpf.getProofFor(&conc)
    }

    /// Adds to pf the steps that prove t = t', where t' is the result of
    /// rewriting t, and returns t = t'.
    fn getProofForRewriting_pf(
        &self,
        t: &Node,
        pf: &LazyCDProof,
        tctx: Option<&dyn TermContext>,
    ) -> Node {
        let nm = self.d_env.nodeManager();
        // Invariant: if visited[hash(t)] = s or rewritten[hash(t)] = s and t,s
        // are distinct, then pf is able to generate a proof of t=s. We must
        // Node in the domains of the maps below due to hashing creating new
        // (SEXPR) nodes.

        // the final rewritten form of terms
        let mut visited: HashMap<Node, Node> = HashMap::default();
        // the rewritten form of terms we have processed so far
        let mut rewritten: HashMap<Node, Node> = HashMap::default();
        // if provided, we use term context for cache
        let mut visitctx: Option<TCtxStack> = None;
        // otherwise, visit is used if we don't have a term context
        let mut visit: Vec<Node> = Vec::new();
        let tinitialHash;
        if let Some(tc) = tctx {
            let mut stack = TCtxStack::new(tc);
            stack.pushInitial(t);
            visitctx = Some(stack);
            tinitialHash = computeNodeHash(t, tc.initialValue());
        } else {
            visit.push(t.clone());
            tinitialHash = t.clone();
        }
        let mut cur;
        let mut curCVal = 0;
        let mut curHash;
        loop {
            // pop the top element
            if let Some(stack) = visitctx.as_mut() {
                let curPair = stack.getCurrent();
                cur = curPair.0;
                curCVal = curPair.1;
                curHash = computeNodeHash(&cur, curCVal);
                stack.pop();
            } else {
                cur = visit.pop().unwrap();
                curHash = cur.clone();
            }
            // has the proof for cur been cached?
            let cached = self.d_cache.borrow().get(&curHash).cloned();
            if let Some(cpf) = cached {
                let res = cpf.getResult();
                Assert!(res.getKind() == Kind::EQUAL);
                Assert!(!res[1].isNull());
                visited.insert(curHash, Node::from(&res[1]));
                pf.addProof(&cpf, CDPOverwrite::ASSUME_ONLY, false);
            } else if !visited.contains_key(&curHash) {
                visited.insert(curHash.clone(), Node::null());
                // did we rewrite the current node (at pre-rewrite)?
                let rcur = self.getRewriteStepInternal(&curHash, true);
                if !rcur.isNull() {
                    // d_proof has a proof of cur = rcur. Hence there is
                    // nothing to do here, as pf will reference d_proof to get
                    // its proof.
                    if self.d_policy == TConvPolicy::FIXPOINT {
                        // It may be the case that rcur also rewrites, thus we
                        // cannot assign the final rewritten form for cur yet.
                        // Instead we revisit cur after finishing visiting rcur.
                        rewritten.insert(curHash.clone(), rcur.clone());
                        if let Some(stack) = visitctx.as_mut() {
                            stack.push(&cur, curCVal);
                            stack.push(&rcur, curCVal);
                        } else {
                            visit.push(cur.clone());
                            visit.push(rcur.clone());
                        }
                    } else {
                        Assert!(self.d_policy == TConvPolicy::ONCE);
                        // not rewriting again, rcur is final
                        Assert!(!rcur.isNull());
                        visited.insert(curHash.clone(), rcur.clone());
                        self.doCache(&curHash, &cur, &rcur, pf);
                    }
                } else if let Some(stack) = visitctx.as_mut() {
                    stack.push(&cur, curCVal);
                    // visit operator if apply uf
                    if self.d_rewriteOps && cur.getKind() == Kind::APPLY_UF {
                        stack.pushOp(&cur, curCVal);
                    }
                    stack.pushChildren(&cur, curCVal);
                } else {
                    visit.push(cur.clone());
                    // visit operator if apply uf
                    if self.d_rewriteOps && cur.getKind() == Kind::APPLY_UF {
                        visit.push(cur.getOperator());
                    }
                    for i in 0..cur.getNumChildren() {
                        visit.push(Node::from(&cur[i]));
                    }
                }
            } else if visited[&curHash].isNull() {
                if let Some(rcur) = rewritten.get(&curHash).cloned() {
                    // only can generate partially rewritten nodes when rewrite
                    // again is true.
                    Assert!(self.d_policy != TConvPolicy::ONCE);
                    // if it was rewritten, check the status of the rewritten
                    // node, which should be finished now
                    let mut rcurHash = rcur.clone();
                    if tctx.is_some() {
                        rcurHash = computeNodeHash(&rcur, curCVal);
                    }
                    Assert!(cur != rcur);
                    // the final rewritten form of cur is the final form of rcur
                    let rcurFinal = visited.entry(rcurHash).or_default().clone();
                    Assert!(!rcurFinal.isNull());
                    if rcurFinal != rcur {
                        // must connect via TRANS
                        let pfChildren = vec![
                            cur.eqNode(&TNode::from(&rcur)),
                            rcur.eqNode(&TNode::from(&rcurFinal)),
                        ];
                        let result = cur.eqNode(&TNode::from(&rcurFinal));
                        pf.addStep(
                            &result,
                            ProofRule::TRANS,
                            &pfChildren,
                            &[],
                            false,
                            CDPOverwrite::ASSUME_ONLY,
                        );
                    }
                    visited.insert(curHash.clone(), rcurFinal.clone());
                    self.doCache(&curHash, &cur, &rcurFinal, pf);
                } else {
                    let mut ret = cur.clone();
                    let mut retHash = curHash.clone();
                    let mut childChanged = false;
                    let mut children: Vec<Node> = Vec::new();
                    let ck = cur.getKind();
                    if self.d_rewriteOps && ck == Kind::APPLY_UF {
                        // the operator of APPLY_UF is visited
                        let cop = cur.getOperator();
                        let key = if let Some(tc) = tctx {
                            let coval = tc.computeValueOp(&TNode::from(&cur), curCVal);
                            computeNodeHash(&cop, coval)
                        } else {
                            cop.clone()
                        };
                        let it = visited.get(&key);
                        Assert!(it.is_some());
                        let it = it.unwrap();
                        Assert!(!it.isNull());
                        childChanged = childChanged || cop != *it;
                        children.push(it.clone());
                    } else if cur.getMetaKind() == metakind::PARAMETERIZED {
                        // all other parametrized operators are unchanged
                        children.push(cur.getOperator());
                    }
                    // get the results of the children
                    if let Some(tc) = tctx {
                        for i in 0..cur.getNumChildren() {
                            let cn = Node::from(&cur[i]);
                            let cnval = tc.computeValue(&TNode::from(&cur), curCVal, i);
                            let cnHash = computeNodeHash(&cn, cnval);
                            let it = visited.get(&cnHash);
                            Assert!(it.is_some());
                            let it = it.unwrap();
                            Assert!(!it.isNull());
                            childChanged = childChanged || cn != *it;
                            children.push(it.clone());
                        }
                    } else {
                        // can use simple loop if not term-context-sensitive
                        for i in 0..cur.getNumChildren() {
                            let cn = Node::from(&cur[i]);
                            let it = visited.get(&cn);
                            Assert!(it.is_some());
                            let it = it.unwrap();
                            Assert!(!it.isNull());
                            childChanged = childChanged || cn != *it;
                            children.push(it.clone());
                        }
                    }
                    if childChanged {
                        ret = nm.mkNode(ck, &children);
                        rewritten.insert(curHash.clone(), ret.clone());
                        // congruence to show (cur = ret)
                        let mut pfChildren: Vec<Node> = Vec::new();
                        let mut pfArgs: Vec<Node> = Vec::new();
                        let mut congRule = getCongRule(&cur, &mut pfArgs);
                        let mut startIndex = 0;
                        if cur.isClosure() {
                            // Closures always provide the bound variable list
                            // as an argument. We skip the bound variable list
                            // and add it as an argument.
                            startIndex = 1;
                            // The variable list should never change.
                            Assert!(cur[0] == ret[0]);
                        } else if ck == Kind::APPLY_UF && children[0] != cur.getOperator() {
                            congRule = ProofRule::HO_CONG;
                            pfArgs.clear();
                            pfArgs.push(<dyn ProofRuleChecker>::mkKindNode(&nm, Kind::APPLY_UF));
                            pfChildren.push(cur.getOperator().eqNode(&TNode::from(&children[0])));
                        }
                        for i in startIndex..cur.getNumChildren() {
                            if cur[i] == ret[i] {
                                // ensure REFL proof for unchanged children
                                let ci = Node::from(&cur[i]);
                                pf.addStep(
                                    &ci.eqNode(&cur[i]),
                                    ProofRule::REFL,
                                    &[],
                                    std::slice::from_ref(&ci),
                                    false,
                                    CDPOverwrite::ASSUME_ONLY,
                                );
                            }
                            pfChildren.push(Node::from(&cur[i]).eqNode(&ret[i]));
                        }
                        let result = cur.eqNode(&TNode::from(&ret));
                        pf.addStep(
                            &result,
                            congRule,
                            &pfChildren,
                            &pfArgs,
                            false,
                            CDPOverwrite::ASSUME_ONLY,
                        );
                        // must update the hash
                        retHash = ret.clone();
                        if tctx.is_some() {
                            retHash = computeNodeHash(&ret, curCVal);
                        }
                    } else if tctx.is_some() {
                        // now we need the hash
                        retHash = computeNodeHash(&cur, curCVal);
                    }
                    // did we rewrite ret (at post-rewrite)?
                    let rret = self.getRewriteStepInternal(&retHash, false);
                    if !rret.isNull() && self.d_policy == TConvPolicy::FIXPOINT {
                        // d_proof should have a proof of ret = rret, hence
                        // nothing to do here, for the same reasons as above.
                        // It also may be the case that rret rewrites, hence we
                        // must revisit ret.
                        rewritten.insert(retHash, rret.clone());
                        if let Some(stack) = visitctx.as_mut() {
                            if cur != ret {
                                stack.push(&cur, curCVal);
                            }
                            stack.push(&ret, curCVal);
                            stack.push(&rret, curCVal);
                        } else {
                            if cur != ret {
                                visit.push(cur.clone());
                            }
                            visit.push(ret.clone());
                            visit.push(rret.clone());
                        }
                    } else {
                        // If we changed due to congruence, and then rewrote,
                        // then we require a trans step to connect here
                        if !rret.isNull() && childChanged {
                            let pfChildren = vec![
                                cur.eqNode(&TNode::from(&ret)),
                                ret.eqNode(&TNode::from(&rret)),
                            ];
                            let result = cur.eqNode(&TNode::from(&rret));
                            pf.addStep(
                                &result,
                                ProofRule::TRANS,
                                &pfChildren,
                                &[],
                                false,
                                CDPOverwrite::ASSUME_ONLY,
                            );
                        }
                        // take its rewrite if it rewrote and we have ONCE
                        // rewriting policy
                        if !rret.isNull() {
                            ret = rret;
                        }
                        // it is final
                        Assert!(!ret.isNull());
                        visited.insert(curHash.clone(), ret.clone());
                        self.doCache(&curHash, &cur, &ret, pf);
                    }
                }
            }
            let done = match visitctx.as_ref() {
                Some(stack) => stack.empty(),
                None => visit.is_empty(),
            };
            if done {
                break;
            }
        }
        Assert!(visited.contains_key(&tinitialHash));
        Assert!(!visited[&tinitialHash].isNull());
        // return the conclusion of the overall proof
        t.eqNode(&TNode::from(&visited[&tinitialHash]))
    }

    /// Proof generation for the rewrite of cur, if the policy caches.
    fn doCache(&self, curHash: &Node, cur: &Node, r: &Node, pf: &LazyCDProof) {
        if self.d_cpolicy != TConvCachePolicy::NEVER {
            let eq = cur.eqNode(&TNode::from(r));
            let p = pf.getProofFor(&eq);
            self.d_cache.borrow_mut().insert(curHash.clone(), p);
        }
    }

    /// Get rewrite step for (hash value of) term.
    fn getRewriteStepInternal(&self, t: &Node, isPre: bool) -> Node {
        let rm = if isPre {
            &self.d_preRewriteMap
        } else {
            &self.d_postRewriteMap
        };
        match rm.find(t) {
            Some(it) => it.get().clone(),
            None => Node::null(),
        }
    }

    /// Print for debugging the rewrite steps that are provided by this class
    fn toStringDebug(&self) -> String {
        format!(
            "{} (policy={}, cache policy={}{})",
            self.identify(),
            self.d_policy,
            self.d_cpolicy,
            if self.d_tcontext.is_some() {
                ", term-context-sensitive"
            } else {
                ""
            }
        )
    }
}

impl ProofGenerator for TConvProofGenerator {
    /// Get the proof for formula f, which must be an equality t = t' where t'
    /// is the result of rewriting t.
    fn getProofFor(&self, f: &Node) -> Option<Pf> {
        if f.getKind() != Kind::EQUAL {
            Unhandled!(
                "TConvProofGenerator::getProofFor: {}: fail, non-equality {}",
                self.identify(),
                f.toString()
            );
        }
        // we use the existing proofs
        let lpf = self.mkLazyProof(&format!("{}::LazyCDProof", self.d_name));
        if f[0] == f[1] {
            lpf.addStep(
                f,
                ProofRule::REFL,
                &[],
                &[Node::from(&f[0])],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        } else {
            let tc = self.termContext();
            let conc = self.getProofForRewriting_pf(&Node::from(&f[0]), &lpf, tc.as_deref());
            if conc != *f {
                Assert!(conc.getKind() == Kind::EQUAL && conc[0] == f[0]);
                Unhandled!(
                    "TConvProofGenerator::getProofFor: {}: failed, mismatch\n                   source: {}\n     requested conclusion: {}\nconclusion from generator: {}\n",
                    self.toStringDebug(),
                    f[0].toString(),
                    f[1].toString(),
                    conc[1].toString()
                );
            }
        }
        Some(lpf.getProofFor(f))
    }

    fn identify(&self) -> String {
        self.d_name.clone()
    }
}
