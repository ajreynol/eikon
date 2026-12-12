//! Port of src/theory/trust_substitutions.{h,cpp}: a layer on top of
//! SubstitutionMap that tracks proofs.
//!
//! The map gives itself out as the proof generator of what it rewrites
//! (`this`), so its constructor returns an `Rc` (docs/porting.md, "Mutual
//! references"). Tracing is not ported.

use std::cell::RefCell;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::context::cdhashmap::CDHashMap;
use crate::context::cdlist::CDList;
use crate::context::context::Context;
use crate::expr::bound_var_id::BoundVarId;
use crate::expr::bound_var_manager::BoundVarManager;
use crate::expr::node_algorithm::{getFreeVariables, hasSubterm};
use crate::expr::node_converter::{NodeConverter, NodeConverter_data};
use crate::proof::conv_proof_generator::{TConvCachePolicy, TConvPolicy, TConvProofGenerator};
use crate::proof::lazy_proof::LazyCDProof;
use crate::proof::method_id::MethodId;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node::Pf;
use crate::proof::proof_set::CDProofSet;
use crate::proof::theory_proof_step_buffer::TheoryProofStepBuffer;
use crate::proof::trust_id::TrustId;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::rewriter::Rewriter;
use crate::theory::substitutions::SubstitutionMap;
use crate::util::hash::HashSet;
use crate::{AlwaysAssert, Assert, Kind, Node, NodeManager, ProofRule, TNode};

type NodeUIntMap = CDHashMap<Node, usize>;

/// A layer on top of SubstitutionMap that tracks proofs.
pub struct TrustSubstitutionMap {
    /// eikon: this map, which it gives out as a proof generator (`this`).
    d_this: Weak<TrustSubstitutionMap>,
    base: EnvObj,
    /// The context used here
    d_ctx: Weak<Context>,
    /// The substitution map
    d_subs: SubstitutionMap,
    /// A context-dependent list of trust nodes
    d_tsubs: CDList<TrustNode>,
    /// Theory proof step buffer
    d_tspb: Option<TheoryProofStepBuffer>,
    /// A lazy proof for substitution steps
    d_subsPg: Option<Rc<LazyCDProof>>,
    /// A lazy proof for apply steps
    d_applyPg: Option<Rc<LazyCDProof>>,
    /// A context-dependent list of LazyCDProof, allocated for internal steps.
    d_helperPf: Option<CDProofSet<LazyCDProof>>,
    /// Name for debugging
    d_name: String,
    /// The placeholder trusted ProofRule identifier for calls to
    /// addSubstitution that are not given proof generators.
    d_trustId: TrustId,
    /// The method id for which form of substitution to apply
    d_ids: MethodId,
    /// Map from solved equalities to the size of d_tsubs at the time they
    /// were concluded. Notice this is required so that we can reconstruct
    /// proofs for substitutions after they have become invalidated by later
    /// calls to addSubstitution. For example, if we call:
    ///   addSubstitution x -> y
    ///   addSubstitution z -> w
    ///   apply f(x), returns f(y)
    ///   addSubstitution y -> w
    /// We map (= (f x) (f y)) to index 2, since we only should apply the
    /// first two substitutions but not the third when asked to prove this
    /// equality.
    d_eqtIndex: NodeUIntMap,
    /// The definitions, see addDefinition
    d_defs: CDHashMap<Node, Node>,
    /// The proof generators of the definitions
    d_defPgs: CDHashMap<Node, Option<Weak<dyn ProofGenerator>>>,
    /// The equalities whose proofs are being constructed, for detecting
    /// cycles
    d_proving: RefCell<HashSet<Node>>,
}

impl Drop for TrustSubstitutionMap {
    fn drop(&mut self) {
        // C++ destroys members in reverse declaration order (docs/porting.md,
        // "Order of destruction"): those after d_tsubs are released here.
        // Rust then drops d_subs before d_tsubs, whose equalities hold the
        // substituted terms of d_subs, so that only nodes of d_subs's cache
        // can be freed before rather than after those equalities.
        self.d_proving.get_mut().clear();
        self.d_defPgs.clear();
        self.d_defs.clear();
        self.d_eqtIndex.clear();
        drop(self.d_helperPf.take());
        drop(self.d_applyPg.take());
        drop(self.d_subsPg.take());
        drop(self.d_tspb.take());
    }
}

impl TrustSubstitutionMap {
    pub fn new(
        env: &Rc<Env>,
        c: &Context,
        name: Option<&str>,
        trustId: Option<TrustId>,
        ids: Option<MethodId>,
    ) -> Rc<Self> {
        let pnm = env.getProofNodeManager();
        Rc::new_cyclic(|this| {
            let mut tsm = TrustSubstitutionMap {
                d_this: this.clone(),
                base: EnvObj::new(env),
                d_ctx: Rc::downgrade(&c.this()),
                d_subs: SubstitutionMap::new(Some(c)),
                d_tsubs: CDList::new(c, None, None),
                d_tspb: None,
                d_subsPg: None,
                d_applyPg: None,
                d_helperPf: None,
                d_name: name.unwrap_or("TrustSubstitutionMap").to_owned(),
                d_trustId: trustId.unwrap_or(TrustId::UNKNOWN_PREPROCESS_LEMMA),
                d_ids: ids.unwrap_or(MethodId::SB_DEFAULT),
                d_eqtIndex: CDHashMap::new(c),
                d_defs: CDHashMap::new(c),
                d_defPgs: CDHashMap::new(c),
                d_proving: RefCell::default(),
            };
            if let Some(pnm) = pnm {
                tsm.d_tspb = Some(TheoryProofStepBuffer::new(
                    Some(&pnm.getChecker()),
                    None,
                    None,
                ));
                tsm.d_subsPg = Some(Rc::new(LazyCDProof::new(
                    &pnm,
                    None,
                    Some(c),
                    "TrustSubstitutionMap::subsPg",
                    true,
                    true,
                )));
                tsm.d_applyPg = Some(Rc::new(LazyCDProof::new(
                    &pnm,
                    None,
                    Some(c),
                    "TrustSubstitutionMap::applyPg",
                    true,
                    true,
                )));
                tsm.d_helperPf = Some(CDProofSet::new(env, c, None));
            }
            tsm
        })
    }

    /// eikon: this map, as cvc5's `this`.
    fn this(&self) -> Rc<TrustSubstitutionMap> {
        self.d_this.get()
    }

    /// Add substitution x -> t, where pg can provide a closed proof of (= x t)
    /// in the remainder of this user context.
    pub fn addSubstitution(&self, x: &TNode, t: &TNode, pg: Option<&Rc<dyn ProofGenerator>>) {
        self.d_subs.addSubstitution(x, t, None);
        if self.isProofEnabled() {
            let tnl = TrustNode::mkTrustRewrite(&Node::from(x), &Node::from(t), pg);
            self.d_tsubs.push_back(&tnl);
            // add to lazy proof
            self.subsPg().addLazyStep_trusted(
                &tnl.getProven(),
                pg,
                self.d_trustId,
                false,
                "LazyCDProof::addLazyStep",
                false,
            );
        }
    }

    /// Add substitution x -> t from a single proof step with rule id, no
    /// children and arguments args.
    pub fn addSubstitution_rule(
        &self,
        x: &TNode,
        t: &TNode,
        id: ProofRule,
        children: &[Node],
        args: &[Node],
    ) {
        if !self.isProofEnabled() {
            self.addSubstitution(x, t, None);
            return;
        }
        let stepPg = self.allocateProof();
        let eq = x.eqNode(t);
        stepPg.addStep(&eq, id, children, args, false, CDPOverwrite::ASSUME_ONLY);
        let stepPg: Rc<dyn ProofGenerator> = stepPg;
        self.addSubstitution(x, t, Some(&stepPg));
    }

    /// Add substitution x -> t, which was derived from the proven field of
    /// trust node tn. In other words, (= x t) is the solved form of
    /// tn.getProven(). This method is a helper function for methods (e.g.
    /// ppAssert) that put literals into solved form. It should be the case
    /// that (= x t) and tn.getProven() can be shown equivalent by rewriting.
    ///
    /// This ensures that we add a substitution with a proof based on
    /// transforming the tn.getProven() to (= x t) if tn has a non-null
    /// proof generator; otherwise if tn has no proof generator we simply add
    /// the substitution.
    ///
    /// @return The proof generator that can prove (= x t) from
    /// tn.getProven(), or null if tn has no proof generator.
    pub fn addSubstitutionSolved(
        &self,
        x: &TNode,
        t: &TNode,
        tn: &TrustNode,
    ) -> Option<Rc<dyn ProofGenerator>> {
        let Some(tnGen) = tn.getGenerator().filter(|_| self.isProofEnabled()) else {
            // no generator or not proof enabled, nothing to do
            self.addSubstitution(x, t, None);
            return None;
        };
        let eq = x.eqNode(t);
        let proven = tn.getProven();
        // notice that this checks syntactic equality, not CDProof::isSame
        // since tn.getGenerator() is not necessarily robust to symmetry.
        if eq == proven {
            // no rewrite required, just use the generator
            self.addSubstitution(x, t, Some(&tnGen));
            return Some(tnGen);
        }
        let solvePg = self.allocateProof();
        let tspb = self.tspb();
        // Try to transform tn.getProven() to (= x t) here, if necessary
        if !tspb.applyPredTransform(&proven, &eq, &[], None, None, None, None) {
            // failed to rewrite, we add a trust step which assumes eq is
            // provable from proven, and proceed as normal.
            let seq = proven.eqNode(&eq);
            tspb.addTrustedStep(TrustId::SUBS_EQ, &[], &[], &seq);
            tspb.addStep(ProofRule::EQ_RESOLVE, &[proven.clone(), seq], &[], &eq);
        }
        solvePg.addSteps(tspb, false, CDPOverwrite::ASSUME_ONLY);
        tspb.clear();
        // link the given generator
        solvePg.addLazyStep(&proven, &tnGen, false, "LazyCDProof::addLazyStep", false);
        let solvePg: Rc<dyn ProofGenerator> = solvePg;
        self.addSubstitution(x, t, Some(&solvePg));
        Some(solvePg)
    }

    /// Add definition x -> q, where q is a quantified formula
    /// forall xs. (x xs) = s. Fully applied occurrences (x ts) are expanded
    /// to s[ts/xs] via instances of q, and the substitution for x is not
    /// used. It is required that x is always applied, which is ensured in
    /// logics that are not higher-order by IllegalChecker.
    pub fn addDefinition(&self, x: &TNode, q: &TNode, pg: Option<&Rc<dyn ProofGenerator>>) {
        Assert!(
            q.getKind() == Kind::FORALL
                && q[1].getKind() == Kind::EQUAL
                && q[1][0].getKind() == Kind::APPLY_UF
                && q[1][0].getOperator() == *x
        );
        self.d_defs.index(&Node::from(x)).set(&Node::from(q));
        self.d_defPgs
            .index(&Node::from(x))
            .set(&pg.map(Rc::downgrade));
    }

    /// Add substitutions from trust substitution map t. This adds all
    /// substitutions from the map t and carries over its information about
    /// proofs.
    pub fn addSubstitutions(&self, t: &TrustSubstitutionMap) {
        if !self.isProofEnabled() {
            // just use the basic utility
            self.d_subs.addSubstitutions(t.get(), None);
            return;
        }
        // call addSubstitution above in sequence
        for i in 0..t.d_tsubs.size() {
            let tns = t.d_tsubs.index(i).clone();
            let proven = tns.getProven();
            self.addSubstitution(&proven[0], &proven[1], tns.getGenerator().as_ref());
        }
    }

    /// Apply substitutions in this class to node n. Returns a trust node
    /// proving n = n*sigma, where the proof generator is provided by this
    /// class (when proofs are enabled). If a non-null rewriter is provided,
    /// the result of the substitution is rewritten.
    pub fn applyTrusted(&self, n: &Node, r: Option<&Rewriter>) -> TrustNode {
        // We expand definitions first, which ensures that the result
        // coincides with the one we prove in getProofFor.
        let ns = self.d_subs.apply(&self.expandDefinitions(n, false).0, r);
        if *n == ns {
            // no change
            return TrustNode::null();
        }
        if !self.isProofEnabled() {
            // no proofs, use null generator
            return TrustNode::mkTrustRewrite(n, &ns, None);
        }
        let eq = n.eqNode(&ns);
        // If we haven't already stored an index, remember the index.
        // Otherwise, a (possibly shorter) prefix of the substitution already
        // suffices to show eq
        if self.d_eqtIndex.find(&eq).is_none() {
            self.d_eqtIndex.index(&eq).set(&self.d_tsubs.size());
        }
        // this class will provide a proof if asked
        let this: Rc<dyn ProofGenerator> = self.this();
        TrustNode::mkTrustRewrite(n, &ns, Some(&this))
    }

    /// Same as above, without proofs
    pub fn apply(&self, n: &Node, r: Option<&Rewriter>) -> Node {
        self.d_subs.apply(n, r)
    }

    /// Expand the fully applied occurrences of definitions in n (see
    /// addDefinition). Returns the result, and a proof of the equality
    /// between n and the result if withProof is true and n was changed.
    pub fn expandDefinitions(&self, n: &Node, withProof: bool) -> (Node, Option<Pf>) {
        if self.d_defs.empty() {
            return (n.clone(), None);
        }
        let de = DefinitionExpander::new(&self.base.nodeManager(), &self.d_defs);
        let nexp = de.convert(n, None);
        if !withProof || nexp == *n {
            return (nexp, None);
        }
        // --------------------- from d_defPgs
        // forall xs. (f xs) = s
        // --------------------- INSTANTIATE (after EQ_RESOLVE with
        // (f ts) = s[ts/xs]     ALPHA_EQUIV if bound variables in s must be
        //                       renamed)
        // which are used as rewrite steps for proving n = nexp by
        // congruence.
        let env = self.base.env();
        let lcp = Rc::new(LazyCDProof::new(
            &self.proofNodeManager(),
            None,
            None,
            "LazyCDProof",
            true,
            true,
        ));
        let tcg = TConvProofGenerator::new(
            &env,
            None,
            Some(TConvPolicy::ONCE),
            Some(TConvCachePolicy::NEVER),
            Some("TrustSubstitutionMap::expand"),
            None,
            Some(true),
        );
        let lcpGen: Rc<dyn ProofGenerator> = lcp.clone();
        for Instance {
            d_q: q,
            d_inst: inst,
            d_alphaArgs: alphaArgs,
        } in de.d_insts.borrow().iter()
        {
            let f = inst[0].getOperator();
            let qf = self.d_defs.find(&f).unwrap().get().clone();
            let pg = self.d_defPgs.find(&f).unwrap().get().clone();
            lcp.addLazyStep_trusted(
                &qf,
                pg.map(|pg| pg.get()).as_ref(),
                TrustId::NONE,
                false,
                "LazyCDProof::addLazyStep",
                false,
            );
            if !alphaArgs.is_empty() {
                let eq = qf.eqNode(q);
                lcp.addStep(
                    &eq,
                    ProofRule::ALPHA_EQUIV,
                    &[],
                    alphaArgs,
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                lcp.addStep(
                    q,
                    ProofRule::EQ_RESOLVE,
                    &[qf.clone(), eq],
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
            }
            let ts: Vec<Node> = (&inst[0]).into_iter().map(Node::from).collect();
            lcp.addStep(
                inst,
                ProofRule::INSTANTIATE,
                std::slice::from_ref(q),
                &[self.base.nodeManager().mkNode(Kind::SEXPR, &ts[..])],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            tcg.addRewriteStep(
                &Node::from(&inst[0]),
                &Node::from(&inst[1]),
                Some(&lcpGen),
                Some(false),
                None,
                None,
                None,
            );
        }
        let pf = tcg.getProofForRewriting(n);
        (nexp, Some(pf))
    }

    /// Get the proof for formula f
    pub fn getProofFor(&self, eq: &Node) -> Option<Pf> {
        Assert!(eq.getKind() == Kind::EQUAL);
        let n = Node::from(&eq[0]);
        let ns = Node::from(&eq[1]);
        let subsPg = self.subsPg();
        let applyPg = self.applyPg();
        // Easy case: if n is in the domain of the substitution, maybe it is
        // already a proof in the substitution proof generator. This is
        // moreover required to avoid cyclic proofs below. For example, if
        // { x -> 5 } is a substitution, and we are asked to transform x,
        // resulting in 5, we hence must provide a proof of (= x 5) based on
        // the substitution. However, it must be the case that (= x 5) is a
        // proven fact of the substitution generator. Hence we avoid a proof
        // that looks like:
        // ---------- from d_subsPg
        // (= x 5)
        // ---------- MACRO_SR_EQ_INTRO{x}
        // (= x 5)
        // by taking the premise proof directly.
        if subsPg.hasStep(eq) || subsPg.hasGenerator(eq) {
            return Some(subsPg.getProofFor(eq));
        }
        AlwaysAssert!(
            !self.d_proving.borrow().contains(eq),
            "Repeat getProofFor in TrustSubstitutionMap {}",
            eq.toString()
        );
        self.d_proving.borrow_mut().insert(eq.clone());
        let it = self.d_eqtIndex.find(eq);
        Assert!(it.is_some());
        let index = *it.expect("an equality that applyTrusted made").get();
        // Expand applications of definitions based on instances of their
        // quantified formula, which do not contribute to the substitution
        // below.
        let (nexp, pfExp) = self.expandDefinitions(&n, true);
        let cs = self.getSubstitution(index);
        Assert!(*eq != cs);
        let mut pfChildren: Vec<Node> = Vec::new();
        if !cs.isConst() {
            // note that cs may be an AND node, in which case it specifies
            // multiple substitutions
            pfChildren.push(cs.clone());
            // connect substitution generator into apply generator
            let subsGen: Rc<dyn ProofGenerator> = subsPg.clone();
            applyPg.addLazyStep(&cs, &subsGen, false, "LazyCDProof::addLazyStep", false);
        }
        // We use fixpoint as the substitution-apply identifier. Notice that
        // it suffices to use SBA_SEQUENTIAL here, but SBA_FIXPOINT is
        // typically more efficient. This is because for substitution of size
        // n, sequential substitution can either be implemented as n
        // traversals of the term to apply the substitution to, or a single
        // traversal of the term, but n^2/2 traversals of the range of the
        // substitution to prepare a simultaneous substitution. Both of these
        // options are inefficient. Note that we expect this rule to succeed,
        // so useExpected is set to true.
        let tspb = self.tspb();
        if !tspb.applyEqIntro(
            &nexp,
            &ns,
            &pfChildren,
            Some(self.d_ids),
            Some(MethodId::SBA_FIXPOINT),
            Some(MethodId::RW_REWRITE),
            Some(true),
        ) {
            // if we fail for any reason, we must use a trusted step instead
            tspb.addTrustedStep(TrustId::SUBS_MAP, &pfChildren, &[], &nexp.eqNode(&ns));
        }
        // -------        ------- from external proof generators
        // x1 = t1 ...    xn = tn
        // ----------------------- AND_INTRO
        //   ...
        // --------- MACRO_SR_EQ_INTRO (or TRUST_SUBS_MAP if we failed above)
        // n == ns
        // add it to the apply proof generator.
        //
        // Notice that we use a single child to MACRO_SR_EQ_INTRO here. This
        // is an optimization motivated by the fact that n may be large and
        // reused many time. For instance, if this class is being used to
        // track substitutions derived during non-clausal simplification
        // during preprocessing, it is a fixed (possibly) large substitution
        // applied to many terms. Having a single child saves us from creating
        // many proofs with n children, where notice this proof is reused.
        applyPg.addSteps(tspb, false, CDPOverwrite::ASSUME_ONLY);
        tspb.clear();
        if let Some(pfExp) = &pfExp {
            applyPg.addProof(pfExp, CDPOverwrite::ASSUME_ONLY, false);
            if nexp != ns {
                applyPg.addStep(
                    eq,
                    ProofRule::TRANS,
                    &[pfExp.getResult(), nexp.eqNode(&ns)],
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
            }
        }
        let ret = applyPg.getProofFor(eq);
        self.d_proving.borrow_mut().remove(eq);
        Some(ret)
    }

    /// Identify
    pub fn identify(&self) -> String {
        self.d_name.clone()
    }

    pub fn get(&self) -> &SubstitutionMap {
        &self.d_subs
    }

    /// Are proofs enabled?
    fn isProofEnabled(&self) -> bool {
        self.d_subsPg.is_some()
    }

    /// Get the substitution up to index, excluding definitions (see
    /// addDefinition)
    fn getSubstitution(&self, index: usize) -> Node {
        Assert!(index <= self.d_tsubs.size());
        let mut csubsChildren: Vec<Node> = Vec::new();
        for i in 0..index {
            let eq = self.d_tsubs.index(i).getProven();
            if self.d_defs.find(&Node::from(&eq[0])).is_none() {
                csubsChildren.push(eq);
            }
        }
        csubsChildren.reverse();
        let cs = self.base.nodeManager().mkAnd(&csubsChildren);
        if cs.getKind() == Kind::AND {
            self.subsPg().addStep(
                &cs,
                ProofRule::AND_INTRO,
                &csubsChildren,
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
        cs
    }

    /// eikon: the members that exist when proofs are enabled.
    fn tspb(&self) -> &TheoryProofStepBuffer {
        self.d_tspb.as_ref().expect("proofs are enabled")
    }
    fn subsPg(&self) -> &Rc<LazyCDProof> {
        self.d_subsPg.as_ref().expect("proofs are enabled")
    }
    fn applyPg(&self) -> &Rc<LazyCDProof> {
        self.d_applyPg.as_ref().expect("proofs are enabled")
    }
    fn proofNodeManager(&self) -> Rc<crate::proof::proof_node_manager::ProofNodeManager> {
        self.base
            .env()
            .getProofNodeManager()
            .expect("proofs are enabled")
    }
    /// `d_helperPf->allocateProof(nullptr, d_ctx)`
    fn allocateProof(&self) -> Rc<LazyCDProof> {
        let ctx = self.d_ctx.get();
        self.d_helperPf
            .as_ref()
            .expect("proofs are enabled")
            .allocateProof(|env, name| {
                LazyCDProof::new(
                    &env.getProofNodeManager().expect("proofs are enabled"),
                    None,
                    Some(&ctx),
                    name,
                    true,
                    true,
                )
            })
    }
}

impl ProofGenerator for TrustSubstitutionMap {
    fn getProofFor(&self, f: &Node) -> Option<Pf> {
        TrustSubstitutionMap::getProofFor(self, f)
    }
    fn identify(&self) -> String {
        TrustSubstitutionMap::identify(self)
    }
}

/// An instance (= (f ts) s[ts/xs]) used for expansion
struct Instance {
    /// The instantiated formula, the definition of f up to renaming
    d_q: Node,
    /// The instance
    d_inst: Node,
    /// If d_q was renamed, the arguments to ALPHA_EQUIV justifying this
    d_alphaArgs: Vec<Node>,
}

/// Expands applications of defined functions, see addDefinition.
struct DefinitionExpander<'a> {
    base: NodeConverter_data,
    d_insts: RefCell<Vec<Instance>>,
    d_defs: &'a CDHashMap<Node, Node>,
}

impl<'a> DefinitionExpander<'a> {
    fn new(nm: &NodeManager, defs: &'a CDHashMap<Node, Node>) -> Self {
        Self {
            base: NodeConverter_data::new(nm, None),
            d_insts: RefCell::default(),
            d_defs: defs,
        }
    }
}

impl NodeConverter for DefinitionExpander<'_> {
    fn NodeConverter_data(&self) -> &NodeConverter_data {
        &self.base
    }
    fn postConvert(&self, n: &Node) -> Node {
        if n.getKind() != Kind::APPLY_UF {
            return n.clone();
        }
        let Some(it) = self.d_defs.find(&n.getOperator()) else {
            return n.clone();
        };
        let mut q = it.get().clone();
        let vars: Vec<Node> = (&q[0]).into_iter().map(Node::from).collect();
        let mut fvs: HashSet<Node> = HashSet::default();
        getFreeVariables(n, &mut fvs);
        let mut rvars: Vec<Node> = Vec::new();
        let mut rnew: Vec<Node> = Vec::new();
        let mut alphaArgs: Vec<Node> = Vec::new();
        let nm = n.getNodeManager();
        let bvm = nm.getBoundVarManager();
        for v in &fvs {
            if !vars.contains(v) && hasSubterm(&q[1][1], v, None) {
                // v would be captured by a binder in q, rename the binder.
                // Note this is deterministic, so that applying and proving
                // agree.
                let mut vn;
                let mut i = 0;
                loop {
                    let cacheVal = BoundVarManager::getCacheValue_pair_index(&q, v, i);
                    i += 1;
                    vn = bvm.mkBoundVar(BoundVarId::ELIM_SHADOW, &cacheVal, &v.getType(None));
                    if !fvs.contains(&vn) {
                        break;
                    }
                }
                rvars.push(v.clone());
                rnew.push(vn);
            }
        }
        if !rvars.is_empty() {
            // (forall xs. (f xs) = s) = (forall xs. (f xs) = s') by renaming
            alphaArgs = vec![
                q.clone(),
                nm.mkNode(Kind::SEXPR, &rvars[..]),
                nm.mkNode(Kind::SEXPR, &rnew[..]),
            ];
            q = q.substitute_iter(&rvars, &rnew, None);
        }
        let ts: Vec<Node> = n.into_iter().map(Node::from).collect();
        let inst = q[1].substitute_iter(&vars, &ts, None);
        let ret = Node::from(&inst[1]);
        self.d_insts.borrow_mut().push(Instance {
            d_q: q,
            d_inst: inst,
            d_alphaArgs: alphaArgs,
        });
        ret
    }
}
