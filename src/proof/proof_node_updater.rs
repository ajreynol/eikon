//! Port of src/proof/proof_node_updater.{h,cpp}. Tracing is omitted.

use std::collections::BTreeMap;
use std::collections::hash_map::Entry;
use std::rc::Rc;

use crate::proof::proof::CDProof;
use crate::proof::proof_ensure_closed::pfnEnsureClosedWrt;
use crate::proof::proof_generator::CDPOverwrite;
use crate::proof::proof_node::Pf;
use crate::proof::proof_node_algorithm::{
    AssumptionCache, containsAssumption_cached, getFreeAssumptions,
};
use crate::proof::proof_node_manager::ProofNodeManager;
use crate::proof::proof_rule_checker::ProofRuleChecker;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::util::hash::{HashMap, HashSet};
use crate::{Assert, Node, ProofRule, Unhandled};

/// A callback can replace proof steps while preserving their conclusions.
pub trait ProofNodeUpdaterCallback {
    /// `fa` contains the assumptions in scope. Clearing `continueUpdate`
    /// skips further pre-visit updates and traversal of this node's children.
    fn shouldUpdate(&mut self, _pn: &Pf, _fa: &[Node], _continueUpdate: &mut bool) -> bool {
        false
    }

    /// Store a proof of `res` in `cdp` and return true if the proof changed.
    /// The proof database already contains proofs of the conclusions in `children`.
    fn update(
        &mut self,
        _res: &Node,
        _id: ProofRule,
        _children: &[Node],
        _args: &[Node],
        _cdp: &CDProof,
        _continueUpdate: &mut bool,
    ) -> bool {
        false
    }

    fn shouldUpdatePost(&mut self, _pn: &Pf, _fa: &[Node]) -> bool {
        false
    }

    fn updatePost(
        &mut self,
        _res: &Node,
        _id: ProofRule,
        _children: &[Node],
        _args: &[Node],
        _cdp: &CDProof,
    ) -> bool {
        false
    }

    /// Called when an ordinary visit with child traversal finishes.
    fn finalize(&mut self, _pn: &Pf) {}
}

#[derive(Default)]
struct MergeCache {
    /// Representatives whose assumptions are globally allowed.
    resCache: BTreeMap<Node, Pf>,
    /// Proofs waiting for a representative with globally allowed assumptions.
    resCacheNcWaiting: BTreeMap<Node, Vec<Pf>>,
    cfaMap: AssumptionCache,
    cfaAllowed: HashSet<Node>,
}

enum Visit {
    Pre(Pf),
    Post(Pf, usize),
}

/// Traverse and update a proof DAG in place, optionally sharing proofs of
/// the same fact whose assumptions are available throughout the proof.
pub struct ProofNodeUpdater<'a> {
    base: EnvObj,
    d_cb: &'a mut dyn ProofNodeUpdaterCallback,
    d_debugFreeAssumps: bool,
    d_freeAssumps: Vec<Node>,
    d_mergeSubproofs: bool,
    d_autoSym: bool,
}

impl<'a> ProofNodeUpdater<'a> {
    pub fn new(
        env: &Rc<Env>,
        cb: &'a mut dyn ProofNodeUpdaterCallback,
        mergeSubproofs: Option<bool>,
        autoSym: Option<bool>,
    ) -> Self {
        Self {
            base: EnvObj::new(env),
            d_cb: cb,
            d_debugFreeAssumps: false,
            d_freeAssumps: Vec::new(),
            d_mergeSubproofs: mergeSubproofs.unwrap_or(false),
            d_autoSym: autoSym.unwrap_or(true),
        }
    }

    pub fn process(&mut self, pf: &Pf) {
        let mut fa = self.d_freeAssumps.clone();
        self.processInternal(pf, &mut fa);
    }

    fn processInternal(&mut self, pf: &Pf, fa: &mut Vec<Node>) {
        let mut cache = MergeCache::default();
        if self.d_mergeSubproofs {
            cache.cfaAllowed.extend(fa.iter().cloned());
            // Leading scopes enclose the entire body of the proof.
            let mut pft = pf.clone();
            let mut scopes = HashSet::default();
            while pft.getRule() == ProofRule::SCOPE {
                if !scopes.insert(Rc::as_ptr(&pft)) {
                    Unhandled!("ProofNodeUpdater::processInternal: cyclic scope");
                }
                cache.cfaAllowed.extend(pft.getArguments());
                pft = pft.getChildren()[0].clone();
            }
        }

        let mut traversing = HashSet::default();
        // Retain visited nodes, including those detached during an update.
        let mut visited = HashMap::default();
        let mut visit = vec![Visit::Pre(pf.clone())];
        while let Some(event) = visit.pop() {
            match event {
                Visit::Pre(cur) => {
                    let key = Rc::as_ptr(&cur);
                    let Entry::Vacant(entry) = visited.entry(key) else {
                        continue;
                    };
                    entry.insert(cur.clone());
                    if self.checkMergeProof(&cur, &mut cache) {
                        continue;
                    }
                    self.preSimplify(&cur);
                    let mut continueUpdate = true;
                    while self.runUpdate(&cur, fa, &mut continueUpdate, true) && continueUpdate {}
                    if !continueUpdate {
                        self.runFinalize(&cur, fa, &mut cache);
                        continue;
                    }

                    traversing.insert(key);
                    visit.push(Visit::Post(cur.clone(), fa.len()));
                    if cur.getRule() == ProofRule::SCOPE {
                        fa.extend(cur.getArguments());
                    }
                    for child in cur.getChildren() {
                        if traversing.contains(&Rc::as_ptr(&child)) {
                            Unhandled!("ProofNodeUpdater::processInternal: cyclic proof");
                        }
                        visit.push(Visit::Pre(child));
                    }
                }
                Visit::Post(cur, prevScope) => {
                    traversing.remove(&Rc::as_ptr(&cur));
                    fa.truncate(prevScope);
                    if !self.checkMergeProof(&cur, &mut cache) {
                        self.runFinalize(&cur, fa, &mut cache);
                    }
                    self.d_cb.finalize(&cur);
                }
            }
        }
    }

    fn preSimplify(&self, cur: &Pf) {
        if !self.d_mergeSubproofs {
            return;
        }
        let depthLimit = self.base.options().borrow().proof().proofPreSimpLookahead;
        loop {
            let toMerge = match cur.getRule() {
                ProofRule::ANNOTATE => return,
                ProofRule::AND_ELIM => {
                    let children = cur.getChildren();
                    Assert!(children.len() == 1);
                    let mut i = 0;
                    if children[0].getRule() == ProofRule::AND_INTRO
                        && <dyn ProofRuleChecker>::getUInt32(&cur.getArguments()[0], &mut i)
                    {
                        children[0].getChildren().get(i as usize).cloned()
                    } else {
                        None
                    }
                }
                ProofRule::SYMM => {
                    let children = cur.getChildren();
                    Assert!(children.len() == 1);
                    (children[0].getRule() == ProofRule::SYMM)
                        .then(|| children[0].getChildren()[0].clone())
                }
                _ => None,
            };
            let toMerge = toMerge.or_else(|| self.findMatchingSubproof(cur, depthLimit));
            let Some(toMerge) = toMerge else { return };
            if Rc::ptr_eq(cur, &toMerge) || !self.proofNodeManager().updateNode_proof(cur, &toMerge)
            {
                return;
            }
        }
    }

    /// Look for the same conclusion without crossing a SCOPE.
    fn findMatchingSubproof(&self, cur: &Pf, depthLimit: u64) -> Option<Pf> {
        if depthLimit == 0 {
            return None;
        }
        let res = cur.getResult();
        let mut toProcess = vec![(0, cur.clone())];
        let mut processed = HashMap::default();
        while let Some((depth, cc)) = toProcess.pop() {
            if cc.getRule() == ProofRule::SCOPE {
                continue;
            }
            let previous = processed.entry(Rc::as_ptr(&cc)).or_insert(u64::MAX);
            if depth >= *previous {
                continue;
            }
            *previous = depth;
            if depth > 0 && cc.getResult() == res {
                return Some(cc);
            }
            if depth < depthLimit {
                toProcess.extend(cc.getChildren().into_iter().map(|cp| (depth + 1, cp)));
            }
        }
        None
    }

    fn updateProofNode(
        &mut self,
        cur: &Pf,
        fa: &[Node],
        continueUpdate: &mut bool,
        preVisit: bool,
    ) -> bool {
        let pnm = self.proofNodeManager();
        let cpf = CDProof::new(&pnm, None, "ProofNodeUpdater::CDProof", self.d_autoSym);
        let children = cur.getChildren();
        let mut ccn = Vec::with_capacity(children.len());
        for cp in children {
            ccn.push(cp.getResult());
            cpf.addProof(&cp, CDPOverwrite::ASSUME_ONLY, false);
        }
        let res = cur.getResult();
        let id = cur.getRule();
        let args = cur.getArguments();
        let updated = if preVisit {
            self.d_cb
                .update(&res, id, &ccn, &args, &cpf, continueUpdate)
        } else {
            self.d_cb.updatePost(&res, id, &ccn, &args, &cpf)
        };
        if !updated {
            return false;
        }
        let npn = cpf.getProofFor(&res);
        let mut fullFa = Vec::new();
        if self.d_debugFreeAssumps {
            getFreeAssumptions(cur, &mut fullFa);
        }
        pnm.updateNode_proof(cur, &npn);
        if self.d_debugFreeAssumps {
            fullFa.extend_from_slice(fa);
            pfnEnsureClosedWrt(
                &self.base.options().borrow(),
                Some(&npn),
                &fullFa,
                "pfnu-debug",
                "ProofNodeUpdater:postupdate",
            );
        }
        self.preSimplify(cur);
        true
    }

    fn runUpdate(
        &mut self,
        cur: &Pf,
        fa: &[Node],
        continueUpdate: &mut bool,
        preVisit: bool,
    ) -> bool {
        let shouldUpdate = if preVisit {
            self.d_cb.shouldUpdate(cur, fa, continueUpdate)
        } else {
            self.d_cb.shouldUpdatePost(cur, fa)
        };
        shouldUpdate && self.updateProofNode(cur, fa, continueUpdate, preVisit)
    }

    fn runFinalize(&mut self, cur: &Pf, fa: &[Node], cache: &mut MergeCache) {
        let mut unusedContinueUpdate = true;
        while self.runUpdate(cur, fa, &mut unusedContinueUpdate, false) {}
        if self.d_mergeSubproofs && cur.getRule() != ProofRule::ANNOTATE {
            let res = cur.getResult();
            if containsAssumption_cached(cur, &mut cache.cfaMap, &cache.cfaAllowed) {
                cache
                    .resCacheNcWaiting
                    .entry(res)
                    .or_default()
                    .push(cur.clone());
            } else {
                cache.resCache.insert(res.clone(), cur.clone());
                if let Some(waiting) = cache.resCacheNcWaiting.remove(&res) {
                    let pnm = self.proofNodeManager();
                    for ncp in waiting {
                        pnm.updateNode_proof(&ncp, cur);
                    }
                }
            }
            let mut children = cur.getChildren();
            let mut childChanged = false;
            for cp in &mut children {
                if cp.getRule() != ProofRule::ANNOTATE
                    && let Some(representative) = cache.resCache.get(&cp.getResult())
                    && !Rc::ptr_eq(representative, cp)
                    // A post-visit replacement can introduce a child with the
                    // current conclusion. cvc5 would link cur to itself here
                    // (docs/cvc5-changes.md, "Proof merging can make a node its own child").
                    && !Rc::ptr_eq(representative, cur)
                {
                    *cp = representative.clone();
                    childChanged = true;
                }
            }
            if childChanged {
                self.proofNodeManager().updateNode(
                    cur,
                    cur.getRule(),
                    &children,
                    &cur.getArguments(),
                );
            }
        }
        if self.d_debugFreeAssumps {
            pfnEnsureClosedWrt(
                &self.base.options().borrow(),
                Some(cur),
                fa,
                "pfnu-debug",
                "ProofNodeUpdater:finalize",
            );
        }
    }

    fn checkMergeProof(&self, cur: &Pf, cache: &mut MergeCache) -> bool {
        if cur.getRule() != ProofRule::ANNOTATE
            && let Some(pf) = cache.resCache.get(&cur.getResult())
        {
            self.proofNodeManager().updateNode_proof(cur, pf);
            cache
                .cfaMap
                .insert(Rc::as_ptr(cur), (Rc::downgrade(cur), false));
            true
        } else {
            false
        }
    }

    /// Within one run, a proof with only these free assumptions can be shared
    /// across scopes. `doDebug` enables eager closure checks on the updates.
    pub fn setFreeAssumptions(&mut self, freeAssumps: &[Node], doDebug: bool) {
        self.d_freeAssumps.clear();
        self.d_freeAssumps.extend_from_slice(freeAssumps);
        self.d_debugFreeAssumps = doDebug;
    }

    fn proofNodeManager(&self) -> Rc<ProofNodeManager> {
        self.base
            .env()
            .getProofNodeManager()
            .expect("ProofNodeUpdater requires a ProofNodeManager")
    }
}
