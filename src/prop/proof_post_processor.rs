//! Port of src/prop/proof_post_processor.{h,cpp}. Tracing is omitted.

use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::context::cdinsert_hashmap::CDInsertHashMap;
use crate::proof::lazy_proof::LazyCDProof;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::CDPOverwrite;
use crate::proof::proof_node::{Pf, ProofNodeKey};
use crate::proof::proof_node_updater::{ProofNodeUpdater, ProofNodeUpdaterCallback};
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::{Assert, Node, ProofRule};

/// Connect clause assumptions to their CNF proofs.
pub struct ProofPostprocessCallback {
    d_pg: Weak<LazyCDProof>,
    // The key stays stable when a proof step changes. The value keeps the
    // proof node alive until its block is popped from the user context.
    d_blocked: CDInsertHashMap<ProofNodeKey, Pf>,
    d_assumpToProof: BTreeMap<Node, Pf>,
    d_updateTarget: Option<Pf>,
}

impl ProofPostprocessCallback {
    pub fn new(env: &Rc<Env>, pg: &Rc<LazyCDProof>) -> Self {
        Self {
            d_pg: Rc::downgrade(pg),
            d_blocked: CDInsertHashMap::new(&env.getUserContext()),
            d_assumpToProof: BTreeMap::new(),
            d_updateTarget: None,
        }
    }

    pub fn initializeUpdate(&mut self) {
        self.d_assumpToProof.clear();
        self.d_updateTarget = None;
    }
}

impl ProofNodeUpdaterCallback for ProofPostprocessCallback {
    fn shouldUpdate(&mut self, pn: &Pf, _fa: &[Node], continueUpdate: &mut bool) -> bool {
        if self.isBlocked(pn) {
            *continueUpdate = false;
            return false;
        }
        if pn.getRule() != ProofRule::ASSUME {
            return false;
        }
        let f = pn.getResult();
        let pg = self
            .d_pg
            .upgrade()
            .expect("CNF proof database must outlive its post-processor");
        if pg.hasStep(&f) || pg.hasGenerator(&f) {
            self.d_updateTarget = Some(pn.clone());
            return true;
        }
        false
    }

    fn update(
        &mut self,
        res: &Node,
        id: ProofRule,
        _children: &[Node],
        args: &[Node],
        cdp: &Rc<CDProof>,
        continueUpdate: &mut bool,
    ) -> bool {
        Assert!(id == ProofRule::ASSUME && args.len() == 1 && args[0] == *res);
        let target = self
            .d_updateTarget
            .take()
            .expect("expected a selected assumption");
        let f = &args[0];
        let pfn = self
            .d_assumpToProof
            .entry(f.clone())
            .or_insert_with(|| {
                let pg = self
                    .d_pg
                    .upgrade()
                    .expect("CNF proof database must outlive its post-processor");
                pg.getProofFor(f)
            })
            .clone();
        Assert!(pfn.getResult() == *f);

        if !cdp.addProof(&pfn, CDPOverwrite::ASSUME_ONLY, false) {
            return false;
        }
        *continueUpdate = false;
        self.addBlocked(&pfn);
        // The updater copies the imported step into target. cvc5 blocks only
        // pfn (docs/cvc5-changes.md, "CNF proof post-processing re-enters imported proofs").
        if cdp.getProofFor(f).getRule() != ProofRule::ASSUME {
            self.addBlocked(&target);
        }
        true
    }
}

impl ProofPostprocessCallback {
    fn addBlocked(&self, pfn: &Pf) {
        self.d_blocked.insert_safe(&Rc::as_ptr(pfn), pfn);
    }

    fn isBlocked(&self, pfn: &Pf) -> bool {
        self.d_blocked.contains(&Rc::as_ptr(pfn))
    }
}

/// Connect a SAT refutation to the CNF transformation and lemma proofs.
pub struct ProofPostprocess {
    base: EnvObj,
    d_cb: ProofPostprocessCallback,
}

impl ProofPostprocess {
    pub fn new(env: &Rc<Env>, pg: &Rc<LazyCDProof>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_cb: ProofPostprocessCallback::new(env, pg),
        }
    }

    pub fn process(&mut self, pf: &Pf) {
        self.d_cb.initializeUpdate();
        ProofNodeUpdater::new(&self.base.env(), &mut self.d_cb, None, None).process(pf);
    }
}
