//! Port of src/proof/lazy_proof.{h,cpp}.
//!
//! Context-dependent, nonrecursive expansion of owned assumption leaves.
//! Generator links are weak, following the nonowning callback convention.
//! Null generators create identified TRUST steps. No tracing.

use std::ops::Deref;
use std::rc::{Rc, Weak};

use crate::context::cdhashmap::CDHashMap;
use crate::context::context::Context;
use crate::expr::node::Node;
use crate::proof::proof::CDProof;
use crate::proof::proof_ensure_closed::{closureChecking, ensureClosedWrtInternal};
use crate::proof::proof_generator::CDPOverwrite;
use crate::proof::proof_generator::ProofGenerator;
use crate::proof::proof_node::{Pf, ProofNode, ProofNodeKey};
use crate::proof::proof_node_manager::ProofNodeManager;
use crate::proof::trust_id::TrustId;
use crate::util::hash::HashSet;
use crate::{Assert, ProofRule, Unreachable};

pub struct LazyCDProof {
    base: CDProof,
    d_gens: CDHashMap<Node, Option<Weak<dyn ProofGenerator>>>,
    d_defaultGen: Option<Weak<dyn ProofGenerator>>,
    d_doCache: bool,
    // Weak values reserve identity allocations without retaining proof nodes
    // or their terms; a cached address cannot be reused for a different node.
    d_allVisited: CDHashMap<ProofNodeKey, Weak<ProofNode>>,
}

impl LazyCDProof {
    pub fn new(
        pnm: &Rc<ProofNodeManager>,
        dpg: Option<&Rc<dyn ProofGenerator>>,
        c: Option<&Context>,
        name: &str,
        autoSym: bool,
        doCache: bool,
    ) -> Self {
        let base = CDProof::new(pnm, c, name, autoSym);
        let context = c.unwrap_or(&base.d_context);
        let d_gens = CDHashMap::new(context);
        let d_allVisited = CDHashMap::new(context);
        Self {
            base,
            d_gens,
            d_defaultGen: dpg.map(Rc::downgrade),
            d_doCache: doCache,
            d_allVisited,
        }
    }

    pub fn getProofFor(&self, fact: &Node) -> Pf {
        let opf = self.base.getProofFor(fact);
        if !self.hasGenerators() {
            return opf;
        }
        let mut visited = HashSet::default();
        let mut visit = vec![opf.clone()];
        while let Some(cur) = visit.pop() {
            let key = Rc::as_ptr(&cur);
            let alreadyVisited = if self.d_doCache {
                self.d_allVisited.find(&key).is_some()
            } else {
                visited.contains(&key)
            };
            if alreadyVisited {
                continue;
            }
            if self.d_doCache {
                self.d_allVisited.insert(&key, &Rc::downgrade(&cur));
            } else {
                visited.insert(key);
            }
            let cfact = cur.getResult();
            if !self.getProof(&cfact).is_some_and(|p| Rc::ptr_eq(&p, &cur)) {
                // Generated subproofs belong to their generator and are final;
                // neither descend into them nor mutate them on a later call.
                continue;
            }
            if cur.getRule() == ProofRule::ASSUME {
                let mut isSym = false;
                if let Some(pg) = self.getGeneratorFor(&cfact, &mut isSym) {
                    let cfactGen = if isSym {
                        CDProof::getSymmFact(&cfact)
                    } else {
                        cfact
                    };
                    Assert!(!cfactGen.isNull());
                    if let Some(pgc) = pg.getProofFor(&cfactGen) {
                        if isSym {
                            if pgc.getRule() == ProofRule::SYMM {
                                self.getManager()
                                    .updateNode_proof(&cur, &pgc.getChildren()[0]);
                            } else {
                                self.getManager()
                                    .updateNode(&cur, ProofRule::SYMM, &[pgc], &[]);
                            }
                        } else {
                            self.getManager().updateNode_proof(&cur, &pgc);
                        }
                    }
                }
            } else {
                visit.extend(cur.getChildren());
            }
        }
        Assert!(opf.getResult() == *fact);
        opf
    }

    pub fn addLazyStep(
        &self,
        expected: &Node,
        pg: &Rc<dyn ProofGenerator>,
        isClosed: bool,
        ctx: &str,
        forceOverwrite: bool,
    ) {
        self.addLazyStep_trusted(
            expected,
            Some(pg),
            TrustId::NONE,
            isClosed,
            ctx,
            forceOverwrite,
        );
    }

    pub fn addLazyStep_trusted(
        &self,
        expected: &Node,
        pg: Option<&Rc<dyn ProofGenerator>>,
        idNull: TrustId,
        isClosed: bool,
        ctx: &str,
        forceOverwrite: bool,
    ) {
        let Some(pg) = pg else {
            if idNull == TrustId::NONE {
                Unreachable!("LazyCDProof: missing proof generator and trust identifier");
            }
            self.addTrustedStep(expected, idNull, &[], &[], false, CDPOverwrite::ASSUME_ONLY);
            return;
        };
        if !forceOverwrite && self.d_gens.find(expected).is_some() {
            return;
        }
        self.d_gens.insert(expected, &Some(Rc::downgrade(pg)));
        if isClosed {
            let opts = self.getManager().options();
            let enabled = closureChecking(&opts.borrow());
            ensureClosedWrtInternal(enabled, expected, Some(pg.as_ref()), None, &[], ctx, true);
        }
    }

    pub fn hasGenerators(&self) -> bool {
        !self.d_gens.empty() || self.d_defaultGen.is_some()
    }

    pub fn hasGenerator(&self, fact: &Node) -> bool {
        if self.d_defaultGen.is_some() || self.d_gens.find(fact).is_some() {
            return true;
        }
        // As in cvc5, this query considers symmetry even with autoSym=false;
        // that flag only controls getGeneratorFor and proof assembly.
        let sym = CDProof::getSymmFact(fact);
        !sym.isNull() && self.d_gens.find(&sym).is_some()
    }

    fn getGeneratorFor(&self, fact: &Node, isSym: &mut bool) -> Option<Rc<dyn ProofGenerator>> {
        *isSym = false;
        let mut genRef = self.d_gens.find(fact).and_then(|e| e.get().clone());
        if genRef.is_none() && self.d_autoSymm {
            let sym = CDProof::getSymmFact(fact);
            if !sym.isNull() {
                genRef = self.d_gens.find(&sym).and_then(|e| e.get().clone());
                *isSym = genRef.is_some();
            }
        }
        genRef
            .or_else(|| self.d_defaultGen.clone())
            .map(|g| g.upgrade().expect("proof generator outlived its owner"))
    }
}

impl Deref for LazyCDProof {
    type Target = CDProof;
    fn deref(&self) -> &CDProof {
        &self.base
    }
}

impl ProofGenerator for LazyCDProof {
    fn getProofFor(&self, fact: &Node) -> Option<Pf> {
        Some(LazyCDProof::getProofFor(self, fact))
    }
    fn identify(&self) -> String {
        self.d_name.clone()
    }
}

impl Drop for LazyCDProof {
    fn drop(&mut self) {
        self.d_allVisited.clear();
        self.d_gens.clear();
    }
}
