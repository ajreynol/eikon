//! Port of src/proof/lazy_proof_chain.{h,cpp}.
//!
//! Recursive connection of generated proofs, with optional cycle handling.
//! Expansion mutates the generators' shared proof nodes, as in cvc5.
//! Generator links are weak; the shared manager replaces Env. No tracing.

use std::collections::BTreeMap;
use std::ops::Deref;
use std::rc::{Rc, Weak};

use crate::context::cdhashmap::CDHashMap;
use crate::context::context::Context;
use crate::expr::node::Node;
use crate::options::proof_options::ProofCheckMode;
use crate::proof::proof::CDProof;
use crate::proof::proof_ensure_closed::{closureChecking, ensureClosedWrtInternal};
use crate::proof::proof_generator::ProofGenerator;
use crate::proof::proof_node::Pf;
use crate::proof::proof_node_algorithm::getFreeAssumptionsMap;
use crate::proof::proof_node_manager::ProofNodeManager;
use crate::util::hash::HashMap;
use crate::{Assert, ProofRule};

pub struct LazyCDProofChain {
    base: CDProof,
    d_cyclic: bool,
    d_defRec: bool,
    // The source has a separate derived-class dummy context, as well as the
    // one in CDProof. Both stay alive through their context-dependent maps.
    #[allow(dead_code)]
    d_context: Rc<Context>,
    d_gens: CDHashMap<Node, Option<Weak<dyn ProofGenerator>>>,
    d_defGen: Option<Weak<dyn ProofGenerator>>,
    d_name: String,
}

impl LazyCDProofChain {
    pub fn new(
        pnm: &Rc<ProofNodeManager>,
        cyclic: bool,
        c: Option<&Context>,
        defGen: Option<&Rc<dyn ProofGenerator>>,
        defRec: bool,
        name: &str,
    ) -> Self {
        let context = Context::new();
        let d_gens = CDHashMap::new(c.unwrap_or(&context));
        Self {
            base: CDProof::new(pnm, c, name, false),
            d_cyclic: cyclic,
            d_defRec: defRec,
            d_context: context,
            d_gens,
            d_defGen: defGen.map(Rc::downgrade),
            d_name: name.to_string(),
        }
    }

    pub fn getLinks(&self) -> BTreeMap<Node, Pf> {
        // Snapshot links before callbacks, which may register more generators.
        let links: Vec<_> = self
            .d_gens
            .begin()
            .map(|e| (e.getKey().clone(), e.get().as_ref().unwrap().clone()))
            .collect();
        let mut out = BTreeMap::new();
        for (fact, pg) in links {
            let pg = pg.upgrade().expect("proof generator outlived its owner");
            let pf = pg
                .getProofFor(&fact)
                .expect("generator supplied no chain link");
            out.insert(fact, pf);
        }
        out
    }

    pub fn getProofFor(&self, fact: &Node) -> Option<Pf> {
        let mut toConnect: HashMap<Node, Pf> = HashMap::default();
        let mut assumptionsToExpand: HashMap<Node, Vec<Pf>> = HashMap::default();
        let mut visit = vec![fact.clone()];
        let mut visited: HashMap<Node, bool> = HashMap::default();
        while let Some(cur) = visit.pop() {
            match visited.get(&cur).copied() {
                None => {
                    Assert!(!toConnect.contains_key(&cur));
                    let mut rec = true;
                    let Some(curPfn) = self.getProofForInternal(&cur, &mut rec) else {
                        visited.insert(cur, true);
                        continue;
                    };
                    toConnect.insert(cur.clone(), curPfn.clone());
                    if !rec {
                        visited.insert(cur, true);
                        continue;
                    }
                    let mut famap = BTreeMap::new();
                    getFreeAssumptionsMap(&curPfn, &mut famap);
                    if self.d_cyclic {
                        if let Some(pfs) = famap.get(&cur) {
                            // A trivial self-dependency leaves an assumption,
                            // including when the initial requested fact cycles.
                            toConnect.insert(cur.clone(), pfs[0].clone());
                            visited.insert(cur, true);
                            continue;
                        }
                        let mut isCyclic = false;
                        for assumption in famap.keys() {
                            if toConnect.contains_key(assumption)
                                && !*visited.entry(assumption.clone()).or_default()
                            {
                                toConnect.remove(assumption);
                                isCyclic = true;
                                break;
                            }
                        }
                        if isCyclic {
                            toConnect.remove(&cur);
                            continue;
                        }
                        visit.push(cur.clone());
                        visited.insert(cur.clone(), false);
                    } else {
                        visited.insert(cur.clone(), true);
                    }
                    // Revisit every occurrence: choosing the latest occurrence
                    // is necessary to detect cycles across sibling branches.
                    for (assumption, pfs) in famap {
                        visit.push(assumption.clone());
                        assumptionsToExpand
                            .entry(assumption)
                            .or_default()
                            .extend(pfs);
                    }
                }
                Some(false) => {
                    visited.insert(cur, true);
                }
                Some(true) => {}
            }
        }
        let pnm = self.getManager();
        for (proven, pf) in &toConnect {
            let Some(assumptions) = assumptionsToExpand.get(proven) else {
                Assert!(proven == fact);
                continue;
            };
            for assumption in assumptions {
                pnm.updateNode_proof(assumption, pf);
            }
        }
        toConnect.remove(fact)
    }

    pub fn addLazyStep(&self, expected: &Node, pg: &Rc<dyn ProofGenerator>) {
        self.d_gens.insert(expected, &Some(Rc::downgrade(pg)));
    }

    pub fn addLazyStep_assumptions(
        &self,
        expected: &Node,
        pg: &Rc<dyn ProofGenerator>,
        assumptions: &[Node],
        ctx: &str,
    ) {
        self.addLazyStep(expected, pg);
        let opts = self.getManager().options();
        let eager = opts.borrow().proof().proofCheck == ProofCheckMode::EAGER;
        if eager {
            let pf = pg.getProofFor(expected);
            let mut allowedLeaves = assumptions.to_vec();
            allowedLeaves.extend(self.d_gens.begin().map(|e| e.getKey().clone()));
            let enabled = closureChecking(&opts.borrow());
            ensureClosedWrtInternal(
                enabled,
                &Node::null(),
                None,
                pf.as_deref(),
                &allowedLeaves,
                ctx,
                false,
            );
        }
    }

    pub fn hasGenerator(&self, fact: &Node) -> bool {
        self.d_gens.find(fact).is_some()
    }

    pub fn getGeneratorFor(&self, fact: &Node) -> Option<Rc<dyn ProofGenerator>> {
        self.getGeneratorForInternal(fact, &mut true)
    }

    fn getGeneratorForInternal(
        &self,
        fact: &Node,
        rec: &mut bool,
    ) -> Option<Rc<dyn ProofGenerator>> {
        let genRef = if let Some(g) = self.d_gens.find(fact) {
            g.get().clone()
        } else {
            if self.d_defGen.is_some() {
                *rec = self.d_defRec;
            }
            self.d_defGen.clone()
        };
        genRef.map(|g| g.upgrade().expect("proof generator outlived its owner"))
    }

    fn getProofForInternal(&self, fact: &Node, rec: &mut bool) -> Option<Pf> {
        let pf = self.base.getProofFor(fact);
        if pf.getRule() != ProofRule::ASSUME {
            return Some(pf);
        }
        self.getGeneratorForInternal(fact, rec)?.getProofFor(fact)
    }
}

impl Deref for LazyCDProofChain {
    type Target = CDProof;
    fn deref(&self) -> &CDProof {
        &self.base
    }
}

impl ProofGenerator for LazyCDProofChain {
    fn getProofFor(&self, fact: &Node) -> Option<Pf> {
        LazyCDProofChain::getProofFor(self, fact)
    }
    fn identify(&self) -> String {
        self.d_name.clone()
    }
}

impl Drop for LazyCDProofChain {
    fn drop(&mut self) {
        self.d_gens.clear();
    }
}
