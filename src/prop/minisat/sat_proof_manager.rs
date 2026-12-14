//! Port of src/prop/minisat/sat_proof_manager.{h,cpp}.
//!
//! The proof manager for Minisat.
//!
//! eikon: the manager is owned by the `Solver` (in an `Rc`, since
//! `PropPfManager` points at it too), and cvc5's pointer `d_solver` back to
//! that solver is not kept: the solver lends itself, as `solver: &mut
//! Solver`, to each method that reads it, the ones that may explain a literal
//! (docs/porting.md, "MiniSat clause storage"). Where such a method takes a
//! `const Minisat::Clause&` from the solver's allocator, it takes the
//! clause's `CRef`. The overloads of `addResolutionStep`, `endResChain`,
//! `finalizeProof` and `getClauseNode` are told apart by suffixes. The
//! members that others point at are in `Rc`s: the chain of resolutions and
//! its generator, the assumptions and the maps of levels, which the
//! `OptimizedClausesManager`s update. `printClause` and the traces are not
//! ported. Like the rest of the proof layer, the order in which the members
//! are destroyed has not been audited (docs/porting.md, "Order of
//! destruction"). The clause of a theory propagation's explanation is
//! registered by the PropEngine, which is not ported yet (see
//! src/prop/theory_proxy.rs); until it is, only proofs without theory
//! propagations close.

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Deref;
use std::rc::{Rc, Weak};

use crate::context::cdhashmap::CDHashMap;
use crate::context::cdhashset::CDHashSet;
use crate::proof::buffered_proof_generator::BufferedProofGenerator;
use crate::proof::lazy_proof_chain::LazyCDProofChain;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node::{Pf, ProofNode};
use crate::proof::proof_node_algorithm::getFreeAssumptions;
use crate::proof::proof_step_buffer::ProofStep;
use crate::prop::cnf_stream::CnfStream;
use crate::prop::minisat::core::solver::Solver;
use crate::prop::minisat::core::solver_types::{CRef, CRef_Undef, Clause, Lit};
use crate::prop::minisat::minisat::MinisatSatSolver;
use crate::prop::opt_clauses_manager::OptimizedClausesManager;
use crate::prop::prop_proof_manager::PropPfManager;
use crate::prop::sat_solver_types::{SatClause, SatLiteral, undefSatLiteral};
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::util::hash::HashSet;
use crate::{Assert, Kind, Node, ProofRule, TNode};

/// This class is responsible for managing the proof production of the SAT
/// solver. It tracks resolutions produced during solving and stores them,
/// independently, with the connection of the resolutions only made when the
/// empty clause is produced and the refutation is complete. The expected
/// assumptions of the refutation are the clausified preprocessed assertions
/// and lemmas.
///
/// These resolutions are stored in a LazyCDProofChain, a user-context
/// dependent proof that takes lazy steps and can connect them when generating
/// a proof for a given fact. Its use in this proof manager is so that, when
/// the empty clause is reached, the proof of false is built by connecting the
/// resolutions of the clauses used to derive it.
pub struct SatProofManager {
    base: EnvObj,
    /// Pointer to the underlying cnf stream.
    d_cnfStream: Weak<CnfStream>,
    /// The prop proof manager
    d_ppm: Weak<PropPfManager>,
    /// Resolution steps (links) accumulator for chain resolution.
    ///
    /// Each tuple has a clause and the pivot for the resolution step it is
    /// involved on, as well as whether the pivot occurs positively/negatively
    /// or negatively/positively in the clauses being resolved. If the third
    /// argument is true (resp. false), the pivot occurs positively
    /// (negatively) in the clause yielded by the resolution up to the
    /// previous link and negatively (positively) in this link. The first link
    /// has a null pivot. Links are kept at the node level.
    ///
    /// This accumulator is reset after each chain resolution.
    d_resLinks: RefCell<Vec<(Node, Node, bool)>>,
    /// Redundant literals removed from the resolution chain's conclusion.
    ///
    /// This accumulator is reset after each chain resolution.
    d_redundantLits: RefCell<Vec<SatLiteral>>,
    /// Associates clauses to their local proofs. These proofs are local and
    /// possibly updated during solving. When the final conclusion is reached,
    /// a final proof is built based on the proofs saved here.
    ///
    /// This chain is initialized so that its getProofFor method, which
    /// connects the chain, accounts for cyclic proofs. This is so that we
    /// avoid the issue described in explainLit.
    d_resChains: Rc<LazyCDProofChain>,
    /// The proof generator for resolution chains
    d_resChainPg: Rc<BufferedProofGenerator>,
    /// The true/false nodes
    d_true: Node,
    d_false: Node,
    /// All clauses added to the SAT solver, kept in a context-dependent
    /// manner.
    d_assumptions: Rc<CDHashSet<Node>>,
    /// A placeholder that may be used to store the literal with the final
    /// conflict.
    d_conflictLit: Cell<SatLiteral>,
    /// User-context dependent map from resolution conclusions to their
    /// assertion level.
    d_optResLevels: CDHashMap<Node, i32>,
    /// Maps assertion level to proof nodes.
    ///
    /// This map is used by d_optResManager to update the internal proof of
    /// this manager when the context pops.
    d_optResProofs: Rc<RefCell<BTreeMap<i32, Vec<Pf>>>>,
    /// Maps assertion level to assumptions
    ///
    /// As above, used by d_optResManager to update the assumption set as the
    /// context pops, so that we track the correct current SAT assumptions.
    d_assumptionLevels: Rc<RefCell<BTreeMap<i32, Vec<Node>>>>,
    /// Manager for optimized resolution conclusions inserted at assertion
    /// levels below the current user level.
    #[allow(dead_code)]
    d_optResManager: Rc<OptimizedClausesManager>,
    /// User-context-dependent map assertion level to proof nodes.
    ///
    /// This map is used to update the internal proof of this class when the
    /// context pops.
    d_optClausesPfs: Rc<RefCell<BTreeMap<i32, Vec<Pf>>>>,
    /// Manager for optimized propagations and added clauses inserted at
    /// assertion levels below the current user level.
    #[allow(dead_code)]
    d_optClausesManager: Rc<OptimizedClausesManager>,
}

impl SatProofManager {
    pub fn new(
        env: &Rc<Env>,
        cnfStream: &Rc<CnfStream>,
        ppm: &Rc<PropPfManager>,
    ) -> Rc<SatProofManager> {
        let base = EnvObj::new(env);
        let userContext = base.userContext();
        let pnm = env
            .getProofNodeManager()
            .expect("the SAT proof manager requires a ProofNodeManager");
        let d_resChains = Rc::new(LazyCDProofChain::new(
            &pnm,
            true,
            Some(&userContext),
            None,
            true,
            "LazyCDProofChain",
        ));
        // enforce unique assumptions and no symmetry. This avoids creating
        // duplicate assumption proof nodes for the premises of resolution
        // steps, which when expanded in the lazy proof chain would duplicate
        // their justifications (which can lead to performance impacts when
        // proof post-processing). Symmetry we can disable because there is no
        // equality reasoning performed here
        let d_resChainPg = Rc::new(BufferedProofGenerator::new(&pnm, &userContext, true, false));
        let d_assumptions = Rc::new(CDHashSet::new(&userContext));
        let d_optResProofs = Rc::new(RefCell::new(BTreeMap::new()));
        let d_assumptionLevels = Rc::new(RefCell::new(BTreeMap::new()));
        let resChains: Rc<dyn Deref<Target = CDProof>> = d_resChains.clone();
        let d_optResManager =
            OptimizedClausesManager::new(&userContext, &resChains, &d_optResProofs);
        let d_optClausesPfs = Rc::new(RefCell::new(BTreeMap::new()));
        let cnfProof: Rc<dyn Deref<Target = CDProof>> = ppm.getCnfProof();
        let d_optClausesManager =
            OptimizedClausesManager::new(&userContext, &cnfProof, &d_optClausesPfs);
        let nm = base.nodeManager();
        let pm = Rc::new(SatProofManager {
            d_cnfStream: Rc::downgrade(cnfStream),
            d_ppm: Rc::downgrade(ppm),
            d_resLinks: RefCell::new(Vec::new()),
            d_redundantLits: RefCell::new(Vec::new()),
            d_resChains,
            d_resChainPg,
            d_true: nm.mkConst(&true),
            d_false: nm.mkConst(&false),
            d_assumptions,
            d_conflictLit: Cell::new(undefSatLiteral),
            d_optResLevels: CDHashMap::new(&userContext),
            d_optResProofs,
            d_assumptionLevels,
            d_optResManager,
            d_optClausesPfs,
            d_optClausesManager,
            base,
        });
        pm.d_optResManager
            .trackNodeHashSet(&pm.d_assumptions, &pm.d_assumptionLevels);
        // temporary, to allow this class to be notified when new clauses are
        // added see https://github.com/cvc5/cvc5-wishues/issues/149
        *ppm.d_satPm.borrow_mut() = Some(Rc::downgrade(&pm));
        pm
    }

    fn getClauseNode_clause(&self, clause: &Clause) -> Node {
        let cnf = self.cnfStream();
        let mut clauseNodes: Vec<Node> = Vec::new();
        for i in 0..clause.size() {
            let satLit = MinisatSatSolver::toSatLiteral(clause[i]);
            clauseNodes.push(Node::from(&cnf.getNode(&satLit)));
        }
        // order children by node id
        clauseNodes.sort();
        self.base.nodeManager().mkNode(Kind::OR, &clauseNodes)
    }

    pub fn startResChain(&self, start: &Clause) {
        let clause = self.getClauseNode_clause(start);
        self.d_resLinks
            .borrow_mut()
            .push((clause, Node::null(), true));
    }

    pub fn addResolutionStep(&self, lit: Lit, redundant: Option<bool>) {
        let satLit = MinisatSatSolver::toSatLiteral(lit);
        if !redundant.unwrap_or(false) {
            let cnf = self.cnfStream();
            let litNode = Node::from(&*cnf.getNodeCache().index(&satLit));
            let negated = satLit.isNegated();
            Assert!(!negated || litNode.getKind() == Kind::NOT);
            // if lit is negated then the chain resolution construction will
            // use it as a pivot occurring as is in the second clause and the
            // node under the negation in the first clause
            let clause = Node::from(&*cnf.getNodeCache().index(&!satLit));
            let pivot = if negated {
                Node::from(&litNode[0])
            } else {
                litNode
            };
            self.d_resLinks
                .borrow_mut()
                .push((clause, pivot, !satLit.isNegated()));
        } else {
            self.d_redundantLits.borrow_mut().push(satLit);
        }
    }

    pub fn addResolutionStep_clause(&self, clause: &Clause, lit: Lit) {
        let satLit = MinisatSatSolver::toSatLiteral(lit);
        let litNode = Node::from(&*self.cnfStream().getNodeCache().index(&satLit));
        let negated = satLit.isNegated();
        Assert!(!negated || litNode.getKind() == Kind::NOT);
        let clauseNode = self.getClauseNode_clause(clause);
        // if lit is negative then the chain resolution construction will use
        // it as a pivot occurring as is in the second clause and the node
        // under the negation in the first clause, which means that the third
        // argument of the tuple must be false
        let pivot = if negated {
            Node::from(&litNode[0])
        } else {
            litNode
        };
        self.d_resLinks
            .borrow_mut()
            .push((clauseNode, pivot, negated));
    }

    /// End the resolution chain of the unit `lit`. A `clauseLevel` of `None`
    /// is cvc5's default, -1 as a `uint32_t`.
    pub fn endResChain(&self, solver: &mut Solver, lit: Lit, clauseLevel: Option<u32>) {
        let satLit = MinisatSatSolver::toSatLiteral(lit);
        let conclusion = Node::from(&self.cnfStream().getNode(&satLit));
        self.endResChain_node(
            solver,
            &conclusion,
            &BTreeSet::from([satLit]),
            clauseLevel.unwrap_or(u32::MAX),
        );
    }

    pub fn endResChain_clause(&self, solver: &mut Solver, cr: CRef) {
        let clause = &solver.ca[cr];
        let mut clauseLits = BTreeSet::new();
        for i in 0..clause.size() {
            clauseLits.insert(MinisatSatSolver::toSatLiteral(clause[i]));
        }
        let conclusion = self.getClauseNode_clause(clause);
        let clauseLevel = (clause.level() + 1) as u32;
        self.endResChain_node(solver, &conclusion, &clauseLits, clauseLevel);
    }

    fn endResChain_node(
        &self,
        solver: &mut Solver,
        conclusion: &Node,
        conclusionLits: &BTreeSet<SatLiteral>,
        clauseLevel: u32,
    ) {
        let cnfProof = self.ppm().getCnfProof();
        // We do not justify clauses that are justified by the CNF proof,
        // either because it has a step/generator for them or because they
        // have been given to the SAT solver as input. For the latter it is
        // moreover *necessary* to skip them to avoid cycles at the node level:
        // a clause C given to the SAT solver may be node-equivalent to a
        // literal l (i.e. C is a subformula occurring as a SAT literal), in
        // which case a resolution chain concluding l may depend on premises
        // whose own justification depends on C. Justifying C here, e.g. from
        // the unit clause of l, would then close a cycle and lead to the
        // proof of C being dropped, resulting in an open proof. See also the
        // analogous checks in explainLit and finalizeProof.
        //
        // Note this check only applies to chains concluded after C has been
        // given to the SAT solver. A chain for a node-equivalent clause
        // learned *before* C was asserted is kept (see the
        // d_resChains.hasGenerator check below). We have not observed such a
        // chain leading to a cycle in practice.
        if cnfProof.hasStep(conclusion)
            || cnfProof.hasGenerator(conclusion)
            || self.d_assumptions.contains(conclusion)
        {
            // clearing
            self.d_resLinks.borrow_mut().clear();
            self.d_redundantLits.borrow_mut().clear();
            return;
        }
        if self.d_resChains.hasGenerator(conclusion) {
            // The existing proof may have been added at the current user
            // level, e.g. by explainLit during finalizeProof. If the
            // conclusion holds at a lower level, we must still save its proof
            // so that it is restored on pop.
            if clauseLevel < self.base.userContext().getLevel() {
                self.d_optResLevels
                    .index(conclusion)
                    .set(&(clauseLevel as i32));
            }
            // clearing
            self.d_resLinks.borrow_mut().clear();
            self.d_redundantLits.borrow_mut().clear();
            return;
        }
        // first process redundant literals
        let mut visited = BTreeSet::new();
        let pos = self.d_resLinks.borrow().len();
        let redundantLits = self.d_redundantLits.take();
        for satLit in redundantLits {
            self.processRedundantLit(solver, satLit, conclusionLits, &mut visited, pos);
        }
        // build resolution chain
        // the conclusion is stored already in the arguments because of the
        // possibility of reordering
        let mut children: Vec<Node> = Vec::new();
        let mut args: Vec<Node> = vec![conclusion.clone()];
        let mut pols: Vec<Node> = Vec::new();
        let mut lits: Vec<Node> = Vec::new();
        let resLinks = self.d_resLinks.borrow().clone();
        for (i, (clause, pivot, posFirst)) in resLinks.iter().enumerate() {
            children.push(clause.clone());
            // special case for clause (or l1 ... ln) being a single literal
            // corresponding itself to a clause, which is indicated by the
            // pivot being of the form (not (or l1 ... ln))
            if !(clause.getKind() == Kind::OR
                && !(pivot.getKind() == Kind::NOT
                    && pivot[0].getKind() == Kind::OR
                    && pivot[0] == **clause))
            {
                Assert!(
                    self.cnfStream().getTranslationCache().contains(clause),
                    "clause node {clause:?} treated as unit has no literal. Pivot is {pivot:?}"
                );
            }
            if i > 0 {
                pols.push(if *posFirst {
                    self.d_true.clone()
                } else {
                    self.d_false.clone()
                });
                lits.push(pivot.clone());
            }
        }
        let nm = self.base.nodeManager();
        args.push(nm.mkNode(Kind::SEXPR, &pols));
        args.push(nm.mkNode(Kind::SEXPR, &lits));
        // clearing
        self.d_resLinks.borrow_mut().clear();
        // whether no-op
        if children.len() == 1 {
            return;
        }
        // whether trivial cycle
        for child in &children {
            if conclusion == child {
                return;
            }
        }
        // if this is a clause whose level is below the current user level, we
        // save it to have its proof kept during backtracking
        if clauseLevel < self.base.userContext().getLevel() {
            self.d_optResLevels
                .index(conclusion)
                .set(&(clauseLevel as i32));
        }
        // since the conclusion can be both reordered and without duplicates
        // and the SAT solver does not record this information, we use a
        // CHAIN_M_RESOLUTION step, which bypasses these. Note that we could
        // generate a chain resolution rule here by explicitly computing the
        // detailed steps, but leave this for post-processing.
        let ps = ProofStep::new_rule(ProofRule::CHAIN_M_RESOLUTION, &children, &args);
        // cvc5 says here "note that we must tell the proof generator to
        // overwrite if repeated", but passes the default policy, NEVER; the
        // test of hasGenerator above leaves nothing to overwrite
        // (docs/cvc5-changes.md, "Comments in the SAT proof manager describe
        // something else").
        self.d_resChainPg
            .addStep(conclusion, ps, CDPOverwrite::NEVER);
        // the premises of this resolution may not have been justified yet, so
        // we do not pass assumptions to check closedness
        let pg: Rc<dyn ProofGenerator> = self.d_resChainPg.clone();
        self.d_resChains.addLazyStep(conclusion, &pg);
    }

    fn processRedundantLit(
        &self,
        solver: &mut Solver,
        lit: SatLiteral,
        conclusionLits: &BTreeSet<SatLiteral>,
        visited: &mut BTreeSet<SatLiteral>,
        pos: usize,
    ) {
        if visited.contains(&lit) {
            return;
        }
        let reasonRef = solver.resolveReason(MinisatSatSolver::toMinisatLit(lit).var());
        if reasonRef == CRef_Undef {
            visited.insert(lit);
            let cnf = self.cnfStream();
            let litNode = Node::from(&*cnf.getNodeCache().index(&lit));
            let negated = lit.isNegated();
            Assert!(!negated || litNode.getKind() == Kind::NOT);
            let clause = Node::from(&*cnf.getNodeCache().index(&!lit));
            let pivot = if negated {
                Node::from(&litNode[0])
            } else {
                litNode
            };
            self.d_resLinks
                .borrow_mut()
                .insert(pos, (clause, pivot, !negated));
            return;
        }
        let reason = &solver.ca[reasonRef];
        // Since processRedundantLit calls can reallocate memory in the SAT
        // solver due to explaining stuff, we directly get the literals and the
        // clause node here
        let mut toProcess: Vec<SatLiteral> = Vec::new();
        for i in 1..reason.size() {
            toProcess.push(MinisatSatSolver::toSatLiteral(reason[i]));
        }
        let clauseNode = self.getClauseNode_clause(reason);
        // check if redundant literals in the reason. The first literal is the
        // one we will be eliminating, so we check the others
        for satLit in toProcess {
            // if literal does not occur in the conclusion we process it as
            // well
            if !conclusionLits.contains(&satLit) {
                self.processRedundantLit(solver, satLit, conclusionLits, visited, pos);
            }
        }
        Assert!(!visited.contains(&lit));
        visited.insert(lit);
        // add the step before steps for children. Note that the step is with
        // the reason, not only with ~lit, since the learned clause is built
        // under the assumption that the redundant literal is removed via the
        // resolution with the explanation of its negation
        let litNode = Node::from(&*self.cnfStream().getNodeCache().index(&lit));
        let negated = lit.isNegated();
        Assert!(!negated || litNode.getKind() == Kind::NOT);
        let pivot = if negated {
            Node::from(&litNode[0])
        } else {
            litNode
        };
        self.d_resLinks
            .borrow_mut()
            .insert(pos, (clauseNode, pivot, !negated));
    }

    fn explainLit(&self, solver: &mut Solver, lit: SatLiteral, premises: &mut HashSet<TNode>) {
        let cnf = self.cnfStream();
        let litNode = Node::from(&cnf.getNode(&lit));
        // We don't need to explain nodes who are inputs. Note that it's
        // *necessary* to avoid attempting such explanations because they can
        // introduce cycles at the node level. For example, if a literal l
        // depends on an input clause C but a literal l', node-equivalent to
        // C, depends on l, we may have a cycle when building the overall SAT
        // proof.
        if self.d_assumptions.contains(&litNode) {
            return;
        }
        // We don't need to explain nodes who already have proofs.
        //
        // Note that if we had two literals for (= a b) and (= b a) and we had
        // already a proof for (= a b) this test would return true for (= b
        // a), which could lead to open proof. However we should never have
        // two literals like this in the SAT solver since they'd be rewritten
        // to the same one
        if self.d_resChainPg.hasProofFor(&litNode) {
            return;
        }
        let reasonRef = solver.resolveReason(MinisatSatSolver::toMinisatLit(lit).var());
        if reasonRef == CRef_Undef {
            return;
        }
        let reason = &solver.ca[reasonRef];
        let size = reason.size();
        // pedantically check that the negation of the literal to explain
        // *does not* occur in the reason, otherwise we will loop forever
        #[cfg(feature = "assertions")]
        for i in 0..size {
            crate::AlwaysAssert!(
                !MinisatSatSolver::toSatLiteral(reason[i]) != lit,
                "cyclic justification"
            );
        }
        // add the reason clause first
        let mut children: Vec<Node> = vec![self.getClauseNode_clause(reason)];
        let mut args: Vec<Node> = Vec::new();
        // save in the premises
        premises.insert(TNode::from(children.last().unwrap()));
        // Since explainLit calls can reallocate memory in the SAT solver, we
        // directly get the literals we need to explain so we no longer depend
        // on the reference to reason
        let toExplain: Vec<Node> = children.last().unwrap().begin().map(Node::from).collect();
        let mut pols: Vec<Node> = Vec::new();
        let mut lits: Vec<Node> = Vec::new();
        for currNode in &toExplain[..size] {
            // pedantically make sure that the reason stays the same
            #[cfg(feature = "assertions")]
            {
                let reloadedReason = &solver.ca[reasonRef];
                crate::AlwaysAssert!(size == reloadedReason.size());
                crate::AlwaysAssert!(children[0] == self.getClauseNode_clause(reloadedReason));
            }
            let currLit = *cnf.getTranslationCache().index(currNode);
            // ignore the lit we are trying to explain...
            if currLit == lit {
                continue;
            }
            let mut childPremises: HashSet<TNode> = HashSet::default();
            self.explainLit(solver, !currLit, &mut childPremises);
            // save to resolution chain premises / arguments
            Assert!(cnf.getNodeCache().contains(&currLit));
            children.push(Node::from(&*cnf.getNodeCache().index(&!currLit)));
            let currLitNode = Node::from(&*cnf.getNodeCache().index(&currLit));
            let negated = currLit.isNegated();
            Assert!(!negated || currLitNode.getKind() == Kind::NOT);
            // note this is the opposite of what is done in addResolutionStep.
            // This is because here the clause, which contains the literal
            // being analyzed, is the first clause rather than the second
            pols.push(if !negated {
                self.d_true.clone()
            } else {
                self.d_false.clone()
            });
            lits.push(if negated {
                Node::from(&currLitNode[0])
            } else {
                currLitNode
            });
            // add child premises and the child itself
            premises.extend(childPremises);
            premises.insert(cnf.getNodeCache().index(&!currLit).clone());
        }
        // if justification of children contains the expected conclusion,
        // avoid the cyclic proof by aborting.
        if premises.contains(&*litNode) {
            return;
        }
        // create step
        let nm = self.base.nodeManager();
        args.push(litNode.clone());
        args.push(nm.mkNode(Kind::SEXPR, &pols));
        args.push(nm.mkNode(Kind::SEXPR, &lits));
        let ps = ProofStep::new_rule(ProofRule::CHAIN_M_RESOLUTION, &children, &args);
        self.d_resChainPg.addStep(&litNode, ps, CDPOverwrite::NEVER);
        // the premises in the limit of the justification may correspond to
        // other links in the chain which have, themselves, literals yet to be
        // justified. So we are not ready yet to check closedness w.r.t. CNF
        // transformation of the preprocessed assertions
        let pg: Rc<dyn ProofGenerator> = self.d_resChainPg.clone();
        self.d_resChains.addLazyStep(&litNode, &pg);
    }

    fn finalizeProof_node(
        &self,
        solver: &mut Solver,
        inConflictNode: &Node,
        inConflict: &[SatLiteral],
    ) {
        // nothing to do
        if *inConflictNode == self.d_false {
            return;
        }
        let cnf = self.cnfStream();
        // We will resolve away of the literals l_1...l_n in inConflict. At
        // this point each ~l_i must be either explainable, the result of a
        // previously saved resolution chain, or an input. In account of it
        // possibly being the first, we call explainLit on each ~l_i while
        // accumulating the children and arguments for the resolution step to
        // conclude false.
        let mut children: Vec<Node> = vec![inConflictNode.clone()];
        let mut args: Vec<Node> = Vec::new();
        let mut premises: HashSet<TNode> = HashSet::default();
        let mut pols: Vec<Node> = Vec::new();
        let mut lits: Vec<Node> = Vec::new();
        for &l in inConflict {
            Assert!(cnf.getNodeCache().contains(&l));
            let mut childPremises: HashSet<TNode> = HashSet::default();
            self.explainLit(solver, !l, &mut childPremises);
            let negatedLitNode = Node::from(&*cnf.getNodeCache().index(&!l));
            // save to resolution chain premises / arguments
            children.push(negatedLitNode.clone());
            let litNode = Node::from(&*cnf.getNodeCache().index(&l));
            let negated = l.isNegated();
            Assert!(!negated || litNode.getKind() == Kind::NOT);
            // note this is the opposite of what is done in addResolutionStep.
            // This is because here the clause, which contains the literal
            // being analyzed, is the first clause rather than the second
            pols.push(if !negated {
                self.d_true.clone()
            } else {
                self.d_false.clone()
            });
            lits.push(if negated {
                Node::from(&litNode[0])
            } else {
                litNode
            });
            // add child premises and the child itself
            premises.extend(childPremises);
            premises.insert(TNode::from(&negatedLitNode));
        }
        // create step
        let nm = self.base.nodeManager();
        args.push(self.d_false.clone());
        args.push(nm.mkNode(Kind::SEXPR, &pols));
        args.push(nm.mkNode(Kind::SEXPR, &lits));
        let ps = ProofStep::new_rule(ProofRule::CHAIN_M_RESOLUTION, &children, &args);
        self.d_resChainPg
            .addStep(&self.d_false, ps, CDPOverwrite::NEVER);
        // not yet ready to check closedness because maybe only now we will
        // justify literals used in resolutions
        let pg: Rc<dyn ProofGenerator> = self.d_resChainPg.clone();
        self.d_resChains.addLazyStep(&self.d_false, &pg);
        // Fix point justification of literals in leaves of the proof of false
        loop {
            let mut expanded = false;
            let pfn = self.d_resChains.getProofFor(&self.d_false);
            Assert!(pfn.is_some());
            let mut fassumps: Vec<Node> = Vec::new();
            if let Some(pfn) = &pfn {
                getFreeAssumptions(pfn, &mut fassumps);
            }
            // for each assumption, see if it has a reason
            for fa in &fassumps {
                // ignore already processed assumptions
                if premises.contains(&**fa) {
                    continue;
                }
                // ignore input assumptions. This is necessary to avoid rare
                // collisions between input clauses and literals that are
                // equivalent at the node level. In trying to justify the
                // literal below, if it was previously propagated (say, in a
                // previous check-sat call that survived the user-context
                // changes) but no longer holds, then we may introduce a bogus
                // proof for it, rather than keeping it as an input.
                if self.d_assumptions.contains(fa) {
                    continue;
                }
                // ignore non-literals
                let Some(satLit) = cnf.getTranslationCache().find(fa).map(|l| *l) else {
                    premises.insert(TNode::from(fa));
                    continue;
                };
                // mark another iteration for the loop, as some resolution link
                // may be connected because of the new justifications
                expanded = true;
                let mut childPremises: HashSet<TNode> = HashSet::default();
                self.explainLit(solver, satLit, &mut childPremises);
                // add the premises used in the justification. We know they
                // will have been as expanded as possible
                premises.extend(childPremises);
                // add free assumption itself
                premises.insert(TNode::from(fa));
            }
            if !expanded {
                break;
            }
        }
    }

    pub fn storeUnitConflict(&self, inConflict: Lit) {
        Assert!(self.d_conflictLit.get() == undefSatLiteral);
        self.d_conflictLit
            .set(MinisatSatSolver::toSatLiteral(inConflict));
    }

    pub fn finalizeProof(&self, solver: &mut Solver) {
        let conflictLit = self.d_conflictLit.get();
        Assert!(conflictLit != undefSatLiteral);
        let conflictNode = Node::from(&self.cnfStream().getNode(&conflictLit));
        self.finalizeProof_node(solver, &conflictNode, &[conflictLit]);
        // reset since if in incremental mode this may be used again
        self.d_conflictLit.set(undefSatLiteral);
    }

    pub fn finalizeProof_lit(&self, solver: &mut Solver, inConflict: Lit, adding: Option<bool>) {
        let satLit = MinisatSatSolver::toSatLiteral(inConflict);
        let clauseNode = Node::from(&self.cnfStream().getNode(&satLit));
        if adding.unwrap_or(false) {
            self.registerSatAssumptions(std::slice::from_ref(&clauseNode));
        }
        self.finalizeProof_node(solver, &clauseNode, &[satLit]);
    }

    pub fn finalizeProof_clause(
        &self,
        solver: &mut Solver,
        inConflict: CRef,
        adding: Option<bool>,
    ) {
        let inConflict = &solver.ca[inConflict];
        let mut clause: Vec<SatLiteral> = Vec::new();
        for i in 0..inConflict.size() {
            clause.push(MinisatSatSolver::toSatLiteral(inConflict[i]));
        }
        let clauseNode = self.getClauseNode_clause(inConflict);
        if adding.unwrap_or(false) {
            self.registerSatAssumptions(std::slice::from_ref(&clauseNode));
        }
        self.finalizeProof_node(solver, &clauseNode, &clause);
    }

    pub fn getProof(&self) -> Pf {
        match self.d_resChains.getProofFor(&self.d_false) {
            Some(pfn) => pfn,
            None => self
                .base
                .env()
                .getProofNodeManager()
                .expect("the SAT proof manager requires a ProofNodeManager")
                .mkAssume(&self.d_false),
        }
    }

    pub fn registerSatLitAssumption(&self, lit: Lit) {
        let node = Node::from(
            &self
                .cnfStream()
                .getNode(&MinisatSatSolver::toSatLiteral(lit)),
        );
        self.d_assumptions.insert(&node);
    }

    pub fn registerSatAssumptions(&self, assumps: &[Node]) {
        for a in assumps {
            self.d_assumptions.insert(a);
        }
    }

    pub fn notifyAssumptionInsertedAtLevel(&self, level: i32, assumption: &Node) {
        Assert!(self.d_assumptions.contains(assumption));
        self.d_assumptionLevels
            .borrow_mut()
            .entry(level)
            .or_default()
            .push(assumption.clone());
    }

    pub fn notifyPop(&self) {
        for it in self.d_optResLevels.begin() {
            // Save into map the proof of the resolution chain. We copy to
            // prevent the proof node saved to be restored of suffering
            // unintended updates. This is *necessary*.
            let clauseResPf = self
                .d_resChains
                .getProofFor(it.getKey())
                .map(|pf| ProofNode::clone(&pf));
            Assert!(
                clauseResPf
                    .as_ref()
                    .is_some_and(|pf| pf.getRule() != ProofRule::ASSUME)
            );
            if let Some(clauseResPf) = clauseResPf {
                self.d_optResProofs
                    .borrow_mut()
                    .entry(*it.get())
                    .or_default()
                    .push(clauseResPf);
            }
        }
    }

    pub fn notifyCurrPropagationInsertedAtLevel(&self, explLevel: u32) {
        Assert!(explLevel < self.base.userContext().getLevel().wrapping_sub(1));
        let ppm = self.ppm();
        let currProp = ppm.getLastExplainedPropagation();
        Assert!(!currProp.isNull());
        let pf = ppm.getCnfProof();
        // Save into map the proof of the processed propagation. Note that
        // propagations must be explained eagerly, since their justification
        // depends on the theory engine and may be different if we only get its
        // proof when the SAT solver pops the user context. Not doing this may
        // lead to open proofs.
        //
        // It's also necessary to copy the proof node, so we prevent
        // unintended updates to the saved proof. Not doing this may also lead
        // to open proofs.
        let currPropagationProcPf = ProofNode::clone(&pf.getProofFor(&currProp));
        Assert!(currPropagationProcPf.getRule() != ProofRule::ASSUME);
        self.d_optClausesPfs
            .borrow_mut()
            .entry(explLevel as i32 + 1)
            .or_default()
            .push(currPropagationProcPf);
        // Notify this proof manager that the propagation (which is a SAT
        // assumption) had its level optimized
        self.notifyAssumptionInsertedAtLevel(explLevel as i32, &currProp);
        // Reset
        ppm.resetLastExplainedPropagation();
    }

    pub fn notifyClauseInsertedAtLevel(&self, clause: &SatClause, clLevel: u32) {
        let pf = self.ppm().getCnfProof();
        let clauseNode = self.getClauseNode(clause);
        Assert!(clLevel < self.base.userContext().getLevel().wrapping_sub(1));
        // As above, also justify eagerly.
        let clauseCnfPf = ProofNode::clone(&pf.getProofFor(&clauseNode));
        Assert!(clauseCnfPf.getRule() != ProofRule::ASSUME);
        self.d_optClausesPfs
            .borrow_mut()
            .entry(clLevel as i32 + 1)
            .or_default()
            .push(clauseCnfPf);
        // Notify SAT proof manager that the propagation (which is a SAT
        // assumption) had its level optimized
        self.notifyAssumptionInsertedAtLevel(clLevel as i32, &clauseNode);
    }

    fn getClauseNode(&self, clause: &SatClause) -> Node {
        let cnf = self.cnfStream();
        let mut clauseNodes: Vec<Node> = Vec::new();
        for &satLit in clause.iter() {
            clauseNodes.push(Node::from(&cnf.getNode(&satLit)));
        }
        // order children by node id
        clauseNodes.sort();
        self.base.nodeManager().mkNode(Kind::OR, &clauseNodes)
    }

    fn cnfStream(&self) -> Rc<CnfStream> {
        self.d_cnfStream
            .upgrade()
            .expect("the CNF stream must outlive the SAT proof manager")
    }

    fn ppm(&self) -> Rc<PropPfManager> {
        self.d_ppm
            .upgrade()
            .expect("the prop proof manager must outlive the SAT proof manager")
    }
}
