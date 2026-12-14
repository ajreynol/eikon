//! Port of src/theory/booleans/circuit_propagator.{h,cpp}.
//!
//! A non-clausal circuit propagator for Boolean simplification.
//!
//! eikon: the vectors and the map that a `DataClearer` clears when the
//! propagator's own context is popped are in `Rc<RefCell<..>>`s, which the
//! clearer reaches through a `Weak`. `getLearnedLiterals` returns that `Rc`,
//! as non-clausal simplification changes the vector cvc5 returns by
//! reference. A position among a node's children stands for a
//! `TNode::iterator`. The proof printed in the warning about an incorrect
//! proof is left out, as the printer of proof nodes is not yet ported.

use std::cell::{Cell, Ref, RefCell};
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::context::cdhashmap::CDHashMap;
use crate::context::cdhashset::CDHashSet;
use crate::context::cdo::CDO;
use crate::context::context::{Context, ContextNotifyObj, ContextNotifyObj_data};
use crate::expr::node_algorithm::hasSubterm;
use crate::proof::eager_proof_generator::EagerProofGenerator;
use crate::proof::lazy_proof_chain::LazyCDProofChain;
use crate::proof::proof_generator::ProofGenerator;
use crate::proof::proof_node::Pf;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::booleans::proof_circuit_propagator::{
    ProofCircuitPropagator, ProofCircuitPropagatorBackward, ProofCircuitPropagatorForward,
};
use crate::theory::theory::Theory;
use crate::theory::theory_id::THEORY_BOOL;
use crate::util::hash::HashMap;
use crate::util::utility::find_if_unique;
use crate::{Assert, DebugUnhandled, Kind, Node, TNode, Unhandled, stream};

/// Value of a particular node
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum AssignmentStatus {
    /// Node is currently unassigned
    #[default]
    UNASSIGNED = 0,
    /// Node is assigned to true
    ASSIGNED_TO_TRUE,
    /// Node is assigned to false
    ASSIGNED_TO_FALSE,
}

pub use AssignmentStatus::*;

pub type BackEdgesMap = HashMap<Node, Vec<Node>>;

/// Assignment status of each node.
type AssignmentMap = CDHashMap<TNode, AssignmentStatus>;

/// eikon: what a `DataClearer` clears, as `d_data.clear()` does.
trait ClearData {
    fn clearData(&mut self);
}

impl<T> ClearData for Vec<T> {
    fn clearData(&mut self) {
        self.clear();
    }
}

impl<K, V> ClearData for HashMap<K, V> {
    fn clearData(&mut self) {
        self.clear();
    }
}

/// A context-notify object that clears out stale data.
struct DataClearer<T> {
    #[allow(dead_code)]
    base: ContextNotifyObj_data,
    d_data: Weak<RefCell<T>>,
}

impl<T: ClearData + 'static> DataClearer<T> {
    fn new(context: &Context, data: &Rc<RefCell<T>>) -> Rc<Self> {
        Rc::new_cyclic(|this: &Weak<Self>| DataClearer {
            base: ContextNotifyObj_data::new(context, this.clone(), None),
            d_data: Rc::downgrade(data),
        })
    }
}

impl<T: ClearData> ContextNotifyObj for DataClearer<T> {
    fn contextNotifyPop(&self) {
        self.d_data.get().borrow_mut().clearData();
    }
}

/// The main purpose of the CircuitPropagator class is to maintain the
/// state of the circuit for subsequent calls to propagate(), so that
/// the same fact is not output twice, so that the same edge in the
/// circuit isn't propagated twice, etc.
pub struct CircuitPropagator {
    base: EnvObj,

    d_context: Rc<Context>,

    /// The propagation queue
    d_propagationQueue: Rc<RefCell<Vec<TNode>>>,

    /// We have a propagation queue "clearer" object for when the user
    /// context pops.  Normally the propagation queue should be empty,
    /// but this keeps us safe in case there's still some rubbish around
    /// on the queue.
    #[allow(dead_code)]
    d_propagationQueueClearer: Rc<DataClearer<Vec<TNode>>>,

    /// Are we in conflict?
    d_conflict: CDO<TrustNode>,

    /// Map of substitutions
    d_learnedLiterals: Rc<RefCell<Vec<TrustNode>>>,

    /// Similar data clearer for learned literals.
    #[allow(dead_code)]
    d_learnedLiteralClearer: Rc<DataClearer<Vec<TrustNode>>>,

    /// Back edges from nodes to where they are used.
    d_backEdges: Rc<RefCell<BackEdgesMap>>,

    /// Similar data clearer for back edges.
    #[allow(dead_code)]
    d_backEdgesClearer: Rc<DataClearer<BackEdgesMap>>,

    /// Nodes that have been attached already (computed forward edges for)
    // All the nodes we've visited so far
    d_seen: CDHashSet<Node>,

    d_state: AssignmentMap,

    /// Whether to perform forward propagation
    d_forwardPropagation: bool,

    /// Whether to perform backward propagation
    d_backwardPropagation: bool,

    /// Does the current state require a call to finish()?
    d_needsFinish: Cell<bool>,

    /// Eager proof generator that actually stores the proofs
    d_epg: RefCell<Option<Rc<EagerProofGenerator>>>,
    /// Connects the proofs to subproofs internally
    d_proofInternal: RefCell<Option<Rc<LazyCDProofChain>>>,
    /// Connects the proofs to assumptions externally
    d_proofExternal: RefCell<Option<Rc<LazyCDProofChain>>>,
}

impl CircuitPropagator {
    /// Construct a new CircuitPropagator.
    pub fn new(env: &Rc<Env>, enableForward: Option<bool>, enableBackward: Option<bool>) -> Self {
        let d_context = Context::new();
        let d_propagationQueue = Rc::new(RefCell::new(Vec::new()));
        let d_learnedLiterals = Rc::new(RefCell::new(Vec::new()));
        let d_backEdges = Rc::new(RefCell::new(BackEdgesMap::default()));
        Self {
            base: EnvObj::new(env),
            d_propagationQueueClearer: DataClearer::new(&d_context, &d_propagationQueue),
            d_propagationQueue,
            d_conflict: CDO::new(&d_context, Some(&TrustNode::null())),
            d_learnedLiteralClearer: DataClearer::new(&d_context, &d_learnedLiterals),
            d_learnedLiterals,
            d_backEdgesClearer: DataClearer::new(&d_context, &d_backEdges),
            d_backEdges,
            d_seen: CDHashSet::new(&d_context),
            d_state: CDHashMap::new(&d_context),
            d_forwardPropagation: enableForward.unwrap_or(true),
            d_backwardPropagation: enableBackward.unwrap_or(true),
            d_needsFinish: Cell::new(false),
            d_epg: RefCell::new(None),
            d_proofInternal: RefCell::new(None),
            d_proofExternal: RefCell::new(None),
            d_context,
        }
    }

    /// Get Node assignment in circuit.  Assert-fails if Node is unassigned.
    pub fn getAssignment(&self, n: &TNode) -> bool {
        let i = self.d_state.find(n);
        Assert!(i.as_ref().is_some_and(|i| *i.get() != UNASSIGNED));
        i.is_some_and(|i| *i.get() == ASSIGNED_TO_TRUE)
    }

    // Use custom context to ensure propagator is reset after use
    pub fn initialize(&self) {
        if self.d_needsFinish.get() {
            self.d_context.pop();
        }
        self.d_context.push();
        self.d_needsFinish.set(true);
    }

    pub fn getLearnedLiterals(&self) -> Rc<RefCell<Vec<TrustNode>>> {
        self.d_learnedLiterals.clone()
    }

    /// Assert for propagation
    pub fn assertTrue(&self, assertion: &TNode) {
        if assertion.getKind() == Kind::CONST_BOOLEAN && !*assertion.getConst::<bool>() {
            self.makeConflict(&Node::from(assertion));
        } else if assertion.getKind() == Kind::AND {
            let env = self.base.env();
            let prover = ProofCircuitPropagatorBackward::new(
                &env.getNodeManager(),
                env.getProofNodeManager().as_ref(),
                assertion,
                true,
            );
            if self.isProofEnabled() {
                self.addProof(assertion, Some(prover.assume(&Node::from(assertion))));
            }
            for it in 0..assertion.getNumChildren() {
                self.addProof(&assertion[it], prover.andTrue(it));
                self.assertTrue(&assertion[it]);
            }
        } else {
            // Analyze the assertion for back-edges and all that
            self.computeBackEdges(assertion);
            // Assign the given assertion to true
            let proof = if self.isProofEnabled() {
                Some(self.pnm().mkAssume(&Node::from(assertion)))
            } else {
                None
            };
            self.assignAndEnqueue(assertion, true, proof);
        }
    }

    /// Propagate through the asserted circuit propagator. New information
    /// discovered by the propagator are put in the substitutions vector used in
    /// construction.
    ///
    /// @return a trust node encapsulating the proof for a conflict as a lemma that
    /// proves false, or the null trust node otherwise
    #[must_use]
    pub fn propagate(&self) -> TrustNode {
        let mut i = 0;
        while i < self.d_propagationQueue.borrow().len() && self.d_conflict.get().isNull() {
            // The current node we are propagating
            let current = self.d_propagationQueue.borrow()[i].clone();
            let assignment = self.getAssignment(&current);

            // Is this an atom
            let atom = <dyn Theory>::theoryOf_node(&current, None, None) != THEORY_BOOL
                || current.isVar()
                || (current.getKind() == Kind::EQUAL && (current[0].isVar() && current[1].isVar()));

            // If an atom, add to the list for simplification
            if atom
                || (current.getKind() == Kind::EQUAL && (current[0].isVar() || current[1].isVar()))
            {
                let lit = if assignment {
                    Node::from(&current)
                } else {
                    current.notNode()
                };

                if self.isProofEnabled() {
                    if self.epg().hasProofFor(&lit) {
                        // if we have a parent proof generator that provides
                        // proofs of the inputs to this class, we must use the
                        // lazy proof chain
                        let mut pg: Rc<dyn ProofGenerator> = self.proofInternal();
                        let proofExternal = self.d_proofExternal.borrow().clone();
                        if let Some(proofExternal) = proofExternal {
                            proofExternal.addLazyStep(&lit, &pg);
                            pg = proofExternal;
                        }
                        let tlit = TrustNode::mkTrustLemma(&lit, Some(&pg));
                        self.d_learnedLiterals.borrow_mut().push(tlit);
                    } else {
                        let warning = self.base.warning();
                        stream!(
                            &mut *warning.borrow_mut(),
                            "CircuitPropagator: Proof is missing for ",
                            &lit,
                            "\n"
                        );
                        let tlit = TrustNode::mkTrustLemma(&lit, None);
                        self.d_learnedLiterals.borrow_mut().push(tlit);
                    }
                } else {
                    let tlit = TrustNode::mkTrustLemma(&lit, None);
                    self.d_learnedLiterals.borrow_mut().push(tlit);
                }
            }

            // Propagate this value to the children (if not an atom or a constant)
            if self.d_backwardPropagation && !atom && !current.isConst() {
                self.propagateBackward(&current, assignment);
            }
            // Propagate this value to the parents
            if self.d_forwardPropagation {
                self.propagateForward(&current, assignment);
            }
            i += 1;
        }

        // No conflict
        self.d_conflict.get().clone()
    }

    /// Get the back edges of this circuit.
    pub fn getBackEdges(&self) -> Ref<'_, BackEdgesMap> {
        self.d_backEdges.borrow()
    }

    /// Invert a set value
    pub fn neg(value: AssignmentStatus) -> AssignmentStatus {
        Assert!(value != UNASSIGNED);
        if value == ASSIGNED_TO_TRUE {
            ASSIGNED_TO_FALSE
        } else {
            ASSIGNED_TO_TRUE
        }
    }

    /// True iff Node is assigned in circuit (either true or false).
    pub fn isAssigned(&self, n: &TNode) -> bool {
        self.d_state.find(n).is_some_and(|i| *i.get() != UNASSIGNED)
    }

    /// True iff Node is assigned to the value.
    pub fn isAssignedTo(&self, n: &TNode, value: bool) -> bool {
        let Some(i) = self.d_state.find(n) else {
            return false;
        };
        let state = *i.get();
        if value && (state == ASSIGNED_TO_TRUE) {
            return true;
        }
        if !value && (state == ASSIGNED_TO_FALSE) {
            return true;
        }
        false
    }

    /// Enable proofs based on context and parent proof generator.
    ///
    /// If parent is non-null, then it is responsible for the proofs provided
    /// to this class.
    pub fn enableProofs(&self, ctx: &Context, defParent: Option<&Rc<dyn ProofGenerator>>) {
        let pnm = self.pnm();
        let epg = Rc::new(EagerProofGenerator::new(
            &pnm,
            Some(ctx),
            "EagerProofGenerator",
        ));
        let epgGen: Rc<dyn ProofGenerator> = epg.clone();
        *self.d_epg.borrow_mut() = Some(epg);
        *self.d_proofInternal.borrow_mut() = Some(Rc::new(LazyCDProofChain::new(
            &pnm,
            true,
            Some(ctx),
            Some(&epgGen),
            true,
            "CircuitPropInternalLazyChain",
        )));
        if defParent.is_some() {
            // If we provide a parent proof generator (defParent), we want the
            // ASSUME leafs of proofs provided by this class to call the
            // getProofFor method on the parent. To do this, we use a
            // LazyCDProofChain.
            *self.d_proofExternal.borrow_mut() = Some(Rc::new(LazyCDProofChain::new(
                &pnm,
                true,
                Some(ctx),
                defParent,
                false,
                "CircuitPropExternalLazyChain",
            )));
        }
    }

    /// Assign Node in circuit with the value and add it to the queue; note
    /// conflicts.
    fn assignAndEnqueue(&self, n: &TNode, value: bool, proof: Option<Pf>) {
        if n.getKind() == Kind::CONST_BOOLEAN {
            // Assigning a constant to the opposite value is dumb
            if value != *n.getConst::<bool>() {
                self.makeConflict(&Node::from(n));
                return;
            }
        }

        if self.isProofEnabled() {
            match proof {
                None => {
                    let warning = self.base.warning();
                    stream!(
                        &mut *warning.borrow_mut(),
                        "CircuitPropagator: Proof is missing for ",
                        n,
                        "\n"
                    );
                    DebugUnhandled!();
                }
                Some(proof) => {
                    Assert!(!proof.getResult().isNull());
                    let expected = if value { Node::from(n) } else { n.negate() };
                    if proof.getResult() != expected {
                        let warning = self.base.warning();
                        stream!(
                            &mut *warning.borrow_mut(),
                            "CircuitPropagator: Incorrect proof: ",
                            &expected,
                            " vs. ",
                            &proof.getResult(),
                            "\n"
                        );
                    }
                    self.addProof(&TNode::from(&expected), Some(proof));
                }
            }
        }

        // Get the current assignment
        let state = *self.d_state.index(n).get();

        if state != UNASSIGNED {
            // If the node is already assigned we might have a conflict
            if value != (state == ASSIGNED_TO_TRUE) {
                self.makeConflict(&Node::from(n));
            }
        } else {
            // If unassigned, mark it as assigned
            self.d_state.index(n).set(&if value {
                ASSIGNED_TO_TRUE
            } else {
                ASSIGNED_TO_FALSE
            });
            // Add for further propagation
            self.d_propagationQueue.borrow_mut().push(n.clone());
        }
    }

    /// Store a conflict for the case that we have derived both n and n.negate()
    /// to be true.
    fn makeConflict(&self, n: &Node) {
        let bfalse = self.base.nodeManager().mkConst(&false);
        let mut g: Option<Rc<dyn ProofGenerator>> = None;
        if self.isProofEnabled() {
            let epg = self.epg();
            if epg.hasProofFor(&bfalse) {
                return;
            }
            let env = self.base.env();
            let pcp = ProofCircuitPropagator::new(
                &env.getNodeManager(),
                env.getProofNodeManager().as_ref(),
            );
            if *n == bfalse {
                epg.setProofFor(&bfalse, &pcp.assume(&bfalse));
            } else {
                // Use nPf to ensure deterministic node ID assignments
                let nPf = pcp.assume(n);
                let pf = pcp
                    .conflict(&nPf, &pcp.assume(&n.negate()))
                    .expect("a proof of the conflict of the circuit propagator");
                epg.setProofFor(&bfalse, &pf);
            }
            g = Some(self.proofInternal());
        }
        self.d_conflict
            .set(&TrustNode::mkTrustLemma(&bfalse, g.as_ref()));
    }

    /// Compute the map from nodes to the nodes that use it.
    fn computeBackEdges(&self, node: &TNode) {
        // Vector of nodes to visit
        let mut toVisit: Vec<TNode> = Vec::new();

        // Start with the top node
        let n = Node::from(node);
        if !self.d_seen.contains(&n) {
            toVisit.push(node.clone());
            self.d_seen.insert(&n);
        }

        // Initialize the back-edges for the root, so we don't have a special case
        self.d_backEdges.borrow_mut().entry(n).or_default();

        // Go through the visit list
        let mut i = 0;
        while i < toVisit.len() {
            // Node we need to visit
            let current = toVisit[i].clone();
            Assert!(self.d_seen.contains(&Node::from(&current)));

            // If this not an atom visit all the children and compute the back
            // edges
            if <dyn Theory>::theoryOf_node(&current, None, None) == THEORY_BOOL {
                for child in 0..current.getNumChildren() {
                    let childNode = current[child].clone();
                    // Add the back edge
                    self.d_backEdges
                        .borrow_mut()
                        .entry(Node::from(&childNode))
                        .or_default()
                        .push(Node::from(&current));
                    // Add to the queue if not seen yet
                    let c = Node::from(&childNode);
                    if !self.d_seen.contains(&c) {
                        toVisit.push(childNode);
                        self.d_seen.insert(&c);
                    }
                }
            }
            i += 1;
        }
    }

    /// Propagate new information backward in circuit to
    /// the children of "in".
    fn propagateBackward(&self, parent: &TNode, parentAssignment: bool) {
        let env = self.base.env();
        let prover = ProofCircuitPropagatorBackward::new(
            &env.getNodeManager(),
            env.getProofNodeManager().as_ref(),
            parent,
            parentAssignment,
        );
        let parentNode = Node::from(parent);
        let n = parent.getNumChildren();

        // backward rules
        match parent.getKind() {
            Kind::AND => {
                if parentAssignment {
                    // AND = TRUE: forall children c, assign(c = TRUE)
                    for i in 0..n {
                        self.assignAndEnqueue(&parent[i], true, prover.andTrue(i));
                    }
                } else {
                    // AND = FALSE: if all children BUT ONE == TRUE, assign(c = FALSE)
                    let holdout = find_if_unique(0, n, |x| !self.isAssignedTo(&parent[x], true));
                    if holdout != n {
                        self.assignAndEnqueue(
                            &parent[holdout],
                            false,
                            prover.andFalse(&parentNode, holdout),
                        );
                    }
                }
            }
            Kind::OR => {
                if parentAssignment {
                    // OR = TRUE: if all children BUT ONE == FALSE, assign(c = TRUE)
                    let holdout = find_if_unique(0, n, |x| !self.isAssignedTo(&parent[x], false));
                    if holdout != n {
                        self.assignAndEnqueue(
                            &parent[holdout],
                            true,
                            prover.orTrue(&parentNode, holdout),
                        );
                    }
                } else {
                    // OR = FALSE: forall children c, assign(c = FALSE)
                    for i in 0..n {
                        self.assignAndEnqueue(&parent[i], false, prover.orFalse(i));
                    }
                }
            }
            Kind::NOT => {
                // NOT = b: assign(c = !b)
                self.assignAndEnqueue(
                    &parent[0],
                    !parentAssignment,
                    prover.Not(!parentAssignment, &parentNode),
                );
            }
            Kind::ITE => {
                if self.isAssignedTo(&parent[0], true) {
                    // ITE c x y = v: if c is assigned and TRUE, assign(x = v)
                    self.assignAndEnqueue(&parent[1], parentAssignment, prover.iteC(true));
                } else if self.isAssignedTo(&parent[0], false) {
                    // ITE c x y = v: if c is assigned and FALSE, assign(y = v)
                    self.assignAndEnqueue(&parent[2], parentAssignment, prover.iteC(false));
                } else if self.isAssigned(&parent[1]) && self.isAssigned(&parent[2]) {
                    if self.getAssignment(&parent[1]) == parentAssignment
                        && self.getAssignment(&parent[2]) != parentAssignment
                    {
                        // ITE c x y = v: if c is unassigned, x and y are
                        // assigned, x==v and y!=v, assign(c = TRUE)
                        self.assignAndEnqueue(&parent[0], true, prover.iteIsCase(1));
                    } else if self.getAssignment(&parent[1]) != parentAssignment
                        && self.getAssignment(&parent[2]) == parentAssignment
                    {
                        // ITE c x y = v: if c is unassigned, x and y are
                        // assigned, x!=v and y==v, assign(c = FALSE)
                        self.assignAndEnqueue(&parent[0], false, prover.iteIsCase(0));
                    }
                }
            }
            Kind::EQUAL => {
                Assert!(parent[0].getType(None).isBoolean());
                if parentAssignment {
                    // IFF x y = TRUE: if x [resp y] is assigned, assign(y = x.assignment
                    // [resp x = y.assignment])
                    if self.isAssigned(&parent[0]) {
                        let a = self.getAssignment(&parent[0]);
                        self.assignAndEnqueue(&parent[1], a, prover.eqYFromX(a, &parentNode));
                    } else if self.isAssigned(&parent[1]) {
                        let a = self.getAssignment(&parent[1]);
                        self.assignAndEnqueue(&parent[0], a, prover.eqXFromY(a, &parentNode));
                    }
                } else {
                    // IFF x y = FALSE: if x [resp y] is assigned, assign(y = !x.assignment
                    // [resp x = !y.assignment])
                    if self.isAssigned(&parent[0]) {
                        let a = self.getAssignment(&parent[0]);
                        self.assignAndEnqueue(&parent[1], !a, prover.neqYFromX(a, &parentNode));
                    } else if self.isAssigned(&parent[1]) {
                        let a = self.getAssignment(&parent[1]);
                        self.assignAndEnqueue(&parent[0], !a, prover.neqXFromY(a, &parentNode));
                    }
                }
            }
            Kind::IMPLIES => {
                if parentAssignment {
                    if self.isAssignedTo(&parent[0], true) {
                        // IMPLIES x y = TRUE, and x == TRUE: assign(y = TRUE)
                        self.assignAndEnqueue(&parent[1], true, prover.impliesYFromX(&parentNode));
                    }
                    if self.isAssignedTo(&parent[1], false) {
                        // IMPLIES x y = TRUE, and y == FALSE: assign(x = FALSE)
                        self.assignAndEnqueue(&parent[0], false, prover.impliesXFromY(&parentNode));
                    }
                } else {
                    // IMPLIES x y = FALSE: assign(x = TRUE) and assign(y = FALSE)
                    self.assignAndEnqueue(&parent[0], true, prover.impliesNegX());
                    self.assignAndEnqueue(&parent[1], false, prover.impliesNegY());
                }
            }
            Kind::XOR => {
                if parentAssignment {
                    if self.isAssigned(&parent[0]) {
                        // XOR x y = TRUE, and x assigned, assign(y = !assignment(x))
                        let a = self.getAssignment(&parent[0]);
                        self.assignAndEnqueue(
                            &parent[1],
                            !a,
                            prover.xorYFromX(!parentAssignment, a, &parentNode),
                        );
                    } else if self.isAssigned(&parent[1]) {
                        // XOR x y = TRUE, and y assigned, assign(x = !assignment(y))
                        let a = self.getAssignment(&parent[1]);
                        self.assignAndEnqueue(
                            &parent[0],
                            !a,
                            prover.xorXFromY(!parentAssignment, a, &parentNode),
                        );
                    }
                } else if self.isAssigned(&parent[0]) {
                    // XOR x y = FALSE, and x assigned, assign(y = assignment(x))
                    let a = self.getAssignment(&parent[0]);
                    self.assignAndEnqueue(
                        &parent[1],
                        a,
                        prover.xorYFromX(!parentAssignment, a, &parentNode),
                    );
                } else if self.isAssigned(&parent[1]) {
                    // XOR x y = FALSE, and y assigned, assign(x = assignment(y))
                    let a = self.getAssignment(&parent[1]);
                    self.assignAndEnqueue(
                        &parent[0],
                        a,
                        prover.xorXFromY(!parentAssignment, a, &parentNode),
                    );
                }
            }
            _ => Unhandled!(),
        }
    }

    /// Propagate new information forward in circuit to
    /// the parents of "in".
    fn propagateForward(&self, child: &TNode, childAssignment: bool) {
        // Get the back any nodes where this is child
        //
        // eikon: a copy, as the loop calls other methods; propagation does
        // not change the back edges.
        let parents: Vec<Node> = self.d_backEdges.borrow()[&Node::from(child)].clone();

        // Go through the parents and see if there is anything to propagate
        let env = self.base.env();
        let nm = env.getNodeManager();
        let pnm = env.getProofNodeManager();
        let childNode = Node::from(child);
        for parentNode in &parents {
            if !self.d_conflict.get().isNull() {
                break;
            }
            // The current parent of the child
            let parent = TNode::from(parentNode);
            Assert!(hasSubterm(&parent, child, None));

            let prover =
                ProofCircuitPropagatorForward::new(&nm, pnm.as_ref(), &childNode, parentNode);
            let n = parent.getNumChildren();

            // Forward rules
            match parent.getKind() {
                Kind::AND => {
                    if childAssignment {
                        let holdout = (0..n)
                            .find(|&x| !self.isAssignedTo(&parent[x], true))
                            .unwrap_or(n);

                        if holdout == n {
                            // all children are assigned TRUE
                            // AND ...(x=TRUE)...: if all children now assigned to TRUE,
                            // assign(AND = TRUE)
                            self.assignAndEnqueue(&parent, true, prover.andAllTrue());
                        } else if self.isAssignedTo(&parent, false) {
                            // the AND is FALSE
                            // is the holdout unique ?
                            let other = (holdout + 1..n)
                                .find(|&x| !self.isAssignedTo(&parent[x], true))
                                .unwrap_or(n);
                            if other == n {
                                // the holdout is unique
                                // AND ...(x=TRUE)...: if all children BUT ONE now assigned to
                                // TRUE, and AND == FALSE, assign(last_holdout = FALSE)
                                self.assignAndEnqueue(
                                    &parent[holdout],
                                    false,
                                    prover.andFalse(parentNode, holdout),
                                );
                            }
                        }
                    } else {
                        // AND ...(x=FALSE)...: assign(AND = FALSE)
                        self.assignAndEnqueue(&parent, false, prover.andOneFalse());
                    }
                }
                Kind::OR => {
                    if childAssignment {
                        // OR ...(x=TRUE)...: assign(OR = TRUE)
                        self.assignAndEnqueue(&parent, true, prover.orOneTrue());
                    } else {
                        let holdout = (0..n)
                            .find(|&x| !self.isAssignedTo(&parent[x], false))
                            .unwrap_or(n);
                        if holdout == n {
                            // all children are assigned FALSE
                            // OR ...(x=FALSE)...: if all children now assigned to FALSE,
                            // assign(OR = FALSE)
                            self.assignAndEnqueue(&parent, false, prover.orFalse());
                        } else if self.isAssignedTo(&parent, true) {
                            // the OR is TRUE
                            // is the holdout unique ?
                            let other = (holdout + 1..n)
                                .find(|&x| !self.isAssignedTo(&parent[x], false))
                                .unwrap_or(n);
                            if other == n {
                                // the holdout is unique
                                // OR ...(x=FALSE)...: if all children BUT ONE now assigned to
                                // FALSE, and OR == TRUE, assign(last_holdout = TRUE)
                                self.assignAndEnqueue(
                                    &parent[holdout],
                                    true,
                                    prover.orTrue(parentNode, holdout),
                                );
                            }
                        }
                    }
                }

                Kind::NOT => {
                    // NOT (x=b): assign(NOT = !b)
                    self.assignAndEnqueue(
                        &parent,
                        !childAssignment,
                        prover.Not(childAssignment, parentNode),
                    );
                }

                Kind::ITE => {
                    if *child == parent[0] {
                        if childAssignment {
                            if self.isAssigned(&parent[1]) {
                                // ITE (c=TRUE) x y: if x is assigned, assign(ITE = x.assignment)
                                let a = self.getAssignment(&parent[1]);
                                self.assignAndEnqueue(&parent, a, prover.iteEvalThen(a));
                            }
                        } else if self.isAssigned(&parent[2]) {
                            // ITE (c=FALSE) x y: if y is assigned, assign(ITE = y.assignment)
                            let a = self.getAssignment(&parent[2]);
                            self.assignAndEnqueue(&parent, a, prover.iteEvalElse(a));
                        }
                    }
                    if *child == parent[1] && self.isAssignedTo(&parent[0], true) {
                        // ITE c (x=v) y: if c is assigned and TRUE, assign(ITE = v)
                        self.assignAndEnqueue(
                            &parent,
                            childAssignment,
                            prover.iteEvalThen(childAssignment),
                        );
                    }
                    if *child == parent[2] {
                        Assert!(*child == parent[2]);
                        if self.isAssignedTo(&parent[0], false) {
                            // ITE c x (y=v): if c is assigned and FALSE, assign(ITE = v)
                            self.assignAndEnqueue(
                                &parent,
                                childAssignment,
                                prover.iteEvalElse(childAssignment),
                            );
                        }
                    }
                }
                Kind::EQUAL => {
                    Assert!(parent[0].getType(None).isBoolean());
                    if self.isAssigned(&parent[0]) && self.isAssigned(&parent[1]) {
                        // IFF x y: if x and y is assigned, assign(IFF = (x.assignment <=>
                        // y.assignment))
                        let a0 = self.getAssignment(&parent[0]);
                        let a1 = self.getAssignment(&parent[1]);
                        self.assignAndEnqueue(&parent, a0 == a1, prover.eqEval(a0, a1));
                    } else if self.isAssigned(&parent) {
                        if *child == parent[0] {
                            if self.getAssignment(&parent) {
                                // IFF (x = b) y: if IFF is assigned to TRUE, assign(y = b)
                                self.assignAndEnqueue(
                                    &parent[1],
                                    childAssignment,
                                    prover.eqYFromX(childAssignment, parentNode),
                                );
                            } else {
                                // IFF (x = b) y: if IFF is assigned to FALSE, assign(y = !b)
                                self.assignAndEnqueue(
                                    &parent[1],
                                    !childAssignment,
                                    prover.neqYFromX(childAssignment, parentNode),
                                );
                            }
                        } else {
                            Assert!(*child == parent[1]);
                            if self.getAssignment(&parent) {
                                // IFF x y = b: if IFF is assigned to TRUE, assign(x = b)
                                self.assignAndEnqueue(
                                    &parent[0],
                                    childAssignment,
                                    prover.eqXFromY(childAssignment, parentNode),
                                );
                            } else {
                                // IFF x y = b y: if IFF is assigned to FALSE, assign(x = !b)
                                self.assignAndEnqueue(
                                    &parent[0],
                                    !childAssignment,
                                    prover.neqXFromY(childAssignment, parentNode),
                                );
                            }
                        }
                    }
                }
                Kind::IMPLIES => {
                    if self.isAssigned(&parent[0]) && self.isAssigned(&parent[1]) {
                        // IMPLIES (x=v1) (y=v2): assign(IMPLIES = (!v1 || v2))
                        let a0 = self.getAssignment(&parent[0]);
                        let a1 = self.getAssignment(&parent[1]);
                        self.assignAndEnqueue(&parent, !a0 || a1, prover.impliesEval(a0, a1));
                    } else {
                        if *child == parent[0]
                            && childAssignment
                            && self.isAssignedTo(&parent, true)
                        {
                            // IMPLIES (x=TRUE) y [with IMPLIES == TRUE]: assign(y = TRUE)
                            self.assignAndEnqueue(
                                &parent[1],
                                true,
                                prover.impliesYFromX(parentNode),
                            );
                        }
                        if *child == parent[1]
                            && !childAssignment
                            && self.isAssignedTo(&parent, true)
                        {
                            // IMPLIES x (y=FALSE) [with IMPLIES == TRUE]: assign(x = FALSE)
                            self.assignAndEnqueue(
                                &parent[0],
                                false,
                                prover.impliesXFromY(parentNode),
                            );
                        }
                        // Note that IMPLIES == FALSE doesn't need any cases here
                        // because if that assignment has been done, we've already
                        // propagated all the children (in back-propagation).
                    }
                }
                Kind::XOR => {
                    if self.isAssigned(&parent) {
                        let a = self.getAssignment(&parent);
                        if *child == parent[0] {
                            // XOR (x=v) y [with XOR assigned], assign(y = (v ^ XOR)
                            self.assignAndEnqueue(
                                &parent[1],
                                childAssignment != a,
                                prover.xorYFromX(!a, childAssignment, parentNode),
                            );
                        } else {
                            Assert!(*child == parent[1]);
                            // XOR x (y=v) [with XOR assigned], assign(x = (v ^ XOR))
                            self.assignAndEnqueue(
                                &parent[0],
                                childAssignment != a,
                                prover.xorXFromY(!a, childAssignment, parentNode),
                            );
                        }
                    }
                    if self.isAssigned(&parent[0]) && self.isAssigned(&parent[1]) {
                        let a0 = self.getAssignment(&parent[0]);
                        let a1 = self.getAssignment(&parent[1]);
                        self.assignAndEnqueue(&parent, a0 != a1, prover.xorEval(a0, a1));
                    }
                }
                _ => Unhandled!(),
            }
        }
    }

    /// Are proofs enabled?
    fn isProofEnabled(&self) -> bool {
        self.d_proofInternal.borrow().is_some()
    }

    /// Adds a new proof for f, or drops it if we already have a proof
    fn addProof(&self, f: &TNode, pf: Option<Pf>) {
        if self.isProofEnabled() {
            let epg = self.epg();
            let f = Node::from(f);
            if !epg.hasProofFor(&f) {
                epg.setProofFor(&f, &pf.expect("a proof for the circuit propagator"));
            }
        }
    }

    /// eikon: the proof node manager, which cvc5 dereferences when proofs
    /// are enabled.
    fn pnm(&self) -> Rc<crate::proof::proof_node_manager::ProofNodeManager> {
        self.base
            .env()
            .getProofNodeManager()
            .expect("a proof node manager for the circuit propagator")
    }

    /// eikon: `d_epg`, set when proofs are enabled.
    fn epg(&self) -> Rc<EagerProofGenerator> {
        self.d_epg.borrow().clone().expect("proofs enabled")
    }

    /// eikon: `d_proofInternal`, set when proofs are enabled.
    fn proofInternal(&self) -> Rc<dyn ProofGenerator> {
        self.d_proofInternal
            .borrow()
            .clone()
            .expect("proofs enabled")
    }
}
