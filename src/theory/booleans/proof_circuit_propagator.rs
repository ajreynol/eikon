//! Port of src/theory/booleans/proof_circuit_propagator.{h,cpp}.
//!
//! Proofs for the non-clausal circuit propagator.
//!
//! eikon: the derived classes hold the base class as `base` and reach its
//! methods through `Deref`, as nothing is virtual. A proof that cvc5 returns
//! as a `std::shared_ptr<ProofNode>`, null when proofs are disabled or a
//! step fails its check, is an `Option<Pf>`; where cvc5 would dereference a
//! null one (as the premise of another step), eikon panics. A
//! `TNode::iterator` into the children of a node is the child's position.
//! Arguments are evaluated from left to right, as by the reference build's
//! compiler, which decides the order in which nodes are made.

use std::ops::Deref;
use std::rc::Rc;

use crate::expr::node_manager::NodeManager;
use crate::proof::proof_node::Pf;
use crate::proof::proof_node_manager::ProofNodeManager;
use crate::util::rational::Rational;
use crate::{Assert, Kind, Node, ProofRule, TNode};

/// Shorthand to create a Node from a constant number
fn mkInt(nm: &NodeManager, val: usize) -> Node {
    nm.mkConstInt(&Rational::from(val as i64))
}

/// Collect all children from parent except for one particular child (the
/// "holdout"). The holdout is given as iterator, and should be an iterator into
/// the [parent.begin(),parent.end()] range.
fn collectButHoldout(parent: &TNode, holdout: usize) -> Vec<Node> {
    let mut lits = Vec::new();
    for i in 0..parent.getNumChildren() {
        if i != holdout {
            lits.push(Node::from(&parent[i]));
        }
    }
    lits
}

/// eikon: a proof that cvc5 dereferences, here as the premise of a step.
fn premise(pf: Option<Pf>) -> Pf {
    pf.expect("a proof of a premise of the circuit propagator")
}

/// Base class for for CircuitPropagatorProofs.
/// This class collects common functionality for proofs of backward and forward
/// propagation.
pub struct ProofCircuitPropagator {
    /// The associated node manager
    d_nm: Rc<NodeManager>,
    /// The proof node manager
    d_pnm: Option<Rc<ProofNodeManager>>,
}

impl ProofCircuitPropagator {
    pub fn new(nm: &Rc<NodeManager>, pnm: Option<&Rc<ProofNodeManager>>) -> Self {
        Self {
            d_nm: nm.clone(),
            d_pnm: pnm.cloned(),
        }
    }

    /// eikon: `d_pnm`, which cvc5 dereferences.
    fn pnm(&self) -> &Rc<ProofNodeManager> {
        self.d_pnm
            .as_ref()
            .expect("a proof node manager for the circuit propagator")
    }

    /// Assuming the given node
    pub fn assume(&self, n: &Node) -> Pf {
        self.pnm().mkAssume(n)
    }

    /// Apply CONTRA rule. Takes care of switching a and b if necessary
    pub fn conflict(&self, a: &Pf, b: &Pf) -> Option<Pf> {
        if a.getResult().notNode() == b.getResult() {
            return self.mkProof(ProofRule::CONTRA, &[a.clone(), b.clone()], &[]);
        }
        Assert!(a.getResult() == b.getResult().notNode());
        self.mkProof(ProofRule::CONTRA, &[b.clone(), a.clone()], &[])
    }

    /// (and true ... holdout true ...)  -->  holdout
    pub fn andFalse(&self, parent: &Node, holdout: usize) -> Option<Pf> {
        if self.disabled() {
            return None;
        }
        let clause = self.mkProof(ProofRule::NOT_AND, &[self.assume(&parent.notNode())], &[]);
        self.mkNot(self.mkCResolution(
            clause,
            &collectButHoldout(&TNode::from(parent), holdout),
            false,
        ))
    }

    /// (or false ... holdout false ...)  ->  holdout
    pub fn orTrue(&self, parent: &Node, holdout: usize) -> Option<Pf> {
        if self.disabled() {
            return None;
        }
        self.mkCResolution(
            Some(self.assume(parent)),
            &collectButHoldout(&TNode::from(parent), holdout),
            true,
        )
    }

    /// (not x) is true  -->  x is false (and vice versa)
    pub fn Not(&self, negate: bool, parent: &Node) -> Option<Pf> {
        if self.disabled() {
            return None;
        }
        self.mkNot(Some(self.assume(&if negate {
            Node::from(&parent[0])
        } else {
            parent.clone()
        })))
    }

    /// (=> X false)  -->  (not X)
    pub fn impliesXFromY(&self, parent: &Node) -> Option<Pf> {
        if self.disabled() {
            return None;
        }
        self.mkNot(self.mkResolution(
            self.mkProof(ProofRule::IMPLIES_ELIM, &[self.assume(parent)], &[]),
            &Node::from(&parent[1]),
            true,
        ))
    }

    /// (=> true Y)  -->  Y
    pub fn impliesYFromX(&self, parent: &Node) -> Option<Pf> {
        if self.disabled() {
            return None;
        }
        self.mkResolution(
            self.mkProof(ProofRule::IMPLIES_ELIM, &[self.assume(parent)], &[]),
            &Node::from(&parent[0]),
            false,
        )
    }

    /// Derive X from (= X Y)
    pub fn eqXFromY(&self, y: bool, parent: &Node) -> Option<Pf> {
        if self.disabled() {
            return None;
        }
        if y {
            let assumption = self.assume(&Node::from(&parent[1]));
            let symm = premise(self.mkProof(ProofRule::SYMM, &[self.assume(parent)], &[]));
            return self.mkProof(ProofRule::EQ_RESOLVE, &[assumption, symm], &[]);
        }
        self.mkNot(self.mkResolution(
            self.mkProof(ProofRule::EQUIV_ELIM1, &[self.assume(parent)], &[]),
            &Node::from(&parent[1]),
            true,
        ))
    }

    /// Derive Y from (= X Y)
    pub fn eqYFromX(&self, x: bool, parent: &Node) -> Option<Pf> {
        if self.disabled() {
            return None;
        }
        if x {
            return self.mkProof(
                ProofRule::EQ_RESOLVE,
                &[self.assume(&Node::from(&parent[0])), self.assume(parent)],
                &[],
            );
        }
        self.mkNot(self.mkResolution(
            self.mkProof(ProofRule::EQUIV_ELIM2, &[self.assume(parent)], &[]),
            &Node::from(&parent[0]),
            true,
        ))
    }

    /// Derive X from (not (= X Y))
    pub fn neqXFromY(&self, y: bool, parent: &Node) -> Option<Pf> {
        if self.disabled() {
            return None;
        }
        self.mkNot(self.mkResolution(
            self.mkProof(
                if y {
                    ProofRule::NOT_EQUIV_ELIM2
                } else {
                    ProofRule::NOT_EQUIV_ELIM1
                },
                &[self.assume(&parent.notNode())],
                &[],
            ),
            &Node::from(&parent[1]),
            !y,
        ))
    }

    /// Derive Y from (not (= X Y))
    pub fn neqYFromX(&self, x: bool, parent: &Node) -> Option<Pf> {
        if self.disabled() {
            return None;
        }
        self.mkNot(self.mkResolution(
            self.mkProof(
                if x {
                    ProofRule::NOT_EQUIV_ELIM2
                } else {
                    ProofRule::NOT_EQUIV_ELIM1
                },
                &[self.assume(&parent.notNode())],
                &[],
            ),
            &Node::from(&parent[0]),
            !x,
        ))
    }

    /// Uses (xor X Y) to derive the value of X.
    /// (xor X false)  -->  X
    /// (xor X true)  -->  (not X)
    /// (not (xor X false))  -->  (not X)
    /// (not (xor X true))  -->  X
    pub fn xorXFromY(&self, negated: bool, y: bool, parent: &Node) -> Option<Pf> {
        if self.disabled() {
            return None;
        }
        let assumption = if negated {
            parent.notNode()
        } else {
            parent.clone()
        };
        if y {
            return self.mkNot(self.mkResolution(
                self.mkProof(
                    if negated {
                        ProofRule::NOT_XOR_ELIM1
                    } else {
                        ProofRule::XOR_ELIM2
                    },
                    &[self.assume(&assumption)],
                    &[],
                ),
                &Node::from(&parent[1]),
                false,
            ));
        }
        self.mkNot(self.mkResolution(
            self.mkProof(
                if negated {
                    ProofRule::NOT_XOR_ELIM2
                } else {
                    ProofRule::XOR_ELIM1
                },
                &[self.assume(&assumption)],
                &[],
            ),
            &Node::from(&parent[1]),
            true,
        ))
    }

    /// Uses (xor X Y) to derive the value of Y.
    /// (xor false Y)  -->  Y
    /// (xor true Y)  -->  (not Y)
    /// (not (xor false Y))  -->  (not Y)
    /// (not (xor true Y))  -->  Y
    pub fn xorYFromX(&self, negated: bool, x: bool, parent: &Node) -> Option<Pf> {
        if self.disabled() {
            return None;
        }
        let assumption = if negated {
            parent.notNode()
        } else {
            parent.clone()
        };
        if x {
            return self.mkNot(self.mkResolution(
                self.mkProof(
                    if negated {
                        ProofRule::NOT_XOR_ELIM2
                    } else {
                        ProofRule::XOR_ELIM2
                    },
                    &[self.assume(&assumption)],
                    &[],
                ),
                &Node::from(&parent[0]),
                false,
            ));
        }
        self.mkNot(self.mkResolution(
            self.mkProof(
                if negated {
                    ProofRule::NOT_XOR_ELIM1
                } else {
                    ProofRule::XOR_ELIM1
                },
                &[self.assume(&assumption)],
                &[],
            ),
            &Node::from(&parent[0]),
            true,
        ))
    }

    /// Shorthand to check whether proof generation is disabled
    fn disabled(&self) -> bool {
        self.d_pnm.is_none()
    }

    /// Construct proof using the given rule, children and args
    fn mkProof(&self, rule: ProofRule, children: &[Pf], args: &[Node]) -> Option<Pf> {
        self.pnm().mkNode(rule, children, args, &Node::null())
    }

    /// Apply CHAIN_RESOLUTION rule.
    /// Constructs the args from the given literals and polarities (called ids in
    /// the proof rule). Automatically adds the clauses to resolve with as
    /// assumptions, depending on their polarity.
    fn mkCResolution_pols(
        &self,
        clause: Option<Pf>,
        lits: &[Node],
        polarity: &[bool],
    ) -> Option<Pf> {
        let mut children = vec![premise(clause)];
        let mut cpols = Vec::new();
        let mut clits = Vec::new();
        Assert!(lits.len() == polarity.len());
        for i in 0..lits.len() {
            let mut pol = polarity[i];
            let mut lit = lits[i].clone();
            if polarity[i] {
                if lit.getKind() == Kind::NOT {
                    lit = Node::from(&lit[0]);
                    pol = !pol;
                    children.push(self.assume(&lit));
                } else {
                    children.push(self.assume(&lit.notNode()));
                }
            } else {
                children.push(self.assume(&lit));
            }
            cpols.push(self.d_nm.mkConst(&pol));
            clits.push(lit);
        }
        let args = vec![
            self.d_nm.mkNode(Kind::SEXPR, &cpols),
            self.d_nm.mkNode(Kind::SEXPR, &clits),
        ];
        self.mkProof(ProofRule::CHAIN_RESOLUTION, &children, &args)
    }

    /// Shorthand for mkCResolution(clause, lits, {polarity, ...})
    fn mkCResolution(&self, clause: Option<Pf>, lits: &[Node], polarity: bool) -> Option<Pf> {
        self.mkCResolution_pols(clause, lits, &vec![polarity; lits.len()])
    }

    /// Apply RESOLUTION rule
    fn mkResolution(&self, clause: Option<Pf>, lit: &Node, polarity: bool) -> Option<Pf> {
        // Use t_true and t_false to ensure deterministic node ID assignments
        let t_true = self.d_nm.mkConst(&true);
        let t_false = self.d_nm.mkConst(&false);
        let clause = premise(clause);
        if polarity {
            if lit.getKind() == Kind::NOT {
                let lit0 = Node::from(&lit[0]);
                return self.mkProof(
                    ProofRule::RESOLUTION,
                    &[clause, self.assume(&lit0)],
                    &[t_false, lit0],
                );
            }
            return self.mkProof(
                ProofRule::RESOLUTION,
                &[clause, self.assume(&lit.notNode())],
                &[t_true, lit.clone()],
            );
        }
        self.mkProof(
            ProofRule::RESOLUTION,
            &[clause, self.assume(lit)],
            &[t_false, lit.clone()],
        )
    }

    /// Apply NOT_NOT_ELIM rule if n.getResult() is a nested negation
    fn mkNot(&self, n: Option<Pf>) -> Option<Pf> {
        let n = premise(n);
        let m = n.getResult();
        if m.getKind() == Kind::NOT && m[0].getKind() == Kind::NOT {
            return self.mkProof(ProofRule::NOT_NOT_ELIM, &[n], &[]);
        }
        Some(n)
    }
}

/// Proof generator for backward propagation
/// A backward propagation is triggered by the assignment of the parent node.
pub struct ProofCircuitPropagatorBackward {
    base: ProofCircuitPropagator,
    /// The parent node
    d_parent: Node,
    /// The assignment of d_parent
    d_parentAssignment: bool,
}

impl Deref for ProofCircuitPropagatorBackward {
    type Target = ProofCircuitPropagator;
    fn deref(&self) -> &ProofCircuitPropagator {
        &self.base
    }
}

impl ProofCircuitPropagatorBackward {
    pub fn new(
        nm: &Rc<NodeManager>,
        pnm: Option<&Rc<ProofNodeManager>>,
        parent: &TNode,
        parentAssignment: bool,
    ) -> Self {
        Self {
            base: ProofCircuitPropagator::new(nm, pnm),
            d_parent: Node::from(parent),
            d_parentAssignment: parentAssignment,
        }
    }

    /// and true  -->  child is true
    pub fn andTrue(&self, i: usize) -> Option<Pf> {
        if self.disabled() {
            return None;
        }
        // Create the assumption first: the evaluation order of function arguments
        // is unspecified, and both arguments may create nodes.
        let premise = self.assume(&self.d_parent);
        self.mkProof(ProofRule::AND_ELIM, &[premise], &[mkInt(&self.d_nm, i)])
    }

    /// or false  -->  child is false
    pub fn orFalse(&self, i: usize) -> Option<Pf> {
        if self.disabled() {
            return None;
        }
        // Create the assumption first: the evaluation order of function arguments
        // is unspecified, and both arguments may create nodes.
        let premise = self.assume(&self.d_parent.notNode());
        self.mkNot(self.mkProof(ProofRule::NOT_OR_ELIM, &[premise], &[mkInt(&self.d_nm, i)]))
    }

    /// Propagate on ite with evaluate condition
    /// (ite true t e)  -->  t
    /// (not (ite true t e))  -->  (not t)
    /// (ite false t e)  -->  e
    /// (not (ite false t e))  -->  (not e)
    pub fn iteC(&self, c: bool) -> Option<Pf> {
        if self.disabled() {
            return None;
        }
        if self.d_parentAssignment {
            return self.mkResolution(
                self.mkProof(
                    if c {
                        ProofRule::ITE_ELIM1
                    } else {
                        ProofRule::ITE_ELIM2
                    },
                    &[self.assume(&self.d_parent)],
                    &[],
                ),
                &Node::from(&self.d_parent[0]),
                !c,
            );
        }
        self.mkNot(self.mkResolution(
            self.mkProof(
                if c {
                    ProofRule::NOT_ITE_ELIM1
                } else {
                    ProofRule::NOT_ITE_ELIM2
                },
                &[self.assume(&self.d_parent.notNode())],
                &[],
            ),
            &Node::from(&self.d_parent[0]),
            !c,
        ))
    }

    /// For (ite c t e), we can derive the value for c
    /// c = 1: c = true
    /// c = 0: c = false
    pub fn iteIsCase(&self, c: u32) -> Option<Pf> {
        if self.disabled() {
            return None;
        }
        if self.d_parentAssignment {
            return self.mkResolution(
                self.mkProof(
                    if c == 0 {
                        ProofRule::ITE_ELIM1
                    } else {
                        ProofRule::ITE_ELIM2
                    },
                    &[self.assume(&self.d_parent)],
                    &[],
                ),
                &Node::from(&self.d_parent[c as usize + 1]),
                true,
            );
        }
        self.mkResolution(
            self.mkProof(
                if c == 0 {
                    ProofRule::NOT_ITE_ELIM1
                } else {
                    ProofRule::NOT_ITE_ELIM2
                },
                &[self.assume(&self.d_parent.notNode())],
                &[],
            ),
            &Node::from(&self.d_parent[c as usize + 1]),
            false,
        )
    }

    /// (not (=> X Y))  -->  X
    pub fn impliesNegX(&self) -> Option<Pf> {
        if self.disabled() {
            return None;
        }
        self.mkNot(self.mkProof(
            ProofRule::NOT_IMPLIES_ELIM1,
            &[self.assume(&self.d_parent.notNode())],
            &[],
        ))
    }

    /// (not (=> X Y))  -->  (not Y)
    pub fn impliesNegY(&self) -> Option<Pf> {
        if self.disabled() {
            return None;
        }
        self.mkNot(self.mkProof(
            ProofRule::NOT_IMPLIES_ELIM2,
            &[self.assume(&self.d_parent.notNode())],
            &[],
        ))
    }
}

/// Proof generator for forward propagation
/// A forward propagation is triggered by the assignment of a child node.
pub struct ProofCircuitPropagatorForward {
    base: ProofCircuitPropagator,
    /// The current child that triggered the propagations
    d_child: Node,
    /// The parent node used for propagation
    d_parent: Node,
}

impl Deref for ProofCircuitPropagatorForward {
    type Target = ProofCircuitPropagator;
    fn deref(&self) -> &ProofCircuitPropagator {
        &self.base
    }
}

impl ProofCircuitPropagatorForward {
    pub fn new(
        nm: &Rc<NodeManager>,
        pnm: Option<&Rc<ProofNodeManager>>,
        child: &Node,
        parent: &Node,
    ) -> Self {
        Self {
            base: ProofCircuitPropagator::new(nm, pnm),
            d_child: child.clone(),
            d_parent: parent.clone(),
        }
    }

    /// The position of d_child among the children of d_parent.
    fn childIndex(&self) -> usize {
        let n = self.d_parent.getNumChildren();
        (0..n)
            .position(|i| self.d_parent[i] == self.d_child)
            .unwrap_or(n)
    }

    /// All children are true  -->  and is true
    pub fn andAllTrue(&self) -> Option<Pf> {
        if self.disabled() {
            return None;
        }
        let mut children = Vec::new();
        for child in self.d_parent.begin() {
            children.push(self.assume(&Node::from(child)));
        }
        self.mkProof(ProofRule::AND_INTRO, &children, &[])
    }

    /// One child is false  -->  and is false
    pub fn andOneFalse(&self) -> Option<Pf> {
        if self.disabled() {
            return None;
        }
        let it = self.childIndex();
        self.mkResolution(
            self.mkProof(
                ProofRule::CNF_AND_POS,
                &[],
                &[self.d_parent.clone(), mkInt(&self.d_nm, it)],
            ),
            &self.d_child,
            true,
        )
    }

    /// One child is true  -->  or is true
    pub fn orOneTrue(&self) -> Option<Pf> {
        if self.disabled() {
            return None;
        }
        let it = self.childIndex();
        self.mkNot(self.mkResolution(
            self.mkProof(
                ProofRule::CNF_OR_NEG,
                &[],
                &[self.d_parent.clone(), mkInt(&self.d_nm, it)],
            ),
            &self.d_child,
            false,
        ))
    }

    /// or false  -->  all children are false
    pub fn orFalse(&self) -> Option<Pf> {
        if self.disabled() {
            return None;
        }
        let children: Vec<Node> = self.d_parent.begin().map(Node::from).collect();
        self.mkCResolution(
            self.mkProof(
                ProofRule::CNF_OR_POS,
                &[],
                std::slice::from_ref(&self.d_parent),
            ),
            &children,
            true,
        )
    }

    /// Evaluate (ite true X _) from X
    pub fn iteEvalThen(&self, x: bool) -> Option<Pf> {
        if self.disabled() {
            return None;
        }
        self.mkCResolution_pols(
            self.mkProof(
                if x {
                    ProofRule::CNF_ITE_NEG1
                } else {
                    ProofRule::CNF_ITE_POS1
                },
                &[],
                std::slice::from_ref(&self.d_parent),
            ),
            &[Node::from(&self.d_parent[0]), Node::from(&self.d_parent[1])],
            &[false, !x],
        )
    }

    /// Evaluate (ite false _ Y) from Y
    pub fn iteEvalElse(&self, y: bool) -> Option<Pf> {
        if self.disabled() {
            return None;
        }
        self.mkCResolution_pols(
            self.mkProof(
                if y {
                    ProofRule::CNF_ITE_NEG2
                } else {
                    ProofRule::CNF_ITE_POS2
                },
                &[],
                std::slice::from_ref(&self.d_parent),
            ),
            &[Node::from(&self.d_parent[0]), Node::from(&self.d_parent[2])],
            &[true, !y],
        )
    }

    /// Evaluate (= X Y) from X,Y
    pub fn eqEval(&self, x: bool, y: bool) -> Option<Pf> {
        if self.disabled() {
            return None;
        }
        let rule = if x == y {
            if x {
                ProofRule::CNF_EQUIV_NEG2
            } else {
                ProofRule::CNF_EQUIV_NEG1
            }
        } else if x {
            ProofRule::CNF_EQUIV_POS1
        } else {
            ProofRule::CNF_EQUIV_POS2
        };
        self.mkCResolution_pols(
            self.mkProof(rule, &[], std::slice::from_ref(&self.d_parent)),
            &[Node::from(&self.d_parent[0]), Node::from(&self.d_parent[1])],
            &[!x, !y],
        )
    }

    /// Evaluate (=> X Y) from X,Y
    pub fn impliesEval(&self, premise: bool, conclusion: bool) -> Option<Pf> {
        if self.disabled() {
            return None;
        }
        if !premise {
            return self.mkResolution(
                self.mkProof(
                    ProofRule::CNF_IMPLIES_NEG1,
                    &[],
                    std::slice::from_ref(&self.d_parent),
                ),
                &Node::from(&self.d_parent[0]),
                true,
            );
        }
        if conclusion {
            return self.mkResolution(
                self.mkProof(
                    ProofRule::CNF_IMPLIES_NEG2,
                    &[],
                    std::slice::from_ref(&self.d_parent),
                ),
                &Node::from(&self.d_parent[1]),
                false,
            );
        }
        self.mkCResolution_pols(
            self.mkProof(
                ProofRule::CNF_IMPLIES_POS,
                &[],
                std::slice::from_ref(&self.d_parent),
            ),
            &[Node::from(&self.d_parent[0]), Node::from(&self.d_parent[1])],
            &[false, true],
        )
    }

    /// Evaluate (xor X Y) from X,Y
    pub fn xorEval(&self, x: bool, y: bool) -> Option<Pf> {
        if self.disabled() {
            return None;
        }
        let (rule, polarity) = if x && y {
            (ProofRule::CNF_XOR_POS2, [false, false])
        } else if x && !y {
            (ProofRule::CNF_XOR_NEG1, [false, true])
        } else if !x && y {
            (ProofRule::CNF_XOR_NEG2, [true, false])
        } else {
            Assert!(!x && !y);
            (ProofRule::CNF_XOR_POS1, [true, true])
        };
        self.mkCResolution_pols(
            self.mkProof(rule, &[], std::slice::from_ref(&self.d_parent)),
            &[Node::from(&self.d_parent[0]), Node::from(&self.d_parent[1])],
            &polarity,
        )
    }
}
