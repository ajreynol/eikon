//! Port of src/proof/proof_node.{h,cpp}.
//!
//! Shared proof DAG nodes, in-place step replacement and deep cloning.
//! A Pf is an Rc. Mutable step fields are in cells, while the conclusion
//! is immutable after the manager constructs it.
//! Getters return snapshots, allowing in-place replacement across callbacks.
//! ProofNode pointers used as cache keys are compared/hashed, never dereferenced.

use std::cell::{Cell, RefCell};
use std::hash::{Hash, Hasher};
use std::rc::Rc;

use crate::ProofRule;
use crate::base::ostream::ostream;
use crate::expr::node::{Node, NodeHashFunction};
use crate::proof::proof_node_algorithm;
use crate::proof::proof_node_to_sexpr::ProofNodeToSExpr;
use crate::util::hash::{HashMap, fnv1a};
use crate::{Assert, Unreachable};

pub type Pf = Rc<ProofNode>;
pub type ProofNodeKey = *const ProofNode;

pub struct ProofNodeHashFunction;

pub struct ProofNode {
    d_rule: Cell<ProofRule>,
    d_children: RefCell<Vec<Pf>>,
    d_args: RefCell<Vec<Node>>,
    pub(super) d_proven: Node,
    pub(super) d_provenChecked: Cell<bool>,
}

impl ProofNode {
    pub fn new(id: ProofRule, children: &[Pf], args: &[Node]) -> Self {
        Self {
            d_rule: Cell::new(id),
            d_children: RefCell::new(children.to_vec()),
            d_args: RefCell::new(args.to_vec()),
            d_proven: Node::null(),
            d_provenChecked: Cell::new(false),
        }
    }
    pub fn getRule(&self) -> ProofRule {
        self.d_rule.get()
    }
    pub fn getChildren(&self) -> Vec<Pf> {
        self.d_children.borrow().clone()
    }
    pub fn getArguments(&self) -> Vec<Node> {
        self.d_args.borrow().clone()
    }
    pub fn getResult(&self) -> Node {
        self.d_proven.clone()
    }
    pub fn isClosed(&self) -> bool {
        let mut assumps = Vec::new();
        proof_node_algorithm::getFreeAssumptions(self, &mut assumps);
        assumps.is_empty()
    }
    pub(super) fn setValue(&self, id: ProofRule, children: &[Pf], args: &[Node]) {
        self.d_rule.set(id);
        self.d_children.replace(children.to_vec());
        self.d_args.replace(args.to_vec());
    }

    pub fn printDebug(self: &Rc<Self>, os: &mut dyn ostream, printConclusion: bool) {
        let nm = self.d_proven.getNodeManager();
        let mut pnts = ProofNodeToSExpr::new(&nm);
        let ps = pnts.convertToSExpr(self, printConclusion);
        crate::stream!(os, ps);
    }

    /// Deep copy; use ProofNode::clone(&pf), since Rc::clone is a shared copy.
    pub fn clone(pn: &Pf) -> Pf {
        let mut visited: HashMap<ProofNodeKey, Option<Pf>> = HashMap::default();
        let mut visit = vec![pn.clone()];
        while let Some(cur) = visit.last().cloned() {
            let key = Rc::as_ptr(&cur);
            if let std::collections::hash_map::Entry::Vacant(e) = visited.entry(key) {
                e.insert(None);
                visit.extend(cur.getChildren().iter().cloned());
                continue;
            }
            visit.pop();
            if visited[&key].is_none() {
                let mut children = Vec::new();
                for child in cur.getChildren().iter() {
                    let Some(cloned) = &visited[&Rc::as_ptr(child)] else {
                        Unreachable!("Cyclic proof encountered when cloning a proof node");
                    };
                    children.push(cloned.clone());
                }
                let mut cloned = Self::new(cur.getRule(), &children, &cur.getArguments());
                cloned.d_proven = cur.getResult();
                cloned.d_provenChecked.set(cur.d_provenChecked.get());
                visited.insert(key, Some(Rc::new(cloned)));
            }
        }
        Assert!(visited.contains_key(&Rc::as_ptr(pn)));
        visited.remove(&Rc::as_ptr(pn)).unwrap().unwrap()
    }
}

impl ProofNodeHashFunction {
    /// The shared-pointer overload, whose hash only uses conclusion and rule.
    pub fn hash(pfn: &Pf) -> usize {
        (pfn.getResult().getId() as usize).wrapping_add(pfn.getRule() as usize)
    }
    /// The structural hash of the node/pointer overload (not an identity key).
    pub fn hash_node(pfn: &ProofNode) -> usize {
        let mut ret = fnv1a::offsetBasis;
        ret = fnv1a::fnv1a_64(ret, Some(NodeHashFunction::hash(&pfn.getResult()) as u64));
        ret = fnv1a::fnv1a_64(ret, Some(pfn.getRule() as u64));
        for child in pfn.getChildren().iter() {
            ret = fnv1a::fnv1a_64(ret, Some(NodeHashFunction::hash(&child.getResult()) as u64));
        }
        for arg in pfn.getArguments().iter() {
            ret = fnv1a::fnv1a_64(ret, Some(NodeHashFunction::hash(arg) as u64));
        }
        ret as usize
    }
}
impl Hash for ProofNode {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_usize(ProofNodeHashFunction::hash_node(self));
    }
}
