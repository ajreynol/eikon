//! Port of src/theory/bv/bitblast/node_bitblaster.{h,cpp}.
//!
//! Bitblaster used to bitblast to Boolean Nodes.
//!
//! The theory state is `None` where cvc5 passes `nullptr` (the proof
//! post-processor's bit-blaster, which reads no model).

use std::cell::RefCell;
use std::collections::BTreeSet;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::node::{Node, TNode};
use crate::options::bv_options::BitblastMode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::bv::bitblast::bitblaster::{Bits, TBitblaster, TBitblaster_data, TNodeSet};
use crate::theory::bv::utils;
use crate::theory::theory_model::TheoryModel;
use crate::theory::theory_state::TheoryState;
use crate::util::hash::HashMap;
use crate::util::integer::Integer;
use crate::{Assert, Kind};

/// Implementation of a simple Node-based bit-blaster.
///
/// Implements the bare minimum to bit-blast bit-vector atoms/terms.
pub struct NodeBitblaster {
    base: TBitblaster_data<Node>,
    env: EnvObj,
    /// Caches variables for which we already created bits.
    d_variables: RefCell<TNodeSet>,
    /// Stores bit-blasted atoms.
    d_bbAtoms: RefCell<HashMap<Node, Node>>,
    /// Theory state.
    d_state: Option<Weak<dyn TheoryState>>,
}

impl NodeBitblaster {
    pub fn new(env: &Rc<Env>, s: Option<&Weak<dyn TheoryState>>) -> Self {
        Self {
            base: TBitblaster_data::new(),
            env: EnvObj::new(env),
            d_variables: RefCell::new(TNodeSet::default()),
            d_bbAtoms: RefCell::new(HashMap::default()),
            d_state: s.cloned(),
        }
    }

    /// Get bit-blasted node stored for atom.
    pub fn getStoredBBAtom(&self, node: &TNode) -> Node {
        let mut node = node.clone();
        let mut negated = false;
        if node.getKind() == Kind::NOT {
            node = node[0].clone();
            negated = true;
        }

        Assert!(self.hasBBAtom(&node));
        let atom_bb = self.d_bbAtoms.borrow()[&node].clone();
        if negated { atom_bb.negate() } else { atom_bb }
    }

    /// Add d_variables to termSet.
    pub fn computeRelevantTerms(&self, termSet: &mut BTreeSet<Node>) {
        Assert!(self.env.options().borrow().bv().bitblastMode == BitblastMode::EAGER);
        for var in self.d_variables.borrow().iter() {
            termSet.insert(Node::from(var));
        }
    }

    /// Collect model values for all relevant terms given in 'relevantTerms'.
    pub fn collectModelValues(&self, m: &dyn TheoryModel, relevantTerms: &BTreeSet<Node>) -> bool {
        for var in relevantTerms {
            if !self.d_variables.borrow().contains(var) {
                continue;
            }

            let const_value = self.getModelFromSatSolver(var, true);
            Assert!(const_value.isNull() || const_value.isConst());
            if !const_value.isNull() && !m.assertEquality(var, &const_value, true) {
                return false;
            }
        }
        true
    }

    /// Checks whether node is a variable introduced via `makeVariable`.
    pub fn isVariable(&self, node: &TNode) -> bool {
        self.d_variables.borrow().contains(node)
    }

    /// Bit-blast `node` and return the result without applying any rewrites.
    ///
    /// This method is used by BBProof and does not cache the result for
    /// `node`.
    pub fn applyAtomBBStrategy(&self, node: &TNode) -> Node {
        Assert!(node.getKind() != Kind::CONST_BOOLEAN);
        Assert!(node.getKind() != Kind::BITVECTOR_BIT);
        (self.base.d_atomBBStrategies[node.getKind() as usize])(node, self)
    }
}

impl TBitblaster<Node> for NodeBitblaster {
    fn TBitblaster_data(&self) -> &TBitblaster_data<Node> {
        &self.base
    }

    /// Bit-blast atom 'node'.
    fn bbAtom(&self, node: &TNode) {
        let node = if node.getKind() == Kind::NOT {
            node[0].clone()
        } else {
            node.clone()
        };

        if self.hasBBAtom(&node) {
            return;
        }

        // Note: We rewrite here since it's not guaranteed (yet) that facts
        // sent to theories are rewritten.
        let normalized = self.env.rewrite(&node);
        let atom_bb = if normalized.getKind() != Kind::CONST_BOOLEAN
            && normalized.getKind() != Kind::BITVECTOR_BIT
        {
            (self.base.d_atomBBStrategies[normalized.getKind() as usize])(&normalized, self)
        } else {
            normalized
        };

        let atom_bb = self.env.rewrite(&atom_bb);
        self.storeBBAtom(&node, atom_bb);
    }

    /// Bit-blast term 'node' and return bit-blasted 'bits'.
    fn bbTerm(&self, node: &TNode, bits: &mut Bits<Node>) {
        Assert!(node.getType(None).isBitVector());
        if self.hasBBTerm(node) {
            self.getBBTerm(node, bits);
            return;
        }
        (self.base.d_termBBStrategies[node.getKind() as usize])(node, bits, self);
        Assert!(bits.len() == utils::getSize(node) as usize);
        self.storeBBTerm(node, bits);
    }

    /// Create 'bits' for variable 'var'.
    fn makeVariable(&self, var: &TNode, bits: &mut Bits<Node>) {
        Assert!(bits.is_empty());
        for i in 0..utils::getSize(var) {
            bits.push(utils::mkBit(var, i));
        }
        self.d_variables.borrow_mut().insert(var.clone());
    }

    /// Get bit-blasted atom, returns 'atom' itself since it's Boolean.
    fn getBBAtom(&self, node: &TNode) -> Node {
        Node::from(node)
    }

    /// Check if atom was already bit-blasted.
    fn hasBBAtom(&self, lit: &TNode) -> bool {
        let lit = if lit.getKind() == Kind::NOT {
            lit[0].clone()
        } else {
            lit.clone()
        };
        self.d_bbAtoms.borrow().contains_key(&lit)
    }

    /// Store Boolean node representing the bit-blasted atom.
    fn storeBBAtom(&self, atom: &TNode, atom_bb: Node) {
        self.d_bbAtoms
            .borrow_mut()
            .entry(Node::from(atom))
            .or_insert(atom_bb);
    }

    /// Store bits of bit-blasted term.
    fn storeBBTerm(&self, node: &TNode, bits: &Bits<Node>) {
        self.base
            .d_termCache
            .borrow_mut()
            .entry(Node::from(node))
            .or_insert_with(|| bits.clone());
    }

    /// Query SAT solver for assignment of node 'a'.
    fn getModelFromSatSolver(&self, a: &TNode, _fullModel: bool) -> Node {
        let nm = a.getNodeManager();
        if !self.hasBBTerm(a) {
            return utils::mkConst(&nm, utils::getSize(a), 0u32);
        }

        let mut assignment = false;
        let mut bits: Bits<Node> = Vec::new();
        self.getBBTerm(a, &mut bits);
        let mut value = Integer::from(0);
        let one = Integer::from(1);
        let zero = Integer::from(0);
        let state = self
            .d_state
            .as_ref()
            .expect("the bit-blaster has a theory state")
            .get();
        for b in bits.iter().rev() {
            let bit = if state.hasSatValue(b, &mut assignment) {
                if assignment {
                    one.clone()
                } else {
                    zero.clone()
                }
            } else {
                zero.clone()
            };
            value = value * Integer::from(2) + bit;
        }
        utils::mkConst(&nm, bits.len() as u32, value)
    }
}
