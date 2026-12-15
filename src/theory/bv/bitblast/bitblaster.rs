//! Port of src/theory/bv/bitblast/bitblaster.h.
//!
//! Wrapper around the SAT solver used for bitblasting.
//!
//! The class template `TBitblaster<T>` is the trait `TBitblaster<T>`, whose
//! data members are in `TBitblaster_data<T>` (docs/porting.md, "Inheritance
//! and virtual methods"); its only instance in cvc5 is `TBitblaster<Node>`
//! (theory/bv/bitblast/node_bitblaster). Its strategy tables are vectors of
//! function pointers indexed by kind, as in cvc5.
//!
//! Left out, as nothing uses them (docs/cvc5-changes.md, "Code that nothing
//! reaches"): the model cache (`d_modelCache`, `invalidateModelCache`), the
//! null context and CNF stream (`d_nullContext`, `d_cnfStream`), which
//! `NodeBitblaster` never makes, `getSatSolver`, which it implements as
//! unreachable, and `getTermModel`, which cvc5 declares but never defines.

use std::cell::RefCell;

use crate::expr::node::{Node, TNode};
use crate::theory::bv::bitblast::bitblast_strategies_template::*;
use crate::theory::bv::bitblast::bitblast_utils::BitblastBit;
use crate::util::hash::{HashMap, HashSet};
use crate::{Assert, Kind};

pub type NodeSet = HashSet<Node>;
pub type TNodeSet = HashSet<TNode>;

/// A bit-blaster's bits for a term (`TBitblaster<T>::Bits`).
pub type Bits<T> = Vec<T>;
pub type TermDefMap<T> = HashMap<Node, Bits<T>>;
pub type TermBBStrategy<T> = fn(&TNode, &mut Bits<T>, &dyn TBitblaster<T>);
pub type AtomBBStrategy<T> = fn(&TNode, &dyn TBitblaster<T>) -> T;

/// The data members of `TBitblaster<T>`.
pub struct TBitblaster_data<T: 'static> {
    // caches and mappings
    pub d_termCache: RefCell<TermDefMap<T>>,
    /// function tables for the various bitblasting strategies indexed by node
    /// kind
    pub d_termBBStrategies: Vec<TermBBStrategy<T>>,
    pub d_atomBBStrategies: Vec<AtomBBStrategy<T>>,
}

impl<T: BitblastBit + 'static> TBitblaster_data<T> {
    pub fn new() -> Self {
        let mut bb = Self {
            d_termCache: RefCell::new(HashMap::default()),
            d_termBBStrategies: Vec::new(),
            d_atomBBStrategies: Vec::new(),
        };
        bb.initAtomBBStrategies();
        bb.initTermBBStrategies();
        bb
    }

    fn initAtomBBStrategies(&mut self) {
        self.d_atomBBStrategies =
            vec![UndefinedAtomBBStrategy::<T> as AtomBBStrategy<T>; Kind::LAST_KIND as usize];
        let a = &mut self.d_atomBBStrategies;
        // setting default bb strategies for atoms
        a[Kind::EQUAL as usize] = DefaultEqBB::<T>;
        a[Kind::BITVECTOR_ULT as usize] = DefaultUltBB::<T>;
        a[Kind::BITVECTOR_ULE as usize] = DefaultUleBB::<T>;
        a[Kind::BITVECTOR_UGT as usize] = DefaultUgtBB::<T>;
        a[Kind::BITVECTOR_UGE as usize] = DefaultUgeBB::<T>;
        a[Kind::BITVECTOR_SLT as usize] = DefaultSltBB::<T>;
        a[Kind::BITVECTOR_SLE as usize] = DefaultSleBB::<T>;
        a[Kind::BITVECTOR_SGT as usize] = DefaultSgtBB::<T>;
        a[Kind::BITVECTOR_SGE as usize] = DefaultSgeBB::<T>;
    }

    fn initTermBBStrategies(&mut self) {
        self.d_termBBStrategies =
            vec![DefaultVarBB::<T> as TermBBStrategy<T>; Kind::LAST_KIND as usize];
        let t = &mut self.d_termBBStrategies;
        // setting default bb strategies for terms:
        t[Kind::CONST_BITVECTOR as usize] = DefaultConstBB::<T>;
        t[Kind::BITVECTOR_NOT as usize] = DefaultNotBB::<T>;
        t[Kind::BITVECTOR_CONCAT as usize] = DefaultConcatBB::<T>;
        t[Kind::BITVECTOR_AND as usize] = DefaultAndBB::<T>;
        t[Kind::BITVECTOR_OR as usize] = DefaultOrBB::<T>;
        t[Kind::BITVECTOR_XOR as usize] = DefaultXorBB::<T>;
        t[Kind::BITVECTOR_XNOR as usize] = DefaultXnorBB::<T>;
        t[Kind::BITVECTOR_NAND as usize] = DefaultNandBB::<T>;
        t[Kind::BITVECTOR_NOR as usize] = DefaultNorBB::<T>;
        t[Kind::BITVECTOR_COMP as usize] = DefaultCompBB::<T>;
        t[Kind::BITVECTOR_MULT as usize] = DefaultMultBB::<T>;
        t[Kind::BITVECTOR_ADD as usize] = DefaultAddBB::<T>;
        t[Kind::BITVECTOR_SUB as usize] = DefaultSubBB::<T>;
        t[Kind::BITVECTOR_NEG as usize] = DefaultNegBB::<T>;
        t[Kind::BITVECTOR_UDIV as usize] = DefaultUdivBB::<T>;
        t[Kind::BITVECTOR_UREM as usize] = DefaultUremBB::<T>;
        t[Kind::BITVECTOR_SDIV as usize] = UndefinedTermBBStrategy::<T>;
        t[Kind::BITVECTOR_SREM as usize] = UndefinedTermBBStrategy::<T>;
        t[Kind::BITVECTOR_SMOD as usize] = UndefinedTermBBStrategy::<T>;
        t[Kind::BITVECTOR_SHL as usize] = DefaultShlBB::<T>;
        t[Kind::BITVECTOR_LSHR as usize] = DefaultLshrBB::<T>;
        t[Kind::BITVECTOR_ASHR as usize] = DefaultAshrBB::<T>;
        t[Kind::BITVECTOR_ULTBV as usize] = DefaultUltbvBB::<T>;
        t[Kind::BITVECTOR_SLTBV as usize] = DefaultSltbvBB::<T>;
        t[Kind::BITVECTOR_ITE as usize] = DefaultIteBB::<T>;
        t[Kind::BITVECTOR_EXTRACT as usize] = DefaultExtractBB::<T>;
        t[Kind::BITVECTOR_REPEAT as usize] = DefaultRepeatBB::<T>;
        t[Kind::BITVECTOR_ZERO_EXTEND as usize] = DefaultZeroExtendBB::<T>;
        t[Kind::BITVECTOR_SIGN_EXTEND as usize] = DefaultSignExtendBB::<T>;
        t[Kind::BITVECTOR_ROTATE_RIGHT as usize] = DefaultRotateRightBB::<T>;
        t[Kind::BITVECTOR_ROTATE_LEFT as usize] = DefaultRotateLeftBB::<T>;
    }
}

impl<T: BitblastBit + 'static> Default for TBitblaster_data<T> {
    fn default() -> Self {
        Self::new()
    }
}

/// The Bitblaster that manages the mapping between Nodes
/// and their bitwise definition
pub trait TBitblaster<T: Clone + 'static> {
    fn TBitblaster_data(&self) -> &TBitblaster_data<T>;

    fn getModelFromSatSolver(&self, node: &TNode, fullModel: bool) -> Node;

    fn bbAtom(&self, node: &TNode);
    fn bbTerm(&self, node: &TNode, bits: &mut Bits<T>);
    fn makeVariable(&self, node: &TNode, bits: &mut Bits<T>);
    fn getBBAtom(&self, atom: &TNode) -> T;
    fn hasBBAtom(&self, atom: &TNode) -> bool;
    fn storeBBAtom(&self, atom: &TNode, atom_bb: T);

    fn hasBBTerm(&self, node: &TNode) -> bool {
        self.TBitblaster_data()
            .d_termCache
            .borrow()
            .contains_key(node)
    }

    fn getBBTerm(&self, node: &TNode, bits: &mut Bits<T>) {
        Assert!(self.hasBBTerm(node));
        *bits = self.TBitblaster_data().d_termCache.borrow()[node].clone();
    }

    fn storeBBTerm(&self, node: &TNode, bits: &Bits<T>) {
        self.TBitblaster_data()
            .d_termCache
            .borrow_mut()
            .entry(Node::from(node))
            .or_insert_with(|| bits.clone());
    }
}
