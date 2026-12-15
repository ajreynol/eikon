//! Port of src/theory/quantifiers/term_util.{h,cpp}.
//!
//! Term utilities class.
//!
//! The tables of `isIdempotentArg` and `isSingularArg`, which only the
//! symmetry breaking of SyGuS reads, are cvc5's, with entries that look
//! wrong: they take `(mod x 1)` for `x`, and `(bvurem #b01 x)`,
//! `(bvsdiv x #b00)` and `(str.indexof x "" n)` for constants. We found no
//! input on which that changes what cvc5 synthesizes, so they are kept.
//!
//! `isAntisymmetric` has no caller in cvc5 (docs/cvc5-changes.md, "Code that
//! nothing reaches"). Left out with their theories: the operators of relations
//! and tables and `SEP_STAR`.

use std::collections::BTreeMap;

use crate::expr::array_store_all::ArrayStoreAll;
use crate::expr::function_array_const::FunctionArrayConst;
use crate::expr::kind::Kind;
use crate::expr::metakind::metakind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm::getSubtermsKind;
use crate::expr::node_manager::NodeManager;
use crate::expr::sequence::Sequence;
use crate::expr::skolem_manager::SkolemManager;
use crate::expr::type_node::TypeNode;
use crate::theory::bv::utils as bv_utils;
use crate::theory::strings::word::Word;
use crate::util::bitvector::BitVector;
use crate::util::hash::HashSet;
use crate::util::rational::Rational;
use crate::{Assert, attribute};

pub struct InstConstantAttributeId;
attribute!(
    /// attribute for "contains instantiation constants from"
    pub InstConstantAttribute = Attribute<InstConstantAttributeId, Node>
);

pub struct InstVarNumAttributeId;
attribute!(pub InstVarNumAttribute = Attribute<InstVarNumAttributeId, u64>);

pub struct TermDepthAttributeId;
attribute!(pub TermDepthAttribute = Attribute<TermDepthAttributeId, u64>);

pub struct ContainsUConstAttributeId;
attribute!(pub ContainsUConstAttribute = Attribute<ContainsUConstAttributeId, u64>);

pub struct QuantInstLevelAttributeId;
attribute!(
    /// for quantifier instantiation level.
    pub QuantInstLevelAttribute = Attribute<QuantInstLevelAttributeId, u64>
);

pub struct QuantIdNumAttributeId;
attribute!(
    /// Attribute for id number
    pub QuantIdNumAttribute = Attribute<QuantIdNumAttributeId, u64>
);

// TODO : #1216 split this class, most of the functions in this class should be
// dispersed to where they are used.
pub struct TermUtil;

impl TermUtil {
    /// Get the index of BOUND_VARIABLE v in quantifier q
    pub fn getVariableNum(q: &Node, v: &Node) -> usize {
        let it = q[0].begin().position(|qv| *v == *qv);
        Assert!(it.is_some());
        it.expect("v is a variable of q")
    }

    /// get bound vars
    fn getRemoveQuantifiers2(n: &Node, visited: &mut BTreeMap<Node, Node>) -> Node {
        if let Some(it) = visited.get(n) {
            return it.clone();
        }
        let mut ret = n.clone();
        if n.getKind() == Kind::FORALL {
            ret = Self::getRemoveQuantifiers2(&Node::from(&n[1]), visited);
        } else if n.getNumChildren() > 0 {
            let mut children: Vec<Node> = Vec::new();
            let mut childrenChanged = false;
            for ni0 in n {
                let ni = Self::getRemoveQuantifiers2(&Node::from(ni0), visited);
                childrenChanged = childrenChanged || ni != *ni0;
                children.push(ni);
            }
            if childrenChanged {
                if n.getMetaKind() == metakind::PARAMETERIZED {
                    children.insert(0, n.getOperator());
                }
                ret = n.getNodeManager().mkNode(n.getKind(), &children);
            }
        }
        visited.insert(n.clone(), ret.clone());
        ret
    }

    /// Get a quantified formula, if possible, for which n (or its original
    /// form) contains instantiation constants from. This method is used for
    /// determining when a term is ineligible for instantiation.
    ///
    /// @param n the node to check.
    /// @return (one of) the quantified formulas for which n contains
    /// instantiation constants from, or the null node otherwise.
    pub fn getInstConstAttr(n: &Node) -> Node {
        if !n.hasAttribute(InstConstantAttribute) {
            let mut q = Node::null();
            if n.isVar() {
                // If it is a purification variable, it may correspond to a term
                // with instantiation constants in it. We get the unpurified form
                // here to handle this case.
                let un = SkolemManager::getUnpurifiedForm(n);
                if !un.isNull() && un != *n {
                    q = Self::getInstConstAttr(&un);
                }
            } else {
                for nc in n {
                    q = Self::getInstConstAttr(&Node::from(nc));
                    if !q.isNull() {
                        break;
                    }
                }
                if q.isNull() && n.hasOperator() {
                    q = Self::getInstConstAttr(&n.getOperator());
                }
            }
            n.setAttribute(InstConstantAttribute, q);
        }
        n.getAttribute(InstConstantAttribute)
    }

    /// Does n (or its original form) contain instantiation constants? This
    /// method is used for determining when a term is ineligible for
    /// instantiation.
    ///
    /// @param n the node to check.
    /// @return true if n has instantiation constants.
    pub fn hasInstConstAttr(n: &Node) -> bool {
        !Self::getInstConstAttr(n).isNull()
    }

    /// remove quantifiers
    pub fn getRemoveQuantifiers(n: &Node) -> Node {
        let mut visited = BTreeMap::new();
        Self::getRemoveQuantifiers2(n, &mut visited)
    }

    /// Adds the set of nodes of kind INST_CONSTANT in n that belong to
    /// quantified formula q to vars.
    pub fn computeInstConstContainsForQuant(q: &Node, n: &Node, vars: &mut Vec<Node>) {
        let mut ics: HashSet<Node> = HashSet::default();
        getSubtermsKind(Kind::INST_CONSTANT, n, &mut ics, None);
        for v in &ics {
            if v.getAttribute(InstConstantAttribute) == *q && !vars.contains(v) {
                vars.push(v.clone());
            }
        }
    }

    /// get the term depth of n
    pub fn getTermDepth(n: &Node) -> i32 {
        if !n.hasAttribute(TermDepthAttribute) {
            let mut maxDepth = -1;
            for nc in n {
                let depth = Self::getTermDepth(&Node::from(nc));
                if depth > maxDepth {
                    maxDepth = depth;
                }
            }
            n.setAttribute(TermDepthAttribute, (1 + maxDepth) as u64);
        }
        n.getAttribute(TermDepthAttribute) as i32
    }

    /// contains uninterpreted constant
    pub fn containsUninterpretedConstant(n: &Node) -> bool {
        if n.hasAttribute(ContainsUConstAttribute) {
            return n.getAttribute(ContainsUConstAttribute) != 0;
        }
        let ret = match n.getKind() {
            Kind::UNINTERPRETED_SORT_VALUE => {
                Assert!(n.getType(None).isUninterpretedSort());
                true
            }
            Kind::STORE_ALL => {
                let value = n.getConst::<ArrayStoreAll>().getValue().clone();
                Self::containsUninterpretedConstant(&value)
            }
            Kind::FUNCTION_ARRAY_CONST => {
                let value = n.getConst::<FunctionArrayConst>().getArrayValue().clone();
                Self::containsUninterpretedConstant(&value)
            }
            Kind::CONST_SEQUENCE => {
                let charVec = n.getConst::<Sequence>().getVec().clone();
                charVec.iter().any(Self::containsUninterpretedConstant)
            }
            _ => n
                .begin()
                .any(|nc| Self::containsUninterpretedConstant(&Node::from(nc))),
        };
        n.setAttribute(ContainsUConstAttribute, u64::from(ret));
        ret
    }

    /// simple negate
    pub fn simpleNegate(n: &TNode) -> Node {
        Assert!(n.getType(None).isBoolean());
        let nm = n.getNodeManager();
        if matches!(n.getKind(), Kind::OR | Kind::AND) {
            let mut children: Vec<Node> = Vec::new();
            for cn in n {
                children.push(Self::simpleNegate(cn));
            }
            let k = if n.getKind() == Kind::OR {
                Kind::AND
            } else {
                Kind::OR
            };
            return nm.mkNode(k, &children);
        } else if n.isConst() {
            let b = *n.getConst::<bool>();
            return nm.mkConst(&!b);
        }
        n.negate()
    }

    /// Make negated term, returns the negation of n wrt Kind notk, eliminating
    /// double negation if applicable, e.g. mkNegate( ~, ~x ) ---> x.
    pub fn mkNegate(notk: Kind, n: &TNode) -> Node {
        if n.getKind() == notk {
            return Node::from(&n[0]);
        }
        n.getNodeManager().mkNode(notk, n)
    }

    /// is the kind k a negation kind?
    ///
    /// A kind k is a negation kind if `<k>( <k>( n ) ) = n`.
    pub fn isNegate(k: Kind) -> bool {
        matches!(
            k,
            Kind::NOT | Kind::BITVECTOR_NOT | Kind::BITVECTOR_NEG | Kind::NEG
        )
    }

    /// is k associative?
    ///
    /// If flag reqNAry is true, then we additionally require that k is an
    /// n-ary operator.
    pub fn isAssoc(k: Kind, reqNAry: Option<bool>) -> bool {
        if reqNAry.unwrap_or(false) && matches!(k, Kind::SET_UNION | Kind::SET_INTER) {
            return false;
        }
        matches!(
            k,
            Kind::ADD
                | Kind::MULT
                | Kind::NONLINEAR_MULT
                | Kind::AND
                | Kind::OR
                | Kind::XOR
                | Kind::BITVECTOR_ADD
                | Kind::BITVECTOR_MULT
                | Kind::BITVECTOR_AND
                | Kind::BITVECTOR_OR
                | Kind::BITVECTOR_XOR
                | Kind::BITVECTOR_XNOR
                | Kind::BITVECTOR_CONCAT
                | Kind::STRING_CONCAT
                | Kind::SET_UNION
                | Kind::SET_INTER
        )
    }

    /// is k commutative?
    ///
    /// If flag reqNAry is true, then we additionally require that k is an
    /// n-ary operator.
    pub fn isComm(k: Kind, reqNAry: Option<bool>) -> bool {
        if reqNAry.unwrap_or(false) && matches!(k, Kind::SET_UNION | Kind::SET_INTER) {
            return false;
        }
        matches!(
            k,
            Kind::EQUAL
                | Kind::ADD
                | Kind::MULT
                | Kind::NONLINEAR_MULT
                | Kind::AND
                | Kind::OR
                | Kind::XOR
                | Kind::BITVECTOR_ADD
                | Kind::BITVECTOR_MULT
                | Kind::BITVECTOR_AND
                | Kind::BITVECTOR_OR
                | Kind::BITVECTOR_XOR
                | Kind::BITVECTOR_XNOR
                | Kind::SET_UNION
                | Kind::SET_INTER
        )
    }

    /// is k non-additive?
    /// Returns true if
    ///   `<k>( <k>( T1, x, T2 ), x ) =`
    ///   `<k>( T1, x, T2 )`
    /// always holds, where T1 and T2 are vectors.
    pub fn isNonAdditive(k: Kind) -> bool {
        matches!(
            k,
            Kind::AND | Kind::OR | Kind::BITVECTOR_AND | Kind::BITVECTOR_OR
        )
    }

    /// is k a bool connective?
    pub fn isBoolConnective(k: Kind) -> bool {
        matches!(
            k,
            Kind::OR | Kind::AND | Kind::EQUAL | Kind::ITE | Kind::FORALL | Kind::NOT
        )
    }

    /// is n a bool connective term?
    pub fn isBoolConnectiveTerm(n: &TNode) -> bool {
        Self::isBoolConnective(n.getKind())
            && (n.getKind() != Kind::EQUAL || n[0].getType(None).isBoolean())
            && (n.getKind() != Kind::ITE || n.getType(None).isBoolean())
    }

    /// get type value with simple value
    /// This gets the Node that represents value val for Type tn
    /// This is used to get simple values, e.g. -1,0,1,
    /// in a uniform way per type.
    pub fn mkTypeValue(tn: &TypeNode, val: i32) -> Node {
        if tn.isRealOrInt() {
            return NodeManager::mkConstRealOrInt_type(tn, &Rational::from(val));
        } else if tn.isBitVector() {
            // cast to unsigned
            let uv = val as u32;
            let bval = BitVector::new(tn.getBitVectorSize(), uv);
            return tn.getNodeManager().mkConst(&bval);
        } else if tn.isBoolean() {
            if val == 0 {
                return tn.getNodeManager().mkConst(&false);
            }
        } else if tn.isStringLike() && val == 0 {
            return Word::mkEmptyWord(tn);
        }
        Node::null()
    }

    /// make the "max" value for type tn
    /// For example,
    ///   the max value for Bool is true,
    ///   the max value for BitVector is 1..1.
    pub fn mkTypeMaxValue(tn: &TypeNode) -> Node {
        let nm = tn.getNodeManager();
        if tn.isBitVector() {
            return bv_utils::mkOnes(&nm, tn.getBitVectorSize());
        } else if tn.isBoolean() {
            return nm.mkConst(&true);
        }
        Node::null()
    }

    /// Make value, returns value v of type tn plus offset. The output status
    /// is 0 if the value is successfully made and -1 otherwise. A
    /// bit-vector's is made but its status stays -1, as in cvc5.
    pub fn mkTypeValueOffset(tn: &TypeNode, val: &Node, offset: i32, status: &mut i32) -> Node {
        Assert!(val.isConst() && val.getType(None) == *tn);
        let val_o = Node::null();
        *status = -1;
        if tn.isRealOrInt() {
            let vval = val.getConst::<Rational>().clone();
            let oval = Rational::from(offset);
            *status = 0;
            return NodeManager::mkConstRealOrInt_type(tn, &(&vval + &oval));
        } else if tn.isBitVector() {
            let vval = val.getConst::<BitVector>().clone();
            let uv = offset as u32;
            let oval = BitVector::new(tn.getBitVectorSize(), uv);
            return tn.getNodeManager().mkConst(&(&vval + &oval));
        }
        val_o
    }

    /// Make const, returns pol ? mkTypeMaxValue(tn) : mkTypeValue(tn,0).
    /// In other words, this returns either the maximum element of tn if pol is
    /// true, and the minimum element if pol is false. The type tn should have
    /// minimum and maximum elements, for example tn is Bool or BitVector.
    pub fn mkTypeConst(tn: &TypeNode, pol: bool) -> Node {
        if pol {
            Self::mkTypeMaxValue(tn)
        } else {
            Self::mkTypeValue(tn, 0)
        }
    }

    /// is idempotent arg
    /// Returns true if
    ///   n is an idempotent element of ik at argument position arg, that is,
    ///   ik( ... n ... ) = the other argument, for n at position arg.
    ///
    /// eikon: as in cvc5, including its entry for `1` at argument 1 of
    /// `INTS_MODULUS` and `INTS_MODULUS_TOTAL`, although `(mod x 1)` is 0.
    /// Only SyGuS's symmetry breaking reads it, to leave out terms; we found
    /// no input on which it changes what cvc5 synthesizes.
    pub fn isIdempotentArg(n: &Node, ik: Kind, arg: i32) -> bool {
        // these should all be binary operators
        // Assert( ik!=DIVISION && ik!=INTS_DIVISION && ik!=INTS_MODULUS &&
        // ik!=BITVECTOR_UDIV );
        let tn = n.getType(None);
        if *n == Self::mkTypeValue(&tn, 0) {
            if ik == Kind::ADD
                || ik == Kind::OR
                || ik == Kind::XOR
                || ik == Kind::BITVECTOR_ADD
                || ik == Kind::BITVECTOR_OR
                || ik == Kind::BITVECTOR_XOR
                || ik == Kind::STRING_CONCAT
            {
                return true;
            } else if ik == Kind::SUB
                || ik == Kind::BITVECTOR_SHL
                || ik == Kind::BITVECTOR_LSHR
                || ik == Kind::BITVECTOR_ASHR
                || ik == Kind::BITVECTOR_SUB
                || ik == Kind::BITVECTOR_UREM
            {
                return arg == 1;
            }
        } else if *n == Self::mkTypeValue(&tn, 1) {
            if ik == Kind::MULT || ik == Kind::BITVECTOR_MULT {
                return true;
            } else if ik == Kind::DIVISION
                || ik == Kind::DIVISION_TOTAL
                || ik == Kind::INTS_DIVISION
                || ik == Kind::INTS_DIVISION_TOTAL
                || ik == Kind::INTS_MODULUS
                || ik == Kind::INTS_MODULUS_TOTAL
                || ik == Kind::BITVECTOR_UDIV
                || ik == Kind::BITVECTOR_SDIV
            {
                return arg == 1;
            }
        } else if *n == Self::mkTypeMaxValue(&tn)
            && (ik == Kind::EQUAL || ik == Kind::BITVECTOR_AND || ik == Kind::BITVECTOR_XNOR)
        {
            return true;
        }
        false
    }

    /// is singular arg
    /// Returns a value v such that
    ///   n is a singular element of ik at argument position arg, that is,
    ///   ik( ... n ... ) = v, for n at position arg, if one exists, or the null
    ///   node otherwise.
    ///
    /// eikon: as in cvc5, including its entries for `(bvurem #b01 x)`, which
    /// it takes for 0 at either argument, `(bvsdiv x #b00)`, which it takes
    /// for all ones, and `(str.indexof x "" n)`, which it takes for -1. See
    /// `isIdempotentArg`.
    pub fn isSingularArg(n: &Node, ik: Kind, arg: u32) -> Node {
        let tn = n.getType(None);
        if *n == Self::mkTypeValue(&tn, 0) {
            if ik == Kind::AND
                || ik == Kind::MULT
                || ik == Kind::BITVECTOR_AND
                || ik == Kind::BITVECTOR_MULT
            {
                return n.clone();
            } else if ik == Kind::BITVECTOR_SHL
                || ik == Kind::BITVECTOR_LSHR
                || ik == Kind::BITVECTOR_ASHR
                || ik == Kind::BITVECTOR_UREM
            {
                if arg == 0 {
                    return n.clone();
                }
            } else if ik == Kind::BITVECTOR_UDIV || ik == Kind::BITVECTOR_SDIV {
                if arg == 0 {
                    return n.clone();
                } else if arg == 1 {
                    return Self::mkTypeMaxValue(&tn);
                }
            } else if ik == Kind::DIVISION
                || ik == Kind::DIVISION_TOTAL
                || ik == Kind::INTS_DIVISION
                || ik == Kind::INTS_DIVISION_TOTAL
                || ik == Kind::INTS_MODULUS
                || ik == Kind::INTS_MODULUS_TOTAL
            {
                if arg == 0 {
                    return n.clone();
                }
            } else if ik == Kind::STRING_SUBSTR {
                if arg == 0 {
                    return n.clone();
                } else if arg == 2 {
                    return Self::mkTypeValue(&n.getNodeManager().stringType(), 0);
                }
            } else if ik == Kind::STRING_INDEXOF && (arg == 0 || arg == 1) {
                return Self::mkTypeValue(&n.getNodeManager().integerType(), -1);
            }
        } else if *n == Self::mkTypeValue(&tn, 1) {
            if ik == Kind::BITVECTOR_UREM {
                return Self::mkTypeValue(&tn, 0);
            }
        } else if *n == Self::mkTypeMaxValue(&tn) {
            if ik == Kind::OR || ik == Kind::BITVECTOR_OR {
                return n.clone();
            }
        } else if n.getType(None).isInteger() && n.getConst::<Rational>().sgn() < 0 {
            // negative arguments
            if ik == Kind::STRING_SUBSTR || ik == Kind::STRING_CHARAT {
                return Self::mkTypeValue(&n.getNodeManager().stringType(), 0);
            } else if ik == Kind::STRING_INDEXOF {
                Assert!(arg == 2);
                return Self::mkTypeValue(&n.getNodeManager().integerType(), -1);
            }
        }
        Node::null()
    }

    /// has offset arg
    /// Returns true if there is a kind ok and offset
    /// such that
    ///   ik( ... n ... ) = ok( ... n + offset ... ),
    /// where n is at argument position arg.
    pub fn hasOffsetArg(ik: Kind, arg: i32, offset: &mut i32, ok: &mut Kind) -> bool {
        if ik == Kind::LT {
            Assert!(arg == 0 || arg == 1);
            *offset = if arg == 0 { 1 } else { -1 };
            *ok = Kind::LEQ;
            return true;
        } else if ik == Kind::BITVECTOR_ULT {
            Assert!(arg == 0 || arg == 1);
            *offset = if arg == 0 { 1 } else { -1 };
            *ok = Kind::BITVECTOR_ULE;
            return true;
        } else if ik == Kind::BITVECTOR_SLT {
            Assert!(arg == 0 || arg == 1);
            *offset = if arg == 0 { 1 } else { -1 };
            *ok = Kind::BITVECTOR_SLE;
            return true;
        }
        false
    }

    /// Ensure that n has type tn, return a term equivalent to it for that type
    /// if possible.
    pub fn ensureType(n: &Node, tn: &TypeNode) -> Node {
        let ntn = n.getType(None);
        if ntn == *tn {
            return n.clone();
        }
        if tn.isInteger() {
            return n.getNodeManager().mkNode(Kind::TO_INTEGER, n);
        } else if tn.isReal() {
            return n.getNodeManager().mkNode(Kind::TO_REAL, n);
        }
        Node::null()
    }
}
