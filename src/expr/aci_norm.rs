//! Port of src/expr/aci_norm.{h,cpp}.
//!
//! Associative/commutative/idempotent normal forms and absorption. Finite
//! fields and separation logic are excluded in the safe build.

use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::theory::bv::utils;
use crate::theory::strings::word::Word;
use crate::util::hash::HashSet;
use crate::util::string::String;
use crate::{Assert, Kind, Rational, SkolemId, attribute};

pub fn getNullTerminator(nm: &NodeManager, k: Kind, tn: &TypeNode) -> Node {
    match k {
        Kind::OR => nm.mkConst(&false),
        Kind::AND => nm.mkConst(&true),
        Kind::ADD | Kind::MULT | Kind::NONLINEAR_MULT => {
            let c = Rational::from(if k == Kind::ADD { 0 } else { 1 });
            if tn.isInteger() {
                nm.mkConstInt(&c)
            } else {
                nm.mkConstReal(&c)
            }
        }
        Kind::STRING_CONCAT if tn.isStringLike() => Word::mkEmptyWord(tn),
        Kind::REGEXP_CONCAT => nm.mkNode(
            Kind::STRING_TO_REGEXP,
            nm.mkConst(&String::new(Vec::<u32>::new())),
        ),
        Kind::REGEXP_UNION => nm.mkNode(Kind::REGEXP_NONE, ()),
        Kind::REGEXP_INTER => nm.mkNode(Kind::REGEXP_ALL, ()),
        Kind::BITVECTOR_AND if tn.isBitVector() => utils::mkOnes(nm, tn.getBitVectorSize()),
        Kind::BITVECTOR_OR | Kind::BITVECTOR_ADD | Kind::BITVECTOR_XOR if tn.isBitVector() => {
            utils::mkZero(nm, tn.getBitVectorSize())
        }
        Kind::BITVECTOR_MULT if tn.isBitVector() => utils::mkOne(nm, tn.getBitVectorSize()),
        Kind::BITVECTOR_CONCAT => nm
            .getSkolemManager()
            .mkSkolemFunction(SkolemId::BV_EMPTY, None),
        _ => Node::null(),
    }
}

pub fn isAssocCommIdem(k: Kind) -> bool {
    matches!(
        k,
        Kind::OR
            | Kind::AND
            | Kind::REGEXP_UNION
            | Kind::REGEXP_INTER
            | Kind::BITVECTOR_AND
            | Kind::BITVECTOR_OR
    )
}

fn isAssocComm(k: Kind) -> bool {
    k == Kind::BITVECTOR_XOR
}

pub fn isAssoc(k: Kind) -> bool {
    if matches!(
        k,
        Kind::BITVECTOR_CONCAT | Kind::STRING_CONCAT | Kind::REGEXP_CONCAT
    ) {
        return true;
    }
    isAssocCommIdem(k)
}

struct NormalFormTag;
attribute!(NormalFormAttr = Attribute<NormalFormTag, Node>);

pub fn getACINormalForm(a: &Node) -> Node {
    let an = a.getAttribute(NormalFormAttr);
    if !an.isNull() {
        return an;
    }
    let k = a.getKind();
    let aci = isAssocCommIdem(k);
    let ac = isAssocComm(k) || aci;
    if !ac && !isAssoc(k) {
        a.setAttribute(NormalFormAttr, a.clone());
        return a.clone();
    }
    let nt = getNullTerminator(&a.getNodeManager(), k, &a.getType(None));
    if nt.isNull() {
        a.setAttribute(NormalFormAttr, a.clone());
        return a.clone();
    }
    let mut toProcess: Vec<Node> = a.begin().rev().map(Node::from).collect();
    let mut children = Vec::new();
    while let Some(cur) = toProcess.pop() {
        if cur == nt {
            continue;
        } else if cur.getKind() == k {
            toProcess.extend(cur.begin().rev().map(Node::from));
        } else if !aci || !children.contains(&cur) {
            children.push(cur);
        }
    }
    if ac {
        children.sort();
    }
    let an = match children.len() {
        0 => nt,
        1 => children[0].clone(),
        _ => a.getNodeManager().mkNode(k, &children),
    };
    a.setAttribute(NormalFormAttr, an.clone());
    an
}

pub fn isACINorm(a: &Node, b: &Node) -> bool {
    let an = getACINormalForm(a);
    let bn = getACINormalForm(b);
    if a.getKind() == b.getKind() {
        return an == bn;
    }
    // Cross-kind equality deliberately does not compare an == bn: that would
    // make the outcome depend on which operand order was chosen as normal.
    *a == bn || an == *b
}

pub fn getZeroElement(nm: &NodeManager, k: Kind, tn: &TypeNode) -> Node {
    match k {
        Kind::OR => nm.mkConst(&true),
        Kind::AND => nm.mkConst(&false),
        Kind::MULT | Kind::NONLINEAR_MULT => nm.mkConstInt(&Rational::from(0)),
        Kind::REGEXP_UNION => nm.mkNode(Kind::REGEXP_ALL, ()),
        Kind::REGEXP_INTER | Kind::REGEXP_CONCAT => nm.mkNode(Kind::REGEXP_NONE, ()),
        Kind::BITVECTOR_OR if tn.isBitVector() => utils::mkOnes(nm, tn.getBitVectorSize()),
        Kind::BITVECTOR_AND | Kind::BITVECTOR_MULT if tn.isBitVector() => {
            utils::mkZero(nm, tn.getBitVectorSize())
        }
        _ => Node::null(),
    }
}

struct AbsorbTag;
struct AbsorbComputedTag;
attribute!(AbsorbAttr = Attribute<AbsorbTag, bool>);
attribute!(AbsorbComputedAttr = Attribute<AbsorbComputedTag, bool>);

impl Kind {
    fn isAbsorb(self) -> bool {
        matches!(
            self,
            Kind::OR
                | Kind::AND
                | Kind::REGEXP_UNION
                | Kind::REGEXP_INTER
                | Kind::REGEXP_CONCAT
                | Kind::BITVECTOR_AND
                | Kind::BITVECTOR_OR
        )
    }
}

impl Node {
    /// zero must be this operator's actual absorbing element. The source cache
    /// is per node, not keyed by an arbitrary candidate value.
    pub fn isAbsorb(&self, zero: &Node) -> bool {
        let k = self.getKind();
        if !k.isAbsorb() {
            return false;
        }
        let mut visited = HashSet::default();
        let mut visit = vec![TNode::from(self)];
        while let Some(cur) = visit.last().cloned() {
            Assert!(cur.getKind() == k);
            if cur.getAttribute(AbsorbComputedAttr) {
                visit.pop();
                continue;
            }
            if !visited.contains(&cur) {
                visited.insert(cur.clone());
                for cc in &cur {
                    if cc.getKind() == k {
                        visit.push(cc.clone());
                    }
                }
                continue;
            }
            visit.pop();
            let mut isAnnil = false;
            for cc in &cur {
                if *cc == **zero || (cc.getKind() == k && cc.getAttribute(AbsorbAttr)) {
                    isAnnil = true;
                    break;
                }
            }
            cur.setAttribute(AbsorbAttr, isAnnil);
            cur.setAttribute(AbsorbComputedAttr, true);
        }
        self.getAttribute(AbsorbAttr)
    }
}
