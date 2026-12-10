//! Port of src/theory/strings/word.{h,cpp}.
//!
//! Utility functions for words.
//!
//! Constant string/sequence construction, extraction, comparison, search,
//! overlap, update and splitting utilities.

use crate::Unimplemented;
use crate::expr::node::{Node, TNode};
use crate::expr::sequence::Sequence;
use crate::expr::type_node::TypeNode;
use crate::util::string::String;
use crate::{Assert, Kind, Rational};

// ------------------------------ for words (string or sequence constants)
pub struct Word;

impl Word {
    /// make empty constant of type tn
    pub fn mkEmptyWord(tn: &TypeNode) -> Node {
        if tn.isString() {
            let vec: Vec<u32> = Vec::new();
            return tn.getNodeManager().mkConst(&String::new(vec));
        } else if tn.isSequence() {
            let seq: Vec<Node> = Vec::new();
            return tn
                .getNodeManager()
                .mkConst(&Sequence::new(&tn.getSequenceElementType(), &seq));
        }
        Unimplemented!();
    }

    pub fn mkWordFlatten(xs: &[Node]) -> Node {
        Assert!(!xs.is_empty());
        let nm = xs[0].getNodeManager();
        match xs[0].getKind() {
            Kind::CONST_STRING => {
                let mut vec = Vec::new();
                for x in xs {
                    Assert!(x.getKind() == Kind::CONST_STRING);
                    vec.extend_from_slice(x.getConst::<String>().getVec());
                }
                nm.mkConst(&String::new(vec))
            }
            Kind::CONST_SEQUENCE => {
                let mut seq = Vec::new();
                let tn = xs[0].getType(None);
                for x in xs {
                    Assert!(x.getType(None) == tn);
                    seq.extend_from_slice(x.getConst::<Sequence>().getVec());
                }
                nm.mkConst(&Sequence::new(&tn.getSequenceElementType(), &seq))
            }
            _ => Unimplemented!(),
        }
    }

    pub fn getLength(x: &TNode) -> usize {
        match x.getKind() {
            Kind::CONST_STRING => x.getConst::<String>().size(),
            Kind::CONST_SEQUENCE => x.getConst::<Sequence>().size(),
            _ => Unimplemented!("Word::getLength on {:?}", x),
        }
    }

    pub fn getChars(x: &TNode) -> Vec<Node> {
        let nm = x.getNodeManager();
        match x.getKind() {
            Kind::CONST_STRING => x
                .getConst::<String>()
                .getVec()
                .iter()
                .map(|c| nm.mkConst(&String::new(vec![*c])))
                .collect(),
            Kind::CONST_SEQUENCE => {
                let sx = x.getConst::<Sequence>();
                sx.getVec()
                    .iter()
                    .map(|v| nm.mkConst(&Sequence::new(sx.getType(), std::slice::from_ref(v))))
                    .collect()
            }
            _ => Unimplemented!(),
        }
    }

    pub fn getNth(x: &TNode, n: usize) -> Node {
        match x.getKind() {
            Kind::CONST_STRING => {
                let sx = x.getConst::<String>();
                let vec = sx.getVec();
                Assert!(n < vec.len());
                x.getNodeManager().mkConstInt(&Rational::from(vec[n]))
            }
            Kind::CONST_SEQUENCE => {
                let sx = x.getConst::<Sequence>();
                let vec = sx.getVec();
                Assert!(n < vec.len());
                vec[n].clone()
            }
            _ => Unimplemented!(),
        }
    }

    pub fn isEmpty(x: &TNode) -> bool {
        x.isConst() && Self::getLength(x) == 0
    }

    pub fn strncmp(x: &TNode, y: &TNode, n: usize) -> bool {
        match x.getKind() {
            Kind::CONST_STRING => {
                Assert!(y.getKind() == Kind::CONST_STRING);
                let sx = x.getConst::<String>();
                let sy = y.getConst::<String>();
                sx.strncmp(&sy, n)
            }
            Kind::CONST_SEQUENCE => {
                Assert!(y.getKind() == Kind::CONST_SEQUENCE);
                let sx = x.getConst::<Sequence>();
                let sy = y.getConst::<Sequence>();
                sx.strncmp(&sy, n)
            }
            _ => Unimplemented!(),
        }
    }

    pub fn rstrncmp(x: &TNode, y: &TNode, n: usize) -> bool {
        match x.getKind() {
            Kind::CONST_STRING => {
                Assert!(y.getKind() == Kind::CONST_STRING);
                let sx = x.getConst::<String>();
                let sy = y.getConst::<String>();
                sx.rstrncmp(&sy, n)
            }
            Kind::CONST_SEQUENCE => {
                Assert!(y.getKind() == Kind::CONST_SEQUENCE);
                let sx = x.getConst::<Sequence>();
                let sy = y.getConst::<Sequence>();
                sx.rstrncmp(&sy, n)
            }
            _ => Unimplemented!(),
        }
    }

    pub fn find(x: &TNode, y: &TNode, start: Option<usize>) -> usize {
        match x.getKind() {
            Kind::CONST_STRING => {
                Assert!(y.getKind() == Kind::CONST_STRING);
                let sx = x.getConst::<String>();
                let sy = y.getConst::<String>();
                sx.find(&sy, start)
            }
            Kind::CONST_SEQUENCE => {
                Assert!(y.getKind() == Kind::CONST_SEQUENCE);
                let sx = x.getConst::<Sequence>();
                let sy = y.getConst::<Sequence>();
                sx.find(&sy, start)
            }
            _ => Unimplemented!(),
        }
    }

    pub fn rfind(x: &TNode, y: &TNode, start: Option<usize>) -> usize {
        match x.getKind() {
            Kind::CONST_STRING => {
                Assert!(y.getKind() == Kind::CONST_STRING);
                let sx = x.getConst::<String>();
                let sy = y.getConst::<String>();
                sx.rfind(&sy, start)
            }
            Kind::CONST_SEQUENCE => {
                Assert!(y.getKind() == Kind::CONST_SEQUENCE);
                let sx = x.getConst::<Sequence>();
                let sy = y.getConst::<Sequence>();
                sx.rfind(&sy, start)
            }
            _ => Unimplemented!(),
        }
    }

    pub fn hasPrefix(x: &TNode, y: &TNode) -> bool {
        match x.getKind() {
            Kind::CONST_STRING => {
                Assert!(y.getKind() == Kind::CONST_STRING);
                let sx = x.getConst::<String>();
                let sy = y.getConst::<String>();
                sx.hasPrefix(&sy)
            }
            Kind::CONST_SEQUENCE => {
                Assert!(y.getKind() == Kind::CONST_SEQUENCE);
                let sx = x.getConst::<Sequence>();
                let sy = y.getConst::<Sequence>();
                sx.hasPrefix(&sy)
            }
            _ => Unimplemented!(),
        }
    }

    pub fn hasSuffix(x: &TNode, y: &TNode) -> bool {
        match x.getKind() {
            Kind::CONST_STRING => {
                Assert!(y.getKind() == Kind::CONST_STRING);
                let sx = x.getConst::<String>();
                let sy = y.getConst::<String>();
                sx.hasSuffix(&sy)
            }
            Kind::CONST_SEQUENCE => {
                Assert!(y.getKind() == Kind::CONST_SEQUENCE);
                let sx = x.getConst::<Sequence>();
                let sy = y.getConst::<Sequence>();
                sx.hasSuffix(&sy)
            }
            _ => Unimplemented!(),
        }
    }

    pub fn update(x: &TNode, i: usize, t: &TNode) -> Node {
        let nm = x.getNodeManager();
        match x.getKind() {
            Kind::CONST_STRING => {
                Assert!(t.getKind() == Kind::CONST_STRING);
                let sx = x.getConst::<String>();
                let st = t.getConst::<String>();
                nm.mkConst(&sx.update(i, &st))
            }
            Kind::CONST_SEQUENCE => {
                Assert!(t.getKind() == Kind::CONST_SEQUENCE);
                let sx = x.getConst::<Sequence>();
                let st = t.getConst::<Sequence>();
                nm.mkConst(&sx.update(i, &st))
            }
            _ => Unimplemented!(),
        }
    }

    pub fn replace(x: &TNode, y: &TNode, t: &TNode) -> Node {
        let nm = x.getNodeManager();
        match x.getKind() {
            Kind::CONST_STRING => {
                Assert!(y.getKind() == Kind::CONST_STRING);
                Assert!(t.getKind() == Kind::CONST_STRING);
                let sx = x.getConst::<String>();
                let sy = y.getConst::<String>();
                let st = t.getConst::<String>();
                nm.mkConst(&sx.replace(&sy, &st))
            }
            Kind::CONST_SEQUENCE => {
                Assert!(y.getKind() == Kind::CONST_SEQUENCE);
                Assert!(t.getKind() == Kind::CONST_SEQUENCE);
                let sx = x.getConst::<Sequence>();
                let sy = y.getConst::<Sequence>();
                let st = t.getConst::<Sequence>();
                nm.mkConst(&sx.replace(&sy, &st))
            }
            _ => Unimplemented!(),
        }
    }

    pub fn substr(x: &TNode, i: usize, j: Option<usize>) -> Node {
        let nm = x.getNodeManager();
        match x.getKind() {
            Kind::CONST_STRING => {
                let sx = x.getConst::<String>();
                nm.mkConst(&sx.substr(i, j))
            }
            Kind::CONST_SEQUENCE => {
                let sx = x.getConst::<Sequence>();
                nm.mkConst(&sx.substr(i, j))
            }
            _ => Unimplemented!(),
        }
    }

    pub fn prefix(x: &TNode, i: usize) -> Node {
        Self::substr(x, 0, Some(i))
    }

    pub fn suffix(x: &TNode, i: usize) -> Node {
        let nm = x.getNodeManager();
        match x.getKind() {
            Kind::CONST_STRING => {
                let sx = x.getConst::<String>();
                nm.mkConst(&sx.suffix(i))
            }
            Kind::CONST_SEQUENCE => {
                let sx = x.getConst::<Sequence>();
                nm.mkConst(&sx.suffix(i))
            }
            _ => Unimplemented!(),
        }
    }

    pub fn hasOverlap(x: &TNode, y: &TNode, rev: bool) -> bool {
        match x.getKind() {
            Kind::CONST_STRING => {
                Assert!(y.getKind() == Kind::CONST_STRING);
                let sx = x.getConst::<String>();
                let sy = y.getConst::<String>();
                if sx.empty() {
                    return false;
                }
                if rev {
                    return sx.find(&sy, None) != usize::MAX || sx.roverlap(&sy) != 0;
                }
                sx.find(&sy, None) != usize::MAX || sx.overlap(&sy) != 0
            }
            Kind::CONST_SEQUENCE => {
                Assert!(y.getKind() == Kind::CONST_SEQUENCE);
                let sx = x.getConst::<Sequence>();
                let sy = y.getConst::<Sequence>();
                if sx.empty() {
                    return false;
                }
                if rev {
                    return sx.find(&sy, None) != usize::MAX || sx.roverlap(&sy) != 0;
                }
                sx.find(&sy, None) != usize::MAX || sx.overlap(&sy) != 0
            }
            _ => Unimplemented!(),
        }
    }

    pub fn hasBidirectionalOverlap(x: &TNode, y: &TNode) -> bool {
        Self::hasOverlap(x, y, false) || Self::hasOverlap(y, x, false)
    }

    pub fn overlap(x: &TNode, y: &TNode) -> usize {
        match x.getKind() {
            Kind::CONST_STRING => {
                Assert!(y.getKind() == Kind::CONST_STRING);
                let sx = x.getConst::<String>();
                let sy = y.getConst::<String>();
                sx.overlap(&sy)
            }
            Kind::CONST_SEQUENCE => {
                Assert!(y.getKind() == Kind::CONST_SEQUENCE);
                let sx = x.getConst::<Sequence>();
                let sy = y.getConst::<Sequence>();
                sx.overlap(&sy)
            }
            _ => Unimplemented!(),
        }
    }

    pub fn roverlap(x: &TNode, y: &TNode) -> usize {
        match x.getKind() {
            Kind::CONST_STRING => {
                Assert!(y.getKind() == Kind::CONST_STRING);
                let sx = x.getConst::<String>();
                let sy = y.getConst::<String>();
                sx.roverlap(&sy)
            }
            Kind::CONST_SEQUENCE => {
                Assert!(y.getKind() == Kind::CONST_SEQUENCE);
                let sx = x.getConst::<Sequence>();
                let sy = y.getConst::<Sequence>();
                sx.roverlap(&sy)
            }
            _ => Unimplemented!(),
        }
    }

    pub fn isRepeated(x: &TNode) -> bool {
        match x.getKind() {
            Kind::CONST_STRING => {
                let sx = x.getConst::<String>();
                sx.isRepeated()
            }
            Kind::CONST_SEQUENCE => {
                let sx = x.getConst::<Sequence>();
                sx.isRepeated()
            }
            _ => Unimplemented!(),
        }
    }

    pub fn splitConstant(x: &TNode, y: &TNode, index: &mut usize, isRev: bool) -> Node {
        Assert!(x.isConst() && y.isConst());
        let lenA = Self::getLength(x);
        let lenB = Self::getLength(y);
        *index = if lenA <= lenB { 1 } else { 0 };
        let lenShort = if *index == 1 { lenA } else { lenB };
        let cmp = if isRev {
            Self::rstrncmp(x, y, lenShort)
        } else {
            Self::strncmp(x, y, lenShort)
        };
        if cmp {
            let l = if *index == 0 { x } else { y };
            if isRev {
                let new_len = Self::getLength(l) - lenShort;
                return Self::substr(l, 0, Some(new_len));
            }
            return Self::substr(l, lenShort, None);
        }
        Node::null()
    }

    pub fn reverse(x: &TNode) -> Node {
        let nm = x.getNodeManager();
        match x.getKind() {
            Kind::CONST_STRING => {
                let sx = x.getConst::<String>();
                let mut nvec = sx.getVec().clone();
                nvec.reverse();
                nm.mkConst(&String::new(nvec))
            }
            Kind::CONST_SEQUENCE => {
                let sx = x.getConst::<Sequence>();
                let mut vecr = sx.getVec().clone();
                vecr.reverse();
                nm.mkConst(&Sequence::new(sx.getType(), &vecr))
            }
            _ => Unimplemented!(),
        }
    }
}
