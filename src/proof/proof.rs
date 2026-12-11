//! Port of src/proof/proof.{h,cpp}: CDProof::isSame and getSymmFact.
//!
//! The context-dependent proof database waits for the proof-generator layer.

use crate::Kind;
use crate::expr::node::{Node, TNode};

pub struct CDProof;
impl CDProof {
    pub fn isSame(f: &TNode, g: &TNode) -> bool {
        if f == g {
            return true;
        }
        if f.getKind() == Kind::EQUAL && g.getKind() == Kind::EQUAL && f[0] == g[1] && f[1] == g[0]
        {
            return true;
        }
        f.getKind() == Kind::NOT
            && g.getKind() == Kind::NOT
            && f[0].getKind() == Kind::EQUAL
            && g[0].getKind() == Kind::EQUAL
            && f[0][0] == g[0][1]
            && f[0][1] == g[0][0]
    }
    pub fn getSymmFact(f: &TNode) -> Node {
        let polarity = f.getKind() != Kind::NOT;
        let atom = if polarity { f } else { &f[0] };
        if atom.getKind() != Kind::EQUAL || atom[0] == atom[1] {
            return Node::null();
        }
        let sym = atom[1].eqNode(&atom[0]);
        if polarity { sym } else { sym.notNode() }
    }
}
