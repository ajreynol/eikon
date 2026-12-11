//! Port of src/theory/quantifiers/bv_inverter.{h,cpp}.
//!
//! Safe-mode equality inversion. The only remaining clients construct the
//! inverter without a rewriter, call the non-projecting getPathToPv overload,
//! exclude CONCAT paths and solve positive equalities without a witness query.
//! CEGQI BV is disabled by setDefaultsPre. Its query interface, projection,
//! witness construction, inequality and negative-polarity solving, and CONCAT
//! solving are excluded. See docs/porting.md, "Safe mode decides the scope".

use std::collections::BTreeMap;

use crate::expr::metakind::metakind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_builder::NodeBuilder;
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::theory::bv::utils as bv_utils;
use crate::theory::quantifiers::bv_inverter_utils as utils;
use crate::util::hash::HashSet;
use crate::{Assert, BitVector, Integer, Kind};

#[derive(Default)]
pub struct BvInverter {
    d_solve_var: BTreeMap<TypeNode, Node>,
}

impl BvInverter {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn getSolveVariable(&mut self, tn: &TypeNode) -> Node {
        if let Some(its) = self.d_solve_var.get(tn) {
            return its.clone();
        }
        let k = NodeManager::mkDummySkolem("slv", tn, None);
        self.d_solve_var.insert(tn.clone(), k.clone());
        k
    }

    fn getInversionNode(&mut self, _cond: &Node, tn: &TypeNode) -> Node {
        let _solve_var = self.getSolveVariable(tn);
        // All retained builders return IMPLIES. Without the CEGQI rewriter
        // none becomes an equality, and no witness query can supply a value.
        Node::null()
    }

    fn getPathToPv_visited(
        lit: &Node,
        pv: &Node,
        sv: &Node,
        path: &mut Vec<u32>,
        visited: &mut HashSet<TNode>,
    ) -> Node {
        if visited.insert(TNode::from(lit)) {
            if lit == pv {
                return sv.clone();
            }
            for i in 0..lit.getNumChildren() {
                // cvc5's fixed rmod is zero; no path randomization is enabled.
                let ii = i;
                if !isInvertible(lit.getKind()) {
                    continue;
                }
                let litc = Self::getPathToPv_visited(&Node::from(&lit[ii]), pv, sv, path, visited);
                if !litc.isNull() {
                    path.push(ii as u32);
                    let mut children = Vec::new();
                    if lit.getMetaKind() == metakind::PARAMETERIZED {
                        children.push(lit.getOperator());
                    }
                    for j in 0..lit.getNumChildren() {
                        children.push(if j == ii {
                            litc.clone()
                        } else {
                            Node::from(&lit[j])
                        });
                    }
                    return lit.getNodeManager().mkNode(lit.getKind(), &children);
                }
            }
        }
        Node::null()
    }

    pub fn getPathToPv(&self, lit: &Node, pv: &Node, path: &mut Vec<u32>) -> Node {
        Self::getPathToPv_visited(lit, pv, pv, path, &mut HashSet::default())
    }

    /// Consume the path from its outermost index. Safe callers have already
    /// excluded CONCAT and provide a positive equality and no query.
    pub fn solveBvLit(&mut self, sv: &Node, lit: &Node, path: &mut Vec<u32>) -> Node {
        Assert!(!path.is_empty());
        let mut index = path.pop().expect("nonempty inversion path") as usize;
        Assert!(index < lit.getNumChildren());
        let litk = lit.getKind();
        Assert!(litk == Kind::EQUAL);
        let nm = lit.getNodeManager();
        let mut sv_t = Node::from(&lit[index]);
        let mut t = Node::from(&lit[1 - index]);
        while !path.is_empty() {
            let nchildren = sv_t.getNumChildren();
            Assert!(nchildren > 0);
            index = path.pop().expect("nonempty inversion path") as usize;
            Assert!(index < nchildren);
            let k = sv_t.getKind();
            Assert!(k != Kind::BITVECTOR_CONCAT);
            let s = dropChild(&sv_t, index);
            Assert!((nchildren == 1 && s.isNull()) || (nchildren > 1 && !s.isNull()));
            let solve_tn = sv_t[index].getType(None);
            let x = self.getSolveVariable(&solve_tn);
            let mut ic = Node::null();
            if k == Kind::BITVECTOR_NOT || k == Kind::BITVECTOR_NEG {
                t = nm.mkNode(k, &t);
            } else if k == Kind::BITVECTOR_ADD {
                t = nm.mkNode(Kind::BITVECTOR_SUB, (&t, &s));
            } else if k == Kind::BITVECTOR_XOR {
                t = nm.mkNode(Kind::BITVECTOR_XOR, (&t, &s));
            } else if k == Kind::BITVECTOR_MULT && s.isConst() && bv_utils::getBit(&s, 0) {
                let w = bv_utils::getSize(&s);
                let s_val = s.getConst::<BitVector>().toInteger();
                let mod_val = Integer::from(1).multiplyByPow2(w);
                let inv_val = s_val.modInverse(&mod_val);
                let inv = bv_utils::mkConst(&nm, w, inv_val);
                t = nm.mkNode(Kind::BITVECTOR_MULT, (&inv, &t));
            } else if k == Kind::BITVECTOR_MULT {
                ic = utils::getICBvMult(true, litk, k, index, &x, &s, &t);
            } else if k == Kind::BITVECTOR_SHL {
                ic = utils::getICBvShl(true, litk, k, index, &x, &s, &t);
            } else if k == Kind::BITVECTOR_UREM {
                ic = utils::getICBvUrem(true, litk, k, index, &x, &s, &t);
            } else if k == Kind::BITVECTOR_UDIV {
                ic = utils::getICBvUdiv(true, litk, k, index, &x, &s, &t);
            } else if k == Kind::BITVECTOR_AND || k == Kind::BITVECTOR_OR {
                ic = utils::getICBvAndOr(true, litk, k, index, &x, &s, &t);
            } else if k == Kind::BITVECTOR_LSHR {
                ic = utils::getICBvLshr(true, litk, k, index, &x, &s, &t);
            } else if k == Kind::BITVECTOR_ASHR {
                ic = utils::getICBvAshr(true, litk, k, index, &x, &s, &t);
            } else if k == Kind::BITVECTOR_SIGN_EXTEND {
                ic = utils::getICBvSext(true, litk, index, &x, &sv_t, &t);
            } else {
                return Node::null();
            }
            if !ic.isNull() {
                t = self.getInversionNode(&ic, &solve_tn);
                if t.isNull() {
                    return t;
                }
            }
            sv_t = Node::from(&sv_t[index]);
        }
        Assert!(sv_t == *sv);
        let solve_tn = sv.getType(None);
        let _x = self.getSolveVariable(&solve_tn);
        t
    }
}

fn isInvertible(k: Kind) -> bool {
    matches!(
        k,
        Kind::NOT
            | Kind::EQUAL
            | Kind::BITVECTOR_ULT
            | Kind::BITVECTOR_SLT
            | Kind::BITVECTOR_COMP
            | Kind::BITVECTOR_NOT
            | Kind::BITVECTOR_NEG
            | Kind::BITVECTOR_CONCAT
            | Kind::BITVECTOR_SIGN_EXTEND
            | Kind::BITVECTOR_ADD
            | Kind::BITVECTOR_MULT
            | Kind::BITVECTOR_UREM
            | Kind::BITVECTOR_UDIV
            | Kind::BITVECTOR_AND
            | Kind::BITVECTOR_OR
            | Kind::BITVECTOR_XOR
            | Kind::BITVECTOR_LSHR
            | Kind::BITVECTOR_ASHR
            | Kind::BITVECTOR_SHL
    )
}

fn dropChild(n: &Node, index: usize) -> Node {
    let nchildren = n.getNumChildren();
    Assert!(nchildren > 0 && index < nchildren);
    if nchildren < 2 {
        return Node::null();
    }
    let mut nb = NodeBuilder::new(&n.getNodeManager(), Some(n.getKind()));
    for i in 0..nchildren {
        if i != index {
            nb <<= &n[i];
        }
    }
    Assert!(nb.getNumChildren() > 0);
    if nb.getNumChildren() == 1 {
        nb.getChild(0)
    } else {
        nb.constructNode()
    }
}
