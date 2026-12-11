//! Port of src/proof/proof_rule_checker.{h,cpp}.
//!
//! Rule checker interface and argument decoding. An out-of-range kind is
//! rejected, since an invalid Rust enum value cannot be represented.

use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::proof::proof_checker::ProofChecker;
use crate::{Kind, ProofRule, Rational};
use std::rc::Rc;

pub struct ProofRuleChecker_data {
    pub d_nm: Rc<NodeManager>,
}
impl ProofRuleChecker_data {
    pub fn new(nm: &NodeManager) -> Self {
        Self { d_nm: nm.this() }
    }
}

pub trait ProofRuleChecker {
    fn ProofRuleChecker_data(&self) -> &ProofRuleChecker_data;
    fn checkInternal(&self, id: ProofRule, children: &[Node], args: &[Node]) -> Node;
    fn check(&self, id: ProofRule, children: &[Node], args: &[Node]) -> Node {
        self.checkInternal(id, children, args)
    }
    fn registerTo(self: Rc<Self>, _pc: &ProofChecker) {}
    fn nodeManager(&self) -> &NodeManager {
        &self.ProofRuleChecker_data().d_nm
    }
}

impl dyn ProofRuleChecker {
    pub fn getUInt32(n: &TNode, i: &mut u32) -> bool {
        if n.getKind() == Kind::CONST_INTEGER
            && n.getConst::<Rational>().sgn() >= 0
            && n.getConst::<Rational>().getNumerator().fitsUnsignedInt()
        {
            *i = n.getConst::<Rational>().getNumerator().toUnsignedInt();
            return true;
        }
        false
    }
    pub fn getBool(n: &TNode, b: &mut bool) -> bool {
        if n.isConst() && n.getType(None).isBoolean() {
            *b = *n.getConst::<bool>();
            return true;
        }
        false
    }
    pub fn getKind(n: &TNode, k: &mut Kind) -> bool {
        let mut i = 0;
        if !Self::getUInt32(n, &mut i) || i > Kind::LAST_KIND as u32 {
            return false;
        }
        *k = Kind::new(i as i32);
        true
    }
    pub fn mkKindNode(nm: &NodeManager, k: Kind) -> Node {
        if k == Kind::UNDEFINED_KIND {
            return Node::null();
        }
        nm.mkConstInt(&Rational::from(k as u32))
    }
}
