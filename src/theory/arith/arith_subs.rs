//! Port of src/theory/arith/arith_subs.{h,cpp}.
//!
//! Arithmetic substitution with opaque foreign-theory and extended nonlinear
//! terms. Transcendental kinds and the extended kinds POW/IAND are excluded
//! in safe mode; POW2 is retained and remains an opaque boundary.

use super::arith_utilities::isExtendedNonLinearKind;
use crate::expr::kind::kindToTheoryId;
use crate::expr::metakind::metakind;
use crate::expr::node::{Node, TNode};
use crate::expr::subs::Subs;
use crate::expr::term_context::TermContext;
use crate::theory::theory_id::{THEORY_ARITH, THEORY_BOOL, THEORY_BUILTIN};
use crate::util::hash::{HashMap, HashSet};
use crate::{Assert, Kind};
use std::ops::{Deref, DerefMut};

#[derive(Clone, Default)]
pub struct ArithSubs {
    pub base: Subs,
}

impl Deref for ArithSubs {
    type Target = Subs;
    fn deref(&self) -> &Subs {
        &self.base
    }
}
impl DerefMut for ArithSubs {
    fn deref_mut(&mut self) -> &mut Subs {
        &mut self.base
    }
}

impl ArithSubs {
    pub fn addArith(&self, v: &Node, s: &Node) {
        Assert!(v.getType(None).isRealOrInt());
        Assert!(s.getType(None).isRealOrInt());
        self.d_vars.borrow_mut().push(v.clone());
        self.d_subs.borrow_mut().push(s.clone());
    }

    pub fn applyArith(&self, n: &Node, traverseNlMult: Option<bool>) -> Node {
        let traverseNlMult = traverseNlMult.unwrap_or(true);
        if self.empty() {
            return n.clone();
        }
        let nm = n.getNodeManager();
        let mut visited: HashMap<TNode, Node> = HashMap::default();
        let mut visit = vec![TNode::from(n)];
        while let Some(cur) = visit.pop() {
            if !visited.contains_key(&cur) {
                visited.insert(cur.clone(), Node::null());
                if let Some(s) = self.find(&cur) {
                    visited.insert(cur, s);
                } else if cur.getNumChildren() == 0
                    || !Self::shouldTraverse(&cur, Some(traverseNlMult))
                {
                    visited.insert(cur.clone(), Node::from(&cur));
                } else {
                    visit.push(cur.clone());
                    visit.extend(cur.begin().cloned());
                }
            } else if visited[&cur].isNull() {
                let mut ret = Node::from(&cur);
                let mut childChanged = false;
                let mut children = Vec::new();
                if cur.getMetaKind() == metakind::PARAMETERIZED {
                    children.push(cur.getOperator());
                }
                for cn in &cur {
                    let c = visited.get(cn).expect("visited child");
                    Assert!(!c.isNull());
                    childChanged = childChanged || *cn != **c;
                    children.push(c.clone());
                }
                if childChanged {
                    ret = nm.mkNode(cur.getKind(), &children);
                }
                visited.insert(cur, ret);
            }
        }
        let ret = visited.get(&TNode::from(n)).expect("visited root");
        Assert!(!ret.isNull());
        // Every cached result is held by the input, result or substitution,
        // so the unordered cache's destruction order cannot free its nodes.
        ret.clone()
    }

    pub fn shouldTraverse(n: &TNode, traverseNlMult: Option<bool>) -> bool {
        let k = n.getKind();
        let ctid = kindToTheoryId(k);
        !((ctid != THEORY_ARITH && ctid != THEORY_BOOL && ctid != THEORY_BUILTIN)
            || isExtendedNonLinearKind(k)
            || (!traverseNlMult.unwrap_or(true) && k == Kind::NONLINEAR_MULT))
    }

    pub fn hasArithSubterm(n: &TNode, t: &TNode, traverseNlMult: Option<bool>) -> bool {
        let mut visited = HashSet::default();
        let mut toProcess = vec![n.clone()];
        while let Some(cur) = toProcess.pop() {
            if cur == *t {
                return true;
            }
            if !visited.insert(cur.clone()) || !Self::shouldTraverse(&cur, traverseNlMult) {
                continue;
            }
            toProcess.extend(cur.begin().cloned());
        }
        false
    }
}

pub struct ArithSubsTermContext {
    d_traverseMult: bool,
}

impl ArithSubsTermContext {
    pub fn new(traverseMult: Option<bool>) -> Self {
        Self {
            d_traverseMult: traverseMult.unwrap_or(true),
        }
    }
}
impl Default for ArithSubsTermContext {
    fn default() -> Self {
        Self::new(None)
    }
}
impl TermContext for ArithSubsTermContext {
    fn initialValue(&self) -> u32 {
        0
    }
    fn computeValue(&self, t: &TNode, tval: u32, _index: usize) -> u32 {
        if tval == 0 {
            if !ArithSubs::shouldTraverse(t, Some(self.d_traverseMult)) {
                1
            } else {
                0
            }
        } else {
            tval
        }
    }
}
