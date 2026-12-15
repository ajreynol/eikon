//! Port of src/preprocessing/util/ite_utilities.{h,cpp}: ContainsTermITEVisitor.
//!
//! Only ContainsTermITEVisitor is ported, with the helpers of namespace
//! `ite` that it uses: the linear arithmetic solver uses it. The rest
//! (ITEUtilities, IncomingArcCounter, TermITEHeightCounter, ITECompressor,
//! ITESimplifier, ITECareSimplifier and the other helpers) is used only by
//! the ITE simplification pass, which the expert `--ite-simp` enables
//! (docs/porting.md, "Safe mode decides the scope").

use std::collections::HashMap;

use crate::{Kind, Node, TNode};

mod ite {
    use crate::{Kind, TNode};

    pub fn isTermITE(e: &TNode) -> bool {
        e.getKind() == Kind::ITE && !e.getType(None).isBoolean()
    }

    pub fn triviallyContainsNoTermITEs(e: &TNode) -> bool {
        e.isConst() || e.isVar()
    }

    pub struct CTIVStackElement {
        pub curr: TNode,
        pub pos: usize,
    }

    impl CTIVStackElement {
        pub fn new(c: &TNode) -> Self {
            Self {
                curr: c.clone(),
                pos: 0,
            }
        }
    }
}

type NodeBoolMap = HashMap<Node, bool>;

#[derive(Default)]
pub struct ContainsTermITEVisitor {
    d_cache: NodeBoolMap,
}

impl ContainsTermITEVisitor {
    pub fn new() -> Self {
        Self {
            d_cache: NodeBoolMap::new(),
        }
    }

    /// returns true if a node contains a term ite.
    pub fn containsTermITE(&mut self, e: &TNode) -> bool {
        // throughout execution skip through NOT nodes.
        let e = if e.getKind() == Kind::NOT {
            e[0].clone()
        } else {
            e.clone()
        };
        if ite::triviallyContainsNoTermITEs(&e) {
            return false;
        }

        if let Some(v) = self.d_cache.get(&Node::from(&e)) {
            return *v;
        }

        let mut foundTermIte = false;
        let mut stack: Vec<ite::CTIVStackElement> = vec![ite::CTIVStackElement::new(&e)];
        while !foundTermIte && !stack.is_empty() {
            let top = stack.last_mut().unwrap();
            let curr = top.curr.clone();
            if top.pos >= curr.getNumChildren() {
                // all of the children have been visited
                // no term ites were found
                self.d_cache.insert(Node::from(&curr), false);
                stack.pop();
            } else {
                // this is someone's child
                let mut child = curr[top.pos].clone();
                if child.getKind() == Kind::NOT {
                    child = child[0].clone();
                }
                top.pos += 1;
                if ite::triviallyContainsNoTermITEs(&child) {
                    // skip
                } else if let Some(v) = self.d_cache.get(&Node::from(&child)) {
                    foundTermIte = *v;
                } else {
                    stack.push(ite::CTIVStackElement::new(&child));
                    foundTermIte = ite::isTermITE(&child);
                }
            }
        }
        if foundTermIte {
            while let Some(top) = stack.pop() {
                self.d_cache.insert(Node::from(&top.curr), true);
            }
        }
        foundTermIte
    }

    /// Garbage collects the cache.
    pub fn garbageCollect(&mut self) {
        self.d_cache.clear();
    }

    /// returns the size of the cache.
    pub fn cache_size(&self) -> usize {
        self.d_cache.len()
    }
}
