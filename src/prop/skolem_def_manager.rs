//! Port of src/prop/skolem_def_manager.{h,cpp}. Tracing is omitted.

use crate::context::cdhashmap::CDHashMap;
use crate::context::cdhashset::CDHashSet;
use crate::context::cdinsert_hashmap::CDInsertHashMap;
use crate::context::context::{Context, UserContext};
use crate::expr::metakind::metakind;
use crate::util::hash::HashSet;
use crate::{Assert, Kind, Node, TNode};

/// Definition lemmas live at the user level. A definition becomes active in
/// the SAT context when an asserted literal mentions its skolem.
pub struct SkolemDefManager {
    d_skDefs: CDInsertHashMap<Node, Node>,
    d_skActive: CDHashSet<Node>,
    d_hasSkolems: CDHashMap<Node, bool>,
}

impl SkolemDefManager {
    pub fn new(context: &Context, userContext: &UserContext) -> Self {
        Self {
            d_skDefs: CDInsertHashMap::new(userContext),
            d_skActive: CDHashSet::new(context),
            d_hasSkolems: CDHashMap::new(userContext),
        }
    }

    /// Keep the first definition when equivalent purification steps introduce
    /// the same skolem more than once.
    pub fn notifySkolemDefinition(&self, skolem: &TNode, def: &Node) {
        let key = Node::from(skolem);
        if !self.d_skDefs.contains(&key) {
            Assert!(
                self.d_hasSkolems
                    .find(&key)
                    .is_none_or(|entry| *entry.get())
            );
            self.d_skDefs.insert(&key, def);
        }
    }

    pub fn getDefinitionForSkolem(&self, skolem: &TNode) -> TNode {
        TNode::from(&*self.d_skDefs.index(&Node::from(skolem)))
    }

    pub fn notifyAsserted(&self, literal: &TNode, activatedDefs: &mut Vec<TNode>) {
        if self.d_skActive.size() == self.d_skDefs.size() {
            return;
        }
        let mut defs = HashSet::default();
        self.getSkolems(literal, &mut defs, true);
        for def in defs {
            if self.d_skActive.insert(&def) {
                activatedDefs.push(TNode::from(&def));
            }
        }
    }

    /// Query after registering definitions for any non-Boolean skolems that
    /// can occur in the term. Boolean skolems may acquire definitions later.
    pub fn hasSkolems(&self, n: &TNode) -> bool {
        let mut visit = vec![(n.clone(), false)];
        while let Some((cur, childrenVisited)) = visit.pop() {
            let key = Node::from(&cur);
            if self.d_hasSkolems.find(&key).is_some() {
                continue;
            }

            if cur.getNumChildren() == 0 {
                // Boolean term variables can appear in lemmas before their
                // definitions arrive, so cache them as potential skolems.
                let has = cur.getKind() == Kind::SKOLEM
                    && (self.d_skDefs.contains(&key) || cur.getType(None).isBoolean());
                self.d_hasSkolems.insert(&key, &has);
            } else if childrenVisited {
                let has = (cur.getMetaKind() == metakind::PARAMETERIZED
                    && *self.d_hasSkolems.index(&cur.getOperator()).get())
                    || cur
                        .begin()
                        .any(|child| *self.d_hasSkolems.index(&Node::from(child)).get());
                self.d_hasSkolems.insert(&key, &has);
            } else {
                visit.push((cur.clone(), true));
                if cur.getMetaKind() == metakind::PARAMETERIZED {
                    visit.push((TNode::from(&cur.getOperator()), false));
                }
                visit.extend(cur.begin().map(|child| (child.clone(), false)));
            }
        }
        *self.d_hasSkolems.index(&Node::from(n)).get()
    }

    /// Add managed skolems occurring in `n`, or their definitions when
    /// `useDefs` is set.
    pub fn getSkolems(&self, n: &TNode, skolems: &mut HashSet<Node>, useDefs: bool) {
        let mut visited = HashSet::default();
        let mut visit = vec![n.clone()];
        while let Some(cur) = visit.pop() {
            if !self.hasSkolems(&cur) || !visited.insert(cur.clone()) {
                continue;
            }
            if cur.isVar() {
                let key = Node::from(&cur);
                if let Some(def) = self.d_skDefs.find(&key) {
                    skolems.insert(if useDefs { def.clone() } else { key });
                }
                continue;
            }
            if cur.getMetaKind() == metakind::PARAMETERIZED {
                visit.push(TNode::from(&cur.getOperator()));
            }
            visit.extend(cur.begin().cloned());
        }
    }
}
