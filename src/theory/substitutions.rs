//! Port of src/theory/substitutions.{h,cpp}: the context-dependent map of
//! substitutions, applied with a cache.
//!
//! Left out, as safe mode does not reach them: the traversal callback
//! (`ShouldTraverseCallback`), the tracker of substituted terms and
//! `invalidateCache()`, which only the arithmetic coverings solver uses, and
//! it needs libpoly; and `eraseSubstitution` and the `compress` parameter,
//! false only for the conflict processor, which the expert option
//! `--conflict-process` enables. So substitutions are always compressed.
//! The printing (`print`, `toString`, `operator<<`) serves only tracing, and
//! is not ported either.
//!
//! The cache invalidator points to the map's flag (docs/porting.md, "Mutual
//! references"): the flag is an `Rc<Cell<bool>>`, of which the invalidator
//! keeps a `Weak`.

use crate::Assert;
use crate::AssertArgument;
use crate::base::pointer::Pointer;
use crate::context::cdhashmap::CDHashMap;
use crate::context::context::{Context, ContextNotifyObj, ContextNotifyObj_data};
use crate::expr::kind::Kind;
use crate::expr::metakind::metakind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_builder::NodeBuilder;
use crate::expr::node_manager::NodeManager;
use crate::theory::rewriter::Rewriter;
use crate::util::hash::HashMap;
use std::cell::{Cell, RefCell};
use std::rc::{Rc, Weak};

pub type NodeMap = CDHashMap<Node, Node>;

type NodeCache = HashMap<Node, Node>;

/// The type for the Substitutions mapping output by Theory::simplify(),
/// TheoryEngine::simplify(), and Valuation::simplify(). This is in its own
/// header to avoid circular dependences between those three.
///
/// This map is context-dependent.
pub struct SubstitutionMap {
    /// A dummy context used by this class if none is provided
    #[allow(dead_code)]
    d_context: Rc<Context>,
    /// The variables, in order of addition
    d_substitutions: NodeMap,
    /// Cache of the already performed substitutions
    d_substitutionCache: RefCell<NodeCache>,
    /// Has the cache been invalidated?
    d_cacheInvalidated: Rc<Cell<bool>>,
    /// This object is notified on user pop and marks the SubstitutionMap's
    /// cache as invalidated.
    #[allow(dead_code)]
    d_cacheInvalidator: Rc<CacheInvalidator>,
}

impl Drop for SubstitutionMap {
    fn drop(&mut self) {
        // C++ destroys members in reverse declaration order: the cache's
        // nodes before the substitutions' (docs/porting.md, "Order of
        // destruction").
        self.d_substitutionCache.get_mut().clear();
    }
}

/// Helper class to invalidate cache on user pop
struct CacheInvalidator {
    #[allow(dead_code)]
    base: ContextNotifyObj_data,
    d_cacheInvalidated: Weak<Cell<bool>>,
}

impl ContextNotifyObj for CacheInvalidator {
    fn contextNotifyPop(&self) {
        self.d_cacheInvalidated.get().set(true);
    }
}

impl CacheInvalidator {
    fn new(context: &Context, cacheInvalidated: &Rc<Cell<bool>>) -> Rc<CacheInvalidator> {
        Rc::new_cyclic(|this: &Weak<CacheInvalidator>| CacheInvalidator {
            base: ContextNotifyObj_data::new(context, this.clone(), None),
            d_cacheInvalidated: Rc::downgrade(cacheInvalidated),
        })
    }
}

/// An element of the stack of `internalSubstitute`.
struct substitution_stack_element {
    d_node: TNode,
    d_children_added: bool,
}

impl substitution_stack_element {
    fn new(node: TNode) -> Self {
        substitution_stack_element {
            d_node: node,
            d_children_added: false,
        }
    }
}

impl SubstitutionMap {
    /// `context` is the context this substitution depends on. Substitutions
    /// are compressed: the range of substitutions is updated based on
    /// further substitutions. For example, if we add {y -> f(x)} and later
    /// add {x -> a}, then we may update the substitution to {y -> f(a),
    /// x -> a}.
    pub fn new(context: Option<&Context>) -> SubstitutionMap {
        let d_context = Context::new();
        let c = context.unwrap_or(&d_context);
        let d_substitutions = CDHashMap::new(c);
        let d_cacheInvalidated = Rc::new(Cell::new(false));
        let d_cacheInvalidator = CacheInvalidator::new(c, &d_cacheInvalidated);
        SubstitutionMap {
            d_context,
            d_substitutions,
            d_substitutionCache: RefCell::new(NodeCache::default()),
            d_cacheInvalidated,
            d_cacheInvalidator,
        }
    }

    /// Get substitutions in this object as a raw map
    pub fn getSubstitutions(&self) -> HashMap<Node, Node> {
        let mut subs = HashMap::default();
        for sub in &self.d_substitutions {
            subs.entry(sub.getKey().clone())
                .or_insert_with(|| sub.get().clone());
        }
        subs
    }

    /// Return a formula that is equivalent to this substitution, e.g. for
    /// [x -> t, y -> s], we return (and (= x t) (= y s)).
    pub fn toFormula(&self, nm: &NodeManager) -> Node {
        let mut conj: Vec<Node> = Vec::new();
        for sub in &self.d_substitutions {
            conj.push(nm.mkNode(Kind::EQUAL, (sub.getKey(), &*sub.get())));
        }
        nm.mkAnd(&conj)
    }

    /// Internal method that performs substitution
    fn internalSubstitute(&self, t: &TNode, cache: &mut NodeCache) -> Node {
        if self.d_substitutions.empty() {
            return Node::from(t);
        }

        // Do a topological sort of the subexpressions and substitute them
        let mut toVisit: Vec<substitution_stack_element> = Vec::new();
        toVisit.push(substitution_stack_element::new(t.clone()));

        while let Some(stackHead) = toVisit.last() {
            // The current node we are processing
            let current = stackHead.d_node.clone();

            // If node already in the cache we're done, pop from the stack
            if cache.contains_key(&Node::from(&current)) {
                toVisit.pop();
                continue;
            }

            if let Some(find2) = self.d_substitutions.find(&Node::from(&current)) {
                let rhs: Node = find2.get().clone();
                // if the substitution changes the current term
                if rhs != current {
                    if !cache.contains_key(&rhs) {
                        // visit the RHS
                        toVisit.push(substitution_stack_element::new(TNode::from(&rhs)));
                        continue;
                    }
                    // update the substitution map if using compression
                    let crhs = cache[&rhs].clone();
                    self.d_substitutions.index(&Node::from(&current)).set(&crhs);
                    cache.insert(Node::from(&current), crhs);
                    toVisit.pop();
                    continue;
                }
            }

            // Not yet substituted, so process
            if toVisit.last().unwrap().d_children_added {
                // Children have been processed, so substitute
                let nm = current.getNodeManager();
                let mut builder = NodeBuilder::new(&nm, Some(current.getKind()));
                if current.getMetaKind() == metakind::PARAMETERIZED {
                    builder <<= &cache[&current.getOperator()].clone();
                }
                for nc in &current {
                    let nc = Node::from(nc);
                    Assert!(cache.contains_key(&nc));
                    builder <<= &cache[&nc].clone();
                }
                // Mark the substitution and continue
                let mut result: Node = builder.into();
                if result != current {
                    if let Some(find) = cache.get(&result) {
                        result = find.clone();
                    } else if let Some(find2) = self.d_substitutions.find(&result) {
                        let rhs: Node = find2.get().clone();
                        if rhs != result {
                            if !cache.contains_key(&rhs) {
                                // visit the RHS
                                toVisit.push(substitution_stack_element::new(TNode::from(&rhs)));
                                continue;
                            }
                            // update the substitution map if using compression
                            let crhs = cache[&rhs].clone();
                            self.d_substitutions.index(&result).set(&crhs);
                            cache.insert(result.clone(), crhs);
                            result = cache[&rhs].clone();
                        }
                    }
                }
                cache.insert(Node::from(&current), result);
                toVisit.pop();
            } else {
                // Mark that we have added the children if any
                if current.getNumChildren() > 0 || current.getMetaKind() == metakind::PARAMETERIZED
                {
                    toVisit.last_mut().unwrap().d_children_added = true;
                    // We need to add the operator, if any
                    if current.getMetaKind() == metakind::PARAMETERIZED {
                        let opNode = current.getOperator();
                        if !cache.contains_key(&opNode) {
                            toVisit.push(substitution_stack_element::new(TNode::from(&opNode)));
                        }
                    }
                    // We need to add the children
                    for childNode in &current {
                        if !cache.contains_key(&Node::from(childNode)) {
                            toVisit.push(substitution_stack_element::new(childNode.clone()));
                        }
                    }
                } else {
                    // No children, so we're done
                    cache.insert(Node::from(&current), Node::from(&current));
                    toVisit.pop();
                }
            }
        }

        // Return the substituted version
        cache[&Node::from(t)].clone()
    }

    /// Adds a substitution from x to t.
    pub fn addSubstitution(&self, x: &TNode, t: &TNode, invalidateCache: Option<bool>) {
        // don't check type equal here, since this utility may be used in
        // conversions that change the types of terms
        // Shouldn't use compression if replacing a current substitution, or
        // otherwise the range of other d_substitutions can be out of sync.
        // For example, if we have substitution { y -> f(x) } and then later
        // add { x -> a } the substitution may be updated to { y -> f(a),
        // x -> a }. If we later erase x, then we'd have { y -> f(a) }, but x
        // no longer maps to a.
        Assert!(self.d_substitutions.find(&Node::from(x)).is_none());

        // this causes a later assert-fail (the rhs != current one, above)
        // anyway putting it here is easier to diagnose
        Assert!(x != t, "cannot substitute a term for itself");

        self.d_substitutions
            .index(&Node::from(x))
            .set(&Node::from(t));

        // Also invalidate the cache if necessary
        if invalidateCache.unwrap_or(true) {
            self.d_cacheInvalidated.set(true);
        } else {
            let value = self.d_substitutions.index(&Node::from(x)).get().clone();
            self.d_substitutionCache
                .borrow_mut()
                .insert(Node::from(x), value);
        }
    }

    /// Merge subMap into current set of substitutions
    pub fn addSubstitutions(&self, subMap: &SubstitutionMap, invalidateCache: Option<bool>) {
        let invalidateCache = invalidateCache.unwrap_or(true);
        for it in subMap.begin() {
            Assert!(self.d_substitutions.find(it.getKey()).is_none());
            self.d_substitutions.index(it.getKey()).set(&it.get());
            if !invalidateCache {
                let value = self.d_substitutions.index(it.getKey()).get().clone();
                self.d_substitutionCache
                    .borrow_mut()
                    .insert(it.getKey().clone(), value);
            }
        }
        if invalidateCache {
            self.d_cacheInvalidated.set(true);
        }
    }

    /// Size of the substitutions
    pub fn size(&self) -> usize {
        self.d_substitutions.size()
    }

    /// Returns true iff x is in the substitution map
    pub fn hasSubstitution(&self, x: &TNode) -> bool {
        self.d_substitutions.find(&Node::from(x)).is_some()
    }

    /// Returns the substitution mapping that was given for x via
    /// addSubstitution(). Note that the returned value might itself be in
    /// the map; for the actual substitution that would be performed for x,
    /// use .apply(x). This getSubstitution() function is mainly intended for
    /// constructing assertions about what has already been put in the map.
    pub fn getSubstitution(&self, x: &TNode) -> TNode {
        AssertArgument!(
            self.hasSubstitution(x),
            x,
            "element not in this substitution map"
        );
        TNode::from(&*self.d_substitutions.find(&Node::from(x)).unwrap().get())
    }

    /// Apply the substitutions to the node, optionally rewrite if a rewriter
    /// is passed.
    pub fn apply(&self, t: &TNode, r: Option<&Rewriter>) -> Node {
        // Setup the cache
        if self.d_cacheInvalidated.get() {
            self.d_substitutionCache.borrow_mut().clear();
            self.d_cacheInvalidated.set(false);
        }

        // Perform the substitution
        let mut result = {
            let mut cache = self.d_substitutionCache.borrow_mut();
            self.internalSubstitute(t, &mut cache)
        };

        if let Some(r) = r {
            let orig = result;
            result = r.rewrite(&TNode::from(&orig));
            Assert!(
                r.rewrite(&TNode::from(&result)) == result,
                "Non-idempotent rewrite: {} --> {} --> {}",
                orig.toString(),
                result.toString(),
                r.rewrite(&TNode::from(&result)).toString()
            );
        }

        result
    }

    pub fn begin(&self) -> crate::context::cdhashmap::iterator<Node, Node> {
        self.d_substitutions.begin()
    }

    pub fn empty(&self) -> bool {
        self.d_substitutions.empty()
    }
}
