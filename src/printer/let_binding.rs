//! Port of src/printer/let_binding.{h,cpp}.
//!
//! A let binding.
//!
//! eikon: the internal context lives in an `Rc` (docs/porting.md,
//! "Context-dependent state"). The methods that cvc5 does not mark `const`
//! take `&mut self`, although the context-dependent members change through
//! shared references.

use std::rc::Rc;

use crate::context::cdhashmap::CDHashMap;
use crate::context::cdhashset::CDHashSet;
use crate::context::cdlist::CDList;
use crate::context::context::Context;
use crate::expr::kind::Kind;
use crate::expr::metakind::metakind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::expr::skolem_manager::SkolemManager;
use crate::include::cvc5::cvc5_skolem_id::SkolemId;
use crate::util::hash::HashMap;
use crate::{Assert, stream};

type NodeList = CDList<Node>;
type NodeIdMap = CDHashMap<Node, u32>;

/// A flexible let binding class. This class provides functionalities for
/// printing letified terms. A simple use case is the following for Node n
/// and LetBinding lbind:
/// ```text
///   std::vector<Node> letList;
///   lbind.letify(n, letList);
/// ```
/// Now, letList contains a list of subterms of n that should be letified
/// based on the threshold value passed to this class where a value n>0
/// indicates that terms with n or more occurrences should be letified.
///
/// The above is equivalent to:
/// ```text
///   std::vector<Node> letList;
///   lbind.pushScope();
///   lbind.process(n);
///   lbind.letify(letList);
/// ```
/// In fact, multiple terms can be passed to calls to process, in which case
/// the counting is cumulative.
///
/// All quantified formulas are treated as black boxes. This class can be
/// used to letify terms with quantifiers, where multiple calls to pushScope /
/// popScope can be used. In particular, consider:
/// ```text
///   std::vector<Node> letList1;
///   lbind.letify(n1, letList1);
///   std::vector<Node> letList2;
///   lbind.letify(n2, letList2);
///   ...
///   lbind.popScope();
///   lbind.popScope();
/// ```
/// In a typical use case, n2 is the body of a quantified formula that is a
/// subterm of n1. We have that letList2 is the list of subterms of n2 that
/// should be letified, assuming that we have already have let definitions
/// given by letList1.
///
/// Internally, a let binding is a list and a map that can be printed as a
/// let expression. In particular, the list d_letList is ordered such that
/// d_letList[i] does not contain subterm d_letList[j] for j>i.
/// It is intended that d_letList contains only unique nodes. Each node
/// in d_letList is mapped to a unique identifier in d_letMap.
///
/// Notice that this class will *not* use introduced let symbols when
/// converting the bodies of quantified formulas. Consider the formula:
/// (let ((Q (forall ((x Int)) (= x (+ a a))))) (and (= (+ a a) (+ a a)) Q Q))
/// where "let" above is from the user. When this is letified by this class,
/// note that (+ a a) occurs as a subterm of Q, however it is not seen until
/// after we have seen Q twice, since we traverse in reverse topological
/// order. Since we do not traverse underneath quantified formulas, this means
/// that Q may be marked as a term-to-letify before (+ a a), which leads to
/// violation of the above invariant concerning containment. Thus, when
/// converting, if a let symbol is introduced for (+ a a), we will not replace
/// the occurrence of (+ a a) within Q. Instead, the user of this class is
/// responsible for letifying the bodies of quantified formulas
/// independently.
pub struct LetBinding {
    /// The prefix
    d_prefix: String,
    /// The dag threshold
    d_thresh: u32,
    /// Traverse binders?
    d_traverseBinders: bool,
    /// Traverse skolems?
    d_traverseSkolems: bool,
    /// An internal context
    d_context: Rc<Context>,
    /// Visit list
    d_visitList: NodeList,
    /// Count
    d_count: NodeIdMap,
    /// The let list
    d_letList: NodeList,
    /// The definitions, as given by addDefinition
    d_defs: HashMap<Node, Node>,
    /// The defined symbols that have been added to the let list
    d_defsListed: CDHashSet<Node>,

    // protected:
    /// The let map
    pub(crate) d_letMap: NodeIdMap,
}

impl LetBinding {
    /// @param prefix The prefix to use for introduced variables
    /// @param thresh The threshold to use, that is, the number of times a
    /// term must appear before being letified.
    /// @param traverseBinders Whether we should traverse binders, that is, if
    /// this flag is true, we consider terms beneath binders as targets for
    /// letificiation.
    /// @param traverseSkolems Whether we should traverse skolems, that is, if
    /// this flag is true, we consider terms in skolem indices as targets for
    /// letificiation.
    pub fn new(
        prefix: &str,
        thresh: Option<u32>,
        traverseBinders: Option<bool>,
        traverseSkolems: Option<bool>,
    ) -> LetBinding {
        let d_context = Context::new();
        LetBinding {
            d_prefix: prefix.to_string(),
            d_thresh: thresh.unwrap_or(2),
            d_traverseBinders: traverseBinders.unwrap_or(false),
            d_traverseSkolems: traverseSkolems.unwrap_or(false),
            d_visitList: NodeList::new(&d_context, None, None),
            d_count: NodeIdMap::new(&d_context),
            d_letList: NodeList::new(&d_context, None, None),
            d_defs: HashMap::default(),
            d_defsListed: CDHashSet::new(&d_context),
            d_letMap: NodeIdMap::new(&d_context),
            d_context,
        }
    }

    /// Get threshold
    pub fn getThreshold(&self) -> u32 {
        self.d_thresh
    }

    /// This updates this let binding to consider the counts for node n.
    pub fn process(&mut self, n: &Node) {
        if n.isNull() || self.d_thresh == 0 {
            // value of 0 means do not introduce let
            return;
        }
        // update the count of occurrences
        self.updateCounts(n);
    }

    /// This pushes a scope, computes the letification for n, adds the (new)
    /// terms that must be letified in this context to letList.
    ///
    /// Notice that this method does not traverse inside of closures.
    ///
    /// @param n The node to letify
    /// @param letList The list of terms that should be letified within n.
    /// This list is ordered in such a way that letList[i] does not contain
    /// subterm letList[j] for j>i.
    pub fn letify(&mut self, n: &Node, letList: &mut Vec<Node>) {
        // first, push the context
        self.pushScope();
        // process the node
        self.process(n);
        // now, letify
        self.letify_list(letList);
    }

    /// Same as above, without a node to letify.
    pub fn letify_list(&mut self, letList: &mut Vec<Node>) {
        let prevSize = self.d_letList.size();
        // populate the d_letList and d_letMap
        self.convertCountToLet();
        // add the new entries to the letList
        for n in self.d_letList.begin().advance(prevSize) {
            letList.push((*n).clone());
        }
    }

    /// Push scope
    pub fn pushScope(&mut self) {
        self.d_context.push();
    }

    /// Pop scope for n, reverts the state change of the above method
    pub fn popScope(&mut self) {
        self.d_context.pop();
    }

    /// @return the identifier for node n, or 0 if it does not have one.
    pub fn getId(&self, n: &Node) -> u32 {
        match self.d_letMap.find(n) {
            None => 0,
            Some(it) => *it.get(),
        }
    }

    /// Get prefix.
    pub fn getPrefix(&self) -> &str {
        &self.d_prefix
    }

    /// Convert n based on the state of the let binding. This replaces all
    /// letified subterms of n with a fresh variable whose name prefix is the
    /// given one.
    ///
    /// @param n The node to conver
    /// @param letTop Whether we letify n itself
    /// @return the converted node.
    pub fn convert(&self, n: &Node, letTop: Option<bool>) -> Node {
        let letTop = letTop.unwrap_or(true);
        if self.d_letMap.empty() {
            return n.clone();
        }
        let nm = n.getNodeManager();
        let mut visited: HashMap<TNode, Node> = HashMap::default();
        let mut visit: Vec<TNode> = Vec::new();
        let mut cur: TNode;
        visit.push(TNode::from(n));
        loop {
            cur = visit.pop().expect("visit is not empty");
            // eikon: whether cur is visited, and if so whether its result is
            // null, so that `visited` is not borrowed below.
            let it: Option<bool> = visited.get(&cur).map(|r| r.isNull());
            match it {
                None => {
                    let id = self.getId(&Node::from(&cur));
                    // do not letify id 0, or n itself if letTop is false
                    if id > 0 && (cur != **n || letTop) {
                        // make the let variable
                        let mut ss = crate::base::ostream::stringstream::new();
                        stream!(&mut ss, self.d_prefix, id);
                        visited.insert(
                            cur.clone(),
                            NodeManager::mkBoundVar(&ss.str(), &cur.getType(None)),
                        );
                    } else if cur.isClosure() {
                        // do not convert beneath quantifiers
                        visited.insert(cur.clone(), Node::from(&cur));
                    } else {
                        visited.insert(cur.clone(), Node::null());
                        visit.push(cur.clone());
                        visit.extend(cur.begin().cloned());
                    }
                }
                Some(true) => {
                    let mut ret = Node::from(&cur);
                    let mut childChanged = false;
                    let mut children: Vec<Node> = Vec::new();
                    if cur.getMetaKind() == metakind::PARAMETERIZED {
                        children.push(cur.getOperator());
                    }
                    for cn in cur.begin() {
                        let it = visited.get(cn);
                        Assert!(it.is_some());
                        let it = it.expect("visited");
                        Assert!(!it.isNull());
                        childChanged = childChanged || **it != *cn;
                        children.push(it.clone());
                    }
                    if childChanged {
                        ret = nm.mkNode(cur.getKind(), &children);
                    }
                    visited.insert(cur.clone(), ret);
                }
                Some(false) => {}
            }
            if visit.is_empty() {
                break;
            }
        }
        Assert!(visited.contains_key(&TNode::from(n)));
        Assert!(!visited[&TNode::from(n)].isNull());
        visited[&TNode::from(n)].clone()
    }

    /// Add definition, which indicates that the leaf sym is defined as body.
    /// When sym is encountered while processing terms, body is processed as
    /// a dependency of sym, similar to the definitions of skolems. Moreover,
    /// sym is always added to the let list, after the terms its body depends
    /// on and before the terms that contain it, although it is not assigned
    /// an identifier and hence is printed as itself. This allows the caller
    /// to print a definition for sym when it is encountered in the let list,
    /// which can use the let binding for printing body.
    ///
    /// This must be called before any term containing sym is processed.
    pub fn addDefinition(&mut self, sym: &Node, body: &Node) {
        Assert!(sym.getNumChildren() == 0);
        Assert!(self.d_count.find(sym).is_none());
        self.d_defs.insert(sym.clone(), body.clone());
    }

    /// Get the definition of sym, as added by addDefinition, or null if none
    /// exists.
    pub fn getDefinition(&self, sym: &Node) -> Node {
        match self.d_defs.get(sym) {
            None => Node::null(),
            Some(it) => it.clone(),
        }
    }

    // private:

    /// Compute the count of sub nodes in n, store in d_count. Additionally,
    /// store each node in the domain of d_count in an order in d_visitList
    /// such that d_visitList[i] does not contain sub d_visitList[j] for j>i.
    fn updateCounts(&mut self, n: &Node) {
        let mut visit: Vec<Node> = vec![n.clone()];
        let mut cur: TNode;
        loop {
            cur = TNode::from(visit.last().expect("visit is not empty"));
            let curNode = Node::from(&cur);
            let it = self.d_count.find(&curNode);
            let isSkolem = self.d_traverseSkolems && cur.getKind() == Kind::SKOLEM;
            let itd = self.d_defs.get(&curNode).cloned();
            let isDef = itd.is_some();
            // do not traverse beneath quantifiers if d_traverseBinders is
            // false.
            if (!isSkolem && !isDef && cur.getNumChildren() == 0)
                || cur.getKind() == Kind::BOUND_VAR_LIST
                || (!self.d_traverseBinders && cur.isClosure())
            {
                visit.pop();
                if visit.is_empty() {
                    break;
                }
                continue;
            }
            match it {
                None => {
                    self.d_count.index(&curNode).set(&0);
                    if let Some(itd) = itd {
                        // the body of a defined symbol is a dependency
                        visit.push(itd);
                    } else if isSkolem {
                        Self::pushSkolemDefinition(&cur, &mut visit);
                    } else {
                        if cur.hasOperator() {
                            let op = cur.getOperator();
                            if self.d_traverseSkolems && op.getKind() == Kind::SKOLEM {
                                // Skolems in operator position are never
                                // letified, since they are printed inline. We
                                // traverse their definition only.
                                Self::pushSkolemDefinition(&op, &mut visit);
                            } else {
                                visit.push(op);
                            }
                        }
                        visit.extend(cur.begin().map(Node::from));
                    }
                }
                Some(it) => {
                    let count = *it.get();
                    if count == 0 {
                        self.d_visitList.push_back(&curNode);
                    }
                    self.d_count.index(&curNode).set(&(count + 1));
                    visit.pop();
                }
            }
            if visit.is_empty() {
                break;
            }
        }
    }

    /// Push the terms in the definition of skolem k (its skolem indices) to
    /// visit, if k is a skolem function.
    fn pushSkolemDefinition(k: &TNode, visit: &mut Vec<Node>) {
        let mut skid = SkolemId::INTERNAL;
        let mut cacheVal = Node::null();
        if SkolemManager::isSkolemFunction_id(k, &mut skid, &mut cacheVal) && !cacheVal.isNull() {
            if cacheVal.getKind() == Kind::SEXPR {
                visit.extend(cacheVal.begin().map(Node::from));
            } else {
                visit.push(cacheVal);
            }
        }
    }

    /// Convert a count to a let binding.
    fn convertCountToLet(&mut self) {
        Assert!(self.d_thresh > 0);
        // Assign ids for those whose d_count is >= d_thresh, traverse in
        // d_visitList in order so that deeper nodes are assigned lower
        // identifiers, which ensures the let list can be printed.
        for n in self.d_visitList.begin() {
            let n: &Node = &n;
            if self.d_defs.contains_key(n) {
                // defined symbols are always added to the let list, without
                // an id
                if self.d_defsListed.insert(n) {
                    self.d_letList.push_back(n);
                }
                continue;
            }
            if self.d_letMap.find(n).is_some() {
                // already letified, perhaps at a lower context
                continue;
            }
            let itc = self.d_count.find(n);
            Assert!(itc.is_some());
            let count = *itc.expect("counted").get();
            if count >= self.d_thresh {
                self.d_letList.push_back(n);
                // start with id 1
                let id = self.d_letMap.size() + 1;
                self.d_letMap.index(n).set(&(id as u32));
            }
        }
    }
}
