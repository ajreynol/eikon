//! Port of src/expr/node_converter.{h,cpp}.
//!
//! Generic term/type conversion, with pre/post callbacks and persistent caches.
//! The virtual class follows the trait/data convention of docs/porting.md.
//! Cache borrows end before callbacks, reconstruction or dropping old values,
//! so recursive conversions cannot hold a RefCell borrow across a callback.
//! Trace output is omitted, as in the safe build.

use std::cell::RefCell;
use std::rc::Rc;

use crate::expr::metakind::metakind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_builder::NodeBuilder;
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::util::hash::HashMap;
use crate::{AlwaysAssert, Assert};

pub struct NodeConverter_data {
    pub d_nm: Rc<NodeManager>,
    d_preCache: RefCell<HashMap<Node, Node>>,
    d_cache: RefCell<HashMap<Node, Node>>,
    d_preTCache: RefCell<HashMap<TypeNode, TypeNode>>,
    d_tcache: RefCell<HashMap<TypeNode, TypeNode>>,
    d_forceIdem: bool,
}

impl NodeConverter_data {
    pub fn new(nm: &NodeManager, forceIdem: Option<bool>) -> Self {
        Self {
            d_nm: nm.this(),
            d_preCache: RefCell::default(),
            d_cache: RefCell::default(),
            d_preTCache: RefCell::default(),
            d_tcache: RefCell::default(),
            d_forceIdem: forceIdem.unwrap_or(true),
        }
    }
}

impl Drop for NodeConverter_data {
    fn drop(&mut self) {
        // C++ members die in reverse order; hash-entry order is not shared.
        self.d_tcache.get_mut().clear();
        self.d_preTCache.get_mut().clear();
        self.d_cache.get_mut().clear();
        self.d_preCache.get_mut().clear();
    }
}

pub trait NodeConverter {
    fn NodeConverter_data(&self) -> &NodeConverter_data;

    fn convert(&self, n: &Node, preserveTypes: Option<bool>) -> Node {
        if n.isNull() {
            return n.clone();
        }
        let preserveTypes = preserveTypes.unwrap_or(true);
        let data = self.NodeConverter_data();
        let mut visit = vec![TNode::from(n)];
        while let Some(cur) = visit.pop() {
            let cached = data.d_cache.borrow().get(&Node::from(&cur)).cloned();
            if cached.is_none() {
                data.d_cache
                    .borrow_mut()
                    .insert(Node::from(&cur), Node::null());
                Assert!(!data.d_preCache.borrow().contains_key(&Node::from(&cur)));
                let mut curp = self.preConvert(&Node::from(&cur));
                if *curp == cur {
                    curp = Node::null();
                }
                data.d_preCache
                    .borrow_mut()
                    .insert(Node::from(&cur), curp.clone());
                if !curp.isNull() {
                    AlwaysAssert!(
                        !preserveTypes || cur.getType(None).isComparableTo(&curp.getType(None)),
                        "Pre-converting changes type"
                    );
                    visit.push(cur);
                    visit.push(TNode::from(&curp));
                } else if !self.shouldTraverse(&Node::from(&cur)) {
                    self.addToCache(&cur, &cur);
                } else {
                    visit.push(cur.clone());
                    if cur.getMetaKind() == metakind::PARAMETERIZED {
                        visit.push(TNode::from(&cur.getOperator()));
                    }
                    visit.extend(cur.begin().cloned());
                }
            } else if cached.is_some_and(|n| n.isNull()) {
                let pre = data.d_preCache.borrow()[&Node::from(&cur)].clone();
                if !pre.isNull() {
                    let ret = data.d_cache.borrow()[&pre].clone();
                    self.addToCache(&cur, &ret);
                } else {
                    let mut ret = Node::from(&cur);
                    let mut childChanged = false;
                    let mut children = Vec::new();
                    if ret.getMetaKind() == metakind::PARAMETERIZED {
                        let op = ret.getOperator();
                        let child = data.d_cache.borrow()[&op].clone();
                        Assert!(!child.isNull());
                        childChanged = childChanged || op != child;
                        children.push(child);
                    }
                    for cn in &ret {
                        let child = data.d_cache.borrow()[&Node::from(cn)].clone();
                        Assert!(!child.isNull());
                        childChanged = childChanged || *cn != *child;
                        children.push(child);
                    }
                    if preserveTypes {
                        if childChanged {
                            ret = data.d_nm.mkNode(ret.getKind(), &children);
                        }
                        let cret = self.postConvert(&ret);
                        if !cret.isNull() && ret != cret {
                            AlwaysAssert!(
                                cret.getType(None).isComparableTo(&ret.getType(None)),
                                "Converting changes type"
                            );
                            ret = cret;
                        }
                    } else {
                        let cret =
                            self.postConvertUntyped(&Node::from(&cur), &children, childChanged);
                        if !cret.isNull() {
                            ret = cret;
                        }
                    }
                    self.addToCache(&cur, &ret);
                }
            }
        }
        let ret = data.d_cache.borrow()[n].clone();
        Assert!(!ret.isNull());
        ret
    }

    fn convertType(&self, tn: &TypeNode) -> TypeNode {
        if tn.isNull() {
            return tn.clone();
        }
        let data = self.NodeConverter_data();
        let mut visit = vec![tn.clone()];
        while let Some(cur) = visit.pop() {
            let cached = data.d_tcache.borrow().get(&cur).cloned();
            if cached.is_none() {
                data.d_tcache
                    .borrow_mut()
                    .insert(cur.clone(), TypeNode::null());
                Assert!(!data.d_preTCache.borrow().contains_key(&cur));
                let mut curp = self.preConvertType(&cur);
                if curp == cur {
                    curp = TypeNode::null();
                }
                data.d_preTCache
                    .borrow_mut()
                    .insert(cur.clone(), curp.clone());
                if !curp.isNull() {
                    visit.push(cur);
                    visit.push(curp);
                } else if cur.getNumChildren() == 0 {
                    let ret = self.postConvertType(&cur);
                    self.addToTypeCache(&cur, &ret);
                } else {
                    visit.push(cur.clone());
                    visit.extend(cur.begin());
                }
            } else if cached.is_some_and(|n| n.isNull()) {
                let pre = data.d_preTCache.borrow()[&cur].clone();
                if !pre.isNull() {
                    let ret = data.d_tcache.borrow()[&pre].clone();
                    self.addToTypeCache(&cur, &ret);
                } else {
                    let mut nb = NodeBuilder::new(&data.d_nm, Some(cur.getKind()));
                    Assert!(cur.getMetaKind() != metakind::PARAMETERIZED);
                    for child in &cur {
                        let c = data.d_tcache.borrow()[&child].clone();
                        Assert!(!c.isNull());
                        let _ = &mut nb << &c;
                    }
                    let mut ret = nb.constructTypeNode();
                    let cret = self.postConvertType(&ret);
                    if !cret.isNull() {
                        ret = cret;
                    }
                    self.addToTypeCache(&cur, &ret);
                }
            }
        }
        let ret = data.d_tcache.borrow()[tn].clone();
        Assert!(!ret.isNull());
        ret
    }

    fn addToCache(&self, cur: &TNode, ret: &TNode) {
        let data = self.NodeConverter_data();
        let old = data
            .d_cache
            .borrow_mut()
            .insert(Node::from(cur), Node::from(ret));
        drop(old);
        if data.d_forceIdem {
            let old = data
                .d_cache
                .borrow_mut()
                .insert(Node::from(ret), Node::from(ret));
            drop(old);
        }
    }
    fn addToTypeCache(&self, cur: &TypeNode, ret: &TypeNode) {
        let data = self.NodeConverter_data();
        let old = data.d_tcache.borrow_mut().insert(cur.clone(), ret.clone());
        drop(old);
        if data.d_forceIdem {
            let old = data.d_tcache.borrow_mut().insert(ret.clone(), ret.clone());
            drop(old);
        }
    }
    fn preConvert(&self, n: &Node) -> Node {
        n.clone()
    }
    fn postConvert(&self, n: &Node) -> Node {
        n.clone()
    }
    fn postConvertUntyped(&self, orig: &Node, _terms: &[Node], _termsChanged: bool) -> Node {
        orig.clone()
    }
    fn preConvertType(&self, tn: &TypeNode) -> TypeNode {
        tn.clone()
    }
    fn postConvertType(&self, tn: &TypeNode) -> TypeNode {
        tn.clone()
    }
    fn shouldTraverse(&self, _n: &Node) -> bool {
        true
    }
}
