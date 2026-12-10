//! Port of src/theory/rewriter_attributes.h.
//!
//! Per-theory pre/post rewrite caches. A present null attribute means identity;
//! an absent attribute means that rewriting has not been cached.
//! eikon: const generic theory ids use TheoryId's u32 payload. Rust statics in
//! a generic impl are shared, so the lazy ids are indexed by (pre, theoryId).

use std::marker::PhantomData;
use std::sync::OnceLock;

use crate::Assert;
use crate::expr::attribute_internals::{AttrTag, AttrValue, Attribute};
use crate::expr::node::{Node, TNode};
use crate::theory::theory_id::THEORY_LAST;

pub struct RewriteCacheTag<const PRE: bool, const THEORY_ID: u32>;

impl<const PRE: bool, const THEORY_ID: u32> AttrTag<Node> for RewriteCacheTag<PRE, THEORY_ID> {
    fn getId() -> u64 {
        static s_ids: [OnceLock<u64>; THEORY_LAST.0 as usize * 2] =
            [const { OnceLock::new() }; THEORY_LAST.0 as usize * 2];
        *s_ids[THEORY_ID as usize * 2 + PRE as usize].get_or_init(Node::registerAttribute)
    }
}

pub type pre_rewrite<const THEORY_ID: u32> = Attribute<RewriteCacheTag<true, THEORY_ID>, Node>;
pub type post_rewrite<const THEORY_ID: u32> = Attribute<RewriteCacheTag<false, THEORY_ID>, Node>;

// cvc5 spells this class RewriteAttibute.
pub struct RewriteAttibute<const THEORY_ID: u32>(PhantomData<()>);

impl<const THEORY_ID: u32> RewriteAttibute<THEORY_ID> {
    pub fn getPreRewriteCache(node: &TNode) -> Node {
        let attr = pre_rewrite::<THEORY_ID>::new();
        if !node.hasAttribute(attr) {
            return Node::null();
        }
        let cache = node.getAttribute(attr);
        if cache.isNull() {
            Node::from(node)
        } else {
            cache
        }
    }
    pub fn setPreRewriteCache(node: &TNode, cache: &TNode) {
        Assert!(!cache.isNull());
        node.setAttribute(
            pre_rewrite::<THEORY_ID>::new(),
            if node == cache {
                Node::null()
            } else {
                Node::from(cache)
            },
        );
    }
    pub fn getPostRewriteCache(node: &TNode) -> Node {
        let attr = post_rewrite::<THEORY_ID>::new();
        if !node.hasAttribute(attr) {
            return Node::null();
        }
        let cache = node.getAttribute(attr);
        if cache.isNull() {
            Node::from(node)
        } else {
            cache
        }
    }
    pub fn setPostRewriteCache(node: &TNode, cache: &TNode) {
        Assert!(!cache.isNull());
        node.setAttribute(
            post_rewrite::<THEORY_ID>::new(),
            if node == cache {
                Node::null()
            } else {
                Node::from(cache)
            },
        );
    }
}
