// Port of src/theory/rewriter_tables_template.h. Filled by mkrewriter.py.

impl Rewriter {
    fn getPreRewriteCache(&self, theoryId: TheoryId, node: &TNode) -> Node {
        match theoryId {
${pre_rewrite_get_cache}
            _ => Unreachable!(),
        }
    }
    fn getPostRewriteCache(&self, theoryId: TheoryId, node: &TNode) -> Node {
        match theoryId {
${post_rewrite_get_cache}
            _ => Unreachable!(),
        }
    }
    fn setPreRewriteCache(&self, theoryId: TheoryId, node: &TNode, cache: &TNode) {
        match theoryId {
${pre_rewrite_set_cache}
            _ => Unreachable!(),
        }
    }
    fn setPostRewriteCache(&self, theoryId: TheoryId, node: &TNode, cache: &TNode) {
        match theoryId {
${post_rewrite_set_cache}
            _ => Unreachable!(),
        }
    }
    /// eikon: returned behind the `Rc` that owns it, so that `this` can give
    /// others a `Weak` to it.
    pub fn new(nm: &NodeManager) -> Rc<Self> {
        Rc::new_cyclic(|this| Self {
            d_self: this.clone(),
            d_nm: nm.this(),
            d_theoryRewriters: RefCell::new([const { None }; THEORY_LAST.0 as usize]),
            d_resourceManager: RefCell::default(),
            d_tpg: RefCell::default(),
            d_tpgNodes: RefCell::default(),
            #[cfg(feature = "assertions")]
            d_rewriteStack: RefCell::default(),
        })
    }
}
