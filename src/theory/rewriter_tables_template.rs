// Port of src/theory/rewriter_tables_template.h. Filled by mkrewriter.py.

impl<'a> Rewriter<'a> {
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
    pub fn new(nm: &NodeManager) -> Self {
        Self {
            d_nm: nm.this(), d_theoryRewriters: [None; THEORY_LAST.0 as usize],
            d_nullTr: Vec::new(),
            #[cfg(feature = "assertions")]
            d_rewriteStack: RefCell::default(),
        }
    }
}
