//! Port of test/unit/node/node_traversal_black.cpp.
//!
//! - cvc5's two fixtures, `TestNodeBlackNodeTraversalPostorder` and
//!   `TestNodeBlackNodeTraversalPreorder`, are the modules `postorder` and
//!   `preorder`.
//! - `std::copy(traversal.begin(), traversal.end(), ...)` makes the calls of
//!   a range-for, so it is a `collect` over `&traversal`.
//! - Not yet ported: `count_if_with_loop` and `stl_count_if` of each
//!   fixture, which call `isConst`, which needs expr/type_checker.

use std::rc::Rc;

use eikon::expr::node_traversal::{NodeDfsIterable, NodeDfsIterator, VisitOrder};
use eikon::{Kind, Node, TNode};

use crate::test_node::TestNode;

fn nodes(t: &TestNode) -> (Node, Node, Node) {
    let tb = t.d_nodeManager.mkConst(&true);
    let eb = t.d_nodeManager.mkConst(&false);
    let cnd = t.d_nodeManager.mkNode(Kind::XOR, (&tb, &eb));
    (tb, eb, cnd)
}

mod postorder {
    use super::*;

    #[test]
    fn preincrement_iteration() {
        let t = TestNode::SetUp();
        let (tb, eb, cnd) = nodes(&t);

        let traversal = NodeDfsIterable::new(&cnd, Some(VisitOrder::POSTORDER), None);
        let mut i: NodeDfsIterator = traversal.begin();
        let mut end: NodeDfsIterator = traversal.end();
        assert_eq!(*i.star(), tb);
        assert!(!i.eq(&mut end));
        i.inc();
        assert_eq!(*i.star(), eb);
        assert!(!i.eq(&mut end));
        i.inc();
        assert_eq!(*i.star(), cnd);
        assert!(!i.eq(&mut end));
        i.inc();
        assert!(i.eq(&mut end));
    }

    #[test]
    fn postincrement_iteration() {
        let t = TestNode::SetUp();
        let (tb, eb, cnd) = nodes(&t);

        let traversal = NodeDfsIterable::new(&cnd, Some(VisitOrder::POSTORDER), None);
        let mut i: NodeDfsIterator = traversal.begin();
        let mut end: NodeDfsIterator = traversal.end();
        assert_eq!(*i.inc_post().star(), tb);
        assert_eq!(*i.inc_post().star(), eb);
        assert_eq!(*i.inc_post().star(), cnd);
        assert!(i.eq(&mut end));
    }

    #[test]
    fn postorder_is_default() {
        let t = TestNode::SetUp();
        let (tb, _eb, cnd) = nodes(&t);

        let traversal = NodeDfsIterable::new(&cnd, None, None);
        let mut i: NodeDfsIterator = traversal.begin();
        let mut end: NodeDfsIterator = traversal.end();
        assert_eq!(*i.star(), tb);
        assert!(!i.eq(&mut end));
    }

    #[test]
    fn range_for_loop() {
        let t = TestNode::SetUp();
        let (_tb, _eb, cnd) = nodes(&t);

        let mut count = 0;
        for _i in NodeDfsIterable::new(&cnd, Some(VisitOrder::POSTORDER), None) {
            count += 1;
        }
        assert_eq!(count, 3);
    }

    #[test]
    fn stl_copy() {
        let t = TestNode::SetUp();
        let (tb, eb, cnd) = nodes(&t);
        let top = t.d_nodeManager.mkNode(Kind::XOR, (&cnd, &cnd));
        let expected: Vec<TNode> = vec![(&tb).into(), (&eb).into(), (&cnd).into(), (&top).into()];

        let traversal = NodeDfsIterable::new(&top, Some(VisitOrder::POSTORDER), None);

        let actual: Vec<TNode> = (&traversal).into_iter().collect();
        assert_eq!(actual, expected);
    }

    #[test]
    fn skip_if() {
        let t = TestNode::SetUp();
        let (_tb, _eb, cnd) = nodes(&t);
        let top = t.d_nodeManager.mkNode(Kind::XOR, (&cnd, &cnd));
        let expected: Vec<TNode> = vec![(&top).into()];

        let traversal = NodeDfsIterable::new(
            &top,
            Some(VisitOrder::POSTORDER),
            Some(Rc::new(|n: &TNode| *n == cnd)),
        );

        let actual: Vec<TNode> = (&traversal).into_iter().collect();
        assert_eq!(actual, expected);
    }

    #[test]
    fn skip_all() {
        let t = TestNode::SetUp();
        let (_tb, _eb, cnd) = nodes(&t);
        let top = t.d_nodeManager.mkNode(Kind::XOR, (&cnd, &cnd));
        let expected: Vec<TNode> = vec![];

        let traversal = NodeDfsIterable::new(
            &top,
            Some(VisitOrder::POSTORDER),
            Some(Rc::new(|_: &TNode| true)),
        );

        let actual: Vec<TNode> = (&traversal).into_iter().collect();
        assert_eq!(actual, expected);
    }
}

mod preorder {
    use super::*;

    #[test]
    fn preincrement_iteration() {
        let t = TestNode::SetUp();
        let (tb, eb, cnd) = nodes(&t);

        let traversal = NodeDfsIterable::new(&cnd, Some(VisitOrder::PREORDER), None);
        let mut i: NodeDfsIterator = traversal.begin();
        let mut end: NodeDfsIterator = traversal.end();
        assert_eq!(*i.star(), cnd);
        assert!(!i.eq(&mut end));
        i.inc();
        assert_eq!(*i.star(), tb);
        assert!(!i.eq(&mut end));
        i.inc();
        assert_eq!(*i.star(), eb);
        assert!(!i.eq(&mut end));
        i.inc();
        assert!(i.eq(&mut end));
    }

    #[test]
    fn postincrement_iteration() {
        let t = TestNode::SetUp();
        let (tb, eb, cnd) = nodes(&t);

        let traversal = NodeDfsIterable::new(&cnd, Some(VisitOrder::PREORDER), None);
        let mut i: NodeDfsIterator = traversal.begin();
        let mut end: NodeDfsIterator = traversal.end();
        assert_eq!(*i.inc_post().star(), cnd);
        assert_eq!(*i.inc_post().star(), tb);
        assert_eq!(*i.inc_post().star(), eb);
        assert!(i.eq(&mut end));
    }

    #[test]
    fn range_for_loop() {
        let t = TestNode::SetUp();
        let (_tb, _eb, cnd) = nodes(&t);

        let mut count = 0;
        for _i in NodeDfsIterable::new(&cnd, Some(VisitOrder::PREORDER), None) {
            count += 1;
        }
        assert_eq!(count, 3);
    }

    #[test]
    fn stl_copy() {
        let t = TestNode::SetUp();
        let (tb, eb, cnd) = nodes(&t);
        let top = t.d_nodeManager.mkNode(Kind::XOR, (&cnd, &cnd));
        let expected: Vec<TNode> = vec![(&top).into(), (&cnd).into(), (&tb).into(), (&eb).into()];

        let traversal = NodeDfsIterable::new(&top, Some(VisitOrder::PREORDER), None);

        let actual: Vec<TNode> = (&traversal).into_iter().collect();
        assert_eq!(actual, expected);
    }

    #[test]
    fn skip_if() {
        let t = TestNode::SetUp();
        let (tb, eb, cnd) = nodes(&t);
        let top = t.d_nodeManager.mkNode(Kind::XOR, (&cnd, &cnd));
        let expected: Vec<TNode> = vec![(&top).into(), (&cnd).into(), (&eb).into()];

        let traversal = NodeDfsIterable::new(
            &top,
            Some(VisitOrder::PREORDER),
            Some(Rc::new(|n: &TNode| *n == tb)),
        );

        let actual: Vec<TNode> = (&traversal).into_iter().collect();
        assert_eq!(actual, expected);
    }
}
