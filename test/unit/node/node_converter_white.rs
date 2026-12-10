//! Tests of the node-converter traversal and its builtin-rewriter clients.

use std::cell::Cell;

use eikon::expr::elim_shadow_converter::ElimShadowNodeConverter;
use eikon::expr::node_converter::{NodeConverter, NodeConverter_data};
use eikon::expr::subtype_elim_node_converter::SubtypeElimNodeConverter;
use eikon::theory::builtin::theory_builtin_rewriter::TheoryBuiltinRewriter;
use eikon::{Kind, Node, NodeManager, Rational, TypeNode};

struct Converter {
    base: NodeConverter_data,
    calls: Cell<usize>,
}
impl NodeConverter for Converter {
    fn NodeConverter_data(&self) -> &NodeConverter_data {
        &self.base
    }
    fn preConvert(&self, n: &Node) -> Node {
        if n.getKind() == Kind::NOT && n[0].getKind() == Kind::NOT {
            Node::from(&n[0][0])
        } else {
            n.clone()
        }
    }
    fn postConvert(&self, n: &Node) -> Node {
        self.calls.set(self.calls.get() + 1);
        n.clone()
    }
    fn postConvertType(&self, n: &TypeNode) -> TypeNode {
        self.calls.set(self.calls.get() + 1);
        n.clone()
    }
}

#[test]
fn cached_pre_post_and_type_conversion() {
    let nm = NodeManager::new();
    let c = Converter {
        base: NodeConverter_data::new(&nm, None),
        calls: Cell::new(0),
    };
    let x = NodeManager::mkBoundVar("x", &nm.booleanType());
    let n = x.notNode().notNode();
    assert_eq!(c.convert(&n, None), x);
    let calls = c.calls.get();
    assert_eq!(c.convert(&n, None), x);
    assert_eq!(c.calls.get(), calls);
    let ty = NodeManager::mkArrayType(&nm.booleanType(), &nm.integerType());
    assert_eq!(c.convertType(&ty), ty);
    let calls = c.calls.get();
    assert_eq!(c.convertType(&ty), ty);
    assert_eq!(c.calls.get(), calls);
    assert!(c.convert(&Node::null(), None).isNull());
    assert!(c.convertType(&TypeNode::null()).isNull());
}

#[test]
fn optional_idempotent_cache_policy() {
    struct NegateVariable {
        base: NodeConverter_data,
    }
    impl NodeConverter for NegateVariable {
        fn NodeConverter_data(&self) -> &NodeConverter_data {
            &self.base
        }
        fn postConvert(&self, n: &Node) -> Node {
            if n.isVar() { n.notNode() } else { n.clone() }
        }
    }
    let nm = NodeManager::new();
    let x = NodeManager::mkBoundVar("x", &nm.booleanType());
    let c = NegateVariable {
        base: NodeConverter_data::new(&nm, Some(true)),
    };
    let nx = c.convert(&x, None);
    assert_eq!(nx, x.notNode());
    assert_eq!(c.convert(&nx, None), nx);
    let c = NegateVariable {
        base: NodeConverter_data::new(&nm, Some(false)),
    };
    let nx = c.convert(&x, None);
    assert_eq!(c.convert(&nx, None), nx.notNode());
}

#[test]
fn subtype_elimination_and_skolems() {
    let nm = NodeManager::new();
    let c = SubtypeElimNodeConverter::new(&nm);
    let i = NodeManager::mkBoundVar("i", &nm.integerType());
    let real = nm.mkConstReal(&Rational::from(2));
    let n = nm.mkNode(Kind::ADD, (&i, &real));
    let converted = c.convert(&n, None);
    assert_eq!(
        converted,
        nm.mkNode(Kind::ADD, (nm.mkNode(Kind::TO_REAL, &i), &real))
    );
    let cast = nm.mkNode(Kind::TO_REAL, &real);
    assert_eq!(c.convert(&cast, None), real);
    let skolem = eikon::SkolemManager::mkPurifySkolem(&n);
    let skolemConverted = c.convert(&skolem, None);
    assert_eq!(
        skolemConverted,
        eikon::SkolemManager::mkPurifySkolem(&converted)
    );
}

#[test]
fn witnesses_and_shadowing() {
    let nm = NodeManager::new();
    let br = TheoryBuiltinRewriter::new(&nm);
    let x = NodeManager::mkBoundVar("x", &nm.booleanType());
    let bvl = nm.mkNode(Kind::BOUND_VAR_LIST, &x);
    let witness = nm.mkNode(Kind::WITNESS, (&bvl, &x));
    assert_eq!(br.rewriteWitness(&witness), nm.mkConst(&true));
    let witness = nm.mkNode(Kind::WITNESS, (&bvl, x.notNode()));
    assert_eq!(br.rewriteWitness(&witness), nm.mkConst(&false));
    let inner = nm.mkNode(Kind::FORALL, (&bvl, &x));
    let outer = nm.mkNode(Kind::FORALL, (&bvl, &inner));
    let converted = ElimShadowNodeConverter::eliminateShadow(&outer);
    assert_eq!(converted[0], outer[0]);
    assert_ne!(converted[1][0][0], *x);
    assert_eq!(converted[1][0][0], converted[1][1]);
    assert_eq!(ElimShadowNodeConverter::eliminateShadow(&outer), converted);
    let dup = nm.mkNode(
        Kind::LAMBDA,
        (nm.mkNode(Kind::BOUND_VAR_LIST, (&x, &x)), &x),
    );
    let converted = ElimShadowNodeConverter::eliminateShadow(&dup);
    assert_eq!(converted[0].getNumChildren(), 2);
    assert_ne!(converted[0][0], converted[0][1]);
    assert_eq!(converted[1], *x);
}
