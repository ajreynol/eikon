//! eikon: no counterpart in cvc5, whose unit tests build grammars only
//! through the API (test/unit/api/cpp/api_grammar_black.cpp), which is not
//! ported yet. Grammars built with `SygusGrammar` as cvc5's parser builds
//! them, resolved to sygus datatypes and printed with
//! `Smt2Printer::sygusGrammarString`, against what cvc5's binary prints for
//! the same grammars with `-o raw-benchmark`; and the conversion of their
//! terms to builtin terms (`sygusToBuiltin`).

use eikon::expr::sygus_grammar::SygusGrammar;
use eikon::printer::smt2::smt2_printer::Smt2Printer;
use eikon::theory::datatypes::utils;
use eikon::{
    BitVector, BitVectorExtract, BitVectorZeroExtend, Kind, Node, NodeManager, Rational,
    SkolemFlags,
};

use crate::test_smt::TestSmt;

/// The grammar of
///
/// ```text
/// (synth-fun f ((x Int) (y Int)) Int
///   ((Start Int) (B Bool))
///   ((Start Int (x y 0 1 (+ Start Start) (ite B Start Start) (Constant Int)))
///    (B Bool ((<= Start Start) (and B B) (not B)))))
/// ```
fn liaGrammar(nm: &NodeManager) -> (SygusGrammar, Vec<Node>) {
    let int = nm.integerType();
    let x = NodeManager::mkBoundVar("x", &int);
    let y = NodeManager::mkBoundVar("y", &int);
    let start = NodeManager::mkBoundVar("Start", &int);
    let b = NodeManager::mkBoundVar("B", &nm.booleanType());
    let mut g = SygusGrammar::new(&[x.clone(), y.clone()], &[start.clone(), b.clone()]);
    let zero = nm.mkConstInt(&Rational::from(0));
    let one = nm.mkConstInt(&Rational::from(1));
    g.addRules(
        &start,
        &[
            x.clone(),
            y.clone(),
            zero,
            one,
            nm.mkNode(Kind::ADD, (&start, &start)),
            nm.mkNode(Kind::ITE, (&b, &start, &start)),
        ],
    );
    g.addAnyConstant(&start, &int);
    g.addRules(
        &b,
        &[
            nm.mkNode(Kind::LEQ, (&start, &start)),
            nm.mkNode(Kind::AND, (&b, &b)),
            nm.mkNode(Kind::NOT, &b),
        ],
    );
    (g, vec![x, y])
}

const LIA: &str = "((Start Int) (B Bool) )((Start Int (x y 0 1 (+ Start Start) \
                   (ite B Start Start) (Constant Int)))(B Bool ((<= Start Start) \
                   (and B B) (not B))))";

#[test]
fn grammar_lia() {
    let t = TestSmt::SetUp();
    let nm = &t.d_nodeManager;
    let (mut g, _) = liaGrammar(nm);
    assert!(g.hasRules());
    assert!(!g.isResolved());
    assert_eq!(g.toString(), LIA);
    // printing resolves a copy
    assert!(!g.isResolved());
    let tn = g.resolve(None);
    assert!(g.isResolved());
    assert!(tn.isSygusDatatype());
    assert_eq!(Smt2Printer::sygusGrammarString(&tn), LIA);
    // not a sygus datatype
    assert_eq!(Smt2Printer::sygusGrammarString(&nm.integerType()), "");
}

/// A grammar reconstructed from its datatype prints the same.
#[test]
fn grammar_from_datatype() {
    let t = TestSmt::SetUp();
    let nm = &t.d_nodeManager;
    let (mut g, vars) = liaGrammar(nm);
    let tn = g.resolve(None);
    let g2 = SygusGrammar::new_sdt(&vars, &tn);
    assert_eq!(g2.getNtSyms().len(), 2);
    assert_eq!(g2.getRulesFor(&g2.getNtSyms()[0]).len(), 7);
    assert_eq!(g2.toString(), LIA);
}

/// The grammar of
///
/// ```text
/// (synth-fun f ((x (_ BitVec 8)) (b Bool)) (_ BitVec 4)
///   ((S (_ BitVec 4)) (T (_ BitVec 8)))
///   ((S (_ BitVec 4) (((_ extract 3 0) T) (bvadd S S) #x1 (ite b S S)))
///    (T (_ BitVec 8) (x ((_ zero_extend 4) S) (Constant (_ BitVec 8))
///                     (Variable (_ BitVec 8))))))
/// ```
///
/// which has indexed operators, and a variable that `Variable` adds again.
#[test]
fn grammar_bv() {
    let t = TestSmt::SetUp();
    let nm = &t.d_nodeManager;
    let bv4 = nm.mkBitVectorType(4);
    let bv8 = nm.mkBitVectorType(8);
    let x = NodeManager::mkBoundVar("x", &bv8);
    let b = NodeManager::mkBoundVar("b", &nm.booleanType());
    let s = NodeManager::mkBoundVar("S", &bv4);
    let tt = NodeManager::mkBoundVar("T", &bv8);
    let mut g = SygusGrammar::new(&[x.clone(), b.clone()], &[s.clone(), tt.clone()]);
    let extract = nm.mkConst(&BitVectorExtract::new(3, 0));
    let zext = nm.mkConst(&BitVectorZeroExtend::new(4));
    g.addRules(
        &s,
        &[
            nm.mkNode(&extract, &tt),
            nm.mkNode(Kind::BITVECTOR_ADD, (&s, &s)),
            nm.mkConst(&BitVector::new(4, 1u32)),
            nm.mkNode(Kind::ITE, (&b, &s, &s)),
        ],
    );
    g.addRules(&tt, &[x.clone(), nm.mkNode(&zext, &s)]);
    g.addAnyConstant(&tt, &bv8);
    g.addAnyVariable(&tt);
    assert_eq!(g.getRulesFor(&tt).len(), 3);
    assert_eq!(
        g.toString(),
        "((S (_ BitVec 4)) (T (_ BitVec 8)) )((S (_ BitVec 4) (((_ extract 3 0) T) \
         (bvadd S S) #b0001 (ite b S S)))(T (_ BitVec 8) (x ((_ zero_extend 4) S) \
         (Constant (_ BitVec 8)))))"
    );
}

/// The grammar of
///
/// ```text
/// (find-synth :enum ((Start Int) (B Bool) (V (_ BitVec 4)))
///   ((Start Int ((+ x Start) (ite B Start Start) (Constant Int)))
///    (B Bool ((not B) (Constant Bool) (= V V)))
///    (V (_ BitVec 4) ((bvnot V) (Constant (_ BitVec 4))))))
/// ```
///
/// whose non-terminals have no rule that takes no argument (any constant
/// takes the constant), so that `DType::setSygus` adds a ground term of
/// each one's sort, with weight 0, after the rules.
#[test]
fn grammar_default_constant() {
    let t = TestSmt::SetUp();
    let nm = &t.d_nodeManager;
    let int = nm.integerType();
    let bool_ = nm.booleanType();
    let bv4 = nm.mkBitVectorType(4);
    let x = t
        .d_skolemManager()
        .mkDummySkolem("x", &int, Some(SkolemFlags::SKOLEM_EXACT_NAME));
    let start = NodeManager::mkBoundVar("Start", &int);
    let b = NodeManager::mkBoundVar("B", &bool_);
    let v = NodeManager::mkBoundVar("V", &bv4);
    let mut g = SygusGrammar::new(&[], &[start.clone(), b.clone(), v.clone()]);
    g.addRules(
        &start,
        &[
            nm.mkNode(Kind::ADD, (&x, &start)),
            nm.mkNode(Kind::ITE, (&b, &start, &start)),
        ],
    );
    g.addAnyConstant(&start, &int);
    g.addRules(&b, &[nm.mkNode(Kind::NOT, &b)]);
    g.addAnyConstant(&b, &bool_);
    g.addRules(&b, &[nm.mkNode(Kind::EQUAL, (&v, &v))]);
    g.addRules(&v, &[nm.mkNode(Kind::BITVECTOR_NOT, &v)]);
    g.addAnyConstant(&v, &bv4);
    assert_eq!(
        g.toString(),
        "((Start Int) (B Bool) (V (_ BitVec 4)) )((Start Int ((+ x Start) \
         (ite B Start Start) (Constant Int) 0))(B Bool ((not B) (Constant Bool) \
         (= V V) false))(V (_ BitVec 4) ((bvnot V) (Constant (_ BitVec 4)) \
         #b0000)))"
    );
    let tn = g.resolve(None);
    let dt = tn.getDType();
    assert_eq!(dt.getNumConstructors(), 4);
    let c = dt.index(3);
    assert_eq!(c.getName(), "Start_3_0");
    assert_eq!(c.getNumArgs(), 0);
    assert_eq!(c.getWeight(), 0);
    assert_eq!(c.getSygusOp(), nm.mkConstInt(&Rational::from(0)));
}

/// A term of the grammar, C_+(C_x, C_ite(C_<=(C_y, C_1), C_0, C_y)), is
/// (+ x (ite (<= y 1) 0 y)) as a builtin term; its size counts the weight
/// of each constructor, 1 for those with arguments and 0 for the others.
#[test]
fn sygus_to_builtin() {
    let t = TestSmt::SetUp();
    let nm = &t.d_nodeManager;
    let (mut g, vars) = liaGrammar(nm);
    let start = g.resolve(None);
    let dt = start.getDType();
    let boolNt = dt.index(5).getArgType(0);
    assert_eq!(boolNt.getDType().getName(), "B");
    let cons = |tn: &eikon::TypeNode, i: usize, args: &[Node]| -> Node {
        let mut children = vec![tn.getDType().index(i).getConstructor()];
        children.extend(args.iter().cloned());
        nm.mkNode(Kind::APPLY_CONSTRUCTOR, &children)
    };
    let cx = cons(&start, 0, &[]);
    let cy = cons(&start, 1, &[]);
    let c0 = cons(&start, 2, &[]);
    let c1 = cons(&start, 3, &[]);
    let leq = cons(&boolNt, 0, &[cy.clone(), c1]);
    let ite = cons(&start, 5, &[leq, c0, cy]);
    let term = cons(&start, 4, &[cx, ite]);
    let builtin = utils::sygusToBuiltin(&term, None);
    assert_eq!(builtin.toString(), "(+ x (ite (<= y 1) 0 y))");
    assert_eq!(builtin[0], vars[0]);
    assert_eq!(utils::sygusToBuiltin(&term, Some(true)), builtin);
    assert_eq!(utils::getSygusTermSize(&term), 3);

    // a variable of the sygus datatype is a fresh bound variable of its name
    let v =
        t.d_skolemManager()
            .mkDummySkolem("v", &start, Some(eikon::SkolemFlags::SKOLEM_EXACT_NAME));
    let bv = utils::sygusToBuiltin(&v, None);
    assert_eq!(bv.getKind(), Kind::BOUND_VARIABLE);
    assert_eq!(bv.toString(), "v");
    assert_eq!(bv.getType(None), nm.integerType());
    assert_eq!(utils::sygusToBuiltin(&v, None), bv);
    assert_eq!(utils::builtinVarToSygus(&bv), v);
}
