//! Port of src/theory/datatypes/theory_datatypes_utils.{h,cpp}.
//!
//! Util functions for theory datatypes.
//!
//! eikon: the items of the namespace `theory::datatypes::utils`, which
//! src/theory/datatypes/mod.rs re-exports as `utils`, with those of
//! sygus_datatype_utils.rs. Of the overloads, `isTester(n, a)` keeps the
//! bare name and `isTester_node(n)` is the one that takes only the node;
//! `checkClash` without a path keeps it, and the one with a path is
//! `checkClash_path`. `datatypeOf` returns the `Rc` that holds the DType,
//! where cvc5 returns a reference. The `Trace` statements are not ported, as
//! the safe build has no tracing (docs/porting.md, "Safe mode decides the
//! scope").

use std::rc::Rc;

use crate::expr::dtype::DType;
use crate::expr::dtype_cons::DTypeConstructor;
use crate::expr::kind::Kind;
use crate::expr::node::Node;
use crate::expr::type_node::TypeNode;
use crate::{Assert, Unhandled};

/// Get the index^th selector of datatype constructor dc whose type is dtt. If
/// shareSel is true and dtt is a sygus datatype, this returns the shared
/// selector of dc.
pub fn getSelector(dtt: &TypeNode, dc: &DTypeConstructor, index: usize, shareSel: bool) -> Node {
    // A selector applied to a term built by another constructor has an
    // unspecified value, which a shared selector does not preserve. Hence we
    // only share the selectors of sygus datatypes, which are only applied to
    // terms built by the right constructor.
    if shareSel && dtt.getDType().isSygus() {
        dc.getSharedSelector(dtt, index)
    } else {
        dc.getSelector(index)
    }
}

/// Apply the indext^th selector of datatype constructor dc to term n. If
/// shareSel is true, we use the shared selector of dc.
pub fn applySelector(dc: &DTypeConstructor, index: usize, shareSel: bool, n: &Node) -> Node {
    let s = getSelector(&n.getType(None), dc, index, shareSel);
    n.getNodeManager().mkNode(Kind::APPLY_SELECTOR, (&s, n))
}

/// get instantiate cons
///
/// This returns the term C( sel^{C,1}( n ), ..., sel^{C,m}( n ) ),
/// where C is the index^{th} constructor of datatype dt.
pub fn getInstCons(n: &Node, dt: &DType, index: usize, shareSel: bool) -> Node {
    Assert!(index < dt.getNumConstructors());
    let mut children: Vec<Node> = Vec::new();
    let nm = n.getNodeManager();
    let tn = n.getType(None);
    for i in 0..dt.index(index).getNumArgs() {
        let nc = nm.mkNode(
            Kind::APPLY_SELECTOR,
            (&getSelector(&tn, &dt.index(index), i, shareSel), n),
        );
        children.push(nc);
    }
    let n_ic = mkApplyCons(&tn, dt, index, &children);
    Assert!(n_ic.getType(None) == tn);
    n_ic
}

/// Make the conclusion of ProofRule::DT_INST for premise prem and datatype
/// term t. This is (= prem (= t C(sel_1(t), ..., sel_n(t)))), where either:
/// - t is not a tuple and prem is the tester is_C(t), or
/// - t is a tuple, C is the tuple constructor and prem is true, since tuples
///   do not use testers.
///
/// Returns the null node if prem and t do not have one of these forms.
///
/// For example, if t is a term of a datatype with constructor
/// (cons (head Int) (tail List)), this returns, in SMT-LIB syntax:
///   (= ((_ is cons) t) (= t (cons (head t) (tail t))))
/// when prem is ((_ is cons) t). If t is a term of type (Tuple Int Bool), this
/// returns:
///   (= true (= t (tuple ((_ tuple.select 0) t) ((_ tuple.select 1) t))))
/// when prem is true.
///
/// Note that we do not use shared selectors for the selectors sel_i above.
pub fn mkDtInst(prem: &Node, t: &Node) -> Node {
    let tn = t.getType(None);
    if !tn.isDatatype() {
        return Node::null();
    }
    let index = if tn.isTuple() {
        // Tuples have a single constructor, and their premise is true.
        if !prem.isConst() || !prem.getType(None).isBoolean() || !*prem.getConst::<bool>() {
            return Node::null();
        }
        0
    } else {
        if prem.getKind() != Kind::APPLY_TESTER || prem[0] != *t {
            return Node::null();
        }
        indexOf(&prem.getOperator())
    };
    // Note that we set shared selectors to false. This rule will be
    // (unintentionally) unsuccessful when reconstructing proofs of inferences
    // that use shared selectors.
    let inst = getInstCons(t, &tn.getDType(), index, false);
    prem.eqNode(&t.eqNode(&inst))
}

/// Apply constructor, taking into account whether the datatype is parametric.
///
/// Return the index^th constructor of dt applied to children, where tn is the
/// datatype type for dt, instantiated if dt is parametric.
pub fn mkApplyCons(tn: &TypeNode, dt: &DType, index: usize, children: &[Node]) -> Node {
    Assert!(tn.isDatatype());
    Assert!(index < dt.getNumConstructors());
    Assert!(dt.index(index).getNumArgs() == children.len());
    let nm = tn.getNodeManager();
    let mut cchildren: Vec<Node> = Vec::new();
    cchildren.push(dt.index(index).getConstructor());
    cchildren.extend(children.iter().cloned());
    if dt.isParametric() {
        // add type ascription for ambiguous constructor types
        cchildren[0] = dt.index(index).getInstantiatedConstructor(tn);
    }
    nm.mkNode(Kind::APPLY_CONSTRUCTOR, &cchildren)
}

/// is tester
///
/// This method returns a value >=0 if n is a tester predicate. The return
/// value indicates the constructor index that the tester n is for. If this
/// method returns a value >=0, then it updates a to the argument that the
/// tester n applies to.
pub fn isTester(n: &Node, a: &mut Node) -> i32 {
    if n.getKind() == Kind::APPLY_TESTER {
        *a = Node::from(&n[0]);
        return indexOf(&n.getOperator()) as i32;
    }
    -1
}

/// is tester, same as above but does not update an argument
pub fn isTester_node(n: &Node) -> i32 {
    if n.getKind() == Kind::APPLY_TESTER {
        return indexOf(&n.getOperator()) as i32;
    }
    -1
}

/// Get the index of a constructor or tester in its datatype, or the
/// index of a selector or updater in its constructor.  (Zero is always the
/// first index.)
pub fn indexOf(n: &Node) -> usize {
    DType::indexOf(n)
}

/// Get the index of constructor corresponding to selector or updater.
/// (Zero is always the first index.)
pub fn cindexOf(n: &Node) -> usize {
    DType::cindexOf(n)
}

/// Get the datatype of n.
pub fn datatypeOf(n: &Node) -> Rc<DType> {
    let t = n.getType(None);
    match t.getKind() {
        Kind::CONSTRUCTOR_TYPE => t.index(t.getNumChildren() - 1).getDType(),
        Kind::SELECTOR_TYPE | Kind::TESTER_TYPE | Kind::UPDATER_TYPE => t.index(0).getDType(),
        _ => Unhandled!("arg must be a datatype constructor, selector, or tester"),
    }
}

/// make tester is-C( n ), where C is the i^{th} constructor of dt
pub fn mkTester(n: &Node, i: i32, dt: &DType) -> Node {
    n.getNodeManager()
        .mkNode(Kind::APPLY_TESTER, (&dt.index(i as usize).getTester(), n))
}

/// make tester split
///
/// Returns the formula (OR is-C1( n ) ... is-Ck( n ) ), where C1...Ck
/// are the constructors of n's type (dt).
pub fn mkSplit(n: &Node, dt: &DType) -> Node {
    let mut splits: Vec<Node> = Vec::new();
    for i in 0..dt.getNumConstructors() {
        let test = mkTester(n, i as i32, dt);
        splits.push(test);
    }
    let nm = n.getNodeManager();
    if splits.len() == 1 {
        splits[0].clone()
    } else {
        nm.mkNode(Kind::OR, &splits)
    }
}

/// returns true iff n is a constructor term with no datatype children
pub fn isNullaryApplyConstructor(n: &Node) -> bool {
    Assert!(n.getKind() == Kind::APPLY_CONSTRUCTOR);
    for nc in n {
        if nc.getType(None).isDatatype() {
            return false;
        }
    }
    true
}

/// returns true iff c is a constructor with no datatype children
pub fn isNullaryConstructor(c: &DTypeConstructor) -> bool {
    for j in 0..c.getNumArgs() {
        if c.index(j).getType().getRangeType().isDatatype() {
            return false;
        }
    }
    true
}

/// check clash
///
/// This method returns true if and only if n1 and n2 have a skeleton that has
/// conflicting constructors at some term position.
/// Examples of terms that clash are:
///   C( x, y ) and D( z )
///   C( D( x ), y ) and C( E( x ), y )
/// Examples of terms that do not clash are:
///   C( x, y ) and C( D( x ), y )
///   C( D( x ), y ) and C( x, E( z ) )
///   C( x, y ) and z
///
/// @param n1 The first term.
/// @param n2 The second term.
/// @param rew The set of entailed equalities.
/// @param checkNdtConst If true, we consider constants (of non-datatype type) to
/// be a conflict.
pub fn checkClash(n1: &Node, n2: &Node, rew: &mut Vec<Node>, checkNdtConst: Option<bool>) -> bool {
    let mut path: Vec<usize> = Vec::new();
    checkClash_path(n1, n2, rew, checkNdtConst.unwrap_or(true), &mut path)
}

/// Same as above, but tracks the path to the clashing equality.
/// In particular, path contains the child index to follow in n1 and n2 to
/// find a conflicting value, e.g.
///    C( x, D( y, z, 7 ) ) = C( w, D( 2, 3, 4) )
/// would return path = { 1, 2 }, referencing the conflicting equality 7=4.
pub fn checkClash_path(
    n1: &Node,
    n2: &Node,
    rew: &mut Vec<Node>,
    checkNdtConst: bool,
    path: &mut Vec<usize>,
) -> bool {
    if n1.getKind() == Kind::APPLY_CONSTRUCTOR && n2.getKind() == Kind::APPLY_CONSTRUCTOR {
        // cvc5 compares the operators, so a parametric constructor clashes
        // with its own ascription (docs/cvc5-changes.md, "A parametric
        // constructor clashes with its own ascription"). eikon compares the
        // constructors: both terms have the same type.
        if indexOf(&n1.getOperator()) != indexOf(&n2.getOperator()) {
            return true;
        }
        Assert!(n1.getNumChildren() == n2.getNumChildren());
        for i in 0..n1.getNumChildren() {
            if checkClash_path(
                &Node::from(&n1[i]),
                &Node::from(&n2[i]),
                rew,
                checkNdtConst,
                path,
            ) {
                path.push(i);
                return true;
            }
        }
    } else if n1 != n2 {
        // if checking equality between non-datatypes
        if checkNdtConst && n1.isConst() && n2.isConst() {
            return true;
        } else {
            let eq = n1.getNodeManager().mkNode(Kind::EQUAL, (n1, n2));
            rew.push(eq);
        }
    }
    false
}
