//! Port of src/theory/quantifiers/sygus/sygus_invariance.{h,cpp}.
//!
//! Techniques for sygus invariance tests.
//!
//! eikon: `SygusInvarianceTest` is an abstract class, so it is a trait, with
//! its members in `SygusInvarianceTest_data`, which each test holds as its
//! field `base` (docs/porting.md, "Inheritance and virtual methods").
//!
//! Not yet ported: what reads a `SynthConjecture`'s example cache, the part
//! of `EquivSygusInvarianceTest` for an enumerator that has examples (its
//! `init` takes no conjecture, and its members `d_conj`, `d_enum` and
//! `d_exo` are left out, so that it is the test for an enumerator without
//! examples, as every enumerator is until `SynthConjecture` is ported), and
//! `NegContainsSygusInvarianceTest`, which the programming-by-examples
//! unification of strings uses.

use std::rc::Rc;

use crate::expr::node::{Node, TNode};
use crate::theory::quantifiers::sygus::term_database_sygus::TermDbSygus;
use crate::theory::rewriter::Rewriter;
use crate::util::hash::HashMap;
use crate::{AssertEqual, Kind};

/// SygusInvarianceTest
///
/// This class is the standard interface for term generalization
/// in SyGuS. Its interface is a single function is_invariant,
/// which is a virtual condition for SyGuS terms.
///
/// The common use case of invariance tests is when constructing
/// minimal explanations for refinement lemmas in the
/// counterexample-guided inductive synthesis (CEGIS) loop.
/// See sygus_explain.h for more details.
pub struct SygusInvarianceTest_data {
    /// The rewriter.
    pub d_rewriter: Rc<Rewriter>,
    /// result of the node that satisfies this invariant
    pub d_update_nvn: Node,
}

impl SygusInvarianceTest_data {
    pub fn new(r: Rc<Rewriter>) -> Self {
        SygusInvarianceTest_data {
            d_rewriter: r,
            d_update_nvn: Node::null(),
        }
    }
}

pub trait SygusInvarianceTest {
    /// eikon: the test's `base`, for the methods below.
    fn SygusInvarianceTest_data(&self) -> &SygusInvarianceTest_data;
    /// eikon: the test's `base`, mutably.
    fn SygusInvarianceTest_data_mut(&mut self) -> &mut SygusInvarianceTest_data;

    /// Is nvn invariant with respect to this test ?
    ///
    /// - nvn is the term to check whether it is invariant.
    /// - x is a variable such that the previous call to
    ///   is_invariant (if any) was with term nvn_prev, and
    ///   nvn is equal to nvn_prev with some subterm
    ///   position replaced by x. This is typically used
    ///   for debugging only.
    fn is_invariant(&mut self, tds: &TermDbSygus, nvn: &Node, x: &Node) -> bool {
        if self.invariant(tds, nvn, x) {
            self.SygusInvarianceTest_data_mut().d_update_nvn = nvn.clone();
            return true;
        }
        false
    }
    /// get updated term
    fn getUpdatedTerm(&self) -> Node {
        self.SygusInvarianceTest_data().d_update_nvn.clone()
    }
    /// set updated term
    fn setUpdatedTerm(&mut self, n: &Node) {
        self.SygusInvarianceTest_data_mut().d_update_nvn = n.clone();
    }

    /// check whether nvn[ x ] is invariant
    fn invariant(&mut self, tds: &TermDbSygus, nvn: &Node, x: &Node) -> bool;
}

/// EvalSygusInvarianceTest
///
/// This class tests whether a term evaluates via evaluation
/// operators in the deep embedding (Kind::DT_SYGUS_EVAL) to
/// a fixed term d_result.
///
/// For example, consider a SyGuS evaluation function eval
/// for a synthesis conjecture with arguments x and y.
/// Notice that the term t = (mult x y) is such that:
///   eval( t, 0, 1 ) ----> 0
/// This test is invariant on the content of the second
/// argument of t, noting that:
///   eval( (mult x _), 0, 1 ) ----> 0
/// as well, via a call to EvalSygusInvarianceTest::invariant.
///
/// Another example, t = ite( gt( x, y ), x, y ) is such that:
///   eval( t, 2, 3 ) ----> 3
/// This test is invariant on the second child of t, noting:
///   eval( ite( gt( x, y ), _, y ), 2, 3 ) ----> 3
pub struct EvalSygusInvarianceTest {
    base: SygusInvarianceTest_data,
    /// the formulas we are evaluating
    d_terms: Vec<Node>,
    /// the variable
    d_var: TNode,
    /// the result of the evaluation
    d_result: Node,
    /// the parent kind we are checking, undefined if size(d_terms) is 1.
    d_kind: Kind,
    /// whether we are conjunctive
    ///
    /// If this flag is true, then the evaluation tests:
    ///   eval( (and t1 ... tn), ... ) ---> d_result
    /// returns true iff all of the following hold:
    ///   eval( t1, ... ) ---> d_result
    ///   ...
    ///   eval( tn, ... ) ---> d_result
    /// Otherwise, it returns true iff one of these holds.
    d_is_conjunctive: bool,
}

impl EvalSygusInvarianceTest {
    pub fn new(r: Rc<Rewriter>) -> Self {
        EvalSygusInvarianceTest {
            base: SygusInvarianceTest_data::new(r),
            d_terms: Vec::new(),
            d_var: TNode::null(),
            d_result: Node::null(),
            d_kind: Kind::UNDEFINED_KIND,
            d_is_conjunctive: false,
        }
    }

    /// initialize this invariance test
    ///
    /// This sets d_terms/d_var/d_result, where we are checking whether:
    ///   <d_kind>(d_terms) { d_var -> n } ----> d_result.
    /// for terms n.
    pub fn init(&mut self, conj: &Node, var: &Node, res: &Node) {
        self.d_terms.clear();
        // simple miniscope
        if (conj.getKind() == Kind::AND || conj.getKind() == Kind::OR) && res.isConst() {
            for c in conj.begin() {
                self.d_terms.push(Node::from(c));
            }
            self.d_kind = conj.getKind();
            self.d_is_conjunctive = *res.getConst::<bool>() == (self.d_kind == Kind::AND);
        } else {
            self.d_terms.push(conj.clone());
            self.d_is_conjunctive = true;
        }
        self.d_var = TNode::from(var);
        self.d_result = res.clone();
    }
}

impl SygusInvarianceTest for EvalSygusInvarianceTest {
    fn SygusInvarianceTest_data(&self) -> &SygusInvarianceTest_data {
        &self.base
    }
    fn SygusInvarianceTest_data_mut(&mut self) -> &mut SygusInvarianceTest_data {
        &mut self.base
    }

    /// does d_terms{ d_var -> nvn } still rewrite to d_result?
    fn invariant(&mut self, tds: &TermDbSygus, nvn: &Node, _x: &Node) -> bool {
        let tnvn = TNode::from(nvn);
        let mut cache: HashMap<TNode, TNode> = HashMap::default();
        let mut keep: Vec<Node> = Vec::new();
        for c in &self.d_terms {
            let conj_subs = c.substitute(&self.d_var, &tnvn, Some(&mut cache));
            // Ensure ref counted for now since we are reusing the cache for
            // substitute in this loop
            keep.push(conj_subs.clone());
            let conj_subs_unfold = tds.rewriteNode(&conj_subs);
            if conj_subs_unfold != self.d_result {
                if self.d_is_conjunctive {
                    // ti /--> true  implies and( t1, ..., tn ) /--> true, where
                    // "/-->" is "does not evaluate to".
                    return false;
                }
            } else if !self.d_is_conjunctive {
                // ti --> true  implies or( t1, ..., tn ) --> true
                return true;
            }
        }
        self.d_is_conjunctive
    }
}

/// EquivSygusInvarianceTest
///
/// This class tests whether a builtin version of a
/// sygus term is equivalent up to rewriting to a RHS value bvr.
///
/// For example,
///
/// ite( t>0, 0, 0 ) + s*0 ----> 0
///
/// This test is invariant on the condition t>0 and s, since:
///
/// ite( _, 0, 0 ) + _*0 ----> 0
///
/// for any values of _.
///
/// It also manages the case where the rewriting is invariant
/// wrt a finite set of examples occurring in the conjecture.
/// (EX1) : For example if our input examples are:
/// (x,y,z) = (3,2,4), (5,2,6), (3,2,1)
/// On these examples, we have:
///
/// ite( x>y, z, 0) ---> 4,6,1
///
/// which is invariant on the second argument:
///
/// ite( x>y, z, _) ---> 4,6,1
///
/// For details, see Reynolds et al SYNT 2017.
pub struct EquivSygusInvarianceTest {
    base: SygusInvarianceTest_data,
    /// the RHS of the evaluation
    d_bvr: Node,
}

impl EquivSygusInvarianceTest {
    pub fn new(r: Rc<Rewriter>) -> Self {
        EquivSygusInvarianceTest {
            base: SygusInvarianceTest_data::new(r),
            d_bvr: Node::null(),
        }
    }

    /// initialize this invariance test
    /// tds is the term database for sygus, e is the enumerator, and bvr is
    /// the builtin term we are checking for equivalence with.
    ///
    /// eikon: without the conjecture (see the header).
    pub fn init(&mut self, _tds: &TermDbSygus, _e: &Node, bvr: &Node) {
        // compute the current examples
        self.d_bvr = bvr.clone();
    }
}

impl SygusInvarianceTest for EquivSygusInvarianceTest {
    fn SygusInvarianceTest_data(&self) -> &SygusInvarianceTest_data {
        &self.base
    }
    fn SygusInvarianceTest_data_mut(&mut self) -> &mut SygusInvarianceTest_data {
        &mut self.base
    }

    /// checks whether the analog of nvn still rewrites to d_bvr
    fn invariant(&mut self, tds: &TermDbSygus, nvn: &Node, x: &Node) -> bool {
        let tn = nvn.getType(None);
        let nbv = tds.sygusToBuiltin(nvn, &tn);
        let nbvr = self.base.d_rewriter.extendedRewrite(&nbv, None);
        let mut exc_arg = false;
        // equivalent / singular up to normalization
        if nbvr == self.d_bvr {
            // gives the same result : then the explanation for the child is
            // irrelevant
            exc_arg = true;
        } else if nbvr.isVar() {
            let xtn = x.getType(None);
            if xtn == tn {
                let bx = tds.sygusToBuiltin(x, &xtn);
                AssertEqual!(bx.getType(None), nbvr.getType(None));
                if nbvr == bx {
                    // rewrites to the variable : then the explanation of this
                    // is irrelevant as well
                    exc_arg = true;
                    self.d_bvr = nbvr;
                }
            }
        }
        // equivalent under examples
        // eikon: not yet ported (see the header)
        exc_arg
    }
}
