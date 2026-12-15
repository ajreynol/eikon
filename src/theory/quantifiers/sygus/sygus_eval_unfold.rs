//! Port of src/theory/quantifiers/sygus/sygus_eval_unfold.{h,cpp}.
//!
//! sygus_eval_unfold
//!
//! eikon: `registerModelValue` takes its output vectors in the order of
//! cvc5's definition and of its caller, `terms, vals, exps`; the header
//! declares the same three vectors as `exps, terms, vals`. `SygusEvalUnfold`
//! points back to the `TermDbSygus` that owns it by a `Weak`
//! (docs/porting.md, "Mutual references"), and its members are in
//! `RefCell`s, so that its methods take `&self`. The `Trace` statements are
//! not ported.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::expr::node::{Node, TNode};
use crate::options::quantifiers_options::SygusEvalUnfoldMode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::datatypes::sygus_datatype_utils as dt_sygus_utils;
use crate::theory::datatypes::theory_datatypes_utils as dt_utils;
use crate::theory::quantifiers::sygus::sygus_invariance::EvalSygusInvarianceTest;
use crate::theory::quantifiers::sygus::term_database_sygus::TermDbSygus;
use crate::util::hash::HashSet;
use crate::{AlwaysAssert, Assert, AssertEqual, DebugUnhandled, Kind};

/// SygusEvalUnfold
///
/// This class implements techniques for eagerly unfolding sygus evaluation
/// functions. For example, given sygus datatype type corresponding to grammar:
///   A -> 0 | 1 | A+A
/// whose evaluation function is eval, this class adds lemmas that "eagerly
/// unfold" applications of eval based on the model values of evaluation heads
/// in refinement lemmas.
pub struct SygusEvalUnfold {
    base: EnvObj,
    /// sygus term database associated with this utility
    d_tds: Weak<TermDbSygus>,
    /// the set of evaluation terms we have already processed
    d_eval_processed: RefCell<HashSet<Node>>,
    /// map from evaluation heads to evaluation function applications
    d_evals: RefCell<BTreeMap<Node, Vec<Node>>>,
    /// Map from evaluation function applications to their arguments (minus the
    /// evaluation head). For example, eval(x,0,1) is mapped to { 0, 1 }.
    d_eval_args: RefCell<BTreeMap<Node, Vec<Vec<Node>>>>,
    /// For each (a,M(a)) pair, the number of terms in d_evals that we have
    /// added lemmas for
    d_node_mv_args_proc: RefCell<BTreeMap<Node, BTreeMap<Node, u32>>>,
    /// subterms map
    ///
    /// This maps anchor terms to the set of shared selector chains with
    /// them as an anchor, for example x may map to { x, x.1, x.2, x.1.1 }.
    d_subterms: RefCell<BTreeMap<Node, HashSet<Node>>>,
}

impl SygusEvalUnfold {
    pub fn new(env: &Rc<Env>, tds: Weak<TermDbSygus>) -> Self {
        SygusEvalUnfold {
            base: EnvObj::new(env),
            d_tds: tds,
            d_eval_processed: RefCell::new(HashSet::default()),
            d_evals: RefCell::new(BTreeMap::new()),
            d_eval_args: RefCell::new(BTreeMap::new()),
            d_node_mv_args_proc: RefCell::new(BTreeMap::new()),
            d_subterms: RefCell::new(BTreeMap::new()),
        }
    }

    fn tds(&self) -> Rc<TermDbSygus> {
        self.d_tds
            .upgrade()
            .expect("the sygus term database is gone")
    }

    /// register evaluation term
    ///
    /// This is called by TermDatabase, during standard effort calls when a term
    /// n is registered as an equivalence class in the master equality engine.
    /// If this term is of the form:
    ///   eval( a, t1, ..., tn )
    /// where a is a symbolic term of sygus datatype type (not a application of
    /// a constructor), then we remember that n is an evaluation function
    /// application for evaluation head a.
    pub fn registerEvalTerm(&self, n: &Node) {
        Assert!(
            self.base
                .options()
                .borrow()
                .quantifiers()
                .sygusEvalUnfoldMode
                != SygusEvalUnfoldMode::NONE
        );
        // is this a sygus evaluation function application?
        if n.getKind() != Kind::DT_SYGUS_EVAL {
            return;
        }
        if self.d_eval_processed.borrow().contains(n) {
            return;
        }
        self.d_eval_processed.borrow_mut().insert(n.clone());
        let n0 = Node::from(&n[0]);
        let tn = n0.getType(None);
        // since n[0] is an evaluation head, we know tn is a sygus datatype
        Assert!(tn.isDatatype());
        let dt = tn.getDType();
        Assert!(dt.isSygus());
        if n0.getKind() == Kind::APPLY_CONSTRUCTOR {
            // constructors should be unfolded and reduced already
            DebugUnhandled!();
            return;
        }
        // register this evaluation term with its head
        self.d_evals
            .borrow_mut()
            .entry(n0.clone())
            .or_default()
            .push(n.clone());
        let args: Vec<Node> = (1..n.getNumChildren()).map(|j| Node::from(&n[j])).collect();
        self.d_eval_args
            .borrow_mut()
            .entry(n0.clone())
            .or_default()
            .push(args);
        let a = TermDbSygus::getAnchor(&n0);
        self.d_subterms
            .borrow_mut()
            .entry(a)
            .or_default()
            .insert(n0);
    }

    /// register model value
    ///
    /// This notifies this class that the model value M(a) of an anchor term a
    /// is currently v. Assume in the following that the top symbol of v is
    /// some sygus datatype constructor C_op.
    ///
    /// If we have registered terms eval( a, T1 ), ..., eval( a, Tm ), then we
    /// ensure that for each i=1,...,m, a lemma of one of the two forms is
    /// generated:
    /// [A] a=v => eval( a, Ti ) = [[unfold( eval( v, Ti ) )]]
    /// [B] is-C_op(v) => eval(a, Ti ) = op(eval( a.1, Ti ), ..., eval( a.k, Ti )),
    /// where this corresponds to a "one step folding" of the sygus evaluation
    /// function, i.e. op is a builtin operator encoded by constructor C_op.
    ///
    /// We decide which kind of lemma to send ([A] or [B]) based on the symbol
    /// C_op and the mode of sygus-eval-unfold. By default, if op is an ITE, or
    /// if C_op is a Boolean operator, then we add [B].
    /// Otherwise, we add [A]. The intuition of why [B] is better than [A] for
    /// the former is that evaluation unfolding can lead to useful conflict
    /// analysis.
    ///
    /// For each lemma C => eval( a, T ) = T' we infer is necessary, we add C to
    /// exps, eval( a, T ) to terms, and T' to vals. The caller should send the
    /// corresponding lemma on the output channel.
    ///
    /// We do the above scheme *for each* selector chain (see d_subterms below)
    /// applied to a.
    pub fn registerModelValue(
        &self,
        a: &Node,
        v: &Node,
        terms: &mut Vec<Node>,
        vals: &mut Vec<Node>,
        exps: &mut Vec<Node>,
    ) {
        let subterms: Vec<Node> = match self.d_subterms.borrow().get(a) {
            None => return,
            Some(s) => s.iter().cloned().collect(),
        };
        let nm = self.base.nodeManager();
        let tds = self.tds();
        let sy_exp = tds.getExplain();
        let evalUnfoldMode = self
            .base
            .options()
            .borrow()
            .quantifiers()
            .sygusEvalUnfoldMode;
        for n in &subterms {
            let it: Vec<Vec<Node>> = match self.d_eval_args.borrow().get(n) {
                Some(args) if !args.is_empty() => args.clone(),
                _ => continue,
            };
            let at = TNode::from(a);
            let vt = TNode::from(v);
            let mut vn = n.substitute(&at, &vt, None);
            vn = self.base.rewrite(&vn);
            // it might be incorrectly applied
            if !vn.isConst() {
                continue;
            }
            let start = self
                .d_node_mv_args_proc
                .borrow_mut()
                .entry(n.clone())
                .or_default()
                .get(&vn)
                .copied()
                .unwrap_or(0);
            // get explanation in terms of testers
            let mut antec_exp: Vec<Node> = Vec::new();
            sy_exp.getExplanationForEquality(n, &vn, &mut antec_exp, None);
            // eikon: cvc5 reads `antec` nowhere; eikon builds it, as it makes
            // nodes (docs/cvc5-changes.md, "Code that nothing reaches").
            let _antec = if antec_exp.len() == 1 {
                antec_exp[0].clone()
            } else {
                nm.mkNode(Kind::AND, &antec_exp)
            };
            // Node antec = n.eqNode( vn );
            let tn = n.getType(None);
            // Check if the sygus type has any symbolic constructors. This will
            // impact how the unfolding is computed below.
            let sti = tds.getTypeInfo(&tn);
            let hasSymCons = sti.hasSubtermSymbolicCons();
            // n occurs as an evaluation head, thus it has sygus datatype type
            Assert!(tn.isDatatype());
            let dt = tn.getDType();
            Assert!(dt.isSygus());
            let curr_size = it.len() as u32;
            let bTerm = tds.sygusToBuiltin(&vn, &tn);
            // eikon: cvc5 collects the variables of the grammar in `vars` here
            // and reads them nowhere; left out (docs/cvc5-changes.md, "Code
            // that nothing reaches").
            // evaluation children
            let mut eval_children: Vec<Node> = vec![n.clone()];
            // for each evaluation
            for i in start..curr_size {
                let res;
                let expn;
                // should we unfold?
                let mut do_unfold = false;
                if evalUnfoldMode == SygusEvalUnfoldMode::SINGLE_BOOL {
                    let mut bTermUse = bTerm.clone();
                    if bTerm.getKind() == Kind::APPLY_UF {
                        // if the builtin term is non-beta-reduced application of
                        // lambda, we look at the body of the lambda.
                        let bTermOp = bTerm.getOperator();
                        if bTermOp.getKind() == Kind::LAMBDA {
                            bTermUse = Node::from(&bTermOp[0]);
                        }
                    }
                    if bTermUse.getKind() == Kind::ITE || bTermUse.getType(None).isBoolean() {
                        do_unfold = true;
                    }
                } else if evalUnfoldMode == SygusEvalUnfoldMode::SINGLE {
                    // do single step for all
                    do_unfold = true;
                }
                if do_unfold || hasSymCons {
                    // note that this is replicated for different values
                    let mut vtm: BTreeMap<Node, Node> = BTreeMap::new();
                    let mut exp: Vec<Node> = Vec::new();
                    vtm.insert(n.clone(), vn.clone());
                    eval_children.extend(it[i as usize].iter().cloned());
                    let eval_fun = nm.mkNode(Kind::DT_SYGUS_EVAL, &eval_children);
                    eval_children.truncate(1);
                    // If we explicitly asked to unfold, we use single step,
                    // otherwise we use multi step.
                    res = self.unfold(&eval_fun, &mut vtm, &mut exp, Some(true), Some(!do_unfold));
                    expn = if exp.len() == 1 {
                        exp[0].clone()
                    } else {
                        nm.mkNode(Kind::AND, &exp)
                    };
                } else {
                    let mut esit = EvalSygusInvarianceTest::new(self.base.env().getRewriter());
                    eval_children.extend(it[i as usize].iter().cloned());
                    let conj = nm.mkNode(Kind::DT_SYGUS_EVAL, &eval_children);
                    eval_children[0] = vn.clone();
                    let eval_fun = nm.mkNode(Kind::DT_SYGUS_EVAL, &eval_children);
                    res = tds.rewriteNode(&eval_fun);
                    esit.init(&conj, n, &res);
                    eval_children.truncate(1);
                    eval_children[0] = n.clone();

                    // evaluate with minimal explanation
                    let mut mexp: Vec<Node> = Vec::new();
                    sy_exp.getExplanationFor(n, &vn, &mut mexp, &mut esit, None);
                    Assert!(!mexp.is_empty());
                    expn = if mexp.len() == 1 {
                        mexp[0].clone()
                    } else {
                        nm.mkNode(Kind::AND, &mexp)
                    };
                }
                Assert!(!res.isNull());
                terms.push(self.d_evals.borrow()[n][i as usize].clone());
                vals.push(res);
                exps.push(expn);
            }
            self.d_node_mv_args_proc
                .borrow_mut()
                .entry(n.clone())
                .or_default()
                .insert(vn, curr_size);
        }
    }

    /// unfold
    ///
    /// This method is called when a sygus term d (typically a variable for a
    /// SyGuS enumerator) has a model value specified by the map vtm. The
    /// argument en is an application of kind DT_SYGUS_EVAL, i.e. eval( d, c1,
    /// ..., cm ). Typically, d is a shared selector chain, although it may also
    /// be a non-constant application of a constructor.
    ///
    /// If doRec is false, this method returns the one-step unfolding of this
    /// evaluation function application. An example of a one step unfolding is:
    ///    eval( C_+( d1, d2 ), t ) ---> +( eval( d1, t ), eval( d2, t ) )
    ///
    /// This function does this unfolding for a (possibly symbolic) evaluation
    /// head, where the argument "variable to model" vtm stores the model value
    /// of variables from this head. This allows us to track an explanation of
    /// the unfolding in the vector exp when track_exp is true.
    ///
    /// For example, if vtm[d] = C_+( C_x(), C_0() ) and track_exp is true,
    /// then this method applied to eval( d, t ) will return
    /// +( eval( d.0, t ), eval( d.1, t ) ), and is-C_+( d ) is added to exp.
    ///
    /// If the argument doRec is true, we do a multi-step unfolding instead of
    /// a single-step unfolding. For example, if vtm[d] = C_+( C_x(), C_0() ),
    /// then this method applied to eval(d,5) will return 5+0 = 0.
    ///
    /// Furthermore, notice that any-constant constructors are *never* expanded
    /// to their concrete model values. This means that the multi-step
    /// unfolding when vtm[d] = C_+( C_x(), any_constant(n) ), then this method
    /// applied to eval(d,5) will return 5 + d.2.1, where the latter term is a
    /// shared selector chain. In other words, this unfolding elaborates the
    /// connection between the builtin integer field d.2.1 of d and the builtin
    /// interpretation of this sygus term, for the given argument.
    ///
    /// eikon: `track_exp = true` and `doRec = false` are the defaults, `None`.
    pub fn unfold(
        &self,
        en: &Node,
        vtm: &mut BTreeMap<Node, Node>,
        exp: &mut Vec<Node>,
        track_exp: Option<bool>,
        doRec: Option<bool>,
    ) -> Node {
        let track_exp = track_exp.unwrap_or(true);
        let doRec = doRec.unwrap_or(false);
        if en.getKind() != Kind::DT_SYGUS_EVAL {
            Assert!(en.isConst());
            return en.clone();
        }
        let en0 = Node::from(&en[0]);
        let mut ev = en0.clone();
        if track_exp {
            let itv = vtm.get(&en0);
            Assert!(itv.is_some());
            if let Some(v) = itv {
                ev = v.clone();
            }
            AssertEqual!(en0.getType(None), ev.getType(None));
            Assert!(ev.isConst());
        }
        AlwaysAssert!(ev.getKind() == Kind::APPLY_CONSTRUCTOR);
        let args: Vec<Node> = (1..en.getNumChildren())
            .map(|i| Node::from(&en[i]))
            .collect();

        let headType = en0.getType(None);
        let nm = self.base.nodeManager();
        let dt = headType.getDType();
        let i = dt_utils::indexOf(&ev.getOperator());
        if track_exp {
            // explanation
            let ee = nm.mkNode(Kind::APPLY_TESTER, (&dt.index(i).getTester(), &en0));
            if !exp.contains(&ee) {
                exp.push(ee);
            }
        }
        // if we are a symbolic constructor, unfolding returns the subterm itself
        if dt.index(i).isSygusAnyConstant() {
            Assert!(dt.index(i).getNumArgs() == 1);
            // If the argument to evaluate is itself concrete, then we use its
            // argument; otherwise we return its selector.
            if en0.getKind() == Kind::APPLY_CONSTRUCTOR {
                return Node::from(&en0[0]);
            } else {
                let shareSel = self.base.options().borrow().datatypes().dtSharedSelectors;
                return nm.mkNode(
                    Kind::APPLY_SELECTOR,
                    (
                        &dt_utils::getSelector(&headType, &dt.index(i), 0, shareSel),
                        &en0,
                    ),
                );
            }
        }

        Assert!(!dt.isParametric());
        let mut pre: BTreeMap<i32, Node> = BTreeMap::new();
        let sharedSel = self.base.options().borrow().datatypes().dtSharedSelectors;
        for j in 0..dt.index(i).getNumArgs() {
            let mut cc: Vec<Node> = Vec::new();
            // get the j^th subfield of en
            let s = if en0.getKind() == Kind::APPLY_CONSTRUCTOR {
                // if it is a concrete constructor application, as an
                // optimization, just return the argument
                Node::from(&en0[j])
            } else {
                let sel = dt_utils::getSelector(&headType, &dt.index(i), j, sharedSel);
                nm.mkNode(Kind::APPLY_SELECTOR, (&sel, &en0))
            };
            cc.push(s.clone());
            if track_exp {
                // update vtm map
                vtm.insert(s.clone(), Node::from(&ev[j]));
            }
            cc.extend(args.iter().cloned());
            let mut argj = nm.mkNode(Kind::DT_SYGUS_EVAL, &cc);
            if doRec {
                // evaluate recursively
                argj = self.unfold(&argj, vtm, exp, Some(track_exp), Some(doRec));
            }
            pre.insert(j as i32, argj);
        }
        let mut ret = self.tds().mkGeneric_pre(&dt, i as i32, &pre, None);
        let sop = dt.index(i).getSygusOp();
        // apply the appropriate substitution to ret
        ret = dt_sygus_utils::applySygusArgs(&dt, &sop, &ret, &args);
        // rewrite
        ret = self.base.rewrite(&ret);
        ret
    }
}
