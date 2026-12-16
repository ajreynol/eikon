//! Port of src/theory/quantifiers/sygus/template_infer.{h,cpp}.
//!
//! Utility for inferring templates for invariant problems.
//!
//! eikon: `initialize` takes `&self`, with the maps in `RefCell`s. The
//! `Trace` statements, and the printing of the deterministic trace, are not
//! ported.
//!
//! Simplified, for expert options that safe mode fixes and cvc5 never sets:
//! `--sygus-inv-templ-when-sg` is false, so the templates are never used
//! for a conjecture with syntactic restrictions; `--sygus-auto-unfold` is
//! true, so the automatic deterministic unfolding is always tried.

use std::cell::RefCell;
use std::collections::BTreeMap;

use crate::expr::node::Node;
use crate::expr::node_manager::NodeManager;
use crate::options::SygusInvTemplMode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::quantifiers::sygus::embedding_converter::EmbeddingConverter;
use crate::theory::quantifiers::sygus::sygus_utils::SygusUtils;
use crate::theory::quantifiers::sygus::transition_inference::{DetTrace, TransitionInference};
use crate::theory::quantifiers::term_util::TermUtil;
use crate::{Assert, Kind};

/// This class infers templates for an invariant-to-synthesize based on the
/// template mode. It uses the transition inference to choose a template.
pub struct SygusTemplateInfer {
    base: EnvObj,
    /// The quantified formula we initialized with
    d_quant: RefCell<Node>,
    /// transition relation pre and post version per function to synthesize
    d_trans_pre: RefCell<BTreeMap<Node, Node>>,
    d_trans_post: RefCell<BTreeMap<Node, Node>>,
    /// the template for each function to synthesize
    d_templ: RefCell<BTreeMap<Node, Node>>,
    /// The template argument for each function to synthesize (occurs in
    /// exactly one position of its template)
    d_templ_arg: RefCell<BTreeMap<Node, Node>>,
    /// transition inference module
    d_ti: RefCell<TransitionInference>,
}

impl SygusTemplateInfer {
    pub fn new(env: &std::rc::Rc<Env>) -> Self {
        SygusTemplateInfer {
            base: EnvObj::new(env),
            d_quant: RefCell::new(Node::null()),
            d_trans_pre: RefCell::new(BTreeMap::new()),
            d_trans_post: RefCell::new(BTreeMap::new()),
            d_templ: RefCell::new(BTreeMap::new()),
            d_templ_arg: RefCell::new(BTreeMap::new()),
            d_ti: RefCell::new(TransitionInference::new(env)),
        }
    }

    /// Initialize this class for synthesis conjecture q. If applicable, the
    /// templates for functions-to-synthesize for q are accessible by the
    /// calls below afterwards.
    pub fn initialize(&self, q: &Node) {
        Assert!(self.d_quant.borrow().isNull());
        Assert!(q.getKind() == Kind::FORALL);
        *self.d_quant.borrow_mut() = q.clone();
        // We are processing without single invocation techniques, now check
        // if we should fix an invariant template (post-condition
        // strengthening or pre-condition weakening).
        let mut tmode = self.base.options().borrow().quantifiers().sygusInvTemplMode;
        if tmode != SygusInvTemplMode::NONE {
            // currently only works for single predicate synthesis
            if q[0].getNumChildren() > 1 || !q[0][0].getType(None).isPredicate() {
                tmode = SygusInvTemplMode::NONE;
            } else if EmbeddingConverter::hasSyntaxRestrictions(q) {
                // only use invariant templates if no syntactic restrictions
                tmode = SygusInvTemplMode::NONE;
            }
        }

        if tmode == SygusInvTemplMode::NONE {
            // not processing invariant templates
            return;
        }

        let qq = if q[1].getKind() == Kind::NOT && q[1][0].getKind() == Kind::FORALL {
            Node::from(&q[1][0][1])
        } else {
            TermUtil::simpleNegate(&q[1])
        };
        if qq.isConst() {
            // trivial, do not use transition inference
            return;
        }

        // if we are doing invariant templates, then construct the template
        let mut ti = self.d_ti.borrow_mut();
        ti.process(&qq, Some(&Node::from(&q[0][0])));
        let prog = ti.getFunction();
        if !ti.isComplete() {
            // the invariant could not be inferred
            return;
        }
        Assert!(prog == q[0][0]);
        let nm = self.base.nodeManager();
        // map the program back via non-single invocation map
        let mut prog_templ_vars: Vec<Node> = Vec::new();
        ti.getVariables(&mut prog_templ_vars);
        let pre = ti.getPreCondition();
        let post = ti.getPostCondition();
        self.d_trans_pre
            .borrow_mut()
            .insert(prog.clone(), pre.clone());
        self.d_trans_post
            .borrow_mut()
            .insert(prog.clone(), post.clone());

        // construct template argument
        let mut atn = prog.getType(None);
        if atn.isFunction() {
            atn = atn.getRangeType();
        }
        let templ_arg = NodeManager::mkDummySkolem("I", &atn, None);
        self.d_templ_arg
            .borrow_mut()
            .insert(prog.clone(), templ_arg.clone());

        // construct template
        let mut templ = Node::null();
        if ti.isComplete() {
            // auto-unfold
            let mut dt = DetTrace::default();
            let init_dt = ti.initializeTrace(&mut dt, None);
            if init_dt.0 == 0 {
                let mut counter: u32 = 0;
                let mut status: u32 = 0;
                while counter < 100 && status == 0 {
                    status = ti.incrementTrace(&mut dt, None).0;
                    counter += 1;
                }
                if status == 1 {
                    // we have a trivial invariant
                    templ = ti.constructFormulaTrace(&dt);
                    // this should be unnecessary
                    templ = nm.mkNode(Kind::AND, vec![templ, templ_arg.clone()]);
                }
            }
        }
        if templ.isNull() {
            if tmode == SygusInvTemplMode::PRE {
                templ = nm.mkNode(Kind::OR, vec![pre, templ_arg.clone()]);
            } else {
                Assert!(tmode == SygusInvTemplMode::POST);
                templ = nm.mkNode(Kind::AND, vec![post, templ_arg.clone()]);
            }
        }
        Assert!(!templ.isNull());

        // get the variables
        let sfvl = SygusUtils::getOrMkSygusArgumentList(&prog);
        if !sfvl.isNull() {
            let prog_vars: Vec<Node> = sfvl.begin().map(Node::from).collect();
            // subsitute the template arguments
            Assert!(prog_templ_vars.len() == prog_vars.len());
            templ = templ.substitute_iter(&prog_templ_vars, &prog_vars, None);
        }
        self.d_templ.borrow_mut().insert(prog, templ);
    }

    /// Get template for program prog. This returns a term of the form t[x]
    /// where x is the template argument (see below)
    pub fn getTemplate(&self, prog: &Node) -> Node {
        self.d_templ
            .borrow()
            .get(prog)
            .cloned()
            .unwrap_or_else(Node::null)
    }

    /// Get the template argument for program prog. This is a variable which
    /// indicates the position of the function/predicate to synthesize.
    pub fn getTemplateArg(&self, prog: &Node) -> Node {
        self.d_templ_arg
            .borrow()
            .get(prog)
            .cloned()
            .unwrap_or_else(Node::null)
    }
}
