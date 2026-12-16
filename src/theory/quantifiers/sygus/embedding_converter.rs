//! Port of src/theory/quantifiers/sygus/embedding_converter.{h,cpp}.
//!
//! Utility for converting to a deep embedding for conjectures in sygus
//!
//! eikon: the parent conjecture, which owns this converter, is a `Weak`
//! (docs/porting.md, "Mutual references"). What `process` changes is in
//! `RefCell`s and `Cell`s, so that it takes `&self`. cvc5's two overloads of
//! `process` are `process` and `process_ebvl`. The `Trace` statements are not
//! ported.
//!
//! The constants collected from the conjecture are kept in hash sets, whose
//! order becomes the order of the grammar's rules; eikon's order is that of
//! its own hash sets (docs/porting.md, "Hash tables iterate in their own
//! order").
//!
//! Left out: in the first `process`, the lookup of a template for each
//! function to synthesize, which only asserts that its argument exists
//! (the second `process` looks it up again and uses it).

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::base::ostream::endl;
use crate::base::pointer::Pointer;
use crate::expr::metakind::metakind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::options::SygusGrammarConsMode;
use crate::options::base_options::OutputTag;
use crate::printer::smt2::smt2_printer::Smt2Printer;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::stream;
use crate::theory::datatypes::sygus_datatype_utils as datatypes_utils;
use crate::theory::quantifiers::sygus::sygus_grammar_cons::SygusGrammarCons;
use crate::theory::quantifiers::sygus::sygus_grammar_norm::SygusGrammarNorm;
use crate::theory::quantifiers::sygus::sygus_utils::SygusUtils;
use crate::theory::quantifiers::sygus::synth_conjecture::SynthConjecture;
use crate::theory::quantifiers::sygus::term_database_sygus::TermDbSygus;
use crate::util::hash::{HashMap, HashSet};
use crate::{Assert, Kind, Warning};

/// Utility for converting a SyGuS conjecture to its deep embedding. This
/// is the first step in the SyGuS solver, which converts the conjecture
/// into a form that can be processed by the core SyGuS solver.
pub struct EmbeddingConverter {
    base: EnvObj,
    /// The sygus term database we are using
    d_tds: Rc<TermDbSygus>,
    /// parent conjecture
    ///
    /// This stores the search space for each function to synthesize.
    d_parent: Weak<SynthConjecture>,
    /// mapping from synth fun variables to deep embedding variables
    d_synth_fun_vars: RefCell<BTreeMap<Node, Node>>,
    /// is the syntax restricted?
    d_is_syntax_restricted: Cell<bool>,
}

impl EmbeddingConverter {
    pub fn new(env: &Rc<Env>, tds: &Rc<TermDbSygus>, p: &Weak<SynthConjecture>) -> Self {
        EmbeddingConverter {
            base: EnvObj::new(env),
            d_tds: Rc::clone(tds),
            d_parent: p.clone(),
            d_synth_fun_vars: RefCell::new(BTreeMap::new()),
            d_is_syntax_restricted: Cell::new(false),
        }
    }

    /// Returns true iff there are syntax restrictions on the
    /// functions-to-synthesize of sygus conjecture q.
    pub fn hasSyntaxRestrictions(q: &Node) -> bool {
        Assert!(q.getKind() == Kind::FORALL);
        for f in q[0].begin() {
            let tn = SygusUtils::getSygusType(&Node::from(f));
            if tn.isDatatype() && tn.getDType().isSygus() {
                return true;
            }
        }
        false
    }

    /// collect terms
    ///
    /// This collects the constants in n, adding them to consts.
    fn collectTerms(&self, n: &Node, consts: &mut BTreeMap<TypeNode, HashSet<Node>>) {
        let nm = self.base.nodeManager();
        let mut visited: HashSet<TNode> = HashSet::default();
        let mut visit: Vec<TNode> = vec![TNode::from(n)];
        while let Some(cur) = visit.pop() {
            if visited.insert(cur.clone()) {
                // is this a constant?
                if cur.isConst() {
                    let tn = cur.getType(None);
                    let mut c = Node::from(&cur);
                    if tn.isRealOrInt() {
                        let r = c.getConst::<crate::util::rational::Rational>().abs();
                        c = NodeManager::mkConstRealOrInt_type(&tn, &r);
                    }
                    consts.entry(tn.clone()).or_default().insert(c.clone());
                    if tn.isInteger() {
                        let r = c.getConst::<crate::util::rational::Rational>().abs();
                        c = nm.mkConstReal(&r);
                        let rtype = nm.realType();
                        consts.entry(rtype).or_default().insert(c);
                    }
                }
                // recurse
                for child in cur.begin() {
                    visit.push(child.clone());
                }
            }
        }
    }

    /// process
    ///
    /// This converts node q based on its deep embedding
    /// (Section 4 of Reynolds et al CAV 2015).
    /// The syntactic restrictions are associated with
    /// the functions-to-synthesize using the attribute
    /// SygusSynthGrammarAttribute.
    /// The arguments templates and template_args
    /// indicate templates for the function to synthesize,
    /// in particular the solution for the i^th function
    /// to synthesis must be of the form
    ///   templates[i]{ templates_arg[i] -> t }
    /// for some t if !templates[i].isNull().
    ///
    /// This returns null if we failed to construct a grammar for one of the
    /// functions-to-synthesize in q, which can occur e.g. if no ground values
    /// can be generated for one of the types of q.
    pub fn process(
        &self,
        q: &Node,
        templates: &BTreeMap<Node, Node>,
        templates_arg: &BTreeMap<Node, Node>,
    ) -> Node {
        // convert to deep embedding and finalize single invocation here
        // now, construct the grammar
        let mut extra_cons: BTreeMap<TypeNode, HashSet<Node>> = BTreeMap::new();
        let (addConstGrammar, grammarConsMode) = {
            let opts = self.base.options();
            let opts = opts.borrow();
            (
                opts.quantifiers().sygusAddConstGrammar,
                opts.quantifiers().sygusGrammarConsMode,
            )
        };
        if addConstGrammar && grammarConsMode == SygusGrammarConsMode::SIMPLE {
            self.collectTerms(&Node::from(&q[1]), &mut extra_cons);
        }

        let mut ebvl: Vec<Node> = Vec::new();
        for i in 0..q[0].getNumChildren() {
            let sf = Node::from(&q[0][i]);
            // if non-null, v encodes the syntactic restrictions (via an
            // inductive datatype) on sf from the input.
            let mut preGrammarType = SygusUtils::getSygusType(&sf);
            if preGrammarType.isNull() {
                // otherwise, the grammar is the default for the range of the
                // function
                preGrammarType = sf.getType(None);
                if preGrammarType.isFunction() {
                    preGrammarType = preGrammarType.getRangeType();
                }
            }

            // the actual sygus datatype we will use (normalized below)
            let tn: TypeNode;
            let sfvl: Node;
            if preGrammarType.isDatatype() && preGrammarType.getDType().isSygus() {
                sfvl = preGrammarType.getDType().getSygusVarList();
                // normalize type, if user-provided
                let mut sygus_norm = SygusGrammarNorm::new(&self.base.env(), &self.d_tds);
                tn = sygus_norm.normalizeSygusType(&preGrammarType, &sfvl);
            } else {
                sfvl = SygusUtils::getOrMkSygusArgumentList(&sf);
                // check which arguments are irrelevant
                let mut arg_irrelevant: HashSet<u32> = HashSet::default();
                self.d_parent
                    .get()
                    .getProcess()
                    .getIrrelevantArgs(&sf, &mut arg_irrelevant);
                let mut trules: Vec<Node> = Vec::new();
                // add the variables from the free variable list that we did
                // not infer were irrelevant.
                for j in 0..sfvl.getNumChildren() {
                    if !arg_irrelevant.contains(&(j as u32)) {
                        trules.push(Node::from(&sfvl[j]));
                    }
                }
                // add the constants computed avove
                for c in extra_cons.values() {
                    trules.extend(c.iter().cloned());
                }
                tn = SygusGrammarCons::mkDefaultSygusType_trules(
                    &self.base.env(),
                    &preGrammarType,
                    &sfvl,
                    &trules,
                );
                // this can happen only in very rare cases, e.g. where we are
                // asking to generate a grammar for arrays and no ground values
                // exist and array constants cannot be used
                if !tn.isWellFounded() {
                    Warning!(
                        "Warning: Failed to construct grammar for ",
                        &preGrammarType,
                        " since no ground values can be generated for that type.",
                        endl
                    );
                    return Node::null();
                }
            }
            // Ensure the expanded definition forms are set. This is done after
            // normalization above.
            datatypes_utils::computeExpandedDefinitionForms(&self.base.env(), &tn);
            // print the grammar
            if self.base.isOutputOn(OutputTag::SYGUS_GRAMMAR) {
                let out = self.base.output(OutputTag::SYGUS_GRAMMAR);
                stream!(
                    &mut *out.borrow_mut(),
                    "(sygus-grammar ",
                    &sf,
                    " ",
                    Smt2Printer::sygusGrammarString(&tn),
                    ")",
                    endl
                );
            }
            // sfvl may be null for constant synthesis functions

            // eikon: the template lookup is left out (see the header).

            // ev is the first-order variable corresponding to this synth fun
            let ev = NodeManager::mkBoundVar(&format!("f{}", sf.getName()), &tn);
            ebvl.push(ev);
        }
        self.process_ebvl(q, templates, templates_arg, &ebvl)
    }

    /// Same as above, but we have already determined that the set of
    /// first-order datatype variables that will quantify the deep
    /// embedding conjecture are the vector ebvl.
    pub fn process_ebvl(
        &self,
        q: &Node,
        templates: &BTreeMap<Node, Node>,
        templates_arg: &BTreeMap<Node, Node>,
        ebvl: &[Node],
    ) -> Node {
        Assert!(q[0].getNumChildren() == ebvl.len());
        Assert!(self.d_synth_fun_vars.borrow().is_empty());

        let nm = self.base.nodeManager();

        let mut qchildren: Vec<Node> = Vec::new();
        let mut qbody_subs = Node::from(&q[1]);
        for i in 0..q[0].getNumChildren() {
            let sf = Node::from(&q[0][i]);
            self.d_synth_fun_vars
                .borrow_mut()
                .insert(sf.clone(), ebvl[i].clone());
            let sfvl = SygusUtils::getOrMkSygusArgumentList(&sf);
            let tn = ebvl[i].getType(None);
            // check if there is a template
            if let Some(templ) = templates.get(&sf) {
                let mut templ = templ.clone();
                let templ_arg = templates_arg.get(&sf);
                Assert!(templ_arg.is_some());
                let templ_arg = TNode::from(templ_arg.expect("a template argument"));
                Assert!(!templ_arg.isNull());
                // if there is a template for this argument, make a sygus type
                // on top of it
                // otherwise, apply it as a preprocessing pass
                let mut schildren: Vec<Node> = Vec::new();
                let mut largs: Vec<Node> = Vec::new();
                for j in 0..sfvl.getNumChildren() {
                    schildren.push(Node::from(&sfvl[j]));
                    largs.push(NodeManager::mkBoundVar_type(&sfvl[j].getType(None)));
                }
                let mut subsfn_children: Vec<Node> = vec![sf.clone()];
                subsfn_children.extend(schildren.iter().cloned());
                let subsfn = nm.mkNode(Kind::APPLY_UF, &subsfn_children);
                let subsf = TNode::from(&subsfn);
                templ = templ.substitute(&templ_arg, &subsf, None);
                // substitute lambda arguments
                templ = templ.substitute_iter(&schildren, &largs, None);
                let subsn = nm.mkNode(
                    Kind::LAMBDA,
                    vec![nm.mkNode(Kind::BOUND_VAR_LIST, &largs), templ],
                );
                let var = TNode::from(&sf);
                let subs = TNode::from(&subsn);
                qbody_subs = qbody_subs.substitute(&var, &subs, None);
            }
            self.d_tds.registerSygusType(&tn);
            Assert!(tn.isDatatype());
            let dt = tn.getDType();
            Assert!(dt.isSygus());
            if !dt.getSygusAllowAll() {
                self.d_is_syntax_restricted.set(true);
            }
        }
        qchildren.push(nm.mkNode(Kind::BOUND_VAR_LIST, ebvl.to_vec()));
        if qbody_subs != q[1] {
            qbody_subs = self.base.rewrite(&qbody_subs);
        }
        qchildren.push(self.convertToEmbedding(&qbody_subs));
        if q.getNumChildren() == 3 {
            qchildren.push(Node::from(&q[2]));
        }
        nm.mkNode(Kind::FORALL, &qchildren)
    }

    /// Is the syntax restricted?
    pub fn isSyntaxRestricted(&self) -> bool {
        self.d_is_syntax_restricted.get()
    }

    /// Convert node n based on deep embedding, see Section 4 of Reynolds et
    /// al CAV 2015.
    ///
    /// This returns the result of converting n to its deep embedding based on
    /// the mapping from functions to datatype variables, stored in
    /// d_synth_fun_vars. This method should be called only after calling
    /// process above.
    pub fn convertToEmbedding(&self, n: &Node) -> Node {
        let nm = self.base.nodeManager();
        let synth_fun_vars = self.d_synth_fun_vars.borrow();
        let mut visited: HashMap<TNode, Node> = HashMap::default();
        let mut visit: Vec<TNode> = vec![TNode::from(n)];
        while let Some(cur) = visit.pop() {
            match visited.get(&cur) {
                None => {
                    visited.insert(cur.clone(), Node::null());
                    visit.push(cur.clone());
                    for c in cur.begin() {
                        visit.push(c.clone());
                    }
                }
                Some(v) if v.isNull() => {
                    let mut ret = Node::from(&cur);
                    let ret_k = cur.getKind();
                    let mut op = Node::null();
                    let mut childChanged = false;
                    let mut children: Vec<Node> = Vec::new();
                    // get the potential operator
                    if cur.getNumChildren() > 0 {
                        if cur.getKind() == Kind::APPLY_UF {
                            op = cur.getOperator();
                        }
                    } else {
                        op = Node::from(&cur);
                    }
                    // is the operator a synth function?
                    let mut makeEvalFun = false;
                    if !op.isNull()
                        && let Some(ev) = synth_fun_vars.get(&op)
                    {
                        children.push(ev.clone());
                        makeEvalFun = true;
                    }
                    if !makeEvalFun {
                        // otherwise, we apply the previous operator
                        if cur.getMetaKind() == metakind::PARAMETERIZED {
                            children.push(cur.getOperator());
                        }
                    }
                    for i in 0..cur.getNumChildren() {
                        let cv = visited.get(&cur[i]);
                        Assert!(cv.is_some());
                        let cv = cv.expect("a visited child").clone();
                        Assert!(!cv.isNull());
                        childChanged = childChanged || cur[i] != cv;
                        children.push(cv);
                    }
                    if makeEvalFun {
                        if !cur.getType(None).isFunction() {
                            // will make into an application of an evaluation
                            // function
                            ret = nm.mkNode(Kind::DT_SYGUS_EVAL, &children);
                        } else {
                            Assert!(children.len() == 1);
                            let ef = children[0].clone();
                            // Otherwise, we are using the function-to-synthesize
                            // itself in a higher-order setting. We must return
                            // the lambda term:
                            //   lambda x1...xn. (DT_SYGUS_EVAL ef x1 ... xn)
                            // where ef is the first order variable for the
                            // function-to-synthesize.
                            let ti = self.d_tds.getTypeInfo(&ef.getType(None));
                            let vars = ti.getVarList();
                            Assert!(!vars.is_empty());
                            let vs: Vec<Node> = vars
                                .iter()
                                .map(|v| NodeManager::mkBoundVar_type(&v.getType(None)))
                                .collect();
                            let lvl = nm.mkNode(Kind::BOUND_VAR_LIST, &vs);
                            let mut eargs: Vec<Node> = vec![ef];
                            eargs.extend(vs.iter().cloned());
                            ret = nm.mkNode(
                                Kind::LAMBDA,
                                vec![lvl, nm.mkNode(Kind::DT_SYGUS_EVAL, &eargs)],
                            );
                        }
                    } else if childChanged {
                        ret = nm.mkNode(ret_k, &children);
                    }
                    visited.insert(cur.clone(), ret);
                }
                Some(_) => {}
            }
        }
        let tn = TNode::from(n);
        Assert!(visited.contains_key(&tn));
        Assert!(!visited[&tn].isNull());
        visited[&tn].clone()
    }
}
