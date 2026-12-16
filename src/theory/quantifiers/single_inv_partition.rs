//! Port of src/theory/quantifiers/single_inv_partition.{h,cpp}.
//!
//! Utility for single invocation partitioning.
//!
//! eikon: `init` and the private methods it calls take `&mut self`, and the
//! accessors `&self`. cvc5 collects the free variables of a conjunct in a
//! hash set and binds them in that order in `getQuantSimplify`, and fits
//! them to the single invocation variables in that order, so these follow
//! the order of eikon's hash sets (docs/porting.md, "Hash tables iterate in
//! their own order"). The `Trace` statements, and `debugPrint`, which only
//! traces, are not ported.
//!
//! Left out, as only the preprocessing by quantifier elimination
//! (`SygusQePreproc`, which `--sygus-qe-preproc` enables, an expert option
//! that is off and that cvc5 never sets) uses them:
//! `isNonGroundSingleInvocation`, `getNonSingleInvocation`,
//! `getFullSpecification`, `getFirstOrderVariableForFunction`,
//! `getFunctionInvocationFor` and `getAllVariables`, and the members that
//! only they read: the conjuncts `d_conjuncts[2]` (all) and `d_conjuncts[3]`
//! (non-ground single invocation), so that `d_conjuncts` has two lists, and
//! `d_all_vars`.
//!
//! Also left out (cvc5-changes.md, "Code that nothing reaches"): `init(Node
//! n)`, which nothing calls, and with it `inferArgTypes` and the branch of
//! `processConjunct` for a partition without input functions, so
//! `d_has_input_funcs` (always true) and the private `init`'s argument
//! `has_funcs` go; `getFunctionForFirstOrderVariable`, which nothing calls,
//! and `d_fo_var_to_func`, which only it reads.

use std::collections::BTreeMap;
use std::rc::Rc;

use crate::Assert;
use crate::base::ostream::stringstream;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm as expr;
use crate::expr::node_manager::NodeManager;
use crate::expr::subs::Subs;
use crate::expr::type_node::TypeNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::stream;
use crate::theory::quantifiers::term_util::TermUtil;
use crate::util::hash::HashSet;

/// single invocation partition
///
/// This is a utility to group formulas into single invocation/non-single
/// invocation parts, relative to a set of "input functions".
/// It can be used when either the set of input functions is fixed,
/// or is unknown.
///
/// (EX1) For example, if input functions are { f },
/// then the formula is ( f( x, y ) = g( y ) V f( x, y ) = b )
/// is single invocation since there is only one
/// unique application of f, that is, f( x, y ).
/// Notice that
///   exists f. forall xy. f( x, y ) = g( y ) V f( x, y ) = b
/// is equivalent to:
///   forall xy. exists z. z = g( y ) V z = b
///
/// When handling multiple input functions, we only infer a formula
/// is single invocation if all (relevant) input functions have the
/// same argument types. An input function is relevant if it is
/// specified by the input in a call to init() or occurs in the
/// formula we are processing.
///
/// Notice that this class may introduce auxiliary variables to
/// coerce a formula into being single invocation. For example,
/// see Example 5 of Reynolds et al. SYNT 2017.
pub struct SingleInvocationPartition {
    base: EnvObj,
    /// map from input functions to whether they have an anti-skolemizable
    /// type An anti-skolemizable type is one of the form:
    ///   ( T1, ..., Tn ) -> T
    /// where Ti = d_arg_types[i] for i = 1,...,n.
    d_funcs: BTreeMap<Node, bool>,
    /// map from functions to the invocation we inferred for them
    d_func_inv: BTreeMap<Node, Node>,
    /// the list of first-order variables for functions
    /// In (EX1), this is the list { z }.
    d_func_vars: Vec<Node>,
    /// the arguments that we based the anti-skolemization on.
    /// In (EX1), this is the list { x, y }.
    d_si_vars: Vec<Node>,
    /// map from functions to first-order variables that anti-skolemized them
    d_func_fo_var: BTreeMap<Node, Node>,
    /// The argument types for this single invocation partition.
    /// These are the argument types of the input functions we are
    /// processing, where notice that:
    ///   d_si_vars[i].getType()==d_arg_types[i]
    d_arg_types: Vec<TypeNode>,
    /// the list of conjuncts with various properties :
    /// 0 : the single invocation conjuncts (stored in anti-skolemized form),
    /// 1 : the non-single invocation conjuncts.
    d_conjuncts: [Vec<Node>; 2],
    /// the input functions we initialized this class with
    d_input_funcs: Vec<Node>,
    /// all input functions
    d_all_funcs: Vec<Node>,
    /// skolem of the same type as input functions
    d_input_func_sks: Vec<Node>,
}

impl SingleInvocationPartition {
    pub fn new(env: &Rc<Env>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_funcs: BTreeMap::new(),
            d_func_inv: BTreeMap::new(),
            d_func_vars: Vec::new(),
            d_si_vars: Vec::new(),
            d_func_fo_var: BTreeMap::new(),
            d_arg_types: Vec::new(),
            d_conjuncts: [Vec::new(), Vec::new()],
            d_input_funcs: Vec::new(),
            d_all_funcs: Vec::new(),
            d_input_func_sks: Vec::new(),
        }
    }

    /// is the processed formula purely single invocation?
    ///
    /// A formula is purely single invocation if it is equivalent to:
    ///   t[ f1( x ), ..., fn( x ), x ],
    /// for some F, where f1...fn are the input functions.
    /// Notice that the free variables of t are exactly x.
    pub fn isPurelySingleInvocation(&self) -> bool {
        self.d_conjuncts[1].is_empty()
    }

    /// Get the (portion of) the processed formula that is single invocation
    ///
    /// Notice this method returns the anti-skolemized version of the input
    /// formula. In (EX1), this method returns:
    ///   z = g( y ) V z = b
    /// where z is the first-order variable for f (see
    /// getFirstOrderVariableForFunction).
    pub fn getSingleInvocation(&self) -> Node {
        self.getConjunct(0)
    }

    /// get function variables
    ///
    /// Appends all first-order variables corresponding to input functions to
    /// fvars.
    pub fn getFunctionVariables(&self, fvars: &mut Vec<Node>) {
        fvars.extend(self.d_func_vars.iter().cloned());
    }

    /// get functions
    ///
    /// Gets all input functions. This has the same order as the list of
    /// function variables above.
    pub fn getFunctions(&self, fs: &mut Vec<Node>) {
        fs.extend(self.d_all_funcs.iter().cloned());
    }

    /// get single invocation variables, appends them to sivars
    pub fn getSingleInvocationVariables(&self, sivars: &mut Vec<Node>) {
        sivars.extend(self.d_si_vars.iter().cloned());
    }

    /// initialize this partition for formula n, with input functions funcs
    ///
    /// This initializes this class to check whether formula n is single
    /// invocation with respect to the input functions in funcs only.
    /// Below, the "processed formula" is a formula generated by this
    /// call that is equivalent to n (if this call is successful).
    ///
    /// This method returns true if all input functions have identical
    /// argument types, and false otherwise. Notice that all
    /// access functions below are only valid if this class is
    /// successfully initialized.
    pub fn init(&mut self, funcs: &[Node], n: &Node) -> bool {
        let mut typs: Vec<TypeNode> = Vec::new();
        if !funcs.is_empty() {
            let tn0 = funcs[0].getType(None);
            if tn0.isFunction() {
                for i in 0..tn0.getNumChildren() - 1 {
                    typs.push(tn0.index(i));
                }
            }
            for func in &funcs[1..] {
                let tni = func.getType(None);
                if tni.getNumChildren() != tn0.getNumChildren() {
                    // can't anti-skolemize functions of different sort
                    return false;
                } else if tni.isFunction() {
                    for (j, typ) in typs.iter().enumerate().take(tni.getNumChildren() - 1) {
                        if tni.index(j) != *typ {
                            return false;
                        }
                    }
                }
            }
        }
        self.init_typs(funcs, &typs, n)
    }

    /// This is the entry point for initializing this class,
    /// which is called by the public init(...) methods.
    ///   funcs are the input functions (if any were explicitly provide),
    ///   typs is the types of the arguments of funcs,
    ///   n is the formula to process.
    fn init_typs(&mut self, funcs: &[Node], typs: &[TypeNode], n: &Node) -> bool {
        Assert!(self.d_arg_types.is_empty());
        Assert!(self.d_input_funcs.is_empty());
        Assert!(self.d_si_vars.is_empty());
        let nm = self.base.nodeManager();
        self.d_arg_types.extend(typs.iter().cloned());
        self.d_input_funcs.extend(funcs.iter().cloned());
        for j in 0..self.d_arg_types.len() {
            let mut ss = stringstream::new();
            stream!(&mut ss, "s_", j);
            let si_v = NodeManager::mkBoundVar(&ss.str(), &self.d_arg_types[j]);
            self.d_si_vars.push(si_v);
        }
        Assert!(self.d_si_vars.len() == self.d_arg_types.len());
        for inf in &self.d_input_funcs {
            let sk = NodeManager::mkDummySkolem("_sik", &inf.getType(None), None);
            self.d_input_func_sks.push(sk);
        }
        let mut conj: Vec<Node> = Vec::new();
        if self.collectConjuncts(n, true, &mut conj) {
            for conj_i in &conj {
                let mut si_terms: Vec<Node> = Vec::new();
                let mut si_subs: Vec<Node> = Vec::new();
                // do DER on conjunct
                // Must avoid eliminating the first-order input functions in
                // the getQuantSimplify step below. We use a substitution to
                // avoid this. This makes it so that e.g. the synthesis
                // conjecture:
                //   exists f. f!=0 ^ P
                // is not rewritten to exists f. (f=0 => false) ^ P and
                // subsquently rewritten to exists f. false ^ P by the
                // elimination f -> 0.
                let mut cr =
                    conj_i.substitute_iter(&self.d_input_funcs, &self.d_input_func_sks, None);
                cr = self.getQuantSimplify(&cr);
                cr = cr.substitute_iter(&self.d_input_func_sks, &self.d_input_funcs, None);
                let mut visited: BTreeMap<Node, bool> = BTreeMap::new();
                // functions to arguments
                let mut args: Vec<Node> = Vec::new();
                let sb = Subs::default();
                let mut singleInvocation = true;
                if self.processConjunct(&cr, &mut visited, &mut args, &sb) {
                    for j in 0..sb.d_vars.borrow().len() {
                        let s = sb.d_subs.borrow()[j].clone();
                        si_terms.push(s.clone());
                        let op: Node = if s.hasOperator() {
                            s.getOperator()
                        } else {
                            s.clone()
                        };
                        Assert!(self.d_func_fo_var.contains_key(&op));
                        si_subs.push(self.d_func_fo_var.entry(op).or_default().clone());
                    }
                    // normalize the invocations
                    if !sb.empty() {
                        cr = sb.apply(&cr);
                    }
                    let mut children: Vec<Node> = Vec::new();
                    children.push(cr.clone());
                    sb.clear();
                    for j in 0..args.len() {
                        if args[j].getKind() == Kind::BOUND_VARIABLE && !sb.contains(&args[j]) {
                            sb.add(&args[j], Some(&self.d_si_vars[j]));
                        } else {
                            children.push(self.d_si_vars[j].eqNode(&args[j]).negate());
                        }
                    }
                    cr = nm.mkOr(&children);
                    cr = sb.apply(&cr);
                    // now must check if it has other bound variables
                    let mut fvs: HashSet<Node> = HashSet::default();
                    expr::getFreeVariables(&cr, &mut fvs);
                    // bound variables must be contained in the single
                    // invocation variables
                    for bv in &fvs {
                        if !self.d_si_vars.contains(bv) {
                            // getFreeVariables also collects functions in the
                            // rare case that we are synthesizing a function
                            // with 0 arguments, take this into account here.
                            if !self.d_input_funcs.contains(bv) {
                                singleInvocation = false;
                            }
                        }
                    }
                } else {
                    singleInvocation = false;
                    // rename bound variables with maximal overlap with si_vars
                    let mut fvs: HashSet<Node> = HashSet::default();
                    expr::getFreeVariables(&cr, &mut fvs);
                    let mut termsNs: Vec<Node> = Vec::new();
                    let mut subsNs: Vec<Node> = Vec::new();
                    for v in &fvs {
                        let tn = v.getType(None);
                        for k in 0..self.d_si_vars.len() {
                            if tn == self.d_arg_types[k] && !subsNs.contains(&self.d_si_vars[k]) {
                                termsNs.push(v.clone());
                                subsNs.push(self.d_si_vars[k].clone());
                                break;
                            }
                        }
                    }
                    Assert!(termsNs.len() == subsNs.len());
                    cr = cr.substitute_iter(&termsNs, &subsNs, None);
                }
                if singleInvocation {
                    // replace with single invocation formulation
                    Assert!(si_terms.len() == si_subs.len());
                    cr = cr.substitute_iter(&si_terms, &si_subs, None);
                    self.d_conjuncts[0].push(cr);
                } else {
                    self.d_conjuncts[1].push(cr);
                }
            }
        } else {
            return false;
        }
        true
    }

    /// Collect the top-level conjuncts of the formula (equivalent to)
    /// n or the negation of n if pol=false, and store them in conj.
    fn collectConjuncts(&self, n: &Node, pol: bool, conj: &mut Vec<Node>) -> bool {
        if (!pol && n.getKind() == Kind::OR) || (pol && n.getKind() == Kind::AND) {
            for nc in n {
                if !self.collectConjuncts(&nc.into(), pol, conj) {
                    return false;
                }
            }
        } else if n.getKind() == Kind::NOT {
            return self.collectConjuncts(&n[0].clone().into(), !pol, conj);
        } else if n.getKind() == Kind::FORALL {
            return false;
        } else {
            let mut n = n.clone();
            if !pol {
                n = TermUtil::simpleNegate(&n);
            }
            conj.push(n);
        }
        true
    }

    /// process conjunct n
    ///
    /// This function is called when n is a top-level conjunction in a
    /// formula that is equivalent to the input formula given to this
    /// class via init.
    ///
    /// args : stores the arguments (if any) that we have seen in an
    ///   application of an application of an input function in this
    ///   conjunct.
    /// terms/subs : this stores a term substitution with entries of the
    ///   form:
    ///     f(args) -> z
    ///   where z is the first-order variable for input function f.
    fn processConjunct(
        &mut self,
        n: &Node,
        visited: &mut BTreeMap<Node, bool>,
        args: &mut Vec<Node>,
        sb: &Subs,
    ) -> bool {
        if visited.contains_key(n) {
            true
        } else {
            let mut ret = true;
            for i in 0..n.getNumChildren() {
                if !self.processConjunct(&n[i].clone().into(), visited, args, sb) {
                    ret = false;
                }
            }
            if ret {
                let mut success = false;
                let f: Node = if n.hasOperator() {
                    n.getOperator()
                } else {
                    n.clone()
                };
                if self.d_input_funcs.contains(&f) {
                    // If n is an application of a function-to-synthesize f,
                    // or is itself a function-to-synthesize, then n must be
                    // fully applied. This catches cases where n is a
                    // function-to-synthesize that occurs in a higher-order
                    // context. If the type of n is functional, then it is not
                    // fully applied.
                    if n.getType(None).isFunction() {
                        ret = false;
                        success = false;
                    } else {
                        success = true;
                    }
                }
                if success && !sb.contains(n) {
                    // check if it matches the type requirement
                    if self.isAntiSkolemizableType(&f) {
                        if args.is_empty() {
                            // record arguments
                            for nc in n {
                                args.push(nc.into());
                            }
                        } else {
                            // arguments must be the same as those already
                            // recorded
                            for i in 0..n.getNumChildren() {
                                if args[i] != n[i] {
                                    ret = false;
                                    break;
                                }
                            }
                        }
                        if ret {
                            let inv = self.d_func_inv.entry(f).or_default().clone();
                            sb.add(n, Some(&inv));
                        }
                    } else {
                        ret = false;
                    }
                }
            }
            visited.insert(n.clone(), ret);
            ret
        }
    }

    /// is anti-skolemizable type
    ///
    /// This method returns true if f's argument types are equal to the
    /// argument types we have fixed in this class (see d_arg_types).
    fn isAntiSkolemizableType(&mut self, f: &Node) -> bool {
        if let Some(&it) = self.d_funcs.get(f) {
            it
        } else {
            let tn = f.getType(None);
            let mut ret = false;
            if (tn.isFunction() && tn.getNumChildren() == self.d_arg_types.len() + 1)
                || (self.d_arg_types.is_empty() && tn.getNumChildren() == 0)
            {
                ret = true;
                let mut children: Vec<Node> = Vec::new();
                children.push(f.clone());
                // TODO: permutations of arguments
                for i in 0..self.d_arg_types.len() {
                    children.push(self.d_si_vars[i].clone());
                    if tn.index(i) != self.d_arg_types[i] {
                        ret = false;
                        break;
                    }
                }
                if ret {
                    let nm = self.base.nodeManager();
                    let t: Node = if children.len() > 1 {
                        nm.mkNode(Kind::APPLY_UF, &children)
                    } else {
                        children[0].clone()
                    };
                    self.d_func_inv.insert(f.clone(), t);
                    let mut ss = stringstream::new();
                    stream!(&mut ss, "F_", f);
                    let rt = if self.d_arg_types.is_empty() {
                        tn.clone()
                    } else {
                        tn.getRangeType()
                    };
                    let v = NodeManager::mkBoundVar(&ss.str(), &rt);
                    self.d_func_fo_var.insert(f.clone(), v.clone());
                    self.d_func_vars.push(v);
                    self.d_all_funcs.push(f.clone());
                }
            }
            self.d_funcs.insert(f.clone(), ret);
            ret
        }
    }

    /// get the and node corresponding to d_conjuncts[index]
    fn getConjunct(&self, index: i32) -> Node {
        let conjuncts = &self.d_conjuncts[index as usize];
        let nm = self.base.nodeManager();
        if conjuncts.is_empty() {
            nm.mkConst(&true)
        } else if conjuncts.len() == 1 {
            conjuncts[0].clone()
        } else {
            nm.mkNode(Kind::AND, conjuncts)
        }
    }

    /// Quantified simplify (treat free variables in n as quantified and run
    /// rewriter)
    fn getQuantSimplify(&self, n: &TNode) -> Node {
        let mut fvs: HashSet<Node> = HashSet::default();
        expr::getFreeVariables(n, &mut fvs);
        if fvs.is_empty() {
            return self.base.rewrite(n);
        }
        let bvs: Vec<Node> = fvs.iter().cloned().collect();
        let nm = self.base.nodeManager();
        let mut q = nm.mkNode(Kind::FORALL, (nm.mkNode(Kind::BOUND_VAR_LIST, &bvs), n));
        q = self.base.rewrite(&q);
        TermUtil::getRemoveQuantifiers(&q)
    }
}
