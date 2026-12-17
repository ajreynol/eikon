//! Port of src/theory/datatypes/sygus_datatype_utils.{h,cpp}.
//!
//! Util functions for sygus datatypes.
//!
//! eikon: the sygus datatype attributes are in namespace `theory`, which
//! src/theory/mod.rs re-exports; the functions are in namespace
//! `theory::datatypes::utils`, which src/theory/datatypes/mod.rs re-exports
//! as `utils`, with those of theory_datatypes_utils.rs. Of the overloads of
//! `mkSygusTerm`, the one of a datatype's constructor keeps the name, and the
//! one of an operator is `mkSygusTerm_op`; default arguments are `Option`s.
//! The `Trace` statements are not ported, as the safe build has no tracing
//! (docs/porting.md, "Safe mode decides the scope").
//!
//! Not ported: `getEliminateKind`, which cvc5 declares but does not define
//! (docs/cvc5-changes.md, "Code that nothing reaches").

use std::collections::BTreeMap;

use crate::Assert;
use crate::attribute;
use crate::base::ostream::stringstream;
use crate::expr::dtype::DType;
use crate::expr::internal_skolem_id::InternalSkolemId;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm as expr;
use crate::expr::node_manager::NodeManager;
use crate::expr::sygus_datatype::SygusDatatype;
use crate::expr::type_node::TypeNode;
use crate::smt::env::Env;
use crate::stream;
use crate::theory::datatypes::theory_datatypes_utils::{datatypeOf, indexOf};
use crate::util::hash::{HashMap, HashSet};

// ----------------------- sygus datatype attributes
/// The tag of the attribute `SygusVarNumAttribute`.
pub struct SygusVarNumAttributeId;
attribute!(
    /// sygus var num
    pub SygusVarNumAttribute = Attribute<SygusVarNumAttributeId, u64>
);

/// The tag of the attribute `SygusSymBreakOkAttribute`.
pub struct SygusSymBreakOkAttributeId;
attribute!(
    /// Attribute true for enumerators whose current model values were registered by
    /// the datatypes sygus solver, and were not excluded by sygus symmetry breaking.
    /// This is set by the datatypes sygus solver during LAST_CALL effort checks for
    /// each active sygus enumerator.
    pub SygusSymBreakOkAttribute = Attribute<SygusSymBreakOkAttributeId, bool>
);

/// The tag of the attribute `SygusVarFreeAttribute`.
pub struct SygusVarFreeAttributeId;
attribute!(
    /// sygus var free
    ///
    /// This attribute is used to mark whether sygus operators have free occurrences
    /// of variables from the formal argument list of the function-to-synthesize.
    ///
    /// We store three possible cases for sygus operators op:
    /// (1) op.getAttribute(SygusVarFreeAttribute())==Node::null()
    /// In this case, op has no free variables from the formal argument list of the
    /// function-to-synthesize.
    /// (2) op.getAttribute(SygusVarFreeAttribute())==v, where v is a bound variable.
    /// In this case, op has exactly one free variable, v.
    /// (3) op.getAttribute(SygusVarFreeAttribute())==op
    /// In this case, op has an arbitrary set (cardinality >1) of free variables from
    /// the formal argument list of the function to synthesize.
    ///
    /// This attribute is used to compute applySygusArgs below.
    pub SygusVarFreeAttribute = Attribute<SygusVarFreeAttributeId, Node>
);
// ----------------------- end sygus datatype attributes

/// n is a builtin term that is a (rewritten) application of operator op.
///
/// This returns an n' such that (eval n args) is n', where n' is a instance of
/// n for the appropriate substitution.
///
/// For example, given a function-to-synthesize with formal argument list (x,y),
/// say we have grammar:
///   A -> A+A | A+x | A+(x+y) | y
/// These lead to constructors with sygus ops:
///   C1 / L1 where L1 is (lambda w1 w2. w1+w2)
///   C2 / L2 where L2 is (lambda w1. w1+x)
///   C3 / L3 where L3 is (lambda w1. w1+(x+y))
///   C4 / L4 where L4 is y
/// Examples of calling this function:
///   applySygusArgs( dt, L1, (APPLY_UF L1 t1 t2), { 3, 5 } )
///     ... returns (APPLY_UF (lambda w1 w2. w1+w2) t1 t2).
///   applySygusArgs( dt, L2, (APPLY_UF L2 t1), { 3, 5 } )
///     ... returns (APPLY_UF (lambda w1. w1+3) t1).
///   applySygusArgs( dt, L3, (APPLY_UF L3 t1), { 3, 5 } )
///     ... returns (APPLY_UF (lambda w1. w1+(3+5)) t1).
///   applySygusArgs( dt, L4, L4, { 3, 5 } )
///     ... returns 5.
/// Notice the attribute SygusVarFreeAttribute is applied to C1, C2, C3, C4,
/// to cache the results of whether the evaluation of this constructor needs
/// a substitution over the formal argument list of the function-to-synthesize.
pub fn applySygusArgs(dt: &DType, op: &Node, n: &Node, args: &[Node]) -> Node {
    // optimization: if n is just a sygus bound variable, return immediately
    // by replacing with the proper argument, or returning unchanged if it is
    // a bound variable not corresponding to a formal argument.
    if n.getKind() == Kind::BOUND_VARIABLE {
        if n.hasAttribute(SygusVarNumAttribute) {
            let vn = n.getAttribute(SygusVarNumAttribute) as usize;
            Assert!(dt.getSygusVarList()[vn] == *n);
            return args[vn].clone();
        }
        // it is a different bound variable, it is unchanged
        return n.clone();
    }
    // n is an application of operator op.
    // We must compute the free variables in op to determine if there are
    // any substitutions we need to make to n.
    let mut val = Node::null();
    if !op.hasAttribute(SygusVarFreeAttribute) {
        let mut fvs: HashSet<Node> = HashSet::default();
        if expr::getFreeVariables(&TNode::from(op), &mut fvs) {
            if fvs.len() == 1 {
                for v in &fvs {
                    val = v.clone();
                }
            } else {
                val = op.clone();
            }
        }
        op.setAttribute(SygusVarFreeAttribute, val.clone());
    } else {
        val = op.getAttribute(SygusVarFreeAttribute);
    }
    if val.isNull() {
        return n.clone();
    }
    if val.getKind() == Kind::BOUND_VARIABLE {
        // single substitution case
        let vn = val.getAttribute(SygusVarNumAttribute) as usize;
        let sub = TNode::from(&args[vn]);
        return n.substitute(&TNode::from(&val), &sub, None);
    }
    // do the full substitution
    let mut vars: Vec<Node> = Vec::new();
    let bvl = dt.getSygusVarList();
    for i in 0..bvl.getNumChildren() {
        vars.push(Node::from(&bvl[i]));
    }
    n.substitute_iter(&vars, args, None)
}

/// get operator kind for sygus builtin
///
/// This returns the Kind corresponding to applications of the operator op
/// when building the builtin version of sygus terms. This is used by the
/// function mkSygusTerm.
pub fn getOperatorKindForSygusBuiltin(op: &Node) -> Kind {
    Assert!(op.getKind() != Kind::BUILTIN);
    if op.getKind() == Kind::LAMBDA {
        return Kind::APPLY_UF;
    }
    NodeManager::getKindForFunction(&TNode::from(op))
}

/// make sygus term
///
/// This function returns a builtin term f( children[0], ..., children[n] )
/// where f is the builtin op that the i^th constructor of sygus datatype dt
/// encodes. If doBetaReduction is true, then lambdas are eagerly eliminated
/// via beta reduction.
///
/// If isExternal is true, then the returned term respects the original grammar
/// that was provided. This includes the use of defined functions.
pub fn mkSygusTerm(
    dt: &DType,
    i: u32,
    children: &[Node],
    doBetaReduction: Option<bool>,
    isExternal: Option<bool>,
) -> Node {
    let doBetaReduction = doBetaReduction.unwrap_or(true);
    let isExternal = isExternal.unwrap_or(false);
    let i = i as usize;
    Assert!(i < dt.getNumConstructors());
    Assert!(dt.isSygus());
    Assert!(!dt.index(i).getSygusOp().isNull());
    let op = dt.index(i).getSygusOp();
    let mut opn = op.clone();
    if !isExternal {
        // Get the normalized version of the sygus operator. We do this by
        // expanding definitions.
        if !op.isConst() {
            // Get the expanded definition form, if it has been marked. This ensures
            // that user-defined functions have been eliminated from op.
            opn = getExpandedDefinitionForm(&op);
        }
    }
    // if it is the any constant, we simply return the child
    if dt.index(i).isSygusAnyConstant() {
        Assert!(children.len() == 1);
        return children[0].clone();
    }
    let ret = mkSygusTerm_op(&opn, children, Some(doBetaReduction));
    Assert!(ret.getType(None) == dt.getSygusType());
    ret
}

/// Same as above, but we already have the sygus operator op. The above method
/// is syntax sugar for calling this method on dt[i].getSygusOp().
///
/// Note that this method should not be used on sygus operators that denote
/// the "any constant" constructor.
pub fn mkSygusTerm_op(op: &Node, children: &[Node], doBetaReduction: Option<bool>) -> Node {
    let doBetaReduction = doBetaReduction.unwrap_or(true);
    let nm = op.getNodeManager();
    Assert!(op.getInternalSkolemId() != InternalSkolemId::SYGUS_ANY_CONSTANT);
    if children.is_empty() {
        // no children, return immediately
        return op.clone();
    }
    let mut schildren: Vec<Node> = Vec::new();
    // get the kind of the operator
    let ok = op.getKind();
    if ok != Kind::BUILTIN {
        if ok == Kind::LAMBDA && doBetaReduction {
            // Do immediate beta reduction. It suffices to use a normal substitution
            // since neither op nor children have quantifiers, since they are
            // generated by sygus grammars.
            let vars: Vec<Node> = op[0].begin().map(Node::from).collect();
            Assert!(vars.len() == children.len());
            let ret = op[1].substitute_iter(&vars, children, None);
            return ret;
        } else {
            schildren.push(op.clone());
        }
    }
    schildren.extend(children.iter().cloned());
    let ret;
    if ok == Kind::BUILTIN {
        ret = nm.mkNode(op, &schildren);
        return ret;
    }
    // get the kind used for applying op
    let otk = NodeManager::operatorToKind(&TNode::from(op));
    if otk != Kind::UNDEFINED_KIND {
        // If it is an APPLY_UF operator, we should have at least an operator and
        // a child.
        Assert!(otk != Kind::APPLY_UF || schildren.len() != 1);
        ret = nm.mkNode(otk, &schildren);
        return ret;
    }
    let tok = getOperatorKindForSygusBuiltin(op);
    if schildren.len() == 1 && tok == Kind::UNDEFINED_KIND {
        ret = schildren[0].clone();
    } else {
        ret = nm.mkNode(tok, &schildren);
    }
    ret
}

struct SygusToBuiltinTermAttributeId;
attribute!(SygusToBuiltinTermAttribute = Attribute<SygusToBuiltinTermAttributeId, Node>);

// A variant of the above attribute for cases where we introduce a fresh
// variable. This is to support sygusToBuiltin on non-constant sygus terms,
// where sygus variables should be mapped to canonical builtin variables.
// It is important to cache this so that sygusToBuiltin is deterministic.
struct SygusToBuiltinVarAttributeId;
attribute!(SygusToBuiltinVarAttribute = Attribute<SygusToBuiltinVarAttributeId, Node>);

// A variant of the above attribute for cases where we introduce a fresh
// variable. This is to support sygusToBuiltin on non-constant sygus terms,
// where sygus variables should be mapped to canonical builtin variables.
// It is important to cache this so that sygusToBuiltin is deterministic.
struct BuiltinVarToSygusAttributeId;
attribute!(BuiltinVarToSygusAttribute = Attribute<BuiltinVarToSygusAttributeId, Node>);

/// Sygus to builtin
///
/// This method converts a term n of SyGuS datatype type to its builtin
/// equivalent. For example, given input C_*( C_x(), C_y() ), this method returns
/// x*y, assuming C_+, C_x, and C_y have sygus operators *, x, and y
/// respectively.
///
/// If isExternal is true, then the returned term respects the original grammar
/// that was provided. This includes the use of defined functions. This argument
/// should typically be false, unless we are e.g. exporting the value of the
/// term as a final solution.
///
/// If n is not constant, then its non-constant subterms that have sygus
/// datatype types are replaced by fresh variables (of the same name, if that
/// subterm is a variable, and having arbitrary name otherwise).
pub fn sygusToBuiltin(n: &Node, isExternal: Option<bool>) -> Node {
    let isExternal = isExternal.unwrap_or(false);
    let mut visited: HashMap<TNode, Node> = HashMap::default();
    let mut visit: Vec<TNode> = Vec::new();
    visit.push(TNode::from(n));
    while let Some(cur) = visit.pop() {
        match visited.get(&cur) {
            None => {
                // Notice this condition succeeds in roughly 99% of the executions of this
                // method (based on our coverage tests), hence the else if / else cases
                // below do not significantly impact performance.
                if cur.getKind() == Kind::APPLY_CONSTRUCTOR {
                    if !isExternal && cur.hasAttribute(SygusToBuiltinTermAttribute) {
                        let v = cur.getAttribute(SygusToBuiltinTermAttribute);
                        visited.insert(cur, v);
                    } else {
                        visited.insert(cur.clone(), Node::null());
                        visit.push(cur.clone());
                        for cn in &cur {
                            visit.push(cn.clone());
                        }
                    }
                } else if cur.getType(None).isSygusDatatype() {
                    Assert!(cur.isVar());
                    if cur.hasAttribute(SygusToBuiltinVarAttribute) {
                        // use the previously constructed variable for it
                        let v = cur.getAttribute(SygusToBuiltinVarAttribute);
                        visited.insert(cur, v);
                    } else {
                        let mut ss = stringstream::new();
                        stream!(&mut ss, cur);
                        let dt = cur.getType(None).getDType();
                        // make a fresh variable
                        let var = NodeManager::mkBoundVar(&ss.str(), &dt.getSygusType());
                        cur.setAttribute(SygusToBuiltinVarAttribute, var.clone());
                        visited.insert(cur.clone(), var.clone());
                        // create backwards mapping
                        var.setAttribute(BuiltinVarToSygusAttribute, Node::from(&cur));
                    }
                } else {
                    // non-datatypes are themselves
                    visited.insert(cur.clone(), Node::from(&cur));
                }
            }
            Some(v) if v.isNull() => {
                let mut ret = Node::from(&cur);
                Assert!(cur.getKind() == Kind::APPLY_CONSTRUCTOR);
                let dt = cur.getType(None).getDType();
                // Non sygus-datatype terms are also themselves. Notice we treat the
                // case of non-sygus datatypes this way since it avoids computing
                // the type / datatype of the node in the pre-traversal above. The
                // case of non-sygus datatypes is very rare, so the extra addition to
                // visited is justified performance-wise.
                if dt.isSygus() {
                    let mut children: Vec<Node> = Vec::new();
                    for cn in &cur {
                        let it = visited.get(cn);
                        Assert!(it.is_some());
                        Assert!(!it.is_some_and(|c| c.isNull()));
                        children.push(it.expect("a child converted").clone());
                    }
                    let index = indexOf(&cur.getOperator());
                    ret = mkSygusTerm(&dt, index as u32, &children, Some(true), Some(isExternal));
                }
                visited.insert(cur.clone(), ret.clone());
                // cache
                if !isExternal {
                    cur.setAttribute(SygusToBuiltinTermAttribute, ret);
                }
            }
            Some(_) => {}
        }
    }
    let it = visited.get(&TNode::from(n));
    Assert!(it.is_some());
    Assert!(!it.is_some_and(|r| r.isNull()));
    it.expect("n converted").clone()
}

/// Builtin variable to sygus. Converts from builtin variables introduced by
/// the method above to their source, which is a sygus variable. It should
/// be the case that v is a variable introduced by the above method, or otherwise
/// null is returned.
pub fn builtinVarToSygus(v: &Node) -> Node {
    if v.hasAttribute(BuiltinVarToSygusAttribute) {
        return v.getAttribute(BuiltinVarToSygusAttribute);
    }
    Node::null()
}

/// Get free symbols or variables in a sygus datatype type.
/// @param sdt The sygus datatype.
/// @param sym The symbols to add to.
/// @param isVar If we are looking for variables (if not, we are looking for
/// symbols).
fn getFreeSymbolsSygusTypeInternal(sdt: &TypeNode, syms: &mut HashSet<Node>, isVar: bool) {
    // datatype types we need to process
    let mut typeToProcess: Vec<TypeNode> = Vec::new();
    // datatype types we have processed
    let mut typesProcessed: HashSet<TypeNode> = HashSet::default();
    typeToProcess.push(sdt.clone());
    while !typeToProcess.is_empty() {
        let mut typeNextToProcess: Vec<TypeNode> = Vec::new();
        for curr in &typeToProcess {
            Assert!(curr.isDatatype() && curr.getDType().isSygus());
            let dtc = curr.getDType();
            for j in 0..dtc.getNumConstructors() {
                // collect the symbols from the operator
                let op = dtc.index(j).getSygusOp();
                if isVar {
                    expr::getVariables(&TNode::from(&op), syms);
                } else {
                    expr::getSymbols(&TNode::from(&op), syms);
                }
                // traverse the argument types
                for k in 0..dtc.index(j).getNumArgs() {
                    let argt = dtc.index(j).getArgType(k);
                    if !argt.isDatatype() || !argt.getDType().isSygus() {
                        // not a sygus datatype
                        continue;
                    }
                    if !typesProcessed.contains(&argt) {
                        typesProcessed.insert(argt.clone());
                        typeNextToProcess.push(argt);
                    }
                }
            }
        }
        typeToProcess.clear();
        typeToProcess.extend(typeNextToProcess);
    }
}

/// Get free symbols in a sygus datatype type
///
/// Add the free symbols (expr::getSymbols) in terms that can be generated by
/// sygus datatype sdt to the set syms. For example, given sdt encodes the
/// grammar:
///   G -> a | +( b, G ) | c | e
/// We have that { a, b, c, e } are added to syms. Notice that expr::getSymbols
/// excludes variables whose kind is BOUND_VARIABLE.
pub fn getFreeSymbolsSygusType(sdt: &TypeNode, syms: &mut HashSet<Node>) {
    getFreeSymbolsSygusTypeInternal(sdt, syms, false);
}

/// Get variables in a sygus datatype type, analogous to the above but for
/// variables.
///
/// Add the variables (expr::getVariables) in terms that can be generated by
/// sygus datatype sdt to the set syms. Notice that expr::getVariables
/// only includes variables whose kind is BOUND_VARIABLE.
pub fn getFreeVariablesSygusType(sdt: &TypeNode, syms: &mut HashSet<Node>) {
    getFreeSymbolsSygusTypeInternal(sdt, syms, true);
}

/// Substitute and generalize a sygus datatype type
///
/// This transforms a sygus datatype sdt into another one sdt' that generates
/// terms t such that t * { vars -> syms } is generated by sdt.
///
/// The arguments syms and vars should be vectors of the same size and types.
/// It is recommended that the arguments in syms and vars should be variables
/// (return true for .isVar()) but this is not required.
///
/// The variables in vars of type BOUND_VARIABLE are added to the
/// formal argument list of t. Other symbols are not.
///
/// For example, given sdt encodes the grammar:
///   G -> a | +( b, G ) | c | e
/// Let syms = { a, b, c } and vars = { x_a, x_b, d }, where x_a and x_b have
/// type BOUND_VARIABLE and d does not.
/// The returned type encodes the grammar:
///   G' -> x_a | +( x_b, G' ) | d | e
/// Additionally, x_a and x_b are treated as formal arguments of a function
/// to synthesize whose syntax restrictions are specified by G'.
///
/// This method traverses the type definition of the datatype corresponding to
/// the argument sdt.
pub fn substituteAndGeneralizeSygusType(sdt: &TypeNode, syms: &[Node], vars: &[Node]) -> TypeNode {
    let nm = sdt.getNodeManager();
    let sdtd = sdt.getDType();
    // compute the new formal argument list
    let mut formalVars: Vec<Node> = Vec::new();
    let prevVarList = sdtd.getSygusVarList();
    if !prevVarList.isNull() {
        for v in &prevVarList {
            let v = Node::from(v);
            // if it is not being replaced
            //
            // eikon: as cvc5, which keeps the formal arguments that are in
            // syms, those that are being replaced, against its comment. The
            // grammars of get-abduct, get-interpolant and find-synth in
            // SMT-LIB have no formal arguments; through the API, a grammar's
            // formal argument is left out of the list, and we have found no
            // input on which that changes an answer.
            if syms.contains(&v) {
                formalVars.push(v);
            }
        }
    }
    for v in vars {
        if v.getKind() == Kind::BOUND_VARIABLE {
            formalVars.push(v.clone());
        }
    }
    // make the sygus variable list for the formal argument list
    let mut abvl = Node::null();
    if !formalVars.is_empty() {
        abvl = nm.mkNode(Kind::BOUND_VAR_LIST, &formalVars);
    }

    // must convert all constructors to version with variables in "vars"
    let mut sdts: Vec<SygusDatatype> = Vec::new();

    // datatype types we need to process
    let mut dtToProcess: Vec<TypeNode> = Vec::new();
    // datatype types we have processed
    let mut dtProcessed: BTreeMap<TypeNode, TypeNode> = BTreeMap::new();
    dtToProcess.push(sdt.clone());
    let ssutn0 = format!("{}_s", sdtd.getName());
    let abdTNew = nm.mkUnresolvedDatatypeSort(&ssutn0, None);
    dtProcessed.insert(sdt.clone(), abdTNew);

    // We must convert all symbols in the sygus datatype type sdt to
    // apply the substitution { syms -> vars }, where syms is the free
    // variables of the input problem, and vars is the formal argument list
    // of the function-to-synthesize.

    // We are traversing over the subfield types of the datatype to convert
    // them into the form described above.
    while !dtToProcess.is_empty() {
        let mut dtNextToProcess: Vec<TypeNode> = Vec::new();
        for curr in &dtToProcess {
            Assert!(curr.isDatatype() && curr.getDType().isSygus());
            let dtc = curr.getDType();
            let ssdtn = format!("{}_s", dtc.getName());
            sdts.push(SygusDatatype::new(&ssdtn));
            let back = sdts.last_mut().expect("the datatype just added");
            for j in 0..dtc.getNumConstructors() {
                // if the any constant constructor, we just carry it to the new datatype
                if dtc.index(j).isSygusAnyConstant() {
                    back.addAnyConstantConstructor(&dtc.index(j).getArgType(0));
                    continue;
                }
                let op = dtc.index(j).getSygusOp();
                // apply the substitution to the argument
                let ops = op.substitute_iter(syms, vars, None);
                let mut cargs: Vec<TypeNode> = Vec::new();
                for k in 0..dtc.index(j).getNumArgs() {
                    let argt = dtc.index(j).getArgType(k);
                    let argtNew;
                    if argt.isDatatype() && argt.getDType().isSygus() {
                        match dtProcessed.get(&argt) {
                            None => {
                                let ssutn = format!("{}_s", argt.getDType().getName());
                                argtNew = nm.mkUnresolvedDatatypeSort(&ssutn, None);
                                dtProcessed.insert(argt.clone(), argtNew.clone());
                                dtNextToProcess.push(argt);
                            }
                            Some(itdp) => {
                                argtNew = itdp.clone();
                            }
                        }
                    } else {
                        argtNew = argt;
                    }
                    cargs.push(argtNew);
                }
                let mut ss = stringstream::new();
                stream!(&mut ss, ops.getKind());
                back.addConstructor(&ops, &ss.str(), &cargs, None);
            }
            let stn = dtc.getSygusType();
            back.initializeDatatype(
                &stn,
                &abvl,
                dtc.getSygusAllowConst(),
                dtc.getSygusAllowAll(),
            );
        }
        dtToProcess.clear();
        dtToProcess.extend(dtNextToProcess);
    }
    // extract the datatypes
    let mut datatypes: Vec<DType> = Vec::new();
    for s in &sdts {
        datatypes.push(s.getDatatype().clone());
    }
    // make the datatype types
    let datatypeTypes = nm.mkMutualDatatypeTypes(&datatypes);
    datatypeTypes[0].clone()
}

/// This converts all free symbols in the grammar specified by sdt into
/// variables using the above two methods.
///
/// eikon: the symbols are sorted by node id, the order in which they were
/// made, so the variables made for them, and the formal argument list of the
/// grammar returned, are in that order; cvc5 takes them in the order of a
/// hash set (docs/cvc5-changes.md, "`find-synth` orders the grammar's
/// variables by hash order").
pub fn generalizeSygusType(sdt: &TypeNode) -> TypeNode {
    let mut syms: HashSet<Node> = HashSet::default();
    getFreeSymbolsSygusType(sdt, &mut syms);
    if syms.is_empty() {
        return sdt.clone();
    }
    let mut syms: Vec<Node> = syms.into_iter().collect();
    syms.sort();
    let mut svec: Vec<Node> = Vec::new();
    let mut vars: Vec<Node> = Vec::new();
    for s in &syms {
        svec.push(s.clone());
        vars.push(NodeManager::mkBoundVar(&s.getName(), &s.getType(None)));
    }
    substituteAndGeneralizeSygusType(sdt, &svec, &vars)
}

/// Get SyGuS term size, which is based on the weight of constructor applications
/// in n.
pub fn getSygusTermSize(n: &Node) -> u32 {
    if n.getKind() != Kind::APPLY_CONSTRUCTOR {
        return 0;
    }
    let mut sum: u32 = 0;
    for nc in n {
        sum += getSygusTermSize(&Node::from(nc));
    }
    let dt = datatypeOf(&n.getOperator());
    let cindex = indexOf(&n.getOperator()) as i32;
    Assert!(cindex >= 0 && (cindex as usize) < dt.getNumConstructors());
    let weight = dt.index(cindex as usize).getWeight();
    weight + sum
}

/// Map terms to the result of expand definitions calling smt::expandDefinitions
/// on it.
struct SygusExpDefFormAttributeId;
attribute!(SygusExpDefFormAttribute = Attribute<SygusExpDefFormAttributeId, Node>);

/// Set the expanded form of sygus operator op to eop.
fn setExpandedDefinitionForm(op: &Node, eop: &Node) {
    op.setAttribute(SygusExpDefFormAttribute, eop.clone());
}

/// Get the expanded definition form of sygus operator op, returns the
/// expanded form if the above method has been called for op, or returns op
/// otherwise.
pub fn getExpandedDefinitionForm(op: &Node) -> Node {
    let eop = op.getAttribute(SygusExpDefFormAttribute);
    // if not set, assume original
    if eop.isNull() { op.clone() } else { eop }
}

/// Compute the expanded definition form of all sygus operators in the sygus
/// datatype type tn and the sygus datatypes types that it depends on,
/// recursively. This ensures that getExpandedDefinitionForm can be called
/// on the operators of tn and these types.
pub fn computeExpandedDefinitionForms(env: &Env, tn: &TypeNode) {
    let mut processed: HashSet<TypeNode> = HashSet::default();
    let mut toProcess: Vec<TypeNode> = vec![tn.clone()];
    while let Some(tnp) = toProcess.pop() {
        Assert!(tnp.isSygusDatatype());
        let dt = tnp.getDType();
        let cons = dt.getConstructors().clone();
        for c in &cons {
            let op = c.getSygusOp();
            let mut eop = env.getTopLevelSubstitutions().apply(&op, None);
            eop = env.getRewriter().rewrite(&eop);
            setExpandedDefinitionForm(&op, &eop);
            // also must consider the arguments
            for j in 0..c.getNumArgs() {
                let tnc = c.getArgType(j);
                if tnc.isSygusDatatype() && !processed.contains(&tnc) {
                    toProcess.push(tnc.clone());
                    processed.insert(tnc);
                }
            }
        }
    }
}
