//! Port of src/expr/node_algorithm.{h,cpp}: the functions that datatypes
//! (expr/dtype, expr/dtype_cons) and the sygus datatype utilities
//! (theory/datatypes/sygus_datatype_utils) use. The overloads with a cache
//! of visited nodes are `getVariables_visited` and `getSymbols_visited`.
//!
//! Common algorithms on nodes.
//!
//! This file implements common algorithms applied to nodes, such as checking if
//! a node contains a free or a bound variable.
//!
//! Also ported: hasSubterm (including its vector overload, hasSubterm_nodes)
//! and hasFreeVar, used by the builtin and UF rewriters; hasSubtermKind(s)
//! (with hasSubtermKinds_visited), used by arithmetic string entailment;
//! getSubtermsKind(s), used by theory/quantifiers/term_util; hasClosure and
//! hasBoundVar(n, fvs) (hasBoundVar_fvs), used by quantifier rewriting;
//! isBooleanConnective, used by the zero-level learner.
//! hasFreeOrShadowedVar, used by the API's `Solver::getValue`.
//! getKindSubterms and match (`r#match`), used by the RARE rules
//! (rewriter/rewrite_proof_rule, rewriter/rewrite_db);
//! getConversionConditions, used by proof reconstruction
//! (rewriter/basic_rewrite_rcons); hasAbstractSubterm, used by DSL proof
//! reconstruction (rewriter/rewrite_db_proof_cons).
//! hasFreeVariablesScope, used by the SyGuS solver (smt/sygus_solver).
//! Left out: `getOperatorsMap`, whose only callers, in
//! theory/quantifiers/sygus/sygus_interpol, safe mode never reaches
//! (cvc5-changes.md, "Code that nothing reaches"), and `hasSubtermMulti`,
//! whose only caller is the linearity check of `SygusSampler::checkVariables`,
//! which only an expert option turns on (theory/quantifiers/sygus_sampler).
//! Not yet ported: `getFreeVariablesScope`.
//!
//! Trace output (`Trace("bva")`) is not ported.

use std::collections::BTreeMap;

use crate::expr::cardinality_constraint::CardinalityConstraint;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::type_node::TypeNode;
use crate::util::hash::{HashMap, HashSet};
use crate::{Assert, attribute};

struct HasBoundVarTag;
struct HasBoundVarComputedTag;
attribute!(
    /// Attribute true for expressions with bound variables in them
    HasBoundVarAttr = Attribute<HasBoundVarTag, bool>
);
attribute!(HasBoundVarComputedAttr = Attribute<HasBoundVarComputedTag, bool>);

/// Whether n contains t, optionally excluding n itself.
pub fn hasSubterm(n: &TNode, t: &TNode, strict: Option<bool>) -> bool {
    if !strict.unwrap_or(false) && n == t {
        return true;
    }
    let mut visited = HashSet::default();
    let mut toProcess = vec![n.clone()];
    let mut i = 0;
    while i < toProcess.len() {
        let current = toProcess[i].clone();
        for j in 0..=current.getNumChildren() {
            let child = if j < current.getNumChildren() {
                current[j].clone()
            } else if current.hasOperator() {
                TNode::from(&current.getOperator())
            } else {
                break;
            };
            if child == *t {
                return true;
            }
            if visited.insert(child.clone()) {
                toProcess.push(child);
            }
        }
        i += 1;
    }
    false
}

/// Whether n contains any member of t, optionally excluding n itself.
pub fn hasSubterm_nodes(n: &TNode, t: &[Node], strict: Option<bool>) -> bool {
    if t.is_empty() {
        return false;
    }
    if !strict.unwrap_or(false) && t.iter().any(|a| a == n) {
        return true;
    }
    let mut visited = HashSet::default();
    let mut toProcess = vec![n.clone()];
    let mut i = 0;
    while i < toProcess.len() {
        let current = toProcess[i].clone();
        for j in 0..=current.getNumChildren() {
            let child = if j < current.getNumChildren() {
                current[j].clone()
            } else if current.hasOperator() {
                TNode::from(&current.getOperator())
            } else {
                break;
            };
            if t.iter().any(|a| a == &child) {
                return true;
            }
            if visited.insert(child.clone()) {
                toProcess.push(child);
            }
        }
        i += 1;
    }
    false
}

pub fn hasSubtermKind(k: Kind, n: &Node) -> bool {
    let mut visited = HashSet::default();
    let mut visit = vec![TNode::from(n)];
    while let Some(cur) = visit.pop() {
        if visited.insert(cur.clone()) {
            if cur.getKind() == k {
                return true;
            }
            if cur.hasOperator() {
                visit.push(TNode::from(&cur.getOperator()));
            }
            visit.extend(cur.begin().cloned());
        }
    }
    false
}

pub fn hasSubtermKinds(ks: &HashSet<Kind>, n: &TNode) -> bool {
    if ks.is_empty() {
        return false;
    }
    hasSubtermKinds_visited(ks, n, &mut HashSet::default()) != Kind::UNDEFINED_KIND
}

pub fn hasSubtermKinds_visited(
    ks: &HashSet<Kind>,
    n: &TNode,
    visited: &mut HashSet<TNode>,
) -> Kind {
    crate::Assert!(!ks.is_empty());
    let mut visit = vec![n.clone()];
    while let Some(cur) = visit.pop() {
        if !visited.contains(&cur) {
            let k = cur.getKind();
            if ks.contains(&k) {
                return k;
            }
            visited.insert(cur.clone());
            if cur.hasOperator() {
                visit.push(TNode::from(&cur.getOperator()));
            }
            visit.extend(cur.begin().cloned());
        }
    }
    Kind::UNDEFINED_KIND
}

/// @param k The kind of node to check
/// @param n The node to search in.
/// @param ts The subterms of n that have that kind.
/// @param nested Whether we search beneath other applications of k, true by
/// default.
pub fn getSubtermsKind(k: Kind, n: &TNode, ts: &mut HashSet<Node>, nested: Option<bool>) {
    let ks = HashSet::from_iter([k]);
    let mut tsm = BTreeMap::new();
    getSubtermsKinds(&ks, n, &mut tsm, nested);
    ts.extend(tsm.remove(&k).unwrap_or_default());
}

/// @param ks The kinds of node to check
/// @param n The node to search in.
/// @param ts Maps kinds to the subterms of n that have that kind.
/// @param nested Whether we search beneath other applications of terms with
/// kinds in ks, true by default.
pub fn getSubtermsKinds(
    ks: &HashSet<Kind>,
    n: &TNode,
    ts: &mut BTreeMap<Kind, HashSet<Node>>,
    nested: Option<bool>,
) {
    crate::Assert!(!ks.is_empty());
    for k in ks {
        ts.entry(*k).or_default();
    }
    let mut visited = HashSet::default();
    let mut visit = vec![n.clone()];
    while let Some(cur) = visit.pop() {
        if visited.insert(cur.clone()) {
            if let Some(itt) = ts.get_mut(&cur.getKind()) {
                itt.insert(Node::from(&cur));
                if !nested.unwrap_or(true) {
                    continue;
                }
            }
            if cur.hasOperator() {
                visit.push(TNode::from(&cur.getOperator()));
            }
            visit.extend(cur.begin().cloned());
        }
    }
}

/// Returns true iff the node n contains a bound variable, that is a node of
/// kind BOUND_VARIABLE. This bound variable may or may not be free.
/// @param n The node under investigation
/// @return true iff this node contains a bound variable
pub fn hasBoundVar(n: &TNode) -> bool {
    if !n.getAttribute(HasBoundVarComputedAttr) {
        let mut hasBv = false;
        if n.getKind() == Kind::BOUND_VARIABLE {
            hasBv = true;
        } else {
            for i in n {
                if hasBoundVar(i) {
                    hasBv = true;
                    break;
                }
            }
        }
        if !hasBv && n.hasOperator() {
            hasBv = hasBoundVar(&n.getOperator());
        }
        n.setAttribute(HasBoundVarAttr, hasBv);
        n.setAttribute(HasBoundVarComputedAttr, true);
        return hasBv;
    }
    n.getAttribute(HasBoundVarAttr)
}

/// Whether a closure anywhere in n binds a member of fvs.
pub fn hasBoundVar_fvs(n: &TNode, fvs: &HashSet<Node>) -> bool {
    if fvs.is_empty() {
        return false;
    }
    let mut visited = HashSet::default();
    let mut toProcess = vec![n.clone()];
    let mut i = 0;
    while i < toProcess.len() {
        let current = toProcess[i].clone();
        i += 1;
        if current.isClosure() && current[0].begin().any(|v| fvs.contains(&Node::from(v))) {
            return true;
        }
        for child in current.begin().cloned().chain(
            current
                .hasOperator()
                .then(|| TNode::from(&current.getOperator())),
        ) {
            if visited.insert(child.clone()) {
                toProcess.push(child);
            }
        }
    }
    false
}

/// Check variables internal, which is used as a helper to implement many of the
/// methods in this file.
///
/// This computes the free variables of the given terms relative to scope
/// and adds them to fvs if computeFv is true.
///
/// @param visit Stack of terms to visit in the same scope
/// @param fvs The set which free variables are added to
/// @param scope The scope we are considering.
/// @param wasShadow Flag set to true if variable shadowing was encountered.
/// Only computed if checkShadow is true.
/// @param computeFv If this flag is false, then we only return true/false and
/// do not add to fvs.
/// @param checkShadow If this flag is true, we immediately return true if a
/// variable is shadowing. If this flag is false, we give an assertion failure
/// when this occurs.
/// @return true if a term contains a free variable or shadowing was detected.
fn checkVariablesInternal(
    mut visit: Vec<TNode>,
    fvs: &mut HashSet<Node>,
    scope: &mut HashSet<TNode>,
    wasShadow: &mut bool,
    computeFv: Option<bool>,
    checkShadow: Option<bool>,
) -> bool {
    let computeFv = computeFv.unwrap_or(true);
    let checkShadow = checkShadow.unwrap_or(false);
    let mut visited: HashSet<TNode> = HashSet::default();
    while let Some(cur) = visit.pop() {
        // can skip if it doesn't have a bound variable
        if !hasBoundVar(&cur) {
            continue;
        }
        if visited.insert(cur.clone()) {
            if cur.getKind() == Kind::BOUND_VARIABLE {
                if !scope.contains(&cur) {
                    if computeFv {
                        fvs.insert(Node::from(&cur));
                    } else {
                        return true;
                    }
                }
            } else if cur.isClosure() {
                // add to scope
                let mut boundvars: Vec<TNode> = Vec::new();
                for cn in &cur[0] {
                    if scope.contains(cn) {
                        if checkShadow {
                            *wasShadow = true;
                            return true;
                        }
                    } else {
                        // add to scope if it is not shadowing
                        boundvars.push(cn.clone());
                        scope.insert(cn.clone());
                    }
                }
                // All children after the bound variable list share one visited set
                // for this scope. Push them in reverse so we visit the body first.
                if checkVariablesInternal(
                    (1..cur.getNumChildren())
                        .rev()
                        .map(|i| cur[i].clone())
                        .collect(),
                    fvs,
                    scope,
                    wasShadow,
                    Some(computeFv),
                    Some(checkShadow),
                ) && !computeFv
                {
                    return true;
                }
                // cleanup
                for cn in &boundvars {
                    scope.remove(cn);
                }
            } else {
                if cur.hasOperator() {
                    visit.push(TNode::from(&cur.getOperator()));
                }
                visit.extend(cur.begin().cloned());
            }
        }
    }

    !fvs.is_empty()
}

/// Same as above, without checking for shadowing
fn getVariablesInternal(
    n: &TNode,
    fvs: &mut HashSet<Node>,
    scope: &mut HashSet<TNode>,
    computeFv: Option<bool>,
) -> bool {
    let computeFv = computeFv.unwrap_or(true);
    let mut wasShadow = false;
    checkVariablesInternal(
        vec![n.clone()],
        fvs,
        scope,
        &mut wasShadow,
        Some(computeFv),
        Some(false),
    )
}

/// Whether n contains a bound variable that is free in n.
pub fn hasFreeVar(n: &TNode) -> bool {
    if n.getNumChildren() == 0 {
        return n.getKind() == Kind::BOUND_VARIABLE;
    }
    let mut fvs = HashSet::default();
    let mut scope = HashSet::default();
    getVariablesInternal(n, &mut fvs, &mut scope, Some(false))
}

/// Returns true iff the node n contains a free variable, that is, a node
/// of kind BOUND_VARIABLE that is not bound in n, or a BOUND_VARIABLE that
/// is shadowed (e.g. it is bound twice in the same context).
/// @param n The node under investigation
/// @param wasShadow Set to true if n had a shadowed variable.
/// @return true iff this node contains a free or shadowed variable.
pub fn hasFreeOrShadowedVar(n: &TNode, wasShadow: &mut bool) -> bool {
    // optimization for variables and constants
    if n.getNumChildren() == 0 {
        return n.getKind() == Kind::BOUND_VARIABLE;
    }
    let mut fvs = HashSet::default();
    let mut scope = HashSet::default();
    checkVariablesInternal(
        vec![n.clone()],
        &mut fvs,
        &mut scope,
        wasShadow,
        Some(false),
        Some(true),
    )
}

struct HasClosureTag;
struct HasClosureComputedTag;
attribute!(HasClosureAttr = Attribute<HasClosureTag, bool>);
attribute!(HasClosureComputedAttr = Attribute<HasClosureComputedTag, bool>);

/// Whether n contains a closure, including in its operator.
pub fn hasClosure(n: &Node) -> bool {
    if !n.getAttribute(HasClosureComputedAttr) {
        let mut hasC = n.isClosure();
        if !hasC {
            hasC = n.begin().any(|nc| hasClosure(&Node::from(nc)));
        }
        if !hasC && n.hasOperator() {
            hasC = hasClosure(&n.getOperator());
        }
        n.setAttribute(HasClosureAttr, hasC);
        n.setAttribute(HasClosureComputedAttr, true);
        return hasC;
    }
    n.getAttribute(HasClosureAttr)
}

/// Get the free variables in n, that is, the subterms of n of kind
/// BOUND_VARIABLE that are not bound in n, adds these to fvs.
///
/// NOTE: this method should only be called on terms that do not have shadowing,
/// which is the case if n is rewritten.
///
/// @param n The node under investigation
/// @param fvs The set which free variables are added to
/// @return true iff this node contains a free variable.
pub fn getFreeVariables(n: &TNode, fvs: &mut HashSet<Node>) -> bool {
    let mut scope: HashSet<TNode> = HashSet::default();
    getVariablesInternal(n, fvs, &mut scope, None)
}

/// Return true if n has any free variables in the given scope.
/// @param n The node under investigation
/// @param scope The scope we are considering.
/// @return true iff this node contains a free variable.
pub fn hasFreeVariablesScope(n: &TNode, scope: &mut HashSet<TNode>) -> bool {
    let mut fvs: HashSet<Node> = HashSet::default();
    getVariablesInternal(n, &mut fvs, scope, Some(false))
}

/// Get all variables in n.
/// @param n The node under investigation
/// @param vs The set which free variables are added to
/// @return true iff this node contains a free variable.
pub fn getVariables(n: &TNode, vs: &mut HashSet<Node>) -> bool {
    let mut visited: HashSet<TNode> = HashSet::default();
    getVariables_visited(n, vs, &mut visited)
}

/// Get all variables in n.
/// @param n The node under investigation
/// @param vs The set which free variables are added to
/// @param visited A cache of nodes we have already visited
/// @return true iff this node contains a free variable.
pub fn getVariables_visited(
    n: &TNode,
    vs: &mut HashSet<Node>,
    visited: &mut HashSet<TNode>,
) -> bool {
    let mut visit: Vec<TNode> = Vec::new();
    visit.push(n.clone());
    while let Some(cur) = visit.pop() {
        if !visited.contains(&cur) {
            if cur.isVar() {
                vs.insert(Node::from(&cur));
            } else {
                if cur.hasOperator() {
                    visit.push(TNode::from(&cur.getOperator()));
                }
                visit.extend(cur.begin().cloned());
            }
            visited.insert(cur);
        }
    }

    !vs.is_empty()
}

/// For term n, this function collects the symbols that occur as a subterms
/// of n. A symbol is a variable that does not have kind BOUND_VARIABLE.
/// @param n The node under investigation
/// @param syms The set which the symbols of n are added to
pub fn getSymbols(n: &TNode, syms: &mut HashSet<Node>) {
    let mut visited: HashSet<TNode> = HashSet::default();
    getSymbols_visited(n, syms, &mut visited);
}

/// For term n, this function collects the symbols that occur as a subterms
/// of n. A symbol is a variable that does not have kind BOUND_VARIABLE.
/// @param n The node under investigation
/// @param syms The set which the symbols of n are added to
/// @param visited A cache to be used for visited nodes.
pub fn getSymbols_visited(n: &TNode, syms: &mut HashSet<Node>, visited: &mut HashSet<TNode>) {
    let mut visit: Vec<TNode> = Vec::new();
    visit.push(n.clone());
    while let Some(cur) = visit.pop() {
        if !visited.contains(&cur) {
            visited.insert(cur.clone());
            if cur.isVar() && cur.getKind() != Kind::BOUND_VARIABLE {
                syms.insert(Node::from(&cur));
            }
            if cur.hasOperator() {
                visit.push(TNode::from(&cur.getOperator()));
            }
            visit.extend(cur.begin().cloned());
        }
    }
}

/// For term n, this function collects the subterms of n whose kind is k.
/// @param n The node under investigation
/// @param k The kind we are considering
/// @param topLevel If true, we collect only the top-level subterms with kind k.
/// @param ts The set which the symbols of n are added to
pub fn getKindSubterms(n: &TNode, k: Kind, topLevel: bool, ts: &mut HashSet<Node>) {
    let mut visited: HashSet<TNode> = HashSet::default();
    let mut visit: Vec<TNode> = vec![n.clone()];
    while let Some(cur) = visit.pop() {
        if !visited.contains(&cur) {
            visited.insert(cur.clone());
            if cur.getKind() == k {
                ts.insert(Node::from(&cur));
                if topLevel {
                    // only considering top-level applications
                    continue;
                }
            }
            if cur.hasOperator() {
                visit.push(TNode::from(&cur.getOperator()));
            }
            visit.extend(cur.begin().cloned());
        }
    }
}

/// Get types in node n.
/// @param n The node under investigation
/// @param types The set which component types are added to.
pub fn getTypes(n: &TNode, types: &mut HashSet<TypeNode>) {
    let mut visited: HashSet<TNode> = HashSet::default();
    getTypes_visited(n, types, &mut visited);
}

/// Get types in node n.
/// @param n The node under investigation
/// @param types The set which component types are added to.
/// @param visited A cache to be used for visited nodes.
pub fn getTypes_visited(n: &TNode, types: &mut HashSet<TypeNode>, visited: &mut HashSet<TNode>) {
    let mut visit: Vec<TNode> = Vec::new();
    visit.push(n.clone());
    while let Some(cur) = visit.pop() {
        if !visited.contains(&cur) {
            visited.insert(cur.clone());
            types.insert(cur.getType(None));
            // special cases where the type is not part of the AST
            if cur.getKind() == Kind::CARDINALITY_CONSTRAINT {
                types.insert(
                    cur.getOperator()
                        .getConst::<CardinalityConstraint>()
                        .getType()
                        .clone(),
                );
            }
            visit.extend(cur.begin().cloned());
        }
    }
}

/// Get component types in type t. This adds all types that are subterms of t
/// when viewed as a term. For example, if t is (Array T1 T2), then
/// (Array T1 T2), T1 and T2 are component types of t.
/// @param t The type node under investigation
/// @param types The set which component types are added to.
pub fn getComponentTypes(t: &TypeNode, types: &mut HashSet<TypeNode>) {
    let mut toProcess: Vec<TypeNode> = Vec::new();
    toProcess.push(t.clone());
    while let Some(curr) = toProcess.pop() {
        // if not already visited
        if !types.contains(&curr) {
            types.insert(curr.clone());
            // get component types from the children
            for i in 0..curr.getNumChildren() {
                toProcess.push(curr.index(i));
            }
        }
    }
}

/// match
///
/// Given two terms `n1` and `n2` containing free variables, match returns true
/// if `n2` is an instance of `n1`. In which case, `subs` is a mapping from the
/// free variables in `n1` to corresponding terms in `n2` such that:
///
/// n1 * subs = n2 (where * denotes application of substitution).
///
/// For example, given:
/// n1 = (+ a (* x 2)) (x denotes a free variable)
/// n2 = (+ a (* b 2))
/// a call to match should return `true` with subs = {(x, b)}
///
/// @param n1 the term (containing free vars) to compare an instance term
/// against
/// @param n2 the instance term in question
/// @param subs the mapping from free vars in `n1` to terms in `n2`
/// @return whether or not `n2` is an instance of `n1`
pub fn r#match(x: &Node, y: &Node, subs: &mut HashMap<Node, Node>) -> bool {
    let mut visited: HashSet<(TNode, TNode)> = HashSet::default();
    let mut stack: Vec<(TNode, TNode)> = vec![(TNode::from(x), TNode::from(y))];
    while let Some(curr) = stack.pop() {
        if curr.0 == curr.1 {
            // holds trivially
            continue;
        }
        if visited.contains(&curr) {
            // already processed
            continue;
        }
        visited.insert(curr.clone());
        if curr.0.getNumChildren() == 0 {
            if !curr.0.getType(None).isComparableTo(&curr.1.getType(None)) {
                // the two subterms have different types
                return false;
            }
            // if the two subterms are not equal and the first one is a bound
            // variable...
            if curr.0.getKind() == Kind::BOUND_VARIABLE {
                // and we have not seen this variable before...
                match subs.get(&Node::from(&curr.0)) {
                    None => {
                        // add the two subterms to `sub`
                        subs.insert(Node::from(&curr.0), Node::from(&curr.1));
                    }
                    Some(s) => {
                        // if we saw this variable before, make sure that (now and before) it
                        // maps to the same subterm
                        if curr.1 != *s {
                            return false;
                        }
                    }
                }
            } else {
                // the two subterms are not equal
                return false;
            }
        } else {
            // if the two subterms are not equal, make sure that their operators are
            // equal
            // we compare operators instead of kinds because different terms may have
            // the same kind (both `(id x)` and `(square x)` have kind APPLY_UF)
            // since many builtin operators like `ADD` allow arbitrary number of
            // arguments, we also need to check if the two subterms have the same
            // number of children
            if curr.0.getNumChildren() != curr.1.getNumChildren()
                || curr.0.getOperator() != curr.1.getOperator()
            {
                return false;
            }
            // recurse on children
            for i in 0..curr.0.getNumChildren() {
                stack.push((curr.0[i].clone(), curr.1[i].clone()));
            }
        }
    }
    true
}

/// For each subterm of n1 and n2 at the same position that have different
/// operators, we add the corresponding equality to eqs.
///
/// Additionally, we use an isHo flag to determine if we are traversing
/// operators. As an example of the difference:
/// Given n1 = (f (g a) b), n2 = (f (h b) c),
/// If isHo is false, we return eqs = { b = c, (g a) = (h b) }.
/// If isHo is true, we return eqs = { b = c, g = h, a = b }.
///
/// This method will never traverse binders that have disequal variable lists.
///
/// Intuitively, this method returns a set of equalities that suffices to
/// show that n1 rewrites to n2 using the "term conversion proof generator"
/// which is configured to rewrite operators iff isHo is true.
///
/// @param n1 the term (containing free vars) to compare an instance term
/// against
/// @param n2 the instance term in question
/// @param eqs The list of equalities we are populating.
/// @param isHo If true, we consider matching on operators. This means that
/// an APPLY_UF with distinct operators with the same type will be added as
/// a match condition.
pub fn getConversionConditions(n1: &Node, n2: &Node, eqs: &mut Vec<Node>, isHo: bool) {
    let mut visited: HashSet<(TNode, TNode)> = HashSet::default();
    let mut stack: Vec<(TNode, TNode)> = vec![(TNode::from(n1), TNode::from(n2))];
    while let Some(curr) = stack.pop() {
        if curr.0 == curr.1 {
            // holds trivially
            continue;
        }
        Assert!(curr.0.getType(None) == curr.1.getType(None));
        if visited.contains(&curr) {
            // already processed
            continue;
        }
        visited.insert(curr.clone());
        let mut rec = false;
        if curr.0.getNumChildren() > 0 && curr.0.getNumChildren() == curr.1.getNumChildren() {
            let prevSize = stack.len();
            if curr.0.getOperator() == curr.1.getOperator() {
                if curr.0.isClosure() {
                    // only recurse if equal variable lists
                    rec = curr.0[0] == curr.1[0];
                } else {
                    rec = true;
                }
            } else if isHo
                && curr.0.getKind() == Kind::APPLY_UF
                && curr.1.getKind() == Kind::APPLY_UF
            {
                rec = true;
                // if isHo, we recurse on distinct operators with the same type
                // note that it is redundant to check type here, as we check the
                // types of arguments below and undo if necessary
                stack.push((
                    TNode::from(&curr.0.getOperator()),
                    TNode::from(&curr.1.getOperator()),
                ));
            }
            if rec {
                // recurse on children
                for i in 0..curr.0.getNumChildren() {
                    // if there is a type mismatch, we can't unify
                    if curr.0[i].getType(None) != curr.1[i].getType(None) {
                        stack.truncate(prevSize);
                        rec = false;
                        break;
                    }
                    stack.push((curr.0[i].clone(), curr.1[i].clone()));
                }
            }
        }
        if !rec {
            eqs.push(Node::from(&curr.0).eqNode(&curr.1));
        }
    }
}

/// Is the top symbol of cur a Boolean connective?
pub fn isBooleanConnective(cur: &TNode) -> bool {
    let k = cur.getKind();
    k == Kind::NOT
        || k == Kind::IMPLIES
        || k == Kind::AND
        || k == Kind::OR
        || (k == Kind::ITE && cur.getType(None).isBoolean())
        || k == Kind::XOR
        || (k == Kind::EQUAL && cur[0].getType(None).isBoolean())
}

/// Whether a non-negated Boolean formula is treated as an atom by the
/// justification heuristic. Boolean variables and constants are atoms here.
pub fn isTheoryAtom(n: &TNode) -> bool {
    let kind = n.getKind();
    Assert!(kind != Kind::NOT);
    !matches!(
        kind,
        Kind::AND | Kind::OR | Kind::IMPLIES | Kind::ITE | Kind::XOR
    ) && (kind != Kind::EQUAL || !n[0].getType(None).isBoolean())
}

struct HasAbstractSubtermTag;
struct HasAbstractSubtermComputedTag;
attribute!(
    /// Attribute true for expressions that have subterms with abstract type
    AbstractSubtermVarAttr = Attribute<HasAbstractSubtermTag, bool>
);
attribute!(HasAbstractSubtermComputedAttr = Attribute<HasAbstractSubtermComputedTag, bool>);

/// Returns true iff the node n contains a subterm with abstract type.
/// @param n The node under investigation
/// @return true iff this node contains a subterm with abstract type
pub fn hasAbstractSubterm(n: &TNode) -> bool {
    if !n.getAttribute(HasAbstractSubtermComputedAttr) {
        let mut hasAbs = false;
        if n.getType(None).isAbstract() {
            hasAbs = true;
        } else {
            for i in n {
                if hasAbstractSubterm(i) {
                    hasAbs = true;
                    break;
                }
            }
        }
        if !hasAbs && n.hasOperator() {
            hasAbs = hasAbstractSubterm(&n.getOperator());
        }
        n.setAttribute(AbstractSubtermVarAttr, hasAbs);
        n.setAttribute(HasAbstractSubtermComputedAttr, true);
        return hasAbs;
    }
    n.getAttribute(AbstractSubtermVarAttr)
}
