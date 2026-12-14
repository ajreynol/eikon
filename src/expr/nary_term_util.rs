//! Port of src/expr/nary_term_util.{h,cpp}.
//!
//! N-ary term utilities: list variables, which RARE rules use for the
//! arguments of n-ary operators, and substitution with list semantics.
//!
//! eikon: without bags (docs/porting.md, "Safe mode decides the scope"), so
//! `narySubstitute` evaluates `@set.empty_of_type` and `@seq.empty_of_type`
//! only. The overload with a visited cache is `narySubstitute_visited`.

use std::collections::BTreeMap;

use crate::expr::aci_norm::getNullTerminator;
use crate::expr::emptyset::EmptySet;
use crate::expr::kind::Kind;
use crate::expr::metakind::MetaKind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm;
use crate::expr::node_manager::NodeManager;
use crate::expr::sort_to_term::SortToTerm;
use crate::theory::strings::word::Word;
use crate::util::hash::{HashMap, HashSet};
use crate::{Assert, attribute};

struct IsListTag;
attribute!(IsListAttr = Attribute<IsListTag, bool>);

/// Mark variable as list
pub fn markListVar(fv: &TNode) {
    Assert!(fv.isVar());
    fv.setAttribute(IsListAttr, true);
}

/// Is list variable
pub fn isListVar(fv: &TNode) -> bool {
    fv.getAttribute(IsListAttr)
}

/// Contains list variable
pub fn hasListVar(n: &TNode) -> bool {
    let mut visited: HashSet<TNode> = HashSet::default();
    let mut visit: Vec<TNode> = vec![n.clone()];
    loop {
        let cur = visit.pop().unwrap();
        if !visited.contains(&cur) {
            visited.insert(cur.clone());
            if isListVar(&cur) {
                return true;
            }
            visit.extend(cur.begin().cloned());
        }
        if visit.is_empty() {
            break;
        }
    }
    false
}

/// Compute list variable context
/// Stores (one of the) parents for each list variable in n, or fail if a list
/// variable occurs beneath parents that have different kinds.
pub fn getListVarContext(n: &TNode, context: &mut BTreeMap<Node, Node>) -> bool {
    let mut visited: HashSet<TNode> = HashSet::default();
    let mut visit: Vec<TNode> = vec![n.clone()];
    loop {
        let cur = visit.pop().unwrap();
        if !visited.contains(&cur) {
            visited.insert(cur.clone());
            if isListVar(&cur) {
                // top-level list variable, undefined
                return false;
            }
            for cn in cur.begin() {
                if isListVar(cn) {
                    let cnn = Node::from(cn);
                    match context.get(&cnn) {
                        None => {
                            if !NodeManager::isNAryKind(cur.getKind()) {
                                return false;
                            }
                            context.insert(cnn, Node::from(&cur));
                        }
                        Some(p) if p.getKind() != cur.getKind() => {
                            return false;
                        }
                        Some(_) => {}
                    }
                    continue;
                }
                visit.push(cn.clone());
            }
        }
        if visit.is_empty() {
            break;
        }
    }
    true
}

/// Substitution with list semantics.
/// Handles mixtures of list / non-list variables in vars.
/// List variables are mapped to SEXPR whose children are the list to substitute.
///
/// @param src The term to substitute
/// @param vars The domain of the substitution
/// @param subs The range of the substitution
/// @return the substituted term.
pub fn narySubstitute(src: &Node, vars: &[Node], subs: &[Node]) -> Node {
    let mut visited: HashMap<TNode, Node> = HashMap::default();
    narySubstitute_visited(src, vars, subs, &mut visited)
}

/// Same as above, with visited cache.
///
/// @param src The term to substitute
/// @param vars The domain of the substitution
/// @param subs The range of the substitution
/// @return the substituted term.
pub fn narySubstitute_visited(
    src: &Node,
    vars: &[Node],
    subs: &[Node],
    visited: &mut HashMap<TNode, Node>,
) -> Node {
    // assumes all variables are list variables
    let nm = src.getNodeManager();
    let mut visit: Vec<TNode> = vec![TNode::from(src)];
    loop {
        let cur = visit.last().unwrap().clone();
        match visited.get(&cur) {
            None => {
                if !node_algorithm::hasBoundVar(&cur) {
                    visited.insert(cur.clone(), Node::from(&cur));
                    visit.pop();
                    if visit.is_empty() {
                        break;
                    }
                    continue;
                }
                // if it is a non-list variable, do the replacement
                if let Some(d) = vars.iter().position(|v| *v == cur)
                    && !isListVar(&TNode::from(&vars[d]))
                {
                    visited.insert(cur.clone(), subs[d].clone());
                    continue;
                }
                visited.insert(cur.clone(), Node::null());
                visit.extend(cur.begin().cloned());
                continue;
            }
            Some(v) => {
                let v = v.clone();
                visit.pop();
                if v.isNull() {
                    let mut ret = Node::from(&cur);
                    let mut childChanged = false;
                    let mut children: Vec<Node> = Vec::new();
                    for cn in cur.begin() {
                        // if it is a list variable, insert the corresponding list as children;
                        if let Some(d) = vars.iter().position(|v| *v == *cn) {
                            childChanged = true;
                            Assert!(d < subs.len());
                            let sd = &subs[d];
                            if isListVar(&TNode::from(&vars[d])) {
                                Assert!(sd.getKind() == Kind::SEXPR);
                                // add its children
                                children.extend(sd.begin().map(Node::from));
                            } else {
                                children.push(sd.clone());
                            }
                            continue;
                        }
                        let it = visited.get(cn);
                        Assert!(it.is_some());
                        let it = it.unwrap();
                        Assert!(!it.isNull());
                        childChanged = childChanged || *cn != *it;
                        children.push(it.clone());
                    }
                    if childChanged {
                        if children.len() != cur.getNumChildren() {
                            // n-ary operators cannot be parameterized
                            Assert!(cur.getMetaKind() != MetaKind::PARAMETERIZED);
                            if children.is_empty() {
                                ret = getNullTerminator(&nm, cur.getKind(), &cur.getType(None));
                                // if we don't know the null terminator, just return null now
                                if ret.isNull() {
                                    return ret;
                                }
                            } else {
                                ret = if children.len() == 1 {
                                    children[0].clone()
                                } else {
                                    nm.mkNode(cur.getKind(), &children)
                                };
                            }
                        } else {
                            if cur.getMetaKind() == MetaKind::PARAMETERIZED {
                                children.insert(0, cur.getOperator());
                            }
                            let k = cur.getKind();
                            // We treat @set.empty_of_type, @seq.empty_of_type, @type_of as
                            // macros in this method, meaning they are immediately evaluated
                            // as soon as RARE rules are instantiated.
                            match k {
                                Kind::SET_EMPTY_OF_TYPE | Kind::SEQ_EMPTY_OF_TYPE => {
                                    if children[0].getKind() == Kind::SORT_TO_TERM {
                                        let tn =
                                            children[0].getConst::<SortToTerm>().getType().clone();
                                        if k == Kind::SET_EMPTY_OF_TYPE {
                                            ret = nm.mkConst(&EmptySet::new(&tn));
                                        } else {
                                            Assert!(k == Kind::SEQ_EMPTY_OF_TYPE);
                                            ret = Word::mkEmptyWord(&tn);
                                        }
                                    } else {
                                        ret = nm.mkNode(k, &children);
                                    }
                                }
                                Kind::TYPE_OF => {
                                    ret = nm.mkConst(&SortToTerm::new(&children[0].getType(None)));
                                }
                                _ => {
                                    ret = nm.mkNode(k, &children);
                                }
                            }
                        }
                    }
                    visited.insert(cur.clone(), ret);
                }
            }
        }
        if visit.is_empty() {
            break;
        }
    }
    Assert!(visited.contains_key(&TNode::from(src)));
    Assert!(!visited[&TNode::from(src)].isNull());
    visited[&TNode::from(src)].clone()
}
