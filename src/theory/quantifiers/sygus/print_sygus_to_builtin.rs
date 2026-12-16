//! Port of src/theory/quantifiers/sygus/print_sygus_to_builtin.{h,cpp}.
//!
//! Sygus to builtin

use crate::base::ostream::stringstream;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::theory::datatypes::sygus_datatype_utils as dutils;
use crate::theory::datatypes::theory_datatypes_utils as utils;
use crate::util::hash::HashMap;
use crate::{Assert, Kind, stream};

/// Similar to sygusToBuiltin in sygus_datatypes_utils, but additionally
/// annotates terms with the grammar that orginate from.
///
/// Note that this method generates a node that is of kind RAW_SYMBOL. It
/// should only be printed, and not inspected.
///
/// For example, for this grammar:
/// ```text
/// (synth-fun f () Int
///   ((a Int) (b Int))
///   ((a Int (1 (+ a b) ))
///    (b Int (1 3)))
/// ```
///
/// Given input the sygus datatype term (a_PLUS a_1 b_1), this method returns
/// a node that prints as:
///   (! (+ (! 1 :gterm a) (! 1 :gterm b)) :gterm a)
pub fn getPrintableSygusToBuiltin(n: &Node) -> Node {
    let mut visited: HashMap<TNode, Node> = HashMap::default();
    let mut visit: Vec<TNode> = vec![TNode::from(n)];
    while let Some(cur) = visit.pop() {
        match visited.get(&cur) {
            None => {
                // only recurse on constructors
                if cur.getKind() == Kind::APPLY_CONSTRUCTOR {
                    visited.insert(cur.clone(), Node::null());
                    visit.push(cur.clone());
                    for cn in cur.begin() {
                        visit.push(cn.clone());
                    }
                } else {
                    visited.insert(cur.clone(), Node::from(&cur));
                }
            }
            Some(v) if v.isNull() => {
                let mut ret = Node::from(&cur);
                Assert!(cur.getKind() == Kind::APPLY_CONSTRUCTOR);
                let dt = cur.getType(None).getDType();
                // only applies to sygus datatypes
                if dt.isSygus() {
                    let mut children: Vec<Node> = Vec::new();
                    for cn in cur.begin() {
                        let it = visited.get(cn);
                        Assert!(it.is_some());
                        Assert!(!it.expect("visited above").isNull());
                        children.push(it.expect("visited above").clone());
                    }
                    let index = utils::indexOf(&cur.getOperator());
                    // mkSygusTerm, beta-reduced and external version
                    ret = dutils::mkSygusTerm(&dt, index as u32, &children, Some(true), Some(true));
                    // then, annotate with the name of the datatype
                    let mut ss = stringstream::new();
                    stream!(&mut ss, "(! ", &ret, " :gterm ", dt.getName(), ")");
                    ret = NodeManager::mkRawSymbol(&ss.str(), &ret.getType(None));
                }
                visited.insert(cur, ret);
            }
            Some(_) => {}
        }
    }
    let key = TNode::from(n);
    Assert!(visited.contains_key(&key));
    Assert!(!visited[&key].isNull());
    visited[&key].clone()
}
