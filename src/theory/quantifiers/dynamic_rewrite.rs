//! Port of src/theory/quantifiers/dynamic_rewrite.{h,cpp}.
//!
//! dynamic_rewriter
//!
//! eikon: the nested class `OpInternalSymTrie` sits beside its class
//! (docs/porting.md, "Conventions"). The class's methods take `&mut self`,
//! as its one owner, the candidate rewrite filter, owns it alone; the
//! equality engine, which cvc5 holds as a member, is in the `Rc` that
//! `EqualityEngine::new` returns. The `Trace` statements are not ported.

use std::collections::BTreeMap;
use std::rc::Rc;

use crate::Assert;
use crate::context::cdlist::CDList;
use crate::context::context::Context;
use crate::expr::kind::Kind;
use crate::expr::node::Node;
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::smt::env::Env;
use crate::theory::uf::equality_engine::EqualityEngine;

type NodeList = CDList<Node>;

/// DynamicRewriter
///
/// This class is given a stream of equalities in calls to addRewrite(...).
/// The goal is to show that a subset of these can be inferred from previously
/// asserted equalities.  For example, a possible set of return values for
/// add rewrite on successive calls is the following:
///
///   addRewrite( x, y ) ---> true
///   addRewrite( f( x ), f( y ) ) ---> false, since we already know x=y
///   addRewrite( x, z ) ---> true
///   addRewrite( x+y, x+z ) ---> false, since we already know y=x=z.
///
/// This class can be used to filter out redundant candidate rewrite rules
/// when using the option sygusRewSynth().
///
/// Currently, this class infers that an equality is redundant using
/// an instance of the equality engine that does congruence over all
/// operators by mapping all operators to uninterpreted ones and doing
/// congruence on APPLY_UF.
///
/// TODO (#1591): Add more advanced technique, e.g. by theory rewriting
/// to show when terms can already be inferred equal.
pub struct DynamicRewriter {
    /// the internal operator symbol trie for this class
    d_ois_trie: BTreeMap<Node, OpInternalSymTrie>,
    /// cache of the above function
    d_term_to_internal: BTreeMap<Node, Node>,
    /// inverse of the above map
    d_internal_to_term: BTreeMap<Node, Node>,
    /// stores congruence closure over terms given to this class.
    d_equalityEngine: Rc<EqualityEngine>,
    /// list of all equalities asserted to equality engine
    d_rewrites: NodeList,
}

impl DynamicRewriter {
    pub fn new(env: &Rc<Env>, c: &Context, name: &str) -> Self {
        let d_equalityEngine = EqualityEngine::new(
            env,
            c,
            &format!("DynamicRewriter::{name}"),
            None,
            true,
            true,
        );
        let d_rewrites = CDList::new(c, None, None);
        d_equalityEngine.addFunctionKind(Kind::APPLY_UF, false, false);
        DynamicRewriter {
            d_ois_trie: BTreeMap::new(),
            d_term_to_internal: BTreeMap::new(),
            d_internal_to_term: BTreeMap::new(),
            d_equalityEngine,
            d_rewrites,
        }
    }

    /// inform this class that the equality a = b holds.
    pub fn addRewrite(&mut self, a: &Node, b: &Node) {
        if a == b {
            return;
        }

        // add to the equality engine
        let ai = self.toInternal(a);
        let bi = self.toInternal(b);
        if ai.isNull() || bi.isNull() {
            return;
        }

        let eq = ai.eqNode(&bi);
        self.d_rewrites.push_back(&eq);
        self.d_equalityEngine.assertEquality(&eq, true, &eq);
        Assert!(self.d_equalityEngine.consistent());
    }

    /// Check whether this class knows that the equality a = b holds.
    pub fn areEqual(&mut self, a: &Node, b: &Node) -> bool {
        if a == b {
            return true;
        }
        // add to the equality engine
        let ai = self.toInternal(a);
        let bi = self.toInternal(b);
        if ai.isNull() || bi.isNull() {
            return false;
        }
        self.d_equalityEngine.addTerm(&ai);
        self.d_equalityEngine.addTerm(&bi);
        self.d_equalityEngine.areEqual(&ai, &bi)
    }

    /// Convert node a to its internal representation, which replaces all
    /// interpreted operators in a by a unique uninterpreted symbol.
    pub fn toInternal(&mut self, a: &Node) -> Node {
        if let Some(it) = self.d_term_to_internal.get(a) {
            return it.clone();
        }
        let mut ret = a.clone();

        if !a.isVar() {
            let mut children: Vec<Node> = Vec::new();
            if a.hasOperator() {
                let mut op = a.getOperator();
                if a.getKind() != Kind::APPLY_UF {
                    op = self.d_ois_trie.entry(op).or_default().getSymbol(a);
                    // if this term involves an argument that is not of first class type,
                    // we cannot reason about it. This includes operators like str.in-re.
                    if op.isNull() {
                        return Node::null();
                    }
                }
                children.push(op);
            }
            for ca in a {
                let cai = self.toInternal(&Node::from(ca));
                if cai.isNull() {
                    return Node::null();
                }
                children.push(cai);
            }
            if !children.is_empty() {
                if children.len() == 1 {
                    ret = children[0].clone();
                } else {
                    ret = a.getNodeManager().mkNode(Kind::APPLY_UF, &children);
                }
            }
        }
        self.d_term_to_internal.insert(a.clone(), ret.clone());
        self.d_internal_to_term.insert(ret.clone(), a.clone());
        ret
    }

    /// Convert internal node ai to its original representation. It is the case
    /// that toExternal(toInternal(a))=a. If ai is not a term returned by
    /// toInternal, this method returns null.
    pub fn toExternal(&self, ai: &Node) -> Node {
        if let Some(it) = self.d_internal_to_term.get(ai) {
            return it.clone();
        }
        Node::null()
    }
}

/// index over argument types to function skolems
///
/// The purpose of this trie is to associate a class of interpreted operator
/// with uninterpreted symbols. It is necessary to introduce multiple
/// uninterpreted symbols per interpreted operator since they may be
/// polymorphic. For example, for array select, its associate trie may look
/// like this:
///   d_children[array_type_1]
///     d_children[index_type_1] : k1
///     d_children[index_type_2] : k2
///   d_children[array_type_2]
///     d_children[index_type_1] : k3
#[derive(Default)]
struct OpInternalSymTrie {
    /// the symbol at this node in the trie
    d_sym: Node,
    /// the children of this node in the trie
    d_children: BTreeMap<TypeNode, OpInternalSymTrie>,
}

impl OpInternalSymTrie {
    /// Get the uninterpreted function corresponding to the top-most symbol
    /// of the internal representation of term n. This will return a skolem
    /// of the same type as n.getOperator() if it has one, or of the same type
    /// as n itself otherwise.
    fn getSymbol(&mut self, n: &Node) -> Node {
        let nm = n.getNodeManager();
        let mut ctypes: Vec<TypeNode> = Vec::new();
        for cn in n {
            ctypes.push(cn.getType(None));
        }
        ctypes.push(n.getType(None));

        let mut curr: &mut OpInternalSymTrie = self;
        for ct in &ctypes {
            // cannot handle certain types (e.g. regular expressions or functions)
            if !ct.isFirstClass() {
                return Node::null();
            }
            curr = curr.d_children.entry(ct.clone()).or_default();
        }
        if !curr.d_sym.isNull() {
            return curr.d_sym.clone();
        }
        // make UF operator
        let utype = if ctypes.len() == 1 {
            ctypes[0].clone()
        } else {
            nm.mkFunctionType_sorts(&ctypes)
        };
        let f = NodeManager::mkDummySkolem("ufd", &utype, None);
        curr.d_sym = f.clone();
        f
    }
}
