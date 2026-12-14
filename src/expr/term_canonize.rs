//! Port of src/expr/term_canonize.{h,cpp}.
//!
//! Utilities for constructing canonical terms.
//!
//! The overload of getCanonicalTerm with a visited map is
//! `getCanonicalTerm_visited`, and the private helper is
//! `getCanonicalTerm_count`. The type class callback, which cvc5's caller
//! owns and passes as a pointer, is a `Weak` (docs/porting.md, "Ownership
//! is cvc5's"). Trace output is not ported.

use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::rc::Weak;

use crate::Assert;
use crate::expr::bound_var_id::BoundVarId;
use crate::expr::bound_var_manager::BoundVarManager;
use crate::expr::kind::Kind;
use crate::expr::metakind::MetaKind;
use crate::expr::node::{Node, TNode};
use crate::expr::type_node::TypeNode;
use crate::theory::quantifiers::term_util::TermUtil;

/// Generalization of types. This class is a simple callback for giving
/// identifiers to variables that may be a more fine-grained way of classifying
/// the variable than its type. An example usage of type classes are for
/// distinguishing "list variables" for rewrite rule reconstruction.
pub trait TypeClassCallback {
    /// Return the type class for variable v
    fn getTypeClass(&self, v: &TNode) -> u32;
}

/// TermCanonize
///
/// This class contains utilities for canonizing terms with respect to
/// free variables (which are of kind BOUND_VARIABLE). For example, this
/// class infers that terms like f(BOUND_VARIABLE_1) and f(BOUND_VARIABLE_2)
/// are effectively the same term.
pub struct TermCanonize {
    /// The (optional) type class callback
    d_tcc: Option<Weak<dyn TypeClassCallback>>,
    /// free variables for each type / type class pair
    d_cn_free_var: BTreeMap<(TypeNode, u32), Vec<Node>>,
    /// Map from each free variable above to their index in their respective vector
    d_fvIndex: BTreeMap<Node, usize>,
}

impl TermCanonize {
    /// @param tcc The type class callback. This class will canonize variables in
    /// a way that disinguishes variables that are given different type class
    /// identifiers. Otherwise, this class will assume all variables of the
    /// same type have the same type class.
    pub fn new(tcc: Option<Weak<dyn TypeClassCallback>>) -> TermCanonize {
        TermCanonize {
            d_tcc: tcc,
            d_cn_free_var: BTreeMap::new(),
            d_fvIndex: BTreeMap::new(),
        }
    }

    /// get term order
    ///
    /// Returns true if a < b in the strict term ordering used by this class,
    /// and false if a and b are equal. This can be used as a comparator for
    /// std::sort.
    ///
    /// Bound variables precede all other nodes. Two bound variables are compared
    /// using the built-in node ordering.
    ///
    /// For all other nodes, compare their operators using the built-in node
    /// ordering, using the node itself when it has no operator (e.g. a constant
    /// or a free variable). If these are equal, the node with fewer children
    /// comes first. If the numbers of children are also equal, recursively
    /// compare the first pair of distinct children, from left to right. If all
    /// children are equal, return false.
    pub fn getTermOrder(&self, a: &Node, b: &Node) -> bool {
        if a.getKind() == Kind::BOUND_VARIABLE {
            if b.getKind() == Kind::BOUND_VARIABLE {
                // just use builtin node comparison
                return a < b;
            }
            return true;
        }
        if b.getKind() != Kind::BOUND_VARIABLE {
            let aop = if a.hasOperator() {
                a.getOperator()
            } else {
                a.clone()
            };
            let bop = if b.hasOperator() {
                b.getOperator()
            } else {
                b.clone()
            };
            if aop == bop {
                if a.getNumChildren() == b.getNumChildren() {
                    for i in 0..a.getNumChildren() {
                        if a[i] != b[i] {
                            // first distinct child determines the ordering
                            return self.getTermOrder(&Node::from(&a[i]), &Node::from(&b[i]));
                        }
                    }
                } else {
                    return a.getNumChildren() < b.getNumChildren();
                }
            } else {
                return aop < bop;
            }
        }
        false
    }

    /// Get canonical free variable #i of type tn and type class tc.
    ///
    /// @param tn The type of the variable.
    /// @param i The index of the variable within its type / type class pair.
    /// @param tc The type class identifier, as returned by TypeClassCallback.
    /// Different type classes have distinct canonical variables even for the
    /// same type and index. The default is 0, the type class used when no callback
    /// is provided.
    pub fn getCanonicalFreeVar(&mut self, tn: &TypeNode, i: usize, tc: Option<u32>) -> Node {
        let tc = tc.unwrap_or(0);
        Assert!(!tn.isNull());
        let key = (tn.clone(), tc);
        let tvars = self.d_cn_free_var.entry(key).or_default();
        while tvars.len() <= i {
            let os = if tn.isFunction() {
                format!("f{i}")
            } else {
                let typ_name = tn.toString();
                let typ_name = typ_name.trim_start_matches('(');
                format!("{}{i}", typ_name.chars().next().unwrap_or_default())
            };
            let nm = tn.getNodeManager();
            let bvm = nm.getBoundVarManager();
            let cacheVal = BoundVarManager::getCacheValue_index(
                &TNode::from(&BoundVarManager::getCacheValue_int(&nm, tc as usize)),
                i,
            );
            let x = bvm.mkBoundVar_name(BoundVarId::TERM_CANONIZE, &cacheVal, &os, tn);
            self.d_fvIndex.insert(x.clone(), tvars.len());
            tvars.push(x);
        }
        tvars[i].clone()
    }

    /// Return the range of the free variable in the above map, or 0 if it does not
    /// exist.
    pub fn getIndexForFreeVariable(&self, v: &Node) -> usize {
        self.d_fvIndex.get(v).copied().unwrap_or(0)
    }

    /// get canonical term
    ///
    /// This returns a canonical (alpha-equivalent) version of n, where
    /// bound variables in n may be replaced by other ones, and arguments of
    /// commutative operators of n may be sorted (if apply_torder is true). If
    /// doHoVar is true, we also canonicalize bound variables that occur in
    /// operators.
    ///
    /// In detail, we replace bound variables in n so the the leftmost occurrence
    /// of a bound variable for type T is the first canonical free variable for T,
    /// the second leftmost is the second, and so on, for each type T.
    pub fn getCanonicalTerm(
        &mut self,
        n: &TNode,
        apply_torder: Option<bool>,
        doHoVar: Option<bool>,
    ) -> Node {
        let mut var_count = BTreeMap::new();
        let mut visited = BTreeMap::new();
        self.getCanonicalTerm_count(
            n,
            apply_torder.unwrap_or(false),
            doHoVar.unwrap_or(true),
            &mut var_count,
            &mut visited,
        )
    }

    /// Same as above but tracks visited map, mapping subterms of n to their
    /// canonical forms.
    pub fn getCanonicalTerm_visited(
        &mut self,
        n: &TNode,
        visited: &mut BTreeMap<TNode, Node>,
        apply_torder: Option<bool>,
        doHoVar: Option<bool>,
    ) -> Node {
        let mut var_count = BTreeMap::new();
        self.getCanonicalTerm_count(
            n,
            apply_torder.unwrap_or(false),
            doHoVar.unwrap_or(true),
            &mut var_count,
            visited,
        )
    }

    /// Get type class
    fn getTypeClass(&self, v: &TNode) -> u32 {
        match &self.d_tcc {
            None => 0,
            Some(tcc) => tcc
                .upgrade()
                .expect("the type class callback is gone")
                .getTypeClass(v),
        }
    }

    /// get canonical term
    ///
    /// This is a helper function for getCanonicalTerm above. We maintain a
    /// counter of how many variables we have allocated for each type (var_count),
    /// and a cache of visited nodes (visited).
    fn getCanonicalTerm_count(
        &mut self,
        n: &TNode,
        apply_torder: bool,
        doHoVar: bool,
        var_count: &mut BTreeMap<(TypeNode, u32), u32>,
        visited: &mut BTreeMap<TNode, Node>,
    ) -> Node {
        if let Some(it) = visited.get(n) {
            return it.clone();
        }

        if n.getKind() == Kind::BOUND_VARIABLE {
            let tc = self.getTypeClass(n);
            let tn = n.getType(None);
            let key = (tn.clone(), tc);
            // allocate variable
            let c = var_count.entry(key).or_insert(0);
            let vn = *c;
            *c += 1;
            let fv = self.getCanonicalFreeVar(&tn, vn as usize, Some(tc));
            visited.insert(n.clone(), fv.clone());
            return fv;
        } else if n.getNumChildren() > 0 {
            // collect children
            let mut cchildren: Vec<Node> = n.begin().map(Node::from).collect();
            // now make canonical
            for c in cchildren.iter_mut() {
                *c = self.getCanonicalTerm_count(
                    &TNode::from(&*c),
                    apply_torder,
                    doHoVar,
                    var_count,
                    visited,
                );
            }
            // if applicable, sort by term order
            if apply_torder && TermUtil::isComm(n.getKind(), None) {
                cchildren.sort_by(|i, j| {
                    if self.getTermOrder(i, j) {
                        Ordering::Less
                    } else if self.getTermOrder(j, i) {
                        Ordering::Greater
                    } else {
                        Ordering::Equal
                    }
                });
            }
            if n.getMetaKind() == MetaKind::PARAMETERIZED {
                let mut op = n.getOperator();
                if doHoVar {
                    op = self.getCanonicalTerm_count(
                        &TNode::from(&op),
                        apply_torder,
                        doHoVar,
                        var_count,
                        visited,
                    );
                }
                cchildren.insert(0, op);
            }
            let ret = n.getNodeManager().mkNode(n.getKind(), &cchildren);
            visited.insert(n.clone(), ret.clone());
            return ret;
        }
        Node::from(n)
    }
}
