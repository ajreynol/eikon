//! Port of src/theory/quantifiers/inst_match_trie.{h,cpp}.
//!
//! Inst match trie class.
//!
//! The children of a context-dependent trie are `Box`es in a `RefCell`, as
//! the trie is shared through `Rc`s in context-dependent maps; cvc5 deletes
//! them in its destructor, which dropping does here. The ordering of an
//! ordered trie, which its user owns, is an `Rc`. The `print` methods, which
//! nothing calls, are left out (docs/cvc5-changes.md, "Code that nothing
//! reaches").

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

use crate::Assert;
use crate::context::cdo::CDO;
use crate::context::context::Context;
use crate::expr::node::Node;

/// Inst match trie, a trie of instantiations.
#[derive(Default)]
pub struct InstMatchTrie {
    /// the data
    pub d_data: BTreeMap<Node, InstMatchTrie>,
}

/// index ordering for inst match trie
#[derive(Default)]
pub struct ImtIndexOrder {
    pub d_order: Vec<u32>,
}

impl InstMatchTrie {
    pub fn new() -> Self {
        Self::default()
    }

    /// exists inst match
    /// This method considers the entry given by m, starting at the given
    /// index. The domain of m is the bound variables of quantified formula q.
    /// It returns true if (the suffix) of m exists in this trie.
    /// If modEq is true, we check for duplication modulo equality the current
    /// equalities in the equality engine of qs.
    pub fn existsInstMatch(
        &mut self,
        q: &Node,
        m: &[Node],
        imtio: Option<&ImtIndexOrder>,
        index: Option<u32>,
    ) -> bool {
        !self.addInstMatch(q, m, imtio, Some(true), index)
    }

    /// add inst match
    /// This method adds (the suffix of) m starting at the given index to this
    /// trie, and returns true if and only if m did not already occur in this
    /// trie. The domain of m is the bound variables of quantified formula q.
    pub fn addInstMatch(
        &mut self,
        f: &Node,
        m: &[Node],
        imtio: Option<&ImtIndexOrder>,
        onlyExist: Option<bool>,
        index: Option<u32>,
    ) -> bool {
        let onlyExist = onlyExist.unwrap_or(false);
        let index = index.unwrap_or(0);
        if index as usize == f[0].getNumChildren()
            || imtio.is_some_and(|o| index as usize == o.d_order.len())
        {
            return false;
        }
        let i_index = match imtio {
            Some(o) => o.d_order[index as usize],
            None => index,
        };
        let n = m[i_index as usize].clone();
        if let Some(it) = self.d_data.get_mut(&n) {
            let ret = it.addInstMatch(f, m, imtio, Some(onlyExist), Some(index + 1));
            if !onlyExist || !ret {
                return ret;
            }
        }
        if !onlyExist {
            self.d_data.entry(n).or_default().addInstMatch(
                f,
                m,
                imtio,
                Some(false),
                Some(index + 1),
            );
        }
        true
    }

    /// Adds the instantiations for q into insts.
    pub fn getInstantiations(&self, q: &Node, insts: &mut Vec<Vec<Node>>) {
        let mut terms: Vec<Node> = Vec::new();
        self.getInstantiations_terms(q, insts, &mut terms);
    }

    /// clear the data of this class
    pub fn clear(&mut self) {
        self.d_data.clear();
    }

    /// Helper for getInstantiations.
    fn getInstantiations_terms(&self, q: &Node, insts: &mut Vec<Vec<Node>>, terms: &mut Vec<Node>) {
        if terms.len() == q[0].getNumChildren() {
            insts.push(terms.clone());
        } else {
            for (k, d) in &self.d_data {
                terms.push(k.clone());
                d.getInstantiations_terms(q, insts, terms);
                terms.pop();
            }
        }
    }
}

/// trie for InstMatch objects
///
/// This is a context-dependent version of the above class.
pub struct CDInstMatchTrie {
    /// the data
    d_data: RefCell<BTreeMap<Node, Box<CDInstMatchTrie>>>,
    /// is valid
    d_valid: CDO<bool>,
}

impl CDInstMatchTrie {
    pub fn new(c: &Context) -> Self {
        Self {
            d_data: RefCell::new(BTreeMap::new()),
            d_valid: CDO::new(c, Some(&false)),
        }
    }

    /// exists inst match
    /// This method considers the entry given by m, starting at the given
    /// index. The domain of m is the bound variables of quantified formula q.
    /// It returns true if (the suffix) of m exists in this trie.
    pub fn existsInstMatch(
        &self,
        context: &Context,
        q: &Node,
        m: &[Node],
        index: Option<u32>,
    ) -> bool {
        !self.addInstMatch(context, q, m, index, Some(true))
    }

    /// add inst match
    /// This method adds (the suffix of) m starting at the given index to this
    /// trie, and returns true if and only if m did not already occur in this
    /// trie. The domain of m is the bound variables of quantified formula q.
    pub fn addInstMatch(
        &self,
        context: &Context,
        f: &Node,
        m: &[Node],
        index: Option<u32>,
        onlyExist: Option<bool>,
    ) -> bool {
        let index = index.unwrap_or(0);
        let onlyExist = onlyExist.unwrap_or(false);
        let mut reset = false;
        if !*self.d_valid.get() {
            if onlyExist {
                return true;
            }
            self.d_valid.set(&true);
            reset = true;
        }
        if index as usize == f[0].getNumChildren() {
            return reset;
        }
        let n = m[index as usize].clone();
        {
            let data = self.d_data.borrow();
            if let Some(it) = data.get(&n) {
                let ret = it.addInstMatch(context, f, m, Some(index + 1), Some(onlyExist));
                if !onlyExist || !ret {
                    return reset || ret;
                }
            }
        }
        if !onlyExist {
            let imt = Box::new(CDInstMatchTrie::new(context));
            Assert!(!self.d_data.borrow().contains_key(&n));
            imt.addInstMatch(context, f, m, Some(index + 1), Some(false));
            self.d_data.borrow_mut().insert(n, imt);
        }
        true
    }

    /// Adds the instantiations for q into insts.
    pub fn getInstantiations(&self, q: &Node, insts: &mut Vec<Vec<Node>>) {
        let mut terms: Vec<Node> = Vec::new();
        self.getInstantiations_terms(q, insts, &mut terms);
    }

    /// Helper for getInstantiations.
    fn getInstantiations_terms(&self, q: &Node, insts: &mut Vec<Vec<Node>>, terms: &mut Vec<Node>) {
        if !*self.d_valid.get() {
            // do nothing
        } else if terms.len() == q[0].getNumChildren() {
            insts.push(terms.clone());
        } else {
            for (k, d) in self.d_data.borrow().iter() {
                terms.push(k.clone());
                d.getInstantiations_terms(q, insts, terms);
                terms.pop();
            }
        }
    }
}

/// inst match trie ordered
///
/// This is an ordered version of the context-independent instantiation match
/// trie. It stores a variable order and a base InstMatchTrie.
pub struct InstMatchTrieOrdered {
    /// the index order that is used for this trie
    d_imtio: Rc<ImtIndexOrder>,
    /// the data of this class
    d_imt: InstMatchTrie,
}

impl InstMatchTrieOrdered {
    pub fn new(imtio: &Rc<ImtIndexOrder>) -> Self {
        Self {
            d_imtio: imtio.clone(),
            d_imt: InstMatchTrie::new(),
        }
    }

    /// get the ordering
    pub fn getOrdering(&self) -> &Rc<ImtIndexOrder> {
        &self.d_imtio
    }

    /// get the trie data
    ///
    /// eikon: lent immutably, as its one user (InstMatchGeneratorMulti) only
    /// reads it.
    pub fn getTrie(&self) -> &InstMatchTrie {
        &self.d_imt
    }

    /// add match m for quantified formula q
    ///
    /// This method returns true if the match is new, false otherwise.
    pub fn addInstMatch(&mut self, q: &Node, m: &[Node]) -> bool {
        self.d_imt
            .addInstMatch(q, m, Some(&self.d_imtio), None, None)
    }

    /// returns true if this trie contains m
    ///
    /// This method returns true if the match is new, false otherwise.
    pub fn existsInstMatch(&mut self, q: &Node, m: &[Node]) -> bool {
        self.d_imt.existsInstMatch(q, m, Some(&self.d_imtio), None)
    }
}
