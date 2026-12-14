//! Port of src/expr/non_closed_node_converter.{h,cpp}.
//!
//! Utility for converting to a node that can be given as an ordinary input.
//!
//! eikon: the skolems are in a `RefCell`, as the converter's callbacks take
//! `&self`. Left out, as safe mode excludes them (docs/porting.md, "Safe mode
//! decides the scope"): the kinds of codatatype bound variables and real
//! algebraic numbers, which eikon does not have, and the test of
//! `--arrays-exp` (expert, and set only off), so that `STORE_ALL` is always
//! non-closed.

use std::cell::{Ref, RefCell};

use crate::Kind;
use crate::expr::array_store_all::ArrayStoreAll;
use crate::expr::node::Node;
use crate::expr::node_algorithm::hasSubtermKinds;
use crate::expr::node_converter::{NodeConverter, NodeConverter_data};
use crate::expr::skolem_manager::SkolemManager;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::strings::theory_strings_utils::utils;
use crate::theory::uf::function_const::FunctionConst;
use crate::util::hash::HashSet;

/// This converts a node into one that can be given as an ordinary input
/// to theory solvers.
///
/// Note this converter is necessary since models for certain types e.g.
/// uninterpreted sorts, codatatypes, arrays, involve terms that cannot be
/// re-asserted to the solver as input.
///
/// Other types may conditionally use model values that are also illegal in
/// inputs e.g.:
/// - Real algebraic numbers (RAN) for the reals,
/// - Witness terms for strings (for strings of excessive length).
pub struct NonClosedNodeConverter {
    /// eikon: nothing reads it once the converter is made, as the test of
    /// `--arrays-exp` is left out (above).
    #[allow(dead_code)]
    base: EnvObj,
    nc: NodeConverter_data,
    /// Kinds that cannot appear in queries
    d_nonClosedKinds: HashSet<Kind>,
    /// The skolems we introduced
    d_purifySkolems: RefCell<Vec<Node>>,
}

impl NonClosedNodeConverter {
    pub fn new(env: &std::rc::Rc<Env>) -> Self {
        let base = EnvObj::new(env);
        let nc = NodeConverter_data::new(&base.nodeManager(), None);
        let mut d_nonClosedKinds = HashSet::default();
        Self::getNonClosedKinds(env, &mut d_nonClosedKinds);
        Self {
            base,
            nc,
            d_nonClosedKinds,
            d_purifySkolems: RefCell::default(),
        }
    }

    /// Get the purification skolems introduced
    pub fn getSkolems(&self) -> Ref<'_, Vec<Node>> {
        self.d_purifySkolems.borrow()
    }

    /// Is this node "closed", i.e. able to be re-asserted in a normal input?
    pub fn isClosed(env: &std::rc::Rc<Env>, n: &Node) -> bool {
        let mut ncks = HashSet::default();
        Self::getNonClosedKinds(env, &mut ncks);
        // additional kinds that *might* be non-closed
        ncks.insert(Kind::STORE_ALL);
        ncks.insert(Kind::CONST_SEQUENCE);
        ncks.insert(Kind::FUNCTION_ARRAY_CONST);
        // most of the time, this will return true
        if !hasSubtermKinds(&ncks, n) {
            return true;
        }
        // otherwise see if it converts, if it doesn't then it is closed
        let ncnc = NonClosedNodeConverter::new(env);
        let nc = ncnc.convert(n, None);
        nc == *n
    }

    /// Get the non-closed kinds, based on the options
    fn getNonClosedKinds(_env: &Env, ncks: &mut HashSet<Kind>) {
        // some kinds may appear in model values that cannot be asserted
        ncks.insert(Kind::STORE_ALL);
        ncks.insert(Kind::UNINTERPRETED_SORT_VALUE);
        // may appear in certain models e.g. strings of excessive length
        ncks.insert(Kind::WITNESS);
    }
}

impl NodeConverter for NonClosedNodeConverter {
    fn NodeConverter_data(&self) -> &NodeConverter_data {
        &self.nc
    }

    /// convert node n as described above during post-order traversal
    fn postConvert(&self, n: &Node) -> Node {
        let k = n.getKind();
        let mut purify = false;
        if self.d_nonClosedKinds.contains(&k) {
            purify = true;
        } else if k == Kind::STORE_ALL {
            // Store all hides its element. if this is not closed, then this entire
            // term must be purified.
            let nval = n.getConst::<ArrayStoreAll>().getValue().clone();
            let nvalc = self.convert(&nval, None);
            if nvalc != nval {
                purify = true;
            }
        } else {
            // node that can "hide" constants, we must convert these to their expanded
            // form and see if they convert
            let mut nc = Node::null();
            if k == Kind::CONST_SEQUENCE {
                nc = utils::mkConcatForConstSequence(n);
            } else if k == Kind::FUNCTION_ARRAY_CONST {
                nc = FunctionConst::toLambda(n);
            }
            if !nc.isNull() && nc != *n {
                let nnc = self.convert(&nc, None);
                if nnc != nc {
                    return nnc;
                }
            }
        }
        if purify {
            let sk = SkolemManager::mkPurifySkolem(n);
            self.d_purifySkolems.borrow_mut().push(sk.clone());
            return sk;
        }
        n.clone()
    }
}
