//! Port of src/theory/arrays/type_enumerator.{h,cpp}.
//!
//! An enumerator for arrays.
//!
//! eikon: `d_constituentVec`, cvc5's vector of `TypeEnumerator*` that the
//! enumerator owns, is a vector of `TypeEnumerator`s; the destructor drops
//! them from the back, as cvc5's deletes them. Trace output
//! (`Trace("array-type-enum")`) is not ported.

use std::rc::Rc;

use crate::expr::array_store_all::ArrayStoreAll;
use crate::expr::kind::Kind;
use crate::expr::node::Node;
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::theory::arrays::TheoryArraysRewriter;
use crate::theory::type_enumerator::{
    NoMoreValuesException, TypeEnumerator, TypeEnumeratorInterface, TypeEnumeratorInterface_data,
    TypeEnumeratorProperties,
};
use crate::throw;

pub struct ArrayEnumerator {
    base: TypeEnumeratorInterface_data,
    d_tep: Option<Rc<TypeEnumeratorProperties>>,
    d_index: TypeEnumerator,
    d_constituentType: TypeNode,
    d_nm: Rc<NodeManager>,
    d_indexVec: Vec<Node>,
    d_constituentVec: Vec<TypeEnumerator>,
    d_finished: bool,
    d_arrayConst: Node,
}

impl ArrayEnumerator {
    /// Constructor.
    pub fn new(r#type: &TypeNode, tep: Option<&Rc<TypeEnumeratorProperties>>) -> ArrayEnumerator {
        let mut this = ArrayEnumerator {
            base: TypeEnumeratorInterface_data::new(r#type),
            d_tep: tep.cloned(),
            d_index: TypeEnumerator::new(&r#type.getArrayIndexType(), tep),
            d_constituentType: r#type.getArrayConstituentType(),
            d_nm: r#type.getNodeManager(),
            d_indexVec: Vec::new(),
            d_constituentVec: Vec::new(),
            d_finished: false,
            d_arrayConst: Node::null(),
        };
        let i = this.d_index.star();
        this.d_indexVec.push(i);
        this.d_constituentVec.push(TypeEnumerator::new(
            &this.d_constituentType,
            this.d_tep.as_ref(),
        ));
        let c = this.d_constituentVec.last_mut().unwrap().star();
        this.d_arrayConst = this.d_nm.mkConst(&ArrayStoreAll::new(r#type, &c));
        this
    }
}

/// Copy Constructor.
/// An array enumerator could be large, and generally you don't want to
/// go around copying these things; but a copy ctor is presently required
/// by the TypeEnumerator framework.
impl Clone for ArrayEnumerator {
    fn clone(&self) -> ArrayEnumerator {
        let ae = self;
        let mut this = ArrayEnumerator {
            base: TypeEnumeratorInterface_data::new(&NodeManager::mkArrayType(
                &ae.d_index.getType(),
                &ae.d_constituentType,
            )),
            d_tep: ae.d_tep.clone(),
            d_index: ae.d_index.clone(),
            d_constituentType: ae.d_constituentType.clone(),
            d_nm: Rc::clone(&ae.d_nm),
            d_indexVec: ae.d_indexVec.clone(),
            d_constituentVec: Vec::new(), // copied below
            d_finished: ae.d_finished,
            d_arrayConst: ae.d_arrayConst.clone(),
        };
        for i in &ae.d_constituentVec {
            this.d_constituentVec.push(i.clone());
        }
        this
    }
}

/// Destructor.
impl Drop for ArrayEnumerator {
    fn drop(&mut self) {
        while let Some(back) = self.d_constituentVec.pop() {
            drop(back);
        }
    }
}

impl TypeEnumeratorInterface for ArrayEnumerator {
    fn TypeEnumeratorInterface_data(&self) -> &TypeEnumeratorInterface_data {
        &self.base
    }

    fn star(&mut self) -> Node {
        if self.d_finished {
            throw!(NoMoreValuesException::new(&self.getType()));
        }
        let mut n: Node = self.d_arrayConst.clone();
        for i in 0..self.d_indexVec.len() {
            let c = self.d_constituentVec[i].star();
            n = self.d_nm.mkNode(
                Kind::STORE,
                (&n, &self.d_indexVec[self.d_indexVec.len() - 1 - i], &c),
            );
            // Normalize the constant. We must do this every iteration of this loop,
            // since this utility requires all children of n to be constant, which
            // implies the first argument to STORE on the next iteration must be
            // normalized.
            n = TheoryArraysRewriter::normalizeConstant(&self.d_nm, &n, None);
        }
        n
    }

    fn inc(&mut self) -> &mut dyn TypeEnumeratorInterface {
        if self.d_finished {
            return self;
        }
        while !self.d_constituentVec.is_empty() {
            self.d_constituentVec.last_mut().unwrap().inc();
            if self.d_constituentVec.last_mut().unwrap().isFinished() {
                self.d_constituentVec.pop();
            } else {
                break;
            }
        }

        if self.d_constituentVec.is_empty() {
            self.d_index.inc();
            if self.d_index.isFinished() {
                self.d_finished = true;
                return self;
            }
            let i = self.d_index.star();
            self.d_indexVec.push(i);
            self.d_constituentVec.push(TypeEnumerator::new(
                &self.d_constituentType,
                self.d_tep.as_ref(),
            ));
            self.d_constituentVec.last_mut().unwrap().inc();
            if self.d_constituentVec.last_mut().unwrap().isFinished() {
                self.d_finished = true;
                return self;
            }
        }

        while self.d_constituentVec.len() < self.d_indexVec.len() {
            self.d_constituentVec.push(TypeEnumerator::new(
                &self.d_constituentType,
                self.d_tep.as_ref(),
            ));
        }

        self
    }

    fn isFinished(&mut self) -> bool {
        self.d_finished
    }
}
