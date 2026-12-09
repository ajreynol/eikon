//! Port of src/theory/sets/theory_sets_type_enumerator.{h,cpp}.
//!
//! Set enumerator implementation.
//!
//! eikon: the copy constructor leaves out `d_elementsSoFar`, as cvc5's does,
//! so a copy of an enumerator that has found elements gives other sets than
//! the original (docs/cvc5-changes.md, "Copying a set enumerator loses the
//! elements it has seen"). The set's index is cvc5's
//! `unsigned`, and `1 << d_elementsSoFar.size()` is an `int` shift that
//! wraps at 32 bits, as the reference build computes it; neither is reached
//! in practice. Trace output (`Trace("set-type-enum")`) is not ported.

use std::collections::BTreeSet;
use std::rc::Rc;

use crate::expr::emptyset::EmptySet;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::theory::sets::NormalForm;
use crate::theory::type_enumerator::{
    NoMoreValuesException, TypeEnumerator, TypeEnumeratorInterface, TypeEnumeratorInterface_data,
    TypeEnumeratorProperties,
};
use crate::util::bitvector::BitVector;
use crate::{Assert, throw};

pub struct SetEnumerator {
    base: TypeEnumeratorInterface_data,
    /// a pointer to the node manager
    d_nodeManager: Rc<NodeManager>,
    /// an enumerator for the elements' type
    d_elementEnumerator: TypeEnumerator,
    /// a boolean to indicate whether the set enumerator is finished
    d_isFinished: bool,
    /// a list of the elements encountered so far
    d_elementsSoFar: Vec<Node>,
    /// stores the index of the current set in the power set
    d_currentSetIndex: u32,
    /// the current set returned by the set enumerator
    d_currentSet: Node,
}

impl SetEnumerator {
    pub fn new(r#type: &TypeNode, tep: Option<&Rc<TypeEnumeratorProperties>>) -> SetEnumerator {
        let mut this = SetEnumerator {
            base: TypeEnumeratorInterface_data::new(r#type),
            d_nodeManager: r#type.getNodeManager(),
            d_elementEnumerator: TypeEnumerator::new(&r#type.getSetElementType(), tep),
            d_isFinished: false,
            d_elementsSoFar: Vec::new(),
            d_currentSetIndex: 0,
            d_currentSet: Node::null(),
        };
        this.d_currentSet = this.d_nodeManager.mkConst(&EmptySet::new(r#type));
        this
    }
}

impl Clone for SetEnumerator {
    fn clone(&self) -> SetEnumerator {
        let enumerator = self;
        SetEnumerator {
            base: TypeEnumeratorInterface_data::new(&enumerator.getType()),
            d_nodeManager: Rc::clone(&enumerator.d_nodeManager),
            d_elementEnumerator: enumerator.d_elementEnumerator.clone(),
            d_isFinished: enumerator.d_isFinished,
            // eikon: left out by cvc5's copy constructor (above).
            d_elementsSoFar: Vec::new(),
            d_currentSetIndex: enumerator.d_currentSetIndex,
            d_currentSet: enumerator.d_currentSet.clone(),
        }
    }
}

impl TypeEnumeratorInterface for SetEnumerator {
    fn TypeEnumeratorInterface_data(&self) -> &TypeEnumeratorInterface_data {
        &self.base
    }

    fn star(&mut self) -> Node {
        if self.d_isFinished {
            throw!(NoMoreValuesException::new(&self.getType()));
        }

        self.d_currentSet.clone()
    }

    /// This operator iterates over the power set of the element type
    /// following the order of a bitvector counter.
    /// Example: iterating over a set of bitvecotors of length 2 will return the
    /// following sequence consisting of 16 sets:
    /// {}, {00}, {01}, {00, 01}, {10}, {00, 10}, {01, 10}, {00, 01, 10}, ...,
    /// {00, 01, 10, 11}
    fn inc(&mut self) -> &mut dyn TypeEnumeratorInterface {
        if self.d_isFinished {
            return self;
        }

        self.d_currentSetIndex = self.d_currentSetIndex.wrapping_add(1);

        // if the index is a power of 2, get a new element from d_elementEnumerator
        if self.d_currentSetIndex == 1i32.wrapping_shl(self.d_elementsSoFar.len() as u32) as u32 {
            // if there are no more values from d_elementEnumerator, set d_isFinished
            // to true
            if self.d_elementEnumerator.isFinished() {
                self.d_isFinished = true;

                return self;
            }

            // get a new element and return it as a singleton set
            let element: Node = self.d_elementEnumerator.star();
            self.d_elementsSoFar.push(element.clone());
            self.d_currentSet = self.d_nodeManager.mkNode(Kind::SET_SINGLETON, &element);
            self.d_elementEnumerator.inc_post();
        } else {
            // determine which elements are included in the set
            let indices = BitVector::new(self.d_elementsSoFar.len() as u32, self.d_currentSetIndex);
            let mut elements: Vec<Node> = Vec::new();
            for i in 0..self.d_elementsSoFar.len() as u32 {
                // add the element to the set if its corresponding bit is set
                if indices.isBitSet(i) {
                    elements.push(self.d_elementsSoFar[i as usize].clone());
                }
            }
            self.d_currentSet = NormalForm::elementsToSet(
                &elements
                    .iter()
                    .map(|e| (**e).clone())
                    .collect::<BTreeSet<TNode>>(),
                &self.getType(),
            );
        }

        Assert!(self.d_currentSet.isConst());

        self
    }

    fn isFinished(&mut self) -> bool {
        self.d_isFinished
    }
}
