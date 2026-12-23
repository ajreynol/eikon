//! Port of src/theory/datatypes/type_enumerator.{h,cpp}.
//!
//! An enumerator for datatypes.
//!
//! eikon: `const DType& d_datatype` is the `Rc` of the datatype
//! (docs/porting.md, "Conventions to confirm"). Trace output
//! (`Trace("dt-enum")` and its relatives) is not ported.
//!
//! cvc5's `std::vector<TypeEnumerator> d_children` copies its enumerators
//! when it grows, since `TypeEnumerator` has a copy constructor and no move
//! constructor, and `push_back` copies the temporary it is given; a Rust
//! `Vec` moves them. The difference cannot be seen: every child enumerator is
//! made while the size limit is 0, when none has been incremented, and a copy
//! of such an enumerator is the same as its original and builds no node.
//!
//! Not ported, because safe mode excludes codatatypes (docs/porting.md,
//! "Safe mode decides the scope"; src/expr/dtype.rs): `d_has_debruijn`,
//! which is 1 only for a codatatype with cycles and 0 here, so that it is
//! left out of the expressions that add or compare it; `d_child_enum` and
//! the constructor that sets it, which cvc5 calls only when
//! `d_has_debruijn` is 1; the cases of `getTermEnum`, `getCurrentTerm`,
//! `init` and `operator++` that only a codatatype reaches (a
//! `CodatatypeBoundVariable`, `normalizeCodatatypeConstant`); and
//! `hasCyclesDt`, which only codatatypes use.

use std::collections::BTreeMap;
use std::rc::Rc;

use crate::expr::dtype::DType;
use crate::expr::kind::Kind;
use crate::expr::node::Node;
use crate::expr::node_builder::NodeBuilder;
use crate::expr::type_node::TypeNode;
use crate::smt::logic_exception::LogicException;
use crate::theory::type_enumerator::{
    NoMoreValuesException, TypeEnumerator, TypeEnumeratorInterface, TypeEnumeratorInterface_data,
    TypeEnumeratorProperties,
};
use crate::util::cardinality_class::CardinalityClass;
use crate::{AlwaysAssert, Assert, throw};

pub struct DatatypesEnumerator {
    base: TypeEnumeratorInterface_data,
    /// type properties
    d_tep: Option<Rc<TypeEnumeratorProperties>>,
    /// The datatype we're enumerating
    d_datatype: Rc<DType>,
    /// type
    d_type: TypeNode,
    /// The datatype constructor we're currently enumerating
    d_ctor: u32,
    /// The first term to consider in the enumeration
    d_zeroTerm: Node,
    /// Whether we are currently considering the above term
    d_zeroTermActive: bool,
    /// list of type enumerators (one for each type in a selector argument)
    d_te_index: BTreeMap<TypeNode, u32>,
    d_children: Vec<TypeEnumerator>,
    /// terms produced for types
    d_terms: BTreeMap<TypeNode, Vec<Node>>,
    /// arg type of each selector, for each constructor
    d_sel_types: Vec<Vec<TypeNode>>,
    /// current index for each argument, for each constructor
    d_sel_index: Vec<Vec<u32>>,
    /// current sum of argument indicies for each constructor
    d_sel_sum: Vec<i32>,
    /// current bound on the number of times we can iterate argument enumerators
    d_size_limit: u32,
}

impl DatatypesEnumerator {
    fn getTermEnum(&mut self, tn: &TypeNode, i: u32) -> Node {
        let ret: Node = if (i as usize) < self.d_terms.entry(tn.clone()).or_default().len() {
            self.d_terms[tn][i as usize].clone()
        } else {
            let tei: u32;
            if let Some(&it) = self.d_te_index.get(tn) {
                tei = it;
            } else {
                // initialize child enumerator for type
                tei = self.d_children.len() as u32;
                self.d_te_index.insert(tn.clone(), tei);
                self.d_children
                    .push(TypeEnumerator::new(tn, self.d_tep.as_ref()));
                let t = self.d_children[tei as usize].star();
                self.d_terms.get_mut(tn).unwrap().push(t);
            }
            // enumerate terms until index is reached
            while i as usize >= self.d_terms[tn].len() {
                self.d_children[tei as usize].inc();
                if self.d_children[tei as usize].isFinished() {
                    return Node::null();
                }
                let t = self.d_children[tei as usize].star();
                self.d_terms.get_mut(tn).unwrap().push(t);
            }
            self.d_terms[tn][i as usize].clone()
        };
        ret
    }

    fn increment(&mut self, index: u32) -> bool {
        let index = index as usize;
        if self.d_sel_sum[index] == -1 {
            // first time
            self.d_sel_sum[index] = 0;
            // special case: no children to iterate
            if self.d_sel_types[index].is_empty() {
                self.d_size_limit == 0
            } else {
                true
            }
        } else {
            let mut i = 0;
            while i < self.d_sel_index[index].len() {
                // increment if the sum of iterations on arguments is less than the limit
                if self.d_sel_sum[index] < self.d_size_limit as i32 {
                    // also check if child enumerator has enough terms
                    let tn = self.d_sel_types[index][i].clone();
                    if !self
                        .getTermEnum(&tn, self.d_sel_index[index][i] + 1)
                        .isNull()
                    {
                        self.d_sel_index[index][i] += 1;
                        self.d_sel_sum[index] += 1;
                        return true;
                    }
                }
                // reset child, iterate next
                self.d_sel_sum[index] -= self.d_sel_index[index][i] as i32;
                self.d_sel_index[index][i] = 0;
                i += 1;
            }
            false
        }
    }

    fn getCurrentTerm(&mut self, index: u32) -> Node {
        let index = index as usize;
        let ctor = self.d_datatype.index(index);
        // we first check if the last argument (which is forced to make sum of
        // iterated arguments equal to d_size_limit) is defined
        let mut lc = Node::null();
        if ctor.getNumArgs() > 0 {
            Assert!(index < self.d_sel_types.len());
            Assert!(ctor.getNumArgs() - 1 < self.d_sel_types[index].len());
            let tn = self.d_sel_types[index][ctor.getNumArgs() - 1].clone();
            lc = self.getTermEnum(
                &tn,
                self.d_size_limit.wrapping_sub(self.d_sel_sum[index] as u32),
            );
            if lc.isNull() {
                return Node::null();
            }
        }
        let nm = self.getType().getNodeManager();
        let mut b = NodeBuilder::new(&nm, Some(Kind::APPLY_CONSTRUCTOR));
        if self.d_datatype.isParametric() {
            b <<= &ctor.getInstantiatedConstructor(&self.d_type);
        } else {
            b <<= &ctor.getConstructor();
        }
        if ctor.getNumArgs() > 0 {
            Assert!(index < self.d_sel_types.len());
            Assert!(index < self.d_sel_index.len());
            Assert!(self.d_sel_types[index].len() == ctor.getNumArgs());
            Assert!(self.d_sel_index[index].len() == ctor.getNumArgs() - 1);
            for i in 0..ctor.getNumArgs() - 1 {
                let tn = self.d_sel_types[index][i].clone();
                let c = self.getTermEnum(&tn, self.d_sel_index[index][i]);
                Assert!(!c.isNull());
                b <<= &c;
            }
            b <<= &lc;
        }
        Node::from(b)
    }

    fn isEnumerationComplete(&self) -> bool {
        self.d_ctor as usize >= self.d_datatype.getNumConstructors()
    }

    fn init(&mut self) {
        // Start with the ground term constructed via mkGroundValue, which does
        // a traversal over the structure of the datatype to find a finite term.
        // Notice that mkGroundValue may be dependent upon extracting the first
        // value of type enumerators for *other non-datatype* subfield types of
        // this datatype. Since datatypes can not be embedded in non-datatype
        // types (e.g. (Array D D) cannot be a subfield type of datatype D), this
        // call is guaranteed to avoid infinite recursion. It is important that we
        // start with this term, since it has the same shape as the one returned by
        // TypeNode::mkGroundTerm for d_type, which avoids debug check model
        // failures.
        self.d_zeroTerm = self.d_datatype.mkGroundValue(&self.d_type);
        // Only use the zero term if it was successfully constructed. This may
        // fail for codatatype types whose only values are infinite.
        self.d_zeroTermActive = !self.d_zeroTerm.isNull();
        // find the "zero" term via mkGroundTerm
        if self.d_zeroTerm.isNull() {
            // No ground value exists, so the datatype is not well-founded.
            // Calling the increment function below would construct a child
            // enumerator for the same type and recurse without bound.
            throw!(LogicException::new(format!(
                "Cannot enumerate values of non-well-founded datatype {}",
                self.d_datatype.getName()
            )));
        }
        Assert!(self.d_zeroTerm.getKind() == Kind::APPLY_CONSTRUCTOR);
        self.d_ctor = 0;
        for i in 0..self.d_datatype.getNumConstructors() {
            self.d_sel_types.push(Vec::new());
            self.d_sel_index.push(Vec::new());
            self.d_sel_sum.push(-1);
            let ctor = self.d_datatype.index(i);
            let mut typ = TypeNode::null();
            if self.d_datatype.isParametric() {
                typ = ctor.getInstantiatedConstructorType(&self.d_type);
            }
            for a in 0..ctor.getNumArgs() {
                let tn: TypeNode = if self.d_datatype.isParametric() {
                    typ.index(a)
                } else {
                    ctor.index(a).getSelector().getType(None).index(1)
                };
                self.d_sel_types.last_mut().unwrap().push(tn);
                self.d_sel_index.last_mut().unwrap().push(0);
            }
            if !self.d_sel_index.last().unwrap().is_empty() {
                self.d_sel_index.last_mut().unwrap().pop();
            }
        }
        self.d_size_limit = 0;
        if !self.d_zeroTermActive {
            // Set up initial conditions (should always succeed). Here, we are calling
            // the increment function of this class, which ensures a term is ready to
            // read via a dereference of this class. We use the same method for
            // setting up the first term, if it is not already set up
            // (d_zeroTermActive) using the increment function, for uniformity.
            self.inc();
        }
        // Calling isEnumerationComplete() instead of isFinished() bypasses
        // virtual dispatcher in DatatypesEnumerator constructors
        AlwaysAssert!(!self.isEnumerationComplete());
    }

    pub fn new(
        r#type: &TypeNode,
        tep: Option<&Rc<TypeEnumeratorProperties>>,
    ) -> DatatypesEnumerator {
        let mut this = DatatypesEnumerator {
            base: TypeEnumeratorInterface_data::new(r#type),
            d_tep: tep.cloned(),
            d_datatype: r#type.getDType(),
            d_type: r#type.clone(),
            d_ctor: 0,
            d_zeroTerm: Node::null(),
            d_zeroTermActive: false,
            d_te_index: BTreeMap::new(),
            d_children: Vec::new(),
            d_terms: BTreeMap::new(),
            d_sel_types: Vec::new(),
            d_sel_index: Vec::new(),
            d_sel_sum: Vec::new(),
            d_size_limit: 0,
        };
        this.init();
        this
    }
}

impl Clone for DatatypesEnumerator {
    fn clone(&self) -> DatatypesEnumerator {
        let de = self;
        let mut this = DatatypesEnumerator {
            base: TypeEnumeratorInterface_data::new(&de.getType()),
            d_tep: de.d_tep.clone(),
            d_datatype: Rc::clone(&de.d_datatype),
            d_type: de.d_type.clone(),
            d_ctor: de.d_ctor,
            d_zeroTerm: de.d_zeroTerm.clone(),
            d_zeroTermActive: de.d_zeroTermActive,
            d_te_index: BTreeMap::new(),
            d_children: Vec::new(),
            d_terms: BTreeMap::new(),
            d_sel_types: Vec::new(),
            d_sel_index: Vec::new(),
            d_sel_sum: Vec::new(),
            d_size_limit: 0,
        };
        for (k, v) in &de.d_te_index {
            this.d_te_index.insert(k.clone(), *v);
        }
        for (k, v) in &de.d_terms {
            this.d_terms
                .entry(k.clone())
                .or_default()
                .extend(v.iter().cloned());
        }
        for i in 0..de.d_sel_types.len() {
            this.d_sel_types.push(Vec::new());
            this.d_sel_types[i].extend(de.d_sel_types[i].iter().cloned());
        }
        for i in 0..de.d_sel_index.len() {
            this.d_sel_index.push(Vec::new());
            this.d_sel_index[i].extend(de.d_sel_index[i].iter().cloned());
        }

        this.d_children.extend(de.d_children.iter().cloned());
        this.d_sel_sum.extend(de.d_sel_sum.iter().cloned());
        this.d_size_limit = de.d_size_limit;
        this
    }
}

impl TypeEnumeratorInterface for DatatypesEnumerator {
    fn TypeEnumeratorInterface_data(&self) -> &TypeEnumeratorInterface_data {
        &self.base
    }

    fn star(&mut self) -> Node {
        if self.d_zeroTermActive {
            return self.d_zeroTerm.clone();
        } else if (self.d_ctor as usize) < self.d_datatype.getNumConstructors() {
            return self.getCurrentTerm(self.d_ctor);
        }
        throw!(NoMoreValuesException::new(&self.getType()));
    }

    fn inc(&mut self) -> &mut dyn TypeEnumeratorInterface {
        if self.d_zeroTermActive {
            self.d_zeroTermActive = false;
        }
        let prevSize = self.d_size_limit;
        while (self.d_ctor as usize) < self.d_datatype.getNumConstructors() {
            // increment at index
            while self.increment(self.d_ctor) {
                let n = self.getCurrentTerm(self.d_ctor);
                if !n.isNull() {
                    if n == self.d_zeroTerm {
                        self.d_zeroTerm = Node::null();
                    } else {
                        return self;
                    }
                }
            }
            // Here, we need to step from the current constructor to the next one

            // Go to the next constructor
            self.d_ctor += 1;
            if self.d_ctor as usize >= self.d_datatype.getNumConstructors() {
                // try next size limit as long as new terms were generated at last size,
                // or other cases
                if prevSize == self.d_size_limit
                    || self.d_datatype.getCardinalityClass(&self.d_type)
                        == CardinalityClass::INFINITE
                {
                    self.d_size_limit += 1;
                    self.d_ctor = 0;
                    for i in 0..self.d_sel_sum.len() {
                        self.d_sel_sum[i] = -1;
                    }
                }
            }
        }
        self
    }

    fn isFinished(&mut self) -> bool {
        self.isEnumerationComplete()
    }
}
