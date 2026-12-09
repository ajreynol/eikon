//! Port of src/smt/model.{h,cpp}.
//!
//! Model class.
//!
//! Not ported, as safe mode excludes separation logic (docs/porting.md,
//! "Safe mode decides the scope"): the heap model, `getHeapModel`,
//! `setHeapModel` and the members `d_sepHeap` and `d_sepNilEq`, which only
//! the theory of separation logic sets.

use std::collections::BTreeMap;

use crate::Assert;
use crate::base::ostream::{StreamOut, ostream};
use crate::expr::node::{Node, TNode};
use crate::expr::type_node::TypeNode;
use crate::options::io_utils as ioutils;
use crate::printer::printer::Printer;

/// A utility for representing a model for pretty printing.
pub struct Model {
    /// the input name (file name, etc.) this model is associated to
    d_inputName: String,
    /// Flag set to false if the model is associated with an "unknown" response
    /// from the solver.
    d_isKnownSat: bool,
    /// The list of types to print, generally corresponding to declare-sort
    /// commands.
    d_declareSorts: Vec<TypeNode>,
    /// The interpretation of the above sorts, as a list of domain elements.
    d_domainElements: BTreeMap<TypeNode, Vec<Node>>,
    /// The list of terms to print, is typically one-to-one with declare-fun
    /// commands.
    d_declareTerms: Vec<Node>,
    /// Mapping terms to values
    d_declareTermValues: BTreeMap<Node, Node>,
}

impl Model {
    /// Constructor
    /// @param isKnownSat True if this model is associated with a "sat" response,
    /// or false if it is associated with an "unknown" response.
    pub fn new(isKnownSat: bool, inputName: &str) -> Model {
        Model {
            d_inputName: inputName.to_string(),
            d_isKnownSat: isKnownSat,
            d_declareSorts: Vec::new(),
            d_domainElements: BTreeMap::new(),
            d_declareTerms: Vec::new(),
            d_declareTermValues: BTreeMap::new(),
        }
    }

    /// get the input name (file name, etc.) this model is associated to
    pub fn getInputName(&self) -> String {
        self.d_inputName.clone()
    }

    /// Returns true if this model is guaranteed to be a model of the input
    /// formula. Notice that when cvc5 answers "unknown", it may have a model
    /// available for which this method returns false. In this case, this model is
    /// only a candidate solution.
    pub fn isKnownSat(&self) -> bool {
        self.d_isKnownSat
    }

    /// Get domain elements
    pub fn getDomainElements(&self, tn: &TypeNode) -> &Vec<Node> {
        let it = self.d_domainElements.get(tn);
        Assert!(it.is_some());
        it.expect("the domain elements of a declared sort")
    }

    /// Get value
    pub fn getValue(&self, n: &TNode) -> Node {
        let it = self.d_declareTermValues.get(&Node::from(n));
        Assert!(it.is_some());
        it.expect("the value of a declared term").clone()
    }

    //----------------------- model declarations
    /// Set that tn is a sort that should be printed in the model, when applicable,
    /// based on the output language.
    ///
    /// @param tn The uninterpreted sort
    /// @param elements The domain elements of tn in the model
    pub fn addDeclarationSort(&mut self, tn: TypeNode, elements: &[Node]) {
        self.d_declareSorts.push(tn.clone());
        self.d_domainElements.insert(tn, elements.to_vec());
    }

    /// Set that n is a variable that should be printed in the model, when
    /// applicable, based on the output language.
    ///
    /// @param n The variable
    /// @param value The value of the variable in the model
    pub fn addDeclarationTerm(&mut self, n: Node, value: Node) {
        self.d_declareTerms.push(n.clone());
        self.d_declareTermValues.insert(n, value);
    }

    /// get declared sorts
    pub fn getDeclaredSorts(&self) -> &Vec<TypeNode> {
        &self.d_declareSorts
    }

    /// get declared terms
    pub fn getDeclaredTerms(&self) -> &Vec<Node> {
        &self.d_declareTerms
    }
    //----------------------- end model declarations
}

/// `std::ostream& operator<<(std::ostream&, const Model&)`
impl StreamOut for Model {
    fn stream_out(&self, out: &mut dyn ostream) {
        let mut scope = ioutils::Scope::new(out);
        ioutils::applyDagThresh(&mut *scope, 0);
        <dyn Printer>::getPrinter(&mut *scope).toStream_model(&mut *scope, self);
    }
}
