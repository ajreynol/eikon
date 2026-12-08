//! Port of src/expr/type_matcher.{h,cpp}.
//!
//! A class representing a type matcher.
//!
//! eikon: the default constructor is `Default`. Trace output
//! (`Trace("typecheck-idt")`) is not ported.

use crate::Assert;
use crate::expr::type_node::TypeNode;

/// This class is used for inferring the parameters of an instantiated
/// parametric datatype. For example, given parameteric datatype:
///   (par (T) (List T))
/// and instantiated parametric datatype (List Int), this class is used to
/// infer the mapping { T -> Int }.
#[derive(Default)]
pub struct TypeMatcher {
    /// The parameter types
    d_types: Vec<TypeNode>,
    /// The types they matched
    d_match: Vec<TypeNode>,
}

impl TypeMatcher {
    /// Initialize this class to do matching with datatype type dt
    pub fn new(dt: &TypeNode) -> TypeMatcher {
        Assert!(dt.isDatatype());
        let mut m = TypeMatcher::default();
        m.addTypesFromDatatype(dt);
        m
    }

    /// Add the parameter types from datatype type dt to the above vectors,
    /// initializing d_match to null.
    pub fn addTypesFromDatatype(&mut self, dt: &TypeNode) {
        let argTypes = if dt.isInstantiated() {
            dt.getInstantiatedParamTypes()
        } else {
            dt.getDType().getParameters()
        };
        self.addTypes(&argTypes);
        for i in 0..argTypes.len() {
            if dt.isParameterInstantiatedDatatype(i) {
                self.d_match[i] = self.d_types[i].clone();
            }
        }
    }

    /// Add a parameter type to the above vectors
    fn addType(&mut self, t: &TypeNode) {
        self.d_types.push(t.clone());
        self.d_match.push(TypeNode::null());
    }

    /// Add parameter types to the above vectors
    fn addTypes(&mut self, types: &[TypeNode]) {
        for t in types {
            self.addType(t);
        }
    }

    /// Do matching on type pattern and tn.
    /// If this method returns true, then tn is an instantiation of parametric
    /// datatype pattern. The parameters of tn that were inferred are stored in
    /// d_match such that pattern * { d_types -> d_match } = tn.
    pub fn doMatching(&mut self, pattern: &TypeNode, tn: &TypeNode) -> bool {
        if let Some(index) = self.d_types.iter().position(|t| t == pattern) {
            if !self.d_match[index].isNull() {
                if *tn != self.d_match[index] {
                    return false;
                }
                self.d_match[index] = tn.clone();
                return true;
            }
            self.d_match[index] = tn.clone();
            return true;
        } else if pattern == tn {
            return true;
        } else if pattern.getKind() != tn.getKind()
            || pattern.getNumChildren() != tn.getNumChildren()
        {
            return false;
        } else if pattern.getNumChildren() == 0 {
            // fail if the type parameter or type constructors are different
            return pattern == tn;
        }
        for j in 0..pattern.getNumChildren() {
            if !self.doMatching(&pattern.index(j), &tn.index(j)) {
                return false;
            }
        }
        true
    }

    /// Get the parameter types that this class matched on
    pub fn getTypes(&self, types: &mut Vec<TypeNode>) {
        types.clear();
        for t in &self.d_types {
            types.push(t.clone());
        }
    }

    /// Get the match for the parameter types based on the last call to
    /// doMatching.
    pub fn getMatches(&self, types: &mut Vec<TypeNode>) {
        types.clear();
        for i in 0..self.d_match.len() {
            if self.d_match[i].isNull() {
                types.push(self.d_types[i].clone());
            } else {
                types.push(self.d_match[i].clone());
            }
        }
    }
}
