//! Port of src/expr/type_node.{h,cpp}.
//!
//! A TypeNode counts references, as a `Node` does. Its children are type
//! nodes too, but a NodeValue keeps them as `TNode`s, so `operator[]`, which
//! returns a `TypeNode` by value in cvc5, is the method `index` rather than
//! `std::ops::Index` (which can only lend a reference).
//!
//! Not yet ported: the methods that need datatypes (expr/dtype), type
//! properties (expr/type_properties), cardinalities (util/cardinality), type
//! enumerators or options: `getCardinality`, `getCardinalityClass`,
//! `isCardinalityLessThan`, `isClosedEnumerable`, `isFirstClass`,
//! `isWellFounded`, `isInstanceOf`, `leastUpperBound`,
//! `greatestLowerBound`, `unifyInternal`, `isComparableTo`, `isRecord`,
//! `isInstantiatedDatatype`, `isInstantiated`, `instantiate` for datatypes,
//! `isParameterInstantiatedDatatype`, `isCodatatype`, `isSygusDatatype` and
//! `getDType`; `getBitVectorSize`, `isBitVector(size)`, `getFfSize`,
//! `isFloatingPoint(exp, sig)` and the floating-point sizes (they wait for
//! util/bitvector, util/finite_field_value and util/floatingpoint_size);
//! `getAbstractedKind`, `isFullyAbstract` and `isMaybeKind` (they wait for
//! theory/builtin/abstract_type); and printing (`toString`, `toStream`,
//! `printAst`, `operator<<`), which goes through printer/printer.

use std::cmp::Ordering;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::rc::Rc;

use crate::Assert;
use crate::expr::attribute_internals::AttrKind;
use crate::expr::kind::{Kind, TypeConstant};
use crate::expr::metakind::metakind;
use crate::expr::metakind::{MetaKind, metaKindOf};
use crate::expr::node::TNode;
use crate::expr::node_builder::NodeBuilder;
use crate::expr::node_manager::NodeManager;
use crate::expr::node_manager_attributes::{SortArityAttr, UnresolvedDatatypeAttr, VarNameAttr};
use crate::expr::node_value::NodeValue;
use crate::util::hash::HashMap;

/// Encapsulation of an NodeValue pointer for Types. The reference count is
/// maintained in the NodeValue.
pub struct TypeNode {
    /// The NodeValue this TypeNode is a reference to.
    pub(crate) d_nv: Rc<NodeValue>,
}

impl TypeNode {
    /// This constructor is reserved for use by the TypeNode package; one
    /// must construct a TypeNode using one of the build mechanisms of the
    /// TypeNode package.
    pub(crate) fn new_nv(ev: &Rc<NodeValue>) -> TypeNode {
        ev.inc();
        TypeNode {
            d_nv: Rc::clone(ev),
        }
    }

    /// Cache-aware, recursive version of substitute() used by the public
    /// member function with a similar signature.
    ///
    /// eikon: `substitute(type, replacement[, cache])`, one function with an
    /// optional cache.
    pub fn substitute(
        &self,
        r#type: &TypeNode,
        replacement: &TypeNode,
        cache: Option<&mut HashMap<TypeNode, TypeNode>>,
    ) -> TypeNode {
        let Some(cache) = cache else {
            let mut cache = HashMap::default();
            return self.substitute(r#type, replacement, Some(&mut cache));
        };
        // in cache?
        if let Some(i) = cache.get(self) {
            return i.clone();
        } else if self == r#type {
            return replacement.clone();
        }

        // otherwise compute
        if self.d_nv.getNumChildren() == 0 {
            return self.clone();
        }
        let mut nb = NodeBuilder::new(&self.getNodeManager(), Some(self.getKind()));
        if self.getMetaKind() == metakind::PARAMETERIZED {
            // push the operator
            nb <<= &TypeNode::new_nv(&self.d_nv.d_children[0].d_nv);
        }
        for j in self {
            if j == *r#type {
                nb <<= replacement;
            } else {
                // eikon: cvc5 calls the overload without the cache here.
                nb <<= &j.substitute(r#type, replacement, None);
            }
        }

        // put in cache
        let tn = nb.constructTypeNode();
        cache.insert(self.clone(), tn.clone());
        tn
    }

    /// Simultaneous substitution of TypeNodes.
    ///
    /// eikon: `substitute(typesBegin, typesEnd, replacementsBegin,
    /// replacementsEnd[, cache])`, with slices for the ranges.
    pub fn substitute_iter(
        &self,
        types: &[TypeNode],
        replacements: &[TypeNode],
        cache: Option<&mut HashMap<TypeNode, TypeNode>>,
    ) -> TypeNode {
        let Some(cache) = cache else {
            let mut cache = HashMap::default();
            return self.substitute_iter(types, replacements, Some(&mut cache));
        };
        // in cache?
        if let Some(i) = cache.get(self) {
            return i.clone();
        }

        // otherwise compute
        Assert!(
            types.len() == replacements.len(),
            "Substitution iterator ranges must be equal size"
        );
        if let Some(j) = types.iter().position(|t| t == self) {
            let tn = replacements[j].clone();
            cache.insert(self.clone(), tn.clone());
            tn
        } else if self.getNumChildren() == 0 {
            cache.insert(self.clone(), self.clone());
            self.clone()
        } else {
            let mut nb = NodeBuilder::new(&self.getNodeManager(), Some(self.getKind()));
            if self.getMetaKind() == metakind::PARAMETERIZED {
                nb <<= &TypeNode::new_nv(&self.d_nv.d_children[0].d_nv);
            }
            for tn in self {
                nb <<= &tn.substitute_iter(types, replacements, Some(cache));
            }
            let tn = nb.constructTypeNode();
            cache.insert(self.clone(), tn.clone());
            tn
        }
    }

    /// Return the null type node.
    pub fn null() -> TypeNode {
        TypeNode {
            d_nv: NodeValue::null(),
        }
    }

    /// Returns the associated node manager
    ///
    /// eikon: it panics on the null type node, whose node manager is null in
    /// cvc5.
    pub fn getNodeManager(&self) -> Rc<NodeManager> {
        self.d_nv
            .getNodeManager()
            .expect("TypeNode::getNodeManager: the type node has no NodeManager")
    }

    /// Returns the i-th child of this node.
    ///
    /// eikon: `operator[](int i)`, which returns a TypeNode by value.
    pub fn index(&self, i: usize) -> TypeNode {
        TypeNode::new_nv(&self.d_nv.getChild(i as i32).d_nv)
    }

    /// Returns the unique id of this node
    pub fn getId(&self) -> u64 {
        self.d_nv.getId()
    }

    /// Returns the kind of this type node.
    pub fn getKind(&self) -> Kind {
        self.d_nv.d_kind
    }

    /// Returns the metakind of this type node.
    pub fn getMetaKind(&self) -> MetaKind {
        metaKindOf(self.getKind())
    }

    /// Returns the number of children this node has.
    pub fn getNumChildren(&self) -> usize {
        self.d_nv.getNumChildren() as usize
    }

    /// If this is a CONST_* TypeNode, extract the constant from it.
    pub fn getConst<T: 'static>(&self) -> std::cell::Ref<'_, T> {
        self.d_nv.getConst::<T>()
    }

    /// Returns the value of the given attribute that this has been attached.
    pub fn getAttribute<A: AttrKind>(&self, attKind: A) -> A::value_type {
        self.getNodeManager().getAttribute(self, attKind)
    }

    /// Returns true if this node has been associated an attribute of given
    /// kind.
    pub fn hasAttribute<A: AttrKind>(&self, attKind: A) -> bool {
        self.getNodeManager().hasAttribute(self, attKind)
    }

    /// eikon: the overload of `getAttribute` that returns whether the
    /// attribute is set.
    pub fn getAttribute_ret<A: AttrKind>(&self, attKind: A, value: &mut A::value_type) -> bool {
        self.getNodeManager().getAttribute_ret(self, attKind, value)
    }

    /// Sets the given attribute of this node to the given value.
    pub fn setAttribute<A: AttrKind>(&self, attKind: A, value: A::value_type) {
        self.getNodeManager().setAttribute(self, attKind, value);
    }

    /// Returns an iterator over the children.
    pub fn begin(&self) -> iterator<'_> {
        iterator {
            d_i: self.d_nv.begin(),
        }
    }

    /// Returns true if this type is a null type.
    pub fn isNull(&self) -> bool {
        NodeValue::isNullValue(&self.d_nv)
    }

    /// Is this the Boolean type?
    pub fn isBoolean(&self) -> bool {
        self.getKind() == Kind::TYPE_CONSTANT
            && *self.getConst::<TypeConstant>() == TypeConstant::BOOLEAN_TYPE
    }

    /// Is this the String type?
    pub fn isString(&self) -> bool {
        self.getKind() == Kind::TYPE_CONSTANT
            && *self.getConst::<TypeConstant>() == TypeConstant::STRING_TYPE
    }

    /// Is this the regexp type?
    pub fn isRegExp(&self) -> bool {
        self.getKind() == Kind::TYPE_CONSTANT
            && *self.getConst::<TypeConstant>() == TypeConstant::REGEXP_TYPE
    }

    /// Is this the RoundingMode type?
    pub fn isRoundingMode(&self) -> bool {
        self.getKind() == Kind::TYPE_CONSTANT
            && *self.getConst::<TypeConstant>() == TypeConstant::ROUNDINGMODE_TYPE
    }

    /// Is this the Integer type?
    pub fn isInteger(&self) -> bool {
        self.getKind() == Kind::TYPE_CONSTANT
            && *self.getConst::<TypeConstant>() == TypeConstant::INTEGER_TYPE
    }

    /// Is this the Real type?
    pub fn isReal(&self) -> bool {
        self.getKind() == Kind::TYPE_CONSTANT
            && *self.getConst::<TypeConstant>() == TypeConstant::REAL_TYPE
    }

    /// Is this a string-like type? (string or sequence)
    pub fn isStringLike(&self) -> bool {
        self.isString() || self.isSequence()
    }

    /// Is this the Real or Integer type?
    pub fn isRealOrInt(&self) -> bool {
        self.isReal() || self.isInteger()
    }

    /// Is this an array type?
    pub fn isArray(&self) -> bool {
        self.getKind() == Kind::ARRAY_TYPE
    }

    /// Is this a finite-field type?
    pub fn isFiniteField(&self) -> bool {
        self.getKind() == Kind::FINITE_FIELD_TYPE
    }

    /// Is this a Set type?
    pub fn isSet(&self) -> bool {
        self.getKind() == Kind::SET_TYPE
    }

    /// Is this a Relation type?
    pub fn isRelation(&self) -> bool {
        self.getKind() == Kind::SET_TYPE && self.index(0).getKind() == Kind::TUPLE_TYPE
    }

    /// Is this a Bag type?
    pub fn isBag(&self) -> bool {
        self.getKind() == Kind::BAG_TYPE
    }

    /// Is this a Sequence type?
    pub fn isSequence(&self) -> bool {
        self.getKind() == Kind::SEQUENCE_TYPE
    }

    /// Is this an abstract type?
    pub fn isAbstract(&self) -> bool {
        self.getKind() == Kind::ABSTRACT_TYPE
    }

    /// Get the index type (for array types)
    pub fn getArrayIndexType(&self) -> TypeNode {
        Assert!(self.isArray());
        self.index(0)
    }

    /// Get the constituent type (for array types)
    pub fn getArrayConstituentType(&self) -> TypeNode {
        Assert!(self.isArray());
        self.index(1)
    }

    /// Get the return type (for constructor types)
    pub fn getDatatypeConstructorRangeType(&self) -> TypeNode {
        Assert!(self.isDatatypeConstructor());
        self.index(self.getNumChildren() - 1)
    }

    /// Get the domain type (for selector types)
    pub fn getDatatypeSelectorDomainType(&self) -> TypeNode {
        Assert!(self.isDatatypeSelector());
        self.index(0)
    }

    /// Get the range type (for selector types)
    pub fn getDatatypeSelectorRangeType(&self) -> TypeNode {
        Assert!(self.isDatatypeSelector());
        self.index(1)
    }

    /// Get the domain type (for tester types)
    pub fn getDatatypeTesterDomainType(&self) -> TypeNode {
        Assert!(self.isDatatypeTester());
        self.index(0)
    }

    /// Get the element type (for set types)
    pub fn getSetElementType(&self) -> TypeNode {
        Assert!(self.isSet());
        self.index(0)
    }

    /// Get the element type (for bag types)
    pub fn getBagElementType(&self) -> TypeNode {
        Assert!(self.isBag());
        self.index(0)
    }

    /// Get the element type (for sequence types)
    pub fn getSequenceElementType(&self) -> TypeNode {
        Assert!(self.isSequence());
        self.index(0)
    }

    /// Is this a function type?
    pub fn isFunction(&self) -> bool {
        self.getKind() == Kind::FUNCTION_TYPE
    }

    /// Is this a function-LIKE type?  Function-like things (e.g. datatype
    /// selectors) that aren't actually functions are NOT considered functions,
    /// though (e.g. isFunction() returns false for them).
    pub fn isFunctionLike(&self) -> bool {
        self.getKind() == Kind::FUNCTION_TYPE
            || self.getKind() == Kind::CONSTRUCTOR_TYPE
            || self.getKind() == Kind::SELECTOR_TYPE
            || self.getKind() == Kind::TESTER_TYPE
    }

    /// Get the argument types of a function, datatype constructor,
    /// datatype selector, or datatype tester.
    pub fn getArgTypes(&self) -> Vec<TypeNode> {
        let mut args = Vec::new();
        if self.isDatatypeTester() {
            Assert!(self.getNumChildren() == 1);
            args.push(self.index(0));
        } else {
            Assert!(
                self.isFunction()
                    || self.isDatatypeConstructor()
                    || self.isDatatypeSelector()
                    || self.isDatatypeUpdater()
            );
            for i in 0..self.getNumChildren() - 1 {
                args.push(self.index(i));
            }
        }
        args
    }

    /// Get the types of the parameters of an instantiated type.
    pub fn getInstantiatedParamTypes(&self) -> Vec<TypeNode> {
        // Assert(isInstantiated()): waits for expr/dtype.
        let mut params = Vec::new();
        for i in 1..self.getNumChildren() {
            params.push(self.index(i));
        }
        params
    }

    /// Get the range type (i.e., the type of the result) of a function,
    /// datatype constructor, datatype selector, or datatype tester.
    pub fn getRangeType(&self) -> TypeNode {
        if self.isDatatypeTester() {
            return self.getNodeManager().booleanType();
        }
        Assert!(
            self.isFunction()
                || self.isDatatypeConstructor()
                || self.isDatatypeSelector()
                || self.isDatatypeUpdater(),
            "Cannot get range type of {:?}",
            self
        );
        self.index(self.getNumChildren() - 1)
    }

    /// Is this a predicate type?  NOTE: all predicate types are also
    /// function types (so datatype testers are NOT considered
    /// "predicates" for the purpose of this function).
    pub fn isPredicate(&self) -> bool {
        self.isFunction() && self.getRangeType().isBoolean()
    }

    /// Is this a predicate-LIKE type?  Predicate-like things (e.g. datatype
    /// testers) that aren't actually predicates ARE considered predicates,
    /// though.
    pub fn isPredicateLike(&self) -> bool {
        self.isFunctionLike() && self.getRangeType().isBoolean()
    }

    /// Is this a tuple type?
    pub fn isTuple(&self) -> bool {
        self.getKind() == Kind::TUPLE_TYPE
    }

    /// Is this a nullable type?
    pub fn isNullable(&self) -> bool {
        self.getKind() == Kind::NULLABLE_TYPE
    }

    /// Get the length of a tuple type
    pub fn getTupleLength(&self) -> usize {
        Assert!(self.isTuple());
        self.getNumChildren()
    }

    /// Get the constituent types of a tuple type
    pub fn getTupleTypes(&self) -> Vec<TypeNode> {
        Assert!(self.isTuple());
        let mut args = Vec::new();
        for i in 0..self.getNumChildren() {
            args.push(self.index(i));
        }
        args
    }

    /// Get the element type of a nullable type
    pub fn getNullableElementType(&self) -> TypeNode {
        Assert!(self.isNullable());
        self.index(0)
    }

    /// Is this a floating-point type?
    pub fn isFloatingPoint(&self) -> bool {
        self.getKind() == Kind::FLOATINGPOINT_TYPE
    }

    /// Is this a bit-vector type?
    pub fn isBitVector(&self) -> bool {
        self.getKind() == Kind::BITVECTOR_TYPE
    }

    /// Is this a datatype type?
    pub fn isDatatype(&self) -> bool {
        let k = self.getKind();
        k == Kind::DATATYPE_TYPE
            || k == Kind::PARAMETRIC_DATATYPE
            || k == Kind::TUPLE_TYPE
            || k == Kind::NULLABLE_TYPE
    }

    /// Is this a parametric datatype type?
    pub fn isParametricDatatype(&self) -> bool {
        self.getKind() == Kind::PARAMETRIC_DATATYPE
    }

    /// Is this an instantiated uninterpreted sort?
    pub fn isInstantiatedUninterpretedSort(&self) -> bool {
        self.getKind() == Kind::INSTANTIATED_SORT_TYPE
    }

    /// Instantiate parametric type (parametric datatype or uninterpreted
    /// sort constructor).
    ///
    /// eikon: only uninterpreted sort constructors yet (datatypes wait for
    /// expr/dtype).
    pub fn instantiate(&self, params: &[TypeNode]) -> TypeNode {
        let nm = self.getNodeManager();
        let k = self.getKind();
        if k == Kind::PARAMETRIC_DATATYPE {
            Assert!(params.len() == self.getNumChildren() - 1);
            let cons = self.index(0);
            let mut paramsNodes = Vec::new();
            paramsNodes.push(cons);
            for t in params {
                paramsNodes.push(t.clone());
            }
            nm.mkTypeNode(Kind::PARAMETRIC_DATATYPE, &paramsNodes)
        } else {
            Assert!(self.isUninterpretedSortConstructor());
            nm.mkSort_ctor(self, params)
        }
    }

    /// Is this a constructor type?
    pub fn isDatatypeConstructor(&self) -> bool {
        self.getKind() == Kind::CONSTRUCTOR_TYPE
    }

    /// Is this a selector type?
    pub fn isDatatypeSelector(&self) -> bool {
        self.getKind() == Kind::SELECTOR_TYPE
    }

    /// Is this a tester type?
    pub fn isDatatypeTester(&self) -> bool {
        self.getKind() == Kind::TESTER_TYPE
    }

    /// Is this a datatype updater type?
    pub fn isDatatypeUpdater(&self) -> bool {
        self.getKind() == Kind::UPDATER_TYPE
    }

    /// Is this a fully instantiated uninterpreted sort?
    pub fn isUninterpretedSort(&self) -> bool {
        let k = self.getKind();
        k == Kind::INSTANTIATED_SORT_TYPE
            || (k == Kind::SORT_TYPE && !self.hasAttribute(SortArityAttr))
    }

    /// Is this a sort constructor kind?
    pub fn isUninterpretedSortConstructor(&self) -> bool {
        self.getKind() == Kind::SORT_TYPE && self.hasAttribute(SortArityAttr)
    }

    /// Is this a raw symbol type?
    pub fn isRawSymbolType(&self) -> bool {
        self.getKind() == Kind::RAW_SYMBOL_TYPE
    }

    /// Get the raw symbol of this raw symbol type.
    pub fn getRawSymbol(&self) -> std::string::String {
        Assert!(self.isRawSymbolType());
        self.getName()
    }

    /// Get sort constructor arity
    pub fn getUninterpretedSortConstructorArity(&self) -> u64 {
        Assert!(self.isUninterpretedSortConstructor() && self.hasAttribute(SortArityAttr));
        self.getAttribute(SortArityAttr)
    }

    /// is unresolved datatype?
    pub fn isUnresolvedDatatype(&self) -> bool {
        self.getAttribute(UnresolvedDatatypeAttr)
    }

    /// Has name? Return true if this node has an associated variable
    /// name (via the attribute expr::VarNameAttr). This is true typically for
    /// user-created types.
    pub fn hasName(&self) -> bool {
        self.hasAttribute(VarNameAttr)
    }

    /// Get the name. Should only be called on nodes such that hasName()
    /// returns true.
    pub fn getName(&self) -> std::string::String {
        self.getAttribute(VarNameAttr)
    }

    /// Get the uninterpreted sort constructor type of an instantiated
    /// uninterpreted sort.
    pub fn getUninterpretedSortConstructor(&self) -> TypeNode {
        Assert!(self.getKind() == Kind::INSTANTIATED_SORT_TYPE);
        self.index(0)
    }
}

/// An iterator over the children of a TypeNode, which it gives as
/// TypeNodes.
pub struct iterator<'a> {
    d_i: crate::expr::node_value::iterator<'a>,
}

impl Iterator for iterator<'_> {
    type Item = TypeNode;

    fn next(&mut self) -> Option<TypeNode> {
        self.d_i.next().map(|c| TypeNode::new_nv(&c.d_nv))
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.d_i.size_hint()
    }
}

impl<'a> IntoIterator for &'a TypeNode {
    type Item = TypeNode;
    type IntoIter = iterator<'a>;

    fn into_iter(self) -> iterator<'a> {
        self.begin()
    }
}

impl Clone for TypeNode {
    fn clone(&self) -> TypeNode {
        TypeNode::new_nv(&self.d_nv)
    }
}

impl Drop for TypeNode {
    fn drop(&mut self) {
        self.d_nv.dec();
    }
}

impl Default for TypeNode {
    /// Default constructor, makes a null expression.
    fn default() -> TypeNode {
        TypeNode::null()
    }
}

impl PartialEq for TypeNode {
    fn eq(&self, typeNode: &TypeNode) -> bool {
        Rc::ptr_eq(&self.d_nv, &typeNode.d_nv)
    }
}

impl Eq for TypeNode {}

/// This is for removal of TypeNodes from sets and comparisons; ids are
/// allocated in increasing order.
impl Ord for TypeNode {
    fn cmp(&self, typeNode: &TypeNode) -> Ordering {
        self.d_nv.d_id.cmp(&typeNode.d_nv.d_id)
    }
}

impl PartialOrd for TypeNode {
    fn partial_cmp(&self, typeNode: &TypeNode) -> Option<Ordering> {
        Some(self.cmp(typeNode))
    }
}

/// `std::hash<TypeNode>`: the id.
impl Hash for TypeNode {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_usize(self.getId() as usize);
    }
}

/// eikon: `TypeNode(n.d_nv)`, which friends of both classes write to view a
/// type as a node and back.
impl From<&TNode> for TypeNode {
    fn from(n: &TNode) -> TypeNode {
        TypeNode::new_nv(&n.d_nv)
    }
}

/// eikon: a short form for debugging and test failures, since printing goes
/// through printer/printer.
impl fmt::Debug for TypeNode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&*self.d_nv, f)
    }
}

/// eikon: `TypeNodeHashFunction` is `std::hash<TypeNode>`.
pub struct TypeNodeHashFunction;

impl TypeNodeHashFunction {
    pub fn hash(tn: &TypeNode) -> usize {
        tn.getId() as usize
    }
}
