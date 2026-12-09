//! Port of src/expr/type_node.{h,cpp}.
//!
//! A TypeNode counts references, as a `Node` does. Its children are type
//! nodes too, but a NodeValue keeps them as `TNode`s, so `operator[]`, which
//! returns a `TypeNode` by value in cvc5, is the method `index` rather than
//! `std::ops::Index` (which can only lend a reference).
//!
//! Not yet ported: `isBitVector(size)`, which nothing ported calls yet.
//!
//! Not ported, because safe mode excludes their types (docs/porting.md,
//! "Safe mode decides the scope"): `isRoundingMode`, `isFiniteField`,
//! `getFfSize`, `isBag`, `getBagElementType`, `isNullable`,
//! `getNullableElementType`, `isFloatingPoint` and the floating-point sizes,
//! the nullable case of `isDatatype`, and `isCodatatype` (no datatype is a
//! codatatype; src/expr/dtype.rs); with them, their cases in
//! `getCardinalityClass`, `isCardinalityLessThan` and `isClosedEnumerable`.

use std::cmp::Ordering;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::rc::Rc;

use crate::base::ostream::{StreamOut, ostream, stringstream};
use crate::expr::attribute_internals::AttrKind;
use crate::expr::dtype::DType;
use crate::expr::kind::{Kind, TypeConstant};
use crate::expr::metakind::metakind;
use crate::expr::metakind::{MetaKind, metaKindOf};
use crate::expr::node::TNode;
use crate::expr::node_builder::NodeBuilder;
use crate::expr::node_manager::NodeManager;
use crate::expr::node_manager_attributes::{SortArityAttr, UnresolvedDatatypeAttr, VarNameAttr};
use crate::expr::node_value::NodeValue;
use crate::options::io_utils as ioutils;
use crate::theory::builtin::abstract_type::AbstractType;
use crate::util::bitvector::BitVectorSize;
use crate::util::cardinality::Cardinality;
use crate::util::cardinality_class::{CardinalityClass, maxCardinalityClass};
use crate::util::hash::HashMap;
use crate::{Assert, DebugUnhandled, attribute, kind};

/// Encapsulation of an NodeValue pointer for Types. The reference count is
/// maintained in the NodeValue.
pub struct TypeNode {
    /// The NodeValue this TypeNode is a reference to.
    pub(crate) d_nv: Rc<NodeValue>,
}

// eikon: type_node.cpp defines these attributes at file scope, before
// TypeNode::getCardinalityClass and TypeNode::isClosedEnumerable.

/// Attribute true for types that have cardinality one
struct TypeCardinalityClassTag;
attribute!(TypeCardinalityClassAttr = Attribute<TypeCardinalityClassTag, u64>);

/// Attribute true for types that are closed enumerable
struct IsClosedEnumerableTag;
struct IsClosedEnumerableComputedTag;
attribute!(IsClosedEnumerableAttr = Attribute<IsClosedEnumerableTag, bool>);
attribute!(IsClosedEnumerableComputedAttr = Attribute<IsClosedEnumerableComputedTag, bool>);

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

    /// Converts this type into a string representation.
    ///
    /// @return the string representation of this type.
    pub fn toString(&self) -> String {
        let mut ss = stringstream::new();
        self.toStream(&mut ss);
        ss.str()
    }

    /// Converts this node into a string representation and sends it to the
    /// given stream
    ///
    /// @param out the stream to serialize this node to
    /// @param language the language in which to output
    pub fn toStream(&self, out: &mut dyn ostream) {
        let mut scope = ioutils::Scope::new(out);
        ioutils::applyDagThresh(&mut *scope, 0);
        self.d_nv.toStream(&mut *scope);
    }

    /// Very basic pretty printer for TypeNode.
    ///
    /// @param out output stream to print to.
    /// @param indent number of spaces to indent the formula by.
    pub fn printAst(&self, out: &mut dyn ostream, indent: Option<i32>) {
        self.d_nv.printAst(out, indent);
    }

    /// Returns true if this type is a null type.
    pub fn isNull(&self) -> bool {
        NodeValue::isNullValue(&self.d_nv)
    }

    /// Returns the cardinality of this type.
    ///
    /// @return a finite or infinite cardinality
    pub fn getCardinality(&self) -> Cardinality {
        kind::getCardinality(self)
    }

    /// Get the cardinality class of this type node. The cardinality class
    /// is static for each type node and does not depend on the state of the
    /// solver. For details on cardinality classes, see util/cardinality_class.h
    ///
    /// @return the cardinality class
    pub fn getCardinalityClass(&self) -> CardinalityClass {
        // check it is already cached
        if self.hasAttribute(TypeCardinalityClassAttr) {
            return CardinalityClass::from_u64(self.getAttribute(TypeCardinalityClassAttr));
        }
        let mut ret = CardinalityClass::INFINITE;
        if self.isUninterpretedSort() {
            ret = CardinalityClass::INTERPRETED_ONE;
        } else if self.isBoolean() || self.isBitVector() {
            // eikon: and floating points, rounding modes and finite fields
            // in cvc5 (above).
            ret = CardinalityClass::FINITE;
        } else if self.isString() || self.isRegExp() || self.isSequence() || self.isRealOrInt() {
            // eikon: and bags in cvc5 (above).
            ret = CardinalityClass::INFINITE;
        } else {
            // recursive case (this may be a parametric sort), we assume infinite for
            // the moment here to prevent infinite loops, which may occur when
            // computing the cardinality of datatype types with foreign types
            self.setAttribute(TypeCardinalityClassAttr, ret as u64);

            if self.isDatatype() {
                let tn = self.clone();
                let dt = self.getDType();
                ret = dt.getCardinalityClass(&tn);
            } else if self.isArray() {
                ret = self.getArrayConstituentType().getCardinalityClass();
                if ret == CardinalityClass::FINITE || ret == CardinalityClass::INTERPRETED_FINITE {
                    let cci = self.getArrayIndexType().getCardinalityClass();
                    // arrays with both finite element types, we take the max with its
                    // index type.
                    ret = maxCardinalityClass(ret, cci);
                }
                // else, array types whose element type is INFINITE, ONE, or
                // INTERPRETED_ONE have the same cardinality class as their range.
            } else if self.isSet() {
                let cc = self.getSetElementType().getCardinalityClass();
                if cc == CardinalityClass::ONE {
                    // 1 -> 2
                    ret = CardinalityClass::FINITE;
                } else if ret == CardinalityClass::INTERPRETED_ONE {
                    // maybe 1 -> maybe finite
                    ret = CardinalityClass::INTERPRETED_FINITE;
                } else {
                    // finite or infinite is unchanged
                    ret = cc;
                }
            } else if self.isFunction() {
                ret = self.getRangeType().getCardinalityClass();
                if ret == CardinalityClass::FINITE || ret == CardinalityClass::INTERPRETED_FINITE {
                    // we may have a larger cardinality class based on the
                    // arguments of the function
                    let argTypes = self.getArgTypes();
                    for argType in &argTypes {
                        let cca = argType.getCardinalityClass();
                        ret = maxCardinalityClass(ret, cca);
                    }
                }
                // else, function types whose range type is INFINITE, ONE, or
                // INTERPRETED_ONE have the same cardinality class as their range.
            } else if self.isDatatypeConstructor() {
                // notice that we require computing the cardinality class of the
                // constructor type, which is equivalent to asking how many
                // constructor applications of the given constructor exist. This
                // is used in several places in the decision procedure for datatypes.
                // The cardinality starts with one.
                ret = CardinalityClass::ONE;
                // we may have a larger cardinality class based on the
                // arguments of the constructor
                let argTypes = self.getArgTypes();
                for argType in &argTypes {
                    let cca = argType.getCardinalityClass();
                    ret = maxCardinalityClass(ret, cca);
                }
            } else {
                // all types we care about should be handled above
                DebugUnhandled!("{}", self.toString());
            }
        }
        self.setAttribute(TypeCardinalityClassAttr, ret as u64);
        ret
    }

    /// Determine if the cardinality of this type is strictly less than `n`.
    /// We do not want to compute the precise cardinality for this for performance
    /// reasons, and will answer false if it is not less than or if we don't know.
    /// @return if the cardinality of this type is strictly less than `n`.
    pub fn isCardinalityLessThan(&self, n: usize) -> bool {
        if self.isBoolean() {
            return n > 2;
        }
        if self.isBitVector() {
            return (n as f64).log2() > self.getBitVectorSize() as f64;
        }
        // eikon: and floating points, rounding modes and finite fields in
        // cvc5 (above).
        false
    }

    /// is closed enumerable type
    ///
    /// This returns true if this type has an enumerator that produces constants
    /// that are fully handled by cvc5's quantifier-free theory solvers. Examples
    /// of types that are not closed enumerable are:
    /// (1) uninterpreted sorts,
    /// (2) arrays,
    /// (3) codatatypes,
    /// (4) functions,
    /// (5) parametric sorts involving any of the above.
    pub fn isClosedEnumerable(&self) -> bool {
        // check it is already cached
        if !self.getAttribute(IsClosedEnumerableComputedAttr) {
            let mut ret = true;
            // eikon: and codatatypes in cvc5 (above).
            if self.isArray() || self.isUninterpretedSort() || self.isFunction() || self.isRegExp()
            {
                ret = false;
            } else if self.isSet() {
                ret = self.getSetElementType().isClosedEnumerable();
            } else if self.isSequence() {
                ret = self.getSequenceElementType().isClosedEnumerable();
            } else if self.isDatatype() {
                // avoid infinite loops: initially set to true
                self.setAttribute(IsClosedEnumerableAttr, ret);
                self.setAttribute(IsClosedEnumerableComputedAttr, true);
                let tn = self.clone();
                let dt = self.getDType();
                'outer: for i in 0..dt.getNumConstructors() {
                    let ci = dt.index(i);
                    for j in 0..ci.getNumArgs() {
                        let ctn = ci.index(j).getRangeType();
                        if tn != ctn && !ctn.isClosedEnumerable() {
                            ret = false;
                            break 'outer;
                        }
                    }
                }
            }
            self.setAttribute(IsClosedEnumerableAttr, ret);
            self.setAttribute(IsClosedEnumerableComputedAttr, true);
            return ret;
        }
        self.getAttribute(IsClosedEnumerableAttr)
    }

    /// Is this a first-class type?
    /// First-class types are types for which:
    /// (1) we handle equalities between terms of that type, and
    /// (2) they are allowed to be parameters of parametric types (e.g. index or
    /// element types of arrays).
    ///
    /// Examples of types that are first-class include sorts, records, tuples,
    /// datatypes, arrays, bitvectors, integers and booleans.
    ///
    /// Examples of types that are not first-class include constructor types,
    /// selector types, tester types, regular expressions and SExprs.
    pub fn isFirstClass(&self) -> bool {
        let k = self.getKind();
        k != Kind::CONSTRUCTOR_TYPE
            && k != Kind::SELECTOR_TYPE
            && k != Kind::TESTER_TYPE
            && k != Kind::UPDATER_TYPE
            && k != Kind::ABSTRACT_TYPE
            && (k != Kind::TYPE_CONSTANT
                || *self.getConst::<TypeConstant>() != TypeConstant::SEXPR_TYPE)
    }

    /// Returns whether this type is well-founded.
    ///
    /// @return true iff the type is well-founded
    pub fn isWellFounded(&self) -> bool {
        kind::isWellFounded(self)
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

    /// Is this a Set type?
    pub fn isSet(&self) -> bool {
        self.getKind() == Kind::SET_TYPE
    }

    /// Is this a Relation type?
    pub fn isRelation(&self) -> bool {
        self.getKind() == Kind::SET_TYPE && self.index(0).getKind() == Kind::TUPLE_TYPE
    }

    /// Is this a Sequence type?
    pub fn isSequence(&self) -> bool {
        self.getKind() == Kind::SEQUENCE_TYPE
    }

    /// Is this an abstract type?
    pub fn isAbstract(&self) -> bool {
        self.getKind() == Kind::ABSTRACT_TYPE
    }

    /// Is this a fully abstract type?
    pub fn isFullyAbstract(&self) -> bool {
        self.getKind() == Kind::ABSTRACT_TYPE && self.getAbstractedKind() == Kind::ABSTRACT_TYPE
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

    /// Get the element type (for sequence types)
    pub fn getSequenceElementType(&self) -> TypeNode {
        Assert!(self.isSequence());
        self.index(0)
    }

    /// Get the abstract kind (for abstract types)
    pub fn getAbstractedKind(&self) -> Kind {
        Assert!(self.isAbstract());
        let ak = self.getConst::<AbstractType>();
        ak.getKind()
    }

    /// Is maybe kind. Return true if an instance of this type may have kind
    /// k. This is true if the kind of this sort is k, or if it is a abstract
    /// type whose abstracted kind is k or ABSTRACT_TYPE (the fully abstract
    /// type).
    ///
    /// For example:
    /// isMaybeKind ? BITVECTOR_TYPE = true
    /// isMaybeKind ? SET_TYPE = true
    /// isMaybeKind ?Set SET_TYPE = true
    /// isMaybeKind (Set Int) SET_TYPE = true
    /// isMaybeKind (_ BitVec 4) SET_TYPE = false
    /// isMaybeKind ?BitVec SET_TYPE = false
    pub fn isMaybeKind(&self, k: Kind) -> bool {
        let tk = self.getKind();
        if tk == k {
            return true;
        }
        if tk == Kind::ABSTRACT_TYPE {
            let tak = self.getAbstractedKind();
            return tak == Kind::ABSTRACT_TYPE || tak == k;
        }
        false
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

    /// Is instance of, returns true if this type is equivalent to the
    /// leastUpperBound (see TypeNode::leastUpperBound) of itself and t.
    pub fn isInstanceOf(&self, t: &TypeNode) -> bool {
        self.leastUpperBound(t) == *self
    }

    /// Is comparable to type t, returns true if this type and t have a
    /// non-null leastUpperBound (see TypeNode::leastUpperBound).
    pub fn isComparableTo(&self, t: &TypeNode) -> bool {
        // could do join or meet here
        !self.unifyInternal(t, true).isNull()
    }

    /// Least upper bound with type.
    ///
    /// We consider a partial order on types such that T1 <= T2 if T2 is an
    /// instance of T1.
    ///
    /// This returns the most specific type that is an instance
    /// of both this and t, or null if this type and t are incompatible.
    ///
    /// For example:
    /// ?BitVec <lub> ? = ?BitVec
    /// (Array ?BitVec Int) <lub> (Array (_ BitVec 4) ?) = (Array (_ BitVec 4) Int)
    /// (Array ? Int) <lub> (Array ? Real) = null.
    pub fn leastUpperBound(&self, t: &TypeNode) -> TypeNode {
        self.unifyInternal(t, true)
    }

    /// Greatest lower bound with type. The dual of leastUpperBound, for
    /// example:
    /// ?BitVec <glb> ? = ?
    /// (Array ?BitVec Int) <glb> (Array (_ BitVec 4) ?) = (Array ?BitVec ?)
    /// (Array ? Int) <glb> (Array ? Real) = null.
    pub fn greatestLowerBound(&self, t: &TypeNode) -> TypeNode {
        self.unifyInternal(t, false)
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
        Assert!(self.isInstantiated());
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

    /// Is this a record type?
    pub fn isRecord(&self) -> bool {
        self.getKind() == Kind::DATATYPE_TYPE && self.getDType().isRecord()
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

    /// Is this a bit-vector type?
    pub fn isBitVector(&self) -> bool {
        self.getKind() == Kind::BITVECTOR_TYPE
    }

    /// Is this a datatype type?
    pub fn isDatatype(&self) -> bool {
        let k = self.getKind();
        k == Kind::DATATYPE_TYPE || k == Kind::PARAMETRIC_DATATYPE || k == Kind::TUPLE_TYPE
    }

    /// Is this a parametric datatype type?
    pub fn isParametricDatatype(&self) -> bool {
        self.getKind() == Kind::PARAMETRIC_DATATYPE
    }

    /// Is this a fully instantiated datatype type
    pub fn isInstantiatedDatatype(&self) -> bool {
        let k = self.getKind();
        if k == Kind::DATATYPE_TYPE || k == Kind::TUPLE_TYPE {
            return true;
        }
        if k != Kind::PARAMETRIC_DATATYPE {
            return false;
        }
        let dt = self.index(0).getDType();
        let n = dt.getNumParameters();
        Assert!(n < self.getNumChildren());
        for i in 0..n {
            if dt.getParameter(i) == self.index(i + 1) {
                return false;
            }
        }
        true
    }

    /// Is this an uninterpreted sort constructed from instantiating an
    /// uninterpreted sort constructor?
    pub fn isInstantiatedUninterpretedSort(&self) -> bool {
        self.getKind() == Kind::INSTANTIATED_SORT_TYPE
    }

    /// Return true if this is an instantiated parametric datatype or
    /// uninterpreted sort constructor type.
    pub fn isInstantiated(&self) -> bool {
        self.isInstantiatedDatatype() || self.isInstantiatedUninterpretedSort()
    }

    /// Is this a sygus datatype type
    pub fn isSygusDatatype(&self) -> bool {
        if self.isDatatype() {
            return self.getDType().isSygus();
        }
        false
    }

    /// Instantiate parametric type (parametric datatype or uninterpreted sort
    /// constructor type).
    ///
    /// The parameter params should be non-empty for parametric datatypes and
    /// sort constructors.
    ///
    /// If this TypeNode is a parametric datatype, this constructs the
    /// instantiated version of this parametric datatype. For example, passing
    /// (par (T) (List T)), { Int } will return (List Int).
    ///
    /// If this is an uninterpreted sort constructor type, this constructs the
    /// instantiated version of this sort constructor. For example, for a sort
    /// constructor declared via (declare-sort U 2), passing { Int, Int } will
    /// generate the instantiated sort (U Int Int).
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

    /// Is this an instantiated datatype parameter
    pub fn isParameterInstantiatedDatatype(&self, n: usize) -> bool {
        Assert!(self.getKind() == Kind::PARAMETRIC_DATATYPE);
        let dt = self.index(0).getDType();
        Assert!(n < dt.getNumParameters());
        dt.getParameter(n) != self.index(n + 1)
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

    /// Get the internal Datatype specification from a datatype type.
    ///
    /// eikon: the NodeManager's `Rc` of it, where cvc5 returns a reference
    /// (docs/porting.md, "Conventions to confirm").
    pub fn getDType(&self) -> Rc<DType> {
        self.getNodeManager().getDTypeFor(self)
    }

    /// Get the size of this bit-vector type.
    pub fn getBitVectorSize(&self) -> u32 {
        Assert!(self.isBitVector());
        u32::from(*self.getConst::<BitVectorSize>())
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

    /// Unify internal, for computing leastUpperBound and greatestLowerBound
    fn unifyInternal(&self, t: &TypeNode, isLub: bool) -> TypeNode {
        Assert!(!self.isNull() && !t.isNull());
        if *self == *t {
            return t.clone();
        }
        if t.isAbstract() {
            let tak = t.getAbstractedKind();
            if tak == Kind::ABSTRACT_TYPE {
                // everything is unifiable with the fully abstract type
                return if isLub { self.clone() } else { t.clone() };
            }
            // ABSTRACT_TYPE{k} is unifiable with types with kind k
            if self.getKind() == tak {
                return if isLub { self.clone() } else { t.clone() };
            }
        }
        // same as above, swapping this and t
        if self.isAbstract() {
            let ak = self.getAbstractedKind();
            if ak == Kind::ABSTRACT_TYPE {
                return if isLub { t.clone() } else { self.clone() };
            }
            if t.getKind() == ak {
                return if isLub { t.clone() } else { self.clone() };
            }
        }
        let k = self.getKind();
        let tk = t.getKind();
        if k == Kind::TYPE_CONSTANT {
            // Special case: String is comparable to (Seq ?). This must be a
            // special case since String is defined in RARE/Eunoia to be
            // (Seq Char), but String is a base type in cvc5's internals. This
            // special case could be removed if `String` was a macro for
            // `(Seq Char)`, however this would lead to complications, since
            // `Char` is intentionally a sort we do not export in our API.
            if tk == Kind::SEQUENCE_TYPE && t.index(0).isFullyAbstract() && self.isString() {
                return if isLub { self.clone() } else { t.clone() };
            }
            return TypeNode::null();
        }
        if k != tk {
            // Symmetric special case as above for comparing String and (Seq ?).
            if k == Kind::SEQUENCE_TYPE && self.index(0).isFullyAbstract() && t.isString() {
                return if isLub { t.clone() } else { self.clone() };
            }
            // different kinds, or distinct constants
            return TypeNode::null();
        }
        let nchild = self.getNumChildren();
        if nchild == 0 || nchild != t.getNumChildren() {
            // different arities
            return TypeNode::null();
        }
        let mut nb = NodeBuilder::new(&self.getNodeManager(), Some(k));
        for i in 0..nchild {
            let c = self.index(i);
            let tc = t.index(i);
            let jc = c.unifyInternal(&tc, isLub);
            if jc.isNull() {
                // incompatible component type
                return jc;
            }
            nb <<= &jc;
        }
        nb.constructTypeNode()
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

/// `std::ostream& operator<<(std::ostream& out, const TypeNode& n)`: printed
/// with the stream's settings, so a type has no `Display` (docs/porting.md,
/// "Streams").
impl StreamOut for TypeNode {
    fn stream_out(&self, out: &mut dyn ostream) {
        self.toStream(out);
    }
}

/// eikon: `TypeNodeHashFunction` is `std::hash<TypeNode>`.
pub struct TypeNodeHashFunction;

impl TypeNodeHashFunction {
    pub fn hash(tn: &TypeNode) -> usize {
        tn.getId() as usize
    }
}
