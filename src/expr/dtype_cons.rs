//! Port of src/expr/dtype_cons.{h,cpp}.
//!
//! A class representing a datatype constructor.
//!
//! eikon: a DTypeConstructor is shared as an `Rc` where cvc5 shares a
//! `std::shared_ptr`, and what cvc5 sets through that pointer (its
//! arguments, its sygus operator, and what resolution sets) is in
//! `RefCell`s, so its methods take `&self` (docs/porting.md, "Conventions
//! to confirm"). `operator[]` returns the selector's `Rc`, as the method
//! `index`, and `getArgs` lends the vector. Its friend DType reaches its
//! fields, which are `pub(crate)`. Of the overloads of `addArg`, the one
//! that takes a selector is `addArg_selector`. Trace output is not ported.
//!
//! `std::hash<DTypeConstructor>` is `DTypeConstructorHashFunction::hash`,
//! which hashes the name with Rust's default hasher where cvc5 uses the C++
//! standard library's `std::hash<std::string>`, as nothing depends on the
//! value.
//!
//! Left out: `d_testerName`, which cvc5 declares but never sets or reads.

use std::cell::{Ref, RefCell};
use std::collections::BTreeMap;
use std::rc::Rc;

use crate::base::ostream::{StreamOut, ostream};
use crate::expr;
use crate::expr::ascription_type::AscriptionType;
use crate::expr::dtype::{DType, DTypeConsIndexAttr, DTypeIndexAttr};
use crate::expr::dtype_selector::DTypeSelector;
use crate::expr::internal_skolem_id::{InternalSkolemId, SkolemFlags};
use crate::expr::kind::Kind;
use crate::expr::node::Node;
use crate::expr::node_builder::NodeBuilder;
use crate::expr::node_manager::NodeManager;
use crate::expr::type_matcher::TypeMatcher;
use crate::expr::type_node::TypeNode;
use crate::util::cardinality::Cardinality;
use crate::util::cardinality_class::{CardinalityClass, maxCardinalityClass};
use crate::util::hash::HashSet;
use crate::{Assert, attribute};

pub struct SygusAnyConstAttributeId;
attribute!(
    /// Attribute true for variables that represent any constant
    pub SygusAnyConstAttribute = Attribute<SygusAnyConstAttributeId, bool>
);

/// The Node-level representation of a constructor for a datatype, which
/// currently resides in the Expr-level DatatypeConstructor class
/// (expr/datatype.h).
///
/// eikon: the implicit copy constructor is `Clone`, which shares the
/// selectors, as copying their `shared_ptr`s does (the API copies
/// constructors, src/api/cpp/cvc5.rs).
#[derive(Clone)]
pub struct DTypeConstructor {
    /// the name of the constructor
    pub(crate) d_name: std::string::String,
    /// the constructor expression
    pub(crate) d_constructor: RefCell<Node>,
    /// the tester for this constructor
    pub(crate) d_tester: RefCell<Node>,
    /// the arguments of this constructor
    pub(crate) d_args: RefCell<Vec<Rc<DTypeSelector>>>,
    /// sygus operator
    pub(crate) d_sygusOp: RefCell<Node>,
    /// weight
    pub(crate) d_weight: u32,
    /// shared selectors for each type
    ///
    /// This stores the shared (constructor-agnotic)
    /// selectors that access the fields of this datatype.
    /// In the terminology of "DTypes with Shared Selectors",
    /// this stores:
    ///   sel_{dtt}^{T1,atos(T1,C,1)}, ...,
    ///   sel_{dtt}^{Tn,atos(Tn,C,n)}
    /// where C is this constructor, which has type
    /// T1 x ... x Tn -> dtt above.
    /// We store this information for (possibly multiple)
    /// datatype types dtt, since this constructor may be
    /// for a parametric datatype, where dtt is an instantiated
    /// parametric datatype.
    pub(crate) d_sharedSelectors: RefCell<BTreeMap<TypeNode, Vec<Node>>>,
    /// for each type, a cache mapping from shared selectors to
    /// its argument index for this constructor.
    pub(crate) d_sharedSelectorIndex: RefCell<BTreeMap<TypeNode, BTreeMap<Node, u32>>>,
    /// A cache for computeCardinalityInfo.
    pub(crate) d_cardInfo: RefCell<BTreeMap<TypeNode, (CardinalityClass, bool)>>,
}

impl DTypeConstructor {
    /// Create a new datatype constructor with the given name for the
    /// constructor and the same name (prefixed with "is_") for the
    /// tester.  The actual constructor and tester (meaning, the Nodes
    /// representing operators for these entities) aren't created until
    /// resolution time.
    ///
    /// weight is the value that this constructor carries when computing size
    /// for SyGuS. For example, if A, B, C have weights 0, 1, and 3 respectively,
    /// then C( B( A() ), B( A() ) ) has size 5.
    pub fn new(name: impl Into<std::string::String>, weight: Option<u32>) -> DTypeConstructor {
        let name = name.into();
        let weight = weight.unwrap_or(1);
        // We don't want to introduce a new data member, because eventually
        // we're going to be a constant stuffed inside a node.  So we stow
        // the tester name away inside the constructor name until
        // resolution.
        let c = DTypeConstructor {
            d_name: name,
            d_constructor: RefCell::new(Node::null()),
            d_tester: RefCell::new(Node::null()),
            d_args: RefCell::new(Vec::new()),
            d_sygusOp: RefCell::new(Node::null()),
            d_weight: weight,
            d_sharedSelectors: RefCell::new(BTreeMap::new()),
            d_sharedSelectorIndex: RefCell::new(BTreeMap::new()),
            d_cardInfo: RefCell::new(BTreeMap::new()),
        };
        Assert!(!c.d_name.is_empty());
        c
    }

    /// Add an argument (i.e., a data field) of the given name and type
    /// to this constructor.  Selector names need not be unique;
    /// they are for convenience and pretty-printing only.
    pub fn addArg(&self, selectorName: impl Into<std::string::String>, rangeType: &TypeNode) {
        let selectorName = selectorName.into();
        // We don't want to introduce a new data member, because eventually
        // we're going to be a constant stuffed inside a node.  So we stow
        // the selector type away inside a var until resolution (when we can
        // create the proper selector type)
        Assert!(!self.isResolved());
        Assert!(!rangeType.isNull());
        let sel = NodeManager::mkDummySkolem(
            &format!("unresolved_{}", selectorName),
            rangeType,
            Some(SkolemFlags::SKOLEM_EXACT_NAME),
        );
        // can use null updater for now
        let nullNode = Node::null();
        let a = Rc::new(DTypeSelector::new(selectorName, sel, nullNode));
        self.addArg_selector(a);
    }

    /// Add an argument, given a pointer to a selector object.
    pub fn addArg_selector(&self, a: Rc<DTypeSelector>) {
        self.d_args.borrow_mut().push(a);
    }

    /// Add a self-referential (i.e., a data field) of the given name
    /// to this Datatype constructor that refers to the enclosing
    /// Datatype.  For example, using the familiar "nat" Datatype, to
    /// create the "pred" field for "succ" constructor, one uses
    /// succ::addArgSelf("pred")---the actual Type
    /// cannot be passed because the Datatype is still under
    /// construction.  Selector names need not be unique; they are for
    /// convenience and pretty-printing only.
    ///
    /// This is a special case of
    /// DTypeConstructor::addArg(std::string).
    pub fn addArgSelf(&self, selectorName: impl Into<std::string::String>) {
        let nullNode = Node::null();
        let a = Rc::new(DTypeSelector::new(
            selectorName.into() + "\0",
            nullNode.clone(),
            nullNode,
        ));
        self.addArg_selector(a);
    }

    /// Get the name of this constructor.
    pub fn getName(&self) -> &str {
        &self.d_name
    }

    /// Get the constructor operator of this constructor.  The
    /// DType must be resolved.
    pub fn getConstructor(&self) -> Node {
        Assert!(self.isResolved());
        self.d_constructor.borrow().clone()
    }

    /// Get the specialized constructor term of this constructor, which is
    /// the constructor wrapped in a APPLY_TYPE_ASCRIPTION. This is required
    /// for constructing applications of constructors for parametric datatypes.
    pub fn getInstantiatedConstructor(&self, returnType: &TypeNode) -> Node {
        Assert!(self.isResolved());
        let nm = returnType.getNodeManager();
        let asc = nm.mkConst(&AscriptionType::new(
            self.getInstantiatedConstructorType(returnType),
        ));
        let d_constructor = self.d_constructor.borrow().clone();
        nm.mkNode(Kind::APPLY_TYPE_ASCRIPTION, (&asc, &d_constructor))
    }

    /// Get the tester operator of this constructor.  The
    /// DType must be resolved.
    pub fn getTester(&self) -> Node {
        Assert!(self.isResolved());
        self.d_tester.borrow().clone()
    }

    //-------------------------------------- sygus

    /// set sygus
    ///
    /// Set that this constructor is a sygus datatype constructor that encodes
    /// operator op. If op is a skolem with id SYGUS_ANY_CONSTANT, then this
    /// is treated as the "any constant" constructor.
    pub fn setSygus(&self, op: &Node) {
        Assert!(!self.isResolved());
        let old = self.d_sygusOp.replace(op.clone());
        drop(old);
        if op.getKind() == Kind::SKOLEM {
            // check if stands for the "any constant" constructor
            if op.getInternalSkolemId() == InternalSkolemId::SYGUS_ANY_CONSTANT {
                // mark with attribute, which is a faster lookup
                op.setAttribute(SygusAnyConstAttribute, true);
            }
        }
    }

    /// get sygus op
    ///
    /// This method returns the operator or term that this constructor represents
    /// in the sygus encoding. This may be a builtin operator, defined function,
    /// variable, or constant that this constructor encodes in this deep embedding.
    pub fn getSygusOp(&self) -> Node {
        Assert!(self.isResolved());
        self.d_sygusOp.borrow().clone()
    }

    /// is this a sygus identity function?
    ///
    /// This returns true if the sygus operator of this datatype constructor is
    /// of the form (lambda (x) x).
    pub fn isSygusIdFunc(&self) -> bool {
        Assert!(self.isResolved());
        let d_sygusOp = self.d_sygusOp.borrow().clone();
        Assert!(!d_sygusOp.isNull());
        d_sygusOp.getKind() == Kind::LAMBDA
            && d_sygusOp[0].getNumChildren() == 1
            && d_sygusOp[0][0] == d_sygusOp[1]
    }

    /// is this the "any constant" constructor?
    pub fn isSygusAnyConstant(&self) -> bool {
        Assert!(self.isResolved());
        let d_sygusOp = self.d_sygusOp.borrow().clone();
        Assert!(!d_sygusOp.isNull());
        Self::isSygusAnyConstantOp(&d_sygusOp)
    }

    /// is n is the "any constant" sygus operator?
    pub fn isSygusAnyConstantOp(n: &Node) -> bool {
        n.getAttribute(SygusAnyConstAttribute)
    }

    /// get weight
    ///
    /// Get the weight of this constructor. This value is used when computing the
    /// size of datatype terms that involve this constructor.
    pub fn getWeight(&self) -> u32 {
        Assert!(self.isResolved());
        self.d_weight
    }

    //-------------------------------------- end sygus

    /// Get the number of arguments (so far) of this DType constructor.
    pub fn getNumArgs(&self) -> usize {
        self.d_args.borrow().len()
    }

    /// Get the specialized constructor type for a parametric
    /// constructor; this call is only permitted after resolution.
    /// Given a (concrete) returnType, the constructor's concrete
    /// type in this parametric datatype is returned.
    ///
    /// For instance, if the datatype is list[T], with constructor
    /// "cons[T]" of type "T -> list[T] -> list[T]", then calling
    /// this function with "list[int]" will return the concrete
    /// "cons" constructor type for lists of int---namely,
    /// "int -> list[int] -> list[int]".
    pub fn getInstantiatedConstructorType(&self, returnType: &TypeNode) -> TypeNode {
        Assert!(self.isResolved());
        Assert!(
            returnType.isDatatype(),
            "DTypeConstructor::getInstantiatedConstructorType: expected datatype, got {}",
            returnType.toString()
        );
        let d_constructor = self.d_constructor.borrow().clone();
        let ctn = d_constructor.getType(None);
        let dt = DType::datatypeOf(&d_constructor);
        if !dt.isParametric() {
            // if the datatype is not parametric, then no specialization is needed
            return ctn;
        }
        let dtt = dt.getTypeNode();
        let mut m = TypeMatcher::new(&dtt);
        m.doMatching(&dtt, returnType);
        let mut subst: Vec<TypeNode> = Vec::new();
        m.getMatches(&mut subst);
        let params = dt.getParameters();
        ctn.substitute_iter(&params, &subst, None)
    }

    /// Get the list of arguments to this constructor.
    pub fn getArgs(&self) -> Ref<'_, Vec<Rc<DTypeSelector>>> {
        self.d_args.borrow()
    }

    /// Return the cardinality of this constructor (the product of the
    /// cardinalities of its arguments).
    pub fn getCardinality(&self) -> Cardinality {
        Assert!(self.isResolved());

        let mut c = Cardinality::new(1);

        let nargs = self.d_args.borrow().len();
        for i in 0..nargs {
            c *= &self.getArgType(i).getCardinality();
        }

        c
    }

    /// Return the cardinality class, which indicates if the type has cardinality
    /// one, is finite or infinite, possibly dependent on uninterpreted sorts being
    /// finite.
    ///
    /// Note that the cardinality of a constructor is equivalent to asking how
    /// many applications of this constructor exist.
    pub fn getCardinalityClass(&self, t: &TypeNode) -> CardinalityClass {
        let cinfo = self.computeCardinalityInfo(t);
        cinfo.0
    }

    /// Has finite external argument type. This returns true if this constructor
    /// has an argument type that is not a datatype and is interpreted as a
    /// finite type. This function can only be called for resolved constructors.
    pub fn hasFiniteExternalArgType(&self, t: &TypeNode) -> bool {
        let cinfo = self.computeCardinalityInfo(t);
        cinfo.1
    }

    /// Compute cardinality info, returns a pair where its first component is
    /// an identifier indicating the cardinality type of this constructor for
    /// type t, and a Boolean indicating whether the constructor has any arguments
    /// that have finite external type.
    fn computeCardinalityInfo(&self, t: &TypeNode) -> (CardinalityClass, bool) {
        if let Some(info) = self.d_cardInfo.borrow().get(t) {
            return *info;
        }
        let mut ret: (CardinalityClass, bool) = (CardinalityClass::ONE, false);
        let mut instTypes: Vec<TypeNode> = Vec::new();
        let mut paramTypes: Vec<TypeNode> = Vec::new();
        let isParam = t.isParametricDatatype();
        if isParam {
            paramTypes = t.getDType().getParameters();
            instTypes = t.getInstantiatedParamTypes();
        }
        for i in 0..self.getNumArgs() {
            let mut tc = self.getArgType(i);
            if isParam {
                tc = tc.substitute_iter(&paramTypes, &instTypes, None);
            }
            // get the current cardinality class
            let cctc = tc.getCardinalityClass();
            // update ret.first to the max cardinality class
            ret.0 = maxCardinalityClass(ret.0, cctc);
            if cctc != CardinalityClass::INFINITE {
                // if the argument is (interpreted) finite and external, set the flag
                // for indicating it has a finite external argument
                ret.1 = ret.1 || !tc.isDatatype();
            }
        }
        self.d_cardInfo.borrow_mut().insert(t.clone(), ret);
        ret
    }

    /// Returns true iff this constructor has already been
    /// resolved.
    pub fn isResolved(&self) -> bool {
        !self.d_tester.borrow().isNull()
    }

    /// Get the ith DTypeConstructor arg.
    ///
    /// eikon: `operator[]`, which returns a reference, returns the
    /// selector's `Rc`.
    pub fn index(&self, index: usize) -> Rc<DTypeSelector> {
        Assert!(index < self.getNumArgs());
        Rc::clone(&self.d_args.borrow()[index])
    }

    /// Get argument type. Returns the return type of the i^th selector of this
    /// constructor.
    pub fn getArgType(&self, index: usize) -> TypeNode {
        Assert!(index < self.getNumArgs());
        self.index(index).getType().getDatatypeSelectorRangeType()
    }

    /// get selector internal
    ///
    /// This gets the (unshared) selector for the index^th argument
    /// of this constructor.
    pub fn getSelector(&self, index: usize) -> Node {
        Assert!(self.isResolved());
        Assert!(index < self.getNumArgs());
        self.d_args.borrow()[index].getSelector()
    }

    /// This returns a shared (constructor-agnotic) selector, which
    /// in the terminology of "DTypes with Shared Selectors", is:
    ///   sel_{dtt}^{T,atos(T,C,index)}
    /// where C is this constructor, and T is the type
    /// of the index^th field of this constructor.
    /// The semantics of sel_{dtt}^{T,n}( t ) is the n^th field of
    /// type T of constructor term t if one exists, or is
    /// unconstrained otherwise.
    pub fn getSharedSelector(&self, domainType: &TypeNode, index: usize) -> Node {
        Assert!(self.isResolved());
        Assert!(index < self.getNumArgs());
        self.computeSharedSelectors(domainType);
        let sharedSelectors = self.d_sharedSelectors.borrow();
        let selectors = &sharedSelectors[domainType];
        Assert!(selectors.len() == self.getNumArgs());
        selectors[index].clone()
    }

    /// get selector index internal
    ///
    /// This gets the argument number of this constructor
    /// that the selector sel accesses. It returns -1 if the
    /// selector sel is not a selector for this constructor.
    ///
    /// In the terminology of "DTypes with Shared Selectors",
    /// if sel is sel_{dtt}^{T,index} for some (T, index), where
    /// dtt is the datatype type whose datatype is the owner
    /// of this constructor, then this method returns
    ///   stoa(T,C,index)
    pub fn getSelectorIndexInternal(&self, sel: &Node) -> i32 {
        Assert!(self.isResolved());
        Assert!(sel.getType(None).isDatatypeSelector());
        // might be a builtin selector
        if sel.hasAttribute(DTypeIndexAttr) {
            let sindex = DType::indexOf(sel);
            if self.getNumArgs() > sindex && self.d_args.borrow()[sindex].getSelector() == *sel {
                return sindex as i32;
            }
        }
        // otherwise, check shared selector
        let domainType = sel.getType(None).getDatatypeSelectorDomainType();
        self.computeSharedSelectors(&domainType);
        let sharedSelectorIndex = self.d_sharedSelectorIndex.borrow();
        if let Some(its) = sharedSelectorIndex
            .get(&domainType)
            .and_then(|m| m.get(sel))
        {
            return *its as i32;
        }
        -1
    }

    /// get selector index for name
    ///
    /// Returns the index of selector with the given name, or -1 if it
    /// does not exist.
    pub fn getSelectorIndexForName(&self, name: &str) -> i32 {
        for i in 0..self.getNumArgs() {
            if self.d_args.borrow()[i].getName() == name {
                return i as i32;
            }
        }
        -1
    }

    /// involves external type
    ///
    /// Get whether this constructor has a subfield
    /// in any constructor that is not a datatype type.
    pub fn involvesExternalType(&self) -> bool {
        for i in 0..self.getNumArgs() {
            if !self.getArgType(i).isDatatype() {
                return true;
            }
        }
        false
    }

    /// involves uninterpreted type
    ///
    /// Get whether this constructor has a subfield
    /// in any constructor that is an uninterpreted type.
    ///
    /// eikon: as in cvc5, this is true if an argument type is *not* an
    /// uninterpreted sort, the opposite of what the description says.
    pub fn involvesUninterpretedType(&self) -> bool {
        for i in 0..self.getNumArgs() {
            if !self.getArgType(i).isUninterpretedSort() {
                return true;
            }
        }
        false
    }

    /// Compute the cardinality of this constructor, where t is the type of the
    /// datatype it belongs to. The arguments processing and minRecIndex are as
    /// in DType::computeCardinality.
    pub(crate) fn computeCardinality(
        &self,
        t: &TypeNode,
        processing: &mut Vec<TypeNode>,
        minRecIndex: &mut usize,
    ) -> Cardinality {
        let mut c = Cardinality::new(1);
        let mut instTypes: Vec<TypeNode> = Vec::new();
        let mut paramTypes: Vec<TypeNode> = Vec::new();
        let isParam = t.isParametricDatatype();
        if isParam {
            paramTypes = t.getDType().getParameters();
            instTypes = t.getInstantiatedParamTypes();
        }
        let nargs = self.d_args.borrow().len();
        for i in 0..nargs {
            let mut tc = self.getArgType(i);
            if isParam {
                tc = tc.substitute_iter(&paramTypes, &instTypes, None);
            }
            if tc.isDatatype() {
                let dt = tc.getDType();
                c *= &dt.computeCardinality(&tc, processing, minRecIndex);
            } else {
                c *= &tc.getCardinality();
            }
        }
        c
    }

    /// compute whether this datatype is well-founded
    pub(crate) fn computeWellFounded(&self, processing: &mut Vec<TypeNode>) -> bool {
        for i in 0..self.getNumArgs() {
            let t = self.getArgType(i);
            // must look at all types that occur as subterms of t, as we could have
            // nested recursion.
            let mut ctypes: HashSet<TypeNode> = HashSet::default();
            expr::getComponentTypes(&t, &mut ctypes);
            for ct in &ctypes {
                if ct.isDatatype() {
                    let dt = ct.getDType();
                    if !dt.computeWellFounded(processing) {
                        return false;
                    }
                }
            }
        }
        true
    }

    /// compute ground term
    ///
    /// This method is used for constructing a term that is an application
    /// of this constructor whose type is t.
    ///
    /// The argument processing is the set of datatype types we are currently
    /// traversing. This is used to avoid infinite loops.
    ///
    /// The argument gt caches the ground terms we have computed so far.
    ///
    /// The argument isValue is whether we are constructing a constant value. If
    /// this flag is false, we are constructing a canonical ground term that is
    /// not necessarily constant.
    pub(crate) fn computeGroundTerm(
        &self,
        t: &TypeNode,
        processing: &mut Vec<TypeNode>,
        gt: &RefCell<BTreeMap<TypeNode, Node>>,
        isValue: bool,
    ) -> Node {
        let nm = t.getNodeManager();
        let mut groundTerms: Vec<Node> = Vec::new();
        groundTerms.push(self.getConstructor());

        // for each selector, get a ground term
        let mut instTypes: Vec<TypeNode> = Vec::new();
        let mut paramTypes: Vec<TypeNode> = Vec::new();
        let isParam = t.isParametricDatatype();
        if isParam {
            paramTypes = t.getDType().getParameters();
            instTypes = t.clone().getInstantiatedParamTypes();
        }
        for i in 0..self.getNumArgs() {
            let mut selType = self.getArgType(i);
            if isParam {
                selType = selType.substitute_iter(&paramTypes, &instTypes, None);
            }
            let arg: Node;
            if selType.isDatatype() {
                let itgt = gt.borrow().get(&selType).cloned();
                if let Some(itgt) = itgt {
                    arg = itgt;
                } else {
                    let dt = selType.getDType();
                    arg = dt.computeGroundTerm(&selType, processing, isValue);
                }
            } else {
                // call mkGroundValue or mkGroundTerm based on isValue
                arg = if isValue {
                    NodeManager::mkGroundValue(&selType)
                } else {
                    NodeManager::mkGroundTerm(&selType)
                };
            }
            if arg.isNull() {
                return Node::null();
            } else {
                Assert!(
                    !isValue || arg.isConst(),
                    "Expected non-constant constructor argument : {} of type {}",
                    arg.toString(),
                    arg.getType(None).toString()
                );
                groundTerms.push(arg);
            }
        }

        let mut groundTerm = nm.mkNode(Kind::APPLY_CONSTRUCTOR, &groundTerms);
        if isParam {
            Assert!(DType::datatypeOf(&self.d_constructor.borrow()).isParametric());
            // type is parametric, must apply type ascription
            groundTerms[0] = nm.mkNode(
                Kind::APPLY_TYPE_ASCRIPTION,
                (
                    &nm.mkConst(&AscriptionType::new(self.getInstantiatedConstructorType(t))),
                    &groundTerms[0],
                ),
            );
            groundTerm = nm.mkNode(Kind::APPLY_CONSTRUCTOR, &groundTerms);
        }
        Assert!(
            !isValue || groundTerm.isConst(),
            "Non-constant term {} returned for computeGroundTerm",
            groundTerm.toString()
        );
        groundTerm
    }

    /// compute shared selectors
    /// This computes the maps d_sharedSelectors and d_sharedSelectorIndex.
    fn computeSharedSelectors(&self, domainType: &TypeNode) {
        let computed = self
            .d_sharedSelectors
            .borrow_mut()
            .entry(domainType.clone())
            .or_default()
            .len();
        if computed < self.getNumArgs() {
            let ctype = if domainType.isParametricDatatype() {
                self.getInstantiatedConstructorType(domainType)
            } else {
                self.d_constructor.borrow().getType(None)
            };
            Assert!(ctype.isDatatypeConstructor());
            Assert!(ctype.getNumChildren() - 1 == self.getNumArgs());
            // compute the shared selectors
            let dt = DType::datatypeOf(&self.d_constructor.borrow());
            let mut counter: BTreeMap<TypeNode, u32> = BTreeMap::new();
            for j in 0..ctype.getNumChildren() - 1 {
                let t = ctype.index(j);
                let n = *counter.entry(t.clone()).or_default();
                let ss = dt.getSharedSelector(domainType, &t, n as usize);
                self.d_sharedSelectors
                    .borrow_mut()
                    .get_mut(domainType)
                    .unwrap()
                    .push(ss.clone());
                let mut sharedSelectorIndex = self.d_sharedSelectorIndex.borrow_mut();
                let index = sharedSelectorIndex.entry(domainType.clone()).or_default();
                Assert!(!index.contains_key(&ss));
                index.insert(ss, j as u32);
                *counter.get_mut(&t).unwrap() += 1;
            }
        }
    }

    /// resolve
    ///
    /// This resolves (initializes) the constructor. For details
    /// on how datatypes and their constructors are resolved, see
    /// documentation for DType::resolve.
    // eikon: cvc5's seven parameters.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn resolve(
        &self,
        self_: &TypeNode,
        resolutions: &std::collections::BTreeMap<std::string::String, TypeNode>,
        placeholders: &[TypeNode],
        replacements: &[TypeNode],
        paramTypes: &[TypeNode],
        paramReplacements: &[TypeNode],
        cindex: usize,
    ) -> bool {
        if self.isResolved() {
            // already resolved, fail
            return false;
        }

        let nm = self_.getNodeManager();
        let mut index: usize = 0;
        let mut argTypes: Vec<TypeNode> = Vec::new();
        let d_args: Vec<Rc<DTypeSelector>> = self.d_args.borrow().clone();
        for arg in d_args {
            let mut argName = arg.d_name.borrow().clone();
            let mut range: TypeNode;
            let isNullSelector = arg.d_selector.borrow().isNull();
            if isNullSelector {
                // the unresolved type wasn't created here; do name resolution
                let nul = argName.find('\0');
                let typeName = match nul {
                    Some(p) => argName[p + 1..].to_string(),
                    None => argName.clone(),
                };
                // eikon: a selector without a selector term has a NUL in its
                // name (addArgSelf).
                if let Some(p) = nul {
                    argName.truncate(p);
                }
                if typeName.is_empty() {
                    range = self_.clone();
                } else {
                    match resolutions.get(&typeName) {
                        None => {
                            // failed to resolve selector
                            return false;
                        }
                        Some(j) => {
                            range = j.clone();
                        }
                    }
                }
            } else {
                // the type for the selector already exists; may need
                // complex-type substitution
                let d_selector = arg.d_selector.borrow().clone();
                range = d_selector.getType(None);
                drop(d_selector);
                if !placeholders.is_empty() {
                    range = range.substitute_iter(placeholders, replacements, None);
                }
                if !paramTypes.is_empty() {
                    range = self.doParametricSubstitution(&range, paramTypes, paramReplacements);
                }
            }
            // Internally, selectors (and updaters) are fresh internal skolems which
            // we constructor via mkDummySkolem.
            let selector = NodeManager::mkDummySkolem(
                &argName,
                &nm.mkSelectorType(self_, &range),
                Some(SkolemFlags::SKOLEM_EXACT_NAME),
            );
            let old = arg.d_selector.replace(selector);
            drop(old);
            let updateName = format!("update_{}", argName);
            let updater = NodeManager::mkDummySkolem(
                &updateName,
                &nm.mkDatatypeUpdateType(self_, &range),
                Some(SkolemFlags::SKOLEM_EXACT_NAME),
            );
            let old = arg.d_updater.replace(updater);
            drop(old);
            // must set indices to ensure datatypes::utils::indexOf works
            let selector = arg.d_selector.borrow().clone();
            let updater = arg.d_updater.borrow().clone();
            selector.setAttribute(DTypeConsIndexAttr, cindex);
            selector.setAttribute(DTypeIndexAttr, index);
            updater.setAttribute(DTypeConsIndexAttr, cindex);
            updater.setAttribute(DTypeIndexAttr, index);
            index += 1;
            arg.d_resolved.set(true);
            argTypes.push(range);
            // We use \0 as a distinguished marker for unresolved selectors for doing
            // name resolutions. We now can remove \0 from name if necessary.
            let nul = arg.d_name.borrow().find('\0');
            if let Some(nul) = nul {
                arg.d_name.borrow_mut().truncate(nul);
            }
        }

        Assert!(index == self.getNumArgs());

        // Set constructor/tester last, since DTypeConstructor::isResolved()
        // returns true when d_tester is not the null Node.  If something
        // fails above, we want Constuctor::isResolved() to remain "false".
        // Further, mkConstructorType() iterates over the selectors, so
        // should get the results of any resolutions we did above.
        // The name of the tester variable does not matter, it is only used
        // internally.
        let testerName = format!("is_{}", self.d_name);
        let tester = NodeManager::mkDummySkolem(
            &testerName,
            &nm.mkTesterType(self_),
            Some(SkolemFlags::SKOLEM_EXACT_NAME),
        );
        let old = self.d_tester.replace(tester);
        drop(old);
        let constructor = NodeManager::mkDummySkolem(
            self.getName(),
            &nm.mkConstructorType(&argTypes, self_),
            Some(SkolemFlags::SKOLEM_EXACT_NAME),
        );
        let old = self.d_constructor.replace(constructor);
        drop(old);
        let d_constructor = self.d_constructor.borrow().clone();
        Assert!(d_constructor.getType(None).isDatatypeConstructor());
        // associate constructor with all selectors
        let d_args: Vec<Rc<DTypeSelector>> = self.d_args.borrow().clone();
        for sel in d_args {
            let old = sel.d_constructor.replace(d_constructor.clone());
            drop(old);
        }
        Assert!(self.isResolved());
        true
    }

    /// Helper function for resolving parametric datatypes.
    ///
    /// This replaces instances of the TypeNode produced for unresolved
    /// parametric datatypes, with the corresponding resolved TypeNode.  For
    /// example, take the parametric definition of a list,
    ///    list[T] = cons(car : T, cdr : list[T]) | null.
    /// If "range" is the unresolved parametric datatype:
    ///   DATATYPE list =
    ///    cons(car: SORT_TAG_1,
    ///         cdr: SORT_TAG_2(SORT_TAG_1)) | null END;,
    /// this function will return the resolved type:
    ///   DATATYPE list =
    ///    cons(car: SORT_TAG_1,
    ///         cdr: (list PARAMETERIC_DATATYPE SORT_TAG_1)) | null END;
    fn doParametricSubstitution(
        &self,
        range: &TypeNode,
        paramTypes: &[TypeNode],
        paramReplacements: &[TypeNode],
    ) -> TypeNode {
        if range.getNumChildren() == 0 {
            return range.clone();
        }
        let mut origChildren: Vec<TypeNode> = Vec::new();
        let mut children: Vec<TypeNode> = Vec::new();
        for i in range {
            origChildren.push(i.clone());
            children.push(self.doParametricSubstitution(&i, paramTypes, paramReplacements));
        }
        if range.getKind() == Kind::INSTANTIATED_SORT_TYPE {
            // paramTypes contains a list of uninterpreted sort constructors.
            // paramReplacements contains a list of instantiated parametric datatypes.
            // If range is (INSTANTIATED_SORT_TYPE c T1 ... Tn), and
            //    paramTypes[i] is c
            //    paramReplacements[i] is (PARAMETRIC_DATATYPE d S1 ... Sn)
            // then we return (PARAMETRIC_DATATYPE d T'1 ... T'n) where T'1 ...T'n
            // is the result of recursively processing T1 ... Tn.
            for i in 0..paramTypes.len() {
                if paramTypes[i] == origChildren[0] {
                    let params: Vec<TypeNode> = children[1..].to_vec();
                    let tret = paramReplacements[i].instantiate(&params);
                    return tret;
                }
            }
        }
        let mut nb = NodeBuilder::new(&range.getNodeManager(), Some(range.getKind()));
        for child in &children {
            nb <<= child;
        }
        nb.constructTypeNode()
    }

    /// prints this datatype constructor to stream
    pub fn toStream(&self, out: &mut dyn ostream) {
        let _ = write!(out, "{}", self.getName());

        let nargs = self.getNumArgs();
        if nargs == 0 {
            return;
        }
        let _ = write!(out, "(");
        for i in 0..nargs {
            crate::stream!(out, *self.d_args.borrow()[i]);
            if i + 1 < nargs {
                let _ = write!(out, ", ");
            }
        }
        let _ = write!(out, ")");
    }
}

/// `std::ostream& operator<<(std::ostream& os, const DTypeConstructor& ctor)`:
/// printed with the stream's settings, since it prints types
/// (docs/porting.md, "Streams").
impl StreamOut for DTypeConstructor {
    fn stream_out(&self, out: &mut dyn ostream) {
        self.toStream(out);
    }
}

/// `std::hash<DTypeConstructor>`
pub struct DTypeConstructorHashFunction;

impl DTypeConstructorHashFunction {
    pub fn hash(cons: &DTypeConstructor) -> usize {
        use std::hash::{Hash, Hasher};
        let mut h = std::collections::hash_map::DefaultHasher::new();
        cons.getName().hash(&mut h);
        h.finish() as usize
    }
}
