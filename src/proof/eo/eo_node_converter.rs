//! Port of src/proof/eo/eo_node_converter.{h,cpp}.
//!
//! Implementation of the Eunoia node conversion. Tracing is omitted.
//!
//! eikon: without the cases of kinds that safe mode excludes (docs/
//! porting.md, "Safe mode decides the scope"): MATCH, which cvc5 expands at
//! pre-order traversal; finite field constants; the floating-point
//! components and conversions; indexed root predicates; set comprehension
//! among the closures; and the relation and table operators among the
//! indexed ones. The skolems of transcendental functions, bags and tables
//! are left out of `isHandledSkolemId` for the same reason.

use std::cell::RefCell;

use crate::expr::dtype::DType;
use crate::expr::metakind::metakind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm as expr;
use crate::expr::node_converter::{NodeConverter, NodeConverter_data};
use crate::expr::node_manager::NodeManager;
use crate::expr::sequence::Sequence;
use crate::expr::skolem_manager::SkolemManager;
use crate::expr::sort_to_term::SortToTerm;
use crate::expr::type_node::TypeNode;
use crate::printer::smt2::smt2_printer::Smt2Printer;
use crate::theory::builtin::generic_op::GenericOp;
use crate::theory::datatypes::project_op::ProjectOp;
use crate::theory::strings::theory_strings_utils::utils;
use crate::theory::uf::function_const::FunctionConst;
use crate::util::hash::{HashMap, HashSet};
use crate::util::rational::Rational;
use crate::util::string::String as CvcString;
use crate::{Assert, Kind, SkolemId};

/// Base class for node converters used in the Eunoia printer. Extends node
/// conversion with a typeAsNode routine.
pub trait BaseEoNodeConverter: NodeConverter {
    /// Returns the operator of node n.
    /// @param n The term whose operator we wish to retrieve.
    /// @return the operator.
    fn getOperatorOfTerm(&self, n: &Node) -> Node;
    /// Type as node, returns a node that prints in the form that Eunoia will
    /// interpret as the type tni. This method is required since types can be
    /// passed as arguments to terms and proof rules.
    fn typeAsNode(&self, tni: &TypeNode) -> Node;
    /// Make an internal symbol with custom name. This is a BOUND_VARIABLE
    /// that has a distinguished status so that it is *not* printed as (bvar
    /// ...). The returned variable is always fresh. `useRawSym` is true by
    /// default.
    fn mkInternalSymbol(&self, name: &str, tn: &TypeNode, useRawSym: Option<bool>) -> Node;
    /// Make an internal symbol with custom name. This is a BOUND_VARIABLE
    /// that has a distinguished status so that it is *not* printed as (bvar
    /// ...). The returned variable is always fresh. `useRawSym` is true by
    /// default.
    fn mkInternalApp(
        &self,
        name: &str,
        args: &[Node],
        ret: &TypeNode,
        useRawSym: Option<bool>,
    ) -> Node;
}

/// This is a helper class for the Eunoia printer that converts nodes into
/// form that Eunoia expects. It should only be used by the Eunoia printer.
pub struct EoNodeConverter {
    base: NodeConverter_data,
    /// The set of all internally generated symbols
    d_symbols: RefCell<HashSet<Node>>,
    /// The type of Eunoia sorts, which can appear in terms
    d_sortType: TypeNode,
    /// Used for getting unique index for uncategorized skolems
    d_constIndex: RefCell<HashMap<Node, usize>>,
    /// Cache for typeAsNode
    d_typeAsNode: RefCell<HashMap<TypeNode, Node>>,
    /// Cache for isAmbiguousDtConstructor
    d_ambDt: RefCell<HashMap<Node, bool>>,
}

impl EoNodeConverter {
    pub fn new(nm: &NodeManager) -> Self {
        Self {
            base: NodeConverter_data::new(nm, None),
            d_symbols: RefCell::default(),
            // use builtin operator type as the type of sorts, which makes a
            // difference e.g. for converting terms of kind SORT_TO_TERM.
            d_sortType: nm.builtinOperatorType(),
            d_constIndex: RefCell::default(),
            d_typeAsNode: RefCell::default(),
            d_ambDt: RefCell::default(),
        }
    }

    fn nm(&self) -> &NodeManager {
        &self.base.d_nm
    }

    /// Make generic list
    pub fn mkList(&self, args: &[Node]) -> Node {
        let tn = self.nm().booleanType();
        if args.is_empty() {
            return self.mkInternalSymbol("@list.nil", &tn, None);
        }
        // singleton lists are handled due to (@list x) ---> (@list x eo::nil)
        self.mkInternalApp("@list", args, &tn, None)
    }

    /// Make generic typed list
    pub fn mkTypedList(&self, args: &[Node]) -> Node {
        Assert!(!args.is_empty());
        let tn = self.nm().booleanType();
        self.mkInternalApp("@tlist", args, &tn, None)
    }

    /// Number of children for closure that we should process. In particular,
    /// we ignore patterns for FORALL, so this method returns 2, indicating we
    /// should ignore the 3rd child of a FORALL if it exists. It returns 3 for
    /// SET_COMPREHENSION, and 2 otherwise.
    ///
    /// eikon: 2, as safe mode excludes SET_COMPREHENSION.
    pub fn getNumChildrenToProcessForClosure(&self, _k: Kind) -> usize {
        2
    }

    /// Get the variable index for free variable fv, or assign a fresh index
    /// if it is not yet assigned.
    fn getOrAssignIndexForConst(&self, v: &Node) -> usize {
        let mut constIndex = self.d_constIndex.borrow_mut();
        if let Some(id) = constIndex.get(v) {
            return *id;
        }
        let id = constIndex.len();
        constIndex.insert(v.clone(), id);
        id
    }

    /// Make skolem function, if k was constructed by a skolem function
    /// identifier (in SkolemManager::mkSkolemFunction) that is supported in
    /// the Eunoia signature.
    fn maybeMkSkolemFun(&self, k: &Node) -> Node {
        let mut sfi = SkolemId::NONE;
        let mut cacheVal = Node::null();
        if SkolemManager::isSkolemFunction_id(&TNode::from(k), &mut sfi, &mut cacheVal)
            && Self::isHandledSkolemId(sfi)
        {
            if !cacheVal.isNull() {
                let mut vals: Vec<Node> = Vec::new();
                if cacheVal.getKind() == Kind::SEXPR {
                    vals.extend(cacheVal.begin().map(Node::from));
                } else {
                    vals.push(cacheVal.clone());
                }
                let mut hasChanged = false;
                for v in vals.iter_mut() {
                    let orig = v.clone();
                    *v = self.convert(v, None);
                    hasChanged = hasChanged || *v != orig;
                }
                // if an index term changed, we have to construct a new skolem
                if hasChanged {
                    // construct an internal app instead
                    let name = format!("@{sfi}");
                    return self.mkInternalApp(&name, &vals, &k.getType(None), None);
                }
            }
            // otherwise we return itself, this will be printed in its full
            // definition since applyPrintSkolemDefinitions is set to true
            return k.clone();
        }
        Node::null()
    }

    /// Is op an ambiguous datatype constructor?
    fn isAmbiguousDtConstructor(&self, op: &Node) -> bool {
        if let Some(ret) = self.d_ambDt.borrow().get(op) {
            return *ret;
        }
        let mut ret = false;
        let tn = op.getType(None);
        let nchild = tn.getNumChildren();
        Assert!(nchild > 0);
        let mut atypes: HashSet<TypeNode> = HashSet::default();
        for i in 0..nchild - 1 {
            expr::getComponentTypes(&tn.index(i), &mut atypes);
        }
        let dt = DType::datatypeOf(&TNode::from(op));
        for p in dt.getParameters() {
            if !atypes.contains(&p) {
                ret = true;
                break;
            }
        }
        self.d_ambDt.borrow_mut().insert(op.clone(), ret);
        ret
    }

    /// eikon only: the type that `n` stands for, if `n` is a symbol that
    /// `typeAsNode` made. pathos's channel (eo_pathos_channel) gives the
    /// checker the type, where the text has the symbol's name, the printed
    /// type.
    pub fn getTypeOfTypeAsNode(&self, n: &Node) -> Option<TypeNode> {
        self.d_typeAsNode
            .borrow()
            .iter()
            .find(|(_, sym)| *sym == n)
            .map(|(tn, _)| tn.clone())
    }

    /// Do we handle the given skolem id?
    ///
    /// eikon: cvc5 matches on the ids; they are listed in
    /// `HANDLED_SKOLEM_IDS`, which `getHandledSkolemIdOfName` also reads.
    fn isHandledSkolemId(id: SkolemId) -> bool {
        HANDLED_SKOLEM_IDS.contains(&id)
    }

    /// eikon only: the handled skolem id that `name` names, as the
    /// applications `maybeMkSkolemFun` makes are named (`@` and the id).
    /// pathos's channel (eo_pathos_channel) reads them back.
    pub fn getHandledSkolemIdOfName(name: &str) -> Option<SkolemId> {
        let id = name.strip_prefix('@')?;
        HANDLED_SKOLEM_IDS
            .iter()
            .copied()
            .find(|sid| sid.toString() == id)
    }
}

/// The skolem ids that `isHandledSkolemId` accepts.
// Note we don't handle skolems that take types as arguments yet.
const HANDLED_SKOLEM_IDS: [SkolemId; 22] = [
    SkolemId::PURIFY,
    SkolemId::ARRAY_DEQ_DIFF,
    SkolemId::BV_EMPTY,
    SkolemId::DIV_BY_ZERO,
    SkolemId::INT_DIV_BY_ZERO,
    SkolemId::MOD_BY_ZERO,
    SkolemId::ARITH_VTS_DELTA,
    SkolemId::ARITH_VTS_DELTA_FREE,
    SkolemId::QUANTIFIERS_SKOLEMIZE,
    SkolemId::SETS_DEQ_DIFF,
    SkolemId::STRINGS_NUM_OCCUR,
    SkolemId::STRINGS_NUM_OCCUR_RE,
    SkolemId::STRINGS_OCCUR_INDEX,
    SkolemId::STRINGS_OCCUR_INDEX_RE,
    SkolemId::STRINGS_DEQ_DIFF,
    SkolemId::STRINGS_REPLACE_ALL_RESULT,
    SkolemId::STRINGS_REPLACE_RE_ALL_RESULT,
    SkolemId::STRINGS_ITOS_RESULT,
    SkolemId::STRINGS_STOI_RESULT,
    SkolemId::STRINGS_STOI_NON_DIGIT,
    SkolemId::RE_UNFOLD_POS_COMPONENT,
    SkolemId::WITNESS_STRING_LENGTH,
];

impl NodeConverter for EoNodeConverter {
    fn NodeConverter_data(&self) -> &NodeConverter_data {
        &self.base
    }

    /// Convert at pre-order traversal
    ///
    /// eikon: cvc5 expands MATCH here, which safe mode excludes.
    fn preConvert(&self, n: &Node) -> Node {
        n.clone()
    }

    /// Convert at post-order traversal
    fn postConvert(&self, n: &Node) -> Node {
        let k = n.getKind();
        let nm = self.nm();
        if k == Kind::ASCRIPTION_TYPE || k == Kind::RAW_SYMBOL {
            // dummy node, return it
            return n.clone();
        }
        // case for skolems, unhandled variables, and other unhandled terms
        // These should print as @const, or otherwise be printed as a skolem,
        // which may need further processing below. In the case of unhandled
        // terms (e.g. DT_SYGUS_EVAL), we prefer printing them as @const
        // instead of using their smt2 printer, which would lead to undeclared
        // identifiers in the proof.
        if k == Kind::SKOLEM
            || k == Kind::DUMMY_SKOLEM
            || k == Kind::INST_CONSTANT
            || k == Kind::DT_SYGUS_EVAL
        {
            let tn = n.getType(None);
            // constructors/selectors are represented by skolems, which are
            // defined symbols
            if tn.isDatatypeConstructor()
                || tn.isDatatypeSelector()
                || tn.isDatatypeTester()
                || tn.isDatatypeUpdater()
            {
                // note these are not converted to their user named (cvc.)
                // symbols here, to avoid type errors when constructing terms
                // for postConvert
                return n.clone();
            }
            if k == Kind::SKOLEM {
                // might be a skolem function
                let ns = self.maybeMkSkolemFun(n);
                if !ns.isNull() {
                    return ns;
                }
            }
            // Otherwise, it is an uncategorized skolem, must use a fresh
            // variable. This case will only apply for terms originating from
            // places with no proof support. Note it is not added as a
            // declared variable, instead it is used as (var N T) throughout.
            let index = nm.mkConstInt(&Rational::from(self.getOrAssignIndexForConst(n) as u64));
            let tc = self.typeAsNode(&tn);
            return self.mkInternalApp("@const", &[index, tc], &tn, None);
        } else if k == Kind::BOUND_VARIABLE {
            // get its name if it has one, otherwise invoke the printer to get
            // its name
            let sname = if n.hasName() {
                n.getName()
            } else {
                n.toString()
            };
            // A variable x of type T can unambiguously referred to as
            // (@var "x" T), which is a macro for (eo::var "x" T) in the cpc
            // signature. We convert to this representation here, which will
            // often be letified.
            let tn = n.getType(None);
            let nn = nm.mkConst(&CvcString::new_str(&sname, None));
            let tnn = self.typeAsNode(&tn);
            return self.mkInternalApp("@var", &[nn, tnn], &tn, None);
        } else if k == Kind::VARIABLE {
            // note that we do not handle overloading here
            return n.clone();
        } else if k == Kind::APPLY_UF {
            // must ensure we print higher-order function applications with
            // "_"
            if !n.getOperator().isVar() {
                let tn = n.getType(None);
                let mut args = vec![n.getOperator()];
                args.extend(n.begin().map(Node::from));
                return self.mkInternalApp("_", &args, &tn, None);
            }
        } else if k == Kind::HO_APPLY {
            let tn = n.getType(None);
            return self.mkInternalApp("_", &[Node::from(&n[0]), Node::from(&n[1])], &tn, None);
        } else if n.isClosure() {
            let tn = n.getType(None);
            // Notice that intentionally we drop annotations here.
            // Additionally, it is important that we convert the closure to a
            // non-closure operator here, since we will be traversing over it
            // during letification.
            let args: Vec<Node> = n
                .begin()
                .take(self.getNumChildrenToProcessForClosure(k))
                .map(Node::from)
                .collect();
            return self.mkInternalApp(&Smt2Printer::smtKindString(k), &args, &tn, None);
        } else if k == Kind::CONST_SEQUENCE {
            if !n.getConst::<Sequence>().empty() {
                // if non-empty, must convert to term representation and
                // convert
                let cc = utils::mkConcatForConstSequence(n);
                return self.convert(&cc, None);
            }
        } else if k == Kind::FUNCTION_ARRAY_CONST {
            // must convert to lambda and then run the conversion
            let lam = FunctionConst::toLambda(&TNode::from(n));
            Assert!(!lam.isNull());
            return self.convert(&lam, None);
        } else if k == Kind::APPLY_CONSTRUCTOR {
            let opc = self.getOperatorOfTerm(n);
            if n.getNumChildren() == 0 {
                return opc;
            }
            let mut newArgs = vec![opc];
            newArgs.extend(n.begin().map(Node::from));
            let ret = nm.mkNode(Kind::APPLY_UF, &newArgs);
            return self.convert(&ret, None);
        } else if k == Kind::APPLY_TESTER
            || k == Kind::APPLY_UPDATER
            || k == Kind::NEG
            || k == Kind::DIVISION_TOTAL
            || k == Kind::INTS_DIVISION_TOTAL
            || k == Kind::INTS_MODULUS_TOTAL
            || k == Kind::APPLY_SELECTOR
        {
            // kinds where the operator may be different
            let mut opc = self.getOperatorOfTerm(n);
            if n.getNumChildren() == 0 {
                return opc;
            }
            let mut newArgs: Vec<Node> = Vec::new();
            if opc.getNumChildren() > 0 {
                let tn = n.getType(None);
                newArgs.extend(opc.begin().map(Node::from));
                newArgs.extend(n.begin().map(Node::from));
                opc = opc.getOperator();
                return self.mkInternalApp(&opc.toString(), &newArgs, &tn, None);
            }
            newArgs.push(opc);
            newArgs.extend(n.begin().map(Node::from));
            return nm.mkNode(Kind::APPLY_UF, &newArgs);
        } else if k == Kind::SEXPR || k == Kind::BOUND_VAR_LIST {
            let tn = n.getType(None);
            // use generic list
            let args: Vec<Node> = n.begin().map(Node::from).collect();
            return self.mkInternalApp("@list", &args, &tn, None);
        } else if k == Kind::APPLY_INDEXED_SYMBOLIC {
            // eikon: cvc5 converts the conversion to a floating-point from
            // IEEE bit-vectors here, which safe mode excludes; nothing else.
        } else if k == Kind::BITVECTOR_EAGER_ATOM {
            // For now, we explicity remove the application.
            // https://github.com/cvc5/cvc5-wishues/issues/156: if the smt2
            // printer is refactored to silently ignore this kind, this case
            // can be deleted.
            return Node::from(&n[0]);
        } else if k == Kind::SORT_TO_TERM {
            return self.typeAsNode(n.getConst::<SortToTerm>().getType());
        } else if k == Kind::TUPLE_PROJECT {
            // ((_ tuple.project i1 ... in) t) is printed as
            // (tuple.project (@list i1 ... in) t), and the empty projection
            // (tuple.project t) as (tuple.project @list.nil t)
            let args: Vec<Node> = n
                .getOperator()
                .getConst::<ProjectOp>()
                .getIndices()
                .iter()
                .map(|i| nm.mkConstInt(&Rational::from(*i)))
                .collect();
            let children = vec![self.mkList(&args), Node::from(&n[0])];
            return self.mkInternalApp("tuple.project", &children, &n.getType(None), None);
        } else if GenericOp::isIndexedOperatorKind(k) {
            let tn = n.getType(None);
            // return app of?
            let mut args = GenericOp::getIndicesForOperator(k, &n.getOperator());
            args.extend(n.begin().map(Node::from));
            return self.mkInternalApp(&Smt2Printer::smtKindString(k), &args, &tn, None);
        }
        n.clone()
    }

    /// Should we traverse n?
    fn shouldTraverse(&self, n: &Node) -> bool {
        let k = n.getKind();
        // don't convert instantiation pattern list directly
        if k == Kind::INST_PATTERN_LIST {
            return false;
        }
        // should not traverse internal applications
        if k == Kind::APPLY_UF && self.d_symbols.borrow().contains(&n.getOperator()) {
            return false;
        }
        true
    }
}

impl BaseEoNodeConverter for EoNodeConverter {
    /// Return the properly named operator for n of the form (f t1 ... tn),
    /// where f could be interpreted or uninterpreted.
    fn getOperatorOfTerm(&self, n: &Node) -> Node {
        Assert!(n.hasOperator());
        let k = n.getKind();
        let nm = self.nm();
        let mut opName = String::new();
        let mut indices: Vec<Node> = Vec::new();
        if n.getMetaKind() == metakind::PARAMETERIZED {
            let op = n.getOperator();
            let isIndexed = GenericOp::isIndexedOperatorKind(k);
            if isIndexed {
                indices = GenericOp::getIndicesForOperator(k, &n.getOperator());
            } else if op.getType(None).isFunction() {
                return op;
            }
            // note other kinds of functions (e.g. selectors and testers)
            if isIndexed {
                if k == Kind::APPLY_TESTER {
                    indices.clear();
                    let cindex = DType::indexOf(&TNode::from(&op));
                    let dt = DType::datatypeOf(&TNode::from(&op));
                    opName.push_str("is");
                    if dt.isTuple() {
                        let tname = if dt.index(0).getNumArgs() == 0 {
                            "tuple.unit"
                        } else {
                            "tuple"
                        };
                        let tsym = self.mkInternalSymbol(
                            tname,
                            &dt.index(0).getConstructor().getType(None),
                            None,
                        );
                        indices.push(tsym);
                    } else {
                        indices.push(dt.index(cindex).getConstructor());
                    }
                } else if k == Kind::APPLY_UPDATER {
                    indices.clear();
                    let index = DType::indexOf(&TNode::from(&op));
                    let dt = DType::datatypeOf(&TNode::from(&op));
                    let cindex = DType::cindexOf(&TNode::from(&op));
                    if dt.isTuple() {
                        opName.push_str("tuple.update");
                        indices.push(nm.mkConstInt(&Rational::from(index as u64)));
                    } else {
                        opName.push_str("update");
                        indices.push(dt.index(cindex).index(index).getSelector());
                    }
                } else {
                    opName.push_str(&Smt2Printer::smtKindString(k));
                }
            } else if k == Kind::APPLY_CONSTRUCTOR {
                let index = DType::indexOf(&TNode::from(&op));
                let dt = DType::datatypeOf(&TNode::from(&op));
                // get its variable name
                if dt.isTuple() {
                    if n.getNumChildren() == 0 {
                        opName.push_str("tuple.unit");
                    } else {
                        opName.push_str("tuple");
                    }
                } else if dt.isParametric()
                    && self.isAmbiguousDtConstructor(&dt.index(index).getConstructor())
                {
                    // ambiguous if a user provided ambiguous datatype
                    // constructor (eikon: or nullable.null, which safe mode
                    // excludes)
                    opName.push_str("as");
                    indices.push(dt.index(index).getConstructor());
                    // tn is the return type
                    let tn = n.getType(None);
                    indices.push(self.typeAsNode(&tn));
                } else {
                    opName.push_str(&dt.index(index).getConstructor().toString());
                }
            } else if k == Kind::APPLY_SELECTOR {
                // maybe a shared selector
                if op.getSkolemId() == SkolemId::SHARED_SELECTOR {
                    let kindices = op.getSkolemIndices();
                    opName.push_str("@shared_selector");
                    indices.push(self.typeAsNode(kindices[0].getConst::<SortToTerm>().getType()));
                    indices.push(self.typeAsNode(kindices[1].getConst::<SortToTerm>().getType()));
                    indices.push(kindices[2].clone());
                } else {
                    let index = DType::indexOf(&TNode::from(&op));
                    let dt = DType::datatypeOf(&TNode::from(&op));
                    if dt.isTuple() {
                        indices.push(nm.mkConstInt(&Rational::from(index as u64)));
                        opName.push_str("tuple.select");
                    } else {
                        let cindex = DType::cindexOf(&TNode::from(&op));
                        opName.push_str(&dt.index(cindex).index(index).getSelector().toString());
                    }
                }
            } else {
                opName.push_str(&op.toString());
            }
        } else {
            opName.push_str(&Smt2Printer::smtKindString(k));
        }
        let args: Vec<Node> = n.begin().map(Node::from).collect();
        let app = self.mkInternalApp(&opName, &args, &n.getType(None), None);
        if !indices.is_empty() {
            let op = if args.is_empty() {
                app
            } else {
                app.getOperator()
            };
            self.mkInternalApp(&opName, &indices, &op.getType(None), None)
        } else if n.isClosure() {
            // The operator of a closure by convention includes its variable
            // list. This is required for cong over binders. We do not convert
            // the variable list here, for the same reason as why it is not
            // converted in convert(..).
            let vl = Node::from(&n[0]);
            // the type of this term is irrelevant, just use vl's type
            self.mkInternalApp(
                &Smt2Printer::smtKindString(k),
                std::slice::from_ref(&vl),
                &vl.getType(None),
                None,
            )
        } else if args.is_empty() {
            app
        } else {
            app.getOperator()
        }
    }

    /// Type as node, returns a node that prints in the form that Eunoia will
    /// interpret as the type tni. This method is required since types can be
    /// passed as arguments to terms and proof rules.
    fn typeAsNode(&self, tn: &TypeNode) -> Node {
        // should always exist in the cache, as we always run types through
        // postConvertType before calling this method.
        if let Some(ret) = self.d_typeAsNode.borrow().get(tn) {
            return ret.clone();
        }
        // dummy symbol whose name is the type printed
        // this suffices since Eunoia faithfully represents all types.
        // note we cannot letify types (same as in SMT-LIB)
        let ret = self.mkInternalSymbol(&tn.toString(), &self.d_sortType, Some(true));
        self.d_typeAsNode
            .borrow_mut()
            .insert(tn.clone(), ret.clone());
        ret
    }

    fn mkInternalSymbol(&self, name: &str, tn: &TypeNode, useRawSym: Option<bool>) -> Node {
        // use raw symbol so that it is never quoted
        let sym = if useRawSym.unwrap_or(true) {
            NodeManager::mkRawSymbol(name, tn)
        } else {
            NodeManager::mkBoundVar(name, tn)
        };
        self.d_symbols.borrow_mut().insert(sym.clone());
        sym
    }

    fn mkInternalApp(
        &self,
        name: &str,
        args: &[Node],
        ret: &TypeNode,
        useRawSym: Option<bool>,
    ) -> Node {
        if !args.is_empty() {
            let argTypes: Vec<TypeNode> = args
                .iter()
                .map(|a| {
                    Assert!(!a.isNull());
                    a.getType(None)
                })
                .collect();
            let atype = self.nm().mkFunctionType_args(&argTypes, ret);
            let op = self.mkInternalSymbol(name, &atype, useRawSym);
            let mut aargs = vec![op];
            aargs.extend_from_slice(args);
            return self.nm().mkNode(Kind::APPLY_UF, &aargs);
        }
        self.mkInternalSymbol(name, ret, useRawSym)
    }
}
