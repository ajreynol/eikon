//! Port of src/theory/uf/function_const.{h,cpp}.
//!
//! Conversion between lambda and array constants.

use crate::expr::array_store_all::ArrayStoreAll;
use crate::expr::bound_var_id::BoundVarId;
use crate::expr::bound_var_manager::BoundVarManager;
use crate::expr::function_array_const::FunctionArrayConst;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::expr::skolem_manager::SkolemManager;
use crate::expr::type_node::TypeNode;
use crate::theory::arrays::theory_arrays_rewriter::TheoryArraysRewriter;
use crate::util::hash::HashMap;
use crate::util::rational::Rational;
use crate::{Assert, AssertEqual, attribute};

/// An attribute to cache the conversion between array constants and lambdas.
pub struct ArrayToLambdaTag;
attribute!(ArrayToLambdaAttribute = Attribute<ArrayToLambdaTag, Node>);

/// Conversion between lambda and array constants
pub struct FunctionConst;

impl FunctionConst {
    /// Get function type for array type
    ///
    /// This returns the function type of terms returned by the function
    /// getLambdaForArrayRepresentation( t, bvl ),
    /// where t.getType(None)=atn.
    ///
    /// bvl should be a bound variable list whose variables correspond
    /// in-order to the index types of the (curried) Array type. For example,
    /// a bound variable list bvl whose variables have types (Int, Real) can
    /// be given as input when paired with atn = (Array Int (Array Real
    /// Bool)), or (Array Int (Array Real (Array Bool Bool))). This function
    /// returns (-> Int Real Bool) and (-> Int Real (Array Bool Bool))
    /// respectively in these cases. On the other hand, the above bvl is not
    /// a proper input for atn = (Array Int (Array Bool Bool)) or (Array Int
    /// Int). If the types of bvl and atn do not match, we throw an assertion
    /// failure.
    pub fn getFunctionTypeForArrayType(atn: &TypeNode, bvl: &Node) -> TypeNode {
        let mut atn = atn.clone();
        let mut children: Vec<TypeNode> = Vec::new();
        for i in 0..bvl.getNumChildren() {
            Assert!(atn.isArray());
            Assert!(bvl[i].getType(None) == atn.getArrayIndexType());
            children.push(atn.getArrayIndexType());
            atn = atn.getArrayConstituentType();
        }
        children.push(atn);
        bvl.getNodeManager().mkFunctionType_sorts(&children)
    }

    /// Get array type for function type
    ///
    /// This returns the array type of terms returned by
    /// getArrayRepresentationForLambda( t ), where t.getType(None)=ftn.
    pub fn getArrayTypeForFunctionType(ftn: &TypeNode) -> TypeNode {
        Assert!(ftn.isFunction());
        // construct the curried array type
        let nchildren = ftn.getNumChildren();
        let mut ret = ftn.index(nchildren - 1);
        for i in 0..nchildren - 1 {
            let ii = nchildren - i - 2;
            ret = NodeManager::mkArrayType(&ftn.index(ii), &ret);
        }
        ret
    }

    /// Returns a node of kind LAMBDA that is equivalent to n, or null
    /// otherwise.
    ///
    /// This is the identity function for lambda terms and runs the
    /// conversion for constant array functions, and null for all other
    /// nodes. For details, see the method getLambdaForArrayRepresentation.
    pub fn toLambda(n: &TNode) -> Node {
        let nk = n.getKind();
        if nk == Kind::LAMBDA {
            return Node::from(n);
        } else if nk == Kind::FUNCTION_ARRAY_CONST {
            let atla = ArrayToLambdaAttribute;
            if n.hasAttribute(atla) {
                return n.getAttribute(atla);
            }
            let fc = n.getConst::<FunctionArrayConst>();
            let avalue: Node = fc.getArrayValue().clone();
            let tn: TypeNode = fc.getType().clone();
            drop(fc);
            Assert!(tn.isFunction());
            let argTypes = tn.getArgTypes();
            let mut bvs: Vec<Node> = Vec::new();
            let nm = n.getNodeManager();
            let bvm = nm.getBoundVarManager();
            // associate a unique bound variable list with the value
            for (i, argType) in argTypes.iter().enumerate() {
                let cacheVal =
                    BoundVarManager::getCacheValue(n, &nm.mkConstInt(&Rational::from(i as u64)));
                // eikon: the variables are named _arg_1, _arg_2, ..., as the
                // model names the arguments of a function's value
                // (TheoryModel::assignFunctionDefault); cvc5 leaves them
                // without a name, so that they print with their node id
                // (docs/cvc5-changes.md, "Constant functions print with
                // numbered variable names").
                let v = bvm.mkBoundVar_name(
                    BoundVarId::FUN_BOUND_VAR_LIST,
                    &cacheVal,
                    &format!("_arg_{}", i + 1),
                    argType,
                );
                bvs.push(v);
            }
            let bvl = nm.mkNode(Kind::BOUND_VAR_LIST, &bvs);
            let lam = Self::getLambdaForArrayRepresentation(&avalue, &bvl);
            n.setAttribute(atla, lam.clone());
            return lam;
        }
        Node::null()
    }

    /// Returns the lambda that defines f, or the null node if f has no such
    /// definition.
    ///
    /// This is toLambda applied to f after undoing a single purification
    /// step. It is intended for callers that construct applications of f
    /// internally and assert them as internal facts. Such facts are neither
    /// preprocessed nor rewritten, so the caller has to beta-reduce them
    /// itself, using the lambda returned by this method. The term f is
    /// typically either a lambda, in which case this returns f itself, or the
    /// skolem of a lambda that was lifted (see LambdaLift), in which case
    /// this returns that lambda.
    pub fn getDefinition(f: &TNode) -> Node {
        Self::toLambda(&SkolemManager::getUnpurifiedForm(&Node::from(f)))
    }

    /// Extracts the array constant from the payload of a a function array
    /// constant
    ///
    ///
    /// Given a lambda expression n, returns an array term that corresponds
    /// to n. This does the opposite direction of the examples described above
    /// the method getLambdaForArrayRepresentation.
    ///
    /// We limit the return values of this method to be almost constant
    /// functions, that is, arrays of the form:
    ///   (store ... (store (storeall _ b) i1 e1) ... in en)
    /// where b, i1, e1, ..., in, en are constants.
    /// Notice however that the return value of this form need not be an
    /// array such that isConst is true.
    ///
    /// If it is not possible to construct an array of this form that
    /// corresponds to n, this method returns null.
    pub fn toArrayConst(n: &TNode) -> Node {
        let nk = n.getKind();
        if nk == Kind::FUNCTION_ARRAY_CONST {
            let fc = n.getConst::<FunctionArrayConst>();
            return fc.getArrayValue().clone();
        } else if nk == Kind::LAMBDA {
            // must carry the overall return type to deal with cases like
            // (lambda ((x Int) (y Int)) (ite (= x _) 0.5 0.0)), where the
            // inner construction for the else case above should be
            // (arraystoreall (Array Int Real) 0.0)
            return Self::getArrayRepresentationForLambdaRec(n, &n[1].getType(None));
        }
        Node::null()
    }

    // private:

    /// Given an array constant a, returns a lambda expression that it
    /// corresponds to, with bound variable list bvl.
    /// Examples:
    ///
    /// (store (storeall (Array Int Int) 2) 0 1)
    /// becomes
    /// ((lambda x. (ite (= x 0) 1 2))
    ///
    /// (store (storeall (Array Int (Array Int Int)) (storeall (Array Int
    /// Int) 4)) 0 (store (storeall (Array Int Int) 3) 1 2)) becomes (lambda
    /// xy. (ite (= x 0) (ite (= x 1) 2 3) 4))
    ///
    /// (store (store (storeall (Array Int Bool) false) 2 true) 1 true)
    /// becomes
    /// (lambda x. (ite (= x 1) true (ite (= x 2) true false)))
    ///
    /// Notice that the return body of the lambda is rewritten to ensure that
    /// the representation is canonical. Hence the last
    /// example will in fact be returned as:
    /// (lambda x. (ite (= x 1) true (= x 2)))
    fn getLambdaForArrayRepresentation(a: &TNode, bvl: &TNode) -> Node {
        Assert!(a.getType(None).isArray());
        let mut visited: HashMap<TNode, Node> = HashMap::default();
        let body = Self::getLambdaForArrayRepresentationRec(a, bvl, 0, &mut visited);
        if !body.isNull() {
            return a.getNodeManager().mkNode(Kind::LAMBDA, (bvl, &body));
        }
        Node::null()
    }

    /// recursive helper for getLambdaForArrayRepresentation
    fn getLambdaForArrayRepresentationRec(
        a: &TNode,
        bvl: &TNode,
        bvlIndex: usize,
        visited: &mut HashMap<TNode, Node>,
    ) -> Node {
        if let Some(it) = visited.get(a) {
            return it.clone();
        }
        let mut ret = Node::null();
        if bvlIndex < bvl.getNumChildren() {
            Assert!(a.getType(None).isArray());
            if a.getKind() == Kind::STORE {
                // convert the array recursively
                let body = Self::getLambdaForArrayRepresentationRec(&a[0], bvl, bvlIndex, visited);
                if !body.isNull() {
                    // convert the value recursively (bounded by the number of
                    // arguments in bvl)
                    let val =
                        Self::getLambdaForArrayRepresentationRec(&a[2], bvl, bvlIndex + 1, visited);
                    if !val.isNull() {
                        AssertEqual!(a[1].getType(None), bvl[bvlIndex].getType(None));
                        AssertEqual!(val.getType(None), body.getType(None));
                        let cond = bvl[bvlIndex].eqNode(&a[1]);
                        ret = a.getNodeManager().mkNode(Kind::ITE, (&cond, &val, &body));
                    }
                }
            } else if a.getKind() == Kind::STORE_ALL {
                let storeAll = a.getConst::<ArrayStoreAll>().clone();
                let sa = storeAll.getValue();
                // convert the default value recursively (bounded by the
                // number of arguments in bvl)
                ret = Self::getLambdaForArrayRepresentationRec(sa, bvl, bvlIndex + 1, visited);
            }
        } else {
            ret = Node::from(a);
        }
        visited.insert(a.clone(), ret.clone());
        ret
    }

    /// recursive helper for toArrayConst
    fn getArrayRepresentationForLambdaRec(n: &TNode, retType: &TypeNode) -> Node {
        Assert!(n.getKind() == Kind::LAMBDA);
        let nm = n.getNodeManager();

        let first_arg = Node::from(&n[0][0]);
        let mut rec_bvl = Node::null();
        let size = n[0].getNumChildren();
        if size > 1 {
            let mut args: Vec<Node> = Vec::new();
            for i in 1..size {
                args.push(Node::from(&n[0][i]));
            }
            rec_bvl = nm.mkNode(Kind::BOUND_VAR_LIST, &args);
        }

        let mut conds: Vec<Node> = Vec::new();
        let mut vals: Vec<Node> = Vec::new();
        let mut curr = Node::from(&n[1]);
        let mut ck = curr.getKind();
        while ck == Kind::ITE
            || ck == Kind::OR
            || ck == Kind::AND
            || ck == Kind::EQUAL
            || ck == Kind::NOT
            || ck == Kind::BOUND_VARIABLE
        {
            let mut index_eq: Node;
            let mut curr_val: Node;
            let next: Node;
            // Each iteration of this loop infers an entry in the function,
            // e.g. it has a value under some condition.

            // [1] We infer that the entry has value "curr_val" under
            // condition "index_eq". We set "next" to the node that is the
            // remainder of the function to process.
            if ck == Kind::ITE {
                index_eq = Node::from(&curr[0]);
                curr_val = Node::from(&curr[1]);
                next = Node::from(&curr[2]);
            } else if ck == Kind::OR || ck == Kind::AND {
                // Complex Boolean return cases, in which
                //  (1) lambda x. (= x v1) v ... becomes
                //      lambda x. (ite (= x v1) true [...])
                //
                //  (2) lambda x. (not (= x v1)) ^ ... becomes
                //      lambda x. (ite (= x v1) false [...])
                //
                // Note the negated cases of the lhs of the OR/AND operators
                // above are handled by pushing the recursion to the
                // then-branch, with the else-branch being the constant value.
                // For example, the negated (1) would be
                //  (1') lambda x. (not (= x v1)) v ... becomes
                //       lambda x. (ite (= x v1) [...] true)
                // thus requiring the rest of the disjunction to be further
                // processed in the then-branch as the current value.
                let pol = curr[0].getKind() != Kind::NOT;
                let inverted = pol == (ck == Kind::AND);
                index_eq = if pol {
                    Node::from(&curr[0])
                } else {
                    Node::from(&curr[0][0])
                };
                // processed : the value that is determined by the first child
                // of curr remainder : the remaining children of curr
                // the value is the polarity of the first child or its inverse
                // if we are in the inverted case
                let processed = nm.mkConst(&(if !inverted { pol } else { !pol }));
                // build an OR/AND with the remaining components
                let remainder = if curr.getNumChildren() == 2 {
                    Node::from(&curr[1])
                } else {
                    let remainderNodes: Vec<Node> = curr.begin().skip(1).map(Node::from).collect();
                    nm.mkNode(ck, &remainderNodes)
                };
                if inverted {
                    curr_val = remainder;
                    next = processed;
                    // If the lambda contains more variables than the one
                    // being currently processed, the current value can be
                    // non-constant, since it'll be processed recursively
                    // below. Otherwise we fail.
                    if rec_bvl.isNull() && !curr_val.isConst() {
                        return Node::null();
                    }
                } else {
                    curr_val = processed;
                    next = remainder;
                }
            } else {
                // Simple Boolean return cases, in which
                //  (1) lambda x. (= x v) becomes lambda x. (ite (= x v) true
                //  false)
                //  (2) lambda x. x becomes lambda x. (ite (= x true) true
                //  false)
                // Note the negateg cases of the bodies above are also
                // handled.
                let pol = ck != Kind::NOT;
                index_eq = if pol {
                    curr.clone()
                } else {
                    Node::from(&curr[0])
                };
                curr_val = nm.mkConst(&pol);
                next = nm.mkConst(&!pol);
            }

            // [2] We ensure that "index_eq" is an equality, if possible.
            if index_eq.getKind() != Kind::EQUAL {
                let pol = index_eq.getKind() != Kind::NOT;
                let indexEqAtom = if pol {
                    index_eq.clone()
                } else {
                    Node::from(&index_eq[0])
                };
                if indexEqAtom.getKind() == Kind::BOUND_VARIABLE {
                    if !indexEqAtom.getType(None).isBoolean() {
                        // Catches default case of non-Boolean variable, e.g.
                        // lambda x : Int. x. In this case, it is not
                        // canonical and we fail.
                        return Node::null();
                    }
                    // Boolean argument case, e.g. lambda x. ite( x, t, s ) is
                    // processed as lambda x. (ite (= x true) t s)
                    index_eq = indexEqAtom.eqNode(&nm.mkConst(&pol));
                } else {
                    // non-equality condition
                    return Node::null();
                }
            }

            // [3] We ensure that "index_eq" is an equality that is
            // equivalent to "first_arg" = "curr_index", where curr_index is a
            // constant, and "first_arg" is the current argument we are
            // processing, if possible.
            let mut curr_index = Node::null();
            for r in 0..2 {
                let arg = Node::from(&index_eq[r]);
                let val = Node::from(&index_eq[1 - r]);
                if arg == first_arg {
                    curr_index = val;
                    break;
                }
            }
            if curr_index.isNull() {
                // it could correspond to the default value that does not
                // involve the current argument, hence we break and take curr
                // as the default value below. For example, if we are
                // processing lambda xy. (not y) for x, we have index_eq is (=
                // y true), which does not match for x, hence (not y) is taken
                // as the default value below.
                break;
            }

            // [4] Recurse to ensure that "curr_val" has been normalized
            // w.r.t. the remaining arguments (rec_bvl).
            if !rec_bvl.isNull() {
                curr_val = nm.mkNode(Kind::LAMBDA, (&rec_bvl, &curr_val));
                curr_val = Self::getArrayRepresentationForLambdaRec(&curr_val, retType);
                if curr_val.isNull() {
                    return Node::null();
                }
            }

            // [5] Add the entry
            Assert!(!curr_index.isNull());
            Assert!(!curr_val.isNull());
            if !curr_index.isConst() || !curr_val.isConst() {
                // non-constant value
                return Node::null();
            }
            conds.push(curr_index);
            vals.push(curr_val);

            // we will now process the remainder
            curr = next;
            ck = curr.getKind();
        }
        if !rec_bvl.isNull() {
            curr = nm.mkNode(Kind::LAMBDA, (&rec_bvl, &curr));
            curr = Self::getArrayRepresentationForLambdaRec(&curr, retType);
        }
        if !curr.isNull() && curr.isConst() {
            // compute the return type
            let mut array_type = retType.clone();
            for i in 0..size {
                let index = (size - 1) - i;
                array_type = NodeManager::mkArrayType(&n[0][index].getType(None), &array_type);
            }
            Assert!(curr.getType(None) == array_type.getArrayConstituentType());
            curr = nm.mkConst(&ArrayStoreAll::new(&array_type, &curr));
            // can only build if default value is constant (since array store
            // all must be constant)
            // construct store chain
            let numCond = conds.len();
            for i in 0..numCond {
                let ii = (numCond - 1) - i;
                AssertEqual!(conds[ii].getType(None), first_arg.getType(None));
                curr = nm.mkNode(Kind::STORE, (&curr, &conds[ii], &vals[ii]));
                // normalize it using the array rewriter utility, which must
                // be done at each iteration of this loop
                curr = TheoryArraysRewriter::normalizeConstant(&nm, &curr, None);
            }
            return curr;
        }
        Node::null()
    }
}
