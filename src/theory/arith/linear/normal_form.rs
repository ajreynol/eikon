//! Port of src/theory/arith/linear/normal_form.{h,cpp}: the normal forms of
//! arithmetic terms and atoms (Variable, Constant, VarList, Monomial,
//! Polynomial, SumPair, Comparison) and the Diophantine solver's linear
//! forms (DioLinearForm).
//!
//! NodeWrapper has no virtual methods; each class holds it as its first
//! field, `base`, and its `getNode()` lends the node. The iterators of VarList
//! and Polynomial, over `expr::NodeSelfIterator`, are `iter()`, which visits
//! the node itself where it stands for a list of one, and its children
//! otherwise. Variable::isMember has no cases for the kinds safe mode
//! excludes (IAND, PIAND, POW, the transcendental functions, SQRT and PI),
//! and VariableNodeCmp none for real algebraic numbers, which only libpoly,
//! absent from the safe build, makes.
//!
//! Left out, as nothing calls them (see "Code that nothing reaches" in
//! docs/cvc5-changes.md): Variable::isDivLike, areChildrenPolynomialMembers
//! and isMetaKindVariable; Constant::absCmp (declared only) and length;
//! the constructor Monomial(n, c, vl), Monomial::parseVarListOf and
//! coefficientLength;
//! Polynomial::sumPolynomials, exactDivide, computeQR, maxLength and
//! makeAbsCondition; SumPair's arithmetic operators, mkSumPair(Variable),
//! parseSumPair, isIntegral, size, gcd, maxLength and computeQR; and
//! DioLinearForm::minAbsTermIndex and minAbsTerm. The printing functions
//! (Monomial::print, printList, Polynomial::printList, DioLinearForm::print
//! and toString) serve only tracing, which is omitted, as in the safe build.

use std::cell::Ref;
use std::cmp::Ordering;
use std::ops::{Add, Mul, Neg, Sub};

use crate::expr::node::{Node, TNode};
use crate::expr::node_builder::NodeBuilder;
use crate::expr::node_manager::NodeManager;
use crate::theory::arith::arith_utilities::{
    deltaCoeff, evaluateConstantPredicate, isRelationOperator, mkBoolNode,
};
use crate::theory::arith::delta_rational::DeltaRational;
use crate::theory::arith::rewriter::node_utils::removeToReal;
use crate::theory::theory::Theory;
use crate::theory::theory_id::THEORY_ARITH;
use crate::util::integer::Integer;
use crate::util::rational::Rational;
use crate::{Assert, DebugUnhandled, Kind, Unhandled, Unreachable};

/// A NodeWrapper is a class that is a thinly veiled container of a Node object.
#[derive(Clone, Debug)]
pub struct NodeWrapper {
    node: Node,
}

impl NodeWrapper {
    pub fn new(n: Node) -> NodeWrapper {
        NodeWrapper { node: n }
    }

    pub fn getNode(&self) -> &Node {
        &self.node
    }
}

/// eikon: cvc5's `expr::NodeSelfIterator` as VarList and Polynomial use it:
/// the node itself when it stands for a list of one, its children otherwise.
struct SelfIterator<'a> {
    node: &'a Node,
    singleton: bool,
    pos: usize,
}

impl Iterator for SelfIterator<'_> {
    type Item = Node;

    fn next(&mut self) -> Option<Node> {
        if self.singleton {
            if self.pos == 0 {
                self.pos = 1;
                Some(self.node.clone())
            } else {
                None
            }
        } else if self.pos < self.node.getNumChildren() {
            let c = Node::from(&self.node[self.pos]);
            self.pos += 1;
            Some(c)
        } else {
            None
        }
    }
}

#[derive(Clone, Debug)]
pub struct Variable {
    base: NodeWrapper,
}

impl Variable {
    pub fn new(n: Node) -> Variable {
        let v = Variable {
            base: NodeWrapper::new(n),
        };
        Assert!(Variable::isMember(v.getNode()));
        v
    }

    pub fn getNode(&self) -> &Node {
        self.base.getNode()
    }

    // TODO: check if it's a theory leaf also
    pub fn isMember(n: &TNode) -> bool {
        let k = n.getKind();
        match k {
            Kind::CONST_INTEGER | Kind::CONST_RATIONAL => false,
            Kind::INTS_DIVISION
            | Kind::INTS_MODULUS
            | Kind::DIVISION
            | Kind::INTS_DIVISION_TOTAL
            | Kind::INTS_MODULUS_TOTAL
            | Kind::DIVISION_TOTAL => Variable::isDivMember(n),
            Kind::POW2 | Kind::INTS_LOG2 | Kind::ABS | Kind::TO_INTEGER | Kind::NONLINEAR_MULT => {
                // All of the above are treated as variables. We assume their arguments
                // are rewritten.
                true
            }
            _ => Variable::isLeafMember(n),
        }
    }

    pub fn isLeafMember(n: &TNode) -> bool {
        (!isRelationOperator(n.getKind())) && (<dyn Theory>::isLeafOf(n, THEORY_ARITH, None))
    }

    pub fn isDivMember(n: &TNode) -> bool {
        match n.getKind() {
            Kind::INTS_DIVISION
            | Kind::INTS_MODULUS
            | Kind::INTS_DIVISION_TOTAL
            | Kind::INTS_MODULUS_TOTAL => {
                Polynomial::isMember(&n[0]) && Polynomial::isMember(&n[1])
            }
            Kind::DIVISION | Kind::DIVISION_TOTAL => {
                // Real division retains TO_REAL casts on integer operands. Check the
                // underlying polynomials, as in Polynomial::parsePolynomial.
                let lhs = removeToReal(&n[0]);
                let rhs = removeToReal(&n[1]);
                Polynomial::isMember(&lhs) && Polynomial::isMember(&rhs)
            }
            _ => false,
        }
    }

    pub fn isNormalForm(&self) -> bool {
        Variable::isMember(self.getNode())
    }

    pub fn isIntegral(&self) -> bool {
        self.getNode().getType(None).isInteger()
    }
}

pub struct VariableNodeCmp;

impl VariableNodeCmp {
    pub fn cmp(n: &TNode, m: &TNode) -> i32 {
        if n == m {
            return 0;
        }

        // RAN < real var < int var < non-variable

        let nIsInteger = n.getType(None).isInteger();
        let mIsInteger = m.getType(None).isInteger();

        if nIsInteger == mIsInteger {
            let nIsVariable = n.isVar();
            let mIsVariable = m.isVar();

            if nIsVariable == mIsVariable {
                if n < m {
                    -1
                } else {
                    Assert!(n != m);
                    1
                }
            } else if nIsVariable {
                -1 // nIsVariable => !mIsVariable
            } else {
                1 // !nIsVariable => mIsVariable
            }
        } else {
            Assert!(nIsInteger != mIsInteger);
            if nIsInteger {
                1 // nIsInteger => !mIsInteger
            } else {
                -1 // !nIsInteger => mIsInteger
            }
        }
    }
}

impl PartialEq for Variable {
    fn eq(&self, v: &Variable) -> bool {
        self.getNode() == v.getNode()
    }
}

impl Eq for Variable {}

impl PartialOrd for Variable {
    fn partial_cmp(&self, v: &Variable) -> Option<Ordering> {
        Some(Ord::cmp(self, v))
    }
}

impl Ord for Variable {
    fn cmp(&self, v: &Variable) -> Ordering {
        VariableNodeCmp::cmp(self.getNode(), v.getNode()).cmp(&0)
    }
}

#[derive(Clone, Debug)]
pub struct Constant {
    base: NodeWrapper,
}

impl Constant {
    pub fn new(n: Node) -> Constant {
        let c = Constant {
            base: NodeWrapper::new(n),
        };
        Assert!(Constant::isMember(c.getNode()));
        c
    }

    pub fn getNode(&self) -> &Node {
        self.base.getNode()
    }

    pub fn isMember(n: &TNode) -> bool {
        let k = n.getKind();
        k == Kind::CONST_RATIONAL || k == Kind::CONST_INTEGER
    }

    pub fn isNormalForm(&self) -> bool {
        Constant::isMember(self.getNode())
    }

    pub fn mkConstant(n: &TNode) -> Constant {
        Assert!(n.getKind() == Kind::CONST_RATIONAL || n.getKind() == Kind::CONST_INTEGER);
        Constant::new(Node::from(n))
    }

    pub fn mkConstant_rat(nm: &NodeManager, rat: &Rational) -> Constant {
        Constant::new(nm.mkConstRealOrInt(rat))
    }

    pub fn mkZero(nm: &NodeManager) -> Constant {
        Constant::mkConstant_rat(nm, &Rational::from(0))
    }

    pub fn mkOne(nm: &NodeManager) -> Constant {
        Constant::mkConstant_rat(nm, &Rational::from(1))
    }

    pub fn getValue(&self) -> Ref<'_, Rational> {
        self.getNode().getConst::<Rational>()
    }

    pub fn isIntegral(&self) -> bool {
        self.getValue().isIntegral()
    }

    pub fn sgn(&self) -> i32 {
        self.getValue().sgn()
    }

    pub fn isZero(&self) -> bool {
        self.sgn() == 0
    }
    pub fn isNegative(&self) -> bool {
        self.sgn() < 0
    }
    pub fn isPositive(&self) -> bool {
        self.sgn() > 0
    }

    pub fn isOne(&self) -> bool {
        *self.getValue() == 1
    }

    pub fn inverse(&self) -> Constant {
        Assert!(!self.isZero());
        let nm = self.getNode().getNodeManager();
        Constant::mkConstant_rat(&nm, &self.getValue().inverse())
    }

    pub fn abs(&self) -> Constant {
        if self.isNegative() {
            -self
        } else {
            self.clone()
        }
    }
}

impl Mul<&Rational> for &Constant {
    type Output = Constant;
    fn mul(self, other: &Rational) -> Constant {
        let nm = self.getNode().getNodeManager();
        Constant::mkConstant_rat(&nm, &(&*self.getValue() * other))
    }
}

impl Mul<&Constant> for &Constant {
    type Output = Constant;
    fn mul(self, other: &Constant) -> Constant {
        let nm = self.getNode().getNodeManager();
        Constant::mkConstant_rat(&nm, &(&*self.getValue() * &*other.getValue()))
    }
}

impl Add<&Constant> for &Constant {
    type Output = Constant;
    fn add(self, other: &Constant) -> Constant {
        let nm = self.getNode().getNodeManager();
        Constant::mkConstant_rat(&nm, &(&*self.getValue() + &*other.getValue()))
    }
}

impl Neg for &Constant {
    type Output = Constant;
    fn neg(self) -> Constant {
        let nm = self.getNode().getNodeManager();
        Constant::mkConstant_rat(&nm, &(-&*self.getValue()))
    }
}

impl PartialEq for Constant {
    fn eq(&self, other: &Constant) -> bool {
        // Rely on node uniqueness.
        self.getNode() == other.getNode()
    }
}

impl PartialOrd for Constant {
    fn partial_cmp(&self, other: &Constant) -> Option<Ordering> {
        if *self.getValue() < *other.getValue() {
            Some(Ordering::Less)
        } else if *other.getValue() < *self.getValue() {
            Some(Ordering::Greater)
        } else {
            Some(Ordering::Equal)
        }
    }
}

/// `makeNode(nm, k, start, end)`: a node of kind k over the nodes of the
/// wrappers.
fn makeNode<'a>(nm: &NodeManager, k: Kind, items: impl Iterator<Item = &'a Node>) -> Node {
    let mut nb = NodeBuilder::new(nm, Some(k));
    for n in items {
        nb.append(n);
    }
    Node::from(nb)
}

/// A VarList is a sorted list of variables representing a product.
/// If the VarList is empty, it represents an empty product or 1.
/// If the VarList has size 1, it represents a single variable.
///
/// A non-sorted VarList can never be successfully made in debug mode.
#[derive(Clone, Debug)]
pub struct VarList {
    base: NodeWrapper,
}

impl VarList {
    fn new_empty() -> VarList {
        VarList {
            base: NodeWrapper::new(Node::null()),
        }
    }

    fn new(n: Node) -> VarList {
        let vl = VarList {
            base: NodeWrapper::new(n),
        };
        Assert!(vl.isSorted());
        vl
    }

    pub fn getNode(&self) -> &Node {
        self.base.getNode()
    }

    /// A VarList that is not empty is a singleton, so its iterator visits its
    /// node; the empty one's node is null, which has no children.
    fn internalIter(&self) -> SelfIterator<'_> {
        SelfIterator {
            node: self.getNode(),
            singleton: true,
            pos: if self.singleton() { 0 } else { 1 },
        }
    }

    /// `begin()` to `end()`.
    pub fn iter(&self) -> impl Iterator<Item = Variable> + '_ {
        self.internalIter().map(Variable::new)
    }

    pub fn getHead(&self) -> Variable {
        Assert!(!self.empty());
        self.iter().next().unwrap()
    }

    pub fn from_variable(v: &Variable) -> VarList {
        let vl = VarList {
            base: NodeWrapper::new(v.getNode().clone()),
        };
        Assert!(vl.isSorted());
        vl
    }

    pub fn isMember(n: &TNode) -> bool {
        Variable::isMember(n)
    }

    pub fn isNormalForm(&self) -> bool {
        !self.empty()
    }

    pub fn mkEmptyVarList() -> VarList {
        VarList::new_empty()
    }

    pub fn empty(&self) -> bool {
        self.getNode().isNull()
    }
    pub fn singleton(&self) -> bool {
        !self.empty()
    }

    pub fn size(&self) -> i32 {
        if self.singleton() {
            1
        } else {
            self.getNode().getNumChildren() as i32
        }
    }

    pub fn parseVarList(n: &TNode) -> VarList {
        VarList::new(Node::from(n))
    }

    pub fn cmp(&self, vl: &VarList) -> i32 {
        let dif = self.size() - vl.size();
        if dif == 0 {
            if self.getNode() == vl.getNode() {
                return 0;
            }

            Assert!(!self.empty());
            Assert!(!vl.empty());
            if self.size() == 1 {
                return VariableNodeCmp::cmp(self.getNode(), vl.getNode());
            }

            for (vi, vc) in self.internalIter().zip(vl.internalIter()) {
                let tmp = VariableNodeCmp::cmp(&vi, &vc);
                if tmp != 0 {
                    return tmp;
                }
            }
            Unreachable!()
        } else if dif < 0 {
            -1
        } else {
            1
        }
    }

    pub fn isIntegral(&self) -> bool {
        for var in self.iter() {
            if !var.isIntegral() {
                return false;
            }
        }
        true
    }

    fn isSorted(&self) -> bool {
        let vars: Vec<Variable> = self.iter().collect();
        vars.windows(2).all(|w| !(w[1] < w[0]))
    }
}

impl PartialEq for VarList {
    fn eq(&self, vl: &VarList) -> bool {
        self.cmp(vl) == 0
    }
}

impl Eq for VarList {}

impl PartialOrd for VarList {
    fn partial_cmp(&self, vl: &VarList) -> Option<Ordering> {
        Some(Ord::cmp(self, vl))
    }
}

impl Ord for VarList {
    fn cmp(&self, vl: &VarList) -> Ordering {
        VarList::cmp(self, vl).cmp(&0)
    }
}

/// Constructors have side conditions. Use the static mkMonomial functions
/// instead.
#[derive(Clone, Debug)]
pub struct Monomial {
    base: NodeWrapper,
    constant: Constant,
    varList: VarList,
}

impl Monomial {
    fn makeMultNode(c: &Constant, vl: &VarList) -> Node {
        Assert!(!c.isZero());
        Assert!(!c.isOne());
        Assert!(!vl.empty());
        let nm = c.getNode().getNodeManager();
        nm.mkNode(Kind::MULT, (c.getNode(), vl.getNode()))
    }

    fn multStructured(n: &TNode) -> bool {
        n.getKind() == Kind::MULT && n[0].isConst() && n.getNumChildren() == 2
    }

    fn new_constant(c: &Constant) -> Monomial {
        Monomial {
            base: NodeWrapper::new(c.getNode().clone()),
            constant: c.clone(),
            varList: VarList::mkEmptyVarList(),
        }
    }

    fn new_varlist(vl: &VarList) -> Monomial {
        let nm = vl.getNode().getNodeManager();
        let m = Monomial {
            base: NodeWrapper::new(vl.getNode().clone()),
            constant: Constant::mkConstant_rat(&nm, &Rational::from(1)),
            varList: vl.clone(),
        };
        Assert!(!m.varList.empty());
        m
    }

    fn new(c: &Constant, vl: &VarList) -> Monomial {
        let m = Monomial {
            base: NodeWrapper::new(Monomial::makeMultNode(c, vl)),
            constant: c.clone(),
            varList: vl.clone(),
        };
        Assert!(!c.isZero());
        Assert!(!c.isOne());
        Assert!(!m.varList.empty());

        Assert!(Monomial::multStructured(m.getNode()));
        m
    }

    pub fn getNode(&self) -> &Node {
        self.base.getNode()
    }

    pub fn isMember(n: &TNode) -> bool {
        let k = n.getKind();
        if k == Kind::CONST_RATIONAL || k == Kind::CONST_INTEGER {
            return true;
        } else if Monomial::multStructured(n) {
            return VarList::isMember(&n[1]);
        }
        VarList::isMember(n)
    }

    /// Makes a monomial with no restrictions on c and vl.
    pub fn mkMonomial(c: &Constant, vl: &VarList) -> Monomial {
        if c.isZero() || vl.empty() {
            Monomial::new_constant(c)
        } else if c.isOne() {
            Monomial::new_varlist(vl)
        } else {
            Monomial::new(c, vl)
        }
    }

    /// If vl is empty, this make one.
    pub fn mkMonomial_vl(nm: &NodeManager, vl: &VarList) -> Monomial {
        // acts like Monomial::mkMonomial( 1, vl)
        if vl.empty() {
            Monomial::mkOne(nm)
        } else {
            Monomial::new_varlist(vl)
        }
    }

    pub fn mkMonomial_c(c: &Constant) -> Monomial {
        Monomial::new_constant(c)
    }

    pub fn mkMonomial_v(v: &Variable) -> Monomial {
        Monomial::new_varlist(&VarList::from_variable(v))
    }

    pub fn parseMonomial(n: &TNode) -> Monomial {
        let k = n.getKind();
        if k == Kind::CONST_RATIONAL || k == Kind::CONST_INTEGER {
            return Monomial::new_constant(&Constant::new(Node::from(n)));
        } else if Monomial::multStructured(n) {
            return Monomial::mkMonomial(
                &Constant::new(Node::from(&n[0])),
                &VarList::parseVarList(&n[1]),
            );
        }
        Monomial::new_varlist(&VarList::parseVarList(n))
    }

    pub fn mkZero(nm: &NodeManager) -> Monomial {
        Monomial::new_constant(&Constant::mkConstant_rat(nm, &Rational::from(0)))
    }
    pub fn mkOne(nm: &NodeManager) -> Monomial {
        Monomial::new_constant(&Constant::mkConstant_rat(nm, &Rational::from(1)))
    }
    pub fn getConstant(&self) -> &Constant {
        &self.constant
    }
    pub fn getVarList(&self) -> &VarList {
        &self.varList
    }

    pub fn isConstant(&self) -> bool {
        self.varList.empty()
    }

    pub fn isZero(&self) -> bool {
        self.constant.isZero()
    }

    pub fn coefficientIsOne(&self) -> bool {
        self.constant.isOne()
    }

    pub fn absCoefficientIsOne(&self) -> bool {
        self.coefficientIsOne() || *self.constant.getValue() == -1
    }

    pub fn constantIsPositive(&self) -> bool {
        self.getConstant().isPositive()
    }

    pub fn cmp(&self, mono: &Monomial) -> i32 {
        self.getVarList().cmp(mono.getVarList())
    }

    pub fn isSorted(m: &[Monomial]) -> bool {
        m.windows(2).all(|w| !(w[1] < w[0]))
    }

    pub fn isStrictlySorted(m: &[Monomial]) -> bool {
        Monomial::isSorted(m) && !m.windows(2).any(|w| w[0] == w[1])
    }

    pub fn sort(m: &mut [Monomial]) {
        if !Monomial::isSorted(m) {
            // eikon: a stable sort ("Sorting leaves ties in their order",
            // docs/porting.md); monomials that compare equal have equal
            // VarLists, which combineAdjacentMonomials adds.
            m.sort_by(|a, b| a.cmp(b).cmp(&0));
        }
    }

    pub fn combineAdjacentMonomials(nm: &NodeManager, monos: &mut Vec<Monomial>) {
        Assert!(Monomial::isSorted(monos));
        let mut writePos = 0;
        let mut readPos = 0;
        let N = monos.len();
        while readPos < N {
            let atRead = monos[readPos].clone();
            let varList = atRead.getVarList();

            let mut rangeEnd = readPos + 1;
            while rangeEnd < N {
                if !(*varList == *monos[rangeEnd].getVarList()) {
                    break;
                }
                rangeEnd += 1;
            }
            // monos[i] for i in [readPos, rangeEnd) has the same var list
            if readPos + 1 == rangeEnd {
                // no addition needed
                if !atRead.getConstant().isZero() {
                    let cpy = atRead.clone(); // being paranoid here
                    monos[writePos] = cpy;
                    writePos += 1;
                }
            } else {
                let mut constant = monos[readPos].getConstant().getValue().clone();
                for m in &monos[readPos + 1..rangeEnd] {
                    constant += &*m.getConstant().getValue();
                }
                if !constant.isZero() {
                    let asConstant = Constant::mkConstant_rat(nm, &constant);
                    let nonZero = Monomial::mkMonomial(&asConstant, varList);
                    monos[writePos] = nonZero;
                    writePos += 1;
                }
            }
            Assert!(rangeEnd > readPos);
            readPos = rangeEnd;
        }
        if writePos > 0 {
            Assert!(writePos <= N);
            monos.truncate(writePos);
        } else {
            monos.clear();
        }
        Assert!(Monomial::isStrictlySorted(monos));
    }

    /// The variable product
    pub fn integralVariables(&self) -> bool {
        self.getVarList().isIntegral()
    }

    /// The coefficient of the monomial is integral.
    pub fn integralCoefficient(&self) -> bool {
        self.getConstant().isIntegral()
    }

    /// A Monomial is an "integral" monomial if the constant is integral.
    pub fn isIntegral(&self) -> bool {
        self.integralCoefficient() && self.integralVariables()
    }

    /// Returns true if the VarList is a product of at least 2 Variables.
    pub fn isNonlinear(&self) -> bool {
        self.getVarList().size() >= 2
    }

    pub fn absCmp(&self, other: &Monomial) -> i32 {
        self.getConstant()
            .getValue()
            .absCmp(&other.getConstant().getValue())
    }
}

impl Mul<&Rational> for &Monomial {
    type Output = Monomial;
    fn mul(self, q: &Rational) -> Monomial {
        if q.isZero() {
            let nm = self.getNode().getNodeManager();
            Monomial::mkZero(&nm)
        } else {
            let newConstant = self.getConstant() * q;
            Monomial::mkMonomial(&newConstant, self.getVarList())
        }
    }
}

impl Mul<&Constant> for &Monomial {
    type Output = Monomial;
    fn mul(self, c: &Constant) -> Monomial {
        self * &*c.getValue()
    }
}

impl Neg for &Monomial {
    type Output = Monomial;
    fn neg(self) -> Monomial {
        self * &Rational::from(-1)
    }
}

impl PartialEq for Monomial {
    fn eq(&self, vl: &Monomial) -> bool {
        self.cmp(vl) == 0
    }
}

impl Eq for Monomial {}

impl PartialOrd for Monomial {
    fn partial_cmp(&self, vl: &Monomial) -> Option<Ordering> {
        Some(Ord::cmp(self, vl))
    }
}

impl Ord for Monomial {
    fn cmp(&self, vl: &Monomial) -> Ordering {
        Monomial::cmp(self, vl).cmp(&0)
    }
}

#[derive(Clone, Debug)]
pub struct Polynomial {
    base: NodeWrapper,
    d_singleton: bool,
}

impl Polynomial {
    fn new_node(n: &TNode) -> Polynomial {
        let p = Polynomial {
            base: NodeWrapper::new(Node::from(n)),
            d_singleton: Monomial::isMember(n),
        };
        Assert!(
            Polynomial::isMember(p.getNode()),
            "Bad polynomial member {}",
            n.toString()
        );
        p
    }

    fn makePlusNode(m: &[Monomial]) -> Node {
        Assert!(m.len() >= 2);

        let nm = m[0].getNode().getNodeManager();
        makeNode(&nm, Kind::ADD, m.iter().map(Monomial::getNode))
    }

    fn singleton(&self) -> bool {
        self.d_singleton
    }

    pub fn getNode(&self) -> &Node {
        self.base.getNode()
    }

    /// `begin()` to `end()`.
    pub fn iter(&self) -> impl Iterator<Item = Monomial> + '_ {
        SelfIterator {
            node: self.getNode(),
            singleton: self.singleton(),
            pos: 0,
        }
        .map(|n| Monomial::parseMonomial(&n))
    }

    pub fn from_monomial(m: &Monomial) -> Polynomial {
        Polynomial {
            base: NodeWrapper::new(m.getNode().clone()),
            d_singleton: true,
        }
    }

    pub fn new_vec(m: &[Monomial]) -> Polynomial {
        let p = Polynomial {
            base: NodeWrapper::new(Polynomial::makePlusNode(m)),
            d_singleton: false,
        };
        Assert!(m.len() >= 2);
        Assert!(Monomial::isStrictlySorted(m));
        p
    }

    pub fn mkPolynomial(c: &Constant) -> Polynomial {
        Polynomial::from_monomial(&Monomial::mkMonomial_c(c))
    }

    pub fn mkPolynomial_v(v: &Variable) -> Polynomial {
        Polynomial::from_monomial(&Monomial::mkMonomial_v(v))
    }

    pub fn mkPolynomial_m(nm: &NodeManager, m: &[Monomial]) -> Polynomial {
        if m.is_empty() {
            Polynomial::from_monomial(&Monomial::mkZero(nm))
        } else if m.len() == 1 {
            Polynomial::from_monomial(&m[0])
        } else {
            Polynomial::new_vec(m)
        }
    }

    pub fn parsePolynomial(n: &TNode) -> Polynomial {
        // required to remove TO_REAL here since equalities may require casts
        let n = if n.getKind() == Kind::TO_REAL {
            &n[0]
        } else {
            n
        };
        Polynomial::new_node(n)
    }

    pub fn mkZero(nm: &NodeManager) -> Polynomial {
        Polynomial::from_monomial(&Monomial::mkZero(nm))
    }
    pub fn mkOne(nm: &NodeManager) -> Polynomial {
        Polynomial::from_monomial(&Monomial::mkOne(nm))
    }
    pub fn isZero(&self) -> bool {
        self.singleton() && (self.getHead().isZero())
    }

    pub fn isConstant(&self) -> bool {
        self.singleton() && (self.getHead().isConstant())
    }

    pub fn containsConstant(&self) -> bool {
        self.getHead().isConstant()
    }

    pub fn size(&self) -> u32 {
        if self.singleton() {
            1
        } else {
            Assert!(self.getNode().getKind() == Kind::ADD);
            self.getNode().getNumChildren() as u32
        }
    }

    pub fn getHead(&self) -> Monomial {
        self.iter().next().unwrap()
    }

    pub fn getTail(&self) -> Polynomial {
        Assert!(!self.singleton());

        let subrange: Vec<Monomial> = self.iter().skip(1).collect();
        Polynomial::mkPolynomial_m(&self.getNode().getNodeManager(), &subrange)
    }

    pub fn minimumVariableMonomial(&self) -> Monomial {
        Assert!(!self.isConstant());
        if self.singleton() {
            self.getHead()
        } else {
            let mut i = self.iter();
            let first = i.next().unwrap();
            if first.isConstant() {
                let second = i.next();
                Assert!(second.is_some());
                second.unwrap()
            } else {
                first
            }
        }
    }

    pub fn variableMonomialAreStrictlyGreater(&self, m: &Monomial) -> bool {
        if self.isConstant() {
            true
        } else {
            let minimum = self.minimumVariableMonomial();
            m < &minimum
        }
    }

    /// A Polynomial is an "integral" polynomial if all of the monomials are
    /// integral.
    pub fn allIntegralVariables(&self) -> bool {
        for i in self.iter() {
            if !i.integralVariables() {
                return false;
            }
        }
        true
    }

    /// A Polynomial is an "integral" polynomial if all of the monomials are
    /// integral and all of the coefficients are Integral.
    pub fn isIntegral(&self) -> bool {
        for i in self.iter() {
            if !i.isIntegral() {
                return false;
            }
        }
        true
    }

    /// Returns true if the polynomial contains a non-linear monomial.
    pub fn isNonlinear(&self) -> bool {
        for m in self.iter() {
            if m.isNonlinear() {
                return true;
            }
        }
        false
    }

    /// Check whether this polynomial is only a single variable.
    pub fn isVariable(&self) -> bool {
        self.singleton()
            && self.getHead().getVarList().singleton()
            && self.getHead().coefficientIsOne()
    }
    /// Return the variable, given that isVariable() holds.
    pub fn getVariable(&self) -> Variable {
        Assert!(self.isVariable());
        self.getHead().getVarList().getHead()
    }

    /// Selects a minimal monomial in the polynomial by the absolute value of
    /// the coefficient.
    pub fn selectAbsMinimum(&self) -> Monomial {
        let mut iter = self.iter();
        let first = iter.next();
        Assert!(first.is_some());

        let mut min = first.unwrap();
        for curr in iter {
            if curr.absCmp(&min) < 0 {
                min = curr;
            }
        }
        min
    }

    /// Returns true if the absolute value of the head coefficient is one.
    pub fn leadingCoefficientIsAbsOne(&self) -> bool {
        self.getHead().absCoefficientIsOne()
    }
    pub fn leadingCoefficientIsPositive(&self) -> bool {
        self.getHead().getConstant().isPositive()
    }

    pub fn denominatorLCMIsOne(&self) -> bool {
        self.denominatorLCM().isOne()
    }

    pub fn numeratorGCDIsOne(&self) -> bool {
        self.gcd().isOne()
    }

    pub fn signNormalizedReducedSum(&self) -> bool {
        self.leadingCoefficientIsPositive()
            && self.denominatorLCMIsOne()
            && self.numeratorGCDIsOne()
    }

    /// Returns the Least Common Multiple of the denominators of the coefficients
    /// of the monomials.
    pub fn denominatorLCM(&self) -> Integer {
        let mut tmp = Integer::from(1);
        for i in self.iter() {
            let denominator = i.getConstant().getValue().getDenominator();
            tmp = tmp.lcm(&denominator);
        }
        tmp
    }

    /// Returns the GCD of the numerators of the monomials.
    /// Requires this to be an isIntegral() polynomial.
    pub fn numeratorGCD(&self) -> Integer {
        // We'll use the standardization that gcd(0, 0) = 0
        // So that the gcd of the zero polynomial is gcd{0} = 0
        let mut i = self.iter();
        let first = i.next();
        Assert!(first.is_some());

        let mut d = first.unwrap().getConstant().getValue().getNumerator().abs();
        if d.isOne() {
            return d;
        }
        for m in i {
            let c = m.getConstant().getValue().getNumerator();
            d = d.gcd(&c);
            if d.isOne() {
                return d;
            }
        }
        d
    }

    /// Returns the GCD of the coefficients of the monomials.
    /// Requires this to be an isIntegral() polynomial.
    pub fn gcd(&self) -> Integer {
        Assert!(self.isIntegral());
        self.numeratorGCD()
    }

    /// Returns the coefficient associated with the VarList in the polynomial.
    pub fn getCoefficient(&self, vl: &VarList) -> Constant {
        let nm = self.getNode().getNodeManager();
        // TODO improve to binary search...
        for m in self.iter() {
            let curr = m.getVarList();
            if *curr == *vl {
                return m.getConstant().clone();
            }
        }
        Constant::mkConstant_rat(&nm, &Rational::from(0))
    }

    pub fn numMonomials(&self) -> u32 {
        if self.getNode().getKind() == Kind::ADD {
            self.getNode().getNumChildren() as u32
        } else if self.isZero() {
            0
        } else {
            1
        }
    }

    pub fn asConstant(&self) -> Ref<'_, Rational> {
        Assert!(self.isConstant());
        self.getNode().getConst::<Rational>()
    }

    pub fn isVarList(&self) -> bool {
        if self.singleton() {
            VarList::isMember(self.getNode())
        } else {
            false
        }
    }

    pub fn asVarList(&self) -> VarList {
        Assert!(self.isVarList());
        self.getHead().getVarList().clone()
    }

    pub fn isMember(n: &TNode) -> bool {
        if Monomial::isMember(n) {
            true
        } else if n.getKind() == Kind::ADD {
            Assert!(n.getNumChildren() >= 2);
            let prev = &n[0];
            if !Monomial::isMember(prev) {
                return false;
            }

            let mut mprev = Monomial::parseMonomial(prev);
            for i in 1..n.getNumChildren() {
                let curr = &n[i];
                if !Monomial::isMember(curr) {
                    return false;
                }
                let mcurr = Monomial::parseMonomial(curr);
                if !(mprev < mcurr) {
                    return false;
                }
                mprev = mcurr;
            }
            true
        } else {
            false
        }
    }
}

impl Add<&Polynomial> for &Polynomial {
    type Output = Polynomial;
    fn add(self, vl: &Polynomial) -> Polynomial {
        let nm = self.getNode().getNodeManager();

        // std::merge: from the second range only what is less than the next
        // of the first.
        let mut sortedMonos: Vec<Monomial> = Vec::new();
        let mut first = self.iter().peekable();
        let mut second = vl.iter().peekable();
        loop {
            match (first.peek(), second.peek()) {
                (Some(a), Some(b)) => {
                    if b < a {
                        sortedMonos.push(second.next().unwrap());
                    } else {
                        sortedMonos.push(first.next().unwrap());
                    }
                }
                (Some(_), None) => sortedMonos.push(first.next().unwrap()),
                (None, Some(_)) => sortedMonos.push(second.next().unwrap()),
                (None, None) => break,
            }
        }

        Monomial::combineAdjacentMonomials(&nm, &mut sortedMonos);

        Polynomial::mkPolynomial_m(&nm, &sortedMonos)
    }
}

impl Sub<&Polynomial> for &Polynomial {
    type Output = Polynomial;
    fn sub(self, vl: &Polynomial) -> Polynomial {
        let nm = self.getNode().getNodeManager();
        let negOne = Constant::mkConstant_rat(&nm, &Rational::from(-1));

        self + &(vl * &negOne)
    }
}

impl Neg for &Polynomial {
    type Output = Polynomial;
    fn neg(self) -> Polynomial {
        self * &Rational::from(-1)
    }
}

impl Mul<&Rational> for &Polynomial {
    type Output = Polynomial;
    fn mul(self, q: &Rational) -> Polynomial {
        let nm = self.getNode().getNodeManager();
        if q.isZero() {
            Polynomial::mkZero(&nm)
        } else if q.isOne() {
            self.clone()
        } else {
            let newMonos: Vec<Monomial> = self.iter().map(|i| &i * q).collect();

            Assert!(Monomial::isStrictlySorted(&newMonos));
            Polynomial::mkPolynomial_m(&nm, &newMonos)
        }
    }
}

impl Mul<&Constant> for &Polynomial {
    type Output = Polynomial;
    fn mul(self, c: &Constant) -> Polynomial {
        self * &*c.getValue()
    }
}

/// SumPair is a utility class that extends polynomials for use in computations.
/// A SumPair is always a combination of (+ p c) where
///  c is a constant and p is a polynomial such that p = 0 or
/// !p.containsConstant().
///
/// These are a useful utility for representing the equation p = c as (+ p -c)
/// where the pair is known to implicitly be equal to 0.
///
/// SumPairs do not have unique representations due to the potential for p = 0.
/// This makes them inappropriate for normal forms.
#[derive(Clone, Debug)]
pub struct SumPair {
    base: NodeWrapper,
}

impl SumPair {
    fn toNode(p: &Polynomial, c: &Constant) -> Node {
        let nm = p.getNode().getNodeManager();
        nm.mkNode(Kind::ADD, (p.getNode(), c.getNode()))
    }

    /// `SumPair(p)` and `SumPair(p, c)`.
    pub fn new(p: &Polynomial, c: Option<&Constant>) -> SumPair {
        let node = match c {
            Some(c) => SumPair::toNode(p, c),
            None => SumPair::toNode(
                p,
                &Constant::mkConstant_rat(&p.getNode().getNodeManager(), &Rational::from(0)),
            ),
        };
        let sp = SumPair {
            base: NodeWrapper::new(node),
        };
        Assert!(sp.isNormalForm());
        sp
    }

    pub fn getNode(&self) -> &Node {
        self.base.getNode()
    }

    pub fn isMember(n: &TNode) -> bool {
        if n.getKind() == Kind::ADD && n.getNumChildren() == 2 {
            if Constant::isMember(&n[1]) {
                if Polynomial::isMember(&n[0]) {
                    let p = Polynomial::parsePolynomial(&n[0]);
                    p.isZero() || (!p.containsConstant())
                } else {
                    false
                }
            } else {
                false
            }
        } else {
            false
        }
    }

    pub fn isNormalForm(&self) -> bool {
        SumPair::isMember(self.getNode())
    }

    pub fn getPolynomial(&self) -> Polynomial {
        Polynomial::parsePolynomial(&self.getNode()[0])
    }

    pub fn getConstant(&self) -> Constant {
        Constant::mkConstant(&self.getNode()[1])
    }

    pub fn mkSumPair(p: &Polynomial) -> SumPair {
        let nm = p.getNode().getNodeManager();
        if p.isConstant() {
            let leadingConstant = p.getHead().getConstant().clone();
            SumPair::new(&Polynomial::mkZero(&nm), Some(&leadingConstant))
        } else if p.containsConstant() {
            Assert!(!p.singleton());
            // Use tail to ensure deterministic node ID assignments
            let tail = p.getTail();
            SumPair::new(&tail, Some(p.getHead().getConstant()))
        } else {
            SumPair::new(p, Some(&Constant::mkZero(&nm)))
        }
    }

    pub fn isConstant(&self) -> bool {
        self.getPolynomial().isZero()
    }

    pub fn isZero(&self) -> bool {
        self.getConstant().isZero() && self.isConstant()
    }

    pub fn isNonlinear(&self) -> bool {
        self.getPolynomial().isNonlinear()
    }

    pub fn mkZero(nm: &NodeManager) -> SumPair {
        // Use zero to ensure deterministic node ID assignments
        let zero = Polynomial::mkZero(nm);
        SumPair::new(
            &zero,
            Some(&Constant::mkConstant_rat(nm, &Rational::from(0))),
        )
    }
}

#[derive(Clone, Debug)]
pub struct Comparison {
    base: NodeWrapper,
}

impl Comparison {
    fn toNode_c(k: Kind, l: &Polynomial, r: &Constant) -> Node {
        Assert!(isRelationOperator(k));
        match k {
            Kind::GEQ | Kind::GT => {
                let nm = l.getNode().getNodeManager();
                nm.mkNode(k, (l.getNode(), r.getNode()))
            }
            _ => Unhandled!("{}", k.toString()),
        }
    }

    fn toNode(k: Kind, l: &Polynomial, r: &Polynomial) -> Node {
        Assert!(isRelationOperator(k));
        match k {
            Kind::GEQ | Kind::EQUAL | Kind::GT => {
                let nm = l.getNode().getNodeManager();
                nm.mkNode(k, (l.getNode(), r.getNode()))
            }
            Kind::LEQ => Comparison::toNode(Kind::GEQ, r, l).notNode(),
            Kind::LT => Comparison::toNode(Kind::GT, r, l).notNode(),
            Kind::DISTINCT => Comparison::toNode(Kind::EQUAL, r, l).notNode(),
            _ => Unreachable!(),
        }
    }

    /// `Comparison(TNode n)`.
    ///
    /// Note we do not assert that n is in normal form here, since this
    /// constructor is used by isNormalAtom to check whether it is. The assertion
    /// is made in parseNormalForm.
    fn new(n: &TNode) -> Comparison {
        Comparison {
            base: NodeWrapper::new(Node::from(n)),
        }
    }

    /// Creates a node in normal form equivalent to (= l 0).
    /// All variables in l are integral.
    fn mkIntEquality(nm: &NodeManager, p: &Polynomial) -> Node {
        Assert!(!p.isConstant());
        Assert!(p.allIntegralVariables());

        let sp = SumPair::mkSumPair(p);
        let varPart = sp.getPolynomial();
        let constPart = sp.getConstant();

        let lcm = varPart.denominatorLCM();
        let g = varPart.numeratorGCD();
        let mult = Constant::mkConstant_rat(nm, &Rational::new_frac(lcm, g));

        let constMult = &constPart * &mult;

        if constMult.isIntegral() {
            let varPartMult = &varPart * &mult;

            let m = varPartMult.selectAbsMinimum();
            let mIsPositive = m.getConstant().isPositive();

            // Use negM, sumVar, and constPoly to ensure deterministic node ID
            // assignments
            let negM = Polynomial::from_monomial(&-&m);
            let sumVar = &varPartMult + &negM;
            let constPoly = Polynomial::mkPolynomial(&constMult);
            let noM = &sumVar + &constPoly;

            // m + noM = 0
            let newRight = if mIsPositive { -&noM } else { noM };
            let newLeft = if mIsPositive {
                Polynomial::from_monomial(&m)
            } else {
                Polynomial::from_monomial(&-&m)
            };

            Assert!(newRight.isIntegral());
            Comparison::toNode(Kind::EQUAL, &newLeft, &newRight)
        } else {
            mkBoolNode(nm, false)
        }
    }

    /// Creates a comparison equivalent to (k l 0).
    /// k is either GT or GEQ.
    /// All variables in l are integral.
    fn mkIntInequality(mut k: Kind, p: &Polynomial) -> Node {
        Assert!(Kind::GT == k || Kind::GEQ == k);
        Assert!(!p.isConstant());
        Assert!(p.allIntegralVariables());

        let nm = p.getNode().getNodeManager();

        let sp = SumPair::mkSumPair(p);
        let left = sp.getPolynomial();
        let right = -&*sp.getConstant().getValue();

        let m = left.getHead();
        Assert!(!m.isConstant());

        let lcm = left.denominatorLCM();
        let g = left.numeratorGCD();
        let mult = Rational::new_frac(lcm, g);

        let mut newLeft = &left * &mult;
        let mut rightMult = &right * &mult;

        let mut negateResult = false;
        if !newLeft.leadingCoefficientIsPositive() {
            // multiply by -1
            // a: left >= right or b: left > right
            // becomes
            // a: -left <= -right or b: -left < -right
            // a: not (-left > -right) or b: (not -left >= -right)
            newLeft = -&newLeft;
            rightMult = -&rightMult;
            k = if Kind::GT == k { Kind::GEQ } else { Kind::GT };
            negateResult = true;
            // the later stages handle:
            // a: not (-left >= -right + 1) or b: (not -left >= -right)
        }

        let result: Node;
        if rightMult.isIntegral() {
            if k == Kind::GT {
                // (> p z)
                // (>= p (+ z 1))
                let rightMultPlusOne =
                    Constant::mkConstant_rat(&nm, &(&rightMult + &Rational::from(1)));
                result = Comparison::toNode_c(Kind::GEQ, &newLeft, &rightMultPlusOne);
            } else {
                let newRight = Constant::mkConstant_rat(&nm, &rightMult);
                result = Comparison::toNode_c(Kind::GEQ, &newLeft, &newRight);
            }
        } else {
            //(>= l (/ n d))
            //(>= l (ceil (/ n d)))
            // This also hold for GT as (ceil (/ n d)) > (/ n d)
            let ceilr = rightMult.ceiling();
            let ceilRight = Constant::mkConstant_rat(&nm, &Rational::from(ceilr));
            result = Comparison::toNode_c(Kind::GEQ, &newLeft, &ceilRight);
        }
        Assert!(!result.isNull());
        if negateResult {
            result.notNode()
        } else {
            result
        }
    }

    /// Creates a node equivalent to (= l 0).
    /// It is not the case that all variables in l are integral.
    fn mkRatEquality(p: &Polynomial) -> Node {
        Assert!(!p.isConstant());
        Assert!(!p.allIntegralVariables());

        let nm = p.getNode().getNodeManager();

        let minimalVList = p.minimumVariableMonomial();
        let coeffInv = -&minimalVList.getConstant().inverse();

        let newRight = &(p - &Polynomial::from_monomial(&minimalVList)) * &coeffInv;
        let newLeft =
            Polynomial::from_monomial(&Monomial::mkMonomial_vl(&nm, minimalVList.getVarList()));

        Comparison::toNode(Kind::EQUAL, &newLeft, &newRight)
    }

    /// Creates a comparison equivalent to (k l 0).
    /// k is either GT or GEQ.
    /// It is not the case that all variables in l are integral.
    fn mkRatInequality(k: Kind, p: &Polynomial) -> Node {
        Assert!(k == Kind::GEQ || k == Kind::GT);
        Assert!(!p.isConstant());
        Assert!(!p.allIntegralVariables());

        let sp = SumPair::mkSumPair(p);
        let left = sp.getPolynomial();
        let right = -&sp.getConstant();

        let minimalVList = left.getHead();
        Assert!(!minimalVList.isConstant());

        let coeffInv = minimalVList.getConstant().inverse().abs();
        let newLeft = &left * &coeffInv;
        let newRight = &right * &coeffInv;

        Comparison::toNode_c(k, &newLeft, &newRight)
    }

    pub fn new_bool(nm: &NodeManager, val: bool) -> Comparison {
        Comparison {
            base: NodeWrapper::new(nm.mkConst(&val)),
        }
    }

    pub fn getNode(&self) -> &Node {
        self.base.getNode()
    }

    /// Given a literal to TheoryArith return a single kind to
    /// to indicate its underlying structure.
    /// The function returns the following in each case:
    /// - (K left right)           -> K where is either EQUAL, GT, or GEQ
    /// - (CONST_BOOLEAN b)        -> CONST_BOOLEAN
    /// - (NOT (EQUAL left right)) -> DISTINCT
    /// - (NOT (GT left right))    -> LEQ
    /// - (NOT (GEQ left right))   -> LT
    ///
    /// If none of these match, it returns UNDEFINED_KIND.
    pub fn comparisonKind(literal: &TNode) -> Kind {
        match literal.getKind() {
            Kind::CONST_BOOLEAN | Kind::GT | Kind::GEQ | Kind::EQUAL => literal.getKind(),
            Kind::NOT => {
                let negatedAtom = &literal[0];
                match negatedAtom.getKind() {
                    //(not (GT x c)) <=> (LEQ x c)
                    Kind::GT => Kind::LEQ,
                    //(not (GEQ x c)) <=> (LT x c)
                    Kind::GEQ => Kind::LT,
                    Kind::EQUAL => Kind::DISTINCT,
                    _ => Kind::UNDEFINED_KIND,
                }
            }
            _ => Kind::UNDEFINED_KIND,
        }
    }

    pub fn comparisonKind_self(&self) -> Kind {
        Comparison::comparisonKind(self.getNode())
    }

    pub fn mkComparison(nm: &NodeManager, k: Kind, l: &Polynomial, r: &Polynomial) -> Comparison {
        // Make this special case fast for sharing!
        if (k == Kind::EQUAL || k == Kind::DISTINCT) && l.isVarList() && r.isVarList() {
            let vLeft = l.asVarList();
            let vRight = r.asVarList();

            if vLeft == vRight {
                // return true for equalities and false for disequalities
                return Comparison::new_bool(nm, k == Kind::EQUAL);
            } else {
                let eqNode = if vLeft < vRight {
                    Comparison::toNode(Kind::EQUAL, l, r)
                } else {
                    Comparison::toNode(Kind::EQUAL, r, l)
                };
                let forK = if k == Kind::DISTINCT {
                    eqNode.notNode()
                } else {
                    eqNode
                };
                return Comparison::new(&forK);
            }
        }

        // General case
        let diff = l - r;
        if diff.isConstant() {
            let res = evaluateConstantPredicate(k, &diff.asConstant(), &Rational::from(0));
            Comparison::new_bool(nm, res)
        } else {
            let isInteger = diff.allIntegralVariables();
            let result: Node = match k {
                Kind::EQUAL => {
                    if isInteger {
                        Comparison::mkIntEquality(nm, &diff)
                    } else {
                        Comparison::mkRatEquality(&diff)
                    }
                }
                Kind::DISTINCT => {
                    let eq = if isInteger {
                        Comparison::mkIntEquality(nm, &diff)
                    } else {
                        Comparison::mkRatEquality(&diff)
                    };
                    eq.notNode()
                }
                Kind::LEQ | Kind::LT => {
                    let neg = -&diff;
                    let negKind = if k == Kind::LEQ { Kind::GEQ } else { Kind::GT };
                    if isInteger {
                        Comparison::mkIntInequality(negKind, &neg)
                    } else {
                        Comparison::mkRatInequality(negKind, &neg)
                    }
                }
                Kind::GEQ | Kind::GT => {
                    if isInteger {
                        Comparison::mkIntInequality(k, &diff)
                    } else {
                        Comparison::mkRatInequality(k, &diff)
                    }
                }
                _ => Unhandled!("{}", k.toString()),
            };
            Assert!(!result.isNull());
            if result.getKind() == Kind::NOT && result[0].getKind() == Kind::CONST_BOOLEAN {
                Comparison::new_bool(nm, !*result[0].getConst::<bool>())
            } else {
                let cmp = Comparison::new(&result);
                Assert!(cmp.isNormalForm());
                cmp
            }
        }
    }

    /// Returns true if the comparison is a boolean constant.
    pub fn isBoolean(&self) -> bool {
        self.getNode().getKind() == Kind::CONST_BOOLEAN
    }

    /// Returns true if the comparison is either a boolean term,
    /// in integer normal form or mixed normal form.
    pub fn isNormalForm(&self) -> bool {
        let n = self.getNode();
        let cmpKind = Comparison::comparisonKind(n);
        match cmpKind {
            Kind::CONST_BOOLEAN => true,
            Kind::GT => self.isNormalGT(),
            Kind::GEQ => self.isNormalGEQ(),
            Kind::EQUAL => self.isNormalEquality(),
            Kind::LT => self.isNormalLT(),
            Kind::LEQ => self.isNormalLEQ(),
            Kind::DISTINCT => self.isNormalDistinct(),
            _ => false,
        }
    }

    /// This must be (> qpolynomial constant)
    // eikon: branches that return alike, as in cvc5.
    #[allow(clippy::if_same_then_else)]
    fn isNormalGT(&self) -> bool {
        let n = self.getNode();
        Assert!(n.getKind() == Kind::GT);
        if !self.rightIsConstant() {
            false
        } else {
            let left = self.getLeft();
            if left.containsConstant() {
                false
            } else if !left.leadingCoefficientIsAbsOne() {
                false
            } else {
                !left.isIntegral()
            }
        }
    }

    /// This must be (>= qpolynomial constant) or  (>= zpolynomial constant)
    fn isNormalGEQ(&self) -> bool {
        let n = self.getNode();
        Assert!(n.getKind() == Kind::GEQ);

        if !self.rightIsConstant() {
            false
        } else {
            let left = self.getLeft();
            if left.containsConstant() {
                false
            } else if left.isIntegral() {
                left.signNormalizedReducedSum()
            } else {
                left.leadingCoefficientIsAbsOne()
            }
        }
    }

    /// This must be (not (>= qpolynomial constant)) or (not (>= zpolynomial
    /// constant))
    fn isNormalLT(&self) -> bool {
        let n = self.getNode();
        Assert!(n.getKind() == Kind::NOT);
        Assert!(n[0].getKind() == Kind::GEQ);

        if !self.rightIsConstant() {
            false
        } else {
            let left = self.getLeft();
            if left.containsConstant() {
                false
            } else if left.isIntegral() {
                left.signNormalizedReducedSum()
            } else {
                left.leadingCoefficientIsAbsOne()
            }
        }
    }

    /// This must be (not (> qpolynomial constant))
    // eikon: branches that return alike, as in cvc5.
    #[allow(clippy::if_same_then_else)]
    fn isNormalLEQ(&self) -> bool {
        let n = self.getNode();
        Assert!(n.getKind() == Kind::NOT);
        Assert!(n[0].getKind() == Kind::GT);
        if !self.rightIsConstant() {
            false
        } else {
            let left = self.getLeft();
            if left.containsConstant() {
                false
            } else if !left.leadingCoefficientIsAbsOne() {
                false
            } else {
                !left.isIntegral()
            }
        }
    }

    /// This must be (= qvarlist qpolynomial) or (= zmonomial zpolynomial)
    fn isNormalEquality(&self) -> bool {
        Assert!(self.getNode().getKind() == Kind::EQUAL);
        <dyn Theory>::theoryOf(&self.getNode()[0].getType(None), None) == THEORY_ARITH
            && self.isNormalEqualityOrDisequality()
    }

    /// This must be (not (= qvarlist qpolynomial)) or
    /// (not (= zmonomial zpolynomial)).
    fn isNormalDistinct(&self) -> bool {
        Assert!(self.getNode().getKind() == Kind::NOT);
        Assert!(self.getNode()[0].getKind() == Kind::EQUAL);

        <dyn Theory>::theoryOf(&self.getNode()[0][0].getType(None), None) == THEORY_ARITH
            && self.isNormalEqualityOrDisequality()
    }

    // eikon: branches that return alike, as in cvc5.
    #[allow(clippy::if_same_then_else)]
    fn isNormalEqualityOrDisequality(&self) -> bool {
        let pleft = self.getLeft();

        if pleft.numMonomials() == 1 {
            let mleft = pleft.getHead();
            if mleft.isConstant() {
                false
            } else {
                let pright = self.getRight();
                if self.allIntegralVariables() {
                    let lcoeff = mleft.getConstant().getValue();
                    if pright.isConstant() {
                        return pright.isIntegral() && lcoeff.isOne();
                    }
                    let varRight = if pright.containsConstant() {
                        pright.getTail()
                    } else {
                        pright
                    };
                    if lcoeff.sgn() <= 0 {
                        false
                    } else {
                        let lcm = lcoeff.getDenominator().lcm(&varRight.denominatorLCM());
                        let g = lcoeff.getNumerator().gcd(&varRight.numeratorGCD());
                        if !lcm.isOne() {
                            false
                        } else if !g.isOne() {
                            false
                        } else {
                            let absMinRight = varRight.selectAbsMinimum();
                            if mleft.absCmp(&absMinRight) < 0 {
                                true
                            } else {
                                (!(absMinRight.absCmp(&mleft) < 0)) && mleft < absMinRight
                            }
                        }
                    }
                } else if mleft.coefficientIsOne() {
                    pright.variableMonomialAreStrictlyGreater(&mleft)
                } else {
                    false
                }
            }
        } else {
            false
        }
    }

    fn allIntegralVariables(&self) -> bool {
        self.getLeft().allIntegralVariables() && self.getRight().allIntegralVariables()
    }

    fn rightIsConstant(&self) -> bool {
        let k = if self.getNode().getKind() == Kind::NOT {
            self.getNode()[0][1].getKind()
        } else {
            self.getNode()[1].getKind()
        };
        k == Kind::CONST_RATIONAL || k == Kind::CONST_INTEGER
    }

    pub fn getLeft(&self) -> Polynomial {
        let k = self.comparisonKind_self();
        let n = self.getNode();
        let left: &TNode = match k {
            Kind::LT | Kind::LEQ => {
                let left = &n[0][0];
                Assert!(left.getKind() != Kind::TO_REAL);
                left
            }
            Kind::DISTINCT => {
                let left = &n[0][0];
                if left.getKind() == Kind::TO_REAL {
                    &left[0]
                } else {
                    left
                }
            }
            Kind::EQUAL => {
                let left = &n[0];
                if left.getKind() == Kind::TO_REAL {
                    &left[0]
                } else {
                    left
                }
            }
            Kind::GT | Kind::GEQ => {
                let left = &n[0];
                Assert!(left.getKind() != Kind::TO_REAL);
                left
            }
            _ => Unhandled!("{}", k.toString()),
        };
        Polynomial::parsePolynomial(left)
    }

    pub fn getRight(&self) -> Polynomial {
        let k = self.comparisonKind_self();
        let n = self.getNode();
        let right: &TNode = match k {
            Kind::LT | Kind::LEQ => {
                let right = &n[0][1];
                Assert!(right.getKind() != Kind::TO_REAL);
                right
            }
            Kind::DISTINCT => {
                let right = &n[0][1];
                if right.getKind() == Kind::TO_REAL {
                    &right[0]
                } else {
                    right
                }
            }
            Kind::EQUAL => {
                let right = &n[1];
                if right.getKind() == Kind::TO_REAL {
                    &right[0]
                } else {
                    right
                }
            }
            Kind::GT | Kind::GEQ => {
                let right = &n[1];
                Assert!(right.getKind() != Kind::TO_REAL);
                right
            }
            _ => Unhandled!("{}", k.toString()),
        };
        Polynomial::parsePolynomial(right)
    }

    /// Returns true if all of the variables are integers, the coefficients are
    /// integers, and the right hand coefficient is an integer.
    pub fn debugIsIntegral(&self) -> bool {
        self.getLeft().isIntegral() && self.getRight().isIntegral()
    }

    pub fn parseNormalForm(n: &TNode) -> Comparison {
        let result = Comparison::new(n);
        Assert!(result.isNormalForm());
        result
    }

    /// Is n an atom in normal form? Note this method does not assume that n is
    /// in normal form, in contrast to parseNormalForm.
    pub fn isNormalAtom(n: &TNode) -> bool {
        let parse = Comparison::new(n);
        parse.isNormalForm()
    }

    pub fn toSumPair(&self) -> SumPair {
        let nm = self.getNode().getNodeManager();
        let cmpKind = self.comparisonKind_self();
        match cmpKind {
            Kind::LT | Kind::LEQ | Kind::GT | Kind::GEQ => {
                let lit = self.getNode();
                let atom: &TNode = if cmpKind == Kind::LT || cmpKind == Kind::LEQ {
                    &lit[0]
                } else {
                    lit
                };
                let p = Polynomial::parsePolynomial(&atom[0]);
                let c = Constant::mkConstant(&atom[1]);
                if p.leadingCoefficientIsPositive() {
                    SumPair::new(&p, Some(&-&c))
                } else {
                    SumPair::new(&-&p, Some(&c))
                }
            }
            Kind::EQUAL | Kind::DISTINCT => {
                let left = self.getLeft();
                let right = self.getRight();
                if right.isConstant() {
                    SumPair::new(&left, Some(&-right.getHead().getConstant()))
                } else if right.containsConstant() {
                    Assert!(!right.singleton());

                    let noConstant = right.getTail();
                    // Use mRightLeadingConstant to ensure deterministic node ID assignments
                    let mRightLeadingConstant = -right.getHead().getConstant();
                    SumPair::new(&(&left - &noConstant), Some(&mRightLeadingConstant))
                } else {
                    // Use zero to ensure deterministic node ID assignments
                    let zero = Constant::mkZero(&nm);
                    SumPair::new(&(&left - &right), Some(&zero))
                }
            }
            _ => Unhandled!("{}", cmpKind.toString()),
        }
    }

    pub fn normalizedVariablePart(&self) -> Polynomial {
        let cmpKind = self.comparisonKind_self();
        match cmpKind {
            Kind::LT | Kind::LEQ | Kind::GT | Kind::GEQ => {
                let lit = self.getNode();
                let atom: &TNode = if cmpKind == Kind::LT || cmpKind == Kind::LEQ {
                    &lit[0]
                } else {
                    lit
                };
                let p = Polynomial::parsePolynomial(&atom[0]);
                if p.leadingCoefficientIsPositive() {
                    p
                } else {
                    -&p
                }
            }
            Kind::EQUAL | Kind::DISTINCT => {
                let left = self.getLeft();
                let right = self.getRight();
                if right.isConstant() {
                    left
                } else {
                    let noConstant = if right.containsConstant() {
                        right.getTail()
                    } else {
                        right
                    };
                    let diff = &left - &noConstant;
                    if diff.leadingCoefficientIsPositive() {
                        diff
                    } else {
                        -&diff
                    }
                }
            }
            _ => Unhandled!("{}", cmpKind.toString()),
        }
    }

    pub fn normalizedDeltaRational(&self) -> DeltaRational {
        let cmpKind = self.comparisonKind_self();
        let delta = Rational::from(deltaCoeff(cmpKind));
        match cmpKind {
            Kind::LT | Kind::LEQ | Kind::GT | Kind::GEQ => {
                let lit = self.getNode();
                let atom: &TNode = if cmpKind == Kind::LT || cmpKind == Kind::LEQ {
                    &lit[0]
                } else {
                    lit
                };
                let left = Polynomial::parsePolynomial(&atom[0]);
                let q = atom[1].getConst::<Rational>();
                if left.leadingCoefficientIsPositive() {
                    DeltaRational::new(&q, &delta)
                } else {
                    DeltaRational::new(&-&*q, &-&delta)
                }
            }
            Kind::EQUAL | Kind::DISTINCT => {
                let right = self.getRight();
                let firstRight = right.getHead();
                if firstRight.isConstant() {
                    let c = DeltaRational::new(
                        &firstRight.getConstant().getValue(),
                        &Rational::from(0),
                    );
                    let left = self.getLeft();
                    if !left.allIntegralVariables() {
                        // this is a qpolynomial and the sign of the leading
                        // coefficient will not change after the diff below
                        c
                    } else {
                        // the polynomial may be a z polynomial in which case
                        // taking the diff is the simplest and obviously correct means
                        let diff = if right.singleton() {
                            left
                        } else {
                            &left - &right.getTail()
                        };
                        if diff.leadingCoefficientIsPositive() {
                            c
                        } else {
                            -&c
                        }
                    }
                } else {
                    // The constant is 0 sign cannot change
                    DeltaRational::new(&Rational::from(0), &Rational::from(0))
                }
            }
            _ => Unhandled!("{}", cmpKind.toString()),
        }
    }

    /// Transforms a Comparison object into a stronger normal form:
    ///    Polynomial ~Kind~ Constant
    ///
    /// From the comparison, this method resolved a negation (if present) and
    /// moves everything to the left side.
    /// If split_constant is false, the constant is always zero.
    /// If split_constant is true, the polynomial has no constant term and is
    /// normalized to have leading coefficient one.
    pub fn decompose(&self, split_constant: Option<bool>) -> (Polynomial, Kind, Constant) {
        let split_constant = split_constant.unwrap_or(false);
        let nm = self.getNode().getNodeManager();
        let mut rel = self.getNode().getKind();
        if rel == Kind::NOT {
            match self.getNode()[0].getKind() {
                Kind::LEQ => rel = Kind::GT,
                Kind::LT => rel = Kind::GEQ,
                Kind::EQUAL => rel = Kind::DISTINCT,
                Kind::DISTINCT => rel = Kind::EQUAL,
                Kind::GEQ => rel = Kind::LT,
                Kind::GT => rel = Kind::LEQ,
                _ => DebugUnhandled!(
                    "Unsupported relation: {}",
                    self.getNode()[0].getKind().toString()
                ),
            }
        }

        // Use pLeft and pRight to ensure deterministic node ID assignments
        let pLeft = self.getLeft();
        let pRight = self.getRight();
        let mut poly = &pLeft - &pRight;

        if !split_constant {
            return (poly, rel, Constant::mkZero(&nm));
        }

        let mut right = Constant::mkZero(&nm);
        if poly.containsConstant() {
            right = -poly.getHead().getConstant();
            poly = &poly + &Polynomial::mkPolynomial(&right);
        }

        let lcoeff = poly.getHead().getConstant().clone();
        if !lcoeff.isOne() {
            let invlcoeff = lcoeff.inverse();
            if lcoeff.isNegative() {
                match rel {
                    Kind::LEQ => rel = Kind::GEQ,
                    Kind::LT => rel = Kind::GT,
                    Kind::EQUAL => {}
                    Kind::DISTINCT => {}
                    Kind::GEQ => rel = Kind::LEQ,
                    Kind::GT => rel = Kind::LT,
                    _ => DebugUnhandled!("Unsupported relation: {}", rel.toString()),
                }
            }
            poly = &poly * &invlcoeff;
            right = &right * &invlcoeff;
        }

        (poly, rel, right)
    }
}

/// eikon: the coefficient types of DioLinearForm (Integer for equations,
/// Rational for proofs), with what cvc5's namespace DioCoefUtil and the
/// template's uses of `T` need of them.
pub trait DioCoeff: Clone + PartialEq + std::fmt::Debug {
    fn from_i32(i: i32) -> Self;
    fn isZero(&self) -> bool;
    fn isOne(&self) -> bool;
    fn mul(&self, y: &Self) -> Self;
    fn add(&self, y: &Self) -> Self;
    /// `Rational(t)`
    fn toRational(&self) -> Rational;
    /// `DioCoefUtil::coeffFromRational`: converts a SumPair coefficient to
    /// the form's coefficient type.
    fn coeffFromRational(q: &Rational) -> Self;
}

impl DioCoeff for Integer {
    fn from_i32(i: i32) -> Integer {
        Integer::from(i)
    }
    fn isZero(&self) -> bool {
        Integer::isZero(self)
    }
    fn isOne(&self) -> bool {
        Integer::isOne(self)
    }
    fn mul(&self, y: &Integer) -> Integer {
        self * y
    }
    fn add(&self, y: &Integer) -> Integer {
        self + y
    }
    fn toRational(&self) -> Rational {
        Rational::from(self)
    }
    fn coeffFromRational(q: &Rational) -> Integer {
        Assert!(q.isIntegral());
        q.getNumerator()
    }
}

impl DioCoeff for Rational {
    fn from_i32(i: i32) -> Rational {
        Rational::from(i)
    }
    fn isZero(&self) -> bool {
        Rational::isZero(self)
    }
    fn isOne(&self) -> bool {
        Rational::isOne(self)
    }
    fn mul(&self, y: &Rational) -> Rational {
        self * y
    }
    fn add(&self, y: &Rational) -> Rational {
        self + y
    }
    fn toRational(&self) -> Rational {
        self.clone()
    }
    fn coeffFromRational(q: &Rational) -> Rational {
        q.clone()
    }
}

/// A linear form  c_1 * x_1 + ... + c_n * x_n + k where each variable x_i
/// is identified by its node id, for the Diophantine solver's internal
/// arithmetic.
///
/// Unlike Polynomial and SumPair it is not backed by Nodes.
///
/// The terms are kept strictly sorted by id and have no zero coefficients, so
/// each form has a unique representation and coefficient lookup is a binary
/// search. T is the coefficient type: Integer for equations, Rational for
/// proofs.
#[derive(Clone, Debug, PartialEq)]
pub struct DioLinearForm<T: DioCoeff> {
    /// A list of (variable id, coefficient) pairs, where ids are
    /// strictly increasing, with no zero coefficients.
    d_terms: Vec<(u32, T)>,
    d_constant: T,
}

pub type DioVar = u32;

impl<T: DioCoeff> Default for DioLinearForm<T> {
    /// The zero form.
    fn default() -> DioLinearForm<T> {
        DioLinearForm {
            d_terms: Vec::new(),
            d_constant: T::from_i32(0),
        }
    }
}

impl<T: DioCoeff> DioLinearForm<T> {
    /// The constant form c.
    pub fn new(c: &T) -> DioLinearForm<T> {
        DioLinearForm {
            d_terms: Vec::new(),
            d_constant: c.clone(),
        }
    }

    /// The form 1 * v.
    pub fn mkVariable(v: DioVar) -> DioLinearForm<T> {
        let mut f = DioLinearForm::default();
        f.d_terms.push((v, T::from_i32(1)));
        f
    }

    /// The form sum(terms) + c. The terms may be in any order and may repeat
    /// ids; like terms are summed and zero coefficients dropped.
    pub fn mkForm(mut terms: Vec<(DioVar, T)>, c: &T) -> DioLinearForm<T> {
        // eikon: a stable sort; std::sort's order among equal ids does not
        // matter, as their coefficients are summed.
        terms.sort_by_key(|t| t.0);
        let mut f = DioLinearForm::new(c);
        for t in terms {
            if let Some(back) = f.d_terms.last_mut()
                && back.0 == t.0
            {
                back.1 = back.1.add(&t.1);
                continue;
            }
            // The previous id is complete; drop it if its terms cancelled.
            if f.d_terms.last().is_some_and(|back| back.1.isZero()) {
                f.d_terms.pop();
            }
            f.d_terms.push(t);
        }
        if f.d_terms.last().is_some_and(|back| back.1.isZero()) {
            f.d_terms.pop();
        }
        f
    }

    /// Return the list of (variable id, coefficient) pairs, where
    /// ids are strictly increasing
    pub fn getTerms(&self) -> &[(DioVar, T)] {
        &self.d_terms
    }
    /// Return the constant term of the linear form
    pub fn getConstant(&self) -> &T {
        &self.d_constant
    }
    /// The number of variable terms.
    pub fn size(&self) -> usize {
        self.d_terms.len()
    }
    /// Whether the linear form does not have variable terms
    pub fn isConstant(&self) -> bool {
        self.d_terms.is_empty()
    }
    /// Whether the linear form is zero
    pub fn isZero(&self) -> bool {
        self.isConstant() && self.d_constant.isZero()
    }

    /// Returns the coefficient of v, or nullptr if v does not occur.
    pub fn findCoefficient(&self, v: DioVar) -> Option<&T> {
        let i = self.d_terms.partition_point(|t| t.0 < v);
        if i < self.d_terms.len() && self.d_terms[i].0 == v {
            Some(&self.d_terms[i].1)
        } else {
            None
        }
    }

    /// Returns the coefficient of v, or 0 if v does not occur.
    pub fn getCoefficient(&self, v: DioVar) -> T {
        match self.findCoefficient(v) {
            None => T::from_i32(0),
            Some(c) => c.clone(),
        }
    }

    /// Returns q * a + r * b, merging the terms of a and b in one pass.
    pub fn combine(q: &T, a: &DioLinearForm<T>, r: &T, b: &DioLinearForm<T>) -> DioLinearForm<T> {
        if q.isZero() {
            return b * r;
        }
        if r.isZero() {
            return a * q;
        }
        // Multiplying by one is common (substitutions use q = 1), so skip it.
        let qOne = q.isOne();
        let rOne = r.isOne();
        let scaleA = |x: &T| if qOne { x.clone() } else { q.mul(x) };
        let scaleB = |x: &T| if rOne { x.clone() } else { r.mul(x) };

        let mut f = DioLinearForm::new(&scaleA(&a.d_constant).add(&scaleB(&b.d_constant)));
        f.d_terms.reserve(a.d_terms.len() + b.d_terms.len());
        let mut i = 0;
        let mut j = 0;
        while i < a.d_terms.len() && j < b.d_terms.len() {
            let (ai, bj) = (&a.d_terms[i], &b.d_terms[j]);
            if ai.0 < bj.0 {
                f.d_terms.push((ai.0, scaleA(&ai.1)));
                i += 1;
            } else if bj.0 < ai.0 {
                f.d_terms.push((bj.0, scaleB(&bj.1)));
                j += 1;
            } else {
                let c = scaleA(&ai.1).add(&scaleB(&bj.1));
                if !c.isZero() {
                    f.d_terms.push((ai.0, c));
                }
                i += 1;
                j += 1;
            }
        }
        for ai in &a.d_terms[i..] {
            f.d_terms.push((ai.0, scaleA(&ai.1)));
        }
        for bj in &b.d_terms[j..] {
            f.d_terms.push((bj.0, scaleB(&bj.1)));
        }
        f
    }

    /// Builds the SumPair for this form. varLists[v] is the VarList node of
    /// variable v; distinct ids must map to distinct VarLists.
    pub fn toSumPair(&self, nm: &NodeManager, varLists: &[Node]) -> SumPair {
        let mut monos: Vec<Monomial> = Vec::with_capacity(self.d_terms.len());
        for t in &self.d_terms {
            Assert!((t.0 as usize) < varLists.len());
            monos.push(Monomial::mkMonomial(
                &Constant::mkConstant_rat(nm, &t.1.toRational()),
                &VarList::parseVarList(&varLists[t.0 as usize]),
            ));
        }
        // Polynomials are sorted by VarList, not by id.
        Monomial::sort(&mut monos);
        Assert!(
            Monomial::isStrictlySorted(&monos),
            "distinct ids must map to distinct VarLists"
        );
        let polys = Polynomial::mkPolynomial_m(nm, &monos);
        let c = Constant::mkConstant_rat(nm, &self.d_constant.toRational());
        SumPair::new(&polys, Some(&c))
    }

    /// Builds the form for sp. varId returns the id of a VarList node. For
    /// T = Integer, sp must be integral.
    pub fn fromSumPair(sp: &SumPair, varId: &mut dyn FnMut(&TNode) -> DioVar) -> DioLinearForm<T> {
        let mut terms: Vec<(DioVar, T)> = Vec::new();
        let p = sp.getPolynomial();
        for m in p.iter() {
            if m.isConstant() {
                // Only the zero polynomial has a constant monomial.
                Assert!(m.isZero());
                continue;
            }
            let c = T::coeffFromRational(&m.getConstant().getValue());
            terms.push((varId(m.getVarList().getNode()), c));
        }
        let k = T::coeffFromRational(&sp.getConstant().getValue());
        DioLinearForm::mkForm(terms, &k)
    }
}

/// Multiplication of forms
impl<T: DioCoeff> Mul<&T> for &DioLinearForm<T> {
    type Output = DioLinearForm<T>;
    fn mul(self, c: &T) -> DioLinearForm<T> {
        if c.isZero() {
            return DioLinearForm::default();
        }
        if c.isOne() {
            return self.clone();
        }
        let mut f = DioLinearForm::new(&self.d_constant.mul(c));
        f.d_terms.reserve(self.d_terms.len());
        for t in &self.d_terms {
            f.d_terms.push((t.0, t.1.mul(c)));
        }
        f
    }
}

/// Addition of forms
impl<T: DioCoeff> Add<&DioLinearForm<T>> for &DioLinearForm<T> {
    type Output = DioLinearForm<T>;
    fn add(self, other: &DioLinearForm<T>) -> DioLinearForm<T> {
        DioLinearForm::combine(&T::from_i32(1), self, &T::from_i32(1), other)
    }
}

/// Subtraction of forms
impl<T: DioCoeff> Sub<&DioLinearForm<T>> for &DioLinearForm<T> {
    type Output = DioLinearForm<T>;
    fn sub(self, other: &DioLinearForm<T>) -> DioLinearForm<T> {
        DioLinearForm::combine(&T::from_i32(1), self, &T::from_i32(-1), other)
    }
}

/// Negation of the form
impl<T: DioCoeff> Neg for &DioLinearForm<T> {
    type Output = DioLinearForm<T>;
    fn neg(self) -> DioLinearForm<T> {
        self * &T::from_i32(-1)
    }
}

/// The following are defined only for T = Integer.
///
/// There is deliberately no gcd(): SumPair::gcd() includes the constant
/// while Polynomial::gcd() excludes it, so code ported from either must
/// choose one of the two below explicitly.
impl DioLinearForm<Integer> {
    /// The gcd of the coefficients, excluding the constant, like
    /// Polynomial::gcd(); 0 if the form is constant.
    pub fn coefficientGcd(&self) -> Integer {
        let mut d = Integer::from(0);
        for t in &self.d_terms {
            d = d.gcd(&t.1);
            if d.isOne() {
                break;
            }
        }
        d
    }

    /// The gcd of the coefficients and the constant, like SumPair::gcd().
    pub fn gcdWithConstant(&self) -> Integer {
        self.coefficientGcd().gcd(&self.d_constant)
    }

    /// Divides every coefficient and the constant by g. All coefficients
    /// must be divisible by g, and the constant must be divisible by g.
    pub fn exactDivide(&self, g: &Integer) -> DioLinearForm<Integer> {
        Assert!(!g.isZero());
        if g.isOne() {
            return self.clone();
        }
        let mut f = DioLinearForm::new(&self.d_constant.exactQuotient(g));
        f.d_terms.reserve(self.d_terms.len());
        for t in &self.d_terms {
            f.d_terms.push((t.0, t.1.exactQuotient(g)));
        }
        f
    }

    /// The largest bit length of a coefficient or of the constant, as
    /// SumPair::maxLength computes it.
    pub fn maxLength(&self) -> u32 {
        // Integer::length() is 1 for zero, so this is at least 1, like
        // SumPair::maxLength.
        let mut m = self.d_constant.length();
        for t in &self.d_terms {
            m = m.max(t.1.length());
        }
        m as u32
    }

    /// Splits the form as  this = div * q + r  using floor division of every
    /// coefficient and of the constant, as SumPair::computeQR does. Returns
    /// (q, r).
    pub fn computeQR(&self, div: &Integer) -> (DioLinearForm<Integer>, DioLinearForm<Integer>) {
        let mut q = Integer::default();
        let mut r = Integer::default();
        Integer::floorQR(&mut q, &mut r, &self.d_constant, div);
        let mut qf = DioLinearForm::new(&q);
        let mut rf = DioLinearForm::new(&r);
        for t in &self.d_terms {
            Integer::floorQR(&mut q, &mut r, &t.1, div);
            // Terms are visited in id order, so both results stay sorted.
            if !q.isZero() {
                qf.d_terms.push((t.0, q.clone()));
            }
            if !r.isZero() {
                rf.d_terms.push((t.0, r.clone()));
            }
        }
        (qf, rf)
    }
}
