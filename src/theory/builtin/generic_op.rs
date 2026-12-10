//! Port of src/theory/builtin/generic_op.{h,cpp}.
//!
//! Generic operator.
//!
//! eikon: `isNumeralIndexedOperatorKind` lists only the kinds safe mode keeps
//! (not `IAND`, the floating-point conversions, the relation operators or
//! the bag tables; docs/porting.md, "Safe mode decides the scope").
//! Their cases in the operator/index conversions are omitted too.

use crate::base::ostream::{StreamOut, ostream};
use crate::expr::dtype::DType;
use crate::expr::kind::{Kind, KindHashFunction};
use crate::expr::metakind::metakind::getMinArityForKind;
use crate::expr::node::Node;
use crate::expr::node_manager::NodeManager;
use crate::theory::evaluator::Evaluator;
use crate::util::bitvector::*;
use crate::util::divisible::Divisible;
use crate::util::integer::Integer;
use crate::util::rational::Rational;
use crate::util::regexp::{RegExpLoop, RegExpRepeat};
use crate::{Assert, Unhandled, stream};

/// The payload for abstract types, which carries a kind specifying the kind
/// of type this abstract type abstracts.
///
/// `operator==` compares the kinds.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct GenericOp {
    /// The kind of indexed operator this operator represents
    d_kind: Kind,
}

impl GenericOp {
    pub fn new(k: Kind) -> GenericOp {
        GenericOp { d_kind: k }
    }

    /// Return the kind of indexed operator this operator represents
    pub fn getKind(&self) -> Kind {
        self.d_kind
    }

    /// Is k a kind that is an indexed operator?
    pub fn isIndexedOperatorKind(k: Kind) -> bool {
        Self::isNumeralIndexedOperatorKind(k) || k == Kind::APPLY_UPDATER || k == Kind::APPLY_TESTER
    }

    /// Is k a kind that is an indexed operator?
    pub fn isNumeralIndexedOperatorKind(k: Kind) -> bool {
        k == Kind::DIVISIBLE
            || k == Kind::REGEXP_LOOP
            || k == Kind::REGEXP_REPEAT
            || k == Kind::BITVECTOR_EXTRACT
            || k == Kind::BITVECTOR_REPEAT
            || k == Kind::BITVECTOR_ZERO_EXTEND
            || k == Kind::BITVECTOR_SIGN_EXTEND
            || k == Kind::BITVECTOR_ROTATE_LEFT
            || k == Kind::BITVECTOR_ROTATE_RIGHT
            || k == Kind::INT_TO_BITVECTOR
            || k == Kind::BITVECTOR_BIT
    }

    /// Recover the indices represented by a concrete operator.
    pub fn getIndicesForOperator(k: Kind, n: &Node) -> Vec<Node> {
        let nm = n.getNodeManager();
        let mut indices = Vec::new();
        match k {
            Kind::DIVISIBLE => {
                indices.push(nm.mkConstInt(&Rational::from(n.getConst::<Divisible>().k.clone())))
            }
            Kind::REGEXP_REPEAT => indices
                .push(nm.mkConstInt(&Rational::from(n.getConst::<RegExpRepeat>().d_repeatAmount))),
            Kind::REGEXP_LOOP => {
                let op = n.getConst::<RegExpLoop>();
                indices.push(nm.mkConstInt(&Rational::from(op.d_loopMinOcc)));
                indices.push(nm.mkConstInt(&Rational::from(op.d_loopMaxOcc)));
            }
            Kind::BITVECTOR_EXTRACT => {
                let p = n.getConst::<BitVectorExtract>();
                indices.push(nm.mkConstInt(&Rational::from(p.d_high)));
                indices.push(nm.mkConstInt(&Rational::from(p.d_low)));
            }
            Kind::BITVECTOR_REPEAT => indices.push(nm.mkConstInt(&Rational::from(
                n.getConst::<BitVectorRepeat>().d_repeatAmount,
            ))),
            Kind::BITVECTOR_ZERO_EXTEND => indices.push(nm.mkConstInt(&Rational::from(
                n.getConst::<BitVectorZeroExtend>().d_zeroExtendAmount,
            ))),
            Kind::BITVECTOR_SIGN_EXTEND => indices.push(nm.mkConstInt(&Rational::from(
                n.getConst::<BitVectorSignExtend>().d_signExtendAmount,
            ))),
            Kind::BITVECTOR_ROTATE_LEFT => indices.push(nm.mkConstInt(&Rational::from(
                n.getConst::<BitVectorRotateLeft>().d_rotateLeftAmount,
            ))),
            Kind::BITVECTOR_ROTATE_RIGHT => indices.push(nm.mkConstInt(&Rational::from(
                n.getConst::<BitVectorRotateRight>().d_rotateRightAmount,
            ))),
            Kind::BITVECTOR_BIT => indices
                .push(nm.mkConstInt(&Rational::from(n.getConst::<BitVectorBit>().d_bitIndex))),
            Kind::INT_TO_BITVECTOR => {
                indices.push(nm.mkConstInt(&Rational::from(n.getConst::<IntToBitVector>().d_size)))
            }
            Kind::APPLY_TESTER => {
                let index = DType::indexOf(n);
                let dt = DType::datatypeOf(n);
                indices.push(dt.index(index).getConstructor());
            }
            Kind::APPLY_UPDATER => {
                let index = DType::indexOf(n);
                let dt = DType::datatypeOf(n);
                let cindex = DType::cindexOf(n);
                indices.push(dt.index(cindex).index(index).getSelector());
            }
            _ => Unhandled!("GenericOp::getOperatorIndices: unhandled kind {:?}", k),
        }
        indices
    }

    /// Construct an operator from constant or trivially evaluatable indices.
    pub fn getOperatorForIndices(nm: &NodeManager, k: Kind, indices: &[Node]) -> Node {
        Assert!(Self::isIndexedOperatorKind(k));
        if Self::isNumeralIndexedOperatorKind(k) {
            let mut numerals = Vec::new();
            if !convertToNumeralList(indices, &mut numerals) {
                return Node::null();
            }
            match k {
                Kind::DIVISIBLE => {
                    Assert!(numerals.len() == 1);
                    nm.mkConst(&Divisible::new(&Integer::from(numerals[0])))
                }
                Kind::REGEXP_REPEAT => {
                    Assert!(numerals.len() == 1);
                    nm.mkConst(&RegExpRepeat::new(numerals[0]))
                }
                Kind::REGEXP_LOOP => {
                    Assert!(numerals.len() == 2);
                    nm.mkConst(&RegExpLoop::new(numerals[0], numerals[1]))
                }
                Kind::BITVECTOR_EXTRACT => {
                    Assert!(numerals.len() == 2);
                    nm.mkConst(&BitVectorExtract::new(numerals[0], numerals[1]))
                }
                Kind::BITVECTOR_REPEAT => {
                    Assert!(numerals.len() == 1);
                    nm.mkConst(&BitVectorRepeat::new(numerals[0]))
                }
                Kind::BITVECTOR_ZERO_EXTEND => {
                    Assert!(numerals.len() == 1);
                    nm.mkConst(&BitVectorZeroExtend::new(numerals[0]))
                }
                Kind::BITVECTOR_SIGN_EXTEND => {
                    Assert!(numerals.len() == 1);
                    nm.mkConst(&BitVectorSignExtend::new(numerals[0]))
                }
                Kind::BITVECTOR_ROTATE_LEFT => {
                    Assert!(numerals.len() == 1);
                    nm.mkConst(&BitVectorRotateLeft::new(numerals[0]))
                }
                Kind::BITVECTOR_ROTATE_RIGHT => {
                    Assert!(numerals.len() == 1);
                    nm.mkConst(&BitVectorRotateRight::new(numerals[0]))
                }
                Kind::BITVECTOR_BIT => {
                    Assert!(numerals.len() == 1);
                    nm.mkConst(&BitVectorBit::new(numerals[0]))
                }
                Kind::INT_TO_BITVECTOR => {
                    Assert!(numerals.len() == 1);
                    nm.mkConst(&IntToBitVector::new(numerals[0]))
                }
                _ => Unhandled!("GenericOp::getOperatorForIndices: unhandled kind {:?}", k),
            }
        } else {
            match k {
                Kind::APPLY_TESTER => {
                    Assert!(indices.len() == 1);
                    let index = DType::indexOf(&indices[0]);
                    let dt = DType::datatypeOf(&indices[0]);
                    dt.index(index).getTester()
                }
                Kind::APPLY_UPDATER => {
                    Assert!(indices.len() == 1);
                    let index = DType::indexOf(&indices[0]);
                    let dt = DType::datatypeOf(&indices[0]);
                    let cindex = DType::cindexOf(&indices[0]);
                    dt.index(cindex).index(index).getUpdater()
                }
                _ => Unhandled!("GenericOp::getOperatorForIndices: unhandled kind {:?}", k),
            }
        }
    }

    /// Get the concrete application, or the original for invalid indices/types.
    pub fn getConcreteApp(app: &Node) -> Node {
        Assert!(app.getKind() == Kind::APPLY_INDEXED_SYMBOLIC);
        let okind = app.getOperator().getConst::<GenericOp>().getKind();
        let nargs = getMinArityForKind(okind) as usize;
        let indices: Vec<Node> = app
            .into_iter()
            .take(app.getNumChildren() - nargs)
            .map(Node::from)
            .collect();
        let nm = app.getNodeManager();
        let op = Self::getOperatorForIndices(&nm, okind, &indices);
        if op.isNull() {
            return app.clone();
        }
        let mut args = vec![op];
        args.extend(
            app.into_iter()
                .skip(app.getNumChildren() - nargs)
                .map(Node::from),
        );
        let ret = nm.mkNode(okind, args);
        if ret.getTypeOrNull(Some(true)).isNull() {
            return app.clone();
        }
        ret
    }
}

/// Convert constant integer terms to unsigned integers, evaluating when needed.
pub fn convertToNumeralList(indices: &[Node], numerals: &mut Vec<u32>) -> bool {
    for i in indices {
        let mut n = i.clone();
        if n.getKind() != Kind::CONST_INTEGER {
            n = Evaluator::new(None, None).eval(&n, &[], &[], None);
            if n.isNull() || n.getKind() != Kind::CONST_INTEGER {
                return false;
            }
        }
        let ii = n.getConst::<Rational>().getNumerator();
        if !ii.fitsUnsignedInt() {
            return false;
        }
        numerals.push(ii.toUnsignedInt());
    }
    true
}

/// `std::ostream& operator<<(std::ostream& out, const GenericOp& op)`
impl StreamOut for GenericOp {
    fn stream_out(&self, out: &mut dyn ostream) {
        stream!(out, "(GenericOp ", self.getKind(), ')');
    }
}

/// Hash function for the GenericOp objects.
pub struct GenericOpHashFunction;

impl GenericOpHashFunction {
    pub fn hash(op: &GenericOp) -> usize {
        KindHashFunction::hash(&op.getKind())
    }
}
