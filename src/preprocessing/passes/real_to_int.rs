//! Port of src/preprocessing/passes/real_to_int.{h,cpp}.
//!
//! The RealToInt preprocessing pass.
//!
//! Converts real operations into integer operations.
//!
//! Trace output is omitted, as in the safe build.

use std::collections::BTreeMap;
use std::rc::Rc;

use crate::context::cdhashmap::CDHashMap;
use crate::expr::metakind::metakind;
use crate::expr::node::TypeCheckingExceptionPrivate;
use crate::expr::skolem_manager::SkolemManager;
use crate::preprocessing::assertion_pipeline::AssertionPipeline;
use crate::preprocessing::preprocessing_pass::{
    PreprocessingPass, PreprocessingPass_data, PreprocessingPassResult,
};
use crate::preprocessing::preprocessing_pass_context::PreprocessingPassContext;
use crate::proof::trust_id::TrustId;
use crate::theory::arith::arith_msum::ArithMSum;
use crate::{Assert, Kind, Node, Rational, TNode, throw};

type NodeMap = CDHashMap<Node, Node>;

pub struct RealToInt {
    base: PreprocessingPass_data,
    /// Cache for the above method
    d_cache: NodeMap,
}

impl RealToInt {
    pub fn new(preprocContext: &Rc<PreprocessingPassContext>) -> Self {
        let base = PreprocessingPass_data::new(preprocContext, "real-to-int");
        let d_cache = NodeMap::new(&base.base.userContext());
        Self { base, d_cache }
    }

    fn realToIntInternal(&self, n: &Node, cache: &NodeMap, var_eq: &mut Vec<Node>) -> Node {
        if let Some(find) = cache.find(n) {
            return find.get().clone();
        }
        let nm = self.base.base.nodeManager();
        let mut ret = n.clone();
        if n.getKind() == Kind::TO_REAL {
            // Terms (to_real t) may occur, e.g. when a real variable x was
            // eliminated in a previous call to this pass, and the
            // substitution x -> (to_real k) is applied to a new assertion. We
            // translate these to the translation of t, if it is an integer.
            let nc = self.realToIntInternal(&Node::from(&n[0]), cache, var_eq);
            if nc.getType(None).isInteger() {
                ret = nc;
            } else if nc != n[0] {
                ret = nm.mkNode(Kind::TO_REAL, &[nc]);
            }
        } else if n.getNumChildren() > 0 {
            if (n.getKind() == Kind::EQUAL && n[0].getType(None).isReal())
                || n.getKind() == Kind::GEQ
                || n.getKind() == Kind::LT
                || n.getKind() == Kind::GT
                || n.getKind() == Kind::LEQ
            {
                ret = self.base.base.rewrite(&TNode::from(n));
                if !ret.isConst() {
                    let ret_lit = if ret.getKind() == Kind::NOT {
                        Node::from(&ret[0])
                    } else {
                        ret.clone()
                    };
                    let ret_pol = ret.getKind() != Kind::NOT;
                    let mut msum: BTreeMap<Node, Node> = BTreeMap::new();
                    if ArithMSum::getMonomialSumLit(&ret_lit, &mut msum) {
                        // get common coefficient
                        let mut coeffs: Vec<Node> = Vec::new();
                        for c in msum.values() {
                            if !c.isNull() {
                                Assert!(c.isConst());
                                coeffs.push(nm.mkConstInt(&Rational::from(
                                    c.getConst::<Rational>().getDenominator(),
                                )));
                            }
                        }
                        let cc = if coeffs.is_empty() {
                            Node::null()
                        } else if coeffs.len() == 1 {
                            coeffs[0].clone()
                        } else {
                            self.base
                                .base
                                .rewrite(&TNode::from(&nm.mkNode(Kind::MULT, &coeffs)))
                        };
                        let mut sum: Vec<Node> = Vec::new();
                        for (v, c) in &msum {
                            let mut c = c.clone();
                            if c.isNull() {
                                c = if cc.isNull() {
                                    nm.mkConstInt(&Rational::from(1))
                                } else {
                                    cc.clone()
                                };
                            } else if !cc.isNull() {
                                let r = c.getConst::<Rational>().clone()
                                    * cc.getConst::<Rational>().clone();
                                c = nm.mkConstInt(&r);
                            }
                            Assert!(c.getType(None).isInteger());
                            if v.isNull() {
                                sum.push(c);
                            } else {
                                let vv = self.realToIntInternal(v, cache, var_eq);
                                if vv.getType(None).isInteger() {
                                    sum.push(nm.mkNode(Kind::MULT, (&c, &vv)));
                                } else {
                                    throw!(TypeCheckingExceptionPrivate::new(
                                        &TNode::from(v),
                                        format!("Cannot translate to Int: {}", v.toString())
                                    ));
                                }
                            }
                        }
                        let sumt = if sum.is_empty() {
                            nm.mkConstInt(&Rational::from(0))
                        } else if sum.len() == 1 {
                            sum[0].clone()
                        } else {
                            nm.mkNode(Kind::ADD, &sum)
                        };
                        ret = nm.mkNode(
                            ret_lit.getKind(),
                            (&sumt, &nm.mkConstInt(&Rational::from(0))),
                        );
                        if !ret_pol {
                            ret = ret.negate();
                        }
                    }
                }
            } else {
                let mut childChanged = false;
                let mut children: Vec<Node> = Vec::new();
                let k = n.getKind();
                let mut preserveTypes = true;
                // We change Real equalities to Int equalities, we handle other
                // kinds here as well.
                if k == Kind::EQUAL
                    || k == Kind::MULT
                    || k == Kind::NONLINEAR_MULT
                    || k == Kind::ADD
                    || k == Kind::SUB
                    || k == Kind::NEG
                {
                    preserveTypes = false;
                }
                for i in 0..n.getNumChildren() {
                    let ni = Node::from(&n[i]);
                    let mut nc = self.realToIntInternal(&ni, cache, var_eq);
                    // must preserve types if we don't belong to arithmetic,
                    // cast back
                    if preserveTypes
                        && !ni.getType(None).isInteger()
                        && nc.getType(None).isInteger()
                    {
                        nc = nm.mkNode(Kind::TO_REAL, &nc);
                    }
                    childChanged = childChanged || nc != ni;
                    children.push(nc);
                }
                if childChanged {
                    if n.getMetaKind() == metakind::PARAMETERIZED {
                        children.insert(0, n.getOperator());
                    }
                    ret = nm.mkNode(k, &children);
                }
            }
        } else {
            let tn = n.getType(None);
            if tn.isReal() {
                if n.getKind() == Kind::BOUND_VARIABLE {
                    // cannot change the type of quantified variables, since
                    // this leads to incompleteness.
                    throw!(TypeCheckingExceptionPrivate::new(
                        &TNode::from(n),
                        format!("Cannot translate bound variable to Int: {}", n.toString())
                    ));
                } else if n.isVar() {
                    let toIntN = nm.mkNode(Kind::TO_INTEGER, n);
                    ret = SkolemManager::mkPurifySkolem(&toIntN);
                    let retToReal = nm.mkNode(Kind::TO_REAL, &ret);
                    var_eq.push(n.eqNode(&retToReal));
                    // add the substitution to the preprocessing context,
                    // which ensures the model for n is correct, as well as
                    // substituting it in the input assertions when
                    // necessary. The model value for the Real variable n we
                    // are eliminating is (to_real k), where k is the Int
                    // skolem whose unpurified form is (to_int n).
                    self.base
                        .preprocContext()
                        .addSubstitution(n, &retToReal, None);
                }
            }
        }
        cache.insert(n, &ret);
        ret
    }
}

impl PreprocessingPass for RealToInt {
    fn PreprocessingPass_data(&self) -> &PreprocessingPass_data {
        &self.base
    }

    fn applyInternal(
        &self,
        assertionsToPreprocess: &mut AssertionPipeline,
    ) -> PreprocessingPassResult {
        let mut var_eq: Vec<Node> = Vec::new();
        for i in 0..assertionsToPreprocess.size() {
            let a = assertionsToPreprocess[i].clone();
            let ac = self.realToIntInternal(&a, &self.d_cache, &mut var_eq);
            if ac != a {
                // this pass is refutation unsound, "unsat" will be "unknown"
                assertionsToPreprocess.markRefutationUnsound();
                assertionsToPreprocess.replace(i, &ac, None, Some(TrustId::PREPROCESS_REAL_TO_INT));
                assertionsToPreprocess.ensureRewritten(i);
                if assertionsToPreprocess.isInConflict() {
                    return PreprocessingPassResult::CONFLICT;
                }
            }
        }
        PreprocessingPassResult::NO_CONFLICT
    }
}
