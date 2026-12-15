//! Port of src/theory/quantifiers/cegqi/ceg_dt_instantiator.{h,cpp}.
//!
//! Datatypes instantiator for counterexample-guided instantiation.
//!
//! eikon: an Instantiator (see instantiator.rs).

use std::rc::Rc;

use crate::expr::dtype::DType;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm as expr;
use crate::expr::type_node::TypeNode;
use crate::smt::env::Env;
use crate::theory::datatypes::theory_datatypes_utils as datatypes_utils;
use crate::theory::quantifiers::cegqi::ceg_instantiator::CegInstantiator;
use crate::theory::quantifiers::cegqi::ceg_utils::{CegInstEffort, SolvedForm, TermProperties};
use crate::theory::quantifiers::cegqi::instantiator::{Instantiator, Instantiator_data};

/// Datatypes Instantiator
///
/// This class implements a selection function for datatypes based on solving
/// for occurrences of variables in subfields of datatypes.
pub struct DtInstantiator {
    base: Instantiator_data,
}

impl DtInstantiator {
    pub fn new(env: &Rc<Env>, tn: &TypeNode) -> Self {
        Self {
            base: Instantiator_data::new(env, tn),
        }
    }

    /// solve datatype
    ///
    /// If this method returns a non-null node ret, then v -> ret is a
    /// solution for v in the equality a = b and ret does not contain v.
    ///
    /// For example, if cons( v, nil ) = cons( 5, nil ), this method returns 5.
    /// For example, if cons( v, nil ) = L, this method returns head( L ).
    /// For example, if cons( v, nil ) = cons( v+1, nil ), this method returns
    /// the null node.
    fn solve_dt(&self, v: &Node, a: &Node, b: &Node, sa: &Node, sb: &Node) -> Node {
        let mut ret = Node::null();
        if !a.isNull() && a == v {
            ret = sb.clone();
        } else if !b.isNull() && b == v {
            ret = sa.clone();
        } else if !a.isNull() && a.getKind() == Kind::APPLY_CONSTRUCTOR {
            if !b.isNull() && b.getKind() == Kind::APPLY_CONSTRUCTOR {
                if a.getOperator() == b.getOperator() {
                    for i in 0..a.getNumChildren() {
                        let s = self.solve_dt(
                            v,
                            &Node::from(&a[i]),
                            &Node::from(&b[i]),
                            &Node::from(&sa[i]),
                            &Node::from(&sb[i]),
                        );
                        if !s.isNull() {
                            return s;
                        }
                    }
                }
            } else {
                let cindex = DType::indexOf(&TNode::from(&a.getOperator()));
                let tn = a.getType(None);
                let dt = tn.getDType();
                let shareSel = self
                    .base
                    .base
                    .options()
                    .borrow()
                    .datatypes()
                    .dtSharedSelectors;
                let val = datatypes_utils::getInstCons(sb, &dt, cindex, shareSel);
                for i in 0..val.getNumChildren() {
                    let s = self.solve_dt(
                        v,
                        &Node::from(&a[i]),
                        &Node::null(),
                        &Node::from(&sa[i]),
                        &Node::from(&val[i]),
                    );
                    if !s.isNull() {
                        return s;
                    }
                }
            }
        } else if !b.isNull() && b.getKind() == Kind::APPLY_CONSTRUCTOR {
            // flip sides
            return self.solve_dt(v, b, a, sb, sa);
        }
        if !ret.isNull() {
            // ensure does not contain v
            if expr::hasSubterm(&TNode::from(&ret), &TNode::from(v), None) {
                ret = Node::null();
            }
        }
        ret
    }
}

impl Instantiator for DtInstantiator {
    fn Instantiator_data(&self) -> &Instantiator_data {
        &self.base
    }

    /// reset
    fn reset(
        &self,
        _ci: &CegInstantiator,
        _sf: &mut SolvedForm,
        _pv: &Node,
        _effort: CegInstEffort,
    ) {
    }

    /// this instantiator implements hasProcessEqualTerm
    fn hasProcessEqualTerm(
        &self,
        _ci: &CegInstantiator,
        _sf: &mut SolvedForm,
        _pv: &Node,
        _effort: CegInstEffort,
    ) -> bool {
        true
    }

    /// process equal terms
    ///
    /// This tries to find an equality eqc[i] = eqc[j] such that pv can be
    /// solved for (via solve_dt). If a solved form for pv can be found in
    /// this way, we add the substitution for pv to sf and recurse.
    fn processEqualTerms(
        &self,
        ci: &CegInstantiator,
        sf: &mut SolvedForm,
        pv: &Node,
        eqc: &[Node],
        _effort: CegInstEffort,
    ) -> bool {
        // look in equivalence class for a constructor
        for n in eqc {
            if n.getKind() == Kind::APPLY_CONSTRUCTOR {
                let dt = self.base.d_type.getDType();
                let cindex = datatypes_utils::indexOf(&n.getOperator());
                // now must solve for selectors applied to pv
                let shareSel = self
                    .base
                    .base
                    .options()
                    .borrow()
                    .datatypes()
                    .dtSharedSelectors;
                let val = datatypes_utils::getInstCons(pv, &dt, cindex, shareSel);
                for c in val.begin() {
                    ci.pushStackVariable(&Node::from(c));
                }
                let mut pv_prop_dt = TermProperties::new();
                if ci.constructInstantiationInc(pv, &val, &mut pv_prop_dt, sf, None) {
                    return true;
                }
                // cleanup
                for _ in 0..dt.index(cindex).getNumArgs() {
                    ci.popStackVariable();
                }
                break;
            }
        }
        false
    }

    /// this instantiator processes equalities
    fn hasProcessEquality(
        &self,
        _ci: &CegInstantiator,
        _sf: &mut SolvedForm,
        _pv: &Node,
        _effort: CegInstEffort,
    ) -> bool {
        true
    }

    /// process equality
    ///
    /// This tries to find a solved form for pv based on the equality
    /// terms[0] = terms[1] via solve_dt. If a solved form for pv can be
    /// found in this way, we add the substitution for pv to sf and recurse.
    fn processEquality(
        &self,
        ci: &CegInstantiator,
        sf: &mut SolvedForm,
        pv: &Node,
        _term_props: &mut Vec<TermProperties>,
        terms: &mut Vec<Node>,
        _effort: CegInstEffort,
    ) -> bool {
        let val = self.solve_dt(pv, &terms[0], &terms[1], &terms[0], &terms[1]);
        if !val.isNull() {
            let mut pv_prop = TermProperties::new();
            if ci.constructInstantiationInc(pv, &val, &mut pv_prop, sf, None) {
                return true;
            }
        }
        false
    }

    /// identify
    fn identify(&self) -> String {
        "Dt".to_string()
    }
}
