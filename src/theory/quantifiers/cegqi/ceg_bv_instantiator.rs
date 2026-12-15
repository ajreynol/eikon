//! Port of src/theory/quantifiers/cegqi/ceg_bv_instantiator.{h,cpp}.
//!
//! Bit-vector instantiator for counterexample-guided instantiation.
//!
//! eikon: an Instantiator and an InstantiatorPreprocess (see
//! instantiator.rs).
//!
//! Safe mode turns `--cegqi-bv` off (docs/porting.md, "BV inversion is
//! restricted"), so the word-level inversion, which this class implements,
//! is left out: `processAssertion` does nothing but under that option, and
//! `processAssertions` tries only the solved forms that it records, so both
//! are the base's; with them go `processLiteral`,
//! `rewriteAssertionForSolvePv`, `rewriteTermForSolvePv`, the inverter
//! `d_inverter` (which the term registry makes only with the option), the
//! utility `d_util` (ceg_bv_instantiator_utils, which only they use), the
//! query `CegInstantiatorBvInverterQuery`, and the solved forms
//! (`d_inst_id_counter`, `d_var_to_inst_id`, `d_inst_id_to_term`,
//! `d_inst_id_to_alit`, `d_var_to_curr_inst_id`), which `reset` only
//! clears. What remains reachable is the projection of literals in
//! `hasProcessAssertion`, which makes terms and draws random numbers whose
//! results `CegInstantiator` substitutes into, the use of model values, and
//! the preprocessing of extracts.
//!
//! Left out, for option values that safe mode never has (both options are
//! expert, and cvc5 never sets them): `--cegqi-bv-ineq` is `eq-boundary`,
//! so the branches for `keep` and `eq-slack`, with `d_alit_to_model_slack`,
//! go; `--cegqi-bv-rm-extract` is on.

use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::rc::Rc;

use crate::Assert;
use crate::AssertEqual;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::smt::env::Env;
use crate::theory::bv::utils;
use crate::theory::quantifiers::cegqi::ceg_instantiator::CegInstantiator;
use crate::theory::quantifiers::cegqi::ceg_utils::{
    CEG_INST_EFFORT_FULL, CegInstEffort, SolvedForm,
};
use crate::theory::quantifiers::cegqi::instantiator::{
    Instantiator, Instantiator_data, InstantiatorPreprocess,
};
use crate::util::bitvector::BitVectorExtract;
use crate::util::hash::HashSet;
use crate::util::random::Random;

/// Bitvector instantiator
///
/// This implements an approach for counterexample-guided instantiation
/// for bit-vector variables based on word-level inversions. For details,
/// see Niemetz et al, "Solving Quantified Bit-Vectors Using Invertibility
/// Conditions", CAV 2018. It is enabled by --cbqi-bv.
///
/// This class contains all necessary information for instantiating a single
/// bit-vector variable of a single quantified formula.
pub struct BvInstantiator {
    base: Instantiator_data,
}

impl BvInstantiator {
    pub fn new(env: &Rc<Env>, tn: &TypeNode) -> Self {
        // The inverter utility d_inverter is global to all BvInstantiator
        // classes.
        // eikon: it is null in safe mode (see the header).
        Self {
            base: Instantiator_data::new(env, tn),
        }
    }

    /// This method takes as input a literal lit, expected to be of kind
    /// EQUAL, BITVECTOR_ULT, or BITVECTOR_SLT, and returns the rewritten form
    /// of lit that we are expected to process. In particular, this method
    /// takes into account the option cegqiBvIneqMode, which determines how
    /// inequalities are processed.
    /// @param ci Pointer to the parent CegInstantiator.
    /// @param lit The literal.
    /// @return the rewritten form of the literal.
    fn processAssertionInternal(&self, ci: &CegInstantiator, lit: &Node) -> Node {
        let nm = lit.getNodeManager();
        let atom = if lit.getKind() == Kind::NOT {
            Node::from(&lit[0])
        } else {
            lit.clone()
        };
        let mut pol = lit.getKind() != Kind::NOT;
        let k = atom.getKind();
        if k != Kind::EQUAL && k != Kind::BITVECTOR_ULT && k != Kind::BITVECTOR_SLT {
            // others are unhandled
            return Node::null();
        } else if !atom[0].getType(None).isBitVector() {
            return Node::null();
        } else if pol && k == Kind::EQUAL {
            // eikon: --cegqi-bv-ineq is eq-boundary (see the header).
            return lit.clone();
        }
        let mut s = Node::from(&atom[0]);
        let mut t = Node::from(&atom[1]);

        let sm = ci.getModelValue(&s);
        let tm = ci.getModelValue(&t);
        // in very rare cases e.g. strings of excessive length, the model value
        // for a term may not be constant, in which case we fail to solve.
        if sm.isNull() || !sm.isConst() || tm.isNull() || !tm.isConst() {
            return Node::null();
        }

        // eikon: --cegqi-bv-ineq is eq-boundary (see the header).
        // turn disequality into an inequality
        // e.g. s != t becomes s < t or t < s
        if k == Kind::EQUAL {
            if Random::getRandom().pickWithProb(0.5) {
                std::mem::swap(&mut s, &mut t);
            }
            pol = true;
        }
        // otherwise, we optimistically solve for the boundary point of an
        // inequality, for example:
        //   for s < t, we solve s+1 = t
        //   for ~( s < t ), we solve s = t
        // notice that this equality does not necessarily hold in the model,
        // and hence the corresponding instantiation strategy is not guaranteed
        // to be monotonic.
        let ret = if !pol {
            s.eqNode(&TNode::from(&t))
        } else {
            let bv_one = utils::mkOne(&nm, utils::getSize(&TNode::from(&s)));
            nm.mkNode(Kind::BITVECTOR_ADD, (&s, &bv_one))
                .eqNode(&TNode::from(&t))
        };
        ret
    }
}

impl Instantiator for BvInstantiator {
    fn Instantiator_data(&self) -> &Instantiator_data {
        &self.base
    }

    // eikon: `reset` only clears the solved forms, which are left out (see
    // the header).

    /// this instantiator processes assertions
    fn hasProcessAssertion(
        &self,
        _ci: &CegInstantiator,
        _sf: &mut SolvedForm,
        _pv: &Node,
        _effort: CegInstEffort,
    ) -> bool {
        true
    }

    /// this instantiator processes bit-vector equalities and inequalities
    ///
    /// Based on the configuration --cbqi-bv-ineq, it may modify the form of
    /// lit based on a projection. For lit (not) s <> t, this may be one of:
    /// - eq-slack: s = t + ( s^M - t^M )
    /// - eq-boundary: s = t + ( s^M > t^M ? 1 : -1 )
    /// - keep: (not) s <> t, i.e. unchanged.
    /// Additionally for eq-boundary, inequalities s != t become s < t or t < s.
    /// This is the method project_* from Figure 3 of Niemetz et al, CAV 2018.
    fn hasProcessAssertion_lit(
        &self,
        ci: &CegInstantiator,
        _sf: &mut SolvedForm,
        _pv: &Node,
        lit: &Node,
        effort: CegInstEffort,
    ) -> Node {
        if effort == CEG_INST_EFFORT_FULL {
            // always use model values at full effort
            return Node::null();
        }
        self.processAssertionInternal(ci, lit)
    }

    // eikon: `processAssertion` and `processAssertions` are the base's in
    // safe mode (see the header).

    /// use model value
    ///
    /// We allow model values if we have not already tried an assertion,
    /// and only at levels below full if cbqiFullEffort is false.
    fn useModelValue(
        &self,
        _ci: &CegInstantiator,
        _sf: &mut SolvedForm,
        _pv: &Node,
        effort: CegInstEffort,
    ) -> bool {
        effort < CEG_INST_EFFORT_FULL
            || self
                .base
                .base
                .options()
                .borrow()
                .quantifiers()
                .cegqiFullEffort
    }

    /// identify
    fn identify(&self) -> String {
        "Bv".to_string()
    }
}

/// sort bv extract interval
///
/// This sorts lists of bitvector extract terms where
/// ((_ extract i1 i2) t) < ((_ extract j1 j2) t)
/// if i1>j1 or i1=j1 and i2>j2.
fn SortBvExtractInterval(i: &Node, j: &Node) -> Ordering {
    Assert!(i.getKind() == Kind::BITVECTOR_EXTRACT);
    Assert!(j.getKind() == Kind::BITVECTOR_EXTRACT);
    let iop = i.getOperator();
    let jop = j.getOperator();
    let ie = iop.getConst::<BitVectorExtract>();
    let je = jop.getConst::<BitVectorExtract>();
    if ie.d_high > je.d_high {
        return Ordering::Less;
    } else if ie.d_high == je.d_high {
        Assert!(ie.d_low != je.d_low);
        if ie.d_low > je.d_low {
            return Ordering::Less;
        }
        if ie.d_low < je.d_low {
            return Ordering::Greater;
        }
        return Ordering::Equal;
    }
    Ordering::Greater
}

/// Bitvector instantiator preprocess
///
/// This class implements preprocess techniques that are helpful for
/// counterexample-guided instantiation, such as introducing variables
/// that refer to disjoint bit-vector extracts.
///
/// eikon: it reads no option but `--cegqi-bv-rm-extract`, which is on (see
/// the header), so it does not keep the options.
pub struct BvInstantiatorPreprocess {}

impl Default for BvInstantiatorPreprocess {
    fn default() -> Self {
        Self::new()
    }
}

impl BvInstantiatorPreprocess {
    pub fn new() -> Self {
        Self {}
    }

    /// collect extracts
    ///
    /// This method collects all extract terms in lem
    /// and stores them in d_extract_map.
    /// visited is the terms we've already visited.
    fn collectExtracts(
        &self,
        lem: &Node,
        extract_map: &mut BTreeMap<Node, Vec<Node>>,
        visited: &mut HashSet<TNode>,
    ) {
        let mut visit: Vec<TNode> = vec![TNode::from(lem)];
        while let Some(cur) = visit.pop() {
            if !visited.contains(&cur) {
                visited.insert(cur.clone());
                if cur.getKind() != Kind::FORALL {
                    if cur.getKind() == Kind::BITVECTOR_EXTRACT
                        && cur[0].getKind() == Kind::INST_CONSTANT
                    {
                        extract_map
                            .entry(Node::from(&cur[0]))
                            .or_default()
                            .push(Node::from(&cur));
                    }

                    for nc in cur.begin() {
                        visit.push(nc.clone());
                    }
                }
            }
        }
    }
}

impl InstantiatorPreprocess for BvInstantiatorPreprocess {
    /// register counterexample lemma
    ///
    /// This method adds to auxLems based on the extract terms that lem
    /// contains when the option --cbqi-bv-rm-extract is enabled. It
    /// introduces a dummy equality so that segments of terms t under
    /// extracts can be solved independently.
    ///
    /// For example, if lem is:
    ///   P[ ((extract 7 4) t), ((extract 3 0) t)]
    ///     then we add:
    ///   t = concat( x74, x30 )
    /// to auxLems, where x74 and x30 are fresh variables of type BV_4, which
    /// are added to ceVars.
    ///
    /// Another example, for:
    ///   P[ ((extract 7 3) t), ((extract 4 0) t)]
    ///     we add:
    ///   t = concat( x75, x44, x30 )
    /// to auxLems where x75, x44 and x30 are fresh variables of type BV_3,
    /// BV_1, and BV_4 respectively, which are added to ceVars.
    ///
    /// Notice we leave the original lem alone. This is done for performance
    /// since the added equalities ensure we are able to construct the proper
    /// solved forms for variables in t and for the intermediate variables
    /// above.
    fn registerCounterexampleLemma(
        &self,
        lem: &Node,
        ceVars: &mut Vec<Node>,
        auxLems: &mut Vec<Node>,
    ) {
        // new variables
        let mut vars: Vec<Node> = Vec::new();
        // new lemmas
        let mut new_lems: Vec<Node> = Vec::new();

        // eikon: --cegqi-bv-rm-extract is on (see the header).
        let nm = lem.getNodeManager();
        // map from terms to bitvector extracts applied to that term
        let mut extract_map: BTreeMap<Node, Vec<Node>> = BTreeMap::new();
        let mut visited: HashSet<TNode> = HashSet::default();
        self.collectExtracts(lem, &mut extract_map, &mut visited);
        for (es_first, curr_vec) in extract_map.iter_mut() {
            // sort based on the extract start position
            curr_vec.sort_by(SortBvExtractInterval);

            let width = es_first.getType(None).getBitVectorSize();

            // list of points b such that:
            //   b>0 and we must start a segment at (b-1)  or  b==0
            let mut boundaries: Vec<u32> = vec![width, 0];

            for c in curr_vec.iter() {
                let cop = c.getOperator();
                let e = cop.getConst::<BitVectorExtract>();
                if !boundaries.contains(&(e.d_high + 1)) {
                    boundaries.push(e.d_high + 1);
                }
                if !boundaries.contains(&e.d_low) {
                    boundaries.push(e.d_low);
                }
            }
            boundaries.sort_by(|a, b| b.cmp(a));

            // make the extract variables
            let mut children: Vec<Node> = Vec::new();
            for i in 1..boundaries.len() {
                Assert!(boundaries[i - 1] > 0);
                let ex = utils::mkExtract(
                    &TNode::from(&*es_first),
                    boundaries[i - 1] - 1,
                    boundaries[i],
                );
                let var = NodeManager::mkDummySkolem("ek", &ex.getType(None), None);
                children.push(var.clone());
                vars.push(var);
            }

            let conc = nm.mkNode(Kind::BITVECTOR_CONCAT, &children);
            AssertEqual!(conc.getType(None), es_first.getType(None));
            let eq_lem = conc.eqNode(&TNode::from(&*es_first));
            new_lems.push(eq_lem);
        }

        if !vars.is_empty() {
            // could try applying subs -> vars here
            // in practice, this led to worse performance

            auxLems.extend(new_lems);
            ceVars.extend(vars);
        }
    }
}
