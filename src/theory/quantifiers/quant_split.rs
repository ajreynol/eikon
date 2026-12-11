//! Port of src/theory/quantifiers/quant_split.{h,cpp}.
//!
//! Dynamic quantifier splitting. Only the static term computation `split` is
//! ported; module ownership, scheduling, inference and proof generation wait
//! for the quantifier solver infrastructure.

use crate::expr::bound_var_id::BoundVarId;
use crate::expr::bound_var_manager::BoundVarManager;
use crate::expr::node::Node;
use crate::expr::node_manager::NodeManager;
use crate::theory::datatypes::utils;
use crate::{Assert, Kind};

pub struct QuantDSplit;

impl QuantDSplit {
    /// Split the index^th variable of q over the constructors of its datatype.
    pub fn split(nm: &NodeManager, q: &Node, index: usize) -> Node {
        let bvs: Vec<Node> = q[0]
            .begin()
            .enumerate()
            .filter(|(i, _)| *i != index)
            .map(|(_, v)| Node::from(v))
            .collect();
        let svar = &q[0][index];
        let tn = svar.getType(None);
        Assert!(tn.isDatatype());
        let mut cons = Vec::new();
        let dt = tn.getDType();
        let bvm = nm.getBoundVarManager();
        let mut varCount = 0;
        for j in 0..dt.getNumConstructors() {
            let mut vars = Vec::new();
            let dtjtn = dt.index(j).getInstantiatedConstructorType(&tn);
            Assert!(dtjtn.getNumChildren() == dt.index(j).getNumArgs() + 1);
            for k in 0..dt.index(j).getNumArgs() {
                let tns = dtjtn.index(k);
                let cacheVal =
                    BoundVarManager::getCacheValue_pair_index(&q[1], &q[0][index], varCount);
                varCount += 1;
                let v = bvm.mkBoundVar(BoundVarId::QUANT_DT_SPLIT, &cacheVal, &tns);
                vars.push(v);
            }
            let mut bvs_cmb = bvs.clone();
            bvs_cmb.extend(vars.iter().cloned());
            let c = utils::mkApplyCons(&tn, &dt, j, &vars);
            let mut body = q[1].substitute(svar, &c, None);
            if !bvs_cmb.is_empty() {
                let bvl = nm.mkNode(Kind::BOUND_VAR_LIST, &bvs_cmb);
                let mut children = vec![bvl, body];
                if q.getNumChildren() == 3 {
                    children.push(q[2].substitute(svar, &c, None));
                }
                body = nm.mkNode(Kind::FORALL, children);
            }
            cons.push(body);
        }
        nm.mkAnd(&cons)
    }
}
