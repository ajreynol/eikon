//! Port of src/decision/justify_cache.{h,cpp}.

use std::rc::{Rc, Weak};

use crate::context::cdinsert_hashmap::CDInsertHashMap;
use crate::context::context::Context;
use crate::expr::node_algorithm::isTheoryAtom;
use crate::prop::cnf_stream::CnfStream;
use crate::prop::sat_solver::SatSolver;
use crate::prop::sat_solver_types::{SAT_VALUE_UNKNOWN, SatValue};
use crate::{Kind, Node, TNode};

/// Cache justified values at the current SAT level. A compound formula's
/// Tseitin assignment is separate from justification of its structure.
pub struct JustifyCache {
    d_justified: CDInsertHashMap<Node, SatValue>,
    d_satSolver: Weak<dyn SatSolver>,
    d_cnfStream: Weak<CnfStream>,
}

impl JustifyCache {
    pub fn new(c: &Context, ss: &Rc<dyn SatSolver>, cs: &Rc<CnfStream>) -> Self {
        Self {
            d_justified: CDInsertHashMap::new(c),
            d_satSolver: Rc::downgrade(ss),
            d_cnfStream: Rc::downgrade(cs),
        }
    }

    pub fn lookupValue(&self, n: &TNode) -> SatValue {
        let negated = n.getKind() == Kind::NOT;
        let atom = if negated { &n[0] } else { n };
        let key = Node::from(atom);
        if let Some(v) = self.d_justified.find(&key) {
            return if negated { !*v } else { *v };
        }
        if isTheoryAtom(atom) {
            let nsl = self.cnfStream().getLiteral(atom);
            let val = self
                .d_satSolver
                .upgrade()
                .expect("SAT solver must outlive its justification cache")
                .value(nsl);
            if val != SAT_VALUE_UNKNOWN {
                self.d_justified.insert(&key, &val);
                return if negated { !val } else { val };
            }
        }
        SAT_VALUE_UNKNOWN
    }

    pub fn hasValue(&self, n: &TNode) -> bool {
        self.d_justified.contains(&Node::from(n))
    }

    pub fn setValue(&self, n: &Node, value: SatValue) {
        self.d_justified.insert(n, &value);
    }

    pub(super) fn cnfStream(&self) -> Rc<CnfStream> {
        self.d_cnfStream
            .upgrade()
            .expect("CNF stream must outlive its justification cache")
    }
}
