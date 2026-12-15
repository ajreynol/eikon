//! Port of src/theory/arith/bound_inference.{h,cpp}: extract bounds on
//! arithmetic terms from theory atoms.
//!
//! BoundInference is made on the stack by its users, so its methods take
//! `&mut self` where cvc5's are not const. The overload `get()`, which
//! returns all bounds, is `get_all`.
//!
//! Left out: the printing of `Bounds` and of `BoundInference`, which only
//! tracing uses. Trace output is omitted, as in the safe build.

use std::collections::BTreeMap;
use std::rc::Rc;

use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::arith::arith_utilities::mkEquality;
use crate::theory::arith::linear::normal_form::Comparison;
use crate::theory::arith::rewriter::rewrite_atom::normalizeEquality;
use crate::{Assert, DebugUnhandled, Kind, Node, Rational, TNode};

#[derive(Clone)]
pub struct Bounds {
    /// The lower bound value
    pub lower_value: Node,
    /// Whether the lower bound is strict or weak
    pub lower_strict: bool,
    /// The lower bound as constraint
    pub lower_bound: Node,
    /// The origin of the lower bound
    pub lower_origin: Node,
    /// The upper bound value
    pub upper_value: Node,
    /// Whether the upper bound is strict or weak
    pub upper_strict: bool,
    /// The upper bound as constraint
    pub upper_bound: Node,
    /// The origin of the upper bound
    pub upper_origin: Node,
}

impl Default for Bounds {
    fn default() -> Self {
        Self {
            lower_value: Node::null(),
            lower_strict: true,
            lower_bound: Node::null(),
            lower_origin: Node::null(),
            upper_value: Node::null(),
            upper_strict: true,
            upper_bound: Node::null(),
            upper_origin: Node::null(),
        }
    }
}

/// A utility class that extracts direct bounds on arithmetic terms from
/// theory atoms.
pub struct BoundInference {
    base: EnvObj,
    /// The currently strictest bounds for every lhs.
    d_bounds: BTreeMap<Node, Bounds>,
}

impl BoundInference {
    pub fn new(env: &Rc<Env>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_bounds: BTreeMap::new(),
        }
    }

    pub fn reset(&mut self) {
        self.d_bounds.clear();
    }

    /// Get the current interval for lhs. Creates a new (full) interval if
    /// necessary.
    pub fn get_or_add(&mut self, lhs: &Node) -> &mut Bounds {
        self.d_bounds.entry(lhs.clone()).or_default()
    }

    /// Get the current interval for lhs. Returns a full interval if no
    /// interval was derived yet.
    pub fn get(&self, lhs: &Node) -> Bounds {
        match self.d_bounds.get(lhs) {
            None => Bounds::default(),
            Some(b) => b.clone(),
        }
    }

    /// Return the current term bounds as an interval assignment.
    pub fn get_all(&self) -> &BTreeMap<Node, Bounds> {
        &self.d_bounds
    }

    /// Add a new theory atom. Return true if the theory atom induces a new
    /// term bound.
    /// If onlyVariables is true, the left hand side needs to be a single
    /// variable to induce a bound.
    pub fn add(&mut self, n: &Node, onlyVariables: Option<bool>) -> bool {
        let onlyVariables = onlyVariables.unwrap_or(true);
        let mut tmp = self.base.rewrite(&TNode::from(n));
        if tmp.getKind() == Kind::NOT && tmp[0].getKind() == Kind::EQUAL {
            // Disequalities are not used for bound inference. Note we return
            // here, since a disequality cannot necessarily be parsed as a
            // comparison below.
            return false;
        }
        if tmp.getKind() == Kind::EQUAL {
            // Normalize the equality, so that it can be parsed as a
            // comparison below, see rewriter::normalizeEquality.
            tmp = normalizeEquality(&self.base.nodeManager(), &TNode::from(&tmp), None);
        }
        if tmp.getKind() == Kind::CONST_BOOLEAN {
            return false;
        }
        // Parse the node as a comparison
        let comp = Comparison::parseNormalForm(&TNode::from(&tmp));
        let dec = comp.decompose(Some(true));
        if onlyVariables && !dec.0.isVariable() {
            return false;
        }

        let lhs = dec.0.getNode().clone();
        let mut relation = dec.1;
        if relation == Kind::DISTINCT {
            return false;
        }
        let mut bound = dec.2.getNode().clone();
        // has the form  lhs  ~relation~  bound

        if lhs.getType(None).isInteger() {
            let br = bound.getConst::<Rational>().clone();
            let nm = self.base.nodeManager();
            match relation {
                Kind::LEQ => bound = nm.mkConstInt(&Rational::from(br.floor())),
                Kind::LT => {
                    bound = nm.mkConstInt(&Rational::from((&br - &Rational::from(1)).ceiling()));
                    relation = Kind::LEQ;
                }
                Kind::GT => {
                    bound = nm.mkConstInt(&Rational::from((&br + &Rational::from(1)).floor()));
                    relation = Kind::GEQ;
                }
                Kind::GEQ => bound = nm.mkConstInt(&Rational::from(br.ceiling())),
                _ => {
                    // always ensure integer
                    bound = nm.mkConstInt(&br);
                }
            }
        }

        match relation {
            Kind::LEQ => self.update_upper_bound(n, &lhs, &bound, false),
            Kind::LT => self.update_upper_bound(n, &lhs, &bound, true),
            Kind::EQUAL => {
                self.update_lower_bound(n, &lhs, &bound, false);
                self.update_upper_bound(n, &lhs, &bound, false);
            }
            Kind::GT => self.update_lower_bound(n, &lhs, &bound, true),
            Kind::GEQ => self.update_lower_bound(n, &lhs, &bound, false),
            _ => DebugUnhandled!(),
        }
        true
    }

    /// Post-processes a set of nodes and replaces bounds by their origins.
    /// This utility sometimes creates new bounds, either due to tightening
    /// of integer terms or because an equality was derived from two weak
    /// inequalities. While the origins of these new bounds are recorded in
    /// lower_origin and upper_origin, this method can be used to
    /// conveniently replace these new nodes by their origins.
    /// This can be used, for example, when constructing conflicts.
    pub fn replaceByOrigins(&self, nodes: &mut Vec<Node>) {
        let mut toAdd: Vec<Node> = Vec::new();
        for n in nodes.iter_mut() {
            for b in self.d_bounds.values() {
                if *n == b.lower_bound && *n == b.upper_bound {
                    if *n != b.lower_origin && *n != b.upper_origin {
                        *n = b.lower_origin.clone();
                        toAdd.push(b.upper_origin.clone());
                    }
                } else if *n == b.lower_bound {
                    if *n != b.lower_origin {
                        *n = b.lower_origin.clone();
                    }
                } else if *n == b.upper_bound && *n != b.upper_origin {
                    *n = b.upper_origin.clone();
                }
            }
        }
        nodes.extend(toAdd);
    }

    /// Updates the lower bound for the given lhs
    fn update_lower_bound(&mut self, origin: &Node, lhs: &Node, value: &Node, strict: bool) {
        Assert!(value.isConst());
        let nm = self.base.nodeManager();
        let rewrite = |n: &Node| self.base.rewrite(&TNode::from(n));
        // lhs > or >= value because of origin
        let mut b = self.d_bounds.get(lhs).cloned().unwrap_or_default();
        if b.lower_value.isNull()
            || *b.lower_value.getConst::<Rational>() < *value.getConst::<Rational>()
        {
            b.lower_value = value.clone();
            b.lower_strict = strict;

            b.lower_origin = origin.clone();

            if !b.lower_strict && !b.upper_strict && b.lower_value == b.upper_value {
                // If both bounds come from the same origin, then that origin
                // already is (equivalent to) the equality we would construct
                // here. We use it, which avoids constructing an equality of a
                // different form, e.g. one whose sides are cast to real.
                let eq = if b.lower_origin == b.upper_origin {
                    b.lower_origin.clone()
                } else {
                    mkEquality(lhs, value)
                };
                b.lower_bound = rewrite(&eq);
                b.upper_bound = b.lower_bound.clone();
            } else {
                b.lower_bound =
                    rewrite(&nm.mkNode(if strict { Kind::GT } else { Kind::GEQ }, (lhs, value)));
            }
        } else if strict && b.lower_value == *value {
            b.lower_strict = strict;
            b.lower_bound = rewrite(&nm.mkNode(Kind::GT, (lhs, value)));
            b.lower_origin = origin.clone();
        }
        self.d_bounds.insert(lhs.clone(), b);
    }

    /// Updates the upper bound for the given lhs
    fn update_upper_bound(&mut self, origin: &Node, lhs: &Node, value: &Node, strict: bool) {
        let nm = self.base.nodeManager();
        let rewrite = |n: &Node| self.base.rewrite(&TNode::from(n));
        // lhs < or <= value because of origin
        let mut b = self.d_bounds.get(lhs).cloned().unwrap_or_default();
        if b.upper_value.isNull()
            || *b.upper_value.getConst::<Rational>() > *value.getConst::<Rational>()
        {
            b.upper_value = value.clone();
            b.upper_strict = strict;
            b.upper_origin = origin.clone();
            if !b.lower_strict && !b.upper_strict && b.lower_value == b.upper_value {
                // If both bounds come from the same origin, then that origin
                // already is (equivalent to) the equality we would construct
                // here. We use it, which avoids constructing an equality of a
                // different form, e.g. one whose sides are cast to real.
                let eq = if b.lower_origin == b.upper_origin {
                    b.lower_origin.clone()
                } else {
                    mkEquality(lhs, value)
                };
                b.lower_bound = rewrite(&eq);
                b.upper_bound = b.lower_bound.clone();
            } else {
                b.upper_bound =
                    rewrite(&nm.mkNode(if strict { Kind::LT } else { Kind::LEQ }, (lhs, value)));
            }
        } else if strict && b.upper_value == *value {
            b.upper_strict = strict;
            b.upper_bound = rewrite(&nm.mkNode(Kind::LT, (lhs, value)));
            b.upper_origin = origin.clone();
        }
        self.d_bounds.insert(lhs.clone(), b);
    }
}
