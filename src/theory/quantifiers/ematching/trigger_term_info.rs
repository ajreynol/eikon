//! Port of src/theory/quantifiers/ematching/trigger_term_info.{h,cpp}.
//!
//! Trigger term info class.
//!
//! eikon: `SEP_PTO` is not an atomic trigger kind, as safe mode excludes
//! separation logic and eikon has no such kind (docs/porting.md, "Safe mode
//! decides the scope"). `isUsableRelationTrigger` with the outputs is
//! `isUsableRelationTrigger_out`.

use crate::expr::kind::Kind;
use crate::expr::node::Node;
use crate::theory::quantifiers::term_util::TermUtil;

/// Information about a node used in a trigger.
/// This information includes:
/// 1. the free variables of the node, and
/// 2. information about which terms are useful for matching.
///
/// As an example, consider the trigger
///   { f( x ), g( y ), P( y, z ) }
/// for quantified formula
///   forall xy. ( f( x ) != b => ( P( x, g( y ) ) V P( y, z ) ) )
/// Notice that it is only useful to match f( x ) to f-applications not in the
/// equivalence class of b, and P( y, z ) to P-applications not in the
/// equivalence class of true, as such instances will always be entailed by
/// the ground equalities and disequalities the current context. Entailed
/// instances are typically not helpful, and are discarded in
/// Instantiate::addInstantiation(...) unless the option --no-inst-no-entail
/// is enabled. For more details, see page 10 of "Congruence Closure with Free
/// Variables", Barbosa et al., TACAS 2017.
/// This example is referenced for each of the functions below.
#[derive(Clone, Default)]
pub struct TriggerTermInfo {
    /// The free variables in the node
    /// In the trigger term info for f( x ) in the above example, d_fv = { x }
    /// In the trigger term info for g( y ) in the above example, d_fv = { y }
    /// In the trigger term info for P( y, z ) in the above example,
    /// d_fv = { y, z }
    pub d_fv: Vec<Node>,
    /// Required polarity:  1 for equality, -1 for disequality, 0 for none
    /// In the trigger term info for f( x ) in the above example, d_reqPol = -1
    /// In the trigger term info for g( y ) in the above example, d_reqPol = 0
    /// In the trigger term info for P( y, z ) in the above example,
    /// d_reqPol = 1
    pub d_reqPol: i32,
    /// Required polarity equal term
    /// If d_reqPolEq is not null,
    ///   if d_reqPol = 1, then this trigger term must be matched to terms in
    ///                    the equivalence class of d_reqPolEq,
    ///   if d_reqPol = -1, then this trigger term must be matched to terms
    ///                    *not* in the equivalence class of d_reqPolEq.
    /// This information is typically chosen by analyzing the entailed
    /// equalities and disequalities of quantified formulas.
    /// In the trigger term info for f( x ) in the above example,
    ///   d_reqPolEq = b
    /// In the trigger term info for g( y ) in the above example,
    ///   d_reqPolEq = Node::null()
    /// In the trigger term info for P( y, z ) in the above example,
    ///   d_reqPolEq = false
    pub d_reqPolEq: Node,
    /// the weight of the trigger (see getTriggerWeight).
    pub d_weight: i32,
}

impl TriggerTermInfo {
    pub fn new() -> Self {
        Self::default()
    }

    /// Initialize this information class (can be called more than once).
    /// q is the quantified formula that n is a trigger term for
    /// n is the trigger term
    /// reqPol/reqPolEq are described above
    pub fn init(&mut self, q: &Node, n: &Node, reqPol: Option<i32>, reqPolEq: Option<&Node>) {
        let reqPol = reqPol.unwrap_or(0);
        if self.d_fv.is_empty() {
            TermUtil::computeInstConstContainsForQuant(q, n, &mut self.d_fv);
        }
        if self.d_reqPol == 0 {
            self.d_reqPol = reqPol;
            self.d_reqPolEq = reqPolEq.cloned().unwrap_or_else(Node::null);
        }
        // else: determined a ground (dis)equality must hold or else q is a
        // tautology?
        self.d_weight = Self::getTriggerWeight(n);
    }

    /// is n an atomic trigger?
    /// An atomic trigger is one whose kind is an atomic trigger kind.
    pub fn isAtomicTrigger(n: &Node) -> bool {
        Self::isAtomicTriggerKind(n.getKind())
    }

    /// Is k an atomic trigger kind?
    /// An atomic trigger kind is one for which term indexing/matching is
    /// possible.
    pub fn isAtomicTriggerKind(k: Kind) -> bool {
        k == Kind::APPLY_UF
            || k == Kind::SELECT
            || k == Kind::STORE
            || k == Kind::APPLY_CONSTRUCTOR
            || k == Kind::APPLY_SELECTOR
            || k == Kind::APPLY_TESTER
            || k == Kind::SET_UNION
            || k == Kind::SET_INTER
            || k == Kind::SET_SUBSET
            || k == Kind::SET_MINUS
            || k == Kind::SET_MEMBER
            || k == Kind::SET_SINGLETON
            || k == Kind::BITVECTOR_UBV_TO_INT
            || k == Kind::INT_TO_BITVECTOR
            || k == Kind::HO_APPLY
            || k == Kind::STRING_LENGTH
            || k == Kind::SEQ_NTH
    }

    /// is n a relational trigger, e.g. like x >= a ?
    pub fn isRelationalTrigger(n: &Node) -> bool {
        Self::isRelationalTriggerKind(n.getKind())
    }

    /// Is k a relational trigger kind?
    pub fn isRelationalTriggerKind(k: Kind) -> bool {
        k == Kind::EQUAL || k == Kind::GEQ
    }

    /// Is n a usable relational trigger, which is true if
    /// RelationalMatchGenerator can process n.
    pub fn isUsableRelationTrigger(n: &Node) -> bool {
        let mut hasPol = false;
        let mut pol = false;
        let mut lit = Node::null();
        Self::isUsableRelationTrigger_out(n, &mut hasPol, &mut pol, &mut lit)
    }

    /// Same as above, but lit / hasPol / pol are updated to the required
    /// constructor arguments for RelationalMatchGenerator.
    pub fn isUsableRelationTrigger_out(
        n: &Node,
        hasPol: &mut bool,
        pol: &mut bool,
        lit: &mut Node,
    ) -> bool {
        // relational triggers (not) (= (~ x t) true|false), where ~ in
        // { =, >= }.
        *hasPol = false;
        *pol = n.getKind() != Kind::NOT;
        *lit = if *pol { n.clone() } else { Node::from(&n[0]) };
        if lit.getKind() == Kind::EQUAL && lit[1].getType(None).isBoolean() && lit[1].isConst() {
            *hasPol = true;
            *pol = if *lit[1].getConst::<bool>() {
                *pol
            } else {
                !*pol
            };
            *lit = Node::from(&lit[0]);
        }
        // is it a relational trigger?
        if (lit.getKind() == Kind::EQUAL && lit[0].getType(None).isRealOrInt())
            || lit.getKind() == Kind::GEQ
        {
            // if one side of the relation is a variable and the other side is
            // a ground term, we can treat this using the relational match
            // generator
            for i in 0..2 {
                if lit[i].getKind() == Kind::INST_CONSTANT
                    && !TermUtil::hasInstConstAttr(&Node::from(&lit[1 - i]))
                {
                    return true;
                }
            }
        }
        false
    }

    /// is n a simple trigger (see inst_match_generator.h)?
    pub fn isSimpleTrigger(n: &Node) -> bool {
        let mut t = if n.getKind() == Kind::NOT {
            Node::from(&n[0])
        } else {
            n.clone()
        };
        if t.getKind() == Kind::EQUAL && !TermUtil::hasInstConstAttr(&Node::from(&t[1])) {
            t = Node::from(&t[0]);
        }
        if !Self::isAtomicTrigger(&t) {
            return false;
        }
        for tc in &*t {
            if tc.getKind() != Kind::INST_CONSTANT && TermUtil::hasInstConstAttr(&Node::from(tc)) {
                return false;
            }
        }
        !(t.getKind() == Kind::HO_APPLY && t[0].getKind() == Kind::INST_CONSTANT)
    }

    /// get trigger weight
    /// Intutively, this function classifies how difficult it is to handle the
    /// trigger term n, where the smaller the value, the easier.
    /// Returns 0 for triggers that are APPLY_UF terms.
    /// Returns 1 for other triggers whose kind is atomic, or are usable
    /// relational triggers.
    /// Returns 2 otherwise.
    pub fn getTriggerWeight(n: &Node) -> i32 {
        if n.getKind() == Kind::APPLY_UF {
            return 0;
        }
        if Self::isAtomicTrigger(n) || Self::isUsableRelationTrigger(n) {
            return 1;
        }
        2
    }
}
