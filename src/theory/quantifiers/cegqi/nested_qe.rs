//! Port of src/theory/quantifiers/cegqi/nested_qe.{h,cpp}.
//!
//! Methods for counterexample-guided quantifier instantiation
//! based on nested quantifier elimination.
//!
//! Only the static methods are ported, which the quantifier elimination
//! solver calls (src/smt/quant_elim_solver.rs). The object (its
//! constructor, `process`, `hasProcessed` and the map `d_qnqe`) and
//! `hasNestedQuantification` are reached only from counterexample-guided
//! instantiation under `--cegqi-nested-qe`, which is expert, so safe mode
//! never sets it (docs/porting.md, "Safe mode decides the scope"). The
//! `Trace` statements are not ported.
//!
//! eikon: when the quantifier elimination of a nested quantified formula
//! fails, cvc5's `doQe` returns the formula it made, `(exists x (not B))`,
//! which `doNestedQe` does not recognize as a failure, so it puts the
//! negation of the nested formula in its place; and the failure that
//! `doNestedQe` does recognize returns the input of an existential
//! formula in its negated, universal form. eikon returns the input formula
//! in both cases (docs/cvc5-changes.md, "A failed nested quantifier
//! elimination negates the formula").

use crate::expr::node::Node;
use crate::expr::node_algorithm::{getKindSubterms, hasBoundVar};
use crate::expr::subs::Subs;
use crate::options::options::Options;
use crate::smt::env::Env;
use crate::smt::set_defaults::SetDefaults;
use crate::theory::smt_engine_subsolver::{SubsolverSetupInfo, initializeSubsolver};
use crate::util::hash::HashSet;
use crate::{Assert, Kind};

pub struct NestedQe;

impl NestedQe {
    /// Get nested quantification. Returns true if q has nested quantifiers.
    /// Adds each nested quantifier in the body of q to nqs.
    pub fn getNestedQuantification(q: &Node, nqs: &mut HashSet<Node>) -> bool {
        getKindSubterms(&q[1], Kind::FORALL, true, nqs);
        !nqs.is_empty()
    }

    /// Do nested quantifier elimination. Returns a formula that is equivalent
    /// to q and has no nested quantification. If keepTopLevel is false, then
    /// the returned formula is quantifier-free. Otherwise, it is a quantified
    /// formula with no nested quantification.
    pub fn doNestedQe(env: &Env, q: &Node, keepTopLevel: Option<bool>) -> Node {
        let keepTopLevel = keepTopLevel.unwrap_or(false);
        let nm = env.getNodeManager();
        let qOrig = q.clone();
        let mut q = q.clone();
        let mut inputExists = false;
        if q.getKind() == Kind::EXISTS {
            q = nm.mkNode(Kind::FORALL, (&q[0], &q[1].negate()));
            inputExists = true;
        }
        Assert!(q.getKind() == Kind::FORALL);
        let mut nqs = HashSet::default();
        if !Self::getNestedQuantification(&q, &mut nqs) {
            if keepTopLevel {
                return qOrig;
            }
            // just do ordinary quantifier elimination
            let qqe = Self::doQe(env, &q);
            return qqe;
        }
        // otherwise, skolemize the arguments of this and apply
        let vars: Vec<Node> = q[0].begin().map(Node::from).collect();
        let sk = Subs::default();
        sk.add_vectors(&vars, None);
        // do nested quantifier elimination on each nested quantifier,
        // skolemizing the free variables
        let snqe = Subs::default();
        for nq in &nqs {
            let nqk = sk.apply(nq);
            let nqqe = Self::doNestedQe(env, &nqk, None);
            if nqqe == nqk {
                // failed
                // eikon: cvc5 returns q, which is the negation of qOrig when
                // the input is existential (docs/cvc5-changes.md, "A failed
                // nested quantifier elimination negates the formula").
                return qOrig;
            }
            snqe.add(&nqk, Some(&nqqe));
        }
        // get the result of nested quantifier elimination
        let mut qeBody = sk.apply(&Node::from(&q[1]));
        qeBody = snqe.apply(&qeBody);
        // undo the skolemization
        qeBody = sk.rapply(&qeBody);
        qeBody = env.getRewriter().rewrite(&qeBody);
        // reconstruct the body
        let mut qargs: Vec<Node> = Vec::new();
        qargs.push(Node::from(&q[0]));
        qargs.push(if inputExists { qeBody.negate() } else { qeBody });
        if q.getNumChildren() == 3 {
            qargs.push(Node::from(&q[2]));
        }
        nm.mkNode(
            if inputExists {
                Kind::EXISTS
            } else {
                Kind::FORALL
            },
            &qargs,
        )
    }

    /// Run quantifier elimination on quantified formula q, where q has no
    /// nested quantification. This method invokes a subsolver for performing
    /// quantifier elimination.
    pub fn doQe(env: &Env, q: &Node) -> Node {
        Assert!(q.getKind() == Kind::FORALL);
        let qOrig = q.clone();
        let q = q
            .getNodeManager()
            .mkNode(Kind::EXISTS, (&q[0], &q[1].negate()));
        let mut subOptions = Options::default();
        subOptions.copyValues(&env.getOptions().borrow());
        SetDefaults::disableChecking(&mut subOptions);
        let ssi = SubsolverSetupInfo::new_env_opts(env, &subOptions);
        let mut smt_qe = None;
        initializeSubsolver(&env.getNodeManager(), &mut smt_qe, &ssi, None, None);
        let smt_qe = smt_qe.expect("made by initializeSubsolver");
        let qqe = smt_qe.getQuantifierElimination(&q, true);
        if hasBoundVar(&qqe) {
            //...failed to apply
            // eikon: cvc5 returns q, which the caller does not recognize as
            // a failure (docs/cvc5-changes.md, "A failed nested quantifier
            // elimination negates the formula").
            return qOrig;
        }
        qqe.negate()
    }
}
