//! Port of src/smt/quant_elim_solver.{h,cpp}.
//!
//! The solver for quantifier elimination queries.
//!
//! eikon: the solver points to the SMT solver and the context manager,
//! which the SolverEngine owns, with `Weak`s. The `Trace` statements are not
//! ported. The query is checked by a single-call driver, which checks no
//! proof, as in cvc5: an `unsat` of this query is not given to pathos
//! (docs/porting.md, "The rule for `unsat`").

use std::rc::{Rc, Weak};

use crate::base::modal_exception::ModalException;
use crate::base::ostream::endl;
use crate::expr::node::Node;
use crate::expr::node_algorithm::getSymbols;
use crate::expr::node_converter::NodeConverter;
use crate::expr::skolem_manager::SkolemManager;
use crate::expr::subs::Subs;
use crate::expr::subtype_elim_node_converter::SubtypeElimNodeConverter;
use crate::smt::context_manager::ContextManager;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::smt_driver::{SmtDriver, SmtDriverSingleCall};
use crate::smt::smt_solver::SmtSolver;
use crate::theory::quantifiers::cegqi::nested_qe::NestedQe;
use crate::util::hash::HashSet;
use crate::util::result::Status;
use crate::util::string::String;
use crate::{Assert, InternalSkolemId, Kind, stream, throw};

/// A solver for quantifier elimination queries.
///
/// This class is responsible for responding to get-qe and get-qe-partial
/// commands. It uses an underlying SmtSolver, which it queries for
/// quantifier instantiations used for unsat which are in turn used for
/// constructing the solution for the quantifier elimination query.
pub struct QuantElimSolver {
    base: EnvObj,
    /// The SMT solver, which is used during doQuantifierElimination.
    d_smtSolver: Weak<SmtSolver>,
    /// The underlying context manager.
    d_ctx: Weak<ContextManager>,
}

impl QuantElimSolver {
    pub fn new(env: &Rc<Env>, sms: &Rc<SmtSolver>, ctx: &Rc<ContextManager>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_smtSolver: Rc::downgrade(sms),
            d_ctx: Rc::downgrade(ctx),
        }
    }

    /// This function takes as input a quantified formula q
    /// of the form:
    ///   Q x1...xn. P( x1...xn, y1...yn )
    /// where P( x1...xn, y1...yn ) is a quantifier-free
    /// formula in a logic that supports quantifier elimination.
    /// Currently, the only logics fully supported by quantifier
    /// elimination is LRA and LIA, although this method can be invoked in
    /// any logic.
    ///
    /// This function returns a formula ret such that, given
    /// the current set of formulas A asserted to the SolverEngine :
    ///
    /// If doFull = true, then
    ///   - ( A ^ q ) and ( A ^ ret ) are equivalent
    ///   - ret is quantifier-free formula containing
    ///     only free variables in y1...yn.
    ///
    /// If doFull = false, then
    ///   - (A ^ q) => (A ^ ret) if Q is forall or
    ///     (A ^ ret) => (A ^ q) if Q is exists,
    ///   - ret is quantifier-free formula containing
    ///     only free variables in y1...yn,
    ///   - If Q is exists, let A^Q_n be the formula
    ///       A ^ ~ret^Q_1 ^ ... ^ ~ret^Q_n
    ///     where for each i=1,...n, formula ret^Q_i
    ///     is the result of calling doQuantifierElimination
    ///     for q with the set of assertions A^Q_{i-1}.
    ///     Similarly, if Q is forall, then let A^Q_n be
    ///       A ^ ret^Q_1 ^ ... ^ ret^Q_n
    ///     where ret^Q_i is the same as above.
    ///     In either case, we have that ret^Q_j will
    ///     eventually be true or false, for some finite j.
    ///
    /// The former feature is quantifier elimination, and
    /// is run on invocations of the smt2 extended command get-qe.
    /// The latter feature is referred to as partial quantifier
    /// elimination, and is run on invocations of the smt2
    /// extended command get-qe-disjunct, which can be used
    /// for incrementally computing the result of a
    /// quantifier elimination.
    ///
    /// @param q The quantified formula we are eliminating quantifiers from
    /// @param doFull Whether we are doing full quantifier elimination on q
    /// @param isInternalSubsolver Whether the SolverEngine we belong to is an
    /// internal subsolver. If it is not, then we convert the final result to
    /// witness form.
    /// @return The result of eliminating quantifiers from q.
    pub fn getQuantifierElimination(
        &self,
        q: &Node,
        doFull: bool,
        isInternalSubsolver: bool,
    ) -> Node {
        let mut doFull = doFull;
        if q.getKind() != Kind::EXISTS && q.getKind() != Kind::FORALL {
            throw!(ModalException::new(
                "Expecting a quantified formula as argument to get-qe."
            ));
        }
        let nm = self.base.nodeManager();
        // ensure the body is rewritten
        let mut q = nm.mkNode(q.getKind(), (&q[0], &self.base.rewrite(&q[1])));
        // do nested quantifier elimination if necessary
        q = NestedQe::doNestedQe(&self.base.env(), &q, Some(true));
        let keyword = nm.mkConst(&String::new_str(
            if doFull {
                "quant-elim"
            } else {
                "quant-elim-partial"
            },
            None,
        ));
        let mut n_attr = nm.mkNode(Kind::INST_ATTRIBUTE, (&keyword,));
        // Polarity is the Boolean constant we return if the subquery is "sat".
        let mut polarity = q.getKind() != Kind::EXISTS;
        let mut ne;
        // Special case: if we have no free symbols, just use a quantifier-free
        // query. This ensures we don't depend on quantifier instantiation in
        // these cases, which is especially important if the theory does not
        // admit QE, e.g. strings.
        let mut syms = HashSet::default();
        getSymbols(&q, &mut syms);
        let mut closed = false;
        if syms.is_empty() {
            // Partial elimination is irrelevant since we have a closed
            // formula, so we assume we are doing full elimination.
            doFull = true;
            closed = true;
            let sq = Subs::default();
            let sm = nm.getSkolemManager();
            for v in q[0].begin() {
                let v = Node::from(v);
                let k = sm.mkInternalSkolemFunction(
                    InternalSkolemId::QE_CLOSED_INPUT,
                    &v.getType(None),
                    Some(std::slice::from_ref(&v)),
                );
                sq.add(&v, Some(&k));
            }
            ne = sq.apply(&Node::from(&q[1]));
            // We are skolemizing, so we flip the polarity
            polarity = !polarity;
            if q.getKind() == Kind::EXISTS {
                ne = ne.negate();
            }
        } else {
            // tag the quantified formula with the quant-elim attribute
            n_attr = nm.mkNode(Kind::INST_PATTERN_LIST, (&n_attr,));
            let children: Vec<Node> = vec![
                Node::from(&q[0]),
                if q.getKind() == Kind::EXISTS {
                    Node::from(&q[1])
                } else {
                    q[1].negate()
                },
                n_attr.clone(),
            ];
            ne = nm.mkNode(Kind::EXISTS, &children);
            Assert!(ne.getNumChildren() == 3);
        }
        // use a single call driver
        let smtSolver = self.d_smtSolver.upgrade().expect("the SMT solver is alive");
        let ctx = self.d_ctx.upgrade().expect("the context manager is alive");
        let sdsc = SmtDriverSingleCall::new(&self.base.env(), &smtSolver, Some(&ctx));
        let r = (&sdsc as &dyn SmtDriver).checkSat(&[ne.notNode()]);
        if r.getStatus() != Status::UNSAT {
            if r.getStatus() != Status::SAT && doFull {
                let verbose = self.base.verbose(1);
                stream!(
                    &mut *verbose.borrow_mut(),
                    "While performing quantifier elimination, unexpected result : ",
                    &r,
                    " for query.",
                    endl
                );
                // failed, return original
                return q;
            }
            // must use original quantified formula to compute QE, which
            // ensures that e.g. term formula removal is not run on the body.
            // Notice that we assume that the (single) quantified formula is
            // preprocessed, rewritten version of the input quantified formula
            // q.
            let mut inst_qs: Vec<Node> = Vec::new();
            let mut topq = Node::null();
            let mut ret = Node::null();
            if !closed {
                let te = smtSolver.getTheoryEngine();
                let qe = te
                    .getQuantifiersEngine()
                    .expect("the quantifiers engine is made with quantifiers");
                qe.getInstantiatedQuantifiedFormulas(&mut inst_qs);
                // Find the quantified formula corresponding to the quantifier
                // elimination
                for qinst in &inst_qs {
                    // Should have the same attribute mark as above
                    if qinst.getNumChildren() == 3 && qinst[2] == n_attr {
                        topq = qinst.clone();
                        break;
                    }
                }
                if !topq.isNull() {
                    Assert!(topq.getKind() == Kind::FORALL);
                    let mut insts: Vec<Node> = Vec::new();
                    qe.getInstantiations(&topq, &mut insts);
                    // note we do not convert to witness form here, since we
                    // could be an internal subsolver
                    // (SolverEngine::isInternalSubsolver).
                    ret = nm.mkAnd(&insts);
                    if q.getKind() == Kind::EXISTS {
                        ret = self.base.rewrite(&ret.negate());
                    }
                    // do extended rewrite to minimize the size of the formula
                    // aggressively
                    ret = self.base.extendedRewrite(&ret, None);
                    // if we are not an internal subsolver, convert to witness
                    // form, since internally generated skolems should not
                    // escape
                    if !isInternalSubsolver {
                        ret = SkolemManager::getOriginalForm(&ret);
                    }
                    // make so that the returned formula does not involve
                    // arithmetic subtyping
                    let senc = SubtypeElimNodeConverter::new(&self.base.nodeManager());
                    ret = senc.convert(&ret, None);
                }
            }
            // If we are closed, or the quantified formula was not instantiated
            // in the subsolver, then we are a constant.
            if ret.isNull() {
                ret = nm.mkConst(&polarity);
            }
            return ret;
        }
        // otherwise, just true/false
        nm.mkConst(&!polarity)
    }
}
