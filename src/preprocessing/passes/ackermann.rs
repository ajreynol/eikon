//! Port of src/preprocessing/passes/ackermann.{h,cpp}.
//!
//! Ackermannization preprocessing pass.
//!
//! This implements the Ackermannization preprocessing pass, which enables
//! very limited theory combination support for eager bit-blasting via
//! Ackermannization. It reduces constraints over the combination of the
//! theories of fixed-size bit-vectors and uninterpreted functions as
//! described in
//!   Liana Hadarean, An Efficient and Trustworthy Theory Solver for
//!   Bit-vectors in Satisfiability Modulo Theories.
//!   https://cs.nyu.edu/media/publications/hadarean_liana.pdf
//!
//! The maps and sets of terms are eikon's hash tables, which iterate in their
//! own order (docs/porting.md, "Hash tables iterate in their own order"): the
//! order of the Ackermann lemmas, and of the skolems that replace variables
//! of uninterpreted sorts, may differ from cvc5's. Trace output is omitted,
//! as in the safe build.

use std::cell::RefCell;
use std::rc::Rc;

use crate::expr::kind::kindToString;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm as expr;
use crate::expr::node_manager::NodeManager;
use crate::expr::skolem_manager::SkolemManager;
use crate::expr::type_node::TypeNode;
use crate::preprocessing::assertion_pipeline::AssertionPipeline;
use crate::preprocessing::preprocessing_pass::{
    PreprocessingPass, PreprocessingPass_data, PreprocessingPassResult,
};
use crate::preprocessing::preprocessing_pass_context::PreprocessingPassContext;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node::Pf;
use crate::proof::proof_node_algorithm::getCongRule;
use crate::proof::trust_id::TrustId;
use crate::smt::logic_exception::LogicException;
use crate::theory::logic_info::LogicInfo;
use crate::theory::substitutions::SubstitutionMap;
use crate::theory::theory_id::THEORY_BV;
use crate::util::hash::{HashMap, HashSet};
use crate::{AlwaysAssert, Assert, CVC5_EQUAL, Kind, ProofRule, throw};

pub type TNodeSet = HashSet<TNode>;
pub type FunctionToArgsMap = HashMap<TNode, TNodeSet>;
pub type USortToBVSizeMap = HashMap<TypeNode, usize>;

/// Add the proof of the Ackermann lemma
///   (=> (and (= a_1 b_1) ... (= a_n b_n)) (= (f a_1 ... a_n) (f b_1 ... b_n)))
/// to cdp, which is by congruence under the scope of the equalities between
/// arguments.
///
/// Note that the proof is constructed independently and added to cdp as a
/// single proof of the lemma. We do not add its intermediate steps to cdp,
/// since cdp is shared among all lemmas: the premise of one lemma, e.g.
/// (= (f a) (f b)), may be the conclusion of the congruence step of another,
/// which would lead to open proofs when the two are linked.
fn addLemmaProof(cdp: &CDProof, app: &Node, eqs: &[Node], funcEq: &Node, lemma: &Node) {
    let pnm = cdp.getManager();
    let premises: Vec<Pf> = eqs.iter().map(|eq| pnm.mkAssume(eq)).collect();
    let mut cargs: Vec<Node> = Vec::new();
    let cr = getCongRule(app, &mut cargs);
    let pcong = pnm
        .mkNode(cr, &premises, &cargs, funcEq)
        .expect("a congruence proof of the Ackermann lemma");
    let pscope = pnm
        .mkNode(ProofRule::SCOPE, &[pcong], eqs, lemma)
        .expect("a proof of the Ackermann lemma");
    cdp.addProof(&pscope, CDPOverwrite::ASSUME_ONLY, false);
}

fn addLemmaForPair(
    args1: &TNode,
    args2: &TNode,
    func: &TNode,
    assertionsToPreprocess: &mut AssertionPipeline,
    nm: &NodeManager,
    cdp: Option<&Rc<CDProof>>,
) {
    let args_eq;

    let pg: Option<Rc<dyn ProofGenerator>> = cdp.map(|c| c.clone() as Rc<dyn ProofGenerator>);
    if args1.getKind() == Kind::APPLY_UF {
        Assert!(args1.getOperator() == *func);
        Assert!(args2.getKind() == Kind::APPLY_UF && args2.getOperator() == *func);
        Assert!(args1.getNumChildren() == args2.getNumChildren());
        Assert!(args1.getNumChildren() >= 1);

        let mut eqs: Vec<Node> = Vec::with_capacity(args1.getNumChildren());

        for i in 0..args1.getNumChildren() {
            eqs.push(nm.mkNode(Kind::EQUAL, (&args1[i], &args2[i])));
        }
        if eqs.len() >= 2 {
            args_eq = nm.mkNode(Kind::AND, &eqs);
        } else {
            args_eq = eqs[0].clone();
        }

        // add consistency lemma
        let func_eq = nm.mkNode(Kind::EQUAL, (args1, args2));
        let lemma = nm.mkNode(Kind::IMPLIES, (&args_eq, &func_eq));
        if let Some(cdp) = cdp {
            addLemmaProof(cdp, &Node::from(args1), &eqs, &func_eq, &lemma);
        }
        assertionsToPreprocess.push_back(
            &lemma,
            false,
            pg.as_ref(),
            Some(TrustId::PREPROCESS_ACKERMANN_LEMMA),
            false,
        );
    } else {
        Assert!(args1.getKind() == Kind::SELECT && args1.getOperator() == *func);
        Assert!(args2.getKind() == Kind::SELECT && args2.getOperator() == *func);
        Assert!(args1.getNumChildren() == 2);
        Assert!(args2.getNumChildren() == 2);
        // add consistency lemma only if types match
        if CVC5_EQUAL!(args1.getType(None), args2.getType(None))
            && CVC5_EQUAL!(args1[1].getType(None), args2[1].getType(None))
        {
            let eqs = vec![
                nm.mkNode(Kind::EQUAL, (&args1[0], &args2[0])),
                nm.mkNode(Kind::EQUAL, (&args1[1], &args2[1])),
            ];
            args_eq = nm.mkNode(Kind::AND, &eqs);
            let func_eq = nm.mkNode(Kind::EQUAL, (args1, args2));
            let lemma = nm.mkNode(Kind::IMPLIES, (&args_eq, &func_eq));
            if let Some(cdp) = cdp {
                addLemmaProof(cdp, &Node::from(args1), &eqs, &func_eq, &lemma);
            }
            assertionsToPreprocess.push_back(
                &lemma,
                false,
                pg.as_ref(),
                Some(TrustId::PREPROCESS_ACKERMANN_LEMMA),
                false,
            );
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn storeFunctionAndAddLemmas(
    func: &TNode,
    term: &TNode,
    fun_to_args: &mut FunctionToArgsMap,
    fun_to_skolem: &SubstitutionMap,
    assertions: &mut AssertionPipeline,
    nm: &NodeManager,
    vec: &mut Vec<TNode>,
    cdp: Option<&Rc<CDProof>>,
) {
    let set = fun_to_args.entry(func.clone()).or_default();
    if !set.contains(term) {
        let skolem = SkolemManager::mkPurifySkolem(&Node::from(term));
        let elems: Vec<TNode> = set.iter().cloned().collect();
        for t in &elems {
            addLemmaForPair(t, term, func, assertions, nm, cdp);
        }
        fun_to_skolem.addSubstitution(term, &TNode::from(&skolem), None);
        set.insert(term.clone());
        // Add the arguments of term (newest element in set) to the vector, so
        // that collectFunctionsAndLemmas will process them as well.
        // This is only needed if the set has at least two elements
        // (otherwise, no lemma is generated).
        // Therefore, we defer this for term in case it is the first element in
        // the set
        if set.len() == 2 {
            for elem in set.iter() {
                vec.extend(elem.begin().cloned());
            }
        } else if set.len() > 2 {
            vec.extend(term.begin().cloned());
        }
    }
}

/// We only add top-level applications of functions.
/// For example: when we see "f(g(x))", we do not add g as a function and x as
/// a parameter.
/// Instead, we only include f as a function and g(x) as a parameter.
/// However, if we see g(x) later on as a top-level application, we will add it
/// as well.
/// Another example: for the formula f(g(x))=f(g(y)),
/// we first only add f as a function and g(x),g(y) as arguments.
/// storeFunctionAndAddLemmas will then add the constraint g(x)=g(y) ->
/// f(g(x))=f(g(y)).
/// Now that we see g(x) and g(y), we explicitly add them as well.
fn collectFunctionsAndLemmas(
    nm: &NodeManager,
    fun_to_args: &mut FunctionToArgsMap,
    fun_to_skolem: &SubstitutionMap,
    vec: &mut Vec<TNode>,
    assertions: &mut AssertionPipeline,
    cdp: Option<&Rc<CDProof>>,
) {
    let mut seen = TNodeSet::default();
    while let Some(term) = vec.pop() {
        if !seen.contains(&term) {
            if term.getKind() == Kind::APPLY_UF || term.getKind() == Kind::SELECT {
                storeFunctionAndAddLemmas(
                    &TNode::from(&term.getOperator()),
                    &term,
                    fun_to_args,
                    fun_to_skolem,
                    assertions,
                    nm,
                    vec,
                    cdp,
                );
            } else if term.getKind() == Kind::STORE {
                throw!(LogicException::new(format!(
                    "Ackermannization is not supported for kind: {}",
                    kindToString(term.getKind())
                )));
            } else {
                // add children to the vector, so that they are processed later
                for n in term.begin() {
                    vec.push(n.clone());
                }
            }
            seen.insert(term);
        }
    }
}

/// Given a minimum capacity for an uninterpreted sort, return the size of the
/// new BV type
pub fn getBVSkolemSize(capacity: usize) -> usize {
    (capacity as f64).log2() as usize + 1
}

/// Given the lowest capacity requirements for each uninterpreted sort, assign
/// a sufficient bit-vector size.
/// Populate usVarsToBVVars so that it maps variables with uninterpreted sort
/// to the fresh skolem BV variables. variables
pub fn collectUSortsToBV(
    nm: &NodeManager,
    vars: &HashSet<TNode>,
    usortCardinality: &USortToBVSizeMap,
    usVarsToBVVars: &SubstitutionMap,
) {
    for var in vars {
        let r#type = var.getType(None);
        let size = getBVSkolemSize(usortCardinality[&r#type]);
        let skolem =
            NodeManager::mkDummySkolem("ackermann.bv", &nm.mkBitVectorType(size as u32), None);
        usVarsToBVVars.addSubstitution(var, &TNode::from(&skolem), None);
    }
}

/// This function returns the list of terms with uninterpreted sort in the
/// formula represented by assertions.
pub fn getVarsWithUSorts(assertions: &AssertionPipeline) -> HashSet<TNode> {
    let mut res: HashSet<TNode> = HashSet::default();

    for assertion in assertions.begin() {
        let mut vars: HashSet<Node> = HashSet::default();
        expr::getVariables(&TNode::from(assertion), &mut vars);

        for var in &vars {
            if var.getType(None).isUninterpretedSort() {
                res.insert(TNode::from(var));
            }
        }
    }

    res
}

/// This is the top level of converting uninterpreted sorts to bit-vectors.
/// We count the number of different variables for each uninterpreted sort.
/// Then for each sort, we will assign a new bit-vector type with a sufficient
/// size. The size is calculated to have enough capacity, that can accommodate
/// the variables occured in the original formula. At the end, all variables of
/// uninterpreted sorts will be converted into Skolem variables of BV
pub fn usortsToBitVectors(
    nm: &NodeManager,
    d_logic: &LogicInfo,
    assertions: &mut AssertionPipeline,
    usortCardinality: &mut USortToBVSizeMap,
    usVarsToBVVars: &SubstitutionMap,
) {
    let toProcess = getVarsWithUSorts(assertions);

    if !toProcess.is_empty() {
        // the current version only supports BV for removing uninterpreted
        // sorts
        if !d_logic.isTheoryEnabled(THEORY_BV) {
            return;
        }

        for term in &toProcess {
            let r#type = term.getType(None);
            // Update the counts for each uninterpreted sort.
            // For non-existing keys, C++ will create a new element for it,
            // which has a default 0 value, before incrementing by 1.
            *usortCardinality.entry(r#type).or_insert(0) += 1;
        }

        collectUSortsToBV(nm, &toProcess, usortCardinality, usVarsToBVVars);

        for i in 0..assertions.size() {
            let old = assertions[i].clone();
            let newA = usVarsToBVVars.apply(&TNode::from(&assertions[i]), None);
            if newA != old {
                assertions.replace(i, &newA, None, Some(TrustId::PREPROCESS_ACKERMANN));
            }
        }
    }
}

pub struct Ackermann {
    base: PreprocessingPass_data,
    /// Map each function to a set of terms associated with it
    d_funcToArgs: RefCell<FunctionToArgsMap>,
    /// Map each function-application term to the new Skolem variable created
    /// by ackermannization
    d_funcToSkolem: SubstitutionMap,
    /// Map each variable with uninterpreted sort to the new Skolem BV variable
    /// created by ackermannization
    d_usVarsToBVVars: SubstitutionMap,
    /// Map each uninterpreted sort to the number of variables in this sort.
    d_usortCardinality: RefCell<USortToBVSizeMap>,
    d_logic: Rc<LogicInfo>,
    /// Proof of the Ackermann lemmas, if proofs are enabled
    d_proof: Option<Rc<CDProof>>,
}

impl Ackermann {
    pub fn new(preprocContext: &Rc<PreprocessingPassContext>) -> Self {
        let base = PreprocessingPass_data::new(preprocContext, "ackermann");
        let d_funcToSkolem = SubstitutionMap::new(Some(&base.base.userContext()));
        let d_usVarsToBVVars = SubstitutionMap::new(Some(&base.base.userContext()));
        let d_logic = base.base.logicInfo();
        let produceProofs = base.base.options().borrow().smt().produceProofs;
        let d_proof = if produceProofs {
            let pnm = base
                .base
                .env()
                .getProofNodeManager()
                .expect("proofs without a proof node manager");
            Some(Rc::new(CDProof::new(
                &pnm,
                Some(&base.base.userContext()),
                "Ackermann::proof",
                true,
            )))
        } else {
            None
        };
        Self {
            base,
            d_funcToArgs: RefCell::new(FunctionToArgsMap::default()),
            d_funcToSkolem,
            d_usVarsToBVVars,
            d_usortCardinality: RefCell::new(USortToBVSizeMap::default()),
            d_logic,
            d_proof,
        }
    }
}

impl PreprocessingPass for Ackermann {
    fn PreprocessingPass_data(&self) -> &PreprocessingPass_data {
        &self.base
    }

    /// Apply Ackermannization as follows:
    ///
    /// - For each application f(X) where X = (x1, . . . , xn), introduce a
    ///   fresh variable f_X and use it to replace all occurrences of f(X).
    ///
    /// - For each f(X) and f(Y) with X = (x1, . . . , xn) and Y = (y1, . . . ,
    ///   yn) occurring in the input formula, add the following lemma:
    ///   `(x_1 = y_1 /\ ... /\ x_n = y_n) => f_X = f_Y`
    ///
    /// - For each uninterpreted sort S, suppose k is the number of variables
    ///   with sort S, then for each such variable X, introduce a fresh
    ///   variable BV_X with BV with size log_2(k)+1 and use it to replace all
    ///   occurrences of X.
    fn applyInternal(
        &self,
        assertionsToPreprocess: &mut AssertionPipeline,
    ) -> PreprocessingPassResult {
        AlwaysAssert!(!self.base.base.options().borrow().base().incrementalSolving);
        let nm = self.base.base.nodeManager();

        // collect all function applications and generate consistency lemmas
        // accordingly
        let mut to_process: Vec<TNode> = assertionsToPreprocess.begin().map(TNode::from).collect();
        collectFunctionsAndLemmas(
            &nm,
            &mut self.d_funcToArgs.borrow_mut(),
            &self.d_funcToSkolem,
            &mut to_process,
            assertionsToPreprocess,
            self.d_proof.as_ref(),
        );

        // replace applications of UF by skolems
        // FIXME for model building, github issue #1901
        for i in 0..assertionsToPreprocess.size() {
            let a = self
                .d_funcToSkolem
                .apply(&TNode::from(&assertionsToPreprocess[i]), None);
            assertionsToPreprocess.replace(i, &a, None, Some(TrustId::PREPROCESS_ACKERMANN));
        }

        // replace uninterpreted sorts with bit-vectors
        usortsToBitVectors(
            &nm,
            &self.d_logic,
            assertionsToPreprocess,
            &mut self.d_usortCardinality.borrow_mut(),
            &self.d_usVarsToBVVars,
        );

        PreprocessingPassResult::NO_CONFLICT
    }
}
