//! Port of src/theory/quantifiers/sygus/sygus_interpol.{h,cpp}.
//!
//! Sygus interpolation utility, which transforms an input of axioms and
//! conjecture into an interpolation problem, and solve it.
//!
//! eikon: left out, because safe mode never reaches them, are
//! `getIncludeCons` and the branch of `setSynthGrammar` that builds a default
//! grammar restricted to the operators of the axioms and/or the conjecture.
//! Both run only when `--interpolants-mode` is not `default`, and in safe
//! mode it always is when interpolants are produced: `--interpolants-mode` and
//! `--produce-interpolants` are both regular options, and safe mode lets the
//! user set only one regular option (`SolverEngine::setOption`). With
//! `--interpolants-mode` at its default, this module gives the subsolver no
//! grammar unless the user gave one, as in cvc5. `expr::getOperatorsMap`,
//! used only there, is not ported. The `Trace` statements are not ported.
//!
//! The free symbols of the axioms and of the conjecture are collected in
//! hash sets, which eikon iterates in its own order (docs/porting.md, "Hash
//! tables iterate in their own order"); that order is the order of the
//! arguments of the interpolant-to-synthesize.

use std::rc::Rc;

use crate::base::modal_exception::RecoverableModalException;
use crate::base::ostream::stringstream;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm as expr;
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::options::options::Options;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::set_defaults::SetDefaults;
use crate::smt::solver_engine::SolverEngine;
use crate::theory::datatypes::sygus_datatype_utils as dt_sygus_utils;
use crate::theory::quantifiers::quantifiers_attributes::SygusVarToTermAttribute;
use crate::theory::quantifiers::sygus::sygus_utils::SygusUtils;
use crate::theory::smt_engine_subsolver::{SubsolverSetupInfo, initializeSubsolver};
use crate::util::hash::HashSet;
use crate::util::synth_result::SynthResultStatus;
use crate::{Assert, Kind, stream, throw};

/// This is an utility for the SMT-LIB command (get-interpolant <term>).
/// The utility turns a set of quantifier-free assertions into a sygus
/// conjecture that encodes an interpolation problem, and then solve the
/// interpolation problem by synthesizing it. In detail, if our input formula is
/// F( x ) for free symbol x, and is partitioned into axioms Fa and conjecture Fc
/// then the sygus conjecture we construct is:
///
/// (Fa( x ) => A( x )) ^ (A( x ) => Fc( x ))
///
/// where A( x ) is a predicate over the free symbols of our input that are
/// shared between Fa and Fc. In other words, A( x ) must be implied by our
/// axioms Fa( x ) and implies Fc( x ). Then, to solve the interpolation problem,
/// we just need to synthesis A( x ).
///
/// This class uses a fresh copy of the SMT engine which is used for solving the
/// interpolation problem. In particular, consider the input:
///   (assert A)
///   (get-interpolant s B)
/// In the copy of the SMT engine where these commands are issued, we maintain
/// A in the assertion stack. In solving the interpolation problem, we will
/// need to call a SMT engine solver with a different assertion stack, which is
/// a sygus conjecture build from A and B. Then to solve the interpolation
/// problem, instead of modifying the assertion stack to remove A and add the
/// sygus conjecture (exists I. ...), we invoke a fresh copy of the SMT engine
/// and leave the original assertion stack unchanged. This copy of the SMT
/// engine will have the assertion stack with the sygus conjecture. This copy
/// of the SMT engine can be further queried for information regarding further
/// solutions.
pub struct SygusInterpol {
    base: EnvObj,
    /// symbols from axioms and conjecture.
    d_syms: Vec<Node>,
    /// unordered set for shared symbols between axioms and conjecture.
    d_symSetShared: HashSet<Node>,
    /// free variables created from d_syms.
    d_vars: Vec<Node>,
    /// variables created from d_syms for formal argument list.
    d_vlvs: Vec<Node>,
    /// free variables created from d_symSetShared.
    d_varsShared: Vec<Node>,
    /// variables created from d_symShared for formal argument list.
    d_vlvsShared: Vec<Node>,
    /// types of shared variables between axioms and conjecture.
    d_varTypesShared: Vec<TypeNode>,
    /// formal argument list of the interpol-to-synthesis.
    d_ibvlShared: Node,
    /// the sygus conjecture to synthesis for interpolation problem
    d_sygusConj: Node,
    /// The predicate for interpolation in the subsolver, which we pass to
    /// findInterpol above when the solving is successful.
    d_itp: Node,
    /// The subsolver to initialize
    d_subSolver: Option<Rc<SolverEngine>>,
}

impl SygusInterpol {
    pub fn new(env: &Rc<Env>) -> Self {
        SygusInterpol {
            base: EnvObj::new(env),
            d_syms: Vec::new(),
            d_symSetShared: HashSet::default(),
            d_vars: Vec::new(),
            d_vlvs: Vec::new(),
            d_varsShared: Vec::new(),
            d_vlvsShared: Vec::new(),
            d_varTypesShared: Vec::new(),
            d_ibvlShared: Node::null(),
            d_sygusConj: Node::null(),
            d_itp: Node::null(),
            d_subSolver: None,
        }
    }

    /// Collects symbols from axioms (axioms) and conjecture (conj), which are
    /// stored in d_syms, and computes the shared symbols between axioms and
    /// conjecture, stored in d_symSetShared.
    ///
    /// @param axioms the assertions (Fa above)
    /// @param conj the conjecture (Fc above)
    fn collectSymbols(&mut self, axioms: &[Node], conj: &Node) {
        let mut symSetAxioms: HashSet<Node> = HashSet::default();
        let mut symSetConj: HashSet<Node> = HashSet::default();
        for a in axioms {
            expr::getSymbols(&TNode::from(a), &mut symSetAxioms);
        }
        expr::getSymbols(&TNode::from(conj), &mut symSetConj);
        self.d_syms.extend(symSetAxioms.iter().cloned());
        for elem in &symSetConj {
            if symSetAxioms.contains(elem) {
                self.d_symSetShared.insert(elem.clone());
            } else {
                self.d_syms.push(elem.clone());
            }
        }
    }

    /// Creates free variables and shared free variables from d_syms and
    /// d_symSetShared, which are stored in d_vars and d_varsShared. And also
    /// creates the corresponding set of variables for the formal argument list,
    /// which is stored in d_vlvs and d_vlvsShared. Extracts the types of shared
    /// variables, which are stored in d_varTypesShared. Creates the formal
    /// argument list of the interpol-to-synthese, stored in d_ibvlShared.
    ///
    /// When using default grammar, the needsShared is true. When using
    /// user-defined gramar, the needsShared is false.
    ///
    /// @param needsShared If it is true, the argument list of the
    /// interpol-to-synthesis will be restricted to be over shared variables. If it
    /// is false, the argument list will be over all the variables.
    fn createVariables(&mut self, needsShared: bool) {
        let nm = self.base.nodeManager();
        let mut newSyms: Vec<Node> = Vec::new();
        for s in &self.d_syms {
            let tn = s.getType(None);
            if tn.isDatatypeConstructor()
                || tn.isDatatypeSelector()
                || tn.isDatatypeTester()
                || tn.isDatatypeUpdater()
            {
                // datatype symbols should be considered interpreted symbols here, not
                // (higher-order) variables.
                continue;
            }
            // Notice that we allow for non-first class (e.g. function) variables here.
            let mut ss = stringstream::new();
            stream!(&mut ss, s);
            let var = NodeManager::mkBoundVar_type(&tn);
            newSyms.push(s.clone());
            self.d_vars.push(var.clone());
            let vlv = NodeManager::mkBoundVar(&ss.str(), &tn);
            // set that this variable encodes the term s
            vlv.setAttribute(SygusVarToTermAttribute, s.clone());
            self.d_vlvs.push(vlv.clone());
            if !needsShared || self.d_symSetShared.contains(s) {
                self.d_varsShared.push(var);
                self.d_vlvsShared.push(vlv);
                self.d_varTypesShared.push(tn);
            }
        }
        self.d_syms = newSyms;
        // make the sygus variable list
        if !self.d_vlvsShared.is_empty() {
            self.d_ibvlShared = nm.mkNode(Kind::BOUND_VAR_LIST, &self.d_vlvsShared);
        }
    }

    /// Set up the grammar for the interpol-to-synthesis.
    ///
    /// The user-defined grammar will be encoded by itpGType. If itpGType is
    /// null, no grammar is given here: the subsolver builds the default one.
    ///
    /// eikon: the default grammar restricted by `--interpolants-mode`, which
    /// safe mode never reaches, is left out (see the file header).
    ///
    /// @param itpGType (if non-null) a sygus datatype type that encodes the
    /// grammar that should be used for solutions of the interpolation conjecture.
    fn setSynthGrammar(&self, itpGType: &TypeNode) -> TypeNode {
        let mut itpGTypeS = TypeNode::null();
        if !itpGType.isNull() {
            // set user-defined grammar
            Assert!(itpGType.isDatatype() && itpGType.getDType().isSygus());
            itpGTypeS = dt_sygus_utils::substituteAndGeneralizeSygusType(
                itpGType,
                &self.d_syms,
                &self.d_vlvs,
            );
            Assert!(itpGTypeS.isDatatype() && itpGTypeS.getDType().isSygus());
            // TODO(Ying Sheng) check if the vars in user-defined grammar, are
            // consistent with the shared vars
        }
        itpGTypeS
    }

    /// Make the interpolation predicate.
    ///
    /// @param name the name of the interpol-to-synthesis.
    fn mkPredicate(&self, name: &str) -> Node {
        let nm = self.base.nodeManager();
        // make the interpolation predicate to synthesize
        let itpType = if self.d_varTypesShared.is_empty() {
            nm.booleanType()
        } else {
            nm.mkPredicateType(&self.d_varTypesShared)
        };
        NodeManager::mkBoundVar(name, &itpType)
    }

    /// Make the sygus conjecture to be synthesis.
    /// The conjecture body is Fa( x ) => A( x ) ^ A( x ) => Fc( x ) as described
    /// above.
    ///
    /// @param itp the interpolation predicate.
    /// @param axioms the assertions (Fa above)
    /// @param conj the conjecture (Fc above)
    fn mkSygusConjecture(&mut self, itp: &Node, axioms: &[Node], conj: &Node) {
        let nm = self.base.nodeManager();
        // make the interpolation application to synthesize
        let mut ichildren: Vec<Node> = vec![itp.clone()];
        ichildren.extend(self.d_varsShared.iter().cloned());
        let itpApp = if self.d_varsShared.is_empty() {
            itp.clone()
        } else {
            nm.mkNode(Kind::APPLY_UF, &ichildren)
        };

        // set the sygus bound variable list
        if !self.d_ibvlShared.isNull() {
            SygusUtils::setSygusArgumentList(itp, &self.d_ibvlShared);
        }

        // Fa( x )
        let Fa = nm.mkAnd(axioms);
        // Fa( x ) => A( x )
        let firstImplication = nm.mkNode(Kind::IMPLIES, vec![Fa, itpApp.clone()]);
        // A( x ) => Fc( x )
        let Fc = conj.clone();
        let secondImplication = nm.mkNode(Kind::IMPLIES, vec![itpApp, Fc]);
        // Fa( x ) => A( x ) ^ A( x ) => Fc( x )
        let mut constraint = nm.mkNode(Kind::AND, vec![firstImplication, secondImplication]);
        constraint = constraint.substitute_iter(&self.d_syms, &self.d_vars, None);
        constraint = self.base.rewrite(&TNode::from(&constraint));

        self.d_sygusConj = constraint;
    }

    /// Get the synthesis solution, stored in interpol.
    ///
    /// @param interpol the solution to the sygus conjecture.
    /// @param itp the interpolation predicate.
    fn findInterpol(&self, subSolver: &SolverEngine, interpol: &mut Node, itp: &Node) -> bool {
        // get the synthesis solution
        let mut sols = std::collections::BTreeMap::new();
        if !subSolver.getSynthSolutions(&mut sols) {
            return false;
        }
        Assert!(sols.len() == 1);
        let Some(sol) = sols.get(itp) else {
            throw!(RecoverableModalException::new(
                "Could not find solution for get-interpolant."
            ));
        };
        *interpol = sol.clone();
        // replace back the created variables to original symbols.
        if interpol.getKind() == Kind::LAMBDA {
            *interpol = Node::from(&interpol[1]);
        }

        // get the grammar type for the interpolant
        let igdtbv = SygusUtils::getOrMkSygusArgumentList(itp);
        // could have no variables, in which case there is nothing to do
        if igdtbv.isNull() {
            return true;
        }
        Assert!(igdtbv.getKind() == Kind::BOUND_VAR_LIST);
        // convert back to original
        // must replace formal arguments of itp with the free variables in the
        // input problem that they correspond to.
        let mut vars: Vec<Node> = Vec::new();
        let mut syms: Vec<Node> = Vec::new();
        for bv in igdtbv.begin() {
            let bv = Node::from(bv);
            syms.push(if bv.hasAttribute(SygusVarToTermAttribute) {
                bv.getAttribute(SygusVarToTermAttribute)
            } else {
                bv.clone()
            });
            vars.push(bv);
        }
        *interpol = interpol.substitute_iter(&vars, &syms, None);

        true
    }

    /// Returns the sygus conjecture in interpol corresponding to the interpolation
    /// problem for input problem (F above) given by axioms (Fa above), and conj
    /// (Fc above). And solve the interpolation by sygus. Note that axioms is
    /// expected to be a subset of assertions in SMT-LIB.
    ///
    /// @param name the name for the interpol-to-synthesize.
    /// @param axioms the assertions (Fa above)
    /// @param conj the conjecture (Fc above)
    /// @param itpGType (if non-null) a sygus datatype type that encodes the
    /// grammar that should be used for solutions of the interpolation conjecture.
    /// @interpol the solution to the sygus conjecture.
    pub fn solveInterpolation(
        &mut self,
        name: &str,
        axioms: &[Node],
        conj: &Node,
        itpGType: &TypeNode,
        interpol: &mut Node,
    ) -> bool {
        // Some instructions in setSynthGrammar and mkSygusConjecture need a fully
        // initialized solver to work properly. Notice, however, that the sub-solver
        // created below is not fully initialized by the time those two methods are
        // needed. Therefore, we call them while the current parent solver is in scope
        // (i.e., before creating the sub-solver).
        self.collectSymbols(axioms, conj);
        self.createVariables(itpGType.isNull());
        let grammarType = self.setSynthGrammar(itpGType);

        self.d_itp = self.mkPredicate(name);
        let itp = self.d_itp.clone();
        self.mkSygusConjecture(&itp, axioms, conj);

        let env = self.base.env();
        let mut subOptions = Options::default();
        subOptions.copyValues(&env.getOptions().borrow());
        subOptions.write_quantifiers().sygus = true;
        SetDefaults::disableChecking(&mut subOptions);
        let ssi = SubsolverSetupInfo::new_env_opts(&env, &subOptions);
        initializeSubsolver(
            &self.base.nodeManager(),
            &mut self.d_subSolver,
            &ssi,
            None,
            None,
        );
        let subSolver = self.d_subSolver.clone().expect("a subsolver");

        for var in &self.d_vars {
            subSolver.declareSygusVar(var);
        }
        let vars_empty: Vec<Node> = Vec::new();
        subSolver.declareSynthFun(&self.d_itp, &grammarType, &vars_empty);
        subSolver.assertSygusConstraint(&self.d_sygusConj, None);

        let r = subSolver.checkSynth(None);
        if r.getStatus() == SynthResultStatus::SOLUTION {
            return self.findInterpol(&subSolver, interpol, &self.d_itp);
        }
        false
    }

    /// Internal call for getting next interpolant. This can only be called after a
    /// successful call to solveInterpolation. It solves the interpolation problem
    /// constructed already and returns true if an interpolant was found, and sets
    /// interpol to the interpolant.
    ///
    /// @interpol the solution to the sygus conjecture.
    pub fn solveInterpolationNext(&mut self, interpol: &mut Node) -> bool {
        let subSolver = self.d_subSolver.clone().expect("a subsolver");
        // invoke the check-synth with isNext = true.
        let r = subSolver.checkSynth(Some(true));
        if r.getStatus() == SynthResultStatus::SOLUTION {
            return self.findInterpol(&subSolver, interpol, &self.d_itp);
        }
        false
    }
}
