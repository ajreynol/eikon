//! Port of src/prop/zero_level_learner.{h,cpp}.
//!
//! The module for processing literals that are learned at decision level
//! zero.
//!
//! eikon: safe mode leaves out the deep restart, whose options
//! (`--deep-restart`, `--deep-restart-factor`) are expert: with its mode
//! `none`, no learned literal type is learnable for a restart. So
//! `notifyAsserted` returns nothing (it returns false only to request a deep
//! restart), and `getLearnedZeroLevelLiteralsForRestart`,
//! `hasLearnedLiteralForRestart`, `isLearnable`, `d_assertNoLearnCount`,
//! `d_deepRestartThreshold` and `d_learnedTypes` are not ported. Neither is
//! `getSimplifications`, which only lemma inprocessing (`--lemma-inprocess`,
//! expert) reads; the substitution `d_tsmap` is kept, since computing the
//! type of a literal applies it and adds to it. `--lemma-inprocess-subs` is
//! expert too, so substitutions are added in its default mode, `simple`.
//! Traces are not ported.

use std::rc::{Rc, Weak};

use crate::base::ostream::endl;
use crate::context::cdhashset::CDHashSet;
use crate::context::cdo::CDO;
use crate::context::context::Context;
use crate::expr::node_algorithm::{getSymbols_visited, hasSubterm, isBooleanConnective};
use crate::expr::skolem_manager::SkolemManager;
use crate::expr::subs::Subs;
use crate::include::cvc5::cvc5_types::modes::LearnedLitType;
use crate::options::base_options::OutputTag;
use crate::proof::trust_node::TrustNode;
use crate::prop::learned_db::LearnedDb;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::theory_engine::TheoryEngine;
use crate::theory::trust_substitutions::TrustSubstitutionMap;
use crate::util::hash::HashSet;
use crate::{Kind, Node, TNode, stream};

type NodeSet = CDHashSet<Node>;

/// The module for processing literals that are learned at decision level
/// zero.
///
/// This tracks the literals that are asserted at decision level zero. It
/// computes which literals are "learnable", which currently is limited to
/// those that are over atoms that appear in the input assertions.
///
/// The module can be queried for the set of learned literals, and also is
/// responsible for printing the literals it learns.
pub struct ZeroLevelLearner {
    base: EnvObj,
    /// The theory engine we are using
    d_theoryEngine: Weak<dyn TheoryEngine>,
    /// Set of literals that hold at level 0
    d_levelZeroAsserts: NodeSet,
    /// What we have learned
    d_ldb: LearnedDb,
    /// Whether we have seen an assertion level > 0
    d_nonZeroAssert: CDO<bool>,
    /// Atoms of literals from the input formula that were not learned at
    /// preprocess.
    d_ppnAtoms: NodeSet,
    /// Subterms of the above atoms.
    d_ppnTerms: NodeSet,
    /// Symbols in the above atoms.
    d_ppnSyms: NodeSet,
    /// Should we track the simplification map?
    d_trackSimplifications: bool,
    /// Simplification map. This is a substitution that is globally valid
    /// based on the literals learned at decision level zero.
    d_tsmap: Rc<TrustSubstitutionMap>,
}

impl ZeroLevelLearner {
    pub fn new(env: &Rc<Env>, theoryEngine: &Weak<dyn TheoryEngine>) -> ZeroLevelLearner {
        let base = EnvObj::new(env);
        let userContext = base.userContext();
        ZeroLevelLearner {
            d_theoryEngine: theoryEngine.clone(),
            d_levelZeroAsserts: NodeSet::new(&userContext),
            d_ldb: LearnedDb::new(&userContext),
            d_nonZeroAssert: CDO::new(&base.context(), Some(&false)),
            d_ppnAtoms: NodeSet::new(&userContext),
            d_ppnTerms: NodeSet::new(&userContext),
            d_ppnSyms: NodeSet::new(&userContext),
            d_trackSimplifications: true,
            d_tsmap: TrustSubstitutionMap::new(
                env,
                &userContext,
                Some("ZllSimplificationMap"),
                None,
                None,
            ),
            base,
        }
    }

    fn getAtoms(a: &TNode, visited: &mut HashSet<TNode>, atoms: &mut HashSet<Node>) {
        let mut visit: Vec<TNode> = Vec::new();
        visit.push(a.clone());
        while let Some(cur) = visit.pop() {
            if !visited.contains(&cur) {
                visited.insert(cur.clone());
                if isBooleanConnective(&cur) {
                    visit.extend(cur.begin().cloned());
                    continue;
                }
                atoms.insert(Node::from(&cur));
            }
        }
    }

    pub fn notifyTopLevelSubstitution(&self, lhs: &Node, rhs: &Node) {
        // process as a preprocess solved learned literal.
        let eq = lhs.eqNode(rhs);
        self.processLearnedLiteral(&eq, LearnedLitType::PREPROCESS_SOLVED);
    }

    /// Notify the input formulas and the skolem map
    pub fn notifyInputFormulas(&self, assertions: &[Node]) {
        let mut visited: HashSet<TNode> = HashSet::default();
        let mut visitedWithinAtom: HashSet<TNode> = HashSet::default();
        let mut inputSymbols: HashSet<Node> = HashSet::default();
        // We consider top level literals of assertions, including those
        // occurring as children of AND to be the preprocessed learned
        // literals only, and not the literals tracked by the preprocessor
        // (Preprocessor::getLearnedLiterals). This means that a learned
        // literal from e.g. circuit propagation that is not trivially a top
        // level assertion will be considered an ordinary learned literal.
        // Note that d_pplAtoms and d_ppnAtoms are disjoint
        let mut toProcess: Vec<Node> = assertions.to_vec();
        let mut index = 0;
        while index < toProcess.len() {
            let lit = toProcess[index].clone();
            index += 1;
            if lit.getKind() == Kind::AND {
                toProcess.extend(lit.begin().map(Node::from));
                continue;
            }
            let atom = if lit.getKind() == Kind::NOT {
                lit[0].clone()
            } else {
                TNode::from(&lit)
            };
            if isBooleanConnective(&atom) {
                continue;
            }
            // we mark that we visited this
            visited.insert(atom.clone());
            // ignore the true node
            if !lit.isConst() || !*lit.getConst::<bool>() {
                // output learned literals from preprocessing
                if self.d_trackSimplifications {
                    self.computeLearnedLiteralType(&lit);
                }
                self.processLearnedLiteral(&lit, LearnedLitType::PREPROCESS);
                // also get its symbols
                getSymbols_visited(&atom, &mut inputSymbols, &mut visitedWithinAtom);
            }
            // remember we've seen it
            self.d_levelZeroAsserts.insert(&lit);
        }
        // Compute the set of literals in the preprocessed assertions
        let mut inputAtoms: HashSet<Node> = HashSet::default();
        for a in assertions {
            Self::getAtoms(a, &mut visited, &mut inputAtoms);
        }
        for a in &inputAtoms {
            self.d_ppnAtoms.insert(a);
            // also get its symbols
            getSymbols_visited(a, &mut inputSymbols, &mut visitedWithinAtom);
        }
        for t in &visitedWithinAtom {
            self.d_ppnTerms.insert(&Node::from(t));
        }
        for s in &inputSymbols {
            self.d_ppnSyms.insert(s);
        }
    }

    /// Notify the given literal was asserted at the given assertion level.
    pub fn notifyAsserted(&self, assertion: &TNode, alevel: i32) {
        // check if at level zero
        if *self.d_nonZeroAssert.get() {
            // already not at level zero, skip
        } else if alevel != 0 {
            self.d_nonZeroAssert.set(&true);
        } else {
            let assertion = Node::from(assertion);
            if !self.d_levelZeroAsserts.contains(&assertion) {
                // remember we've processed this
                self.d_levelZeroAsserts.insert(&assertion);
                // process what we should do with the learned literal
                let ltype = self.computeLearnedLiteralType(&assertion);
                self.processLearnedLiteral(&assertion, ltype);
            }
        }
    }

    /// compute type for learned literal
    // cvc5 last reads `processed` in a trace, which is not ported.
    #[allow(unused_assignments)]
    pub fn computeLearnedLiteralType(&self, input: &Node) -> LearnedLitType {
        // literal was learned, determine its type
        // compute whether internal prior to substitution
        let aatom = if input.getKind() == Kind::NOT {
            input[0].clone()
        } else {
            TNode::from(input)
        };
        let internal = !self.d_ppnAtoms.contains(&Node::from(&aatom));
        // apply substitutions now
        let rewriter = self.base.env().getRewriter();
        let lit = self.d_tsmap.apply(input, Some(&*rewriter));
        let mut ltype = if internal {
            LearnedLitType::INTERNAL
        } else {
            LearnedLitType::INPUT
        };
        // we don't try to solve for literals that simplify to constants
        if (internal || self.d_trackSimplifications) && !lit.isConst() {
            let ss = Subs::default();
            let mut processed = false;
            if self.getSolved(&lit, &ss) {
                // if we solved for any variable from input, we are SOLVABLE.
                let nvars = ss.d_vars.borrow().len();
                for i in 0..nvars {
                    let v = ss.d_vars.borrow()[i].clone();
                    if self.d_ppnSyms.contains(&v) && ltype == LearnedLitType::INTERNAL {
                        ltype = LearnedLitType::SOLVABLE;
                    }
                    if self.d_trackSimplifications {
                        // --lemma-inprocess-subs is expert: its mode is SIMPLE.
                        let s = ss.d_subs.borrow()[i].clone();
                        let addSubs = s.getNumChildren() == 0;
                        if addSubs {
                            processed = true;
                            self.addSimplification(&v, &s);
                        }
                    }
                }
            }
            if (self.d_trackSimplifications && !processed) || ltype != LearnedLitType::SOLVABLE {
                // maybe a constant prop?
                if lit.getKind() == Kind::EQUAL {
                    for i in 0..2 {
                        // Only consider substitutions whose RHS are constants.
                        // A more general policy could consider
                        // lit[i].getNumChildren()==0.
                        if lit[i].isConst() {
                            if ltype == LearnedLitType::INTERNAL
                                && self.d_ppnTerms.contains(&Node::from(&lit[1 - i]))
                            {
                                ltype = LearnedLitType::CONSTANT_PROP;
                            }
                            if self.d_trackSimplifications && !processed {
                                self.addSimplification(&lit[1 - i], &lit[i]);
                                processed = true;
                            }
                            break;
                        } else if (self.d_trackSimplifications && !processed)
                            && hasSubterm(&lit[1 - i], &lit[i], None)
                        {
                            self.addSimplification(&lit[1 - i], &lit[i]);
                            processed = true;
                            break;
                        }
                    }
                }
            }
        }
        ltype
    }

    /// Adds a substitution to d_tsmap. This occurs when we learn a literal at
    /// decision level zero that is equivalent to (= t s)
    /// @param t The term to substitute.
    /// @param s The value to substitute t to.
    fn addSimplification(&self, t: &TNode, s: &TNode) {
        // in rare cases we may already have a substitution for v, e.g.
        // if x -> 0, (f y) ---> a, and we learn (f (+ x y)) = b, we
        // would substitute+rewrite to get (f y) --> b despite already
        // having a substitution for (f y). We could avoid this by applying
        // substitution+rewriting until fixed point at the beginning of
        // computeLearnedLiteralType, but this may be expensive.
        if !self.d_tsmap.get().hasSubstitution(t) {
            self.d_tsmap.addSubstitution(t, s, None);
        }
    }

    /// Process learned literal
    fn processLearnedLiteral(&self, lit: &Node, ltype: LearnedLitType) {
        // add to the database
        self.d_ldb.addLearnedLiteral(lit, ltype);
        // print to stream
        if self.base.isOutputOn(OutputTag::LEARNED_LITS) {
            // get the original form so that internally generated variables
            // are mapped back to their original form
            let out = self.base.output(OutputTag::LEARNED_LITS);
            let out = &mut *out.borrow_mut();
            let ltstr = ltype.to_string().to_lowercase();
            stream!(
                out,
                "(learned-lit ",
                SkolemManager::getOriginalForm(lit),
                " :",
                ltstr,
                ")",
                endl
            );
        }
    }

    /// Get the zero-level assertions
    pub fn getLearnedZeroLevelLiterals(&self, ltype: LearnedLitType) -> Vec<Node> {
        self.d_ldb.getLearnedLiterals(Some(ltype))
    }

    /// get solved
    fn getSolved(&self, lit: &Node, subs: &Subs) -> bool {
        let dummyContext = Context::new();
        let subsOut = TrustSubstitutionMap::new(&self.base.env(), &dummyContext, None, None, None);
        let tlit = TrustNode::mkTrustLemma(lit, None);
        let status = self.theoryEngine().solve(&tlit, &subsOut);
        if status {
            // extract the substitution
            let ss = subsOut.get().getSubstitutions();
            for (first, second) in &ss {
                subs.add(first, Some(second));
            }
            return true;
        }
        false
    }

    fn theoryEngine(&self) -> Rc<dyn TheoryEngine> {
        self.d_theoryEngine
            .upgrade()
            .expect("the theory engine must outlive the zero-level learner")
    }
}
