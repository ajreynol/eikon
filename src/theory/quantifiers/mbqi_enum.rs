//! Port of src/theory/quantifiers/mbqi_enum.{h,cpp}.
//!
//! A class for augmenting model-based instantiations via fast sygus
//! enumeration.
//!
//! eikon: `MbqiEnum` points back to the `InstStrategyMbqi` that owns it by a
//! `Weak` (docs/porting.md, "Mutual references"). Its information for each
//! quantified formula is in an `Rc`, so that constructing an instantiation,
//! which checks candidates with subsolvers and adds the instantiation, holds
//! no borrow of the map; the enumerated terms of each variable are in a
//! `RefCell`. The `Trace` statements are not ported.
//!
//! cvc5 iterates over the global symbols and the free symbols of a
//! quantified formula, which are hash sets, to build the grammars, so the
//! order of their terminals, and with it the order of the enumeration, is
//! that of eikon's hash sets (docs/porting.md, "Hash tables iterate in their
//! own order").
//!
//! Left out, for options safe mode never changes:
//! - `--mbqi-enum-choice-grammar` and `--mbqi-enum-choice-grammar-all` are
//!   expert and off, and cvc5 sets neither, so the grammars have no choice
//!   (witness) rules. So the callback `MbqiEnumTermEnumeratorCallback`,
//!   `introduceChoice`, `MVarInfo::ChoiceElimNodeConverter` and the members
//!   `d_cenc` and `d_senumCb` go, the enumerator is given no callback, and
//!   with them the auxiliary lemmas of the choice symbols:
//!   `MVarInfo::getEnumeratedLemmas` and the argument `auxLemmas` of
//!   `constructInstantiation`, which only they fill.
//! - `--mbqi-enum-free-syms-grammar`, `--mbqi-enum-global-syms-grammar` and
//!   `--mbqi-enum-ext-vars-grammar` are expert and on, so their tests go.
//! - the enumeration of function values (`d_lamVars`, and the lambda around
//!   each enumerated term), as safe mode admits no bound variable of a
//!   function sort: the safe build refuses the sort `->` and higher-order
//!   logic.
//!
//! Also left out: `MQuantInfo::d_quant`, which nothing sets or reads
//! (cvc5-changes.md, "Code that nothing reaches").

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::Assert;
use crate::base::pointer::Pointer;
use crate::base::std_random::shuffle;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm as expr;
use crate::expr::node_manager::NodeManager;
use crate::expr::subs::Subs;
use crate::expr::sygus_term_enumerator::SygusTermEnumerator;
use crate::expr::type_node::TypeNode;
use crate::options::options::Options;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::set_defaults::SetDefaults;
use crate::theory::inference_id::InferenceId;
use crate::theory::quantifiers::inst_strategy_mbqi::InstStrategyMbqi;
use crate::theory::quantifiers::sygus::sygus_grammar_cons::SygusGrammarCons;
use crate::theory::smt_engine_subsolver::SubsolverSetupInfo;
use crate::util::hash::{HashMap, HashSet};
use crate::util::random::Random;
use crate::util::result::{Result, Status};

/// Decide whether MBQI term enumeration should be used for type `tn`.
fn shouldEnumerate(_opts: &Options, tn: &TypeNode) -> bool {
    // It may make sense to enumerate choice for FO uninterpreted sorts, but
    // seems to not work well in practice.
    !tn.isUninterpretedSort()
}

/// Maintains a sygus enumeration for a single quantified variable in our
/// strategy.
#[derive(Default)]
pub struct MVarInfo {
    /// The underlying sygus enumerator utility
    d_senum: Option<SygusTermEnumerator>,
    /// A cache of all enumerated terms so far
    d_enum: RefCell<Vec<Node>>,
}

impl MVarInfo {
    /// Initialize this class for variable v of quantified formula q.
    ///
    /// @param env Reference to the environment.
    /// @param q The quantified formula.
    /// @param v The variable from q we are enumerating terms for.
    /// @param etrules A list of terms which to consider terminals in the
    /// grammar we enumerate. These terms may be of any sort.
    pub fn initialize(&mut self, env: &Rc<Env>, q: &Node, v: &Node, etrules: &[Node]) {
        let tn = v.getType(None);
        Assert!(shouldEnumerate(&env.getOptions().borrow(), &tn));
        let retType = tn;
        let mut trules: Vec<Node> = Vec::new();
        // eikon: a variable of a function sort is left out (see the header).
        // include free symbols from body of quantified formula if applicable
        // eikon: --mbqi-enum-free-syms-grammar is always on (see the header).
        {
            let mut syms: HashSet<Node> = HashSet::default();
            expr::getSymbols(&q[1], &mut syms);
            trules.extend(syms);
        }
        // include the external terminal rules
        for symbol in etrules {
            if !trules.contains(symbol) {
                trules.push(symbol.clone());
            }
        }
        let bvl = Node::null();
        let tng = SygusGrammarCons::mkDefaultSygusType_trules(env, &retType, &bvl, &trules);
        let tuse = tng;
        // eikon: --mbqi-enum-choice-grammar is always off (see the header).
        self.d_senum = Some(SygusTermEnumerator::new(env, &tuse, None, None, None, None));
    }

    /// Get the i^th term in the enumeration maintained by this class. Will
    /// continue the sygus enumeration if i is greater than the number of
    /// terms enumerated so far.
    pub fn getEnumeratedTerm(&self, _nm: &NodeManager, i: usize) -> Node {
        let senum = self
            .d_senum
            .as_ref()
            .expect("initialize makes the enumerator");
        let mut nullCount: usize = 0;
        while i >= self.d_enum.borrow().len() {
            let curr = senum.getCurrent();
            if !curr.isNull() {
                // eikon: there is no converter, and no lambda (see the header).
                Assert!(!curr.isNull());
                self.d_enum.borrow_mut().push(curr);
                nullCount = 0;
            } else {
                nullCount += 1;
                if nullCount > 100 {
                    // break if we aren't making progress
                    break;
                }
            }
            if !senum.incrementPartial() {
                // enumeration is finished
                break;
            }
        }
        if i >= self.d_enum.borrow().len() {
            return Node::null();
        }
        Assert!(!self.d_enum.borrow()[i].isNull());
        self.d_enum.borrow()[i].clone()
    }
}

/// Maintains information about a quantified formula in our strategy,
/// including which variables are processed/unprocessed, and the sygus
/// enumeration for each of them (in MVarInfo).
#[derive(Default)]
pub struct MQuantInfo {
    /// A list of variable informations for each of the variables of q
    d_vinfo: Vec<MVarInfo>,
    /// The indices of variables we are enumerating
    d_indices: Vec<usize>,
    /// The indices of variables we are not enumerating
    d_nindices: Vec<usize>,
}

impl MQuantInfo {
    /// Intialize the instantiation strategy for quantified formula q.
    ///
    /// @param env Reference to the environment.
    /// @param parent Reference to the parent instantiation strategy.
    /// @param q The quantified formula.
    pub fn initialize(&mut self, env: &Rc<Env>, parent: &InstStrategyMbqi, q: &Node) {
        // The externally provided terminal rules. This set is shared between
        // all variables we instantiate.
        let mut etrules: Vec<Node> = Vec::new();
        // include the global symbols if applicable
        // eikon: --mbqi-enum-global-syms-grammar is always on (see the header).
        {
            let gsyms = parent.getGlobalSyms();
            for v in gsyms.begin().keys() {
                etrules.push(v.clone());
            }
        }
        for v in q[0].begin() {
            let index = self.d_vinfo.len();
            self.d_vinfo.push(MVarInfo::default());
            let vtn = v.getType(None);
            // if enumerated, add to list
            if shouldEnumerate(&env.getOptions().borrow(), &vtn) {
                self.d_indices.push(index);
            } else {
                self.d_nindices.push(index);
                // include variables defined in terms of others if applicable
                // eikon: --mbqi-enum-ext-vars-grammar is always on (see the
                // header).
                etrules.push(Node::from(v));
            }
        }
        // initialize the variables we are instantiating
        for &index in &self.d_indices {
            // initialize the variables we are instantiating
            self.d_vinfo[index].initialize(env, q, &Node::from(&q[0][index]), &etrules);
        }
    }

    /// Get variable info for the index^th variable of the quantified formula
    pub fn getVarInfo(&self, index: usize) -> &MVarInfo {
        Assert!(index < self.d_vinfo.len());
        &self.d_vinfo[index]
    }

    /// Get indices of variables to instantiate
    pub fn getInstIndices(&self) -> Vec<usize> {
        self.d_indices.clone()
    }

    /// Get indices of variables not to instantiate
    pub fn getNoInstIndices(&self) -> Vec<usize> {
        self.d_nindices.clone()
    }
}

/// MbqiEnum, which postprocesses an instantiation from MBQI based on
/// sygus enumeration.
pub struct MbqiEnum {
    base: EnvObj,
    /// Map from quantified formulas to information above
    d_qinfo: RefCell<BTreeMap<Node, Rc<MQuantInfo>>>,
    /// Reference to the parent instantiation strategy
    d_parent: Weak<InstStrategyMbqi>,
    /// The options for subsolver calls
    d_subOptions: Options,
}

impl MbqiEnum {
    pub fn new(env: &Rc<Env>, parent: &Weak<InstStrategyMbqi>) -> Self {
        let mut d_subOptions = Options::default();
        d_subOptions.copyValues(&env.getOptions().borrow());
        d_subOptions.write_quantifiers().instMaxRounds = 5;
        SetDefaults::disableChecking(&mut d_subOptions);
        MbqiEnum {
            base: EnvObj::new(env),
            d_qinfo: RefCell::new(BTreeMap::new()),
            d_parent: parent.clone(),
            d_subOptions,
        }
    }

    /// @return The information for quantified formula q.
    fn getOrMkQuantInfo(&self, q: &Node) -> Rc<MQuantInfo> {
        let it = self.d_qinfo.borrow().get(q).cloned();
        if let Some(it) = it {
            return it;
        }
        let mut qi = MQuantInfo::default();
        qi.initialize(&self.base.env(), &self.d_parent.get(), q);
        let qi = Rc::new(qi);
        self.d_qinfo.borrow_mut().insert(q.clone(), qi.clone());
        qi
    }

    /// Updates mvs to the desired instantiation of q. Returns true if
    /// successful.
    ///
    /// In detail, this method maintains the invariant that
    ///   query[ mvs / vars ] is satisfiable.
    /// This is initially guaranteed since mvs is a model for vars in query
    /// due to MBQI. This method iterates over the variables vars[i] and
    /// replaces mvs[i] with the first term in the SyGuS enumeration such that
    /// the updated mvs still satisfies the query. Checking whether the
    /// invariant holds is confirmed via a subsolver call for each
    /// replacement.
    ///
    /// @param q The quantified formula to instantiate.
    /// @param query The query that was made to a subsolver for MBQI.
    /// @param vars The input variables that were used in the query, which
    /// correspond 1-to-1 with the variables of the quantified formula.
    /// @param mvs The model values of vars found in the subsolver for MBQI.
    /// @param mvFreshVar Maps model values to variables, for the purposes
    /// of representing term models for uninterpreted sorts.
    /// @return true if we successfully modified the instantiation.
    ///
    /// eikon: the auxiliary lemmas are left out (see the header).
    #[allow(clippy::needless_range_loop)]
    pub fn constructInstantiation(
        &self,
        q: &Node,
        query: &Node,
        vars: &[Node],
        mvs: &mut [Node],
        mvFreshVar: &BTreeMap<Node, Node>,
    ) -> bool {
        Assert!(q[0].getNumChildren() == vars.len());
        Assert!(vars.len() == mvs.len());
        let parent = self.d_parent.get();
        let ssi = SubsolverSetupInfo::new_env_opts(&self.base.env(), &self.d_subOptions);
        let qi = self.getOrMkQuantInfo(q);
        let mut indices = qi.getInstIndices();
        let nindices = qi.getNoInstIndices();
        let inst = Subs::default();
        let vinst = Subs::default();
        let mut tmpCMap: HashMap<Node, Node> = HashMap::default();
        for &i in &nindices {
            let mut v = mvs[i].clone();
            v = parent.convertFromModel(&v, &mut tmpCMap, mvFreshVar);
            if v.isNull() {
                return false;
            }
            // if we don't enumerate it, we are already considering this
            // instantiation
            inst.add(&vars[i], Some(&v));
            vinst.add(&Node::from(&q[0][i]), Some(&v));
        }
        let mut queryCurr = query.clone();
        queryCurr = self.base.rewrite(&inst.apply(&queryCurr));
        // consider variables in random order, for diversity of instantiations
        shuffle(&mut indices, &*Random::getRandom());
        let mut addedInst = false;
        let isize = indices.len();
        for i in 0..isize {
            let ii = indices[i];
            let v = TNode::from(&vars[ii]);
            let vi = qi.getVarInfo(ii);
            let mut cindex: usize = 0;
            let mut success;
            let mut successEnum;
            let lastVar = i + 1 == isize;
            loop {
                let mut ret = vi.getEnumeratedTerm(&self.base.nodeManager(), cindex);
                cindex += 1;
                let mut retc;
                if !ret.isNull() {
                    // apply current substitution (to account for cases where
                    // ret has other variables in its grammar).
                    ret = vinst.apply(&ret);
                    retc = ret.clone();
                    successEnum = true;
                    // now convert the value
                    let mut tmpConvertMap: HashMap<Node, Node> = HashMap::default();
                    let mut freshVarType: BTreeMap<TypeNode, HashSet<Node>> = BTreeMap::new();
                    retc = parent.convertToQuery(&retc, &mut tmpConvertMap, &mut freshVarType);
                } else {
                    // if we failed to enumerate, just try the original
                    let mc = parent.convertFromModel(&mvs[ii], &mut tmpCMap, mvFreshVar);
                    if mc.isNull() {
                        // if failed to convert, we fail
                        return false;
                    }
                    ret = mc.clone();
                    retc = mc;
                    successEnum = false;
                }
                // see if it is still satisfiable, if still SAT, we replace
                let mut queryCheck = queryCurr.substitute(&v, &TNode::from(&retc), None);
                queryCheck = self.base.rewrite(&queryCheck);
                // The model values in the query may contain terms that the
                // subsolver rejects, e.g. a constant array when arraysExp is
                // disabled. If so, we cannot check candidates for this
                // quantified formula.
                if expr::hasSubtermKinds(&parent.d_nonClosedKinds, &queryCheck) {
                    return false;
                }
                let r = parent.checkWithSubsolverSimple(&queryCheck, &ssi);
                success = r != Result::new(Status::UNSAT, None);
                if success {
                    // remember the updated query
                    queryCurr = queryCheck;
                    mvs[ii] = ret.clone();
                    vinst.add(&Node::from(&q[0][ii]), Some(&ret));
                }
                // We verify the lemma is successfully added here. If it is not,
                // then success is false and we continue the enumeration.
                if lastVar && success {
                    success = parent.tryInstantiation(
                        q,
                        mvs,
                        InferenceId::QUANTIFIERS_INST_MBQI_ENUM,
                        mvFreshVar,
                    );
                    addedInst = addedInst || success;
                }

                if !success && !successEnum {
                    // we did not enumerate a candidate, and tried the original,
                    // which failed.
                    return false;
                }
                if success {
                    break;
                }
            }
        }
        // eikon: the auxiliary lemmas are left out (see the header).
        addedInst
    }
}
