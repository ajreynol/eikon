//! Port of src/preprocessing/passes/synth_rew_rules.{h,cpp}.
//!
//! A technique for synthesizing candidate rewrites of the form t1 = t2,
//! where t1 and t2 are subterms of the input.
//!
//! eikon: `getGrammarsFrom` and `constructTopLevelGrammar`, static members in
//! cvc5, are associated functions that take the `Env`. The maps that cvc5
//! orders by `TypeNode` or `Node` are `BTreeMap`s, and the set of argument
//! types a `BTreeSet`; `visited`, an unordered map that is only searched, is
//! a `HashMap`. The `Trace` statements are not ported.
//!
//! cvc5 registers the pass, but nothing applies it, and its `applyInternal`
//! does nothing: only `getGrammarsFrom`, which `find-synth :rewrite_input`
//! calls, does any work (docs/cvc5-changes.md, "Code that nothing
//! reaches"). The class comment below, cvc5's, describes what the pass did
//! before.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use crate::base::ostream::stringstream;
use crate::expr::dtype::DType;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::expr::sygus_datatype::SygusDatatype;
use crate::expr::term_canonize::TermCanonize;
use crate::expr::type_node::TypeNode;
use crate::preprocessing::assertion_pipeline::AssertionPipeline;
use crate::preprocessing::preprocessing_pass::{
    PreprocessingPass, PreprocessingPass_data, PreprocessingPassResult,
};
use crate::preprocessing::preprocessing_pass_context::PreprocessingPassContext;
use crate::smt::env::Env;
use crate::theory::quantifiers::sygus::sygus_grammar_cons::SygusGrammarCons;
use crate::theory::quantifiers::term_util::TermUtil;
use crate::util::hash::HashMap;
use crate::{Assert, Kind, stream};

/// This class rewrites the input assertions into a sygus conjecture over a
/// grammar whose terms are "abstractions" of the subterms of
/// assertionsToPreprocess. In detail, assume our input was
///    bvadd( bvlshr( bvadd( a, 4 ), 1 ), b ) = 1
/// This class constructs this grammar:
///    A -> T1 | T2 | T3 | T4 | Tv
///    T1 -> bvadd( T2, Tv ) | x | y
///    T1 -> bvadd( T2, Tv ) | x | y
///    T2 -> bvlshr( T3, T4 ) | x | y
///    T3 -> bvadd( Tv, T5 ) | x | y
///    T4 -> 1 | x | y
///    T5 -> 4 | x | y
///    Tv -> x | y
/// Notice that this grammar generates all subterms of the input where leaves
/// are replaced by the variables x and/or y. The number of variable
/// constructors (x and y in this example) used in this construction is
/// configurable via sygus-rr-synth-input-nvars. The default for this value is
/// 3, the justification is that this covers most of the interesting rewrites
/// while not being too inefficient.
///
/// Also notice that currently, this grammar construction admits terms that
/// do not necessarily match any in the input. For example, the above grammar
/// admits bvlshr( x, x ), which is not matchable with a subterm of the input.
///
/// Notice that Booleans are treated specially unless the option
/// --sygus-rr-synth-input-bool is enabled, since we do not by default want to
/// generate purely propositional rewrites. In particular, we allocate only
/// one Boolean variable (to ensure that no sygus type is non-empty).
///
/// It then rewrites the input into the negated sygus conjecture
///   forall x : ( BV_n x BV_n ) -> BV_n. false
/// where x has the sygus grammar restriction A from above. This conjecture
/// can then be processed using --sygus-rr-synth in the standard way, which
/// will cause candidate rewrites to be printed on the output stream. If
/// multiple types are present, then we generate a conjunction of multiple
/// synthesis conjectures, which we enumerate terms for in parallel.
pub struct SynthRewRulesPass {
    base: PreprocessingPass_data,
}

impl SynthRewRulesPass {
    pub fn new(preprocContext: &Rc<PreprocessingPassContext>) -> Self {
        Self {
            base: PreprocessingPass_data::new(preprocContext, "synth-rr"),
        }
    }

    pub fn getGrammarsFrom(env: &Env, assertions: &[Node], nvars: u64) -> Vec<TypeNode> {
        let tlGrammarTypes = Self::constructTopLevelGrammar(env, assertions, nvars);
        tlGrammarTypes.into_values().collect()
    }

    fn constructTopLevelGrammar(
        env: &Env,
        assertions: &[Node],
        nvars: u64,
    ) -> BTreeMap<TypeNode, TypeNode> {
        let mut tlGrammarTypes: BTreeMap<TypeNode, TypeNode> = BTreeMap::new();
        if assertions.is_empty() {
            return tlGrammarTypes;
        }
        let nm = env.getNodeManager();
        // initialize the candidate rewrite
        let mut visited: HashMap<TNode, bool> = HashMap::default();
        let mut visit: Vec<TNode> = Vec::new();
        // Get all usable terms from the input. A term is usable if it does
        // not contain a quantified subterm
        let mut terms: Vec<Node> = Vec::new();
        // all variables (free constants) appearing in the input
        let mut vars: Vec<Node> = Vec::new();
        // does the input contain a Boolean variable?
        let mut hasBoolVar = false;
        // the types of subterms of our input
        let mut typesFound: BTreeMap<TypeNode, bool> = BTreeMap::new();
        // standard constants for each type (e.g. true, false for Bool)
        let mut consts: BTreeMap<TypeNode, Vec<Node>> = BTreeMap::new();

        for a in assertions {
            visit.push(TNode::from(a));
            while let Some(cur) = visit.pop() {
                // we recurse on this node if it is not a quantified formula
                if cur.isClosure() {
                    visited.insert(cur, false);
                    continue;
                }
                match visited.get(&cur).copied() {
                    None => {
                        visited.insert(cur.clone(), false);
                        visit.push(cur.clone());
                        for cc in cur.begin() {
                            visit.push(cc.clone());
                        }
                    }
                    Some(false) => {
                        // check if all of the children are valid
                        // this ensures we do not register terms that have
                        // e.g. quantified formulas as subterms
                        let mut childrenValid = true;
                        for cc in cur.begin() {
                            Assert!(visited.contains_key(cc));
                            if !visited.get(cc).copied().unwrap_or(false) {
                                childrenValid = false;
                            }
                        }
                        if childrenValid {
                            let tn = cur.getType(None);
                            if cur.isVar() {
                                vars.push(Node::from(&cur));
                                if tn.isBoolean() {
                                    hasBoolVar = true;
                                }
                            }
                            // register type information
                            if !typesFound.contains_key(&tn) {
                                typesFound.insert(tn.clone(), true);
                                // add the standard constants for this type
                                let tconsts = consts.entry(tn.clone()).or_default();
                                SygusGrammarCons::mkSygusConstantsForType(env, &tn, tconsts);
                                // We prepend them so that they come first in
                                // the grammar construction. The motivation is
                                // we'd prefer seeing e.g. "true" instead of
                                // (= x x) as a canonical term.
                                terms.splice(0..0, tconsts.iter().cloned());
                            }
                            terms.push(Node::from(&cur));
                        }
                        visited.insert(cur, childrenValid);
                    }
                    Some(true) => {}
                }
            }
        }

        // We will generate a fixed number of variables per type. These are
        // the variables that appear as free variables in the rewrites we
        // generate.
        // must have at least one variable per type
        let nvars = if nvars < 1 { 1 } else { nvars };
        let mut tvars: BTreeMap<TypeNode, Vec<Node>> = BTreeMap::new();
        let mut allVars: Vec<Node> = Vec::new();
        let mut varCounter: u64 = 0;
        for tn in typesFound.keys() {
            // we do not allocate variables for non-first class types, e.g.
            // regular expressions
            if !env.isFirstClassType(tn) {
                continue;
            }
            // If we are not interested in purely propositional rewrites, we
            // only need to make one Boolean variable if the input has a
            // Boolean variable. This ensures that no type in our grammar has
            // zero constructors. If our input does not contain a Boolean
            // variable, we need not allocate any Boolean variables here.
            let useNVars = if !tn.isBoolean() {
                nvars
            } else if hasBoolVar {
                1
            } else {
                0
            };
            for _ in 0..useNVars {
                // We must have a good name for these variables, these are
                // the ones output in rewrite rules. We choose
                // a,b,c,...,y,z,x1,x2,...
                let ssv = if varCounter < 26 {
                    char::from(b'A' + varCounter as u8).to_string()
                } else {
                    format!("x{}", varCounter - 26)
                };
                varCounter += 1;
                let v = NodeManager::mkBoundVar(&ssv, tn);
                tvars.entry(tn.clone()).or_default().push(v.clone());
                allVars.push(v);
            }
        }

        // if the problem is trivial, e.g. contains no non-constant terms,
        // then we exit with an exception.
        if allVars.is_empty() {
            return tlGrammarTypes;
        }

        // Replace all free variables with bound variables. This ensures that
        // we can perform term canonization on subterms.
        let mut vsubs: Vec<Node> = Vec::new();
        for v in &vars {
            let tnv = v.getType(None);
            let vs = NodeManager::mkBoundVar_type(&tnv);
            vsubs.push(vs);
        }
        if !vars.is_empty() {
            for t in terms.iter_mut() {
                *t = t.substitute_iter(&vars, &vsubs, None);
            }
        }

        // We've collected all terms in the input. We construct a sygus
        // grammar in following which generates terms that correspond to
        // abstractions of the terms in the input.

        // We map terms to a canonical (ordered variable) form. This ensures
        // that we don't generate distinct grammar types for distinct
        // alpha-equivalent terms, which would produce grammars of identical
        // shape.
        let mut term_to_cterm: BTreeMap<Node, Node> = BTreeMap::new();
        let mut cterm_to_term: BTreeMap<Node, Node> = BTreeMap::new();
        let mut cterms: Vec<Node> = Vec::new();
        // canonical terms for each type
        let mut t_cterms: BTreeMap<TypeNode, Vec<Node>> = BTreeMap::new();
        let mut tcanon = TermCanonize::new(None);
        for n in &terms {
            let cn = tcanon.getCanonicalTerm(n, None, None);
            term_to_cterm.insert(n.clone(), cn.clone());
            if !cterm_to_term.contains_key(&cn) {
                cterm_to_term.insert(cn.clone(), n.clone());
                cterms.push(cn.clone());
                t_cterms.entry(cn.getType(None)).or_default().push(cn);
            }
        }
        // the sygus variable list
        let sygusVarList = nm.mkNode(Kind::BOUND_VAR_LIST, allVars.clone());

        // each canonical subterm corresponds to a grammar type
        let mut sdts: Vec<SygusDatatype> = Vec::new();
        // make unresolved types for each canonical term
        let mut cterm_to_utype: BTreeMap<Node, TypeNode> = BTreeMap::new();
        for (i, ct) in cterms.iter().enumerate() {
            let tname = format!("T{i}");
            let tnu = nm.mkUnresolvedDatatypeSort(&tname, None);
            cterm_to_utype.insert(ct.clone(), tnu);
            sdts.push(SygusDatatype::new(&tname));
        }

        for (i, ct) in cterms.iter().enumerate() {
            let t = &cterm_to_term[ct];

            // add the variables for the type
            let ctt = ct.getType(None);
            let mut argList: Vec<TypeNode> = Vec::new();
            // we add variable constructors if we are not Boolean, we are
            // interested in purely propositional rewrites (via the option),
            // or this term is a Boolean variable.
            if !ctt.isBoolean() || ct.getKind() == Kind::BOUND_VARIABLE {
                // may or may not have variables for this type
                if let Some(vs) = tvars.get(&ctt) {
                    for v in vs {
                        let mut ssc = stringstream::new();
                        stream!(&mut ssc, "C_", i, "_", v);
                        sdts[i].addConstructor(v, &ssc.str(), &argList, None);
                    }
                }
            }
            // add the constructor for the operator if it is not a variable
            if !ct.isVar() {
                // note that some terms like re.allchar have operators despite
                // having no children, we should take ct itself in these cases
                let op = if ct.getNumChildren() > 0 && ct.hasOperator() {
                    ct.getOperator()
                } else {
                    ct.clone()
                };
                // iterate over the original term
                for tc in t.begin() {
                    // map its arguments back to canonical
                    let tc = Node::from(tc);
                    Assert!(term_to_cterm.contains_key(&tc));
                    let ctc = &term_to_cterm[&tc];
                    Assert!(cterm_to_utype.contains_key(ctc));
                    // get the type
                    argList.push(cterm_to_utype[ctc].clone());
                }
                // check if we should chain
                let k = NodeManager::operatorToKind(&TNode::from(&op));
                let do_chain =
                    argList.len() > 2 && TermUtil::isAssoc(k, None) && TermUtil::isComm(k, None);
                if do_chain {
                    // eliminate duplicate child types
                    let argSet: BTreeSet<TypeNode> = argList.iter().cloned().collect();

                    // we make one type per child
                    // the operator of each constructor is a no-op
                    let tbv = NodeManager::mkBoundVar_type(&ctt);
                    let lambdaOp = nm.mkNode(
                        Kind::LAMBDA,
                        vec![nm.mkNode(Kind::BOUND_VAR_LIST, vec![tbv.clone()]), tbv],
                    );
                    // the following construction admits any number of
                    // repeated factors, so for instance, t1+t2+t3, we
                    // generate the grammar:
                    // T_{t1+t2+t3} ->
                    //   +( T_{t1+t2+t3}, T_{t1+t2+t3} ) | T_{t1} | T_{t2} | T_{t3}
                    // where we write T_t to denote "the type that abstracts
                    // term t". Notice this construction allows to abstract
                    // subsets of the factors of t1+t2+t3. This is
                    // particularly helpful for terms t1+...+tn for large n,
                    // where we would like to consider binary applications of
                    // +.
                    for (j, arg) in argSet.iter().enumerate() {
                        let argListc = vec![arg.clone()];
                        let sscs = format!("C_factor_{i}_{j}");
                        // ID function is not printed and does not count
                        // towards weight
                        sdts[i].addConstructor(&lambdaOp, &sscs, &argListc, Some(0));
                    }
                    // recursive apply
                    let recType = cterm_to_utype[ct].clone();
                    let argListc = vec![recType.clone(), recType];
                    let mut ssc = stringstream::new();
                    stream!(&mut ssc, "C_", i, "_rec_", &op);
                    sdts[i].addConstructor(&op, &ssc.str(), &argListc, None);
                } else {
                    let mut ssc = stringstream::new();
                    stream!(&mut ssc, "C_", i, "_", &op);
                    sdts[i].addConstructor(&op, &ssc.str(), &argList, None);
                }
            }
            Assert!(sdts[i].getNumConstructors() > 0);
            sdts[i].initializeDatatype(&ctt, &sygusVarList, false, false);
        }

        // extract the datatypes
        let datatypes: Vec<DType> = sdts.iter().map(|s| s.getDatatype().clone()).collect();
        let types = nm.mkMutualDatatypeTypes(&datatypes);
        Assert!(types.len() == datatypes.len());
        let mut subtermTypes: BTreeMap<Node, TypeNode> = BTreeMap::new();
        for (ct, ty) in cterms.iter().zip(types.iter()) {
            subtermTypes.insert(ct.clone(), ty.clone());
        }

        // we now are ready to create the "top-level" types
        for (t, tcs) in &t_cterms {
            let mut ss = stringstream::new();
            stream!(&mut ss, "T_", t);
            let mut sdttl = SygusDatatype::new(&ss.str());
            let tbv = NodeManager::mkBoundVar_type(t);
            // the operator of each constructor is a no-op
            let lambdaOp = nm.mkNode(
                Kind::LAMBDA,
                vec![nm.mkNode(Kind::BOUND_VAR_LIST, vec![tbv.clone()]), tbv],
            );
            for (i, n) in tcs.iter().enumerate() {
                // add constructor that encodes abstractions of this subterm
                Assert!(subtermTypes.contains_key(n));
                let argList = vec![subtermTypes[n].clone()];
                let ssc = format!("Ctl_{i}");
                // the no-op should not be printed, hence we pass an empty
                // callback
                sdttl.addConstructor(&lambdaOp, &ssc, &argList, Some(0));
            }
            // set that this is a sygus datatype
            sdttl.initializeDatatype(t, &sygusVarList, false, false);
            let dttl = sdttl.getDatatype();
            let tlt = nm.mkDatatypeType(dttl);
            tlGrammarTypes.insert(t.clone(), tlt);
        }
        tlGrammarTypes
    }
}

impl PreprocessingPass for SynthRewRulesPass {
    fn PreprocessingPass_data(&self) -> &PreprocessingPass_data {
        &self.base
    }

    fn applyInternal(
        &self,
        _assertionsToPreprocess: &mut AssertionPipeline,
    ) -> PreprocessingPassResult {
        PreprocessingPassResult::NO_CONFLICT
    }
}
