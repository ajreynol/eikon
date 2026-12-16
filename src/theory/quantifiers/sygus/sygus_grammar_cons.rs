//! Port of src/theory/quantifiers/sygus/sygus_grammar_cons.{h,cpp}.
//!
//! Class for constructing default sygus grammars.
//!
//! eikon: the static class is a unit struct with associated functions; the
//! overloads that take terminal rules are `mkDefaultSygusType_trules` and
//! `mkDefaultGrammar_trules`, and the one of `addRuleTo` that takes an
//! operator is `addRuleTo_op`.
//!
//! Left out, for what safe mode excludes: the rules, constants and types for
//! floating-point and rounding-mode types (safe mode refuses them);
//! the partial applications of `--sygus-grammar-ho-partial`, an expert
//! option that cvc5 never sets (so always false); the test of
//! `--arrays-exp` before a constant array, an expert option eikon does not
//! have (always false); and the test of `isHigherOrder()` before an equality
//! on functions, as eikon's LogicInfo rejects higher-order logic
//! (docs/porting.md, "Logic names"). The `Trace` statements are not ported.
//!
//! `mkEmptyGrammar` collects the types of the grammar in a hash set and
//! makes a non-terminal for each, in the set's order after the range type;
//! eikon's order is that of its own hash set (docs/porting.md, "Hash tables
//! iterate in their own order").

use std::collections::BTreeMap;

use crate::expr::node::Node;
use crate::expr::node_algorithm as expr;
use crate::expr::node_manager::NodeManager;
use crate::expr::sygus_grammar::SygusGrammar;
use crate::expr::type_node::TypeNode;
use crate::options::quantifiers_options::{SygusGrammarConsMode, SygusUnifPiMode};
use crate::smt::env::Env;
use crate::theory::bv::theory_bv_utils as bv;
use crate::theory::strings::word::Word;
use crate::util::hash::HashSet;
use crate::util::rational::Rational;
use crate::util::string::String as CvcString;
use crate::{Assert, Kind, Warning};

/// Number of stages of grammar construction
const s_nstages: usize = 2;

/// Utilities for constructing default sygus grammars.
pub struct SygusGrammarCons;

impl SygusGrammarCons {
    /// Make the default sygus datatype type corresponding to builtin type
    /// range for a function-to-synthesize whose argument list is bvl, with
    /// all variables of bvl as terminal rules.
    pub fn mkDefaultSygusType(env: &Env, range: &TypeNode, bvl: &Node) -> TypeNode {
        let mut g = Self::mkDefaultGrammar(env, range, bvl);
        g.resolve(Some(true))
    }

    /// Same as above, with the given terminal rules.
    pub fn mkDefaultSygusType_trules(
        env: &Env,
        range: &TypeNode,
        bvl: &Node,
        trules: &[Node],
    ) -> TypeNode {
        let mut g = Self::mkDefaultGrammar_trules(env, range, bvl, trules);
        g.resolve(Some(true))
    }

    /// Make the default grammar, with all variables of bvl as terminal rules.
    pub fn mkDefaultGrammar(env: &Env, range: &TypeNode, bvl: &Node) -> SygusGrammar {
        // default, include all variables as terminal rules
        let mut trules: Vec<Node> = Vec::new();
        if !bvl.isNull() {
            Assert!(bvl.getKind() == Kind::BOUND_VAR_LIST);
            for v in bvl.begin() {
                trules.push(Node::from(v));
            }
        }
        Self::mkDefaultGrammar_trules(env, range, bvl, &trules)
    }

    /// Make the default grammar for range, with the given terminal rules.
    pub fn mkDefaultGrammar_trules(
        env: &Env,
        range: &TypeNode,
        bvl: &Node,
        trules: &[Node],
    ) -> SygusGrammar {
        let nm = env.getNodeManager();
        let mut g = Self::mkEmptyGrammar(env, range, bvl, trules);
        let typeToNtSym = Self::getTypeToNtSymMap(&g);

        // get the non-terminal for Booleans
        let mut ntSymBool = Node::null();
        let btype = nm.booleanType();
        if let Some(syms) = typeToNtSym.get(&btype) {
            Assert!(!syms.is_empty());
            ntSymBool = syms[0].clone();
        }
        let mut trulesAll: Vec<Node> = trules.to_vec();

        // Special case: functions can use a lambda at top-level.
        // Note we do this only for functions at top-level. This ensures we do
        // not enumerate any terms with free variables since the only
        // non-terminal production rule for this grammar will be (lambda X. A)
        // for non-terminal symbol A, where A may have free variables bound in
        // X.
        if range.isFunction() {
            let ntsymF = typeToNtSym.get(range).map(|s| s[0].clone());
            Assert!(ntsymF.is_some());
            let ntsymF = ntsymF.unwrap_or_default();
            let mut vars: Vec<Node> = Vec::new();
            let argTypes = range.getArgTypes();
            for tn in &argTypes {
                let v = NodeManager::mkBoundVar_type(tn);
                vars.push(v.clone());
                // add variable as a terminal
                trulesAll.push(v);
            }
            let rtn = range.getRangeType();
            let ntsymR = typeToNtSym.get(&rtn).map(|s| s[0].clone());
            Assert!(ntsymR.is_some());
            let ntsymR = ntsymR.unwrap_or_default();
            let lam = nm.mkNode(
                Kind::LAMBDA,
                (&nm.mkNode(Kind::BOUND_VAR_LIST, &vars), &ntsymR),
            );
            // add the lambda
            g.addRule(&ntsymF, &lam);
        }

        // add the terminal rules
        for r in &trulesAll {
            let rt = r.getType(None);
            if !rt.isFirstClass() {
                continue;
            }
            if let Some(syms) = typeToNtSym.get(&rt) {
                Assert!(!syms.is_empty());
                g.addRule(&syms[0], r);
            }
        }
        for i in 0..s_nstages {
            for (gtn, syms) in &typeToNtSym {
                Assert!(!syms.is_empty());
                // add rules for each type
                Self::addDefaultRulesTo(env, &mut g, &syms[0], &typeToNtSym, i);
                // add predicates for the type to the Boolean grammar if it
                // exists
                if i == 0 && !gtn.isBoolean() && !ntSymBool.isNull() {
                    Self::addDefaultPredicateRulesTo(
                        env,
                        &mut g,
                        &syms[0],
                        &ntSymBool,
                        &typeToNtSym,
                    );
                }
            }
        }
        // Remove disjunctive rules (ITE, OR) if specified. This option is set
        // to false internally for abduction queries.
        if !env.getOptions().borrow().quantifiers().sygusGrammarUseDisj {
            let ntSyms = g.getNtSyms().clone();
            for sym in &ntSyms {
                let toErase: Vec<Node> = g
                    .getRulesFor(sym)
                    .iter()
                    .filter(|r| r.getKind() == Kind::OR || r.getKind() == Kind::ITE)
                    .cloned()
                    .collect();
                for r in &toErase {
                    g.removeRule(sym, r);
                }
            }
        }
        g
    }

    /// Make an empty grammar, whose non-terminals are one for each type
    /// collected from range and the terminal rules (the range type first),
    /// with more for some types.
    fn mkEmptyGrammar(env: &Env, range: &TypeNode, bvl: &Node, trules: &[Node]) -> SygusGrammar {
        let nm = env.getNodeManager();
        // get the variables
        let mut vars: Vec<Node> = Vec::new();
        if !bvl.isNull() {
            Assert!(bvl.getKind() == Kind::BOUND_VAR_LIST);
            for v in bvl.begin() {
                vars.push(Node::from(v));
            }
        }
        // collect the types we are considering, which is all component types
        // of the range type and the initial terminal rules. We also always
        // include Bool.
        let mut types: HashSet<TypeNode> = HashSet::default();
        for r in trules {
            let rt = r.getType(None);
            // constants don't contribute anything by themselves. Non-first-
            // class operators like datatype constructors/selectors/testers are
            // added by the default grammar rules directly and should not
            // induce their own non-terminals.
            if !r.isConst() && rt.isFirstClass() {
                Self::collectTypes(&nm, &rt, &mut types);
            }
        }
        Self::collectTypes(&nm, range, &mut types);
        // always include Boolean
        let btype = nm.booleanType();
        types.insert(btype);
        // the range type comes first
        let mut tvec: Vec<TypeNode> = vec![range.clone()];
        for t in &types {
            if t != range {
                tvec.push(t.clone());
            }
        }

        // construct the non-terminals
        let mut ntSyms: Vec<Node> = Vec::new();
        let tsgcm = env.getOptions().borrow().quantifiers().sygusGrammarConsMode;
        let mut keep: Vec<Node> = Vec::new();
        for t in &tvec {
            // use fresh variable, to ensure the name below is unique
            let mut an = NodeManager::mkBoundVar_type(t);
            keep.push(an.clone());
            let tname = if t.getNumChildren() > 0 {
                crate::expr::kind::kindToString(t.getKind())
            } else {
                t.toString()
            };
            let a = NodeManager::mkBoundVar(&format!("A_{}_{}", tname, an.getId()), t);
            ntSyms.push(a);
            // Some types require more than one non-terminal. Handle these
            // cases here.
            if t.isReal() {
                an = NodeManager::mkBoundVar_type(t);
                keep.push(an.clone());
                // the positive real constant grammar, for denominators
                let apc = NodeManager::mkBoundVar(&format!("A_Real_PosC_{}", an.getId()), t);
                ntSyms.push(apc);
            }
            if (tsgcm == SygusGrammarConsMode::ANY_TERM
                || tsgcm == SygusGrammarConsMode::ANY_TERM_CONCISE)
                && t.isRealOrInt()
            {
                an = NodeManager::mkBoundVar_type(t);
                keep.push(an.clone());
                // construction of the any-term grammar requires an auxiliary
                // "any constant".
                let aac =
                    NodeManager::mkBoundVar(&format!("A_{}_AnyC_{}", t.toString(), an.getId()), t);
                ntSyms.push(aac);
            }
        }

        // contruct the grammar
        SygusGrammar::new(&vars, &ntSyms)
    }

    /// Collect the types that the grammar for range uses (range, its
    /// component types, the subfield types of a datatype, ...).
    fn collectTypes(nm: &NodeManager, range: &TypeNode, types: &mut HashSet<TypeNode>) {
        if types.contains(range) {
            return;
        }
        types.insert(range.clone());
        if range.isDatatype() {
            // special case: datatypes we add itself and its subfield types,
            // taking into account parametric datatypes
            let dt = range.getDType();
            for i in 0..dt.getNumConstructors() {
                // get the specialized constructor type, which accounts for
                // parametric datatypes
                let ctn = dt.index(i).getInstantiatedConstructorType(range);
                let argTypes = ctn.getArgTypes();
                for at in &argTypes {
                    Self::collectTypes(nm, at, types);
                }
            }
            return;
        } else if range.isUninterpretedSort() {
            // special case: uninterpreted sorts (which include sorts
            // constructed from uninterpreted sort constructors), we only add
            // the sort itself.
            return;
        }
        // otherwise, get the component types
        for i in 0..range.getNumChildren() {
            Self::collectTypes(nm, &range.index(i), types);
        }
        // add further types based on theory symbols
        if range.isStringLike() {
            // theory of strings shares the integer type, e.g. for length
            let intType = nm.integerType();
            types.insert(intType);
        }
    }

    /// Add the default rules for the non-terminal ntSym to g, at the given
    /// stage of the construction (0: constants and operators, 1: rules that
    /// need the others, and ITE).
    fn addDefaultRulesTo(
        env: &Env,
        g: &mut SygusGrammar,
        ntSym: &Node,
        typeToNtSym: &BTreeMap<TypeNode, Vec<Node>>,
        stage: usize,
    ) {
        let tn = ntSym.getType(None);
        let prevRules: Vec<Node> = g.getRulesFor(ntSym).clone();
        let nm = env.getNodeManager();
        let (mut tsgcm, sygusUnifPi) = {
            let opts = env.getOptions();
            let opts = opts.borrow();
            (
                opts.quantifiers().sygusGrammarConsMode,
                opts.quantifiers().sygusUnifPi,
            )
        };
        // add constants
        if stage == 0 {
            if (tsgcm == SygusGrammarConsMode::ANY_TERM
                || tsgcm == SygusGrammarConsMode::ANY_TERM_CONCISE)
                && !tn.isRealOrInt()
            {
                // If the type does not support any term, we do any constant
                // instead. We also fall back on any constant construction if
                // the type has no constructors at this point (e.g. it simply
                // encodes all constants).
                tsgcm = SygusGrammarConsMode::ANY_CONST;
            }
            if tsgcm == SygusGrammarConsMode::ANY_CONST && tn.isBoolean() {
                tsgcm = SygusGrammarConsMode::SIMPLE;
            }
            let mut consts: Vec<Node> = Vec::new();
            Self::mkSygusConstantsForType(env, &tn, &mut consts);
            if tsgcm == SygusGrammarConsMode::ANY_CONST {
                // Use the any constant constructor. Notice that for types
                // that don't have constants (e.g. uninterpreted or function
                // types), we don't add this constructor.
                if !consts.is_empty() {
                    g.addAnyConstant(ntSym, &tn);
                }
            } else {
                for c in &consts {
                    // if the constant is not already there
                    if !prevRules.contains(c) {
                        g.addRule(ntSym, c);
                    }
                }
            }
            // add the operators
            if tn.isRealOrInt() {
                let arithNtSym: Vec<Node> = typeToNtSym.get(&tn).cloned().unwrap_or_default();
                // we delay construction until the next phase if considering
                // the any term grammar
                if tsgcm != SygusGrammarConsMode::ANY_TERM
                    && tsgcm != SygusGrammarConsMode::ANY_TERM_CONCISE
                {
                    let cargsBin = vec![tn.clone(), tn.clone()];
                    // Add ADD, SUB
                    for kind in [Kind::ADD, Kind::SUB] {
                        Self::addRuleTo(&nm, g, typeToNtSym, kind, &cargsBin);
                    }
                    if tn.isReal() {
                        // in case of mixed arithmetic, include conversion
                        // TO_REAL
                        Assert!(arithNtSym.len() >= 2);
                        // add rule for constant division
                        let ntSymPosC = &arithNtSym[1];
                        let divRule = nm.mkNode(Kind::DIVISION, (ntSym, ntSymPosC));
                        g.addRule(ntSym, &divRule);
                    }
                }
                if tn.isReal() {
                    Assert!(arithNtSym.len() >= 2);
                    let ntSymPosC = &arithNtSym[1];
                    // add the rules for positive constants
                    let one = nm.mkConstReal(&Rational::from(1));
                    g.addRule(ntSymPosC, &one);
                    let rulePlusOne = nm.mkNode(Kind::ADD, (ntSymPosC, &one));
                    g.addRule(ntSymPosC, &rulePlusOne);
                }
            } else if tn.isBitVector() {
                // unary ops
                let cargsUnary = vec![tn.clone()];
                for kind in [Kind::BITVECTOR_NOT, Kind::BITVECTOR_NEG] {
                    Self::addRuleTo(&nm, g, typeToNtSym, kind, &cargsUnary);
                }
                // binary ops
                let bin_kinds = [
                    Kind::BITVECTOR_AND,
                    Kind::BITVECTOR_OR,
                    Kind::BITVECTOR_XOR,
                    Kind::BITVECTOR_ADD,
                    Kind::BITVECTOR_SUB,
                    Kind::BITVECTOR_MULT,
                    Kind::BITVECTOR_UDIV,
                    Kind::BITVECTOR_UREM,
                    Kind::BITVECTOR_SDIV,
                    Kind::BITVECTOR_SREM,
                    Kind::BITVECTOR_SHL,
                    Kind::BITVECTOR_LSHR,
                    Kind::BITVECTOR_ASHR,
                ];
                let cargsBinary = vec![tn.clone(), tn.clone()];
                for kind in bin_kinds {
                    Self::addRuleTo(&nm, g, typeToNtSym, kind, &cargsBinary);
                }
            } else if tn.isStringLike() {
                // concatenation
                let cargsBinary = vec![tn.clone(), tn.clone()];
                Self::addRuleTo(&nm, g, typeToNtSym, Kind::STRING_CONCAT, &cargsBinary);
                // length
                let cargsLen = vec![tn.clone()];
                Self::addRuleTo(&nm, g, typeToNtSym, Kind::STRING_LENGTH, &cargsLen);
                if tn.isSequence() {
                    let etype = tn.getSequenceElementType();
                    let cargsSeqUnit = vec![etype];
                    Self::addRuleTo(&nm, g, typeToNtSym, Kind::SEQ_UNIT, &cargsSeqUnit);
                }
            } else if tn.isArray() {
                let indexType = tn.getArrayIndexType();
                let elemType = tn.getArrayConstituentType();
                // add (store ArrayType IndexType ConstituentType)
                let cargsStore = vec![tn.clone(), indexType.clone(), elemType];
                Self::addRuleTo(&nm, g, typeToNtSym, Kind::STORE, &cargsStore);
                // add to constituent type : (select ArrayType IndexType)
                let cargsSelect = vec![tn.clone(), indexType];
                Self::addRuleTo(&nm, g, typeToNtSym, Kind::SELECT, &cargsSelect);
            } else if tn.isSet() {
                let etype = tn.getSetElementType();
                // add for singleton
                let cargsSingleton = vec![etype];
                Self::addRuleTo(&nm, g, typeToNtSym, Kind::SET_SINGLETON, &cargsSingleton);
                // add for union, difference, intersection
                let cargsBinary = vec![tn.clone(), tn.clone()];
                for kind in [Kind::SET_UNION, Kind::SET_INTER, Kind::SET_MINUS] {
                    Self::addRuleTo(&nm, g, typeToNtSym, kind, &cargsBinary);
                }
            } else if tn.isDatatype() {
                let dt = tn.getDType();
                for l in 0..dt.getNumConstructors() {
                    let dc = dt.index(l);
                    let mut cop = dc.getConstructor();
                    let tspec = dc.getInstantiatedConstructorType(&tn);
                    // must specialize if a parametric datatype
                    if dt.isParametric() {
                        cop = dc.getInstantiatedConstructor(&tn);
                    }
                    let mut cargsCons: Vec<TypeNode> = Vec::new();
                    // iterate over the arguments of the specialized
                    // constructor type, which accounts for parametric
                    // datatypes
                    let tsargs = tspec.getArgTypes();
                    for (j, tsarg) in tsargs.iter().enumerate() {
                        cargsCons.push(tsarg.clone());
                        // add to the selector type the selector operator
                        let cargsSel = vec![tn.clone()];
                        let sel = dc.getSelector(j);
                        Self::addRuleTo_op(
                            &nm,
                            g,
                            typeToNtSym,
                            Kind::APPLY_SELECTOR,
                            &sel,
                            &cargsSel,
                        );
                    }
                    Self::addRuleTo_op(
                        &nm,
                        g,
                        typeToNtSym,
                        Kind::APPLY_CONSTRUCTOR,
                        &cop,
                        &cargsCons,
                    );
                }
            } else if tn.isFunction() {
                let cargs = tn.getArgTypes();
                // add APPLY_UF for the previous rules added (i.e. the
                // function variables)
                let ntSyms = g.getNtSyms().clone();
                for r in &prevRules {
                    // Skip the rule (lambda X. A) that mkDefaultGrammar adds
                    // for a function at top-level. It is not a function
                    // variable: the non-terminal A would be in the operator of
                    // the application, where it is not replaced when the rule
                    // is turned into a sygus constructor, so that the terms of
                    // the grammar would have A as a free variable.
                    if r.getKind() == Kind::LAMBDA && ntSyms.iter().any(|s| *s == r[1]) {
                        continue;
                    }
                    Self::addRuleTo_op(&nm, g, typeToNtSym, Kind::APPLY_UF, r, &cargs);
                }
                // eikon: --sygus-grammar-ho-partial is always false (see the
                // header)
            } else if tn.isUninterpretedSort() || tn.isBoolean() {
                // do nothing
            } else {
                Warning!(
                    "Warning: No implementation for default Sygus grammar of type ",
                    tn.toString(),
                    "\n"
                );
            }
        } else if stage == 1 {
            // add the operators
            if tn.isRealOrInt() {
                let arithNtSym: Vec<Node> = typeToNtSym.get(&tn).cloned().unwrap_or_default();
                let cargsBin = vec![tn.clone(), tn.clone()];

                if tsgcm == SygusGrammarConsMode::ANY_TERM
                    || tsgcm == SygusGrammarConsMode::ANY_TERM_CONCISE
                {
                    // whether we will use the polynomial grammar
                    let mut polynomialGrammar = tsgcm == SygusGrammarConsMode::ANY_TERM_CONCISE;
                    // We have initialized the given type sdts[i], which should
                    // now contain a constructor for each relevant arithmetic
                    // term/variable. We now construct a sygus datatype of one
                    // of the following two forms.
                    //
                    // (1) The "sum of monomials" grammar:
                    //   I -> C*x1 | ... | C*xn | C | I + I | ite( B, I, I )
                    //   C -> any_constant
                    // where x1, ..., xn are the arithmetic terms/variables
                    // (non-arithmetic builtin operators) terms we have
                    // considered thus far.
                    //
                    // (2) The "polynomial" grammar:
                    //   I -> C*x1 + ... + C*xn + C | ite( B, I, I )
                    //   C -> any_constant
                    //
                    // The advantage of the first is that it allows for sums of
                    // terms constructible from other theories that share sorts
                    // with arithmetic, e.g.
                    //   c1*str.len(x) + c2*str.len(y)
                    // The advantage of the second is that there are fewer
                    // constructors, and hence may be more efficient.
                    let ntSymAnyC = arithNtSym.last().cloned().unwrap_or_default();
                    let mut mons: Vec<Node> = Vec::new();
                    for r in &prevRules {
                        if r.isConst() {
                            continue;
                        }
                        // don't use polynomial grammar if there is a term with
                        // arguments
                        if r.getNumChildren() > 0 {
                            polynomialGrammar = false;
                        }
                        // make the monomial
                        let mon = nm.mkNode(Kind::MULT, (&ntSymAnyC, r));
                        mons.push(mon);
                    }
                    mons.push(ntSymAnyC.clone());
                    // clear the rules
                    for r in &prevRules {
                        g.removeRule(ntSym, r);
                    }
                    // if polynomail grammar
                    if polynomialGrammar {
                        // add single rule for the sum
                        let sum = if mons.len() == 1 {
                            mons[0].clone()
                        } else {
                            nm.mkNode(Kind::ADD, &mons)
                        };
                        g.addRule(ntSym, &sum);
                    } else {
                        // add each monomial as a rule
                        for m in &mons {
                            if *m == ntSymAnyC {
                                g.addAnyConstant(ntSym, &tn);
                            } else {
                                g.addRule(ntSym, m);
                            }
                        }
                        Self::addRuleTo(&nm, g, typeToNtSym, Kind::ADD, &cargsBin);
                    }
                    // initialize the any-constant grammar
                    Assert!(arithNtSym.len() >= 2);
                    g.addAnyConstant(&ntSymAnyC, &tn);
                }
            } else if tn.isBoolean() {
                // only add connectives if non-trivial
                let triv = prevRules.iter().all(|r| r.isConst());
                // if trivial, don't add any further constructors
                if triv {
                    return;
                }
                for k in [Kind::NOT, Kind::AND, Kind::OR] {
                    let mut cargs = vec![tn.clone()];
                    if k != Kind::NOT {
                        cargs.push(tn.clone());
                    }
                    Self::addRuleTo(&nm, g, typeToNtSym, k, &cargs);
                }
            }

            if g.getRulesFor(ntSym).is_empty() {
                // if there are not constructors yet by this point, which can
                // happen, e.g. for unimplemented types that have no variables
                // in the argument list of the function-to-synthesize, create a
                // fresh ground term
                g.addRule(ntSym, &NodeManager::mkGroundTerm(&tn));
            }
            // now, ITE which always comes last
            let mut considerIte = true;
            if tn.isBoolean() {
                // don't consider ITE for Booleans, unless unif-pi is enabled
                // (to allow decision tree learning) and the grammar is
                // non-trivial.
                considerIte = false;
                if !prevRules.is_empty() && sygusUnifPi != SygusUnifPiMode::NONE {
                    considerIte = true;
                }
            }
            if considerIte {
                let btype = nm.booleanType();
                let cargsIte = vec![btype, tn.clone(), tn.clone()];
                Self::addRuleTo(&nm, g, typeToNtSym, Kind::ITE, &cargsIte);
            }
        }
    }

    /// Add the default predicates on the type of ntSym (equality, and the
    /// type's own predicates) to the Boolean non-terminal ntSymBool.
    fn addDefaultPredicateRulesTo(
        env: &Env,
        g: &mut SygusGrammar,
        ntSym: &Node,
        ntSymBool: &Node,
        typeToNtSym: &BTreeMap<TypeNode, Vec<Node>>,
    ) {
        let nm = env.getNodeManager();
        Assert!(!ntSym.getType(None).isBoolean());
        Assert!(ntSymBool.getType(None).isBoolean());
        let tn = ntSym.getType(None);

        let cargsBin = vec![tn.clone(), tn.clone()];

        let mut realIntZeroArg = false;
        if tn.isRealOrInt() {
            realIntZeroArg = env.getOptions().borrow().quantifiers().sygusGrammarConsMode
                == SygusGrammarConsMode::ANY_TERM_CONCISE;
        }

        // Add equality per type, if first class. We omit function equality
        // if not higher-order.
        // eikon: the logic is never higher-order (see the header)
        if tn.isFirstClass() && !tn.isFunction() {
            if realIntZeroArg {
                // optimization: consider (= x 0)
                let rule = nm.mkNode(
                    Kind::EQUAL,
                    (
                        ntSym,
                        &NodeManager::mkConstRealOrInt_type(&tn, &Rational::from(0)),
                    ),
                );
                g.addRule(ntSymBool, &rule);
            } else {
                Self::addRuleTo(&nm, g, typeToNtSym, Kind::EQUAL, &cargsBin);
            }
        }

        // type specific predicates
        if tn.isRealOrInt() {
            if realIntZeroArg {
                // optimization: consider (<= 0 ntSym)
                let rule = nm.mkNode(
                    Kind::LEQ,
                    (
                        &NodeManager::mkConstRealOrInt_type(&tn, &Rational::from(0)),
                        ntSym,
                    ),
                );
                g.addRule(ntSymBool, &rule);
            } else {
                Self::addRuleTo(&nm, g, typeToNtSym, Kind::LEQ, &cargsBin);
            }
        } else if tn.isBitVector() {
            Self::addRuleTo(&nm, g, typeToNtSym, Kind::BITVECTOR_ULT, &cargsBin);
        } else if tn.isDatatype() {
            // add for testers
            let dt = tn.getDType();
            let cargsTester = vec![tn.clone()];
            for kind in 0..dt.getNumConstructors() {
                let t = dt.index(kind).getTester();
                Self::addRuleTo_op(&nm, g, typeToNtSym, Kind::APPLY_TESTER, &t, &cargsTester);
            }
        } else if tn.isSet() {
            // add for member
            let etype = tn.getSetElementType();
            let cargsMember = vec![etype, tn.clone()];
            Self::addRuleTo(&nm, g, typeToNtSym, Kind::SET_MEMBER, &cargsMember);
        }
    }

    /// Make the sygus constants of the given type, e.g. 0 and 1 for Int, and
    /// add them to ops.
    pub fn mkSygusConstantsForType(env: &Env, r#type: &TypeNode, ops: &mut Vec<Node>) {
        let nm = env.getNodeManager();
        if r#type.isRealOrInt() {
            ops.push(NodeManager::mkConstRealOrInt_type(
                r#type,
                &Rational::from(0),
            ));
            ops.push(NodeManager::mkConstRealOrInt_type(
                r#type,
                &Rational::from(1),
            ));
        } else if r#type.isBitVector() {
            let size = r#type.getBitVectorSize();
            ops.push(bv::utils::mkZero(&nm, size));
            ops.push(bv::utils::mkOne(&nm, size));
        } else if r#type.isBoolean() {
            ops.push(nm.mkConst(&true));
            ops.push(nm.mkConst(&false));
        } else if r#type.isStringLike() {
            ops.push(Word::mkEmptyWord(r#type));
            if r#type.isString() {
                // string-only
                // Dummy character "A". This is not necessary for sequences
                // which have the generic constructor seq.unit.
                ops.push(nm.mkConst(&CvcString::new_str("A", None)));
            }
        } else if r#type.isArray() || r#type.isSet() {
            // generate constant array over the first element of the
            // constituent type
            let c = NodeManager::mkGroundTerm(r#type);
            // note that c should never contain an uninterpreted sort value
            Assert!(!expr::hasSubtermKind(Kind::UNINTERPRETED_SORT_VALUE, &c));
            // don't use array constants if arraysExp is false
            // eikon: --arrays-exp is always false (see the header)
            if expr::hasSubtermKind(Kind::STORE_ALL, &c) {
                return;
            }
            ops.push(c);
        }
    }

    /// Get the map from types to the non-terminals of g of that type.
    fn getTypeToNtSymMap(g: &SygusGrammar) -> BTreeMap<TypeNode, Vec<Node>> {
        let mut typeToNtSym: BTreeMap<TypeNode, Vec<Node>> = BTreeMap::new();
        for s in g.getNtSyms() {
            let stn = s.getType(None);
            typeToNtSym.entry(stn).or_default().push(s.clone());
        }
        typeToNtSym
    }

    /// Add the rule of kind k whose arguments are the first non-terminals of
    /// the types args, to the first non-terminal of its type, if they exist.
    /// Returns whether the rule was added.
    fn addRuleTo(
        nm: &NodeManager,
        g: &mut SygusGrammar,
        typeToNtSym: &BTreeMap<TypeNode, Vec<Node>>,
        k: Kind,
        args: &[TypeNode],
    ) -> bool {
        Self::addRuleTo_op(nm, g, typeToNtSym, k, &Node::null(), args)
    }

    /// Same as above, with the operator op (if not null) first.
    fn addRuleTo_op(
        nm: &NodeManager,
        g: &mut SygusGrammar,
        typeToNtSym: &BTreeMap<TypeNode, Vec<Node>>,
        k: Kind,
        op: &Node,
        args: &[TypeNode],
    ) -> bool {
        let mut children: Vec<Node> = Vec::new();
        if !op.isNull() {
            children.push(op.clone());
        }
        for a in args {
            let Some(syms) = typeToNtSym.get(a) else {
                return false;
            };
            Assert!(!syms.is_empty());
            children.push(syms[0].clone());
        }
        let rule = nm.mkNode(k, &children);
        let rtn = rule.getType(None);
        let Some(syms) = typeToNtSym.get(&rtn) else {
            return false;
        };
        Assert!(!syms.is_empty());
        g.addRule(&syms[0], &rule);
        true
    }
}
