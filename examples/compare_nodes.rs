//! eikon's side of scripts/compare-nodes: runs a script of node operations on
//! eikon's NodeManager and prints the id of each node it makes.
//! scripts/compare-nodes.cpp is cvc5's side, and describes the script.

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::hash::Hash;
use std::io::{BufRead, Write};
use std::rc::Rc;

use eikon::base::exception::catch;
use eikon::base::listener::Listener;
use eikon::base::ostream::stringstream;
use eikon::context::cdhashmap::CDHashMap;
use eikon::context::cdhashset::CDHashSet;
use eikon::context::cdinsert_hashmap::CDInsertHashMap;
use eikon::context::cdlist::CDList;
use eikon::context::cdo::CDO;
use eikon::context::cdqueue::CDQueue;
use eikon::context::context::Context;
use eikon::expr::VarNameAttr;
use eikon::expr::aci_norm as ac;
use eikon::expr::algorithm::flatten::canFlatten;
use eikon::expr::dtype::DType;
use eikon::expr::dtype_cons::DTypeConstructor;
use eikon::expr::elim_shadow_converter::ElimShadowNodeConverter;
use eikon::expr::node::TypeCheckingExceptionPrivate;
use eikon::expr::node_converter::{NodeConverter, NodeConverter_data};
use eikon::expr::subtype_elim_node_converter::SubtypeElimNodeConverter;
use eikon::expr::sygus_grammar::SygusGrammar;
use eikon::options::io_utils;
use eikon::options::language::Language;
use eikon::options::options::Options;
use eikon::options::printer_options::ModelUninterpPrintMode;
use eikon::options::quantifiers_options::{
    IteLiftQuantMode, MiniscopeQuantMode, PrenexQuantMode, UserPatMode,
};
use eikon::options::theory_options::TheoryOfMode;
use eikon::smt::model::Model;
use eikon::theory::QuantPhaseReq;
use eikon::theory::arith::arith_poly_norm::PolyNorm;
use eikon::theory::arith::arith_rewriter::{ArithRewriter, flattenAndCollectSum};
use eikon::theory::arith::arith_subs::{ArithSubs, ArithSubsTermContext};
use eikon::theory::arith::arith_utilities::castToReal;
use eikon::theory::arith::rewriter::addition as aa;
use eikon::theory::arith::rewriter::node_utils as an;
use eikon::theory::arith::rewriter::ordering::{LeafNodeComparator, TermComparator};
use eikon::theory::arith::rewriter::rewrite_atom as ar;
use eikon::theory::arrays::theory_arrays_rewriter::TheoryArraysRewriter;
use eikon::theory::booleans::theory_bool_rewriter::TheoryBoolRewriter;
use eikon::theory::builtin::generic_op::GenericOp;
use eikon::theory::builtin::theory_builtin_rewriter::TheoryBuiltinRewriter;
use eikon::theory::bv::theory_bv_rewrite_rules::*;
use eikon::theory::bv::theory_bv_rewriter::TheoryBVRewriter;
use eikon::theory::datatypes::datatypes_rewriter::DatatypesRewriter;
use eikon::theory::datatypes::project_op::ProjectOp;
use eikon::theory::datatypes::tuple_utils::TupleUtils;
use eikon::theory::datatypes::utils;
use eikon::theory::evaluator::Evaluator;
use eikon::theory::inference_id::InferenceId;
use eikon::theory::quantifiers::bv_inverter::BvInverter;
use eikon::theory::quantifiers::bv_inverter_utils as bi;
use eikon::theory::quantifiers::quant_split::QuantDSplit;
use eikon::theory::quantifiers::quantifiers_attributes::{
    QAttributes, QuantAttributes, mkNamedQuant,
};
use eikon::theory::quantifiers::quantifiers_rewriter::QuantifiersRewriter;
use eikon::theory::quantifiers::term_util::QuantIdNumAttribute;
use eikon::theory::quantifiers::term_util::{InstConstantAttribute, TermUtil};
use eikon::theory::rewriter::Rewriter;
use eikon::theory::sets::normal_form::NormalForm;
use eikon::theory::sets::theory_sets_rewriter::TheorySetsRewriter;
use eikon::theory::strings::arith_entail::ArithEntail;
use eikon::theory::strings::regexp_entail::RegExpEntail;
use eikon::theory::strings::rewrites::Rewrite;
use eikon::theory::strings::sequences_stats::SequencesStatistics;
use eikon::theory::strings::skolem_cache::{SkolemCache, StringSkolemId};
use eikon::theory::strings::strings_entail::StringsEntail;
use eikon::theory::strings::strings_rewriter::StringsRewriter;
use eikon::theory::strings::utils as su;
use eikon::theory::strings::word::Word;
use eikon::theory::theory::Theory;
use eikon::theory::theory_id::{
    THEORY_ARITH, THEORY_ARRAYS, THEORY_BOOL, THEORY_BV, THEORY_DATATYPES, THEORY_LAST,
    THEORY_QUANTIFIERS, THEORY_SETS, THEORY_STRINGS, THEORY_UF, TheoryId,
};
use eikon::theory::theory_rewriter::{TheoryRewriteCtx, TheoryRewriter};
use eikon::theory::uf::theory_uf_rewriter::TheoryUfRewriter;
use eikon::theory::{ArithMSum, TypeEnumerator};
use eikon::theory::{SygusAttribute, SygusSideConditionAttribute};
use eikon::util::hash::HashMap;
use eikon::util::resource_manager::{Resource, ResourceManager};
use eikon::util::statistics_registry::StatisticsRegistry;
use eikon::util::statistics_stats::{AverageStat, HistogramStat, IntStat};
use eikon::{
    BitVector, BitVectorBit, BitVectorExtract, BitVectorRepeat, BitVectorRotateLeft,
    BitVectorRotateRight, BitVectorSignExtend, BitVectorZeroExtend, IntToBitVector, Integer,
    InternalSkolemId, Kind, Node, NodeManager, Rational, RegExpLoop, RegExpRepeat, SkolemId,
    SkolemManager, TypeNode, UninterpretedSortValue, UnsatCore, stream,
};
use eikon::{ProofRewriteRule, ProofRule};
use eikon::{TNode, TermContext};

fn rewriteRuleOf(s: &str) -> ProofRewriteRule {
    match s {
        "NONE" => ProofRewriteRule::NONE,
        "MACRO_ARITH_INT_EQ_CONFLICT" => ProofRewriteRule::MACRO_ARITH_INT_EQ_CONFLICT,
        "MACRO_ARITH_INT_GEQ_TIGHTEN" => ProofRewriteRule::MACRO_ARITH_INT_GEQ_TIGHTEN,
        "MACRO_ARITH_STRING_PRED_ENTAIL" => ProofRewriteRule::MACRO_ARITH_STRING_PRED_ENTAIL,
        "ARITH_STRING_PRED_ENTAIL" => ProofRewriteRule::ARITH_STRING_PRED_ENTAIL,
        "ARITH_STRING_PRED_SAFE_APPROX" => ProofRewriteRule::ARITH_STRING_PRED_SAFE_APPROX,

        "RE_LOOP_ELIM" => ProofRewriteRule::RE_LOOP_ELIM,
        "RE_EQ_ELIM" => ProofRewriteRule::RE_EQ_ELIM,
        "MACRO_RE_INTER_UNION_INCLUSION" => ProofRewriteRule::MACRO_RE_INTER_UNION_INCLUSION,
        "STR_IN_RE_EVAL" => ProofRewriteRule::STR_IN_RE_EVAL,
        "STR_IN_RE_CONSUME" => ProofRewriteRule::STR_IN_RE_CONSUME,
        "STR_IN_RE_CONCAT_STAR_CHAR" => ProofRewriteRule::STR_IN_RE_CONCAT_STAR_CHAR,
        "STR_IN_RE_SIGMA" => ProofRewriteRule::STR_IN_RE_SIGMA,
        "STR_IN_RE_SIGMA_STAR" => ProofRewriteRule::STR_IN_RE_SIGMA_STAR,
        "MACRO_SUBSTR_STRIP_SYM_LENGTH" => ProofRewriteRule::MACRO_SUBSTR_STRIP_SYM_LENGTH,
        "MACRO_STR_INDEXOF_STRIP_SYM_LENGTH" => {
            ProofRewriteRule::MACRO_STR_INDEXOF_STRIP_SYM_LENGTH
        }
        "MACRO_STR_INDEXOF_STRIP_CONST_PREFIX" => {
            ProofRewriteRule::MACRO_STR_INDEXOF_STRIP_CONST_PREFIX
        }
        "MACRO_STR_CTN_CONST_SPLIT" => ProofRewriteRule::MACRO_STR_CTN_CONST_SPLIT,
        "STR_CTN_MULTISET_SUBSET" => ProofRewriteRule::STR_CTN_MULTISET_SUBSET,
        "MACRO_STR_EQ_LEN_UNIFY_PREFIX" => ProofRewriteRule::MACRO_STR_EQ_LEN_UNIFY_PREFIX,
        "MACRO_STR_EQ_LEN_UNIFY" => ProofRewriteRule::MACRO_STR_EQ_LEN_UNIFY,
        "STR_INDEXOF_RE_EVAL" => ProofRewriteRule::STR_INDEXOF_RE_EVAL,
        "STR_REPLACE_RE_EVAL" => ProofRewriteRule::STR_REPLACE_RE_EVAL,
        "STR_REPLACE_RE_ALL_EVAL" => ProofRewriteRule::STR_REPLACE_RE_ALL_EVAL,
        "MACRO_STR_CONST_NCTN_CONCAT" => ProofRewriteRule::MACRO_STR_CONST_NCTN_CONCAT,
        "MACRO_STR_IN_RE_INCLUSION" => ProofRewriteRule::MACRO_STR_IN_RE_INCLUSION,
        "MACRO_STR_STRIP_ENDPOINTS" => ProofRewriteRule::MACRO_STR_STRIP_ENDPOINTS,
        "MACRO_STR_SPLIT_CTN" => ProofRewriteRule::MACRO_STR_SPLIT_CTN,
        "MACRO_RE_INTER_UNION_CONST_ELIM" => ProofRewriteRule::MACRO_RE_INTER_UNION_CONST_ELIM,
        "MACRO_STR_COMPONENT_CTN" => ProofRewriteRule::MACRO_STR_COMPONENT_CTN,
        "SEQ_EVAL_OP" => ProofRewriteRule::SEQ_EVAL_OP,
        "RE_INTER_INCLUSION" => ProofRewriteRule::RE_INTER_INCLUSION,
        "RE_UNION_INCLUSION" => ProofRewriteRule::RE_UNION_INCLUSION,
        "STR_OVERLAP_SPLIT_CTN" => ProofRewriteRule::STR_OVERLAP_SPLIT_CTN,
        "STR_OVERLAP_ENDPOINTS_CTN" => ProofRewriteRule::STR_OVERLAP_ENDPOINTS_CTN,
        "STR_OVERLAP_ENDPOINTS_INDEXOF" => ProofRewriteRule::STR_OVERLAP_ENDPOINTS_INDEXOF,
        "STR_OVERLAP_ENDPOINTS_REPLACE" => ProofRewriteRule::STR_OVERLAP_ENDPOINTS_REPLACE,
        "MACRO_BOOL_NNF_NORM" => ProofRewriteRule::MACRO_BOOL_NNF_NORM,
        "MACRO_BOOL_EQ_CONST_EQ" => ProofRewriteRule::MACRO_BOOL_EQ_CONST_EQ,
        "MACRO_BOOL_BV_INVERT_SOLVE" => ProofRewriteRule::MACRO_BOOL_BV_INVERT_SOLVE,
        "DISTINCT_ELIM" => ProofRewriteRule::DISTINCT_ELIM,
        "DISTINCT_CARD_CONFLICT" => ProofRewriteRule::DISTINCT_CARD_CONFLICT,
        "UBV_TO_INT_ELIM" => ProofRewriteRule::UBV_TO_INT_ELIM,
        "INT_TO_BV_ELIM" => ProofRewriteRule::INT_TO_BV_ELIM,
        "DISTINCT_FALSE" => ProofRewriteRule::DISTINCT_FALSE,
        "DISTINCT_TRUE" => ProofRewriteRule::DISTINCT_TRUE,
        "BETA_REDUCE" => ProofRewriteRule::BETA_REDUCE,
        "LAMBDA_ELIM" => ProofRewriteRule::LAMBDA_ELIM,
        "MACRO_LAMBDA_CAPTURE_AVOID" => ProofRewriteRule::MACRO_LAMBDA_CAPTURE_AVOID,
        "MACRO_BV_EXTRACT_CONCAT" => ProofRewriteRule::MACRO_BV_EXTRACT_CONCAT,
        "MACRO_BV_OR_SIMPLIFY" => ProofRewriteRule::MACRO_BV_OR_SIMPLIFY,
        "MACRO_BV_AND_SIMPLIFY" => ProofRewriteRule::MACRO_BV_AND_SIMPLIFY,
        "MACRO_BV_XOR_SIMPLIFY" => ProofRewriteRule::MACRO_BV_XOR_SIMPLIFY,
        "MACRO_BV_AND_OR_XOR_CONCAT_PULLUP" => ProofRewriteRule::MACRO_BV_AND_OR_XOR_CONCAT_PULLUP,
        "MACRO_BV_MULT_SLT_MULT" => ProofRewriteRule::MACRO_BV_MULT_SLT_MULT,
        "MACRO_BV_CONCAT_EXTRACT_MERGE" => ProofRewriteRule::MACRO_BV_CONCAT_EXTRACT_MERGE,
        "MACRO_BV_CONCAT_CONSTANT_MERGE" => ProofRewriteRule::MACRO_BV_CONCAT_CONSTANT_MERGE,
        "MACRO_BV_EQ_SOLVE" => ProofRewriteRule::MACRO_BV_EQ_SOLVE,
        "BV_UMULO_ELIM" => ProofRewriteRule::BV_UMULO_ELIM,
        "BV_SMULO_ELIM" => ProofRewriteRule::BV_SMULO_ELIM,
        "BV_BITWISE_SLICING" => ProofRewriteRule::BV_BITWISE_SLICING,
        "BV_REPEAT_ELIM" => ProofRewriteRule::BV_REPEAT_ELIM,
        "EXISTS_ELIM" => ProofRewriteRule::EXISTS_ELIM,
        "QUANT_UNUSED_VARS" => ProofRewriteRule::QUANT_UNUSED_VARS,
        "MACRO_QUANT_ELIM_SHADOW" => ProofRewriteRule::MACRO_QUANT_ELIM_SHADOW,
        "MACRO_QUANT_MERGE_PRENEX" => ProofRewriteRule::MACRO_QUANT_MERGE_PRENEX,
        "QUANT_MERGE_PRENEX" => ProofRewriteRule::QUANT_MERGE_PRENEX,
        "MACRO_QUANT_PRENEX" => ProofRewriteRule::MACRO_QUANT_PRENEX,
        "MACRO_QUANT_MINISCOPE" => ProofRewriteRule::MACRO_QUANT_MINISCOPE,
        "QUANT_MINISCOPE_AND" => ProofRewriteRule::QUANT_MINISCOPE_AND,
        "QUANT_MINISCOPE_OR" => ProofRewriteRule::QUANT_MINISCOPE_OR,
        "QUANT_MINISCOPE_ITE" => ProofRewriteRule::QUANT_MINISCOPE_ITE,
        "QUANT_DT_SPLIT" => ProofRewriteRule::QUANT_DT_SPLIT,
        "MACRO_QUANT_DT_VAR_EXPAND" => ProofRewriteRule::MACRO_QUANT_DT_VAR_EXPAND,
        "MACRO_QUANT_PARTITION_CONNECTED_FV" => {
            ProofRewriteRule::MACRO_QUANT_PARTITION_CONNECTED_FV
        }
        "MACRO_QUANT_VAR_ELIM_EQ" => ProofRewriteRule::MACRO_QUANT_VAR_ELIM_EQ,
        "QUANT_VAR_ELIM_EQ" => ProofRewriteRule::QUANT_VAR_ELIM_EQ,
        "MACRO_QUANT_VAR_ELIM_INEQ" => ProofRewriteRule::MACRO_QUANT_VAR_ELIM_INEQ,
        "MACRO_QUANT_REWRITE_BODY" => ProofRewriteRule::MACRO_QUANT_REWRITE_BODY,
        "MACRO_DT_INST" => ProofRewriteRule::MACRO_DT_INST,
        "DT_COLLAPSE_SELECTOR" => ProofRewriteRule::DT_COLLAPSE_SELECTOR,
        "DT_COLLAPSE_TESTER" => ProofRewriteRule::DT_COLLAPSE_TESTER,
        "DT_COLLAPSE_TESTER_SINGLETON" => ProofRewriteRule::DT_COLLAPSE_TESTER_SINGLETON,
        "MACRO_DT_CONS_EQ" => ProofRewriteRule::MACRO_DT_CONS_EQ,
        "DT_CONS_EQ" => ProofRewriteRule::DT_CONS_EQ,
        "DT_CONS_EQ_CLASH" => ProofRewriteRule::DT_CONS_EQ_CLASH,
        "DT_CYCLE" => ProofRewriteRule::DT_CYCLE,
        "DT_COLLAPSE_UPDATER" => ProofRewriteRule::DT_COLLAPSE_UPDATER,
        "DT_UPDATER_ELIM" => ProofRewriteRule::DT_UPDATER_ELIM,
        "DT_TUPLE_PROJECT_ELIM" => ProofRewriteRule::DT_TUPLE_PROJECT_ELIM,
        "SETS_EVAL_OP" => ProofRewriteRule::SETS_EVAL_OP,
        "ARRAYS_SELECT_CONST" => ProofRewriteRule::ARRAYS_SELECT_CONST,
        "MACRO_ARRAYS_NORMALIZE_OP" => ProofRewriteRule::MACRO_ARRAYS_NORMALIZE_OP,
        "MACRO_ARRAYS_NORMALIZE_CONSTANT" => ProofRewriteRule::MACRO_ARRAYS_NORMALIZE_CONSTANT,
        _ => panic!("unknown rewrite rule {s}"),
    }
}

/// `datatypes`: the datatypes declared so far (D<m>).
fn sortOf(nm: &NodeManager, datatypes: &[TypeNode], s: &str) -> TypeNode {
    match &s[..1] {
        "B" => nm.booleanType(),
        "I" => nm.integerType(),
        "R" => nm.realType(),
        "V" => nm.mkBitVectorType(s[1..].parse().unwrap()),
        "A" => {
            // A:index:element also permits a multi-character index sort.
            let (index, elem) = if let Some(spec) = s.strip_prefix("A:") {
                spec.split_once(':').unwrap()
            } else {
                (&s[1..2], &s[2..])
            };
            let index = sortOf(nm, datatypes, index);
            let elem = sortOf(nm, datatypes, elem);
            NodeManager::mkArrayType(&index, &elem)
        }
        "P" => {
            let first = sortOf(nm, datatypes, &s[1..2]);
            let second = sortOf(nm, datatypes, &s[2..]);
            nm.mkTupleType(&[first, second])
        }
        "D" => datatypes[s[1..].parse::<usize>().unwrap()].clone(),
        "N" => {
            // the uninterpreted sort u<k>, made on first use
            let k: usize = s[1..].parse().unwrap();
            s_usorts.with(|u| {
                u.borrow_mut()
                    .entry(k)
                    .or_insert_with(|| nm.mkSort_name(&format!("u{k}"), None))
                    .clone()
            })
        }
        "G" => nm.stringType(),
        "Q" => nm.mkSequenceType(&sortOf(nm, datatypes, &s[1..])),
        "E" => nm.regExpType(),
        "Z" => nm.mkSetType(&sortOf(nm, datatypes, &s[1..])),
        "F" => {
            // F, then the sorts of the arguments and of the range, a letter
            // each
            let args: Vec<TypeNode> = (1..s.len() - 1)
                .map(|i| sortOf(nm, datatypes, &s[i..i + 1]))
                .collect();
            let range = sortOf(nm, datatypes, &s[s.len() - 1..]);
            nm.mkFunctionType_args(&args, &range)
        }
        _ => nm.mkSort(),
    }
}

/// The type of an X or M operation (and of T but T N): t is one of FPASQ, or
/// "=" for the sort a.
fn typeOf(
    nm: &NodeManager,
    datatypes: &[TypeNode],
    t: &str,
    a: &str,
    b: Option<&&str>,
) -> TypeNode {
    let sortOf = |s| sortOf(nm, datatypes, s);
    if t == "=" {
        return sortOf(a);
    }
    let sa = sortOf(a);
    let sb = b.map(|b| sortOf(b)).unwrap_or_default();
    match t {
        "F" => nm.mkFunctionType(&sa, &sb),
        "P" => nm.mkPredicateType(&[sa, sb]),
        "A" => NodeManager::mkArrayType(&sa, &sb),
        "S" => nm.mkSetType(&sa),
        _ => nm.mkSequenceType(&sa),
    }
}

/// Counts its notifications.
#[derive(Default)]
struct Counter(Cell<usize>);

impl Listener for Counter {
    fn notify(&self) {
        self.0.set(self.0.get() + 1);
    }
}

/// A resource manager and what it is connected to (HM)
struct ResourceCase {
    d_options: Rc<RefCell<Options>>,
    d_registry: StatisticsRegistry,
    d_manager: Option<Rc<ResourceManager>>,
    d_counter: Rc<Counter>,
    d_polls: Rc<Cell<usize>>,
    d_average: AverageStat,
    d_numbers: HistogramStat<i64>,
    d_kinds: HistogramStat<Kind>,
    d_count: IntStat,
}

impl ResourceCase {
    fn new() -> Self {
        let d_options: Rc<RefCell<Options>> = Rc::default();
        let d_registry = StatisticsRegistry::new(Some(true), Some(false), Some(false));
        let manager = Rc::new(ResourceManager::new(&d_registry, &d_options));
        let d_counter = Rc::new(Counter::default());
        let listener: Rc<dyn Listener> = d_counter.clone();
        manager.registerListener(Rc::downgrade(&listener));
        ResourceCase {
            d_options,
            d_manager: Some(manager),
            d_counter,
            d_polls: Rc::default(),
            d_average: d_registry.registerAverage("other::average", None),
            d_numbers: d_registry.registerHistogram("other::numbers", Some(false)),
            d_kinds: d_registry.registerHistogram("other::kinds", None),
            d_count: d_registry.registerInt("other::count", Some(false)),
            d_registry,
        }
    }
}

fn resourceOp(f: &[&str], cases: &mut Vec<ResourceCase>, out: &mut impl std::io::Write) {
    let tf = |b| if b { "t" } else { "f" };
    let number = |j: usize| f[j].parse::<usize>().unwrap();
    let signed = |j: usize| f[j].parse::<i64>().unwrap();
    let m = if f[1] == "new" {
        cases.push(ResourceCase::new());
        cases.len() - 1
    } else {
        number(2)
    };
    let mut text = eikon::base::ostream::stringstream::new();
    let mut diff = false;
    if f[1] == "parent" {
        let parent = (f[3] != "-").then(|| cases[number(3)].d_manager.as_ref().unwrap());
        let manager = cases[m].d_manager.as_ref().unwrap();
        manager.setParent(parent.map(Rc::downgrade));
    }
    let c = &mut cases[m];
    let manager = c.d_manager.clone();
    let manager = || manager.as_ref().unwrap();
    match f[1] {
        "new" | "parent" => (),
        "limits" => {
            let mut options = c.d_options.borrow_mut();
            let base = options.write_base();
            base.cumulativeResourceLimit = number(3) as u64;
            base.perCallResourceLimit = number(4) as u64;
        }
        "begin" => manager().beginCall(),
        "refresh" => manager().refresh(),
        "enable" => manager().setEnabled(f[3] == "t"),
        "spend" => {
            let r = *Resource::ALL.iter().find(|r| r.toString() == f[3]).unwrap();
            for _ in 0..number(4) {
                manager().spendResource(r);
            }
            stream!(&mut text, " spent:", manager().getResource(r));
        }
        "infer" => {
            let mut ids = InferenceId::ALL.iter();
            let id = *ids.find(|id| id.toString() == f[3]).unwrap();
            for _ in 0..number(4) {
                manager().spendResource_id(id);
            }
        }
        "terminator" if f[3] == "-" => manager().setTerminator(None),
        "terminator" => {
            let polls = c.d_polls.clone();
            let from = polls.get() + number(3);
            manager().setTerminator(Some(Rc::new(move || {
                polls.set(polls.get() + 1);
                polls.get() >= from
            })));
        }
        "check" => {
            stream!(&mut text, " requested:");
            for _ in 0..number(3) {
                stream!(&mut text, tf(manager().terminationRequested()));
            }
        }
        "close" => c.d_manager = None,
        "average" => {
            c.d_average.add(signed(3) as f64 / signed(4) as f64);
        }
        "number" => {
            c.d_numbers.add(signed(3));
        }
        "kind" => {
            c.d_kinds.add(kindOf(f[3]));
        }
        "count" => c.d_count.set(signed(3)),
        "flags" => {
            c.d_registry.setStatsInternal(f[3] == "t");
            c.d_registry.setStatsAll(f[4] == "t");
        }
        "snapshot" => c.d_registry.storeSnapshot(),
        "diff" => diff = true,
        _ => unreachable!("{f:?}"),
    }
    let (notified, polls) = (c.d_counter.0.get(), c.d_polls.get());
    stream!(&mut text, " notified:", notified, " polls:", polls);
    if let Some(manager) = &c.d_manager {
        stream!(&mut text, " limit:", tf(manager.limitOn()));
        stream!(&mut text, " resources:", tf(manager.outOfResources()));
        stream!(&mut text, " time:", tf(manager.outOfTime()));
    }
    stream!(&mut text, "\n");
    if diff {
        c.d_registry.printDiff(&mut text);
    } else {
        c.d_registry.print(&mut text);
    }
    writeln!(out, "hm={}", text.as_str().replace('\n', ";")).unwrap();
}

fn kindOf(k: &str) -> Kind {
    match k {
        "NOT" => Kind::NOT,
        "AND" => Kind::AND,
        "OR" => Kind::OR,
        "XOR" => Kind::XOR,
        "IMPLIES" => Kind::IMPLIES,
        "EQUAL" => Kind::EQUAL,
        "DISTINCT" => Kind::DISTINCT,
        "ITE" => Kind::ITE,
        "ADD" => Kind::ADD,
        "MULT" => Kind::MULT,
        "SUB" => Kind::SUB,
        "NEG" => Kind::NEG,
        "LT" => Kind::LT,
        "LEQ" => Kind::LEQ,
        "BITVECTOR_ULTBV" => Kind::BITVECTOR_ULTBV,
        "BITVECTOR_COMP" => Kind::BITVECTOR_COMP,
        "BITVECTOR_SLTBV" => Kind::BITVECTOR_SLTBV,
        "BITVECTOR_ITE" => Kind::BITVECTOR_ITE,
        "BITVECTOR_EAGER_ATOM" => Kind::BITVECTOR_EAGER_ATOM,
        "BITVECTOR_NAND" => Kind::BITVECTOR_NAND,
        "BITVECTOR_NOR" => Kind::BITVECTOR_NOR,
        "BITVECTOR_XNOR" => Kind::BITVECTOR_XNOR,
        "BITVECTOR_SDIV" => Kind::BITVECTOR_SDIV,
        "BITVECTOR_SREM" => Kind::BITVECTOR_SREM,
        "BITVECTOR_SMOD" => Kind::BITVECTOR_SMOD,
        "BITVECTOR_REDAND" => Kind::BITVECTOR_REDAND,
        "BITVECTOR_NEGO" => Kind::BITVECTOR_NEGO,
        "BITVECTOR_UADDO" => Kind::BITVECTOR_UADDO,
        "BITVECTOR_SADDO" => Kind::BITVECTOR_SADDO,
        "BITVECTOR_UMULO" => Kind::BITVECTOR_UMULO,
        "BITVECTOR_SMULO" => Kind::BITVECTOR_SMULO,
        "BITVECTOR_USUBO" => Kind::BITVECTOR_USUBO,
        "BITVECTOR_SSUBO" => Kind::BITVECTOR_SSUBO,
        "BITVECTOR_SDIVO" => Kind::BITVECTOR_SDIVO,
        "BITVECTOR_ADD" => Kind::BITVECTOR_ADD,
        "BITVECTOR_AND" => Kind::BITVECTOR_AND,
        "BITVECTOR_NOT" => Kind::BITVECTOR_NOT,
        "SELECT" => Kind::SELECT,
        "STORE" => Kind::STORE,
        "APPLY_CONSTRUCTOR" => Kind::APPLY_CONSTRUCTOR,
        "APPLY_SELECTOR" => Kind::APPLY_SELECTOR,
        "APPLY_TESTER" => Kind::APPLY_TESTER,
        "SEXPR" => Kind::SEXPR,
        "BITVECTOR_OR" => Kind::BITVECTOR_OR,
        "BITVECTOR_MULT" => Kind::BITVECTOR_MULT,
        "BITVECTOR_SUB" => Kind::BITVECTOR_SUB,
        "BITVECTOR_SHL" => Kind::BITVECTOR_SHL,
        "BITVECTOR_ULT" => Kind::BITVECTOR_ULT,
        "BITVECTOR_SLE" => Kind::BITVECTOR_SLE,
        "BITVECTOR_CONCAT" => Kind::BITVECTOR_CONCAT,
        "BITVECTOR_REDOR" => Kind::BITVECTOR_REDOR,
        "BITVECTOR_EXTRACT" => Kind::BITVECTOR_EXTRACT,
        "BITVECTOR_ZERO_EXTEND" => Kind::BITVECTOR_ZERO_EXTEND,
        "BITVECTOR_SIGN_EXTEND" => Kind::BITVECTOR_SIGN_EXTEND,
        "BITVECTOR_REPEAT" => Kind::BITVECTOR_REPEAT,
        "BITVECTOR_ROTATE_LEFT" => Kind::BITVECTOR_ROTATE_LEFT,
        "BITVECTOR_ROTATE_RIGHT" => Kind::BITVECTOR_ROTATE_RIGHT,
        "INT_TO_BITVECTOR" => Kind::INT_TO_BITVECTOR,
        "STRING_CONCAT" => Kind::STRING_CONCAT,
        "STRING_LENGTH" => Kind::STRING_LENGTH,
        "STRING_LT" => Kind::STRING_LT,
        "STRING_LEQ" => Kind::STRING_LEQ,
        "STRING_PREFIX" => Kind::STRING_PREFIX,
        "STRING_SUFFIX" => Kind::STRING_SUFFIX,
        "STRING_CONTAINS" => Kind::STRING_CONTAINS,
        "STRING_REPLACE" => Kind::STRING_REPLACE,
        "STRING_REPLACE_ALL" => Kind::STRING_REPLACE_ALL,
        "STRING_IS_DIGIT" => Kind::STRING_IS_DIGIT,
        "STRING_TO_CODE" => Kind::STRING_TO_CODE,
        "STRING_STOI" => Kind::STRING_STOI,
        "STRING_FROM_CODE" => Kind::STRING_FROM_CODE,
        "STRING_ITOS" => Kind::STRING_ITOS,
        "STRING_TO_LOWER" => Kind::STRING_TO_LOWER,
        "STRING_TO_UPPER" => Kind::STRING_TO_UPPER,
        "STRING_REV" => Kind::STRING_REV,
        "STRING_TO_REGEXP" => Kind::STRING_TO_REGEXP,
        "STRING_IN_REGEXP" => Kind::STRING_IN_REGEXP,
        "STRING_SUBSTR" => Kind::STRING_SUBSTR,
        "STRING_CHARAT" => Kind::STRING_CHARAT,
        "STRING_UPDATE" => Kind::STRING_UPDATE,
        "STRING_INDEXOF" => Kind::STRING_INDEXOF,
        "STRING_INDEXOF_RE" => Kind::STRING_INDEXOF_RE,
        "STRING_REPLACE_RE" => Kind::STRING_REPLACE_RE,
        "STRING_REPLACE_RE_ALL" => Kind::STRING_REPLACE_RE_ALL,
        "REGEXP_CONCAT" => Kind::REGEXP_CONCAT,
        "REGEXP_UNION" => Kind::REGEXP_UNION,
        "REGEXP_INTER" => Kind::REGEXP_INTER,
        "REGEXP_DIFF" => Kind::REGEXP_DIFF,
        "REGEXP_STAR" => Kind::REGEXP_STAR,
        "REGEXP_PLUS" => Kind::REGEXP_PLUS,
        "REGEXP_OPT" => Kind::REGEXP_OPT,
        "REGEXP_COMPLEMENT" => Kind::REGEXP_COMPLEMENT,
        "REGEXP_NONE" => Kind::REGEXP_NONE,
        "REGEXP_ALL" => Kind::REGEXP_ALL,
        "REGEXP_ALLCHAR" => Kind::REGEXP_ALLCHAR,
        "REGEXP_RANGE" => Kind::REGEXP_RANGE,
        "REGEXP_REPEAT" => Kind::REGEXP_REPEAT,
        "REGEXP_LOOP" => Kind::REGEXP_LOOP,
        "BOUND_VAR_LIST" => Kind::BOUND_VAR_LIST,
        "FORALL" => Kind::FORALL,
        "EXISTS" => Kind::EXISTS,
        "INST_PATTERN" => Kind::INST_PATTERN,
        "INST_NO_PATTERN" => Kind::INST_NO_PATTERN,
        "INST_PATTERN_LIST" => Kind::INST_PATTERN_LIST,
        "INST_ATTRIBUTE" => Kind::INST_ATTRIBUTE,
        "INST_POOL" => Kind::INST_POOL,
        "INST_ADD_TO_POOL" => Kind::INST_ADD_TO_POOL,
        "SKOLEM_ADD_TO_POOL" => Kind::SKOLEM_ADD_TO_POOL,
        "LAMBDA" => Kind::LAMBDA,
        "WITNESS" => Kind::WITNESS,
        "APPLY_UF" => Kind::APPLY_UF,
        "HO_APPLY" => Kind::HO_APPLY,
        "BITVECTOR_LSHR" => Kind::BITVECTOR_LSHR,
        "CONST_BOOLEAN" => Kind::CONST_BOOLEAN,
        "CONST_RATIONAL" => Kind::CONST_RATIONAL,
        "CONST_INTEGER" => Kind::CONST_INTEGER,
        "UNINTERPRETED_SORT_VALUE" => Kind::UNINTERPRETED_SORT_VALUE,
        "NONLINEAR_MULT" => Kind::NONLINEAR_MULT,
        "DIVISION" => Kind::DIVISION,
        "DIVISION_TOTAL" => Kind::DIVISION_TOTAL,
        "INTS_DIVISION" => Kind::INTS_DIVISION,
        "INTS_DIVISION_TOTAL" => Kind::INTS_DIVISION_TOTAL,
        "INTS_MODULUS" => Kind::INTS_MODULUS,
        "INTS_MODULUS_TOTAL" => Kind::INTS_MODULUS_TOTAL,
        "GEQ" => Kind::GEQ,
        "GT" => Kind::GT,
        "ABS" => Kind::ABS,
        "TO_REAL" => Kind::TO_REAL,
        "TO_INTEGER" => Kind::TO_INTEGER,
        "IS_INTEGER" => Kind::IS_INTEGER,
        "POW2" => Kind::POW2,
        "INTS_ISPOW2" => Kind::INTS_ISPOW2,
        "INTS_LOG2" => Kind::INTS_LOG2,
        "CONST_STRING" => Kind::CONST_STRING,
        "SET_UNION" => Kind::SET_UNION,
        "SET_INTER" => Kind::SET_INTER,
        "SET_MINUS" => Kind::SET_MINUS,
        "SET_SUBSET" => Kind::SET_SUBSET,
        "SET_MEMBER" => Kind::SET_MEMBER,
        "SET_SINGLETON" => Kind::SET_SINGLETON,
        "SET_INSERT" => Kind::SET_INSERT,
        "SET_CHOOSE" => Kind::SET_CHOOSE,
        "SET_IS_EMPTY" => Kind::SET_IS_EMPTY,
        "SET_IS_SINGLETON" => Kind::SET_IS_SINGLETON,
        "SEQ_UNIT" => Kind::SEQ_UNIT,
        "STRING_UNIT" => Kind::STRING_UNIT,
        "SEQ_NTH" => Kind::SEQ_NTH,
        "CONST_BITVECTOR" => Kind::CONST_BITVECTOR,
        "BITVECTOR_NEG" => Kind::BITVECTOR_NEG,
        "BITVECTOR_XOR" => Kind::BITVECTOR_XOR,
        "BITVECTOR_UDIV" => Kind::BITVECTOR_UDIV,
        "BITVECTOR_UREM" => Kind::BITVECTOR_UREM,
        "BITVECTOR_ASHR" => Kind::BITVECTOR_ASHR,
        "BITVECTOR_SLT" => Kind::BITVECTOR_SLT,
        "BITVECTOR_ULE" => Kind::BITVECTOR_ULE,
        "BITVECTOR_UGT" => Kind::BITVECTOR_UGT,
        "BITVECTOR_SGT" => Kind::BITVECTOR_SGT,
        "BITVECTOR_SGE" => Kind::BITVECTOR_SGE,
        "BITVECTOR_UGE" => Kind::BITVECTOR_UGE,
        "BITVECTOR_UBV_TO_INT" => Kind::BITVECTOR_UBV_TO_INT,
        "BITVECTOR_SBV_TO_INT" => Kind::BITVECTOR_SBV_TO_INT,
        "CONST_BITVECTOR_SYMBOLIC" => Kind::CONST_BITVECTOR_SYMBOLIC,
        "BITVECTOR_SIZE" => Kind::BITVECTOR_SIZE,
        "DIVISIBLE" => Kind::DIVISIBLE,
        "BITVECTOR_BIT" => Kind::BITVECTOR_BIT,
        "APPLY_UPDATER" => Kind::APPLY_UPDATER,
        "DT_SIZE" => Kind::DT_SIZE,
        "DT_HEIGHT_BOUND" => Kind::DT_HEIGHT_BOUND,
        "DT_SIZE_BOUND" => Kind::DT_SIZE_BOUND,
        "DT_SYGUS_EVAL" => Kind::DT_SYGUS_EVAL,
        "TUPLE_PROJECT" => Kind::TUPLE_PROJECT,

        "APPLY_INDEXED_SYMBOLIC" => Kind::APPLY_INDEXED_SYMBOLIC,
        _ => panic!("unknown kind {k}"),
    }
}

fn skolemIdOf(id: &str) -> SkolemId {
    match id {
        "PURIFY" => SkolemId::PURIFY,
        "ARRAY_DEQ_DIFF" => SkolemId::ARRAY_DEQ_DIFF,
        "BV_EMPTY" => SkolemId::BV_EMPTY,
        "DIV_BY_ZERO" => SkolemId::DIV_BY_ZERO,
        "INT_DIV_BY_ZERO" => SkolemId::INT_DIV_BY_ZERO,
        "MOD_BY_ZERO" => SkolemId::MOD_BY_ZERO,
        "ARITH_VTS_DELTA" => SkolemId::ARITH_VTS_DELTA,
        "ARITH_VTS_DELTA_FREE" => SkolemId::ARITH_VTS_DELTA_FREE,
        "STRINGS_NUM_OCCUR" => SkolemId::STRINGS_NUM_OCCUR,
        "STRINGS_OCCUR_INDEX" => SkolemId::STRINGS_OCCUR_INDEX,
        "STRINGS_NUM_OCCUR_RE" => SkolemId::STRINGS_NUM_OCCUR_RE,
        "STRINGS_OCCUR_INDEX_RE" => SkolemId::STRINGS_OCCUR_INDEX_RE,
        "STRINGS_DEQ_DIFF" => SkolemId::STRINGS_DEQ_DIFF,
        "STRINGS_REPLACE_ALL_RESULT" => SkolemId::STRINGS_REPLACE_ALL_RESULT,
        "STRINGS_REPLACE_RE_ALL_RESULT" => SkolemId::STRINGS_REPLACE_RE_ALL_RESULT,
        "STRINGS_ITOS_RESULT" => SkolemId::STRINGS_ITOS_RESULT,
        "STRINGS_STOI_RESULT" => SkolemId::STRINGS_STOI_RESULT,
        "STRINGS_STOI_NON_DIGIT" => SkolemId::STRINGS_STOI_NON_DIGIT,
        "RE_UNFOLD_POS_COMPONENT" => SkolemId::RE_UNFOLD_POS_COMPONENT,
        _ => panic!("unknown skolem id {id}"),
    }
}

fn internalSkolemIdOf(id: &str) -> InternalSkolemId {
    match id {
        "SEQ_MODEL_BASE_ELEMENT" => InternalSkolemId::SEQ_MODEL_BASE_ELEMENT,
        "IEVAL_NONE" => InternalSkolemId::IEVAL_NONE,
        "IEVAL_SOME" => InternalSkolemId::IEVAL_SOME,
        "SYGUS_ANY_CONSTANT" => InternalSkolemId::SYGUS_ANY_CONSTANT,
        "QUANTIFIERS_SYNTH_FUN_EMBED" => InternalSkolemId::QUANTIFIERS_SYNTH_FUN_EMBED,
        _ => panic!("unknown internal skolem id {id}"),
    }
}

thread_local! {
    /// The count of each tracker's copies (`Tracker`).
    static s_count: RefCell<HashMap<i64, i64>> = RefCell::new(HashMap::default());
    /// The trackers whose count reached 0, in order.
    static s_freed: RefCell<Vec<i64>> = const { RefCell::new(Vec::new()) };
    /// The named uninterpreted sorts made so far (N<k>), by k.
    static s_usorts: RefCell<BTreeMap<usize, TypeNode>> = const { RefCell::new(BTreeMap::new()) };
}

/// Reads `<lang> <dag> <depth> <abcd>` from f and applies them to ss, as R
/// describes.
fn applySettings(f: &[&str], ss: &mut stringstream) {
    let lang = match f[0] {
        "ast" => Language::LANG_AST,
        "sygus" => Language::LANG_SYGUS_V2,
        _ => Language::LANG_SMTLIB_V2_6,
    };
    io_utils::applyOutputLanguage(ss, lang);
    io_utils::applyDagThresh(ss, f[1].parse().unwrap());
    io_utils::applyNodeDepth(ss, f[2].parse().unwrap());
    let fl = f[3].as_bytes();
    io_utils::applyPrintArithLitToken(ss, fl[0] == b'1');
    io_utils::applyPrintSkolemDefinitions(ss, fl[1] == b'1');
    io_utils::applyBvPrintConstsAsIndexedSymbols(ss, fl[2] == b'1');
    io_utils::applyFlattenHOChains(ss, fl[3] == b'1');
}

/// A value that counts its copies, as a Node counts its references, and logs
/// its id when the count reaches 0, as a node becomes a zombie
/// (scripts/compare-nodes.cpp). The default tracker (-1) is null, and
/// counted by no one.
#[derive(PartialEq, Eq, Hash)]
struct Tracker {
    d_id: i64,
}

impl Tracker {
    fn new(id: i64) -> Tracker {
        let t = Tracker { d_id: id };
        t.inc();
        t
    }

    fn inc(&self) {
        if self.d_id >= 0 {
            s_count.with(|c| *c.borrow_mut().entry(self.d_id).or_insert(0) += 1);
        }
    }
}

impl Default for Tracker {
    fn default() -> Tracker {
        Tracker { d_id: -1 }
    }
}

impl Clone for Tracker {
    fn clone(&self) -> Tracker {
        let t = Tracker { d_id: self.d_id };
        t.inc();
        t
    }
}

impl Drop for Tracker {
    fn drop(&mut self) {
        if self.d_id >= 0 {
            let zero = s_count.with(|c| {
                let mut c = c.borrow_mut();
                let n = c.get_mut(&self.d_id).unwrap();
                *n -= 1;
                *n == 0
            });
            if zero {
                s_freed.with(|f| f.borrow_mut().push(self.d_id));
            }
        }
    }
}

/// What the c and k operations keep: nodes and trackers.
trait Value: Clone + Default + Hash + Eq + 'static {
    fn show(&self) -> String;
    fn null(&self) -> bool;
}

impl Value for Node {
    fn show(&self) -> String {
        self.getId().to_string()
    }

    fn null(&self) -> bool {
        self.isNull()
    }
}

impl Value for Tracker {
    fn show(&self) -> String {
        format!("#{}", self.d_id)
    }

    fn null(&self) -> bool {
        self.d_id < 0
    }
}

/// The context-dependent objects of the c (T = Node) or k (T = Tracker)
/// operations.
struct ContextObjects<T: Value> {
    o: Vec<CDO<T>>,
    l: Vec<CDList<T>>,
    m: Vec<CDHashMap<T, T>>,
    h: Vec<CDHashSet<T>>,
    n: Vec<CDInsertHashMap<T, T>>,
    q: Vec<CDQueue<T>>,
}

impl<T: Value> Default for ContextObjects<T> {
    fn default() -> Self {
        ContextObjects {
            o: Vec::new(),
            l: Vec::new(),
            m: Vec::new(),
            h: Vec::new(),
            n: Vec::new(),
            q: Vec::new(),
        }
    }
}

/// destroys v[k]; the last takes its place
fn destroy<T>(v: &mut Vec<T>, k: usize) {
    let x = v.swap_remove(k);
    drop(x);
}

/// drops the values kept, from the back
fn unpin<T>(pins: &mut Vec<T>) {
    while pins.pop().is_some() {}
}

fn pinMap<T: Value>(m: &CDHashMap<T, T>, pins: &mut Vec<T>) {
    for p in m {
        pins.push(p.getKey().clone());
        pins.push(p.get().clone());
    }
}

fn pinInsertMap<T: Value>(m: &CDInsertHashMap<T, T>, pins: &mut Vec<T>) {
    for k in m.key_begin().iter() {
        pins.push(k.clone());
        pins.push(m.index(k).clone());
    }
}

fn pinSet<T: Value>(h: &CDHashSet<T>, pins: &mut Vec<T>) {
    for k in h.key_begin().iter() {
        pins.push(k.clone());
    }
}

fn tf(b: bool) -> &'static str {
    if b { "t" } else { "f" }
}

/// A c or k operation on the objects of cs, given its name without the c or
/// k; val gives the value of an argument.
fn contextObjectOp<T: Value>(
    c: &Context,
    op: &str,
    f: &[&str],
    val: impl Fn(usize) -> T,
    cs: &mut ContextObjects<T>,
    out: &mut impl Write,
) {
    let arg = |i: usize| f[i].parse::<usize>().unwrap();
    match op {
        "O" => {
            match f[1] {
                "o" => cs.o.push(CDO::new(
                    c,
                    f.get(2).map(|i| val(i.parse().unwrap())).as_ref(),
                )),
                "l" => cs.l.push(CDList::new(c, None, None)),
                "m" => cs.m.push(CDHashMap::new(c)),
                "h" => cs.h.push(CDHashSet::new(c)),
                "n" => cs.n.push(CDInsertHashMap::new(c)),
                _ => cs.q.push(CDQueue::new(c, None, None)),
            }
            write!(out, "-").unwrap();
        }
        "X" => {
            let k = arg(2);
            let mut pins = Vec::new();
            match f[1] {
                "o" => destroy(&mut cs.o, k),
                "l" => destroy(&mut cs.l, k),
                "m" => {
                    pinMap(&cs.m[k], &mut pins);
                    destroy(&mut cs.m, k);
                }
                "h" => {
                    pinSet(&cs.h[k], &mut pins);
                    destroy(&mut cs.h, k);
                }
                "n" => {
                    pinInsertMap(&cs.n[k], &mut pins);
                    destroy(&mut cs.n, k);
                }
                _ => destroy(&mut cs.q, k),
            }
            unpin(&mut pins);
            write!(out, "-").unwrap();
        }
        "r" => {
            let k = arg(2);
            match f[1] {
                "l" => {
                    let l = &cs.l[k];
                    write!(out, "n={}", l.size()).unwrap();
                    for e in l {
                        write!(out, " {}", e.show()).unwrap();
                    }
                }
                "m" => {
                    let m = &cs.m[k];
                    write!(out, "n={}", m.size()).unwrap();
                    for p in m {
                        write!(out, " {} {}", p.getKey().show(), p.get().show()).unwrap();
                    }
                }
                "h" => {
                    let h = &cs.h[k];
                    write!(out, "n={}", h.size()).unwrap();
                    for e in h.key_begin().iter() {
                        write!(out, " {}", e.show()).unwrap();
                    }
                }
                "n" => {
                    let m = &cs.n[k];
                    write!(out, "n={}", m.size()).unwrap();
                    for e in m.key_begin().iter() {
                        write!(out, " {} {}", e.show(), m.index(e).show()).unwrap();
                    }
                }
                _ => {
                    let q = &cs.q[k];
                    write!(out, "n={}", q.size()).unwrap();
                    for e in q.begin() {
                        write!(out, " {}", e.show()).unwrap();
                    }
                }
            }
        }
        _ => {
            let k = arg(1);
            match op {
                "s" => {
                    cs.o[k].set(&val(arg(2)));
                    write!(out, "-").unwrap();
                }
                "g" => {
                    let n = cs.o[k].get();
                    write!(
                        out,
                        "{}",
                        if n.null() {
                            "null".to_string()
                        } else {
                            n.show()
                        }
                    )
                    .unwrap();
                }
                "a" => {
                    cs.l[k].push_back(&val(arg(2)));
                    write!(out, "-").unwrap();
                }
                "i" => {
                    let t = cs.m[k].insert(&val(arg(2)), &val(arg(3)));
                    write!(out, "{}", tf(t)).unwrap();
                }
                "b" => {
                    // C++ evaluates the right of = first, and destroys the
                    // left's temporary first
                    let d = val(arg(3));
                    let key = val(arg(2));
                    cs.m[k].index(&key).set(&d);
                    drop(key);
                    drop(d);
                    write!(out, "-").unwrap();
                }
                "f" => match cs.m[k].find(&val(arg(2))) {
                    None => write!(out, "end").unwrap(),
                    Some(it) => write!(out, "{}", it.get().show()).unwrap(),
                },
                "c" => {
                    let mut pins = Vec::new();
                    pinMap(&cs.m[k], &mut pins);
                    cs.m[k].clear();
                    unpin(&mut pins);
                    write!(out, "-").unwrap();
                }
                "j" => {
                    let t = cs.h[k].insert(&val(arg(2)));
                    write!(out, "{}", tf(t)).unwrap();
                }
                "k" => {
                    let t = cs.h[k].contains(&val(arg(2)));
                    write!(out, "{}", tf(t)).unwrap();
                }
                "u" => {
                    let t = cs.n[k].insert_safe(&val(arg(2)), &val(arg(3)));
                    write!(out, "{}", tf(t)).unwrap();
                }
                "w" => {
                    let key = val(arg(2));
                    if cs.n[k].contains(&key) {
                        write!(out, "{}", cs.n[k].index(&key).show()).unwrap();
                    } else {
                        write!(out, "no").unwrap();
                    }
                }
                "z" => {
                    cs.q[k].push(&val(arg(2)));
                    write!(out, "-").unwrap();
                }
                "x" => {
                    if cs.q[k].empty() {
                        write!(out, "empty").unwrap();
                    } else {
                        cs.q[k].pop();
                        write!(out, "-").unwrap();
                    }
                }
                _ => panic!("unknown context operation {op}"),
            }
        }
    }
}

/// destroys the context-dependent objects
fn destroyObjects<T: Value>(cs: &mut ContextObjects<T>) {
    while let Some(x) = cs.o.pop() {
        drop(x);
    }
    while let Some(x) = cs.l.pop() {
        drop(x);
    }
    while let Some(x) = cs.m.pop() {
        drop(x);
    }
    while let Some(x) = cs.h.pop() {
        drop(x);
    }
    while let Some(x) = cs.n.pop() {
        drop(x);
    }
    while let Some(x) = cs.q.pop() {
        drop(x);
    }
}

/// The context of the c and k operations, and their objects.
#[derive(Default)]
struct ContextState {
    d_context: Option<Rc<Context>>,
    d_nodes: ContextObjects<Node>,
    d_trackers: ContextObjects<Tracker>,
}

/// A c or k operation (cP and cQ for either), as scripts/compare-nodes.cpp
/// describes them; prints what the trackers freed after what the operation
/// prints.
fn contextOp(f: &[&str], live: &[Node], cs: &mut ContextState, out: &mut impl Write) {
    let c = cs.d_context.get_or_insert_with(Context::new).clone();
    let op = f[0];
    if op == "cP" || op == "cQ" {
        if op == "cP" {
            c.push();
        } else {
            c.pop();
        }
        write!(out, "l={}", c.getLevel()).unwrap();
    } else if let Some(op) = op.strip_prefix('c') {
        contextObjectOp(&c, op, f, |i| live[i].clone(), &mut cs.d_nodes, out);
    } else {
        contextObjectOp(
            &c,
            &op[1..],
            f,
            |i| Tracker::new(i as i64),
            &mut cs.d_trackers,
            out,
        );
    }
    for id in s_freed.with(|f| std::mem::take(&mut *f.borrow_mut())) {
        write!(out, " #{id}").unwrap();
    }
    writeln!(out).unwrap();
}

/// destroys the context-dependent objects and the context, before the
/// NodeManager goes
fn destroyAll(cs: &mut ContextState) {
    destroyObjects(&mut cs.d_nodes);
    destroyObjects(&mut cs.d_trackers);
    cs.d_context = None;
}

struct IdentityConverter {
    base: NodeConverter_data,
}
impl NodeConverter for IdentityConverter {
    fn NodeConverter_data(&self) -> &NodeConverter_data {
        &self.base
    }
}

fn bvRuleOp<const RULE: u32>(op: &str, checked: bool, kind: Kind, n: &Node) -> (bool, Node)
where
    RewriteRule<RULE>: RewriteRuleImplementation,
{
    if op == "BA" {
        return (RewriteRule::<RULE>::applies(n), Node::null());
    }
    let result = if op == "BC" {
        match kind {
            Kind::AND => ApplyRuleToChildren::<{ Kind::AND as i32 }, RULE>::run::<true>(n),
            Kind::BITVECTOR_CONCAT => {
                ApplyRuleToChildren::<{ Kind::BITVECTOR_CONCAT as i32 }, RULE>::run::<true>(n)
            }
            _ => panic!("unsupported child-rule kind"),
        }
    } else if checked {
        RewriteRule::<RULE>::run::<true>(n)
    } else {
        RewriteRule::<RULE>::run::<false>(n)
    };
    (false, result)
}
fn bvRule(rule: &str, op: &str, checked: bool, kind: Kind, n: &Node) -> (bool, Node) {
    match rule {
        "EmptyRule" => bvRuleOp::<{ EmptyRule as u32 }>(op, checked, kind, n),
        "ConcatFlatten" => bvRuleOp::<{ ConcatFlatten as u32 }>(op, checked, kind, n),
        "ConcatExtractMerge" => bvRuleOp::<{ ConcatExtractMerge as u32 }>(op, checked, kind, n),
        "ConcatConstantMerge" => bvRuleOp::<{ ConcatConstantMerge as u32 }>(op, checked, kind, n),
        "ExtractExtract" => bvRuleOp::<{ ExtractExtract as u32 }>(op, checked, kind, n),
        "ExtractWhole" => bvRuleOp::<{ ExtractWhole as u32 }>(op, checked, kind, n),
        "ExtractConcat" => bvRuleOp::<{ ExtractConcat as u32 }>(op, checked, kind, n),
        "ExtractConstant" => bvRuleOp::<{ ExtractConstant as u32 }>(op, checked, kind, n),
        "FailEq" => bvRuleOp::<{ FailEq as u32 }>(op, checked, kind, n),
        "SimplifyEq" => bvRuleOp::<{ SimplifyEq as u32 }>(op, checked, kind, n),
        "ReflexivityEq" => bvRuleOp::<{ ReflexivityEq as u32 }>(op, checked, kind, n),
        "EvalEquals" => bvRuleOp::<{ EvalEquals as u32 }>(op, checked, kind, n),
        "EvalConcat" => bvRuleOp::<{ EvalConcat as u32 }>(op, checked, kind, n),
        "EvalNot" => bvRuleOp::<{ EvalNot as u32 }>(op, checked, kind, n),
        "EvalMult" => bvRuleOp::<{ EvalMult as u32 }>(op, checked, kind, n),
        "EvalAdd" => bvRuleOp::<{ EvalAdd as u32 }>(op, checked, kind, n),
        "EvalUdiv" => bvRuleOp::<{ EvalUdiv as u32 }>(op, checked, kind, n),
        "EvalUrem" => bvRuleOp::<{ EvalUrem as u32 }>(op, checked, kind, n),
        "EvalShl" => bvRuleOp::<{ EvalShl as u32 }>(op, checked, kind, n),
        "EvalLshr" => bvRuleOp::<{ EvalLshr as u32 }>(op, checked, kind, n),
        "EvalAshr" => bvRuleOp::<{ EvalAshr as u32 }>(op, checked, kind, n),
        "EvalUlt" => bvRuleOp::<{ EvalUlt as u32 }>(op, checked, kind, n),
        "EvalUltBv" => bvRuleOp::<{ EvalUltBv as u32 }>(op, checked, kind, n),
        "EvalUle" => bvRuleOp::<{ EvalUle as u32 }>(op, checked, kind, n),
        "EvalExtract" => bvRuleOp::<{ EvalExtract as u32 }>(op, checked, kind, n),
        "EvalSignExtend" => bvRuleOp::<{ EvalSignExtend as u32 }>(op, checked, kind, n),
        "EvalNeg" => bvRuleOp::<{ EvalNeg as u32 }>(op, checked, kind, n),
        "EvalSlt" => bvRuleOp::<{ EvalSlt as u32 }>(op, checked, kind, n),
        "EvalSltBv" => bvRuleOp::<{ EvalSltBv as u32 }>(op, checked, kind, n),
        "EvalSle" => bvRuleOp::<{ EvalSle as u32 }>(op, checked, kind, n),
        "EvalITEBv" => bvRuleOp::<{ EvalITEBv as u32 }>(op, checked, kind, n),
        "EvalComp" => bvRuleOp::<{ EvalComp as u32 }>(op, checked, kind, n),
        "EvalConstBvSym" => bvRuleOp::<{ EvalConstBvSym as u32 }>(op, checked, kind, n),
        "EvalEagerAtom" => bvRuleOp::<{ EvalEagerAtom as u32 }>(op, checked, kind, n),
        "SizeEliminate" => bvRuleOp::<{ SizeEliminate as u32 }>(op, checked, kind, n),
        "UgtEliminate" => bvRuleOp::<{ UgtEliminate as u32 }>(op, checked, kind, n),
        "UgeEliminate" => bvRuleOp::<{ UgeEliminate as u32 }>(op, checked, kind, n),
        "SgtEliminate" => bvRuleOp::<{ SgtEliminate as u32 }>(op, checked, kind, n),
        "SgeEliminate" => bvRuleOp::<{ SgeEliminate as u32 }>(op, checked, kind, n),
        "SleEliminate" => bvRuleOp::<{ SleEliminate as u32 }>(op, checked, kind, n),
        "UleEliminate" => bvRuleOp::<{ UleEliminate as u32 }>(op, checked, kind, n),
        "SubEliminate" => bvRuleOp::<{ SubEliminate as u32 }>(op, checked, kind, n),
        "RepeatEliminate" => bvRuleOp::<{ RepeatEliminate as u32 }>(op, checked, kind, n),
        "RotateLeftEliminate" => bvRuleOp::<{ RotateLeftEliminate as u32 }>(op, checked, kind, n),
        "RotateRightEliminate" => bvRuleOp::<{ RotateRightEliminate as u32 }>(op, checked, kind, n),
        "NandEliminate" => bvRuleOp::<{ NandEliminate as u32 }>(op, checked, kind, n),
        "NorEliminate" => bvRuleOp::<{ NorEliminate as u32 }>(op, checked, kind, n),
        "XnorEliminate" => bvRuleOp::<{ XnorEliminate as u32 }>(op, checked, kind, n),
        "SdivEliminate" => bvRuleOp::<{ SdivEliminate as u32 }>(op, checked, kind, n),
        "SremEliminate" => bvRuleOp::<{ SremEliminate as u32 }>(op, checked, kind, n),
        "SmodEliminate" => bvRuleOp::<{ SmodEliminate as u32 }>(op, checked, kind, n),
        "ZeroExtendEliminate" => bvRuleOp::<{ ZeroExtendEliminate as u32 }>(op, checked, kind, n),
        "RedorEliminate" => bvRuleOp::<{ RedorEliminate as u32 }>(op, checked, kind, n),
        "RedandEliminate" => bvRuleOp::<{ RedandEliminate as u32 }>(op, checked, kind, n),
        "NegoEliminate" => bvRuleOp::<{ NegoEliminate as u32 }>(op, checked, kind, n),
        "UaddoEliminate" => bvRuleOp::<{ UaddoEliminate as u32 }>(op, checked, kind, n),
        "SaddoEliminate" => bvRuleOp::<{ SaddoEliminate as u32 }>(op, checked, kind, n),
        "UmuloEliminate" => bvRuleOp::<{ UmuloEliminate as u32 }>(op, checked, kind, n),
        "SmuloEliminate" => bvRuleOp::<{ SmuloEliminate as u32 }>(op, checked, kind, n),
        "UsuboEliminate" => bvRuleOp::<{ UsuboEliminate as u32 }>(op, checked, kind, n),
        "SsuboEliminate" => bvRuleOp::<{ SsuboEliminate as u32 }>(op, checked, kind, n),
        "SdivoEliminate" => bvRuleOp::<{ SdivoEliminate as u32 }>(op, checked, kind, n),
        "BitConst" => bvRuleOp::<{ BitConst as u32 }>(op, checked, kind, n),
        "BvIteConstCond" => bvRuleOp::<{ BvIteConstCond as u32 }>(op, checked, kind, n),
        "BvIteEqualChildren" => bvRuleOp::<{ BvIteEqualChildren as u32 }>(op, checked, kind, n),
        "BvIteConstChildren" => bvRuleOp::<{ BvIteConstChildren as u32 }>(op, checked, kind, n),
        "BvIteEqualCond" => bvRuleOp::<{ BvIteEqualCond as u32 }>(op, checked, kind, n),
        "BvIteMergeThenIf" => bvRuleOp::<{ BvIteMergeThenIf as u32 }>(op, checked, kind, n),
        "BvIteMergeElseIf" => bvRuleOp::<{ BvIteMergeElseIf as u32 }>(op, checked, kind, n),
        "BvIteMergeThenElse" => bvRuleOp::<{ BvIteMergeThenElse as u32 }>(op, checked, kind, n),
        "BvIteMergeElseElse" => bvRuleOp::<{ BvIteMergeElseElse as u32 }>(op, checked, kind, n),
        "BvComp" => bvRuleOp::<{ BvComp as u32 }>(op, checked, kind, n),
        "ShlByConst" => bvRuleOp::<{ ShlByConst as u32 }>(op, checked, kind, n),
        "LshrByConst" => bvRuleOp::<{ LshrByConst as u32 }>(op, checked, kind, n),
        "AshrByConst" => bvRuleOp::<{ AshrByConst as u32 }>(op, checked, kind, n),
        "AndOrXorConcatPullUp" => bvRuleOp::<{ AndOrXorConcatPullUp as u32 }>(op, checked, kind, n),
        "XorOnes" => bvRuleOp::<{ XorOnes as u32 }>(op, checked, kind, n),
        "XorZero" => bvRuleOp::<{ XorZero as u32 }>(op, checked, kind, n),
        "NotIdemp" => bvRuleOp::<{ NotIdemp as u32 }>(op, checked, kind, n),
        "UltZero" => bvRuleOp::<{ UltZero as u32 }>(op, checked, kind, n),
        "UltOne" => bvRuleOp::<{ UltOne as u32 }>(op, checked, kind, n),
        "UltOnes" => bvRuleOp::<{ UltOnes as u32 }>(op, checked, kind, n),
        "UltSelf" => bvRuleOp::<{ UltSelf as u32 }>(op, checked, kind, n),
        "UleZero" => bvRuleOp::<{ UleZero as u32 }>(op, checked, kind, n),
        "UleSelf" => bvRuleOp::<{ UleSelf as u32 }>(op, checked, kind, n),
        "ZeroUle" => bvRuleOp::<{ ZeroUle as u32 }>(op, checked, kind, n),
        "UleMax" => bvRuleOp::<{ UleMax as u32 }>(op, checked, kind, n),
        "SltSelf" => bvRuleOp::<{ SltSelf as u32 }>(op, checked, kind, n),
        "MultPow2" => bvRuleOp::<{ MultPow2 as u32 }>(op, checked, kind, n),
        "ExtractMultLeadingBit" => {
            bvRuleOp::<{ ExtractMultLeadingBit as u32 }>(op, checked, kind, n)
        }
        "NegIdemp" => bvRuleOp::<{ NegIdemp as u32 }>(op, checked, kind, n),
        "UdivPow2" => bvRuleOp::<{ UdivPow2 as u32 }>(op, checked, kind, n),
        "UdivZero" => bvRuleOp::<{ UdivZero as u32 }>(op, checked, kind, n),
        "UdivOne" => bvRuleOp::<{ UdivOne as u32 }>(op, checked, kind, n),
        "UremPow2" => bvRuleOp::<{ UremPow2 as u32 }>(op, checked, kind, n),
        "UremOne" => bvRuleOp::<{ UremOne as u32 }>(op, checked, kind, n),
        "UremSelf" => bvRuleOp::<{ UremSelf as u32 }>(op, checked, kind, n),
        "ShiftZero" => bvRuleOp::<{ ShiftZero as u32 }>(op, checked, kind, n),
        "UgtUrem" => bvRuleOp::<{ UgtUrem as u32 }>(op, checked, kind, n),
        "MergeSignExtend" => bvRuleOp::<{ MergeSignExtend as u32 }>(op, checked, kind, n),
        "SignExtendEqConst" => bvRuleOp::<{ SignExtendEqConst as u32 }>(op, checked, kind, n),
        "ZeroExtendUltConst" => bvRuleOp::<{ ZeroExtendUltConst as u32 }>(op, checked, kind, n),
        "SignExtendUltConst" => bvRuleOp::<{ SignExtendUltConst as u32 }>(op, checked, kind, n),
        "IneqElimConversion" => bvRuleOp::<{ IneqElimConversion as u32 }>(op, checked, kind, n),
        "MultSlice" => bvRuleOp::<{ MultSlice as u32 }>(op, checked, kind, n),
        "UltAddOne" => bvRuleOp::<{ UltAddOne as u32 }>(op, checked, kind, n),
        "MultSltMult" => bvRuleOp::<{ MultSltMult as u32 }>(op, checked, kind, n),
        "ExtractNot" => bvRuleOp::<{ ExtractNot as u32 }>(op, checked, kind, n),
        "ExtractSignExtend" => bvRuleOp::<{ ExtractSignExtend as u32 }>(op, checked, kind, n),
        "FlattenAssocCommut" => bvRuleOp::<{ FlattenAssocCommut as u32 }>(op, checked, kind, n),
        "AddCombineLikeTerms" => bvRuleOp::<{ AddCombineLikeTerms as u32 }>(op, checked, kind, n),
        "MultSimplify" => bvRuleOp::<{ MultSimplify as u32 }>(op, checked, kind, n),
        "MultDistribConst" => bvRuleOp::<{ MultDistribConst as u32 }>(op, checked, kind, n),
        "MultDistrib" => bvRuleOp::<{ MultDistrib as u32 }>(op, checked, kind, n),
        "SolveEq" => bvRuleOp::<{ SolveEq as u32 }>(op, checked, kind, n),
        "BitwiseEq" => bvRuleOp::<{ BitwiseEq as u32 }>(op, checked, kind, n),
        "NegSub" => bvRuleOp::<{ NegSub as u32 }>(op, checked, kind, n),
        "NegAdd" => bvRuleOp::<{ NegAdd as u32 }>(op, checked, kind, n),
        "AndSimplify" => bvRuleOp::<{ AndSimplify as u32 }>(op, checked, kind, n),
        "FlattenAssocCommutNoDuplicates" => {
            bvRuleOp::<{ FlattenAssocCommutNoDuplicates as u32 }>(op, checked, kind, n)
        }
        "OrSimplify" => bvRuleOp::<{ OrSimplify as u32 }>(op, checked, kind, n),
        "XorSimplify" => bvRuleOp::<{ XorSimplify as u32 }>(op, checked, kind, n),
        "BitwiseSlicing" => bvRuleOp::<{ BitwiseSlicing as u32 }>(op, checked, kind, n),
        _ => panic!("unknown BV rule {rule}"),
    }
}
fn bvLinear(n: &Node) -> Node {
    LinearRewriteStrategy::<
        RewriteRule<{ ConcatFlatten as u32 }>,
        RewriteRule<{ ConcatExtractMerge as u32 }>,
        RewriteRule<{ ConcatConstantMerge as u32 }>,
        RewriteRule<{ ExtractExtract as u32 }>,
        RewriteRule<{ ExtractWhole as u32 }>,
        RewriteRule<{ ExtractConcat as u32 }>,
        RewriteRule<{ ExtractConstant as u32 }>,
        RewriteRule<{ FailEq as u32 }>,
        RewriteRule<{ SimplifyEq as u32 }>,
        RewriteRule<{ ReflexivityEq as u32 }>,
        RewriteRule<{ EvalConcat as u32 }>,
        RewriteRule<{ EvalNot as u32 }>,
        RewriteRule<{ EvalAdd as u32 }>,
        RewriteRule<{ EvalMult as u32 }>,
        RewriteRule<{ EvalNeg as u32 }>,
        RewriteRule<{ EvalUdiv as u32 }>,
        RewriteRule<{ EvalUrem as u32 }>,
        RewriteRule<{ EvalUlt as u32 }>,
        RewriteRule<{ EvalEquals as u32 }>,
        RewriteRule<{ EmptyRule as u32 }>,
    >::apply(n)
}

fn stringSkolemIdOf(name: &str) -> StringSkolemId {
    match name {
        "SK_PURIFY" => StringSkolemId::SK_PURIFY,
        "SK_ID_C_SPT" => StringSkolemId::SK_ID_C_SPT,
        "SK_ID_C_SPT_REV" => StringSkolemId::SK_ID_C_SPT_REV,
        "SK_ID_VC_SPT" => StringSkolemId::SK_ID_VC_SPT,
        "SK_ID_VC_SPT_REV" => StringSkolemId::SK_ID_VC_SPT_REV,
        "SK_ID_V_UNIFIED_SPT" => StringSkolemId::SK_ID_V_UNIFIED_SPT,
        "SK_ID_V_UNIFIED_SPT_REV" => StringSkolemId::SK_ID_V_UNIFIED_SPT_REV,
        "SK_FIRST_CTN_PRE" => StringSkolemId::SK_FIRST_CTN_PRE,
        "SK_FIRST_CTN_POST" => StringSkolemId::SK_FIRST_CTN_POST,
        "SK_PREFIX" => StringSkolemId::SK_PREFIX,
        "SK_SUFFIX_REM" => StringSkolemId::SK_SUFFIX_REM,
        "RE_FIRST_MATCH_PRE" => StringSkolemId::RE_FIRST_MATCH_PRE,
        "RE_FIRST_MATCH" => StringSkolemId::RE_FIRST_MATCH,
        "RE_FIRST_MATCH_POST" => StringSkolemId::RE_FIRST_MATCH_POST,
        _ => panic!("unknown StringSkolemId {name}"),
    }
}

fn proofRuleOf(name: &str) -> ProofRule {
    match name {
        "ASSUME" => ProofRule::ASSUME,
        "SCOPE" => ProofRule::SCOPE,
        "SUBS" => ProofRule::SUBS,
        "MACRO_REWRITE" => ProofRule::MACRO_REWRITE,
        "EVALUATE" => ProofRule::EVALUATE,
        "DISTINCT_VALUES" => ProofRule::DISTINCT_VALUES,
        "ACI_NORM" => ProofRule::ACI_NORM,
        "ABSORB" => ProofRule::ABSORB,
        "MACRO_SR_EQ_INTRO" => ProofRule::MACRO_SR_EQ_INTRO,
        "MACRO_SR_PRED_ELIM" => ProofRule::MACRO_SR_PRED_ELIM,
        "ANNOTATE" => ProofRule::ANNOTATE,
        "TRUST_THEORY_REWRITE" => ProofRule::TRUST_THEORY_REWRITE,
        "MACRO_SR_PRED_INTRO" => ProofRule::MACRO_SR_PRED_INTRO,
        "MACRO_SR_PRED_TRANSFORM" => ProofRule::MACRO_SR_PRED_TRANSFORM,
        "THEORY_REWRITE" => ProofRule::THEORY_REWRITE,
        "TRUST" => ProofRule::TRUST,
        "SAT_REFUTATION" => ProofRule::SAT_REFUTATION,
        "DRAT_REFUTATION" => ProofRule::DRAT_REFUTATION,
        "SAT_EXTERNAL_PROVE" => ProofRule::SAT_EXTERNAL_PROVE,
        "RESOLUTION" => ProofRule::RESOLUTION,
        "CHAIN_RESOLUTION" => ProofRule::CHAIN_RESOLUTION,
        "FACTORING" => ProofRule::FACTORING,
        "REORDERING" => ProofRule::REORDERING,
        "CHAIN_M_RESOLUTION" => ProofRule::CHAIN_M_RESOLUTION,
        "SPLIT" => ProofRule::SPLIT,
        "EQ_RESOLVE" => ProofRule::EQ_RESOLVE,
        "MODUS_PONENS" => ProofRule::MODUS_PONENS,
        "NOT_NOT_ELIM" => ProofRule::NOT_NOT_ELIM,
        "CONTRA" => ProofRule::CONTRA,
        "AND_ELIM" => ProofRule::AND_ELIM,
        "AND_INTRO" => ProofRule::AND_INTRO,
        "NOT_OR_ELIM" => ProofRule::NOT_OR_ELIM,
        "IMPLIES_ELIM" => ProofRule::IMPLIES_ELIM,
        "NOT_IMPLIES_ELIM1" => ProofRule::NOT_IMPLIES_ELIM1,
        "NOT_IMPLIES_ELIM2" => ProofRule::NOT_IMPLIES_ELIM2,
        "EQUIV_ELIM1" => ProofRule::EQUIV_ELIM1,
        "EQUIV_ELIM2" => ProofRule::EQUIV_ELIM2,
        "NOT_EQUIV_ELIM1" => ProofRule::NOT_EQUIV_ELIM1,
        "NOT_EQUIV_ELIM2" => ProofRule::NOT_EQUIV_ELIM2,
        "XOR_ELIM1" => ProofRule::XOR_ELIM1,
        "XOR_ELIM2" => ProofRule::XOR_ELIM2,
        "NOT_XOR_ELIM1" => ProofRule::NOT_XOR_ELIM1,
        "NOT_XOR_ELIM2" => ProofRule::NOT_XOR_ELIM2,
        "ITE_ELIM1" => ProofRule::ITE_ELIM1,
        "ITE_ELIM2" => ProofRule::ITE_ELIM2,
        "NOT_ITE_ELIM1" => ProofRule::NOT_ITE_ELIM1,
        "NOT_ITE_ELIM2" => ProofRule::NOT_ITE_ELIM2,
        "NOT_AND" => ProofRule::NOT_AND,
        "CNF_AND_POS" => ProofRule::CNF_AND_POS,
        "CNF_AND_NEG" => ProofRule::CNF_AND_NEG,
        "CNF_OR_POS" => ProofRule::CNF_OR_POS,
        "CNF_OR_NEG" => ProofRule::CNF_OR_NEG,
        "CNF_IMPLIES_POS" => ProofRule::CNF_IMPLIES_POS,
        "CNF_IMPLIES_NEG1" => ProofRule::CNF_IMPLIES_NEG1,
        "CNF_IMPLIES_NEG2" => ProofRule::CNF_IMPLIES_NEG2,
        "CNF_EQUIV_POS1" => ProofRule::CNF_EQUIV_POS1,
        "CNF_EQUIV_POS2" => ProofRule::CNF_EQUIV_POS2,
        "CNF_EQUIV_NEG1" => ProofRule::CNF_EQUIV_NEG1,
        "CNF_EQUIV_NEG2" => ProofRule::CNF_EQUIV_NEG2,
        "CNF_XOR_POS1" => ProofRule::CNF_XOR_POS1,
        "CNF_XOR_POS2" => ProofRule::CNF_XOR_POS2,
        "CNF_XOR_NEG1" => ProofRule::CNF_XOR_NEG1,
        "CNF_XOR_NEG2" => ProofRule::CNF_XOR_NEG2,
        "CNF_ITE_POS1" => ProofRule::CNF_ITE_POS1,
        "CNF_ITE_POS2" => ProofRule::CNF_ITE_POS2,
        "CNF_ITE_POS3" => ProofRule::CNF_ITE_POS3,
        "CNF_ITE_NEG1" => ProofRule::CNF_ITE_NEG1,
        "CNF_ITE_NEG2" => ProofRule::CNF_ITE_NEG2,
        "CNF_ITE_NEG3" => ProofRule::CNF_ITE_NEG3,
        "REFL" => ProofRule::REFL,
        "SYMM" => ProofRule::SYMM,
        "TRANS" => ProofRule::TRANS,
        "CONG" => ProofRule::CONG,
        "NARY_CONG" => ProofRule::NARY_CONG,
        "PAIRWISE_CONG" => ProofRule::PAIRWISE_CONG,
        "TRUE_INTRO" => ProofRule::TRUE_INTRO,
        "TRUE_ELIM" => ProofRule::TRUE_ELIM,
        "FALSE_INTRO" => ProofRule::FALSE_INTRO,
        "FALSE_ELIM" => ProofRule::FALSE_ELIM,
        "HO_CONG" => ProofRule::HO_CONG,
        "UBV_TO_INT_RANGE" => ProofRule::UBV_TO_INT_RANGE,
        "SKOLEM_INTRO" => ProofRule::SKOLEM_INTRO,
        "INSTANTIATE" => ProofRule::INSTANTIATE,
        "ALPHA_EQUIV" => ProofRule::ALPHA_EQUIV,
        "QUANT_VAR_REORDERING" => ProofRule::QUANT_VAR_REORDERING,
        "CONCAT_SPLIT" => ProofRule::CONCAT_SPLIT,
        "CONCAT_CSPLIT" => ProofRule::CONCAT_CSPLIT,
        "CONCAT_LPROP" => ProofRule::CONCAT_LPROP,
        "CONCAT_CPROP" => ProofRule::CONCAT_CPROP,
        "UNKNOWN" => ProofRule::UNKNOWN,
        _ => panic!("unknown ProofRule {name}"),
    }
}

#[path = "compare_nodes/equality.rs"]
mod equality;
#[path = "compare_nodes/proofs.rs"]
mod proofs;

fn main() {
    let nm = NodeManager::new();
    let sm = nm.getSkolemManager();
    let mut live: Vec<Node> = Vec::new();
    let mut proofCases: Option<proofs::Cases> = None;
    let mut equalityCases: Option<equality::Cases> = None;
    let mut arith_substitutions: Vec<ArithSubs> = Vec::new();
    let mut arith_entails: Vec<Option<ArithEntail>> = Vec::new();
    let mut regexp_entails: Vec<RegExpEntail> = Vec::new();
    let mut substitutions: Vec<Option<eikon::Subs>> = Vec::new();
    // SubstitutionMaps, and the context that SM push and pop change
    let smContext = Context::new();
    let mut substitutionMaps: Vec<eikon::theory::substitutions::SubstitutionMap> = Vec::new();
    let mut polys: Vec<PolyNorm> = Vec::new();
    let mut msums: Vec<BTreeMap<Node, Node>> = Vec::new();
    let mut sums: Vec<aa::Sum> = Vec::new();
    let mut cs = ContextState::default();
    let mut quantAttributes = QuantAttributes::new();
    let mut qa = QAttributes::new();
    let mut phaseRequirements: Vec<Option<QuantPhaseReq>> = Vec::new();
    let mut bvInverters: Vec<BvInverter> = Vec::new();
    let mut bvPaths: Vec<Vec<u32>> = Vec::new();
    let mut datatypes: Vec<TypeNode> = Vec::new();
    let builtin = std::cell::OnceCell::new();
    let boolean = std::cell::OnceCell::new();
    let uf = std::cell::OnceCell::new();
    let bv = std::cell::OnceCell::new();
    let arith: std::cell::OnceCell<Rc<ArithRewriter>> = std::cell::OnceCell::new();
    let strings: std::cell::OnceCell<Rc<StringsRewriter>> = std::cell::OnceCell::new();
    let arrays: std::cell::OnceCell<Rc<TheoryArraysRewriter>> = std::cell::OnceCell::new();
    let sets: std::cell::OnceCell<Rc<TheorySetsRewriter>> = std::cell::OnceCell::new();
    let dtOptions = Rc::new(RefCell::new(Options::default()));
    let dtEvaluator = Rc::new(Evaluator::new(None, None));
    let datatypesRewriter: std::cell::OnceCell<Rc<DatatypesRewriter>> = std::cell::OnceCell::new();
    let quantOptions = Rc::new(RefCell::new(Options::default()));
    let quantRewriter: std::cell::OnceCell<Rc<QuantifiersRewriter>> = std::cell::OnceCell::new();
    let mut resourceCases: Vec<ResourceCase> = Vec::new();
    let registry = StatisticsRegistry::new(Some(true), Some(true), Some(false));
    let resourceManager = Rc::new(ResourceManager::new(&registry, &Rc::default()));
    let rr = Rewriter::new(&nm);
    rr.setResourceManager(Some(resourceManager));
    let mut skolem_caches: Vec<SkolemCache> = Vec::new();
    let stdout = std::io::stdout();
    let mut out = std::io::BufWriter::new(stdout.lock());
    for line in std::io::stdin().lock().lines() {
        let line = line.unwrap();
        let f: Vec<&str> = line.split_whitespace().collect();
        if f[0].starts_with('c') || f[0].starts_with('k') {
            contextOp(&f, &live, &mut cs, &mut out);
            continue;
        }
        if f[0] == "EQ" {
            let e = equalityCases.get_or_insert_with(|| equality::Cases::new(&nm));
            e.op(&f[1..], &live, &mut out);
            continue;
        }
        if matches!(f[0], "PF" | "PC" | "PA" | "PD" | "PB" | "DB" | "PG" | "TN") {
            let p = proofCases.get_or_insert_with(|| proofs::Cases::new(&nm, &rr, &registry));
            p.op(&f, &mut live, &mut out);
            continue;
        }
        if f[0] == "BV" {
            let idx = |j: usize| f[j].parse::<usize>().unwrap();
            if f[1] == "new" {
                bvInverters.push(BvInverter::new());
                bvPaths.push(Vec::new());
                writeln!(out, "-").unwrap();
                continue;
            }
            let n = match f[1] {
                "variable" => bvInverters[idx(2)].getSolveVariable(&sortOf(&nm, &datatypes, f[3])),
                "path" => {
                    bvPaths[idx(2)] = f[5..].iter().map(|v| v.parse().unwrap()).collect();
                    bvInverters[idx(2)].getPathToPv(
                        &live[idx(3)],
                        &live[idx(4)],
                        &mut bvPaths[idx(2)],
                    )
                }
                "solve" => bvInverters[idx(2)].solveBvLit(
                    &live[idx(3)],
                    &live[idx(4)],
                    &mut bvPaths[idx(2)],
                ),
                "invert" => {
                    let mut disallowed = eikon::util::hash::HashSet::default();
                    disallowed.insert(Kind::BITVECTOR_CONCAT);
                    TheoryBoolRewriter::getBvInvertSolve(
                        &nm,
                        &live[idx(2)],
                        &live[idx(3)],
                        &mut disallowed,
                        None,
                    )
                }
                _ => panic!("unknown inverter command {}", f[1]),
            };
            let path = if matches!(f[1], "path" | "solve") {
                bvPaths[idx(2)]
                    .iter()
                    .map(u32::to_string)
                    .collect::<Vec<_>>()
                    .join(",")
            } else {
                "-".to_owned()
            };
            writeln!(out, "cv= {} path:{} p= {}", n.getId(), path, n.toString()).unwrap();
            live.push(n);
            continue;
        }
        if f[0] == "BI" {
            let idx = |j: usize| f[j].parse::<usize>().unwrap();
            let pol = f[2] != "0";
            let litk = kindOf(f[3]);
            let i = idx(4);
            let x = &live[idx(5)];
            let s = &live[idx(6)];
            let t = &live[idx(7)];
            let sv_t = &live[idx(8)];
            let n = match f[1] {
                "mult" => bi::getICBvMult(pol, litk, Kind::BITVECTOR_MULT, i, x, s, t),
                "urem" => bi::getICBvUrem(pol, litk, Kind::BITVECTOR_UREM, i, x, s, t),
                "udiv" => bi::getICBvUdiv(pol, litk, Kind::BITVECTOR_UDIV, i, x, s, t),
                "and" => bi::getICBvAndOr(pol, litk, Kind::BITVECTOR_AND, i, x, s, t),
                "or" => bi::getICBvAndOr(pol, litk, Kind::BITVECTOR_OR, i, x, s, t),
                "lshr" => bi::getICBvLshr(pol, litk, Kind::BITVECTOR_LSHR, i, x, s, t),
                "ashr" => bi::getICBvAshr(pol, litk, Kind::BITVECTOR_ASHR, i, x, s, t),
                "shl" => bi::getICBvShl(pol, litk, Kind::BITVECTOR_SHL, i, x, s, t),
                "sext" => bi::getICBvSext(pol, litk, i, x, sv_t, t),
                _ => panic!("unknown inversion condition {}", f[1]),
            };
            writeln!(out, "cv= {} p= {}", n.getId(), n.toString()).unwrap();
            live.push(n);
            continue;
        }
        if f[0] == "QO" {
            let mut opts = quantOptions.borrow_mut();
            if f[1] == "reset" {
                *opts = Options::default();
            } else {
                let q = opts.write_quantifiers();
                match f[1] {
                    "miniscope" => {
                        q.miniscopeQuant = match f[2] {
                            "off" => MiniscopeQuantMode::OFF,
                            "conj" => MiniscopeQuantMode::CONJ,
                            "fv" => MiniscopeQuantMode::FV,
                            "agg" => MiniscopeQuantMode::AGG,
                            _ => MiniscopeQuantMode::CONJ_AND_FV,
                        }
                    }
                    "ite" => {
                        q.iteLiftQuant = match f[2] {
                            "none" => IteLiftQuantMode::NONE,
                            "all" => IteLiftQuantMode::ALL,
                            _ => IteLiftQuantMode::SIMPLE,
                        }
                    }
                    "strict" => {
                        q.userPatternsQuant = if f[2] == "1" {
                            UserPatMode::STRICT
                        } else {
                            UserPatMode::TRUST
                        }
                    }
                    "fmf" => q.prenexQuant = PrenexQuantMode::NONE,
                    "miniscopeUser" => q.miniscopeQuantUser = f[2] == "1",
                    "prenexUser" => q.prenexQuantUser = f[2] == "1",
                    "var" => q.varElimQuant = f[2] == "1",
                    "ineq" => q.varIneqElimQuant = f[2] == "1",
                    _ => panic!("unknown quantifier option"),
                }
            }
            writeln!(out, "-").unwrap();
            continue;
        }
        if f[0] == "QW" {
            let n = &live[f[2].parse::<usize>().unwrap()];
            let tf = |b| if b { "t" } else { "f" };
            if f[1] == "info" {
                writeln!(
                    out,
                    "qw= literal:{} closure:{} standard:{}",
                    tf(QuantifiersRewriter::isLiteral(n)),
                    tf(eikon::expr::node_algorithm::hasClosure(n)),
                    tf(n.getKind() == Kind::FORALL
                        && QuantifiersRewriter::isStandard(n, &quantOptions.borrow()))
                )
                .unwrap();
            } else {
                let t = &live[f[3].parse::<usize>().unwrap()];
                writeln!(
                    out,
                    "qw= safe:{}",
                    tf(QuantifiersRewriter::isSafeSubsTerm(n, t))
                )
                .unwrap();
            }
            continue;
        }
        if f[0] == "QS" {
            let n = QuantDSplit::split(
                &nm,
                &live[f[1].parse::<usize>().unwrap()],
                f[2].parse().unwrap(),
            );
            writeln!(out, "cv= {} p= {}", n.getId(), n.toString()).unwrap();
            live.push(n);
            continue;
        }
        if f[0] == "QP" {
            let idx = |j: usize| f[j].parse::<usize>().unwrap();
            let b = |v| if v { "t" } else { "f" };
            match f[1] {
                "new" => {
                    let pr = if f[2] == "-" {
                        QuantPhaseReq::new()
                    } else {
                        QuantPhaseReq::new_node(&live[idx(2)], Some(f[3] != "0"))
                    };
                    phaseRequirements.push(Some(pr));
                    writeln!(out, "-").unwrap();
                }
                "drop" => {
                    phaseRequirements[idx(2)] = None;
                    writeln!(out, "-").unwrap();
                }
                "init" => {
                    phaseRequirements[idx(2)]
                        .as_mut()
                        .unwrap()
                        .initialize(&live[idx(3)], f[4] != "0");
                    writeln!(out, "-").unwrap();
                }
                "query" => {
                    let pr = phaseRequirements[idx(2)].as_ref().unwrap();
                    writeln!(
                        out,
                        "qp= known:{} value:{}",
                        b(pr.isPhaseReq(&live[idx(3)])),
                        b(pr.getPhaseReq(&live[idx(3)]))
                    )
                    .unwrap();
                }
                "state" => {
                    let pr = phaseRequirements[idx(2)].as_ref().unwrap();
                    write!(out, "cv= phase").unwrap();
                    for (n, phase) in &pr.d_phase_reqs {
                        write!(out, " {} {}", n.getId(), b(*phase)).unwrap();
                    }
                    write!(out, " eq").unwrap();
                    for (n, phase) in &pr.d_phase_reqs_equality {
                        write!(out, " {} {}", n.getId(), b(*phase)).unwrap();
                    }
                    write!(out, " term").unwrap();
                    for (n, value) in &pr.d_phase_reqs_equality_term {
                        write!(out, " {} {}", n.getId(), value.getId()).unwrap();
                    }
                    writeln!(out).unwrap();
                }
                "polarity" | "entail" => {
                    let mut has = true;
                    let mut pol = true;
                    let op = if f[1] == "polarity" {
                        QuantPhaseReq::getPolarity
                    } else {
                        QuantPhaseReq::getEntailPolarity
                    };
                    op(
                        &live[idx(2)],
                        idx(3),
                        f[4] != "0",
                        f[5] != "0",
                        &mut has,
                        &mut pol,
                    );
                    writeln!(out, "qp= has:{} pol:{}", b(has), b(pol)).unwrap();
                }
                _ => panic!("unknown phase requirement operation {}", f[1]),
            }
            continue;
        }
        if f[0] == "QA" {
            let idx = |j: usize| f[j].parse::<usize>().unwrap();
            let b = |v| if v { "t" } else { "f" };
            match f[1] {
                "reset" => {
                    quantAttributes = QuantAttributes::new();
                    writeln!(out, "-").unwrap();
                }
                "clear" => {
                    qa = QAttributes::new();
                    writeln!(out, "-").unwrap();
                }
                "set" => {
                    let values: Vec<Node> = f[4..]
                        .iter()
                        .map(|s| live[s.parse::<usize>().unwrap()].clone())
                        .collect();
                    QuantAttributes::setUserAttribute(f[2], &live[idx(3)], &values);
                    writeln!(out, "-").unwrap();
                }
                "sygus" => {
                    live[idx(2)].setAttribute(SygusAttribute, f[3] != "0");
                    writeln!(out, "-").unwrap();
                }
                "side" => {
                    live[idx(2)].setAttribute(SygusSideConditionAttribute, live[idx(3)].clone());
                    writeln!(out, "-").unwrap();
                }
                "id" => {
                    live[idx(2)].setAttribute(QuantIdNumAttribute, f[3].parse::<u64>().unwrap());
                    writeln!(out, "-").unwrap();
                }
                "setlevel" => {
                    QuantAttributes::setInstantiationLevelAttr(
                        &live[idx(2)],
                        f[3].parse().unwrap(),
                    );
                    writeln!(out, "-").unwrap();
                }
                "level" => {
                    let mut level = f[3].parse().unwrap();
                    let has = QuantAttributes::getInstantiationLevel(&live[idx(2)], &mut level);
                    writeln!(out, "qa= has:{} level:{}", b(has), level).unwrap();
                }
                "compute" | "accum" => {
                    let mut fresh = QAttributes::new();
                    let a = if f[1] == "compute" {
                        &mut fresh
                    } else {
                        &mut qa
                    };
                    QuantAttributes::computeQuantAttributes(&live[idx(2)], a);
                    writeln!(out, "cv= {} {} {} {} p= pattern:{} pool:{} sygus:{} inst:{} preserve:{} elim:{} partial:{} bounded:{} standard:{}",
                        a.d_ipl.getId(), a.d_sygusSideCondition.getId(), a.d_name.getId(), a.d_qid_num.getId(),
                        b(a.d_hasPattern), b(a.d_hasPool), b(a.d_sygus), a.d_qinstLevel, b(a.d_preserveStructure),
                        b(a.d_quant_elim), b(a.d_quant_elim_partial), b(a.d_isQuantBounded), b(a.isStandard())).unwrap();
                }
                "cache" => {
                    quantAttributes.computeAttributes(&live[idx(2)]);
                    writeln!(out, "-").unwrap();
                }
                "query" => {
                    let q = &live[idx(2)];
                    writeln!(
                        out,
                        "cv= {} {} p= sygus:{} inst:{} elim:{} partial:{} bounded:{} id:{} text:{}",
                        quantAttributes.getQuantName(q).getId(),
                        quantAttributes.getQuantIdNumNode(q).getId(),
                        b(quantAttributes.isSygus(q)),
                        quantAttributes.getQuantInstLevel(q),
                        b(quantAttributes.isQuantElim(q)),
                        b(quantAttributes.isQuantElimPartial(q)),
                        b(quantAttributes.isQuantBounded(q)),
                        quantAttributes.getQuantIdNum(q),
                        quantAttributes.quantToString(q)
                    )
                    .unwrap();
                }
                "check" => {
                    let q = &live[idx(2)];
                    writeln!(
                        out,
                        "qa= sygus:{} pattern:{}",
                        b(QuantAttributes::checkSygusConjecture(q)),
                        b(QuantAttributes::hasPattern(q))
                    )
                    .unwrap();
                }
                "annotation" => {
                    writeln!(
                        out,
                        "qa= sygus:{}",
                        b(QuantAttributes::checkSygusConjectureAnnotation(
                            &live[idx(2)]
                        ))
                    )
                    .unwrap();
                }
                "attr" | "named" | "bounded" => {
                    let n = match f[1] {
                        "attr" if f[2] == "preserve" => QuantAttributes::mkAttrPreserveStructure(&nm),
                        "attr" => QuantAttributes::mkAttrQuantifierElimination(&nm),
                        "named" => mkNamedQuant(kindOf(f[2]), &live[idx(3)], &live[idx(4)], f[5]),
                        _ => eikon::theory::quantifiers::fmf::bounded_integers::BoundedIntegers::mkBoundedForall(&nm, &live[idx(2)], &live[idx(3)]),
                    };
                    writeln!(out, "cv= {} p= {}", n.getId(), n.toString()).unwrap();
                    live.push(n);
                }
                _ => panic!("unknown quantifier attribute operation {}", f[1]),
            }
            continue;
        }
        if f[0] == "DP" {
            let param = nm.mkSort_name(&format!("{}_T", f[1]), None);
            let dt = DType::new_params(f[1], std::slice::from_ref(&param));
            let nil = Rc::new(DTypeConstructor::new(format!("{}_nil", f[1]), None));
            dt.addConstructor(nil);
            let cons = Rc::new(DTypeConstructor::new(format!("{}_cons", f[1]), None));
            cons.addArg(format!("{}_head", f[1]), &param);
            cons.addArgSelf(format!("{}_tail", f[1]));
            dt.addConstructor(cons);
            let generic = nm.mkDatatypeType(&dt);
            let actual = sortOf(&nm, &datatypes, f[2]);
            let instance = generic.instantiate(&[actual]);
            writeln!(out, "{} {}", generic.getId(), instance.getId()).unwrap();
            datatypes.extend([generic, instance]);
            continue;
        }
        if f[0] == "DH" {
            if f[1] == "options" {
                dtOptions.borrow_mut().write_datatypes().dtSharedSelectors = f[2] != "0";
                writeln!(out, "-").unwrap();
                continue;
            }
            let n = if f[1] == "project-op" {
                let indices = f[2..].iter().map(|s| s.parse().unwrap()).collect();
                nm.mkConst_kind(Kind::TUPLE_PROJECT_OP, &ProjectOp::new(indices))
            } else {
                let n = &live[f[2].parse::<usize>().unwrap()];
                match f[1] {
                    "normalize" => DatatypesRewriter::normalizeConstant(n),
                    "expand" => datatypesRewriter.get().unwrap().expandDefinition(n),
                    "updater" => datatypesRewriter.get().unwrap().expandUpdater(n),
                    "selector" => DatatypesRewriter::expandApplySelector(n, f[3] != "0"),
                    "projection" => {
                        let indices: Vec<u32> = f[3..].iter().map(|s| s.parse().unwrap()).collect();
                        TupleUtils::getTupleProjection(&indices, n)
                    }
                    _ => panic!("unknown datatype helper {}", f[1]),
                }
            };
            if n.isNull() {
                writeln!(out, "cv= null").unwrap();
            } else {
                writeln!(out, "cv= {} p= {}", n.getId(), n.toString()).unwrap();
            }
            live.push(n);
            continue;
        }
        if f[0] == "SN" {
            let idx = |j: usize| f[j].parse::<usize>().unwrap();
            let n = match f[1] {
                "normal" => {
                    writeln!(
                        out,
                        "sn= {}",
                        if NormalForm::checkNormalConstant(&live[idx(2)]) {
                            "t"
                        } else {
                            "f"
                        }
                    )
                    .unwrap();
                    continue;
                }
                "elements" => {
                    let elements = NormalForm::getElementsFromNormalConstant(&live[idx(2)]);
                    write!(out, "sn= count:{}", elements.len()).unwrap();
                    for n in elements {
                        write!(out, " {}", n.getId()).unwrap();
                    }
                    writeln!(out).unwrap();
                    continue;
                }
                "empty" => nm.mkConst(&eikon::EmptySet::new(&sortOf(&nm, &datatypes, f[2]))),
                "from" => {
                    let tn = sortOf(&nm, &datatypes, f[2]);
                    if f[3] == "n" {
                        let elements: BTreeSet<Node> = f[4..]
                            .iter()
                            .map(|i| live[i.parse::<usize>().unwrap()].clone())
                            .collect();
                        NormalForm::elementsToSet(&elements, &tn)
                    } else {
                        let elements: BTreeSet<TNode> = f[4..]
                            .iter()
                            .map(|i| (*live[i.parse::<usize>().unwrap()]).clone())
                            .collect();
                        NormalForm::elementsToSet(&elements, &tn)
                    }
                }
                "bop" => {
                    let k = kindOf(f[2]);
                    let tn = sortOf(&nm, &datatypes, f[3]);
                    let index = if f[4] == "-" {
                        None
                    } else {
                        Some(f[4].parse().unwrap())
                    };
                    let els: Vec<Node> = f[5..]
                        .iter()
                        .map(|i| live[i.parse::<usize>().unwrap()].clone())
                        .collect();
                    NormalForm::mkBop(k, &els, &tn, index)
                }
                "characteristic" => NormalForm::getCharacteristicSet(&nm, &live[idx(2)], idx(3)),
                "equality" => sets.get().unwrap().rewriteEquality(&live[idx(2)]),
                "membership" => sets.get().unwrap().rewriteMembershipBinaryOp(&live[idx(2)]),
                _ => panic!("unknown set normal-form operation {}", f[1]),
            };
            writeln!(out, "cv= {} p= {}", n.getId(), n.toString()).unwrap();
            live.push(n);
            continue;
        }
        if f[0] == "SW" {
            let idx = |j: usize| f[j].parse::<usize>().unwrap();
            let tf = |b| if b { "t" } else { "f" };
            if f[1] == "chars" {
                let chars = Word::getChars(&live[idx(2)]);
                write!(out, "sw= len:{}", chars.len()).unwrap();
                for c in &chars {
                    write!(out, " {}", c.getId()).unwrap();
                }
                writeln!(
                    out,
                    " p= {}",
                    chars
                        .iter()
                        .map(|c| c.toString())
                        .collect::<Vec<_>>()
                        .join(" | ")
                )
                .unwrap();
                live.extend(chars);
                continue;
            }
            if f[1] == "split" {
                let mut index = idx(5);
                let n = Word::splitConstant(&live[idx(2)], &live[idx(3)], &mut index, f[4] == "1");
                writeln!(out, "sw= index:{} {} p= {}", index, n.getId(), n.toString()).unwrap();
                live.push(n);
                continue;
            }
            if matches!(f[1], "length" | "find" | "rfind" | "overlap" | "roverlap") {
                let x = &live[idx(2)];
                let value = match f[1] {
                    "length" => Word::getLength(x),
                    "find" => Word::find(
                        x,
                        &live[idx(3)],
                        if f[4] == "-" { None } else { Some(idx(4)) },
                    ),
                    "rfind" => Word::rfind(
                        x,
                        &live[idx(3)],
                        if f[4] == "-" { None } else { Some(idx(4)) },
                    ),
                    "overlap" => Word::overlap(x, &live[idx(3)]),
                    _ => Word::roverlap(x, &live[idx(3)]),
                };
                writeln!(out, "sw= value:{value}").unwrap();
                continue;
            }
            if matches!(
                f[1],
                "isempty"
                    | "repeated"
                    | "strncmp"
                    | "rstrncmp"
                    | "hasprefix"
                    | "hassuffix"
                    | "hasoverlap"
                    | "bidirectional"
            ) {
                let x = &live[idx(2)];
                let value = match f[1] {
                    "isempty" => Word::isEmpty(x),
                    "repeated" => Word::isRepeated(x),
                    "strncmp" => Word::strncmp(x, &live[idx(3)], idx(4)),
                    "rstrncmp" => Word::rstrncmp(x, &live[idx(3)], idx(4)),
                    "hasprefix" => Word::hasPrefix(x, &live[idx(3)]),
                    "hassuffix" => Word::hasSuffix(x, &live[idx(3)]),
                    "hasoverlap" => Word::hasOverlap(x, &live[idx(3)], f[4] == "1"),
                    _ => Word::hasBidirectionalOverlap(x, &live[idx(3)]),
                };
                writeln!(out, "sw= {}", tf(value)).unwrap();
                continue;
            }
            let n = match f[1] {
                "empty" => Word::mkEmptyWord(&sortOf(&nm, &datatypes, f[2])),
                "sequence" => {
                    let t = sortOf(&nm, &datatypes, f[2]);
                    let elems: Vec<_> = f[3..]
                        .iter()
                        .map(|s| live[s.parse::<usize>().unwrap()].clone())
                        .collect();
                    nm.mkConst(&eikon::Sequence::new(&t, &elems))
                }
                "flatten" => Word::mkWordFlatten(
                    &f[2..]
                        .iter()
                        .map(|s| live[s.parse::<usize>().unwrap()].clone())
                        .collect::<Vec<_>>(),
                ),
                "nth" => Word::getNth(&live[idx(2)], idx(3)),
                "prefix" => Word::prefix(&live[idx(2)], idx(3)),
                "suffix" => Word::suffix(&live[idx(2)], idx(3)),
                "substr" => Word::substr(
                    &live[idx(2)],
                    idx(3),
                    if f[4] == "-" { None } else { Some(idx(4)) },
                ),
                "reverse" => Word::reverse(&live[idx(2)]),
                "update" => Word::update(&live[idx(2)], idx(3), &live[idx(4)]),
                "replace" => Word::replace(&live[idx(2)], &live[idx(3)], &live[idx(4)]),
                other => panic!("unknown word action {other}"),
            };
            writeln!(out, "cv= {} p= {}", n.getId(), n.toString()).unwrap();
            live.push(n);
            continue;
        }
        if f[0] == "SU" {
            let idx = |j: usize| f[j].parse::<usize>().unwrap();
            let node = |j: usize| &live[idx(j)];
            let tf = |b| if b { "t" } else { "f" };
            let ids = |name: &str, v: &[Node]| {
                let v: Vec<_> = v.iter().map(|n| format!(" {}", n.getId())).collect();
                format!(" {name}:{}{}", v.len(), v.concat())
            };
            let mut newSkolems: Vec<Node> = Vec::new();
            let text = match f[1] {
                "new" => {
                    let r = (f[2] == "r").then_some(&*rr);
                    skolem_caches.push(SkolemCache::new(&nm, r));
                    "-".to_string()
                }
                "isskolem" => format!("su= {}", tf(skolem_caches[idx(2)].isSkolem(node(3)))),
                "flatten" => {
                    let mut conj = Vec::new();
                    su::flattenOp(kindOf(f[2]), node(3), &mut conj);
                    format!("su={}", ids("nodes", &conj))
                }
                "decompose" => {
                    let (mut ss, mut ls) = (Vec::new(), Vec::new());
                    let base = su::decomposeSubstrChain(node(2), &mut ss, &mut ls);
                    let lists = ids("starts", &ss) + &ids("lengths", &ls);
                    format!("su= {}{lists}", base.getId())
                }
                "empties" => {
                    let (all, v) = su::collectEmptyEqs(node(2));
                    format!("su= {}{}", tf(all), ids("nodes", &v))
                }
                "like" => format!("su= {}", tf(su::isConstantLike(node(2)))),
                "owner" => format!("p= {}", su::getOwnerStringType(node(2)).toString()),
                "repeat" => format!("su= amount:{}", su::getRepeatAmount(node(2))),
                "loop" => format!(
                    "su= min:{} max:{}",
                    su::getLoopMinOccurrences(node(2)),
                    su::getLoopMaxOccurrences(node(2))
                ),
                "overlap" => format!(
                    "su= length:{}",
                    su::getSufficientNonEmptyOverlap(node(2), node(3), f[4] == "1")
                ),
                action => {
                    let sc = |j: usize| &skolem_caches[idx(j)];
                    let opt = |j: usize| (f[j] != "-").then(|| node(j));
                    let n = match action {
                        "cached" => {
                            let id = stringSkolemIdOf(f[3]);
                            match opt(5) {
                                Some(b) => sc(2).mkSkolemCached(node(4), b, id, "c"),
                                None => sc(2).mkSkolemCached_single(node(4), id, "c"),
                            }
                        }
                        "typed" => {
                            let id = stringSkolemIdOf(f[3]);
                            let tn = node(4).getType(None);
                            match opt(5) {
                                Some(b) => sc(2).mkTypedSkolemCached(&tn, node(4), b, id, "c"),
                                None => sc(2).mkTypedSkolemCached_single(&tn, node(4), id, "c"),
                            }
                        }
                        "fun" => {
                            sc(2).mkSkolemFun(&nm, skolemIdOf(f[3]), Some(node(4)), opt(5), None)
                        }
                        "fresh" => sc(2).mkSkolem(f[3]),
                        "and" => {
                            let v: Vec<Node> = (2..f.len()).map(|j| node(j).clone()).collect();
                            su::mkAnd(&nm, &v)
                        }
                        "eager" => su::eagerReduce(node(3), sc(2), idx(4) as u32),
                        "concat" => su::getConcatConclusion(
                            &nm,
                            node(4),
                            node(5),
                            proofRuleOf(f[3]),
                            f[6] == "1",
                            sc(2),
                            &mut newSkolems,
                        ),
                        "decomp" => su::getDecomposeConclusion(
                            &nm,
                            node(3),
                            node(4),
                            f[5] == "1",
                            sc(2),
                            &mut newSkolems,
                        ),
                        "ext" => su::getExtensionalityConclusion(&nm, node(3), node(4), sc(2)),
                        "index" => SkolemCache::mkIndexVar(&nm, node(2)),
                        "length" => SkolemCache::mkLengthVar(&nm, node(2)),
                        "reeq" => SkolemCache::mkRegExpEqVar(&nm, node(2)),
                        "component" => su::getConstantComponent(node(2)),
                        "lenpos" => su::lengthPositive(node(2)),
                        "prefix" => su::mkPrefix(node(2), node(3)),
                        "suffix" => su::mkSuffix(node(2), node(3)),
                        "suflen" => su::mkSuffixOfLen(node(2), node(3)),
                        "unit" => su::mkUnit(&node(2).getType(None), node(3)),
                        "endpoint" => su::getConstantEndpoint(node(2), f[3] == "1"),
                        "forall" => su::mkForallInternal(&nm, node(2), node(3)),
                        "range" => su::mkCodeRange(node(2), idx(3) as u32),
                        _ => panic!("unknown string utility {action}"),
                    };
                    let line = format!("su= {}{}", n.getId(), ids("new", &newSkolems));
                    let line = format!("{line} p= {}", n.toString());
                    live.push(n);
                    line
                }
            };
            writeln!(out, "{text}").unwrap();
            continue;
        }
        if f[0] == "ST" {
            let idx = |j: usize| f[j].parse::<usize>().unwrap();
            let node = |j: usize| &live[idx(j)];
            let nodes = |r: std::ops::Range<usize>| r.map(|j| node(j).clone()).collect::<Vec<_>>();
            let tf = |b| if b { "t" } else { "f" };
            let ids = |name: &str, v: &[Node]| {
                let v: Vec<_> = v.iter().map(|n| format!(" {}", n.getId())).collect();
                format!(" {name}:{}{}", v.len(), v.concat())
            };
            let sr = strings.get().unwrap();
            let se = sr.getStringsEntail();
            let (mut ch1, mut ch2, mut ch3) = (Vec::new(), Vec::new(), Vec::new());
            // what is printed, and the node that is retained, if any
            let (text, n) = match f[1] {
                "component" => {
                    let split = 6 + idx(5);
                    let (mut n1, n2) = (nodes(6..split), nodes(split..f.len()));
                    let (rem, dir) = (Some(f[3] == "rem"), Some(f[4].parse().unwrap()));
                    let r = if f[2] == "ext" {
                        se.componentContainsExt(&mut n1, &n2, &mut ch1, &mut ch2, rem, dir)
                    } else {
                        se.componentContains(&mut n1, &n2, &mut ch1, &mut ch2, rem, dir)
                    };
                    let lists = ids("n1", &n1) + &ids("nb", &ch1) + &ids("ne", &ch2);
                    (format!("at:{r}{lists}"), None)
                }
                "endpoints" => {
                    let split = 4 + idx(3);
                    let (mut n1, n2) = (nodes(4..split), nodes(split..f.len()));
                    let dir = Some(f[2].parse().unwrap());
                    let r = StringsEntail::stripConstantEndpoints(
                        &mut n1, &n2, &mut ch1, &mut ch2, dir,
                    );
                    let lists = ids("n1", &n1) + &ids("nb", &ch1) + &ids("ne", &ch2);
                    // freed before n1, as in cvc5's driver
                    ch2.clear();
                    ch1.clear();
                    (format!("{}{lists}", tf(r)), None)
                }
                "strip" => {
                    let split = 5 + idx(4);
                    let (mut n1, mut curr) = (nodes(5..split), node(split).clone());
                    let r = se.stripSymbolicLength(
                        &mut n1,
                        &mut ch1,
                        f[2].parse().unwrap(),
                        &mut curr,
                        Some(f[3] == "strict"),
                    );
                    let lists = ids("n1", &n1) + &ids("nr", &ch1);
                    (format!("{} {}{lists}", tf(r), curr.getId()), Some(curr))
                }
                "list" => {
                    let (mut first, mut last) = (0, 0);
                    let l = nodes(3..f.len());
                    let r =
                        StringsEntail::canConstantContainList(node(2), &l, &mut first, &mut last);
                    (format!("{} first:{first} last:{last}", tf(r)), None)
                }
                "nonempty" => (tf(se.checkNonEmpty(node(2))).to_string(), None),
                "lengthone" => {
                    let (a, b) = (
                        se.checkLengthOne(node(2), None),
                        se.checkLengthOne(node(2), Some(true)),
                    );
                    (format!("{}{}", tf(a), tf(b)), None)
                }
                "multiset" => {
                    let r = StringsEntail::checkMultisetSubset(node(2), node(3));
                    (tf(r).to_string(), None)
                }
                "match" if !RegExpEntail::isConstRegExp(node(3)) => ("nonconstant".into(), None),
                "match" => {
                    let (from, to) = sr.firstMatch(node(2), node(3));
                    (format!("from:{from} to:{to}"), None)
                }
                "substr" => {
                    let mut rule = Rewrite::NONE;
                    let n = se.rewriteViaMacroSubstrStripSymLength(
                        node(2),
                        &mut rule,
                        &mut ch1,
                        &mut ch2,
                    );
                    let lists = ids("ch1", &ch1) + &ids("ch2", &ch2);
                    (format!("{} rule:{rule}{lists}", n.getId()), Some(n))
                }
                "stripendpoints" => {
                    let n =
                        sr.rewriteViaMacroStrStripEndpoints(node(2), &mut ch1, &mut ch2, &mut ch3);
                    let lists = ids("nb", &ch1) + &ids("nrem", &ch2) + &ids("ne", &ch3);
                    (format!("{}{lists}", n.getId()), Some(n))
                }
                "constelim" => {
                    let mut conflict = Node::null();
                    let n = sr.rewriteViaMacroReInterUnionConstElim(node(2), &mut conflict);
                    (format!("{} {}", n.getId(), conflict.getId()), Some(n))
                }
                "indexofsym" => {
                    let ctn = Some(f[3] == "ctn");
                    let n = sr.rewriteViaMacroStrIndexofStripSymLength(
                        node(2),
                        &mut ch1,
                        &mut ch2,
                        ctn,
                    );
                    let lists = ids("ch1", &ch1) + &ids("ch2", &ch2);
                    (format!("{}{lists}", n.getId()), Some(n))
                }
                action => {
                    let n = match action {
                        "indexofconst" => {
                            let ctn = Some(f[3] == "ctn");
                            sr.rewriteViaMacroStrIndexofStripConstPrefix(node(2), ctn)
                        }
                        "empty" => se.getStringOrEmpty(node(2)),
                        "homogeneous" => StringsEntail::checkHomogeneousString(node(2)),
                        "eqext" => sr.rewriteEqualityExt(node(2)),
                        "lengthpreserve" => sr.lengthPreserveRewrite(node(2)),
                        "indexofprefix" => sr.rewriteIndexofNormPrefix(node(2)),
                        "contains" => se.checkContains(node(2), node(3)),
                        "infer" => se.inferEqsFromContains(node(2), node(3)),
                        "suffix" => sr.mkSuffixFrom(node(2), node(3)),
                        _ => panic!("unknown string rewriter operation {action}"),
                    };
                    (n.getId().to_string(), Some(n))
                }
            };
            match n {
                Some(n) => {
                    writeln!(out, "st= {text} p= {}", n.toString()).unwrap();
                    live.push(n);
                }
                None => writeln!(out, "st= {text}").unwrap(),
            }
            continue;
        }
        if f[0] == "SR" {
            let idx = |j: usize| f[j].parse::<usize>().unwrap();
            let tf = |b| if b { "t" } else { "f" };
            match f[1] {
                "new" => {
                    regexp_entails.push(RegExpEntail::new(&nm, None));
                    writeln!(out, "-").unwrap();
                }
                "lower" | "upper" | "general" => {
                    let fresh;
                    let re = if f[2] == "r" {
                        fresh = RegExpEntail::new(&nm, Some(&rr));
                        &fresh
                    } else {
                        &regexp_entails[idx(2)]
                    };
                    let n = if f[1] == "general" {
                        re.getGeneralizedConstRegExp(&live[idx(3)])
                    } else {
                        re.getConstantBoundLengthForRegexp(&live[idx(3)], f[1] == "lower")
                    };
                    writeln!(out, "cv= {} p= {}", n.getId(), n.toString()).unwrap();
                    live.push(n);
                }
                "consume" => {
                    let nodes: Vec<Node> = f[4..]
                        .iter()
                        .map(|i| live[i.parse::<usize>().unwrap()].clone())
                        .collect();
                    let (mchildren, children) = nodes.split_at(idx(3));
                    let (mut mchildren, mut children) = (mchildren.to_vec(), children.to_vec());
                    let dir = if f[2] == "-" {
                        None
                    } else {
                        Some(f[2].parse().unwrap())
                    };
                    let result =
                        RegExpEntail::simpleRegexpConsume(&nm, &mut mchildren, &mut children, dir);
                    write!(out, "sr= {} strings:{}", result.getId(), mchildren.len()).unwrap();
                    for c in &mchildren {
                        write!(out, " {}", c.getId()).unwrap();
                    }
                    write!(out, " regexps:{}", children.len()).unwrap();
                    for c in &children {
                        write!(out, " {}", c.getId()).unwrap();
                    }
                    write!(out, " p= {}", result.toString()).unwrap();
                    for c in &mchildren {
                        write!(out, " {}", c.toString()).unwrap();
                    }
                    write!(out, " in").unwrap();
                    for c in &children {
                        write!(out, " {}", c.toString()).unwrap();
                    }
                    writeln!(out).unwrap();
                }
                "const" => writeln!(
                    out,
                    "sr= {}",
                    tf(RegExpEntail::isConstRegExp(&live[idx(2)]))
                )
                .unwrap(),
                "epsilon" => writeln!(
                    out,
                    "sr= {}",
                    tf(RegExpEntail::hasEpsilonNode(&live[idx(2)]))
                )
                .unwrap(),
                "fixed" => {
                    let n = RegExpEntail::getFixedLengthForRegexp(&live[idx(2)]);
                    writeln!(out, "cv= {} p= {}", n.getId(), n.toString()).unwrap();
                    live.push(n);
                }
                "nullable" => {
                    let mut res = f[2] == "1";
                    let ok = RegExpEntail::isNullable(&live[idx(3)], &mut res);
                    writeln!(out, "sr= known:{} res:{}", tf(ok), tf(res)).unwrap();
                }
                "member" => {
                    let s = live[idx(2)].getConst::<eikon::String>().clone();
                    let result = RegExpEntail::testConstStringInRegExp(&s, &live[idx(3)]);
                    writeln!(out, "sr= {}", tf(result)).unwrap();
                }
                // eikon has the correction, so both are the same here
                "includes" | "pinned" => {
                    let result = RegExpEntail::regExpIncludes(&live[idx(2)], &live[idx(3)]);
                    writeln!(out, "sr= {}", tf(result)).unwrap();
                }
                "cached" => {
                    let mut cache = BTreeMap::new();
                    write!(out, "sr=").unwrap();
                    for j in (2..f.len()).step_by(2) {
                        let (r1, r2) = (&live[idx(j)], &live[idx(j + 1)]);
                        let result = RegExpEntail::regExpIncludes_cache(r1, r2, &mut cache);
                        write!(out, " {}", tf(result)).unwrap();
                    }
                    writeln!(out, " len:{}", cache.len()).unwrap();
                }
                other => panic!("unknown regular expression action {other}"),
            }
            continue;
        }
        if f[0] == "SE" {
            let idx = |j: usize| f[j].parse::<usize>().unwrap();
            let flag = |s: &str| if s == "-" { None } else { Some(s == "1") };
            let tf = |b| if b { "t" } else { "f" };
            if f[1] == "new" {
                arith_entails.push(Some(ArithEntail::new(&nm, None, flag(f[2]))));
                writeln!(out, "-").unwrap();
                continue;
            }
            if f[1] == "drop" {
                arith_entails[idx(2)] = None;
                writeln!(out, "-").unwrap();
                continue;
            }
            let fresh;
            let ae = if f[2].starts_with('r') {
                fresh = ArithEntail::new(&nm, Some(&rr), Some(f[2] == "r1"));
                &fresh
            } else {
                arith_entails[idx(2)].as_ref().unwrap()
            };
            let a = &live[idx(3)];
            match f[1] {
                "safeguard" => {
                    let result = arith
                        .get()
                        .unwrap()
                        .rewriteViaRule(ProofRewriteRule::ARITH_STRING_PRED_SAFE_APPROX, a);
                    writeln!(
                        out,
                        "seguard= null:{} nullchild:{}",
                        tf(result.isNull()),
                        tf(!result.isNull() && result[0].isNull())
                    )
                    .unwrap();
                }
                "simple" => writeln!(out, "se= {}", tf(ArithEntail::checkSimple(a))).unwrap(),
                "eq" => writeln!(out, "se= {}", tf(ae.checkEq(a, &live[idx(4)]))).unwrap(),
                "check" => writeln!(
                    out,
                    "se= {}",
                    tf(ae.check(a, &live[idx(4)], flag(f[5]), flag(f[6])))
                )
                .unwrap(),
                "check0" => {
                    writeln!(out, "se= {}", tf(ae.check_zero(a, flag(f[4]), flag(f[5])))).unwrap()
                }
                "eqassume" => writeln!(
                    out,
                    "se= {}",
                    tf(ae.checkWithEqAssumption(a, &live[idx(4)], flag(f[5])))
                )
                .unwrap(),
                "assume" => writeln!(
                    out,
                    "se= {}",
                    tf(ae.checkWithAssumption(a, &live[idx(4)], &live[idx(5)], flag(f[6])))
                )
                .unwrap(),
                "assumptions" => {
                    let assumptions: Vec<_> = f[6..]
                        .iter()
                        .map(|i| live[i.parse::<usize>().unwrap()].clone())
                        .collect();
                    writeln!(
                        out,
                        "se= {}",
                        tf(ae.checkWithAssumptions(&assumptions, a, &live[idx(4)], flag(f[5])))
                    )
                    .unwrap();
                }
                "zeros" => {
                    let mut ys: Vec<_> = f[4..]
                        .iter()
                        .map(|i| live[i.parse::<usize>().unwrap()].clone())
                        .collect();
                    let mut zeros = Vec::new();
                    let result = ae.inferZerosInSumGeq(a, &mut ys, &mut zeros);
                    write!(out, "se= {} kept:{}", tf(result), ys.len()).unwrap();
                    for n in &ys {
                        write!(out, " {}", n.getId()).unwrap();
                    }
                    write!(out, " removed:{}", zeros.len()).unwrap();
                    for n in &zeros {
                        write!(out, " {}", n.getId()).unwrap();
                    }
                    writeln!(out).unwrap();
                }
                "predexp" => {
                    let mut exp = live[idx(4)].clone();
                    let result = ae.rewritePredViaEntailment_exp(a, &mut exp, flag(f[5]));
                    writeln!(
                        out,
                        "se= {} {} p= {} | {}",
                        result.getId(),
                        exp.getId(),
                        result.toString(),
                        exp.toString()
                    )
                    .unwrap();
                    live.push(result);
                    live.push(exp);
                }
                action => {
                    let n = match action {
                        "arith" => ae.rewriteArith(&mut a.clone()),
                        "length" => ae.rewriteLengthIntro(a, None),
                        "geq" => ae.normalizeGeq(a),
                        "bound" => ae.getConstantBound(a, flag(f[4])),
                        "lengthbound" => ae.getConstantBoundLength(a, flag(f[4])),
                        "approx" => ae.findApprox(a, flag(f[4])),
                        "pred" => ae.rewritePredViaEntailment(a, flag(f[4])),
                        _ => panic!("unknown entailment action {action}"),
                    };
                    writeln!(out, "cv= {} p= {}", n.getId(), n.toString()).unwrap();
                    live.push(n);
                }
            }
            continue;
        }
        if f[0] == "SA" {
            let idx = |j: usize| f[j].parse::<usize>().unwrap();
            let flag = |s: &str| if s == "-" { None } else { Some(s == "1") };
            let tf = |b| if b { "t" } else { "f" };
            match f[1] {
                "new" => {
                    arith_substitutions.push(ArithSubs::default());
                    writeln!(out, "-").unwrap();
                }
                "clear" => {
                    arith_substitutions[idx(2)].clear();
                    writeln!(out, "-").unwrap();
                }
                "add" | "baseadd" => {
                    let s = &arith_substitutions[idx(2)];
                    let (v, r) = (&live[idx(3)], &live[idx(4)]);
                    if f[1] == "add" {
                        s.addArith(v, r);
                    } else {
                        s.add(v, Some(r));
                    }
                    writeln!(out, "-").unwrap();
                }
                "state" => {
                    let s = &arith_substitutions[idx(2)];
                    write!(out, "sa= len:{}", s.size()).unwrap();
                    for (v, r) in s.d_vars.borrow().iter().zip(s.d_subs.borrow().iter()) {
                        write!(out, " {} {}", v.getId(), r.getId()).unwrap();
                    }
                    writeln!(out).unwrap();
                }
                "traverse" => {
                    writeln!(
                        out,
                        "sa= {}",
                        tf(ArithSubs::shouldTraverse(&live[idx(2)], flag(f[3])))
                    )
                    .unwrap();
                }
                "has" => {
                    writeln!(
                        out,
                        "sa= {}",
                        tf(ArithSubs::hasArithSubterm(
                            &live[idx(2)],
                            &live[idx(3)],
                            flag(f[4])
                        ))
                    )
                    .unwrap();
                }
                "context" => {
                    let ctx = ArithSubsTermContext::new(flag(f[3]));
                    let val = f[4].parse::<u32>().unwrap();
                    let n = &live[idx(2)];
                    writeln!(
                        out,
                        "sa= init:{} child:{} op:{}",
                        ctx.initialValue(),
                        ctx.computeValue(n, val, idx(5)),
                        ctx.computeValueOp(n, val)
                    )
                    .unwrap();
                }
                "apply" | "baseapply" => {
                    let s = &arith_substitutions[idx(2)];
                    let n = &live[idx(3)];
                    let result = if f[1] == "apply" {
                        s.applyArith(n, flag(f[4]))
                    } else {
                        s.apply(n)
                    };
                    writeln!(out, "cv= {} p= {}", result.getId(), result.toString()).unwrap();
                    live.push(result);
                }
                _ => panic!("unknown arithmetic substitution command"),
            }
            continue;
        }
        if f[0] == "SM" {
            let idx = |j: usize| f[j].parse::<usize>().unwrap();
            let tf = |b| if b { "t" } else { "f" };
            match f[1] {
                "new" => {
                    substitutionMaps.push(eikon::theory::substitutions::SubstitutionMap::new(
                        if f[2] == "1" { Some(&smContext) } else { None },
                    ));
                    writeln!(out, "-").unwrap();
                    continue;
                }
                "push" | "pop" => {
                    if f[1] == "push" {
                        smContext.push();
                    } else {
                        smContext.pop();
                    }
                    writeln!(out, "-").unwrap();
                    continue;
                }
                _ => {}
            }
            let m = &substitutionMaps[idx(2)];
            match f[1] {
                "add" => {
                    m.addSubstitution(&live[idx(3)], &live[idx(4)], Some(f[5] == "1"));
                    writeln!(out, "-").unwrap();
                }
                "merge" => {
                    m.addSubstitutions(&substitutionMaps[idx(3)], Some(f[4] == "1"));
                    writeln!(out, "-").unwrap();
                }
                "state" => {
                    let mut line = format!("sm= size:{} empty:{}", m.size(), tf(m.empty()));
                    for it in m.begin() {
                        line += &format!(" {} {}", it.getKey().getId(), it.get().getId());
                    }
                    writeln!(out, "{line}").unwrap();
                }
                "subs" => {
                    let sorted: BTreeMap<u64, u64> = m
                        .getSubstitutions()
                        .iter()
                        .map(|(k, v)| (k.getId(), v.getId()))
                        .collect();
                    let mut line = format!("sm= len:{}", sorted.len());
                    for (k, v) in &sorted {
                        line += &format!(" {k} {v}");
                    }
                    writeln!(out, "{line}").unwrap();
                }
                "has" => {
                    writeln!(out, "sm= {}", tf(m.hasSubstitution(&live[idx(3)]))).unwrap();
                }
                _ => {
                    let n = match f[1] {
                        "get" => Node::from(&m.getSubstitution(&live[idx(3)])),
                        "apply" => {
                            m.apply(&live[idx(3)], if f[4] == "1" { Some(&rr) } else { None })
                        }
                        "formula" => m.toFormula(&nm),
                        _ => panic!("unknown substitution map command"),
                    };
                    writeln!(out, "cv= {} p= {}", n.getId(), n.toString()).unwrap();
                    live.push(n);
                }
            }
            continue;
        }
        if f[0] == "SS" {
            let idx = |j: usize| f[j].parse::<usize>().unwrap();
            let tf = |b| if b { "t" } else { "f" };
            if f[1] == "new" {
                substitutions.push(Some(eikon::Subs::default()));
                writeln!(out, "-").unwrap();
                continue;
            }
            if f[1] == "drop" {
                substitutions[idx(2)] = None;
                writeln!(out, "-").unwrap();
                continue;
            }
            let s = substitutions[idx(2)].as_ref().unwrap();
            match f[1] {
                "add" => {
                    s.add(
                        &live[idx(3)],
                        if f[4] == "-" {
                            None
                        } else {
                            Some(&live[idx(4)])
                        },
                    );
                    writeln!(out, "-").unwrap();
                }
                "null" => {
                    s.add(&live[idx(3)], Some(&Node::null()));
                    writeln!(out, "-").unwrap();
                }
                "fresh" => {
                    s.add_vectors(
                        &f[3..]
                            .iter()
                            .map(|i| live[i.parse::<usize>().unwrap()].clone())
                            .collect::<Vec<_>>(),
                        None,
                    );
                    writeln!(out, "-").unwrap();
                }
                "pairs" => {
                    let ns: Vec<_> = f[3..]
                        .iter()
                        .map(|i| live[i.parse::<usize>().unwrap()].clone())
                        .collect();
                    let vs: Vec<_> = ns.iter().step_by(2).cloned().collect();
                    let rs: Vec<_> = ns.iter().skip(1).step_by(2).cloned().collect();
                    s.add_vectors(&vs, Some(&rs));
                    writeln!(out, "-").unwrap();
                }
                "eq" => {
                    s.addEquality(&live[idx(3)]);
                    writeln!(out, "-").unwrap();
                }
                "append" | "range" | "rrange" => {
                    let other = substitutions[idx(3)].as_ref().unwrap();
                    if f[1] == "append" {
                        s.append(other);
                    } else if f[1] == "range" {
                        s.applyToRange(other);
                    } else {
                        s.rapplyToRange(other);
                    }
                    writeln!(out, "-").unwrap();
                }
                "clear" => {
                    s.clear();
                    writeln!(out, "-").unwrap();
                }
                "contains" => {
                    writeln!(out, "ss= {}", tf(s.contains(&live[idx(3)]))).unwrap();
                }
                "state" => {
                    write!(out, "ss= empty:{} len:{}", tf(s.empty()), s.size()).unwrap();
                    for (v, r) in s.d_vars.borrow().iter().zip(s.d_subs.borrow().iter()) {
                        write!(out, " {} {}", v.getId(), r.getId()).unwrap();
                    }
                    writeln!(out).unwrap();
                }
                "map" => {
                    let m = s.toMap();
                    write!(out, "ss= len:{}", m.len()).unwrap();
                    for (v, r) in m {
                        write!(out, " {} {}", v.getId(), r.getId()).unwrap();
                    }
                    writeln!(out).unwrap();
                }
                "print" => {
                    writeln!(out, "p= {}", s.toString()).unwrap();
                }
                "get" | "find" | "apply" | "reverse" | "equality" => {
                    let n = match f[1] {
                        "get" => s.getSubs(&live[idx(3)]),
                        "find" => {
                            let n = s.find(&live[idx(3)]);
                            write!(out, "ss= found:{} ", tf(n.is_some())).unwrap();
                            n.unwrap_or_else(Node::null)
                        }
                        "apply" => s.apply(&live[idx(3)]),
                        "reverse" => s.rapply(&live[idx(3)]),
                        _ => s.getEquality(idx(3)),
                    };
                    writeln!(out, "cv= {} p= {}", n.getId(), n.toString()).unwrap();
                    live.push(n);
                }
                _ => panic!("unknown substitution command"),
            }
            continue;
        }
        if f[0] == "AC" {
            let idx = |j: usize| f[j].parse::<usize>().unwrap();
            let tf = |b| if b { "t" } else { "f" };
            if f[1] == "pred" {
                let k = kindOf(f[2]);
                writeln!(
                    out,
                    "ac= assoc:{} aci:{}",
                    tf(ac::isAssoc(k)),
                    tf(ac::isAssocCommIdem(k))
                )
                .unwrap();
            } else if f[1] == "same" {
                writeln!(
                    out,
                    "ac= {}",
                    tf(ac::isACINorm(&live[idx(2)], &live[idx(3)]))
                )
                .unwrap();
            } else if f[1] == "absorb" {
                let n = &live[idx(2)];
                let zero = ac::getZeroElement(&nm, n.getKind(), &n.getType(None));
                writeln!(out, "ac= {}", tf(n.isAbsorb(&zero))).unwrap();
            } else {
                let n = match f[1] {
                    "norm" => ac::getACINormalForm(&live[idx(2)]),
                    "identity" => {
                        ac::getNullTerminator(&nm, kindOf(f[2]), &sortOf(&nm, &datatypes, f[3]))
                    }
                    "zero" => ac::getZeroElement(&nm, kindOf(f[2]), &sortOf(&nm, &datatypes, f[3])),
                    _ => panic!("unknown ACI helper"),
                };
                writeln!(out, "cv= {} p= {}", n.getId(), n.toString()).unwrap();
                live.push(n);
            }
            continue;
        }
        if f[0] == "AF" {
            let n = &live[f[2].parse::<usize>().unwrap()];
            let kinds: Vec<_> = f[3..].iter().map(|k| kindOf(k)).collect();
            match f[1] {
                "can" => {
                    writeln!(out, "af= {}", if canFlatten(n, &kinds) { "t" } else { "f" }).unwrap();
                }
                "node" => {
                    let result = nm.flatten(n, &kinds);
                    writeln!(out, "cv= {} p= {}", result.getId(), result.toString()).unwrap();
                    live.push(result);
                }
                "flat" => {
                    let mut children = Vec::new();
                    n.flatten(&mut children, &kinds);
                    write!(out, "af= len:{}", children.len()).unwrap();
                    for c in children {
                        write!(out, " {}", c.getId()).unwrap();
                    }
                    writeln!(out).unwrap();
                }
                "collect" => {
                    let mut children = Vec::new();
                    let ok = flattenAndCollectSum(n, &mut children, &kinds);
                    write!(
                        out,
                        "af= ok:{} len:{}",
                        if ok { "t" } else { "f" },
                        children.len()
                    )
                    .unwrap();
                    for (n, c) in children {
                        write!(out, " {} c:{}", n.getId(), c.toString(None)).unwrap();
                    }
                    writeln!(out).unwrap();
                }
                _ => panic!("unknown flatten helper"),
            }
            continue;
        }
        if f[0] == "AX" {
            let n = &live[f[2].parse::<usize>().unwrap()];
            let result = if f[1] == "eq" {
                arith.get().unwrap().rewriteEqualityExt(n)
            } else {
                arith.get().unwrap().rewriteIneqToBv(n)
            };
            writeln!(out, "cv= {} p= {}", result.getId(), result.toString()).unwrap();
            live.push(result);
            continue;
        }
        if f[0] == "AR" {
            let idx = |j: usize| f[j].parse::<usize>().unwrap();
            let tf = |b| if b { "t" } else { "f" };
            if f[1] == "eval" || f[1] == "reflexive" {
                let k = kindOf(f[2]);
                let (a, b) = (&live[idx(3)], &live[idx(4)]);
                let result = if f[1] == "eval" {
                    ar::tryEvaluateRelation(k, a, b)
                } else {
                    ar::tryEvaluateRelationReflexive(k, a, b)
                };
                writeln!(out, "ar= eval:{}", result.map_or("none", tf)).unwrap();
                continue;
            }
            if f[1] == "decompose" || f[1] == "decompose-default" || f[1] == "decompose-rel" {
                let mut negated = f[1] == "decompose" && f[4] == "1";
                let (a, b) = if f[1] == "decompose-rel" {
                    ar::decomposeRelation(&nm, &live[idx(2)], &live[idx(3)])
                } else if f[1] == "decompose-default" {
                    ar::decomposeSum(&nm, sums[idx(2)].clone(), None, None)
                } else {
                    ar::decomposeSum(
                        &nm,
                        sums[idx(2)].clone(),
                        Some(&mut negated),
                        Some(f[3] == "1"),
                    )
                };
                writeln!(
                    out,
                    "ar= neg:{} {} {} p= {} | {}",
                    tf(negated),
                    a.getId(),
                    b.getId(),
                    a.toString(),
                    b.toString()
                )
                .unwrap();
                live.push(a);
                live.push(b);
                continue;
            }
            let mut negated =
                (f[1] == "build" && f[5] == "1") || (f[1] == "normalize" && f[3] == "1");
            let n = match f[1] {
                "build" => ar::buildRelation(
                    kindOf(f[2]),
                    live[idx(3)].clone(),
                    live[idx(4)].clone(),
                    Some(f[5] == "1"),
                ),
                "integer" => ar::buildIntegerInequality(&nm, sums[idx(2)].clone(), kindOf(f[3])),
                "real" => ar::buildRealInequality(&nm, sums[idx(2)].clone(), kindOf(f[3])),
                "normalize" => ar::normalizeEquality(
                    &nm,
                    &live[idx(2)],
                    if f[3] == "-" {
                        None
                    } else {
                        Some(&mut negated)
                    },
                ),
                _ => panic!("unknown arithmetic atom helper"),
            };
            writeln!(
                out,
                "ar= neg:{} {} p= {}",
                tf(negated),
                n.getId(),
                n.toString()
            )
            .unwrap();
            live.push(n);
            continue;
        }
        if f[0] == "AA" {
            let idx = |j: usize| f[j].parse::<usize>().unwrap();
            match f[1] {
                "new" => {
                    sums.push(aa::Sum::default());
                    writeln!(out, "-").unwrap();
                }
                "clear" => {
                    sums[idx(2)].clear();
                    writeln!(out, "-").unwrap();
                }
                "add" | "nomixed" | "monomial" => {
                    let (s, n) = (idx(2), idx(3));
                    if f[1] == "monomial" {
                        let mut c =
                            eikon::RealAlgebraicNumber::from(&*live[idx(4)].getConst::<Rational>());
                        aa::addMonomialToSum(&mut sums[s], &live[n], &mut c);
                        write!(out, "aa= c:{}", c.toString()).unwrap();
                    } else {
                        let negate = Some(f[4] == "1");
                        if f[1] == "add" {
                            aa::addToSum(&mut sums[s], &live[n], negate);
                        } else {
                            aa::addToSumNoMixed(&mut sums[s], &live[n], negate);
                        }
                        write!(out, "aa=").unwrap();
                    }
                    write!(out, " len:{}", sums[s].len()).unwrap();
                    for (n, c) in sums[s].iter() {
                        write!(out, " {} c:{}", n.getId(), c.toString()).unwrap();
                    }
                    writeln!(out).unwrap();
                }
                "integral" => {
                    writeln!(
                        out,
                        "aa= {}",
                        if aa::isIntegral(&sums[idx(2)]) {
                            "t"
                        } else {
                            "f"
                        }
                    )
                    .unwrap();
                }
                "print" => {
                    let mut s = stringstream::new();
                    stream!(&mut s, &sums[idx(2)]);
                    writeln!(out, "p= {}", s.str()).unwrap();
                }
                "collect" | "distribute" => {
                    let n = if f[1] == "collect" {
                        aa::collectSum(&nm, &sums[idx(2)])
                    } else {
                        aa::distributeMultiplication(
                            &nm,
                            &f[2..]
                                .iter()
                                .map(|i| eikon::TNode::from(&live[i.parse::<usize>().unwrap()]))
                                .collect::<Vec<_>>(),
                        )
                    };
                    writeln!(out, "cv= {} p= {}", n.getId(), n.toString()).unwrap();
                    live.push(n);
                }
                _ => panic!("unknown arithmetic sum helper"),
            }
            continue;
        }
        if f[0] == "AN" {
            let idx = |j: usize| f[j].parse::<usize>().unwrap();
            if f[1] == "atom" {
                writeln!(
                    out,
                    "an= {}",
                    if an::isAtom(&live[idx(2)]) { "t" } else { "f" }
                )
                .unwrap();
                continue;
            }
            let n = match f[1] {
                "bool" => an::mkConst(&nm, &(f[2] == "1")),
                "int" => an::mkConst(&nm, &Integer::from(f[2].parse::<i64>().unwrap())),
                "rational" => an::mkConst(&nm, &*live[idx(2)].getConst::<Rational>()),
                "ran" => an::mkConst(
                    &nm,
                    &eikon::RealAlgebraicNumber::from(&*live[idx(2)].getConst::<Rational>()),
                ),
                "zero" => {
                    let ns: Vec<_> = f[2..]
                        .iter()
                        .map(|i| live[i.parse::<usize>().unwrap()].clone())
                        .collect();
                    an::getZeroChild(&ns)
                        .as_ref()
                        .map_or_else(Node::null, Node::from)
                }
                "zeron" => an::getZeroChild(&live[idx(2)])
                    .as_ref()
                    .map_or_else(Node::null, Node::from),
                "nonlinear" => an::mkNonlinearMult(
                    &nm,
                    &f[2..]
                        .iter()
                        .map(|i| live[i.parse::<usize>().unwrap()].clone())
                        .collect::<Vec<_>>(),
                ),
                "mult" => live[idx(2)]
                    .getConst::<Rational>()
                    .mkMultTerm(&live[idx(3)]),
                "multran" => {
                    eikon::RealAlgebraicNumber::from(&*live[idx(2)].getConst::<Rational>())
                        .mkMultTerm(&live[idx(3)])
                }
                "multvec" => nm.mkMultTerm(
                    &eikon::RealAlgebraicNumber::from(&*live[idx(2)].getConst::<Rational>()),
                    f[3..]
                        .iter()
                        .map(|i| live[i.parse::<usize>().unwrap()].clone())
                        .collect(),
                ),
                "remove" => Node::from(an::removeToReal(&live[idx(2)])),
                "ensure" => an::ensureReal(&live[idx(2)]),
                "maybe" => an::maybeEnsureReal(&sortOf(&nm, &datatypes, f[2]), &live[idx(3)]),
                _ => panic!("unknown arithmetic node helper"),
            };
            writeln!(out, "cv= {} p= {}", n.getId(), n.toString()).unwrap();
            live.push(n);
            continue;
        }
        if f[0] == "AO" {
            let compare = |a: &Node, b: &Node| {
                if f[1] == "leaf" || f[1] == "sortleaf" {
                    LeafNodeComparator.call(a, b)
                } else {
                    TermComparator.call(a, b)
                }
            };
            if f[1].starts_with("sort") {
                let mut ns: Vec<_> = f[2..]
                    .iter()
                    .map(|i| live[i.parse::<usize>().unwrap()].clone())
                    .collect();
                ns.sort_by(|a, b| {
                    if compare(a, b) {
                        std::cmp::Ordering::Less
                    } else if compare(b, a) {
                        std::cmp::Ordering::Greater
                    } else {
                        std::cmp::Ordering::Equal
                    }
                });
                write!(out, "ao= len:{}", ns.len()).unwrap();
                for n in ns {
                    write!(out, " {}", n.getId()).unwrap();
                }
                writeln!(out).unwrap();
            } else {
                let a = &live[f[2].parse::<usize>().unwrap()];
                let b = &live[f[3].parse::<usize>().unwrap()];
                writeln!(out, "ao= {}", if compare(a, b) { "t" } else { "f" }).unwrap();
            }
            continue;
        }
        if f[0] == "AS" {
            let tf = |b| if b { "t" } else { "f" };
            let idx = |j: usize| f[j].parse::<usize>().unwrap();
            match f[1] {
                "new" => {
                    msums.push(BTreeMap::new());
                    writeln!(out, "-").unwrap();
                }
                "clear" => {
                    msums[idx(2)].clear();
                    writeln!(out, "-").unwrap();
                }
                "mono" | "sum" | "lit" => {
                    let (m, n) = (idx(2), idx(3));
                    let ok = match f[1] {
                        "mono" => ArithMSum::getMonomial_msum(&live[n], &mut msums[m]),
                        "sum" => ArithMSum::getMonomialSum(&live[n], &mut msums[m]),
                        _ => ArithMSum::getMonomialSumLit(&live[n], &mut msums[m]),
                    };
                    write!(out, "as= ok:{} len:{}", tf(ok), msums[m].len()).unwrap();
                    for (v, c) in &msums[m] {
                        write!(out, " {} {}", v.getId(), c.getId()).unwrap();
                    }
                    writeln!(out).unwrap();
                }
                "split" => {
                    let (mut c, mut v) = (live[idx(3)].clone(), live[idx(4)].clone());
                    let ok = ArithMSum::getMonomial(&live[idx(2)], &mut c, &mut v);
                    writeln!(out, "as= ok:{} {} {}", tf(ok), c.getId(), v.getId()).unwrap();
                }
                "isolate" | "decompose" => {
                    let (mut c, mut val) = (live[idx(5)].clone(), live[idx(6)].clone());
                    let status = if f[1] == "isolate" {
                        ArithMSum::isolate(
                            &live[idx(3)],
                            &msums[idx(2)],
                            &mut c,
                            &mut val,
                            kindOf(f[4]),
                        )
                    } else {
                        i32::from(ArithMSum::decompose(
                            &live[idx(2)],
                            &live[idx(3)],
                            &mut c,
                            &mut val,
                        ))
                    };
                    writeln!(
                        out,
                        "as= res:{status} {} {} p= {} | {}",
                        c.getId(),
                        val.getId(),
                        c.toString(),
                        val.toString()
                    )
                    .unwrap();
                    live.push(c);
                    live.push(val);
                }
                "literal" | "mixed" => {
                    let initial = &live[idx(6)];
                    let mut veq = initial.clone();
                    let status = ArithMSum::isolate_literal(
                        &live[idx(3)],
                        &msums[idx(2)],
                        &mut veq,
                        kindOf(f[4]),
                        Some(f[5] == "1"),
                    );
                    if f[1] == "mixed" {
                        writeln!(
                            out,
                            "asguard= res:{status} unchanged:{}",
                            tf(veq == *initial)
                        )
                        .unwrap();
                    } else {
                        writeln!(
                            out,
                            "as= res:{status} {} p= {}",
                            veq.getId(),
                            veq.toString()
                        )
                        .unwrap();
                        live.push(veq);
                    }
                }
                "build" | "coeff" | "cast" | "solve" => {
                    let n = match f[1] {
                        "build" => ArithMSum::mkNode(&nm, &msums[idx(2)]),
                        "coeff" => ArithMSum::mkCoeffTerm(
                            &if f[2] == "-" {
                                Node::null()
                            } else {
                                live[idx(2)].clone()
                            },
                            &live[idx(3)],
                        ),
                        "cast" => castToReal(&nm, &live[idx(2)]),
                        _ => ArithMSum::solveEqualityFor(&live[idx(2)], &live[idx(3)]),
                    };
                    writeln!(out, "cv= {} p= {}", n.getId(), n.toString()).unwrap();
                    live.push(n);
                }
                _ => panic!("unknown monomial-sum action {}", f[1]),
            }
            continue;
        }
        if f[0] == "PN" {
            let i: usize = f[2].parse().unwrap();
            let tf = |b| if b { "t" } else { "f" };
            match f[1] {
                "make" => {
                    polys.push(PolyNorm::mkPolyNorm(&live[i]));
                    writeln!(out, "-").unwrap();
                }
                "raw" | "get" | "node" | "premise" => {
                    let n = match f[1] {
                        "raw" => PolyNorm::mkPolyNorm(&live[i]).toNode(&live[i].getType(None)),
                        "get" => PolyNorm::getPolyNorm(&live[i]),
                        "node" => polys[i].toNode(&sortOf(&nm, &datatypes, f[3])),
                        _ => {
                            let j: usize = f[3].parse().unwrap();
                            let (mut ca, mut cb) = (Rational::from(7), Rational::from(11));
                            if PolyNorm::isArithPolyNormRel(&live[i], &live[j], &mut ca, &mut cb) {
                                PolyNorm::getArithPolyNormRelPremise(&live[i], &live[j], &ca, &cb)
                            } else {
                                Node::null()
                            }
                        }
                    };
                    writeln!(out, "cv= {} p= {}", n.getId(), n.toString()).unwrap();
                    live.push(n);
                }
                "equal" => {
                    let j: usize = f[3].parse().unwrap();
                    writeln!(
                        out,
                        "pn= equal:{}",
                        tf(PolyNorm::isArithPolyNorm(&live[i], &live[j]))
                    )
                    .unwrap();
                }
                "rel" => {
                    let j: usize = f[3].parse().unwrap();
                    let (mut ca, mut cb) = (Rational::from(7), Rational::from(11));
                    let r = PolyNorm::isArithPolyNormRel(&live[i], &live[j], &mut ca, &mut cb);
                    writeln!(out, "pn= rel:{} ca:{ca} cb:{cb}", tf(r)).unwrap();
                }
                "check" => {
                    let j: usize = f[3].parse().unwrap();
                    let (mut c, mut ratio) = (Rational::from(7), Rational::from(11));
                    let constant = polys[i].isConstant(&mut c);
                    let equalMod = polys[i].isEqualMod(&polys[j], &mut ratio);
                    writeln!(
                        out,
                        "pn= empty:{} equal:{} constant:{}:{c} equalMod:{}:{ratio}",
                        tf(polys[i].empty()),
                        tf(polys[i].isEqual(&polys[j])),
                        tf(constant),
                        tf(equalMod)
                    )
                    .unwrap();
                }
                "add" | "sub" | "mul" => {
                    let j: usize = f[3].parse().unwrap();
                    let p = polys[j].clone();
                    match f[1] {
                        "add" => polys[i].add(&p),
                        "sub" => polys[i].subtract(&p),
                        _ => polys[i].multiply(&p),
                    }
                    writeln!(out, "-").unwrap();
                }
                "mono" | "multmono" => {
                    let x = if f[3] == "-" {
                        Node::null()
                    } else {
                        live[f[3].parse::<usize>().unwrap()].clone()
                    };
                    let c = Rational::new_str(f[4], None);
                    if f[1] == "mono" {
                        polys[i].addMonomial(&x, &c, Some(f[5] == "1"));
                    } else {
                        polys[i].multiplyMonomial(&x, &c);
                    }
                    writeln!(out, "-").unwrap();
                }
                "scale" | "mod" => {
                    let c = Rational::new_str(f[3], None);
                    if f[1] == "scale" {
                        polys[i].mulCoeffs(&c);
                    } else {
                        polys[i].modCoeffs(&c);
                    }
                    writeln!(out, "-").unwrap();
                }
                "clear" => {
                    polys[i].clear();
                    writeln!(out, "-").unwrap();
                }
                _ => panic!("unknown polynomial operation {}", f[1]),
            }
            continue;
        }
        if matches!(f[0], "BA" | "BR" | "BC" | "BL") {
            let n = if f[0] == "BL" {
                bvLinear(&live[f[1].parse::<usize>().unwrap()])
            } else {
                let i: usize = f.last().unwrap().parse().unwrap();
                let k = if f[0] == "BC" {
                    kindOf(f[2])
                } else {
                    Kind::UNDEFINED_KIND
                };
                let checked = f[0] != "BR" || f[2] != "0";
                let (applies, result) = bvRule(f[1], f[0], checked, k, &live[i]);
                if f[0] == "BA" {
                    writeln!(out, "ba= {}", if applies { "t" } else { "f" }).unwrap();
                    continue;
                }
                result
            };
            writeln!(out, "cv= {} p= {}", n.getId(), n.toString()).unwrap();
            live.push(n);
            continue;
        }
        if f[0] == "HM" {
            resourceOp(&f, &mut resourceCases, &mut out);
            continue;
        }
        if f[0] == "HS" {
            writeln!(out, "hs= {}", registry.to_string().replace('\n', ";")).unwrap();
            continue;
        }
        if f[0] == "RI" {
            let builtin = builtin.get_or_init(|| Rc::new(TheoryBuiltinRewriter::new(&nm)));
            let boolean = boolean.get_or_init(|| Rc::new(TheoryBoolRewriter::new(&nm)));
            // Other theory rewriters wait for their ports. Registering builtin
            // there makes the comparison leave those terms unchanged on both sides.
            for i in 0..THEORY_LAST.0 {
                rr.registerTheoryRewriter(TheoryId(i), Some(builtin.clone()));
            }
            rr.registerTheoryRewriter(THEORY_BOOL, Some(boolean.clone()));
            if matches!(
                f.get(1),
                Some(
                    &("uf"
                        | "bv"
                        | "arith"
                        | "strings"
                        | "arrays"
                        | "sets"
                        | "datatypes"
                        | "quantifiers")
                )
            ) {
                let uf = uf.get_or_init(|| Rc::new(TheoryUfRewriter::new(&nm)));
                rr.registerTheoryRewriter(THEORY_UF, Some(uf.clone()));
            }
            if matches!(
                f.get(1),
                Some(
                    &("bv" | "arith" | "strings" | "arrays" | "sets" | "datatypes" | "quantifiers")
                )
            ) {
                let bv = bv.get_or_init(|| Rc::new(TheoryBVRewriter::new(&nm)));
                rr.registerTheoryRewriter(THEORY_BV, Some(bv.clone()));
            }
            if matches!(
                f.get(1),
                Some(&("arith" | "strings" | "arrays" | "sets" | "datatypes" | "quantifiers"))
            ) {
                let arith =
                    arith.get_or_init(|| Rc::new(ArithRewriter::new(&nm, &std::rc::Weak::new())));
                rr.registerTheoryRewriter(THEORY_ARITH, Some(arith.clone()));
            }
            if matches!(
                f.get(1),
                Some(&("strings" | "arrays" | "sets" | "datatypes" | "quantifiers"))
            ) {
                // as TheoryStrings makes them in safe mode, without
                // strings-rec-arith-approx
                let strings = strings.get_or_init(|| {
                    let ae = Rc::new(ArithEntail::new(&nm, None, Some(false)));
                    let se = Rc::new(StringsEntail::new(Some(&rr), &ae));
                    let statistics = SequencesStatistics::new(&registry).d_rewrites;
                    Rc::new(StringsRewriter::new(&nm, &ae, &se, Some(statistics), None))
                });
                rr.registerTheoryRewriter(THEORY_STRINGS, Some(strings.clone()));
            }
            if matches!(
                f.get(1),
                Some(&("arrays" | "sets" | "datatypes" | "quantifiers"))
            ) {
                let arrays =
                    arrays.get_or_init(|| Rc::new(TheoryArraysRewriter::new(&nm, Some(&rr))));
                rr.registerTheoryRewriter(THEORY_ARRAYS, Some(arrays.clone()));
            }
            if matches!(f.get(1), Some(&("sets" | "datatypes" | "quantifiers"))) {
                let sets = sets.get_or_init(|| Rc::new(TheorySetsRewriter::new(&nm)));
                rr.registerTheoryRewriter(THEORY_SETS, Some(sets.clone()));
            }
            if matches!(f.get(1), Some(&("datatypes" | "quantifiers"))) {
                let dt = datatypesRewriter.get_or_init(|| {
                    Rc::new(DatatypesRewriter::new(&nm, Some(&dtEvaluator), &dtOptions))
                });
                rr.registerTheoryRewriter(THEORY_DATATYPES, Some(dt.clone()));
            }
            if f.get(1) == Some(&"quantifiers") {
                let q = quantRewriter
                    .get_or_init(|| Rc::new(QuantifiersRewriter::new(&nm, &quantOptions)));
                rr.registerTheoryRewriter(THEORY_QUANTIFIERS, Some(q.clone()));
            }
            writeln!(out, "-").unwrap();
            continue;
        }
        if f[0] == "TU" {
            let tf = |b| if b { "t" } else { "f" };
            let node = |i: usize| &live[f[i].parse::<usize>().unwrap()];
            let n = match f[1] {
                "kind" => {
                    let k = kindOf(f[2]);
                    writeln!(
                        out,
                        "tu= assoc:{}{} comm:{}{} additive:{} negate:{} bool:{}",
                        tf(TermUtil::isAssoc(k, None)),
                        tf(TermUtil::isAssoc(k, Some(true))),
                        tf(TermUtil::isComm(k, None)),
                        tf(TermUtil::isComm(k, Some(true))),
                        tf(TermUtil::isNonAdditive(k)),
                        tf(TermUtil::isNegate(k)),
                        tf(TermUtil::isBoolConnective(k))
                    )
                    .unwrap();
                    continue;
                }
                "info" => {
                    let n = node(2);
                    writeln!(
                        out,
                        "tu= bool:{} depth:{} uconst:{} inst:{}",
                        tf(TermUtil::isBoolConnectiveTerm(n)),
                        TermUtil::getTermDepth(n),
                        tf(TermUtil::containsUninterpretedConstant(n)),
                        tf(TermUtil::hasInstConstAttr(n))
                    )
                    .unwrap();
                    continue;
                }
                "theory" => {
                    let n = node(2);
                    let tb = Some(TheoryOfMode::THEORY_OF_TERM_BASED);
                    writeln!(
                        out,
                        "tu= type:{} term:{} owner:{} leaf:{}{}",
                        <dyn Theory>::theoryOf_node(n, None, None),
                        <dyn Theory>::theoryOf_node(n, tb, None),
                        <dyn Theory>::theoryOf_node(n, tb, Some(THEORY_ARRAYS)),
                        tf(<dyn Theory>::isLeafOf(n, THEORY_UF, None)),
                        tf(<dyn Theory>::isLeafOf(n, THEORY_ARITH, tb))
                    )
                    .unwrap();
                    continue;
                }
                "contains" => {
                    let mut vars: Vec<Node> = Vec::new();
                    TermUtil::computeInstConstContainsForQuant(node(2), node(3), &mut vars);
                    vars.sort();
                    write!(out, "tu= count:{}", vars.len()).unwrap();
                    for v in &vars {
                        write!(out, " {}", v.getId()).unwrap();
                    }
                    writeln!(out).unwrap();
                    continue;
                }
                "variable" => {
                    writeln!(
                        out,
                        "tu= number:{}",
                        TermUtil::getVariableNum(node(2), node(3))
                    )
                    .unwrap();
                    continue;
                }
                "value" | "max" | "const" => {
                    let tn = sortOf(&nm, &datatypes, f[2]);
                    let v: i32 = f.get(3).map_or(0, |v| v.parse().unwrap());
                    match f[1] {
                        "value" => TermUtil::mkTypeValue(&tn, v),
                        "max" => TermUtil::mkTypeMaxValue(&tn),
                        _ => TermUtil::mkTypeConst(&tn, v != 0),
                    }
                }
                "instconst" => {
                    let n = NodeManager::mkInstConstant(&sortOf(&nm, &datatypes, f[3]));
                    n.setAttribute(InstConstantAttribute, node(2).clone());
                    n
                }
                "simple" => TermUtil::simpleNegate(node(2)),
                "negate" => TermUtil::mkNegate(kindOf(f[3]), node(2)),
                "ensure" => TermUtil::ensureType(node(2), &sortOf(&nm, &datatypes, f[3])),
                "remove" => TermUtil::getRemoveQuantifiers(node(2)),
                "inst" => TermUtil::getInstConstAttr(node(2)),
                _ => panic!("unknown term utility {}", f[1]),
            };
            if n.isNull() {
                writeln!(out, "cv= null").unwrap();
            } else {
                writeln!(out, "cv= {} p= {}", n.getId(), n.toString()).unwrap();
            }
            live.push(n);
            continue;
        }
        if f[0] == "RF" {
            let ctx = match f[2] {
                "PRE_DSL" => TheoryRewriteCtx::PRE_DSL,
                "DSL_SUBCALL" => TheoryRewriteCtx::DSL_SUBCALL,
                _ => TheoryRewriteCtx::POST_DSL,
            };
            let a = &live[f[3].parse::<usize>().unwrap()];
            let b = &live[f[4].parse::<usize>().unwrap()];
            let r = if f[1] == "d" {
                uf.get().unwrap().findRule(a, b, ctx)
            } else if f[1] == "b" {
                boolean.get().unwrap().findRule(a, b, ctx)
            } else if f[1] == "v" {
                bv.get().unwrap().findRule(a, b, ctx)
            } else if f[1] == "a" {
                arith.get().unwrap().findRule(a, b, ctx)
            } else if f[1] == "q" {
                quantRewriter.get().unwrap().findRule(a, b, ctx)
            } else if f[1] == "c" {
                datatypesRewriter.get().unwrap().findRule(a, b, ctx)
            } else if f[1] == "t" {
                sets.get().unwrap().findRule(a, b, ctx)
            } else if f[1] == "x" {
                arrays.get().unwrap().findRule(a, b, ctx)
            } else if f[1] == "s" {
                strings.get().unwrap().findRule(a, b, ctx)
            } else {
                rr.findRule(a, b, ctx)
            };
            writeln!(out, "rule= {r}").unwrap();
            continue;
        }
        if matches!(
            f[0],
            "RB" | "RU" | "RV" | "RA" | "RS" | "RZ" | "RT" | "RD" | "RQ"
        ) {
            let n = &live[f[2].parse::<usize>().unwrap()];
            let theory: &dyn TheoryRewriter = if f[0] == "RB" {
                &**boolean.get().unwrap()
            } else if f[0] == "RU" {
                &**uf.get().unwrap()
            } else if f[0] == "RA" {
                &**arith.get().unwrap()
            } else if f[0] == "RQ" {
                &**quantRewriter.get().unwrap()
            } else if f[0] == "RD" {
                &**datatypesRewriter.get().unwrap()
            } else if f[0] == "RT" {
                &**sets.get().unwrap()
            } else if f[0] == "RZ" {
                &**arrays.get().unwrap()
            } else if f[0] == "RS" {
                &**strings.get().unwrap()
            } else {
                &**bv.get().unwrap()
            };
            let r = if f[1] == "p" {
                theory.preRewrite(n)
            } else {
                theory.postRewrite(n)
            };
            writeln!(
                out,
                "rb= {} s={} p= {}",
                r.d_node.getId(),
                r.d_status,
                r.d_node.toString()
            )
            .unwrap();
            continue;
        }
        if f[0] == "NT" {
            let c = IdentityConverter {
                base: NodeConverter_data::new(&nm, None),
            };
            let ty = live[f[1].parse::<usize>().unwrap()].getType(None);
            writeln!(out, "nt= {}", c.convertType(&ty).getId()).unwrap();
            continue;
        }
        if matches!(f[0], "EV" | "EVR" | "EVP") {
            let alpha = f[1].parse().unwrap();
            let i: usize = f[2].parse().unwrap();
            let count: usize = f[3].parse().unwrap();
            let mut args = Vec::new();
            let mut vals = Vec::new();
            for pair in f[4..4 + count * 2].as_chunks::<2>().0 {
                args.push(live[pair[0].parse::<usize>().unwrap()].clone());
                vals.push(live[pair[1].parse::<usize>().unwrap()].clone());
            }
            let mut visited = HashMap::default();
            for pair in f[4 + count * 2..].as_chunks::<2>().0 {
                visited.insert(
                    live[pair[0].parse::<usize>().unwrap()].clone(),
                    live[pair[1].parse::<usize>().unwrap()].clone(),
                );
            }
            if live[i].isNull() {
                writeln!(out, "ev= null").unwrap();
                continue;
            }
            let r = Evaluator::new(if f[0] == "EVR" { Some(&rr) } else { None }, Some(alpha)).eval(
                &live[i],
                &args,
                &vals,
                Some(&visited),
            );
            if r.isNull() {
                writeln!(out, "ev= null").unwrap();
            } else {
                writeln!(out, "ev= {} p= {}", r.getId(), r.toString()).unwrap();
            }
            continue;
        }
        if f[0] == "GI" {
            let indices = GenericOp::getIndicesForOperator(
                kindOf(f[1]),
                &live[f[2].parse::<usize>().unwrap()],
            );
            write!(out, "gi= n={}", indices.len()).unwrap();
            for i in indices {
                write!(out, " {}", i.getId()).unwrap();
            }
            writeln!(out).unwrap();
            continue;
        }
        if f[0] == "D" {
            let i: usize = f[1].parse().unwrap();
            // live[i] = live.back(); live.pop_back();
            let back = live.pop().unwrap();
            if i < live.len() {
                live[i] = back;
            }
            writeln!(out, "-").unwrap();
            continue;
        }
        if f[0] == "G" || f[0] == "Y" {
            let n = &live[f[1].parse::<usize>().unwrap()];
            let check = Some(f[2] != "0");
            if f[0] == "Y" {
                let tn = n.getTypeOrNull(check);
                if tn.isNull() {
                    writeln!(out, "null").unwrap();
                } else {
                    writeln!(out, "{}", tn.getId()).unwrap();
                }
                continue;
            }
            match catch(|| n.getType(check)) {
                Ok(tn) => writeln!(out, "{}", tn.getId()).unwrap(),
                Err(e) => {
                    assert!(e.is::<TypeCheckingExceptionPrivate>(), "{}", e.what());
                    writeln!(out, "E").unwrap();
                }
            }
            continue;
        }
        if f[0] == "J" {
            let dt = sortOf(&nm, &datatypes, f[1]).getDType();
            let k = &live[f[3].parse::<usize>().unwrap()];
            let i = dt.index(f[2].parse().unwrap()).getSelectorIndexInternal(k);
            writeln!(out, "idx={}", i).unwrap();
            continue;
        }
        if f[0] == "R" {
            let n = &live[f[1].parse::<usize>().unwrap()];
            let mut ss = stringstream::new();
            applySettings(&f[2..], &mut ss);
            stream!(&mut ss, n, " :: ", n.getType(None));
            writeln!(out, "p= {}", ss.str().replace('\n', "\\n")).unwrap();
            continue;
        }
        if f[0] == "GR" {
            let mut w = f[1..].iter();
            let mut word = || *w.next().unwrap();
            let nv: usize = word().parse().unwrap();
            let vars: Vec<Node> = (0..nv)
                .map(|_| live[word().parse::<usize>().unwrap()].clone())
                .collect();
            let nn: usize = word().parse().unwrap();
            let nts: Vec<Node> = (0..nn)
                .map(|_| live[word().parse::<usize>().unwrap()].clone())
                .collect();
            let rec = word() != "0";
            let ns: usize = word().parse().unwrap();
            let mut g = SygusGrammar::new(&vars, &nts);
            for _ in 0..ns {
                let nt = &nts[word().parse::<usize>().unwrap()];
                match word() {
                    "r" => g.addRule(nt, &live[word().parse::<usize>().unwrap()]),
                    "c" => g.addAnyConstant(nt, &nt.getType(None)),
                    _ => g.addAnyVariable(nt),
                }
            }
            let text = g.toString();
            let tn = g.resolve(None);
            let mut order: Vec<TypeNode> = vec![tn.clone()];
            let mut k = 0;
            while k < order.len() {
                let dt = order[k].getDType();
                for c in 0..dt.getNumConstructors() {
                    for a in 0..dt.index(c).getNumArgs() {
                        let at = dt.index(c).getArgType(a);
                        if at.isSygusDatatype() && !order.contains(&at) {
                            order.push(at);
                        }
                    }
                }
                k += 1;
            }
            for t in &order {
                write!(out, "{} ", t.getId()).unwrap();
                datatypes.push(t.clone());
            }
            let recText = if rec {
                SygusGrammar::new_sdt(&vars, &tn).toString()
            } else {
                "-".to_string()
            };
            writeln!(out, "g= {text} | {recText}").unwrap();
            continue;
        }
        if f[0] == "SZ" {
            let n = &live[f[1].parse::<usize>().unwrap()];
            writeln!(out, "sz={}", utils::getSygusTermSize(n)).unwrap();
            continue;
        }
        if f[0] == "RM" {
            let mut ss = stringstream::new();
            applySettings(&f[1..], &mut ss);
            io_utils::applyModelUninterpPrint(
                &mut ss,
                match f[5] {
                    "decl-sort-and-fun" => ModelUninterpPrintMode::DeclSortAndFun,
                    "decl-fun" => ModelUninterpPrintMode::DeclFun,
                    "dt" => ModelUninterpPrintMode::Datatype,
                    _ => ModelUninterpPrintMode::None,
                },
            );
            let mut w = f[6..].iter();
            let mut word = || *w.next().unwrap();
            let mut m = Model::new(true, "");
            let ns: usize = word().parse().unwrap();
            for _ in 0..ns {
                let sort = word();
                let ne: usize = word().parse().unwrap();
                let elements: Vec<Node> = (0..ne)
                    .map(|_| live[word().parse::<usize>().unwrap()].clone())
                    .collect();
                m.addDeclarationSort(sortOf(&nm, &datatypes, sort), &elements);
            }
            let nt: usize = word().parse().unwrap();
            for _ in 0..nt {
                let i: usize = word().parse().unwrap();
                let j: usize = word().parse().unwrap();
                m.addDeclarationTerm(live[i].clone(), live[j].clone());
            }
            stream!(&mut ss, m);
            writeln!(out, "m= {}", ss.str().replace('\n', "\\n")).unwrap();
            continue;
        }
        if f[0] == "RC" {
            let mut ss = stringstream::new();
            applySettings(&f[1..], &mut ss);
            let k: usize = f[6].parse().unwrap();
            let words = &f[7..7 + k];
            if f[5] == "n" {
                let core: Vec<Node> = words
                    .iter()
                    .map(|i| live[i.parse::<usize>().unwrap()].clone())
                    .collect();
                stream!(&mut ss, UnsatCore::new(&core));
            } else {
                let names: Vec<String> = words
                    .iter()
                    .map(|w| {
                        if *w == "\"\"" {
                            String::new()
                        } else {
                            w.to_string()
                        }
                    })
                    .collect();
                stream!(&mut ss, UnsatCore::new_names(&names));
            }
            writeln!(out, "u= {}", ss.str().replace('\n', "\\n")).unwrap();
            continue;
        }
        if f[0] == "K" {
            let n = &live[f[1].parse::<usize>().unwrap()];
            writeln!(out, "{}", if n.isConst() { "t" } else { "f" }).unwrap();
            continue;
        }
        if f[0] == "DT" {
            let mut w = f[1..].iter();
            let mut word = || *w.next().unwrap();
            let n: usize = word().parse().unwrap();
            // (name, [(constructor, [(selector, sort)])])
            type Spec<'a> = (&'a str, Vec<(&'a str, Vec<(&'a str, &'a str)>)>);
            let mut specs: Vec<Spec> = Vec::new();
            for _ in 0..n {
                let name = word();
                let c: usize = word().parse().unwrap();
                let mut ctors = Vec::new();
                for _ in 0..c {
                    let cname = word();
                    let a: usize = word().parse().unwrap();
                    let args = (0..a).map(|_| (word(), word())).collect();
                    ctors.push((cname, args));
                }
                specs.push((name, ctors));
            }
            let unresolved: Vec<TypeNode> = specs
                .iter()
                .map(|(name, _)| nm.mkUnresolvedDatatypeSort(name, None))
                .collect();
            let mut dts: Vec<DType> = Vec::new();
            for (k, (name, ctors)) in specs.iter().enumerate() {
                let dt = DType::new(*name);
                for (cname, args) in ctors {
                    let c = Rc::new(DTypeConstructor::new(*cname, None));
                    for (sname, sort) in args {
                        if !sort.starts_with('@') {
                            c.addArg(*sname, &sortOf(&nm, &datatypes, sort));
                        } else if sort[1..].parse::<usize>().unwrap() == k {
                            c.addArgSelf(*sname);
                        } else {
                            c.addArg(*sname, &unresolved[sort[1..].parse::<usize>().unwrap()]);
                        }
                    }
                    dt.addConstructor(c);
                }
                dts.push(dt);
            }
            let types = nm.mkMutualDatatypeTypes(&dts);
            let ids: Vec<String> = types.iter().map(|t| t.getId().to_string()).collect();
            writeln!(out, "{}", ids.join(" ")).unwrap();
            datatypes.extend(types);
            continue;
        }
        if f[0] == "T" {
            let tn = match f[1] {
                "N" => nm.mkSort_name(f[2], None),
                t => typeOf(&nm, &datatypes, t, f[2], f.get(3)),
            };
            writeln!(out, "{}", tn.getId()).unwrap();
            continue;
        }
        if f[0] == "X" {
            let lt: usize = f[1].parse().unwrap();
            let tn = typeOf(&nm, &datatypes, f[2], f[3], f.get(4));
            let card = tn.getCardinality();
            let cc = tn.getCardinalityClass();
            let wf = tn.isWellFounded();
            let ce = tn.isClosedEnumerable();
            let less = tn.isCardinalityLessThan(lt);
            let tf = |b: bool| if b { "t" } else { "f" };
            // A large finite cardinality is "large", as in compare-nodes.cpp.
            let card = if card.isLargeFinite() {
                "large".to_string()
            } else {
                card.to_string()
            };
            writeln!(
                out,
                "card={} cc={} wf={} ce={} lt={}",
                card,
                cc,
                tf(wf),
                tf(ce),
                tf(less)
            )
            .unwrap();
            continue;
        }
        if f[0] == "E" {
            let count: usize = f[1].parse().unwrap();
            let mut te = TypeEnumerator::new(&typeOf(&nm, &datatypes, f[2], f[3], f.get(4)), None);
            let mut sep = "";
            for _ in 0..count {
                if te.isFinished() {
                    write!(out, "{sep}end").unwrap();
                    break;
                }
                write!(out, "{sep}{}", te.star().getId()).unwrap();
                sep = " ";
                te.inc();
            }
            writeln!(out).unwrap();
            continue;
        }
        if f[0] == "H" {
            let k = &live[f[1].parse::<usize>().unwrap()];
            let indices = sm.getIndices(k);
            write!(out, "{} n={}", sm.getId(k), indices.len()).unwrap();
            for x in &indices {
                write!(out, " {}", x.getId()).unwrap();
            }
            writeln!(
                out,
                " {} abs={} {}",
                sm.getInternalId(k),
                if sm.isAbstractValue(k) { "t" } else { "f" },
                SkolemManager::getUnpurifiedForm(k).getId()
            )
            .unwrap();
            continue;
        }
        let named = matches!(f[0], "F" | "L" | "P" | "I");
        let n = match f[0] {
            "BE" => {
                let n = &live[f[2].parse::<usize>().unwrap()];
                if f[1] == "e" {
                    bv.get().unwrap().expandDefinition(n)
                } else {
                    TheoryBVRewriter::eliminateOverflows(n)
                }
            }
            "AW" => nm.mkConst(&eikon::ArrayStoreAll::new(
                &sortOf(&nm, &datatypes, f[1]),
                &live[f[2].parse::<usize>().unwrap()],
            )),
            "BN" => {
                TheoryBoolRewriter::computeNnfNorm(&nm, &live[f[1].parse::<usize>().unwrap()], None)
            }
            "UR" => {
                let rule = rewriteRuleOf(f[2]);
                let n = &live[f[3].parse::<usize>().unwrap()];
                if f[1] == "d" {
                    uf.get().unwrap().rewriteViaRule(rule, n)
                } else if f[1] == "b" {
                    boolean.get().unwrap().rewriteViaRule(rule, n)
                } else if f[1] == "v" {
                    bv.get().unwrap().rewriteViaRule(rule, n)
                } else if f[1] == "a" {
                    arith.get().unwrap().rewriteViaRule(rule, n)
                } else if f[1] == "q" {
                    quantRewriter.get().unwrap().rewriteViaRule(rule, n)
                } else if f[1] == "c" {
                    datatypesRewriter.get().unwrap().rewriteViaRule(rule, n)
                } else if f[1] == "t" {
                    sets.get().unwrap().rewriteViaRule(rule, n)
                } else if f[1] == "x" {
                    arrays.get().unwrap().rewriteViaRule(rule, n)
                } else if f[1] == "s" {
                    strings.get().unwrap().rewriteViaRule(rule, n)
                } else {
                    rr.rewriteViaRule(rule, n)
                }
            }
            "RX" => rr.extendedRewrite(&live[f[2].parse::<usize>().unwrap()], Some(f[1] == "a")),
            "RW" => rr.rewrite(&live[f[1].parse::<usize>().unwrap()]),
            "CS" => SubtypeElimNodeConverter::new(&nm)
                .convert(&live[f[1].parse::<usize>().unwrap()], None),
            "SH" => ElimShadowNodeConverter::eliminateShadow(&live[f[1].parse::<usize>().unwrap()]),
            "NC" => IdentityConverter {
                base: NodeConverter_data::new(&nm, None),
            }
            .convert(&live[f[1].parse::<usize>().unwrap()], None),
            "GP" => nm.mkConst(&GenericOp::new(kindOf(f[1]))),
            "GO" => {
                let indices: Vec<Node> = f[2..]
                    .iter()
                    .map(|i| live[i.parse::<usize>().unwrap()].clone())
                    .collect();
                GenericOp::getOperatorForIndices(&nm, kindOf(f[1]), &indices)
            }
            "GC" => GenericOp::getConcreteApp(&live[f[1].parse::<usize>().unwrap()]),
            "F" | "L" | "I" => {
                let first = if f[0] == "I" { 3 } else { 2 };
                let children: Vec<Node> = f[first..]
                    .iter()
                    .map(|i| live[i.parse::<usize>().unwrap()].clone())
                    .collect();
                match f[0] {
                    "F" => sm.mkSkolemFunction_cacheVals(skolemIdOf(f[1]), &children),
                    "L" => sm.mkSkolemFunction(skolemIdOf(f[1]), children.first()),
                    _ => sm.mkInternalSkolemFunction(
                        internalSkolemIdOf(f[1]),
                        &sortOf(&nm, &datatypes, f[2]),
                        if children.is_empty() {
                            None
                        } else {
                            Some(&children)
                        },
                    ),
                }
            }
            "P" => SkolemManager::mkPurifySkolem(&live[f[1].parse::<usize>().unwrap()]),
            "W" => SkolemManager::getOriginalForm(&live[f[1].parse::<usize>().unwrap()]),
            "M" => NodeManager::mkGroundTerm(&typeOf(&nm, &datatypes, f[1], f[2], f.get(3))),
            "V" => NodeManager::mkGroundValue(&typeOf(&nm, &datatypes, f[1], f[2], f.get(3))),
            "SB" => utils::sygusToBuiltin(&live[f[1].parse::<usize>().unwrap()], Some(f[2] != "0")),
            "UV" => nm.mkConst(&UninterpretedSortValue::new(
                &sortOf(&nm, &datatypes, f[1]),
                &Integer::from(f[2].parse::<i64>().unwrap()),
            )),
            "S" => sm.mkDummySkolem(f[1], &sortOf(&nm, &datatypes, f[2]), None),
            "B" => NodeManager::mkBoundVar(f[1], &sortOf(&nm, &datatypes, f[2])),
            "O" => {
                let dt = sortOf(&nm, &datatypes, f[2]).getDType();
                let c = dt.index(f[3].parse().unwrap());
                match f[1] {
                    "C" => c.getConstructor(),
                    "T" => c.getTester(),
                    "I" => c.getInstantiatedConstructor(&sortOf(&nm, &datatypes, f[2])),
                    "U" => c.index(f[4].parse().unwrap()).getUpdater(),
                    "H" => {
                        c.getSharedSelector(&sortOf(&nm, &datatypes, f[2]), f[4].parse().unwrap())
                    }
                    _ => c.getSelector(f[4].parse().unwrap()),
                }
            }
            "A" => {
                let cs: Vec<u32> = if f[1] == "-" {
                    Vec::new()
                } else {
                    f[1].split(',').map(|c| c.parse().unwrap()).collect()
                };
                nm.mkConst(&eikon::String::new(cs))
            }
            "U" => {
                let a: u32 = f[2].parse().unwrap();
                let b: u64 = if f[1] == "CONST_BITVECTOR" {
                    0
                } else {
                    f.get(3).map_or(0, |b| b.parse().unwrap())
                };
                match f[1] {
                    "CONST_BITVECTOR" => {
                        nm.mkConst(&BitVector::new(a, Integer::new_str(f[3], None)))
                    }
                    "REGEXP_REPEAT" => nm.mkConst(&RegExpRepeat::new(a)),
                    "REGEXP_LOOP" => nm.mkConst(&RegExpLoop::new(a, b as u32)),
                    "BITVECTOR_EXTRACT" => nm.mkConst(&BitVectorExtract::new(a, b as u32)),
                    "BITVECTOR_BIT" => nm.mkConst(&BitVectorBit::new(a)),
                    "BITVECTOR_ZERO_EXTEND" => nm.mkConst(&BitVectorZeroExtend::new(a)),
                    "BITVECTOR_SIGN_EXTEND" => nm.mkConst(&BitVectorSignExtend::new(a)),
                    "BITVECTOR_REPEAT" => nm.mkConst(&BitVectorRepeat::new(a)),
                    "BITVECTOR_ROTATE_LEFT" => nm.mkConst(&BitVectorRotateLeft::new(a)),
                    "BITVECTOR_ROTATE_RIGHT" => nm.mkConst(&BitVectorRotateRight::new(a)),
                    "INT_TO_BITVECTOR" => nm.mkConst(&IntToBitVector::new(a)),
                    _ => nm.mkConst(&BitVector::new(a, b)),
                }
            }
            "C" => nm.mkConst(&(f[1] != "0")),
            "Z" => nm.mkConstInt(&Rational::from(f[1].parse::<i64>().unwrap())),
            "Q" => nm.mkConstReal(&Rational::new_frac(
                f[1].parse::<i64>().unwrap(),
                f[2].parse::<i64>().unwrap(),
            )),
            _ => {
                let children: Vec<Node> = f[2..]
                    .iter()
                    .map(|i| live[i.parse::<usize>().unwrap()].clone())
                    .collect();
                nm.mkNode(kindOf(f[1]), &children)
            }
        };
        if matches!(f[0], "RW" | "RX" | "CS" | "SH" | "NC" | "UR" | "BN" | "BE") {
            if n.isNull() {
                writeln!(out, "cv= null").unwrap();
            } else {
                writeln!(out, "cv= {} p= {}", n.getId(), n.toString()).unwrap();
            }
            live.push(n);
            continue;
        }
        write!(out, "{}", n.getId()).unwrap();
        if named {
            write!(out, " {}", n.getAttribute(VarNameAttr)).unwrap();
        }
        writeln!(out).unwrap();
        live.push(n);
    }
    // before the NodeManager goes
    destroyAll(&mut cs);
    s_usorts.with(|u| u.borrow_mut().clear());
}
