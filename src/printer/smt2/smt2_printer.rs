//! Port of src/printer/smt2/smt2_printer.{h,cpp}.
//!
//! The pretty-printer interface for the SMT2 output language.
//!
//! eikon: `Smt2Printer` implements the `Printer` trait (printer/printer.rs),
//! with its overrides in cvc5's order; its other methods are in its own
//! `impl`, in the order of the header. Its overloads of `toStream` are told
//! apart by a suffix: the public `toStream_depth_dag(out, n, toDepth, dag)`,
//! the private main loop `toStream_lbind_depth(out, n, lbind, toDepth,
//! lbindTop)`, and `toStream_dtype`. A depth is an `i32` and a DAG threshold
//! a `usize`, as cvc5's `int` and `size_t`.
//!
//! Not ported, as safe mode excludes them (docs/porting.md, "Safe mode
//! decides the scope"): the printing of floating-point, finite-field, bag,
//! table, relation, nullable, separation-logic, transcendental and `iand`
//! terms, of real algebraic numbers and indexed root predicates (libpoly),
//! of `match`, `set.universe` and the other extended set operators, of
//! codatatypes in datatype declarations, and the commands `declare-pool`,
//! `declare-oracle-fun`, `define-fun-rec` and `declare-heap`, and the
//! printing of a model's heap. Nor `toStreamWithLetify`, which cvc5 declares
//! but does not define (docs/cvc5-changes.md, "Code that nothing reaches").

use std::collections::{BTreeSet, VecDeque};
use std::rc::Rc;

use crate::base::ostream::{endl, ostream, stringstream};
use crate::expr::array_store_all::ArrayStoreAll;
use crate::expr::ascription_type::AscriptionType;
use crate::expr::cardinality_constraint::{CardinalityConstraint, CombinedCardinalityConstraint};
use crate::expr::dtype::DType;
use crate::expr::emptyset::EmptySet;
use crate::expr::kind::{self, Kind, TypeConstant};
use crate::expr::metakind::metakind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::expr::sequence::Sequence;
use crate::expr::skolem_manager::SkolemManager;
use crate::expr::type_node::TypeNode;
use crate::include::cvc5::cvc5_skolem_id::SkolemId;
use crate::include::cvc5::cvc5_types::modes;
use crate::options::io_utils;
use crate::options::printer_options::ModelUninterpPrintMode;
use crate::printer::let_binding::LetBinding;
use crate::printer::printer::{Printer, Printer_toStream_model};
use crate::proof::unsat_core::UnsatCore;
use crate::smt::model::Model;
use crate::theory::builtin::abstract_type::AbstractType;
use crate::theory::builtin::generic_op::GenericOp;
use crate::theory::datatypes::project_op::ProjectOp;
use crate::theory::strings::utils;
use crate::theory::uf::function_const::FunctionConst;
use crate::theory::uf::theory_uf_rewriter::TheoryUfRewriter;
use crate::util::bitvector::{
    BitVector, BitVectorBit, BitVectorExtract, BitVectorRepeat, BitVectorRotateLeft,
    BitVectorRotateRight, BitVectorSignExtend, BitVectorSize, BitVectorZeroExtend, IntToBitVector,
};
use crate::util::divisible::Divisible;
use crate::util::rational::Rational;
use crate::util::regexp::{RegExpLoop, RegExpRepeat};
use crate::util::smt2_quote_string::{quoteString, quoteSymbol};
use crate::util::string::String;
use crate::util::uninterpreted_sort_value::UninterpretedSortValue;
use crate::{Assert, DebugUnhandled, stream};

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum Variant {
    /// The default variant.
    no_variant,
    /// A variant used for printing commands in the preamble of Eunoia
    /// proofs. This is used by the Eunoia printer.
    eo_variant,
}

pub struct Smt2Printer {
    d_variant: Variant,
}

fn toStreamRational(out: &mut dyn ostream, r: &Rational, isReal: bool) {
    let neg = r.sgn() < 0;
    let arithTokens = io_utils::getPrintArithLitToken(out);
    // Print the rational, possibly as a real.
    // Notice that we print (/ (- 5) 3) instead of (- (/ 5 3)),
    // the former is compliant with real values in the smt lib standard.
    if r.isIntegral() {
        if arithTokens {
            if neg {
                stream!(out, "-", -r);
            } else {
                stream!(out, r);
            }
            if isReal {
                stream!(out, "/1");
            }
        } else {
            if neg {
                stream!(out, "(- ", -r);
            } else {
                stream!(out, r);
            }
            if isReal {
                stream!(out, ".0");
            }
            if neg {
                stream!(out, ")");
            }
        }
    } else {
        Assert!(isReal);
        if arithTokens {
            if neg {
                let abs_r = -r;
                stream!(out, '-', abs_r.getNumerator(), '/', abs_r.getDenominator());
            } else {
                stream!(out, r.getNumerator(), '/', r.getDenominator());
            }
        } else {
            stream!(out, "(/ ");
            if neg {
                let abs_r = -r;
                stream!(
                    out,
                    "(- ",
                    abs_r.getNumerator(),
                    ") ",
                    abs_r.getDenominator()
                );
            } else {
                stream!(out, r.getNumerator(), ' ', r.getDenominator());
            }
            stream!(out, ')');
        }
    }
}

/// `toDepth < 0 ? toDepth : toDepth - 1`: the depth left for a subterm.
fn decDepth(toDepth: i32) -> i32 {
    if toDepth < 0 { toDepth } else { toDepth - 1 }
}

fn errorToStream(out: &mut dyn ostream, message: &str) {
    stream!(out, "(error ", quoteString(message), ')', endl);
}

impl Smt2Printer {
    pub fn new(variant: Option<Variant>) -> Smt2Printer {
        Smt2Printer {
            d_variant: variant.unwrap_or(Variant::no_variant),
        }
    }

    /// `void toStream(std::ostream& out, TNode n, int toDepth, size_t dag)
    /// const`
    pub fn toStream_depth_dag(&self, out: &mut dyn ostream, n: &TNode, toDepth: i32, dag: usize) {
        if dag == 0 {
            self.toStream_lbind_depth(out, n, None, toDepth, None);
            return;
        }
        // If we print skolem definitions, we must traverse skolems, since
        // terms within their definitions may be letified.
        let printSkolemDefinitions = io_utils::getPrintSkolemDefinitions(out);
        let mut lbind = LetBinding::new(
            "_let_",
            Some((dag + 1) as u32),
            Some(false),
            Some(printSkolemDefinitions),
        );

        let mut cparen = std::string::String::new();
        let mut letList: Vec<Node> = Vec::new();
        lbind.letify(&Node::from(n), &mut letList);
        if !letList.is_empty() {
            let mut cparens = stringstream::new();
            for nl in &letList {
                stream!(out, "(let ((");
                let id = lbind.getId(nl);
                stream!(out, "_let_", id, " ");
                self.toStream_lbind_depth(out, nl, Some(&lbind), toDepth, Some(false));
                stream!(out, ")) ");
                stream!(&mut cparens, ")");
            }
            cparen = cparens.str();
        }
        // Print the body, passing the lbind object. Note that we don't
        // convert n here, and instead rely on the printing method to lookup
        // ids in the given let binding.
        self.toStream_lbind_depth(out, n, Some(&lbind), toDepth, None);
        stream!(out, cparen);
        lbind.popScope();
    }

    /// Print skolems.
    /// @param out The stream to print to
    /// @param cacheVal The cache value of the skolem
    /// @param id The skolem id
    /// @param isApplied Whether the skolem is applied as an APPLY_UF
    pub fn toStreamSkolem(
        &self,
        out: &mut dyn ostream,
        cacheVal: &Node,
        id: SkolemId,
        isApplied: bool,
        toDepth: i32,
        lbind: Option<&LetBinding>,
    ) {
        // true if this is a standalone skolem that requires printing with
        // arguments
        let unappliedApp = !isApplied && !cacheVal.isNull();
        if unappliedApp {
            stream!(out, "(");
        }
        stream!(out, "@", id);
        if cacheVal.getKind() == Kind::SEXPR {
            for cv in cacheVal {
                stream!(out, " ");
                self.toStream_lbind_depth(out, cv, lbind, toDepth, None);
            }
        } else if !cacheVal.isNull() {
            stream!(out, " ");
            self.toStream_lbind_depth(out, cacheVal, lbind, toDepth, None);
        }
        if unappliedApp {
            stream!(out, ")");
        } else if isApplied {
            // separates further arguments
            stream!(out, " ");
        }
    }

    /// Get the string for a kind k, which returns how the kind k is printed
    /// in the SMT-LIB format.
    pub fn smtKindString(k: Kind) -> std::string::String {
        match k {
            // builtin theory
            Kind::FUNCTION_TYPE => return "->".into(),
            Kind::EQUAL => return "=".into(),
            Kind::DISTINCT => return "distinct".into(),
            Kind::SEXPR => {}

            Kind::TYPE_OF => return "@type_of".into(),

            // bool theory
            Kind::NOT => return "not".into(),
            Kind::AND => return "and".into(),
            Kind::IMPLIES => return "=>".into(),
            Kind::OR => return "or".into(),
            Kind::XOR => return "xor".into(),
            Kind::ITE => return "ite".into(),

            // uf theory
            Kind::APPLY_UF => {}

            Kind::LAMBDA => return "lambda".into(),
            Kind::WITNESS => return "witness".into(),

            // arith theory
            Kind::ADD => return "+".into(),
            Kind::MULT | Kind::NONLINEAR_MULT => return "*".into(),
            Kind::POW2 => return "int.pow2".into(),
            Kind::SUB => return "-".into(),
            Kind::NEG => return "-".into(),
            Kind::LT => return "<".into(),
            Kind::LEQ => return "<=".into(),
            Kind::GT => return ">".into(),
            Kind::GEQ => return ">=".into(),
            Kind::DIVISION => return "/".into(),
            Kind::DIVISION_TOTAL => return "/_total".into(),
            Kind::INTS_DIVISION => return "div".into(),
            Kind::INTS_DIVISION_TOTAL => return "div_total".into(),
            Kind::INTS_MODULUS => return "mod".into(),
            Kind::INTS_MODULUS_TOTAL => return "mod_total".into(),
            Kind::INTS_LOG2 => return "int.log2".into(),
            Kind::INTS_ISPOW2 => return "int.ispow2".into(),
            Kind::ABS => return "abs".into(),
            Kind::IS_INTEGER => return "is_int".into(),
            Kind::TO_INTEGER => return "to_int".into(),
            Kind::TO_REAL => return "to_real".into(),
            Kind::DIVISIBLE => return "divisible".into(),

            // arrays theory
            Kind::SELECT => return "select".into(),
            Kind::STORE => return "store".into(),
            Kind::ARRAY_TYPE => return "Array".into(),

            // bv theory
            Kind::BITVECTOR_CONCAT => return "concat".into(),
            Kind::BITVECTOR_AND => return "bvand".into(),
            Kind::BITVECTOR_OR => return "bvor".into(),
            Kind::BITVECTOR_XOR => return "bvxor".into(),
            Kind::BITVECTOR_NOT => return "bvnot".into(),
            Kind::BITVECTOR_NAND => return "bvnand".into(),
            Kind::BITVECTOR_NOR => return "bvnor".into(),
            Kind::BITVECTOR_XNOR => return "bvxnor".into(),
            Kind::BITVECTOR_COMP => return "bvcomp".into(),
            Kind::BITVECTOR_MULT => return "bvmul".into(),
            Kind::BITVECTOR_ADD => return "bvadd".into(),
            Kind::BITVECTOR_SUB => return "bvsub".into(),
            Kind::BITVECTOR_NEG => return "bvneg".into(),
            Kind::BITVECTOR_UDIV => return "bvudiv".into(),
            Kind::BITVECTOR_UREM => return "bvurem".into(),
            Kind::BITVECTOR_SDIV => return "bvsdiv".into(),
            Kind::BITVECTOR_SREM => return "bvsrem".into(),
            Kind::BITVECTOR_SMOD => return "bvsmod".into(),
            Kind::BITVECTOR_SHL => return "bvshl".into(),
            Kind::BITVECTOR_LSHR => return "bvlshr".into(),
            Kind::BITVECTOR_ASHR => return "bvashr".into(),
            Kind::BITVECTOR_ULT => return "bvult".into(),
            Kind::BITVECTOR_ULE => return "bvule".into(),
            Kind::BITVECTOR_UGT => return "bvugt".into(),
            Kind::BITVECTOR_UGE => return "bvuge".into(),
            Kind::BITVECTOR_SLT => return "bvslt".into(),
            Kind::BITVECTOR_SLE => return "bvsle".into(),
            Kind::BITVECTOR_SGT => return "bvsgt".into(),
            Kind::BITVECTOR_SGE => return "bvsge".into(),
            Kind::BITVECTOR_NEGO => return "bvnego".into(),
            Kind::BITVECTOR_UADDO => return "bvuaddo".into(),
            Kind::BITVECTOR_SADDO => return "bvsaddo".into(),
            Kind::BITVECTOR_UMULO => return "bvumulo".into(),
            Kind::BITVECTOR_SMULO => return "bvsmulo".into(),
            Kind::BITVECTOR_USUBO => return "bvusubo".into(),
            Kind::BITVECTOR_SSUBO => return "bvssubo".into(),
            Kind::BITVECTOR_SDIVO => return "bvsdivo".into(),
            Kind::BITVECTOR_UBV_TO_INT => return "ubv_to_int".into(),
            Kind::BITVECTOR_SBV_TO_INT => return "sbv_to_int".into(),
            Kind::BITVECTOR_REDOR => return "bvredor".into(),
            Kind::BITVECTOR_REDAND => return "bvredand".into(),

            Kind::BITVECTOR_EXTRACT => return "extract".into(),
            Kind::BITVECTOR_REPEAT => return "repeat".into(),
            Kind::BITVECTOR_ZERO_EXTEND => return "zero_extend".into(),
            Kind::BITVECTOR_SIGN_EXTEND => return "sign_extend".into(),
            Kind::BITVECTOR_ROTATE_LEFT => return "rotate_left".into(),
            Kind::BITVECTOR_ROTATE_RIGHT => return "rotate_right".into(),
            Kind::INT_TO_BITVECTOR => return "int_to_bv".into(),
            Kind::BITVECTOR_ITE => return "bvite".into(),
            Kind::BITVECTOR_ULTBV => return "bvultbv".into(),
            Kind::BITVECTOR_SLTBV => return "bvsltbv".into(),

            Kind::BITVECTOR_FROM_BOOLS => return "@from_bools".into(),
            Kind::BITVECTOR_BIT => return "@bit".into(),
            Kind::BITVECTOR_SIZE => return "@bvsize".into(),
            Kind::CONST_BITVECTOR_SYMBOLIC => return "@bv".into(),

            // datatypes theory
            Kind::APPLY_TESTER => return "is".into(),
            Kind::APPLY_UPDATER => return "update".into(),
            Kind::TUPLE_TYPE => return "Tuple".into(),
            Kind::TUPLE_PROJECT => return "tuple.project".into(),

            // set theory
            Kind::SET_EMPTY => return "set.empty".into(),
            Kind::SET_UNION => return "set.union".into(),
            Kind::SET_INTER => return "set.inter".into(),
            Kind::SET_MINUS => return "set.minus".into(),
            Kind::SET_SUBSET => return "set.subset".into(),
            Kind::SET_MEMBER => return "set.member".into(),
            Kind::SET_TYPE => return "Set".into(),
            Kind::SET_SINGLETON => return "set.singleton".into(),
            Kind::SET_INSERT => return "set.insert".into(),
            Kind::SET_CARD => return "set.card".into(),
            Kind::SET_CHOOSE => return "set.choose".into(),
            Kind::SET_IS_EMPTY => return "set.is_empty".into(),
            Kind::SET_IS_SINGLETON => return "set.is_singleton".into(),
            Kind::SET_EMPTY_OF_TYPE => return "@set.empty_of_type".into(),

            // string theory
            Kind::STRING_CONCAT => return "str.++".into(),
            Kind::STRING_LENGTH => return "str.len".into(),
            Kind::STRING_SUBSTR => return "str.substr".into(),
            Kind::STRING_UPDATE => return "str.update".into(),
            Kind::STRING_CONTAINS => return "str.contains".into(),
            Kind::STRING_CHARAT => return "str.at".into(),
            Kind::STRING_INDEXOF => return "str.indexof".into(),
            Kind::STRING_INDEXOF_RE => return "str.indexof_re".into(),
            Kind::STRING_REPLACE => return "str.replace".into(),
            Kind::STRING_REPLACE_ALL => return "str.replace_all".into(),
            Kind::STRING_REPLACE_RE => return "str.replace_re".into(),
            Kind::STRING_REPLACE_RE_ALL => return "str.replace_re_all".into(),
            Kind::STRING_TO_LOWER => return "str.to_lower".into(),
            Kind::STRING_TO_UPPER => return "str.to_upper".into(),
            Kind::STRING_REV => return "str.rev".into(),
            Kind::STRING_PREFIX => return "str.prefixof".into(),
            Kind::STRING_SUFFIX => return "str.suffixof".into(),
            Kind::STRING_LEQ => return "str.<=".into(),
            Kind::STRING_LT => return "str.<".into(),
            Kind::STRING_FROM_CODE => return "str.from_code".into(),
            Kind::STRING_TO_CODE => return "str.to_code".into(),
            Kind::STRING_IS_DIGIT => return "str.is_digit".into(),
            Kind::STRING_ITOS => return "str.from_int".into(),
            Kind::STRING_STOI => return "str.to_int".into(),
            Kind::STRING_IN_REGEXP => return "str.in_re".into(),
            Kind::STRING_TO_REGEXP => return "str.to_re".into(),
            Kind::STRING_UNIT => return "str.unit".into(),
            Kind::REGEXP_NONE => return "re.none".into(),
            Kind::REGEXP_ALL => return "re.all".into(),
            Kind::REGEXP_ALLCHAR => return "re.allchar".into(),
            Kind::REGEXP_CONCAT => return "re.++".into(),
            Kind::REGEXP_UNION => return "re.union".into(),
            Kind::REGEXP_INTER => return "re.inter".into(),
            Kind::REGEXP_STAR => return "re.*".into(),
            Kind::REGEXP_PLUS => return "re.+".into(),
            Kind::REGEXP_OPT => return "re.opt".into(),
            Kind::REGEXP_RANGE => return "re.range".into(),
            Kind::REGEXP_REPEAT => return "re.^".into(),
            Kind::REGEXP_LOOP => return "re.loop".into(),
            Kind::REGEXP_COMPLEMENT => return "re.comp".into(),
            Kind::REGEXP_DIFF => return "re.diff".into(),
            Kind::SEQUENCE_TYPE => return "Seq".into(),
            Kind::SEQ_UNIT => return "seq.unit".into(),
            Kind::SEQ_NTH => return "seq.nth".into(),
            Kind::SEQ_EMPTY_OF_TYPE => return "@seq.empty_of_type".into(),

            // quantifiers
            Kind::FORALL => return "forall".into(),
            Kind::EXISTS => return "exists".into(),

            // HO
            Kind::HO_APPLY => return "@".into(),
            _ => {} /* fall through */
        }

        // fall back on however the kind prints itself; this probably
        // won't be SMT-LIB v2 compliant, but it will be clear from the
        // output that support for the kind needs to be added here.
        // no SMT way to print these
        kind::kindToString(k)
    }

    /// Get the string corresponding to the operator of the term n, which is
    /// `seq.` and not `str.` for the string kinds applied to sequences.
    pub fn smtKindStringOf(n: &TNode) -> std::string::String {
        let k = n.getKind();
        if n.getNumChildren() > 0 && n[0].getType(None).isSequence() {
            // this method parallels cvc5::Term::getKind
            match k {
                Kind::STRING_CONCAT => return "seq.++".into(),
                Kind::STRING_LENGTH => return "seq.len".into(),
                Kind::STRING_SUBSTR => return "seq.extract".into(),
                Kind::STRING_UPDATE => return "seq.update".into(),
                Kind::STRING_CHARAT => return "seq.at".into(),
                Kind::STRING_CONTAINS => return "seq.contains".into(),
                Kind::STRING_INDEXOF => return "seq.indexof".into(),
                Kind::STRING_REPLACE => return "seq.replace".into(),
                Kind::STRING_REPLACE_ALL => return "seq.replace_all".into(),
                Kind::STRING_REV => return "seq.rev".into(),
                Kind::STRING_PREFIX => return "seq.prefixof".into(),
                Kind::STRING_SUFFIX => return "seq.suffixof".into(),
                _ => {
                    // fall through to conversion below
                }
            }
        }
        // by default
        Self::smtKindString(k)
    }

    /// Get the string for the sygus grammar of type t, or the empty string
    /// if t is not a sygus datatype.
    pub fn sygusGrammarString(t: &TypeNode) -> std::string::String {
        let mut out = stringstream::new();
        if !t.isNull() && t.isDatatype() && t.getDType().isSygus() {
            let mut types_predecl = stringstream::new();
            let mut types_list = stringstream::new();
            let mut grammarTypes: BTreeSet<TypeNode> = BTreeSet::new();
            let mut typesToPrint: VecDeque<TypeNode> = VecDeque::new();
            grammarTypes.insert(t.clone());
            typesToPrint.push_back(t.clone());
            let nm = t.getNodeManager();
            // for each datatype in grammar
            //   name
            //   sygus type
            //   constructors in order
            while let Some(curr) = typesToPrint.pop_front() {
                // skip builtin fields, which can originate from any-constant constructors
                if !curr.isDatatype() || !curr.getDType().isSygus() {
                    continue;
                }
                let dt = curr.getDType();
                stream!(
                    &mut types_list,
                    '(',
                    dt.getName(),
                    ' ',
                    dt.getSygusType(),
                    " ("
                );
                stream!(
                    &mut types_predecl,
                    '(',
                    dt.getName(),
                    ' ',
                    dt.getSygusType(),
                    ") "
                );
                for i in 0..dt.getNumConstructors() {
                    if i > 0 {
                        stream!(&mut types_list, ' ');
                    }
                    let cons = dt.index(i);
                    if cons.isSygusAnyConstant() {
                        stream!(
                            &mut types_list,
                            "(Constant ",
                            cons.index(0).getRangeType(),
                            ")"
                        );
                    } else {
                        // make a sygus term
                        let mut cchildren: Vec<Node> = Vec::new();
                        cchildren.push(cons.getConstructor());
                        for j in 0..cons.getNumArgs() {
                            let argType = cons.index(j).getRangeType();
                            let mut ss = stringstream::new();
                            stream!(&mut ss, argType);
                            let bv = NodeManager::mkBoundVar(&ss.str(), &argType);
                            cchildren.push(bv);
                            // if fresh type, store it for later processing
                            if grammarTypes.insert(argType.clone()) {
                                typesToPrint.push_back(argType);
                            }
                        }
                        let consToPrint = nm.mkNode(Kind::APPLY_CONSTRUCTOR, &cchildren);
                        // now, print it using the conversion to builtin with external
                        stream!(
                            &mut types_list,
                            crate::theory::datatypes::utils::sygusToBuiltin(
                                &consToPrint,
                                Some(true)
                            )
                        );
                    }
                }
                stream!(&mut types_list, "))");
            }

            stream!(
                &mut out,
                "(",
                types_predecl.str(),
                ")(",
                types_list.str(),
                ')'
            );
        }
        out.str()
    }

    /// Prints the node n, returning true if it was printed entirely, and
    /// false if its children remain to be printed (the operator and a space
    /// have been printed).
    fn toStreamBase(
        &self,
        out: &mut dyn ostream,
        n: &TNode,
        lbind: Option<&LetBinding>,
        toDepth: i32,
    ) -> bool {
        // null
        if n.getKind() == Kind::NULL_EXPR {
            stream!(out, "null");
            return true;
        }

        let nm: Rc<NodeManager> = n.getNodeManager();
        // constant
        if n.getMetaKind() == metakind::CONSTANT {
            match n.getKind() {
                Kind::TYPE_CONSTANT => match *n.getConst::<TypeConstant>() {
                    TypeConstant::BOOLEAN_TYPE => stream!(out, "Bool"),
                    TypeConstant::REAL_TYPE => stream!(out, "Real"),
                    TypeConstant::INTEGER_TYPE => stream!(out, "Int"),
                    TypeConstant::STRING_TYPE => stream!(out, "String"),
                    TypeConstant::REGEXP_TYPE => stream!(out, "RegLan"),
                    _ => {
                        // fall back on whatever operator<< does on underlying
                        // type; we might luck out and be SMT-LIB v2 compliant
                        n.constToStream(out);
                    }
                },
                Kind::ABSTRACT_TYPE => {
                    let atk = n.getConst::<AbstractType>().getKind();
                    stream!(out, "?");
                    // note that the fully abstract type (where atk is
                    // ABSTRACT_TYPE) is printed simply as "?", not, e.g.,
                    // "?Abstract"
                    if atk != Kind::ABSTRACT_TYPE {
                        stream!(out, Self::smtKindString(atk));
                    }
                }
                Kind::APPLY_INDEXED_SYMBOLIC_OP => {
                    let gk = n.getConst::<GenericOp>().getKind();
                    stream!(out, Self::smtKindString(gk));
                }
                Kind::BITVECTOR_TYPE => {
                    stream!(out, "(_ BitVec ", n.getConst::<BitVectorSize>().d_size, ")");
                }
                Kind::CONST_BITVECTOR => {
                    let bv = n.getConst::<BitVector>();
                    if io_utils::getBvPrintConstsAsIndexedSymbols(out) {
                        stream!(out, "(_ bv", bv.getValue(), " ", bv.getSize(), ")");
                    } else {
                        stream!(out, "#b", bv.toString(None));
                    }
                }
                Kind::CONST_BOOLEAN => {
                    // the default would print "1" or "0" for bool, that's
                    // not correct for our purposes
                    stream!(
                        out,
                        if *n.getConst::<bool>() {
                            "true"
                        } else {
                            "false"
                        }
                    );
                }
                Kind::BUILTIN => {
                    let bk = *n.getConst::<Kind>();
                    stream!(out, Self::smtKindString(bk));
                }
                Kind::CONST_RATIONAL => {
                    let r = n.getConst::<Rational>();
                    toStreamRational(out, &r, true);
                }
                Kind::CONST_INTEGER => {
                    let r = n.getConst::<Rational>();
                    toStreamRational(out, &r, false);
                }

                Kind::CONST_STRING => {
                    let s = n.getConst::<String>().toString(None);
                    stream!(out, '"');
                    for c in s.chars() {
                        if c == '"' {
                            stream!(out, "\"\"");
                        } else {
                            stream!(out, c);
                        }
                    }
                    stream!(out, '"');
                }
                Kind::CONST_SEQUENCE => {
                    let empty = n.getConst::<Sequence>().getVec().is_empty();
                    if empty {
                        stream!(out, "(as seq.empty ");
                        self.toStreamType(out, &n.getType(None));
                        stream!(out, ")");
                    } else {
                        // prints as the corresponding concatenation of
                        // seq.unit
                        let cc = utils::mkConcatForConstSequence(&Node::from(n));
                        self.toStream_lbind_depth(out, &cc, lbind, toDepth, None);
                    }
                }

                Kind::STORE_ALL => {
                    let asa: ArrayStoreAll = n.getConst::<ArrayStoreAll>().clone();
                    stream!(out, "((as const ");
                    self.toStreamType(out, asa.getType());
                    stream!(out, ") ");
                    self.toStream_lbind_depth(out, asa.getValue(), lbind, decDepth(toDepth), None);
                    stream!(out, ")");
                }
                Kind::FUNCTION_ARRAY_CONST => {
                    // prints as the equivalent lambda
                    let lam = FunctionConst::toLambda(n);
                    self.toStream_lbind_depth(out, &lam, lbind, toDepth, None);
                }

                Kind::UNINTERPRETED_SORT_VALUE => {
                    let symbol = n.getConst::<UninterpretedSortValue>().getSymbol();
                    stream!(out, "(as ", quoteSymbol(&symbol), " ", n.getType(None), ")");
                }
                Kind::CARDINALITY_CONSTRAINT_OP => {
                    let cc = n.getConst::<CardinalityConstraint>().clone();
                    let tn = cc.getType();
                    stream!(out, "(_ fmf.card ", tn, " ", cc.getUpperBound(), ")");
                }
                Kind::COMBINED_CARDINALITY_CONSTRAINT_OP => {
                    let cc = n.getConst::<CombinedCardinalityConstraint>();
                    stream!(out, "(_ fmf.combined_card ", cc.getUpperBound(), ")");
                }
                Kind::DIVISIBLE_OP => {
                    stream!(out, "(_ divisible ", n.getConst::<Divisible>().k, ")");
                }
                Kind::SET_EMPTY => {
                    let tn = n.getConst::<EmptySet>().getType().clone();
                    stream!(out, "(as set.empty ");
                    self.toStreamType(out, &tn);
                    stream!(out, ")");
                }

                Kind::BITVECTOR_EXTRACT_OP => {
                    let p = n.getConst::<BitVectorExtract>();
                    stream!(out, "(_ extract ", p.d_high, ' ', p.d_low, ")");
                }
                Kind::BITVECTOR_REPEAT_OP => {
                    stream!(
                        out,
                        "(_ repeat ",
                        n.getConst::<BitVectorRepeat>().d_repeatAmount,
                        ")"
                    );
                }
                Kind::BITVECTOR_ZERO_EXTEND_OP => {
                    stream!(
                        out,
                        "(_ zero_extend ",
                        n.getConst::<BitVectorZeroExtend>().d_zeroExtendAmount,
                        ")"
                    );
                }
                Kind::BITVECTOR_SIGN_EXTEND_OP => {
                    stream!(
                        out,
                        "(_ sign_extend ",
                        n.getConst::<BitVectorSignExtend>().d_signExtendAmount,
                        ")"
                    );
                }
                Kind::BITVECTOR_ROTATE_LEFT_OP => {
                    stream!(
                        out,
                        "(_ rotate_left ",
                        n.getConst::<BitVectorRotateLeft>().d_rotateLeftAmount,
                        ")"
                    );
                }
                Kind::BITVECTOR_ROTATE_RIGHT_OP => {
                    stream!(
                        out,
                        "(_ rotate_right ",
                        n.getConst::<BitVectorRotateRight>().d_rotateRightAmount,
                        ")"
                    );
                }
                Kind::INT_TO_BITVECTOR_OP => {
                    stream!(
                        out,
                        "(_ int_to_bv ",
                        n.getConst::<IntToBitVector>().d_size,
                        ")"
                    );
                }
                Kind::REGEXP_REPEAT_OP => {
                    stream!(
                        out,
                        "(_ re.^ ",
                        n.getConst::<RegExpRepeat>().d_repeatAmount,
                        ")"
                    );
                }
                Kind::REGEXP_LOOP_OP => {
                    let l = n.getConst::<RegExpLoop>();
                    stream!(out, "(_ re.loop ", l.d_loopMinOcc, " ", l.d_loopMaxOcc, ")");
                }
                Kind::TUPLE_PROJECT_OP => {
                    let op: ProjectOp = n.getConst::<ProjectOp>().clone();
                    let indices = op.getIndices();
                    let k = NodeManager::operatorToKind(n);
                    if indices.is_empty() {
                        stream!(out, Self::smtKindString(k));
                    } else {
                        stream!(out, "(_ ", Self::smtKindString(k));
                        for i in indices {
                            stream!(out, " ", i);
                        }
                        stream!(out, ")");
                    }
                }
                _ => {
                    // fall back on whatever operator<< does on underlying
                    // type; we might luck out and be SMT-LIB v2 compliant
                    n.constToStream(out);
                }
            }

            return true;
        }

        let k = n.getKind();
        if k == Kind::DATATYPE_TYPE || k == Kind::TUPLE_TYPE {
            let dt = n.getNodeManager().getDTypeFor_node(n);
            if dt.isTuple() {
                let nargs = dt.index(0).getNumArgs();
                if nargs == 0 {
                    stream!(out, "UnitTuple");
                } else {
                    stream!(out, "(Tuple");
                    for i in 0..nargs {
                        stream!(out, " ");
                        self.toStreamType(out, &dt.index(0).index(i).getRangeType());
                    }
                    stream!(out, ")");
                }
                return true;
            }
            stream!(out, quoteSymbol(&dt.getName()));
            return true;
        } else if k == Kind::APPLY_TYPE_ASCRIPTION {
            let typeAsc = n.getOperator().getConst::<AscriptionType>().getType();
            // use type ascription
            stream!(out, "(as ");
            self.toStream_lbind_depth(out, &n[0], lbind, decDepth(toDepth), None);
            stream!(out, " ", typeAsc, ")");
            return true;
        } else if n.isVar() {
            let mut printed = false;
            if k == Kind::SKOLEM {
                let sm = nm.getSkolemManager();
                let mut id = SkolemId::INTERNAL;
                let mut cacheVal = Node::null();
                if SkolemManager::isSkolemFunction_id(n, &mut id, &mut cacheVal) {
                    if id == SkolemId::INTERNAL {
                        if sm.isAbstractValue(n) {
                            // abstract value
                            let s = n.getName();
                            stream!(out, "(as ", quoteSymbol(&s), " ", n.getType(None), ")");
                            printed = true;
                        }
                    } else if io_utils::getPrintSkolemDefinitions(out) {
                        self.toStreamSkolem(
                            out, &cacheVal, id, /*isApplied=*/ false, toDepth, lbind,
                        );
                        printed = true;
                    }
                }
            }
            if !printed {
                // variable
                if n.hasName() {
                    let s = n.getName();
                    if k == Kind::RAW_SYMBOL || k == Kind::RAW_SYMBOL_TYPE {
                        // raw symbols are never quoted
                        stream!(out, s);
                    } else {
                        stream!(out, quoteSymbol(&s));
                    }
                } else {
                    if k == Kind::VARIABLE {
                        stream!(out, "var_");
                    } else {
                        stream!(out, k, '_');
                    }
                    stream!(out, n.getId());
                }
            }
            return true;
        } else if k == Kind::APPLY_UF {
            if !n.getOperator().isVar() {
                // Must print as HO apply instead. This ensures un-beta-reduced
                // function applications can be reparsed.
                let hoa = TheoryUfRewriter::getHoApplyForApplyUf(n);
                self.toStream_lbind_depth(out, &hoa, lbind, toDepth, None);
                return true;
            } else if n.getOperator().getKind() == Kind::SKOLEM {
                let mut id = SkolemId::INTERNAL;
                let mut cacheVal = Node::null();
                if SkolemManager::isSkolemFunction_id(&n.getOperator(), &mut id, &mut cacheVal)
                    && io_utils::getPrintSkolemDefinitions(out)
                {
                    if n.getNumChildren() != 0 {
                        stream!(out, '(');
                    }
                    self.toStreamSkolem(
                        out, &cacheVal, id, /*isApplied=*/ true, toDepth, lbind,
                    );
                    return false;
                }
            }
        } else if k == Kind::CONSTRUCTOR_TYPE {
            let range = Node::from(&n[n.getNumChildren() - 1]);
            self.toStream_lbind_depth(out, &range, lbind, toDepth, None);
            return true;
        } else if k == Kind::HO_APPLY && io_utils::getFlattenHOChains(out) {
            stream!(out, "(");
            // collapse "@" chains, i.e.
            //
            // ((a b) c) --> (a b c)
            //
            // (((a b) ((c d) e)) f) --> (a b (c d e) f)
            {
                let mut head = Node::from(n);
                let mut args: Vec<Node> = Vec::new();
                while head.getKind() == Kind::HO_APPLY {
                    args.insert(0, Node::from(&head[1]));
                    head = Node::from(&head[0]);
                }
                self.toStream_lbind_depth(out, &head, lbind, toDepth, None);
                for a in &args {
                    stream!(out, " ");
                    self.toStream_lbind_depth(out, a, lbind, toDepth, None);
                }
                stream!(out, ")");
            }
            return true;
        } else if k == Kind::BOUND_VAR_LIST {
            stream!(out, '(');
            let nchild = n.getNumChildren();
            for (i, v) in n.begin().enumerate() {
                stream!(out, '(');
                self.toStream_lbind_depth(out, v, None, decDepth(toDepth), None);
                stream!(out, ' ', v.getType(None), ')');
                if i + 1 != nchild {
                    stream!(out, ' ');
                }
            }
            stream!(out, ')');
            return true;
        } else if k == Kind::FORALL || k == Kind::EXISTS || k == Kind::LAMBDA || k == Kind::WITNESS
        {
            // eikon: at the depth limit a binder's children are elided, as any
            // other term's are: `(forall (...))`. cvc5 prints the body at
            // depth -1 here, which is no limit (docs/cvc5-changes.md, "A binder
            // at the depth limit is printed in full").
            if toDepth == 0 {
                stream!(out, '(', Self::smtKindString(k), " (...))");
                return true;
            }
            stream!(out, '(', Self::smtKindString(k), " ");
            // do not letify the bound variable list
            self.toStream_lbind_depth(out, &n[0], None, toDepth, None);
            stream!(out, " ");
            let mut needsPrintAnnot = false;
            let dag = io_utils::getDagThresh(out) as usize;
            let newDepth = decDepth(toDepth);
            let mut annot = stringstream::new();
            if n.getNumChildren() == 3 {
                for nc in &n[2] {
                    let nck = nc.getKind();
                    if nck == Kind::INST_PATTERN {
                        needsPrintAnnot = true;
                        stream!(&mut annot, " :pattern (");
                        for (i, nci) in nc.begin().enumerate() {
                            if i > 0 {
                                stream!(&mut annot, " ");
                            }
                            self.toStream_depth_dag(&mut annot, nci, newDepth, dag);
                        }
                        stream!(&mut annot, ")");
                    } else if nck == Kind::INST_NO_PATTERN {
                        needsPrintAnnot = true;
                        stream!(&mut annot, " :no-pattern ");
                        self.toStream_depth_dag(&mut annot, &nc[0], newDepth, dag);
                    } else if nck == Kind::INST_POOL
                        || nck == Kind::INST_ADD_TO_POOL
                        || nck == Kind::SKOLEM_ADD_TO_POOL
                    {
                        needsPrintAnnot = true;
                        match nck {
                            Kind::INST_POOL => stream!(&mut annot, " :pool"),
                            Kind::INST_ADD_TO_POOL => stream!(&mut annot, " :inst-add-to-pool"),
                            Kind::SKOLEM_ADD_TO_POOL => {
                                stream!(&mut annot, " :skolem-add-to-pool")
                            }
                            _ => {}
                        }
                        stream!(&mut annot, " (");
                        for (i, nci) in nc.begin().enumerate() {
                            if i > 0 {
                                stream!(&mut annot, " ");
                            }
                            self.toStream_depth_dag(&mut annot, nci, newDepth, dag);
                        }
                        stream!(&mut annot, ")");
                    } else if nck == Kind::INST_ATTRIBUTE {
                        // notice that INST_ATTRIBUTES either have an
                        // "internal" form, where the argument is a variable
                        // with an internal attribute set on it, or an
                        // "external" form where it is of the form
                        // (INST_ATTRIBUTE "keyword" [nodeValues]). We print
                        // the latter here only.
                        if nc[0].getKind() == Kind::CONST_STRING {
                            needsPrintAnnot = true;
                            // print out as string to avoid quotes
                            let keyword = nc[0].getConst::<String>().toString(None);
                            stream!(&mut annot, " :", keyword);
                            for j in 1..nc.getNumChildren() {
                                stream!(&mut annot, " ");
                                self.toStream_depth_dag(&mut annot, &nc[j], newDepth, dag);
                            }
                        }
                    }
                }
            }
            // Use a fresh let binder, since using existing let symbols may
            // violate scoping issues for let-bound variables, see explanation
            // in let_binding.h.
            if needsPrintAnnot {
                stream!(out, "(! ");
                stream!(&mut annot, ")");
            }
            self.toStream_depth_dag(out, &n[1], newDepth, dag);
            stream!(out, annot.str(), ")");
            return true;
        }

        let mut stillNeedToPrintParams = true;
        let mut printed = true;
        // operator
        if n.getNumChildren() != 0 {
            stream!(out, '(');
        }
        match k {
            Kind::BITVECTOR_BIT => {
                let bitIndex = n.getOperator().getConst::<BitVectorBit>().d_bitIndex;
                stream!(out, "(_ @bit ", bitIndex, ")");
                stillNeedToPrintParams = false;
            }
            Kind::APPLY_CONSTRUCTOR => {
                let dt = DType::datatypeOf(&n.getOperator());
                if dt.isTuple() {
                    stillNeedToPrintParams = false;
                    if dt.index(0).getNumArgs() == 0 {
                        stream!(out, "tuple.unit");
                    } else {
                        stream!(out, "tuple");
                    }
                }
            }
            Kind::APPLY_SELECTOR => {
                let op = n.getOperator();
                let dt = DType::datatypeOf(&op);
                if dt.isTuple() {
                    stillNeedToPrintParams = false;
                    // eikon: the index of the selector in the tuple's
                    // constructor, which a shared selector has too. cvc5
                    // prints DType::indexOf(op), which a shared selector does
                    // not have (docs/cvc5-changes.md, "A shared selector of a
                    // tuple prints as that of its first component").
                    let index = dt.index(0).getSelectorIndexInternal(&op);
                    stream!(out, "(_ tuple.select ", index, ")");
                }
            }
            Kind::APPLY_TESTER => {
                let op = n.getOperator();
                let cindex = DType::indexOf(&op);
                let dt = DType::datatypeOf(&op);
                stillNeedToPrintParams = false;
                stream!(out, "(_ is ");
                let cons = dt.index(cindex).getConstructor();
                self.toStream_lbind_depth(out, &cons, lbind, decDepth(toDepth), None);
                stream!(out, ")");
            }
            Kind::APPLY_UPDATER => {
                stillNeedToPrintParams = false;
                let op = n.getOperator();
                let index = DType::indexOf(&op);
                let dt = DType::datatypeOf(&op);
                let cindex = DType::cindexOf(&op);
                if dt.isTuple() {
                    stream!(out, "(_ tuple.update ", index, ")");
                } else {
                    stream!(out, "(_ update ");
                    let sel = dt.index(cindex).index(index).getSelector();
                    self.toStream_lbind_depth(out, &sel, lbind, decDepth(toDepth), None);
                    stream!(out, ")");
                }
            }
            // kinds that don't print their operator
            Kind::SEXPR
            | Kind::INSTANTIATED_SORT_TYPE
            | Kind::PARAMETRIC_DATATYPE
            | Kind::INST_PATTERN
            | Kind::INST_NO_PATTERN
            | Kind::INST_PATTERN_LIST => printed = false,
            Kind::STRING_CONCAT
            | Kind::STRING_LENGTH
            | Kind::STRING_SUBSTR
            | Kind::STRING_UPDATE
            | Kind::STRING_CHARAT
            | Kind::STRING_CONTAINS
            | Kind::STRING_INDEXOF
            | Kind::STRING_REPLACE
            | Kind::STRING_REPLACE_ALL
            | Kind::STRING_REV
            | Kind::STRING_PREFIX
            | Kind::STRING_SUFFIX => {
                // maybe print seq. instead of str.
                stream!(out, Self::smtKindStringOf(n));
            }
            _ => {
                // by default, print the kind using the smtKindString utility
                if n.getMetaKind() != metakind::PARAMETERIZED {
                    stream!(out, Self::smtKindString(k));
                }
            }
        }
        if n.getMetaKind() == metakind::PARAMETERIZED && stillNeedToPrintParams {
            if toDepth != 0 {
                self.toStream_lbind_depth(out, &n.getOperator(), lbind, decDepth(toDepth), None);
            } else {
                stream!(out, "(...)");
            }
        }
        // finished if we have no children
        if n.getNumChildren() == 0 {
            return true;
        }
        if printed {
            // if printed anything, now add a space
            stream!(out, ' ');
        }
        false
    }

    /// `void toStream(std::ostream& out, TNode n, const LetBinding* lbind,
    /// int toDepth, bool lbindTop = true) const`: the main printing loop.
    fn toStream_lbind_depth(
        &self,
        out: &mut dyn ostream,
        n: &TNode,
        lbind: Option<&LetBinding>,
        toDepth: i32,
        lbindTop: Option<bool>,
    ) {
        let mut lbindTop = lbindTop.unwrap_or(true);
        let mut visit: Vec<(TNode, usize, i32)> = Vec::new();
        visit.push((n.clone(), 0, toDepth));
        // eikon: cvc5's do-while; the stack is not empty at the start.
        while let Some(back) = visit.last_mut() {
            let cur = back.0.clone();
            let curChild = back.1;
            let cdepth = back.2;
            if curChild == 0 {
                if let Some(lb) = lbind {
                    if lbindTop {
                        // see if its letified
                        let lid = lb.getId(&Node::from(&cur));
                        if lid != 0 {
                            stream!(out, lb.getPrefix(), lid);
                            visit.pop();
                            continue;
                        }
                    } else {
                        lbindTop = true;
                    }
                }
                // print the operator
                // if printed as standalone, we are done
                if self.toStreamBase(out, &cur, lbind, cdepth) {
                    visit.pop();
                    continue;
                } else if cdepth == 0 {
                    visit.pop();
                    stream!(out, "(...)");
                    if cur.getNumChildren() > 0 {
                        stream!(out, ')');
                    }
                    continue;
                }
            }
            if curChild < cur.getNumChildren() {
                if let Some(back) = visit.last_mut() {
                    back.1 += 1;
                }
                // toStreamBase akready adds space, skip adding space before
                // first child
                if curChild > 0 {
                    stream!(out, ' ');
                }
                visit.push((cur[curChild].clone(), 0, decDepth(cdepth)));
            } else {
                Assert!(cur.getNumChildren() > 0);
                stream!(out, ')');
                visit.pop();
            }
        }
    }

    /// Prints the vector as a sorted variable list
    fn toStreamSortedVarList(&self, out: &mut dyn ostream, vars: &[Node]) {
        stream!(out, "(");
        let nvars = vars.len();
        for (i, v) in vars.iter().enumerate() {
            stream!(out, "(", v, " ", v.getType(None), ")");
            if i + 1 < nvars {
                stream!(out, " ");
            }
        }
        stream!(out, ")");
    }

    /// Prints a type as part of e.g. a declare-fun command. This prints
    /// `(T1 ... Tn) T` if the type is a function type with argument types
    /// T1 ... Tn and range T, or `() T` otherwise.
    fn toStreamDeclareType(&self, out: &mut dyn ostream, argTypes: &[TypeNode], tn: &TypeNode) {
        stream!(out, "(");
        if let Some((last, init)) = argTypes.split_last() {
            for a in init {
                stream!(out, a, " ");
            }
            stream!(out, last);
        }
        stream!(out, ") ", tn);
    }

    /// To stream type node, which ensures tn is printed in smt2 format
    fn toStreamType(&self, out: &mut dyn ostream, tn: &TypeNode) {
        // we currently must call TypeNode::toStream here.
        tn.toStream(out);
    }

    /// To stream datatype
    fn toStream_dtype(&self, out: &mut dyn ostream, dt: &DType) {
        for i in 0..dt.getNumConstructors() {
            let cons = dt.index(i);
            if i != 0 {
                stream!(out, " ");
            }
            stream!(out, "(", quoteSymbol(cons.getName()));
            for j in 0..cons.getNumArgs() {
                let arg = cons.index(j);
                stream!(out, " (", arg.getSelector(), " ", arg.getRangeType(), ")");
            }
            stream!(out, ")");
        }
    }
}

impl Printer for Smt2Printer {
    fn toStream_lbind(
        &self,
        out: &mut dyn ostream,
        n: &TNode,
        lbind: Option<&LetBinding>,
        lbindTop: bool,
    ) {
        let toDepth = io_utils::getNodeDepth(out) as i32;
        self.toStream_lbind_depth(out, n, lbind, toDepth, Some(lbindTop));
    }

    fn toStream(&self, out: &mut dyn ostream, n: &TNode) {
        let dag = io_utils::getDagThresh(out) as usize;
        let toDepth = io_utils::getNodeDepth(out) as i32;
        self.toStream_depth_dag(out, n, toDepth, dag);
    }

    fn toStream_kind(&self, out: &mut dyn ostream, k: Kind) {
        stream!(out, Self::smtKindString(k));
    }

    fn toStream_core(&self, out: &mut dyn ostream, core: &UnsatCore) {
        stream!(out, "(", endl);
        if core.useNames() {
            // use the names
            let cnames = core.getCoreNames();
            for cn in cnames {
                stream!(out, quoteSymbol(cn), endl);
            }
        } else {
            // otherwise, use the formulas
            for i in core.iter() {
                stream!(out, i, endl);
            }
        }
        stream!(out, ")", endl);
    } /* Smt2Printer::toStream(UnsatCore, map<Expr, string>) */

    fn toStream_model(&self, out: &mut dyn ostream, m: &Model) {
        // print the model
        stream!(out, "(", endl);
        // don't need to print approximations since they are built into choice
        // functions in the values of variables.
        Printer_toStream_model(self, out, m);
        stream!(out, ")", endl);
    }

    fn toStreamModelSort(&self, out: &mut dyn ostream, tn: &TypeNode, elements: &[Node]) {
        if !tn.isUninterpretedSort() {
            stream!(
                out,
                "ERROR: don't know how to print non uninterpreted sort in model: ",
                tn,
                endl
            );
            return;
        }
        let modelUninterpPrint = io_utils::getModelUninterpPrint(out);
        if modelUninterpPrint == ModelUninterpPrintMode::Datatype {
            stream!(out, "(declare-datatype ", tn, " (");
            for (i, trn) in elements.iter().enumerate() {
                if i > 0 {
                    stream!(out, " ");
                }
                Assert!(trn.getKind() == Kind::UNINTERPRETED_SORT_VALUE);
                // prints as raw symbol
                let symbol = trn.getConst::<UninterpretedSortValue>().getSymbol();
                stream!(out, "(", quoteSymbol(&symbol), ")");
            }
            stream!(out, "))", endl);
            return;
        }
        // print the cardinality
        stream!(out, "; cardinality of ", tn, " is ", elements.len(), endl);
        if modelUninterpPrint == ModelUninterpPrintMode::DeclSortAndFun {
            self.toStreamCmdDeclareType_type(out, tn);
            stream!(out, endl);
        }
        // print the representatives
        for trn in elements {
            if modelUninterpPrint == ModelUninterpPrintMode::DeclSortAndFun
                || modelUninterpPrint == ModelUninterpPrintMode::DeclFun
            {
                stream!(out, "(declare-fun ");
                if trn.getKind() == Kind::UNINTERPRETED_SORT_VALUE {
                    // prints as raw symbol
                    let symbol = trn.getConst::<UninterpretedSortValue>().getSymbol();
                    stream!(out, quoteSymbol(&symbol));
                } else {
                    DebugUnhandled!("model domain element is not an uninterpreted sort value");
                    stream!(out, trn);
                }
                stream!(out, " () ", tn, ")", endl);
            } else {
                stream!(out, "; rep: ", trn, endl);
            }
        }
    }

    fn toStreamModelTerm(&self, out: &mut dyn ostream, n: &Node, value: &Node) {
        if value.getKind() == Kind::LAMBDA {
            let rangeType = n.getType(None).getRangeType();
            stream!(out, "(define-fun ", n, " ", value[0], " ", rangeType, " ");
            self.toStream(out, &value[1]);
            stream!(out, ")", endl);
        } else {
            stream!(out, "(define-fun ", n, " () ", n.getType(None), " ");
            self.toStream(out, value);
            stream!(out, ")", endl);
        }
    }

    fn toStreamCmdSuccess(&self, out: &mut dyn ostream) {
        stream!(out, "success", endl);
    }

    fn toStreamCmdInterrupted(&self, out: &mut dyn ostream) {
        stream!(out, "interrupted", endl);
    }

    /// eikon: not `CVC5_COMPETITION_MODE`, which the safe build does not
    /// define.
    fn toStreamCmdUnsupported(&self, out: &mut dyn ostream) {
        stream!(out, "unsupported", endl);
    }

    fn toStreamCmdFailure(&self, out: &mut dyn ostream, message: &str) {
        errorToStream(out, message);
    }

    fn toStreamCmdRecoverableFailure(&self, out: &mut dyn ostream, message: &str) {
        errorToStream(out, message);
    }

    fn toStreamCmdAssert(&self, out: &mut dyn ostream, n: &Node) {
        stream!(out, "(assert ", n, ')');
    }

    fn toStreamCmdPush(&self, out: &mut dyn ostream, nscopes: u32) {
        stream!(out, "(push ", nscopes, ")");
    }

    fn toStreamCmdPop(&self, out: &mut dyn ostream, nscopes: u32) {
        stream!(out, "(pop ", nscopes, ")");
    }

    fn toStreamCmdCheckSat(&self, out: &mut dyn ostream) {
        stream!(out, "(check-sat)");
    }

    fn toStreamCmdCheckSatAssuming(&self, out: &mut dyn ostream, nodes: &[Node]) {
        stream!(out, "(check-sat-assuming ( ");
        for n in nodes {
            stream!(out, n, " ");
        }
        stream!(out, "))");
    }

    fn toStreamCmdQuery(&self, out: &mut dyn ostream, n: &Node) {
        if !n.isNull() {
            self.toStreamCmdCheckSatAssuming(out, std::slice::from_ref(n));
        } else {
            self.toStreamCmdCheckSat(out);
        }
    }

    fn toStreamCmdReset(&self, out: &mut dyn ostream) {
        stream!(out, "(reset)");
    }

    fn toStreamCmdResetAssertions(&self, out: &mut dyn ostream) {
        stream!(out, "(reset-assertions)");
    }

    fn toStreamCmdQuit(&self, out: &mut dyn ostream) {
        stream!(out, "(exit)");
    }

    fn toStreamCmdDeclareFunction(
        &self,
        out: &mut dyn ostream,
        id: &str,
        argTypes: &[TypeNode],
        r#type: &TypeNode,
    ) {
        if self.d_variant == Variant::eo_variant {
            stream!(out, "(declare-const ", quoteSymbol(id));
            if !argTypes.is_empty() {
                stream!(out, " (->");
                for tn in argTypes {
                    stream!(out, " ", tn);
                }
            }
            stream!(out, " ", r#type);
            if !argTypes.is_empty() {
                stream!(out, ')');
            }
            stream!(out, ')');
            return;
        }
        stream!(out, "(declare-fun ", quoteSymbol(id), " ");
        self.toStreamDeclareType(out, argTypes, r#type);
        stream!(out, ')');
    }

    fn toStreamCmdDefineFunction(
        &self,
        out: &mut dyn ostream,
        id: &str,
        formals: &[Node],
        range: &TypeNode,
        formula: &Node,
    ) {
        if self.d_variant == Variant::eo_variant {
            stream!(out, "(define ", quoteSymbol(id), " ");
            self.toStreamSortedVarList(out, formals);
            stream!(out, " ", formula, ')');
            return;
        }
        stream!(out, "(define-fun ", quoteSymbol(id), " ");
        self.toStreamSortedVarList(out, formals);
        stream!(out, " ", range, ' ', formula, ')');
    }

    fn toStreamCmdDeclareType(&self, out: &mut dyn ostream, id: &str, arity: usize) {
        stream!(out, "(declare-sort ", quoteSymbol(id), " ", arity, ")");
    }

    fn toStreamCmdDefineType(
        &self,
        out: &mut dyn ostream,
        id: &str,
        params: &[TypeNode],
        t: &TypeNode,
    ) {
        stream!(out, "(define-sort ", quoteSymbol(id), " (");
        if let Some((last, init)) = params.split_last() {
            for p in init {
                stream!(out, p, " ");
            }
            stream!(out, last);
        }
        stream!(out, ") ", t, ")");
    }

    fn toStreamCmdSimplify(&self, out: &mut dyn ostream, n: &Node) {
        stream!(out, "(simplify ", n, ')');
    }

    fn toStreamCmdGetValue(&self, out: &mut dyn ostream, nodes: &[Node]) {
        stream!(out, "(get-value ( ");
        for n in nodes {
            stream!(out, n, " ");
        }
        stream!(out, "))");
    }

    fn toStreamCmdGetModelDomainElements(&self, out: &mut dyn ostream, r#type: &TypeNode) {
        stream!(out, "(get-model-domain-elements ", r#type, ")");
    }

    fn toStreamCmdGetModel(&self, out: &mut dyn ostream) {
        stream!(out, "(get-model)");
    }

    fn toStreamCmdBlockModel(&self, out: &mut dyn ostream, mode: modes::BlockModelsMode) {
        stream!(out, "(block-model :");
        match mode {
            modes::BlockModelsMode::LITERALS => stream!(out, "literals"),
            modes::BlockModelsMode::VALUES => stream!(out, "values"),
        }
        stream!(out, ")");
    }

    fn toStreamCmdBlockModelValues(&self, out: &mut dyn ostream, nodes: &[Node]) {
        stream!(out, "(block-model-values (");
        for (i, n) in nodes.iter().enumerate() {
            if i != 0 {
                stream!(out, ' ');
            }
            stream!(out, n);
        }
        stream!(out, "))");
    }

    fn toStreamCmdGetAssignment(&self, out: &mut dyn ostream) {
        stream!(out, "(get-assignment)");
    }

    fn toStreamCmdGetAssertions(&self, out: &mut dyn ostream) {
        stream!(out, "(get-assertions)");
    }

    fn toStreamCmdGetProof(&self, out: &mut dyn ostream, c: modes::ProofComponent) {
        stream!(out, "(get-proof");
        if c != modes::ProofComponent::FULL {
            stream!(out, " :", c);
        }
        stream!(out, ")");
    }

    fn toStreamCmdGetUnsatAssumptions(&self, out: &mut dyn ostream) {
        stream!(out, "(get-unsat-assumptions)");
    }

    fn toStreamCmdGetUnsatCore(&self, out: &mut dyn ostream) {
        stream!(out, "(get-unsat-core)");
    }

    fn toStreamCmdGetDifficulty(&self, out: &mut dyn ostream) {
        stream!(out, "(get-difficulty)");
    }

    fn toStreamCmdGetTimeoutCore(&self, out: &mut dyn ostream) {
        stream!(out, "(get-timeout-core)");
    }

    fn toStreamCmdGetTimeoutCoreAssuming(&self, out: &mut dyn ostream, assumptions: &[Node]) {
        stream!(out, "(get-timeout-core-assuming (");
        let mut firstTime = true;
        for a in assumptions {
            if firstTime {
                firstTime = false;
            } else {
                stream!(out, " ");
            }
            stream!(out, a);
        }
        stream!(out, "))");
    }

    fn toStreamCmdGetLearnedLiterals(&self, out: &mut dyn ostream, t: modes::LearnedLitType) {
        stream!(out, "(get-learned-literals");
        if t != modes::LearnedLitType::INPUT {
            stream!(out, " :", t);
        }
        stream!(out, ")");
    }

    fn toStreamCmdSetBenchmarkLogic(&self, out: &mut dyn ostream, logic: &str) {
        stream!(out, "(set-logic ", logic, ')');
    }

    fn toStreamCmdSetInfo(&self, out: &mut dyn ostream, flag: &str, value: &str) {
        stream!(out, "(set-info :", flag);
        if !value.is_empty() {
            stream!(out, " ", value);
        }
        stream!(out, ")");
    }

    fn toStreamCmdGetInfo(&self, out: &mut dyn ostream, flag: &str) {
        stream!(out, "(get-info :", flag, ')');
    }

    fn toStreamCmdSetOption(&self, out: &mut dyn ostream, flag: &str, value: &str) {
        stream!(out, "(set-option :", flag);
        // special cases: output channels require surrounding quotes in smt2
        // format
        if flag == "diagnostic-output-channel" || flag == "regular-output-channel" || flag == "in" {
            stream!(out, " \"", value, "\"");
        } else if !value.is_empty() {
            stream!(out, ' ', value);
        }
        stream!(out, ')');
    }

    fn toStreamCmdGetOption(&self, out: &mut dyn ostream, flag: &str) {
        stream!(out, "(get-option :", flag, ')');
    }

    /// eikon: not the prefix `co` of `declare-codatatypes`, as safe mode
    /// excludes codatatypes (expr/dtype.rs).
    fn toStreamCmdDatatypeDeclaration(&self, out: &mut dyn ostream, datatypes: &[TypeNode]) {
        Assert!(!datatypes.is_empty());
        Assert!(datatypes[0].isDatatype());
        let d0 = datatypes[0].getDType();
        if d0.isTuple() {
            // not necessary to print tuples
            Assert!(datatypes.len() == 1);
            return;
        }
        stream!(out, "(declare-");
        stream!(out, "datatypes");
        stream!(out, " (");
        for t in datatypes {
            Assert!(t.isDatatype());
            let d = t.getDType();
            stream!(out, "(", quoteSymbol(&d.getName()));
            stream!(out, " ", d.getNumParameters(), ")");
        }
        stream!(out, ") (");
        for t in datatypes {
            Assert!(t.isDatatype());
            let d = t.getDType();
            if d.isParametric() {
                stream!(out, "(par (");
                for p in 0..d.getNumParameters() {
                    stream!(out, if p > 0 { " " } else { "" }, d.getParameter(p));
                }
                stream!(out, ")");
            }
            stream!(out, "(");
            self.toStream_dtype(out, &d);
            stream!(out, ")");
            if d.isParametric() {
                stream!(out, ")");
            }
        }
        stream!(out, ")");
        stream!(out, ")");
    }

    fn toStreamCmdEmpty(&self, _out: &mut dyn ostream, _name: &str) {}

    fn toStreamCmdEcho(&self, out: &mut dyn ostream, output: &str) {
        stream!(out, "(echo ", quoteString(output), ')');
    }

    fn toStreamCmdSynthFun(
        &self,
        out: &mut dyn ostream,
        id: &str,
        vars: &[Node],
        rangeType: &TypeNode,
        sygusType: &TypeNode,
    ) {
        stream!(out, "(synth-fun ", quoteSymbol(id), ' ');
        // print variable list
        self.toStreamSortedVarList(out, vars);
        // print return type
        stream!(out, ' ', rangeType);
        // print grammar, if any
        if !sygusType.isNull() {
            stream!(out, Self::sygusGrammarString(sygusType));
        }
        stream!(out, ')');
    }

    fn toStreamCmdDeclareVar(&self, out: &mut dyn ostream, id: &str, r#type: &TypeNode) {
        stream!(out, "(declare-var ", quoteSymbol(id), ' ', r#type, ')');
    }

    fn toStreamCmdConstraint(&self, out: &mut dyn ostream, n: &Node) {
        stream!(out, "(constraint ", n, ')');
    }

    fn toStreamCmdAssume(&self, out: &mut dyn ostream, n: &Node) {
        stream!(out, "(assume ", n, ')');
    }

    fn toStreamCmdInvConstraint(
        &self,
        out: &mut dyn ostream,
        inv: &Node,
        pre: &Node,
        trans: &Node,
        post: &Node,
    ) {
        stream!(
            out,
            "(inv-constraint ",
            inv,
            ' ',
            pre,
            ' ',
            trans,
            ' ',
            post,
            ')'
        );
    }

    fn toStreamCmdCheckSynth(&self, out: &mut dyn ostream) {
        stream!(out, "(check-synth)");
    }

    fn toStreamCmdCheckSynthNext(&self, out: &mut dyn ostream) {
        stream!(out, "(check-synth-next)");
    }

    fn toStreamCmdFindSynth(
        &self,
        out: &mut dyn ostream,
        fst: modes::FindSynthTarget,
        sygusType: &TypeNode,
    ) {
        stream!(out, "(find-synth :", fst);
        // print grammar, if any
        if !sygusType.isNull() {
            stream!(out, " ", Self::sygusGrammarString(sygusType));
        }
        stream!(out, ")");
    }

    fn toStreamCmdFindSynthNext(&self, out: &mut dyn ostream) {
        stream!(out, "(find-synth-next)");
    }

    fn toStreamCmdGetInterpol(
        &self,
        out: &mut dyn ostream,
        name: &str,
        conj: &Node,
        sygusType: &TypeNode,
    ) {
        stream!(out, "(get-interpolant ", quoteSymbol(name), ' ', conj);
        if !sygusType.isNull() {
            stream!(out, ' ', Self::sygusGrammarString(sygusType));
        }
        stream!(out, ')');
    }

    fn toStreamCmdGetInterpolNext(&self, out: &mut dyn ostream) {
        stream!(out, "(get-interpolant-next)");
    }

    fn toStreamCmdGetAbduct(
        &self,
        out: &mut dyn ostream,
        name: &str,
        conj: &Node,
        sygusType: &TypeNode,
    ) {
        stream!(out, "(get-abduct ");
        stream!(out, name, ' ');
        stream!(out, conj, ' ');
        // print grammar, if any
        if !sygusType.isNull() {
            stream!(out, Self::sygusGrammarString(sygusType));
        }
        stream!(out, ')');
    }

    fn toStreamCmdGetAbductNext(&self, out: &mut dyn ostream) {
        stream!(out, "(get-abduct-next)");
    }

    fn toStreamCmdGetQuantifierElimination(&self, out: &mut dyn ostream, n: &Node, doFull: bool) {
        stream!(
            out,
            '(',
            if doFull { "get-qe" } else { "get-qe-disjunct" },
            ' ',
            n,
            ')'
        );
    }
}
