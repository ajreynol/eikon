//! eikon only: the print channel that gives a CPC proof to pathos's verified
//! checker, the crate pathos-compiled-checker, as terms of the checker's
//! store rather than as text (docs/porting.md, "The rule for `unsat`").
//!
//! The `EoPrinter` drives this channel as it drives the text channel
//! (`EoPrintChannelOut`), so the checker is given the assumptions and the
//! steps that the text has, with the same rules, premises and arguments.
//! What this file decides is how a term becomes a term of the store, and
//! that is trusted: pathos's theorem says that the assumptions it is given
//! are unsatisfiable, and they are the input only if each term here means
//! what the term printed for it means. So each term becomes what pathos's
//! front end makes of the text that the SMT-LIB printer (its Eunoia
//! variant) writes for it, read against the CPC signature
//! (deps/pathos/generated/cpc-checker/Cpc.cached.eo, the attributes in
//! pathos-check's `mk_apply_attr`) and handed to the checker as pathos's own
//! adapter hands it (deps/pathos/crates/pathos/src/adapter.rs):
//!
//! - `true`, `false`, an integer, a rational and a string are literals: the
//!   printer writes an integer as a numeral (`-4` when negative) and a real
//!   constant as a rational (`n/d`, `1/1` when integral), which the front
//!   end reads as literals, the rational in lowest terms;
//! - a symbol of the input is `($emb_UConst n T)` and an uninterpreted sort
//!   is `($emb_USort n)`, where `n` numbers the symbols (the sorts) one to
//!   one as they are met. Each fully applied sort constructor is a sort
//!   of its own, as in pathos's `is_sort` and `sort_of`;
//! - `Bool` is `$emb_Bool`, and a function type is curried `$emb_FunType`;
//!   `Int` and `Real` are the operators `Int` and `Real` of the signature;
//!   `(Array T U)` is the operator `Array` of the signature applied to `T`
//!   and `U`;
//! - an application is curried, `(f a b)` being `((f a) b)`. An operator of
//!   the signature is its constructor; one with opaque parameters (whose
//!   constructor has fields, as `@const`) takes as many arguments as fields,
//!   and is applied to the rest. Ordinary parameters, as `@purify`'s, are
//!   arguments;
//! - `not`, `ite`, `select` and `store` have no attribute, and are applied
//!   to their arguments;
//! - an operator's attribute is applied as Ethos applies it: `and` and `or`
//!   (`:right-assoc-nil`) cons their arguments onto `true` and `false`, one
//!   argument too, as the front end does (`mk_apply_attr`): the printer
//!   writes a list witness of one element, of a RARE rule's list variable,
//!   as `(and t)`;
//!   `=>`, `xor` and `=` (`:right-assoc`, `:left-assoc`, `:chainable`) are
//!   binary in cvc5, which they are left as; `distinct` (`:arg-list @tlist`)
//!   is applied to the typed list of its arguments, whose nil is
//!   `(@@TypedList.nil T)` for their type `T`;
//! - `+` and `*` (`:right-assoc-nil ($arith_mk_zero T)`, and `one`) cons
//!   their arguments onto the zero (the one) of the type of their first
//!   argument, `0` (`1`) for `Int` and `0/1` (`1/1`) for `Real`, as the front
//!   end evaluates the nil for the type of the first argument, onto which
//!   one argument is consed as well; `-`, `/`,
//!   `/_total`, `div` and `div_total` (`:left-assoc`) and the comparisons
//!   (`:chainable`) are binary in cvc5, which they are left as. `-` is
//!   declared twice, binary and then unary, and the front end tries the
//!   unary one first, so that `-` applied to one argument is the unary
//!   symbol (`$eoo_-.2`, as the compiler names the second symbol of a
//!   name). Whether a term is well typed depends on its arguments' types
//!   agreeing, which the signature asks of every arithmetic operator here
//!   (`T` is one type); an application whose arguments have different
//!   types, as cvc5's mixed arithmetic has, is refused, since the front end
//!   would not type it as eikon does. `(_ divisible n)`, which the
//!   converter applies to its index and then its argument, takes the index
//!   as an ordinary `Int` argument, `(divisible n t)`;
//!   The printer also applies an operator by name (a symbol of the converter
//!   named by `smtKindString`), which is built the same way;
//! - a bit-vector constant is a binary literal: the printer writes it as
//!   `#b...`, which the front end reads as a binary literal of as many bits;
//!   `(BitVec n)` is the operator `BitVec` of the signature applied to the
//!   numeral `n`;
//! - `concat` and `@from_bools` (`:right-assoc-nil @bv_empty`) cons their
//!   arguments onto the empty binary literal, `(eo::to_bin 0 0)`; `bvadd`,
//!   `bvor` and `bvxor` (`:right-assoc-nil (eo::to_bin m 0)`), `bvmul`
//!   (`(eo::to_bin m 1)`) and `bvand` (`(eo::not (eo::to_bin m 0))`) cons
//!   theirs onto zero, one and all ones of the width `m` of their type, as
//!   the front end evaluates the nil for the type of the first argument
//!   (`pathos-check`'s `evaluate_nil`), which all their arguments share.
//!   One argument is consed onto the nil as well, as a bit-blasted
//!   bit-vector of one bit is `(@from_bools b)`. `bvult` (`:chainable and`) is binary in cvc5, which
//!   it is left as. The indexed operators (`extract`, `repeat`,
//!   `zero_extend`, `sign_extend`, `rotate_left`, `rotate_right`, `@bit`
//!   and `int_to_bv`), which the converter applies to their indices and
//!   then their argument, have their indices as opaque parameters; the other
//!   operators, `ubv_to_int` and `sbv_to_int` among them, have no attribute. `(@bv v w)`, a symbolic constant, is a definition of
//!   the signature, `(int_to_bv w v)`, where `w` is the opaque parameter of
//!   `int_to_bv`; the skolem `@bv_empty`, the nil of `concat` in cvc5's
//!   n-ary terms, prints as its name, which the signature defines as the
//!   empty binary literal; `@bvsize` has no attribute;
//! - a datatype is declared to the checker as pathos's adapter declares a
//!   `declare-datatypes` block (`declare_datatypes`): with the datatypes it
//!   reaches and that reach it, which cvc5's PrintBenchmark prints as one
//!   block, in a declaration `$emb_edd.cons` that lists them, as logos does,
//!   in an order in which each has a value built from those after it, and
//!   in which they are `($emb_DatatypeTypeRef name)`. A name is the
//!   datatype's, a leading dot doubled. The datatype is then
//!   `($emb_DatatypeType name decl)`, its constructors `($emb_DtCons name
//!   decl k)` and its selectors `($emb_DtSel name decl k j)`, by their
//!   positions. An instance of a parametric datatype is declared as pathos
//!   declares one (`ensure_instance`), with its fields' types instantiated,
//!   the instances that need each other in one declaration, and named
//!   `.par_<n>_<datatype>`; the numbering may differ from pathos's, which
//!   follows the text (see `declareInstance`);
//! - the converter applies a constructor or a selector by its symbol's name,
//!   which is looked up among those of the datatype of the term (of its
//!   argument, for a selector); `(as C T)` is the constructor `C` of `T`;
//!   `(is C t)` and `(update s t u)` are the signature's `is` and `update`,
//!   whose opaque parameter is the constructor or the selector of the type
//!   of `t`, applied to the rest;
//! - `(Tuple T1 ... Tn)` and `(tuple t1 ... tn)` (`:right-assoc-nil`) cons
//!   their arguments onto `UnitTuple` and `tuple.unit`, one argument too;
//!   `tuple.select` and `tuple.update` take their index as an opaque
//!   parameter; a tuple's tester takes the symbol `tuple` or `tuple.unit`;
//! - `(Set T)` is the operator `Set` of the signature applied to `T`; the
//!   empty set, which the printer writes `(as set.empty (Set T))`, is
//!   `set.empty`, whose opaque parameter is the type `(Set T)`, as the front
//!   end makes it of the annotation (pathos's adapter, `AsReturn`); the
//!   other set operators have no attribute but `set.insert`
//!   (`:right-assoc`), which, applied to more than two arguments, is folded
//!   from the right, `(set.insert a b S)` being `(set.insert a (set.insert
//!   b S))`, as the front end folds it;
//! - `String` is `(Seq Char)`, as the signature defines it, `(Seq T)` the
//!   operator `Seq` of the signature applied to `T`, and `RegLan` the
//!   operator `RegLan`; a string constant is a string literal (above), and
//!   the empty sequence, which the printer writes `(as seq.empty (Seq
//!   T))`, is `seq.empty`, whose opaque parameter is the type `(Seq T)`, as
//!   for `set.empty` (a sequence constant of elements is converted to a
//!   concatenation of units before it gets here);
//! - `str.++` (`:right-assoc-nil ($seq_empty (Seq T))`) conses its
//!   arguments onto the empty sequence of the type of its first argument,
//!   which the program `$seq_empty` makes the literal `""` for `String`
//!   and `(as seq.empty (Seq T))` for another sequence type; `re.++`,
//!   `re.inter` and `re.union` (`:right-assoc-nil`) cons theirs onto
//!   `@re.empty`, which the signature defines as `(str.to_re "")`,
//!   `re.all` and `re.none`; one argument is consed onto the nil as well.
//!   `re.diff` (`:left-assoc`) is binary in cvc5, which it is left as.
//!   `re.^` and `re.loop`, which the converter applies to their indices
//!   and then their argument, have their indices as opaque parameters; the
//!   other string and regular expression operators have no attribute, and
//!   the printer names those of sequences `seq.`, which the signature
//!   defines as the `str.` operators the kinds are converted to here;
//! - `@list` is Ethos's list, `$eo_List_cons` onto `$eo_List_nil`;
//! - `forall` and `exists` (`:binder @list`) are applied as any operator,
//!   to the `@list` of their variables and the body: the front end reads
//!   a binder's first argument as a list of sorted variables only when it
//!   begins with `((`, and the printer writes it as the term `(@list ...)`;
//! - `(@var "x" T)`, the variable that the converter makes of a bound
//!   variable, is `($emb_Var "x" T)`;
//! - a skolem prints as its definition, `(@id i1 ... in)`, which is the
//!   operator `@id` of the signature applied to its indices (written as such
//!   by the converter when it converts the indices); a skolem with
//!   no definition prints as `(@const i T)`, a constant of the signature
//!   opaque in the index `i` and the type `T`;
//! - a symbol that the converter made for a type stands for the type.
//!
//! Terms outside this fragment are refused, as "not yet ported to the adapter"; so are a
//! trusted step and a command that the checker cannot take. A refused proof fails the check, and so never gives
//! `unsat`. The fragment grows with the port: each operator added here is
//! added with what the signature says of it.

use std::rc::Rc;

use pathos_compiled_checker as cc;
use pathos_compiled_checker::{Constructor, Limits, Store, Verdict};

use crate::expr::dtype::DType;
use crate::expr::node::{Node, TNode};
use crate::expr::sequence::Sequence;
use crate::expr::skolem_manager::SkolemManager;
use crate::expr::type_node::TypeNode;
use crate::proof::eo::eo_node_converter::{BaseEoNodeConverter, EoNodeConverter};
use crate::proof::eo::eo_print_channel::EoPrintChannel;
use crate::proof::eo::eo_printer::EoPrinter;
use crate::proof::proof_node::Pf;
use crate::rewriter::rewrite_db::RewriteDb;
use crate::smt::env::Env;
use crate::smt::proof_manager::ProofScopeMode;
use crate::util::bitvector::BitVector;
use crate::util::hash::{HashMap, HashSet};
use crate::util::integer::Integer;
use crate::util::rational::Rational;
use crate::util::string::String as CvcString;
use crate::{Kind, ProofRule, SkolemId};

// pathos's theorem (`check_proof_correct_64`) is for a 64-bit platform, and
// for its checker built with overflow checks, which Cargo.toml sets
const _: () = assert!(
    usize::BITS >= 64,
    "pathos's theorem holds on 64-bit platforms only"
);

/// The result of building the checker's input: an error says why a proof
/// cannot be given to the checker.
pub type PathosResult<T> = Result<T, String>;

/// Check with pathos's checker that `pfn`, a proof closed by a scope over
/// formulas of `input` (`ProofScopeMode::UNIFIED`), refutes them. The
/// result is `Ok` only when pathos answers `correct`; otherwise it says why
/// the proof was not accepted. `rdb` is the RARE database the proof's
/// DSL_REWRITE steps are from.
pub fn checkRefutation(
    env: &Rc<Env>,
    rdb: Option<&Rc<RewriteDb>>,
    pfn: &Pf,
    input: &[Node],
) -> PathosResult<()> {
    let nm = env.getNodeManager();
    if pfn.getRule() != ProofRule::SCOPE
        || pfn.getChildren().len() != 1
        || pfn.getChildren()[0].getResult() != nm.mkConst(&false)
    {
        return Err("the proof is not a refutation closed by a scope".to_owned());
    }
    // the proof's assumptions, which the checker is given as such, must be
    // the input
    let input: HashSet<&Node> = input.iter().collect();
    for a in pfn.getArguments() {
        if !input.contains(&a) {
            return Err(format!(
                "the proof assumes {}, which is not in the input",
                a.toString()
            ));
        }
    }
    let atp = Rc::new(EoNodeConverter::new(&nm));
    let tproc: Rc<dyn BaseEoNodeConverter> = atp.clone();
    let mut eop = EoPrinter::new(env, &tproc, rdb, None);
    let mut channel = EoPathosChannel::new(&atp);
    eop.print_channel(&mut channel, pfn, Some(ProofScopeMode::UNIFIED));
    match channel.check()? {
        Verdict::Correct => Ok(()),
        Verdict::Incorrect => Err("pathos answered incorrect".to_owned()),
        Verdict::Incomplete => Err("pathos answered incomplete".to_owned()),
    }
}

/// How an operator of the signature takes its arguments: what its
/// attribute in the CPC signature makes of an application, for the
/// operators this channel handles.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Attr {
    /// No attribute: the application is curried.
    None,
    /// `:right-assoc-nil`: the arguments are consed onto the nil
    /// terminator, which is given.
    RightAssocNil(bool),
    /// `:right-assoc-nil` with the nil `($arith_mk_zero T)` (false) or
    /// `($arith_mk_one T)` (true), for the type `T` of the first argument.
    RightAssocNilArith(bool),
    /// `-`: binary as `:left-assoc` leaves it, or the unary symbol.
    Minus,
    /// `:right-assoc`, `:left-assoc` or `:chainable`, which leave an
    /// application to two arguments as it is.
    Binary,
    /// `:right-assoc`, of an operator that cvc5 applies to more than two
    /// arguments: the front end folds them from the right.
    RightAssoc,
    /// `:arg-list @tlist`: the operator is applied to the typed list of its
    /// arguments.
    ArgList,
    /// `:right-assoc-nil` with a bit-vector nil: the empty binary literal
    /// `@bv_empty`, or zero, one or all ones of the width of the type of the
    /// first argument.
    RightAssocNilBv(BvNil),
    /// `:right-assoc-nil ($seq_empty (Seq T))`: the nil is the empty
    /// sequence of the type of the first argument, `""` for `String`.
    RightAssocNilSeq,
    /// `:right-assoc-nil` with a regular expression nil.
    RightAssocNilRe(ReNil),
}

/// The nil of a regular expression operator with `:right-assoc-nil`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ReNil {
    /// `@re.empty`, `(str.to_re "")`
    Empty,
    /// `re.all`
    All,
    /// `re.none`
    None,
}

/// The nil of a bit-vector operator with `:right-assoc-nil`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum BvNil {
    /// `@bv_empty`, `(eo::to_bin 0 0)`
    Empty,
    /// `(eo::to_bin m 0)`
    Zero,
    /// `(eo::to_bin m 1)`
    One,
    /// `(eo::not (eo::to_bin m 0))`
    Ones,
}

/// The operator of the signature that a kind prints as.
fn kindOperator(k: Kind) -> Option<&'static str> {
    Some(match k {
        Kind::NOT => "not",
        Kind::AND => "and",
        Kind::OR => "or",
        Kind::IMPLIES => "=>",
        Kind::XOR => "xor",
        Kind::EQUAL => "=",
        Kind::ITE => "ite",
        Kind::DISTINCT => "distinct",
        Kind::SELECT => "select",
        Kind::STORE => "store",
        Kind::ADD => "+",
        Kind::MULT | Kind::NONLINEAR_MULT => "*",
        Kind::SUB => "-",
        Kind::LT => "<",
        Kind::LEQ => "<=",
        Kind::GT => ">",
        Kind::GEQ => ">=",
        Kind::TO_REAL => "to_real",
        Kind::TO_INTEGER => "to_int",
        Kind::IS_INTEGER => "is_int",
        Kind::ABS => "abs",
        Kind::DIVISION => "/",
        Kind::INTS_DIVISION => "div",
        Kind::INTS_MODULUS => "mod",
        Kind::POW2 => "int.pow2",
        Kind::INTS_LOG2 => "int.log2",
        Kind::INTS_ISPOW2 => "int.ispow2",
        Kind::FORALL => "forall",
        Kind::EXISTS => "exists",
        Kind::BITVECTOR_CONCAT => "concat",
        Kind::BITVECTOR_AND => "bvand",
        Kind::BITVECTOR_OR => "bvor",
        Kind::BITVECTOR_XOR => "bvxor",
        Kind::BITVECTOR_NOT => "bvnot",
        Kind::BITVECTOR_NAND => "bvnand",
        Kind::BITVECTOR_NOR => "bvnor",
        Kind::BITVECTOR_XNOR => "bvxnor",
        Kind::BITVECTOR_COMP => "bvcomp",
        Kind::BITVECTOR_MULT => "bvmul",
        Kind::BITVECTOR_ADD => "bvadd",
        Kind::BITVECTOR_SUB => "bvsub",
        Kind::BITVECTOR_NEG => "bvneg",
        Kind::BITVECTOR_UDIV => "bvudiv",
        Kind::BITVECTOR_UREM => "bvurem",
        Kind::BITVECTOR_SDIV => "bvsdiv",
        Kind::BITVECTOR_SREM => "bvsrem",
        Kind::BITVECTOR_SMOD => "bvsmod",
        Kind::BITVECTOR_SHL => "bvshl",
        Kind::BITVECTOR_LSHR => "bvlshr",
        Kind::BITVECTOR_ASHR => "bvashr",
        Kind::BITVECTOR_ULT => "bvult",
        Kind::BITVECTOR_ULE => "bvule",
        Kind::BITVECTOR_UGT => "bvugt",
        Kind::BITVECTOR_UGE => "bvuge",
        Kind::BITVECTOR_SLT => "bvslt",
        Kind::BITVECTOR_SLE => "bvsle",
        Kind::BITVECTOR_SGT => "bvsgt",
        Kind::BITVECTOR_SGE => "bvsge",
        Kind::BITVECTOR_NEGO => "bvnego",
        Kind::BITVECTOR_UADDO => "bvuaddo",
        Kind::BITVECTOR_SADDO => "bvsaddo",
        Kind::BITVECTOR_UMULO => "bvumulo",
        Kind::BITVECTOR_SMULO => "bvsmulo",
        Kind::BITVECTOR_USUBO => "bvusubo",
        Kind::BITVECTOR_SSUBO => "bvssubo",
        Kind::BITVECTOR_SDIVO => "bvsdivo",
        Kind::BITVECTOR_REDOR => "bvredor",
        Kind::BITVECTOR_REDAND => "bvredand",
        Kind::BITVECTOR_ITE => "bvite",
        Kind::BITVECTOR_ULTBV => "bvultbv",
        Kind::BITVECTOR_SLTBV => "bvsltbv",
        Kind::BITVECTOR_FROM_BOOLS => "@from_bools",
        Kind::BITVECTOR_SIZE => "@bvsize",
        Kind::BITVECTOR_UBV_TO_INT => "ubv_to_int",
        Kind::BITVECTOR_SBV_TO_INT => "sbv_to_int",
        Kind::SET_SINGLETON => "set.singleton",
        Kind::SET_UNION => "set.union",
        Kind::SET_INTER => "set.inter",
        Kind::SET_MINUS => "set.minus",
        Kind::SET_MEMBER => "set.member",
        Kind::SET_SUBSET => "set.subset",
        Kind::SET_CHOOSE => "set.choose",
        Kind::SET_IS_EMPTY => "set.is_empty",
        Kind::SET_IS_SINGLETON => "set.is_singleton",
        Kind::SET_INSERT => "set.insert",
        Kind::STRING_CONCAT => "str.++",
        Kind::STRING_LENGTH => "str.len",
        Kind::STRING_SUBSTR => "str.substr",
        Kind::STRING_UPDATE => "str.update",
        Kind::STRING_CONTAINS => "str.contains",
        Kind::STRING_CHARAT => "str.at",
        Kind::STRING_INDEXOF => "str.indexof",
        Kind::STRING_INDEXOF_RE => "str.indexof_re",
        Kind::STRING_REPLACE => "str.replace",
        Kind::STRING_REPLACE_ALL => "str.replace_all",
        Kind::STRING_REPLACE_RE => "str.replace_re",
        Kind::STRING_REPLACE_RE_ALL => "str.replace_re_all",
        Kind::STRING_TO_LOWER => "str.to_lower",
        Kind::STRING_TO_UPPER => "str.to_upper",
        Kind::STRING_REV => "str.rev",
        Kind::STRING_PREFIX => "str.prefixof",
        Kind::STRING_SUFFIX => "str.suffixof",
        Kind::STRING_LEQ => "str.<=",
        Kind::STRING_LT => "str.<",
        Kind::STRING_FROM_CODE => "str.from_code",
        Kind::STRING_TO_CODE => "str.to_code",
        Kind::STRING_IS_DIGIT => "str.is_digit",
        Kind::STRING_ITOS => "str.from_int",
        Kind::STRING_STOI => "str.to_int",
        Kind::STRING_IN_REGEXP => "str.in_re",
        Kind::STRING_TO_REGEXP => "str.to_re",
        Kind::REGEXP_NONE => "re.none",
        Kind::REGEXP_ALL => "re.all",
        Kind::REGEXP_ALLCHAR => "re.allchar",
        Kind::REGEXP_CONCAT => "re.++",
        Kind::REGEXP_UNION => "re.union",
        Kind::REGEXP_INTER => "re.inter",
        Kind::REGEXP_STAR => "re.*",
        Kind::REGEXP_PLUS => "re.+",
        Kind::REGEXP_OPT => "re.opt",
        Kind::REGEXP_RANGE => "re.range",
        Kind::REGEXP_COMPLEMENT => "re.comp",
        Kind::REGEXP_DIFF => "re.diff",
        Kind::SEQ_UNIT => "seq.unit",
        Kind::SEQ_NTH => "seq.nth",
        _ => return None,
    })
}

/// The attribute of an operator of the signature that this channel
/// handles, by its name.
fn operatorAttr(name: &str) -> Option<Attr> {
    Some(match name {
        "not" | "ite" | "select" | "store" => Attr::None,
        "and" => Attr::RightAssocNil(true),
        "or" => Attr::RightAssocNil(false),
        "=>" | "xor" | "=" => Attr::Binary,
        "to_real" | "to_int" | "is_int" | "abs" | "mod" | "mod_total" | "int.pow2" | "int.log2"
        | "int.ispow2" => Attr::None,
        // `(_ divisible n)`, which the converter applies to its index and
        // then its argument; the index is an ordinary argument
        "divisible" => Attr::None,
        "+" => Attr::RightAssocNilArith(false),
        "*" => Attr::RightAssocNilArith(true),
        "-" => Attr::Minus,
        "<" | "<=" | ">" | ">=" | "/" | "/_total" | "div" | "div_total" => Attr::Binary,
        "distinct" => Attr::ArgList,
        // `:binder @list`, which changes only how the front end reads a
        // variable list written `((x T) ...)`; the printer writes the list
        // as a term, `(@list x ...)`, so the application is an ordinary one
        "forall" | "exists" => Attr::None,
        "concat" | "@from_bools" => Attr::RightAssocNilBv(BvNil::Empty),
        "bvadd" | "bvor" | "bvxor" => Attr::RightAssocNilBv(BvNil::Zero),
        "bvmul" => Attr::RightAssocNilBv(BvNil::One),
        "bvand" => Attr::RightAssocNilBv(BvNil::Ones),
        "bvult" => Attr::Binary,
        "bvnot" | "bvnand" | "bvnor" | "bvxnor" | "bvcomp" | "bvsub" | "bvneg" | "bvudiv"
        | "bvurem" | "bvsdiv" | "bvsrem" | "bvsmod" | "bvshl" | "bvlshr" | "bvashr" | "bvule"
        | "bvugt" | "bvuge" | "bvslt" | "bvsle" | "bvsgt" | "bvsge" | "bvnego" | "bvuaddo"
        | "bvsaddo" | "bvumulo" | "bvsmulo" | "bvusubo" | "bvssubo" | "bvsdivo" | "bvredor"
        | "bvredand" | "bvite" | "bvultbv" | "bvsltbv" | "@bvsize" => Attr::None,
        // indexed: the indices are the constructor's opaque fields
        "extract" | "repeat" | "zero_extend" | "sign_extend" | "rotate_left" | "rotate_right"
        | "@bit" | "int_to_bv" => Attr::None,
        "ubv_to_int" | "sbv_to_int" => Attr::None,
        "set.singleton" | "set.union" | "set.inter" | "set.minus" | "set.member" | "set.subset"
        | "set.choose" | "set.is_empty" | "set.is_singleton" => Attr::None,
        "set.insert" => Attr::RightAssoc,
        "str.++" => Attr::RightAssocNilSeq,
        "re.++" => Attr::RightAssocNilRe(ReNil::Empty),
        "re.inter" => Attr::RightAssocNilRe(ReNil::All),
        "re.union" => Attr::RightAssocNilRe(ReNil::None),
        "re.diff" => Attr::Binary,
        "str.len" | "str.substr" | "str.update" | "str.contains" | "str.at" | "str.indexof"
        | "str.indexof_re" | "str.replace" | "str.replace_all" | "str.replace_re"
        | "str.replace_re_all" | "str.to_lower" | "str.to_upper" | "str.rev" | "str.prefixof"
        | "str.suffixof" | "str.<=" | "str.<" | "str.from_code" | "str.to_code"
        | "str.is_digit" | "str.from_int" | "str.to_int" | "str.in_re" | "str.to_re"
        | "re.none" | "re.all" | "re.allchar" | "re.*" | "re.+" | "re.opt" | "re.range"
        | "re.comp" | "seq.unit" | "seq.nth" => Attr::None,
        // indexed: the indices are the constructor's opaque fields
        "re.^" | "re.loop" => Attr::None,
        _ => return None,
    })
}

/// Whether the operator `name` of the signature is one of arithmetic,
/// whose arguments the signature asks to have one type.
fn isArithOperator(name: &str) -> bool {
    matches!(
        name,
        "+" | "*" | "-" | "<" | "<=" | ">" | ">=" | "/" | "/_total" | "abs"
    )
}

/// The terms of a datatype for the checker: its sort, its constructors and
/// the selectors of each, as pathos's adapter declares them
/// (`declared_terms`).
struct DtTerms {
    sort: cc::Term,
    constructors: Vec<cc::Term>,
    selectors: Vec<Vec<cc::Term>>,
}

/// The types that `tn` reaches through its parts and the fields of the
/// datatypes among them, as cvc5's `PrintBenchmark::getConnectedSubfieldTypes`
/// collects them to group the datatypes it prints into blocks: an instance
/// of a parametric datatype reaches its datatype and its arguments, not the
/// datatype's parameters.
fn connectedTypes(tn: &TypeNode) -> HashSet<TypeNode> {
    let mut processed: HashSet<TypeNode> = HashSet::default();
    let mut connected: HashSet<TypeNode> = HashSet::default();
    let mut todo = vec![tn.clone()];
    while let Some(t) = todo.pop() {
        if !processed.insert(t.clone()) {
            continue;
        }
        if t.isParametricDatatype() {
            for p in t.getDType().getParameters() {
                processed.insert(p);
            }
        } else {
            if t.isDatatype() && !t.isTuple() {
                todo.extend(t.getDType().getSubfieldTypes());
            }
            connected.insert(t.clone());
        }
        for i in 0..t.getNumChildren() {
            todo.push(t.index(i));
        }
    }
    connected
}

/// The positions in `members` of the types that `tn` mentions, the members
/// themselves not looked into.
fn mentions(tn: &TypeNode, members: &[TypeNode], found: &mut Vec<usize>) {
    let mut seen: HashSet<TypeNode> = HashSet::default();
    let mut todo = vec![tn.clone()];
    while let Some(t) = todo.pop() {
        if !seen.insert(t.clone()) {
            continue;
        }
        if let Some(i) = members.iter().position(|m| *m == t) {
            if !found.contains(&i) {
                found.push(i);
            }
            continue;
        }
        for i in 0..t.getNumChildren() {
            todo.push(t.index(i));
        }
    }
}

/// The instances of parametric datatypes that `tn` mentions, in the
/// arguments of instances too, added to `found`.
fn mentionedInstances(tn: &TypeNode, found: &mut Vec<TypeNode>) {
    let mut seen: HashSet<TypeNode> = HashSet::default();
    let mut todo = vec![tn.clone()];
    while let Some(t) = todo.pop() {
        if !seen.insert(t.clone()) {
            continue;
        }
        if t.isParametricDatatype() {
            if !found.contains(&t) {
                found.push(t.clone());
            }
            // its arguments may mention others
            todo.extend(t.getInstantiatedParamTypes());
            continue;
        }
        for i in 0..t.getNumChildren() {
            todo.push(t.index(i));
        }
    }
}

/// logos's `productiveOrder`, as pathos's adapter has it
/// (`productive_order`): the positions of the datatypes of a block in the
/// order it is declared in. `refs` gives, for each datatype and each of its
/// constructors, the datatypes of the block the constructor refers to. A
/// datatype is ready once one of its constructors refers only to datatypes
/// placed before; those ready first come last.
fn productiveOrder(refs: &[Vec<Vec<usize>>]) -> Vec<usize> {
    let mut placed: Vec<usize> = Vec::new();
    let mut remaining: Vec<usize> = (0..refs.len()).collect();
    let mut order: Vec<usize> = Vec::new();
    for _ in 0..refs.len() {
        let (ready, rest): (Vec<usize>, Vec<usize>) = remaining.iter().partition(|&&d| {
            refs[d]
                .iter()
                .any(|cons| cons.iter().all(|r| placed.contains(r)))
        });
        if ready.is_empty() {
            break;
        }
        placed.extend_from_slice(&ready);
        order.splice(0..0, ready);
        remaining = rest;
    }
    remaining.extend(order);
    remaining
}

/// Whether `n` is an application of `is`, `update` or `as` that the
/// converter made, whose first argument is a constructor or a selector
/// itself, which stands for the one of the datatype of the term it applies
/// to and is not converted.
fn hasDtMemberArg(n: &Node) -> bool {
    n.getKind() == Kind::APPLY_UF && {
        let op = n.getOperator();
        op.getKind() == Kind::RAW_SYMBOL && matches!(op.getName().as_str(), "is" | "update" | "as")
    }
}

/// Whether `op` is `(as C T)`, a constructor annotated with its type, as the
/// operator of an application.
fn isAnnotatedConstructor(op: &Node) -> bool {
    hasDtMemberArg(op) && op.getOperator().getName() == "as"
}

/// The channel. It writes down the assumptions and the commands, and
/// `check` gives them to the checker.
pub struct EoPathosChannel<'a> {
    /// The converter the printer uses, which knows the types that its
    /// symbols stand for.
    d_tproc: &'a EoNodeConverter,
    /// The checker's store.
    d_store: Store,
    /// The store's term for each term converted so far.
    d_terms: HashMap<Node, cc::Term>,
    /// The store's term for each type converted so far.
    d_types: HashMap<TypeNode, cc::Term>,
    /// The number of symbols and of sorts of the input met so far.
    d_numConsts: usize,
    d_numSorts: usize,
    /// The terms of each datatype converted so far, by its type: a datatype,
    /// or an instance of a parametric one.
    d_datatypes: HashMap<TypeNode, Rc<DtTerms>>,
    /// The datatypes being declared, whose fields are being converted.
    d_declaring: HashSet<TypeNode>,
    /// The number of instances of parametric datatypes declared so far.
    d_numInstances: usize,
    /// The assumptions, in the order of the proof.
    d_assumptions: Vec<cc::Term>,
    /// The commands, in the order of the proof.
    d_commands: Vec<cc::Term>,
    /// The identifiers of the assumptions and steps in the checker's state,
    /// oldest first, and where each identifier stands in it.
    d_stack: Vec<usize>,
    d_positions: HashMap<usize, usize>,
    /// The heights at which the `assume-push` commands stand.
    d_pushHeights: Vec<usize>,
    /// Why the proof cannot be given to the checker, from the first command
    /// that could not be; the commands after it are ignored.
    d_error: Option<String>,
}

impl<'a> EoPathosChannel<'a> {
    pub fn new(tproc: &'a EoNodeConverter) -> Self {
        // as pathos's own binary sets them: terms and calls are not limited,
        // and the depth and the binary digits of a number are the checker's
        // defaults, which its stack, and this thread's, are sized for
        let limits = Limits {
            terms: u32::MAX,
            calls: u64::MAX,
            depth: Limits::default().depth,
            bits: Limits::default().bits,
        };
        let mut store = Store::new(limits);
        store.set_caching(true);
        Self {
            d_tproc: tproc,
            d_store: store,
            d_terms: HashMap::default(),
            d_types: HashMap::default(),
            d_numConsts: 0,
            d_numSorts: 0,
            d_datatypes: HashMap::default(),
            d_declaring: HashSet::default(),
            d_numInstances: 0,
            d_assumptions: Vec::new(),
            d_commands: Vec::new(),
            d_stack: Vec::new(),
            d_positions: HashMap::default(),
            d_pushHeights: Vec::new(),
            d_error: None,
        }
    }

    /// Give the proof to the checker. The result is its verdict, or why the
    /// proof could not be given to it or it gave none.
    pub fn check(mut self) -> PathosResult<Verdict> {
        if let Some(e) = self.d_error.take() {
            return Err(e);
        }
        // the checker reads its state back from the last assumption
        let mut assumptions = self.d_assumptions.clone();
        assumptions.reverse();
        let assumptions = self.list("$emb_al.nil", "$emb_al.cons", &assumptions)?;
        let commands = self.d_commands.clone();
        let commands = self.list("$emb_cmdl.nil", "$emb_cmdl.cons", &commands)?;
        self.d_store
            .check_proof(assumptions, commands)
            .map_err(|e| format!("pathos's checker stopped without a verdict: {e}"))
    }

    /// Record the first error.
    fn fail(&mut self, r: PathosResult<()>) {
        if let Err(e) = r
            && self.d_error.is_none()
        {
            self.d_error = Some(e);
        }
    }

    fn refused(e: cc::CheckError) -> String {
        format!("pathos's checker refused a term: {e}")
    }

    /// The constructor of a symbol of the signature, or of Ethos's lists.
    /// The constructors of the embedding itself are not symbols.
    fn constructor(name: &str) -> PathosResult<Constructor> {
        Constructor::from_name(name)
            .filter(|c| c.is_user() || name.starts_with("$eo_List"))
            .ok_or_else(|| format!("the CPC signature has no symbol {name}"))
    }

    /// A constructor of the embedding.
    fn named(&mut self, name: &str, args: &[cc::Term]) -> PathosResult<cc::Term> {
        self.d_store.named(name, args).map_err(Self::refused)
    }

    /// The checker's integer for `i`, a part of the constant `n`.
    fn integer(i: &crate::util::integer_gmp_imp::Integer, n: &Node) -> PathosResult<cc::Integer> {
        let text = i.toString(None);
        Self::shortEnough(&text)?;
        cc::Integer::parse(&text, 10)
            .ok_or_else(|| format!("the number {} is not readable", n.toString()))
    }

    /// Refuses the text of a number that is surely past the checker's limit
    /// on binary digits (`Limits::bits`), as pathos's own front end does:
    /// more decimal digits than that. Parsing it would recurse once per 32
    /// bits, on this thread. A shorter number past the limit is refused by
    /// the store.
    fn shortEnough(text: &str) -> PathosResult<()> {
        if text.len() as u64 > Limits::default().bits {
            return Err(Self::refused(cc::CheckError::Limit));
        }
        Ok(())
    }

    /// Refuses a bit-vector wider than the checker's limit on binary digits,
    /// as pathos's own front end does.
    fn narrowEnough(width: u32) -> PathosResult<()> {
        if u64::from(width) > Limits::default().bits {
            return Err(Self::refused(cc::CheckError::Limit));
        }
        Ok(())
    }

    /// The nil of `+` (`one` false) or `*` (`one` true) for the type `tn` of
    /// the first argument: `($arith_mk_zero T)` or `($arith_mk_one T)`.
    fn arithNil(tn: &TypeNode, one: bool, n: &Node) -> PathosResult<cc::Lit> {
        let v = cc::Integer::from(usize::from(one));
        if tn.isInteger() {
            Ok(cc::Lit::Numeral(v))
        } else if tn.isReal() {
            Ok(cc::Lit::Rational(cc::Rational::from_integer(&v)))
        } else {
            Err(format!(
                "the term {} is not yet ported to the adapter",
                n.toString()
            ))
        }
    }

    /// A native natural number, as identifiers and premise indices are.
    fn nat(&mut self, n: usize) -> PathosResult<cc::Term> {
        self.d_store
            .raw(cc::Lit::Numeral(cc::Integer::from(n)))
            .map_err(Self::refused)
    }

    fn apply(&mut self, f: cc::Term, a: cc::Term) -> PathosResult<cc::Term> {
        self.d_store.apply(f, a).map_err(Self::refused)
    }

    fn list(&mut self, nil: &str, cons: &str, items: &[cc::Term]) -> PathosResult<cc::Term> {
        let mut acc = self.named(nil, &[])?;
        for &item in items.iter().rev() {
            acc = self.named(cons, &[item, acc])?;
        }
        Ok(acc)
    }

    /// The operator `name` of the signature applied to `args`: its opaque
    /// parameters, if it has any, are the fields of its constructor, and it
    /// is applied to the rest one at a time.
    fn applyOperator(&mut self, name: &str, args: &[cc::Term]) -> PathosResult<cc::Term> {
        let c = Self::constructor(name)?;
        let n = c.arity();
        if args.len() < n {
            return Err(format!("{name} takes {n} indices"));
        }
        let mut acc = self
            .d_store
            .construct(c, &args[..n])
            .map_err(Self::refused)?;
        for &a in &args[n..] {
            acc = self.apply(acc, a)?;
        }
        Ok(acc)
    }

    /// `args` consed onto `nil` with the operator `cons`, as an application
    /// of a `:right-assoc-nil` operator is.
    fn consList(
        &mut self,
        cons: cc::Term,
        nil: cc::Term,
        args: &[cc::Term],
    ) -> PathosResult<cc::Term> {
        let mut acc = nil;
        for &a in args.iter().rev() {
            let head = self.apply(cons, a)?;
            acc = self.apply(head, acc)?;
        }
        Ok(acc)
    }

    /// The typed list of `args`, of elements of type `tn`: Ethos's
    /// `(@tlist a1 ... an)`.
    fn typedList(&mut self, tn: &TypeNode, args: &[cc::Term]) -> PathosResult<cc::Term> {
        let cons = self.applyOperator("@@TypedList.cons", &[])?;
        let t = self.convertType(tn)?;
        let nil = self.applyOperator("@@TypedList.nil", &[t])?;
        self.consList(cons, nil, args)
    }

    /// The store's term for the type `tn`.
    pub fn convertType(&mut self, tn: &TypeNode) -> PathosResult<cc::Term> {
        if let Some(&t) = self.d_types.get(tn) {
            return Ok(t);
        }
        let t = if tn.isBoolean() {
            self.named("$emb_Bool", &[])?
        } else if tn.isInteger() {
            self.applyOperator("Int", &[])?
        } else if tn.isReal() {
            self.applyOperator("Real", &[])?
        } else if tn.isUninterpretedSort() {
            // TypeNode keys include the constructor and all its arguments.
            // A bare sort constructor is not an uninterpreted sort.
            self.d_numSorts += 1;
            let id = self.nat(self.d_numSorts)?;
            self.named("$emb_USort", &[id])?
        } else if tn.isFunction() {
            // (-> T1 ... Tn T) is (-> T1 (-> ... (-> Tn T)))
            let fun = self.named("$emb_FunType", &[])?;
            let mut acc = self.convertType(&tn.getRangeType())?;
            for a in tn.getArgTypes().iter().rev() {
                let at = self.convertType(a)?;
                let partial = self.apply(fun, at)?;
                acc = self.apply(partial, acc)?;
            }
            acc
        } else if tn.isArray() {
            let index = self.convertType(&tn.getArrayIndexType())?;
            let elem = self.convertType(&tn.getArrayConstituentType())?;
            self.applyOperator("Array", &[index, elem])?
        } else if tn.isSet() {
            let elem = self.convertType(&tn.getSetElementType())?;
            self.applyOperator("Set", &[elem])?
        } else if tn.isBitVector() {
            let width = self
                .d_store
                .literal(cc::Lit::Numeral(cc::Integer::from(
                    tn.getBitVectorSize() as usize
                )))
                .map_err(Self::refused)?;
            self.applyOperator("BitVec", &[width])?
        } else if tn.isString() {
            // (define String () (Seq Char))
            let c = self.applyOperator("Char", &[])?;
            self.applyOperator("Seq", &[c])?
        } else if tn.isSequence() {
            let elem = self.convertType(&tn.getSequenceElementType())?;
            self.applyOperator("Seq", &[elem])?
        } else if tn.isRegExp() {
            self.applyOperator("RegLan", &[])?
        } else if tn.isTuple() {
            // (Tuple T1 ... Tn) (`:right-assoc-nil UnitTuple`) conses the
            // field types onto UnitTuple, one too, and is UnitTuple without
            // fields
            let mut fields = Vec::new();
            for f in tn.getTupleTypes() {
                fields.push(self.convertType(&f)?);
            }
            let cons = self.applyOperator("Tuple", &[])?;
            let unit = self.applyOperator("UnitTuple", &[])?;
            self.consList(cons, unit, &fields)?
        } else if tn.isDatatype() {
            self.datatypeTerms(tn)?.sort
        } else {
            return Err(format!(
                "the type {} is not yet ported to the adapter",
                tn.toString()
            ));
        };
        self.d_types.insert(tn.clone(), t);
        Ok(t)
    }

    /// The terms of the datatype `tn`, a datatype or an instance of a
    /// parametric one, declared with those it needs if it was not.
    fn datatypeTerms(&mut self, tn: &TypeNode) -> PathosResult<Rc<DtTerms>> {
        if let Some(d) = self.d_datatypes.get(tn) {
            return Ok(d.clone());
        }
        if self.d_declaring.contains(tn) {
            // a datatype whose fields reach it through another block, as in
            // nested recursion
            return Err(format!(
                "the datatype {} is not yet ported to the adapter: it is nested in another",
                tn.toString()
            ));
        }
        if tn.isParametricDatatype() {
            self.declareInstance(tn)?;
        } else {
            self.declareBlock(tn)?;
        }
        self.d_datatypes
            .get(tn)
            .cloned()
            .ok_or_else(|| format!("the datatype {} was not declared", tn.toString()))
    }

    /// A datatype's name as pathos's adapter keeps it (`raw_name`): a
    /// leading dot is doubled, so that no name of the proof is the name of
    /// an instance.
    fn rawName(&mut self, name: &str) -> PathosResult<cc::Term> {
        if name.starts_with('.') {
            self.rawString(&format!(".{name}"))
        } else {
            self.rawString(name)
        }
    }

    fn rawString(&mut self, name: &str) -> PathosResult<cc::Term> {
        let points = name.chars().map(u32::from).collect();
        self.d_store
            .raw(cc::Lit::Str(cc::EoString::from_code_points(points)))
            .map_err(Self::refused)
    }

    /// The type `tn` of a field of a datatype being declared, in which the
    /// datatypes of the declaration, `refs`, are references by name.
    fn fieldType(
        &mut self,
        tn: &TypeNode,
        refs: &HashMap<TypeNode, cc::Term>,
    ) -> PathosResult<cc::Term> {
        if let Some(&r) = refs.get(tn) {
            return Ok(r);
        }
        let members: Vec<TypeNode> = refs.keys().cloned().collect();
        let mut found = Vec::new();
        mentions(tn, &members, &mut found);
        if found.is_empty() {
            return self.convertType(tn);
        }
        // a type that mentions the declaration's datatypes is built from its
        // parts, as convertType builds it
        if tn.isArray() {
            let index = self.fieldType(&tn.getArrayIndexType(), refs)?;
            let elem = self.fieldType(&tn.getArrayConstituentType(), refs)?;
            self.applyOperator("Array", &[index, elem])
        } else if tn.isSet() {
            let elem = self.fieldType(&tn.getSetElementType(), refs)?;
            self.applyOperator("Set", &[elem])
        } else if tn.isFunction() {
            let fun = self.named("$emb_FunType", &[])?;
            let mut acc = self.fieldType(&tn.getRangeType(), refs)?;
            for a in tn.getArgTypes().iter().rev() {
                let at = self.fieldType(a, refs)?;
                let partial = self.apply(fun, at)?;
                acc = self.apply(partial, acc)?;
            }
            Ok(acc)
        } else if tn.isTuple() {
            let mut fields = Vec::new();
            for f in tn.getTupleTypes() {
                fields.push(self.fieldType(&f, refs)?);
            }
            let cons = self.applyOperator("Tuple", &[])?;
            let unit = self.applyOperator("UnitTuple", &[])?;
            self.consList(cons, unit, &fields)
        } else {
            Err(format!(
                "the datatype field type {} is not yet ported to the adapter",
                tn.toString()
            ))
        }
    }

    /// Declares the datatypes `members`, whose constructors have the field
    /// types `fields`, under the names `names`, as one declaration: in it,
    /// they are references by name. As logos does it, the declaration lists
    /// them in an order in which each has a value built from the ones after
    /// it.
    fn declare(
        &mut self,
        members: &[TypeNode],
        names: &[cc::Term],
        fields: &[Vec<Vec<TypeNode>>],
    ) -> PathosResult<()> {
        let mut refs: HashMap<TypeNode, cc::Term> = HashMap::default();
        for (m, &name) in members.iter().zip(names) {
            let r = self.named("$emb_DatatypeTypeRef", &[name])?;
            refs.insert(m.clone(), r);
        }
        let mut bodies = Vec::with_capacity(members.len());
        let mut mrefs: Vec<Vec<Vec<usize>>> = Vec::with_capacity(members.len());
        for mfields in fields {
            let mut consTerms = Vec::new();
            let mut drefs = Vec::new();
            for cfields in mfields {
                let mut fieldTerms = Vec::new();
                let mut crefs = Vec::new();
                for ft in cfields {
                    mentions(ft, members, &mut crefs);
                    fieldTerms.push(self.fieldType(ft, &refs)?);
                }
                drefs.push(crefs);
                consTerms.push(self.list("$emb_edtc.unit", "$emb_edtc.cons", &fieldTerms)?);
            }
            mrefs.push(drefs);
            bodies.push(self.list("$emb_edt.null", "$emb_edt.sum", &consTerms)?);
        }
        let order = productiveOrder(&mrefs);
        let mut decl = self.named("$emb_edd.nil", &[])?;
        for &i in order.iter().rev() {
            decl = self.named("$emb_edd.cons", &[names[i], bodies[i], decl])?;
        }
        for (i, m) in members.iter().enumerate() {
            let sort = self.named("$emb_DatatypeType", &[names[i], decl])?;
            let mut constructors = Vec::new();
            let mut selectors = Vec::new();
            for (k, cfields) in fields[i].iter().enumerate() {
                let ki = self.nat(k)?;
                constructors.push(self.named("$emb_DtCons", &[names[i], decl, ki])?);
                let mut sels = Vec::new();
                for j in 0..cfields.len() {
                    let ji = self.nat(j)?;
                    sels.push(self.named("$emb_DtSel", &[names[i], decl, ki, ji])?);
                }
                selectors.push(sels);
            }
            self.d_datatypes.insert(
                m.clone(),
                Rc::new(DtTerms {
                    sort,
                    constructors,
                    selectors,
                }),
            );
        }
        Ok(())
    }

    /// Declares the datatype `tn`, which is not parametric, with the others
    /// of its block: the datatypes that it reaches and that reach it, which
    /// cvc5 prints as one `declare-datatypes` (PrintBenchmark).
    fn declareBlock(&mut self, tn: &TypeNode) -> PathosResult<()> {
        if tn.getDType().isParametric() {
            return Err(format!(
                "the parametric datatype {} without arguments",
                tn.toString()
            ));
        }
        let reach = connectedTypes(tn);
        // in the order of the types, which is that of their creation
        let mut members: Vec<TypeNode> = reach
            .iter()
            .filter(|d| d.isDatatype() && !d.isTuple() && !d.isParametricDatatype())
            .filter(|d| connectedTypes(d).contains(tn))
            .cloned()
            .collect();
        members.sort();
        if members.iter().any(|d| d.getDType().isParametric()) {
            return Err(format!(
                "the datatype {} is not yet ported to the adapter: its block is parametric",
                tn.toString()
            ));
        }
        let mut names = Vec::with_capacity(members.len());
        let mut fields = Vec::with_capacity(members.len());
        for m in &members {
            let dt = m.getDType();
            names.push(self.rawName(&dt.getName())?);
            let mut mfields = Vec::new();
            for k in 0..dt.getNumConstructors() {
                let c = dt.index(k);
                mfields.push((0..c.getNumArgs()).map(|j| c.getArgType(j)).collect());
            }
            fields.push(mfields);
        }
        self.d_declaring.extend(members.iter().cloned());
        let r = self.declare(&members, &names, &fields);
        for m in &members {
            self.d_declaring.remove(m);
        }
        r
    }

    /// The field types of the instance `tn` of a parametric datatype,
    /// constructor by constructor: those of its datatype with the arguments
    /// in place of the parameters.
    fn instanceFields(tn: &TypeNode) -> Vec<Vec<TypeNode>> {
        let dt = tn.getDType();
        (0..dt.getNumConstructors())
            .map(|k| dt.index(k).getInstantiatedConstructorType(tn).getArgTypes())
            .collect()
    }

    /// Declares the instance `root` of a parametric datatype, with the
    /// instances its fields need, as pathos's adapter does it
    /// (`ensure_instance`): the instances that need each other form one
    /// declaration, a declaration comes after those it refers to, and each
    /// instance is named `.par_<n>_<datatype>` in the order the instances
    /// are declared.
    ///
    /// eikon: pathos numbers the instances in the order its front end meets
    /// them in the text, and eikon in the order the channel meets them in
    /// the proof, which may differ: the names differ then by a renaming that
    /// keeps distinct instances distinct, which the meaning of a declaration
    /// does not depend on.
    fn declareInstance(&mut self, root: &TypeNode) -> PathosResult<()> {
        // the instances not declared yet that `root` reaches, with their
        // fields and the instances each one mentions
        let mut nodes: Vec<TypeNode> = vec![root.clone()];
        let mut fields: Vec<Vec<Vec<TypeNode>>> = Vec::new();
        let mut uses: Vec<Vec<TypeNode>> = Vec::new();
        let mut i = 0;
        while i < nodes.len() {
            let f = Self::instanceFields(&nodes[i]);
            let mut mentioned = Vec::new();
            for ty in f.iter().flatten() {
                mentionedInstances(ty, &mut mentioned);
            }
            for key in &mentioned {
                if !self.d_datatypes.contains_key(key) && !nodes.contains(key) {
                    if nodes.len() >= 10_000 {
                        return Err(
                            "a parametric datatype that needs too many instances".to_owned()
                        );
                    }
                    nodes.push(key.clone());
                }
            }
            fields.push(f);
            uses.push(mentioned);
            i += 1;
        }
        let n = nodes.len();
        let index = |key: &TypeNode| nodes.iter().position(|k| k == key);
        // which instance reaches which
        let mut reach = vec![vec![false; n]; n];
        for (a, row) in reach.iter_mut().enumerate() {
            let mut todo = vec![a];
            while let Some(x) = todo.pop() {
                for b in uses[x].iter().filter_map(index) {
                    if !row[b] {
                        row[b] = true;
                        todo.push(b);
                    }
                }
            }
        }
        let mut done = vec![false; n];
        while done.iter().any(|d| !d) {
            // a group of instances that need each other and nothing else
            // that is not declared
            let Some(first) = (0..n).find(|&a| {
                !done[a] && (0..n).all(|b| done[b] || !reach[a][b] || reach[b][a] || a == b)
            }) else {
                return Err("a parametric datatype whose instances have no order".to_owned());
            };
            let group: Vec<usize> = (0..n)
                .filter(|&b| !done[b] && (b == first || (reach[first][b] && reach[b][first])))
                .collect();
            let members: Vec<TypeNode> = group.iter().map(|&m| nodes[m].clone()).collect();
            let mut names = Vec::with_capacity(group.len());
            for m in &members {
                self.d_numInstances += 1;
                let name = format!(".par_{}_{}", self.d_numInstances, m.getDType().getName());
                names.push(self.rawString(&name)?);
            }
            let gfields: Vec<Vec<Vec<TypeNode>>> =
                group.iter().map(|&m| fields[m].clone()).collect();
            self.d_declaring.extend(members.iter().cloned());
            let r = self.declare(&members, &names, &gfields);
            for m in &members {
                self.d_declaring.remove(m);
            }
            r?;
            for &m in &group {
                done[m] = true;
            }
        }
        Ok(())
    }

    /// The terms that `n` is built from, which are converted before it.
    fn parts(n: &Node) -> Vec<Node> {
        match n.getKind() {
            Kind::SKOLEM => {
                let mut id = SkolemId::NONE;
                let mut cacheVal = Node::null();
                if SkolemManager::isSkolemFunction_id(&TNode::from(n), &mut id, &mut cacheVal) {
                    return Self::skolemIndices(&cacheVal);
                }
                Vec::new()
            }
            Kind::APPLY_UF => {
                let op = n.getOperator();
                let mut ps = Vec::new();
                if op.getKind() != Kind::RAW_SYMBOL {
                    ps.push(op);
                }
                // the constructor or selector that `is`, `update` and `as`
                // take is not converted (see buildDtMemberApp)
                let skip = usize::from(hasDtMemberArg(n));
                ps.extend(n.begin().skip(skip).map(Node::from));
                ps
            }
            _ => n.begin().map(Node::from).collect(),
        }
    }

    /// The indices of a skolem, which it prints with.
    fn skolemIndices(cacheVal: &Node) -> Vec<Node> {
        if cacheVal.isNull() {
            Vec::new()
        } else if cacheVal.getKind() == Kind::SEXPR {
            cacheVal.begin().map(Node::from).collect()
        } else {
            vec![cacheVal.clone()]
        }
    }

    /// The store's term for `root`, a term that the converter returned.
    pub fn convert(&mut self, root: &Node) -> PathosResult<cc::Term> {
        // terms can be deep, so no recursion: each term is visited once to
        // ask for its parts and once to be built from them
        let mut visit: Vec<(Node, bool)> = vec![(root.clone(), false)];
        while let Some((cur, built)) = visit.pop() {
            if self.d_terms.contains_key(&cur) {
                continue;
            }
            if !built {
                visit.push((cur.clone(), true));
                for p in Self::parts(&cur) {
                    if !self.d_terms.contains_key(&p) {
                        visit.push((p, false));
                    }
                }
                continue;
            }
            let t = self.build(&cur)?;
            self.d_terms.insert(cur, t);
        }
        Ok(self.d_terms[root])
    }

    /// The store's term for a part of a term, converted before.
    fn part(&self, n: &Node) -> cc::Term {
        self.d_terms[n]
    }

    /// The store's term for `n`, whose parts are converted.
    fn build(&mut self, n: &Node) -> PathosResult<cc::Term> {
        let k = n.getKind();
        match k {
            Kind::CONST_BOOLEAN => {
                let b = *n.getConst::<bool>();
                return self.d_store.boolean(b).map_err(Self::refused);
            }
            Kind::CONST_INTEGER => {
                let r = n.getConst::<Rational>().clone();
                // a numeral, `-4` when negative
                let i = Self::integer(&r.getNumerator(), n)?;
                return self
                    .d_store
                    .literal(cc::Lit::Numeral(i))
                    .map_err(Self::refused);
            }
            Kind::CONST_RATIONAL => {
                let r = n.getConst::<Rational>().clone();
                // a rational `n/d`, in lowest terms
                let q = cc::Rational::from_integers(
                    &Self::integer(&r.getNumerator(), n)?,
                    &Self::integer(&r.getDenominator(), n)?,
                )
                .ok_or_else(|| format!("the rational {} is not readable", n.toString()))?;
                return self
                    .d_store
                    .literal(cc::Lit::Rational(q))
                    .map_err(Self::refused);
            }
            Kind::CONST_BITVECTOR => {
                // a binary literal of as many bits
                let bv = n.getConst::<BitVector>();
                Self::narrowEnough(bv.getSize())?;
                let v = Self::integer(bv.getValue(), n)?;
                return self
                    .d_store
                    .literal(cc::Lit::Binary(cc::BitVec::new(bv.getSize(), &v)))
                    .map_err(Self::refused);
            }
            Kind::CONST_STRING => {
                let points = n.getConst::<CvcString>().getVec().clone();
                return self
                    .d_store
                    .literal(cc::Lit::Str(cc::EoString::from_code_points(points)))
                    .map_err(Self::refused);
            }
            Kind::SET_EMPTY => {
                // (as set.empty (Set T)), whose opaque parameter is the type
                let tn = self.convertType(&n.getType(None))?;
                return self.applyOperator("set.empty", &[tn]);
            }
            Kind::CONST_SEQUENCE => {
                // the converter makes a sequence of elements a concatenation
                // of units, so this is the empty sequence, (as seq.empty
                // (Seq T)), whose opaque parameter is the type
                if !n.getConst::<Sequence>().empty() {
                    return Err(format!(
                        "the sequence {} is not yet ported to the adapter",
                        n.toString()
                    ));
                }
                let tn = self.convertType(&n.getType(None))?;
                return self.applyOperator("seq.empty", &[tn]);
            }
            Kind::VARIABLE => {
                // a symbol of the input
                self.d_numConsts += 1;
                let id = self.nat(self.d_numConsts)?;
                let tn = self.convertType(&n.getType(None))?;
                return self.named("$emb_UConst", &[id, tn]);
            }
            Kind::SKOLEM => {
                let mut id = SkolemId::NONE;
                let mut cacheVal = Node::null();
                // the converter keeps only the skolems whose id it handles
                if !SkolemManager::isSkolemFunction_id(&TNode::from(n), &mut id, &mut cacheVal) {
                    return Err(format!("the skolem {} is not handled", n.toString()));
                }
                let name = format!("@{id}");
                if EoNodeConverter::getHandledSkolemIdOfName(&name).is_none() {
                    return Err(format!("the skolem {} is not handled", n.toString()));
                }
                if id == SkolemId::BV_EMPTY {
                    // (define @bv_empty () (eo::to_bin 0 0))
                    return self
                        .d_store
                        .literal(Self::bvNil(BvNil::Empty, &n.getType(None), n)?)
                        .map_err(Self::refused);
                }
                let args: Vec<cc::Term> = Self::skolemIndices(&cacheVal)
                    .iter()
                    .map(|i| self.part(i))
                    .collect();
                return self.applyOperator(&name, &args);
            }
            Kind::RAW_SYMBOL => {
                if let Some(tn) = self.d_tproc.getTypeOfTypeAsNode(n) {
                    return self.convertType(&tn);
                }
                let name = n.getName();
                return match name.as_str() {
                    "@list.nil" => self.applyOperator("$eo_List_nil", &[]),
                    "tuple.unit" => self.applyOperator("tuple.unit", &[]),
                    _ => match self.buildDtApp(n, &name, &[])? {
                        // a constructor without arguments
                        Some(t) => Ok(t),
                        None => Err(format!(
                            "the symbol {name} is not yet ported to the adapter"
                        )),
                    },
                };
            }
            Kind::APPLY_UF if hasDtMemberArg(n) => {
                return self.buildDtMemberApp(n);
            }
            Kind::APPLY_UF => {
                let op = n.getOperator();
                let args: Vec<cc::Term> = n.begin().map(|c| self.part(&Node::from(c))).collect();
                return match op.getKind() {
                    // a function of the input
                    Kind::VARIABLE => {
                        let mut acc = self.part(&op);
                        for a in args {
                            acc = self.apply(acc, a)?;
                        }
                        Ok(acc)
                    }
                    // an applied skolem function prints as its definition
                    // followed by the arguments
                    Kind::SKOLEM => {
                        let mut acc = self.part(&op);
                        for a in args {
                            acc = self.apply(acc, a)?;
                        }
                        Ok(acc)
                    }
                    // an application that the converter made
                    Kind::RAW_SYMBOL => self.buildInternalApp(n, &op.getName(), &args),
                    // a constructor annotated with its type, applied
                    Kind::APPLY_UF if isAnnotatedConstructor(&op) => {
                        let mut acc = self.part(&op);
                        for a in args {
                            acc = self.apply(acc, a)?;
                        }
                        Ok(acc)
                    }
                    _ => Err(format!(
                        "the application {} is not yet ported to the adapter",
                        n.toString()
                    )),
                };
            }
            _ => {}
        }
        if k == Kind::CONST_BITVECTOR_SYMBOLIC {
            let args: Vec<cc::Term> = n.begin().map(|c| self.part(&Node::from(c))).collect();
            return self.buildSymbolicBv(&args);
        }
        let Some(name) = kindOperator(k) else {
            return Err(format!(
                "the term {} is not yet ported to the adapter",
                n.toString()
            ));
        };
        let args: Vec<cc::Term> = n.begin().map(|c| self.part(&Node::from(c))).collect();
        self.buildOperatorApp(n, name, &args)
    }

    /// The store's term for `n`, an application of the operator `name` of
    /// the signature to the terms `args`, built as its attribute asks.
    fn buildOperatorApp(
        &mut self,
        n: &Node,
        name: &str,
        args: &[cc::Term],
    ) -> PathosResult<cc::Term> {
        let Some(attr) = operatorAttr(name) else {
            return Err(format!(
                "the operator {name} is not yet ported to the adapter"
            ));
        };
        if isArithOperator(name) {
            // the signature's T is one type: mixed arithmetic is refused
            let tn = n[0].getType(None);
            if !tn.isRealOrInt() || n.begin().any(|c| c.getType(None) != tn) {
                return Err(format!(
                    "the mixed arithmetic term {} is not yet ported to the adapter",
                    n.toString()
                ));
            }
        }
        match attr {
            Attr::None => self.applyOperator(name, args),
            Attr::Binary => {
                if args.len() != 2 {
                    return Err(format!("{name} with {} arguments", args.len()));
                }
                self.applyOperator(name, args)
            }
            Attr::RightAssoc => {
                // applied to one or two arguments, the application is an
                // ordinary one; to more, it is folded from the right
                let Some((&last, rest)) = args.split_last() else {
                    return Err(format!("{name} with no arguments"));
                };
                if rest.is_empty() {
                    return self.applyOperator(name, args);
                }
                let mut acc = last;
                for &a in rest.iter().rev() {
                    acc = self.applyOperator(name, &[a, acc])?;
                }
                Ok(acc)
            }
            Attr::RightAssocNil(nil) => {
                // Ethos's front end, and pathos's, cons one argument onto the
                // nil too: cvc5 prints a list witness of one element, of a
                // RARE rule's list variable, as `(and t)`, which is
                // `(and t true)`
                if args.is_empty() {
                    return Err(format!("{name} with no arguments"));
                }
                let cons = self.applyOperator(name, &[])?;
                let nil = self.d_store.boolean(nil).map_err(Self::refused)?;
                self.consList(cons, nil, args)
            }
            Attr::RightAssocNilArith(one) => {
                // as for `and` and `or`, and the nil is the zero (the one)
                // of the type of the first argument
                if args.is_empty() {
                    return Err(format!("{name} with no arguments"));
                }
                let cons = self.applyOperator(name, &[])?;
                let nil = Self::arithNil(&n[0].getType(None), one, n)?;
                let nil = self.d_store.literal(nil).map_err(Self::refused)?;
                self.consList(cons, nil, args)
            }
            Attr::Minus => match args.len() {
                1 => self.applyOperator("$eoo_-.2", args),
                2 => self.applyOperator(name, args),
                _ => Err(format!("{name} with {} arguments", args.len())),
            },
            Attr::ArgList => {
                if args.len() < 2 {
                    return Err(format!("{name} with {} arguments", args.len()));
                }
                let list = self.typedList(&n[0].getType(None), args)?;
                self.applyOperator(name, &[list])
            }
            Attr::RightAssocNilBv(nil) => {
                // the front end conses one argument onto the nil as well
                if args.is_empty() {
                    return Err(format!("{name} with no arguments"));
                }
                let cons = self.applyOperator(name, &[])?;
                let nil = Self::bvNil(nil, &n[0].getType(None), n)?;
                let nil = self.d_store.literal(nil).map_err(Self::refused)?;
                self.consList(cons, nil, args)
            }
            Attr::RightAssocNilSeq => {
                // the nil is ($seq_empty (Seq T)) for the type of the first
                // argument: "" for String, (as seq.empty (Seq T)) otherwise;
                // one argument is consed onto it as well
                if args.is_empty() {
                    return Err(format!("{name} with no arguments"));
                }
                let cons = self.applyOperator(name, &[])?;
                let nil = self.seqNil(&n[0].getType(None), n)?;
                self.consList(cons, nil, args)
            }
            Attr::RightAssocNilRe(nil) => {
                // the front end conses one argument onto the nil as well
                if args.is_empty() {
                    return Err(format!("{name} with no arguments"));
                }
                let cons = self.applyOperator(name, &[])?;
                let nil = match nil {
                    // (define @re.empty () (str.to_re ""))
                    ReNil::Empty => {
                        let empty = self
                            .d_store
                            .literal(cc::Lit::Str(cc::EoString::from_code_points(Vec::new())))
                            .map_err(Self::refused)?;
                        self.applyOperator("str.to_re", &[empty])?
                    }
                    ReNil::All => self.applyOperator("re.all", &[])?,
                    ReNil::None => self.applyOperator("re.none", &[])?,
                };
                self.consList(cons, nil, args)
            }
        }
    }

    /// The nil of `str.++` for the type `tn` of its first argument,
    /// `($seq_empty (Seq T))`: the literal `""` for `String`, and `(as
    /// seq.empty (Seq T))`, whose opaque parameter is the type, for another
    /// sequence type.
    fn seqNil(&mut self, tn: &TypeNode, n: &Node) -> PathosResult<cc::Term> {
        if tn.isString() {
            self.d_store
                .literal(cc::Lit::Str(cc::EoString::from_code_points(Vec::new())))
                .map_err(Self::refused)
        } else if tn.isSequence() {
            let t = self.convertType(tn)?;
            self.applyOperator("seq.empty", &[t])
        } else {
            Err(format!(
                "the term {} is not yet ported to the adapter",
                n.toString()
            ))
        }
    }

    /// `(@bv v w)`, which the signature defines as `(int_to_bv w v)`.
    fn buildSymbolicBv(&mut self, args: &[cc::Term]) -> PathosResult<cc::Term> {
        if args.len() != 2 {
            return Err("@bv takes a value and a width".to_owned());
        }
        self.applyOperator("int_to_bv", &[args[1], args[0]])
    }

    /// The nil `nil` of a bit-vector operator, for the type `tn` of the
    /// first argument.
    fn bvNil(nil: BvNil, tn: &TypeNode, n: &Node) -> PathosResult<cc::Lit> {
        if nil == BvNil::Empty {
            return Ok(cc::Lit::Binary(cc::BitVec::new(
                0,
                &cc::Integer::from(0usize),
            )));
        }
        if !tn.isBitVector() {
            return Err(format!(
                "the term {} is not yet ported to the adapter",
                n.toString()
            ));
        }
        let m = tn.getBitVectorSize();
        Self::narrowEnough(m)?;
        let v = match nil {
            BvNil::Zero => Integer::from(0),
            BvNil::One => Integer::from(1),
            // 2^m - 1
            _ => Integer::from(1).multiplyByPow2(m) - Integer::from(1),
        };
        Ok(cc::Lit::Binary(cc::BitVec::new(m, &Self::integer(&v, n)?)))
    }

    /// The store's term for `n`, an application of the symbol `name` that
    /// the converter made, to the terms `args`.
    fn buildInternalApp(
        &mut self,
        n: &Node,
        name: &str,
        args: &[cc::Term],
    ) -> PathosResult<cc::Term> {
        match name {
            // The explicit application (_ f a1 ... an), e.g. when f is
            // (as C T). Pathos binds _ to APPLY in pathos-elab's State.
            "_" => {
                let Some((&f, rest)) = args.split_first() else {
                    return Err("explicit application requires an operator".to_owned());
                };
                let mut acc = f;
                for &a in rest {
                    acc = self.apply(acc, a)?;
                }
                Ok(acc)
            }
            "@list" => {
                let cons = self.applyOperator("$eo_List_cons", &[])?;
                let nil = self.applyOperator("$eo_List_nil", &[])?;
                self.consList(cons, nil, args)
            }
            "@tlist" => self.typedList(&n[0].getType(None), args),
            "@bv" => self.buildSymbolicBv(args),
            // (tuple t1 ... tn) (`:right-assoc-nil tuple.unit`) conses its
            // arguments onto tuple.unit, one too
            "tuple" => {
                let cons = self.applyOperator("tuple", &[])?;
                let nil = self.applyOperator("tuple.unit", &[])?;
                self.consList(cons, nil, args)
            }
            // (tuple.select i t) and (tuple.update i t s), whose index is
            // the opaque parameter
            "tuple.select" | "tuple.update" => self.applyOperator(name, args),
            "@var" => {
                // (@var "x" T) is (eo::var "x" T)
                if args.len() != 2 {
                    return Err("@var takes a name and a type".to_owned());
                }
                self.named("$emb_Var", args)
            }
            "@const" => {
                // (@const i T), a skolem with no proof support: the
                // signature's constant of type T, opaque in i and T
                if args.len() != 2 {
                    return Err("@const takes an index and a type".to_owned());
                }
                self.applyOperator("@const", args)
            }
            // a skolem whose indices the converter changed, applied as the
            // skolem prints, to its indices
            _ if EoNodeConverter::getHandledSkolemIdOfName(name).is_some() => {
                self.applyOperator(name, args)
            }
            _ => match self.buildDtApp(n, name, args)? {
                // a constructor or a selector of a datatype, applied
                Some(t) => Ok(t),
                // an operator that the printer applies by name, as it does
                // in the witness terms of a DSL_REWRITE step
                None => self.buildOperatorApp(n, name, args),
            },
        }
    }

    /// The store's term for `n`, an application of the constructor or the
    /// selector `name` of a datatype to `args`, if `n` is one: the converter
    /// names them by their symbols, which the printer writes. A constructor
    /// is that of the type of `n` (an instance's, when it is parametric)
    /// named `name` that takes arguments of the types of `n`'s; a selector
    /// is that of the type of its argument named `name`. A name that two
    /// constructors or two selectors share is refused.
    fn buildDtApp(
        &mut self,
        n: &Node,
        name: &str,
        args: &[cc::Term],
    ) -> PathosResult<Option<cc::Term>> {
        let tn = n.getType(None);
        if tn.isDatatype() && !tn.isTuple() {
            let dt = tn.getDType();
            let argTypes: Vec<TypeNode> = n.begin().map(|c| c.getType(None)).collect();
            let found: Vec<usize> = (0..dt.getNumConstructors())
                .filter(|&k| {
                    let c = dt.index(k);
                    c.getConstructor().toString() == name
                        && c.getInstantiatedConstructorType(&tn).getArgTypes() == argTypes
                })
                .collect();
            if found.len() > 1 {
                return Err(format!(
                    "the constructor {name} of {} is not unique",
                    tn.toString()
                ));
            }
            if let Some(&k) = found.first() {
                let mut acc = self.datatypeTerms(&tn)?.constructors[k];
                for &a in args {
                    acc = self.apply(acc, a)?;
                }
                return Ok(Some(acc));
            }
        }
        if n.getNumChildren() == 1 {
            let at = n[0].getType(None);
            if at.isDatatype() && !at.isTuple() {
                let dt = at.getDType();
                let mut found = Vec::new();
                for k in 0..dt.getNumConstructors() {
                    let c = dt.index(k);
                    for j in 0..c.getNumArgs() {
                        if c.index(j).getSelector().toString() == name {
                            found.push((k, j));
                        }
                    }
                }
                if found.len() > 1 {
                    return Err(format!(
                        "the selector {name} of {} is not unique",
                        at.toString()
                    ));
                }
                if let Some(&(k, j)) = found.first() {
                    let sel = self.datatypeTerms(&at)?.selectors[k][j];
                    return Ok(Some(self.apply(sel, args[0])?));
                }
            }
        }
        Ok(None)
    }

    /// The terms of the datatype `tn` for the constructor or the selector
    /// `member`, which must be of its datatype.
    fn dtTermsFor(&mut self, tn: &TypeNode, member: &Node) -> PathosResult<Rc<DtTerms>> {
        if !tn.isDatatype()
            || tn.isTuple()
            || DType::datatypeOf(&TNode::from(member)).getTypeNode() != tn.getDType().getTypeNode()
        {
            return Err(format!(
                "{} is used at the type {}, which is not of its datatype",
                member.toString(),
                tn.toString()
            ));
        }
        self.datatypeTerms(tn)
    }

    /// The store's term for `n`, an application of `is`, `update` or `as`
    /// that the converter made, whose first argument is a constructor or a
    /// selector: `(is C t)`, the signature's `is` with the constructor of
    /// the type of `t` as its opaque parameter, applied to `t`;
    /// `(update s t u)`, likewise with the selector; and `(as C T)`, the
    /// constructor of `T`, which is the type of `n`, or the range of its
    /// type when `n` is applied. A tuple's tester takes `tuple` or
    /// `tuple.unit`, symbols of the signature.
    fn buildDtMemberApp(&mut self, n: &Node) -> PathosResult<cc::Term> {
        let name = n.getOperator().getName();
        let member = Node::from(&n[0]);
        let rest: Vec<cc::Term> = n
            .begin()
            .skip(1)
            .map(|c| self.part(&Node::from(c)))
            .collect();
        match name.as_str() {
            "is" => {
                if n.getNumChildren() != 2 {
                    return Err("is takes a constructor and a term".to_owned());
                }
                let index = if member.getKind() == Kind::RAW_SYMBOL {
                    let cname = member.getName();
                    if cname != "tuple" && cname != "tuple.unit" {
                        return Err(format!("the tester of {cname}"));
                    }
                    self.applyOperator(&cname, &[])?
                } else {
                    let terms = self.dtTermsFor(&n[1].getType(None), &member)?;
                    terms.constructors[DType::indexOf(&TNode::from(&member))]
                };
                self.applyOperator("is", &[index, rest[0]])
            }
            "update" => {
                if n.getNumChildren() != 3 {
                    return Err("update takes a selector and two terms".to_owned());
                }
                let terms = self.dtTermsFor(&n[1].getType(None), &member)?;
                let k = DType::cindexOf(&TNode::from(&member));
                let j = DType::indexOf(&TNode::from(&member));
                let sel = terms.selectors[k][j];
                self.applyOperator("update", &[sel, rest[0], rest[1]])
            }
            _ => {
                // (as C T): T is the type that the converter made a symbol
                // of, which must be that of the application
                let tn = n.getType(None);
                let inst = if tn.isFunction() {
                    tn.getRangeType()
                } else {
                    tn.clone()
                };
                if n.getNumChildren() != 2
                    || self.d_tproc.getTypeOfTypeAsNode(&Node::from(&n[1])) != Some(inst.clone())
                {
                    return Err(format!("the annotation {} is not readable", n.toString()));
                }
                let terms = self.dtTermsFor(&inst, &member)?;
                Ok(terms.constructors[DType::indexOf(&TNode::from(&member))])
            }
        }
    }

    /// Push the assumption or step `i` onto the checker's state.
    fn push(&mut self, i: usize) {
        self.d_positions.insert(i, self.d_stack.len());
        self.d_stack.push(i);
    }

    /// The indices of the premises in the checker's state, counted back from
    /// its last assumption or step.
    fn premiseIndices(&mut self, premises: &[usize]) -> PathosResult<cc::Term> {
        let mut indices = Vec::with_capacity(premises.len());
        for p in premises {
            let pos = *self
                .d_positions
                .get(p)
                .ok_or_else(|| format!("the premise @p{p} is not in scope"))?;
            let index = self.nat(self.d_stack.len() - pos - 1)?;
            indices.push(index);
        }
        self.list("$emb_indl.nil", "$emb_indl.cons", &indices)
    }

    fn assume(&mut self, n: &Node, i: usize, isPush: bool) -> PathosResult<()> {
        let f = self.convert(n)?;
        if isPush {
            let cmd = self.named("$emb_cmd.assume_push", &[f])?;
            self.d_commands.push(cmd);
            self.d_pushHeights.push(self.d_stack.len());
        } else {
            if !self.d_commands.is_empty() {
                // a proof is its assumptions and then the steps that refute
                // them
                return Err("an assumption after the first proof step".to_owned());
            }
            self.d_assumptions.push(f);
        }
        self.push(i);
        Ok(())
    }

    fn step(
        &mut self,
        rname: &str,
        n: &Node,
        i: usize,
        premises: &[usize],
        args: &[Node],
        isPop: bool,
    ) -> PathosResult<()> {
        // the hyphens of a rule's name are underscores in the checker's
        let rule = format!("$emb_r.{}", rname.replace('-', "_"));
        let rule = Constructor::from_name(&rule)
            .ok_or_else(|| format!("the CPC signature has no rule {rname}"))?;
        let rule = self.d_store.construct(rule, &[]).map_err(Self::refused)?;
        let mut cargs = Vec::with_capacity(args.len());
        for a in args {
            cargs.push(self.convert(a)?);
        }
        let cargs = self.list("$emb_al.nil", "$emb_al.cons", &cargs)?;
        let indices = self.premiseIndices(premises)?;
        let name = if isPop {
            "$emb_cmd.step_pop"
        } else {
            "$emb_cmd.step"
        };
        let cmd = self.named(name, &[rule, cargs, indices])?;
        self.d_commands.push(cmd);
        if !n.isNull() {
            // the checker compares what the rule gives with what the step
            // states
            let f = self.convert(n)?;
            let cmd = self.named("$emb_cmd.check_proven", &[f])?;
            self.d_commands.push(cmd);
        }
        if isPop {
            // a step-pop takes away everything from its assume-push on
            let height = self
                .d_pushHeights
                .pop()
                .ok_or_else(|| "a step-pop without an assume-push".to_owned())?;
            while self.d_stack.len() > height {
                if let Some(j) = self.d_stack.pop() {
                    self.d_positions.remove(&j);
                }
            }
        }
        self.push(i);
        Ok(())
    }
}

impl EoPrintChannel for EoPathosChannel<'_> {
    fn printNode(&mut self, _n: &Node) {
        // the printer prints terms only within assumptions and steps
    }

    fn printTypeNode(&mut self, _tn: &TypeNode) {
        // likewise
    }

    fn printAssume(&mut self, n: &Node, i: usize, isPush: bool) {
        if self.d_error.is_some() {
            return;
        }
        let r = self.assume(n, i, isPush);
        self.fail(r);
    }

    fn printStep(
        &mut self,
        rname: &str,
        n: &Node,
        i: usize,
        premises: &[usize],
        args: &[Node],
        isPop: bool,
    ) {
        if self.d_error.is_some() {
            return;
        }
        let r = self.step(rname, n, i, premises, args, isPop);
        self.fail(r);
    }

    fn printTrustStep(
        &mut self,
        r: ProofRule,
        _n: &Node,
        _i: usize,
        _premises: &[usize],
        _args: &[Node],
        _conc: &Node,
    ) {
        self.fail(Err(format!("the proof has a trusted step ({r})")));
    }
}
