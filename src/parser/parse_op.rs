//! Port of src/parser/parse_op.{h,cpp}.
//!
//! Definitions of parsed operators.
//!
//! cvc5 declares `ParseOp` in namespace `cvc5`, not `cvc5::parser`; here it
//! is in the parser's crate, as every file of src/parser/.

use std::fmt;

use eikon::include::cvc5::cvc5::Term;
use eikon::include::cvc5::cvc5_kind::Kind;

/// A parsed operator
///
/// The purpose of this struct is to store information regarding a parsed term
/// that might not be ready to associate with an expression.
///
/// While parsing terms in smt2, we may store a combination of one or more of
/// the following to track how to process this term:
/// (1) A kind.
/// (2) A string name.
/// (3) An expression expr.
///
/// Examples:
///
/// - For declared functions f that we have not yet looked up in a symbol table,
///   we store (2). We may store a name in a state if f is overloaded and we have
///   not yet parsed its arguments to know how to disambiguate f.
/// - For tuple selectors (_ tuple_select n), we store (1) and (3). Kind is set
///   to APPLY_SELECTOR, and expr is set to n, which is to be interpreted by the
///   caller as the n^th generic tuple selector. We do this since there is no
///   AST expression representing generic tuple select, and we do not have enough
///   type information at this point to know the type of the tuple we will be
///   selecting from.
/// - For array constant specifications (as const (Array T1 T2)), we store (1)
///   and (3), where kind is set to INTERNAL_KIND and expr is set to a placeholder
///   variable of type (Array T1 T2).
///   When parsing this as an operator e.g. ((as const (Array T1 T2)) t), we
///   interpret this operator by converting the next parsed constant of type T2 to
///   an Array of type (Array T1 T2) over that constant.
#[derive(Clone, Debug)]
pub struct ParseOp {
    /// The kind associated with the parsed operator, if it exists
    pub d_kind: Kind,
    /// The name associated with the parsed operator, if it exists
    pub d_name: String,
    /// The expression associated with the parsed operator, if it exists
    pub d_expr: Term,
    /// The indices if the operator is indexed, but cvc5::Op is the null operator.
    /// This is the case for operator symbols that cannot be resolved to a kind
    /// without parsing the arguments. This is currently only the case for
    /// `to_fp`.
    pub d_indices: Vec<u32>,
}

impl ParseOp {
    /// `ParseOp(cvc5::Kind k = cvc5::Kind::NULL_TERM)`
    pub fn new(k: Option<Kind>) -> ParseOp {
        ParseOp {
            d_kind: k.unwrap_or(Kind::NULL_TERM),
            d_name: String::new(),
            d_expr: Term::default(),
            d_indices: Vec::new(),
        }
    }
}

impl Default for ParseOp {
    fn default() -> Self {
        ParseOp::new(None)
    }
}

impl PartialEq for ParseOp {
    /// Return true if this is equal to 'p'.
    fn eq(&self, p: &ParseOp) -> bool {
        self.d_kind == p.d_kind
            && self.d_name == p.d_name
            && self.d_expr == p.d_expr
            && self.d_indices == p.d_indices
    }
}

impl fmt::Display for ParseOp {
    fn fmt(&self, os: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut out = String::new();
        out.push_str("(ParseOp");
        if !self.d_expr.isNull() {
            out.push_str(&format!(" :expr {}", self.d_expr));
        }
        if self.d_kind != Kind::NULL_TERM {
            out.push_str(&format!(" :kind {}", self.d_kind));
        }
        if !self.d_name.is_empty() {
            out.push_str(&format!(" :name {}", self.d_name));
        }
        if !self.d_indices.is_empty() {
            out.push_str(" :indices [");
            let mut first = true;
            for index in &self.d_indices {
                if !first {
                    out.push_str(", ");
                }
                first = false;
                out.push_str(&index.to_string());
            }
            out.push(']');
        }
        out.push(')');
        os.write_str(&out)
    }
}
