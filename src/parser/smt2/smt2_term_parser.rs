//! Port of src/parser/smt2/smt2_term_parser.{h,cpp}.
//!
//! Term parser for smt2
//!
//! eikon: the lexer and the state, which the parser owns, are reached
//! through `Weak` pointers (docs/porting.md, "Mutual references"). A
//! grammar is returned by value, as it shares its internal grammar with its
//! copies; `parseGrammarOrNull` returns `None` for cvc5's null pointer.
//!
//! Not ported, as safe mode excludes what they parse (docs/porting.md,
//! "Safe mode decides the scope"): `match` terms (the contexts `MATCH_HEAD`
//! and `MATCH_NEXT_CASE` and `parseMatchCasePattern`), so that `match` is
//! an unexpected token; finite-field literals (`FIELD_LITERAL`, which
//! eikon's lexer does not make); the indexed operator `nullable.lift`; and
//! the parameter `isCo` of `parseDatatypesDef`, which only
//! `declare-codatatype(s)` sets. The `Trace` statements are not ported
//! (docs/porting.md, "Not built").

use std::rc::{Rc, Weak};

use eikon::Assert;
use eikon::base::pointer::Pointer;
use eikon::include::cvc5::cvc5::{DatatypeDecl, Grammar, Sort, Term};
use eikon::include::cvc5::cvc5_kind::Kind;

use crate::lexer::Lexer;
use crate::parse_op::ParseOp;
use crate::parser_state::ParserState;
use crate::parser_utils::{
    CHECK_DECLARED, CHECK_NONE, CHECK_UNDECLARED, DeclarationCheck, SYM_SORT, SYM_VARIABLE,
    SymbolType,
};
use crate::smt2::smt2_lexer::Smt2Lexer;
use crate::smt2::smt2_state::Smt2State;
use crate::tokens::Token;

/// Definition of state identifiers when parsing terms
///
/// This is required for non-recursive parsing of terms. Note that in SMT-LIB,
/// terms generally are of the form (...anything not involving terms... <term>*)
/// However, let-terms and terms appearing within attributes
/// for term annotations (e.g. quantifier patterns) are exceptions to this.
/// Thus, in the main parsing loop in parseTerm below, we require tracking
/// the context we are in, which dictates how to setup parsing the term after
/// the current one.
///
/// In each state, the stack contains a topmost ParseOp `op` and a list of
/// arguments `args`, which give a recipe for the term we are parsing. The data
/// in these depend on the context we are in, as documented below.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ParseCtx {
    /// NEXT_ARG: in context (<op> <term>* <term>
    /// `op` specifies the operator we parsed.
    /// `args` contain the accumulated list of arguments.
    NEXT_ARG,
    /// CLOSURE_NEXT_ARG: in context (<closure> <variable_list> <term>* <term>
    /// `op` specifies the (closure) operator we parsed.
    /// `args` contain the variable list and the accumulated list of arguments.
    CLOSURE_NEXT_ARG,
    /// Let bindings
    ///
    /// LET_NEXT_BIND: in context (let (<binding>* (<symbol> <term>
    /// `op` contains:
    /// - d_name: the name of last bound variable.
    ///
    /// LET_BODY: in context (let (<binding>*) <term>
    LET_NEXT_BIND,
    LET_BODY,
    /// Term annotations
    ///
    /// TERM_ANNOTATE_BODY: in context (! <term>
    ///
    /// TERM_ANNOTATE_NEXT_ATTR: in context (! <term> <attr>* <keyword> <term_spec>
    /// where notice that <term_spec> may be a term or a list of terms.
    /// `op` contains:
    /// - d_expr: the body of the term annotation.
    /// - d_kind: the kind to apply to the current <term_spec> (if any).
    ///
    /// `args` contain the accumulated patterns or quantifier attributes.
    TERM_ANNOTATE_BODY,
    TERM_ANNOTATE_NEXT_ATTR,
}

/// The smt2 term parser, which parses terms, sorts, symbol expressions
/// and other miscellaneous expressions from the SMT2 language. It reads
/// from the given lexer.
pub struct Smt2TermParser<'a> {
    /// The lexer
    d_lex: Weak<Smt2Lexer>,
    /// The state
    d_state: Weak<Smt2State<'a>>,
}

impl<'a> Smt2TermParser<'a> {
    pub fn new(lex: &Rc<Smt2Lexer>, state: &Rc<Smt2State<'a>>) -> Smt2TermParser<'a> {
        Smt2TermParser {
            d_lex: Rc::downgrade(lex),
            d_state: Rc::downgrade(state),
        }
    }

    /// Parses an SMT-LIB term <term>
    pub fn parseTerm(&self) -> Term {
        let d_lex = self.d_lex.get();
        let d_state = self.d_state.get();
        // the last parsed term
        let mut ret = Term::default();
        // a request was made to update the current parse context
        let mut needsUpdateCtx = false;
        // the last token we read
        let mut tok: Token;
        // The stack(s) containing the parse context, and the recipe for the
        // current we are building.
        let mut xstack: Vec<ParseCtx> = Vec::new();
        let mut tstack: Vec<(ParseOp, Vec<Term>)> = Vec::new();
        // Let bindings, dynamically allocated for each let in scope.
        let mut letBinders: Vec<Vec<(String, Term)>> = Vec::new();
        let slv = d_state.getSolver();
        let tm = slv.getTermManager();
        loop {
            Assert!(tstack.len() == xstack.len());
            // At this point, we are ready to parse the next term
            tok = d_lex.nextToken();
            match tok {
                // ------------------- open paren
                Token::LPAREN_TOK => {
                    tok = d_lex.nextToken();
                    match tok {
                        Token::AS_TOK => {
                            // a standalone qualified identifier
                            let op = self.continueParseQualifiedIdentifier(false);
                            ret = op.d_expr;
                            if ret.isNull() || op.d_kind == Kind::INTERNAL_KIND {
                                d_lex.parseError("Unexpected qualified identifier", None);
                            }
                        }
                        Token::INDEX_TOK => {
                            // a standalone indexed symbol
                            let op = self.continueParseIndexedIdentifier(false);
                            ret = op.d_expr;
                            if ret.isNull() {
                                d_lex.parseError("Unexpected indexed symbol", None);
                            }
                        }
                        Token::LPAREN_TOK => {
                            tok = d_lex.nextToken();
                            match tok {
                                Token::AS_TOK => {
                                    // a qualified identifier operator
                                    let op = self.continueParseQualifiedIdentifier(true);
                                    xstack.push(ParseCtx::NEXT_ARG);
                                    tstack.push((op, Vec::new()));
                                }
                                Token::INDEX_TOK => {
                                    // an indexed identifier operator
                                    let op = self.continueParseIndexedIdentifier(true);
                                    xstack.push(ParseCtx::NEXT_ARG);
                                    tstack.push((op, Vec::new()));
                                }
                                _ => {
                                    d_lex.unexpectedTokenError(
                                        tok,
                                        "Expected SMT-LIBv2 qualified indentifier",
                                    );
                                }
                            }
                        }
                        Token::LET_TOK => {
                            xstack.push(ParseCtx::LET_NEXT_BIND);
                            tstack.push((ParseOp::default(), Vec::new()));
                            needsUpdateCtx = true;
                            letBinders.push(Vec::new());
                        }
                        // eikon: not cvc5's case of MATCH_TOK, as safe mode
                        // excludes `match`; it is an unexpected token.
                        Token::ATTRIBUTE_TOK => {
                            xstack.push(ParseCtx::TERM_ANNOTATE_BODY);
                            tstack.push((ParseOp::default(), Vec::new()));
                        }
                        Token::SYMBOL | Token::QUOTED_SYMBOL => {
                            // function identifier
                            let op = ParseOp {
                                d_name: self.tokenStrToSymbol(tok),
                                ..Default::default()
                            };
                            let mut args: Vec<Term> = Vec::new();
                            if d_state.isClosure(&op.d_name) {
                                // if it is a closure, immediately read the bound variable list
                                d_state.pushScope(None);
                                let sortedVarNames = self.parseSortedVarList();
                                if sortedVarNames.is_empty() {
                                    d_lex.parseError(
                                        "Expected non-empty sorted variable list",
                                        None,
                                    );
                                }
                                let freshBinders = d_state.usingFreshBinders();
                                // If freshBinders is false, we set fresh to false here. This
                                // means that (x Int) appearing in a quantified formula always
                                // constructs the same variable.
                                // We use the context-dependent version of this method since we
                                // may have to account for variables that have appeared in let
                                // binders to ensure our let bindings do not lead to variable
                                // capturing.
                                let vs = d_state.bindBoundVarsCtx(
                                    &sortedVarNames,
                                    &letBinders,
                                    Some(freshBinders),
                                );
                                let vl = tm.mkTerm(Kind::VARIABLE_LIST, &vs);
                                args.push(vl);
                                xstack.push(ParseCtx::CLOSURE_NEXT_ARG);
                            } else {
                                xstack.push(ParseCtx::NEXT_ARG);
                            }
                            tstack.push((op, args));
                        }
                        Token::UNTERMINATED_QUOTED_SYMBOL => {
                            d_lex.parseError("Expected SMT-LIBv2 operator", Some(true));
                        }
                        _ => {
                            d_lex.unexpectedTokenError(tok, "Expected SMT-LIBv2 operator");
                        }
                    }
                }
                // ------------------- close paren
                Token::RPAREN_TOK => {
                    // should only be here if we are expecting arguments
                    if tstack.is_empty()
                        || (*xstack.last().unwrap() != ParseCtx::NEXT_ARG
                            && *xstack.last().unwrap() != ParseCtx::CLOSURE_NEXT_ARG)
                    {
                        d_lex.unexpectedTokenError(tok, "Mismatched parentheses in SMT-LIBv2 term");
                    }
                    // Construct the application term specified by tstack.back()
                    let (op, args) = tstack.last_mut().unwrap();
                    ret = d_state.applyParseOp(op, args);
                    // process the scope change if a closure
                    if *xstack.last().unwrap() == ParseCtx::CLOSURE_NEXT_ARG {
                        // if we were a closure, pop a scope
                        d_state.popScope();
                    }
                    // pop the stack
                    tstack.pop();
                    xstack.pop();
                }
                // ------------------- base cases
                Token::SYMBOL | Token::QUOTED_SYMBOL => {
                    let name = self.tokenStrToSymbol(tok);
                    ret = d_state.getVariable(&name);
                    // getVariable returns null if the symbol is overloaded
                    if ret.isNull() {
                        d_lex.parseError("Overloaded constants must be type cast.", None);
                    }
                }
                Token::UNTERMINATED_QUOTED_SYMBOL => {
                    d_lex.parseError("Expected SMT-LIBv2 term", Some(true));
                }
                Token::INTEGER_LITERAL => {
                    ret = d_state.mkRealOrIntFromNumeral(&d_lex.tokenStr());
                }
                Token::DECIMAL_LITERAL => {
                    ret = tm.mkReal(&d_lex.tokenStr());
                }
                Token::RATIONAL_LITERAL => {
                    ret = tm.mkReal(&d_lex.tokenStr());
                }
                Token::HEX_LITERAL => {
                    let hexStr = d_lex.tokenStr();
                    let hexStr = &hexStr[2..];
                    ret = tm.mkBitVector_str((hexStr.len() * 4) as u32, hexStr, 16);
                }
                Token::BINARY_LITERAL => {
                    let binStr = d_lex.tokenStr();
                    let binStr = &binStr[2..];
                    ret = tm.mkBitVector_str(binStr.len() as u32, binStr, 2);
                }
                Token::STRING_LITERAL => {
                    let mut s = d_lex.tokenStr();
                    self.unescapeString(&mut s);
                    ret = d_state.mkStringLiteral(&s);
                }
                _ => {
                    d_lex.unexpectedTokenError(tok, "Expected SMT-LIBv2 term");
                }
            }

            // Based on the current context, setup next parsed term.
            // We do this only if a context is allocated (!tstack.empty()) and we
            // either just finished parsing a term (!ret.isNull()), or otherwise have
            // indicated that we need to update the context (needsUpdateCtx).
            while !tstack.is_empty() && (!ret.isNull() || needsUpdateCtx) {
                needsUpdateCtx = false;
                match *xstack.last().unwrap() {
                    // ------------------------- argument lists
                    ParseCtx::NEXT_ARG | ParseCtx::CLOSURE_NEXT_ARG => {
                        Assert!(!ret.isNull());
                        // add it to the list of arguments and clear
                        tstack.last_mut().unwrap().1.push(std::mem::take(&mut ret));
                    }
                    // ------------------------- let terms
                    ParseCtx::LET_NEXT_BIND => {
                        // if we parsed a term, process it as a binding
                        if !ret.isNull() {
                            Assert!(!letBinders.is_empty());
                            let bs = letBinders.last_mut().unwrap();
                            // add binding from the symbol to ret
                            bs.push((
                                tstack.last().unwrap().0.d_name.clone(),
                                std::mem::take(&mut ret),
                            ));
                            // close the current binding
                            d_lex.eatToken(Token::RPAREN_TOK);
                        } else {
                            // eat the opening left parenthesis of the binding list
                            d_lex.eatToken(Token::LPAREN_TOK);
                        }
                        // see if there is another binding
                        if d_lex.eatTokenChoice(Token::LPAREN_TOK, Token::RPAREN_TOK) {
                            // (, another binding: setup parsing the next term
                            // get the symbol and store in the ParseOp
                            tstack.last_mut().unwrap().0.d_name =
                                self.parseSymbol(Some(CHECK_NONE), Some(SYM_VARIABLE));
                        } else {
                            // ), we are now looking for the body of the let
                            *xstack.last_mut().unwrap() = ParseCtx::LET_BODY;
                            // push scope
                            d_state.pushScope(None);
                            // implement the bindings
                            Assert!(!letBinders.is_empty());
                            let bs = letBinders.last().unwrap();
                            for b in bs {
                                d_state.defineVar(&b.0, &b.1, None);
                            }
                        }
                    }
                    ParseCtx::LET_BODY => {
                        // the let body is the returned term
                        d_lex.eatToken(Token::RPAREN_TOK);
                        xstack.pop();
                        tstack.pop();
                        // pop scope
                        d_state.popScope();
                        // Done with the binders now. We clear this only at this point since
                        // the let binders may to pertinent to avoid illegal substitutions
                        // from lets.
                        letBinders.pop();
                    }
                    // ------------------------- annotated terms
                    ParseCtx::TERM_ANNOTATE_BODY => {
                        // save ret as the expression and clear
                        tstack.last_mut().unwrap().0.d_expr = std::mem::take(&mut ret);
                        // now parse attribute list
                        *xstack.last_mut().unwrap() = ParseCtx::TERM_ANNOTATE_NEXT_ATTR;
                        needsUpdateCtx = true;
                        // ensure there is at least one attribute
                        tok = d_lex.peekToken();
                        if tok == Token::RPAREN_TOK {
                            d_lex.parseError(
                                "Expecting at least one attribute for term annotation.",
                                None,
                            );
                        }
                    }
                    ParseCtx::TERM_ANNOTATE_NEXT_ATTR => {
                        if !ret.isNull() {
                            // if we got here, we either:
                            // (1) parsed a single term (the current ParseOp::d_kind was set)
                            // (2) a list of terms in a nested context.
                            let top = tstack.last_mut().unwrap();
                            if top.0.d_kind != Kind::NULL_TERM {
                                // if (1), apply d_kind to the argument and reset d_kind
                                ret = tm.mkTerm(top.0.d_kind, &[ret]);
                                top.0.d_kind = Kind::NULL_TERM;
                            }
                            top.1.push(std::mem::take(&mut ret));
                        }
                        // see if there is another keyword
                        if d_lex.eatTokenChoice(Token::KEYWORD, Token::RPAREN_TOK) {
                            let key = d_lex.tokenStr();
                            // Based on the keyword, determine the context.
                            // Set needsUpdateCtx to true if we are finished parsing the
                            // current attribute.
                            let mut attrKind = Kind::NULL_TERM;
                            let mut attrValue = Term::default();
                            if key == ":inst-add-to-pool" {
                                attrKind = Kind::INST_ADD_TO_POOL;
                            } else if key == ":quant-inst-max-level" {
                                // a numeral
                                d_lex.eatToken(Token::INTEGER_LITERAL);
                                attrValue = tm.mkInteger(&d_lex.tokenStr());
                            } else if key == ":named" {
                                Assert!(!tstack.last().unwrap().0.d_expr.isNull());
                                // expression is the body of the term annotation
                                let sym =
                                    self.parseSymbol(Some(CHECK_UNDECLARED), Some(SYM_VARIABLE));
                                let expr = tstack.last().unwrap().0.d_expr.clone();
                                d_state.notifyNamedExpression(&expr, &sym);
                                needsUpdateCtx = true;
                            } else if key == ":no-pattern" {
                                // a single term, set the current kind
                                tstack.last_mut().unwrap().0.d_kind = Kind::INST_NO_PATTERN;
                            } else if key == ":pattern" {
                                attrKind = Kind::INST_PATTERN;
                            } else if key == ":pool" {
                                attrKind = Kind::INST_POOL;
                            } else if key == ":qid" {
                                let sym = self.parseSymbol(Some(CHECK_NONE), Some(SYM_VARIABLE));
                                // must create a variable whose name is the name of the quantified
                                // formula, not a string.
                                attrValue = tm.mkConst(&tm.getBooleanSort(), Some(&sym));
                            } else if key == ":skolem-add-to-pool" {
                                attrKind = Kind::SKOLEM_ADD_TO_POOL;
                            } else {
                                // warn that the attribute is not supported
                                d_state.attributeNotSupported(&d_lex.tokenStr());
                                tok = d_lex.nextToken();
                                // We don't know whether to expect an attribute value. Thus,
                                // we will either see keyword (the next attribute), rparen
                                // (the term annotation is finished), or else parse as generic
                                // symbolic expression for the current attribute.
                                match tok {
                                    Token::KEYWORD | Token::RPAREN_TOK => {
                                        // finished with this attribute, go to the next one if it
                                        // exists.
                                        d_lex.reinsertToken(tok);
                                    }
                                    _ => {
                                        // ignore the symbolic expression that follows
                                        d_lex.reinsertToken(tok);
                                        self.parseSymbolicExpr();
                                        // will parse another attribute
                                    }
                                }
                                needsUpdateCtx = true;
                            }
                            if attrKind != Kind::NULL_TERM {
                                // e.g. `:pattern (t1 ... tn)`, where we have parsed `:pattern (`
                                d_lex.eatToken(Token::LPAREN_TOK);
                                // Corner case: the list of terms is empty. This is a legal
                                // pattern in SMT-LIB, and hence we ignore it, for other
                                // attributes we throw an error.
                                if d_lex.peekToken() == Token::RPAREN_TOK {
                                    if attrKind == Kind::INST_PATTERN {
                                        // silently ignores
                                        d_lex.eatToken(Token::RPAREN_TOK);
                                    } else {
                                        d_lex.parseError(
                                            "Expecting at least one term in annotation.",
                                            None,
                                        );
                                    }
                                    needsUpdateCtx = true;
                                } else {
                                    // Will parse list as arguments to the kind + closing
                                    // parenthesis.
                                    let op = ParseOp::new(Some(attrKind));
                                    tstack.push((op, Vec::new()));
                                    xstack.push(ParseCtx::NEXT_ARG);
                                }
                            } else if !attrValue.isNull() {
                                // if we constructed a term as the attribute value, make into
                                // an INST_ATTRIBUTE and add it to args
                                let keyName = &key[1..];
                                let keyword = tm.mkString(keyName, None);
                                let iattr = tm.mkTerm(Kind::INST_ATTRIBUTE, &[keyword, attrValue]);
                                tstack.last_mut().unwrap().1.push(iattr);
                                needsUpdateCtx = true;
                            }
                        }
                        // if we instead saw a RPAREN_TOK, we are finished
                        else {
                            Assert!(!tstack.last().unwrap().0.d_expr.isNull());
                            // finished parsing attributes, we will return the original term
                            ret = tstack.last().unwrap().0.d_expr.clone();
                            let mut ipl = Term::default();
                            // if args non-empty, construct an instantiation pattern list
                            if !tstack.last().unwrap().1.is_empty() {
                                ipl = tm.mkTerm(Kind::INST_PATTERN_LIST, &tstack.last().unwrap().1);
                            }
                            xstack.pop();
                            tstack.pop();
                            // If we constructed an instantiation pattern list, it should have
                            // been a quantified formula body. Check the next scope up.
                            if !ipl.isNull() {
                                if tstack.is_empty()
                                    || *xstack.last().unwrap() != ParseCtx::CLOSURE_NEXT_ARG
                                    || tstack.last().unwrap().1.len() != 1
                                {
                                    d_lex.parseError(
                                        "Patterns and quantifier attributes should be applied to \
                                         quantified formula bodies only.",
                                        None,
                                    );
                                }
                                // Push ret and the instantiation pattern list and clear. We
                                // wait for the closing parenthesis, which should follow.
                                let top = tstack.last_mut().unwrap();
                                top.1.push(std::mem::take(&mut ret));
                                top.1.push(ipl);
                            }
                        }
                    }
                }
            }
            // otherwise ret will be returned
            if tstack.is_empty() {
                break;
            }
        }
        ret
    }

    /// Parses parentheses-enclosed term list (<term>*)
    pub fn parseTermList(&self) -> Vec<Term> {
        let d_lex = self.d_lex.get();
        d_lex.eatToken(Token::LPAREN_TOK);
        let mut terms: Vec<Term> = Vec::new();
        let mut tok = d_lex.nextToken();
        while tok != Token::RPAREN_TOK {
            d_lex.reinsertToken(tok);
            let t = self.parseTerm();
            terms.push(t);
            tok = d_lex.nextToken();
        }
        terms
    }

    /// Parses an SMT-LIB symbolic expr. A symbolic expression has the syntax:
    /// <sexpr> := (<sexpr>*) | <symbol> | <spec_constant>
    /// The returned term has AST that consists of applications of SEXPR (for the
    /// first case of the BNF) and constant strings (for the latter two cases).
    pub fn parseSymbolicExpr(&self) -> Term {
        let d_lex = self.d_lex.get();
        let d_state = self.d_state.get();
        let mut ret = Term::default();
        let mut tok: Token;
        let mut sstack: Vec<Vec<Term>> = Vec::new();
        let slv = d_state.getSolver();
        let tm = slv.getTermManager();
        let dummyType = tm.getBooleanSort();
        loop {
            tok = d_lex.nextToken();
            match tok {
                // ------------------- open paren
                Token::LPAREN_TOK => {
                    sstack.push(Vec::new());
                }
                // ------------------- close paren
                Token::RPAREN_TOK => {
                    if sstack.is_empty() {
                        d_lex.unexpectedTokenError(
                            tok,
                            "Mismatched parentheses in SMT-LIBv2 s-expression",
                        );
                    }
                    ret = tm.mkTerm(Kind::SEXPR, sstack.last().unwrap());
                    // pop the stack
                    sstack.pop();
                }
                Token::EOF_TOK => {
                    d_lex.parseError("Expected SMT-LIBv2 s-expression", None);
                }
                // ------------------- base case
                _ => {
                    // note that there are no tokens that are forbidden here
                    let str = d_lex.tokenStr();
                    ret = tm.mkVar(&dummyType, Some(&str));
                }
            }
            if !ret.isNull() {
                // add it to the list and reset ret
                if let Some(top) = sstack.last_mut() {
                    top.push(std::mem::take(&mut ret));
                }
                // otherwise it will be returned
            }
            if sstack.is_empty() {
                break;
            }
        }
        Assert!(!ret.isNull());
        ret
    }

    /// Parse an SMT-LIB sort <sort>
    pub fn parseSort(&self) -> Sort {
        let d_lex = self.d_lex.get();
        let d_state = self.d_state.get();
        let mut ret = Sort::default();
        let mut tok: Token;
        let mut sstack: Vec<(String, Vec<Sort>)> = Vec::new();
        loop {
            tok = d_lex.nextToken();
            match tok {
                // ------------------- open paren
                Token::LPAREN_TOK => {
                    tok = d_lex.nextToken();
                    match tok {
                        Token::INDEX_TOK => {
                            // a standalone indexed symbol
                            let name = self.parseSymbol(Some(CHECK_NONE), Some(SYM_SORT));
                            let numerals = self.parseNumeralList();
                            d_lex.eatToken(Token::RPAREN_TOK);
                            ret = d_state.getIndexedSort(&name, &numerals);
                        }
                        Token::SYMBOL | Token::QUOTED_SYMBOL => {
                            // sort constructor identifier
                            let name = self.tokenStrToSymbol(tok);
                            // open a new stack frame
                            sstack.push((name, Vec::new()));
                        }
                        _ => {
                            // NOTE: it is possible to have sorts e.g.
                            // ((_ FixedSizeList 4) Real) where tok would be LPAREN_TOK here.
                            // However, we have no such examples in cvc5 currently.
                            d_lex.unexpectedTokenError(tok, "Expected SMT-LIBv2 sort constructor");
                        }
                    }
                }
                // ------------------- close paren
                Token::RPAREN_TOK => {
                    if sstack.is_empty() {
                        d_lex.unexpectedTokenError(tok, "Mismatched parentheses in SMT-LIBv2 sort");
                    }
                    // Construct the (parametric) sort specified by sstack.back()
                    let (name, args) = sstack.last().unwrap();
                    ret = d_state.getParametricSort(name, args);
                    // pop the stack
                    sstack.pop();
                }
                // ------------------- a simple (defined or builtin) sort
                Token::SYMBOL | Token::QUOTED_SYMBOL => {
                    let name = self.tokenStrToSymbol(tok);
                    ret = d_state.getSort(&name);
                }
                _ => {
                    d_lex.unexpectedTokenError(tok, "Expected SMT-LIBv2 sort");
                }
            }
            if !ret.isNull() {
                // add it to the list and reset ret
                if let Some(top) = sstack.last_mut() {
                    top.1.push(std::mem::take(&mut ret));
                }
                // otherwise it will be returned
            }
            if sstack.is_empty() {
                break;
            }
        }
        Assert!(!ret.isNull());
        ret
    }

    /// Parses parentheses-enclosed sort list (<sort>*)
    pub fn parseSortList(&self) -> Vec<Sort> {
        let d_lex = self.d_lex.get();
        d_lex.eatToken(Token::LPAREN_TOK);
        let mut sorts: Vec<Sort> = Vec::new();
        let mut tok = d_lex.nextToken();
        while tok != Token::RPAREN_TOK {
            d_lex.reinsertToken(tok);
            let s = self.parseSort();
            sorts.push(s);
            tok = d_lex.nextToken();
        }
        sorts
    }

    /// Parse parentheses-enclosed sorted variable list of the form:
    /// ((<symbol> <sort>)*)
    pub fn parseSortedVarList(&self) -> Vec<(String, Sort)> {
        let d_lex = self.d_lex.get();
        let mut varList: Vec<(String, Sort)> = Vec::new();
        d_lex.eatToken(Token::LPAREN_TOK);
        // while the next token is LPAREN, exit if RPAREN
        while d_lex.eatTokenChoice(Token::LPAREN_TOK, Token::RPAREN_TOK) {
            let name = self.parseSymbol(Some(CHECK_NONE), Some(SYM_VARIABLE));
            let t = self.parseSort();
            varList.push((name, t));
            d_lex.eatToken(Token::RPAREN_TOK);
        }
        varList
    }

    /// Parse symbol, which returns the string of the parsed symbol if the next
    /// token is a valid smt2 symbol.
    ///
    /// @param check Specifies whether to check if the symbol is already declared
    /// or not declared,
    /// @param type The type of symbol we are expecting (variable or sort).
    pub fn parseSymbol(
        &self,
        check: Option<DeclarationCheck>,
        r#type: Option<SymbolType>,
    ) -> String {
        let check = check.unwrap_or(CHECK_NONE);
        let r#type = r#type.unwrap_or(SYM_VARIABLE);
        let d_lex = self.d_lex.get();
        let d_state = self.d_state.get();
        let tok = d_lex.nextToken();
        let id = self.tokenStrToSymbol(tok);
        // run the check
        if !d_state.isAbstractValue(&id) {
            // if an abstract value, SolverEngine handles declaration
            d_state.checkDeclaration(&id, check, Some(r#type), None);
        }
        id
    }

    /// Parse parentheses-enclosed symbol list.
    /// Expects to parse '(<symbol>*)', where '<symbol>' is parsed by the above
    /// method.
    pub fn parseSymbolList(
        &self,
        check: Option<DeclarationCheck>,
        r#type: Option<SymbolType>,
    ) -> Vec<String> {
        let d_lex = self.d_lex.get();
        d_lex.eatToken(Token::LPAREN_TOK);
        let mut symbols: Vec<String> = Vec::new();
        let mut tok = d_lex.nextToken();
        while tok != Token::RPAREN_TOK {
            d_lex.reinsertToken(tok);
            let sym = self.parseSymbol(check, r#type);
            symbols.push(sym);
            tok = d_lex.nextToken();
        }
        symbols
    }

    /// Parses ':X', returns 'X'
    pub fn parseKeyword(&self) -> String {
        let d_lex = self.d_lex.get();
        d_lex.eatToken(Token::KEYWORD);
        let s = d_lex.tokenStr();
        // strip off the initial colon
        s[1..].to_owned()
    }

    /// Parse grammar, SyGuS 2.1 <GrammarDef>, which has syntax:
    ///
    /// <GrammarDef> := ((<symbol> <sort>)^n+1) (<GroupedRuleList>^n+1)
    /// <GroupedRuleList> := (<symbol> <Sort> (<GTerm>+))
    /// where <GTerm> is a term that additionally allows the SyGuS-specific
    /// grammar rules for Constant and Variable.
    pub fn parseGrammar(&self, sygusVars: &[Term]) -> Grammar {
        let d_lex = self.d_lex.get();
        let d_state = self.d_state.get();
        // We read a sorted variable list ((<symbol> <sort>)^n+1)
        let sortedVarNames = self.parseSortedVarList();
        // non-terminal symbols in the pre-declaration are locally scoped
        d_state.pushScope(None);
        let mut ntSyms: Vec<Term> = Vec::new();
        for i in &sortedVarNames {
            d_state.checkDeclaration(&i.0, CHECK_UNDECLARED, Some(SYM_SORT), None);
            // make the non-terminal symbol, which will be parsed as an ordinary
            // free variable.
            let nts = d_state.bindBoundVar(&i.0, &i.1, None);
            ntSyms.push(nts);
        }
        let ret = d_state.mkGrammar(sygusVars, &ntSyms);
        // Parse (<GroupedRuleList>^n+1)
        d_lex.eatToken(Token::LPAREN_TOK);
        for i in 0..ntSyms.len() {
            // start the non-terminal definition
            d_lex.eatToken(Token::LPAREN_TOK);
            let name = self.parseSymbol(Some(CHECK_DECLARED), Some(SYM_VARIABLE));
            let t = self.parseSort();
            // check that it matches sortedVarNames
            if sortedVarNames[i].0 != name {
                let sse = format!(
                    "Grouped rule listing {name} does not match the name (in order) from the predeclaration ({}).\n",
                    sortedVarNames[i].0
                );
                d_lex.parseError(&sse, None);
            }
            if sortedVarNames[i].1 != t {
                let sse = format!(
                    "Type for grouped rule listing {name} does not match the type (in order) from the predeclaration ({}).\n",
                    sortedVarNames[i].1
                );
                d_lex.parseError(&sse, None);
            }
            // read the grouped rule listing (<GTerm>+)
            d_lex.eatToken(Token::LPAREN_TOK);
            let mut tok = d_lex.nextToken();
            while tok != Token::RPAREN_TOK {
                // Lookahead for Constant/Variable.
                let mut parsedGTerm = false;
                if tok == Token::LPAREN_TOK {
                    let tok2 = d_lex.nextToken();
                    if tok2 == Token::SYMBOL {
                        let tokenStr = d_lex.tokenStr();
                        if tokenStr == "Constant" || tokenStr == "Variable" {
                            // the sort must match the type of the non-terminal
                            let ts = self.parseSort();
                            if ts != t {
                                let sse = format!(
                                    "Type {ts} of ({tokenStr} {ts}) does not match the type of non-terminal {name} ({t}).\n"
                                );
                                d_lex.parseError(&sse, None);
                            }
                        }
                        if tokenStr == "Constant" {
                            ret.addAnyConstant(&ntSyms[i]);
                            d_lex.eatToken(Token::RPAREN_TOK);
                            parsedGTerm = true;
                        } else if tokenStr == "Variable" {
                            ret.addAnyVariable(&ntSyms[i]);
                            d_lex.eatToken(Token::RPAREN_TOK);
                            parsedGTerm = true;
                        } else {
                            // Did not process tok2.
                            d_lex.reinsertToken(tok2);
                        }
                    } else {
                        // Did not process tok2.
                        d_lex.reinsertToken(tok2);
                    }
                }
                if !parsedGTerm {
                    // We did not process tok. Note that Lex::d_peeked may contain
                    // {tok2, LPAREN_TOK} or {tok}.
                    d_lex.reinsertToken(tok);
                    // parse ordinary term
                    let e = self.parseTerm();
                    ret.addRule(&ntSyms[i], &e);
                }
                tok = d_lex.nextToken();
            }
            // finish the non-terminal
            d_lex.eatToken(Token::RPAREN_TOK);
        }
        d_lex.eatToken(Token::RPAREN_TOK);
        // pop scope from the pre-declaration
        d_state.popScope();
        ret
    }

    /// Parse optional grammar <GrammarDef>?, return null if a grammar was not
    /// parsed.
    pub fn parseGrammarOrNull(&self, sygusVars: &[Term]) -> Option<Grammar> {
        let t = self.d_lex.get().peekToken();
        // note that we assume that the grammar is not present if the input continues
        // with anything other than left parenthesis.
        if t != Token::LPAREN_TOK {
            return None;
        }
        Some(self.parseGrammar(sygusVars))
    }

    /// Parse integer numeral
    pub fn parseIntegerNumeral(&self) -> u32 {
        self.d_lex.get().eatToken(Token::INTEGER_LITERAL);
        self.tokenStrToUnsigned()
    }

    /// Return the unsigned for the current token string.
    fn tokenStrToUnsigned(&self) -> u32 {
        let d_lex = self.d_lex.get();
        // forbid leading zeroes if in strict mode
        let token = d_lex.tokenStr();
        if d_lex.isStrict() && token.len() > 1 && token.starts_with('0') {
            d_lex.parseError("Numerals with leading zeroes are forbidden", None);
        }
        if token.len() > 1 && token.starts_with('-') {
            d_lex.parseError("Negative numerals are forbidden in indices", None);
        }
        self.d_state.get().parseStringToUnsigned(&token)
    }

    /// Return the string content of the current token string when interpreted
    /// as the given token, e.g. return`abc` for token string `|abc|` where
    /// tok is QUOTED_SYMBOL.
    fn tokenStrToSymbol(&self, tok: Token) -> String {
        let d_lex = self.d_lex.get();
        match tok {
            Token::SYMBOL => d_lex.tokenStr(),
            Token::QUOTED_SYMBOL => {
                let id = d_lex.tokenStr();
                // strip off the quotes
                id[1..id.len() - 1].to_owned()
            }
            Token::UNTERMINATED_QUOTED_SYMBOL => {
                d_lex.parseError("Expected SMT-LIBv2 symbol", Some(true));
            }
            _ => {
                d_lex.unexpectedTokenError(tok, "Expected SMT-LIBv2 symbol");
            }
        }
    }

    /// Parse numeral list without parentheses
    pub fn parseNumeralList(&self) -> Vec<String> {
        let d_lex = self.d_lex.get();
        let mut numerals: Vec<String> = Vec::new();
        let mut tok = d_lex.nextToken();
        while tok == Token::INTEGER_LITERAL {
            numerals.push(d_lex.tokenStr());
            tok = d_lex.nextToken();
        }
        d_lex.reinsertToken(tok);
        numerals
    }

    /// Parse datatype def '<datatype_dec>', not parentheses enclosed. The syntax
    /// for datatype declarations is:
    ///
    /// datatype_dec :=
    ///   (<constructor_dec>+) | (par (<symbol>+) (<constructor_dec>+))
    /// constructor_dec := (<symbol> (<symbol> <sort>)∗)
    pub fn parseDatatypesDef(&self, dnames: &[String], arities: &[usize]) -> Vec<DatatypeDecl> {
        let d_lex = self.d_lex.get();
        let d_state = self.d_state.get();
        Assert!(dnames.len() == arities.len() || (dnames.len() == 1 && arities.is_empty()));
        let tm = d_state.getSolver().getTermManager();
        let mut dts: Vec<DatatypeDecl> = Vec::new();
        d_state.pushScope(None);
        // Declare the datatypes that are currently being defined as unresolved
        // types. If we do not know the arity of the datatype yet, we wait to
        // define it until parsing the preamble of its body, which may optionally
        // involve `par`. This is limited to the case of single datatypes defined
        // via declare-datatype, and hence no datatype body is parsed without
        // having all types declared. This ensures we can parse datatypes with
        // nested recursion, e.g. datatypes D having a subfield type
        // (Array Int D).
        for i in 0..dnames.len() {
            if i >= arities.len() {
                // do not know the arity yet
                continue;
            }
            d_state.mkUnresolvedType_arity(&dnames[i], arities[i]);
        }
        // while we get another datatype declaration, or close the list
        let mut tok = d_lex.nextToken();
        while tok == Token::LPAREN_TOK {
            let mut params: Vec<Sort> = Vec::new();
            let i = dts.len();
            if i >= dnames.len() {
                d_lex.parseError("Too many datatypes defined in this block.", None);
            }
            tok = d_lex.nextToken();
            let mut pushedScope = false;
            if tok == Token::PAR_TOK {
                pushedScope = true;
                d_state.pushScope(None);
                let symList = self.parseSymbolList(Some(CHECK_UNDECLARED), Some(SYM_SORT));
                if symList.is_empty() {
                    d_lex.parseError("Expected non-empty parameter list", None);
                }
                for sym in &symList {
                    d_state.checkReservedSymbol(sym);
                    params.push(d_state.mkSort(sym));
                }
                dts.push(tm.mkDatatypeDecl_params(&dnames[i], &params));
            } else {
                d_lex.reinsertToken(tok);
                // we will parse the parentheses-enclosed construct list below
                d_lex.reinsertToken(Token::LPAREN_TOK);
                dts.push(tm.mkDatatypeDecl_params(&dnames[i], &params));
            }
            if i >= arities.len() {
                // if the arity is not yet fixed, declare it as an unresolved type
                d_state.mkUnresolvedType_arity(&dnames[i], params.len());
            } else if params.len() != arities[i] {
                // if the arity was fixed by prelude and is not equal to the number of
                // parameters
                d_lex.parseError("Wrong number of parameters for datatype.", None);
            }
            // read constructor definition list, populate into the current datatype
            self.parseConstructorDefinitionList(dts.last().unwrap());
            if pushedScope {
                d_lex.eatToken(Token::RPAREN_TOK);
                d_state.popScope();
            }
            tok = d_lex.nextToken();
        }
        if dts.len() != dnames.len() {
            d_lex.unexpectedTokenError(tok, "Wrong number of datatypes provided.");
        }
        d_lex.reinsertToken(tok);
        d_state.popScope();
        dts
    }

    /// Parse constructor definition list, add to declaration type. The expected
    /// syntax is '(<constructor_dec>+)'.
    fn parseConstructorDefinitionList(&self, r#type: &DatatypeDecl) {
        let d_lex = self.d_lex.get();
        let d_state = self.d_state.get();
        d_lex.eatToken(Token::LPAREN_TOK);
        let tm = d_state.getSolver().getTermManager();
        // parse another constructor or close the list
        while d_lex.eatTokenChoice(Token::LPAREN_TOK, Token::RPAREN_TOK) {
            let name = self.parseSymbol(Some(CHECK_NONE), Some(SYM_VARIABLE));
            d_state.checkReservedSymbol(&name);
            let ctor = tm.mkDatatypeConstructorDecl(&name);
            // parse another selector or close the current constructor
            while d_lex.eatTokenChoice(Token::LPAREN_TOK, Token::RPAREN_TOK) {
                let id = self.parseSymbol(Some(CHECK_NONE), Some(SYM_SORT));
                d_state.checkReservedSymbol(&id);
                let t = self.parseSort();
                ctor.addSelector(&id, &t);
                d_lex.eatToken(Token::RPAREN_TOK);
            }
            // make the constructor
            r#type.addConstructor(&ctor);
        }
    }

    /// Matches a string, and (optionally) strips off the quotes/unescapes the
    /// string when `unescape` is set to true.
    pub fn parseStr(&self, unescape: bool) -> String {
        let d_lex = self.d_lex.get();
        d_lex.eatToken(Token::STRING_LITERAL);
        let mut s = d_lex.tokenStr();
        if unescape {
            self.unescapeString(&mut s);
        }
        s
    }

    /// Unescape string, which updates s based on processing escape sequences
    /// as defined in SMT2.
    ///
    /// eikon: cvc5 rejects a character above 127 that `isprint` does not
    /// accept; in the "C" locale, which cvc5 does not change, that is every
    /// one.
    fn unescapeString(&self, s: &mut String) {
        // strip off the quotes
        s.remove(0);
        s.pop();
        if !s.is_ascii() {
            self.d_lex.get().parseError(
                "Extended/unprintable characters are not \
                 part of SMT-LIB, and they must be encoded \
                 as escape sequences",
                None,
            );
        }
        *s = s.replace("\"\"", "\"");
    }

    /// Continue parse indexed identifier, we've parsed '(_ ', now parse
    /// remainder '<symbol> <index>+)' and return the result.
    fn continueParseIndexedIdentifier(&self, isOperator: bool) -> ParseOp {
        let d_lex = self.d_lex.get();
        let d_state = self.d_state.get();
        let mut p = ParseOp::default();
        let name = self.parseSymbol(Some(CHECK_NONE), Some(SYM_VARIABLE));
        // parse the list of numerals or symbols
        let mut symbols: Vec<String> = Vec::new();
        let mut numerals: Vec<u32> = Vec::new();
        // we currently only have symbols that are indexed by only numerals, or
        // are indexed by a symbol, followed by combinations of symbols/numerals.
        let mut tok = d_lex.nextToken();
        while tok != Token::RPAREN_TOK {
            match tok {
                Token::INTEGER_LITERAL => {
                    if symbols.is_empty() {
                        numerals.push(self.tokenStrToUnsigned());
                    } else {
                        // If we parsed a symbol, treat the remaining indices as symbols
                        // This is required for parsing fmf.card.
                        symbols.push(d_lex.tokenStr());
                    }
                }
                Token::SYMBOL | Token::HEX_LITERAL => {
                    // (_ char <hex_literal>) expects a hex literal
                    symbols.push(d_lex.tokenStr());
                }
                Token::QUOTED_SYMBOL => {
                    symbols.push(self.tokenStrToSymbol(tok));
                }
                _ => {
                    d_lex.unexpectedTokenError(
                        tok,
                        "Expected index while parsing indexed identifier",
                    );
                }
            }
            tok = d_lex.nextToken();
        }
        if numerals.is_empty() && symbols.is_empty() {
            d_lex.parseError(&format!("No indices provided for symbol {name}"), None);
        }
        // if indexed by numerals
        if !numerals.is_empty() {
            if !isOperator {
                // resolve the index constant
                p.d_expr = d_state.mkIndexedConstant(&name, &numerals);
            } else {
                // In some cases, we don't know which kind to use until we know the type
                // of the arguments, which is the case for:
                // - (_ tuple.select n) and (_ tuple.update n)
                // For consistency, we always construct the op lazily.
                p.d_name = name;
                p.d_indices = numerals;
                p.d_kind = Kind::UNDEFINED_KIND;
            }
        }
        // otherwise, indexed by symbols
        else if !isOperator {
            // handles:
            // - char indexed by HEX
            p.d_expr = d_state.mkIndexedConstant_symbols(&name, &symbols);
        } else {
            // handles:
            // - testers and updaters indexed by constructor names
            let k = d_state.getIndexedOpKind(&name);
            if k != Kind::APPLY_UPDATER && k != Kind::APPLY_TESTER {
                d_lex.parseError(&format!("Unexpected indexed symbol {name}"), None);
            }
            if symbols.len() != 1 {
                d_lex.parseError(&format!("Unexpected number of indices for {name}"), None);
            }
            p.d_kind = k;
            p.d_name = symbols.swap_remove(0);
        }
        p
    }

    /// Continue parse qualified identifier, we've parsed '(as ', now parse
    /// remainder '<identifier> <type>)' and return the result.
    fn continueParseQualifiedIdentifier(&self, isOperator: bool) -> ParseOp {
        let d_lex = self.d_lex.get();
        let mut op = ParseOp::default();
        let mut tok = d_lex.nextToken();
        match tok {
            Token::LPAREN_TOK => {
                tok = d_lex.nextToken();
                match tok {
                    Token::INDEX_TOK => {
                        op = self.continueParseIndexedIdentifier(isOperator);
                    }
                    _ => {
                        d_lex.unexpectedTokenError(
                            tok,
                            "Expected (indexed) identifier while \
                             parsing qualified identifier",
                        );
                    }
                }
            }
            Token::SYMBOL | Token::QUOTED_SYMBOL => {
                op.d_name = self.tokenStrToSymbol(tok);
            }
            Token::UNTERMINATED_QUOTED_SYMBOL => {
                d_lex.parseError(
                    "Expected identifier while parsing qualified identifier",
                    Some(true),
                );
            }
            _ => {
                d_lex.unexpectedTokenError(
                    tok,
                    "Expected identifier while parsing qualified identifier",
                );
            }
        }
        // parse a sort
        let r#type = self.parseSort();
        // close parentheses
        d_lex.eatToken(Token::RPAREN_TOK);
        // apply the type ascription to the parsed op
        self.d_state
            .get()
            .parseOpApplyTypeAscription(&mut op, &r#type);
        op
    }
}
