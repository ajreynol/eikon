//! Port of src/parser/smt2/smt2_cmd_parser.{h,cpp}.
//!
//! The smt2 command parser.
//!
//! eikon: the lexer, the state and the term parser, which the parser owns,
//! are reached through `Weak` pointers (docs/porting.md, "Mutual
//! references"). `parseNextCommand` returns `None` for cvc5's null command.
//!
//! Not ported, as safe mode excludes what they declare (docs/porting.md,
//! "Safe mode decides the scope"): `declare-codatatype` and
//! `declare-codatatypes` (codatatypes) and `declare-heap` (separation
//! logic), which are not in the table of commands, so that each is an
//! unexpected symbol. The `Trace` statements are not ported (docs/porting.md,
//! "Not built").

use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use eikon::Assert;
use eikon::base::pointer::Pointer;
use eikon::include::cvc5::cvc5::{Sort, Term};
use eikon::include::cvc5::cvc5_types::modes;

use crate::commands::*;
use crate::lexer::Lexer;
use crate::parser_state::ParserState;
use crate::parser_utils::{CHECK_NONE, CHECK_UNDECLARED, SYM_SORT, SYM_VARIABLE};
use crate::smt2::smt2_lexer::Smt2Lexer;
use crate::smt2::smt2_state::Smt2State;
use crate::smt2::smt2_term_parser::Smt2TermParser;
use crate::tokens::Token;

/// The smt2 command parser, which parses commands. It reads from the given
/// lexer, and relies on a term parser for parsing terms in the body of commands.
pub struct Smt2CmdParser<'a> {
    /// The lexer
    d_lex: Weak<Smt2Lexer>,
    /// The state
    d_state: Weak<Smt2State<'a>>,
    /// The term parser
    d_tparser: Weak<Smt2TermParser<'a>>,
    /// Map strings to tokens
    d_table: BTreeMap<String, Token>,
}

impl<'a> Smt2CmdParser<'a> {
    pub fn new(
        lex: &Rc<Smt2Lexer>,
        state: &Rc<Smt2State<'a>>,
        tparser: &Rc<Smt2TermParser<'a>>,
    ) -> Smt2CmdParser<'a> {
        let mut d_table = BTreeMap::new();
        let mut add = |s: &str, t: Token| {
            d_table.insert(s.to_owned(), t);
        };
        // initialize the command tokens
        add("assert", Token::ASSERT_TOK);
        add("check-sat-assuming", Token::CHECK_SAT_ASSUMING_TOK);
        add("check-sat", Token::CHECK_SAT_TOK);
        add("declare-const", Token::DECLARE_CONST_TOK);
        add("declare-datatypes", Token::DECLARE_DATATYPES_TOK);
        add("declare-datatype", Token::DECLARE_DATATYPE_TOK);
        add("declare-fun", Token::DECLARE_FUN_TOK);
        add("declare-sort", Token::DECLARE_SORT_TOK);
        add("declare-sort-parameter", Token::DECLARE_SORT_PARAMETER_TOK);
        add("define-const", Token::DEFINE_CONST_TOK);
        add("define-funs-rec", Token::DEFINE_FUNS_REC_TOK);
        add("define-fun-rec", Token::DEFINE_FUN_REC_TOK);
        add("define-fun", Token::DEFINE_FUN_TOK);
        add("define-sort", Token::DEFINE_SORT_TOK);
        add("echo", Token::ECHO_TOK);
        add("exit", Token::EXIT_TOK);
        add("get-assertions", Token::GET_ASSERTIONS_TOK);
        add("get-assignment", Token::GET_ASSIGNMENT_TOK);
        add("get-info", Token::GET_INFO_TOK);
        add("get-model", Token::GET_MODEL_TOK);
        add("get-option", Token::GET_OPTION_TOK);
        add("get-proof", Token::GET_PROOF_TOK);
        add("get-timeout-core", Token::GET_TIMEOUT_CORE_TOK);
        add(
            "get-timeout-core-assuming",
            Token::GET_TIMEOUT_CORE_ASSUMING_TOK,
        );
        add("get-unsat-assumptions", Token::GET_UNSAT_ASSUMPTIONS_TOK);
        add("get-unsat-core", Token::GET_UNSAT_CORE_TOK);
        add("get-unsat-core-lemmas", Token::GET_UNSAT_CORE_LEMMAS_TOK);
        add("get-value", Token::GET_VALUE_TOK);
        add(
            "get-model-domain-elements",
            Token::GET_MODEL_DOMAIN_ELEMENTS_TOK,
        );
        add("pop", Token::POP_TOK);
        add("push", Token::PUSH_TOK);
        add("reset-assertions", Token::RESET_ASSERTIONS_TOK);
        add("reset", Token::RESET_TOK);
        add("set-info", Token::SET_INFO_TOK);
        add("set-logic", Token::SET_LOGIC_TOK);
        add("set-option", Token::SET_OPTION_TOK);
        if !lex.isStrict() {
            add("block-model", Token::BLOCK_MODEL_TOK);
            add("block-model-values", Token::BLOCK_MODEL_VALUES_TOK);
            add("declare-oracle-fun", Token::DECLARE_ORACLE_FUN_TOK);
            add("declare-pool", Token::DECLARE_POOL_TOK);
            add("find-synth", Token::FIND_SYNTH_TOK);
            add("find-synth-next", Token::FIND_SYNTH_NEXT_TOK);
            add("get-abduct-next", Token::GET_ABDUCT_NEXT_TOK);
            add("get-abduct", Token::GET_ABDUCT_TOK);
            add("get-difficulty", Token::GET_DIFFICULTY_TOK);
            add("get-interpolant-next", Token::GET_INTERPOL_NEXT_TOK);
            add("get-interpolant", Token::GET_INTERPOL_TOK);
            add("get-learned-literals", Token::GET_LEARNED_LITERALS_TOK);
            add("get-qe-disjunct", Token::GET_QE_DISJUNCT_TOK);
            add("get-qe", Token::GET_QE_TOK);
            add("include", Token::INCLUDE_TOK);
            add("simplify", Token::SIMPLIFY_TOK);
        }
        if lex.isSygus() {
            add("assume", Token::ASSUME_TOK);
            add("check-synth-next", Token::CHECK_SYNTH_NEXT_TOK);
            add("check-synth", Token::CHECK_SYNTH_TOK);
            add("constraint", Token::CONSTRAINT_TOK);
            add("declare-var", Token::DECLARE_VAR_TOK);
            add("inv-constraint", Token::INV_CONSTRAINT_TOK);
            add("set-feature", Token::SET_FEATURE_TOK);
            add("synth-fun", Token::SYNTH_FUN_TOK);
            add("synth-inv", Token::SYNTH_INV_TOK);
        }
        Smt2CmdParser {
            d_lex: Rc::downgrade(lex),
            d_state: Rc::downgrade(state),
            d_tparser: Rc::downgrade(tparser),
            d_table,
        }
    }

    /// Next command token
    fn nextCommandToken(&self) -> Token {
        let d_lex = self.d_lex.get();
        let tok = d_lex.nextToken();
        // symbols as commands
        if tok == Token::SYMBOL {
            let str = d_lex.tokenStr();
            if let Some(t) = self.d_table.get(&str) {
                return *t;
            }
        }
        tok
    }

    /// Parse and return the next command, or nullptr if we are at the end of file.
    pub fn parseNextCommand(&self) -> Option<Box<dyn Cmd>> {
        let d_lex = self.d_lex.get();
        let d_state = self.d_state.get();
        let d_tparser = self.d_tparser.get();
        // if we are at the end of file, return the null command
        if d_lex.eatTokenChoice(Token::EOF_TOK, Token::LPAREN_TOK) {
            return None;
        }
        let mut tok = self.nextCommandToken();
        let cmd: Box<dyn Cmd> = match tok {
            // (assert <term>)
            Token::ASSERT_TOK => {
                d_state.checkThatLogicIsSet();
                d_state.clearLastNamedTerm();
                let t = d_tparser.parseTerm();
                let cmd = Box::new(AssertCommand::new(&t));
                if d_state.lastNamedTerm().0 == t {
                    // set the expression name, if there was a named term
                    let namedTerm = d_state.lastNamedTerm();
                    d_state.getSymbolManager().setExpressionName(
                        &namedTerm.0,
                        &namedTerm.1,
                        Some(true),
                    );
                }
                cmd
            }
            // sygus assume/constraint
            // (assume <term>)
            // (constraint <term>)
            Token::ASSUME_TOK | Token::CONSTRAINT_TOK => {
                let isAssume = tok == Token::ASSUME_TOK;
                d_state.checkThatLogicIsSet();
                let t = d_tparser.parseTerm();
                Box::new(SygusConstraintCommand::new(&t, Some(isAssume)))
            }
            // (block-model <keyword>)
            Token::BLOCK_MODEL_TOK => {
                let key = d_tparser.parseKeyword();
                d_state.checkThatLogicIsSet();
                let mode = d_state.getBlockModelsMode(&key);
                Box::new(BlockModelCommand::new(mode))
            }
            // (block-model-values (<term>*))
            Token::BLOCK_MODEL_VALUES_TOK => {
                d_state.checkThatLogicIsSet();
                let terms = d_tparser.parseTermList();
                Box::new(BlockModelValuesCommand::new(&terms))
            }
            // (check-sat)
            Token::CHECK_SAT_TOK => {
                d_state.checkThatLogicIsSet();
                if d_state.sygus() {
                    d_lex.parseError("Sygus does not support check-sat command.", None);
                }
                Box::new(CheckSatCommand::new())
            }
            // (check-sat-assuming (<term>*))
            Token::CHECK_SAT_ASSUMING_TOK => {
                d_state.checkThatLogicIsSet();
                let terms = d_tparser.parseTermList();
                Box::new(CheckSatAssumingCommand::new_vec(&terms))
            }
            // (check-synth)
            Token::CHECK_SYNTH_TOK => {
                d_state.checkThatLogicIsSet();
                Box::new(CheckSynthCommand::new(None))
            }
            // (check-synth-next)
            Token::CHECK_SYNTH_NEXT_TOK => {
                d_state.checkThatLogicIsSet();
                Box::new(CheckSynthCommand::new(Some(true)))
            }
            // single datatype
            // (declare-datatype <symbol> <datatype_dec>)
            Token::DECLARE_DATATYPE_TOK => {
                d_state.checkThatLogicIsSet();
                let mut dnames: Vec<String> = Vec::new();
                let arities: Vec<usize> = Vec::new();
                let name = d_tparser.parseSymbol(Some(CHECK_UNDECLARED), Some(SYM_SORT));
                d_state.checkReservedSymbol(&name);
                dnames.push(name);
                // parse <datatype_dec>
                let dts = d_tparser.parseDatatypesDef(&dnames, &arities);
                Box::new(DatatypeDeclarationCommand::new_vec(
                    &d_state.mkMutualDatatypeTypes(&dts),
                ))
            }
            // multiple datatype
            // (declare-datatypes (<sort_dec>^{n+1}) (<datatype_dec>^{n+1}) )
            Token::DECLARE_DATATYPES_TOK => {
                d_state.checkThatLogicIsSet();
                d_lex.eatToken(Token::LPAREN_TOK);
                let mut dnames: Vec<String> = Vec::new();
                let mut arities: Vec<usize> = Vec::new();
                // parse (<sort_dec>^{n+1})
                // while the next token is LPAREN, exit if RPAREN
                while d_lex.eatTokenChoice(Token::LPAREN_TOK, Token::RPAREN_TOK) {
                    let name = d_tparser.parseSymbol(Some(CHECK_UNDECLARED), Some(SYM_SORT));
                    d_state.checkReservedSymbol(&name);
                    let arity = d_tparser.parseIntegerNumeral() as usize;
                    dnames.push(name);
                    arities.push(arity);
                    d_lex.eatToken(Token::RPAREN_TOK);
                }
                if dnames.is_empty() {
                    d_lex.parseError("Empty list of datatypes", None);
                }
                // parse (<datatype_dec>^{n+1})
                d_lex.eatToken(Token::LPAREN_TOK);
                let dts = d_tparser.parseDatatypesDef(&dnames, &arities);
                d_lex.eatToken(Token::RPAREN_TOK);
                Box::new(DatatypeDeclarationCommand::new_vec(
                    &d_state.mkMutualDatatypeTypes(&dts),
                ))
            }
            // (declare-fun <symbol> (<sort>∗) <sort>)
            // (declare-const <symbol> <sort>)
            Token::DECLARE_CONST_TOK | Token::DECLARE_FUN_TOK => {
                d_state.checkThatLogicIsSet();
                let name = d_tparser.parseSymbol(Some(CHECK_NONE), Some(SYM_VARIABLE));
                d_state.checkUserSymbol(&name);
                let mut sorts: Vec<Sort> = Vec::new();
                if tok == Token::DECLARE_FUN_TOK {
                    sorts = d_tparser.parseSortList();
                }
                let mut t = d_tparser.parseSort();
                if !sorts.is_empty() || t.isFunction() {
                    t = d_state.flattenFunctionType(&mut sorts, &t);
                }
                if !sorts.is_empty() {
                    d_state.checkLogicAllowsFunctions();
                }
                // Note that we previously disallowed declare-fun in sygus here.
                // we allow overloading for function declarations
                Box::new(DeclareFunctionCommand::new(&name, &sorts, &t))
            }
            // (declare-oracle-fun <symbol> (<sort>∗) <sort> <symbol>)
            Token::DECLARE_ORACLE_FUN_TOK => {
                d_state.checkThatLogicIsSet();
                let name = d_tparser.parseSymbol(Some(CHECK_NONE), Some(SYM_VARIABLE));
                d_state.checkUserSymbol(&name);
                let mut sorts = d_tparser.parseSortList();
                let t = d_tparser.parseSort();
                if !sorts.is_empty() {
                    d_state.flattenFunctionType(&mut sorts, &t);
                }
                tok = d_lex.peekToken();
                if tok != Token::RPAREN_TOK {
                    d_tparser.parseSymbol(Some(CHECK_NONE), Some(SYM_VARIABLE));
                }
                // not supported
                d_state.warning("Oracles not supported via the text interface in this version");
                Box::new(EmptyCommand::new(None))
            }
            // (declare-pool <symbol> <sort> (<term>∗))
            Token::DECLARE_POOL_TOK => {
                d_state.checkThatLogicIsSet();
                let name = d_tparser.parseSymbol(Some(CHECK_NONE), Some(SYM_VARIABLE));
                d_state.checkUserSymbol(&name);
                let t = d_tparser.parseSort();
                let terms = d_tparser.parseTermList();
                Box::new(DeclarePoolCommand::new(&name, &t, &terms))
            }
            // (declare-sort <symbol> <numeral>)
            Token::DECLARE_SORT_TOK => {
                d_state.checkThatLogicIsSet();
                d_state.checkLogicAllowsFreeSorts();
                let name = d_tparser.parseSymbol(Some(CHECK_UNDECLARED), Some(SYM_SORT));
                d_state.checkUserSymbol(&name);
                let arity = d_tparser.parseIntegerNumeral() as usize;
                Box::new(DeclareSortCommand::new(&name, arity))
            }
            // (declare-sort-parameter <symbol>)
            Token::DECLARE_SORT_PARAMETER_TOK => {
                d_state.checkThatLogicIsSet();
                let name = d_tparser.parseSymbol(Some(CHECK_NONE), Some(SYM_VARIABLE));
                d_state.checkUserSymbol(&name);
                // not supported
                d_state.warning("Sort parameters not supported in this version");
                Box::new(EmptyCommand::new(None))
            }
            // (declare-var <symbol> <sort>)
            Token::DECLARE_VAR_TOK => {
                d_state.checkThatLogicIsSet();
                let name = d_tparser.parseSymbol(Some(CHECK_UNDECLARED), Some(SYM_VARIABLE));
                d_state.checkUserSymbol(&name);
                let t = d_tparser.parseSort();
                Box::new(DeclareSygusVarCommand::new(&name, &t))
            }
            // (define-const <symbol> <sort> <term>)
            Token::DEFINE_CONST_TOK => {
                d_state.checkThatLogicIsSet();
                let name = d_tparser.parseSymbol(Some(CHECK_UNDECLARED), Some(SYM_VARIABLE));
                d_state.checkUserSymbol(&name);
                let t = d_tparser.parseSort();
                let e = d_tparser.parseTerm();

                // declare the name down here (while parsing term, signature
                // must not be extended with the name itself; no recursion
                // permitted)
                Box::new(DefineFunctionCommand::new(&name, &t, &e))
            }
            // (define-fun <symbol> (<sorted_var>*) <sort> <term>)
            Token::DEFINE_FUN_TOK => {
                d_state.checkThatLogicIsSet();
                let name = d_tparser.parseSymbol(Some(CHECK_UNDECLARED), Some(SYM_VARIABLE));
                d_state.checkUserSymbol(&name);
                let sortedVarNames = d_tparser.parseSortedVarList();
                let mut t = d_tparser.parseSort();
                // add variables to parser state before parsing term
                let mut sorts: Vec<Sort> = sortedVarNames.iter().map(|i| i.1.clone()).collect();
                let mut flattenVars: Vec<Term> = Vec::new();
                t = d_state.flattenFunctionType_vars(&mut sorts, &t, &mut flattenVars);
                if !sortedVarNames.is_empty() {
                    d_state.pushScope(None);
                }
                let freshBinders = d_state.usingFreshBinders();
                // If freshBinders is false, we use fresh=false here to ensure that
                // variables introduced by define-fun are accurate with respect to proofs,
                // i.e. variables of the same name and type are indeed the same variable.
                let mut terms = d_state.bindBoundVars(&sortedVarNames, Some(freshBinders));
                let mut expr = d_tparser.parseTerm();
                if !flattenVars.is_empty() {
                    // if this function has any implicit variables flattenVars,
                    // we apply the body of the definition to the flatten vars
                    expr = d_state.mkHoApply(&expr, &flattenVars);
                    terms.extend_from_slice(&flattenVars);
                }
                if !sortedVarNames.is_empty() {
                    d_state.popScope();
                }
                Box::new(DefineFunctionCommand::new_formals(&name, &terms, &t, &expr))
            }
            // (define-fun-rec <symbol> (<sorted_var>*) <sort> <term>)
            Token::DEFINE_FUN_REC_TOK => {
                d_state.checkThatLogicIsSet();
                // outermost scope to handle the definition of the function
                d_state.pushScope(None);
                let fname = d_tparser.parseSymbol(Some(CHECK_NONE), Some(SYM_VARIABLE));
                d_state.checkUserSymbol(&fname);
                let sortedVarNames = d_tparser.parseSortedVarList();
                let t = d_tparser.parseSort();
                let mut flattenVars: Vec<Term> = Vec::new();
                let mut bvs: Vec<Term> = Vec::new();
                let func =
                    d_state.setupDefineFunRecScope(&fname, &sortedVarNames, &t, &mut flattenVars);
                d_state.pushDefineFunRecScope(&sortedVarNames, &flattenVars, &mut bvs);
                let mut expr = d_tparser.parseTerm();
                d_state.popScope();
                if !flattenVars.is_empty() {
                    expr = d_state.mkHoApply(&expr, &flattenVars);
                }
                let cmd = Box::new(DefineFunctionRecCommand::new(&func, &bvs, &expr));
                // pop the scope
                d_state.popScope();
                cmd
            }
            // (define-funs-rec (<function_dec>^{n+1}) (<term>^{n+1}))
            // where
            // <function_dec> := (<symbol> (<sorted_var>*) <sort>)
            Token::DEFINE_FUNS_REC_TOK => {
                d_state.checkThatLogicIsSet();
                // outermost scope to handle the definition of the functions
                d_state.pushScope(None);
                d_lex.eatToken(Token::LPAREN_TOK);
                let mut funcs: Vec<Term> = Vec::new();
                let mut sortedVarNamesList: Vec<Vec<(String, Sort)>> = Vec::new();
                let mut flattenVarsList: Vec<Vec<Term>> = Vec::new();
                // while the next token is LPAREN, exit if RPAREN
                // parse <function_dec>^{n+1}
                while d_lex.eatTokenChoice(Token::LPAREN_TOK, Token::RPAREN_TOK) {
                    let fname = d_tparser.parseSymbol(Some(CHECK_UNDECLARED), Some(SYM_VARIABLE));
                    d_state.checkUserSymbol(&fname);
                    let sortedVarNames = d_tparser.parseSortedVarList();
                    let t = d_tparser.parseSort();
                    let mut flattenVars: Vec<Term> = Vec::new();
                    let func = d_state.setupDefineFunRecScope(
                        &fname,
                        &sortedVarNames,
                        &t,
                        &mut flattenVars,
                    );
                    funcs.push(func);

                    // add to lists (need to remember for when parsing the bodies)
                    sortedVarNamesList.push(sortedVarNames);
                    flattenVarsList.push(flattenVars);
                    d_lex.eatToken(Token::RPAREN_TOK);
                }

                // parse the bodies
                d_lex.eatToken(Token::LPAREN_TOK);
                let mut funcDefs: Vec<Term> = Vec::new();
                let mut formals: Vec<Vec<Term>> = Vec::new();
                // parse <term>^{n+1}
                for j in 0..funcs.len() {
                    let mut bvs: Vec<Term> = Vec::new();
                    d_state.pushDefineFunRecScope(
                        &sortedVarNamesList[j],
                        &flattenVarsList[j],
                        &mut bvs,
                    );
                    let expr = d_tparser.parseTerm();
                    d_state.popScope();
                    funcDefs.push(expr);
                    formals.push(bvs);
                }
                d_lex.eatToken(Token::RPAREN_TOK);
                Assert!(funcs.len() == funcDefs.len());
                let cmd = Box::new(DefineFunctionRecCommand::new_vec(
                    &funcs, &formals, &funcDefs,
                ));
                // pop the scope
                d_state.popScope();
                cmd
            }
            // (define-sort <symbol> (<symbol>*) <sort>)
            Token::DEFINE_SORT_TOK => {
                d_state.checkThatLogicIsSet();
                let name = d_tparser.parseSymbol(Some(CHECK_UNDECLARED), Some(SYM_SORT));
                d_state.checkUserSymbol(&name);
                let snames = d_tparser.parseSymbolList(Some(CHECK_UNDECLARED), Some(SYM_SORT));
                d_state.pushScope(None);
                let sorts: Vec<Sort> = snames.iter().map(|sname| d_state.mkSort(sname)).collect();
                let t = d_tparser.parseSort();
                d_state.popScope();
                Box::new(DefineSortCommand::new_params(&name, &sorts, &t))
            }
            // (echo <string>)
            Token::ECHO_TOK => {
                // optional string literal
                tok = d_lex.peekToken();
                if tok == Token::STRING_LITERAL {
                    let msg = d_tparser.parseStr(true);
                    Box::new(EchoCommand::new(Some(&msg)))
                } else {
                    Box::new(EchoCommand::new(None))
                }
            }
            // (exit)
            Token::EXIT_TOK => Box::new(QuitCommand::new()),
            Token::FIND_SYNTH_TOK => {
                d_state.checkThatLogicIsSet();
                let key = d_tparser.parseKeyword();
                let fst = d_state.getFindSynthTarget(&key);
                let g = d_tparser.parseGrammarOrNull(&[]);
                Box::new(FindSynthCommand::new(fst, g.as_ref()))
            }
            Token::FIND_SYNTH_NEXT_TOK => {
                d_state.checkThatLogicIsSet();
                Box::new(FindSynthNextCommand::new())
            }
            // (get-abduct <symbol> <term> <grammar>?)
            Token::GET_ABDUCT_TOK => {
                d_state.checkThatLogicIsSet();
                let name = d_tparser.parseSymbol(Some(CHECK_UNDECLARED), Some(SYM_VARIABLE));
                let t = d_tparser.parseTerm();
                // parse optional grammar
                let g = d_tparser.parseGrammarOrNull(&[]);
                Box::new(GetAbductCommand::new_grammar(&name, &t, g.as_ref()))
            }
            // (get-abduct-next)
            Token::GET_ABDUCT_NEXT_TOK => {
                d_state.checkThatLogicIsSet();
                Box::new(GetAbductNextCommand::new())
            }
            // (get-assertions)
            Token::GET_ASSERTIONS_TOK => {
                d_state.checkThatLogicIsSet();
                Box::new(GetAssertionsCommand::new())
            }
            // (get-assignment)
            Token::GET_ASSIGNMENT_TOK => {
                d_state.checkThatLogicIsSet();
                Box::new(GetAssignmentCommand::new())
            }
            // (get-difficulty)
            Token::GET_DIFFICULTY_TOK => {
                d_state.checkThatLogicIsSet();
                Box::new(GetDifficultyCommand::new())
            }
            // (get-info <keyword>)
            Token::GET_INFO_TOK => {
                let key = d_tparser.parseKeyword();
                Box::new(GetInfoCommand::new(&key))
            }
            // (get-interpolant <symbol> <term> <grammar>?)
            Token::GET_INTERPOL_TOK => {
                d_state.checkThatLogicIsSet();
                let name = d_tparser.parseSymbol(Some(CHECK_UNDECLARED), Some(SYM_VARIABLE));
                let t = d_tparser.parseTerm();
                let g = d_tparser.parseGrammarOrNull(&[]);
                Box::new(GetInterpolantCommand::new_grammar(&name, &t, g.as_ref()))
            }
            // (get-interpolant-next)
            Token::GET_INTERPOL_NEXT_TOK => {
                d_state.checkThatLogicIsSet();
                Box::new(GetInterpolantNextCommand::new())
            }
            // (get-learned-literals <keyword>?)
            Token::GET_LEARNED_LITERALS_TOK => {
                // optional keyword
                tok = d_lex.peekToken();
                let mut llt = modes::LearnedLitType::INPUT;
                if tok == Token::KEYWORD {
                    let key = d_tparser.parseKeyword();
                    llt = d_state.getLearnedLitType(&key);
                }
                d_state.checkThatLogicIsSet();
                Box::new(GetLearnedLiteralsCommand::new(llt))
            }
            // (get-model)
            Token::GET_MODEL_TOK => {
                d_state.checkThatLogicIsSet();
                Box::new(GetModelCommand::new())
            }
            // (get-option <keyword>)
            Token::GET_OPTION_TOK => {
                let key = d_tparser.parseKeyword();
                Box::new(GetOptionCommand::new(&key))
            }
            // (get-proof <keyword>?)
            Token::GET_PROOF_TOK => {
                // optional keyword
                tok = d_lex.peekToken();
                let mut pc = modes::ProofComponent::FULL;
                if tok == Token::KEYWORD {
                    let key = d_tparser.parseKeyword();
                    pc = d_state.getProofComponent(&key);
                }
                d_state.checkThatLogicIsSet();
                Box::new(GetProofCommand::new(Some(pc)))
            }
            // quantifier elimination commands
            // (get-qe <term>)
            // (get-qe-disjunct <term>)
            Token::GET_QE_TOK | Token::GET_QE_DISJUNCT_TOK => {
                d_state.checkThatLogicIsSet();
                let t = d_tparser.parseTerm();
                let isFull = tok == Token::GET_QE_TOK;
                Box::new(GetQuantifierEliminationCommand::new_term(&t, isFull))
            }
            // (get-timeout-core)
            Token::GET_TIMEOUT_CORE_TOK => {
                d_state.checkThatLogicIsSet();
                Box::new(GetTimeoutCoreCommand::new_default())
            }
            Token::GET_TIMEOUT_CORE_ASSUMING_TOK => {
                d_state.checkThatLogicIsSet();
                // read optional assumptions
                d_lex.eatToken(Token::LPAREN_TOK);
                let mut assumptions: Vec<Term> = Vec::new();
                tok = d_lex.peekToken();
                while tok != Token::RPAREN_TOK {
                    d_state.clearLastNamedTerm();
                    let t = d_tparser.parseTerm();
                    let namedTerm = d_state.lastNamedTerm();
                    if namedTerm.0 == t {
                        d_state.getSymbolManager().setExpressionName(
                            &namedTerm.0,
                            &namedTerm.1,
                            Some(true),
                        );
                    }
                    assumptions.push(t);
                    tok = d_lex.peekToken();
                }
                if assumptions.is_empty() {
                    d_lex.parseError(
                        "Expected non-empty list of assumptions for \
                         get-timeout-core-assuming",
                        None,
                    );
                }
                d_lex.nextToken();
                Box::new(GetTimeoutCoreCommand::new(&assumptions))
            }
            // (get-unsat-assumptions)
            Token::GET_UNSAT_ASSUMPTIONS_TOK => {
                d_state.checkThatLogicIsSet();
                Box::new(GetUnsatAssumptionsCommand::new())
            }
            // (get-unsat-core)
            Token::GET_UNSAT_CORE_TOK => {
                d_state.checkThatLogicIsSet();
                Box::new(GetUnsatCoreCommand::new())
            }
            // (get-unsat-core-lemmas)
            Token::GET_UNSAT_CORE_LEMMAS_TOK => {
                d_state.checkThatLogicIsSet();
                Box::new(GetUnsatCoreLemmasCommand::new())
            }
            // (get-value (<term>+))
            Token::GET_VALUE_TOK => {
                d_state.checkThatLogicIsSet();
                // bind all symbols specific to the model, e.g. uninterpreted constant
                // values
                d_state.pushGetValueScope();
                let terms = d_tparser.parseTermList();
                if terms.is_empty() {
                    d_lex.parseError("Expected non-empty list of terms for get-value", None);
                }
                let cmd = Box::new(GetValueCommand::new_vec(&terms));
                d_state.popScope();
                cmd
            }
            // (get-model-domain-elements <sort>)
            Token::GET_MODEL_DOMAIN_ELEMENTS_TOK => {
                d_state.checkThatLogicIsSet();
                let sort = d_tparser.parseSort();
                Box::new(GetModelDomainElementsCommand::new(&sort))
            }
            // (inv-constraint <symbol> <symbol> <symbol> <symbol>)
            Token::INV_CONSTRAINT_TOK => {
                let mut names: Vec<String> = Vec::new();
                for _ in 0..4 {
                    let name = d_tparser.parseSymbol(Some(CHECK_NONE), Some(SYM_VARIABLE));
                    names.push(name);
                }
                d_state.checkThatLogicIsSet();
                d_state.invConstraint(&names)
            }
            // (pop <numeral>?)
            Token::POP_TOK => {
                // optional integer
                tok = d_lex.peekToken();
                if tok == Token::INTEGER_LITERAL {
                    let num = d_tparser.parseIntegerNumeral();
                    d_state.handlePop(Some(num))
                } else {
                    d_state.handlePop(None)
                }
            }
            // (push <numeral>?)
            Token::PUSH_TOK => {
                // optional integer
                tok = d_lex.peekToken();
                if tok == Token::INTEGER_LITERAL {
                    let num = d_tparser.parseIntegerNumeral();
                    d_state.handlePush(Some(num))
                } else {
                    d_state.handlePush(None)
                }
            }
            // (reset)
            Token::RESET_TOK => {
                let cmd = Box::new(ResetCommand::new());
                // reset the state of the parser, which is independent of the symbol
                // manager
                d_state.reset();
                cmd
            }
            // (reset-assertions)
            Token::RESET_ASSERTIONS_TOK => Box::new(ResetAssertionsCommand::new()),
            // (set-feature <attribute>)
            Token::SET_FEATURE_TOK => {
                let key = d_tparser.parseKeyword();
                d_tparser.parseSymbolicExpr();
                // ":grammars" and "fwd-decls" are defined in the SyGuS version 2.1
                // standard and are supported by default, all other features are not.
                if key != "grammars" && key != "fwd-decls" {
                    d_state.warning(&format!("SyGuS feature {key} not currently supported"));
                }
                Box::new(EmptyCommand::new(None))
            }
            // (set-info <attribute>)
            Token::SET_INFO_TOK => {
                let key = d_tparser.parseKeyword();
                // the attribute value is optional
                let mut value = String::new();
                if d_lex.peekToken() != Token::RPAREN_TOK {
                    let sexpr = d_tparser.parseSymbolicExpr();
                    value = sexprToString(&sexpr);
                } else if key == "status" || key == "smt-lib-version" {
                    // these keywords require a value
                    d_lex.parseError(&format!("Expected a value for :{key}"), None);
                }
                Box::new(SetInfoCommand::new(&key, &value))
            }
            // (set-logic <symbol>)
            Token::SET_LOGIC_TOK => {
                let sm = d_state.getSymbolManager();
                let name = d_tparser.parseSymbol(Some(CHECK_NONE), Some(SYM_SORT));
                // If the logic was forced, we ignore all set-logic commands.
                if !sm.isLogicForced() {
                    d_state.setLogic(&name);
                    Box::new(SetBenchmarkLogicCommand::new(&name))
                } else {
                    // otherwise ignore the command
                    Box::new(EmptyCommand::new(None))
                }
            }
            // (set-option <option>)
            Token::SET_OPTION_TOK => {
                let key = d_tparser.parseKeyword();
                // the attribute value is optional
                let mut ss = String::new();
                if d_lex.peekToken() != Token::RPAREN_TOK {
                    let sexpr = d_tparser.parseSymbolicExpr();
                    ss = sexprToString(&sexpr);
                }
                // special case: for channel settings, we are expected to parse e.g.
                // `"stdin"` which should be treated as `stdin`
                // Note we could consider a more general solution where knowing whether
                // this special case holds can be queried via OptionInfo.
                if key == "diagnostic-output-channel"
                    || key == "regular-output-channel"
                    || key == "in"
                    || key == "out"
                {
                    ss = d_state.stripQuotes(&ss);
                } else if key == "use-portfolio" {
                    // we don't allow setting portfolio via the command line
                    d_lex.parseError("Can only enable use-portfolio via the command line", None);
                }
                let cmd = Box::new(SetOptionCommand::new(&key, &ss));
                // Ugly that this changes the state of the parser; but
                // global-declarations affects parsing, so we can't hold off
                // on this until some SolverEngine eventually (if ever) executes it.
                if key == "global-declarations" {
                    d_state
                        .getSymbolManager()
                        .setGlobalDeclarations(ss == "true");
                } else if key == "fresh-declarations" {
                    d_state
                        .getSymbolManager()
                        .setFreshDeclarations(ss == "true");
                } else if key == "term-sort-overload" {
                    d_state.getSymbolManager().setTermSortOverload(ss == "true");
                }
                cmd
            }
            // (simplify <term>)
            Token::SIMPLIFY_TOK => {
                d_state.checkThatLogicIsSet();
                let t = d_tparser.parseTerm();
                Box::new(SimplifyCommand::new(&t))
            }
            // (synth-fun <symbol> (<sorted_var>*) <sort> <grammar>?)
            // (synth-inv <symbol> (<sorted_var>*) <grammar>?)
            Token::SYNTH_FUN_TOK | Token::SYNTH_INV_TOK => {
                d_state.checkThatLogicIsSet();
                let name = d_tparser.parseSymbol(Some(CHECK_UNDECLARED), Some(SYM_VARIABLE));
                let sortedVarNames = d_tparser.parseSortedVarList();
                let isInv = tok == Token::SYNTH_INV_TOK;
                let range = if isInv {
                    d_state.getSolver().getTermManager().getBooleanSort()
                } else {
                    d_tparser.parseSort()
                };
                d_state.pushScope(None);
                let sygusVars = d_state.bindBoundVars(&sortedVarNames, None);
                let g = d_tparser.parseGrammarOrNull(&sygusVars);

                d_state.popScope();
                Box::new(SynthFunCommand::new(&name, &sygusVars, &range, g.as_ref()))
            }
            Token::EOF_TOK => {
                d_lex.parseError("Expected SMT-LIBv2 command", Some(true));
            }
            _ => {
                d_lex.unexpectedTokenError(tok, "Expected SMT-LIBv2 command");
            }
        };
        d_lex.eatToken(Token::RPAREN_TOK);
        Some(cmd)
    }
}
