//! Port of src/parser/smt2/smt2_lexer.{h,cpp}.
//!
//! The lexer for smt2
//!
//! eikon: the token's characters are bytes, and `tokenStr()` returns them
//! as a string, replacing what is not UTF-8 (only a quoted symbol can hold
//! bytes beyond ASCII). Not ported, as safe mode excludes finite fields
//! (docs/porting.md, "Safe mode decides the scope"): the finite-field
//! literal `#f<value>m<size>` (`FIELD_LITERAL`), so that `#f` is an error
//! like any other unknown character after `#`, and `parseLiteralChar`,
//! which only that literal used. The `Trace` statements are not ported
//! (docs/porting.md, "Not built").

use std::cell::RefCell;

use eikon::Assert;
use eikon::base::istream::EOF;

use crate::lexer::{Lexer, Lexer_data};
use crate::tokens::Token;

//----------- Utilities for parsing the current character stream
#[allow(non_camel_case_types)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
enum CharacterClass {
    WHITESPACE = 1 << 0,
    DECIMAL_DIGIT = 1 << 1,
    HEXADECIMAL_DIGIT = 1 << 2,
    BIT = 1 << 3,
    SYMBOL_START = 1 << 4,
    SYMBOL = 1 << 5,
    PRINTABLE = 1 << 6,
}

/// The set of non-letter/non-digit characters that may occur in keywords.
#[allow(non_upper_case_globals)]
const s_extraSymbolChars: &str = "+-/*=%?!.$_~&^<>@";

/// The set of legal printable characters.
#[allow(non_upper_case_globals)]
const s_printableAsciiChars: &str = concat!(
    "!\"#$%&'()*+,-./",
    "0123456789",
    ":;<=>?@",
    "ABCDEFGHIJKLMNOPQRSTUVWXYZ",
    "[\\]^_`",
    "abcdefghijklmnopqrstuvwxyz",
    "{|}~",
    " \t\r\n"
);

/// The lexer for Smt2. This handles lexing tokens that may appear in smt2
/// terms. It does not lex command tokens.
///
/// Partially based on
/// https://github.com/bitwuzla/bitwuzla/blob/main/src/parser/smt2/lexer.h
pub struct Smt2Lexer {
    base: Lexer_data,
    /// The characters in the current token
    d_token: RefCell<Vec<u8>>,
    /// Is strict parsing enabled
    d_isStrict: bool,
    /// Is sygus enabled
    d_isSygus: bool,
    /// The character classes.
    d_charClass: [u8; 256],
}

impl Smt2Lexer {
    pub fn new(isStrict: bool, isSygus: bool) -> Smt2Lexer {
        let mut d_charClass = [0u8; 256];
        let mut add = |ch: u8, cc: CharacterClass| d_charClass[ch as usize] |= cc as u8;
        for ch in b'a'..=b'z' {
            add(ch, CharacterClass::SYMBOL_START);
            add(ch, CharacterClass::SYMBOL);
        }
        for ch in b'a'..=b'f' {
            add(ch, CharacterClass::HEXADECIMAL_DIGIT);
        }
        for ch in b'A'..=b'Z' {
            add(ch, CharacterClass::SYMBOL_START);
            add(ch, CharacterClass::SYMBOL);
        }
        for ch in b'A'..=b'F' {
            add(ch, CharacterClass::HEXADECIMAL_DIGIT);
        }
        for ch in b'0'..=b'9' {
            add(ch, CharacterClass::HEXADECIMAL_DIGIT);
            add(ch, CharacterClass::DECIMAL_DIGIT);
            add(ch, CharacterClass::SYMBOL);
        }
        add(b'0', CharacterClass::BIT);
        add(b'1', CharacterClass::BIT);
        // ~!@$%^&*_-+|=<>.?/
        for ch in s_extraSymbolChars.bytes() {
            add(ch, CharacterClass::SYMBOL_START);
            add(ch, CharacterClass::SYMBOL);
        }
        for ch in s_printableAsciiChars.bytes() {
            add(ch, CharacterClass::PRINTABLE);
        }
        // whitespace
        add(b' ', CharacterClass::WHITESPACE);
        add(b'\t', CharacterClass::WHITESPACE);
        add(b'\r', CharacterClass::WHITESPACE);
        add(b'\n', CharacterClass::WHITESPACE);
        Smt2Lexer {
            base: Lexer_data::new(),
            d_token: RefCell::new(Vec::new()),
            d_isStrict: isStrict,
            d_isSygus: isSygus,
            d_charClass,
        }
    }

    /// Are we in strict mode?
    pub fn isStrict(&self) -> bool {
        self.d_isStrict
    }

    /// Are we parsing sygus?
    pub fn isSygus(&self) -> bool {
        self.d_isSygus
    }

    /// Computes the next token and adds its characters to d_token. Does not
    /// null terminate.
    fn computeNextToken(&self) -> Token {
        self.bumpSpan();
        let mut ch;
        // skip whitespace and comments
        loop {
            loop {
                ch = self.nextChar();
                if ch == EOF {
                    return Token::EOF_TOK;
                }
                if !self.isCharacterClass(ch, CharacterClass::WHITESPACE) {
                    break;
                }
            }
            if ch != ';' as i32 {
                break;
            }
            loop {
                ch = self.nextChar();
                if ch == '\n' as i32 {
                    break;
                }
                if ch == EOF {
                    return Token::EOF_TOK;
                }
            }
        }
        self.bumpSpan();
        self.pushToToken(ch);
        match u8::try_from(ch).map(char::from) {
            Ok('(') => return Token::LPAREN_TOK,
            Ok(')') => return Token::RPAREN_TOK,
            Ok('|') => {
                loop {
                    ch = self.nextChar();
                    if ch == EOF {
                        return Token::UNTERMINATED_QUOTED_SYMBOL;
                    }
                    // SMT-LIB quoted symbols may contain whitespace and printable
                    // characters other than `\\` (and `|`, which terminates the symbol).
                    // We additionally accept non-ASCII characters, e.g. for UTF-8 input.
                    else if ch == '\\' as i32
                        || (ch < 128 && !self.isCharacterClass(ch, CharacterClass::PRINTABLE))
                    {
                        self.parseError("Illegal character in quoted symbol", None);
                    }
                    self.pushToToken(ch);
                    if ch == '|' as i32 {
                        break;
                    }
                }
                return Token::QUOTED_SYMBOL;
            }
            Ok('#') => {
                ch = self.nextChar();
                match u8::try_from(ch).map(char::from) {
                    Ok('b') => {
                        self.pushToToken(ch);
                        // parse [01]+
                        if !self.parseNonEmptyCharList(CharacterClass::BIT) {
                            self.parseError("Error expected bit string", None);
                        }
                        return Token::BINARY_LITERAL;
                    }
                    Ok('x') => {
                        self.pushToToken(ch);
                        // parse [0-9a-fA-F]+
                        if !self.parseNonEmptyCharList(CharacterClass::HEXADECIMAL_DIGIT) {
                            self.parseError("Error expected hexadecimal string", None);
                        }
                        return Token::HEX_LITERAL;
                    }
                    _ => {
                        // otherwise error
                        self.parseError("Error finding token following #", None);
                    }
                }
            }
            Ok('"') => loop {
                ch = self.nextChar();
                if ch == EOF {
                    return Token::UNTERMINATED_STRING_LITERAL;
                } else if !self.isCharacterClass(ch, CharacterClass::PRINTABLE) {
                    self.parseError("Non-printable character in string literal", None);
                } else if ch == '"' as i32 {
                    self.pushToToken(ch);
                    ch = self.nextChar();
                    // "" denotes the escape sequence for "
                    if ch != '"' as i32 {
                        self.saveChar(ch);
                        return Token::STRING_LITERAL;
                    }
                }
                self.pushToToken(ch);
            },
            Ok(':') => {
                // parse a simple symbol
                if !self.parseChar(CharacterClass::SYMBOL_START) {
                    self.parseError("Error expected symbol following :", None);
                }
                // the remainder of the keyword may be empty, e.g. `:a`
                self.parseCharList(CharacterClass::SYMBOL);
                return Token::KEYWORD;
            }
            _ => {
                if self.isCharacterClass(ch, CharacterClass::DECIMAL_DIGIT) {
                    let mut res = Token::INTEGER_LITERAL;
                    // parse [0-9]*
                    self.parseCharList(CharacterClass::DECIMAL_DIGIT);
                    // maybe .[0-9]+
                    ch = self.nextChar();
                    if ch == '.' as i32 {
                        self.pushToToken(ch);
                        res = Token::DECIMAL_LITERAL;
                        // parse [0-9]+
                        if !self.parseNonEmptyCharList(CharacterClass::DECIMAL_DIGIT) {
                            self.parseError("Error expected decimal string following .", None);
                        }
                    } else if ch == '/' as i32 {
                        self.pushToToken(ch);
                        res = Token::RATIONAL_LITERAL;
                        // parse [0-9]+
                        if !self.parseNonEmptyCharList(CharacterClass::DECIMAL_DIGIT) {
                            // cvc5 says "following ." here (docs/cvc5-changes.md, "A
                            // parse error that names the wrong character").
                            self.parseError("Error expected decimal string following /", None);
                        }
                    } else {
                        // otherwise, undo
                        self.saveChar(ch);
                    }
                    return res;
                } else if self.isCharacterClass(ch, CharacterClass::SYMBOL_START) {
                    // otherwise, we are a simple symbol or standard alphanumeric token
                    // note that we group the case when `:` is here.
                    self.parseCharList(CharacterClass::SYMBOL);
                    // tokenize the current symbol, which may be a special case
                    return self.tokenizeCurrentSymbol();
                }
                // otherwise error
            }
        }
        self.parseError("Error finding token", None);
    }

    /// Push a character to the stored token
    fn pushToToken(&self, ch: i32) {
        Assert!(ch != EOF);
        self.d_token.borrow_mut().push(ch as u8);
    }

    /// parse <c>, return false if <c> is not from cc
    fn parseChar(&self, cc: CharacterClass) -> bool {
        let ch = self.nextChar();
        if !self.isCharacterClass(ch, cc) {
            // will be an error
            return false;
        }
        self.pushToToken(ch);
        true
    }

    /// parse <c>+ from cc, return false if the next int32_t is not from cc.
    fn parseNonEmptyCharList(&self, cc: CharacterClass) -> bool {
        // must contain at least one character
        let ch = self.nextChar();
        if !self.isCharacterClass(ch, cc) {
            // will be an error
            return false;
        }
        self.pushToToken(ch);
        self.parseCharList(cc);
        true
    }

    /// parse <c>* from cc.
    fn parseCharList(&self, cc: CharacterClass) {
        loop {
            let ch = self.nextChar();
            if !self.isCharacterClass(ch, cc) {
                // failed, we are done, put the character back
                self.saveChar(ch);
                return;
            }
            self.pushToToken(ch);
        }
    }

    /// Return true if ch is in character class cc
    fn isCharacterClass(&self, ch: i32, cc: CharacterClass) -> bool {
        self.d_charClass[ch as u8 as usize] & cc as u8 != 0
    }

    //----------- Utilizes for tokenizing d_token
    /// Tokenize current symbol stored in d_token.
    ///
    /// This method changes the string in d_token into the appropriate token.
    /// Otherwise, we return Token::SYMBOL.
    ///
    /// The list of all simple symbols that are converted by this method.
    ///   as, par, let, match, Constant, Variable, _
    ///
    /// We don't handle command tokens here.
    fn tokenizeCurrentSymbol(&self) -> Token {
        let d_token = self.d_token.borrow();
        Assert!(!d_token.is_empty());
        match d_token[0] {
            b'!' => {
                if d_token.len() == 1 {
                    return Token::ATTRIBUTE_TOK;
                }
            }
            b'a' => {
                if d_token.len() == 2 && d_token[1] == b's' {
                    return Token::AS_TOK;
                }
            }
            b'p' => {
                if d_token.len() == 3 && d_token[1] == b'a' && d_token[2] == b'r' {
                    return Token::PAR_TOK;
                }
            }
            b'l' => {
                if d_token.len() == 3 && d_token[1] == b'e' && d_token[2] == b't' {
                    return Token::LET_TOK;
                }
            }
            b'm' => {
                if d_token.len() == 5
                    && d_token[1] == b'a'
                    && d_token[2] == b't'
                    && d_token[3] == b'c'
                    && d_token[4] == b'h'
                {
                    return Token::MATCH_TOK;
                }
            }
            b'_' => {
                if d_token.len() == 1 {
                    return Token::INDEX_TOK;
                }
            }
            b'-' => {
                // note that `-4`, `-4.0`, `-4/5` are SMT-LIB symbols, hence we only
                // convert these to literals if we are not strict parsing.
                if !self.d_isStrict && d_token.len() >= 2 {
                    // reparse as a negative numeral, rational or decimal
                    let mut ret = Token::INTEGER_LITERAL;
                    let tsize = d_token.len();
                    for i in 1..tsize {
                        if self.isCharacterClass(d_token[i] as i32, CharacterClass::DECIMAL_DIGIT) {
                            continue;
                        } else if i > 1 && i + 1 < tsize && ret == Token::INTEGER_LITERAL {
                            if d_token[i] == b'.' {
                                ret = Token::DECIMAL_LITERAL;
                                continue;
                            } else if d_token[i] == b'/' {
                                ret = Token::RATIONAL_LITERAL;
                                continue;
                            }
                        }
                        return Token::SYMBOL;
                    }
                    return ret;
                }
            }
            _ => {}
        }
        // otherwise not a special symbol
        Token::SYMBOL
    }
}

impl Lexer for Smt2Lexer {
    fn Lexer_data(&self) -> &Lexer_data {
        &self.base
    }

    fn tokenStr(&self) -> String {
        let d_token = self.d_token.borrow();
        Assert!(!d_token.is_empty() && *d_token.last().unwrap() == 0);
        String::from_utf8_lossy(&d_token[..d_token.len() - 1]).into_owned()
    }

    /// Read and tokenize the next token from the provided input stream. Stores
    /// its characters to d_token.
    fn nextTokenInternal(&self) -> Token {
        self.d_token.borrow_mut().clear();
        let ret = self.computeNextToken();
        // null terminate?
        self.d_token.borrow_mut().push(0);
        ret
    }
}
