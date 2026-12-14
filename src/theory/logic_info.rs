//! Port of src/theory/logic_info.{h,cpp}.
//!
//! Logic names describe the theories and arithmetic available to a solver.
//! Safe mode drops floating point, finite fields, separation logic and bags.
//! The logic-name parser recognizes the admitted `FP`, `FF`, and `SEP_`
//! spellings and retains their requirements on enabled theories.
//! Higher-order and cardinality constraint logic names are rejected when parsed,
//! since safe mode never enables their UF extensions. The arithmetic `T` suffix
//! is kept since it affects option defaults for admitted logic names.
//!
//! eikon: a logic also records which of the excluded theories cvc5 would
//! enable (`ExcludedTheory`), for the parser alone, which keeps the names of
//! their symbols reserved (docs/porting.md, "What must match").

use std::cell::RefCell;
use std::cmp::Ordering;
use std::fmt;

use crate::base::exception::Exception;
use crate::smt::logic_exception::SafeLogicException;
use crate::theory::theory_id::*;
use crate::{Assert, PrettyCheckArgument, Unhandled, throw};

/// eikon only: a theory that safe mode excludes and eikon does not have
/// (`THEORY_FF`, `THEORY_FP`, `THEORY_SEP` and `THEORY_BAGS` in cvc5's
/// `TheoryId`). cvc5's parser declares the symbols of each in the logics that
/// enable it, and eikon's keeps their names reserved there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExcludedTheory(usize);

pub const EXCLUDED_THEORY_FF: ExcludedTheory = ExcludedTheory(0);
pub const EXCLUDED_THEORY_FP: ExcludedTheory = ExcludedTheory(1);
pub const EXCLUDED_THEORY_SEP: ExcludedTheory = ExcludedTheory(2);
pub const EXCLUDED_THEORY_BAGS: ExcludedTheory = ExcludedTheory(3);
const EXCLUDED_THEORY_LAST: usize = 4;

#[derive(Clone, Debug)]
pub struct LogicInfo {
    d_logicString: RefCell<String>,
    d_theories: [bool; THEORY_LAST.0 as usize],
    d_sharingTheories: usize,
    d_integers: bool,
    d_reals: bool,
    d_transcendentals: bool,
    d_linear: bool,
    d_differenceLogic: bool,
    d_locked: bool,
    /// eikon only: the excluded theories cvc5 enables in this logic. Only
    /// `isExcludedTheoryEnabled` reads them: comparisons, sharing and the
    /// logic string describe the theories eikon has.
    d_excludedTheories: [bool; EXCLUDED_THEORY_LAST],
}

impl LogicInfo {
    fn isTrueTheory(theory: TheoryId) -> bool {
        !matches!(theory, THEORY_BUILTIN | THEORY_BOOL | THEORY_QUANTIFIERS)
    }

    /// Construct an unlocked logic with all safe-mode theories enabled.
    pub fn new() -> Self {
        let mut logic = Self::empty();
        logic.d_integers = true;
        logic.d_reals = true;
        logic.d_transcendentals = true;
        for id in THEORY_FIRST.0..THEORY_LAST.0 {
            logic.enableTheory(TheoryId(id));
        }
        logic.d_excludedTheories = [true; EXCLUDED_THEORY_LAST];
        logic
    }

    /// Construct and lock an SMT-LIB-like logic name.
    pub fn fromLogicString(logicString: &str) -> Self {
        let mut logic = Self::empty();
        logic.setLogicString(logicString);
        logic.lock();
        logic
    }

    fn empty() -> Self {
        Self {
            d_logicString: RefCell::default(),
            d_theories: [false; THEORY_LAST.0 as usize],
            d_sharingTheories: 0,
            d_integers: false,
            d_reals: false,
            d_transcendentals: false,
            d_linear: false,
            d_differenceLogic: false,
            d_locked: false,
            d_excludedTheories: [false; EXCLUDED_THEORY_LAST],
        }
    }

    pub fn isSharingEnabled(&self) -> bool {
        self.checkLocked();
        self.d_sharingTheories > 1
    }

    pub fn isTheoryEnabled(&self, theory: TheoryId) -> bool {
        self.checkLocked();
        self.d_theories[theory.0 as usize]
    }

    /// eikon only: would cvc5 enable this excluded theory here?
    pub fn isExcludedTheoryEnabled(&self, theory: ExcludedTheory) -> bool {
        self.d_excludedTheories[theory.0]
    }

    pub fn isQuantified(&self) -> bool {
        self.isTheoryEnabled(THEORY_QUANTIFIERS)
    }

    pub fn hasEverything(&self) -> bool {
        let mut everything = Self::new();
        everything.lock();
        *self == everything
    }

    pub fn hasNothing(&self) -> bool {
        *self == Self::fromLogicString("")
    }

    pub fn isPure(&self, theory: TheoryId) -> bool {
        self.isTheoryEnabled(theory)
            && self.d_sharingTheories == usize::from(Self::isTrueTheory(theory))
    }

    pub fn areIntegersUsed(&self) -> bool {
        self.checkArithmetic();
        self.d_integers
    }

    pub fn areRealsUsed(&self) -> bool {
        self.checkArithmetic();
        self.d_reals
    }

    pub fn areTranscendentalsUsed(&self) -> bool {
        self.checkArithmetic();
        self.d_transcendentals
    }

    pub fn isLinear(&self) -> bool {
        self.checkArithmetic();
        self.d_linear || self.d_differenceLogic
    }

    pub fn isDifferenceLogic(&self) -> bool {
        self.checkArithmetic();
        self.d_differenceLogic
    }

    // operator>= is operator<= with the operands exchanged.
    fn isSublogicOf(&self, other: &Self) -> bool {
        self.checkLocked();
        other.checkLocked();
        if self
            .d_theories
            .iter()
            .zip(other.d_theories)
            .any(|(&enabled, otherEnabled)| enabled && !otherEnabled)
        {
            return false;
        }
        Assert!(self.d_sharingTheories <= other.d_sharingTheories);
        !self.isTheoryEnabled(THEORY_ARITH)
            || ((!self.d_integers || other.d_integers)
                && (!self.d_reals || other.d_reals)
                && (!self.d_transcendentals || other.d_transcendentals)
                && (self.d_linear || !other.d_linear)
                && (self.d_differenceLogic || !other.d_differenceLogic))
    }

    pub fn isComparableTo(&self, other: &Self) -> bool {
        self.isSublogicOf(other) || other.isSublogicOf(self)
    }

    pub fn getLogicString(&self) -> String {
        self.checkLocked();
        if self.d_logicString.borrow().is_empty() {
            let mut qf_all_supported = Self::new();
            qf_all_supported.disableQuantifiers();
            qf_all_supported.lock();
            let mut logicString = String::new();
            if !self.isQuantified() {
                logicString.push_str("QF_");
            }
            if *self == qf_all_supported || self.hasEverything() {
                logicString.push_str("ALL");
            } else {
                let arrays = if self.d_sharingTheories == 1 {
                    "AX"
                } else {
                    "A"
                };
                let mut seen = 0;
                for (theory, name) in [
                    (THEORY_ARRAYS, arrays),
                    (THEORY_UF, "UF"),
                    (THEORY_BV, "BV"),
                    (THEORY_DATATYPES, "DT"),
                    (THEORY_STRINGS, "S"),
                    (THEORY_ARITH, ""),
                    (THEORY_SETS, "FS"),
                ] {
                    if !self.isTheoryEnabled(theory) {
                        continue;
                    }
                    seen += 1;
                    if theory != THEORY_ARITH {
                        logicString.push_str(name);
                        continue;
                    }
                    if !self.isDifferenceLogic() {
                        logicString.push(if self.isLinear() { 'L' } else { 'N' });
                    }
                    if self.areIntegersUsed() {
                        logicString.push('I');
                    }
                    if self.areRealsUsed() {
                        logicString.push('R');
                    }
                    if self.isDifferenceLogic() {
                        logicString.push_str("DL");
                    } else {
                        logicString.push('A');
                        if self.areTranscendentalsUsed() {
                            logicString.push('T');
                        }
                    }
                }
                if seen != self.d_sharingTheories {
                    Unhandled!("active theory is unknown to LogicInfo::getLogicString()");
                }
                if seen == 0 {
                    logicString.push_str("SAT");
                }
            }
            *self.d_logicString.borrow_mut() = logicString;
        }
        self.d_logicString.borrow().clone()
    }

    fn checkDuplicateTheory(&self, theory: TheoryId, id: &str) {
        if self.d_theories[theory.0 as usize] {
            throw!(Exception::new(format!("duplicate theory: {id}")));
        }
    }

    pub fn setLogicString(&mut self, logicString: &str) {
        self.checkUnlocked();
        // See "Reparsing a logic name keeps old arithmetic settings" in
        // cvc5-changes.md. Start with the same state as the string constructor.
        let mut logic = Self::empty();
        logic.enableTheory(THEORY_BUILTIN);
        logic.enableTheory(THEORY_BOOL);
        let mut p = logicString;
        if p.starts_with("HO_") {
            throw!(SafeLogicException::new("Higher-order logic is unavailable"));
        }
        match p {
            "" | "QF_SAT" => p = "",
            "SAT" => {
                logic.enableQuantifiers();
                p = "";
            }
            "QF_ALL" => {
                logic.enableEverything();
                logic.disableQuantifiers();
                logic.arithNonLinear();
                p = "";
            }
            "ALL" | "HORN" => {
                logic.enableEverything();
                logic.enableQuantifiers();
                logic.arithNonLinear();
                p = "";
            }
            _ => {
                if let Some(rest) = p.strip_prefix("QF_") {
                    p = rest;
                } else {
                    logic.enableQuantifiers();
                }
                // `SEP_` also selects UF and sets in cvc5.
                if let Some(rest) = p.strip_prefix("SEP_") {
                    logic.d_excludedTheories[EXCLUDED_THEORY_SEP.0] = true;
                    logic.enableTheory(THEORY_UF);
                    logic.enableTheory(THEORY_SETS);
                    p = rest;
                }
                if let Some(rest) = p.strip_prefix("AX") {
                    logic.enableTheory(THEORY_ARRAYS);
                    p = rest;
                } else {
                    p = logic.readTheories(p);
                }
            }
        }
        if !p.is_empty() {
            let detail = if p.len() == logicString.len() {
                format!("cannot parse logic string: {logicString}")
            } else {
                format!("junk (\"{p}\") at end of logic string: {logicString}")
            };
            throw!(Exception::new(format!(
                "LogicInfo::setLogicString(): {detail}"
            )));
        }
        *logic.d_logicString.get_mut() = logicString.to_owned();
        *self = logic;
    }

    fn readTheories<'a>(&mut self, mut p: &'a str) -> &'a str {
        let mut arithmeticTheory = "";
        let mut hasFf = false;
        let mut hasFp = false;
        while !p.is_empty() {
            if p.starts_with('C') {
                throw!(SafeLogicException::new(
                    "Logic with cardinality constraints is unavailable"
                ));
            }
            if let Some((name, seen)) = [("FF", &mut hasFf), ("FP", &mut hasFp)]
                .into_iter()
                .find(|(name, _)| p.starts_with(name))
            {
                if *seen {
                    throw!(Exception::new(format!("duplicate theory: {name}")));
                }
                *seen = true;
                p = &p[name.len()..];
                continue;
            }
            if let Some((name, theory)) = [
                ("A", THEORY_ARRAYS),
                ("UF", THEORY_UF),
                ("BV", THEORY_BV),
                ("DT", THEORY_DATATYPES),
                ("S", THEORY_STRINGS),
                ("FS", THEORY_SETS),
            ]
            .into_iter()
            .find(|(name, _)| p.starts_with(name))
            {
                self.checkDuplicateTheory(theory, name);
                self.enableTheory(theory);
                p = &p[name.len()..];
                continue;
            }
            let Some(theory) = [
                "IDL", "RDL", "IRDL", "LIA", "LRA", "LIRA", "NIA", "NRA", "NIRA",
            ]
            .into_iter()
            .find(|name| p.starts_with(name)) else {
                break;
            };
            if !arithmeticTheory.is_empty() {
                throw!(Exception::new(format!(
                    "a logic name can only contain one arithmetic theory but found two: \
                     {arithmeticTheory} and {theory}"
                )));
            }
            arithmeticTheory = theory;
            p = &p[theory.len()..];
            if theory.contains('I') {
                self.enableIntegers();
            }
            if theory.contains('R') {
                self.enableReals();
            }
            if theory.ends_with("DL") {
                self.arithOnlyDifference();
            } else if theory.starts_with('L') {
                self.arithOnlyLinear();
            } else {
                self.arithNonLinear();
                if self.d_reals && p.starts_with('T') {
                    self.arithTranscendentals();
                    p = &p[1..];
                }
            }
        }
        self.d_excludedTheories[EXCLUDED_THEORY_FF.0] = hasFf;
        self.d_excludedTheories[EXCLUDED_THEORY_FP.0] = hasFp;
        if hasFp {
            self.enableTheory(THEORY_BV);
        }
        p
    }

    pub fn enableEverything(&mut self) {
        self.checkUnlocked();
        *self = Self::new();
    }

    pub fn disableEverything(&mut self) {
        // See "Disabling all theories unexpectedly locks the logic" in
        // cvc5-changes.md. The caller chooses when to lock the new logic.
        self.setLogicString("");
    }

    pub fn enableTheory(&mut self, theory: TheoryId) {
        self.checkUnlocked();
        let enabled = &mut self.d_theories[theory.0 as usize];
        if !*enabled {
            self.d_sharingTheories += usize::from(Self::isTrueTheory(theory));
            self.d_logicString.get_mut().clear();
            *enabled = true;
        }
    }

    pub fn disableTheory(&mut self, theory: TheoryId) {
        self.checkUnlocked();
        let enabled = &mut self.d_theories[theory.0 as usize];
        if *enabled && !matches!(theory, THEORY_BUILTIN | THEORY_BOOL) {
            if Self::isTrueTheory(theory) {
                Assert!(self.d_sharingTheories > 0);
                self.d_sharingTheories -= 1;
            }
            self.d_logicString.get_mut().clear();
            *enabled = false;
        }
    }

    pub fn enableQuantifiers(&mut self) {
        self.enableTheory(THEORY_QUANTIFIERS);
    }

    pub fn disableQuantifiers(&mut self) {
        self.disableTheory(THEORY_QUANTIFIERS);
    }

    pub fn enableSygus(&mut self) {
        self.enableQuantifiers();
        self.enableTheory(THEORY_UF);
        self.enableTheory(THEORY_DATATYPES);
        self.enableIntegers();
    }

    pub fn enableIntegers(&mut self) {
        self.checkUnlocked();
        self.d_logicString.get_mut().clear();
        self.enableTheory(THEORY_ARITH);
        self.d_integers = true;
    }

    pub fn disableIntegers(&mut self) {
        self.checkUnlocked();
        self.d_logicString.get_mut().clear();
        self.d_integers = false;
        if !self.d_reals {
            self.disableTheory(THEORY_ARITH);
        }
    }

    pub fn enableReals(&mut self) {
        self.checkUnlocked();
        self.d_logicString.get_mut().clear();
        self.enableTheory(THEORY_ARITH);
        self.d_reals = true;
    }

    pub fn disableReals(&mut self) {
        self.checkUnlocked();
        self.d_logicString.get_mut().clear();
        self.d_reals = false;
        if !self.d_integers {
            self.disableTheory(THEORY_ARITH);
        }
    }

    fn arithTranscendentals(&mut self) {
        self.checkUnlocked();
        self.d_logicString.get_mut().clear();
        self.d_transcendentals = true;
        if !self.d_reals {
            self.enableReals();
        }
        if self.d_linear {
            self.arithNonLinear();
        }
    }

    pub fn arithOnlyDifference(&mut self) {
        self.checkUnlocked();
        self.d_logicString.get_mut().clear();
        self.d_linear = true;
        self.d_differenceLogic = true;
        self.d_transcendentals = false;
    }

    pub fn arithOnlyLinear(&mut self) {
        self.checkUnlocked();
        self.d_logicString.get_mut().clear();
        self.d_linear = true;
        self.d_differenceLogic = false;
        self.d_transcendentals = false;
    }

    pub fn arithNonLinear(&mut self) {
        self.checkUnlocked();
        self.d_logicString.get_mut().clear();
        self.d_linear = false;
        self.d_differenceLogic = false;
    }

    pub fn lock(&mut self) {
        self.d_locked = true;
    }

    pub fn isLocked(&self) -> bool {
        self.d_locked
    }

    pub fn getUnlockedCopy(&self) -> Self {
        let mut info = self.clone();
        info.d_locked = false;
        info
    }

    fn checkLocked(&self) {
        PrettyCheckArgument!(
            self.d_locked,
            self,
            "LogicInfo must be locked before querying"
        );
    }

    fn checkUnlocked(&self) {
        PrettyCheckArgument!(
            !self.d_locked,
            self,
            "LogicInfo is locked and cannot be modified"
        );
    }

    fn checkArithmetic(&self) {
        PrettyCheckArgument!(
            self.isTheoryEnabled(THEORY_ARITH),
            self,
            "Arithmetic is disabled in this LogicInfo"
        );
    }
}

impl Default for LogicInfo {
    fn default() -> Self {
        Self::new()
    }
}

impl PartialEq for LogicInfo {
    fn eq(&self, other: &Self) -> bool {
        self.checkLocked();
        other.checkLocked();
        if self.d_theories != other.d_theories {
            return false;
        }
        Assert!(self.d_sharingTheories == other.d_sharingTheories);
        !self.isTheoryEnabled(THEORY_ARITH)
            || (self.d_integers == other.d_integers
                && self.d_reals == other.d_reals
                && self.d_transcendentals == other.d_transcendentals
                && self.d_linear == other.d_linear
                && self.d_differenceLogic == other.d_differenceLogic)
    }
}

impl PartialOrd for LogicInfo {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        match (self.isSublogicOf(other), other.isSublogicOf(self)) {
            (true, true) => Some(Ordering::Equal),
            (true, false) => Some(Ordering::Less),
            (false, true) => Some(Ordering::Greater),
            (false, false) => None,
        }
    }
}

impl fmt::Display for LogicInfo {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.getLogicString())
    }
}
