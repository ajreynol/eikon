//! Port of src/util/cardinality.{h,cpp}.
//!
//! Representation of cardinality.
//!
//! Simple class to represent a cardinality; used by the cvc5 type system
//! give the cardinality of sorts.
//!
//! The `static const` members of `Cardinality` are associated `const`s, so
//! that `Cardinality::INTEGERS` names what it does in cvc5; `s_largeFiniteCard`,
//! which no `const` can hold, is a static of this module. The enum
//! `Cardinality::CardinalityComparison` is [`CardinalityComparison`], and its
//! values are also associated constants of `Cardinality`, as
//! `Cardinality::LESS` names them in cvc5.

use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, AddAssign, BitXor, BitXorAssign, Mul, MulAssign};
use std::sync::LazyLock;

use crate::Assert;
use crate::base::exception::{IllegalArgumentException, catch, rethrow};
use crate::util::integer::Integer;

/// Representation for a Beth number, used only to construct
/// Cardinality objects.
#[derive(Clone, Debug)]
pub struct CardinalityBeth {
    d_index: Integer,
}

impl CardinalityBeth {
    /// `CardinalityBeth(const Integer& beth)`
    pub fn new(beth: &Integer) -> Self {
        Assert!(
            *beth >= 0,
            "Beth index must be a nonnegative integer, not {}",
            beth.toString(None)
        );
        CardinalityBeth {
            d_index: beth.clone(),
        }
    }

    pub fn getNumber(&self) -> &Integer {
        &self.d_index
    }
}

/// Representation for an unknown cardinality.
#[derive(Clone, Copy, Debug, Default)]
pub struct CardinalityUnknown;

/// A representation for large, finite cardinality: `Cardinality::
/// s_largeFiniteCard`, 2^64 + 1.
static s_largeFiniteCard: LazyLock<Integer> =
    LazyLock::new(|| Integer::new_str("18446744073709551617", None));

/// A simple representation of a cardinality.  We store an
/// arbitrary-precision integer for finite cardinalities, and we
/// distinguish infinite cardinalities represented as Beth numbers.
#[derive(Clone, Debug)]
pub struct Cardinality {
    /// In the case of finite cardinality, this is > 0, and is equal to
    /// the cardinality+1.  If infinite, it is < 0, and is Beth[|card|-1].
    /// That is, "-1" means Beth 0 == |Z|, "-2" means Beth 1 == |R|, etc.
    /// If this field is 0, the cardinality is unknown.
    ///
    /// We impose a ceiling on finite cardinalities of 2^64.  If this field
    /// is >= 2^64 + 1, we consider it at "ceiling" cardinality, and
    /// comparisons between all such cardinalities result in "unknown."
    d_card: Integer,
}

/// Used as a result code for Cardinality::compare().
///
/// `enum Cardinality::CardinalityComparison`
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CardinalityComparison {
    LESS,
    EQUAL,
    GREATER,
    UNKNOWN,
}

use CardinalityComparison::{EQUAL, GREATER, LESS, UNKNOWN};

impl From<i64> for Cardinality {
    /// Construct a finite cardinality equal to the integer argument.
    /// The argument must be nonnegative.  If we change this to an
    /// "unsigned" argument to enforce the restriction, we mask some
    /// errors that automatically convert, like "Cardinality(-1)".
    ///
    /// `Cardinality(long card)`
    fn from(card: i64) -> Self {
        let mut d_card = Integer::new(card);
        Assert!(
            card >= 0,
            "Cardinality must be a nonnegative integer, not {}",
            card
        );
        d_card += Integer::new(1);
        Cardinality { d_card }
    }
}

impl From<&Integer> for Cardinality {
    /// Construct a finite cardinality equal to the integer argument.
    /// The argument must be nonnegative.
    ///
    /// `Cardinality(const Integer& card)`
    fn from(card: &Integer) -> Self {
        let mut d_card = card.clone();
        Assert!(
            *card >= 0,
            "Cardinality must be a nonnegative integer, not {}",
            card.toString(None)
        );
        d_card += Integer::new(1);
        Cardinality { d_card }
    }
}

impl From<Integer> for Cardinality {
    /// `Cardinality(const Integer& card)`
    fn from(card: Integer) -> Self {
        Cardinality::from(&card)
    }
}

impl From<CardinalityBeth> for Cardinality {
    /// Construct an infinite cardinality equal to the given Beth number.
    ///
    /// `Cardinality(CardinalityBeth beth)`
    fn from(beth: CardinalityBeth) -> Self {
        Cardinality {
            d_card: -beth.getNumber() - Integer::new(1),
        }
    }
}

impl From<CardinalityUnknown> for Cardinality {
    /// Construct an unknown cardinality.
    ///
    /// `Cardinality(CardinalityUnknown)`
    fn from(_: CardinalityUnknown) -> Self {
        Cardinality {
            d_card: Integer::new(0),
        }
    }
}

impl Cardinality {
    /// Cardinality of the integers
    const s_intCard: Integer = Integer::new_const(-1);

    /// Cardinality of the reals
    #[allow(dead_code)]
    const s_realCard: Integer = Integer::new_const(-2);

    /// A representation for unknown cardinality
    const s_unknownCard: Integer = Integer::new_const(0);

    /// The cardinality of the set of integers: `Cardinality(CardinalityBeth(0))`.
    pub const INTEGERS: Cardinality = Cardinality {
        d_card: Integer::new_const(-1),
    };

    /// The cardinality of the set of real numbers: `Cardinality(CardinalityBeth(1))`.
    pub const REALS: Cardinality = Cardinality {
        d_card: Integer::new_const(-2),
    };

    /// The unknown cardinality: `Cardinality(CardinalityUnknown())`.
    pub const UNKNOWN_CARD: Cardinality = Cardinality {
        d_card: Integer::new_const(0),
    };

    /// `Cardinality::LESS`
    pub const LESS: CardinalityComparison = LESS;
    /// `Cardinality::EQUAL`
    pub const EQUAL: CardinalityComparison = EQUAL;
    /// `Cardinality::GREATER`
    pub const GREATER: CardinalityComparison = GREATER;
    /// `Cardinality::UNKNOWN`
    pub const UNKNOWN: CardinalityComparison = UNKNOWN;

    /// The constructors: `Cardinality(long card)`, `Cardinality(const
    /// Integer& card)`, `Cardinality(CardinalityBeth beth)`,
    /// `Cardinality(CardinalityUnknown)`, and the copy constructor.
    pub fn new(card: impl Into<Cardinality>) -> Self {
        card.into()
    }

    /// Returns true iff this cardinality is unknown.  "Unknown" in this
    /// sense means that the cardinality is completely unknown; it might
    /// be finite, or infinite---anything.  Large, finite cardinalities
    /// at the "ceiling" return "false" for isUnknown() and true for
    /// isFinite() and isLargeFinite().
    pub fn isUnknown(&self) -> bool {
        self.d_card == 0
    }

    /// Returns true iff this cardinality is finite.
    pub fn isFinite(&self) -> bool {
        self.d_card > 0
    }

    /// Returns true iff this cardinality is one
    pub fn isOne(&self) -> bool {
        self.d_card == 2
    }

    /// Returns true iff this cardinality is finite and large (i.e.,
    /// at the ceiling of representable finite cardinalities).
    pub fn isLargeFinite(&self) -> bool {
        self.d_card >= *s_largeFiniteCard
    }

    /// Returns true iff this cardinality is infinite.
    pub fn isInfinite(&self) -> bool {
        self.d_card < 0
    }

    /// Returns true iff this cardinality is finite or countably
    /// infinite.
    pub fn isCountable(&self) -> bool {
        self.isFinite() || self.d_card == Self::s_intCard
    }

    /// Return a finite cardinality as an integer. This method can only be called
    /// on finite cardinalities.
    pub fn getFiniteCardinality(&self) -> Integer {
        Assert!(self.isFinite(), "This cardinality is not finite.");
        Assert!(
            !self.isLargeFinite(),
            "This cardinality is finite, but too large to represent."
        );
        &self.d_card - Integer::new(1)
    }

    /// Return the Beth number of an infinite cardinality. This method can only be
    /// called on infinite cardinalities.
    pub fn getBethNumber(&self) -> Integer {
        Assert!(
            !self.isFinite() && !self.isUnknown(),
            "This cardinality is not infinite (or is unknown)."
        );
        -&self.d_card - Integer::new(1)
    }
}

impl AddAssign<&Cardinality> for Cardinality {
    /// Assigning addition of this cardinality with another.
    fn add_assign(&mut self, c: &Cardinality) {
        if self.isUnknown() {
            return;
        } else if c.isUnknown() {
            self.d_card = Self::s_unknownCard;
            return;
        }

        if c.isFinite() && self.isLargeFinite() {
            return;
        } else if self.isFinite() && c.isLargeFinite() {
            self.d_card = s_largeFiniteCard.clone();
            return;
        }

        if self.isFinite() && c.isFinite() {
            self.d_card += &c.d_card - Integer::new(1);
            return;
        }
        if self.compare(c) == LESS {
            *self = c.clone();
        }
        // cvc5's Unreachable() after this cannot be reached.
    }
}

impl MulAssign<&Cardinality> for Cardinality {
    /// Assigning multiplication of this cardinality with another.
    fn mul_assign(&mut self, c: &Cardinality) {
        if self.isUnknown() {
            return;
        } else if c.isUnknown() {
            self.d_card = Self::s_unknownCard;
            return;
        }

        if c.isFinite() && self.isLargeFinite() {
            return;
        } else if self.isFinite() && c.isLargeFinite() {
            self.d_card = s_largeFiniteCard.clone();
            return;
        }

        if self.compare(&Cardinality::new(0)) == EQUAL || c.compare(&Cardinality::new(0)) == EQUAL {
            *self = Cardinality::new(0);
        } else if !self.isFinite() || !c.isFinite() {
            if self.compare(c) == LESS {
                *self = c.clone();
            }
        } else {
            self.d_card -= Integer::new(1);
            self.d_card *= &c.d_card - Integer::new(1);
            self.d_card += Integer::new(1);
        }
        // cvc5's Unreachable() after this cannot be reached.
    }
}

impl BitXorAssign<&Cardinality> for Cardinality {
    /// Assigning exponentiation of this cardinality with another.
    ///
    /// `Cardinality& operator^=(const Cardinality& c)`
    fn bitxor_assign(&mut self, c: &Cardinality) {
        if self.isUnknown() {
            return;
        } else if c.isUnknown() {
            self.d_card = Self::s_unknownCard;
            return;
        }

        if c.isFinite() && self.isLargeFinite() {
            return;
        } else if self.isFinite() && c.isLargeFinite() {
            self.d_card = s_largeFiniteCard.clone();
            return;
        }

        if c.compare(&Cardinality::new(0)) == EQUAL {
            // (anything) ^ 0 == 1
            self.d_card = Integer::new(2); // remember, +1 for finite cardinalities
        } else if self.compare(&Cardinality::new(0)) == EQUAL {
            // 0 ^ (>= 1) == 0
        } else if self.compare(&Cardinality::new(1)) == EQUAL {
            // 1 ^ (>= 1) == 1
        } else if c.compare(&Cardinality::new(1)) == EQUAL {
            // (anything) ^ 1 == (that thing)
        } else if self.isFinite() && c.isFinite() {
            // finite ^ finite == finite
            let d_card = &self.d_card;
            let result = catch(|| {
                // Note: can throw an assertion if c is too big for
                // exponentiation
                if d_card - Integer::new(1) >= 2 && &c.d_card - Integer::new(1) >= 64 {
                    // don't bother, it's too large anyways
                    s_largeFiniteCard.clone()
                } else {
                    (d_card - Integer::new(1)).pow(c.d_card.getUnsignedInt().wrapping_sub(1))
                        + Integer::new(1)
                }
            });
            match result {
                Ok(v) => self.d_card = v,
                Err(t) if t.is::<IllegalArgumentException>() => {
                    self.d_card = s_largeFiniteCard.clone();
                }
                Err(t) => rethrow(t),
            }
        } else if !self.isFinite() && c.isFinite() {
            // inf ^ finite == inf
        } else {
            Assert!(
                self.compare(&Cardinality::new(2)) != LESS && !c.isFinite(),
                "fall-through case not as expected:\n{:p}\n{}",
                self,
                c
            );
            // (>= 2) ^ beth_k == beth_(k+1)
            // unless the base is already > the exponent
            if self.compare(c) == GREATER {
                return;
            }
            self.d_card = &c.d_card - Integer::new(1);
        }
        // cvc5's Unreachable() after this cannot be reached.
    }
}

/// `Cardinality& operator+=(const Cardinality& c)` and its relatives, with an
/// owned right operand.
macro_rules! cardinality_assign_owned {
    ($trait:ident, $method:ident) => {
        impl $trait<Cardinality> for Cardinality {
            fn $method(&mut self, c: Cardinality) {
                $trait::$method(self, &c)
            }
        }
    };
}
cardinality_assign_owned!(AddAssign, add_assign);
cardinality_assign_owned!(MulAssign, mul_assign);
cardinality_assign_owned!(BitXorAssign, bitxor_assign);

/// `Cardinality operator+(const Cardinality& c) const` and its relatives,
/// which apply the assigning operator to a copy, for each combination of owned
/// and borrowed operands.
macro_rules! cardinality_binop {
    ($trait:ident, $method:ident, $assign:ident) => {
        impl $trait<&Cardinality> for &Cardinality {
            type Output = Cardinality;
            fn $method(self, c: &Cardinality) -> Cardinality {
                let mut card = self.clone();
                card.$assign(c);
                card
            }
        }
        impl $trait<Cardinality> for &Cardinality {
            type Output = Cardinality;
            fn $method(self, c: Cardinality) -> Cardinality {
                $trait::$method(self, &c)
            }
        }
        impl $trait<&Cardinality> for Cardinality {
            type Output = Cardinality;
            fn $method(mut self, c: &Cardinality) -> Cardinality {
                self.$assign(c);
                self
            }
        }
        impl $trait<Cardinality> for Cardinality {
            type Output = Cardinality;
            fn $method(mut self, c: Cardinality) -> Cardinality {
                self.$assign(&c);
                self
            }
        }
    };
}
// Add two cardinalities.
cardinality_binop!(Add, add, add_assign);
// Multiply two cardinalities.
cardinality_binop!(Mul, mul, mul_assign);
// Exponentiation of two cardinalities.
cardinality_binop!(BitXor, bitxor, bitxor_assign);

impl Cardinality {
    /// Compare two cardinalities.  This can return UNKNOWN if two
    /// finite cardinalities are at the ceiling (and thus not precisely
    /// represented), or if one or the other is the special "unknown"
    /// cardinality.
    pub fn compare(&self, c: &Cardinality) -> CardinalityComparison {
        if self.isUnknown() || c.isUnknown() {
            UNKNOWN
        } else if self.isLargeFinite() {
            if c.isLargeFinite() {
                UNKNOWN
            } else if c.isFinite() {
                GREATER
            } else {
                Assert!(c.isInfinite());
                LESS
            }
        } else if c.isLargeFinite() {
            if self.isLargeFinite() {
                UNKNOWN
            } else if self.isFinite() {
                LESS
            } else {
                Assert!(self.isInfinite());
                GREATER
            }
        } else if self.isInfinite() {
            if c.isFinite() {
                GREATER
            } else {
                // d_card < c.d_card ? GREATER : (d_card == c.d_card ? EQUAL : LESS)
                match self.d_card.cmp(&c.d_card) {
                    Ordering::Less => GREATER,
                    Ordering::Equal => EQUAL,
                    Ordering::Greater => LESS,
                }
            }
        } else if c.isInfinite() {
            Assert!(self.isFinite());
            LESS
        } else {
            Assert!(self.isFinite() && !self.isLargeFinite());
            Assert!(c.isFinite() && !c.isLargeFinite());
            if self.d_card < c.d_card {
                LESS
            } else if self.d_card == c.d_card {
                EQUAL
            } else {
                GREATER
            }
        }
    }

    /// Return a string representation of this cardinality.
    pub fn toString(&self) -> String {
        self.to_string()
    }

    /// Compare two cardinalities and if it is known that the current
    /// cardinality is smaller or equal to c, it returns true.
    pub fn knownLessThanOrEqual(&self, c: &Cardinality) -> bool {
        let cmp = self.compare(c);
        cmp == LESS || cmp == EQUAL
    }
}

impl fmt::Display for CardinalityBeth {
    /// Print an element of the InfiniteCardinality enumeration.
    ///
    /// `std::ostream& operator<<(std::ostream& out, CardinalityBeth b)`
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "beth[{}]", self.getNumber())
    }
}

impl fmt::Display for Cardinality {
    /// Print a cardinality in a human-readable fashion.
    ///
    /// `std::ostream& operator<<(std::ostream& out, const Cardinality& c)`
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let c = self;
        // eikon: cvc5 prints a finite cardinality through
        // getFiniteCardinality(), which asserts that it is not large, and
        // without assertions prints `d_card - 1` of a large one, 2^64, which
        // is not its cardinality (docs/cvc5-changes.md, "Printing a large
        // finite cardinality"). eikon does not copy the bug: it prints a large
        // finite cardinality, which is at least 2^64, as `>= 2^64`.
        if c.isUnknown() {
            write!(f, "Cardinality::UNKNOWN")
        } else if c.isLargeFinite() {
            write!(f, ">= 2^64")
        } else if c.isFinite() {
            write!(f, "{}", c.getFiniteCardinality())
        } else {
            write!(f, "{}", CardinalityBeth::new(&c.getBethNumber()))
        }
    }
}
