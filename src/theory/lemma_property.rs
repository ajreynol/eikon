//! Port of src/theory/lemma_property.{h,cpp}.
//!
//! eikon: `LemmaProperty` is a newtype over `uint32_t`, since a C++
//! `enum class` holds any value of its underlying type, which `|` makes (as
//! `SkolemFlags`, docs/porting.md).

use std::fmt;
use std::ops::{BitAnd, BitAndAssign, BitOr, BitOrAssign};

/// Properties of lemmas
#[derive(Copy, Clone, Default, PartialEq, Eq, Hash, Debug)]
pub struct LemmaProperty(pub u32);

impl LemmaProperty {
    /// default
    pub const NONE: LemmaProperty = LemmaProperty(0);
    /// whether the lemma is removable
    pub const REMOVABLE: LemmaProperty = LemmaProperty(1);
    /// whether the processing of the lemma should send atoms to the caller
    pub const SEND_ATOMS: LemmaProperty = LemmaProperty(2);
    /// whether the lemma is part of the justification for answering "sat"
    pub const NEEDS_JUSTIFY: LemmaProperty = LemmaProperty(4);
    /// the lemma can be inprocessed
    pub const INPROCESS: LemmaProperty = LemmaProperty(8);
    /// the lemma is local to the SAT context
    pub const LOCAL: LemmaProperty = LemmaProperty(16);
}

impl BitOr for LemmaProperty {
    type Output = LemmaProperty;

    /// Define operator lhs | rhs
    fn bitor(self, rhs: LemmaProperty) -> LemmaProperty {
        LemmaProperty(self.0 | rhs.0)
    }
}

impl BitOrAssign for LemmaProperty {
    /// Define operator lhs |= rhs
    fn bitor_assign(&mut self, rhs: LemmaProperty) {
        *self = *self | rhs;
    }
}

impl BitAnd for LemmaProperty {
    type Output = LemmaProperty;

    /// Define operator lhs & rhs
    fn bitand(self, rhs: LemmaProperty) -> LemmaProperty {
        LemmaProperty(self.0 & rhs.0)
    }
}

impl BitAndAssign for LemmaProperty {
    /// Define operator lhs &= rhs
    fn bitand_assign(&mut self, rhs: LemmaProperty) {
        *self = *self & rhs;
    }
}

/// is the removable bit set on p?
pub fn isLemmaPropertyRemovable(p: LemmaProperty) -> bool {
    (p & LemmaProperty::REMOVABLE) == LemmaProperty::REMOVABLE
}

/// is the send atoms bit set on p?
pub fn isLemmaPropertySendAtoms(p: LemmaProperty) -> bool {
    (p & LemmaProperty::SEND_ATOMS) == LemmaProperty::SEND_ATOMS
}

/// is the needs justify bit set on p?
pub fn isLemmaPropertyNeedsJustify(p: LemmaProperty) -> bool {
    (p & LemmaProperty::NEEDS_JUSTIFY) == LemmaProperty::NEEDS_JUSTIFY
}

/// is the inprocess bit set on p?
pub fn isLemmaPropertyInprocess(p: LemmaProperty) -> bool {
    (p & LemmaProperty::INPROCESS) == LemmaProperty::INPROCESS
}

/// is the local bit set on p?
pub fn isLemmaPropertyLocal(p: LemmaProperty) -> bool {
    (p & LemmaProperty::LOCAL) == LemmaProperty::LOCAL
}

impl fmt::Display for LemmaProperty {
    /// Writes an lemma property name to a stream.
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        let p = *self;
        if p == LemmaProperty::NONE {
            out.write_str("NONE")
        } else {
            out.write_str("{")?;
            if isLemmaPropertyRemovable(p) {
                out.write_str(" REMOVABLE")?;
            }
            if isLemmaPropertySendAtoms(p) {
                out.write_str(" SEND_ATOMS")?;
            }
            if isLemmaPropertyNeedsJustify(p) {
                out.write_str(" NEEDS_JUSTIFY")?;
            }
            if isLemmaPropertyInprocess(p) {
                out.write_str(" INPROCESS")?;
            }
            if isLemmaPropertyLocal(p) {
                out.write_str(" LOCAL")?;
            }
            out.write_str(" }")
        }
    }
}
