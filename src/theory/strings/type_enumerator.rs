//! Port of src/theory/strings/type_enumerator.{h,cpp}.
//!
//! Enumerators for strings.
//!
//! eikon: `SEnumLen` is a trait (docs/porting.md, "Inheritance and virtual
//! methods"), whose data members are in `SEnumLen_data`, which
//! `StringEnumLen` and `SeqEnumLen` hold as their field `base`. Constructors
//! that differ only by a trailing `endLength` are one function whose
//! `endLength` is an `Option`; `StringEnumLen`'s, whose `endLength` comes
//! before `card`, is `new_endLength`. The copy constructors cvc5 writes out
//! (`WordIter`, `SEnumLen`, `SeqEnumLen`, `StringEnumerator`,
//! `SequenceEnumerator`) copy every member, so they are derived. The
//! assertion that `d_elementEnumerator` is not null is left out: it is a
//! `Box`.

use std::collections::BTreeMap;
use std::rc::Rc;

use crate::Assert;
use crate::expr::kind::{Kind, TypeConstant};
use crate::expr::node::Node;
use crate::expr::node_manager::NodeManager;
use crate::expr::sequence::Sequence;
use crate::expr::type_node::TypeNode;
use crate::theory::strings::utils;
use crate::theory::type_enumerator::{
    TypeEnumerator, TypeEnumeratorInterface, TypeEnumeratorInterface_data, TypeEnumeratorProperties,
};
use crate::util::string::String;

/// Make standard model constant
///
/// In our string representation, we represent characters using vectors
/// of unsigned integers indicating code points for the characters of that
/// string.
///
/// To make models user-friendly, we make unsigned integer 0 correspond to the
/// 65th character ("A") in the ASCII alphabet to make models intuitive. In
/// particular, say if we have a set of string variables that are distinct but
/// otherwise unconstrained, then the model may assign them "A", "B", "C", ...
///
/// @param vec The code points of the string in a given model,
/// @param cardinality The cardinality of the alphabet,
/// @return A string whose characters have the code points corresponding
/// to vec in the standard model construction described above.
pub fn makeStandardModelConstant(nm: &NodeManager, vec: &[u32], cardinality: u32) -> Node {
    let mut mvec: Vec<u32> = Vec::new();
    // if we contain all of the printable characters
    if cardinality >= 255 {
        for &v in vec {
            // convert
            Assert!(v < cardinality);
            let curr: u32 = if v <= 61 {
                // first 62 printable characters [\u{65}-\u{126}]: 'A', 'B', 'C', ...
                v + 65
            } else if v <= 94 {
                // remaining 33 printable characters [\u{32}-\u{64}]: ' ', '!', '"', ...
                v - 30
            } else {
                // the remaining characters, starting with \u{127} and wrapping around
                // the first 32 non-printable characters.
                v.wrapping_add(32) % cardinality
            };
            mvec.push(curr);
        }
    } else {
        mvec = vec.to_vec();
    }
    nm.mkConst(&String::new(mvec))
}

/// Generic iteration over vectors of indices of a given start/end length.
#[derive(Clone)]
pub struct WordIter {
    /// Whether we have an end length
    d_hasEndLength: bool,
    /// The end length
    d_endLength: u32,
    /// The data.
    d_data: Vec<u32>,
}

impl WordIter {
    /// This iterator will start with words at length startLength and continue
    /// indefinitely.
    ///
    /// eikon: and, with `endLength`, cvc5's other constructor:
    /// This iterator will start with words at length startLength and continue
    /// until length endLength.
    pub fn new(startLength: u32, endLength: Option<u32>) -> WordIter {
        let mut this = WordIter {
            d_hasEndLength: endLength.is_some(),
            d_endLength: endLength.unwrap_or(0),
            d_data: Vec::new(),
        };
        for _ in 0..startLength {
            this.d_data.push(0);
        }
        this
    }
    /// Get the current data
    pub fn getData(&self) -> &[u32] {
        &self.d_data
    }
    /// Increment assuming the cardinality of the alphabet is card. Notice that
    /// the value of card may be different for multiple calls; the caller is
    /// responsible for using this function to achieve the required result. This
    /// is required for enumerating sequences where the cardinality of the
    /// alphabet is not known upfront, but a lower bound can be determined.
    ///
    /// This method returns true if the increment was successful, otherwise we
    /// are finished with this iterator.
    pub fn increment(&mut self, card: u32) -> bool {
        for i in 0..self.d_data.len() {
            if self.d_data[i] + 1 < card {
                self.d_data[i] += 1;
                return true;
            } else {
                self.d_data[i] = 0;
            }
        }
        if self.d_hasEndLength && self.d_data.len() == self.d_endLength as usize {
            return false;
        }
        // otherwise increase length
        self.d_data.push(0);
        true
    }
}

/// eikon: the data members of `SEnumLen`, which `StringEnumLen` and
/// `SeqEnumLen` hold as their field `base`; `SEnumLen(tn, startLength)` and
/// `SEnumLen(tn, startLength, endLength)` are `SEnumLen_data::new`.
#[derive(Clone)]
pub struct SEnumLen_data {
    /// The type we are enumerating
    d_type: TypeNode,
    /// The word iterator utility
    d_witer: Box<WordIter>,
    /// The current term
    d_curr: Node,
}

impl SEnumLen_data {
    pub fn new(tn: &TypeNode, startLength: u32, endLength: Option<u32>) -> SEnumLen_data {
        SEnumLen_data {
            d_type: tn.clone(),
            d_witer: Box::new(WordIter::new(startLength, endLength)),
            d_curr: Node::null(),
        }
    }
}

/// A virtual class for enumerating string-like terms, with a similar
/// interface to the one above.
pub trait SEnumLen {
    /// eikon: the enumerator's `base`, for the methods below.
    fn SEnumLen_data(&self) -> &SEnumLen_data;
    /// Get current term
    fn getCurrent(&self) -> Node {
        self.SEnumLen_data().d_curr.clone()
    }
    /// Is this enumerator finished?
    fn isFinished(&self) -> bool {
        self.SEnumLen_data().d_curr.isNull()
    }
    /// increment, returns true if the increment was successful.
    fn increment(&mut self) -> bool;
}

/// Enumerates string values for a given length.
#[derive(Clone)]
pub struct StringEnumLen {
    base: SEnumLen_data,
    /// The associated node manager
    d_nm: Rc<NodeManager>,
    /// The cardinality of the alphabet
    d_cardinality: u32,
}

impl StringEnumLen {
    /// For strings
    pub fn new(nm: &NodeManager, startLength: u32, card: u32) -> StringEnumLen {
        let mut this = StringEnumLen {
            base: SEnumLen_data::new(&nm.stringType(), startLength, None),
            d_nm: nm.this(),
            d_cardinality: card,
        };
        this.mkCurr();
        this
    }
    pub fn new_endLength(
        nm: &NodeManager,
        startLength: u32,
        endLength: u32,
        card: u32,
    ) -> StringEnumLen {
        let mut this = StringEnumLen {
            base: SEnumLen_data::new(&nm.stringType(), startLength, Some(endLength)),
            d_nm: nm.this(),
            d_cardinality: card,
        };
        this.mkCurr();
        this
    }
    /// Make the current term from d_data
    fn mkCurr(&mut self) {
        self.base.d_curr =
            makeStandardModelConstant(&self.d_nm, self.base.d_witer.getData(), self.d_cardinality);
    }
}

impl SEnumLen for StringEnumLen {
    fn SEnumLen_data(&self) -> &SEnumLen_data {
        &self.base
    }
    /// increment
    fn increment(&mut self) -> bool {
        // always use the same cardinality
        if !self.base.d_witer.increment(self.d_cardinality) {
            self.base.d_curr = Node::null();
            return false;
        }
        self.mkCurr();
        true
    }
}

/// Enumerates sequence values for a given length.
#[derive(Clone)]
pub struct SeqEnumLen {
    base: SEnumLen_data,
    /// The associated node manager
    d_nm: Rc<NodeManager>,
    /// an enumerator for the elements' type
    d_elementEnumerator: Box<TypeEnumerator>,
    /// The domain
    d_elementDomain: Vec<Node>,
}

impl SeqEnumLen {
    /// For sequences
    pub fn new(
        nm: &NodeManager,
        tn: &TypeNode,
        tep: Option<&Rc<TypeEnumeratorProperties>>,
        startLength: u32,
        endLength: Option<u32>,
    ) -> SeqEnumLen {
        let base = SEnumLen_data::new(tn, startLength, endLength);
        let d_elementEnumerator = Box::new(TypeEnumerator::new(
            &base.d_type.getSequenceElementType(),
            tep,
        ));
        let mut this = SeqEnumLen {
            base,
            d_nm: nm.this(),
            d_elementEnumerator,
            d_elementDomain: Vec::new(),
        };
        if endLength.is_some() {
            // ensure non-empty element domain
            let e = this.d_elementEnumerator.star();
            this.d_elementDomain.push(e);
            this.d_elementEnumerator.inc();
        }
        this.mkCurr();
        this
    }
    /// Make the current term from d_data
    fn mkCurr(&mut self) {
        let mut seq: Vec<Node> = Vec::new();
        let data = self.base.d_witer.getData();
        for &i in data {
            Assert!((i as usize) < self.d_elementDomain.len());
            seq.push(self.d_elementDomain[i as usize].clone());
        }
        // make sequence from seq
        self.base.d_curr = self.d_nm.mkConst(&Sequence::new(
            &self.base.d_type.getSequenceElementType(),
            &seq,
        ));
    }
}

impl SEnumLen for SeqEnumLen {
    fn SEnumLen_data(&self) -> &SEnumLen_data {
        &self.base
    }
    /// increment
    fn increment(&mut self) -> bool {
        if !self.d_elementEnumerator.isFinished() {
            // yet to establish domain
            let e = self.d_elementEnumerator.star();
            self.d_elementDomain.push(e);
            self.d_elementEnumerator.inc();
        }
        // the current cardinality is the domain size of the element
        if !self
            .base
            .d_witer
            .increment(self.d_elementDomain.len() as u32)
        {
            Assert!(self.d_elementEnumerator.isFinished());
            self.base.d_curr = Node::null();
            return false;
        }
        self.mkCurr();
        true
    }
}

/// Set of the above class
pub struct SEnumLenSet {
    /// an enumerator for the element's type
    d_tep: Option<Rc<TypeEnumeratorProperties>>,
    /// for each start length, type
    d_sels: BTreeMap<(usize, TypeNode), Box<dyn SEnumLen>>,
}

impl SEnumLenSet {
    /// constructor
    pub fn new(tep: Option<&Rc<TypeEnumeratorProperties>>) -> SEnumLenSet {
        SEnumLenSet {
            d_tep: tep.cloned(),
            d_sels: BTreeMap::new(),
        }
    }
    /// Get enumerator for length, type
    pub fn getEnumerator(&mut self, len: usize, tn: &TypeNode) -> &mut dyn SEnumLen {
        let key: (usize, TypeNode) = (len, tn.clone());
        if self.d_sels.contains_key(&key) {
            return self.d_sels.get_mut(&key).unwrap().as_mut();
        }
        if tn.isString() {
            // string-only
            let card = match &self.d_tep {
                Some(tep) => tep.getStringsAlphabetCard(),
                None => utils::getDefaultAlphabetCardinality(),
            };
            let e =
                StringEnumLen::new_endLength(&tn.getNodeManager(), len as u32, len as u32, card);
            self.d_sels.insert(key.clone(), Box::new(e));
        } else {
            let e = SeqEnumLen::new(
                &tn.getNodeManager(),
                tn,
                self.d_tep.as_ref(),
                len as u32,
                Some(len as u32),
            );
            self.d_sels.insert(key.clone(), Box::new(e));
        }
        self.d_sels.get_mut(&key).unwrap().as_mut()
    }
}

#[derive(Clone)]
pub struct StringEnumerator {
    base: TypeEnumeratorInterface_data,
    /// underlying string enumerator
    d_wenum: StringEnumLen,
}

impl StringEnumerator {
    pub fn new(r#type: &TypeNode, tep: Option<&Rc<TypeEnumeratorProperties>>) -> StringEnumerator {
        let card = match tep {
            Some(tep) => tep.getStringsAlphabetCard(),
            None => utils::getDefaultAlphabetCardinality(),
        };
        let this = StringEnumerator {
            base: TypeEnumeratorInterface_data::new(r#type),
            d_wenum: StringEnumLen::new(&r#type.getNodeManager(), 0, card),
        };
        Assert!(
            r#type.getKind() == Kind::TYPE_CONSTANT
                && *r#type.getConst::<TypeConstant>() == TypeConstant::STRING_TYPE
        );
        this
    }
}

impl TypeEnumeratorInterface for StringEnumerator {
    fn TypeEnumeratorInterface_data(&self) -> &TypeEnumeratorInterface_data {
        &self.base
    }
    /// get the current term
    fn star(&mut self) -> Node {
        self.d_wenum.getCurrent()
    }
    /// increment
    fn inc(&mut self) -> &mut dyn TypeEnumeratorInterface {
        self.d_wenum.increment();
        self
    }
    /// is this enumerator finished?
    fn isFinished(&mut self) -> bool {
        self.d_wenum.isFinished()
    }
}

#[derive(Clone)]
pub struct SequenceEnumerator {
    base: TypeEnumeratorInterface_data,
    /// underlying sequence enumerator
    d_wenum: SeqEnumLen,
}

impl SequenceEnumerator {
    pub fn new(
        r#type: &TypeNode,
        tep: Option<&Rc<TypeEnumeratorProperties>>,
    ) -> SequenceEnumerator {
        SequenceEnumerator {
            base: TypeEnumeratorInterface_data::new(r#type),
            d_wenum: SeqEnumLen::new(&r#type.getNodeManager(), r#type, tep, 0, None),
        }
    }
}

impl TypeEnumeratorInterface for SequenceEnumerator {
    fn TypeEnumeratorInterface_data(&self) -> &TypeEnumeratorInterface_data {
        &self.base
    }
    fn star(&mut self) -> Node {
        self.d_wenum.getCurrent()
    }
    fn inc(&mut self) -> &mut dyn TypeEnumeratorInterface {
        self.d_wenum.increment();
        self
    }
    fn isFinished(&mut self) -> bool {
        self.d_wenum.isFinished()
    }
}
