//! Port of src/expr/sequence.{h,cpp}.
//!
//! The sequence data type.
//!
//! `std::string::npos` is `usize::MAX`.

use crate::base::ostream::{StreamOut, ostream, stringstream};
use crate::stream;
use std::cmp::Ordering;

use crate::Assert;
use crate::expr::node::{Node, NodeHashFunction};
use crate::expr::type_node::TypeNode;
use crate::util::hash::fnv1a;

/// `std::string::npos`
const npos: usize = usize::MAX;

/// The cvc5 sequence class
///
/// This data structure is the domain of values for the sequence type.
#[derive(Clone, Debug)]
pub struct Sequence {
    /// The element type of the sequence
    d_type: TypeNode,
    /// The data of the sequence
    d_seq: Vec<Node>,
}

impl Default for Sequence {
    /// eikon: cvc5's default Sequence has no type.
    fn default() -> Sequence {
        Sequence {
            d_type: TypeNode::null(),
            d_seq: Vec::new(),
        }
    }
}

impl Sequence {
    /// constructors for Sequence
    ///
    /// Internally, a cvc5::internal::Sequence is represented by a vector of Nodes
    /// (d_seq), where each Node in this vector must be a constant.
    pub fn new(t: &TypeNode, s: &[Node]) -> Sequence {
        Sequence {
            d_type: t.clone(),
            d_seq: s.to_vec(),
        }
    }

    pub fn concat(&self, other: &Sequence) -> Sequence {
        Assert!(self.getType() == other.getType());
        let mut ret_vec = self.d_seq.clone();
        ret_vec.extend(other.d_seq.iter().cloned());
        Sequence::new(self.getType(), &ret_vec)
    }

    pub fn strncmp(&self, y: &Sequence, n: usize) -> bool {
        Assert!(self.getType() == y.getType());
        let mut n = n;
        let b = if self.size() >= y.size() {
            self.size()
        } else {
            y.size()
        };
        let s = if self.size() <= y.size() {
            self.size()
        } else {
            y.size()
        };
        if n > s {
            if b != s {
                return false;
            }
            n = s;
        }
        for i in 0..n {
            if self.nth(i) != y.nth(i) {
                return false;
            }
        }
        true
    }

    pub fn rstrncmp(&self, y: &Sequence, n: usize) -> bool {
        Assert!(self.getType() == y.getType());
        let mut n = n;
        let b = if self.size() >= y.size() {
            self.size()
        } else {
            y.size()
        };
        let s = if self.size() <= y.size() {
            self.size()
        } else {
            y.size()
        };
        if n > s {
            if b != s {
                return false;
            }
            n = s;
        }
        for i in 0..n {
            if self.nth(self.size() - i - 1) != y.nth(y.size() - i - 1) {
                return false;
            }
        }
        true
    }

    /// is this the empty sequence?
    pub fn empty(&self) -> bool {
        self.d_seq.is_empty()
    }

    // isLeq ("is less than or equal to sequence y"): declared in cvc5 but
    // never defined; not ported.

    /// Return the length of the sequence
    pub fn size(&self) -> usize {
        self.d_seq.len()
    }

    /// Return true if this sequence is a repetition of the same element
    pub fn isRepeated(&self) -> bool {
        if self.size() > 1 {
            let f = self.nth(0).clone();
            for i in 1..self.size() {
                if f != *self.nth(i) {
                    return false;
                }
            }
        }
        true
    }

    /// Return the first position y occurs in this sequence, or std::string::npos
    /// otherwise.
    pub fn find(&self, y: &Sequence, start: Option<usize>) -> usize {
        let start = start.unwrap_or(0);
        Assert!(self.getType() == y.getType());
        if self.size() < y.size() + start {
            return npos;
        }
        if y.empty() {
            return start;
        }
        if self.empty() {
            return npos;
        }
        match search(&self.d_seq[start..], &y.d_seq) {
            Some(i) => start + i,
            None => npos,
        }
    }

    /// Return the first position y occurs in this sequence searching from the end,
    /// or std::string::npos otherwise.
    pub fn rfind(&self, y: &Sequence, start: Option<usize>) -> usize {
        let start = start.unwrap_or(0);
        Assert!(self.getType() == y.getType());
        if self.size() < y.size() + start {
            return npos;
        }
        if y.empty() {
            return start;
        }
        if self.empty() {
            return npos;
        }
        let rseq: Vec<&Node> = self.d_seq.iter().rev().collect();
        let ry: Vec<&Node> = y.d_seq.iter().rev().collect();
        match search(&rseq[start..], &ry) {
            Some(i) => start + i,
            None => npos,
        }
    }

    /// Returns true if y is a prefix of this
    pub fn hasPrefix(&self, y: &Sequence) -> bool {
        Assert!(self.getType() == y.getType());
        let s = self.size();
        let ys = y.size();
        if ys > s {
            return false;
        }
        for i in 0..ys {
            if self.nth(i) != y.nth(i) {
                return false;
            }
        }
        true
    }

    /// Returns true if y is a suffix of this
    pub fn hasSuffix(&self, y: &Sequence) -> bool {
        Assert!(self.getType() == y.getType());
        let s = self.size();
        let ys = y.size();
        if ys > s {
            return false;
        }
        let idiff = s - ys;
        for i in 0..ys {
            if self.nth(i + idiff) != y.nth(i) {
                return false;
            }
        }
        true
    }

    /// Replace the character at index i in this sequence with t
    pub fn update(&self, i: usize, t: &Sequence) -> Sequence {
        Assert!(self.getType() == t.getType());
        if i < self.size() {
            let mut vec: Vec<Node> = self.d_seq[..i].to_vec();
            let remNum = self.size() - i;
            let tnum = t.d_seq.len();
            if tnum >= remNum {
                vec.extend(t.d_seq[..remNum].iter().cloned());
            } else {
                vec.extend(t.d_seq.iter().cloned());
                vec.extend(self.d_seq[i + tnum..].iter().cloned());
            }
            return Sequence::new(self.getType(), &vec);
        }
        self.clone()
    }

    /// Replace the first occurrence of s in this sequence with t
    pub fn replace(&self, s: &Sequence, t: &Sequence) -> Sequence {
        Assert!(self.getType() == s.getType());
        Assert!(self.getType() == t.getType());
        let ret = self.find(s, None);
        if ret != npos {
            let mut vec: Vec<Node> = Vec::new();
            vec.extend(self.d_seq[..ret].iter().cloned());
            vec.extend(t.d_seq.iter().cloned());
            vec.extend(self.d_seq[ret + s.size()..].iter().cloned());
            return Sequence::new(self.getType(), &vec);
        }
        self.clone()
    }

    /// Return the subsequence of this sequence starting at index i
    ///
    /// Return the subsequence of this sequence starting at index i with size at
    /// most j.
    ///
    /// eikon: `substr(i)` and `substr(i, j)`.
    pub fn substr(&self, i: usize, j: Option<usize>) -> Sequence {
        match j {
            None => {
                Assert!(i <= self.size());
                let retVec: Vec<Node> = self.d_seq[i..].to_vec();
                Sequence::new(self.getType(), &retVec)
            }
            Some(j) => {
                Assert!(i + j <= self.size());
                let retVec: Vec<Node> = self.d_seq[i..i + j].to_vec();
                Sequence::new(self.getType(), &retVec)
            }
        }
    }

    /// Return the prefix of this sequence of size at most i
    pub fn prefix(&self, i: usize) -> Sequence {
        self.substr(0, Some(i))
    }

    /// Return the suffix of this sequence of size at most i
    pub fn suffix(&self, i: usize) -> Sequence {
        self.substr(self.size() - i, Some(i))
    }

    /// sequence overlap
    ///
    /// if overlap returns m>0,
    /// then the maximal suffix of this sequence that is a prefix of y is of length
    /// m.
    ///
    /// For example, if x is "abcdef", then:
    /// x.overlap("defg") = 3
    /// x.overlap("ab") = 0
    /// x.overlap("d") = 0
    /// x.overlap("bcdefdef") = 5
    pub fn overlap(&self, y: &Sequence) -> usize {
        Assert!(self.getType() == y.getType());
        let mut i = if self.size() < y.size() {
            self.size()
        } else {
            y.size()
        };
        while i > 0 {
            let s = self.suffix(i);
            let p = y.prefix(i);
            if s == p {
                return i;
            }
            i -= 1;
        }
        i
    }

    /// sequence reverse overlap
    ///
    /// if roverlap returns m>0,
    /// then the maximal prefix of this sequence that is a suffix of y is of length
    /// m.
    ///
    /// For example, if x is "abcdef", then:
    /// x.roverlap("aaabc") = 3
    /// x.roverlap("def") = 0
    /// x.roverlap("d") = 0
    /// x.roverlap("defabcde") = 5
    ///
    /// Notice that x.overlap(y) = y.roverlap(x)
    pub fn roverlap(&self, y: &Sequence) -> usize {
        Assert!(self.getType() == y.getType());
        let mut i = if self.size() < y.size() {
            self.size()
        } else {
            y.size()
        };
        while i > 0 {
            let s = self.prefix(i);
            let p = y.suffix(i);
            if s == p {
                return i;
            }
            i -= 1;
        }
        i
    }

    /// get the element type of the sequence
    pub fn getType(&self) -> &TypeNode {
        &self.d_type
    }

    /// get the internal Node representation of this sequence
    pub fn getVec(&self) -> &Vec<Node> {
        &self.d_seq
    }

    /// get the internal node value of the first element in this sequence
    pub fn front(&self) -> &Node {
        Assert!(!self.d_seq.is_empty());
        &self.d_seq[0]
    }

    /// get the internal node value of the last element in this sequence
    pub fn back(&self) -> &Node {
        Assert!(!self.d_seq.is_empty());
        &self.d_seq[self.d_seq.len() - 1]
    }

    /// @return The element at the i-th position
    pub fn nth(&self, i: usize) -> &Node {
        Assert!(i < self.size());
        &self.d_seq[i]
    }

    /// Returns the maximum sequence length representable by this class.
    /// Corresponds to the maximum size of d_seq.
    pub fn maxSize() -> usize {
        u32::MAX as usize
    }

    /// Returns a negative number if *this < y, 0 if *this and y are equal and a
    /// positive number if *this > y.
    #[allow(clippy::should_implement_trait)]
    fn cmp(&self, y: &Sequence) -> i32 {
        if self.getType() != y.getType() {
            return if self.getType() < y.getType() { -1 } else { 1 };
        }
        if self.size() != y.size() {
            return if self.size() < y.size() { -1 } else { 1 };
        }
        for i in 0..self.size() {
            if self.nth(i) != y.nth(i) {
                return if self.nth(i) < y.nth(i) { -1 } else { 1 };
            }
        }
        0
    }
}

/// eikon: `std::search`: the first position at which `needle` occurs in
/// `haystack`.
fn search<T: PartialEq>(haystack: &[T], needle: &[T]) -> Option<usize> {
    if needle.is_empty() {
        return Some(0);
    }
    haystack.windows(needle.len()).position(|w| w == needle)
}

impl PartialEq for Sequence {
    fn eq(&self, y: &Sequence) -> bool {
        self.cmp(y) == 0
    }
}

impl Eq for Sequence {}

impl PartialOrd for Sequence {
    fn partial_cmp(&self, y: &Sequence) -> Option<Ordering> {
        Some(self.cmp(y).cmp(&0))
    }
}

/// `std::ostream& operator<<(std::ostream& os, const Sequence& s)`: the
/// elements are printed with a fresh stream's settings, as cvc5 prints them
/// to a `std::stringstream`.
impl StreamOut for Sequence {
    fn stream_out(&self, os: &mut dyn ostream) {
        let vec = self.getVec();
        let mut ss = stringstream::new();
        if vec.is_empty() {
            stream!(&mut ss, "(as seq.empty ", self.getType(), ")");
        } else {
            stream!(&mut ss, "(seq.++");
            for n in vec {
                stream!(&mut ss, " ", n);
            }
            stream!(&mut ss, ")");
        }
        stream!(os, ss.str());
    }
}

pub struct SequenceHashFunction;

impl SequenceHashFunction {
    pub fn hash(s: &Sequence) -> usize {
        let mut ret: u64 = fnv1a::offsetBasis;
        let vec = s.getVec();
        for n in vec {
            ret = fnv1a::fnv1a_64(ret, Some(NodeHashFunction::hash(n) as u64));
        }
        ret as usize
    }
}
