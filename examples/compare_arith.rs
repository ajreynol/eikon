//! eikon only: the eikon side of scripts/compare-arith, which prints for each
//! case what scripts/compare-arith.cpp prints with cvc5's Integer and
//! Rational.
//!
//! It does the same for BitVector, Cardinality and the structs of the
//! constant kinds.
//!
//! It does the same for String, FfSize, FiniteFieldValue, RoundingMode and
//! FloatingPointSize. `String` is std's here, and cvc5's is `eikon::String`.
//!
//! And for RealAlgebraicNumber, as cvc5's safe build has it, without libpoly.
//!
//! It does the same for FloatingPoint and the conversion sorts.

// The results are listed in the order the C++ driver prints them.
#![allow(clippy::vec_init_then_push)]
// `x == x` is compared deliberately: C++ derives it from operator==.
#![allow(clippy::eq_op)]

use std::io::{BufRead, Write};

use eikon::base::exception::catch;
use eikon::base::exception::{Exception, Thrown};
use eikon::base::stdexcept::invalid_argument;
use eikon::strings::StringHashFunction;
use eikon::{
    CVC5_NUM_ROUNDING_MODES, FfSize, FfSizeHashFunction, FiniteFieldValue,
    FiniteFieldValueHashFunction, FloatingPointSize, FloatingPointSizeHashFunction, RoundingMode,
    RoundingModeHashFunction, validExponentSize, validSignificandSize,
};
use eikon::{
    FloatingPoint, FloatingPointConvertSort, FloatingPointConvertSortHashFunction,
    FloatingPointHashFunction, FloatingPointToBV, FloatingPointToBVHashFunction,
    FloatingPointToFPFloatingPoint, FloatingPointToFPIEEEBitVector, FloatingPointToFPReal,
    FloatingPointToFPSignedBitVector, FloatingPointToFPUnsignedBitVector, FloatingPointToSBV,
    FloatingPointToSBVTotal, FloatingPointToUBV, FloatingPointToUBVTotal,
};
use eikon::{Integer, Rational};

use eikon::{
    BitVector, BitVectorBit, BitVectorBitHashFunction, BitVectorExtract,
    BitVectorExtractHashFunction, BitVectorHashFunction, BitVectorRepeat, BitVectorRotateLeft,
    BitVectorRotateRight, BitVectorSignExtend, BitVectorSize, BitVectorZeroExtend,
    BoolHashFunction, Cardinality, CardinalityBeth, CardinalityUnknown, Divisible,
    DivisibleHashFunction, IndexedRootPredicate, IndexedRootPredicateHashFunction, IntAnd,
    IntToBitVector, RegExpLoop, RegExpLoopHashFunction, RegExpRepeat, RegExpRepeatHashFunction,
    UnsignedHashFunction,
};

use eikon::{RealAlgebraicNumber, RealAlgebraicNumberHashFunction};

fn unhex(h: &str) -> String {
    (0..h.len() / 2)
        .map(|i| u8::from_str_radix(&h[2 * i..2 * i + 2], 16).unwrap() as char)
        .collect()
}

fn b(v: bool) -> &'static str {
    if v { "1" } else { "0" }
}

fn int(s: &str) -> Integer {
    Integer::new_str(s, None)
}

fn integers(f: &[&str]) -> String {
    let a = int(f[1]);
    let bb = int(f[2]);
    let k: u32 = f[3].parse().unwrap();
    let l: u32 = f[4].parse().unwrap();
    let mut r: Vec<String> = Vec::new();
    r.push((&a + &bb).to_string());
    r.push((&a - &bb).to_string());
    r.push((&a * &bb).to_string());
    r.push((-&a).to_string());
    r.push(a.abs().to_string());
    r.push(a.sgn().to_string());
    r.push([b(a == bb), b(a < bb), b(a <= bb), b(a > bb), b(a >= bb)].concat());
    if !bb.isZero() {
        let (mut q, mut rr) = (Integer::default(), Integer::default());
        Integer::floorQR(&mut q, &mut rr, &a, &bb);
        r.push(format!("{q},{rr}"));
        r.push(format!(
            "{},{}",
            a.floorDivideQuotient(&bb),
            a.floorDivideRemainder(&bb)
        ));
        r.push(format!(
            "{},{}",
            a.ceilingDivideQuotient(&bb),
            a.ceilingDivideRemainder(&bb)
        ));
        r.push(format!(
            "{},{}",
            a.euclidianDivideQuotient(&bb),
            a.euclidianDivideRemainder(&bb)
        ));
    }
    r.push([b(bb.divides(&a)), b(a.divides(&bb))].concat());
    if !bb.isZero() && bb.divides(&a) {
        r.push(a.exactQuotient(&bb).to_string());
    }
    r.push(a.gcd(&bb).to_string());
    r.push(a.lcm(&bb).to_string());
    r.push(a.bitwiseAnd(&bb).to_string());
    r.push(a.bitwiseOr(&bb).to_string());
    r.push(a.bitwiseXor(&bb).to_string());
    r.push(a.bitwiseNot().to_string());
    {
        let (mut g, mut s, mut t) = (Integer::default(), Integer::default(), Integer::default());
        Integer::extendedGcd(&mut g, &mut s, &mut t, &a, &bb);
        r.push(format!("{g},{s},{t}"));
    }
    if bb.strictlyPositive() {
        r.push(a.modAdd(&a, &bb).to_string());
        r.push(a.modMultiply(&a, &bb).to_string());
        r.push(a.modInverse(&bb).to_string());
    }
    r.push(a.hash().to_string());
    r.push(a.length().to_string());
    r.push(a.isPow2().to_string());
    r.push([b(a.testBit(k)), b(a.isBitSet(l))].concat());
    r.push(a.extractBitRange(k, l).to_string());
    r.push(a.multiplyByPow2(k).to_string());
    r.push(a.modByPow2(k).to_string());
    r.push(a.divByPow2(k).to_string());
    r.push(a.pow(k % 7).to_string());
    r.push(a.toUnsignedInt().to_string());
    r.push(a.getLong().to_string());
    r.push(a.getUnsignedLong().to_string());
    r.push(a.getSignedInt().to_string());
    r.push(a.getUnsignedInt().to_string());
    r.push([b(a.fitsSignedInt()), b(a.fitsUnsignedInt())].concat());
    r.push(a.toString(Some(2)));
    r.push(a.toString(Some(16)));
    r.push(a.toString(Some(-16)));
    r.push(a.toString(Some(36)));
    {
        let mut x = a.clone();
        x.setBit(k, true);
        x.setBit(l, false);
        r.push(x.to_string());
    }
    if a.sgn() >= 0 && a < Integer::new(1).multiplyByPow2(k) {
        r.push(a.oneExtend(k, l % 70).to_string());
    }
    r.push(
        [
            b(a.isZero()),
            b(a.isOne()),
            b(a.isNegativeOne()),
            b(a.strictlyPositive()),
            b(a.strictlyNegative()),
        ]
        .concat(),
    );
    r.join(" ")
}

fn rationals(f: &[&str]) -> String {
    let x = Rational::new_frac(int(f[1]), int(f[2]));
    let y = Rational::new_frac(int(f[3]), int(f[4]));
    let mut r: Vec<String> = Vec::new();
    r.push((&x + &y).to_string());
    r.push((&x - &y).to_string());
    r.push((&x * &y).to_string());
    if !y.isZero() {
        r.push((&x / &y).to_string());
    }
    r.push((-&x).to_string());
    r.push(x.cmp(&y).signum().to_string());
    r.push(x.absCmp(&y).to_string());
    r.push([b(x == y), b(x < y), b(x <= y), b(x > y), b(x >= y)].concat());
    r.push(x.sgn().to_string());
    r.push(
        [
            b(x.isIntegral()),
            b(x.isZero()),
            b(x.isOne()),
            b(x.isNegativeOne()),
        ]
        .concat(),
    );
    r.push(x.floor().to_string());
    r.push(x.ceiling().to_string());
    r.push(x.floor_frac().to_string());
    r.push(x.abs().to_string());
    r.push(x.hash().to_string());
    r.push(x.complexity().to_string());
    if !x.isZero() {
        r.push(x.inverse().to_string());
    }
    r.push(format!("{:x}", x.getDouble().to_bits()));
    r.push(x.toString(Some(16)));
    r.push(format!("{}/{}", x.getNumerator(), x.getDenominator()));
    r.join(" ")
}

fn parse(f: &[&str]) -> String {
    let base: u32 = f[1].parse().unwrap();
    let s = unhex(f[2]);
    let show = |r: Result<String, eikon::base::exception::Thrown>| match r {
        Ok(v) => v,
        Err(t) => format!("invalid_argument:{}", t.what()),
    };
    [
        show(catch(|| Integer::new_str(&s, Some(base)).to_string())),
        show(catch(|| Rational::new_str(&s, Some(base)).to_string())),
        show(catch(|| Rational::fromDecimal(&s).to_string())),
    ]
    .join("|")
}

fn doubles(f: &[&str]) -> String {
    let d = f64::from_bits(u64::from_str_radix(f[1], 16).unwrap());
    match Rational::fromDouble(d) {
        Some(q) => q.to_string(),
        None => "none".to_string(),
    }
}

/// A bit-vector result: its size and its value in base 16.
fn bv(v: &BitVector) -> String {
    format!("{}:{}", v.getSize(), v.getValue().toString(Some(16)))
}

fn cmp6(x: &BitVector, y: &BitVector) -> String {
    [
        b(x == y),
        b(x != y),
        b(x < y),
        b(x <= y),
        b(x > y),
        b(x >= y),
    ]
    .concat()
}

fn bitvectors(f: &[&str]) -> String {
    let w: u32 = f[1].parse().unwrap();
    let a = int(f[2]);
    let c = int(f[3]);
    let w2: u32 = f[4].parse().unwrap();
    let e = int(f[5]);
    let i: u32 = f[6].parse().unwrap();
    let j: u32 = f[7].parse().unwrap();
    let n: u32 = f[8].parse().unwrap();
    let sv = int(f[9]);
    let sw: u32 = f[10].parse().unwrap();
    let z32: u32 = f[11].parse().unwrap();
    let z64: u64 = f[12].parse().unwrap();
    let x = BitVector::new(w, a);
    let y = BitVector::new(w, c);
    let o = BitVector::new(w2, e);
    let s = BitVector::new(sw, sv);
    let mut r: Vec<String> = Vec::new();
    r.push(format!("{},{},{},{}", bv(&x), bv(&y), bv(&o), bv(&s)));
    r.push(x.toString(None));
    r.push(x.toString(Some(10)));
    r.push(x.toString(Some(16)));
    r.push(format!("{x},{o}"));
    r.push(format!(
        "{},{},{}",
        x.getSize(),
        x.getValue(),
        x.toInteger()
    ));
    r.push(format!(
        "{},{},{}",
        x.toSignedInteger(),
        y.toSignedInteger(),
        o.toSignedInteger()
    ));
    r.push(format!(
        "{},{},{}",
        x.hash(),
        o.hash(),
        BitVectorHashFunction::hash(&y)
    ));
    r.push(format!("{},{}", x.isPow2(), b(x.is_one())));
    if w > 0 {
        let i1 = i % w;
        let j1 = j % w;
        r.push([b(x.isBitSet(i1)), b(x.isBitSet(j1))].concat());
        let mut x1 = x.clone();
        r.push(bv(x1.setBit(i1, true).setBit(j1, false)));
        let mut x2 = x.clone();
        r.push(bv(x2.setBit(i1, false)));
        r.push(bv(&x.extract(i1.max(j1), i1.min(j1))));
    }
    r.push(format!("{},{}", bv(&x.concat(&o)), bv(&o.concat(&x))));
    r.push(format!(
        "{},{},{}",
        cmp6(&x, &y),
        cmp6(&x, &o),
        cmp6(&o, &x)
    ));
    r.push(
        [
            b(x.unsignedLessThan(&y)),
            b(x.unsignedLessThanEq(&y)),
            b(x.signedLessThan(&y)),
            b(x.signedLessThanEq(&y)),
        ]
        .concat(),
    );
    r.push(format!(
        "{},{},{},{}",
        bv(&(&x ^ &y)),
        bv(&(&x | &y)),
        bv(&(&x & &y)),
        bv(&!&x)
    ));
    r.push(format!(
        "{},{},{},{}",
        bv(&(&x + &y)),
        bv(&(&x - &y)),
        bv(&-&x),
        bv(&(&x * &y))
    ));
    r.push(format!(
        "{},{}",
        bv(&x.unsignedDivTotal(&y)),
        bv(&x.unsignedRemTotal(&y))
    ));
    {
        let zero = BitVector::new_size(w);
        r.push(format!(
            "{},{}",
            bv(&x.unsignedDivTotal(&zero)),
            bv(&x.unsignedRemTotal(&zero))
        ));
    }
    r.push(format!("{},{}", bv(&x.zeroExtend(n)), bv(&x.signExtend(n))));
    r.push(format!(
        "{},{},{}",
        bv(&x.leftShift(&s)),
        bv(&x.logicalRightShift(&s)),
        bv(&x.arithRightShift(&s))
    ));
    {
        let t = BitVector::new(w, i % (w + 2));
        r.push(format!(
            "{},{},{}",
            bv(&x.leftShift(&t)),
            bv(&x.logicalRightShift(&t)),
            bv(&x.arithRightShift(&t))
        ));
    }
    if w > 0 {
        r.push(format!(
            "{},{},{},{},{}",
            bv(&BitVector::mkZero(w)),
            bv(&BitVector::mkOne(w)),
            bv(&BitVector::mkOnes(w)),
            bv(&BitVector::mkMinSigned(w)),
            bv(&BitVector::mkMaxSigned(w))
        ));
    }
    r.push(format!(
        "{},{},{},{}",
        bv(&BitVector::new(w, z32)),
        bv(&BitVector::new(w, z64)),
        bv(&BitVector::new_bv(w, &o)),
        bv(&BitVector::new_bv(w2, &x))
    ));
    r.push(format!(
        "{},{}",
        bv(&BitVector::default()),
        bv(&BitVector::new_size(w))
    ));
    r.join(" ")
}

fn bitvector_strings(f: &[&str]) -> String {
    let base: u32 = f[1].parse().unwrap();
    let s = unhex(f[2]);
    match catch(|| BitVector::new_str(&s, Some(base))) {
        Ok(v) => format!("{} {} {}", bv(&v), v, v.hash()),
        Err(t) => format!("invalid_argument:{}", t.what()),
    }
}

fn structs(f: &[&str]) -> String {
    let a: u32 = f[1].parse().unwrap();
    let bb: u32 = f[2].parse().unwrap();
    let k = int(f[3]);
    let k2 = int(f[4]);
    let mut r: Vec<String> = Vec::new();
    {
        let x = BitVectorExtract::new(a, bb);
        let y = BitVectorExtract::new(bb, a);
        let z = BitVectorExtract::new(a, bb);
        r.push(format!(
            "{},{},{},{}{}",
            BitVectorExtractHashFunction::hash(&x),
            BitVectorExtractHashFunction::hash(&y),
            x,
            b(x == y),
            b(x == z)
        ));
    }
    {
        let x = BitVectorBit::new(a);
        let y = BitVectorBit::new(bb);
        let z = BitVectorBit::new(a);
        r.push(format!(
            "{},{},{}{}",
            BitVectorBitHashFunction::hash(&x),
            x,
            b(x == y),
            b(x == z)
        ));
    }
    macro_rules! unsigned_struct {
        ($t:ident) => {{
            let x = $t::new(a);
            let y = $t::new(bb);
            let z = $t::new(a);
            r.push(format!(
                "{},{},{}{}",
                UnsignedHashFunction::<$t>::hash(&x),
                x,
                b(x == y),
                b(x == z)
            ));
        }};
    }
    unsigned_struct!(BitVectorSize);
    unsigned_struct!(BitVectorRepeat);
    unsigned_struct!(BitVectorZeroExtend);
    unsigned_struct!(BitVectorSignExtend);
    unsigned_struct!(BitVectorRotateLeft);
    unsigned_struct!(BitVectorRotateRight);
    unsigned_struct!(IntToBitVector);
    unsigned_struct!(IntAnd);
    {
        let x = IndexedRootPredicate::new(a);
        let y = IndexedRootPredicate::new(bb);
        let z = IndexedRootPredicate::new(a);
        r.push(format!(
            "{},{},{}{}",
            IndexedRootPredicateHashFunction::hash(&x),
            x,
            b(x == y),
            b(x == z)
        ));
    }
    {
        let x = RegExpRepeat::new(a);
        let y = RegExpRepeat::new(bb);
        let z = RegExpRepeat::new(a);
        r.push(format!(
            "{},{},{}{}",
            RegExpRepeatHashFunction::hash(&x),
            x,
            b(x == y),
            b(x == z)
        ));
    }
    {
        let x = RegExpLoop::new(a, bb);
        let y = RegExpLoop::new(bb, a);
        let z = RegExpLoop::new(a, bb);
        r.push(format!(
            "{},{},{},{}{}",
            RegExpLoopHashFunction::hash(&x),
            RegExpLoopHashFunction::hash(&y),
            x,
            b(x == y),
            b(x == z)
        ));
    }
    {
        let x = Divisible::new(&k);
        let y = Divisible::new(&k2);
        let z = Divisible::new(&k);
        r.push(format!(
            "{},{},{}{}{}",
            DivisibleHashFunction::hash(&x),
            x,
            b(x == y),
            b(x != y),
            b(x == z)
        ));
    }
    r.push(format!(
        "{},{}",
        BoolHashFunction::hash(&a.is_multiple_of(2)),
        BoolHashFunction::hash(&!a.is_multiple_of(2))
    ));
    r.join(" ")
}

/// A cardinality from its description, as the C++ driver reads it.
fn card(d: &str) -> Cardinality {
    match &d[..1] {
        "F" => Cardinality::new(int(&d[2..])),
        "L" => Cardinality::new(d[2..].parse::<i64>().unwrap()),
        "B" => Cardinality::new(CardinalityBeth::new(&int(&d[2..]))),
        _ => Cardinality::new(CardinalityUnknown),
    }
}

fn preds(c: &Cardinality) -> String {
    [
        b(c.isUnknown()),
        b(c.isFinite()),
        b(c.isOne()),
        b(c.isLargeFinite()),
        b(c.isInfinite()),
        b(c.isCountable()),
    ]
    .concat()
}

fn queries(c: &Cardinality) -> String {
    let mut s = format!("{},{},{}", preds(c), c.toString(), c);
    if c.isFinite() && !c.isLargeFinite() {
        s += &format!(",{}", c.getFiniteCardinality());
    }
    if c.isInfinite() {
        s += &format!(
            ",{},{}",
            c.getBethNumber(),
            CardinalityBeth::new(&c.getBethNumber())
        );
    }
    s
}

fn compares(x: &Cardinality, y: &Cardinality) -> String {
    format!("{}{}", x.compare(y) as i32, b(x.knownLessThanOrEqual(y)))
}

fn cardinalities(f: &[&str]) -> String {
    let x = card(f[1]);
    let y = card(f[2]);
    let z = card(f[3]);
    let mut r: Vec<String> = Vec::new();
    r.push(queries(&x));
    r.push(queries(&y));
    r.push(format!(
        "{},{},{},{},{},{},{}",
        compares(&x, &y),
        compares(&y, &x),
        compares(&x, &x),
        compares(&x, &Cardinality::INTEGERS),
        compares(&x, &Cardinality::REALS),
        compares(&x, &Cardinality::UNKNOWN_CARD),
        compares(&Cardinality::INTEGERS, &x)
    ));
    let results = [
        &x + &y,
        &x * &y,
        &x ^ &y,
        &y ^ &x,
        // x ^ x, with x built again
        &x ^ &card(f[1]),
        (&x + &y) ^ &z,
        (&x * &y) ^ &z,
        (&x ^ &y) ^ &z,
        &x ^ (&y ^ &z),
        (&x ^ &z) * (&y ^ &z),
        (&x ^ &y) + (&y ^ &z),
    ];
    for c in &results {
        r.push(format!("{},{}", queries(c), compares(c, &x)));
    }
    {
        let mut a = x.clone();
        a += &y;
        r.push(a.toString());
        a *= &z;
        r.push(a.toString());
        a ^= &y;
        r.push(a.toString());
        a ^= &z;
        r.push(queries(&a));
    }
    r.join(" ")
}

/// A list of code points, written "-" if empty and otherwise as hexadecimal
/// numbers separated by commas.
fn codes(f: &str) -> Vec<u32> {
    if f == "-" {
        return Vec::new();
    }
    f.split(',')
        .map(|c| u32::from_str_radix(c, 16).unwrap())
        .collect()
}

fn show_codes(v: &[u32]) -> String {
    if v.is_empty() {
        return "-".to_string();
    }
    v.iter()
        .map(|c| format!("{c:x}"))
        .collect::<Vec<_>>()
        .join(",")
}

/// The characters of an exception message, in hexadecimal.
fn show_message(m: &str) -> String {
    m.chars().map(|c| format!("{:02x}", c as u32)).collect()
}

fn show_exception(t: &Thrown) -> String {
    let e = t.get::<Exception>().unwrap();
    format!("exception:{}", show_message(&e.getMessage()))
}

fn show_string(t: &eikon::String) -> String {
    format!(
        "{}|{}|{}|{}|{}",
        t.toString(Some(true)),
        t.toString(None),
        t,
        t.size(),
        StringHashFunction::hash(t)
    )
}

fn escapes(f: &[&str]) -> String {
    let maxCodePoint: u32 = f[1].parse().unwrap();
    let bytes: Vec<u8> = (1..f[2].len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&f[2][i..i + 2], 16).unwrap())
        .collect();
    let s = String::from_utf8(bytes).unwrap();
    // String(s.c_str()) reads up to the first NUL.
    let cs = &s[..s.find('\0').unwrap_or(s.len())];
    let attempt = |mk: &dyn Fn() -> eikon::String| match catch(mk) {
        Ok(t) => show_string(&t),
        Err(e) => show_exception(&e),
    };
    let r = [
        attempt(&|| eikon::String::new_str(&s, None)),
        attempt(&|| eikon::String::new_str(&s, Some(false))),
        attempt(&|| eikon::String::new_str(&s, Some(true))),
        attempt(&|| eikon::String::new_str(cs, None)),
        attempt(&|| eikon::String::new_str(cs, Some(true))),
        match catch(|| eikon::String::decodeEscapes(&s, maxCodePoint)) {
            Ok(v) => show_codes(&v),
            Err(e) => show_exception(&e),
        },
    ];
    r.join("\t")
}

fn string_methods(f: &[&str]) -> String {
    let x = eikon::String::new(codes(f[1]));
    let y = eikon::String::new(codes(f[2]));
    let z = eikon::String::new(codes(f[3]));
    let n: usize = f[4].parse().unwrap();
    let st: usize = f[5].parse().unwrap();
    let i: usize = f[6].parse().unwrap();
    let j: usize = f[7].parse().unwrap();
    let big = codes(f[8]);
    let chars = codes(f[9]);
    let mut r: Vec<String> = Vec::new();
    r.push(show_string(&x));
    r.push(show_string(&y));
    r.push([b(x.empty()), b(x.isRepeated()), b(x.isNumber())].concat());
    if x.isNumber() {
        r.push(x.toNumber().to_string());
    }
    if !x.getVec().contains(&u32::from(b'/')) {
        r.push(match catch(|| x.toNumber().to_string()) {
            Ok(q) => q,
            Err(e) => {
                assert!(e.is::<invalid_argument>());
                format!("invalid_argument:{}", e.what())
            }
        });
    }
    if !x.empty() {
        r.push(format!("{},{}", x.front(), x.back()));
    }
    r.push(show_codes(&x.toU32String()));
    r.push(show_codes(x.getVec()));
    r.push(show_string(&x.concat(&y)));
    r.push(
        [
            b(x == y),
            b(x != y),
            b(x < y),
            b(x > y),
            b(x <= y),
            b(x >= y),
        ]
        .concat(),
    );
    r.push(
        [
            b(x.strncmp(&y, n)),
            b(x.rstrncmp(&y, n)),
            b(y.strncmp(&x, n)),
            b(y.rstrncmp(&x, n)),
        ]
        .concat(),
    );
    r.push([b(x.isLeq(&y)), b(y.isLeq(&x))].concat());
    {
        let mut c: i32 = 12345;
        let res = x.tailcmp(&y, &mut c);
        r.push(format!("{},{}", b(res), c));
        c = 12345;
        let res = y.tailcmp(&x, &mut c);
        r.push(format!("{},{}", b(res), c));
    }
    r.push(format!(
        "{},{},{},{},{},{}",
        x.find(&y, None),
        x.find(&y, Some(st)),
        x.rfind(&y, None),
        x.rfind(&y, Some(st)),
        x.find(&z, Some(st)),
        x.rfind(&z, Some(st))
    ));
    r.push(
        [
            b(x.hasPrefix(&y)),
            b(x.hasSuffix(&y)),
            b(y.hasPrefix(&x)),
            b(y.hasSuffix(&x)),
        ]
        .concat(),
    );
    r.push(show_string(&x.update(i, &z)));
    r.push(show_string(&x.replace(&y, &z)));
    r.push(show_string(&x.replace(&z, &y)));
    if i <= x.size() {
        r.push(show_string(&x.substr(i, None)));
    }
    if i + j <= x.size() {
        r.push(show_string(&x.substr(i, Some(j))));
    }
    if j <= x.size() {
        r.push(format!(
            "{}/{}",
            show_string(&x.prefix(j)),
            show_string(&x.suffix(j))
        ));
    }
    r.push(format!(
        "{},{},{},{}",
        x.overlap(&y),
        x.roverlap(&y),
        y.overlap(&x),
        y.roverlap(&x)
    ));
    {
        let w = eikon::String::new_u32string(&big);
        r.push(show_string(&w));
        r.push(show_codes(&w.toU32String()));
    }
    {
        let bits: String = chars
            .iter()
            .map(|&c| {
                [
                    b(eikon::String::isDigit(c)),
                    b(eikon::String::isHexDigit(c)),
                    b(eikon::String::isPrintable(c)),
                ]
                .concat()
            })
            .collect();
        r.push(if bits.is_empty() {
            "-".to_string()
        } else {
            bits
        });
    }
    r.push(format!(
        "{},{},{}",
        eikon::String::maxSize(),
        eikon::String::num_codes(),
        eikon::String::smtlibNumCodes()
    ));
    r.join("\t")
}

fn show_ffv(v: &FiniteFieldValue) -> String {
    format!(
        "{}|{}|{}|{}|{}|{}|{}|{}|{}{}",
        v,
        v.toString(),
        v.getValue(),
        v.getFieldSize(),
        v.toInteger(),
        v.toSignedInteger(),
        FiniteFieldValueHashFunction::hash(v),
        v.hash(),
        b(v.isZero()),
        b(v.isOne())
    )
}

fn compare_ffv(x: &FiniteFieldValue, y: &FiniteFieldValue) -> String {
    [
        b(x == y),
        b(x != y),
        b(x < y),
        b(x <= y),
        b(x > y),
        b(x >= y),
    ]
    .concat()
}

fn finite_fields(f: &[&str]) -> String {
    let (c, m, m2, a, bb) = (int(f[1]), int(f[2]), int(f[3]), int(f[4]), int(f[5]));
    let mut r: Vec<String> = Vec::new();
    r.push(
        [
            b(c.isProbablePrime()),
            b(m.isProbablePrime()),
            b(m2.isProbablePrime()),
        ]
        .concat(),
    );
    if m.isProbablePrime() && m2.isProbablePrime() {
        let s = FfSize::new(m.clone());
        let s2 = FfSize::new(m2.clone());
        let si: &Integer = (&s).into();
        r.push(format!(
            "{}|{}|{}|{}{}",
            s,
            FfSizeHashFunction::hash(&s),
            si.toString(None),
            b(s == s2),
            b(s != s2)
        ));
        let x = FiniteFieldValue::new(&a, &s);
        let y = FiniteFieldValue::new(&bb, &s);
        let z = FiniteFieldValue::new(&a, &s2);
        let zero = FiniteFieldValue::new_zero(&s);
        r.push(show_ffv(&x));
        r.push(show_ffv(&y));
        r.push(show_ffv(&z));
        r.push(show_ffv(&zero));
        r.push(
            [
                compare_ffv(&x, &y),
                compare_ffv(&y, &x),
                compare_ffv(&x, &z),
                compare_ffv(&x, &x),
            ]
            .concat(),
        );
        r.push(show_ffv(&(&x + &y)));
        r.push(show_ffv(&(&x - &y)));
        r.push(show_ffv(&(-&x)));
        r.push(show_ffv(&(&x * &y)));
        if !y.isZero() {
            r.push(show_ffv(&(&x / &y)));
            r.push(show_ffv(&y.recip()));
        }
        let mut t = x.clone();
        t += &y;
        r.push(show_ffv(&t));
        t -= &x;
        r.push(show_ffv(&t));
        t *= &x;
        r.push(show_ffv(&t));
        if !y.isZero() {
            t /= &y;
            r.push(show_ffv(&t));
        }
        r.push(show_ffv(&FiniteFieldValue::mkZero(&m)));
        r.push(show_ffv(&FiniteFieldValue::mkOne(&m)));
    }
    r.join("\t")
}

fn rounding_modes(f: &[&str]) -> String {
    let modes = [
        RoundingMode::ROUND_NEAREST_TIES_TO_EVEN,
        RoundingMode::ROUND_TOWARD_POSITIVE,
        RoundingMode::ROUND_TOWARD_NEGATIVE,
        RoundingMode::ROUND_TOWARD_ZERO,
        RoundingMode::ROUND_NEAREST_TIES_TO_AWAY,
    ];
    let x = modes[f[1].parse::<usize>().unwrap()];
    let y = modes[f[2].parse::<usize>().unwrap()];
    let d = RoundingMode::default();
    [
        format!("{}|{}|{}", x, RoundingModeHashFunction::hash(&x), x as i32),
        [
            b(x == y),
            b(x != y),
            b(x < y),
            b(x <= y),
            b(x > y),
            b(x >= y),
        ]
        .concat(),
        format!("{}|{}", d, RoundingModeHashFunction::hash(&d)),
        CVC5_NUM_ROUNDING_MODES.to_string(),
    ]
    .join("\t")
}

fn floating_point_sizes(f: &[&str]) -> String {
    let w = |i: usize| -> u32 { f[i].parse().unwrap() };
    let (e, s, e2, s2, v) = (w(1), w(2), w(3), w(4), w(5));
    let X: usize = f[6].parse().unwrap();
    let N: usize = f[7].parse().unwrap();
    let x = FloatingPointSize::new(e, s);
    let mut y = FloatingPointSize::new(e2, s2);
    let c = x;
    let mut r: Vec<String> = Vec::new();
    r.push(format!("{x}|{y}"));
    r.push(format!(
        "{},{}",
        FloatingPointSizeHashFunction::hash(&x),
        FloatingPointSizeHashFunction::hash(&y)
    ));
    r.push(format!(
        "{},{},{},{},{}",
        x.exponentWidth(),
        x.significandWidth(),
        x.packedWidth(),
        x.packedExponentWidth(),
        x.packedSignificandWidth()
    ));
    r.push([b(x == y), b(x == c), b(c == x)].concat());
    y = x;
    r.push(format!("{}{}", b(y == x), y));
    r.push([b(validExponentSize(v)), b(validSignificandSize(v))].concat());
    r.push(FloatingPointSizeHashFunction::ROLL(X, N).to_string());
    r.join("\t")
}

/// A real algebraic number: Z (the default constructor), I:n (from an
/// Integer) or Q:n:d (from a Rational).
fn ran(s: &str) -> RealAlgebraicNumber {
    if s == "Z" {
        return RealAlgebraicNumber::default();
    }
    if s.starts_with('I') {
        return RealAlgebraicNumber::new(int(&s[2..]));
    }
    let (n, d) = s[2..].split_once(':').unwrap();
    RealAlgebraicNumber::new(Rational::new_frac(int(n), int(d)))
}

fn ran_queries(x: &RealAlgebraicNumber) -> String {
    format!(
        "{},{},{},{},{},{}{},{},{}",
        b(x.isRational()),
        x.toRational(),
        x.toString(),
        x,
        x.sgn(),
        b(x.isZero()),
        b(x.isOne()),
        x.hash(),
        RealAlgebraicNumberHashFunction::hash(x)
    )
}

fn ran_compares(x: &RealAlgebraicNumber, y: &RealAlgebraicNumber) -> String {
    [
        b(x == y),
        b(x != y),
        b(x < y),
        b(x <= y),
        b(x > y),
        b(x >= y),
    ]
    .concat()
}

/// A x y: two real algebraic numbers.
fn algebraic_numbers(f: &[&str]) -> String {
    let x = ran(f[1]);
    let y = ran(f[2]);
    let mut r: Vec<String> = Vec::new();
    r.push(ran_queries(&x));
    r.push(ran_queries(&y));
    r.push(format!(
        "{},{},{},{}",
        ran_compares(&x, &y),
        ran_compares(&y, &x),
        ran_compares(&x, &x),
        ran_compares(&x, &RealAlgebraicNumber::default())
    ));
    r.push(ran_queries(&(&x + &y)));
    r.push(ran_queries(&(&x - &y)));
    r.push(ran_queries(&-&x));
    r.push(ran_queries(&(&x * &y)));
    r.push(if y.isZero() {
        "-".to_string()
    } else {
        ran_queries(&(&x / &y))
    });
    r.push(if x.isZero() {
        "-".to_string()
    } else {
        ran_queries(&x.inverse())
    });
    {
        let mut a = RealAlgebraicNumber::new(x.clone());
        r.push(format!("{},{}", ran_queries(&a), ran_compares(&a, &x)));
        a += &y;
        r.push(a.toString());
        a *= &y;
        r.push(a.toString());
        a -= &x;
        r.push(ran_queries(&a));
    }
    r.join(" ")
}

fn show_fp(x: &FloatingPoint) -> String {
    let mut sign = BitVector::default();
    let mut exp = BitVector::default();
    let mut sig = BitVector::default();
    x.getIEEEBitvectors(&mut sign, &mut exp, &mut sig);
    format!(
        "{}|{}|{}|{}|{}|{}|{}|{},{},{}",
        x.toString(None),
        x.toString(Some(true)),
        x,
        x.pack().toString(None),
        FloatingPointHashFunction::hash(x),
        [
            b(x.isNaN()),
            b(x.isInfinite()),
            b(x.isZero()),
            b(x.isNegative()),
            b(x.isNormal())
        ]
        .concat(),
        x.getSize(),
        sign.toString(None),
        exp.toString(None),
        sig.toString(None)
    )
}

fn fp_literals(f: &[&str]) -> String {
    let e: u32 = f[1].parse().unwrap();
    let s: u32 = f[2].parse().unwrap();
    let bv = BitVector::new_str(f[3], None);
    let x = FloatingPoint::new(e, s, &bv);
    let y = FloatingPoint::new_size(&FloatingPointSize::new(e, s), &bv);
    let c = x.clone();
    let mut r: Vec<String> = Vec::new();
    r.push(show_fp(&x));
    r.push([b(x == y), b(y == x), b(x == c), b(c == x), b(x == x)].concat());
    r.push(show_fp(&y));
    r.push(show_fp(&c));
    let mut a = FloatingPoint::makeNaN(&FloatingPointSize::new(e, s));
    a.clone_from(&x);
    r.push(format!("{}{}", b(a == x), a.toString(None)));
    let p = FloatingPoint::new(e, s, &x.pack());
    r.push(format!("{}{}{}", b(p == x), b(x == p), p.toString(None)));
    r.join("\t")
}

fn fp_specials(f: &[&str]) -> String {
    let e: u32 = f[1].parse().unwrap();
    let s: u32 = f[2].parse().unwrap();
    let z = FloatingPointSize::new(e, s);
    let v = [
        FloatingPoint::makeNaN(&z),
        FloatingPoint::makeInf(&z, false),
        FloatingPoint::makeInf(&z, true),
        FloatingPoint::makeZero(&z, false),
        FloatingPoint::makeZero(&z, true),
    ];
    let mut r: Vec<String> = Vec::new();
    let mut eq = String::new();
    for x in &v {
        r.push(show_fp(x));
        for y in &v {
            eq.push_str(b(x == y));
        }
        eq.push_str(b(FloatingPoint::new(e, s, &x.pack()) == *x));
    }
    r.push(eq);
    r.join("\t")
}

fn fp_equalities(f: &[&str]) -> String {
    let w = |i: usize| -> u32 { f[i].parse().unwrap() };
    let x = FloatingPoint::new(w(1), w(2), &BitVector::new_str(f[3], None));
    let y = FloatingPoint::new(w(4), w(5), &BitVector::new_str(f[6], None));
    let (hx, hy) = (
        FloatingPointHashFunction::hash(&x),
        FloatingPointHashFunction::hash(&y),
    );
    let mut r: Vec<String> = Vec::new();
    r.push([b(x == y), b(y == x), b(hx == hy)].concat());
    r.push(format!("{}|{}", x.toString(None), y.toString(None)));
    r.push(format!("{hx},{hy}"));
    r.join("\t")
}

fn conversion_sorts(f: &[&str]) -> String {
    let w = |i: usize| -> u32 { f[i].parse().unwrap() };
    let (e, s, e2, s2, n, n2) = (w(1), w(2), w(3), w(4), w(5), w(6));
    let base = FloatingPointConvertSort::new(e, s);
    let base2 = FloatingPointConvertSort::new(e2, s2);
    let a = FloatingPointToFPIEEEBitVector::new(e, s);
    let c = FloatingPointToFPFloatingPoint::new(e, s);
    let d = FloatingPointToFPReal::new(e, s);
    let g = FloatingPointToFPSignedBitVector::new(e, s);
    let u = FloatingPointToFPUnsignedBitVector::new(e, s);
    let mut r: Vec<String> = Vec::new();
    r.push(format!(
        "{base}|{a}|{c}|{d}|{g}|{u}|{}|{}",
        base.getSize(),
        a.getSize()
    ));
    r.push(format!(
        "{},{},{},{},{},{}",
        FloatingPointConvertSortHashFunction::<0x1>::hash(&a),
        FloatingPointConvertSortHashFunction::<0x2>::hash(&c),
        FloatingPointConvertSortHashFunction::<0x4>::hash(&d),
        FloatingPointConvertSortHashFunction::<0x8>::hash(&g),
        FloatingPointConvertSortHashFunction::<0x10>::hash(&u),
        FloatingPointConvertSortHashFunction::<0x1>::hash(&base)
    ));
    r.push(
        [
            b(base == base2),
            b(base == base),
            b(base == *a),
            b(a == FloatingPointToFPIEEEBitVector::new(e2, s2)),
            b(c == FloatingPointToFPFloatingPoint::new(e2, s2)),
            b(d == FloatingPointToFPReal::new(e2, s2)),
            b(g == FloatingPointToFPSignedBitVector::new(e2, s2)),
            b(u == FloatingPointToFPUnsignedBitVector::new(e2, s2)),
        ]
        .concat(),
    );
    let t = FloatingPointToBV::new(n);
    let t2 = FloatingPointToBV::new(n2);
    let ubv = FloatingPointToUBV::new(n);
    let sbv = FloatingPointToSBV::new(n);
    let ubvt = FloatingPointToUBVTotal::new(n);
    let sbvt = FloatingPointToSBVTotal::new(n);
    r.push(format!("{t}|{ubv}|{sbv}|{ubvt}|{sbvt}"));
    r.push(format!(
        "{},{},{},{},{}",
        FloatingPointToBVHashFunction::<0x1>::hash(&ubv),
        FloatingPointToBVHashFunction::<0x2>::hash(&sbv),
        FloatingPointToBVHashFunction::<0x4>::hash(&ubvt),
        FloatingPointToBVHashFunction::<0x8>::hash(&sbvt),
        FloatingPointToBVHashFunction::<0x1>::hash(&t)
    ));
    r.push(format!(
        "{},{},{}",
        u32::from(t),
        t.d_bv_size.d_size,
        u32::from(*ubv)
    ));
    r.push(
        [
            b(t == t2),
            b(t == t),
            b(ubv == FloatingPointToUBV::new(n2)),
            b(sbv == FloatingPointToSBV::new(n2)),
            b(ubvt == FloatingPointToUBVTotal::new(n2)),
            b(sbvt == FloatingPointToSBVTotal::new(n2)),
        ]
        .concat(),
    );
    r.join("\t")
}

fn main() {
    let stdin = std::io::stdin();
    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    for line in stdin.lock().lines() {
        let line = line.unwrap();
        let f: Vec<&str> = line.split('\t').collect();
        let res = match f[0] {
            "I" => integers(&f),
            "Q" => rationals(&f),
            "P" => parse(&f),
            "D" => doubles(&f),
            "B" => bitvectors(&f),
            "S" => bitvector_strings(&f),
            "X" => structs(&f),
            "C" => cardinalities(&f),
            "E" => escapes(&f),
            "T" => string_methods(&f),
            "F" => finite_fields(&f),
            "R" => rounding_modes(&f),
            "W" => floating_point_sizes(&f),
            "A" => algebraic_numbers(&f),
            "L" => fp_literals(&f),
            "M" => fp_specials(&f),
            "N" => fp_equalities(&f),
            "V" => conversion_sorts(&f),
            _ => continue,
        };
        writeln!(out, "{res}").unwrap();
    }
}
