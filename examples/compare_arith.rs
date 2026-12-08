//! eikon only: the eikon side of scripts/compare-arith, which prints for each
//! case what scripts/compare-arith.cpp prints with cvc5's Integer and
//! Rational.
//!
//! It does the same for String, FfSize, FiniteFieldValue, RoundingMode and
//! FloatingPointSize. `String` is std's here, and cvc5's is `eikon::String`.

// The results are listed in the order the C++ driver prints them.
#![allow(clippy::vec_init_then_push)]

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
use eikon::{Integer, Rational};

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
            "E" => escapes(&f),
            "S" => string_methods(&f),
            "F" => finite_fields(&f),
            "R" => rounding_modes(&f),
            "W" => floating_point_sizes(&f),
            _ => continue,
        };
        writeln!(out, "{res}").unwrap();
    }
}
