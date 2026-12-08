//! eikon only: the eikon side of scripts/compare-arith, which prints for each
//! case what scripts/compare-arith.cpp prints with cvc5's Integer and
//! Rational.

// The results are listed in the order the C++ driver prints them.
#![allow(clippy::vec_init_then_push)]

use std::io::{BufRead, Write};

use eikon::base::exception::catch;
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
            _ => continue,
        };
        writeln!(out, "{res}").unwrap();
    }
}
