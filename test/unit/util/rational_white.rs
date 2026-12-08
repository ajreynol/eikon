//! Port of test/unit/util/rational_white.cpp.

use eikon::{Integer, Rational};

use crate::ASSERT_NO_THROW;

const s_can_reduce: &str = "4547897890548754897897897897890789078907890/54878902347890234";

fn R(n: i64, d: i64) -> Rational {
    Rational::new_frac(n, d)
}

#[test]
fn constructors() {
    let zero = Rational::default(); // Default constructor
    assert_eq!(0, zero.getNumerator().getLong());
    assert_eq!(1, zero.getDenominator().getLong());

    let reduced_cstring_base_10 = Rational::new_str(s_can_reduce, None);
    let tmp0 = Integer::new_str("2273948945274377448948948948945394539453945", None);
    let tmp1 = Integer::new_str("27439451173945117", None);
    assert_eq!(reduced_cstring_base_10.getNumerator(), tmp0);
    assert_eq!(reduced_cstring_base_10.getDenominator(), tmp1);

    let reduced_cstring_base_16 = Rational::new_str(s_can_reduce, Some(16));
    let tmp2 = Integer::new_str(
        "405008068100961292527303019616635131091442462891556",
        Some(10),
    );
    let tmp3 = Integer::new_str("24363950654420566157", Some(10));
    assert_eq!(tmp2, reduced_cstring_base_16.getNumerator());
    assert_eq!(tmp3, reduced_cstring_base_16.getDenominator());

    let stringCanReduce = String::from(s_can_reduce);
    let reduced_cppstring_base_10 = Rational::new_str(&stringCanReduce, None);
    assert_eq!(reduced_cppstring_base_10.getNumerator(), tmp0);
    assert_eq!(reduced_cppstring_base_10.getDenominator(), tmp1);
    let reduced_cppstring_base_16 = Rational::new_str(&stringCanReduce, Some(16));
    assert_eq!(tmp2, reduced_cppstring_base_16.getNumerator());
    assert_eq!(tmp3, reduced_cppstring_base_16.getDenominator());

    let cpy_cnstr = zero.clone();
    assert_eq!(0, cpy_cnstr.getNumerator().getLong());
    assert_eq!(1, cpy_cnstr.getDenominator().getLong());
    // Check that zero is unaffected
    assert_eq!(0, zero.getNumerator().getLong());
    assert_eq!(1, zero.getDenominator().getLong());

    let (nsi, dsi): (i32, i32) = (-5478, 34783);
    let (nui, dui): (u32, u32) = (5478, 347589);
    let (nsli, dsli): (i64, i64) = (1489054690, -347576678);
    let (nuli, duli): (u64, u64) = (2434689476, 323447523);

    let qsi = Rational::new_frac(nsi, dsi);
    let qui = Rational::new_frac(nui, dui);
    let qsli = Rational::new_frac(nsli, dsli);
    let quli = Rational::new_frac(nuli, duli);

    assert_eq!(nsi as i64, qsi.getNumerator().getLong());
    assert_eq!(dsi as i64, qsi.getDenominator().getLong());

    assert_eq!((nui / 33) as u64, qui.getNumerator().getUnsignedLong());
    assert_eq!((dui / 33) as u64, qui.getDenominator().getUnsignedLong());

    assert_eq!(-nsli / 2, qsli.getNumerator().getLong());
    assert_eq!(-dsli / 2, qsli.getDenominator().getLong());

    assert_eq!(nuli, quli.getNumerator().getUnsignedLong());
    assert_eq!(duli, quli.getDenominator().getUnsignedLong());

    let nz = Integer::new_str("942358903458908903485", None);
    let dz = Integer::new_str("547890579034790793457934807", None);
    let qz = Rational::new_frac(nz.clone(), dz.clone());
    assert_eq!(nz, qz.getNumerator());
    assert_eq!(dz, qz.getDenominator());
}

#[test]
fn destructor() {
    let q = Box::new(Rational::new_str(s_can_reduce, None));
    ASSERT_NO_THROW!(drop(q));
}

#[test]
fn compare_against_zero() {
    let q = Rational::new(0);
    ASSERT_NO_THROW!({
        let _ = q == 0;
    });
    assert_eq!(q, 0);
}

#[test]
fn operator_assign() {
    let mut x = R(0, 1);
    let mut y = R(78, 6);
    let z = R(45789, 1);

    assert_eq!(x.getNumerator().getUnsignedLong(), 0);
    assert_eq!(y.getNumerator().getUnsignedLong(), 13);
    assert_eq!(z.getNumerator().getUnsignedLong(), 45789);

    y = z.clone();
    x = y.clone();

    assert_eq!(x.getNumerator().getUnsignedLong(), 45789);
    assert_eq!(y.getNumerator().getUnsignedLong(), 45789);
    assert_eq!(z.getNumerator().getUnsignedLong(), 45789);

    let a = R(78, 91);

    y = a.clone();

    assert_eq!(a.getNumerator().getUnsignedLong(), 6);
    assert_eq!(a.getDenominator().getUnsignedLong(), 7);
    assert_eq!(y.getNumerator().getUnsignedLong(), 6);
    assert_eq!(y.getDenominator().getUnsignedLong(), 7);
    assert_eq!(x.getNumerator().getUnsignedLong(), 45789);
    assert_eq!(z.getNumerator().getUnsignedLong(), 45789);
}

#[test]
fn toString() {
    let large = Rational::new_str(s_can_reduce, None);
    let res = format!("{large}");

    assert_eq!(res, large.toString(None));
}

fn four() -> [Rational; 4] {
    [
        Rational::default(),
        Rational::new_str(s_can_reduce, None),
        Rational::new_str(
            "2273948945274377448948948948945394539453945/27439451173945117",
            None,
        ),
        R(0, -237489),
    ]
}

#[test]
fn operator_equals() {
    let v = four();
    let eq = [
        [true, false, false, true],
        [false, true, true, false],
        [false, true, true, false],
        [true, false, false, true],
    ];
    for i in 0..4 {
        for j in 0..4 {
            assert_eq!(v[i] == v[j], eq[i][j], "{i} == {j}");
        }
    }
}

#[test]
fn operator_not_equals() {
    let v = four();
    let eq = [
        [true, false, false, true],
        [false, true, true, false],
        [false, true, true, false],
        [true, false, false, true],
    ];
    for i in 0..4 {
        for j in 0..4 {
            assert_eq!(v[i] != v[j], !eq[i][j], "{i} != {j}");
        }
    }
}

/// The nine results of `op` on each pair of 3/2, 7/8 and -3/33, against the
/// expected values in the order of the cvc5 test.
fn check_table(op: impl Fn(&Rational, &Rational) -> Rational, expected: [(i64, i64); 9]) {
    let vals = [R(3, 2), R(7, 8), R(-3, 33)];
    let mut k = 0;
    for a in &vals {
        for b in &vals {
            assert_eq!(op(a, b), R(expected[k].0, expected[k].1), "entry {k}");
            k += 1;
        }
    }
}

#[test]
fn operator_subtract() {
    check_table(
        |a, b| a - b,
        [
            (0, 1),
            (5, 8),
            (35, 22),
            (-5, 8),
            (0, 1),
            (85, 88),
            (-35, 22),
            (-85, 88),
            (0, 1),
        ],
    );
}

#[test]
fn operator_add() {
    check_table(
        |a, b| a + b,
        [
            (3, 1),
            (19, 8),
            (31, 22),
            (19, 8),
            (7, 4),
            (69, 88),
            (31, 22),
            (69, 88),
            (-2, 11),
        ],
    );
}

#[test]
fn operator_mult() {
    check_table(
        |a, b| a * b,
        [
            (9, 4),
            (21, 16),
            (-3, 22),
            (21, 16),
            (49, 64),
            (-7, 88),
            (-3, 22),
            (-7, 88),
            (1, 121),
        ],
    );
}

#[test]
fn operator_div() {
    check_table(
        |a, b| a / b,
        [
            (1, 1),
            (12, 7),
            (-33, 2),
            (7, 12),
            (1, 1),
            (-77, 8),
            (-2, 33),
            (-8, 77),
            (1, 1),
        ],
    );
}

#[test]
fn reduction_at_construction_time() {
    let reduce0 = Rational::new_str(s_can_reduce, None);
    let num0 = Integer::new_str("2273948945274377448948948948945394539453945", None);
    let den0 = Integer::new_str("27439451173945117", None);

    assert_eq!(reduce0.getNumerator(), num0);
    assert_eq!(reduce0.getDenominator(), den0);

    let reduce1 = R(0, 454789);
    assert_eq!(reduce1.getNumerator(), Integer::new(0));
    assert_eq!(reduce1.getDenominator(), Integer::new(1));

    let reduce2 = R(0, -454789);
    let num2 = Integer::new(0);
    let den2 = Integer::new(1);
    assert_eq!(reduce2.getNumerator(), num2);
    assert_eq!(reduce2.getDenominator(), den2);

    let _reduce3 = R(822898902, 273);
    let _num3 = Integer::new(39185662i64);
    let _den3 = Integer::new(13);

    assert_eq!(reduce2.getNumerator(), num2);
    assert_eq!(reduce2.getDenominator(), den2);

    for (n, d, en, ed) in [
        (822898902, -273, -39185662, 13),
        (-822898902, 273, -39185662, 13),
        (-822898902, -273, 39185662, 13),
    ] {
        let reduce = R(n, d);
        assert_eq!(reduce.getNumerator(), Integer::new(en as i64));
        assert_eq!(reduce.getDenominator(), Integer::new(ed));
    }
}

/// Make sure we can handle: http://www.ginac.de/CLN/cln_3.html#SEC15
#[test]
fn constructrion() {
    let i: i32 = (1 << 29) + 1;
    let u: u32 = (1 << 29) + 1;
    assert_eq!(Rational::new(i), Rational::new(i));
    assert_eq!(Rational::new(u), Rational::new(u));
}
