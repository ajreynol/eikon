//! Port of test/unit/util/stats_black.cpp.
//!
//! Black box testing of cvc5::Stat and associated classes.
//!
//! eikon: the histogram of proof rules counts two others than ASSUME and SCOPE,
//! which are not ported yet. The tests after the first are eikon's.

use std::cell::Cell;
use std::rc::Rc;
use std::thread::sleep;
use std::time::Duration;

use eikon::ProofRule;
use eikon::expr::kind::Kind;
use eikon::util::statistics_registry::StatisticsRegistry;
use eikon::util::statistics_stats::{CodeTimer, ValueStat};
use eikon::util::statistics_value::StatExportData;

/// cvc5's test prints a statistic to compare it with a string.
fn printed(reg: &StatisticsRegistry, name: &str) -> String {
    reg.get(name).expect("a registered statistic").to_string()
}

#[test]
fn stats() {
    let reg = StatisticsRegistry::new(Some(false), Some(false), Some(false));
    let empty = Rc::new(Cell::new(String::new()));
    let bar = Rc::new(Cell::new("bar".to_string()));

    let avg = reg.registerAverage("avg", None);
    avg.add(1.0).add(2.0);

    let histInt = reg.registerHistogram::<i64>("hist-int", None);
    histInt.add(15).add(16).add(15).add(14).add(16);

    let histProofRule = reg.registerHistogram::<ProofRule>("hist-pfrule", None);
    histProofRule
        .add(ProofRule::CONCAT_SPLIT)
        .add(ProofRule::CONCAT_LPROP)
        .add(ProofRule::CONCAT_SPLIT);

    let intstat = reg.registerInt("int", None);
    intstat.set(5);
    intstat.inc();

    let _refStr = reg.registerReference::<String>("strref1", Some(&empty), None);
    let _refStr2 = reg.registerReference::<String>("strref2", Some(&bar), None);

    let timer = reg.registerTimer("timer", None);
    {
        let _ct = CodeTimer::new(&timer, None);
        sleep(Duration::from_millis(50));
    }

    let valStr: ValueStat<String> = reg.registerValue("backed", Some("baz".to_string()), None);
    valStr.set("barz".to_string());
    let valD1 = reg.registerValue("backedDouble", Some(16.5), None);
    valD1.set(3.5);
    let valD2 = reg.registerValue("backedNegDouble", Some(-16.5), None);
    valD2.set(-3.5);
    let valD3 = reg.registerValue("backedDoubleNoDec", Some(2.0), None);
    valD3.set(17.0);

    assert_eq!(printed(&reg, "avg"), "1.5");
    assert_eq!(printed(&reg, "hist-int"), "{ 14: 1, 15: 2, 16: 2 }");
    assert_eq!(
        printed(&reg, "hist-pfrule"),
        "{ CONCAT_LPROP: 1, CONCAT_SPLIT: 2 }"
    );
    assert_eq!(printed(&reg, "int"), "6");
    assert_eq!(printed(&reg, "strref1"), "");
    assert_eq!(printed(&reg, "strref2"), "bar");
    assert_eq!(printed(&reg, "backed"), "barz");
    assert_eq!(printed(&reg, "backedDouble"), "3.5");
    assert_eq!(printed(&reg, "backedNegDouble"), "-3.5");
    assert_eq!(printed(&reg, "backedDoubleNoDec"), "17");
}

/// The timer reports whole milliseconds, and an inner reentrant `CodeTimer`
/// leaves the timer to the outer one.
#[test]
fn timer() {
    let reg = StatisticsRegistry::new(None, None, Some(false));
    let timer = reg.registerTimer("timer", None);
    assert!(reg.get("timer").unwrap().isDefault());
    {
        let _outer = CodeTimer::new(&timer, None);
        {
            let _inner = CodeTimer::new(&timer, Some(true));
            assert!(timer.running());
        }
        assert!(timer.running());
        sleep(Duration::from_millis(20));
    }
    assert!(!timer.running());
    let value = printed(&reg, "timer");
    let ms: u64 = value.strip_suffix("ms").unwrap().parse().unwrap();
    assert!((20..5000).contains(&ms), "{value}");
    // no timer, nothing to do
    let _none = CodeTimer::new(None, None);
}

/// A statistic outlives what it refers to: the value is committed when the
/// proxy is dropped.
#[test]
fn references() {
    let reg = StatisticsRegistry::new(Some(true), Some(false), Some(false));
    let used = Rc::new(Cell::new(0u64));
    {
        let stat = reg.registerReference("used", Some(&used), None);
        used.set(7);
        assert_eq!(printed(&reg, "used"), "7");
        stat.reset();
        used.set(8);
        assert_eq!(printed(&reg, "used"), "7");
        stat.set(&used);
        assert_eq!(printed(&reg, "used"), "8");
    }
    used.set(9);
    assert_eq!(printed(&reg, "used"), "8");
    assert_eq!(reg.to_string(), "used = 8\n");
    // Another proxy of the same statistic, as reset-assertions makes: cvc5
    // would go on to report 8. See cvc5-changes.md, "Statistics stay at their
    // first value after reset-assertions".
    let _again = reg.registerReference("used", Some(&used), None);
    assert_eq!(printed(&reg, "used"), "9");
}

/// Registering a name again gives another proxy of the same statistic, which
/// stays internal only if every registration says so.
#[test]
fn registered_twice() {
    let reg = StatisticsRegistry::new(Some(false), Some(false), Some(false));
    let first = reg.registerInt("n", None);
    first.set(2);
    assert_eq!(reg.to_string(), "");
    let second = reg.registerInt("n", Some(false));
    second.inc();
    assert_eq!(first.get(), 3);
    assert_eq!(reg.to_string(), "n = 3\n");
    reg.registerInt("n", Some(true));
    assert_eq!(reg.to_string(), "n = 3\n");
}

/// What `--stats-every-query` prints between two queries.
#[test]
fn snapshots() {
    let reg = StatisticsRegistry::new(Some(true), Some(false), Some(false));
    let diff = || {
        let mut ss = eikon::base::ostream::stringstream::new();
        reg.printDiff(&mut ss);
        ss.str()
    };
    let kinds = reg.registerHistogram::<Kind>("kinds", None);
    let n = reg.registerInt("n", None);
    let m = reg.registerInt("m", None);
    n.set(4);
    assert_eq!(diff(), "n = 4\n");
    reg.storeSnapshot();
    assert_eq!(diff(), "");
    kinds.add(Kind::ADD).add(Kind::ADD);
    n.set(0);
    m.maxAssign(3);
    m.minAssign(5);
    // a kind is named as the stream's printer names it
    assert_eq!(
        diff(),
        "kinds = { +: 2 } (was <default>)\nm = 3 (was <default>)\nn = 0 (was 4)\n"
    );
}

/// `std::ostream` writes a double as `%g` does, with six significant digits.
#[test]
fn doubles() {
    let reg = StatisticsRegistry::new(None, None, Some(false));
    let stat = reg.registerValue("d", Some(0.0), None);
    for (value, text) in [
        (0.0, "0"),
        (1.0 / 3.0, "0.333333"),
        (2.0 / 3.0, "0.666667"),
        (100000.0, "100000"),
        (999999.4, "999999"),
        (999999.5, "1e+06"),
        (1234567.0, "1.23457e+06"),
        (1e100, "1e+100"),
        (0.0001, "0.0001"),
        (0.00001234, "1.234e-05"),
        (-2.5, "-2.5"),
        (f64::INFINITY, "inf"),
    ] {
        stat.set(value);
        assert_eq!(printed(&reg, "d"), text);
        assert_eq!(
            reg.get("d").unwrap().getViewer(),
            StatExportData::Double(value)
        );
    }
}
