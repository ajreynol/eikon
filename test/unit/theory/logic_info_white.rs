//! Port of test/unit/theory/logic_info_white.cpp for the safe-mode theories.

use std::cmp::Ordering;

use eikon::LogicInfo;
use eikon::base::exception::{Exception, IllegalArgumentException, catch};
use eikon::smt::logic_exception::SafeLogicException;
use eikon::theory::*;

#[test]
fn smtlib_logics() {
    let sat = LogicInfo::fromLogicString("QF_SAT");
    assert!(sat.isLocked());
    assert!(sat.hasNothing());
    assert!(sat.isPure(THEORY_BOOL));
    assert!(!sat.isQuantified());

    let auflia = LogicInfo::fromLogicString("AUFLIA");
    assert!(auflia.isQuantified());
    assert!(auflia.isSharingEnabled());
    assert!(auflia.isTheoryEnabled(THEORY_ARRAYS));
    assert!(auflia.isTheoryEnabled(THEORY_UF));
    assert!(auflia.areIntegersUsed());
    assert!(auflia.isLinear());
    assert!(!auflia.areRealsUsed());

    let irdl = LogicInfo::fromLogicString("QF_IRDL");
    assert!(irdl.isPure(THEORY_ARITH));
    assert!(irdl.areIntegersUsed() && irdl.areRealsUsed());
    assert!(irdl.isLinear() && irdl.isDifferenceLogic());

    assert!(LogicInfo::fromLogicString("QF_NRAT").areTranscendentalsUsed());
    assert!(LogicInfo::fromLogicString("QF_NIRAT").areTranscendentalsUsed());
    assert!(!LogicInfo::fromLogicString("QF_NIRA").areTranscendentalsUsed());
    assert!(LogicInfo::fromLogicString("QF_AX").isPure(THEORY_ARRAYS));
    assert!(LogicInfo::fromLogicString("HORN").hasEverything());
    assert_eq!(
        LogicInfo::fromLogicString("QF_LIAUF").getLogicString(),
        "QF_LIAUF"
    );
}

#[test]
fn accepted_logic_names_keep_their_supported_theories() {
    assert_eq!(
        LogicInfo::fromLogicString("QF_FP"),
        LogicInfo::fromLogicString("QF_BV")
    );
    assert_eq!(
        LogicInfo::fromLogicString("QF_FPBV").getLogicString(),
        "QF_FPBV"
    );
    assert!(LogicInfo::fromLogicString("QF_FF").hasNothing());
    assert_eq!(
        LogicInfo::fromLogicString("QF_SEP_"),
        LogicInfo::fromLogicString("QF_UFFS")
    );
}

#[test]
fn default_logic() {
    let mut logic = LogicInfo::new();
    assert!(!logic.isLocked());
    assert!(
        catch(|| logic.getLogicString())
            .unwrap_err()
            .is::<IllegalArgumentException>()
    );
    logic.lock();
    assert_eq!(logic.getLogicString(), "ALL");
    assert!(logic.hasEverything());
    assert!(logic.isSharingEnabled());
    assert!(
        catch(|| logic.disableQuantifiers())
            .unwrap_err()
            .is::<IllegalArgumentException>()
    );

    let mut logic = logic.getUnlockedCopy();
    logic.disableTheory(THEORY_STRINGS);
    logic.disableTheory(THEORY_SETS);
    logic.arithOnlyLinear();
    logic.disableIntegers();
    logic.lock();
    assert_eq!(logic.getLogicString(), "AUFBVDTLRA");

    let mut qf_all = LogicInfo::new();
    qf_all.disableQuantifiers();
    qf_all.lock();
    assert_eq!(qf_all.getLogicString(), "QF_ALL");
}

#[test]
fn comparison() {
    let sat = LogicInfo::fromLogicString("QF_SAT");
    let uf = LogicInfo::fromLogicString("QF_UF");
    let lra = LogicInfo::fromLogicString("QF_LRA");
    let rdl = LogicInfo::fromLogicString("QF_RDL");
    let ufnira = LogicInfo::fromLogicString("QF_UFNIRA");
    assert!(sat < uf && uf < ufnira && rdl < lra && lra < ufnira);
    assert!(ufnira > lra && ufnira >= ufnira);
    assert_eq!(uf.partial_cmp(&lra), None);
    assert!(!uf.isComparableTo(&lra));
    assert_eq!(ufnira.partial_cmp(&uf), Some(Ordering::Greater));
    assert_eq!(ufnira, LogicInfo::fromLogicString("QF_NIRAUF"));
}

#[test]
fn rejects_unsupported_and_malformed_logic_names() {
    for name in ["HO_ALL", "HO_QF_UF", "QF_UFC"] {
        assert!(
            catch(|| LogicInfo::fromLogicString(name))
                .unwrap_err()
                .is::<SafeLogicException>()
        );
    }
    for name in [
        "QF_AXBV",
        "QF_NIAT",
        "QF_AA",
        "QF_UFUF",
        "QF_LIANRA",
        "QF_FPFP",
        "QF_FFFF",
    ] {
        assert!(
            catch(|| LogicInfo::fromLogicString(name))
                .unwrap_err()
                .is::<Exception>()
        );
    }
}

#[test]
fn reparsing_replaces_arithmetic_settings_and_preserves_state_on_error() {
    let mut logic = LogicInfo::new();
    logic.setLogicString("QF_NRA");
    assert!(catch(|| logic.setLogicString("QF_NIALIA")).is_err());
    logic.lock();
    assert_eq!(logic, LogicInfo::fromLogicString("QF_NRA"));
    assert!(!logic.areTranscendentalsUsed());
    assert!(!logic.areIntegersUsed());
}

#[test]
fn disable_everything_leaves_the_logic_unlocked() {
    let mut logic = LogicInfo::new();
    logic.disableEverything();
    assert!(!logic.isLocked());
    logic.disableTheory(THEORY_BUILTIN);
    logic.disableTheory(THEORY_BOOL);
    logic.enableTheory(THEORY_UF);
    logic.lock();
    assert_eq!(logic, LogicInfo::fromLogicString("QF_UF"));
}
