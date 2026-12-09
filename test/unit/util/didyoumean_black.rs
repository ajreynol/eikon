//! Port of test/unit/util/didyoumean_black.cpp.
//!
//! eikon: `getMatchNoWords` is eikon's own test of the change it makes
//! (docs/cvc5-changes.md, "`DidYouMean::getMatch` reads an empty vector");
//! cvc5 has no counterpart.

use eikon::DidYouMean;

fn words(w: &[&str]) -> Vec<String> {
    w.iter().map(|s| s.to_string()).collect()
}

#[test]
fn getMatch() {
    {
        let mut dym = DidYouMean::default();
        dym.addWords(&words(&["abfish", "cdfish", "whale"]));
        {
            let expected = words(&["abfish"]);
            assert_eq!(dym.getMatch("abfish"), expected);
        }
        {
            let expected = words(&["whale"]);
            assert_eq!(dym.getMatch("wahl"), expected);
        }
        {
            let expected = words(&["abfish", "cdfish"]);
            assert_eq!(dym.getMatch("fish"), expected);
        }
        {
            let expected: Vec<String> = Vec::new();
            assert_eq!(dym.getMatch("elephant"), expected);
        }
    }
}

#[test]
fn getMatchAsString() {
    let mut dym = DidYouMean::default();
    dym.addWords(&words(&["abfish", "cdfish", "whale"]));
    {
        let expected = "";
        assert_eq!(dym.getMatchAsString("elephant"), expected);
    }
    {
        let expected = "

Did you mean this?
        whale";
        assert_eq!(dym.getMatchAsString("wahl"), expected);
    }
    {
        let expected = "

Did you mean any of these?
        abfish
        cdfish";
        assert_eq!(dym.getMatchAsString("fish"), expected);
    }
}

#[test]
fn getMatchNoWords() {
    let mut dym = DidYouMean::default();
    assert_eq!(dym.getMatch("x"), Vec::<String>::new());
    assert_eq!(dym.getMatchAsString("x"), "");
}
