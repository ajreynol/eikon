//! Tests of the inference identifiers, which are eikon's.

use eikon::expr::node_manager::NodeManager;
use eikon::theory::inference_id::{InferenceId, getInferenceId, mkInferenceIdNode};
use eikon::util::rational::Rational;

/// An identifier is stored in a proof as the term for its number.
#[test]
fn nodes() {
    let nm = NodeManager::new();
    for (i, id) in InferenceId::ALL.iter().copied().enumerate() {
        assert_eq!(id as usize, i);
        let n = mkInferenceIdNode(&nm, id);
        assert!(getInferenceId(&n) == Some(id), "{id}");
    }
    // neither a number nor that of an identifier
    let outside = nm.mkConstInt(&Rational::from(InferenceId::ALL.len() as u32));
    assert!(getInferenceId(&outside).is_none());
    assert!(getInferenceId(&nm.mkConst(&true)).is_none());
}

#[test]
fn names() {
    let mut names: Vec<_> = InferenceId::ALL.iter().map(|id| id.to_string()).collect();
    // "?" is the name of UNKNOWN
    assert_eq!(names.last().unwrap(), "?");
    assert!(names.iter().rev().skip(1).all(|n| !n.contains('?')));
    names.sort();
    names.dedup();
    assert_eq!(names.len(), InferenceId::ALL.len());
}
