//! Port of src/util/utility.{h,cpp}.
//!
//! Some standard library helpers.
//!
//! eikon: not yet ported, as nothing ported calls them: `container_to_stream`,
//! the `operator<<` of `std::optional` and `openTmpFile`.

/// Using std::find_if(), finds the first iterator in [first,last)
/// range that satisfies predicate.  If none, return last; otherwise,
/// search for a second one.  If there IS a second one, return last,
/// otherwise return the first (and unique) iterator.
///
/// eikon: the iterators are positions, and the predicate is given the
/// position, as for the children of a node (`TNode::iterator`).
pub fn find_if_unique<P>(first: usize, last: usize, mut pred: P) -> usize
where
    P: FnMut(usize) -> bool,
{
    let find_if = |mut i: usize, pred: &mut P| {
        while i != last && !pred(i) {
            i += 1;
        }
        i
    };
    let r#match = find_if(first, &mut pred);
    if r#match == last {
        return last;
    }
    let match2 = find_if(r#match + 1, &mut pred);
    if match2 == last { r#match } else { last }
}
