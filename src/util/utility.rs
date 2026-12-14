//! Port of src/util/utility.{h,cpp}.
//!
//! Some standard library helpers.
//!
//! eikon: `container_to_stream` takes the container as an iterator of its
//! items, and its trailing default arguments as `Option`s. Not yet ported, as
//! nothing ported calls them: the `operator<<` of `std::optional` and
//! `openTmpFile`.

use crate::base::ostream::{StreamOut, ostream};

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

/// Inserts the items of a container into a stream, between `prefix` and
/// `postfix` (`[` and `]` by default), separated by `sep` (`, ` by
/// default).
pub fn container_to_stream<'a, T: StreamOut + ?Sized + 'a>(
    out: &mut dyn ostream,
    container: impl IntoIterator<Item = &'a T>,
    prefix: Option<&str>,
    postfix: Option<&str>,
    sep: Option<&str>,
) {
    let prefix = prefix.unwrap_or("[");
    let postfix = postfix.unwrap_or("]");
    let sep = sep.unwrap_or(", ");
    prefix.stream_out(out);
    let mut is_first = true;
    for item in container {
        (if !is_first { sep } else { "" }).stream_out(out);
        item.stream_out(out);
        is_first = false;
    }
    postfix.stream_out(out);
}
