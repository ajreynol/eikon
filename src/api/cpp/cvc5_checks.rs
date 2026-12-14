//! Port of src/api/cpp/cvc5_checks.h.
//!
//! Check macros for the cvc5 C++ API.
//!
//! These macros implement guards for the cvc5 C++ API functions.
//!
//! eikon: `CVC5_API_CHECK(cond) << a << b;` is `CVC5_API_CHECK!(cond, a, b);`,
//! and a macro that appends to a message cvc5 begins
//! (`CVC5_API_ARG_CHECK_EXPECTED(cond, arg) << "more"`) takes the rest of the
//! message after its arguments (`CVC5_API_ARG_CHECK_EXPECTED!(cond, arg,
//! "more")`). The items are written as `stream!` writes them. A macro that
//! reads a member of the object whose method it guards (`isNullHelper()`,
//! `d_nm`, `d_tm.d_nm`) takes that object first, as `self`, since a Rust
//! macro cannot name `self` on its own. `CVC5_API_TRY_CATCH_BEGIN;` and
//! `CVC5_API_TRY_CATCH_END;` around a body are `CVC5_API_TRY_CATCH!({ body })`;
//! a `return` in the body returns from it, which is what it returns from in
//! cvc5, as the try block is the function's body. `__PRETTY_FUNCTION__` is
//! `function_name!()`, a Rust path. The macros are exported, as the parser's
//! API (src/api/cpp/cvc5_parser.cpp) uses them too.

use crate::base::exception::{Exception, Thrown, rethrow};
use crate::base::modal_exception::RecoverableModalException;
use crate::base::ostream::{ostream, stringstream};
use crate::base::stdexcept::invalid_argument;
use crate::include::cvc5::cvc5::{
    CVC5ApiException, CVC5ApiOptionException, CVC5ApiRecoverableException,
    CVC5ApiUnsupportedException,
};
use crate::options::option_exception::OptionException;
use crate::throw;

/// `CVC5_API_TRY_CATCH_BEGIN; body CVC5_API_TRY_CATCH_END;`
#[macro_export]
macro_rules! CVC5_API_TRY_CATCH {
    ($body:block) => {
        match $crate::base::exception::catch(|| $body) {
            Ok(r) => r,
            Err(e) => $crate::api::cpp::cvc5_checks::CVC5_API_TRY_CATCH_END(e),
        }
    };
}

/// The handlers of `CVC5_API_TRY_CATCH_END`: an internal exception becomes
/// the API exception of its kind, and any other is thrown on.
pub fn CVC5_API_TRY_CATCH_END(e: Thrown) -> ! {
    if e.is::<OptionException>() {
        throw!(CVC5ApiOptionException::new(
            e.get::<Exception>().unwrap().getMessage()
        ))
    }
    if e.is::<RecoverableModalException>() {
        throw!(CVC5ApiRecoverableException::new(
            e.get::<Exception>().unwrap().getMessage()
        ))
    }
    if let Some(ex) = e.get::<Exception>() {
        throw!(CVC5ApiException::new(ex.getMessage()))
    }
    if e.is::<invalid_argument>() {
        throw!(CVC5ApiException::new(e.what()))
    }
    rethrow(e)
}

/* -------------------------------------------------------------------------- */
/* API guard helpers                                                          */
/* -------------------------------------------------------------------------- */

/// eikon: what the three classes `CVC5Api*ExceptionStream` share: a stream
/// whose destructor throws what was written to it.
macro_rules! exception_stream {
    ($name:ident, $exc:ident) => {
        #[derive(Default)]
        pub struct $name {
            d_stream: stringstream,
        }

        impl $name {
            pub fn new() -> Self {
                Self::default()
            }

            pub fn ostream(&mut self) -> &mut dyn ostream {
                &mut self.d_stream
            }

            /// The destructor, which throws what was written. (It throws only
            /// when no exception is on its way already, which in eikon is
            /// always the case where it is called: a panic while the message
            /// is written unwinds past it.)
            pub fn throw(self) -> ! {
                throw!($exc::new(self.d_stream.str()))
            }
        }
    };
}

exception_stream!(CVC5ApiExceptionStream, CVC5ApiException);
exception_stream!(
    CVC5ApiRecoverableExceptionStream,
    CVC5ApiRecoverableException
);
exception_stream!(
    CVC5ApiUnsupportedExceptionStream,
    CVC5ApiUnsupportedException
);

/* -------------------------------------------------------------------------- */
/* Basic check macros.                                                        */
/* -------------------------------------------------------------------------- */

/// The base check macro.
/// Throws a CVC5ApiException if 'cond' is false.
#[macro_export]
macro_rules! CVC5_API_CHECK {
    ($cond:expr $(, $e:expr)* $(,)?) => {
        if !($cond) {
            let mut _s = $crate::api::cpp::cvc5_checks::CVC5ApiExceptionStream::new();
            $crate::stream!(_s.ostream() $(, $e)*);
            _s.throw()
        }
    };
}

/// The base check macro for throwing recoverable exceptions.
/// Throws a CVC5ApiRecoverableException if 'cond' is false.
#[macro_export]
macro_rules! CVC5_API_RECOVERABLE_CHECK {
    ($cond:expr $(, $e:expr)* $(,)?) => {
        if !($cond) {
            let mut _s = $crate::api::cpp::cvc5_checks::CVC5ApiRecoverableExceptionStream::new();
            $crate::stream!(_s.ostream() $(, $e)*);
            _s.throw()
        }
    };
}

/// The base check macro for throwing unsupported exceptions.
/// Throws a CVC5ApiUnsupportedException if 'cond' is false.
#[macro_export]
macro_rules! CVC5_API_UNSUPPORTED_CHECK {
    ($cond:expr $(, $e:expr)* $(,)?) => {
        if !($cond) {
            let mut _s = $crate::api::cpp::cvc5_checks::CVC5ApiUnsupportedExceptionStream::new();
            $crate::stream!(_s.ostream() $(, $e)*);
            _s.throw()
        }
    };
}

/* -------------------------------------------------------------------------- */
/* Not null checks.                                                           */
/* -------------------------------------------------------------------------- */

/// Check it 'this' is not a null object.
#[macro_export]
macro_rules! CVC5_API_CHECK_NOT_NULL {
    ($self:ident) => {
        $crate::CVC5_API_CHECK!(
            !$self.isNullHelper(),
            "invalid call to '",
            $crate::function_name!(),
            "', expected non-null object"
        )
    };
}

/// Check if given argument is not a null object.
#[macro_export]
macro_rules! CVC5_API_ARG_CHECK_NOT_NULL {
    ($arg:expr) => {
        $crate::CVC5_API_CHECK!(
            !$arg.isNull(),
            "invalid null argument for '",
            stringify!($arg),
            "'"
        )
    };
}

/// Check if given argument is not a null pointer.
#[macro_export]
macro_rules! CVC5_API_ARG_CHECK_NOT_NULLPTR {
    ($arg:expr) => {
        $crate::CVC5_API_CHECK!(
            $arg.is_some(),
            "invalid null argument for '",
            stringify!($arg),
            "'"
        )
    };
}

/// Check if given argument at given index in container 'args' is not a null
/// object.
#[macro_export]
macro_rules! CVC5_API_ARG_AT_INDEX_CHECK_NOT_NULL {
    ($what:expr, $arg:expr, $args:expr, $idx:expr) => {
        $crate::CVC5_API_CHECK!(
            !$arg.isNull(),
            "invalid null ",
            $what,
            " in '",
            stringify!($args),
            "' at index ",
            $idx
        )
    };
}

/* -------------------------------------------------------------------------- */
/* Kind checks.                                                               */
/* -------------------------------------------------------------------------- */

/// Check if given kind is a valid kind.
#[macro_export]
macro_rules! CVC5_API_KIND_CHECK {
    ($kind:expr) => {
        $crate::CVC5_API_CHECK!(
            $crate::api::cpp::cvc5::isDefinedKind($kind),
            "invalid kind '",
            $kind.to_string(),
            "'"
        )
    };
}

/// Check if given kind is a valid kind.
/// Creates a stream to provide a message that identifies what kind was expected
/// if given kind is invalid.
#[macro_export]
macro_rules! CVC5_API_KIND_CHECK_EXPECTED {
    ($cond:expr, $kind:expr $(, $e:expr)* $(,)?) => {
        $crate::CVC5_API_CHECK!(
            $cond,
            "invalid kind '",
            $kind.to_string(),
            "', expected "
            $(, $e)*
        )
    };
}

/* -------------------------------------------------------------------------- */
/* Argument checks.                                                           */
/* -------------------------------------------------------------------------- */

/// Check condition 'cond' for given argument 'arg'.
/// Creates a stream to provide a message that identifies what was expected to
/// hold if condition is false and throws an 'invalid argument' exception.
#[macro_export]
macro_rules! CVC5_API_ARG_CHECK_EXPECTED {
    ($cond:expr, $arg:expr $(, $e:expr)* $(,)?) => {
        $crate::CVC5_API_CHECK!(
            $cond,
            "invalid argument '",
            $arg,
            "' for '",
            stringify!($arg),
            "', expected "
            $(, $e)*
        )
    };
}

/// Check condition 'cond' for given argument 'arg'.
/// Creates a stream to provide a message that identifies what was expected to
/// hold if condition is false and throws a recoverable exception.
#[macro_export]
macro_rules! CVC5_API_RECOVERABLE_ARG_CHECK_EXPECTED {
    ($cond:expr, $arg:expr $(, $e:expr)* $(,)?) => {
        $crate::CVC5_API_RECOVERABLE_CHECK!(
            $cond,
            "invalid argument '",
            $arg,
            "' for '",
            stringify!($arg),
            "', expected "
            $(, $e)*
        )
    };
}

/// Check condition 'cond' for given argument 'arg'.
/// Provides a more specific error message than CVC5_API_ARG_CHECK_EXPECTED,
/// it identifies that this check is a size check.
/// Creates a stream to provide a message that identifies what was expected to
/// hold if condition is false and throws an 'invalid argument' exception.
#[macro_export]
macro_rules! CVC5_API_ARG_SIZE_CHECK_EXPECTED {
    ($cond:expr, $arg:expr $(, $e:expr)* $(,)?) => {
        $crate::CVC5_API_CHECK!(
            $cond,
            "invalid size of argument '",
            stringify!($arg),
            "', expected "
            $(, $e)*
        )
    };
}

/// Check condition 'cond' for the argument at given index in container 'args'.
/// Argument 'what' identifies what is being checked (e.g., "term").
/// Creates a stream to provide a message that identifies what was expected to
/// hold if condition is false.
/// Usage:
///   CVC5_API_ARG_AT_INDEX_CHECK_EXPECTED(
///     <condition>, "what", <container>, <idx>) << "message";
#[macro_export]
macro_rules! CVC5_API_ARG_AT_INDEX_CHECK_EXPECTED {
    ($cond:expr, $what:expr, $args:expr, $idx:expr $(, $e:expr)* $(,)?) => {
        $crate::CVC5_API_CHECK!(
            $cond,
            "invalid ",
            $what,
            " in '",
            stringify!($args),
            "' at index ",
            $idx,
            ", expected "
            $(, $e)*
        )
    };
}

/// Check condition 'cond' for given operator index 'index' in list of indices
/// 'args'.
/// Creates a stream to provide a message that identifies what was expected to
/// hold if condition is false and throws an 'invalid argument' exception.
#[macro_export]
macro_rules! CVC5_API_CHECK_OP_INDEX {
    ($cond:expr, $args:expr, $index:expr $(, $e:expr)* $(,)?) => {
        $crate::CVC5_API_CHECK!(
            $cond,
            "invalid value '",
            $args[$index],
            "' at index ",
            $index,
            " for operator, expected "
            $(, $e)*
        )
    };
}

/* -------------------------------------------------------------------------- */
/* Term manager checks.                                                       */
/* -------------------------------------------------------------------------- */

/// Check if given term manager matches the term manager this object is
/// associated with.
#[macro_export]
macro_rules! CVC5_API_ARG_CHECK_TM {
    ($self:ident, $what:expr, $arg:expr) => {
        $crate::CVC5_API_CHECK!(
            $crate::api::cpp::cvc5::same_nm(&$self.d_nm, &$arg.d_nm),
            "Given ",
            $what,
            " is not associated with the term manager this ",
            "object is associated with"
        )
    };
}

/* -------------------------------------------------------------------------- */
/* Sort checks.                                                               */
/* -------------------------------------------------------------------------- */

/// Sort check for member functions of classes other than class Solver.
/// Check if given sort is not null and associated with the term manager this
/// object is associated with.
#[macro_export]
macro_rules! CVC5_API_CHECK_SORT {
    ($self:ident, $sort:expr) => {{
        $crate::CVC5_API_ARG_CHECK_NOT_NULL!($sort);
        $crate::CVC5_API_ARG_CHECK_TM!($self, "sort", $sort);
    }};
}

/// Sort checks for member functions of classes other than class Solver.
/// Check if each sort in the given container of sorts is not null and
/// associated with the term manager this object is associated with.
#[macro_export]
macro_rules! CVC5_API_CHECK_SORTS {
    ($self:ident, $sorts:expr) => {{
        let mut i: usize = 0;
        for s in $sorts.iter() {
            $crate::CVC5_API_ARG_AT_INDEX_CHECK_NOT_NULL!("sort", s, $sorts, i);
            $crate::CVC5_API_ARG_AT_INDEX_CHECK_EXPECTED!(
                $crate::api::cpp::cvc5::same_nm(&$self.d_nm, &s.d_nm),
                "sort",
                $sorts,
                i,
                "a sort associated with term manager this object is associated with"
            );
            i += 1;
        }
    }};
}

/// Domain sort checks for member functions of classes other than class Solver.
/// Check if each domain sort in the given container of sorts is not null,
/// associated with the term manager this object is associated with, and is a
/// first-class sort.
#[macro_export]
macro_rules! CVC5_API_CHECK_DOMAIN_SORTS {
    ($self:ident, $sorts:expr) => {{
        let mut i: usize = 0;
        for s in $sorts.iter() {
            $crate::CVC5_API_ARG_AT_INDEX_CHECK_NOT_NULL!("sort", s, $sorts, i);
            $crate::CVC5_API_ARG_AT_INDEX_CHECK_EXPECTED!(
                $crate::api::cpp::cvc5::same_nm(&$self.d_nm, &s.d_nm),
                "sort",
                $sorts,
                i,
                "a sort associated with the term manager this object is associated with"
            );
            $crate::CVC5_API_ARG_CHECK_EXPECTED!(
                s.getTypeNode().isFirstClass(),
                s,
                "first-class sort as domain sort"
            );
            i += 1;
        }
    }};
}

/* -------------------------------------------------------------------------- */
/* Term checks.                                                               */
/* -------------------------------------------------------------------------- */

/// Term check for member functions of classes other than class Solver.
/// Check if given term is not null and associated with the term manager this
/// object is associated with.
#[macro_export]
macro_rules! CVC5_API_CHECK_TERM {
    ($self:ident, $term:expr) => {{
        $crate::CVC5_API_ARG_CHECK_NOT_NULL!($term);
        $crate::CVC5_API_ARG_CHECK_TM!($self, "term", $term);
    }};
}

/// Term checks for member functions of classes other than class Solver.
/// Check if each term in the given container of terms is not null and
/// associated with the term manager this object is associated with.
#[macro_export]
macro_rules! CVC5_API_CHECK_TERMS {
    ($self:ident, $terms:expr) => {{
        let mut i: usize = 0;
        for s in $terms.iter() {
            $crate::CVC5_API_ARG_AT_INDEX_CHECK_NOT_NULL!("term", s, $terms, i);
            $crate::CVC5_API_ARG_AT_INDEX_CHECK_EXPECTED!(
                $crate::api::cpp::cvc5::same_nm(&$self.d_nm, &s.d_nm),
                "term",
                $terms,
                i,
                "a term associated with the term manager this object is associated with"
            );
            i += 1;
        }
    }};
}

/// Term checks for member functions of classes other than class Solver.
/// Check if each term and sort in the given map (which maps terms to sorts) is
/// not null and associated with the term manager this object is associated
/// with.
#[macro_export]
macro_rules! CVC5_API_CHECK_TERMS_MAP {
    ($self:ident, $map:expr) => {{
        let mut i: usize = 0;
        for p in $map.iter() {
            $crate::CVC5_API_ARG_AT_INDEX_CHECK_NOT_NULL!("term", p.0, $map, i);
            $crate::CVC5_API_ARG_AT_INDEX_CHECK_EXPECTED!(
                $crate::api::cpp::cvc5::same_nm(&$self.d_nm, &p.0.d_nm),
                "term",
                $map,
                i,
                "a term associated with the term manager this object is associated with"
            );
            $crate::CVC5_API_ARG_AT_INDEX_CHECK_NOT_NULL!("sort", p.1, $map, i);
            $crate::CVC5_API_ARG_AT_INDEX_CHECK_EXPECTED!(
                $crate::api::cpp::cvc5::same_nm(&$self.d_nm, &p.1.d_nm),
                "sort",
                $map,
                i,
                "a sort associated with the term manager this object is associated with"
            );
            i += 1;
        }
    }};
}

/// Term checks for member functions of classes other than class Solver.
/// Check if each term in the given container is not null, associated with the
/// term manager this object is associated with, and of the given sort.
#[macro_export]
macro_rules! CVC5_API_CHECK_TERMS_WITH_SORT {
    ($self:ident, $terms:expr, $sort:expr) => {{
        let mut i: usize = 0;
        for t in $terms.iter() {
            $crate::CVC5_API_ARG_AT_INDEX_CHECK_NOT_NULL!("term", t, $terms, i);
            $crate::CVC5_API_ARG_AT_INDEX_CHECK_EXPECTED!(
                $crate::api::cpp::cvc5::same_nm(&$self.d_nm, &t.d_nm),
                "term",
                $terms,
                i,
                "a term associated with the term manager this object is associated with"
            );
            $crate::CVC5_API_CHECK!(
                $crate::CVC5_EQUAL!(t.getSort(), $sort),
                "Expected term with sort ",
                $sort,
                " at index ",
                i,
                " in ",
                stringify!($terms)
            );
            i += 1;
        }
    }};
}

/// Term checks for member functions of classes other than class Solver.
/// Check if each term in both the given container is not null, associated with
/// the term manager this object is associated with, and their sorts are
/// pairwise equal.
#[macro_export]
macro_rules! CVC5_API_TERM_CHECK_TERMS_WITH_TERMS_SORT_EQUAL_TO {
    ($self:ident, $terms1:expr, $terms2:expr) => {{
        let mut i: usize = 0;
        for t1 in $terms1.iter() {
            let t2 = &$terms2[i];
            $crate::CVC5_API_ARG_AT_INDEX_CHECK_NOT_NULL!("term", t1, $terms1, i);
            $crate::CVC5_API_ARG_AT_INDEX_CHECK_EXPECTED!(
                $crate::api::cpp::cvc5::same_nm(&$self.d_nm, &t1.d_nm),
                "term",
                $terms1,
                i,
                "a term associated with the term manager this object is associated with"
            );
            $crate::CVC5_API_ARG_AT_INDEX_CHECK_NOT_NULL!("term", t2, $terms2, i);
            $crate::CVC5_API_ARG_AT_INDEX_CHECK_EXPECTED!(
                $crate::api::cpp::cvc5::same_nm(&$self.d_nm, &t2.d_nm),
                "term",
                $terms2,
                i,
                "a term associated with the term manager this object is associated with"
            );
            $crate::CVC5_API_CHECK!(
                $crate::CVC5_EQUAL!(t1.getSort(), t2.getSort()),
                "expecting terms of the same sort at index ",
                i
            );
            i += 1;
        }
    }};
}

/* -------------------------------------------------------------------------- */
/* DatatypeDecl checks.                                                       */
/* -------------------------------------------------------------------------- */

/// DatatypeDecl check for member functions of classes other than class Solver.
/// Check if given datatype declaration is not null and associated with the
/// term manager this DatatypeDecl object is associated with.
#[macro_export]
macro_rules! CVC5_API_CHECK_DTDECL {
    ($self:ident, $decl:expr) => {{
        $crate::CVC5_API_ARG_CHECK_NOT_NULL!($decl);
        $crate::CVC5_API_CHECK!(
            $crate::api::cpp::cvc5::same_nm(&$self.d_nm, &$decl.d_nm),
            "Given datatype declaration is not associated with the term manager this ",
            "object is associated with"
        );
    }};
}

/* -------------------------------------------------------------------------- */
/* Checks for class TermManager.                                              */
/* -------------------------------------------------------------------------- */

/// Check if given term manager matches this term manager.
#[macro_export]
macro_rules! CVC5_API_ARG_TM_CHECK_TM {
    ($self:ident, $what:expr, $arg:expr) => {
        $crate::CVC5_API_CHECK!(
            $crate::api::cpp::cvc5::same_nm_tm(&$self.d_nm, &$arg.d_nm),
            "Given ",
            $what,
            " is not associated with this term manager"
        )
    };
}

/// Sort check for member functions of class TermManager.
/// Check if given sort is not null and associated with this term manager.
#[macro_export]
macro_rules! CVC5_API_TM_CHECK_SORT {
    ($self:ident, $sort:expr) => {{
        $crate::CVC5_API_ARG_CHECK_NOT_NULL!($sort);
        $crate::CVC5_API_ARG_TM_CHECK_TM!($self, "sort", $sort);
    }};
}

/// Sort check for member functions of class TermManager.
/// Check if given sort at given index of given sorts is not null and
/// associated with this term manager.
#[macro_export]
macro_rules! CVC5_API_TM_CHECK_SORT_AT_INDEX {
    ($self:ident, $sort:expr, $sorts:expr, $index:expr) => {{
        $crate::CVC5_API_ARG_AT_INDEX_CHECK_NOT_NULL!("sort", $sort, $sorts, $index);
        $crate::CVC5_API_ARG_AT_INDEX_CHECK_EXPECTED!(
            $crate::api::cpp::cvc5::same_nm_tm(&$self.d_nm, &$sort.d_nm),
            "sort",
            $sorts,
            $index,
            "a sort associated with this term manager"
        );
    }};
}

/// Sort checks for member functions of class TermManager.
/// Check if each sort in the given container of sorts is not null and
/// associated with this term manager.
#[macro_export]
macro_rules! CVC5_API_TM_CHECK_SORTS {
    ($self:ident, $sorts:expr) => {{
        let mut i: usize = 0;
        for s in $sorts.iter() {
            $crate::CVC5_API_TM_CHECK_SORT_AT_INDEX!($self, s, $sorts, i);
            i += 1;
        }
    }};
}

/// Domain sort checks for member functions of class TermManager.
/// Check if each domain sort in the given container of sorts is not null,
/// associated with this term manager, and is a first-class sort.
#[macro_export]
macro_rules! CVC5_API_TM_CHECK_DOMAIN_SORTS {
    ($self:ident, $sorts:expr) => {{
        let mut i: usize = 0;
        for s in $sorts.iter() {
            $crate::CVC5_API_ARG_AT_INDEX_CHECK_NOT_NULL!("domain sort", s, $sorts, i);
            $crate::CVC5_API_ARG_AT_INDEX_CHECK_EXPECTED!(
                $crate::api::cpp::cvc5::same_nm_tm(&$self.d_nm, &s.d_nm),
                "domain sort",
                $sorts,
                i,
                "a sort associated with this term manager"
            );
            $crate::CVC5_API_ARG_AT_INDEX_CHECK_EXPECTED!(
                s.getTypeNode().isFirstClass(),
                "domain sort",
                $sorts,
                i,
                "first-class sort as domain sort"
            );
            i += 1;
        }
    }};
}

/// Domain sort check for member functions of class TermManager.
/// Check if domain sort is not null, associated with this term manager, and a
/// first-class sort.
#[macro_export]
macro_rules! CVC5_API_TM_CHECK_DOMAIN_SORT {
    ($self:ident, $sort:expr) => {{
        $crate::CVC5_API_ARG_CHECK_NOT_NULL!($sort);
        $crate::CVC5_API_CHECK!(
            $crate::api::cpp::cvc5::same_nm_tm(&$self.d_nm, &$sort.d_nm),
            "Given sort is not associated with this term manager"
        );
        $crate::CVC5_API_ARG_CHECK_EXPECTED!(
            $sort.getTypeNode().isFirstClass(),
            $sort,
            "first-class sort as domain sort"
        );
    }};
}

/// Codomain sort check for member functions of class TermManager.
/// Check if codomain sort is not null, associated with this term manager, and
/// a first-class, non-function sort.
#[macro_export]
macro_rules! CVC5_API_TM_CHECK_CODOMAIN_SORT {
    ($self:ident, $sort:expr) => {{
        $crate::CVC5_API_ARG_CHECK_NOT_NULL!($sort);
        $crate::CVC5_API_CHECK!(
            $crate::api::cpp::cvc5::same_nm_tm(&$self.d_nm, &$sort.d_nm),
            "Given sort is not associated with this term manager"
        );
        $crate::CVC5_API_ARG_CHECK_EXPECTED!(
            !$sort.isFunction(),
            $sort,
            "non-function sort as codomain sort"
        );
    }};
}

/// Op checks for member functions of class TermManager.
/// Check if given operator is not null and associated with this term manager.
#[macro_export]
macro_rules! CVC5_API_TM_CHECK_OP {
    ($self:ident, $op:expr) => {{
        $crate::CVC5_API_ARG_CHECK_NOT_NULL!($op);
        $crate::CVC5_API_CHECK!(
            $crate::api::cpp::cvc5::same_nm_tm(&$self.d_nm, &$op.d_nm),
            "Given operator is not associated with this term manager"
        );
    }};
}

/// Term check for member functions of class TermManager.
/// Check if given term is not null and associated with this term manager.
#[macro_export]
macro_rules! CVC5_API_TM_CHECK_TERM {
    ($self:ident, $term:expr) => {{
        $crate::CVC5_API_ARG_CHECK_NOT_NULL!($term);
        $crate::CVC5_API_ARG_TM_CHECK_TM!($self, "term", $term);
    }};
}

/// Term check for member functions of class TermManager.
/// Check if given term at given index of given terms is not null and
/// associated with this term manager.
#[macro_export]
macro_rules! CVC5_API_TM_CHECK_TERM_AT_INDEX {
    ($self:ident, $t:expr, $terms:expr, $idx:expr) => {{
        $crate::CVC5_API_ARG_AT_INDEX_CHECK_NOT_NULL!("term", $t, $terms, $idx);
        $crate::CVC5_API_ARG_AT_INDEX_CHECK_EXPECTED!(
            $crate::api::cpp::cvc5::same_nm_tm(&$self.d_nm, &$t.d_nm),
            "term",
            $terms,
            $idx,
            "a term associated with this term manager"
        );
    }};
}

/// Terms check for member functions of class TermManager.
/// Check if each term in the given container of terms is not null and
/// associated with this term manager.
#[macro_export]
macro_rules! CVC5_API_TM_CHECK_TERMS {
    ($self:ident, $terms:expr) => {
        for i in 0..$terms.len() {
            $crate::CVC5_API_TM_CHECK_TERM_AT_INDEX!($self, $terms[i], $terms, i);
        }
    };
}

/// Bound variable check for member functions of class TermManager.
/// Check if given term at given index of given bound variables is not null,
/// associated with this term manager, and a bound variable.
#[macro_export]
macro_rules! CVC5_API_TM_CHECK_BOUND_VAR_AT_INDEX {
    ($self:ident, $bv:expr, $bound_vars:expr, $idx:expr) => {{
        $crate::CVC5_API_TM_CHECK_TERM_AT_INDEX!($self, $bv, $bound_vars, $idx);
        $crate::CVC5_API_ARG_AT_INDEX_CHECK_EXPECTED!(
            $bv.d_node.getKind() == $crate::Kind::BOUND_VARIABLE,
            "bound variable",
            $bound_vars,
            $idx,
            "a bound variable"
        );
    }};
}

/// Bound variables check for member functions of class TermManager.
/// Check if each term in the given container of bound variables is not null,
/// associated with this term manager, and a bound variable.
#[macro_export]
macro_rules! CVC5_API_TM_CHECK_BOUND_VARS {
    ($self:ident, $bound_vars:expr) => {
        for i in 0..$bound_vars.len() {
            $crate::CVC5_API_TM_CHECK_BOUND_VAR_AT_INDEX!($self, $bound_vars[i], $bound_vars, i);
        }
    };
}

/// DatatypeDecl check for member functions of class TermManager.
/// Check if given datatype declaration is not null, associated with this term
/// manager, not resolved, and has at least one constructor.
///
/// eikon: cvc5's macro reads the caller's `dtypedecl` rather than its argument
/// `decl`; both callers name it so, and eikon reads the argument.
#[macro_export]
macro_rules! CVC5_API_TM_CHECK_DTDECL {
    ($self:ident, $decl:expr) => {{
        $crate::CVC5_API_ARG_CHECK_NOT_NULL!($decl);
        $crate::CVC5_API_ARG_TM_CHECK_TM!($self, "datatype declaration", $decl);
        $crate::CVC5_API_CHECK!(
            !$decl.isResolved(),
            "Given datatype declaration is already resolved (has already ",
            "been used to create a datatype sort)"
        );
        $crate::CVC5_API_ARG_CHECK_EXPECTED!(
            $decl.getDatatype().getNumConstructors() > 0,
            $decl,
            "a datatype declaration with at least one constructor"
        );
    }};
}

/// DatatypeDecl checks for member functions of class TermManager.
/// Check if each datatype declaration in the given container of declarations
/// is not null, associated with this term manager, not resolved, and has at
/// least one constructor.
#[macro_export]
macro_rules! CVC5_API_TM_CHECK_DTDECLS {
    ($self:ident, $decls:expr) => {{
        let mut i: usize = 0;
        for d in $decls.iter() {
            $crate::CVC5_API_ARG_AT_INDEX_CHECK_NOT_NULL!("datatype declaration", d, $decls, i);
            $crate::CVC5_API_ARG_AT_INDEX_CHECK_EXPECTED!(
                $crate::api::cpp::cvc5::same_nm_tm(&$self.d_nm, &d.d_nm),
                "datatype declaration",
                $decls,
                i,
                "a datatype declaration associated with this term manager"
            );
            $crate::CVC5_API_CHECK!(
                !d.isResolved(),
                "Given datatype declaration is already resolved (has ",
                "already been used to create a datatype sort)"
            );
            $crate::CVC5_API_ARG_AT_INDEX_CHECK_EXPECTED!(
                d.getDatatype().getNumConstructors() > 0,
                "datatype declaration",
                $decls,
                i,
                "a datatype declaration with at least one constructor"
            );
            i += 1;
        }
    }};
}

/* -------------------------------------------------------------------------- */
/* Checks for class Solver.                                                   */
/* -------------------------------------------------------------------------- */

/// Sort checks for member functions of class Solver.
/// Check if given sort is not null and associated with the term manager of
/// this solver.
#[macro_export]
macro_rules! CVC5_API_SOLVER_CHECK_SORT {
    ($self:ident, $sort:expr) => {{
        $crate::CVC5_API_ARG_CHECK_NOT_NULL!($sort);
        $crate::CVC5_API_CHECK!(
            $crate::api::cpp::cvc5::same_nm_tm(&$self.d_tm.d_nm, &$sort.d_nm),
            "Given sort is not associated with the term manager of this solver"
        );
    }};
}

/// Sort checks for member functions of class Solver.
/// Check if each sort in the given container of sorts is not null and
/// associated with the term manager of this solver.
#[macro_export]
macro_rules! CVC5_API_SOLVER_CHECK_SORTS {
    ($self:ident, $sorts:expr) => {{
        let mut i: usize = 0;
        for s in $sorts.iter() {
            $crate::CVC5_API_ARG_AT_INDEX_CHECK_NOT_NULL!("sorts", s, $sorts, i);
            $crate::CVC5_API_ARG_AT_INDEX_CHECK_EXPECTED!(
                $crate::api::cpp::cvc5::same_nm_tm(&$self.d_tm.d_nm, &s.d_nm),
                "sort",
                $sorts,
                i,
                "a sort associated with the term manager of this solver"
            );
            i += 1;
        }
    }};
}

/// Domain sort checks for member functions of class Solver.
/// Check if each domain sort in the given container of sorts is not null,
/// associated with the term manager of this solver, and a first-class sort.
#[macro_export]
macro_rules! CVC5_API_SOLVER_CHECK_DOMAIN_SORTS {
    ($self:ident, $sorts:expr) => {{
        let mut i: usize = 0;
        for s in $sorts.iter() {
            $crate::CVC5_API_ARG_AT_INDEX_CHECK_NOT_NULL!("domain sort", s, $sorts, i);
            $crate::CVC5_API_ARG_AT_INDEX_CHECK_EXPECTED!(
                $crate::api::cpp::cvc5::same_nm_tm(&$self.d_tm.d_nm, &s.d_nm),
                "domain sort",
                $sorts,
                i,
                "a sort associated with the term manager of this solver object"
            );
            $crate::CVC5_API_ARG_AT_INDEX_CHECK_EXPECTED!(
                s.getTypeNode().isFirstClass(),
                "domain sort",
                $sorts,
                i,
                "first-class sort as domain sort"
            );
            i += 1;
        }
    }};
}

/// Codomain sort check for member functions of class Solver.
/// Check if codomain sort is not null, associated with the term manager of
/// this solver, and a first-class, non-function sort.
#[macro_export]
macro_rules! CVC5_API_SOLVER_CHECK_CODOMAIN_SORT {
    ($self:ident, $sort:expr) => {{
        $crate::CVC5_API_ARG_CHECK_NOT_NULL!($sort);
        $crate::CVC5_API_CHECK!(
            $crate::api::cpp::cvc5::same_nm_tm(&$self.d_tm.d_nm, &$sort.d_nm),
            "Given sort is not associated with the term manager of this solver"
        );
        $crate::CVC5_API_ARG_CHECK_EXPECTED!(
            !$sort.isFunction(),
            $sort,
            "non-function sort as codomain sort"
        );
    }};
}

/// Term checks for member functions of class Solver.
/// Check if given term is not null and associated with the term manager of
/// this solver.
#[macro_export]
macro_rules! CVC5_API_SOLVER_CHECK_TERM {
    ($self:ident, $term:expr) => {{
        $crate::CVC5_API_ARG_CHECK_NOT_NULL!($term);
        $crate::CVC5_API_CHECK!(
            $crate::api::cpp::cvc5::same_nm_tm(&$self.d_tm.d_nm, &$term.d_nm),
            "Given term is not associated with the term manager of this solver"
        );
    }};
}

/// Term check for member functions of class Solver.
/// Check if given term at given index of given terms is not null and
/// associated with the term manager of this solver.
#[macro_export]
macro_rules! CVC5_API_SOLVER_CHECK_TERM_AT_INDEX {
    ($self:ident, $t:expr, $terms:expr, $idx:expr) => {{
        $crate::CVC5_API_ARG_AT_INDEX_CHECK_NOT_NULL!("term", $t, $terms, $idx);
        $crate::CVC5_API_ARG_AT_INDEX_CHECK_EXPECTED!(
            $crate::api::cpp::cvc5::same_nm_tm(&$self.d_tm.d_nm, &$t.d_nm),
            "term",
            $terms,
            $idx,
            "a term associated with the term manager of this solver"
        );
    }};
}

/// Term checks for member functions of class Solver.
/// Check if each term in the given container of terms is not null and
/// associated with the term manager of this solver.
#[macro_export]
macro_rules! CVC5_API_SOLVER_CHECK_TERMS {
    ($self:ident, $terms:expr) => {{
        let mut i: usize = 0;
        for t in $terms.iter() {
            $crate::CVC5_API_SOLVER_CHECK_TERM_AT_INDEX!($self, t, $terms, i);
            i += 1;
        }
    }};
}

/// Term checks for member functions of class Solver.
/// Check if given term is not null, associated with the term manager of this
/// solver, and of given sort.
#[macro_export]
macro_rules! CVC5_API_SOLVER_CHECK_TERM_WITH_SORT {
    ($self:ident, $term:expr, $sort:expr) => {{
        $crate::CVC5_API_SOLVER_CHECK_TERM!($self, $term);
        $crate::CVC5_API_CHECK!(
            $crate::CVC5_EQUAL!($term.getSort(), $sort),
            "Expected term with sort ",
            $sort
        );
    }};
}

/// Term checks for member functions of class Solver.
/// Check if each term in the given container is not null, associated with the
/// term manager of this solver, and of the given sort.
#[macro_export]
macro_rules! CVC5_API_SOLVER_CHECK_TERMS_WITH_SORT {
    ($self:ident, $terms:expr, $sort:expr) => {
        for i in 0..$terms.len() {
            $crate::CVC5_API_SOLVER_CHECK_TERM_AT_INDEX!($self, $terms[i], $terms, i);
            $crate::CVC5_API_CHECK!(
                $crate::CVC5_EQUAL!($terms[i].getSort(), $sort),
                "Expected term with sort ",
                $sort,
                " at index ",
                i,
                " in ",
                stringify!($terms)
            );
        }
    };
}

/// Bound variable checks for member functions of class Solver.
/// Check if given term at given index of given bound variables is not null,
/// associated with the term manager of this solver, and a bound variable.
#[macro_export]
macro_rules! CVC5_API_SOLVER_CHECK_BOUND_VAR_AT_INDEX {
    ($self:ident, $bv:expr, $bound_vars:expr, $idx:expr) => {{
        $crate::CVC5_API_SOLVER_CHECK_TERM_AT_INDEX!($self, $bv, $bound_vars, $idx);
        $crate::CVC5_API_ARG_AT_INDEX_CHECK_EXPECTED!(
            $bv.d_node.getKind() == $crate::Kind::BOUND_VARIABLE,
            "bound variable",
            $bound_vars,
            $idx,
            "a bound variable"
        );
    }};
}

/// Bound variable checks for member functions of class Solver.
/// Check if each term in the given container is not null, associated with the
/// term manager of this solver, and a bound variable.
#[macro_export]
macro_rules! CVC5_API_SOLVER_CHECK_BOUND_VARS {
    ($self:ident, $bound_vars:expr) => {
        for i in 0..$bound_vars.len() {
            $crate::CVC5_API_SOLVER_CHECK_BOUND_VAR_AT_INDEX!(
                $self,
                $bound_vars[i],
                $bound_vars,
                i
            );
        }
    };
}

/// Bound variable checks for member functions of class Solver that define
/// functions.
/// Check if each term in the given container is not null, associated with the
/// term manager of this solver, a bound variable, matches theh corresponding
/// sort in 'domain_sorts', and is a first-class term.
#[macro_export]
macro_rules! CVC5_API_SOLVER_CHECK_BOUND_VARS_DEF_FUN_SORTS {
    ($bound_vars:expr, $domain_sorts:expr) => {{
        let size = $bound_vars.len();
        $crate::CVC5_API_ARG_SIZE_CHECK_EXPECTED!(
            size == $domain_sorts.len(),
            $bound_vars,
            "'",
            $domain_sorts.len(),
            "'"
        );
        for i in 0..size {
            $crate::CVC5_API_ARG_AT_INDEX_CHECK_EXPECTED!(
                $domain_sorts[i] == $bound_vars[i].getSort(),
                "sort of parameter",
                $bound_vars,
                i,
                "sort '",
                $domain_sorts[i],
                "'"
            );
            $crate::CVC5_API_ARG_AT_INDEX_CHECK_EXPECTED!(
                $domain_sorts[i].getTypeNode().isFirstClass(),
                "domain sort",
                $domain_sorts,
                i,
                "first-class sort of parameter of defined function"
            );
        }
    }};
}

/// Grammar checks for member functions of class Solver.
/// Check if given grammar is not null and associated with the term manager of
/// this solver.
#[macro_export]
macro_rules! CVC5_API_SOLVER_CHECK_GRAMMAR {
    ($self:ident, $grammar:expr) => {{
        $crate::CVC5_API_ARG_CHECK_NOT_NULL!($grammar);
        $crate::CVC5_API_CHECK!(
            $crate::api::cpp::cvc5::same_nm_tm(&$self.d_tm.d_nm, &$grammar.d_nm),
            "Given grammar is not associated with the term manager of this solver"
        );
    }};
}

/// Datatype constructor declaration checks for member functions of class
/// Solver.
/// Check if a given datatype constructor declaration at given index of given
/// datatype constructor declarations is not null and associated with the
/// term manager of this solver.
#[macro_export]
macro_rules! CVC5_API_SOLVER_CHECK_DTCTORDECL_AT_INDEX {
    ($self:ident, $decl:expr, $decls:expr, $idx:expr) => {{
        $crate::CVC5_API_ARG_AT_INDEX_CHECK_NOT_NULL!(
            "datatype constructor declaration",
            $decl,
            $decls,
            $idx
        );
        $crate::CVC5_API_ARG_AT_INDEX_CHECK_EXPECTED!(
            $crate::api::cpp::cvc5::same_nm_tm(&$self.d_tm.d_nm, &$decl.d_nm),
            "datatype constructor declaration",
            $decls,
            $idx,
            "a datatype constructor declaration associated with the term manager of this solver ",
            "object"
        );
    }};
}

/// Datatype constructor declaration checks for member functions of class
/// Solver.
/// Check if each datatype constructor declaration in the given container of
/// declarations is not null and associated with the term manager of this
/// solver.
#[macro_export]
macro_rules! CVC5_API_SOLVER_CHECK_DTCTORDECLS {
    ($self:ident, $decls:expr) => {
        for i in 0..$decls.len() {
            $crate::CVC5_API_SOLVER_CHECK_DTCTORDECL_AT_INDEX!($self, $decls[i], $decls, i);
        }
    };
}

/* -------------------------------------------------------------------------- */
/* Op checks.                                                                 */
/* -------------------------------------------------------------------------- */

/// Check if given number of indices matches the expected number of indices of
/// an operator of the given kind.
#[macro_export]
macro_rules! CVC5_API_OP_CHECK_ARITY {
    ($nargs:expr, $expected:expr, $kind:expr) => {
        $crate::CVC5_API_CHECK!(
            $nargs == $expected,
            "invalid number of indices for operator ",
            $kind,
            ", expected ",
            $expected,
            " but got ",
            $nargs,
            "."
        )
    };
}
