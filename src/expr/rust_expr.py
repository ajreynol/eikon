###############################################################################
# eikon: no counterpart in cvc5.
#
# The kinds files carry C++ expressions (ground terms, cardinality and
# well-foundedness computers) that cvc5's generators paste into C++. eikon's
# generators paste them into Rust, so this translates them, by the
# conventions of docs/porting.md:
#
#   ::cvc5::internal::a::B   crate::a::B
#   x->f(...)                x.f(...)
#   f<T>(...)                f::<T>(...)
#   T()                      T::default()    (a default constructor)
#   T(...)                   T::new(...)     (any other constructor)
#   (*e)                     e.star()        (unary operator*)
#
# rust_path does the same for a type or function-object name in expression
# position: ::cvc5::internal::F< ::cvc5::internal::T > is crate::F::<crate::T>.
#
# An expression it cannot read is passed through unchanged, so the Rust
# compiler reports it where it is used.
##
import re

_CONSTRUCTOR = re.compile(r'(?<![\w.:>])((?:[\w]+::)*[A-Z]\w*)\((\)?)')


def rust_str(s):
    """A Rust string literal for s."""
    return '"' + s.replace('\\', '\\\\').replace('"', '\\"') + '"'


def rust_expr(expr):
    """The Rust for one of the C++ expressions a kinds file carries."""
    e = str(expr).strip()
    m = re.fullmatch(r'\(\*(.*)\)', e)
    if m:
        return f'{rust_expr(m.group(1))}.star()'
    e = re.sub(r'(?:^|(?<=[^\w]))(?:::)?cvc5::internal::', 'crate::', e)
    e = e.replace('->', '.')
    e = re.sub(r'(\w)<([\w:]+)>\(', r'\1::<\2>(', e)
    e = _CONSTRUCTOR.sub(
        lambda m: f'{m.group(1)}::default()' if m.group(2) else f'{m.group(1)}::new(', e)
    return e


def rust_path(cxx):
    """The Rust path, in expression position, for a C++ type or functor name
    such as ::cvc5::internal::UnsignedHashFunction< ::cvc5::internal::BitVectorSize >:
    namespaces become module paths and template arguments a turbofish."""
    p = re.sub(r'\s+', '', str(cxx))
    p = re.sub(r'(?:^|(?<=[^\w]))(?:::)?cvc5::internal::', 'crate::', p)
    return p.replace('<', '::<')
