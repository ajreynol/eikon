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
#   x.f(T(...)), x.f(false)  x.f(&T::new(...)), x.f(&false)
#                            (a temporary passed to a method is borrowed,
#                            as eikon's methods take `const T&` as `&T`)
#   x.mkNode(k, a, b)        x.mkNode(k, (a, b))  (children as one argument)
#   T(a)                     T::new(a, None)  (a default argument left out,
#                            for the functions in _PARAMETERS)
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


_TEMPORARY = re.compile(r'true|false|-?\d+|(?:\w+::)*[A-Z]\w*::(?:new|default)\(.*\)', re.S)


def _close(e, i):
    """The index of the parenthesis that closes the one at e[i]."""
    depth = 0
    for j in range(i, len(e)):
        if e[j] == '(':
            depth += 1
        elif e[j] == ')':
            depth -= 1
            if depth == 0:
                return j
    return None


def _split(args):
    """The arguments of a call, split at the commas outside parentheses."""
    parts, depth, start = [], 0, 0
    for j, c in enumerate(args):
        if c == '(':
            depth += 1
        elif c == ')':
            depth -= 1
        elif c == ',' and depth == 0:
            parts.append(args[start:j].strip())
            start = j + 1
    last = args[start:].strip()
    if last or parts:
        parts.append(last)
    return parts


def _method_args(e):
    """Borrow the temporaries passed to methods, and pass mkNode's children
    as one argument."""
    out, i = [], 0
    for m in re.finditer(r'\.(\w+)\(', e):
        if m.start() < i:
            continue
        close = _close(e, m.end() - 1)
        if close is None:
            return e
        args = [_method_args(a) for a in _split(e[m.end():close])]
        if m.group(1) == 'mkNode' and args:
            kids = args[1:]
            args = [args[0], kids[0] if len(kids) == 1 else '(' + ', '.join(kids) + ')']
        else:
            args = ['&' + a if _TEMPORARY.fullmatch(a) else a for a in args]
        out.append(e[i:m.end()] + ', '.join(args) + ')')
        i = close + 1
    out.append(e[i:])
    return ''.join(out)


# Rust has no default arguments, so a call that leaves out trailing
# arguments with defaults passes None for each (docs/porting.md,
# "Conventions"). The functions the kinds files call so, with the number of
# their parameters.
_PARAMETERS = {
    'crate::theory::TypeEnumerator::new': 2,  # (type, tep = nullptr)
}


def _defaults(e):
    """Pass None for the default arguments a call leaves out."""
    for name, n in _PARAMETERS.items():
        out, i = [], 0
        for m in re.finditer(re.escape(name) + r'\(', e):
            if m.start() < i:
                continue
            close = _close(e, m.end() - 1)
            if close is None:
                return e
            args = _split(e[m.end():close])
            out.append(e[i:m.end()] + ', '.join(args + ['None'] * (n - len(args))) + ')')
            i = close + 1
        out.append(e[i:])
        e = ''.join(out)
    return e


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
    return _method_args(_defaults(e))


def rust_path(cxx):
    """The Rust path, in expression position, for a C++ type or functor name
    such as ::cvc5::internal::UnsignedHashFunction< ::cvc5::internal::BitVectorSize >:
    namespaces become module paths and template arguments a turbofish."""
    p = re.sub(r'\s+', '', str(cxx))
    p = re.sub(r'(?:^|(?<=[^\w]))(?:::)?cvc5::internal::', 'crate::', p)
    return p.replace('<', '::<')
