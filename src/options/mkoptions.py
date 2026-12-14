#!/usr/bin/env python
###############################################################################
# This file is part of the cvc5 project.
#
# Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
# in the top-level source directory and their institutional affiliations.
# All rights reserved.  See the file COPYING in the top-level source
# directory for licensing information.
# #############################################################################
#
# eikon: port of src/options/mkoptions.py. It reads the same options files and
# checks them in the same way, and fills Rust templates (module_template.rs,
# options_template.rs), so the strings it emits are Rust: the C++ types and
# default values the options files give are translated by `rust_type` and
# `rust_default`. A module's header and source are one Rust file,
# <module>_options.rs. Rust names items by path, so the holders need no
# forward declarations and the headers are not included.
#
# io_utils_template.{h,cpp} is io_utils_template.rs, which needs no
# declarations (`generate_iodecls`), and options_public.h with
# options_public_template.cpp is options_public_template.rs, which imports
# the option modules whole (`generate_public_includes` and
# `generate_module_headers` are left out). In `set`, an option whose handler
# or predicate is not ported, as safe mode reaches it only through expert
# options (`UNPORTED_SETTERS`), is `Unreachable!`.
# main/options_template.cpp, the command line, is main/options_template.rs,
# which writes <dst>/main/options.rs for the package in src/main;
# `generate_parsing` emits the arms of a Rust `match` for its `case`s, and
# `generate_cli_help` raw string literals. Left out: the Sphinx documentation
# (`generate_sphinx_*`), which cvc5 writes only when its build has a docs
# directory.
##
"""
    Generate option handling code and documentation in one pass. The generated
    files are only written to the destination file if the contents of the file
    has changed (in order to avoid global re-compilation if only single option
    files changed).

    mkoptions.py <src> <build> <dst> <toml>+

      <src>     base source directory of all toml files
      <build>   build directory to write the generated sphinx docs
      <dst>     base destination directory for all generated files
      <toml>+   one or more *_options.toml files


    This script expects the following files (within <src>):

      - <src>/options/module_template.rs
      - <src>/options/options_template.rs
      - <src>/options/io_utils_template.rs
      - <src>/options/options_public_template.rs
      - <src>/main/options_template.rs

    <toml>+ must be the list of all *.toml option configuration files.


    This script generates the following files:
      - <dst>/options/<module>.rs (for every toml file)
      - <dst>/options/options.rs
      - <dst>/options/io_utils.rs
      - <dst>/options/options_public.rs
      - <dst>/main/options.rs
"""

import os
import re
import sys
import textwrap
try:
    import tomllib
except ImportError:
    import tomli as tomllib

### Allowed attributes for module/option

MODULE_ATTR_REQ = ['id', 'name']
MODULE_ATTR_ALL = MODULE_ATTR_REQ + ['option']

OPTION_ATTR_REQ = ['category', 'type']
OPTION_ATTR_ALL = OPTION_ATTR_REQ + [
    'name', 'short', 'long', 'alias', 'default', 'alternate', 'mode',
    'handler', 'predicates', 'includes', 'minimum', 'maximum', 'help',
    'help_mode', 'no_support'
]

CATEGORY_VALUES = ['common', 'expert', 'regular', 'undocumented']

# legal values for the "no_support" field
NO_SUPPORT_VALUES = ['proofs', 'models', 'unsat-cores']

################################################################################
################################################################################
# utility functions


def wrap_line(s, indent, **kwargs):
    """Wrap and indent text and forward all other kwargs to textwrap.wrap()."""
    return ('\n' + ' ' * indent).join(
        textwrap.wrap(s, width=80 - indent, **kwargs))


def concat_format(s, objs, glue='\n'):
    """Helper method to render a string for a list of object"""
    return glue.join([s.format(**o.__dict__) for o in objs])


def format_include(include):
    """Generate the #include directive for a given header name.

    eikon: a header of the standard library is nothing, and one of cvc5's is a
    glob import of its module, as an #include brings in all it declares."""
    if '<' in include:
        return None
    return '#[allow(unused_imports)]\nuse crate::{}::*;'.format(
        os.path.splitext(include)[0].replace('/', '::'))


def is_numeric_cpp_type(ctype):
    """Check if given type is a numeric type (double, int64_t or uint64_t)."""
    return ctype in ['int64_t', 'uint64_t', 'double']


# eikon: Rust's keywords, which an identifier spells as a raw identifier.
RUST_KEYWORDS = {
    'as', 'async', 'await', 'break', 'const', 'continue', 'crate', 'dyn',
    'else', 'enum', 'extern', 'false', 'fn', 'for', 'if', 'impl', 'in', 'let',
    'loop', 'match', 'mod', 'move', 'mut', 'pub', 'ref', 'return', 'static',
    'struct', 'super', 'trait', 'true', 'type', 'unsafe', 'use', 'where',
    'while', 'abstract', 'become', 'box', 'do', 'final', 'gen', 'macro',
    'override', 'priv', 'try', 'typeof', 'unsized', 'virtual', 'yield'
}


def rust_ident(name):
    """eikon: `name` as a Rust identifier: `in` is `r#in`."""
    return 'r#' + name if name in RUST_KEYWORDS else name


# eikon: the C++ types of options, in Rust. Any other type is a mode or a
# class of cvc5's, which keeps its name.
RUST_TYPES = {
    'bool': 'bool',
    'int64_t': 'i64',
    'uint64_t': 'u64',
    'double': 'f64',
    'std::string': 'String',
    'std::vector<std::string>': 'Vec<String>',
}

# eikon: `std::bitset<N>` is `[bool; N]` (docs/porting.md).
_BITSET = re.compile(r'^std::bitset<static_cast<size_t>\((\w+)::__MAX_VALUE\)\+1>$')


def rust_type(ctype):
    """eikon: the Rust type of an option of C++ type `ctype`."""
    if ctype in RUST_TYPES:
        return RUST_TYPES[ctype]
    m = _BITSET.match(ctype)
    if m:
        return '[bool; {}::__MAX_VALUE as usize + 1]'.format(m.group(1))
    if not re.match(r'^\w+$', ctype):
        die("type '{}' has no Rust counterpart".format(ctype))
    return ctype


def rust_default(option):
    """eikon: the Rust expression of an option's default value, `fqdefault` in
    C++: `{}` is the type's default, `T()` its default constructor and a
    string literal a `String`."""
    value = option.fqdefault
    if value == '{}':
        m = _BITSET.match(option.type)
        if m:
            return '[false; {}::__MAX_VALUE as usize + 1]'.format(m.group(1))
        return 'Default::default()'
    m = re.match(r'^(\w+)\(\)$', value)
    if m:
        return '{}::default()'.format(m.group(1))
    if option.type == 'std::string':
        if not re.match(r'^"[^"\\]*"$', value):
            die("default '{}' of '{}' has no Rust counterpart".format(
                value, option.name))
        return 'String::from({})'.format(value)
    if option.type == 'double' and re.match(r'^-?\d+$', value):
        return value + '.0'
    if not re.match(r'^[-\w.:]+$', value):
        die("default '{}' of '{}' has no Rust counterpart".format(
            value, option.name))
    return value


def rust_bound(value, ctype):
    """eikon: a minimum or maximum, `static_cast<ctype>(value)` in C++, as a
    Rust literal of the option's type."""
    if value == 'UINT64_MAX':
        return 'u64::MAX'
    if not re.match(r'^-?\d+(\.\d+)?$', value):
        die("bound '{}' has no Rust counterpart".format(value))
    return '{}_{}'.format(value, rust_type(ctype))


def rust_raw_str(s):
    """eikon: a Rust raw string literal for s, for C++'s R"FOOBAR(...)FOOBAR"."""
    hashes = '#'
    while '"' + hashes in s:
        hashes += '#'
    return 'r{h}"{s}"{h}'.format(h=hashes, s=s)


def die(msg):
    """Exit with the given error message."""
    sys.exit('[error] {}'.format(msg))


def all_options(modules, sorted=False):
    """Helper to iterate all options from all modules."""
    if sorted:
        options = []
        for m in modules:
            options = options + [(m, o) for o in m.options]
        options.sort(key=lambda t: t[1])
        yield from options
    else:
        for module in modules:
            if not module.options:
                continue
            for option in module.options:
                yield module, option


def write_file(directory, name, content):
    """Write content to `directory/name`. If the file exists, only overwrite it
    when the content would actually change."""
    fname = os.path.join(directory, name)
    try:
        if os.path.isfile(fname):
            with open(fname, 'r') as file:
                if content == file.read():
                    return
        with open(fname, 'w') as file:
            file.write(content)
    except IOError:
        die("Could not write to '{}'".format(fname))


def read_tpl(directory, name):
    """Read a (custom) template file from `directory/name`. Expects placeholders
    of the form `${varname}$` and turns them into `{varname}` while all other
    curly braces are replaced by double curly braces. Thus, the result is
    suitable for `.format()` with kwargs being used."""
    fname = os.path.join(directory, name)
    try:
        with open(fname, 'r') as file:
            res = file.read()
            res = res.replace('{', '{{').replace('}', '}}')
            return res.replace('${', '').replace('}$', '')
    except IOError:
        die("Could not find '{}'. Aborting.".format(fname))


################################################################################
################################################################################
# classes to represent modules and options


class Module(object):
    """Represents one options module from one <module>_options.toml file."""
    def __init__(self, d, filename):
        self.__dict__ = {k: d.get(k, None) for k in MODULE_ATTR_ALL}
        self.options = []
        self.id = self.id.lower()
        self.id_cap = self.id.upper()
        self.id_capitalized = self.id.capitalize()
        self.filename = os.path.splitext(os.path.split(filename)[-1])[0]
        # eikon: the header and the source are one Rust file.
        self.header = os.path.join('options', '{}.rs'.format(self.filename))


class Option(object):
    """Represents on option."""
    def __init__(self, d):
        self.__dict__ = dict((k, None) for k in OPTION_ATTR_ALL)
        self.includes = []
        self.predicates = []
        for (attr, val) in d.items():
            assert attr in self.__dict__
            if attr == 'alternate' or val:
                self.__dict__[attr] = val
        if self.type == 'bool' and self.alternate is None:
            self.alternate = True
        self.long_name = None
        self.long_opt = None
        if self.name:
            self.name_capitalized = self.name[0].capitalize() + self.name[1:]
        if self.long:
            r = self.long.split('=', 1)
            self.long_name = r[0]
            if len(r) > 1:
                self.long_opt = r[1]
        self.fqdefault = self.default
        if self.mode and self.type not in self.default:
            self.fqdefault = '{}::{}'.format(self.type, self.default)
        self.names = set()
        if self.long_name:
            self.names.add(self.long_name)
        if self.alias:
            self.names.update(self.alias)
        if self.mode:
            self.mode_name = { k: v[0]['name'] for k,v in self.mode.items() }
            self.mode_help = { k: v[0].get('help', None) for k,v in self.mode.items() }

    def __lt__(self, other):
        if self.long_name and other.long_name:
            return self.long_name < other.long_name
        if self.long_name: return True
        return False

    def __str__(self):
        return self.long_name if self.long_name else self.name

    def enum_name(self):
        return str(self).replace("-","_").upper()


################################################################################
################################################################################
# code generation functions

################################################################################
# for options/options.h


def generate_holder_mem_decls(modules):
    """Render declarations of holder members of the Option class"""
    return concat_format(
        '    d_{id}: Box<options::Holder{id_cap}>,', modules)


def generate_holder_ref_decls(modules):
    """Render reference declarations for holder members of the Option class

    eikon: a reference member is an accessor (docs/porting.md)."""
    return concat_format('''    pub fn {id}(&self) -> &options::Holder{id_cap} {{
        &self.d_{id}
    }}''', modules)


################################################################################
# for options/options.cpp


def generate_holder_mem_inits(modules):
    """Render initializations of holder members of the Option class"""
    return concat_format(
        '            d_{id}: Box::default(),',
        modules)


def generate_write_functions(modules):
    """Render write functions for holders within the Option class"""
    return concat_format('''    pub fn write_{id}(&mut self) -> &mut options::Holder{id_cap} {{
        &mut self.d_{id}
    }}
''', modules)


def generate_holder_mem_copy(modules):
    """Render copy operation of holder members of the Option class"""
    return concat_format('        *self.d_{id} = (*options.d_{id}).clone();', modules)


################################################################################
# for options/options_public.cpp


def generate_option_enum_and_table(modules):
    """
    Generate an enum class OptionEnum with one variant for each option.
    Also, generate a map NAME_TO_ENUM from string names to enum variants.

    This enum is used to branch (in C++) on an option string name.
    First, you lookup the enum in the map.
    Then, you switch-case on the enum, which generates a jump table.

    When we measured, this was about 5x faster than a huge if-else chain.
    It would probably be even faster with a better hash function.
    """
    res = []
    res.append('#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]')
    res.append('enum OptionEnum {')
    for module, option in all_options(modules, True):
        if not option.long:
            continue
        res.append('  {n},'.format(n=option.enum_name()))
    res.append('}')
    res.append('static NAME_TO_ENUM: LazyLock<HashMap<&str, OptionEnum>> = LazyLock::new(|| {')
    res.append('  HashMap::from([')
    for module, option in all_options(modules, True):
        if not option.long:
            continue
        for name in sorted(option.names):
            res.append('    (\"{}\", OptionEnum::{}),'
                       .format(name, option.enum_name()))
    res.append('  ])')
    res.append('});')
    return '\n'.join(res)


def generate_getnames_impl(modules):
    """Generates the implementation for options::getNames()."""
    names = set()
    for _, option in all_options(modules):
        names.update(option.names)
    res = ', '.join(map(lambda s: '"' + s + '"', sorted(names)))
    return wrap_line(res, 4, break_on_hyphens=False)


# eikon: what `set` reaches that is not ported, as safe mode reaches it only
# through expert options, which it refuses to set and which nothing sets
# internally: the handlers and predicates left out of options_handler.rs,
# and the types whose `handleOption` options_public_template.rs leaves out.
UNPORTED_SETTERS = {
    'setErrStream', 'enableTraceTag', 'setResourceWeight', 'showTraceTags',
    'double', 'ManagedIn', 'ManagedErr', 'ManagedOut'
}


def _set_unported(option):
    """eikon: what `option`'s case of `set` calls that is not ported, if
    anything. Checks that the option is expert."""
    calls = list(option.predicates)
    if option.handler:
        calls.append(option.handler)
    elif not option.mode:
        calls.append(option.type)
    unported = [c for c in calls if c in UNPORTED_SETTERS]
    if unported and option.category != 'expert':
        die("option '{}' needs {}, which is not ported, but is {}".format(
            option, ', '.join(unported), option.category))
    return unported


def _option_lookup():
    """eikon: `auto it = NAME_TO_ENUM.find(name);` with its check."""
    return [
        'let it = match NAME_TO_ENUM.get(name) {',
        '  Some(it) => *it,',
        '  None => throw!(OptionException::new(format!("Unrecognized option key or setting: {name}"))),',
        '};',
    ]


def _rust_field(module, option, holder='options'):
    """eikon: `holder.module.name`: the holder is an accessor."""
    return '{}.{}().{}'.format(holder, module.id, rust_ident(option.name))


def generate_get_impl(modules):
    """Generates the implementation for options::get()."""
    res = _option_lookup()
    res.append('match it {')
    for module, option in all_options(modules, True):
        if not option.name or not option.long:
            continue
        field = _rust_field(module, option)
        ret = None
        if option.type == 'bool':
            ret = 'if {} {{ "true" }} else {{ "false" }}.to_string(),'.format(field)
        elif option.type == 'std::string':
            ret = '{}.clone(),'.format(field)
        elif is_numeric_cpp_type(option.type):
            ret = 'std_string::to_string({}),'.format(field)
        else:
            ret = '{{ let mut s = stringstream::new(); stream!(&mut s, &{}); s.str() }}'.format(field)
        res.append('  OptionEnum::{} => {}'.format(option.enum_name(), ret))
    res.append('  _ => {')
    res.append('    throw!(OptionException::new(format!("Ungettable option key or setting: {name}")));')
    res.append('  }')
    res.append('}')
    return '\n  '.join(res)


def _set_handlers(option):
    """Render handler call for options::set()."""
    if option.handler:
        return 'opts.handler().{}(name, optionarg)'.format(option.handler)
    elif option.mode:
        return 'stringTo{}(optionarg)'.format(option.type)
    return 'handlers::handleOption::<{}>(name, optionarg)'.format(
        rust_type(option.type))


def _set_predicates(module, option):
    """Render predicate calls for options::set()."""
    res = []
    if option.minimum:
        res.append(
            'OptionsHandler::checkMinimum(name, value, {});'
            .format(rust_bound(option.minimum, option.type)))
    if option.maximum:
        res.append(
            'OptionsHandler::checkMaximum(name, value, {});'
            .format(rust_bound(option.maximum, option.type)))
    res += [
        'opts.handler().{}(name, value);'.format(x) for x in option.predicates
    ]
    if module.id == 'printer':
        res.append('io_utils::setDefault{}(value);'.format(option.name_capitalized))

    return res


def generate_set_impl(modules):
    """Generates the implementation for options::set()."""
    res = _option_lookup()
    res.append('match it {')
    for module, option in all_options(modules, True):
        if not option.long:
            continue
        res.append('  OptionEnum::{} => {{'.format(option.enum_name()))
        unported = _set_unported(option)
        if unported:
            res.append('    // eikon: not ported ({}).'.format(', '.join(unported)))
            res.append('    Unreachable!("set {}: safe mode refuses to set this expert option");'
                       .format(option.long_name))
        else:
            res.append('    let value = {};'.format(_set_handlers(option)))
            for pred in _set_predicates(module, option):
                res.append('    {}'.format(pred))
            if option.name:
                res.append('    opts.write_{module}().{name} = value;'.format(
                    module=module.id, name=rust_ident(option.name)))
                res.append('    opts.write_{module}().{name}WasSetByUser = true;'.format(
                    module=module.id, name=option.name))
        res.append('  }')
    res.append('}')
    return '\n  '.join(res)


def rust_category(category):
    """`cpp_category`: the `Category` of an option."""
    assert category
    return f'Category::{category.upper()}'


def _rust_strings(strings):
    """eikon: a `Vec<String>` of `strings`."""
    return 'vec![{}]'.format(', '.join(
        '"{}".to_string()'.format(s) for s in strings))


def generate_getinfo_impl(modules):
    """Generates the implementation for options::getInfo()."""
    res = _option_lookup()
    res.append('match it {')
    for module, option in all_options(modules, True):
        if not option.long:
            continue
        constr = None
        fmt = {
            'name': option.long_name,
            'alias': _rust_strings(option.alias or []),
            'type': option.type,
            'no_support': _rust_strings(option.no_support or []),
            'category': rust_category(option.category)
        }
        if option.name:
            fmt['value'] = _rust_field(module, option, 'opts')
            fmt['setbyuser'] = 'opts.{}().{}WasSetByUser'.format(
                module.id, option.name)
        if not option.name:
            fmt['setbyuser'] = 'false'
            constr = 'ValueInfoVariant::VoidInfo(VoidInfo {{}})'
        elif option.type in ['bool', 'std::string']:
            fmt['default'] = rust_default(option)
            fmt['variant'] = 'ValueInfo_' + rust_type(option.type)
            if option.type == 'std::string':
                fmt['value'] += '.clone()'
            constr = 'ValueInfoVariant::{variant}(ValueInfo {{ defaultValue: {default}, currentValue: {value} }})'
        elif option.type == 'double' or is_numeric_cpp_type(option.type):
            fmt['default'] = rust_default(option)
            fmt['variant'] = 'NumberInfo_' + rust_type(option.type)
            fmt['minimum'] = 'Some({})'.format(
                rust_bound(option.minimum, option.type)) if option.minimum else 'None'
            fmt['maximum'] = 'Some({})'.format(
                rust_bound(option.maximum, option.type)) if option.maximum else 'None'
            constr = 'ValueInfoVariant::{variant}(NumberInfo {{ defaultValue: {default}, currentValue: {value}, minimum: {minimum}, maximum: {maximum} }})'
        elif option.mode:
            modes = { key: value[0]['name'] for key,value in option.mode.items() }
            fmt['modes'] = ', '.join(['"{}"'.format(s) for s in sorted(modes.values())])
            fmt['default'] = modes[option.default]
            constr = 'ValueInfoVariant::ModeInfo(ModeInfo::new("{default}", {value}, &[{modes}]))'
        else:
            constr = 'ValueInfoVariant::VoidInfo(VoidInfo {{}})'
        res.append("  OptionEnum::{} => OptionInfo {{".format(option.enum_name()))
        line = '    name: "{name}".to_string(), aliases: {alias}, noSupports: {no_support}, setByUser: {setbyuser}, category: {category}, valueInfo: ' + constr + ','
        res.append(line.format(**fmt))
        res.append('  },')
    res.append("}")
    return '\n  '.join(res)


################################################################################
# for options/<module>.h


def generate_module_includes(module):
    includes = set()
    for option in module.options:
        if option.name is None:
            continue
        includes.update([format_include(x) for x in option.includes])
    includes.discard(None)
    return '\n'.join(sorted(includes))


TPL_MODE_DECL = '''#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum {type} {{
  {values},
}}
impl {type} {{
  pub const __MAX_VALUE: {type} = {type}::{maxvalue};
}}
'''


def generate_module_mode_decl(module):
    """Generates the declarations of mode enums and utility functions."""
    res = []
    for option in module.options:
        if not option.mode:
            continue
        values = [rust_ident(v) for v in option.mode.keys()]
        res.append(
            TPL_MODE_DECL.format(type=option.type,
                                 values=wrap_line(', '.join(values), 2),
                                 maxvalue=values[-1]))
    return '\n'.join(res)


def generate_module_holder_decl(module):
    # Buckets to group fields by size to minimize padding
    size_8 = []  # double, int64_t, uint64_t
    size_4 = []  # enum
    size_1 = []  # bool and bool flags

    for option in module.options:
        if option.name is None:
            continue

        # Determine the field declaration
        # eikon: the default goes into `Default` (generate_module_holder_init).
        decl = 'pub {}: {},'.format(rust_ident(option.name),
                                    rust_type(option.type))

        flag_decl = 'pub {}WasSetByUser: bool,'.format(option.name)

        # Sort into buckets based on type
        if option.type in ['double', 'int64_t', 'uint64_t']:
            size_8.append(decl)
        elif option.type == 'bool':
            size_1.append(decl)
        else:
            # Assuming remaining types are user-defined enums (4 bytes)
            size_4.append(decl)
        size_1.append(flag_decl)

    # Combine buckets from largest alignment to smallest
    all_fields = size_8 + size_4 + size_1
    return '\n  '.join(all_fields)


def generate_module_holder_init(module):
    """eikon: the default member initializers of generate_module_holder_decl,
    which Rust has not, as the fields of `Default::default()`, in the same
    order."""
    size_8 = []
    size_4 = []
    size_1 = []

    for option in module.options:
        if option.name is None:
            continue

        init = '{}: {},'.format(rust_ident(option.name), rust_default(option))

        flag_init = '{}WasSetByUser: false,'.format(option.name)

        if option.type in ['double', 'int64_t', 'uint64_t']:
            size_8.append(init)
        elif option.type == 'bool':
            size_1.append(init)
        else:
            size_4.append(init)
        size_1.append(flag_init)

    all_fields = size_8 + size_4 + size_1
    return '\n      '.join(all_fields)


def generate_module_long_name_decl(module):
    res = []
    for option in module.options:
        if option.name is None:
            continue
        if option.long_name:
            res.append('pub const {}: &str = "{}";'.format(
                       rust_ident(option.name), option.long_name))
    return '\n    '.join(res)

################################################################################
# for options/<module>.cpp

TPL_MODE_STREAM_OPERATOR = '''impl fmt::Display for {type} {{
  fn fmt(&self, os: &mut fmt::Formatter<'_>) -> fmt::Result {{
    match self {{
      {cases}
    }}
  }}
}}'''

TPL_MODE_TO_STRING = '''pub fn stringTo{type}(optarg: &str) -> {type} {{
  {cases}
  else if optarg == "help" {{
    eprint!("{{}}", {help});
    std::process::exit(1);
  }}
  throw!(OptionException::new(format!(
    "unknown option for --{long}: `{{}}'.  Try --{long}=help.",
    optarg
  )))
}}'''


def _module_mode_help(option):
    """Format help message for mode options."""
    assert option.help_mode
    assert option.mode

    text = ['']
    text.append('  ' + wrap_line(option.help_mode, 2, break_on_hyphens=False))
    text.append('Available {}s for --{} are:'.format(option.long_opt.lower(),
                                                     option.long_name))

    for value, attrib in option.mode.items():
        assert len(attrib) == 1
        attrib = attrib[0]
        if 'help' not in attrib:
            continue
        if value == option.default and attrib['name'] != "default":
            text.append('+ {} (default)'.format(attrib['name']))
        else:
            text.append('+ {}'.format(attrib['name']))
        text.append('  '
                    + wrap_line(attrib['help'], 2, break_on_hyphens=False))
    text.append('')
    return rust_raw_str('\n'.join(text))


def generate_module_mode_impl(module):
    """Generates the declarations of mode enums and utility functions."""
    res = []
    for option in module.options:
        if not option.mode:
            continue
        cases = [
            '{type}::{enum} => os.write_str("{name}"),'.format(
                type=option.type, enum=rust_ident(enum), name=info[0]['name'])
            for enum, info in option.mode.items()
        ]
        res.append(
            TPL_MODE_STREAM_OPERATOR.format(type=option.type,
                                            cases='\n      '.join(cases)))

        # Generate str-to-enum handler
        names = set()
        cases = []
        for value, attrib in option.mode.items():
            assert len(attrib) == 1
            name = attrib[0]['name']
            if name in names:
                die("multiple modes with the name '{}' for option '{}'".format(
                    name, option.long))
            else:
                names.add(name)

            cases.append(
                'if optarg == "{name}" {{\n    return {type}::{enum};\n  }}'.format(
                    name=name, type=option.type, enum=rust_ident(value)))
        assert option.long
        assert cases
        res.append(
            TPL_MODE_TO_STRING.format(type=option.type,
                                      cases=' else '.join(cases),
                                      help=_module_mode_help(option),
                                      long=option.long_name))
    return '\n'.join(res)


################################################################################
# for main/options.cpp


def _add_cmdoption(option, name, opts, next_id):
    fmt = {
        'name': name,
        'arg': 'no' if option.type == 'bool' else 'required',
        'next_id': next_id
    }
    opts.append(
        'option {{ name: "{name}", has_arg: {arg}_argument, val: {next_id} }},'.format(**fmt))


def generate_parsing(modules):
    """Generates the implementation for main::parseInternal() and matching
    options definitions suitable for getopt_long(). Returns a tuple with:
    - short options description (passed as third argument to getopt_long)
    - long options description (passed as fourth argument to getopt_long)
    - handler code that turns getopt_long return value to a setOption call

    eikon: the handler code is the arms of a `match` on the value, an i32,
    each preceded by comments naming the options it handles, as cvc5's
    `case` labels do; a short option's value is its character's code."""
    short = ""
    opts = []
    code = []
    next_id = 256
    for _, option in all_options(modules, False):
        needs_impl = False
        labels = []
        values = []
        if option.short:  # short option
            needs_impl = True
            labels.append('// -{}'.format(option.short))
            values.append(str(ord(option.short)))
            short += option.short
            if option.type != 'bool':
                short += ':'
        if option.long:  # long option
            needs_impl = True
            _add_cmdoption(option, option.long_name, opts, next_id)
            labels.append('// --{}'.format(option.long_name))
            values.append(str(next_id))
            next_id += 1
        if option.alias:  # long option aliases
            needs_impl = True
            for alias in option.alias:
                _add_cmdoption(option, alias, opts, next_id)
                labels.append('// --{}'.format(alias))
                values.append(str(next_id))
                next_id += 1

        if needs_impl:
            # there is some way to call it, add call to solver.setOption()
            code.extend(labels)
            if option.type == 'bool':
                code.append('{} => solver.setOption("{}", "true"),'.format(
                    ' | '.join(values), option.long_name))
            else:
                code.append('{} => solver.setOption("{}", &optionarg),'.format(
                    ' | '.join(values), option.long_name))

        if option.alternate:
            assert option.type == 'bool'
            # bool option that wants a --no-*
            needs_impl = False
            labels = []
            values = []
            if option.long:  # long option
                needs_impl = True
                _add_cmdoption(option, 'no-' + option.long_name, opts, next_id)
                labels.append('// --no-{}'.format(option.long_name))
                values.append(str(next_id))
                next_id += 1
            if option.alias:  # long option aliases
                needs_impl = True
                for alias in option.alias:
                    _add_cmdoption(option, 'no-' + alias, opts, next_id)
                    labels.append('// --no-{}'.format(alias))
                    values.append(str(next_id))
                    next_id += 1
            code.extend(labels)
            code.append('{} => solver.setOption("{}", "false"),'.format(
                ' | '.join(values), option.long_name))

    return short, '\n    '.join(opts), '\n            '.join(code)


def _cli_help_format_options(option):
    """
    Format short and long options for the cmdline documentation
    (--long | --alias | -short).
    """
    opts = []
    if option.long:
        if option.long_opt:
            opts.append('--{}={}'.format(option.long_name, option.long_opt))
        else:
            opts.append('--{}'.format(option.long_name))

    if option.alias:
        if option.long_opt:
            opts.extend(
                ['--{}={}'.format(a, option.long_opt) for a in option.alias])
        else:
            opts.extend(['--{}'.format(a) for a in option.alias])

    if option.short:
        if option.long_opt:
            opts.append('-{} {}'.format(option.short, option.long_opt))
        else:
            opts.append('-{}'.format(option.short))

    return ' | '.join(opts)


def _cli_help_wrap(help_msg, opts):
    """Format cmdline documentation (--help) to be 80 chars wide."""
    width_opt = 25
    text = textwrap.wrap(help_msg, 80 - width_opt, break_on_hyphens=False)
    if len(opts) > width_opt - 3:
        lines = ['  {}'.format(opts), ' ' * width_opt + text[0]]
    else:
        lines = ['  {}{}'.format(opts.ljust(width_opt - 2), text[0])]
    lines.extend([' ' * width_opt + l for l in text[1:]])
    return lines


def generate_cli_help(modules):
    """Generate the output for --help.

    eikon: each part is a Rust raw string literal, for C++'s
    R"FOOBAR(...)FOOBAR" around the template's placeholder."""
    common = []
    regular = []
    others = []
    for module in modules:
        if not module.options:
            continue
        others.append('')
        others.append('From the {} module:'.format(module.name))
        for option in module.options:
            if option.category == 'undocumented':
                continue
            msg = option.help
            if option.category == 'expert':
                msg += ' (EXPERTS only)'
            opts = _cli_help_format_options(option)
            if opts:
                if option.alternate:
                    msg += ' [*]'
                res = _cli_help_wrap(msg, opts)

                if option.category == 'common':
                    common.extend(res)
                else:
                    others.extend(res)
                    if option.category == 'regular':
                        regular.extend(res)
    return (rust_raw_str('\n'.join(common)), rust_raw_str('\n'.join(others)),
            rust_raw_str('\n'.join(regular)))


################################################################################
# for io_utils.h and io_utils.cpp


def __get_printer_options(modules):
    for mod, opt in all_options(modules):
        if mod.id == 'printer':
            yield opt


def _rust_printer_option(option):
    """eikon: the fields of `option` that the io_utils templates use, in
    Rust."""
    o = Option.__new__(Option)
    o.__dict__ = dict(option.__dict__, type=rust_type(option.type),
                      fqdefault=rust_default(option))
    return o


def generate_ioimpls(modules):
    return concat_format(
        '''
static s_ios{name_capitalized}: LazyLock<i32> = LazyLock::new(xalloc);
thread_local! {{ static s_{name}Default: Cell<{type}> = const {{ Cell::new({fqdefault}) }}; }}
pub fn setDefault{name_capitalized}(value: {type}) {{ s_{name}Default.with(|d| d.set(value)); }}
pub fn apply{name_capitalized}(ios: &mut dyn ostream, value: {type}) {{ setData(ios, *s_ios{name_capitalized}, value); }}
pub fn get{name_capitalized}(ios: &mut dyn ostream) -> {type} {{ getData(ios, *s_ios{name_capitalized}, s_{name}Default.with(Cell::get)) }}
''', [_rust_printer_option(o) for o in __get_printer_options(modules)])


def generate_ioscope_members(modules):
    return concat_format('  d_{name}: {type},',
                         [_rust_printer_option(o) for o in __get_printer_options(modules)])


def generate_ioscope_memberinit(modules):
    """eikon: each member's initializer as a `let`, before the struct is
    made, since it reads the stream that the struct then holds."""
    return concat_format('let d_{name} = get{name_capitalized}(&mut *ios);',
                         __get_printer_options(modules))


def generate_ioscope_fields(modules):
    """eikon: the members, initialized by the `let`s above."""
    return concat_format('d_{name},', __get_printer_options(modules))


def generate_ioscope_restore(modules):
    return concat_format('apply{name_capitalized}(&mut *self.d_ios, self.d_{name});',
                         __get_printer_options(modules))


def generate_io_data_impls(modules):
    """eikon: `IosData` for each mode of the printer's options, whose values
    are numbered in order from 0."""
    res = []
    for option in __get_printer_options(modules):
        if not option.mode:
            continue
        values = [rust_ident(v) for v in option.mode.keys()]
        arms = '\n'.join('            {} => {}::{},'.format(i, option.type, v)
                         for i, v in enumerate(values[:-1]))
        res.append('''impl IosData for {type} {{
    fn to_long(self) -> i64 {{
        self as i64
    }}
    fn from_long(l: i64) -> Self {{
        match l {{
{arms}
            _ => {type}::{last},
        }}
    }}
}}
'''.format(type=option.type, arms=arms, last=values[-1]))
    return '\n'.join(res)


################################################################################
# main code generation for individual modules


def codegen_module(module, dst_dir, tpls):
    """Generate code for one option module."""
    data = {
        'id_cap': module.id_cap,
        'id': module.id,
        # module header
        'includes': generate_module_includes(module),
        'modes_decl': generate_module_mode_decl(module),
        'holder_decl': generate_module_holder_decl(module),
        # eikon
        'holder_init': generate_module_holder_init(module),
        'long_name_decl': generate_module_long_name_decl(module),
        # module source
        'header': module.header,
        'modes_impl': generate_module_mode_impl(module),
    }
    for tpl in tpls:
        filename = tpl['output'].replace('module', module.filename)
        write_file(dst_dir, filename, tpl['content'].format(**data))


################################################################################
# main code generation


def codegen_all_modules(modules, src_dir, build_dir, dst_dir, tpls):
    """Generate code for all option modules."""
    short, cmdline_opts, parseinternal = generate_parsing(modules)
    help_common, help_others, help_regular = generate_cli_help(modules)

    data = {
        # options/io_utils.h
        'ioscope_members': generate_ioscope_members(modules),
        # options/io_utils.cpp
        'ioimpls': generate_ioimpls(modules),
        'ioscope_memberinit': generate_ioscope_memberinit(modules),
        'ioscope_restore': generate_ioscope_restore(modules),
        # eikon
        'ioscope_fields': generate_ioscope_fields(modules),
        'io_data_impls': generate_io_data_impls(modules),
        # options/options.h
        'holder_mem_decls': generate_holder_mem_decls(modules),
        'holder_ref_decls': generate_holder_ref_decls(modules),
        # options/options.cpp
        'holder_mem_inits': generate_holder_mem_inits(modules),
        'write_functions': generate_write_functions(modules),
        'holder_mem_copy': generate_holder_mem_copy(modules),
        # options/options_public.cpp
        'getnames_impl': generate_getnames_impl(modules),
        'option_enum_and_table': generate_option_enum_and_table(modules),
        'get_impl': generate_get_impl(modules),
        'set_impl': generate_set_impl(modules),
        'getinfo_impl': generate_getinfo_impl(modules),
        # main/options.cpp
        'help_common': help_common,
        'help_others': help_others,
        'help_regular': help_regular,
        'cmdoptions_long': cmdline_opts,
        'cmdoptions_short': short,
        'parseinternal_impl': parseinternal,
    }
    for tpl in tpls:
        write_file(dst_dir, tpl['output'], tpl['content'].format(**data))


################################################################################
# sanity checking


class Checker:
    """Performs a variety of sanity checks on options and option modules, and
    constructs `Module` and `Option` from dictionaries."""
    def __init__(self):
        self.__filename = None
        self.__long_cache = {}

    def perr(self, msg, *args, **kwargs):
        """Print an error and die."""
        if 'option' in kwargs:
            msg = "option '{}' {}".format(kwargs['option'], msg)
        msg = 'parse error in {}: {}'.format(self.__filename, msg)
        die(msg.format(*args, **kwargs))

    def __check_module_attribs(self, req, valid, module):
        """Check the attributes of an option module."""
        for k in req:
            if k not in module:
                self.perr("required module attribute '{}' not specified", k)
        for k in module:
            if k not in valid:
                self.perr("invalid module attribute '{}' specified", k)

    def __check_option_attribs(self, req, valid, option):
        """Check the attributes of an option."""
        if 'name' in option:
            name = option['name']
        else:
            name = option.get('long', '--')
        for k in req:
            if k not in option:
                self.perr(
                    "required option attribute '{}' not specified for '{}'", k,
                    name)
        for k in option:
            if k not in valid:
                self.perr("invalid option attribute '{}' specified for '{}'",
                          k, name)

    def __check_option_long(self, option, long):
        """Check a long argument of an option (name and uniqueness)."""
        if long.startswith('--'):
            self.perr("remove '--' prefix from '{}'", long, option=option)
        r = r'^[0-9a-zA-Z\-]+$'
        if not re.match(r, long):
            self.perr("long '{}' does not match '{}'", long, r, option=option)
        if long in self.__long_cache:
            file = self.__long_cache[long]
            self.perr("long '{}' was already defined in '{}'",
                      long,
                      file,
                      option=option)
        self.__long_cache[long] = self.__filename

    def check_module(self, module, filename):
        """Check the given module and return a `Module` object."""
        self.__filename = os.path.basename(filename)
        self.__check_module_attribs(MODULE_ATTR_REQ, MODULE_ATTR_ALL, module)
        return Module(module, filename)

    def check_option(self, option):
        """Check the option module and return an `Option` object."""
        self.__check_option_attribs(OPTION_ATTR_REQ, OPTION_ATTR_ALL, option)
        o = Option(option)
        if o.category not in CATEGORY_VALUES:
            self.perr("has invalid category '{}'", o.category, option=o)
        if o.mode and not o.help_mode:
            self.perr('defines modes but no help_mode', option=o)
        if o.mode and not o.default:
            self.perr('mode option has no default', option=o)
        if o.mode and o.default and o.default not in o.mode.keys():
            self.perr("invalid default value '{}'", o.default, option=o)
        if o.short and not o.long:
            self.perr("has short '{}' but no long", o.short, option=o)
        if o.category != 'undocumented' and not o.help:
            self.perr("of type '{}' has no help text", o.category, option=o)
        if o.alias and not o.long:
            self.perr('has aliases but no long', option=o)
        if o.alternate and o.type != 'bool':
            self.perr('is alternate but not bool', option=o)
        if o.name and o.default is None:
            self.perr('has no default', option=o)
        if o.long:
            self.__check_option_long(o, o.long_name)
            if o.alternate:
                self.__check_option_long(o, 'no-' + o.long_name)
            if o.type == 'bool' and '=' in o.long:
                self.perr('bool options must not have an argument description', option=o)
            if o.type != 'bool' and not '=' in o.long:
                self.perr("needs argument description ('{}=...')",
                          o.long,
                          option=o)
            if o.alias:
                for alias in o.alias:
                    self.__check_option_long(o, alias)
                    if o.alternate:
                        self.__check_option_long(o, 'no-' + alias)
        if o.no_support:
            if o.category != "regular":
                self.perr("has a no_support field but is not a regular option", option=o)
            for ns in o.no_support:
                if ns not in NO_SUPPORT_VALUES:
                    self.perr("has invalid no_support field '{}'", ns, option=o)
        return o


################################################################################
# main entrypoint


def usage():
    """Print the command-line usage"""
    print('mkoptions.py <src> <build> <dst> <toml>+')
    print('')
    print('  <src>     base source directory of all toml files')
    print('  <build>   build directory to write the generated sphinx docs')
    print('  <dst>     base destination directory for all generated files')
    print('  <toml>+   one or more *_options.toml files')
    print('')


def mkoptions_main():
    if len(sys.argv) < 5:
        usage()
        die('missing arguments')

    # Load command line arguments
    _, src_dir, build_dir, dst_dir, *filenames = sys.argv

    # Check if given directories exist.
    for d in [src_dir, dst_dir]:
        if not os.path.isdir(d):
            usage()
            die("'{}' is not a directory".format(d))

    # Check if given configuration files exist.
    for file in filenames:
        if not os.path.exists(file):
            die("configuration file '{}' does not exist".format(file))

    module_tpls = [
        {'input': 'options/module_template.rs'},
    ]
    global_tpls = [
        {'input': 'options/io_utils_template.rs'},
        {'input': 'options/options_template.rs'},
        {'input': 'options/options_public_template.rs'},
        {'input': 'main/options_template.rs'},
    ]

    # Load all template files
    for tpl in module_tpls + global_tpls:
        tpl['output'] = tpl['input'].replace('_template', '')
        tpl['content'] = read_tpl(src_dir, tpl['input'])

    # Parse and check toml files
    checker = Checker()
    modules = []
    for filename in filenames:
        with open(filename, "rb") as f:
            data = tomllib.load(f)
        module = checker.check_module(data, filename)
        if 'option' in data:
            module.options = sorted(
                [checker.check_option(a) for a in data['option']])
        modules.append(module)

    # Generate code
    for module in modules:
        codegen_module(module, dst_dir, module_tpls)
    codegen_all_modules(modules, src_dir, build_dir, dst_dir, global_tpls)

    # Generate output file to signal cmake when this script was run last
    open(os.path.join(dst_dir, 'options/options.stamp'), 'w').write('')


if __name__ == "__main__":
    mkoptions_main()
