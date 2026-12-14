###############################################################################
# This file is part of the cvc5 project.
#
# Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
# in the top-level source directory and their institutional affiliations.
# All rights reserved.  See the file COPYING in the top-level source
# directory for licensing information.
# #############################################################################
#
# The DSL rewrite rule compiler
#
# eikon: port of src/rewriter/mkrewrites.py. It reads the same RARE files
# and fills Rust templates (theory_rewrites_template.rs,
# rewrites_template.rs, include/cvc5/cvc5_proof_rule.rs and
# src/api/cpp/cvc5_proof_rule_template.rs), so the code it emits is Rust.
# Without the operators and sorts that only the expert RARE files of what
# safe mode excludes use (node.py). It writes every file under the binary
# directory (cvc5 writes rewrites.cpp and the files of the RARE files
# to the current directory, which is build/src/rewriter), and does not
# format what it writes (cvc5 runs clang-format).
##

import argparse
import logging
import os
import sys
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path
from rw_parser import Parser
from node import *
from util import *


def gen_kind(op):
    return op.kind

def gen_mk_skolem(name, sort):
    sort_code = None
    if sort.base == BaseSort.Bool:
        sort_code = 'nm.booleanType()'
    elif sort.base == BaseSort.Int:
        sort_code = 'nm.integerType()'
    elif sort.base == BaseSort.Real:
        sort_code = 'nm.realType()'
    elif sort.base == BaseSort.String:
        sort_code = 'nm.stringType()'
    elif sort.base == BaseSort.RegLan:
        sort_code = 'nm.regExpType()'
    elif sort.base == BaseSort.String:
        sort_code = 'nm.stringType()'
    elif sort.base == BaseSort.AbsArray:
        sort_code = 'nm.mkAbstractType(Kind::ARRAY_TYPE)'
    elif sort.base == BaseSort.AbsBitVec:
        sort_code = 'nm.mkAbstractType(Kind::BITVECTOR_TYPE)'
    elif sort.base == BaseSort.AbsSeq:
        sort_code = 'nm.mkAbstractType(Kind::SEQUENCE_TYPE)'
    elif sort.base == BaseSort.AbsSet:
        sort_code = 'nm.mkAbstractType(Kind::SET_TYPE)'
    elif sort.base == BaseSort.AbsAbs:
        sort_code = 'nm.mkAbstractType(Kind::ABSTRACT_TYPE)'
    elif sort.base == BaseSort.BitVec:
        assert len(sort.children) == 1, \
            "BitVec parser generated an incorrect number of children"
        sort_code = f'nm.mkBitVectorType({sort.children[0]})'
    else:
        die(f'Cannot generate code for {sort}')
    res = f'let {name} = NodeManager::mkBoundVar("{name}", &{sort_code});'
    if sort.is_list:
        res += f'markListVar(&TNode::from(&{name}));'
    return res


def gen_mk_const(expr):
    if isinstance(expr, CBool):
        return 'true' if expr.val else 'false'
    elif isinstance(expr, CString):
        return f'String::new_str("{expr.val}", None)'
    elif isinstance(expr, CInt):
        return f'Rational::new_str("{expr.val}", None)'
    elif isinstance(expr, CRational):
        return f'Rational::new_str("{expr.val}", None)'
    elif isinstance(expr, App):
        args = [gen_mk_const(child) for child in expr.children]
        if expr.op == Op.NEG:
            return f'-({args[0]})'
    die(f'Cannot generate constant for {expr}')


def gen_mk_node(defns, expr):
    if defns is not None and expr in defns:
        return defns[expr]
    elif expr.sort and expr.sort.is_const:
        if isinstance(expr, CInt):
          return f'nm.mkConstInt(&{gen_mk_const(expr)})'
        elif isinstance(expr, CRational):
          return f'nm.mkConstReal(&{gen_mk_const(expr)})'
        elif isinstance(expr, App) and expr.op == Op.NEG:
          if isinstance(expr.children[0], CInt):
            return f'nm.mkConstInt(&{gen_mk_const(expr)})'
          else:
            return f'nm.mkConstReal(&{gen_mk_const(expr)})'
        else:
          return f'nm.mkConst(&{gen_mk_const(expr)})'
    elif isinstance(expr, Var):
        return expr.name
    elif isinstance(expr, App):
        args = ",".join(gen_mk_child(defns, child) for child in expr.children)
        if expr.op in {Op.EXTRACT, Op.REPEAT, Op.ZERO_EXTEND,  Op.SIGN_EXTEND,
                       Op.ROTATE_LEFT, Op.ROTATE_RIGHT, Op.INT_TO_BV,
                       Op.REGEXP_LOOP, Op.REGEXP_REPEAT, Op.DIVISIBLE}:
          args = f'nm.mkConst(&GenericOp::new(Kind::{gen_kind(expr.op)})),' + args
          return f'nm.mkNode(Kind::APPLY_INDEXED_SYMBOLIC, &[ {args} ])'
        if len(expr.children) == 1:
          return f'nm.mkNode(Kind::{gen_kind(expr.op)}, {gen_mk_arg(defns, expr.children[0])})'
        elif args:
          return f'nm.mkNode(Kind::{gen_kind(expr.op)}, &[ {args} ])'
        else:
          return f'nm.mkNode(Kind::{gen_kind(expr.op)}, ())'
    else:
        die(f'Cannot generate code for {expr}')


# eikon: the children of a node are an array of nodes, so a child that is a
# name (a variable or a definition) is cloned.
def gen_mk_child(defns, expr):
    code = gen_mk_node(defns, expr)
    if is_name(defns, expr):
        return f'{code}.clone()'
    return code


# eikon: the only child of a node is passed alone, by reference if it is a
# name.
def gen_mk_arg(defns, expr):
    code = gen_mk_node(defns, expr)
    if is_name(defns, expr):
        return f'&{code}'
    return code


def is_name(defns, expr):
    return (defns is not None and expr in defns) or isinstance(expr, Var)


def gen_rewrite_db_rule(defns, rule, flag_expert):
    if len(rule.bvars) == 1:
        fvs_list = f'std::slice::from_ref(&{next(iter(rule.bvars)).name})'
    else:
        fvs_list = '&[ ' + ', '.join(f'{bvar.name}.clone()' for bvar in rule.bvars) + ' ]'

    if rule.rhs_context:
        assert rule.is_fixed_point
        fixed_point_arg = gen_mk_child(defns, rule.rhs_context)
    else:
        assert not rule.is_fixed_point
        fixed_point_arg = 'Node::null()'
    level = "Level::" + ("EXPERT" if flag_expert else "NORMAL")
    return f'{{' \
           f'let lhs = {gen_mk_child(defns, rule.lhs)};' \
           f'let rhs = {gen_mk_child(defns, rule.rhs)};' \
           f'let cond = {gen_mk_child(defns, rule.cond)};' \
           f'let fix_point = {fixed_point_arg};' \
           f'db.addRule(ProofRewriteRule::{rule.get_enum()}, {fvs_list}, ' \
           f'lhs, rhs, cond, fix_point, {level});' \
           f'}}'


class Rewrites:
    def __init__(self, filename, decls, rules):
        self.filename = filename
        self.decls = decls
        self.rules = rules


def type_check(expr) -> bool:
    """
    Returns true if a const subexpression exists
    """
    hasConst = any([type_check(child) for child in expr.children])

    if isinstance(expr, CBool):
        expr.sort = Sort(BaseSort.Bool, is_const=True)
        hasConst = True
    elif isinstance(expr, CString):
        expr.sort = Sort(BaseSort.String, is_const=True)
        hasConst = True
    elif isinstance(expr, CInt):
        expr.sort = Sort(BaseSort.Int, is_const=True)
        hasConst = True
    elif isinstance(expr, CRational):
        expr.sort = Sort(BaseSort.Real, is_const=True)
        hasConst = True
    elif isinstance(expr, App):
        sort = None
        if expr.op == Op.NEG:
            sort = Sort(BaseSort.Int)
        elif expr.op == Op.STRING_LENGTH:
            sort = Sort(BaseSort.Int)
        if sort:
            sort.is_const = all(child.sort and child.sort.is_const
                                for child in expr.children)
            expr.sort = sort
            hasConst = sort.is_const

    return hasConst


def validate_rule(rule):
    # Check that all variables are matched with the left-hand side of the rule
    used_vars = set()
    to_visit = [rule.lhs]
    while to_visit:
        curr = to_visit.pop()
        if isinstance(curr, Var):
            used_vars.add(curr)
        to_visit.extend(curr.children)

    # Check that list variables are always used within the same operators
    var_to_op = dict()
    to_visit = [rule.cond, rule.lhs, rule.rhs]
    while to_visit:
        curr = to_visit.pop()
        if isinstance(curr, App):
            for child in curr.children:
                if isinstance(child, Var) and child.sort.is_list:
                    if child in var_to_op and curr.op != var_to_op[child]:
                        die(f'List variable {child.name} cannot be used in '
                            f'{curr.op} and {var_to_op[child]} simultaneously')
                    var_to_op[child] = curr.op
        elif isinstance(curr, str):
            print(f"Unparsed string detected {curr}")
        to_visit.extend(curr.children)

    # Perform type checking
    lhsHasConst = type_check(rule.lhs)
    if os.getenv('CVC5_RARE_CHECK_CONST', None) is not None and lhsHasConst:
        print(f"Warning: Rule {rule.name} has constants in its match",
              file=sys.stderr)
    type_check(rule.rhs)
    type_check(rule.cond)


def preprocess_rule(rule, decls):
    if not rule.rhs_context:
        return

    # Resolve placeholders
    bvar = Var(fresh_name('t'), Sort(BaseSort.AbsAbs, []))
    decls.append(bvar)
    result = dict()
    to_visit = [rule.rhs_context]
    while to_visit:
        curr = to_visit.pop()

        if isinstance(curr, App) and curr in result:
            if result[curr]:
                continue

            new_args = []
            for child in curr.children:
                new_args.append(result[child])

            result[curr] = App(curr.op, new_args)
            continue

        if isinstance(curr, Placeholder):
            result[curr] = bvar
        elif isinstance(curr, App):
            to_visit.append(curr)
            result[curr] = None
        else:
            result[curr] = curr

        to_visit.extend(curr.children)

    rule.rhs_context = App(Op.LAMBDA, [App(Op.BOUND_VARS, [bvar]),
                                       result[rule.rhs_context]])
    type_check(rule.rhs_context)

@dataclass
class RewriteDb:
    name: str
    filename: str
    ids: list
    printer_code: list

    @property
    def function_name(self):
        return f"addRewrites_{self.name}"


def gen_individual_rewrite_db(rewrites_file: Path, template, flag_expert,
                              bin_rewriter_dir):
    """
    Create rewrite rules from one file only.
    """
    block_tpl = '''
        {{
            // from {filename}
            {block_code}
        }}
    '''
    # calculate the output file name
    output_name = f"{rewrites_file.parent.name}-{rewrites_file.name}"
    assert output_name.replace('-', '_').isidentifier(), f"{output_name} must be an identifier"
    output_file = f"rewrites-{output_name}.rs"

    parser = Parser()
    with open(rewrites_file, 'r') as f:
        rules = parser.parse_rules(f.read())
    symbols = parser.get_symbols()

    decls = []
    for rule in rules:
        decls.extend(rule.bvars)
        validate_rule(rule)
        preprocess_rule(rule, decls)

    rewrites = Rewrites(rewrites_file, decls, rules)

    defns = {}
    expr_counts = defaultdict(lambda: 0)
    to_visit = [
        expr for rule in rewrites.rules
        for expr in [rule.cond, rule.lhs, rule.rhs, rule.rhs_context]
    ]
    while to_visit:
        curr = to_visit.pop()

        if not curr or isinstance(curr, Var):
            # Don't generate definitions for variables
            continue

        if expr_counts[curr] == 0:
            expr_counts[curr] = 1
            to_visit.extend(curr.children)
        elif curr not in defns:
            defns[curr] = fresh_name('e')

    decls_code = []
    for decl in decls:
        decls_code.append(gen_mk_skolem(decl.name, decl.sort))

    defns_code = []
    for expr, name in defns.items():
        defns_code.append(f'let {name} = {gen_mk_node(None, expr)};')

    ids = []
    printer_code = []
    rules_code = []

    block = []
    for rule in rewrites.rules:
        block.append(gen_rewrite_db_rule(defns, rule, flag_expert))

        enum = rule.get_enum()
        ids.append(enum)
        printer_code.append(
            f'Self::{enum} => "{rule.name}",')

    rules_code.append(
        block_tpl.format(filename=output_file,
                         block_code='\n'.join(block)))

    db = RewriteDb(
        name=output_name.replace('-', '_'),
        filename=output_file,
        ids=ids,
        printer_code=printer_code,
    )
    with open(os.path.join(bin_rewriter_dir, output_file), 'w') as f:
        f.write(
            template.format(rewrite_name=db.function_name,
                            decls='\n'.join(decls_code),
                            defns='\n'.join(defns_code),
                            rules='\n'.join(rules_code)))
    return db

def gen_rewrite_db(args):
    block_tpl = '''
        {{
            // from {filename}
            {block_code}
        }}
    '''
    rewriter_dir = os.path.join(args.src_dir, 'src', 'rewriter')
    src_include_dir = os.path.join(args.src_dir, 'include', 'cvc5')
    src_api_dir = os.path.join(args.src_dir, 'src', 'api', 'cpp')
    bin_include_dir = os.path.join(args.bin_dir, 'include', 'cvc5')
    bin_api_dir = os.path.join(args.bin_dir, 'src', 'api', 'cpp')
    bin_rewriter_dir = os.path.join(args.bin_dir, 'src', 'rewriter')
    decls = []
    rewrites = []
    individual_rewrites_cpp = read_tpl(rewriter_dir, 'theory_rewrites_template.rs')

    printer_code = []
    ids = []
    printer_code = []

    decl_individual_rewrites = []
    call_individual_rewrites = []
    os.makedirs(bin_rewriter_dir, exist_ok=True)
    rewrites_files = [(False, f) for f in args.rewrites_files] + [(True, f) for f in args.rewrites_files_expert]
    for flag_expert, rewrites_file in rewrites_files:
        db = gen_individual_rewrite_db(Path(rewrites_file), individual_rewrites_cpp, flag_expert,
                                       bin_rewriter_dir)
        ids += db.ids
        printer_code += db.printer_code
        module = db.filename[:-len('.rs')].replace('-', '_')
        decl_individual_rewrites.append(
            f'mod {module} {{\n'
            f'    include!(concat!(env!("OUT_DIR"), "/src/rewriter/{db.filename}"));\n'
            f'}}\n'
            f'use {module}::{db.function_name};')
        call_individual_rewrites.append(f"    {db.function_name}(nm, db);")

    def doc(rule: str):
        rule = rule.lower().replace('_', '-')
        return f'    /// Auto-generated from RARE rule {rule}'

    cvc5_proof_rule_h = read_tpl_enclosed(src_include_dir, 'cvc5_proof_rule.rs')
    os.makedirs(bin_include_dir, exist_ok=True)
    with open(os.path.join(bin_include_dir, 'cvc5_proof_rule.rs'), 'w') as f:
        f.write(cvc5_proof_rule_h.format(
            rules='\n'.join([f'{doc(id)}\n    {id},' for id in ids]),
            rules_all='\n'.join([f'        Self::{id},' for id in ids])))

    cvc5_proof_rule_cpp = read_tpl(src_api_dir, 'cvc5_proof_rule_template.rs')
    os.makedirs(bin_api_dir, exist_ok=True)
    with open(os.path.join(bin_api_dir, 'cvc5_proof_rule.rs'), 'w') as f:
        f.write(cvc5_proof_rule_cpp.format(
            printer='\n'.join(printer_code)))

    rewrites_cpp = read_tpl(rewriter_dir, 'rewrites_template.rs')
    with open(os.path.join(bin_rewriter_dir, 'rewrites.rs'), 'w') as f:
        f.write(
            rewrites_cpp.format(decl_individual_rewrites='\n'.join(decl_individual_rewrites),
                                call_individual_rewrites='\n'.join(call_individual_rewrites)))


def main():
    parser = argparse.ArgumentParser(description="Compile rewrite rules.")
    subparsers = parser.add_subparsers()

    parser_compile = subparsers.add_parser("rewrite-db")
    parser_compile.add_argument("--src_dir", help="Source directory")
    parser_compile.add_argument("--bin_dir", help="Binary directory")
    parser_compile.add_argument("--rewrites_files",
                                nargs='+',
                                type=str,
                                help="Rule files")
    parser_compile.add_argument("--rewrites_files_expert",
                                nargs='+',
                                type=str,
                                help="Rule files")
    parser_compile.set_defaults(func=gen_rewrite_db)

    args = parser.parse_args()
    args.func(args)


if __name__ == "__main__":
    main()
