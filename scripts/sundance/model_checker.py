#!/usr/bin/env python3
"""Zero-trust pure-Python SMT-LIB 2.6 parser, AST normalizer, and model evaluator.

Supports Bool, exact arbitrary-width BitVec (all 47 SMT-LIB 2.6/2.7 operators),
arbitrary-precision Int and Fraction (Boute Euclidean div/mod, divisible,
to_real, to_int, is_int, abs), finite uninterpreted functions, algebraic
datatypes (declare-datatype, declare-datatypes, par, constructors, selectors,
testers, match), persistent Arrays (select, store, as-const), bounded
quantifiers (forall, exists), let/define-fun/define-sort, and incremental
push/pop/reset/reset-assertions.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass, field
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import struct
import sys
from typing import Any, Callable, Sequence


class Smt2SyntaxError(ValueError):
    """Syntax or lexical error in SMT-LIB2 input or model."""


class Smt2EvalError(ValueError):
    """Type or evaluation error when checking a model against assertions."""


@dataclass(frozen=True)
class StrLit:
    """SMT-LIB2 string literal token."""

    text: str


@dataclass(frozen=True)
class Keyword:
    """SMT-LIB2 `:keyword` token."""

    name: str


@dataclass(frozen=True)
class QuotedSym:
    """SMT-LIB2 quoted `|symbol|` token."""

    name: str


@dataclass(frozen=True)
class Sort:
    """Canonical SMT-LIB2 sort descriptor."""

    kind: str  # Bool | Int | Real | BitVec | Array | Usort | Dt
    width: int = 0
    elem: tuple[Sort, ...] = ()
    name: str = ""

    def __str__(self) -> str:
        if self.kind == "BitVec":
            return f"(_ BitVec {self.width})"
        if self.kind == "Array":
            return f"(Array {self.elem[0]} {self.elem[1]})"
        if self.kind in ("Usort", "Dt"):
            if self.elem:
                args = " ".join(str(a) for a in self.elem)
                return f"({self.name} {args})"
            return self.name
        return self.kind


SORT_BOOL = Sort("Bool")
SORT_INT = Sort("Int")
SORT_REAL = Sort("Real")


def sort_bv(width: int) -> Sort:
    if width < 1:
        raise Smt2SyntaxError(f"BitVec width must be >= 1, got {width}")
    return Sort("BitVec", width=width)


def sort_array(idx: Sort, elem: Sort) -> Sort:
    return Sort("Array", elem=(idx, elem))


@dataclass(frozen=True)
class BvVal:
    """Exact bit-vector value with bit width."""

    width: int
    value: int

    def __post_init__(self) -> None:
        if self.width < 1:
            raise Smt2EvalError(f"invalid BitVec width {self.width}")
        object.__setattr__(self, "value", self.value & ((1 << self.width) - 1))

    @property
    def mask(self) -> int:
        return (1 << self.width) - 1

    def to_signed(self) -> int:
        sign_bit = 1 << (self.width - 1)
        return self.value - (1 << self.width) if (self.value & sign_bit) else self.value

    def to_smt2(self) -> str:
        return f"(_ bv{self.value} {self.width})"


@dataclass(frozen=True)
class DtVal:
    """Algebraic datatype value."""

    ctor: str
    args: tuple[Any, ...] = ()
    sort: Sort | None = None

    def __str__(self) -> str:
        if not self.args:
            return self.ctor
        return f"({self.ctor} {' '.join(_val_to_str(a) for a in self.args)})"


@dataclass(frozen=True)
class ArrayVal:
    """Functional persistent array with finite override map and default value."""

    default: Any
    updates: tuple[tuple[Any, Any], ...] = ()

    def select(self, key: Any) -> Any:
        for k, v in reversed(self.updates):
            if k == key:
                return v
        return self.default

    def store(self, key: Any, val: Any) -> ArrayVal:
        filtered = tuple((k, v) for k, v in self.updates if k != key)
        return ArrayVal(self.default, filtered + ((key, val),))


def _val_to_str(v: Any) -> str:
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, BvVal):
        return v.to_smt2()
    if isinstance(v, Fraction):
        if v.denominator == 1:
            return f"{v.numerator}.0" if v.numerator >= 0 else f"(- {-v.numerator}.0)"
        num = abs(v.numerator)
        s = f"(/ {num}.0 {v.denominator}.0)"
        return f"(- {s})" if v.numerator < 0 else s
    if isinstance(v, int):
        return str(v) if v >= 0 else f"(- {-v})"
    return str(v)


def sym_name(tok: Any) -> str:
    """Extract raw symbol name from str or QuotedSym."""
    if isinstance(tok, QuotedSym):
        return tok.name
    if isinstance(tok, str):
        return tok
    raise Smt2SyntaxError(f"expected symbol, got {tok!r}")


def is_sym(tok: Any, expected: str | None = None) -> bool:
    if isinstance(tok, (str, QuotedSym)):
        name = tok.name if isinstance(tok, QuotedSym) else tok
        return True if expected is None else name == expected
    return False


def tokenize_smt2(src: str) -> list[Any]:
    """Tokenize SMT-LIB 2.6 source into `(`, `)`, strings, keywords, and symbols."""
    tokens: list[Any] = []
    n = len(src)
    i = 0
    while i < n:
        ch = src[i]
        if ch in " \t\r\n":
            i += 1
            continue
        if ch == ";":
            nl = src.find("\n", i + 1)
            i = n if nl < 0 else nl + 1
            continue
        if ch in "()":
            tokens.append(ch)
            i += 1
            continue
        if ch == '"':
            i += 1
            chars: list[str] = []
            closed = False
            while i < n:
                c = src[i]
                if c == '"':
                    if i + 1 < n and src[i + 1] == '"':
                        chars.append('"')
                        i += 2
                    else:
                        i += 1
                        closed = True
                        break
                else:
                    chars.append(c)
                    i += 1
            if not closed:
                raise Smt2SyntaxError("unterminated string literal")
            tokens.append(StrLit("".join(chars)))
            continue
        if ch == "|":
            end = src.find("|", i + 1)
            if end < 0:
                raise Smt2SyntaxError("unterminated quoted symbol '|...|'")
            sym = src[i + 1 : end]
            if "\\" in sym:
                raise Smt2SyntaxError("backslash disallowed in quoted symbol")
            tokens.append(QuotedSym(sym))
            i = end + 1
            continue
        start = i
        while i < n and src[i] not in " \t\r\n();\"|":
            i += 1
        atom = src[start:i]
        if atom.startswith(":"):
            tokens.append(Keyword(atom))
        else:
            tokens.append(atom)
        continue
    return tokens


def parse_sexprs(src: str) -> list[Any]:
    """Parse SMT-LIB2 source iteratively into nested S-expression lists."""
    tokens = tokenize_smt2(src)
    stack: list[list[Any]] = [[]]
    for tok in tokens:
        if tok == "(":
            stack.append([])
        elif tok == ")":
            if len(stack) == 1:
                raise Smt2SyntaxError("unmatched closing ')'")
            finished = stack.pop()
            stack[-1].append(finished)
        else:
            stack[-1].append(tok)
    if len(stack) != 1:
        raise Smt2SyntaxError("unclosed '(' at EOF")
    return stack[0]


def format_sexpr(expr: Any) -> str:
    """Format a parsed S-expression back into canonical SMT-LIB2 text."""
    if isinstance(expr, list):
        return "(" + " ".join(format_sexpr(x) for x in expr) + ")"
    if isinstance(expr, StrLit):
        return '"' + expr.text.replace('"', '""') + '"'
    if isinstance(expr, QuotedSym):
        return f"|{expr.name}|"
    if isinstance(expr, Keyword):
        return expr.name
    return str(expr)


def split_smt2_commands(src: str) -> list[str]:
    """Return formatted top-level command S-expressions from an SMT-LIB2 script."""
    return [format_sexpr(cmd) for cmd in parse_sexprs(src)]


@dataclass
class DtCtorDecl:
    name: str
    selectors: list[tuple[str, Sort]]


@dataclass
class DtTemplate:
    name: str
    arity: int
    type_params: list[str]
    raw_ctors: list[Any]


@dataclass
class FunDecl:
    name: str
    arg_sorts: list[Sort]
    ret_sort: Sort
    is_ctor: bool = False
    is_sel: bool = False


@dataclass
class FunDef:
    name: str
    params: list[tuple[str, Sort]]
    ret_sort: Sort
    body: Any


@dataclass
class SortDef:
    name: str
    params: list[str]
    body: Any


@dataclass
class ScopeSnapshot:
    assertions_len: int
    sorts_keys: set[str]
    usorts_keys: set[str]
    sort_defs_keys: set[str]
    funs_keys: set[str]
    fun_defs_keys: set[str]
    dts_keys: set[str]
    dt_templates_keys: set[str]
    ctor_to_dt_keys: set[str]
    sel_to_ctor_keys: set[str]


@dataclass
class ParsedSmt2Script:
    logic: str | None
    info: dict[str, str]
    options: dict[str, str]
    assertions: list[Any]
    funs: dict[str, FunDecl]
    fun_defs: dict[str, FunDef]
    usorts: dict[str, int]
    dts: dict[str, list[DtCtorDecl]]
    dt_templates: dict[str, DtTemplate]
    ctor_to_dt: dict[str, tuple[Sort, DtCtorDecl]]
    sel_to_ctor: dict[str, tuple[str, int, Sort]]
    patterns: list[tuple[Any, list[Any]]]
    check_sat_snapshots: list[list[Any]]


def _parse_numeral(tok: Any) -> int | None:
    if isinstance(tok, str) and tok.isdigit():
        return int(tok)
    return None


def _parse_sort_expr(
    expr: Any,
    sort_defs: dict[str, SortDef],
    usorts: dict[str, int],
    dts: dict[str, list[DtCtorDecl]],
    dt_templates: dict[str, DtTemplate],
    type_env: dict[str, Sort],
    materialize_dt: Callable[[str, tuple[Sort, ...]], Sort] | None = None,
) -> Sort:
    if is_sym(expr):
        name = sym_name(expr)
        if name in type_env:
            return type_env[name]
        if name == "Bool":
            return SORT_BOOL
        if name == "Int":
            return SORT_INT
        if name == "Real":
            return SORT_REAL
        if name in sort_defs and not sort_defs[name].params:
            return _parse_sort_expr(
                sort_defs[name].body, sort_defs, usorts, dts, dt_templates, {}, materialize_dt
            )
        if name in dts:
            return Sort("Dt", name=name)
        if name in usorts:
            return Sort("Usort", name=name)
        raise Smt2SyntaxError(f"unknown sort {name!r}")
    if isinstance(expr, list) and expr:
        if is_sym(expr[0], "_"):
            if len(expr) == 3 and is_sym(expr[1], "BitVec"):
                w = _parse_numeral(expr[2])
                if w is None or w < 1:
                    raise Smt2SyntaxError(f"invalid BitVec sort {expr!r}")
                return sort_bv(w)
            raise Smt2SyntaxError(f"unsupported indexed sort {expr!r}")
        head = sym_name(expr[0])
        if head == "Array" and len(expr) == 3:
            idx = _parse_sort_expr(
                expr[1], sort_defs, usorts, dts, dt_templates, type_env, materialize_dt
            )
            val = _parse_sort_expr(
                expr[2], sort_defs, usorts, dts, dt_templates, type_env, materialize_dt
            )
            return sort_array(idx, val)
        args = tuple(
            _parse_sort_expr(
                a, sort_defs, usorts, dts, dt_templates, type_env, materialize_dt
            )
            for a in expr[1:]
        )
        if head in sort_defs:
            sd = sort_defs[head]
            if len(sd.params) != len(args):
                raise Smt2SyntaxError(f"sort {head} arity mismatch")
            sub_env = dict(zip(sd.params, args))
            return _parse_sort_expr(
                sd.body, sort_defs, usorts, dts, dt_templates, sub_env, materialize_dt
            )
        if head in dt_templates:
            if materialize_dt is not None:
                return materialize_dt(head, args)
            return Sort("Dt", name=head, elem=args)
        if head in usorts and usorts[head] == len(args):
            return Sort("Usort", name=head, elem=args)
    raise Smt2SyntaxError(f"invalid sort expression {expr!r}")


class _ScriptBuilder:
    """Mutable state tracking incremental SMT-LIB2 execution."""

    def __init__(self) -> None:
        self.logic: str | None = None
        self.info: dict[str, str] = {}
        self.options: dict[str, str] = {}
        self.assertions: list[Any] = []
        self.sorts: set[str] = set()
        self.usorts: dict[str, int] = {}
        self.sort_defs: dict[str, SortDef] = {}
        self.funs: dict[str, FunDecl] = {}
        self.fun_defs: dict[str, FunDef] = {}
        self.dts: dict[str, list[DtCtorDecl]] = {}
        self.dt_templates: dict[str, DtTemplate] = {}
        self.ctor_to_dt: dict[str, tuple[Sort, DtCtorDecl]] = {}
        self.sel_to_ctor: dict[str, tuple[str, int, Sort]] = {}
        self.patterns: list[tuple[Any, list[Any]]] = []
        self.snapshots: list[list[Any]] = []
        self.scopes: list[ScopeSnapshot] = []

    def reset_all(self) -> None:
        self.__init__()

    def reset_assertions(self) -> None:
        self.assertions.clear()
        self.scopes.clear()

    def push(self, count: int) -> None:
        for _ in range(count):
            self.scopes.append(
                ScopeSnapshot(
                    assertions_len=len(self.assertions),
                    sorts_keys=set(self.sorts),
                    usorts_keys=set(self.usorts),
                    sort_defs_keys=set(self.sort_defs),
                    funs_keys=set(self.funs),
                    fun_defs_keys=set(self.fun_defs),
                    dts_keys=set(self.dts),
                    dt_templates_keys=set(self.dt_templates),
                    ctor_to_dt_keys=set(self.ctor_to_dt),
                    sel_to_ctor_keys=set(self.sel_to_ctor),
                )
            )

    def pop(self, count: int) -> None:
        if count > len(self.scopes):
            raise Smt2SyntaxError(f"pop {count} exceeds scope stack depth {len(self.scopes)}")
        if count == 0:
            return
        snap = self.scopes[-count]
        del self.scopes[-count:]
        del self.assertions[snap.assertions_len :]
        for d, keep in (
            (self.usorts, snap.usorts_keys),
            (self.sort_defs, snap.sort_defs_keys),
            (self.funs, snap.funs_keys),
            (self.fun_defs, snap.fun_defs_keys),
            (self.dts, snap.dts_keys),
            (self.dt_templates, snap.dt_templates_keys),
            (self.ctor_to_dt, snap.ctor_to_dt_keys),
            (self.sel_to_ctor, snap.sel_to_ctor_keys),
        ):
            for k in list(d.keys()):
                if k not in keep:
                    del d[k]
        self.sorts = set(snap.sorts_keys)

    def _mangled_dt_name(self, base: str, type_args: tuple[Sort, ...]) -> str:
        if not type_args:
            return base
        return f"{base}<{','.join(str(a) for a in type_args)}>"

    def materialize_dt(self, name: str, type_args: tuple[Sort, ...]) -> Sort:
        mname = self._mangled_dt_name(name, type_args)
        if mname in self.dts:
            return Sort("Dt", name=mname)
        tpl = self.dt_templates[name]
        if len(type_args) != len(tpl.type_params):
            raise Smt2SyntaxError(f"datatype {name} expected {len(tpl.type_params)} type args")
        tenv = dict(zip(tpl.type_params, type_args))
        self.dts[mname] = []
        dt_sort = Sort("Dt", name=mname)
        ctors = self._parse_ctor_list(tpl.raw_ctors, dt_sort, tenv)
        self.dts[mname] = ctors
        return dt_sort

    def parse_sort(self, expr: Any, type_env: dict[str, Sort] | None = None) -> Sort:
        return _parse_sort_expr(
            expr,
            self.sort_defs,
            self.usorts,
            self.dts,
            self.dt_templates,
            type_env or {},
            self.materialize_dt,
        )

    def _parse_ctor_list(
        self, raw_ctors: list[Any], dt_sort: Sort, type_env: dict[str, Sort]
    ) -> list[DtCtorDecl]:
        ctors: list[DtCtorDecl] = []
        for c_expr in raw_ctors:
            if not isinstance(c_expr, list) or not c_expr:
                raise Smt2SyntaxError(f"invalid datatype constructor {c_expr!r}")
            cname = sym_name(c_expr[0])
            sels: list[tuple[str, Sort]] = []
            for idx, sel_expr in enumerate(c_expr[1:]):
                if not isinstance(sel_expr, list) or len(sel_expr) != 2:
                    raise Smt2SyntaxError(f"invalid datatype selector {sel_expr!r}")
                sname = sym_name(sel_expr[0])
                ssort = self.parse_sort(sel_expr[1], type_env)
                sels.append((sname, ssort))
                self.funs[sname] = FunDecl(sname, [dt_sort], ssort, is_sel=True)
                self.sel_to_ctor[sname] = (cname, idx, ssort)
            decl = DtCtorDecl(cname, sels)
            ctors.append(decl)
            self.funs[cname] = FunDecl(
                cname, [s for _, s in sels], dt_sort, is_ctor=True
            )
            self.ctor_to_dt[cname] = (dt_sort, decl)
        return ctors

    def _collect_patterns(self, term: Any) -> None:
        if not isinstance(term, list) or not term:
            return
        if is_sym(term[0], "!") and len(term) >= 2:
            pats: list[Any] = []
            i = 2
            while i < len(term):
                if isinstance(term[i], Keyword) and term[i].name == ":pattern" and i + 1 < len(term):
                    if isinstance(term[i + 1], list):
                        pats.extend(term[i + 1])
                    i += 2
                else:
                    i += 1
            if pats:
                self.patterns.append((term[1], pats))
            self._collect_patterns(term[1])
            return
        for sub in term:
            self._collect_patterns(sub)

    def exec_command(self, cmd: Any) -> None:
        if not isinstance(cmd, list) or not cmd:
            raise Smt2SyntaxError(f"expected command list, got {cmd!r}")
        head = sym_name(cmd[0])
        if head == "set-logic":
            if len(cmd) != 2:
                raise Smt2SyntaxError("set-logic requires 1 arg")
            self.logic = sym_name(cmd[1])
        elif head == "set-info":
            if len(cmd) >= 3 and isinstance(cmd[1], Keyword):
                val = cmd[2].text if isinstance(cmd[2], StrLit) else format_sexpr(cmd[2])
                self.info[cmd[1].name] = val
        elif head == "set-option":
            if len(cmd) >= 3 and isinstance(cmd[1], Keyword):
                self.options[cmd[1].name] = format_sexpr(cmd[2])
        elif head in ("echo", "exit", "get-model", "get-value", "get-proof", "get-info"):
            return
        elif head == "declare-sort":
            if len(cmd) != 3:
                raise Smt2SyntaxError("declare-sort requires 2 args")
            name = sym_name(cmd[1])
            ar = _parse_numeral(cmd[2])
            if ar is None:
                raise Smt2SyntaxError("declare-sort arity must be numeral")
            self.usorts[name] = ar
            self.sorts.add(name)
        elif head == "define-sort":
            if len(cmd) != 4 or not isinstance(cmd[2], list):
                raise Smt2SyntaxError("invalid define-sort")
            name = sym_name(cmd[1])
            params = [sym_name(p) for p in cmd[2]]
            self.sort_defs[name] = SortDef(name, params, cmd[3])
        elif head == "declare-const":
            if len(cmd) != 3:
                raise Smt2SyntaxError("declare-const requires 2 args")
            name = sym_name(cmd[1])
            rsort = self.parse_sort(cmd[2])
            self.funs[name] = FunDecl(name, [], rsort)
        elif head == "declare-fun":
            if len(cmd) != 4 or not isinstance(cmd[2], list):
                raise Smt2SyntaxError("invalid declare-fun")
            name = sym_name(cmd[1])
            asorts = [self.parse_sort(s) for s in cmd[2]]
            rsort = self.parse_sort(cmd[3])
            self.funs[name] = FunDecl(name, asorts, rsort)
        elif head == "define-const":
            if len(cmd) != 4:
                raise Smt2SyntaxError("invalid define-const")
            name = sym_name(cmd[1])
            rsort = self.parse_sort(cmd[2])
            self.fun_defs[name] = FunDef(name, [], rsort, cmd[3])
            self.funs[name] = FunDecl(name, [], rsort)
        elif head == "define-fun":
            if len(cmd) != 5 or not isinstance(cmd[2], list):
                raise Smt2SyntaxError("invalid define-fun")
            name = sym_name(cmd[1])
            params: list[tuple[str, Sort]] = []
            for p in cmd[2]:
                if not isinstance(p, list) or len(p) != 2:
                    raise Smt2SyntaxError(f"invalid parameter {p!r}")
                params.append((sym_name(p[0]), self.parse_sort(p[1])))
            rsort = self.parse_sort(cmd[3])
            self.fun_defs[name] = FunDef(name, params, rsort, cmd[4])
            self.funs[name] = FunDecl(name, [s for _, s in params], rsort)
        elif head == "declare-datatype":
            if len(cmd) != 3:
                raise Smt2SyntaxError("invalid declare-datatype")
            self._handle_declare_datatypes([[cmd[1], "0"]], [cmd[2]], is_v20=False)
        elif head == "declare-datatypes":
            if len(cmd) != 3 or not isinstance(cmd[1], list) or not isinstance(cmd[2], list):
                raise Smt2SyntaxError("invalid declare-datatypes")
            if not cmd[1]:
                # Legacy SMT-LIB 2.0: (declare-datatypes () ((Nat zero (succ (pred Nat)))))
                decls = [[sym_name(d[0]), "0"] for d in cmd[2] if isinstance(d, list) and d]
                bodies = [d[1:] for d in cmd[2] if isinstance(d, list) and d]
                self._handle_declare_datatypes(decls, bodies, is_v20=True)
            else:
                self._handle_declare_datatypes(cmd[1], cmd[2], is_v20=False)
        elif head == "assert":
            if len(cmd) != 2:
                raise Smt2SyntaxError("assert requires 1 arg")
            self._collect_patterns(cmd[1])
            self.assertions.append(cmd[1])
        elif head == "push":
            n = 1 if len(cmd) == 1 else _parse_numeral(cmd[1])
            if n is None:
                raise Smt2SyntaxError("push requires numeral")
            self.push(n)
        elif head == "pop":
            n = 1 if len(cmd) == 1 else _parse_numeral(cmd[1])
            if n is None:
                raise Smt2SyntaxError("pop requires numeral")
            self.pop(n)
        elif head == "reset":
            self.reset_all()
        elif head == "reset-assertions":
            self.reset_assertions()
        elif head == "check-sat":
            self.snapshots.append(list(self.assertions))
        elif head == "check-sat-assuming":
            if len(cmd) != 2 or not isinstance(cmd[1], list):
                raise Smt2SyntaxError("check-sat-assuming requires list")
            self.snapshots.append(list(self.assertions) + list(cmd[1]))
        else:
            raise Smt2SyntaxError(f"unsupported command {head!r}")

    def _handle_declare_datatypes(
        self, sort_decls: list[Any], bodies: list[Any], is_v20: bool
    ) -> None:
        if len(sort_decls) != len(bodies):
            raise Smt2SyntaxError("declare-datatypes sort/body count mismatch")
        zero_ary: list[tuple[str, list[Any]]] = []
        for sdecl, body in zip(sort_decls, bodies):
            if not isinstance(sdecl, list) or len(sdecl) != 2:
                raise Smt2SyntaxError(f"invalid sort decl {sdecl!r}")
            name = sym_name(sdecl[0])
            ar = _parse_numeral(sdecl[1])
            if ar is None:
                raise Smt2SyntaxError(f"invalid datatype arity {sdecl[1]!r}")
            if not isinstance(body, list):
                raise Smt2SyntaxError(f"invalid datatype body {body!r}")
            if ar == 0:
                if not is_v20 and body and is_sym(body[0], "par"):
                    raise Smt2SyntaxError("arity-0 datatype cannot use par")
                self.dts[name] = []
                self.sorts.add(name)
                zero_ary.append((name, body))
            else:
                if not body or not is_sym(body[0], "par") or len(body) != 3:
                    raise Smt2SyntaxError(f"parametric datatype {name} requires (par ...)")
                tparams = [sym_name(p) for p in body[1]]
                if len(tparams) != ar or not isinstance(body[2], list):
                    raise Smt2SyntaxError(f"parametric datatype {name} arity mismatch")
                self.dt_templates[name] = DtTemplate(name, ar, tparams, body[2])
        for name, raw_ctors in zero_ary:
            dt_sort = Sort("Dt", name=name)
            self.dts[name] = self._parse_ctor_list(raw_ctors, dt_sort, {})


def parse_smt2_script(src: str) -> ParsedSmt2Script:
    """Parse an SMT-LIB2 script, executing scope and definition commands."""
    b = _ScriptBuilder()
    for cmd in parse_sexprs(src):
        b.exec_command(cmd)
    return ParsedSmt2Script(
        logic=b.logic,
        info=b.info,
        options=b.options,
        assertions=b.assertions,
        funs=b.funs,
        fun_defs=b.fun_defs,
        usorts=b.usorts,
        dts=b.dts,
        dt_templates=b.dt_templates,
        ctor_to_dt=b.ctor_to_dt,
        sel_to_ctor=b.sel_to_ctor,
        patterns=b.patterns,
        check_sat_snapshots=b.snapshots,
    )


def _decode_bv_literal(tok: str) -> BvVal | None:
    if tok.startswith("#b"):
        bits = tok[2:]
        if bits and all(c in "01" for c in bits):
            return BvVal(len(bits), int(bits, 2))
        raise Smt2SyntaxError(f"invalid binary literal {tok!r}")
    if tok.startswith("#x"):
        hexs = tok[2:]
        if hexs and all(c in "0123456789abcdefABCDEF" for c in hexs):
            return BvVal(4 * len(hexs), int(hexs, 16))
        raise Smt2SyntaxError(f"invalid hex literal {tok!r}")
    return None


def _decode_num_literal(tok: str) -> int | Fraction | None:
    if tok.isdigit():
        return int(tok)
    if "." in tok:
        parts = tok.split(".")
        if len(parts) == 2 and parts[0].isdigit() and parts[1].isdigit() and parts[1]:
            num = int(parts[0] + parts[1])
            den = 10 ** len(parts[1])
            return Fraction(num, den)
    return None


def _smt_eq(a: Any, b: Any) -> bool:
    if isinstance(a, bool) != isinstance(b, bool):
        return False
    return a == b


def _boute_divmod(a: int, b: int) -> tuple[int, int]:
    """Exact SMT-LIB 2.6 Boute Euclidean division (matches Lean Int.ediv/Int.emod)."""
    if b > 0:
        return divmod(a, b)
    q0, r = divmod(a, -b)
    return -q0, r


def _eval_bv_op(op: str, args: Sequence[Any], params: Sequence[int] = ()) -> Any:
    if op == "bvnot":
        x = args[0]
        return BvVal(x.width, (~x.value) & x.mask)
    if op == "bvneg":
        x = args[0]
        return BvVal(x.width, (-x.value) & x.mask)
    if op == "bvnego":
        x = args[0]
        return x.to_signed() == -(1 << (x.width - 1))
    if op in ("bvand", "bvor", "bvxor", "bvadd", "bvmul"):
        w = args[0].width
        acc = args[0].value
        for y in args[1:]:
            if op == "bvand":
                acc &= y.value
            elif op == "bvor":
                acc |= y.value
            elif op == "bvxor":
                acc ^= y.value
            elif op == "bvadd":
                acc += y.value
            else:
                acc *= y.value
        return BvVal(w, acc)
    if op == "bvnand":
        x, y = args[0], args[1]
        return BvVal(x.width, ~(x.value & y.value))
    if op == "bvnor":
        x, y = args[0], args[1]
        return BvVal(x.width, ~(x.value | y.value))
    if op == "bvxnor":
        x, y = args[0], args[1]
        return BvVal(x.width, ~(x.value ^ y.value))
    if op == "bvsub":
        x, y = args[0], args[1]
        return BvVal(x.width, x.value - y.value)
    if op == "bvudiv":
        x, y = args[0], args[1]
        return BvVal(x.width, x.mask if y.value == 0 else x.value // y.value)
    if op == "bvurem":
        x, y = args[0], args[1]
        return BvVal(x.width, x.value if y.value == 0 else x.value % y.value)
    if op == "bvsdiv":
        x, y = args[0], args[1]
        sx, sy = x.to_signed(), y.to_signed()
        if sy == 0:
            return BvVal(x.width, 1 if sx < 0 else x.mask)
        q = abs(sx) // abs(sy)
        if (sx < 0) != (sy < 0):
            q = -q
        return BvVal(x.width, q)
    if op == "bvsrem":
        x, y = args[0], args[1]
        sx, sy = x.to_signed(), y.to_signed()
        if sy == 0:
            return x
        r = abs(sx) % abs(sy)
        return BvVal(x.width, -r if sx < 0 else r)
    if op == "bvsmod":
        x, y = args[0], args[1]
        sx, sy = x.to_signed(), y.to_signed()
        if sy == 0:
            return x
        u = abs(sx) % abs(sy)
        if u == 0:
            return BvVal(x.width, 0)
        if sx >= 0 and sy >= 0:
            return BvVal(x.width, u)
        if sx < 0 and sy >= 0:
            return BvVal(x.width, sy - u)
        if sx >= 0 and sy < 0:
            return BvVal(x.width, sy + u)
        return BvVal(x.width, -u)
    if op == "bvshl":
        x, y = args[0], args[1]
        return BvVal(x.width, 0 if y.value >= x.width else (x.value << y.value))
    if op == "bvlshr":
        x, y = args[0], args[1]
        return BvVal(x.width, 0 if y.value >= x.width else (x.value >> y.value))
    if op == "bvashr":
        x, y = args[0], args[1]
        sx = x.to_signed()
        if y.value >= x.width:
            return BvVal(x.width, x.mask if sx < 0 else 0)
        return BvVal(x.width, sx >> y.value)
    if op == "bvcomp":
        return BvVal(1, 1 if args[0] == args[1] else 0)
    if op == "concat":
        total_w = sum(a.width for a in args)
        acc = 0
        for a in args:
            acc = (acc << a.width) | a.value
        return BvVal(total_w, acc)
    if op == "extract":
        hi, lo = params
        x = args[0]
        if not (0 <= lo <= hi < x.width):
            raise Smt2EvalError(f"invalid extract [{hi}:{lo}] on width {x.width}")
        return BvVal(hi - lo + 1, x.value >> lo)
    if op == "zero_extend":
        (k,) = params
        x = args[0]
        return BvVal(x.width + k, x.value)
    if op == "sign_extend":
        (k,) = params
        x = args[0]
        return BvVal(x.width + k, x.to_signed())
    if op == "repeat":
        (k,) = params
        if k < 1:
            raise Smt2EvalError(f"repeat count must be >= 1, got {k}")
        x = args[0]
        acc = 0
        for _ in range(k):
            acc = (acc << x.width) | x.value
        return BvVal(x.width * k, acc)
    if op == "rotate_left":
        (k,) = params
        x = args[0]
        s = k % x.width
        return BvVal(x.width, ((x.value << s) | (x.value >> (x.width - s))))
    if op == "rotate_right":
        (k,) = params
        x = args[0]
        s = k % x.width
        return BvVal(x.width, ((x.value >> s) | (x.value << (x.width - s))))
    if op == "bvult":
        return args[0].value < args[1].value
    if op == "bvule":
        return args[0].value <= args[1].value
    if op == "bvugt":
        return args[0].value > args[1].value
    if op == "bvuge":
        return args[0].value >= args[1].value
    if op == "bvslt":
        return args[0].to_signed() < args[1].to_signed()
    if op == "bvsle":
        return args[0].to_signed() <= args[1].to_signed()
    if op == "bvsgt":
        return args[0].to_signed() > args[1].to_signed()
    if op == "bvsge":
        return args[0].to_signed() >= args[1].to_signed()
    if op == "bvuaddo":
        return (args[0].value + args[1].value) >= (1 << args[0].width)
    if op == "bvsaddo":
        x, y = args[0], args[1]
        lo, hi = -(1 << (x.width - 1)), 1 << (x.width - 1)
        s = x.to_signed() + y.to_signed()
        return not (lo <= s < hi)
    if op == "bvusubo":
        return args[0].value < args[1].value
    if op == "bvssubo":
        x, y = args[0], args[1]
        lo, hi = -(1 << (x.width - 1)), 1 << (x.width - 1)
        s = x.to_signed() - y.to_signed()
        return not (lo <= s < hi)
    if op == "bvumulo":
        return (args[0].value * args[1].value) >= (1 << args[0].width)
    if op == "bvsmulo":
        x, y = args[0], args[1]
        lo, hi = -(1 << (x.width - 1)), 1 << (x.width - 1)
        s = x.to_signed() * y.to_signed()
        return not (lo <= s < hi)
    if op == "bvsdivo":
        x, y = args[0], args[1]
        return x.to_signed() == -(1 << (x.width - 1)) and y.to_signed() == -1
    if op in ("int2bv", "int_to_bv"):
        (w,) = params
        return BvVal(w, int(args[0]))
    if op in ("bv2nat", "ubv_to_int"):
        return args[0].value
    if op == "sbv_to_int":
        return args[0].to_signed()
    if op == "bvsize":
        return args[0].width
    raise Smt2EvalError(f"unknown BitVec operator {op!r}")


BV_OPS_SIMPLE = frozenset(
    {
        "bvnot",
        "bvneg",
        "bvnego",
        "bvand",
        "bvor",
        "bvxor",
        "bvnand",
        "bvnor",
        "bvxnor",
        "bvadd",
        "bvsub",
        "bvmul",
        "bvudiv",
        "bvurem",
        "bvsdiv",
        "bvsrem",
        "bvsmod",
        "bvshl",
        "bvlshr",
        "bvashr",
        "bvcomp",
        "concat",
        "bvult",
        "bvule",
        "bvugt",
        "bvuge",
        "bvslt",
        "bvsle",
        "bvsgt",
        "bvsge",
        "bvuaddo",
        "bvsaddo",
        "bvusubo",
        "bvssubo",
        "bvumulo",
        "bvsmulo",
        "bvsdivo",
        "bv2nat",
        "ubv_to_int",
        "sbv_to_int",
        "bvsize",
    }
)
BV_OPS_INDEXED = frozenset(
    {
        "extract",
        "zero_extend",
        "sign_extend",
        "repeat",
        "rotate_left",
        "rotate_right",
        "int2bv",
        "int_to_bv",
    }
)


@dataclass
class ModelInterpretation:
    """Interpreted symbols and helper definitions parsed from an SMT model."""

    defs: dict[str, FunDef] = field(default_factory=dict)
    tables: dict[str, dict[tuple[Any, ...], Any]] = field(default_factory=dict)
    usort_domains: dict[str, list[Any]] = field(default_factory=dict)


class Evaluator:
    """Zero-trust SMT-LIB2 evaluator against a parsed script and model."""

    def __init__(self, script: ParsedSmt2Script, model: ModelInterpretation) -> None:
        self.script = script
        self.model = model
        self.all_defs: dict[str, FunDef] = dict(script.fun_defs)
        self.all_defs.update(model.defs)
        self.usort_witnesses: dict[str, tuple[str, str]] = {}
        for sort_name, elems in model.usort_domains.items():
            for elem in elems:
                if isinstance(elem, tuple) and len(elem) == 2 and elem[0] == sort_name:
                    self.usort_witnesses[elem[1]] = elem
                elif isinstance(elem, str):
                    self.usort_witnesses[elem] = (sort_name, elem)

    def _enumerate_domain(self, sort: Sort) -> list[Any]:
        if sort.kind == "Bool":
            return [False, True]
        if sort.kind == "BitVec" and sort.width <= 6:
            return [BvVal(sort.width, i) for i in range(1 << sort.width)]
        if sort.kind == "Usort" and sort.name in self.model.usort_domains:
            return list(self.model.usort_domains[sort.name])
        if sort.kind == "Dt" and sort.name in self.script.dts:
            ctors = self.script.dts[sort.name]
            if all(not c.selectors for c in ctors):
                return [DtVal(c.name, (), sort) for c in ctors]
        raise Smt2EvalError(f"cannot enumerate domain for quantifier sort {sort}")

    def eval_term(self, expr: Any, env: dict[str, Any]) -> Any:
        if isinstance(expr, StrLit):
            return expr.text
        if is_sym(expr):
            name = sym_name(expr)
            if name in env:
                return env[name]
            if name == "true":
                return True
            if name == "false":
                return False
            bv = _decode_bv_literal(name)
            if bv is not None:
                return bv
            num = _decode_num_literal(name)
            if num is not None:
                return num
            if name in self.script.ctor_to_dt:
                dt_sort, cdecl = self.script.ctor_to_dt[name]
                if not cdecl.selectors:
                    return DtVal(name, (), dt_sort)
            if name in self.all_defs:
                fd = self.all_defs[name]
                if not fd.params:
                    return self.eval_term(fd.body, {})
            if name in self.model.tables and () in self.model.tables[name]:
                return self.model.tables[name][()]
            if name in self.usort_witnesses:
                return self.usort_witnesses[name]
            if name in self.script.funs and not self.script.funs[name].arg_sorts:
                return self._default_val(self.script.funs[name].ret_sort)
            raise Smt2EvalError(f"unbound or uninterpreted symbol {name!r}")

        if not isinstance(expr, list) or not expr:
            raise Smt2SyntaxError(f"invalid term {expr!r}")

        head = expr[0]
        if isinstance(head, list):
            if is_sym(head[0], "_") and len(head) >= 2:
                iop = sym_name(head[1])
                if iop.startswith("bv") and iop[2:].isdigit() and len(head) == 3 and len(expr) == 1:
                    return BvVal(int(sym_name(head[2])), int(iop[2:]))
                if iop == "is" and len(head) == 3 and len(expr) == 2:
                    cname = sym_name(head[2])
                    val = self.eval_term(expr[1], env)
                    if not isinstance(val, DtVal):
                        raise Smt2EvalError(f"(_ is {cname}) applied to non-DT {val!r}")
                    return val.ctor == cname
                if iop == "divisible" and len(head) == 3 and len(expr) == 2:
                    k = int(sym_name(head[2]))
                    v = int(self.eval_term(expr[1], env))
                    return (v == 0) if k == 0 else (v % k == 0)
                if iop in BV_OPS_INDEXED:
                    params = [int(sym_name(p)) for p in head[2:]]
                    args = [self.eval_term(a, env) for a in expr[1:]]
                    return _eval_bv_op(iop, args, params)
            if is_sym(head[0], "as") and len(head) == 3:
                if is_sym(head[1], "const") and len(expr) == 2:
                    return ArrayVal(self.eval_term(expr[1], env))
                if is_sym(head[1]):
                    cname = sym_name(head[1])
                    if cname in self.script.ctor_to_dt:
                        dt_s = self._parse_script_sort(head[2])
                        args = [self.eval_term(a, env) for a in expr[1:]]
                        return DtVal(cname, tuple(args), dt_s)
                if len(expr) == 1:
                    return self.eval_term(head[1], env)
            raise Smt2SyntaxError(f"unsupported compound head {head!r}")

        op = sym_name(head)
        if op == "_" and len(expr) == 3:
            iop = sym_name(expr[1])
            if iop.startswith("bv") and iop[2:].isdigit():
                return BvVal(int(sym_name(expr[2])), int(iop[2:]))
            raise Smt2SyntaxError(f"unsupported indexed nullary term {expr!r}")
        if op == "as" and len(expr) == 3:
            if is_sym(expr[1]):
                cname = sym_name(expr[1])
                if cname in self.script.ctor_to_dt:
                    dt_s = self._parse_script_sort(expr[2])
                    return DtVal(cname, (), dt_s)
                if is_sym(expr[2]) and sym_name(expr[2]) in self.script.usorts:
                    return (sym_name(expr[2]), cname)
            return self.eval_term(expr[1], env)
        if op == "!" and len(expr) >= 2:
            return self.eval_term(expr[1], env)
        if op == "let" and len(expr) == 3:
            new_env = dict(env)
            for b in expr[1]:
                new_env[sym_name(b[0])] = self.eval_term(b[1], env)
            return self.eval_term(expr[2], new_env)
        if op in ("forall", "exists") and len(expr) == 3:
            return self._eval_quant(op == "forall", expr[1], expr[2], env)
        if op == "match" and len(expr) == 3:
            return self._eval_match(expr[1], expr[2], env)
        if op == "ite" and len(expr) == 4:
            cond = self.eval_term(expr[1], env)
            return self.eval_term(expr[2], env) if cond else self.eval_term(expr[3], env)
        if op == "and":
            for a in expr[1:]:
                if not self.eval_term(a, env):
                    return False
            return True
        if op == "or":
            for a in expr[1:]:
                if self.eval_term(a, env):
                    return True
            return False
        if op == "not" and len(expr) == 2:
            return not bool(self.eval_term(expr[1], env))
        if op == "=>":
            vals = [bool(self.eval_term(a, env)) for a in expr[1:]]
            res = vals[-1]
            for v in reversed(vals[:-1]):
                res = (not v) or res
            return res
        if op == "xor":
            acc = bool(self.eval_term(expr[1], env))
            for a in expr[2:]:
                acc ^= bool(self.eval_term(a, env))
            return acc
        if op == "=":
            vals = [self.eval_term(a, env) for a in expr[1:]]
            return all(_smt_eq(vals[i], vals[i + 1]) for i in range(len(vals) - 1))
        if op == "distinct":
            vals = [self.eval_term(a, env) for a in expr[1:]]
            for i in range(len(vals)):
                for j in range(i + 1, len(vals)):
                    if _smt_eq(vals[i], vals[j]):
                        return False
            return True

        args = [self.eval_term(a, env) for a in expr[1:]]
        return self._eval_app(op, args)

    def _eval_quant(
        self, is_forall: bool, binders: list[Any], body: Any, env: dict[str, Any]
    ) -> bool:
        bnames = [sym_name(b[0]) for b in binders]
        domains = [
            self._enumerate_domain(self._parse_script_sort(b[1])) for b in binders
        ]
        # Iterative Cartesian product to avoid recursion depth issues.
        idx = [0] * len(domains)
        if not domains:
            return bool(self.eval_term(body, env))
        if any(not d for d in domains):
            return is_forall
        while True:
            qenv = dict(env)
            for k, bname in enumerate(bnames):
                qenv[bname] = domains[k][idx[k]]
            res = bool(self.eval_term(body, qenv))
            if is_forall and not res:
                return False
            if not is_forall and res:
                return True
            pos = len(domains) - 1
            while pos >= 0:
                idx[pos] += 1
                if idx[pos] < len(domains[pos]):
                    break
                idx[pos] = 0
                pos -= 1
            if pos < 0:
                return is_forall

    def _parse_script_sort(self, sexpr: Any) -> Sort:
        def mat_ro(name: str, args: tuple[Sort, ...]) -> Sort:
            if not args:
                return Sort("Dt", name=name)
            return Sort("Dt", name=f"{name}<{','.join(str(a) for a in args)}>")

        return _parse_sort_expr(
            sexpr, {}, self.script.usorts, self.script.dts, self.script.dt_templates, {}, mat_ro
        )

    def _eval_match(self, scrut_expr: Any, cases: list[Any], env: dict[str, Any]) -> Any:
        val = self.eval_term(scrut_expr, env)
        if not isinstance(val, DtVal):
            raise Smt2EvalError(f"match scrutinee is not DtVal: {val!r}")
        for pat, rhs in cases:
            if is_sym(pat):
                pname = sym_name(pat)
                if pname == val.ctor and not val.args:
                    return self.eval_term(rhs, env)
                if pname not in self.script.ctor_to_dt:
                    nenv = dict(env)
                    nenv[pname] = val
                    return self.eval_term(rhs, nenv)
            elif isinstance(pat, list) and pat and sym_name(pat[0]) == val.ctor:
                if len(pat) - 1 != len(val.args):
                    raise Smt2EvalError(f"match arity mismatch on {val.ctor}")
                nenv = dict(env)
                for pvar, arg_val in zip(pat[1:], val.args):
                    nenv[sym_name(pvar)] = arg_val
                return self.eval_term(rhs, nenv)
        raise Smt2EvalError(f"non-exhaustive match on {val!r}")

    def _default_val(self, s: Sort) -> Any:
        if s.kind == "Bool":
            return False
        if s.kind == "Int":
            return 0
        if s.kind == "Real":
            return Fraction(0)
        if s.kind == "BitVec":
            return BvVal(s.width, 0)
        if s.kind == "Array":
            return ArrayVal(self._default_val(s.elem[1]))
        if s.kind == "Dt" and s.name in self.script.dts:
            for c in self.script.dts[s.name]:
                if not c.selectors:
                    return DtVal(c.name, (), s)
        return None

    def _eval_app(self, op: str, args: Sequence[Any]) -> Any:
        if op in BV_OPS_SIMPLE:
            return _eval_bv_op(op, args)
        if op == "+":
            return sum(args[1:], args[0])
        if op == "-":
            if len(args) == 1:
                return -args[0]
            acc = args[0]
            for a in args[1:]:
                acc = acc - a
            return acc
        if op == "*":
            acc = args[0]
            for a in args[1:]:
                acc = acc * a
            return acc
        if op == "div":
            a, b = int(args[0]), int(args[1])
            if b == 0:
                if "div0" in self.model.tables and (a,) in self.model.tables["div0"]:
                    return self.model.tables["div0"][(a,)]
                return 0
            return _boute_divmod(a, b)[0]
        if op == "mod":
            a, b = int(args[0]), int(args[1])
            if b == 0:
                if "mod0" in self.model.tables and (a,) in self.model.tables["mod0"]:
                    return self.model.tables["mod0"][(a,)]
                return 0
            return _boute_divmod(a, b)[1]
        if op == "div_total":
            a, b = int(args[0]), int(args[1])
            return 0 if b == 0 else _boute_divmod(a, b)[0]
        if op == "mod_total":
            a, b = int(args[0]), int(args[1])
            return a if b == 0 else _boute_divmod(a, b)[1]
        if op == "/":
            a = Fraction(args[0])
            for b in args[1:]:
                bf = Fraction(b)
                if bf == 0:
                    if "/0" in self.model.tables and (a,) in self.model.tables["/0"]:
                        a = self.model.tables["/0"][(a,)]
                    else:
                        a = Fraction(0)
                else:
                    a = a / bf
            return a
        if op == "/_total":
            a = Fraction(args[0])
            for b in args[1:]:
                bf = Fraction(b)
                a = Fraction(0) if bf == 0 else a / bf
            return a
        if op == "abs":
            return abs(args[0])
        if op == "<=":
            return all(args[i] <= args[i + 1] for i in range(len(args) - 1))
        if op == "<":
            return all(args[i] < args[i + 1] for i in range(len(args) - 1))
        if op == ">=":
            return all(args[i] >= args[i + 1] for i in range(len(args) - 1))
        if op == ">":
            return all(args[i] > args[i + 1] for i in range(len(args) - 1))
        if op == "to_real":
            return Fraction(int(args[0]))
        if op == "to_int":
            return math.floor(Fraction(args[0]))
        if op == "is_int":
            return Fraction(args[0]).denominator == 1
        if op == "int.pow2":
            n = int(args[0])
            return (1 << n) if n >= 0 else 0
        if op == "int.is_pow2":
            n = int(args[0])
            return n > 0 and (n & (n - 1)) == 0
        if op == "int.log2":
            n = int(args[0])
            return (n.bit_length() - 1) if n > 0 else 0
        if op == "select" and len(args) == 2:
            if not isinstance(args[0], ArrayVal):
                raise Smt2EvalError(f"select on non-array {args[0]!r}")
            return args[0].select(args[1])
        if op == "store" and len(args) == 3:
            if not isinstance(args[0], ArrayVal):
                raise Smt2EvalError(f"store on non-array {args[0]!r}")
            return args[0].store(args[1], args[2])
        if op in self.script.ctor_to_dt:
            dt_sort, cdecl = self.script.ctor_to_dt[op]
            if len(args) != len(cdecl.selectors):
                raise Smt2EvalError(f"constructor {op} arity mismatch")
            return DtVal(op, tuple(args), dt_sort)
        if op in self.all_defs:
            fd = self.all_defs[op]
            if len(fd.params) != len(args):
                raise Smt2EvalError(f"call {op} arity mismatch")
            fenv = {p: a for (p, _), a in zip(fd.params, args)}
            return self.eval_term(fd.body, fenv)
        if op in self.model.tables:
            tbl = self.model.tables[op]
            if tuple(args) in tbl:
                return tbl[tuple(args)]
        if op in self.script.sel_to_ctor and len(args) == 1:
            cname, idx, ssort = self.script.sel_to_ctor[op]
            val = args[0]
            if isinstance(val, DtVal) and val.ctor == cname:
                return val.args[idx]
            return self._default_val(ssort)
        raise Smt2EvalError(f"uninterpreted application ({op} {' '.join(map(repr, args))})")


def _collect_usort_witnesses(
    rsort: Sort,
    body: Any,
    bound: set[str],
    builder: _ScriptBuilder,
    interp: ModelInterpretation,
) -> None:
    """Register Z3/CVC5 abstract witness atoms (`u!0`, `(as @u0 U)`) for `Usort`."""
    if rsort.kind != "Usort":
        return
    dom = interp.usort_domains.setdefault(rsort.name, [])

    def add_atom(sym: str) -> None:
        tok = (rsort.name, sym)
        if tok not in dom:
            dom.append(tok)

    def walk_val(expr: Any, locals_set: set[str]) -> None:
        if is_sym(expr):
            s = sym_name(expr)
            if (
                s not in locals_set
                and s not in _SMT_RESERVED_HEADS
                and s not in builder.funs
                and s not in builder.ctor_to_dt
                and s not in builder.sel_to_ctor
                and s not in interp.defs
                and _decode_bv_literal(s) is None
                and _decode_num_literal(s) is None
            ):
                add_atom(s)
            return
        if not isinstance(expr, list) or not expr:
            return
        if is_sym(expr[0], "as") and len(expr) == 3 and is_sym(expr[1]) and is_sym(expr[2]):
            if sym_name(expr[2]) == rsort.name:
                add_atom(sym_name(expr[1]))
            return
        if is_sym(expr[0], "ite") and len(expr) == 4:
            walk_val(expr[2], locals_set)
            walk_val(expr[3], locals_set)
            return
        if is_sym(expr[0], "let") and len(expr) == 3 and isinstance(expr[1], list):
            nloc = set(locals_set) | {sym_name(b[0]) for b in expr[1] if isinstance(b, list) and b}
            walk_val(expr[2], nloc)

    walk_val(body, bound)


def parse_model_response(model_src: str, script: ParsedSmt2Script) -> ModelInterpretation:
    """Parse SMT-LIB2 `(model ...)` / `((define-fun ...))` or `(get-value ...)` text."""
    sexprs = parse_sexprs(model_src)
    interp = ModelInterpretation()
    if not sexprs:
        return interp
    # Support both `((define-fun ...))` and `(model (define-fun ...) ...)` and bare commands.
    items: list[Any]
    if len(sexprs) == 1 and isinstance(sexprs[0], list):
        top = sexprs[0]
        if top and is_sym(top[0], "model"):
            items = top[1:]
        elif top and isinstance(top[0], list):
            items = top
        else:
            items = sexprs
    else:
        items = sexprs

    dummy_builder = _ScriptBuilder()
    dummy_builder.usorts = dict(script.usorts)
    dummy_builder.dts = dict(script.dts)
    dummy_builder.dt_templates = dict(script.dt_templates)
    dummy_builder.ctor_to_dt = dict(script.ctor_to_dt)
    dummy_builder.sel_to_ctor = dict(script.sel_to_ctor)
    dummy_builder.funs = dict(script.funs)

    for item in items:
        if not isinstance(item, list) or not item:
            continue
        if is_sym(item[0], "define-fun") and len(item) == 5:
            name = sym_name(item[1])
            params = [
                (sym_name(p[0]), dummy_builder.parse_sort(p[1])) for p in item[2]
            ]
            rsort = dummy_builder.parse_sort(item[3])
            interp.defs[name] = FunDef(name, params, rsort, item[4])
            _collect_usort_witnesses(rsort, item[4], {p[0] for p in params}, dummy_builder, interp)
        elif is_sym(item[0], "define-const") and len(item) == 4:
            name = sym_name(item[1])
            rsort = dummy_builder.parse_sort(item[2])
            interp.defs[name] = FunDef(name, [], rsort, item[3])
            _collect_usort_witnesses(rsort, item[3], set(), dummy_builder, interp)
        elif is_sym(item[0], "declare-fun") or is_sym(item[0], "declare-sort"):
            continue
        elif len(item) == 2 and is_sym(item[0]):
            # `(sym val)` pair from `(get-value ...)`
            name = sym_name(item[0])
            interp.defs[name] = FunDef(name, [], SORT_BOOL, item[1])
    return interp


def decode_binary_model(blob: bytes, sym_names: Sequence[str]) -> ModelInterpretation:
    """Decode Sundance binary `"SATM"` or `"BVMD"` model buffers into ModelInterpretation."""
    if len(blob) < 8:
        raise Smt2SyntaxError("binary model buffer too short")
    magic = struct.unpack_from("<I", blob, 0)[0]
    interp = ModelInterpretation()
    if magic == 0x4D544153:  # "SATM"
        n_vars = struct.unpack_from("<I", blob, 4)[0]
        if len(blob) < 8 + n_vars:
            raise Smt2SyntaxError("truncated SATM model")
        for idx, name in enumerate(sym_names):
            if idx + 1 < n_vars:
                val = "true" if blob[8 + idx + 1] != 0 else "false"
                interp.defs[name] = FunDef(name, [], SORT_BOOL, val)
        return interp
    if magic == 0x444D5642:  # "BVMD"
        if len(blob) < 16:
            raise Smt2SyntaxError("truncated BVMD model header")
        ver, n_vars, total = struct.unpack_from("<III", blob, 4)
        if ver != 1 or len(blob) < total:
            raise Smt2SyntaxError("invalid BVMD model")
        pos = 16
        for _ in range(n_vars):
            sym_id, vw, n_limbs, _ = struct.unpack_from("<IIII", blob, pos)
            pos += 16
            val = 0
            for limb_i in range(n_limbs):
                limb = struct.unpack_from("<Q", blob, pos)[0]
                pos += 8
                val |= limb << (64 * limb_i)
            val &= (1 << vw) - 1
            if sym_id < len(sym_names):
                sname = sym_names[sym_id]
                interp.defs[sname] = FunDef(
                    sname, [], sort_bv(vw), ["_", f"bv{val}", str(vw)]
                )
        return interp
    raise Smt2SyntaxError(f"unsupported binary model magic 0x{magic:08x}")


@dataclass(frozen=True)
class ModelCheckResult:
    ok: bool
    checked_assertions: int
    failed_indices: tuple[int, ...]
    errors: tuple[str, ...]


def evaluate_script_against_model(
    smt2_src: str, model: ModelInterpretation | str
) -> ModelCheckResult:
    """Verify every active assertion in `smt2_src` evaluates to True under `model`."""
    script = parse_smt2_script(smt2_src)
    interp = parse_model_response(model, script) if isinstance(model, str) else model
    target_asserts = (
        script.check_sat_snapshots[-1]
        if script.check_sat_snapshots
        else script.assertions
    )
    ev = Evaluator(script, interp)
    failed: list[int] = []
    errors: list[str] = []
    for idx, expr in enumerate(target_asserts):
        try:
            res = ev.eval_term(expr, {})
            if res is not True:
                failed.append(idx)
                errors.append(f"assertion[{idx}] evaluated to {res!r}: {format_sexpr(expr)}")
        except (Smt2EvalError, Smt2SyntaxError) as exc:
            failed.append(idx)
            errors.append(f"assertion[{idx}] error: {exc}")
    return ModelCheckResult(
        ok=(len(failed) == 0),
        checked_assertions=len(target_asserts),
        failed_indices=tuple(failed),
        errors=tuple(errors),
    )


_SMT_RESERVED_HEADS = frozenset(
    {
        "set-logic",
        "set-info",
        "set-option",
        "declare-sort",
        "define-sort",
        "declare-const",
        "declare-fun",
        "define-const",
        "define-fun",
        "declare-datatype",
        "declare-datatypes",
        "assert",
        "push",
        "pop",
        "reset",
        "reset-assertions",
        "check-sat",
        "check-sat-assuming",
        "get-model",
        "get-value",
        "get-proof",
        "get-info",
        "echo",
        "exit",
        "Bool",
        "Int",
        "Real",
        "BitVec",
        "Array",
        "par",
        "as",
        "const",
        "_",
        "!",
        "let",
        "forall",
        "exists",
        "match",
        "true",
        "false",
        "and",
        "or",
        "not",
        "xor",
        "=>",
        "=",
        "distinct",
        "ite",
        "+",
        "-",
        "*",
        "/",
        "div",
        "mod",
        "div_total",
        "mod_total",
        "/_total",
        "abs",
        "<=",
        "<",
        ">=",
        ">",
        "to_real",
        "to_int",
        "is_int",
        "divisible",
        "is",
        "select",
        "store",
        "int.pow2",
        "int.log2",
        "int.is_pow2",
        ":pattern",
        ":named",
    }
    | BV_OPS_SIMPLE
    | BV_OPS_INDEXED
)


def normalized_ast_sha256(smt2_src: str) -> str:
    """Compute SHA-256 of comment/metadata-stripped, alpha-normalized SMT-LIB2 AST."""
    sexprs = parse_sexprs(smt2_src)
    global_map: dict[str, str] = {}

    def canon_sym(name: str, local_map: dict[str, str], declare: bool = False) -> str:
        if name in local_map:
            return local_map[name]
        if name in _SMT_RESERVED_HEADS or name.isdigit() or "." in name:
            return name
        if name.startswith("#b") or name.startswith("#x"):
            return name
        if name.startswith("bv") and name[2:].isdigit():
            return name
        if name in global_map:
            return global_map[name]
        if declare:
            tok = f"G{len(global_map)}"
            global_map[name] = tok
            return tok
        tok = f"G{len(global_map)}"
        global_map[name] = tok
        return tok

    def norm_expr(expr: Any, local_map: dict[str, str]) -> Any:
        if isinstance(expr, StrLit):
            return f'"{expr.text}"'
        if isinstance(expr, Keyword):
            return expr.name
        if is_sym(expr):
            return canon_sym(sym_name(expr), local_map)
        if not isinstance(expr, list) or not expr:
            return expr
        head = sym_name(expr[0]) if is_sym(expr[0]) else None
        if head in ("set-info", "set-option", "echo"):
            return None
        if head == "!" and len(expr) >= 2:
            # Strip :named metadata while keeping underlying term (and :pattern terms).
            return norm_expr(expr[1], local_map)
        if head in ("declare-const", "declare-fun", "declare-sort") and len(expr) >= 2:
            cname = canon_sym(sym_name(expr[1]), local_map, declare=True)
            return [head, cname] + [norm_expr(x, local_map) for x in expr[2:]]
        if head in ("define-fun", "define-const") and len(expr) >= 4:
            cname = canon_sym(sym_name(expr[1]), local_map, declare=True)
            if head == "define-const":
                return [head, cname, norm_expr(expr[2], local_map), norm_expr(expr[3], local_map)]
            lmap = dict(local_map)
            params = []
            for p in expr[2]:
                pname = f"L{len(lmap)}"
                lmap[sym_name(p[0])] = pname
                params.append([pname, norm_expr(p[1], local_map)])
            return [head, cname, params, norm_expr(expr[3], local_map), norm_expr(expr[4], lmap)]
        if head == "let" and len(expr) == 3:
            lmap = dict(local_map)
            binds = []
            for b in expr[1]:
                bval = norm_expr(b[1], local_map)
                bname = f"L{len(lmap)}"
                lmap[sym_name(b[0])] = bname
                binds.append([bname, bval])
            return ["let", binds, norm_expr(expr[2], lmap)]
        if head in ("forall", "exists") and len(expr) == 3:
            lmap = dict(local_map)
            binds = []
            for b in expr[1]:
                bname = f"L{len(lmap)}"
                lmap[sym_name(b[0])] = bname
                binds.append([bname, norm_expr(b[1], local_map)])
            return [head, binds, norm_expr(expr[2], lmap)]
        if head in ("declare-datatype", "declare-datatypes"):
            return [head] + [norm_expr(x, local_map) for x in expr[1:]]
        return [norm_expr(x, local_map) for x in expr]

    normalized_cmds = []
    for cmd in sexprs:
        nc = norm_expr(cmd, {})
        if nc is not None:
            normalized_cmds.append(nc)
    payload = json.dumps(normalized_cmds, separators=(",", ":"), sort_keys=False).encode("utf-8")
    return hashlib.sha256(payload).hexdigest()


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Zero-trust SMT-LIB2 model evaluator.")
    ap.add_argument("--smt2", type=Path, required=True, help="Input .smt2 path")
    ap.add_argument("--model", type=Path, help="SMT-LIB2 model text file")
    ap.add_argument("--model-bin", type=Path, help="Sundance binary SATM/BVMD model file")
    ap.add_argument("--syms", nargs="*", default=[], help="Ordered symbol names for --model-bin")
    ap.add_argument("--check-syntax", action="store_true", help="Only validate SMT-LIB2 parsing")
    ap.add_argument("--norm-hash", action="store_true", help="Print normalized AST SHA-256")
    args = ap.parse_args(argv)

    src = args.smt2.read_text(encoding="utf-8")
    if args.norm_hash:
        print(normalized_ast_sha256(src))
        return 0
    script = parse_smt2_script(src)
    if args.check_syntax:
        print(
            json.dumps(
                {
                    "ok": True,
                    "logic": script.logic,
                    "assertions": len(script.assertions),
                    "check_sat_count": len(script.check_sat_snapshots),
                }
            )
        )
        return 0
    if args.model_bin is not None:
        interp = decode_binary_model(args.model_bin.read_bytes(), args.syms)
    elif args.model is not None:
        interp = args.model.read_text(encoding="utf-8")
    else:
        ap.error("provide --model, --model-bin, --check-syntax, or --norm-hash")
    res = evaluate_script_against_model(src, interp)
    print(
        json.dumps(
            {
                "ok": res.ok,
                "checked_assertions": res.checked_assertions,
                "failed_indices": list(res.failed_indices),
                "errors": list(res.errors),
            }
        )
    )
    return 0 if res.ok else 1


if __name__ == "__main__":
    sys.exit(main())
