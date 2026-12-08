#!/usr/bin/env python3
"""Zero-dependency SMT-LIB2 `QF_BV` parser, DAG lowerer, BVP1 codec & evaluator.

Supports standard SMT-LIB 2.6 `QF_BV` scripts (`set-logic`, `set-info`,
`set-option`, `declare-const`, 0-ary `declare-fun`, 0-ary and parameterized
`define-fun`, `define-const`, `let`, `assert`, `push`, `pop`, `reset`,
`reset-assertions`, `check-sat`, `get-model`, `get-value`, `echo`, `exit`) and
lowers quantifier-free Boolean + fixed-width BitVec formulas into LeanQbe's
`BVP1` binary wire format (`LeanQbe/T/Examples/Bitblast/Ref/BVProgInit.lean`).
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass, field
from pathlib import Path
import struct
import sys
from typing import Any, Sequence

BVP1_MAGIC = 0x31505642
BVP1_VERSION = 1
U32_BOUND = 1 << 32
BV_DIMACS_BOUND = 1 << 28

# Exact 32 BVP1 opcodes (`Bitblast/Ref/BVProgInit.lean` & `Src/Header.lean`).
OP_VAR = 0
OP_CONST = 1
OP_EXTRACT = 2
OP_AND = 3
OP_OR = 4
OP_XOR = 5
OP_ADD = 6
OP_MUL = 7
OP_UDIV = 8
OP_UMOD = 9
OP_NOT = 10
OP_ROTL = 11
OP_ROTR = 12
OP_ASHRC = 13
OP_REVERSE = 14
OP_CLZ = 15
OP_CPOP = 16
OP_APPEND = 17
OP_REPLICATE = 18
OP_SHL = 19
OP_USHR = 20
OP_ASHR = 21
OP_EQ = 22
OP_ULT = 23
OP_GETLSBD = 24
OP_BCONST = 25
OP_BNOT = 26
OP_GATE_AND = 27
OP_GATE_XOR = 28
OP_GATE_BEQ = 29
OP_GATE_OR = 30
OP_ITE = 31


class Smt2Error(ValueError):
    """Syntax or type error in an SMT-LIB2 `QF_BV` input."""


class UnsupportedSmt2Error(Smt2Error):
    """Construct outside the supported quantifier-free `QF_BV` subset."""


@dataclass(frozen=True)
class Sort:
    """SMT-LIB2 `QF_BV` sort (`Bool` or `(_ BitVec width)`)."""

    is_bv: bool
    width: int = 0

    def __str__(self) -> str:
        return f"(_ BitVec {self.width})" if self.is_bv else "Bool"


SORT_BOOL = Sort(is_bv=False, width=0)


def sort_bv(width: int) -> Sort:
    if width < 1 or width >= BV_DIMACS_BOUND:
        raise Smt2Error(f"invalid BitVec width: {width}")
    return Sort(is_bv=True, width=width)


@dataclass(frozen=True)
class StrLit:
    """SMT-LIB2 string literal token."""

    text: str


@dataclass(frozen=True)
class AstNode:
    """Hash-consed SMT-LIB2 `QF_BV` DAG node."""

    uid: int
    op: str
    sort: Sort
    args: tuple[AstNode, ...] = ()
    params: tuple[int | str, ...] = ()


@dataclass(frozen=True)
class DeclaredVar:
    """Declared symbolic constant (`declare-const` or 0-ary `declare-fun`)."""

    bv_idx: int
    name: str
    sort: Sort


@dataclass(frozen=True)
class VarSlot:
    """Encoded `BVP1` variable table entry with 1-based `atom_base` bit offset."""

    slot: int
    bv_idx: int
    name: str
    sort: Sort
    width: int
    atom_base: int


@dataclass(frozen=True)
class MacroDef:
    """Parameterized non-recursive `define-fun` macro."""

    name: str
    params: tuple[tuple[str, Sort], ...]
    ret_sort: Sort
    body_sexpr: Any
    globals_snapshot: dict[str, AstNode | MacroDef]


@dataclass
class EncodedBvp1:
    """Serialized `BVP1` problem plus variable metadata & reference AST."""

    words: list[int]
    bvp1_bytes: bytes
    var_slots: list[VarSlot]
    declared_vars: list[DeclaredVar]
    assertions: list[AstNode]
    n_vars: int
    n_nodes: int
    n_cwords: int
    root: int
    total_atom_bits: int
    is_miter: bool
    has_mul: bool
    expected_status: str | None = None


@dataclass
class ScriptAction:
    """Ordered command action in an SMT-LIB2 script."""

    kind: str  # "check-sat" | "get-model" | "get-value" | "echo"
    encoded: EncodedBvp1 | None = None
    value_exprs: list[tuple[str, AstNode]] = field(default_factory=list)
    echo_text: str = ""


@dataclass
class CheckSatQuery:
    """Single `(check-sat)` query extracted from an SMT-LIB2 script."""

    index: int
    encoded: EncodedBvp1


@dataclass
class Smt2Script:
    """Parsed SMT-LIB2 script with all `(check-sat)` queries and actions."""

    logic: str | None
    info: dict[str, str]
    options: dict[str, str]
    queries: list[CheckSatQuery]
    actions: list[ScriptAction]


def tokenize_smt2(src: str) -> list[str | StrLit]:
    """Tokenize SMT-LIB 2.6 source into `(`, `)`, strings, and symbol atoms."""
    tokens: list[str | StrLit] = []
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
                raise Smt2Error("unterminated string literal")
            tokens.append(StrLit("".join(chars)))
            continue
        if ch == "|":
            end = src.find("|", i + 1)
            if end < 0:
                raise Smt2Error("unterminated quoted symbol '|...|'")
            sym = src[i + 1 : end]
            if "\\" in sym:
                raise Smt2Error("backslash is disallowed in quoted symbol")
            tokens.append(sym)
            i = end + 1
            continue
        start = i
        while i < n and src[i] not in " \t\r\n();\"|":
            i += 1
        tokens.append(src[start:i])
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
                raise Smt2Error("unexpected ')'")
            done = stack.pop()
            stack[-1].append(done)
        else:
            stack[-1].append(tok)
    if len(stack) != 1:
        raise Smt2Error("unclosed '(' in SMT-LIB2 input")
    return stack[0]


def sexpr_to_str(sexpr: Any) -> str:
    """Format a parsed S-expression back to compact SMT-LIB2 text."""
    if isinstance(sexpr, StrLit):
        esc = sexpr.text.replace('"', '""')
        return f'"{esc}"'
    if isinstance(sexpr, str):
        return sexpr
    if isinstance(sexpr, list):
        return "(" + " ".join(sexpr_to_str(x) for x in sexpr) + ")"
    return str(sexpr)


class ExprArena:
    """Hash-consing arena for SMT-LIB2 `QF_BV` AST nodes."""

    def __init__(self) -> None:
        self._table: dict[tuple[Any, ...], AstNode] = {}
        self._nodes: list[AstNode] = []

    def mk(
        self,
        op: str,
        sort: Sort,
        args: Sequence[AstNode] = (),
        params: Sequence[int | str] = (),
    ) -> AstNode:
        t_args = tuple(args)
        t_params = tuple(params)
        key = (op, sort, tuple(a.uid for a in t_args), t_params)
        existing = self._table.get(key)
        if existing is not None:
            return existing
        node = AstNode(
            uid=len(self._nodes),
            op=op,
            sort=sort,
            args=t_args,
            params=t_params,
        )
        self._nodes.append(node)
        self._table[key] = node
        return node

    def bool_const(self, val: bool) -> AstNode:
        return self.mk("bconst", SORT_BOOL, (), (1 if val else 0,))

    def bv_const(self, val: int, width: int) -> AstNode:
        masked = val & ((1 << width) - 1)
        return self.mk("bvconst", sort_bv(width), (), (masked,))


def _parse_uint(tok: Any, ctx: str) -> int:
    if not isinstance(tok, str) or not tok.isdigit():
        raise Smt2Error(f"expected non-negative integer in {ctx}, got {tok!r}")
    return int(tok, 10)


def _parse_sort(sexpr: Any) -> Sort:
    if sexpr == "Bool":
        return SORT_BOOL
    if (
        isinstance(sexpr, list)
        and len(sexpr) == 3
        and sexpr[0] == "_"
        and sexpr[1] == "BitVec"
    ):
        w = _parse_uint(sexpr[2], "(_ BitVec w)")
        return sort_bv(w)
    raise UnsupportedSmt2Error(f"unsupported sort in QF_BV: {sexpr_to_str(sexpr)}")


@dataclass
class _ScopeFrame:
    vars_len: int
    assertions_len: int
    globals_snapshot: dict[str, AstNode | MacroDef]


class _ScriptBuilder:
    """Stateful SMT-LIB2 `QF_BV` script elaborator."""

    def __init__(self) -> None:
        self.arena = ExprArena()
        self.logic: str | None = None
        self.info: dict[str, str] = {}
        self.options: dict[str, str] = {}
        self.declared_vars: list[DeclaredVar] = []
        self.globals: dict[str, AstNode | MacroDef] = {}
        self.assertions: list[AstNode] = []
        self.frames: list[_ScopeFrame] = []
        self.queries: list[CheckSatQuery] = []
        self.actions: list[ScriptAction] = []

    def reset_all(self) -> None:
        self.logic = None
        self.info.clear()
        self.options.clear()
        self.declared_vars.clear()
        self.globals.clear()
        self.assertions.clear()
        self.frames.clear()

    def declare_var(self, name: str, sort: Sort) -> AstNode:
        if not isinstance(name, str) or not name:
            raise Smt2Error(f"invalid identifier: {name!r}")
        bv_idx = len(self.declared_vars)
        dv = DeclaredVar(bv_idx=bv_idx, name=name, sort=sort)
        self.declared_vars.append(dv)
        node = self.arena.mk("var", sort, (), (bv_idx, name))
        self.globals[name] = node
        return node

    def elaborate_term(
        self,
        sexpr: Any,
        local_env: dict[str, AstNode] | None = None,
        globals_env: dict[str, AstNode | MacroDef] | None = None,
    ) -> AstNode:
        """Elaborate an S-expression into a typed, hash-consed `AstNode`."""
        env_stack: list[dict[str, AstNode]] = []
        if local_env:
            env_stack.append(dict(local_env))
        cur_globals: dict[str, AstNode | MacroDef] = (
            self.globals if globals_env is None else globals_env
        )

        def lookup(sym: str) -> AstNode | None:
            for frame in reversed(env_stack):
                if sym in frame:
                    return frame[sym]
            g = cur_globals.get(sym)
            return g if isinstance(g, AstNode) else None

        # Explicit iterative worklist so deeply nested `let`s never overflow Python stack.
        # Tasks are `("EVAL", sexpr)`, `("POP_ENV",)`, `("RESTORE_ENV", env, globs)`,
        # `("BIND_LET", names, body)`, `("CALL_MACRO", mdef)`, or `("APPLY", head, argc)`.
        val_stack: list[AstNode] = []
        work: list[tuple[Any, ...]] = [("EVAL", sexpr)]

        while work:
            task = work.pop()
            tag = task[0]

            if tag == "POP_ENV":
                env_stack.pop()
                continue

            if tag == "RESTORE_ENV":
                env_stack = task[1]
                cur_globals = task[2]
                continue

            if tag == "BIND_LET":
                names: list[str] = task[1]
                body_s = task[2]
                k = len(names)
                bound_vals = val_stack[-k:] if k > 0 else []
                if k > 0:
                    del val_stack[-k:]
                new_frame = {nm: v for nm, v in zip(names, bound_vals)}
                env_stack.append(new_frame)
                work.append(("POP_ENV",))
                work.append(("EVAL", body_s))
                continue

            if tag == "CALL_MACRO":
                mdef: MacroDef = task[1]
                k = len(mdef.params)
                call_args = val_stack[-k:] if k > 0 else []
                if k > 0:
                    del val_stack[-k:]
                for (pnm, psort), aval in zip(mdef.params, call_args):
                    if aval.sort != psort:
                        raise Smt2Error(
                            f"macro '{mdef.name}' param '{pnm}' expects {psort}, got {aval.sort}"
                        )
                m_env = {pnm: aval for (pnm, _), aval in zip(mdef.params, call_args)}
                work.append(("RESTORE_ENV", env_stack, cur_globals))
                env_stack = [m_env]
                cur_globals = mdef.globals_snapshot
                work.append(("EVAL", mdef.body_sexpr))
                continue

            if tag == "APPLY":
                head = task[1]
                argc: int = task[2]
                args = val_stack[-argc:] if argc > 0 else []
                if argc > 0:
                    del val_stack[-argc:]
                val_stack.append(self._apply_op(head, args))
                continue

            # tag == "EVAL"
            cur = task[1]
            if isinstance(cur, StrLit):
                raise Smt2Error(f"unexpected string literal in term: {cur.text!r}")
            if isinstance(cur, str):
                bound = lookup(cur)
                if bound is not None:
                    val_stack.append(bound)
                    continue
                if cur == "true":
                    val_stack.append(self.arena.bool_const(True))
                    continue
                if cur == "false":
                    val_stack.append(self.arena.bool_const(False))
                    continue
                if cur.startswith("#b"):
                    bits = cur[2:]
                    if not bits or any(c not in "01" for c in bits):
                        raise Smt2Error(f"invalid binary literal: {cur}")
                    val_stack.append(self.arena.bv_const(int(bits, 2), len(bits)))
                    continue
                if cur.startswith("#x"):
                    hx = cur[2:]
                    if not hx:
                        raise Smt2Error(f"invalid hex literal: {cur}")
                    try:
                        v = int(hx, 16)
                    except ValueError as exc:
                        raise Smt2Error(f"invalid hex literal: {cur}") from exc
                    val_stack.append(self.arena.bv_const(v, 4 * len(hx)))
                    continue
                raise Smt2Error(f"undeclared symbol: {cur}")

            if not isinstance(cur, list) or not cur:
                raise Smt2Error(f"invalid term S-expression: {sexpr_to_str(cur)}")

            head = cur[0]
            # Indexed literal `(_ bvN w)`
            if (
                head == "_"
                and len(cur) == 3
                and isinstance(cur[1], str)
                and cur[1].startswith("bv")
                and cur[1][2:].isdigit()
            ):
                val = int(cur[1][2:], 10)
                w = _parse_uint(cur[2], "(_ bvN w)")
                val_stack.append(self.arena.bv_const(val, w))
                continue

            # Term annotations `(! term :named foo ...)`
            if head == "!":
                if len(cur) < 3:
                    raise Smt2Error("malformed '!' annotation")
                # Support `:named sym` per SMT-LIB 2.6 by recording after eval if needed,
                # or simply evaluating the underlying term.
                attrs = cur[2:]
                named_sym: str | None = None
                j = 0
                while j < len(attrs):
                    if attrs[j] == ":named" and j + 1 < len(attrs) and isinstance(attrs[j + 1], str):
                        named_sym = attrs[j + 1]
                        j += 2
                    else:
                        j += 2
                if named_sym is not None:
                    sub = self.elaborate_term(
                        cur[1], self._flatten_env(env_stack), cur_globals
                    )
                    self.globals[named_sym] = sub
                    val_stack.append(sub)
                else:
                    work.append(("EVAL", cur[1]))
                continue

            # `(let ((v1 e1) ... (vk ek)) body)`
            if head == "let":
                if len(cur) != 3 or not isinstance(cur[1], list):
                    raise Smt2Error("malformed (let ((x e) ...) body)")
                bind_list = cur[1]
                b_names: list[str] = []
                b_exprs: list[Any] = []
                seen_b: set[str] = set()
                for item in bind_list:
                    if not isinstance(item, list) or len(item) != 2 or not isinstance(item[0], str):
                        raise Smt2Error(f"malformed let binding: {sexpr_to_str(item)}")
                    if item[0] in seen_b:
                        raise Smt2Error(f"duplicate variable '{item[0]}' in same let")
                    seen_b.add(item[0])
                    b_names.append(item[0])
                    b_exprs.append(item[1])
                work.append(("BIND_LET", b_names, cur[2]))
                for be in reversed(b_exprs):
                    work.append(("EVAL", be))
                continue

            if head in ("forall", "exists"):
                raise UnsupportedSmt2Error(
                    f"quantifier '{head}' is outside quantifier-free QF_BV"
                )

            if isinstance(head, str):
                if any(head in fr for fr in env_stack):
                    raise Smt2Error(f"cannot apply non-function symbol '{head}'")
                g_entry = cur_globals.get(head)
                if isinstance(g_entry, MacroDef):
                    if len(cur) - 1 != len(g_entry.params):
                        raise Smt2Error(
                            f"macro '{head}' expects {len(g_entry.params)} args, "
                            f"got {len(cur) - 1}"
                        )
                    work.append(("CALL_MACRO", g_entry))
                    for a_s in reversed(cur[1:]):
                        work.append(("EVAL", a_s))
                    continue
                if lookup(head) is not None and len(cur) > 1:
                    raise Smt2Error(f"cannot apply non-function symbol '{head}'")

            work.append(("APPLY", head, len(cur) - 1))
            for a_s in reversed(cur[1:]):
                work.append(("EVAL", a_s))

        if len(val_stack) != 1:
            raise Smt2Error("internal elaboration stack imbalance")
        return val_stack[0]

    @staticmethod
    def _flatten_env(env_stack: list[dict[str, AstNode]]) -> dict[str, AstNode]:
        merged: dict[str, AstNode] = {}
        for fr in env_stack:
            merged.update(fr)
        return merged

    def _require_bool(self, node: AstNode, op: str) -> None:
        if node.sort != SORT_BOOL:
            raise Smt2Error(f"'{op}' expects Bool operand, got {node.sort}")

    def _require_bv(self, node: AstNode, op: str) -> int:
        if not node.sort.is_bv:
            raise Smt2Error(f"'{op}' expects BitVec operand, got {node.sort}")
        return node.sort.width

    def _require_same_bv(self, a: AstNode, b: AstNode, op: str) -> int:
        wa = self._require_bv(a, op)
        wb = self._require_bv(b, op)
        if wa != wb:
            raise Smt2Error(f"'{op}' width mismatch: {wa} vs {wb}")
        return wa

    def _apply_op(self, head: Any, args: list[AstNode]) -> AstNode:
        arena = self.arena
        # Indexed operators `((_ op idx...) arg...)`
        if isinstance(head, list):
            if not head or head[0] != "_" or len(head) < 3 or not isinstance(head[1], str):
                raise Smt2Error(f"malformed indexed operator: {sexpr_to_str(head)}")
            iop = head[1]
            if iop == "extract":
                if len(head) != 4 or len(args) != 1:
                    raise Smt2Error("extract expects ((_ extract hi lo) x)")
                hi = _parse_uint(head[2], "extract hi")
                lo = _parse_uint(head[3], "extract lo")
                w = self._require_bv(args[0], "extract")
                if lo > hi or hi >= w:
                    raise Smt2Error(f"extract [{hi}:{lo}] out of bounds for width {w}")
                return arena.mk("extract", sort_bv(hi - lo + 1), (args[0],), (hi, lo))
            if iop in ("zero_extend", "sign_extend"):
                if len(head) != 3 or len(args) != 1:
                    raise Smt2Error(f"{iop} expects ((_ {iop} k) x)")
                k = _parse_uint(head[2], iop)
                w = self._require_bv(args[0], iop)
                if k == 0:
                    return args[0]
                return arena.mk(iop, sort_bv(w + k), (args[0],), (k,))
            if iop in ("rotate_left", "rotate_right"):
                if len(head) != 3 or len(args) != 1:
                    raise Smt2Error(f"{iop} expects ((_ {iop} n) x)")
                n = _parse_uint(head[2], iop)
                w = self._require_bv(args[0], iop)
                r = n % w
                if r == 0:
                    return args[0]
                return arena.mk(iop, sort_bv(w), (args[0],), (r,))
            if iop == "repeat":
                if len(head) != 3 or len(args) != 1:
                    raise Smt2Error("repeat expects ((_ repeat n) x)")
                n = _parse_uint(head[2], "repeat")
                if n < 1:
                    raise Smt2Error("repeat count must be >= 1")
                w = self._require_bv(args[0], "repeat")
                if n == 1:
                    return args[0]
                return arena.mk("repeat", sort_bv(w * n), (args[0],), (n,))
            raise UnsupportedSmt2Error(f"unsupported indexed operator: {sexpr_to_str(head)}")

        if not isinstance(head, str):
            raise Smt2Error(f"invalid operator head: {sexpr_to_str(head)}")

        # Core Boolean operators
        if head == "not":
            if len(args) != 1:
                raise Smt2Error("'not' expects 1 argument")
            self._require_bool(args[0], "not")
            return arena.mk("not", SORT_BOOL, (args[0],))

        if head in ("and", "or", "xor"):
            if len(args) < 1:
                raise Smt2Error(f"'{head}' expects >= 1 arguments")
            for a in args:
                self._require_bool(a, head)
            acc = args[0]
            for nxt in args[1:]:
                acc = arena.mk(head, SORT_BOOL, (acc, nxt))
            return acc

        if head == "=>":
            if len(args) < 2:
                raise Smt2Error("'=>' expects >= 2 arguments")
            for a in args:
                self._require_bool(a, "=>")
            acc = args[-1]
            for lhs in reversed(args[:-1]):
                neg_l = arena.mk("not", SORT_BOOL, (lhs,))
                acc = arena.mk("or", SORT_BOOL, (neg_l, acc))
            return acc

        if head == "=":
            if len(args) < 2:
                raise Smt2Error("'=' expects >= 2 arguments")
            s0 = args[0].sort
            for a in args[1:]:
                if a.sort != s0:
                    raise Smt2Error(f"'=' sort mismatch: {s0} vs {a.sort}")
            eq_op = "bveq" if s0.is_bv else "beq"
            terms = [
                arena.mk(eq_op, SORT_BOOL, (args[i], args[i + 1]))
                for i in range(len(args) - 1)
            ]
            acc = terms[0]
            for nxt in terms[1:]:
                acc = arena.mk("and", SORT_BOOL, (acc, nxt))
            return acc

        if head == "distinct":
            if len(args) < 2:
                raise Smt2Error("'distinct' expects >= 2 arguments")
            s0 = args[0].sort
            for a in args[1:]:
                if a.sort != s0:
                    raise Smt2Error(f"'distinct' sort mismatch: {s0} vs {a.sort}")
            eq_op = "bveq" if s0.is_bv else "beq"
            neqs: list[AstNode] = []
            for i in range(len(args)):
                for j in range(i + 1, len(args)):
                    eq_ij = arena.mk(eq_op, SORT_BOOL, (args[i], args[j]))
                    neqs.append(arena.mk("not", SORT_BOOL, (eq_ij,)))
            acc = neqs[0]
            for nxt in neqs[1:]:
                acc = arena.mk("and", SORT_BOOL, (acc, nxt))
            return acc

        if head == "ite":
            if len(args) != 3:
                raise Smt2Error("'ite' expects 3 arguments")
            self._require_bool(args[0], "ite")
            if args[1].sort != args[2].sort:
                raise Smt2Error(f"'ite' branch sort mismatch: {args[1].sort} vs {args[2].sort}")
            op_nm = "bvite" if args[1].sort.is_bv else "ite"
            return arena.mk(op_nm, args[1].sort, (args[0], args[1], args[2]))

        # Unary BitVec operators
        if head in ("bvnot", "bvneg", "bvclz", "bvcpop", "bvbitrev"):
            if len(args) != 1:
                raise Smt2Error(f"'{head}' expects 1 argument")
            w = self._require_bv(args[0], head)
            return arena.mk(head, sort_bv(w), (args[0],))

        # Left-associative BitVec operators
        if head in ("bvand", "bvor", "bvxor", "bvadd", "bvmul", "bvsub", "bvxnor"):
            if len(args) < 2:
                raise Smt2Error(f"'{head}' expects >= 2 arguments")
            w = self._require_bv(args[0], head)
            acc = args[0]
            for nxt in args[1:]:
                self._require_same_bv(acc, nxt, head)
                if head == "bvxnor":
                    xr = arena.mk("bvxor", sort_bv(w), (acc, nxt))
                    acc = arena.mk("bvnot", sort_bv(w), (xr,))
                else:
                    acc = arena.mk(head, sort_bv(w), (acc, nxt))
            return acc

        if head in ("bvnand", "bvnor"):
            if len(args) != 2:
                raise Smt2Error(f"'{head}' expects 2 arguments")
            w = self._require_same_bv(args[0], args[1], head)
            base_op = "bvand" if head == "bvnand" else "bvor"
            inner = arena.mk(base_op, sort_bv(w), (args[0], args[1]))
            return arena.mk("bvnot", sort_bv(w), (inner,))

        if head == "bvcomp":
            if len(args) != 2:
                raise Smt2Error("'bvcomp' expects 2 arguments")
            self._require_same_bv(args[0], args[1], "bvcomp")
            eq_b = arena.mk("bveq", SORT_BOOL, (args[0], args[1]))
            return arena.mk(
                "bvite",
                sort_bv(1),
                (eq_b, arena.bv_const(1, 1), arena.bv_const(0, 1)),
            )

        # Binary non-associative BitVec operators
        if head in (
            "bvudiv",
            "bvurem",
            "bvsdiv",
            "bvsrem",
            "bvsmod",
            "bvshl",
            "bvlshr",
            "bvashr",
        ):
            if len(args) != 2:
                raise Smt2Error(f"'{head}' expects 2 arguments")
            w = self._require_same_bv(args[0], args[1], head)
            return arena.mk(head, sort_bv(w), (args[0], args[1]))

        if head == "concat":
            if len(args) < 2:
                raise Smt2Error("'concat' expects >= 2 arguments")
            acc = args[0]
            self._require_bv(acc, "concat")
            for nxt in args[1:]:
                wn = self._require_bv(nxt, "concat")
                acc = arena.mk("concat", sort_bv(acc.sort.width + wn), (acc, nxt))
            return acc

        # BitVec comparison predicates
        if head in (
            "bvult",
            "bvule",
            "bvugt",
            "bvuge",
            "bvslt",
            "bvsle",
            "bvsgt",
            "bvsge",
        ):
            if len(args) != 2:
                raise Smt2Error(f"'{head}' expects 2 arguments")
            self._require_same_bv(args[0], args[1], head)
            a, b = args[0], args[1]
            if head == "bvult":
                return arena.mk("bvult", SORT_BOOL, (a, b))
            if head == "bvugt":
                return arena.mk("bvult", SORT_BOOL, (b, a))
            if head == "bvule":
                return arena.mk("not", SORT_BOOL, (arena.mk("bvult", SORT_BOOL, (b, a)),))
            if head == "bvuge":
                return arena.mk("not", SORT_BOOL, (arena.mk("bvult", SORT_BOOL, (a, b)),))
            if head == "bvslt":
                return arena.mk("bvslt", SORT_BOOL, (a, b))
            if head == "bvsgt":
                return arena.mk("bvslt", SORT_BOOL, (b, a))
            if head == "bvsle":
                return arena.mk("not", SORT_BOOL, (arena.mk("bvslt", SORT_BOOL, (b, a)),))
            return arena.mk("not", SORT_BOOL, (arena.mk("bvslt", SORT_BOOL, (a, b)),))

        # SMT-LIB 2.7 overflow predicates
        if head == "bvnego":
            if len(args) != 1:
                raise Smt2Error("'bvnego' expects 1 argument")
            w = self._require_bv(args[0], "bvnego")
            int_min = arena.bv_const(1 << (w - 1), w)
            return arena.mk("bveq", SORT_BOOL, (args[0], int_min))

        if head == "bvsdivo":
            if len(args) != 2:
                raise Smt2Error("'bvsdivo' expects 2 arguments")
            w = self._require_same_bv(args[0], args[1], "bvsdivo")
            int_min = arena.bv_const(1 << (w - 1), w)
            neg_one = arena.bv_const((1 << w) - 1, w)
            return arena.mk(
                "and",
                SORT_BOOL,
                (
                    arena.mk("bveq", SORT_BOOL, (args[0], int_min)),
                    arena.mk("bveq", SORT_BOOL, (args[1], neg_one)),
                ),
            )

        if head in ("bvuaddo", "bvusubo", "bvsaddo", "bvssubo"):
            if len(args) != 2:
                raise Smt2Error(f"'{head}' expects 2 arguments")
            w = self._require_same_bv(args[0], args[1], head)
            if head == "bvuaddo":
                s = arena.mk("bvadd", sort_bv(w), (args[0], args[1]))
                return arena.mk("bvult", SORT_BOOL, (s, args[0]))
            if head == "bvusubo":
                return arena.mk("bvult", SORT_BOOL, (args[0], args[1]))
            ext_a = arena.mk("sign_extend", sort_bv(w + 1), (args[0],), (1,))
            ext_b = arena.mk("sign_extend", sort_bv(w + 1), (args[1],), (1,))
            op2 = "bvadd" if head == "bvsaddo" else "bvsub"
            res = arena.mk(op2, sort_bv(w + 1), (ext_a, ext_b))
            hi_b = arena.mk("extract", sort_bv(1), (res,), (w, w))
            lo_b = arena.mk("extract", sort_bv(1), (res,), (w - 1, w - 1))
            return arena.mk("not", SORT_BOOL, (arena.mk("bveq", SORT_BOOL, (hi_b, lo_b)),))

        raise UnsupportedSmt2Error(f"unsupported operator in QF_BV: '{head}'")

    def run_commands(self, cmds: list[Any]) -> Smt2Script:
        """Execute top-level SMT-LIB2 commands and build queries/actions."""
        for cmd in cmds:
            if not isinstance(cmd, list) or not cmd or not isinstance(cmd[0], str):
                raise Smt2Error(f"malformed SMT-LIB2 command: {sexpr_to_str(cmd)}")
            op = cmd[0]

            if op == "set-logic":
                if len(cmd) != 2 or not isinstance(cmd[1], str):
                    raise Smt2Error("malformed (set-logic <symbol>)")
                logic = cmd[1]
                if logic not in ("QF_BV", "ALL", "QF_ABV", "QF_UFBV"):
                    raise UnsupportedSmt2Error(
                        f"unsupported logic '{logic}' (VibeBV supports QF_BV)"
                    )
                self.logic = logic

            elif op == "set-info":
                if len(cmd) != 3 or not isinstance(cmd[1], str):
                    raise Smt2Error("malformed (set-info :kw val)")
                val_s = cmd[2].text if isinstance(cmd[2], StrLit) else sexpr_to_str(cmd[2])
                self.info[cmd[1]] = val_s

            elif op == "set-option":
                if len(cmd) != 3 or not isinstance(cmd[1], str):
                    raise Smt2Error("malformed (set-option :kw val)")
                val_s = cmd[2].text if isinstance(cmd[2], StrLit) else sexpr_to_str(cmd[2])
                self.options[cmd[1]] = val_s

            elif op == "declare-sort":
                raise UnsupportedSmt2Error("uninterpreted sorts are outside QF_BV")

            elif op == "declare-const":
                if len(cmd) != 3 or not isinstance(cmd[1], str):
                    raise Smt2Error("malformed (declare-const name Sort)")
                self.declare_var(cmd[1], _parse_sort(cmd[2]))

            elif op == "declare-fun":
                if len(cmd) != 4 or not isinstance(cmd[1], str) or not isinstance(cmd[2], list):
                    raise Smt2Error("malformed (declare-fun name (Sorts...) Sort)")
                if len(cmd[2]) > 0:
                    raise UnsupportedSmt2Error(
                        f"non-0-ary uninterpreted function '{cmd[1]}' requires QF_UFBV"
                    )
                self.declare_var(cmd[1], _parse_sort(cmd[3]))

            elif op == "define-const":
                if len(cmd) != 4 or not isinstance(cmd[1], str):
                    raise Smt2Error("malformed (define-const name Sort body)")
                sort = _parse_sort(cmd[2])
                body = self.elaborate_term(cmd[3])
                if body.sort != sort:
                    raise Smt2Error(
                        f"define-const '{cmd[1]}' sort mismatch: declared {sort}, got {body.sort}"
                    )
                self.globals[cmd[1]] = body

            elif op == "define-fun":
                if len(cmd) != 5 or not isinstance(cmd[1], str) or not isinstance(cmd[2], list):
                    raise Smt2Error("malformed (define-fun name ((p Sort)...) Sort body)")
                name = cmd[1]
                params_parsed: list[tuple[str, Sort]] = []
                seen_p: set[str] = set()
                for p in cmd[2]:
                    if not isinstance(p, list) or len(p) != 2 or not isinstance(p[0], str):
                        raise Smt2Error(f"malformed define-fun param: {sexpr_to_str(p)}")
                    if p[0] in seen_p:
                        raise Smt2Error(f"duplicate param '{p[0]}' in define-fun '{name}'")
                    seen_p.add(p[0])
                    params_parsed.append((p[0], _parse_sort(p[1])))
                ret_sort = _parse_sort(cmd[3])
                if not params_parsed:
                    body = self.elaborate_term(cmd[4])
                    if body.sort != ret_sort:
                        raise Smt2Error(
                            f"define-fun '{name}' sort mismatch: declared {ret_sort}, "
                            f"got {body.sort}"
                        )
                    self.globals[name] = body
                else:
                    # Snapshot lexical globals at definition time (SMT-LIB 2.6 §4.2.3:
                    # `define-fun` is non-recursive and lexically scoped).
                    globals_snap = dict(self.globals)
                    # Typecheck macro body once against fresh placeholder parameter nodes.
                    dummy_env = {
                        pnm: self.arena.mk("param_chk", ps, (), (idx, pnm))
                        for idx, (pnm, ps) in enumerate(params_parsed)
                    }
                    chk = self.elaborate_term(cmd[4], dummy_env, globals_snap)
                    if chk.sort != ret_sort:
                        raise Smt2Error(
                            f"define-fun '{name}' sort mismatch: declared {ret_sort}, "
                            f"got {chk.sort}"
                        )
                    self.globals[name] = MacroDef(
                        name=name,
                        params=tuple(params_parsed),
                        ret_sort=ret_sort,
                        body_sexpr=cmd[4],
                        globals_snapshot=globals_snap,
                    )

            elif op == "assert":
                if len(cmd) != 2:
                    raise Smt2Error("malformed (assert term)")
                term = self.elaborate_term(cmd[1])
                self._require_bool(term, "assert")
                self.assertions.append(term)

            elif op == "push":
                cnt = 1 if len(cmd) == 1 else _parse_uint(cmd[1], "push")
                for _ in range(cnt):
                    self.frames.append(
                        _ScopeFrame(
                            vars_len=len(self.declared_vars),
                            assertions_len=len(self.assertions),
                            globals_snapshot=dict(self.globals),
                        )
                    )

            elif op == "pop":
                cnt = 1 if len(cmd) == 1 else _parse_uint(cmd[1], "pop")
                if cnt > len(self.frames):
                    raise Smt2Error(f"cannot pop {cnt} frames (only {len(self.frames)} active)")
                for _ in range(cnt):
                    fr = self.frames.pop()
                    del self.declared_vars[fr.vars_len :]
                    del self.assertions[fr.assertions_len :]
                    self.globals = fr.globals_snapshot

            elif op == "reset-assertions":
                self.assertions.clear()
                for fr in self.frames:
                    fr.assertions_len = 0

            elif op == "reset":
                self.reset_all()

            elif op == "check-sat":
                if len(cmd) != 1:
                    raise UnsupportedSmt2Error("check-sat with assumptions not supported")
                status = self.info.get(":status")
                enc = lower_assertions_to_bvp1(
                    self.arena,
                    list(self.assertions),
                    list(self.declared_vars),
                    expected_status=status if status in ("sat", "unsat") else None,
                )
                q = CheckSatQuery(index=len(self.queries), encoded=enc)
                self.queries.append(q)
                self.actions.append(ScriptAction(kind="check-sat", encoded=enc))

            elif op == "get-model":
                self.actions.append(ScriptAction(kind="get-model"))

            elif op == "get-value":
                if len(cmd) != 2 or not isinstance(cmd[1], list) or not cmd[1]:
                    raise Smt2Error("malformed (get-value (t1 ...))")
                pairs = [(sexpr_to_str(s), self.elaborate_term(s)) for s in cmd[1]]
                self.actions.append(ScriptAction(kind="get-value", value_exprs=pairs))

            elif op == "echo":
                if len(cmd) != 2:
                    raise Smt2Error("malformed (echo \"...\")")
                msg = cmd[1].text if isinstance(cmd[1], StrLit) else sexpr_to_str(cmd[1])
                self.actions.append(ScriptAction(kind="echo", echo_text=msg))

            elif op in ("get-info", "get-option"):
                continue

            elif op == "exit":
                break

            else:
                raise UnsupportedSmt2Error(f"unsupported SMT-LIB2 command: '{op}'")

        return Smt2Script(
            logic=self.logic,
            info=dict(self.info),
            options=dict(self.options),
            queries=self.queries,
            actions=self.actions,
        )


class _Bvp1Emitter:
    """DAG-sharing serializer from `AstNode`s to canonical `BVP1` words."""

    def __init__(self, declared_vars: list[DeclaredVar]) -> None:
        self._decl_by_idx = {dv.bv_idx: dv for dv in declared_vars}
        self.var_slots: list[VarSlot] = []
        self._slot_by_bv_idx: dict[int, int] = {}
        self.total_atom_bits = 0
        self.cwords: list[int] = []
        self._const_cache: dict[tuple[int, int], int] = {}
        self.nodes: list[tuple[int, int, int, int, int]] = []
        self._node_dedup: dict[tuple[int, int, int, int, int], int] = {}
        self._bv_memo: dict[int, int] = {}
        self._bool_memo: dict[int, int] = {}
        self._bv1_bool_memo: dict[int, int] = {}
        self.has_mul = False

    def emit_node(self, op: int, w: int, a: int, b: int = 0, c: int = 0) -> int:
        if op == OP_MUL:
            self.has_mul = True
        for x in (op, w, a, b, c):
            if x < 0 or x >= U32_BOUND:
                raise Smt2Error(f"BVP1 word out of u32 range: {x}")
        key = (op, w, a, b, c)
        existing = self._node_dedup.get(key)
        if existing is not None:
            return existing
        idx = len(self.nodes)
        if idx >= U32_BOUND:
            raise Smt2Error("BVP1 node count exceeds u32 bound")
        self.nodes.append(key)
        self._node_dedup[key] = idx
        return idx

    def emit_var(self, bv_idx: int, width: int) -> int:
        slot = self._slot_by_bv_idx.get(bv_idx)
        if slot is None:
            if self.total_atom_bits + width >= BV_DIMACS_BOUND - 1:
                raise Smt2Error("total BitVec variable bits exceed BV_DIMACS_BOUND")
            slot = len(self.var_slots)
            dv = self._decl_by_idx[bv_idx]
            atom_base = 1 + self.total_atom_bits
            self.var_slots.append(
                VarSlot(
                    slot=slot,
                    bv_idx=bv_idx,
                    name=dv.name,
                    sort=dv.sort,
                    width=width,
                    atom_base=atom_base,
                )
            )
            self._slot_by_bv_idx[bv_idx] = slot
            self.total_atom_bits += width
        return self.emit_node(OP_VAR, width, slot, 0, 0)

    def emit_const(self, val: int, width: int) -> int:
        masked = val & ((1 << width) - 1)
        ck = (width, masked)
        cached = self._const_cache.get(ck)
        if cached is not None:
            return cached
        nw = (width + 31) // 32
        off = len(self.cwords)
        tmp = masked
        for _ in range(nw):
            self.cwords.append(tmp & 0xFFFFFFFF)
            tmp >>= 32
        if len(self.cwords) >= U32_BOUND:
            raise Smt2Error("BVP1 constant word pool exceeds u32 bound")
        idx = self.emit_node(OP_CONST, width, off, 0, 0)
        self._const_cache[ck] = idx
        return idx

    def _emit_bv_neg(self, w: int, x_idx: int) -> int:
        nx = self.emit_node(OP_NOT, w, x_idx)
        one = self.emit_const(1, w)
        return self.emit_node(OP_ADD, w, nx, one)

    def _emit_is_zero_bv1(self, w: int, x_idx: int) -> int:
        """Return a 1-bit `BVExpr` equal to `#b1` iff `x == 0` (`0` free vars)."""
        if w == 1:
            return self.emit_node(OP_NOT, 1, x_idx)
        neg_x = self._emit_bv_neg(w, x_idx)
        or_x = self.emit_node(OP_OR, w, x_idx, neg_x)
        nz1 = self.emit_node(OP_EXTRACT, 1, w - 1, or_x)
        return self.emit_node(OP_NOT, 1, nz1)

    def _emit_bv_mux1(self, w: int, cond_bv1: int, t_idx: int, f_idx: int) -> int:
        """Bitwise mux `cond_bv1 ? t : f` in pure `BVExpr` (`0` free vars)."""
        if t_idx == f_idx:
            return t_idx
        mask = cond_bv1 if w == 1 else self.emit_node(OP_REPLICATE, w, cond_bv1, w)
        nmask = self.emit_node(OP_NOT, w, mask)
        lt = self.emit_node(OP_AND, w, mask, t_idx)
        rf = self.emit_node(OP_AND, w, nmask, f_idx)
        return self.emit_node(OP_OR, w, lt, rf)

    def _emit_smt_udiv(self, w: int, x_idx: int, y_idx: int) -> int:
        """SMT-LIB 2.6 `bvudiv`: `y == 0 ? ~0 : x / y` (`BVP1` `OP_UDIV` gives `0` on `/ 0`)."""
        q_lean = self.emit_node(OP_UDIV, w, x_idx, y_idx)
        z1 = self._emit_is_zero_bv1(w, y_idx)
        zmask = z1 if w == 1 else self.emit_node(OP_REPLICATE, w, z1, w)
        return self.emit_node(OP_OR, w, q_lean, zmask)

    def _prepare_postorder(self, roots: Sequence[AstNode]) -> list[AstNode]:
        order: list[AstNode] = []
        visited: set[int] = set()
        stack: list[tuple[AstNode, bool]] = [(r, False) for r in reversed(roots)]
        while stack:
            node, expanded = stack.pop()
            if node.uid in visited:
                continue
            if expanded:
                visited.add(node.uid)
                order.append(node)
            else:
                stack.append((node, True))
                for ch in reversed(node.args):
                    if ch.uid not in visited:
                        stack.append((ch, False))
        return order

    def lower_root(self, assertions: list[AstNode], arena: ExprArena) -> int:
        if not assertions:
            return self.emit_node(OP_BCONST, 1, 1, 0, 0)
        conj = assertions[0]
        for nxt in assertions[1:]:
            conj = arena.mk("and", SORT_BOOL, (conj, nxt))

        # Figure out which Bool nodes also need a `BitVec 1` shadow (when reachable
        # from the condition of a `bvite` node).
        order = self._prepare_postorder([conj])
        need_bv1: set[int] = set()
        for nd in reversed(order):
            if nd.op == "bvite":
                need_bv1.add(nd.args[0].uid)
            if nd.uid in need_bv1 and not nd.sort.is_bv:
                for ch in nd.args:
                    if not ch.sort.is_bv:
                        need_bv1.add(ch.uid)

        for nd in order:
            if nd.sort.is_bv:
                self._lower_bv_step(nd)
            else:
                self._lower_bool_step(nd)
                if nd.uid in need_bv1:
                    self._lower_bool_as_bv1_step(nd)

        return self._bool_memo[conj.uid]

    def _lower_bv_step(self, nd: AstNode) -> int:
        w = nd.sort.width
        op = nd.op
        if op == "var":
            res = self.emit_var(int(nd.params[0]), w)
        elif op == "bvconst":
            res = self.emit_const(int(nd.params[0]), w)
        elif op == "bvnot":
            res = self.emit_node(OP_NOT, w, self._bv_memo[nd.args[0].uid])
        elif op == "bvneg":
            res = self._emit_bv_neg(w, self._bv_memo[nd.args[0].uid])
        elif op == "bvclz":
            res = self.emit_node(OP_CLZ, w, self._bv_memo[nd.args[0].uid])
        elif op == "bvcpop":
            res = self.emit_node(OP_CPOP, w, self._bv_memo[nd.args[0].uid])
        elif op == "bvbitrev":
            res = self.emit_node(OP_REVERSE, w, self._bv_memo[nd.args[0].uid])
        elif op in ("bvand", "bvor", "bvxor", "bvadd", "bvmul"):
            tag = {
                "bvand": OP_AND,
                "bvor": OP_OR,
                "bvxor": OP_XOR,
                "bvadd": OP_ADD,
                "bvmul": OP_MUL,
            }[op]
            res = self.emit_node(
                tag, w, self._bv_memo[nd.args[0].uid], self._bv_memo[nd.args[1].uid]
            )
        elif op == "bvsub":
            a = self._bv_memo[nd.args[0].uid]
            b = self._bv_memo[nd.args[1].uid]
            res = self.emit_node(OP_ADD, w, a, self._emit_bv_neg(w, b))
        elif op == "bvudiv":
            a = self._bv_memo[nd.args[0].uid]
            b = self._bv_memo[nd.args[1].uid]
            if nd.args[1].op == "bvconst":
                bval = int(nd.args[1].params[0])
                if bval == 0:
                    res = self.emit_const((1 << w) - 1, w)
                else:
                    res = self.emit_node(OP_UDIV, w, a, b)
            else:
                res = self._emit_smt_udiv(w, a, b)
        elif op == "bvurem":
            res = self.emit_node(
                OP_UMOD, w, self._bv_memo[nd.args[0].uid], self._bv_memo[nd.args[1].uid]
            )
        elif op == "bvsdiv":
            a = self._bv_memo[nd.args[0].uid]
            b = self._bv_memo[nd.args[1].uid]
            sx = self.emit_node(OP_EXTRACT, 1, w - 1, a)
            sy = self.emit_node(OP_EXTRACT, 1, w - 1, b)
            abs_a = self._emit_bv_mux1(w, sx, self._emit_bv_neg(w, a), a)
            abs_b = self._emit_bv_mux1(w, sy, self._emit_bv_neg(w, b), b)
            u = self._emit_smt_udiv(w, abs_a, abs_b)
            diff_sign = self.emit_node(OP_XOR, 1, sx, sy)
            res = self._emit_bv_mux1(w, diff_sign, self._emit_bv_neg(w, u), u)
        elif op == "bvsrem":
            a = self._bv_memo[nd.args[0].uid]
            b = self._bv_memo[nd.args[1].uid]
            sx = self.emit_node(OP_EXTRACT, 1, w - 1, a)
            sy = self.emit_node(OP_EXTRACT, 1, w - 1, b)
            abs_a = self._emit_bv_mux1(w, sx, self._emit_bv_neg(w, a), a)
            abs_b = self._emit_bv_mux1(w, sy, self._emit_bv_neg(w, b), b)
            r = self.emit_node(OP_UMOD, w, abs_a, abs_b)
            res = self._emit_bv_mux1(w, sx, self._emit_bv_neg(w, r), r)
        elif op == "bvsmod":
            a = self._bv_memo[nd.args[0].uid]
            b = self._bv_memo[nd.args[1].uid]
            sx = self.emit_node(OP_EXTRACT, 1, w - 1, a)
            sy = self.emit_node(OP_EXTRACT, 1, w - 1, b)
            abs_a = self._emit_bv_mux1(w, sx, self._emit_bv_neg(w, a), a)
            abs_b = self._emit_bv_mux1(w, sy, self._emit_bv_neg(w, b), b)
            u = self.emit_node(OP_UMOD, w, abs_a, abs_b)
            u_zero = self._emit_is_zero_bv1(w, u)
            neg_u = self._emit_bv_neg(w, u)
            c_sy0 = self._emit_bv_mux1(w, sx, self.emit_node(OP_ADD, w, neg_u, b), u)
            c_sy1 = self._emit_bv_mux1(w, sx, neg_u, self.emit_node(OP_ADD, w, u, b))
            cand = self._emit_bv_mux1(w, sy, c_sy1, c_sy0)
            res = self._emit_bv_mux1(w, u_zero, u, cand)
        elif op in ("bvshl", "bvlshr", "bvashr"):
            tag = {"bvshl": OP_SHL, "bvlshr": OP_USHR, "bvashr": OP_ASHR}[op]
            res = self.emit_node(
                tag, w, self._bv_memo[nd.args[0].uid], self._bv_memo[nd.args[1].uid]
            )
        elif op == "concat":
            res = self.emit_node(
                OP_APPEND, w, self._bv_memo[nd.args[0].uid], self._bv_memo[nd.args[1].uid]
            )
        elif op == "extract":
            lo = int(nd.params[1])
            res = self.emit_node(OP_EXTRACT, w, lo, self._bv_memo[nd.args[0].uid])
        elif op == "zero_extend":
            k = int(nd.params[0])
            z = self.emit_const(0, k)
            res = self.emit_node(OP_APPEND, w, z, self._bv_memo[nd.args[0].uid])
        elif op == "sign_extend":
            k = int(nd.params[0])
            inner = self._bv_memo[nd.args[0].uid]
            iw = nd.args[0].sort.width
            sbit = self.emit_node(OP_EXTRACT, 1, iw - 1, inner)
            sext = sbit if k == 1 else self.emit_node(OP_REPLICATE, k, sbit, k)
            res = self.emit_node(OP_APPEND, w, sext, inner)
        elif op == "rotate_left":
            res = self.emit_node(
                OP_ROTL, w, self._bv_memo[nd.args[0].uid], int(nd.params[0])
            )
        elif op == "rotate_right":
            res = self.emit_node(
                OP_ROTR, w, self._bv_memo[nd.args[0].uid], int(nd.params[0])
            )
        elif op == "repeat":
            res = self.emit_node(
                OP_REPLICATE, w, self._bv_memo[nd.args[0].uid], int(nd.params[0])
            )
        elif op == "bvite":
            c_bv1 = self._bv1_bool_memo[nd.args[0].uid]
            t_idx = self._bv_memo[nd.args[1].uid]
            f_idx = self._bv_memo[nd.args[2].uid]
            res = self._emit_bv_mux1(w, c_bv1, t_idx, f_idx)
        else:
            raise Smt2Error(f"unhandled BitVec AST op: {op}")

        self._bv_memo[nd.uid] = res
        return res

    def _lower_bool_step(self, nd: AstNode) -> int:
        op = nd.op
        if op == "bconst":
            res = self.emit_node(OP_BCONST, 1, int(nd.params[0]), 0, 0)
        elif op == "var":
            v1 = self.emit_var(int(nd.params[0]), 1)
            res = self.emit_node(OP_GETLSBD, 1, v1, 0, 0)
        elif op == "not":
            res = self.emit_node(OP_BNOT, 1, self._bool_memo[nd.args[0].uid])
        elif op in ("and", "or", "xor", "beq"):
            tag = {
                "and": OP_GATE_AND,
                "or": OP_GATE_OR,
                "xor": OP_GATE_XOR,
                "beq": OP_GATE_BEQ,
            }[op]
            res = self.emit_node(
                tag, 1, self._bool_memo[nd.args[0].uid], self._bool_memo[nd.args[1].uid]
            )
        elif op == "ite":
            res = self.emit_node(
                OP_ITE,
                1,
                self._bool_memo[nd.args[0].uid],
                self._bool_memo[nd.args[1].uid],
                self._bool_memo[nd.args[2].uid],
            )
        elif op == "bveq":
            res = self.emit_node(
                OP_EQ, 1, self._bv_memo[nd.args[0].uid], self._bv_memo[nd.args[1].uid]
            )
        elif op == "bvult":
            res = self.emit_node(
                OP_ULT, 1, self._bv_memo[nd.args[0].uid], self._bv_memo[nd.args[1].uid]
            )
        elif op == "bvslt":
            w = nd.args[0].sort.width
            sbit = self.emit_const(1 << (w - 1), w)
            ax = self.emit_node(OP_XOR, w, self._bv_memo[nd.args[0].uid], sbit)
            bx = self.emit_node(OP_XOR, w, self._bv_memo[nd.args[1].uid], sbit)
            res = self.emit_node(OP_ULT, 1, ax, bx)
        else:
            raise Smt2Error(f"unhandled Bool AST op: {op}")

        self._bool_memo[nd.uid] = res
        return res

    def _lower_bool_as_bv1_step(self, nd: AstNode) -> int:
        op = nd.op
        if op == "bconst":
            res = self.emit_const(int(nd.params[0]), 1)
        elif op == "var":
            res = self.emit_var(int(nd.params[0]), 1)
        elif op == "not":
            res = self.emit_node(OP_NOT, 1, self._bv1_bool_memo[nd.args[0].uid])
        elif op in ("and", "or", "xor"):
            tag = {"and": OP_AND, "or": OP_OR, "xor": OP_XOR}[op]
            res = self.emit_node(
                tag,
                1,
                self._bv1_bool_memo[nd.args[0].uid],
                self._bv1_bool_memo[nd.args[1].uid],
            )
        elif op == "beq":
            xr = self.emit_node(
                OP_XOR,
                1,
                self._bv1_bool_memo[nd.args[0].uid],
                self._bv1_bool_memo[nd.args[1].uid],
            )
            res = self.emit_node(OP_NOT, 1, xr)
        elif op == "ite":
            res = self._emit_bv_mux1(
                1,
                self._bv1_bool_memo[nd.args[0].uid],
                self._bv1_bool_memo[nd.args[1].uid],
                self._bv1_bool_memo[nd.args[2].uid],
            )
        elif op == "bveq":
            w = nd.args[0].sort.width
            xr = self.emit_node(
                OP_XOR, w, self._bv_memo[nd.args[0].uid], self._bv_memo[nd.args[1].uid]
            )
            res = self._emit_is_zero_bv1(w, xr)
        elif op in ("bvult", "bvslt"):
            w = nd.args[0].sort.width
            a = self._bv_memo[nd.args[0].uid]
            b = self._bv_memo[nd.args[1].uid]
            if op == "bvslt":
                sbit = self.emit_const(1 << (w - 1), w)
                a = self.emit_node(OP_XOR, w, a, sbit)
                b = self.emit_node(OP_XOR, w, b, sbit)
            z1 = self.emit_const(0, 1)
            ax = self.emit_node(OP_APPEND, w + 1, z1, a)
            bx = self.emit_node(OP_APPEND, w + 1, z1, b)
            diff = self.emit_node(OP_ADD, w + 1, ax, self._emit_bv_neg(w + 1, bx))
            res = self.emit_node(OP_EXTRACT, 1, w, diff)
        else:
            raise Smt2Error(f"unhandled Bool->bv1 AST op: {op}")

        self._bv1_bool_memo[nd.uid] = res
        return res


def lower_assertions_to_bvp1(
    arena: ExprArena,
    assertions: list[AstNode],
    declared_vars: list[DeclaredVar],
    expected_status: str | None = None,
) -> EncodedBvp1:
    """Lower a list of asserted Bool `AstNode`s into `BVP1` wire format."""
    em = _Bvp1Emitter(declared_vars)
    root = em.lower_root(assertions, arena)
    n_vars = len(em.var_slots)
    n_nodes = len(em.nodes)
    n_cwords = len(em.cwords)

    words: list[int] = [
        BVP1_MAGIC,
        BVP1_VERSION,
        n_vars,
        n_nodes,
        n_cwords,
        root,
        0,
        0,
    ]
    for vs in em.var_slots:
        words.append(vs.bv_idx)
        words.append(vs.width)
    words.extend(em.cwords)
    for op, w, a, b, c in em.nodes:
        words.extend((op, w, a, b, c))

    bvp1_bytes = struct.pack(f"<{len(words)}I", *words)

    is_miter = False
    rop, _, ra, _, _ = em.nodes[root]
    if rop == OP_BNOT:
        eop, _, ea, _, _ = em.nodes[ra]
        if eop == OP_EQ:
            _, ew, _, _, _ = em.nodes[ea]
            is_miter = 1 <= ew <= 128

    return EncodedBvp1(
        words=words,
        bvp1_bytes=bvp1_bytes,
        var_slots=em.var_slots,
        declared_vars=declared_vars,
        assertions=assertions,
        n_vars=n_vars,
        n_nodes=n_nodes,
        n_cwords=n_cwords,
        root=root,
        total_atom_bits=em.total_atom_bits,
        is_miter=is_miter,
        has_mul=em.has_mul,
        expected_status=expected_status,
    )


def parse_smt2_script(src: str) -> Smt2Script:
    """Parse an entire SMT-LIB2 `QF_BV` script into queries and actions."""
    cmds = parse_sexprs(src)
    builder = _ScriptBuilder()
    return builder.run_commands(cmds)


def compile_smt2_to_bvp1(src: str) -> EncodedBvp1:
    """Compile a single-query SMT-LIB2 `QF_BV` string directly to `EncodedBvp1`."""
    builder = _ScriptBuilder()
    script = builder.run_commands(parse_sexprs(src))
    if script.queries:
        return script.queries[-1].encoded
    status = builder.info.get(":status")
    return lower_assertions_to_bvp1(
        builder.arena,
        list(builder.assertions),
        list(builder.declared_vars),
        expected_status=status if status in ("sat", "unsat") else None,
    )


# ---------------------------------------------------------------------------
# Independent Reference SMT-LIB 2.6 `QF_BV` Evaluator & Model Checker
# ---------------------------------------------------------------------------


def _to_signed(val: int, w: int) -> int:
    return val - (1 << w) if (val & (1 << (w - 1))) else val


def eval_smt2_node(node: AstNode, env: dict[str, int | bool]) -> int | bool:
    """Evaluate an `AstNode` under `env` using textbook SMT-LIB 2.6 semantics."""
    memo: dict[int, int | bool] = {}
    stack: list[tuple[AstNode, bool]] = [(node, False)]

    while stack:
        nd, ready = stack.pop()
        if nd.uid in memo:
            continue
        if not ready:
            stack.append((nd, True))
            for ch in reversed(nd.args):
                if ch.uid not in memo:
                    stack.append((ch, False))
            continue

        op = nd.op
        w = nd.sort.width
        mask = (1 << w) - 1 if nd.sort.is_bv else 0

        if op == "bconst":
            memo[nd.uid] = bool(nd.params[0])
        elif op == "bvconst":
            memo[nd.uid] = int(nd.params[0]) & mask
        elif op == "var":
            nm = str(nd.params[1])
            raw = env.get(nm, 0 if nd.sort.is_bv else False)
            memo[nd.uid] = (int(raw) & mask) if nd.sort.is_bv else bool(raw)
        elif op == "not":
            memo[nd.uid] = not bool(memo[nd.args[0].uid])
        elif op == "and":
            memo[nd.uid] = bool(memo[nd.args[0].uid]) and bool(memo[nd.args[1].uid])
        elif op == "or":
            memo[nd.uid] = bool(memo[nd.args[0].uid]) or bool(memo[nd.args[1].uid])
        elif op == "xor":
            memo[nd.uid] = bool(memo[nd.args[0].uid]) ^ bool(memo[nd.args[1].uid])
        elif op == "beq":
            memo[nd.uid] = bool(memo[nd.args[0].uid]) == bool(memo[nd.args[1].uid])
        elif op == "ite":
            memo[nd.uid] = (
                bool(memo[nd.args[1].uid])
                if bool(memo[nd.args[0].uid])
                else bool(memo[nd.args[2].uid])
            )
        elif op == "bvite":
            memo[nd.uid] = (
                int(memo[nd.args[1].uid])
                if bool(memo[nd.args[0].uid])
                else int(memo[nd.args[2].uid])
            )
        elif op == "bveq":
            memo[nd.uid] = int(memo[nd.args[0].uid]) == int(memo[nd.args[1].uid])
        elif op == "bvult":
            memo[nd.uid] = int(memo[nd.args[0].uid]) < int(memo[nd.args[1].uid])
        elif op == "bvslt":
            iw = nd.args[0].sort.width
            memo[nd.uid] = _to_signed(int(memo[nd.args[0].uid]), iw) < _to_signed(
                int(memo[nd.args[1].uid]), iw
            )
        elif op == "bvnot":
            memo[nd.uid] = (~int(memo[nd.args[0].uid])) & mask
        elif op == "bvneg":
            memo[nd.uid] = (-int(memo[nd.args[0].uid])) & mask
        elif op == "bvclz":
            v = int(memo[nd.args[0].uid])
            memo[nd.uid] = (w if v == 0 else (w - v.bit_length())) & mask
        elif op == "bvcpop":
            memo[nd.uid] = int(memo[nd.args[0].uid]).bit_count() & mask
        elif op == "bvbitrev":
            v = int(memo[nd.args[0].uid])
            rev = 0
            for j in range(w):
                if (v >> j) & 1:
                    rev |= 1 << (w - 1 - j)
            memo[nd.uid] = rev
        elif op == "bvand":
            memo[nd.uid] = int(memo[nd.args[0].uid]) & int(memo[nd.args[1].uid])
        elif op == "bvor":
            memo[nd.uid] = int(memo[nd.args[0].uid]) | int(memo[nd.args[1].uid])
        elif op == "bvxor":
            memo[nd.uid] = int(memo[nd.args[0].uid]) ^ int(memo[nd.args[1].uid])
        elif op == "bvadd":
            memo[nd.uid] = (int(memo[nd.args[0].uid]) + int(memo[nd.args[1].uid])) & mask
        elif op == "bvsub":
            memo[nd.uid] = (int(memo[nd.args[0].uid]) - int(memo[nd.args[1].uid])) & mask
        elif op == "bvmul":
            memo[nd.uid] = (int(memo[nd.args[0].uid]) * int(memo[nd.args[1].uid])) & mask
        elif op == "bvudiv":
            a, b = int(memo[nd.args[0].uid]), int(memo[nd.args[1].uid])
            memo[nd.uid] = mask if b == 0 else (a // b)
        elif op == "bvurem":
            a, b = int(memo[nd.args[0].uid]), int(memo[nd.args[1].uid])
            memo[nd.uid] = a if b == 0 else (a % b)
        elif op == "bvsdiv":
            sa = _to_signed(int(memo[nd.args[0].uid]), w)
            sb = _to_signed(int(memo[nd.args[1].uid]), w)
            if sb == 0:
                memo[nd.uid] = mask if sa >= 0 else (1 & mask)
            else:
                q = abs(sa) // abs(sb)
                if (sa < 0) ^ (sb < 0):
                    q = -q
                memo[nd.uid] = q & mask
        elif op == "bvsrem":
            a_u = int(memo[nd.args[0].uid])
            sa = _to_signed(a_u, w)
            sb = _to_signed(int(memo[nd.args[1].uid]), w)
            if sb == 0:
                memo[nd.uid] = a_u
            else:
                r = abs(sa) % abs(sb)
                if sa < 0:
                    r = -r
                memo[nd.uid] = r & mask
        elif op == "bvsmod":
            a_u = int(memo[nd.args[0].uid])
            sa = _to_signed(a_u, w)
            sb = _to_signed(int(memo[nd.args[1].uid]), w)
            memo[nd.uid] = a_u if sb == 0 else ((sa % sb) & mask)
        elif op == "bvshl":
            a, b = int(memo[nd.args[0].uid]), int(memo[nd.args[1].uid])
            memo[nd.uid] = 0 if b >= w else ((a << b) & mask)
        elif op == "bvlshr":
            a, b = int(memo[nd.args[0].uid]), int(memo[nd.args[1].uid])
            memo[nd.uid] = 0 if b >= w else (a >> b)
        elif op == "bvashr":
            a, b = int(memo[nd.args[0].uid]), int(memo[nd.args[1].uid])
            if b >= w:
                memo[nd.uid] = mask if ((a >> (w - 1)) & 1) else 0
            else:
                memo[nd.uid] = (_to_signed(a, w) >> b) & mask
        elif op == "concat":
            wb = nd.args[1].sort.width
            memo[nd.uid] = (int(memo[nd.args[0].uid]) << wb) | int(memo[nd.args[1].uid])
        elif op == "extract":
            lo = int(nd.params[1])
            memo[nd.uid] = (int(memo[nd.args[0].uid]) >> lo) & mask
        elif op == "zero_extend":
            memo[nd.uid] = int(memo[nd.args[0].uid]) & mask
        elif op == "sign_extend":
            iw = nd.args[0].sort.width
            memo[nd.uid] = _to_signed(int(memo[nd.args[0].uid]), iw) & mask
        elif op == "rotate_left":
            a = int(memo[nd.args[0].uid])
            r = int(nd.params[0]) % w
            memo[nd.uid] = a if r == 0 else (((a << r) | (a >> (w - r))) & mask)
        elif op == "rotate_right":
            a = int(memo[nd.args[0].uid])
            r = int(nd.params[0]) % w
            memo[nd.uid] = a if r == 0 else (((a >> r) | (a << (w - r))) & mask)
        elif op == "repeat":
            a = int(memo[nd.args[0].uid])
            iw = nd.args[0].sort.width
            acc = 0
            for _ in range(int(nd.params[0])):
                acc = (acc << iw) | a
            memo[nd.uid] = acc & mask
        else:
            raise Smt2Error(f"cannot evaluate AST op: {op}")

    return memo[node.uid]


def check_smt2_model(assertions: Sequence[AstNode], env: dict[str, int | bool]) -> bool:
    """Verify that `env` satisfies every SMT-LIB2 assertion."""
    return all(eval_smt2_node(a, env) is True for a in assertions)


def decode_model_bits(
    enc: EncodedBvp1,
    bit_model: bytes | Sequence[int],
) -> dict[str, int | bool]:
    """Decode a `bv_solve_bytes` bit model (`model[atom_base + j]`) into variable values."""
    slot_by_bv = {vs.bv_idx: vs for vs in enc.var_slots}
    out: dict[str, int | bool] = {}
    mlen = len(bit_model)
    for dv in enc.declared_vars:
        vs = slot_by_bv.get(dv.bv_idx)
        raw_val = 0
        if vs is not None:
            for j in range(vs.width):
                idx = vs.atom_base + j
                if idx < mlen and bit_model[idx] != 0:
                    raw_val |= 1 << j
        out[dv.name] = bool(raw_val & 1) if not dv.sort.is_bv else raw_val
    return out


def format_smt2_value(val: int | bool, sort: Sort) -> str:
    """Format a Bool or BitVec constant in standard SMT-LIB 2.6 syntax."""
    if not sort.is_bv:
        return "true" if val else "false"
    ival = int(val) & ((1 << sort.width) - 1)
    if sort.width % 4 == 0:
        return f"#x{ival:0{sort.width // 4}x}"
    return f"#b{ival:0{sort.width}b}"


def format_smt2_model(enc: EncodedBvp1, model: dict[str, int | bool]) -> str:
    """Format a decoded assignment as an SMT-LIB 2.6 `(model ...)` block."""
    lines = ["("]
    for dv in enc.declared_vars:
        val = model.get(dv.name, 0 if dv.sort.is_bv else False)
        lit = format_smt2_value(val, dv.sort)
        lines.append(f"  (define-fun {dv.name} () {dv.sort} {lit})")
    lines.append(")")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Pure-Python `BVP1` Wire-Format Parser, Validator & Evaluator (`BVProgInit`)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ParsedBvp1:
    """Validated `BVP1` program matching `Bitblast.Ref.BVProgInit.parse`."""

    vars_table: list[tuple[int, int]]
    cwords: list[int]
    nodes: list[tuple[int, int, int, int, int]]
    root: int


def parse_bvp1_bytes(data: bytes) -> ParsedBvp1:
    """Validate and parse raw `BVP1` bytes (`BVProgInit.parse` + `Src.Validate`)."""
    if len(data) < 32 or (len(data) & 3) != 0:
        raise ValueError("invalid BVP1 byte length")
    ws = list(struct.unpack(f"<{len(data) // 4}I", data))
    magic, ver, n_vars, n_nodes, n_cwords, root, _r0, _r1 = ws[:8]
    if magic != BVP1_MAGIC or ver != BVP1_VERSION:
        raise ValueError("invalid BVP1 magic/version")
    if n_nodes == 0 or root >= n_nodes:
        raise ValueError("invalid BVP1 root/n_nodes")
    expected = 8 + 2 * n_vars + n_cwords + 5 * n_nodes
    if len(ws) != expected:
        raise ValueError(f"BVP1 word count mismatch: {len(ws)} != {expected}")

    vars_table: list[tuple[int, int]] = []
    atom_end = 1
    pos = 8
    for _ in range(n_vars):
        bv_idx, vw = ws[pos], ws[pos + 1]
        if vw >= BV_DIMACS_BOUND or atom_end > BV_DIMACS_BOUND - 1 - vw:
            raise ValueError("BVP1 variable width exceeds BV_DIMACS_BOUND")
        vars_table.append((bv_idx, vw))
        atom_end += vw
        pos += 2

    cwords = ws[pos : pos + n_cwords]
    pos += n_cwords

    nodes: list[tuple[int, int, int, int, int]] = []
    kinds: list[tuple[str, int]] = []  # ("bv", w) or ("bool", 1)
    for i in range(n_nodes):
        op, w, a, b, c = ws[pos : pos + 5]
        pos += 5
        if op >= 32:
            raise ValueError(f"node {i}: invalid opcode {op}")
        if op == OP_VAR:
            if a >= n_vars or vars_table[a][1] != w:
                raise ValueError(f"node {i}: invalid OP_VAR")
            kinds.append(("bv", w))
        elif op == OP_CONST:
            nw = (w + 31) // 32
            if nw > 0 and (a > n_cwords or nw > n_cwords - a):
                raise ValueError(f"node {i}: invalid OP_CONST")
            kinds.append(("bv", w))
        elif op == OP_EXTRACT:
            if b >= i or kinds[b][0] != "bv":
                raise ValueError(f"node {i}: invalid OP_EXTRACT")
            kinds.append(("bv", w))
        elif op <= OP_UMOD:
            if a >= i or b >= i or kinds[a] != ("bv", w) or kinds[b] != ("bv", w):
                raise ValueError(f"node {i}: invalid binary BV op {op}")
            kinds.append(("bv", w))
        elif op <= OP_CPOP:
            if a >= i or kinds[a] != ("bv", w):
                raise ValueError(f"node {i}: invalid unary BV op {op}")
            kinds.append(("bv", w))
        elif op == OP_APPEND:
            if (
                a >= i
                or b >= i
                or kinds[a][0] != "bv"
                or kinds[b][0] != "bv"
                or kinds[a][1] + kinds[b][1] != w
            ):
                raise ValueError(f"node {i}: invalid OP_APPEND")
            kinds.append(("bv", w))
        elif op == OP_REPLICATE:
            if a >= i or kinds[a][0] != "bv" or kinds[a][1] * b != w:
                raise ValueError(f"node {i}: invalid OP_REPLICATE")
            kinds.append(("bv", w))
        elif op <= OP_ASHR:
            if a >= i or b >= i or kinds[a] != ("bv", w) or kinds[b][0] != "bv":
                raise ValueError(f"node {i}: invalid shift op {op}")
            kinds.append(("bv", w))
        else:
            if w != 1:
                raise ValueError(f"node {i}: bool op {op} requires w == 1")
            if op <= OP_ULT:
                if (
                    a >= i
                    or b >= i
                    or kinds[a][0] != "bv"
                    or kinds[b] != kinds[a]
                ):
                    raise ValueError(f"node {i}: invalid pred op {op}")
            elif op == OP_GETLSBD:
                if a >= i or kinds[a][0] != "bv":
                    raise ValueError(f"node {i}: invalid OP_GETLSBD")
            elif op == OP_BCONST:
                if a >= 2:
                    raise ValueError(f"node {i}: invalid OP_BCONST")
            elif op == OP_BNOT:
                if a >= i or kinds[a] != ("bool", 1):
                    raise ValueError(f"node {i}: invalid OP_BNOT")
            elif op <= OP_GATE_OR:
                if a >= i or b >= i or kinds[a] != ("bool", 1) or kinds[b] != ("bool", 1):
                    raise ValueError(f"node {i}: invalid gate op {op}")
            else:
                if (
                    a >= i
                    or b >= i
                    or c >= i
                    or kinds[a] != ("bool", 1)
                    or kinds[b] != ("bool", 1)
                    or kinds[c] != ("bool", 1)
                ):
                    raise ValueError(f"node {i}: invalid OP_ITE")
            kinds.append(("bool", 1))
        nodes.append((op, w, a, b, c))

    if kinds[root] != ("bool", 1):
        raise ValueError("BVP1 root is not a Bool node")
    return ParsedBvp1(vars_table=vars_table, cwords=cwords, nodes=nodes, root=root)


def eval_bvp1_bytes(data: bytes, bv_assign: dict[int, int]) -> bool:
    """Evaluate raw `BVP1` bytes against `{bv_idx: int}` (`BVProgInit.eval`)."""
    prog = parse_bvp1_bytes(data)
    vals: list[int | bool] = []
    widths: list[int] = []

    for op, w, a, b, c in prog.nodes:
        mask = (1 << w) - 1 if op < OP_EQ else 1
        widths.append(w)
        if op == OP_VAR:
            bv_idx, vw = prog.vars_table[a]
            vals.append(bv_assign.get(bv_idx, 0) & ((1 << vw) - 1))
        elif op == OP_CONST:
            nw = (w + 31) // 32
            acc = 0
            for k in range(nw - 1, -1, -1):
                acc = (acc << 32) | prog.cwords[a + k]
            vals.append(acc & mask)
        elif op == OP_EXTRACT:
            vals.append((int(vals[b]) >> a) & mask)
        elif op == OP_AND:
            vals.append(int(vals[a]) & int(vals[b]))
        elif op == OP_OR:
            vals.append(int(vals[a]) | int(vals[b]))
        elif op == OP_XOR:
            vals.append(int(vals[a]) ^ int(vals[b]))
        elif op == OP_ADD:
            vals.append((int(vals[a]) + int(vals[b])) & mask)
        elif op == OP_MUL:
            vals.append((int(vals[a]) * int(vals[b])) & mask)
        elif op == OP_UDIV:
            # Lean `BitVec` udiv: `x / 0 = 0`!
            dv = int(vals[b])
            vals.append(0 if dv == 0 else (int(vals[a]) // dv))
        elif op == OP_UMOD:
            dv = int(vals[b])
            vals.append(int(vals[a]) if dv == 0 else (int(vals[a]) % dv))
        elif op == OP_NOT:
            vals.append((~int(vals[a])) & mask)
        elif op == OP_ROTL:
            r = 0 if w == 0 else (b % w)
            va = int(vals[a])
            vals.append(va if r == 0 else (((va << r) | (va >> (w - r))) & mask))
        elif op == OP_ROTR:
            r = 0 if w == 0 else (b % w)
            va = int(vals[a])
            vals.append(va if r == 0 else (((va >> r) | (va << (w - r))) & mask))
        elif op == OP_ASHRC:
            va = int(vals[a])
            if w == 0:
                vals.append(0)
            elif b >= w:
                vals.append(mask if ((va >> (w - 1)) & 1) else 0)
            else:
                vals.append((_to_signed(va, w) >> b) & mask)
        elif op == OP_REVERSE:
            va = int(vals[a])
            rev = 0
            for j in range(w):
                if (va >> j) & 1:
                    rev |= 1 << (w - 1 - j)
            vals.append(rev)
        elif op == OP_CLZ:
            va = int(vals[a])
            vals.append((w if va == 0 else (w - va.bit_length())) & mask)
        elif op == OP_CPOP:
            vals.append(int(vals[a]).bit_count() & mask)
        elif op == OP_APPEND:
            vals.append((int(vals[a]) << widths[b]) | int(vals[b]))
        elif op == OP_REPLICATE:
            va = int(vals[a])
            ew = widths[a]
            acc = 0
            for _ in range(b):
                acc = (acc << ew) | va
            vals.append(acc & mask)
        elif op == OP_SHL:
            va, vb = int(vals[a]), int(vals[b])
            vals.append(0 if vb >= w else ((va << vb) & mask))
        elif op == OP_USHR:
            va, vb = int(vals[a]), int(vals[b])
            vals.append(0 if vb >= w else (va >> vb))
        elif op == OP_ASHR:
            va, vb = int(vals[a]), int(vals[b])
            if w == 0:
                vals.append(0)
            elif vb >= w:
                vals.append(mask if ((va >> (w - 1)) & 1) else 0)
            else:
                vals.append((_to_signed(va, w) >> vb) & mask)
        elif op == OP_EQ:
            vals.append(int(vals[a]) == int(vals[b]))
        elif op == OP_ULT:
            vals.append(int(vals[a]) < int(vals[b]))
        elif op == OP_GETLSBD:
            vals.append(bool((int(vals[a]) >> b) & 1) if b < widths[a] else False)
        elif op == OP_BCONST:
            vals.append(a == 1)
        elif op == OP_BNOT:
            vals.append(not bool(vals[a]))
        elif op == OP_GATE_AND:
            vals.append(bool(vals[a]) and bool(vals[b]))
        elif op == OP_GATE_XOR:
            vals.append(bool(vals[a]) ^ bool(vals[b]))
        elif op == OP_GATE_BEQ:
            vals.append(bool(vals[a]) == bool(vals[b]))
        elif op == OP_GATE_OR:
            vals.append(bool(vals[a]) or bool(vals[b]))
        elif op == OP_ITE:
            vals.append(bool(vals[b]) if bool(vals[a]) else bool(vals[c]))

    return bool(vals[prog.root])


def _cli_main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Compile an SMT-LIB2 QF_BV problem into LeanQbe BVP1 wire format."
    )
    ap.add_argument("input", help="Input .smt2 file path (or '-' for stdin)")
    ap.add_argument("-o", "--output", required=True, help="Output .bvp1 binary path")
    ap.add_argument("--stats", action="store_true", help="Print BVP1 encoding stats to stderr")
    args = ap.parse_args(argv)

    src = sys.stdin.read() if args.input == "-" else Path(args.input).read_text("utf-8")
    enc = compile_smt2_to_bvp1(src)
    Path(args.output).write_bytes(enc.bvp1_bytes)
    if args.stats:
        print(
            f"c smt2_to_bvp1: bytes={len(enc.bvp1_bytes)} vars={enc.n_vars} "
            f"atom_bits={enc.total_atom_bits} nodes={enc.n_nodes} "
            f"cwords={enc.n_cwords} is_miter={int(enc.is_miter)} "
            f"has_mul={int(enc.has_mul)}",
            file=sys.stderr,
        )
    return 0


if __name__ == "__main__":
    sys.exit(_cli_main())
