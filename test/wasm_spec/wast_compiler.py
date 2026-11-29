#!/usr/bin/env python3
"""Self-contained WebAssembly `.wast` S-expression parser, `.wasm` binary encoder,
and core-subset feature classifier for LeanQbe M0 differential testing.

Supports the 0-WASI core integer/memory/bulk-memory Wasm 2.0 subset (all 109
instructions supported by `LeanQbe/T/Wasm/{Decode,Normalize}.lean`), both flat
and folded WAT instruction syntax, `module binary "..."`, and top-level `.wast`
directives (`module`, `assert_return`, `assert_trap`, `assert_invalid`,
`assert_malformed`, `assert_exhaustion`, `invoke`, `register`).
"""

from __future__ import annotations

from dataclasses import dataclass, field
import math
import re
from typing import Any


VALTYPE_BYTES: dict[str, int] = {
    "i32": 0x7F,
    "i64": 0x7E,
    "f32": 0x7D,
    "f64": 0x7C,
    "v128": 0x7B,
    "funcref": 0x70,
    "externref": 0x6F,
}

# Pure 0-arg opcodes -> single opcode byte
PURE_ZERO_ARG_OPS: dict[str, int] = {
    "unreachable": 0x00,
    "nop": 0x01,
    "return": 0x0F,
    "drop": 0x1A,
    "select": 0x1B,
    "i32.eqz": 0x45,
    "i32.eq": 0x46,
    "i32.ne": 0x47,
    "i32.lt_s": 0x48,
    "i32.lt_u": 0x49,
    "i32.gt_s": 0x4A,
    "i32.gt_u": 0x4B,
    "i32.le_s": 0x4C,
    "i32.le_u": 0x4D,
    "i32.ge_s": 0x4E,
    "i32.ge_u": 0x4F,
    "i64.eqz": 0x50,
    "i64.eq": 0x51,
    "i64.ne": 0x52,
    "i64.lt_s": 0x53,
    "i64.lt_u": 0x54,
    "i64.gt_s": 0x55,
    "i64.gt_u": 0x56,
    "i64.le_s": 0x57,
    "i64.le_u": 0x58,
    "i64.ge_s": 0x59,
    "i64.ge_u": 0x5A,
    "i32.clz": 0x67,
    "i32.ctz": 0x68,
    "i32.popcnt": 0x69,
    "i32.add": 0x6A,
    "i32.sub": 0x6B,
    "i32.mul": 0x6C,
    "i32.div_s": 0x6D,
    "i32.div_u": 0x6E,
    "i32.rem_s": 0x6F,
    "i32.rem_u": 0x70,
    "i32.and": 0x71,
    "i32.or": 0x72,
    "i32.xor": 0x73,
    "i32.shl": 0x74,
    "i32.shr_s": 0x75,
    "i32.shr_u": 0x76,
    "i32.rotl": 0x77,
    "i32.rotr": 0x78,
    "i64.clz": 0x79,
    "i64.ctz": 0x7A,
    "i64.popcnt": 0x7B,
    "i64.add": 0x7C,
    "i64.sub": 0x7D,
    "i64.mul": 0x7E,
    "i64.div_s": 0x7F,
    "i64.div_u": 0x80,
    "i64.rem_s": 0x81,
    "i64.rem_u": 0x82,
    "i64.and": 0x83,
    "i64.or": 0x84,
    "i64.xor": 0x85,
    "i64.shl": 0x86,
    "i64.shr_s": 0x87,
    "i64.shr_u": 0x88,
    "i64.rotl": 0x89,
    "i64.rotr": 0x8A,
    "i32.wrap_i64": 0xA7,
    "i64.extend_i32_s": 0xAC,
    "i64.extend_i32_u": 0xAD,
    "i32.extend8_s": 0xC0,
    "i32.extend16_s": 0xC1,
    "i64.extend8_s": 0xC2,
    "i64.extend16_s": 0xC3,
    "i64.extend32_s": 0xC4,
}

# Memory load/store ops -> (opcode_byte, natural_byte_align)
MEM_OPS: dict[str, tuple[int, int]] = {
    "i32.load": (0x28, 4),
    "i64.load": (0x29, 8),
    "i32.load8_s": (0x2C, 1),
    "i32.load8_u": (0x2D, 1),
    "i32.load16_s": (0x2E, 2),
    "i32.load16_u": (0x2F, 2),
    "i64.load8_s": (0x30, 1),
    "i64.load8_u": (0x31, 1),
    "i64.load16_s": (0x32, 2),
    "i64.load16_u": (0x33, 2),
    "i64.load32_s": (0x34, 4),
    "i64.load32_u": (0x35, 4),
    "i32.store": (0x36, 4),
    "i64.store": (0x37, 8),
    "i32.store8": (0x3A, 1),
    "i32.store16": (0x3B, 2),
    "i64.store8": (0x3C, 1),
    "i64.store16": (0x3D, 2),
    "i64.store32": (0x3E, 4),
}

DECODE_SINGLE_OPCODES: set[int] = (
    {
        0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x0B, 0x0C, 0x0D, 0x0E, 0x0F,
        0x10, 0x1A, 0x1B,
        0x20, 0x21, 0x22, 0x23,
        0x28, 0x29, 0x2C, 0x2D, 0x2E, 0x2F,
        0x30, 0x31, 0x32, 0x33, 0x34, 0x35,
        0x36, 0x37, 0x3A, 0x3B, 0x3C, 0x3D, 0x3E,
        0x3F, 0x40, 0x41, 0x42,
        0x45, 0x50,
        0x67, 0x68, 0x69,
        0x79, 0x7A, 0x7B,
        0xA7, 0xAC, 0xAD,
        0xC0, 0xC1, 0xC2, 0xC3, 0xC4,
        0xFC,
    }
    | set(range(0x46, 0x50))
    | set(range(0x51, 0x5B))
    | set(range(0x6A, 0x79))
    | set(range(0x7C, 0x8B))
)

NORMALIZE_SINGLE_OPCODES: set[int] = DECODE_SINGLE_OPCODES | {0x24}

OPCODE_NAMES: dict[int, str] = {v: k for k, v in PURE_ZERO_ARG_OPS.items()}
OPCODE_NAMES.update({v[0]: k for k, v in MEM_OPS.items()})
OPCODE_NAMES.update({
    0x02: "block",
    0x03: "loop",
    0x04: "if",
    0x05: "else",
    0x0B: "end",
    0x0C: "br",
    0x0D: "br_if",
    0x0E: "br_table",
    0x10: "call",
    0x20: "local.get",
    0x21: "local.set",
    0x22: "local.tee",
    0x23: "global.get",
    0x24: "global.set",
    0x3F: "memory.size",
    0x40: "memory.grow",
    0x41: "i32.const",
    0x42: "i64.const",
    0xFC0A: "memory.copy",
    0xFC0B: "memory.fill",
})


class WastSyntaxError(Exception):
    """Raised on unsupported or malformed WAT/WAST syntax."""


def encode_uleb128(n: int) -> bytes:
    """Encode non-negative integer `n` in unsigned LEB128."""
    if n < 0:
        raise ValueError(f"negative uleb128: {n}")
    out = bytearray()
    while True:
        b = n & 0x7F
        n >>= 7
        if n != 0:
            out.append(b | 0x80)
        else:
            out.append(b)
            return bytes(out)


def encode_sleb128(n: int) -> bytes:
    """Encode arbitrary signed integer `n` in signed LEB128."""
    out = bytearray()
    more = True
    while more:
        b = n & 0x7F
        n >>= 7
        if (n == 0 and (b & 0x40) == 0) or (n == -1 and (b & 0x40) != 0):
            more = False
        else:
            b |= 0x80
        out.append(b)
    return bytes(out)


def parse_wat_int(tok: str, bits: int = 32, signed_ok: bool = True) -> int:
    """Parse WAT integer literal (decimal or hex, optional underscores)."""
    s = tok.replace("_", "")
    neg = False
    if s.startswith("-"):
        if not signed_ok:
            raise WastSyntaxError(f"unexpected negative int {tok!r}")
        neg = True
        s = s[1:]
    elif s.startswith("+"):
        s = s[1:]
    if s.startswith(("0x", "0X")):
        val = int(s, 16)
    else:
        val = int(s, 10)
    if neg:
        val = -val
    mask = (1 << bits) - 1
    if val < -(1 << (bits - 1)) or val > mask:
        raise WastSyntaxError(f"integer {tok!r} out of range for {bits}-bit")
    return val & mask


def to_signed(u: int, bits: int) -> int:
    """Interpret unsigned `bits`-bit int as signed."""
    sign = 1 << (bits - 1)
    u &= (1 << bits) - 1
    return u - (1 << bits) if (u & sign) else u


@dataclass
class StrLit:
    """Quoted WAT byte string preserving raw escape bytes."""

    raw: bytes


@dataclass
class Atom:
    """Non-string WAT token with 1-based line number."""

    text: str
    line: int


@dataclass
class SExpr:
    """Parenthesized S-expression `(head args...)` with 1-based line number."""

    items: list[Any]
    line: int
    test_id: str | None = None


def tokenize_wast(text: str) -> list[Atom | StrLit | str | tuple[str, str]]:
    """Tokenize `.wast` text into `(`, `)`, `Atom`, `StrLit`, and `(@id, name)` markers."""
    tokens: list[Atom | StrLit | str | tuple[str, str]] = []
    n = len(text)
    i = 0
    line = 1
    while i < n:
        ch = text[i]
        if ch in " \t\r":
            i += 1
            continue
        if ch == "\n":
            line += 1
            i += 1
            continue
        if ch == ";" and i + 1 < n and text[i + 1] == ";":
            start_c = i + 2
            while i < n and text[i] != "\n":
                i += 1
            comment = text[start_c:i].strip()
            if comment.startswith("@id "):
                tokens.append(("@id", comment[4:].strip()))
            continue
        if ch == "(" and i + 1 < n and text[i + 1] == ";":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if text[i] == "\n":
                    line += 1
                if i + 1 < n and text[i] == "(" and text[i + 1] == ";":
                    depth += 1
                    i += 2
                elif i + 1 < n and text[i] == ";" and text[i + 1] == ")":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth != 0:
                raise WastSyntaxError("unterminated block comment `(;`")
            continue
        if ch == "(":
            tokens.append("(")
            i += 1
            continue
        if ch == ")":
            tokens.append(")")
            i += 1
            continue
        if ch == '"':
            buf = bytearray()
            i += 1
            while i < n and text[i] != '"':
                c = text[i]
                if c == "\n":
                    raise WastSyntaxError(f"line {line}: unclosed string literal")
                if c == "\\":
                    i += 1
                    if i >= n:
                        raise WastSyntaxError(f"line {line}: dangling escape")
                    esc = text[i]
                    if esc == "t":
                        buf.append(0x09)
                        i += 1
                    elif esc == "n":
                        buf.append(0x0A)
                        i += 1
                    elif esc == "r":
                        buf.append(0x0D)
                        i += 1
                    elif esc == '"':
                        buf.append(0x22)
                        i += 1
                    elif esc == "'":
                        buf.append(0x27)
                        i += 1
                    elif esc == "\\":
                        buf.append(0x5C)
                        i += 1
                    elif esc == "u":
                        if i + 2 >= n or text[i + 1] != "{":
                            raise WastSyntaxError(f"line {line}: bad \\u escape")
                        end = text.find("}", i + 2)
                        if end < 0:
                            raise WastSyntaxError(f"line {line}: unclosed \\u{{...}}")
                        cp = int(text[i + 2 : end].replace("_", ""), 16)
                        buf.extend(chr(cp).encode("utf-8"))
                        i = end + 1
                    else:
                        if i + 1 >= n:
                            raise WastSyntaxError(f"line {line}: bad hex escape")
                        buf.append(int(text[i : i + 2], 16))
                        i += 2
                else:
                    buf.extend(c.encode("utf-8"))
                    i += 1
            if i >= n or text[i] != '"':
                raise WastSyntaxError(f"line {line}: unclosed string literal")
            i += 1
            tokens.append(StrLit(bytes(buf)))
            continue
        start = i
        while i < n and text[i] not in ' \t\r\n()"':
            if text[i] == ";" and i + 1 < n and text[i + 1] in ";)":
                break
            if text[i] == "(" and i + 1 < n and text[i + 1] == ";":
                break
            i += 1
        tokens.append(Atom(text[start:i], line))
    return tokens


def parse_sexprs(text: str) -> list[SExpr]:
    """Parse `.wast` text into a list of top-level `SExpr` nodes."""
    toks = tokenize_wast(text)
    stk: list[tuple[int, list[Any]]] = []
    top: list[SExpr] = []
    pending_id: str | None = None
    for tok in toks:
        if isinstance(tok, tuple) and tok[0] == "@id":
            if not stk:
                pending_id = tok[1]
            continue
        if tok == "(":
            stk.append((0, []))
        elif tok == ")":
            if not stk:
                raise WastSyntaxError("unexpected `)`")
            ln, items = stk.pop()
            if ln == 0 and items and isinstance(items[0], Atom):
                ln = items[0].line
            node = SExpr(items, ln)
            if stk:
                stk[-1][1].append(node)
            else:
                node.test_id = pending_id
                pending_id = None
                top.append(node)
        else:
            if not stk:
                raise WastSyntaxError(f"unexpected top-level token: {tok!r}")
            if stk[-1][0] == 0 and isinstance(tok, Atom):
                stk[-1] = (tok.line, stk[-1][1])
            stk[-1][1].append(tok)
    if stk:
        raise WastSyntaxError("unclosed `(`")
    return top


def is_id(tok: Any) -> bool:
    return isinstance(tok, Atom) and tok.text.startswith("$")


def atom_str(tok: Any) -> str:
    if isinstance(tok, Atom):
        return tok.text
    raise WastSyntaxError(f"expected atom, got {tok!r}")


def head_name(sx: Any) -> str | None:
    if isinstance(sx, SExpr) and sx.items and isinstance(sx.items[0], Atom):
        return sx.items[0].text
    return None


@dataclass
class FuncType:
    params: list[int] = field(default_factory=list)
    results: list[int] = field(default_factory=list)

    def key(self) -> tuple[tuple[int, ...], tuple[int, ...]]:
        return (tuple(self.params), tuple(self.results))


@dataclass
class FuncDef:
    name_id: str | None
    type_idx: int
    local_ids: dict[str, int]
    extra_locals: list[int]
    body_tokens: list[Any]


@dataclass
class GlobalDef:
    name_id: str | None
    val_ty: int
    mut: bool
    init_expr: bytes


@dataclass
class DataSegDef:
    offset_expr: bytes
    payload: bytes


@dataclass
class WasmModuleBuilder:
    """Compiles a `(module ...)` S-expression into standard Wasm binary bytes."""

    types: list[FuncType] = field(default_factory=list)
    type_ids: dict[str, int] = field(default_factory=dict)
    funcs: list[FuncDef] = field(default_factory=list)
    func_ids: dict[str, int] = field(default_factory=dict)
    memories: list[tuple[int, int | None]] = field(default_factory=list)
    mem_ids: dict[str, int] = field(default_factory=dict)
    tables: list[tuple[int, int, int | None]] = field(default_factory=list)
    table_ids: dict[str, int] = field(default_factory=dict)
    globals: list[GlobalDef] = field(default_factory=list)
    global_ids: dict[str, int] = field(default_factory=dict)
    exports: list[tuple[bytes, int, int]] = field(default_factory=list)
    data_segs: list[DataSegDef] = field(default_factory=list)
    imports: list[bytes] = field(default_factory=list)
    elems_count: int = 0
    start_fn: int | None = None
    emit_datacount: bool = False
    datacount_override: int | None = None
    uses_bulk_mem: bool = False

    def intern_type(self, ft: FuncType) -> int:
        k = ft.key()
        for idx, existing in enumerate(self.types):
            if existing.key() == k:
                return idx
        idx = len(self.types)
        self.types.append(ft)
        return idx

    def parse_valtype(self, name: str) -> int:
        if name not in VALTYPE_BYTES:
            raise WastSyntaxError(f"unknown valtype {name!r}")
        return VALTYPE_BYTES[name]

    def parse_type_use(
        self, items: list[Any], pos: int
    ) -> tuple[int, dict[str, int], int]:
        """Parse optional `(type $t)` + `(param ...)*` + `(result ...)*`."""
        explicit_type: int | None = None
        if pos < len(items) and head_name(items[pos]) == "type":
            sub = items[pos].items
            if len(sub) != 2:
                raise WastSyntaxError("expected `(type <idx>)`")
            explicit_type = self.resolve_idx(sub[1], self.type_ids, "type")
            pos += 1

        params: list[int] = []
        results: list[int] = []
        param_names: dict[str, int] = {}
        while pos < len(items) and head_name(items[pos]) in ("param", "result"):
            sx = items[pos]
            kind = sx.items[0].text
            if kind == "param":
                if len(sx.items) >= 2 and is_id(sx.items[1]):
                    if len(sx.items) != 3:
                        raise WastSyntaxError("named `(param $id ty)` takes 1 type")
                    param_names[sx.items[1].text] = len(params)
                    params.append(self.parse_valtype(atom_str(sx.items[2])))
                else:
                    for t_tok in sx.items[1:]:
                        params.append(self.parse_valtype(atom_str(t_tok)))
            else:
                for t_tok in sx.items[1:]:
                    results.append(self.parse_valtype(atom_str(t_tok)))
            pos += 1

        if explicit_type is not None:
            return explicit_type, param_names, pos
        return self.intern_type(FuncType(params, results)), param_names, pos

    def resolve_idx(
        self, tok: Any, id_map: dict[str, int], what: str
    ) -> int:
        s = atom_str(tok)
        if s.startswith("$"):
            if s not in id_map:
                raise WastSyntaxError(f"unknown {what} identifier {s!r}")
            return id_map[s]
        return parse_wat_int(s, bits=32, signed_ok=False)

    def encode_const_expr(self, items: list[Any]) -> bytes:
        out = bytearray()
        self._emit_instr_stream(items, out, {}, [])
        out.append(0x0B)
        return bytes(out)

    def _parse_block_type(self, items: list[Any], pos: int) -> tuple[bytes, int]:
        explicit_type: int | None = None
        if pos < len(items) and head_name(items[pos]) == "type":
            explicit_type = self.resolve_idx(
                items[pos].items[1], self.type_ids, "type"
            )
            pos += 1
        params: list[int] = []
        results: list[int] = []
        while pos < len(items) and head_name(items[pos]) in ("param", "result"):
            sx = items[pos]
            if sx.items[0].text == "param":
                for t in sx.items[1:]:
                    if not is_id(t):
                        params.append(self.parse_valtype(atom_str(t)))
            else:
                for t in sx.items[1:]:
                    results.append(self.parse_valtype(atom_str(t)))
            pos += 1
        if explicit_type is not None:
            return encode_sleb128(explicit_type), pos
        if not params and not results:
            return b"\x40", pos
        if not params and len(results) == 1:
            return bytes([results[0]]), pos
        tidx = self.intern_type(FuncType(params, results))
        return encode_sleb128(tidx), pos

    def _parse_memarg(
        self, items: list[Any], pos: int, nat_align: int
    ) -> tuple[bytes, int]:
        offset = 0
        align_bytes = nat_align
        while pos < len(items) and isinstance(items[pos], Atom):
            t = items[pos].text
            if t.startswith("offset="):
                offset = parse_wat_int(t[7:], bits=32, signed_ok=False)
                pos += 1
            elif t.startswith("align="):
                align_bytes = parse_wat_int(t[6:], bits=32, signed_ok=False)
                if align_bytes == 0 or (align_bytes & (align_bytes - 1)) != 0:
                    raise WastSyntaxError(f"alignment {align_bytes} not power of 2")
                pos += 1
            else:
                break
        align_log2 = int(math.log2(align_bytes))
        return encode_uleb128(align_log2) + encode_uleb128(offset), pos

    def _resolve_label(self, tok: Any, labels: list[str | None]) -> int:
        s = atom_str(tok)
        if s.startswith("$"):
            for depth, lbl in enumerate(reversed(labels)):
                if lbl == s:
                    return depth
            raise WastSyntaxError(f"unknown label {s!r}")
        return parse_wat_int(s, bits=32, signed_ok=False)

    def _emit_folded(
        self, sx: SExpr, out: bytearray, local_ids: dict[str, int],
        labels: list[str | None]
    ) -> None:
        items = sx.items
        if not items:
            return
        op = atom_str(items[0])
        if op in ("block", "loop"):
            pos = 1
            lbl = None
            if pos < len(items) and is_id(items[pos]):
                lbl = items[pos].text
                pos += 1
            bt, pos = self._parse_block_type(items, pos)
            out.append(0x02 if op == "block" else 0x03)
            out.extend(bt)
            labels.append(lbl)
            self._emit_instr_stream(items[pos:], out, local_ids, labels)
            labels.pop()
            out.append(0x0B)
            return
        if op == "if":
            pos = 1
            lbl = None
            if pos < len(items) and is_id(items[pos]):
                lbl = items[pos].text
                pos += 1
            bt, pos = self._parse_block_type(items, pos)
            then_idx = None
            else_idx = None
            for idx in range(pos, len(items)):
                hn = head_name(items[idx])
                if hn == "then" and then_idx is None:
                    then_idx = idx
                elif hn == "else" and else_idx is None:
                    else_idx = idx
            if then_idx is None:
                raise WastSyntaxError("folded `(if ...)` missing `(then ...)`")
            self._emit_instr_stream(items[pos:then_idx], out, local_ids, labels)
            out.append(0x04)
            out.extend(bt)
            labels.append(lbl)
            self._emit_instr_stream(
                items[then_idx].items[1:], out, local_ids, labels
            )
            if else_idx is not None:
                out.append(0x05)
                self._emit_instr_stream(
                    items[else_idx].items[1:], out, local_ids, labels
                )
            labels.pop()
            out.append(0x0B)
            return
        # Regular folded op: `(op imm* child1 child2 ...)`
        imm_end = self._skip_imms_idx(op, items, 1)
        for child in items[imm_end:]:
            if isinstance(child, SExpr):
                self._emit_folded(child, out, local_ids, labels)
            else:
                raise WastSyntaxError(f"unexpected atom {child!r} inside folded `{op}`")
        self._emit_flat_one(items[:imm_end], 0, out, local_ids, labels)

    def _skip_imms_idx(self, op: str, items: list[Any], pos: int) -> int:
        if op in PURE_ZERO_ARG_OPS or op in ("memory.size", "memory.grow", "memory.copy", "memory.fill"):
            return pos
        if op in MEM_OPS:
            while pos < len(items) and isinstance(items[pos], Atom):
                if items[pos].text.startswith(("offset=", "align=")):
                    pos += 1
                else:
                    break
            return pos
        if op in ("i32.const", "i64.const", "br", "br_if", "call",
                  "local.get", "local.set", "local.tee", "global.get", "global.set"):
            return pos + 1
        if op == "br_table":
            while pos < len(items) and isinstance(items[pos], Atom):
                pos += 1
            return pos
        if op == "call_indirect":
            while pos < len(items) and head_name(items[pos]) in ("type", "param", "result"):
                pos += 1
            return pos
        raise WastSyntaxError(f"unsupported folded instruction {op!r}")

    def _emit_flat_one(
        self, items: list[Any], pos: int, out: bytearray,
        local_ids: dict[str, int], labels: list[str | None]
    ) -> int:
        op = atom_str(items[pos])
        pos += 1
        if op in PURE_ZERO_ARG_OPS:
            out.append(PURE_ZERO_ARG_OPS[op])
            return pos
        if op in MEM_OPS:
            opcode, nat_align = MEM_OPS[op]
            memarg, pos = self._parse_memarg(items, pos, nat_align)
            out.append(opcode)
            out.extend(memarg)
            return pos
        if op == "i32.const":
            v = parse_wat_int(atom_str(items[pos]), bits=32, signed_ok=True)
            out.append(0x41)
            out.extend(encode_sleb128(to_signed(v, 32)))
            return pos + 1
        if op == "i64.const":
            v = parse_wat_int(atom_str(items[pos]), bits=64, signed_ok=True)
            out.append(0x42)
            out.extend(encode_sleb128(to_signed(v, 64)))
            return pos + 1
        if op in ("br", "br_if"):
            d = self._resolve_label(items[pos], labels)
            out.append(0x0C if op == "br" else 0x0D)
            out.extend(encode_uleb128(d))
            return pos + 1
        if op == "br_table":
            targets: list[int] = []
            while pos < len(items) and isinstance(items[pos], Atom):
                t = items[pos].text
                if t.startswith("$") or t.lstrip("+-").isdigit() or t.startswith("0x"):
                    targets.append(self._resolve_label(items[pos], labels))
                    pos += 1
                else:
                    break
            if not targets:
                raise WastSyntaxError("br_table requires at least default target")
            vec, default_t = targets[:-1], targets[-1]
            out.append(0x0E)
            out.extend(encode_uleb128(len(vec)))
            for tgt in vec:
                out.extend(encode_uleb128(tgt))
            out.extend(encode_uleb128(default_t))
            return pos
        if op == "call":
            fidx = self.resolve_idx(items[pos], self.func_ids, "func")
            out.append(0x10)
            out.extend(encode_uleb128(fidx))
            return pos + 1
        if op == "call_indirect":
            tidx, _, pos = self.parse_type_use(items, pos)
            out.append(0x11)
            out.extend(encode_uleb128(tidx))
            out.append(0x00)
            return pos
        if op in ("local.get", "local.set", "local.tee"):
            lidx = self.resolve_idx(items[pos], local_ids, "local")
            opc = {"local.get": 0x20, "local.set": 0x21, "local.tee": 0x22}[op]
            out.append(opc)
            out.extend(encode_uleb128(lidx))
            return pos + 1
        if op in ("global.get", "global.set"):
            gidx = self.resolve_idx(items[pos], self.global_ids, "global")
            out.append(0x23 if op == "global.get" else 0x24)
            out.extend(encode_uleb128(gidx))
            return pos + 1
        if op == "memory.size":
            out.extend((0x3F, 0x00))
            return pos
        if op == "memory.grow":
            out.extend((0x40, 0x00))
            return pos
        if op == "memory.copy":
            self.uses_bulk_mem = True
            out.extend((0xFC, 0x0A, 0x00, 0x00))
            return pos
        if op == "memory.fill":
            self.uses_bulk_mem = True
            out.extend((0xFC, 0x0B, 0x00))
            return pos
        if op in ("block", "loop"):
            lbl = None
            if pos < len(items) and is_id(items[pos]):
                lbl = items[pos].text
                pos += 1
            bt, pos = self._parse_block_type(items, pos)
            out.append(0x02 if op == "block" else 0x03)
            out.extend(bt)
            labels.append(lbl)
            return pos
        if op == "if":
            lbl = None
            if pos < len(items) and is_id(items[pos]):
                lbl = items[pos].text
                pos += 1
            bt, pos = self._parse_block_type(items, pos)
            out.append(0x04)
            out.extend(bt)
            labels.append(lbl)
            return pos
        if op == "else":
            if pos < len(items) and is_id(items[pos]):
                pos += 1
            out.append(0x05)
            return pos
        if op == "end":
            if pos < len(items) and is_id(items[pos]):
                pos += 1
            if labels:
                labels.pop()
            out.append(0x0B)
            return pos
        raise WastSyntaxError(f"unsupported Wasm instruction {op!r}")

    def _emit_instr_stream(
        self, items: list[Any], out: bytearray,
        local_ids: dict[str, int], labels: list[str | None]
    ) -> None:
        pos = 0
        while pos < len(items):
            tok = items[pos]
            if isinstance(tok, SExpr):
                self._emit_folded(tok, out, local_ids, labels)
                pos += 1
            else:
                pos = self._emit_flat_one(items, pos, out, local_ids, labels)

    def _collect_decls(self, mod_items: list[Any]) -> None:
        """Pass 1: collect all types, imports, funcs, memories, tables, globals, exports, data."""
        # Pre-pass: register explicit type/func/mem/table/global `$id`s so forward calls work.
        fn_idx = 0
        gl_idx = 0
        mem_idx = 0
        tbl_idx = 0
        ty_idx = 0
        for item in mod_items:
            hn = head_name(item)
            if hn == "type" and len(item.items) >= 2 and is_id(item.items[1]):
                self.type_ids[item.items[1].text] = ty_idx
            if hn == "type":
                ty_idx += 1
            elif hn == "func":
                if len(item.items) >= 2 and is_id(item.items[1]):
                    self.func_ids[item.items[1].text] = fn_idx
                fn_idx += 1
            elif hn == "global":
                if len(item.items) >= 2 and is_id(item.items[1]):
                    self.global_ids[item.items[1].text] = gl_idx
                gl_idx += 1
            elif hn == "memory":
                if len(item.items) >= 2 and is_id(item.items[1]):
                    self.mem_ids[item.items[1].text] = mem_idx
                mem_idx += 1
            elif hn == "table":
                if len(item.items) >= 2 and is_id(item.items[1]):
                    self.table_ids[item.items[1].text] = tbl_idx
                tbl_idx += 1

        # Pass 2: parse declarations
        for item in mod_items:
            hn = head_name(item)
            if hn == "type":
                self._parse_type_decl(item)
            elif hn == "func":
                self._parse_func_decl(item)
            elif hn == "memory":
                self._parse_memory_decl(item)
            elif hn == "table":
                self._parse_table_decl(item)
            elif hn == "global":
                self._parse_global_decl(item)
            elif hn == "export":
                self._parse_export_decl(item)
            elif hn == "data":
                self._parse_data_decl(item)
            elif hn == "import":
                self._parse_import_decl(item)
            elif hn == "elem":
                self.elems_count += 1
            elif hn == "start":
                self.start_fn = self.resolve_idx(item.items[1], self.func_ids, "func")
            elif hn == "datacount":
                self.emit_datacount = True
                if len(item.items) >= 2:
                    self.datacount_override = parse_wat_int(
                        atom_str(item.items[1]), bits=32, signed_ok=False
                    )
            else:
                raise WastSyntaxError(f"unsupported module field `{hn}`")

    def _parse_import_decl(self, sx: SExpr) -> None:
        if len(sx.items) < 4 or not isinstance(sx.items[1], StrLit) or not isinstance(sx.items[2], StrLit):
            raise WastSyntaxError("expected `(import \"mod\" \"name\" <desc>)`")
        mod_b = sx.items[1].raw
        name_b = sx.items[2].raw
        desc = sx.items[3]
        if head_name(desc) == "func":
            pos = 1
            if pos < len(desc.items) and is_id(desc.items[pos]):
                pos += 1
            tidx, _, _ = self.parse_type_use(desc.items, pos)
            entry = (
                encode_uleb128(len(mod_b)) + mod_b
                + encode_uleb128(len(name_b)) + name_b
                + b"\x00" + encode_uleb128(tidx)
            )
            self.imports.append(entry)
        else:
            raise WastSyntaxError(f"unsupported import desc {head_name(desc)!r}")

    def _parse_type_decl(self, sx: SExpr) -> None:
        pos = 1
        if pos < len(sx.items) and is_id(sx.items[pos]):
            pos += 1
        fn_sx = sx.items[pos]
        if head_name(fn_sx) != "func":
            raise WastSyntaxError("expected `(func ...)` inside `(type ...)`")
        params: list[int] = []
        results: list[int] = []
        for sub in fn_sx.items[1:]:
            shn = head_name(sub)
            if shn == "param":
                for t in sub.items[1:]:
                    if not is_id(t):
                        params.append(self.parse_valtype(atom_str(t)))
            elif shn == "result":
                for t in sub.items[1:]:
                    results.append(self.parse_valtype(atom_str(t)))
        self.types.append(FuncType(params, results))

    def _parse_func_decl(self, sx: SExpr) -> None:
        fidx = len(self.funcs)
        pos = 1
        name_id = None
        if pos < len(sx.items) and is_id(sx.items[pos]):
            name_id = sx.items[pos].text
            pos += 1
        while pos < len(sx.items) and head_name(sx.items[pos]) == "export":
            exp_sx = sx.items[pos]
            if len(exp_sx.items) != 2 or not isinstance(exp_sx.items[1], StrLit):
                raise WastSyntaxError("expected `(export \"name\")`")
            self.exports.append((exp_sx.items[1].raw, 0x00, fidx))
            pos += 1
        type_idx, local_ids, pos = self.parse_type_use(sx.items, pos)
        num_params = len(self.types[type_idx].params)
        extra_locals: list[int] = []
        while pos < len(sx.items) and head_name(sx.items[pos]) == "local":
            lsx = sx.items[pos]
            if len(lsx.items) >= 2 and is_id(lsx.items[1]):
                if len(lsx.items) != 3:
                    raise WastSyntaxError("named `(local $id ty)` takes 1 type")
                local_ids[lsx.items[1].text] = num_params + len(extra_locals)
                extra_locals.append(self.parse_valtype(atom_str(lsx.items[2])))
            else:
                for t in lsx.items[1:]:
                    extra_locals.append(self.parse_valtype(atom_str(t)))
            pos += 1
        self.funcs.append(
            FuncDef(name_id, type_idx, local_ids, extra_locals, sx.items[pos:])
        )

    def _parse_memory_decl(self, sx: SExpr) -> None:
        midx = len(self.memories)
        pos = 1
        if pos < len(sx.items) and is_id(sx.items[pos]):
            pos += 1
        while pos < len(sx.items) and head_name(sx.items[pos]) == "export":
            exp_sx = sx.items[pos]
            self.exports.append((exp_sx.items[1].raw, 0x02, midx))
            pos += 1
        if pos < len(sx.items) and head_name(sx.items[pos]) == "data":
            payload = b"".join(
                s.raw for s in sx.items[pos].items[1:] if isinstance(s, StrLit)
            )
            pages = max(1, (len(payload) + 65535) // 65536)
            self.memories.append((pages, pages))
            init_expr = self.encode_const_expr([Atom("i32.const", sx.line), Atom("0", sx.line)])
            self.data_segs.append(DataSegDef(init_expr, payload))
            return
        mn = parse_wat_int(atom_str(sx.items[pos]), bits=32, signed_ok=False)
        pos += 1
        mx = None
        if pos < len(sx.items):
            mx = parse_wat_int(atom_str(sx.items[pos]), bits=32, signed_ok=False)
        self.memories.append((mn, mx))

    def _parse_table_decl(self, sx: SExpr) -> None:
        tidx = len(self.tables)
        pos = 1
        if pos < len(sx.items) and is_id(sx.items[pos]):
            pos += 1
        while pos < len(sx.items) and head_name(sx.items[pos]) == "export":
            self.exports.append((sx.items[pos].items[1].raw, 0x01, tidx))
            pos += 1
        mn = parse_wat_int(atom_str(sx.items[pos]), bits=32, signed_ok=False)
        pos += 1
        mx = None
        if pos < len(sx.items) and atom_str(sx.items[pos]) not in ("funcref", "externref"):
            mx = parse_wat_int(atom_str(sx.items[pos]), bits=32, signed_ok=False)
            pos += 1
        elem_ty = self.parse_valtype(atom_str(sx.items[pos]))
        self.tables.append((elem_ty, mn, mx))

    def _parse_global_decl(self, sx: SExpr) -> None:
        gidx = len(self.globals)
        pos = 1
        name_id = None
        if pos < len(sx.items) and is_id(sx.items[pos]):
            name_id = sx.items[pos].text
            pos += 1
        while pos < len(sx.items) and head_name(sx.items[pos]) == "export":
            self.exports.append((sx.items[pos].items[1].raw, 0x03, gidx))
            pos += 1
        ty_tok = sx.items[pos]
        pos += 1
        if head_name(ty_tok) == "mut":
            mut = True
            val_ty = self.parse_valtype(atom_str(ty_tok.items[1]))
        else:
            mut = False
            val_ty = self.parse_valtype(atom_str(ty_tok))
        init_expr = self.encode_const_expr(sx.items[pos:])
        self.globals.append(GlobalDef(name_id, val_ty, mut, init_expr))

    def _parse_export_decl(self, sx: SExpr) -> None:
        if len(sx.items) != 3 or not isinstance(sx.items[1], StrLit):
            raise WastSyntaxError("expected `(export \"name\" (<kind> <idx>))`")
        name = sx.items[1].raw
        desc = sx.items[2]
        kind_str = head_name(desc)
        if kind_str == "func":
            kind, idx = 0x00, self.resolve_idx(desc.items[1], self.func_ids, "func")
        elif kind_str == "table":
            kind, idx = 0x01, self.resolve_idx(desc.items[1], self.table_ids, "table")
        elif kind_str == "memory":
            kind, idx = 0x02, self.resolve_idx(desc.items[1], self.mem_ids, "memory")
        elif kind_str == "global":
            kind, idx = 0x03, self.resolve_idx(desc.items[1], self.global_ids, "global")
        else:
            raise WastSyntaxError(f"unknown export kind {kind_str!r}")
        self.exports.append((name, kind, idx))

    def _parse_data_decl(self, sx: SExpr) -> None:
        pos = 1
        if pos < len(sx.items) and is_id(sx.items[pos]):
            pos += 1
        off_expr = None
        if pos < len(sx.items) and isinstance(sx.items[pos], SExpr):
            sub = sx.items[pos]
            if head_name(sub) == "offset":
                off_expr = self.encode_const_expr(sub.items[1:])
            else:
                off_expr = self.encode_const_expr([sub])
            pos += 1
        if off_expr is None:
            raise WastSyntaxError("passive data segments unsupported; expected offset expr")
        payload = b"".join(s.raw for s in sx.items[pos:] if isinstance(s, StrLit))
        self.data_segs.append(DataSegDef(off_expr, payload))

    def _section(self, sec_id: int, payload: bytes) -> bytes:
        return bytes([sec_id]) + encode_uleb128(len(payload)) + payload

    def _encode_limits(self, mn: int, mx: int | None) -> bytes:
        if mx is None:
            return b"\x00" + encode_uleb128(mn)
        return b"\x01" + encode_uleb128(mn) + encode_uleb128(mx)

    def compile(self, sx: SExpr) -> bytes:
        pos = 1
        if pos < len(sx.items) and is_id(sx.items[pos]):
            pos += 1
        if pos < len(sx.items) and atom_str_opt(sx.items[pos]) == "binary":
            return b"".join(
                s.raw for s in sx.items[pos + 1 :] if isinstance(s, StrLit)
            )
        self._collect_decls(sx.items[pos:])

        # Pre-encode function bodies (may intern block types into self.types!)
        encoded_bodies: list[bytes] = []
        for fn in self.funcs:
            b = bytearray()
            # RLE local groups
            runs: list[tuple[int, int]] = []
            for lt in fn.extra_locals:
                if runs and runs[-1][1] == lt:
                    runs[-1] = (runs[-1][0] + 1, lt)
                else:
                    runs.append((1, lt))
            b.extend(encode_uleb128(len(runs)))
            for cnt, lt in runs:
                b.extend(encode_uleb128(cnt))
                b.append(lt)
            self._emit_instr_stream(fn.body_tokens, b, fn.local_ids, [])
            b.append(0x0B)
            encoded_bodies.append(bytes(b))

        out = bytearray(b"\x00asm\x01\x00\x00\x00")
        if self.types:
            p = bytearray(encode_uleb128(len(self.types)))
            for ft in self.types:
                p.append(0x60)
                p.extend(encode_uleb128(len(ft.params)))
                p.extend(ft.params)
                p.extend(encode_uleb128(len(ft.results)))
                p.extend(ft.results)
            out.extend(self._section(1, bytes(p)))
        if self.imports:
            p = bytearray(encode_uleb128(len(self.imports)))
            for imp_ent in self.imports:
                p.extend(imp_ent)
            out.extend(self._section(2, bytes(p)))
        if self.funcs:
            p = bytearray(encode_uleb128(len(self.funcs)))
            for fn in self.funcs:
                p.extend(encode_uleb128(fn.type_idx))
            out.extend(self._section(3, bytes(p)))
        if self.tables:
            p = bytearray(encode_uleb128(len(self.tables)))
            for ety, mn, mx in self.tables:
                p.append(ety)
                p.extend(self._encode_limits(mn, mx))
            out.extend(self._section(4, bytes(p)))
        if self.memories:
            p = bytearray(encode_uleb128(len(self.memories)))
            for mn, mx in self.memories:
                p.extend(self._encode_limits(mn, mx))
            out.extend(self._section(5, bytes(p)))
        if self.globals:
            p = bytearray(encode_uleb128(len(self.globals)))
            for gl in self.globals:
                p.append(gl.val_ty)
                p.append(1 if gl.mut else 0)
                p.extend(gl.init_expr)
            out.extend(self._section(6, bytes(p)))
        if self.exports:
            p = bytearray(encode_uleb128(len(self.exports)))
            for name, kind, idx in self.exports:
                p.extend(encode_uleb128(len(name)))
                p.extend(name)
                p.append(kind)
                p.extend(encode_uleb128(idx))
            out.extend(self._section(7, bytes(p)))
        if self.start_fn is not None:
            out.extend(self._section(8, encode_uleb128(self.start_fn)))
        if self.emit_datacount:
            dc = (
                self.datacount_override
                if self.datacount_override is not None
                else len(self.data_segs)
            )
            out.extend(self._section(12, encode_uleb128(dc)))
        if encoded_bodies:
            p = bytearray(encode_uleb128(len(encoded_bodies)))
            for body in encoded_bodies:
                p.extend(encode_uleb128(len(body)))
                p.extend(body)
            out.extend(self._section(10, bytes(p)))
        if self.data_segs:
            p = bytearray(encode_uleb128(len(self.data_segs)))
            for seg in self.data_segs:
                p.append(0x00)
                p.extend(seg.offset_expr)
                p.extend(encode_uleb128(len(seg.payload)))
                p.extend(seg.payload)
            out.extend(self._section(11, bytes(p)))
        return bytes(out)


def atom_str_opt(tok: Any) -> str | None:
    return tok.text if isinstance(tok, Atom) else None


def compile_module_sexpr(sx: SExpr) -> bytes:
    """Compile a `(module ...)` or `(module binary ...)` SExpr into `.wasm` bytes."""
    return WasmModuleBuilder().compile(sx)


@dataclass
class WastAction:
    kind: str  # "invoke"
    module_id: str | None
    export_name: str
    args: list[tuple[str, str]]  # [("i32"|"i64", canonical_u64_hex_or_dec)]


@dataclass
class WastCommand:
    kind: str  # module, assert_return, assert_trap, assert_invalid, assert_malformed, ...
    line: int
    test_id: str | None = None
    module_id: str | None = None
    wasm_bytes: bytes | None = None
    action: WastAction | None = None
    expected: list[tuple[str, str]] = field(default_factory=list)
    message: str = ""
    skip_reason: str | None = None


def parse_const_val(sx: SExpr) -> tuple[str, str]:
    """Parse `(i32.const v)` or `(i64.const v)` into `(ty, signed_str)`."""
    if not isinstance(sx, SExpr) or len(sx.items) != 2:
        raise WastSyntaxError(f"expected const SExpr, got {sx!r}")
    op = atom_str(sx.items[0])
    if op == "i32.const":
        u = parse_wat_int(atom_str(sx.items[1]), bits=32, signed_ok=True)
        return ("i32", str(to_signed(u, 32)))
    if op == "i64.const":
        u = parse_wat_int(atom_str(sx.items[1]), bits=64, signed_ok=True)
        return ("i64", str(to_signed(u, 64)))
    raise WastSyntaxError(f"unsupported const type {op!r}")


def parse_action(sx: SExpr) -> WastAction:
    if not isinstance(sx, SExpr) or head_name(sx) != "invoke":
        raise WastSyntaxError(f"expected `(invoke ...)`, got {sx!r}")
    pos = 1
    mod_id = None
    if pos < len(sx.items) and is_id(sx.items[pos]):
        mod_id = sx.items[pos].text
        pos += 1
    if pos >= len(sx.items) or not isinstance(sx.items[pos], StrLit):
        raise WastSyntaxError("expected export name string in `(invoke ...)`")
    export_name = sx.items[pos].raw.decode("utf-8", errors="surrogateescape")
    pos += 1
    args = [parse_const_val(a) for a in sx.items[pos:]]
    return WastAction("invoke", mod_id, export_name, args)


def parse_wast_script(text: str) -> list[WastCommand]:
    """Parse a `.wast` test script into structured `WastCommand` entries."""
    cmds: list[WastCommand] = []
    for sx in parse_sexprs(text):
        hn = head_name(sx)
        tid = sx.test_id
        if hn == "module":
            mod_id = sx.items[1].text if len(sx.items) >= 2 and is_id(sx.items[1]) else None
            try:
                wasm = compile_module_sexpr(sx)
                cmds.append(WastCommand("module", sx.line, test_id=tid, module_id=mod_id, wasm_bytes=wasm))
            except WastSyntaxError as exc:
                cmds.append(WastCommand("module", sx.line, test_id=tid, module_id=mod_id, skip_reason=str(exc)))
        elif hn == "invoke":
            try:
                act = parse_action(sx)
                cmds.append(WastCommand("invoke", sx.line, test_id=tid, action=act))
            except WastSyntaxError as exc:
                cmds.append(WastCommand("invoke", sx.line, test_id=tid, skip_reason=str(exc)))
        elif hn == "assert_return":
            try:
                act = parse_action(sx.items[1])
                exp = [parse_const_val(e) for e in sx.items[2:]]
                cmds.append(WastCommand("assert_return", sx.line, test_id=tid, action=act, expected=exp))
            except WastSyntaxError as exc:
                cmds.append(WastCommand("assert_return", sx.line, test_id=tid, skip_reason=str(exc)))
        elif hn in ("assert_trap", "assert_exhaustion"):
            msg = sx.items[2].raw.decode("utf-8", "replace") if len(sx.items) >= 3 and isinstance(sx.items[2], StrLit) else ""
            target = sx.items[1]
            try:
                if head_name(target) == "module":
                    wasm = compile_module_sexpr(target)
                    cmds.append(WastCommand(f"{hn}_module", sx.line, test_id=tid, wasm_bytes=wasm, message=msg))
                else:
                    act = parse_action(target)
                    cmds.append(WastCommand(hn, sx.line, test_id=tid, action=act, message=msg))
            except WastSyntaxError as exc:
                cmds.append(WastCommand(hn, sx.line, test_id=tid, message=msg, skip_reason=str(exc)))
        elif hn in ("assert_invalid", "assert_malformed"):
            msg = sx.items[2].raw.decode("utf-8", "replace") if len(sx.items) >= 3 and isinstance(sx.items[2], StrLit) else ""
            target = sx.items[1]
            try:
                wasm = compile_module_sexpr(target)
                cmds.append(WastCommand(hn, sx.line, test_id=tid, wasm_bytes=wasm, message=msg))
            except WastSyntaxError as exc:
                cmds.append(WastCommand(hn, sx.line, test_id=tid, message=msg, skip_reason=str(exc)))
        elif hn == "register":
            cmds.append(WastCommand("register", sx.line, test_id=tid, skip_reason="register unsupported in 0-WASI"))
        else:
            cmds.append(WastCommand(hn or "unknown", sx.line, test_id=tid, skip_reason=f"unsupported directive {hn!r}"))
    return cmds


def _read_uleb(data: bytes, pos: int) -> tuple[int, int]:
    val, shift = 0, 0
    while True:
        if pos >= len(data):
            raise ValueError("EOF in uleb")
        b = data[pos]
        pos += 1
        val |= (b & 0x7F) << shift
        if (b & 0x80) == 0:
            return val, pos
        shift += 7
        if shift > 35:
            raise ValueError("overlong uleb")


def _skip_sleb(data: bytes, pos: int) -> int:
    for _ in range(12):
        if pos >= len(data):
            raise ValueError("EOF in sleb")
        b = data[pos]
        pos += 1
        if (b & 0x80) == 0:
            return pos
    raise ValueError("overlong sleb")


def classify_wasm_binary(data: bytes) -> dict[str, Any]:
    """Inspect a `.wasm` binary to classify opcode coverage and `Decode`/`Normalize` support."""
    reasons_decode: list[str] = []
    reasons_norm: list[str] = []
    used_ops: set[str] = set()

    if len(data) < 8 or data[:8] != b"\x00asm\x01\x00\x00\x00":
        return {
            "parse_ok": False,
            "decode_supported": False,
            "normalize_supported": False,
            "decode_reasons": ["bad_header"],
            "normalize_reasons": ["bad_header"],
            "used_ops": [],
        }

    pos = 8
    secs: list[tuple[int, bytes]] = []
    try:
        while pos < len(data):
            sid = data[pos]
            pos += 1
            slen, pos = _read_uleb(data, pos)
            if pos + slen > len(data):
                raise ValueError("truncated section")
            secs.append((sid, data[pos : pos + slen]))
            pos += slen
    except ValueError as exc:
        return {
            "parse_ok": False,
            "decode_supported": False,
            "normalize_supported": False,
            "decode_reasons": [str(exc)],
            "normalize_reasons": [str(exc)],
            "used_ops": [],
        }

    sec_ids = [s for s, _ in secs if s != 0]
    for s in sec_ids:
        if s in (2, 4, 8, 9, 11, 12):
            reasons_decode.append(f"section_{s}")
        if s == 8:
            reasons_norm.append("section_8_start")

    sec_map = {s: p for s, p in secs if s != 0}
    if 2 in sec_map:
        try:
            imp_cnt, _ = _read_uleb(sec_map[2], 0)
            if imp_cnt > 0:
                reasons_decode.append("import")
                reasons_norm.append("import")
        except ValueError:
            reasons_norm.append("malformed_import_sec")
    if 9 in sec_map:
        try:
            elem_cnt, _ = _read_uleb(sec_map[9], 0)
            if elem_cnt > 0:
                reasons_norm.append("elem_nonempty")
        except ValueError:
            reasons_norm.append("malformed_elem_sec")
    if 1 in sec_map:
        p, cur = sec_map[1], 0
        try:
            nt, cur = _read_uleb(p, cur)
            for _ in range(nt):
                if p[cur] != 0x60:
                    reasons_decode.append("bad_type_form")
                    reasons_norm.append("bad_type_form")
                    break
                cur += 1
                np, cur = _read_uleb(p, cur)
                if np > 4:
                    reasons_decode.append("arity>4")
                for _ in range(np):
                    if p[cur] not in (0x7F, 0x7E):
                        tag = "float" if p[cur] in (0x7D, 0x7C) else "non_int_ty"
                        reasons_decode.append(tag)
                        reasons_norm.append(tag)
                    cur += 1
                nr, cur = _read_uleb(p, cur)
                if nr > 2:
                    reasons_decode.append("results>2")
                    reasons_norm.append("results>2")
                for _ in range(nr):
                    if p[cur] not in (0x7F, 0x7E):
                        tag = "float" if p[cur] in (0x7D, 0x7C) else "non_int_ty"
                        reasons_decode.append(tag)
                        reasons_norm.append(tag)
                    cur += 1
        except (ValueError, IndexError):
            reasons_decode.append("malformed_type_sec")
            reasons_norm.append("malformed_type_sec")

    if 6 in sec_map:
        p, cur = sec_map[6], 0
        try:
            ng, cur = _read_uleb(p, cur)
            for _ in range(ng):
                cur += 1
                mut = p[cur]
                cur += 1
                if mut == 1:
                    reasons_decode.append("mutable_global")
                while p[cur] != 0x0B:
                    cur += 1
                cur += 1
        except (ValueError, IndexError):
            pass

    if 10 in sec_map:
        p, cur = sec_map[10], 0
        try:
            nf, cur = _read_uleb(p, cur)
            for _ in range(nf):
                bsz, cur = _read_uleb(p, cur)
                bend = cur + bsz
                nloc, c = _read_uleb(p, cur)
                for _ in range(nloc):
                    _, c = _read_uleb(p, c)
                    vt = p[c]
                    if vt not in (0x7F, 0x7E):
                        tag = "float" if vt in (0x7D, 0x7C) else "non_int_ty"
                        reasons_decode.append(tag)
                        reasons_norm.append(tag)
                    c += 1
                while c < bend:
                    op = p[c]
                    c += 1
                    if op not in NORMALIZE_SINGLE_OPCODES:
                        reasons_decode.append(f"op_{op:#04x}")
                        reasons_norm.append(f"op_{op:#04x}")
                        break
                    if op not in DECODE_SINGLE_OPCODES:
                        reasons_decode.append(f"op_{op:#04x}")
                    if op == 0xFC:
                        sub, c = _read_uleb(p, c)
                        key = 0xFC00 | sub
                        if sub == 0x0A:
                            used_ops.add("memory.copy")
                            c += 2
                        elif sub == 0x0B:
                            used_ops.add("memory.fill")
                            c += 1
                        else:
                            reasons_decode.append(f"op_fc_{sub:#x}")
                            reasons_norm.append(f"op_fc_{sub:#x}")
                            break
                        continue
                    if op in OPCODE_NAMES and op not in (0x05, 0x0B):
                        used_ops.add(OPCODE_NAMES[op])
                    if op in (0x02, 0x03, 0x04):
                        c = _skip_sleb(p, c)
                    elif op in (0x0C, 0x0D, 0x10, 0x20, 0x21, 0x22, 0x23, 0x24):
                        _, c = _read_uleb(p, c)
                    elif op == 0x0E:
                        cnt, c = _read_uleb(p, c)
                        for _ in range(cnt + 1):
                            _, c = _read_uleb(p, c)
                    elif op in (0x3F, 0x40):
                        c += 1
                    elif op in (0x41, 0x42):
                        c = _skip_sleb(p, c)
                    elif op in (
                        0x28, 0x29, 0x2C, 0x2D, 0x2E, 0x2F,
                        0x30, 0x31, 0x32, 0x33, 0x34, 0x35,
                        0x36, 0x37, 0x3A, 0x3B, 0x3C, 0x3D, 0x3E,
                    ):
                        _, c = _read_uleb(p, c)
                        _, c = _read_uleb(p, c)
                cur = bend
        except (ValueError, IndexError):
            reasons_decode.append("malformed_code_sec")
            reasons_norm.append("malformed_code_sec")

    return {
        "parse_ok": True,
        "decode_supported": len(reasons_decode) == 0,
        "normalize_supported": len(reasons_norm) == 0,
        "decode_reasons": sorted(set(reasons_decode)),
        "normalize_reasons": sorted(set(reasons_norm)),
        "used_ops": sorted(used_ops),
    }
