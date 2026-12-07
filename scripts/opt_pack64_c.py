#!/usr/bin/env python3
"""Pure-bytecode C-level pass for Lean-generated `Pack64VM.c` (threaded256 & V6 EBB/K=8).

Modes:
  - `256` / `threaded256` / `switch256` / `128` / `auto`: legacy dispatch-ladder -> switch/goto
    transform (100% backwards-compatible with `scripts/check_pack64_vm.py` and unit tests).
  - `v6`: x86-64 Zen 3/5 Op-Cache safe (`<= 23 KiB` `.text.vm_hot`, `0` spills) pure-bytecode
    direct-threaded EBB VM with `%r14` accumulator, zero-spill `h_call`/`h_ret`, branchless
    12-insn `CMOV`, local `cmp`-sinking, 2-pass decode-time leaf inlining (`<= 64` ops),
    bitwise/equality commutative canon, hot 64-bit bitops, and `.text.vm_cold` generic stdlib
    kernels (`MemKernel`, `LimbKernel`, `ScanKernel`).
  - `v6-zen5`: Zen 5 `32 KiB` Op-Cache profile (`%r14+%r15` 2-reg accumulator + `r1`-only +
    2-op acc tiles + wider cloning).
  - `v6-arm64`: AArch64 `--no-clone` + 2-reg accumulator (`<= 24 KiB`, `0 bl`, `0 sp`).
  - `v6-arm64-k8`: AArch64 Neoverse-V2 `K=8` `preserve_none` 15-GPR pinning `s0..s7`
    (`<= 24 KiB`, `0 bl`, `0 sp`), with sound `fn_ro_mask` + intra-EBB write-through sync.
  - `v6-auto`: selects `v6-arm64-k8` on aarch64 and `v6` on x86-64.

100% pure-bytecode interpreter pass: ZERO JIT, ZERO native compilation, ZERO input-program
knowledge, ZERO Lean TCB changes.
"""

from __future__ import annotations

import argparse
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
from dataclasses import dataclass
from pathlib import Path
try:
    from _opt_pack64_v6_lower import _V6_MATCH_AND_LOWER_C
    from _opt_pack64_v6_rt import (
        _V6_COMPILE_AND_ENTRY_C,
        _V6_KERNELS_AND_COLD_C,
        _V6_RAW_DECODE_AND_LIVE_C,
    )
except ImportError:
    _scripts_dir = str(Path(__file__).resolve().parent)
    if _scripts_dir not in sys.path:
        sys.path.insert(0, _scripts_dir)
    from _opt_pack64_v6_lower import _V6_MATCH_AND_LOWER_C  # type: ignore
    from _opt_pack64_v6_rt import (  # type: ignore
        _V6_COMPILE_AND_ENTRY_C,
        _V6_KERNELS_AND_COLD_C,
        _V6_RAW_DECODE_AND_LIVE_C,
    )

OPT_MARKER_128 = "/* opt_pack64_c: unified 128-way threaded switch */"
OPT_MARKER_256 = "/* opt_pack64_c: unified 256-way threaded switch */"
OPT_MARKER_THREADED_256 = "/* opt_pack64_c: unified 256-way direct-threaded dispatch */"
OPT_MARKER_V6 = "/* opt_pack64_c: V6 pure-bytecode direct-threaded EBB VM */"
OPT_MARKER = OPT_MARKER_THREADED_256

V6_MODES = ("v6", "v6-zen5", "v6-arm64", "v6-arm64-k8", "v6-auto")
ALL_MODES = ("256", "threaded256", "switch256", "128", "auto", *V6_MODES)

DEFAULT_LEANC_ARGS = [
    "-O3",
    "-DNDEBUG",
    "-mllvm", "-tail-dup-pred-size=500",
    "-mllvm", "-tail-dup-indirect-size=100",
    "-mllvm", "-tail-dup-placement-threshold=100",
    "-mllvm", "-tail-dup-size=100",
    "-mllvm", "-enable-tail-merge=false",
]
V6_LEANC_ARGS = ["-Os", "-DNDEBUG"]

KNOWN_V6_OPCODES: frozenset[int] = frozenset(list(range(127)) + [128, 129, 130, 255])

FUNC_DEF_RE = re.compile(
    r"LEAN_EXPORT\s+lean_object\*\s+"
    r"(lp_[A-Za-z0-9_]*runPackedLoop(?:___redArg)?)\s*\(([^;{}]*)\)\s*\{"
)
FIRST_RUNG_RE = re.compile(
    r"(?P<kvar>[A-Za-z_][A-Za-z0-9_]*)\s*=\s*(?P<kval>[0-9]+)\s*;\s*"
    r"(?P<eqvar>[A-Za-z_][A-Za-z0-9_]*)\s*=\s*lean_uint8_dec_eq\(\s*"
    r"(?P<opvar>[A-Za-z_][A-Za-z0-9_]*)\s*,\s*(?P=kvar)\s*\)\s*;\s*"
    r"if\s*\(\s*(?P=eqvar)\s*==\s*0\s*\)\s*\{"
)
NESTED_RUNG_RE = re.compile(
    r"^\s*(?:uint8_t\s+[A-Za-z_][A-Za-z0-9_]*\s*;\s*)*"
    r"(?P<kvar>[A-Za-z_][A-Za-z0-9_]*)\s*=\s*(?P<kval>[0-9]+)\s*;\s*"
    r"(?P<eqvar>[A-Za-z_][A-Za-z0-9_]*)\s*=\s*lean_uint8_dec_eq\(\s*"
    r"(?P<opvar>[A-Za-z_][A-Za-z0-9_]*)\s*,\s*(?P=kvar)\s*\)\s*;\s*"
    r"if\s*\(\s*(?P=eqvar)\s*==\s*0\s*\)\s*\{"
)
ELSE_OPEN_RE = re.compile(r"\s*else\s*\{")


@dataclass(frozen=True)
class TransformStats:
    func_name: str
    op_var: str
    num_arms: int
    has_cold_255: bool
    inlined_jps: int
    table_size: int = 256
    mode: str = "256"
    is_pc_byte: bool = True


def _find_matching_brace(text: str, open_idx: int) -> int:
    if open_idx >= len(text) or text[open_idx] != "{":
        raise ValueError(f"expected '{{' at index {open_idx}")
    depth = 0
    i, n = open_idx, len(text)
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if ch == "/" and nxt == "/":
            nl = text.find("\n", i + 2)
            i = n if nl == -1 else nl + 1
            continue
        if ch == "/" and nxt == "*":
            end = text.find("*/", i + 2)
            if end == -1:
                raise ValueError("unterminated C block comment")
            i = end + 2
            continue
        if ch in ('"', "'"):
            quote = ch
            i += 1
            while i < n:
                if text[i] == "\\":
                    i += 2
                elif text[i] == quote:
                    i += 1
                    break
                else:
                    i += 1
            continue
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return i
        i += 1
    raise ValueError(f"unmatched '{{' starting at index {open_idx}")


def _extract_if_else_pair(body: str, open_then: int) -> tuple[str, str, int]:
    close_then = _find_matching_brace(body, open_then)
    then_inner = body[open_then + 1 : close_then]
    m_else = ELSE_OPEN_RE.match(body, close_then + 1)
    if not m_else:
        raise ValueError(f"expected `else {{` after `}}` at offset {close_then}")
    open_else = m_else.end() - 1
    close_else = _find_matching_brace(body, open_else)
    return then_inner, body[open_else + 1 : close_else], close_else + 1


def _parse_dispatch_ladder(
    body: str, min_arms: int
) -> tuple[int, int, str, list[tuple[int, str, str, str]], str]:
    m0 = FIRST_RUNG_RE.search(body)
    if not m0:
        raise ValueError("could not locate `lean_uint8_dec_eq` dispatch ladder")
    span_start, op_var, k0 = m0.start(), m0.group("opvar"), int(m0.group("kval"))
    then_inner, else_inner, span_end = _extract_if_else_pair(body, m0.end() - 1)
    seen_ops: set[int] = {k0}
    rungs: list[tuple[int, str, str, str]] = [
        (k0, m0.group("kvar"), m0.group("eqvar"), else_inner.strip())
    ]
    cur = then_inner
    while True:
        mn = NESTED_RUNG_RE.match(cur)
        if not mn:
            fallback_body = cur.strip()
            break
        if mn.group("opvar") != op_var:
            raise ValueError(
                f"dispatch ladder switched operand from `{op_var}` to `{mn.group('opvar')}`"
            )
        kv = int(mn.group("kval"))
        if kv in seen_ops:
            raise ValueError(f"duplicate opcode {kv} in dispatch ladder")
        next_then, arm_else, after_else = _extract_if_else_pair(cur, mn.end() - 1)
        trailing = cur[after_else:].strip()
        if trailing:
            raise ValueError(
                f"unexpected trailing code after else-branch of opcode {kv}: {trailing[:80]!r}"
            )
        seen_ops.add(kv)
        rungs.append((kv, mn.group("kvar"), mn.group("eqvar"), arm_else.strip()))
        cur = next_then
    if len(rungs) < min_arms:
        raise ValueError(
            f"dispatch ladder has only {len(rungs)} arms (< required minimum {min_arms})"
        )
    return span_start, span_end, op_var, rungs, fallback_body


def _materialize_ladder_consts(
    arm_body: str, known_consts: dict[str, int], outer_declared: set[str]
) -> str:
    idents = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", arm_body))
    needed = sorted(idents & known_consts.keys())
    if not needed:
        return arm_body
    prefix_lines: list[str] = []
    for var in needed:
        if re.search(rf"\b{re.escape(var)}\s*=(?!=)", arm_body):
            raise ValueError(f"arm unexpectedly assigns to dispatch-ladder variable `{var}`")
        val = known_consts[var]
        if var in outer_declared:
            prefix_lines.append(f"{var} = {val};")
        else:
            prefix_lines.append(f"const uint8_t {var} = {val};")
    return "\n".join(prefix_lines) + "\n" + arm_body


def _inline_shared_tail_jps(func_body: str, min_refs: int = 3) -> tuple[str, int]:
    jp_pat = re.compile(r"^(v___jp_[0-9]+_):\s*\{", re.M)
    blocks: dict[str, tuple[int, int, str]] = {}
    for m in jp_pat.finditer(func_body):
        label = m.group(1)
        open_idx = m.end() - 1
        close_idx = _find_matching_brace(func_body, open_idx)
        blocks[label] = (m.start(), close_idx + 1, func_body[open_idx + 1 : close_idx].strip())
    inlined = 0
    for label, (_, _, inner) in list(blocks.items()):
        goto_re = re.compile(rf"\bgoto\s+{re.escape(label)}\s*;")
        if len(goto_re.findall(func_body)) < min_refs:
            continue
        if not inner.endswith("goto _start;"):
            continue
        if re.search(r"\breturn\b|^[A-Za-z_][A-Za-z0-9_]*:\s*$", inner, re.M):
            continue
        if len(inner.splitlines()) > 45:
            continue
        replacement = "{\n" + inner + "\n}"
        func_body = goto_re.sub(lambda _m, r=replacement: r, func_body)
        inlined += 1
    return func_body, inlined


def _parse_params(param_str: str) -> list[tuple[str, str]]:
    out: list[tuple[str, str]] = []
    for part in param_str.split(","):
        part = part.strip()
        m = re.match(r"^(.*?)([A-Za-z_][A-Za-z0-9_]*)$", part)
        if not m:
            raise ValueError(f"cannot parse C parameter `{part}`")
        out.append((m.group(1).strip(), m.group(2).strip()))
    if len(out) != 6:
        raise ValueError(f"expected 6 params in runPackedLoop___redArg, got {len(out)}")
    return out


def _build_switch_128(op_var: str, arms: dict[int, str], fallback_body: str) -> tuple[str, bool]:
    has_cold_255 = 255 in arms
    if has_cold_255 and 127 in arms:
        raise ValueError("dispatch ladder contains both opcode 127 and cold escape 255")
    bad_high = sorted(k for k in arms if k >= 127 and k != 255)
    if bad_high and not (bad_high == [127] and not has_cold_255):
        raise ValueError(
            f"opcode(s) {bad_high} out of 128-way range (expected 0..126 plus optional 255)"
        )
    mapped = {(127 if k == 255 else k): code for k, code in arms.items()}
    default_body = mapped.get(127, fallback_body or "goto _start;")
    lines = [OPT_MARKER_128, f"switch ((uint8_t)({op_var} & 127U)) {{"]
    for k in range(127):
        if k in mapped:
            lines.extend([f"case {k}: {{", mapped[k], "} break;"])
    for k in range(127):
        if k not in mapped:
            lines.append(f"case {k}:")
    lines.extend(["case 127:", "default: {", default_body, "} break;", "}"])
    return "\n".join(lines), has_cold_255


def _build_switch_256(op_var: str, arms: dict[int, str], fallback_body: str) -> tuple[str, bool]:
    bad = sorted(k for k in arms if k < 0 or k > 255)
    if bad:
        raise ValueError(f"opcode(s) {bad} out of 256-way uint8 range (expected 0..255)")
    default_body = fallback_body or "goto _start;"
    lines = [OPT_MARKER_256, f"switch ((uint8_t)({op_var})) {{"]
    for k in range(256):
        if k in arms:
            lines.extend([f"case {k}: {{", arms[k], "} break;"])
    for k in range(256):
        if k not in arms:
            lines.append(f"case {k}:")
    lines.extend(["default: {", default_body, "} break;", "}"])
    return "\n".join(lines), (255 in arms)


def _build_threaded_256(
    op_var: str, w_var: str, pc_expr: str, arms: dict[int, str], fallback_body: str
) -> tuple[str, bool]:
    bad = sorted(k for k in arms if k < 0 or k > 255)
    if bad:
        raise ValueError(f"opcode(s) {bad} out of 256-way uint8 range (expected 0..255)")
    default_body = fallback_body or "goto _start;"
    missing_slots = [k for k in range(256) if k not in arms]
    jt_entries = ", ".join(f"&&_p64_op_{k}" if k in arms else "&&_p64_def" for k in range(256))
    lines = [
        OPT_MARKER_THREADED_256,
        "#if defined(__GNUC__) || defined(__clang__)",
        "#define _P64_CASE(k) _p64_op_##k:",
        "#define _P64_DEFAULT _p64_def:",
        "#define _P64_BREAK",
        f"#define _P64_DISPATCH() do {{ uint8_t _p64_op = lean_byte_array_uget({w_var}, {pc_expr}); "
        "goto *_p64_jt[_p64_op]; } while (0)",
        f"static const void * const _p64_jt[256] = {{ {jt_entries} }};",
        f"goto *_p64_jt[(uint8_t)({op_var})];",
        "#else",
        "#define _P64_CASE(k) case k:",
        "#define _P64_DEFAULT default:",
        "#define _P64_BREAK break;",
        "#define _P64_DISPATCH() goto _start",
        f"switch ((uint8_t)({op_var})) {{",
        "#endif",
    ]
    for k in range(256):
        if k in arms:
            lines.extend([f"_P64_CASE({k}) {{", arms[k], "} _P64_BREAK"])
    if missing_slots:
        lines.append("#if !defined(__GNUC__) && !defined(__clang__)")
        for k in missing_slots:
            lines.append(f"case {k}:")
        lines.append("#endif")
    lines.extend(["_P64_DEFAULT {", default_body, "} _P64_BREAK"])
    lines.extend(["#if !defined(__GNUC__) && !defined(__clang__)", "}", "#endif"])
    return "\n".join(lines), (255 in arms)


# =============================================================================
# V6 Pure-Bytecode Direct-Threaded EBB + Hardware-Acc + AArch64 K=8 Generator
# =============================================================================

_V6_PRIMS: dict[str, tuple[int, bool, bool]] = {
    "ADD64I":    (8,  False, True),
    "ADD32I":    (8,  False, True),
    "MOVI32":    (8,  False, True),
    "LEA64":     (8,  False, True),
    "LEA32":     (8,  False, True),
    "SHRAND":    (8,  False, True),
    "SHRXOR":    (8,  False, True),
    "SHROR":     (8,  False, True),
    "BITR":      (4,  False, True),
    "SUB32":     (4,  False, True),
    "SUB64":     (4,  False, True),
    "MULI32":    (8,  False, True),
    "LD4":       (8,  False, True),
    "LD4S":      (8,  False, True),
    "LD8":       (8,  False, True),
    "LD8S":      (8,  False, True),
    "LD1":       (8,  False, True),
    "LD1S":      (8,  False, True),
    "ST4":       (8,  False, False),
    "ST4S":      (8,  False, False),
    "ST4I":      (8,  False, False),
    "ST1":       (8,  False, False),
    "ST1I":      (8,  False, False),
    "ST8":       (8,  False, False),
    "JLT_RR":    (8,  True,  False),
    "JEQ_RR":    (8,  True,  False),
    "JEQ_RI8":   (8,  True,  False),
    "JLT_RI8":   (8,  True,  False),
    "JEQ_RI32":  (12, True,  False),
    "JLT_RI32":  (12, True,  False),
    "JTST8":     (8,  True,  False),
    "JTST32":    (12, True,  False),
    "JS8":       (8,  True,  False),
    "INCJLT":    (8,  True,  False),
    "JMP":       (4,  True,  False),
    "AND_RR":    (4,  False, True),
    "OR_RR":     (4,  False, True),
    "XOR_RR":    (4,  False, True),
    "LD4D":      (8,  False, True),
    "LD8D":      (8,  False, True),
    "LD1D":      (8,  False, True),
    "JS64":      (8,  True,  False),
    "JULT_RR":   (8,  True,  False),
    "JUGE_RR":   (8,  True,  False),
    "JNE_RI8":   (8,  True,  False),
    "JNE_RI32":  (12, True,  False),
    "SELECT":    (4,  False, True),
    "CMOV_EQ":   (8,  False, True),
    "CMOV_LT":   (8,  False, True),
    "CMOV_EQI8": (8,  False, True),
    "CMOV_LTI8": (8,  False, True),
    "CMP_RR":    (4,  False, True),
    "CMP_RI8":   (4,  False, True),
}

# Compact rule specification: "K0|role:K1|..." (already pruned of zero-hit & <30k-hit rules).
_V6_RULE_STRS: tuple[str, ...] = (
    # 1. Hot 0-STLF Load + Branch
    "LD1|a:JEQ_RI8", "LD1S|a:JEQ_RI8", "LD1|a:JS8", "LD1S|a:JS8", "LD1|a:JTST8",
    "LD4|a:JEQ_RI8", "LD4S|a:JEQ_RI8", "LD4|a:JEQ_RI32", "LD4S|a:JEQ_RI32",
    "LD4|a:JLT_RR", "LD4S|a:JLT_RR", "LD4|a:JEQ_RR", "LD4|a:JTST8", "LD4|a:JTST32",
    "LD4S|a:JTST8", "LD8|a:JEQ_RI8", "LD8|a:JLT_RR", "LD8S|a:JLT_RR", "LD8|a:JEQ_RR",
    "LD4|JLT_RR",
    # 2. EBB Branch-Crossing Pairs
    "JEQ_RI8|ADD64I", "JEQ_RI8|ADD32I", "JEQ_RI8|MOVI32", "JEQ_RI8|LD4", "JEQ_RI8|LD8",
    "JEQ_RI8|LD1", "JEQ_RI8|SHRAND", "JEQ_RI8|LEA64", "JEQ_RI8|ST4", "JEQ_RI8|JEQ_RI8",
    "JEQ_RI8|JLT_RR", "JLT_RR|LD4", "JLT_RR|LD8", "JLT_RR|ST4", "JLT_RR|ADD64I",
    "JLT_RR|ADD32I", "JLT_RR|LEA64", "JLT_RR|MOVI32", "JLT_RR|SHRAND", "JLT_RR|INCJLT",
    "JLT_RR|JLT_RR", "JEQ_RI32|LD4", "JEQ_RI32|ST4", "JEQ_RI32|ADD64I", "JEQ_RI32|SHRAND",
    "JLT_RI32|JLT_RI32", "JLT_RI32|ADD64I", "JTST32|LD4", "JTST8|ADD64I", "JS8|ADD64I",
    "JEQ_RR|LD4", "JEQ_RR|ADD64I", "JEQ_RR|LD1", "JLT_RI8|ADD64I", "JLT_RI8|JMP",
    # 3. 0-STLF ALU/LEA + Branch
    "ADD64I|a:JLT_RR", "ADD64I|a:JEQ_RR", "ADD64I|a:JEQ_RI8", "ADD64I|a:JLT_RI8",
    "ADD64I|JLT_RR", "ADD64I|JEQ_RI8", "ADD32I|a:JLT_RR", "ADD32I|a:JEQ_RI8",
    "ADD32I|a:JLT_RI8", "LEA64|a:JLT_RR", "LEA64|a:JEQ_RI8", "LEA32|a:JLT_RR",
    "SHRAND|a:JLT_RR", "SHRAND|a:JEQ_RI8", "BITR|a:JEQ_RI8", "SUB32|a:JLT_RR",
    # 4. 0-STLF Chained ALU/Addr/Load/Store
    "ADD32I|c:LD4", "ADD32I|c:LD4S", "LEA32|c:LD4", "ADD64I|c:LD4", "ADD64I|b:LD8",
    "LEA64|b:LD4", "LEA64|c:LD4", "LEA64|b:LD8", "SHRAND|c:LD4", "SHRAND|c:LD4S",
    "SHRAND|c:LD1S", "ADD32I|c:LEA64", "LEA32|c:LEA64", "SHRAND|c:LEA64",
    "LD4|b:SHRAND", "LD4S|b:SHRAND", "LD4|b:SHRXOR", "LD4|b:ADD32I", "LD4|b:ADD64I",
    "LD4|c:LEA64", "LD4|b:BITR", "LD4|v:ST4", "LD8|b:SHRAND", "LD8|v:ST8",
    "ADD32I|v:ST4", "SHROR|v:ST4", "BITR|v:ST4", "SHRXOR|c:ST1", "SHRXOR|c:ST1I",
    "MULI32|b:ADD32I", "MULI32|c:LEA64", "BITR|b:BITR", "SHRAND|b:BITR", "SHRAND|b:SHROR",
    "SELECT|SELECT", "CMP_RR|b:SELECT", "CMP_RI8|b:SELECT",
    # 5. Parallel Independent Pairs
    "LD4|LD4", "LD4|LD4S", "LD4S|LD4", "LD4S|LD4S", "LD8|LD8",
    "ST4|ST4", "ST4|ST4S", "ST4|ST4I", "ST4I|ST4", "ST8|ST8", "ST1I|ST1I",
    "ST4|LD4", "ST4|ADD64I", "ST4|ADD32I", "ST4|JLT_RR", "ST4|JEQ_RI8",
    "ST4|INCJLT", "ST8|INCJLT", "ADD64I|ADD64I", "ADD64I|ADD32I", "ADD32I|ADD32I",
    "ADD64I|LEA64", "LEA64|LEA64", "LEA64|LEA32", "LEA32|LEA32", "LD4|ADD64I",
    "LD4S|ADD64I", "LD4S|LEA64", "SHRAND|SHRAND", "SHRAND|ST4", "SHRAND|ADD64I",
    "MOVI32|MOVI32", "ADD64I|MOVI32", "ADD32I|INCJLT", "LEA32|SHRAND",
    # 6. Op + JMP
    "ADD64I|JMP", "ADD32I|JMP", "MOVI32|JMP", "LEA64|JMP", "ST4|JMP", "ST8|JMP", "ST1|JMP",
    # 7. High-Impact 0-STLF Triples (BB + EBB Superblock)
    "LD1S|a:JEQ_RI8|MOVI32", "LD1|a:JEQ_RI8|LD4", "LD1|a:JEQ_RI8|ADD64I",
    "LD4|a:JEQ_RI8|ADD64I", "LD4S|a:JEQ_RI8|LD4", "LD4S|a:JEQ_RI32|LD4",
    "LD4|a:JLT_RR|ADD64I", "LD4|a:JLT_RR|LD4", "JLT_RR|ST4|JMP",
    "JEQ_RI8|ADD64I|JMP", "JEQ_RI8|ADD32I|JMP", "JEQ_RI8|MOVI32|JMP",
    "JEQ_RI8|LD4|a:JEQ_RI8", "JLT_RR|LD4|a:JLT_RR", "JLT_RR|LD4|a:JEQ_RI8",
    "LD1|a:JS8|ADD64I", "LEA64|b:LD4|a:JEQ_RI8", "LEA64|b:LD4|a:JLT_RR",
    "LD4|c:LD1|a:JEQ_RI8", "LD4|LD1|a:JS8", "LD4|LD4|LD4", "LD4|LD4|a:JLT_RR",
    "LD4|b:SHRAND|a:JEQ_RI8", "LD4|b:SHRAND|a:JLT_RR", "LD4|b:SHRAND|c:LD4",
    "LD4|b:ADD32I|v:ST4", "ST4|ST4|ST4", "ST4|ST4|ADD64I", "ST4|ST4|ADD32I",
    "ST4|ADD64I|a:JLT_RR", "ST4|ADD32I|JMP", "ST1I|SHRXOR|c:ST1I", "LD8|LD8|LD8",
    "ADD64I|ADD64I|JMP", "ST4|ST4|JMP", "MULI32|ADD32I|c:LEA64",
    # 8. High-Impact 0-STLF Quads
    "ST4|ST4|ST4|ST4", "ADD64I|SHRAND|c:LD1S|a:JEQ_RI8",
    "BITR|b:BITR|LD1S|a:JS8", "ST4|ST4|ADD64I|a:JLT_RR",
    "LD1|a:JEQ_RI8|LD1|a:JEQ_RI8", "LEA32|c:LD4S|ADD32I|c:LD4S",
)

_V6_ACC1_CONSUMERS: tuple[tuple[str, str], ...] = (
    ("JLT_RR", "a"), ("JEQ_RR", "a"), ("JEQ_RI8", "a"), ("JEQ_RI32", "a"),
    ("JLT_RI8", "a"), ("JTST8", "a"), ("JS8", "a"), ("LD4", "b"), ("LD4", "c"),
    ("LD8", "b"), ("LD1", "c"), ("ADD64I", "b"), ("ADD32I", "b"), ("LEA64", "b"),
    ("LEA64", "c"), ("SHRAND", "b"), ("ST4", "v"), ("ST8", "v"),
    ("JULT_RR", "a"), ("JUGE_RR", "a"), ("JNE_RI8", "a"), ("JNE_RI32", "a"),
    ("LD4D", "b"), ("LD8D", "b"), ("LD1D", "b"), ("SELECT", "b"), ("JS64", "a"),
)
_V6_ACC_R2_TILES: tuple[tuple[str, str], ...] = (
    ("LD4|a:JEQ_RI8", "b"), ("LD4|a:JLT_RR", "b"),
    ("LEA64|b:LD4", "b"), ("ADD64I|JMP", "b"),
)
_V6_ACC2_CONSUMERS: tuple[tuple[str, str, str], ...] = (
    ("JEQ_RR", "a", "b"), ("LEA64", "b", "c"), ("LD4", "b", "c"), ("ST4", "v", "b"),
    ("SUB32", "b", "c"), ("SUB64", "b", "c"), ("JULT_RR", "a", "b"),
    ("JUGE_RR", "a", "b"), ("XOR_RR", "b", "c"), ("AND_RR", "b", "c"),
)
_V6_ACC_R1_CONSUMERS: tuple[tuple[str, str], ...] = (
    ("JULT_RR", "a"), ("JEQ_RI8", "a"), ("ADD64I", "b"),
)
_V6_CLONE_SPEC: tuple[tuple[str, int, int], ...] = (
    ("h_u_JULT_RR", 4, 1), ("h_u_JUGE_RR", 4, 1), ("h_u_JEQ_RI8", 4, 1),
    ("h_u_JNE_RI8", 4, 1), ("h_u_JEQ_RI32", 4, 1), ("h_u_JNE_RI32", 4, 1),
    ("h_u_LEA64", 8, 2), ("h_u_ADD64I", 8, 2), ("h_u_SHRAND", 8, 2),
    ("h_u_MOVI32", 8, 2), ("h_u_LD8D", 4, 2), ("h_u_LD8", 4, 2),
)
_V6_CLONE_SPEC_ZEN5: tuple[tuple[str, int, int], ...] = (
    ("h_u_JULT_RR", 8, 1), ("h_u_JUGE_RR", 8, 1), ("h_u_JEQ_RI8", 8, 1),
    ("h_u_JNE_RI8", 8, 1), ("h_u_JEQ_RI32", 8, 1), ("h_u_JNE_RI32", 8, 1),
    ("h_u_LEA64", 16, 2), ("h_u_ADD64I", 16, 2), ("h_u_SHRAND", 16, 2),
    ("h_u_MOVI32", 16, 2), ("h_u_LD8D", 8, 2), ("h_u_LD8", 8, 2),
    ("h_u_LD4D", 8, 2), ("h_u_LD4", 8, 2),
)

# AArch64 K=8 Neoverse-V2 pinned GPR handlers (strictly <= 24 KiB total .text.vm_hot, 0 bl, 0 sp!).
# Format: (kind, role_tag, max_k):
#   role_tag in ("b", "a", "self") where "self" means read+write _vs{k} & write-through slots[k].
_V6_K8_SPEC: tuple[tuple[str, str, int], ...] = (
    ("LD4D",    "b",    8),
    ("LD8D",    "b",    8),
    ("LD4",     "b",    8),
    ("LD8",     "b",    8),
    ("ADD64I",  "self", 8),
    ("INCJLT",  "self", 8),
    ("LD1D",    "b",    4),
    ("ST4",     "b",    4),
    ("LEA64",   "b",    4),
    ("JULT_RR", "a",    4),
)


def _parse_rule(spec: str) -> tuple[tuple[str, str | None], ...]:
    out: list[tuple[str, str | None]] = []
    for tok in spec.split("|"):
        if ":" in tok:
            ch, k = tok.split(":", 1)
            out.append((k, ch))
        else:
            out.append((tok, None))
    return tuple(out)


def _rule_hname(rule: tuple[tuple[str, str | None], ...]) -> str:
    return "h_u_" + "__".join(f"{ch}_{k}" if ch else k for k, ch in rule)


def _ins_slots(rule: tuple[tuple[str, str | None], ...]) -> int:
    tot = sum(_V6_PRIMS[k][0] for k, _ in rule)
    if tot <= 8:
        return 1
    if tot <= 24:
        return 2
    if tot <= 40:
        return 3
    raise ValueError(f"V6 payload too large ({tot}B) for {rule}")


def _prim_code(
    kind: str,
    p_expr: str,
    *,
    in_var: str | None = None,
    chain_role: str | None = None,
    out_var: str | None = None,
    next_macro: str = "NEXT1",
    is_last: bool = True,
    set_acc: int = 0,
    in_var2: str | None = None,
    chain_role2: str | None = None,
    wt_vs: str | None = None,
    wt_slot: int | None = None,
) -> str:
    ov_decl = f"uint64_t {out_var} = " if out_var else "uint64_t _v = "
    ov = out_var or "_v"

    def rd(role: str, slot_expr: str) -> str:
        if chain_role == role and in_var:
            return in_var
        if chain_role2 == role and in_var2:
            return in_var2
        return slot_expr

    rb, rc = rd("b", "slots[_p[1]]"), rd("c", "slots[_p[2]]")
    ra, rv = rd("a", "slots[_p[0]]"), rd("v", "slots[_p[0]]")
    ft = f" else {next_macro}();" if is_last else ""
    wt = f" {wt_vs} = {ov};" if wt_vs else ""
    acc = f" r0 = {ov};" if set_acc == 1 else (f" r1 = r0; r0 = {ov};" if set_acc == 2 else "")
    dst_slot = f"slots[{wt_slot}]" if wt_slot is not None else "slots[_p[0]]"
    st_out = f"{dst_slot} = {ov};{wt}{acc}"

    if kind == "ADD64I":
        return f"{{ const uint8_t *_p = ({p_expr}); int32_t _dp; memcpy(&_dp, _p+4, 4); {ov_decl}{rb} + (int64_t)_dp; {st_out} }}"
    if kind == "ADD32I":
        return f"{{ const uint8_t *_p = ({p_expr}); uint32_t _dp; memcpy(&_dp, _p+4, 4); {ov_decl}(uint32_t)({rb} + _dp); {st_out} }}"
    if kind == "MOVI32":
        return f"{{ const uint8_t *_p = ({p_expr}); uint32_t _im; memcpy(&_im, _p+4, 4); {ov_decl}(uint64_t)_im; {st_out} }}"
    if kind == "LEA64":
        return f"{{ const uint8_t *_p = ({p_expr}); int32_t _dp; memcpy(&_dp, _p+4, 4); {ov_decl}{rb} + ({rc} << _p[3]) + (int64_t)_dp; {st_out} }}"
    if kind == "LEA32":
        return f"{{ const uint8_t *_p = ({p_expr}); uint32_t _dp; memcpy(&_dp, _p+4, 4); {ov_decl}(uint32_t)({rb} + ({rc} << _p[3]) + _dp); {st_out} }}"
    if kind == "SHRAND":
        return f"{{ const uint8_t *_p = ({p_expr}); uint32_t _im; memcpy(&_im, _p+4, 4); uint64_t _m = (uint64_t)_im | ((uint64_t)(int64_t)(int8_t)_p[3] << 32); {ov_decl}({rb} >> _p[2]) & _m; {st_out} }}"
    if kind == "SHRXOR":
        return f"{{ const uint8_t *_p = ({p_expr}); uint32_t _im; memcpy(&_im, _p+4, 4); {ov_decl}({rb} >> _p[2]) ^ (uint64_t)_im; {st_out} }}"
    if kind == "SHROR":
        return f"{{ const uint8_t *_p = ({p_expr}); uint32_t _im; memcpy(&_im, _p+4, 4); {ov_decl}({rb} >> _p[2]) | (uint64_t)_im; {st_out} }}"
    if kind == "BITR":
        return f"{{ const uint8_t *_p = ({p_expr}); uint64_t _x = {rb}, _y = {rc}; uint64_t _ma = -(uint64_t)(_p[3] & 1), _mx = -(uint64_t)((_p[3] >> 1) & 1); {ov_decl}((_x & _y) & _ma) | ((_x ^ _y) & _mx); {st_out} }}"
    if kind == "AND_RR":
        return f"{{ const uint8_t *_p = ({p_expr}); {ov_decl}{rb} & {rc}; {st_out} }}"
    if kind == "OR_RR":
        return f"{{ const uint8_t *_p = ({p_expr}); {ov_decl}{rb} | {rc}; {st_out} }}"
    if kind == "XOR_RR":
        return f"{{ const uint8_t *_p = ({p_expr}); {ov_decl}{rb} ^ {rc}; {st_out} }}"
    if kind == "SUB32":
        return f"{{ const uint8_t *_p = ({p_expr}); {ov_decl}(uint32_t)({rb} - {rc}); {st_out} }}"
    if kind == "SUB64":
        return f"{{ const uint8_t *_p = ({p_expr}); {ov_decl}{rb} - {rc}; {st_out} }}"
    if kind == "MULI32":
        return f"{{ const uint8_t *_p = ({p_expr}); uint32_t _im; memcpy(&_im, _p+4, 4); {ov_decl}(uint32_t)({rb} * (uint64_t)_im); {st_out} }}"
    if kind == "LD4":
        return f"{{ const uint8_t *_p = ({p_expr}); int32_t _dp; memcpy(&_dp, _p+4, 4); {ov_decl}rd32(mem + {rb} + ({rc} << 2) + (int64_t)_dp); {st_out} }}"
    if kind == "LD4D":
        return f"{{ const uint8_t *_p = ({p_expr}); int32_t _dp; memcpy(&_dp, _p+4, 4); {ov_decl}rd32(mem + {rb} + (int64_t)_dp); {st_out} }}"
    if kind == "LD4S":
        return f"{{ const uint8_t *_p = ({p_expr}); int16_t _dp; memcpy(&_dp, _p+6, 2); uint64_t _t0 = {rc} << 2; slots[_p[5]] = _t0; uint64_t _ad = {rb} + _t0 + (int64_t)_dp; slots[_p[4]] = _ad; {ov_decl}rd32(mem + _ad); {st_out} }}"
    if kind == "LD8":
        return f"{{ const uint8_t *_p = ({p_expr}); int32_t _dp; memcpy(&_dp, _p+4, 4); {ov_decl}rd64(mem + {rb} + ({rc} << 3) + (int64_t)_dp); {st_out} }}"
    if kind == "LD8D":
        return f"{{ const uint8_t *_p = ({p_expr}); int32_t _dp; memcpy(&_dp, _p+4, 4); {ov_decl}rd64(mem + {rb} + (int64_t)_dp); {st_out} }}"
    if kind == "LD8S":
        return f"{{ const uint8_t *_p = ({p_expr}); int16_t _dp; memcpy(&_dp, _p+6, 2); uint64_t _t0 = {rc} << 3; slots[_p[5]] = _t0; uint64_t _ad = {rb} + _t0 + (int64_t)_dp; slots[_p[4]] = _ad; {ov_decl}rd64(mem + _ad); {st_out} }}"
    if kind == "LD1":
        return f"{{ const uint8_t *_p = ({p_expr}); int32_t _dp; memcpy(&_dp, _p+4, 4); {ov_decl}mem[{rb} + {rc} + (int64_t)_dp]; {st_out} }}"
    if kind == "LD1D":
        return f"{{ const uint8_t *_p = ({p_expr}); int32_t _dp; memcpy(&_dp, _p+4, 4); {ov_decl}mem[{rb} + (int64_t)_dp]; {st_out} }}"
    if kind == "LD1S":
        return f"{{ const uint8_t *_p = ({p_expr}); int16_t _dp; memcpy(&_dp, _p+6, 2); uint64_t _ad = {rb} + {rc} + (int64_t)_dp; slots[_p[4]] = _ad; {ov_decl}mem[_ad]; {st_out} }}"
    if kind == "ST4":
        return f"{{ const uint8_t *_p = ({p_expr}); int32_t _dp; memcpy(&_dp, _p+4, 4); wr32(mem + {rb} + ({rc} << 2) + (int64_t)_dp, (uint32_t){rv}); }}"
    if kind == "ST4S":
        return f"{{ const uint8_t *_p = ({p_expr}); int16_t _dp; memcpy(&_dp, _p+6, 2); uint64_t _t0 = {rc} << 2; slots[_p[5]] = _t0; uint64_t _ad = {rb} + _t0 + (int64_t)_dp; slots[_p[4]] = _ad; wr32(mem + _ad, (uint32_t){rv}); }}"
    if kind == "ST4I":
        return f"{{ const uint8_t *_p = ({p_expr}); uint32_t _im; memcpy(&_im, _p+4, 4); slots[_p[3]] = _im; wr32(mem + slots[_p[0]] + (slots[_p[1]] << _p[2]), _im); }}"
    if kind == "ST1":
        return f"{{ const uint8_t *_p = ({p_expr}); int32_t _dp; memcpy(&_dp, _p+4, 4); mem[{rb} + {rc} + (int64_t)_dp] = (uint8_t){rv}; }}"
    if kind == "ST1I":
        return f"{{ const uint8_t *_p = ({p_expr}); int32_t _dp; memcpy(&_dp, _p+4, 4); mem[{rb} + {rc} + (int64_t)_dp] = _p[0]; }}"
    if kind == "ST8":
        return f"{{ const uint8_t *_p = ({p_expr}); int32_t _dp; memcpy(&_dp, _p+4, 4); wr64(mem + {rb} + ({rc} << 3) + (int64_t)_dp, {rv}); }}"
    if kind == "SELECT":
        return f"{{ const uint8_t *_p = ({p_expr}); {ov_decl}{rb} ? slots[_p[2]] : slots[_p[3]]; {st_out} }}"
    if kind == "CMOV_EQ":
        return f"{{ const uint8_t *_p = ({p_expr}); {ov_decl}({rb} == {rc}) ? slots[_p[3]] : slots[_p[4]]; {st_out} }}"
    if kind == "CMOV_LT":
        return f"{{ const uint8_t *_p = ({p_expr}); {ov_decl}({rb} < {rc}) ? slots[_p[3]] : slots[_p[4]]; {st_out} }}"
    if kind == "CMOV_EQI8":
        return f"{{ const uint8_t *_p = ({p_expr}); {ov_decl}({rb} == (uint64_t)_p[2]) ? slots[_p[3]] : slots[_p[4]]; {st_out} }}"
    if kind == "CMOV_LTI8":
        return f"{{ const uint8_t *_p = ({p_expr}); {ov_decl}({rb} < (uint64_t)_p[2]) ? slots[_p[3]] : slots[_p[4]]; {st_out} }}"
    if kind == "CMP_RR":
        return (
            f"{{ const uint8_t *_p = ({p_expr}); uint64_t _a = {rb}, _b = {rc}; uint32_t _c;"
            f" if (_p[3] < 2) _c = (uint32_t)(_a == _b) ^ _p[3];"
            f" else {{ uint64_t _x = (_p[3]==3||_p[3]==4)?_b:_a, _y = (_p[3]==3||_p[3]==4)?_a:_b; _c = (uint32_t)(_x < _y) ^ (_p[3]==3||_p[3]==5); }}"
            f" {ov_decl}(uint64_t)_c; {st_out} }}"
        )
    if kind == "CMP_RI8":
        return (
            f"{{ const uint8_t *_p = ({p_expr}); uint64_t _a = {rb}, _b = (uint64_t)_p[2]; uint32_t _c;"
            f" if (_p[3] < 2) _c = (uint32_t)(_a == _b) ^ _p[3];"
            f" else {{ uint64_t _x = (_p[3]==3||_p[3]==4)?_b:_a, _y = (_p[3]==3||_p[3]==4)?_a:_b; _c = (uint32_t)(_x < _y) ^ (_p[3]==3||_p[3]==5); }}"
            f" {ov_decl}(uint64_t)_c; {st_out} }}"
        )
    if kind == "JLT_RR":
        return f"{{ const uint8_t *_p = ({p_expr}); if ((uint32_t)({ra} < {rb}) ^ _p[2]) {{ int32_t _of; memcpy(&_of, _p+4, 4); JUMP_REL(_of); }}{ft} }}"
    if kind == "JULT_RR":
        return f"{{ const uint8_t *_p = ({p_expr}); if ({ra} < {rb}) {{ int32_t _of; memcpy(&_of, _p+4, 4); JUMP_REL(_of); }}{ft} }}"
    if kind == "JUGE_RR":
        return f"{{ const uint8_t *_p = ({p_expr}); if ({ra} >= {rb}) {{ int32_t _of; memcpy(&_of, _p+4, 4); JUMP_REL(_of); }}{ft} }}"
    if kind == "JEQ_RR":
        return f"{{ const uint8_t *_p = ({p_expr}); if ((uint32_t)({ra} == {rb}) ^ _p[2]) {{ int32_t _of; memcpy(&_of, _p+4, 4); JUMP_REL(_of); }}{ft} }}"
    if kind == "JEQ_RI8":
        return f"{{ const uint8_t *_p = ({p_expr}); if ((uint32_t)({ra} == (uint64_t)_p[2]) ^ _p[1]) {{ int32_t _of; memcpy(&_of, _p+4, 4); JUMP_REL(_of); }}{ft} }}"
    if kind == "JNE_RI8":
        return f"{{ const uint8_t *_p = ({p_expr}); if ({ra} != (uint64_t)_p[2]) {{ int32_t _of; memcpy(&_of, _p+4, 4); JUMP_REL(_of); }}{ft} }}"
    if kind == "JLT_RI8":
        return f"{{ const uint8_t *_p = ({p_expr}); uint64_t _aa = {ra}, _bb = (uint64_t)_p[2]; uint32_t _lt = _p[3] ? (_bb < _aa) : (_aa < _bb); if (_lt ^ _p[1]) {{ int32_t _of; memcpy(&_of, _p+4, 4); JUMP_REL(_of); }}{ft} }}"
    if kind == "JEQ_RI32":
        return f"{{ const uint8_t *_p = ({p_expr}); uint32_t _im; memcpy(&_im, _p+8, 4); if ((uint32_t)({ra} == (uint64_t)_im) ^ _p[1]) {{ int32_t _of; memcpy(&_of, _p+4, 4); JUMP_REL(_of); }}{ft} }}"
    if kind == "JNE_RI32":
        return f"{{ const uint8_t *_p = ({p_expr}); uint32_t _im; memcpy(&_im, _p+8, 4); if ({ra} != (uint64_t)_im) {{ int32_t _of; memcpy(&_of, _p+4, 4); JUMP_REL(_of); }}{ft} }}"
    if kind == "JLT_RI32":
        return f"{{ const uint8_t *_p = ({p_expr}); uint32_t _im; memcpy(&_im, _p+8, 4); uint64_t _aa = {ra}, _bb = (uint64_t)_im; uint32_t _lt = _p[2] ? (_bb < _aa) : (_aa < _bb); if (_lt ^ _p[1]) {{ int32_t _of; memcpy(&_of, _p+4, 4); JUMP_REL(_of); }}{ft} }}"
    if kind == "JTST8":
        return f"{{ const uint8_t *_p = ({p_expr}); if ((uint32_t)(({ra} & (uint64_t)_p[2]) != 0) ^ _p[1]) {{ int32_t _of; memcpy(&_of, _p+4, 4); JUMP_REL(_of); }}{ft} }}"
    if kind == "JTST32":
        return f"{{ const uint8_t *_p = ({p_expr}); uint32_t _im; memcpy(&_im, _p+8, 4); if ((uint32_t)(({ra} & (uint64_t)_im) != 0) ^ _p[1]) {{ int32_t _of; memcpy(&_of, _p+4, 4); JUMP_REL(_of); }}{ft} }}"
    if kind == "JS8":
        return f"{{ const uint8_t *_p = ({p_expr}); uint8_t _vv = (uint8_t){ra}; uint32_t _c = (_p[1] & 2) ? ((_vv >> 7) & 1U) : ((uint32_t)((uint8_t)(_vv - 1) < 0x7fU)); if (_c ^ (_p[1] & 1U)) {{ int32_t _of; memcpy(&_of, _p+4, 4); JUMP_REL(_of); }}{ft} }}"
    if kind == "JS64":
        return f"{{ const uint8_t *_p = ({p_expr}); uint64_t _vv = {ra}; uint32_t _c = (_p[1] & 2) ? (uint32_t)(_vv >> 63) : (uint32_t)((_vv - 1ULL) < 0x7fffffffffffffffULL); if (_c ^ (_p[1] & 1U)) {{ int32_t _of; memcpy(&_of, _p+4, 4); JUMP_REL(_of); }}{ft} }}"
    if kind == "INCJLT":
        src_i = in_var if (chain_role == "a" and in_var) else "slots[_p[0]]"
        return f"{{ const uint8_t *_p = ({p_expr}); uint64_t _v = {src_i} + 1; if (_p[2]) _v = (uint32_t)_v; {dst_slot} = _v;{wt} if (_v < slots[_p[1]]) {{ int32_t _of; memcpy(&_of, _p+4, 4); JUMP_REL(_of); }}{ft} }}"
    if kind == "JMP":
        return f"{{ const uint8_t *_p = ({p_expr}); int32_t _of; memcpy(&_of, _p, 4); JUMP_REL(_of); }}"
    raise ValueError(kind)


def _resolve_v6_profile(mode: str) -> tuple[str, int, int, bool, bool, bool]:
    """Return `(resolved_mode, acc_mode, inline_max, do_clone, zen5_clone, arm64_k8)`."""
    if mode == "v6-auto":
        mach = platform.machine().lower()
        mode = "v6-arm64-k8" if mach in ("aarch64", "arm64") else "v6"
    if mode == "v6":
        return mode, 1, 64, True, False, False
    if mode == "v6-zen5":
        return mode, 2, 64, True, True, False
    if mode == "v6-arm64":
        return mode, 2, 64, False, False, False
    if mode == "v6-arm64-k8":
        return mode, 0, 64, False, False, True
    raise ValueError(f"unknown V6 profile `{mode}`")


def _v6_must_replace(text: str, old: str, new: str, tag: str) -> str:
    if old not in text:
        raise RuntimeError(f"V6 std-kernel patch anchor not found: {tag}")
    return text.replace(old, new, 1)


_V6_STD_KERNEL_TYPES_AND_PARSE_C = r"""
/* ===== VERIFIED PURE-BYTECODE STDLIB KERNELS (OPCODE 130) ===== */
extern lean_object* lp_LeanQbe_LeanQbe_T_FastInterp_packStdKernelFlat(lean_object*);

typedef struct V6InvStep { uint8_t op; uint64_t imm, mask; } V6InvStep;
typedef struct V6InvExpr { uint8_t leaf_kind, n_steps; uint16_t leaf_slot; uint64_t leaf_imm; V6InvStep steps[8]; } V6InvExpr;
typedef struct V6BitAddr { V6InvExpr base, off; uint8_t has_off, off32; uint64_t disp; } V6BitAddr;
typedef struct V6BitExtra { V6BitAddr ba_dst, ba_src0, ba_src1; V6InvExpr inv_arg; } V6BitExtra;
typedef struct V6StdKernel {
  uint8_t subop, kind, width, op_sub, flags, flags2, valid;
  uint16_t s0, s1, s2, s3, s4, s5, s6, s7;
  uint32_t tgt0, tgt1, tgt2;
  uint64_t u0, u1, u2, u3;
  V6BitExtra *bx;
} V6StdKernel;

typedef struct V6Rd { const uint8_t *p; size_t pos, len; } V6Rd;
static inline int v6r_u8(V6Rd *r, uint8_t *o) { if (r->pos + 1 > r->len) return 0; *o = r->p[r->pos++]; return 1; }
static inline int v6r_u16(V6Rd *r, uint16_t *o) { if (r->pos + 2 > r->len) return 0; memcpy(o, r->p + r->pos, 2); r->pos += 2; return 1; }
static inline int v6r_u32(V6Rd *r, uint32_t *o) { if (r->pos + 4 > r->len) return 0; memcpy(o, r->p + r->pos, 4); r->pos += 4; return 1; }
static inline int v6r_u64(V6Rd *r, uint64_t *o) { if (r->pos + 8 > r->len) return 0; memcpy(o, r->p + r->pos, 8); r->pos += 8; return 1; }

static int v6r_inv(V6Rd *r, V6InvExpr *e) {
  memset(e, 0, sizeof(*e));
  V6InvStep tmp[8]; uint8_t ns = 0, tag = 0;
  for (;;) {
    if (!v6r_u8(r, &tag)) return 0;
    if (tag == 0) { e->leaf_kind = 0; if (!v6r_u16(r, &e->leaf_slot)) return 0; break; }
    if (tag == 1) { e->leaf_kind = 1; if (!v6r_u64(r, &e->leaf_imm)) return 0; break; }
    if (tag == 5) { e->leaf_kind = 5; if (!v6r_u16(r, &e->leaf_slot) || !v6r_u64(r, &e->leaf_imm)) return 0; break; }
    if (tag < 2 || tag > 4 || ns >= 8) return 0;
    tmp[ns].op = tag;
    if (!v6r_u64(r, &tmp[ns].imm) || !v6r_u64(r, &tmp[ns].mask)) return 0;
    ns++;
  }
  e->n_steps = ns;
  for (uint8_t i = 0; i < ns; i++) e->steps[i] = tmp[ns - 1 - i];
  return 1;
}
static int v6r_baddr(V6Rd *r, V6BitAddr *a) {
  memset(a, 0, sizeof(*a)); uint8_t fl = 0;
  if (!v6r_u8(r, &fl) || !v6r_u64(r, &a->disp) || !v6r_inv(r, &a->base)) return 0;
  a->has_off = fl & 1; a->off32 = (fl >> 1) & 1;
  return !a->has_off || v6r_inv(r, &a->off);
}
static void v6_free_kernels(V6StdKernel *ks, size_t n) {
  if (!ks) return;
  for (size_t i = 0; i < n; i++) free(ks[i].bx);
  free(ks);
}
static int v6_parse_std_kernel(const uint8_t *buf, size_t len, const RawFn *fns, size_t nf, size_t no, V6StdKernel *k) {
  memset(k, 0, sizeof(*k)); k->tgt0 = k->tgt1 = k->tgt2 = UINT32_MAX;
  V6Rd r = { buf, 0, len }; uint32_t fi = 0, t0 = 0, t1 = 0, t2 = 0, t3 = 0; uint8_t sub = 0;
  if (!v6r_u32(&r, &fi) || !v6r_u8(&r, &sub) || fi >= nf) return 0;
  uint32_t ent = fns[fi].entry; k->subop = sub;
  if (sub == 0) {
    if (!v6r_u8(&r,&k->width)||!v6r_u8(&r,&k->kind)||!v6r_u8(&r,&k->flags)||!v6r_u8(&r,&k->flags2)||
        !v6r_u16(&r,&k->s0)||!v6r_u16(&r,&k->s1)||!v6r_u16(&r,&k->s2)||!v6r_u16(&r,&k->s3)||
        !v6r_u64(&r,&k->u0)||!v6r_u64(&r,&k->u1)||!v6r_u16(&r,&k->s4)||!v6r_u16(&r,&k->s5)||
        !v6r_u64(&r,&k->u3)||!v6r_u16(&r,&k->s6)||!v6r_u16(&r,&k->s7)||!v6r_u64(&r,&k->u2)||
        !v6r_u32(&r,&t0)||!v6r_u32(&r,&t1)||!v6r_u32(&r,&t2)||ent+t2>=no) return 0;
    k->tgt0 = ent + t2; k->valid = 1; return 1;
  } else if (sub == 1) {
    if (!v6r_u8(&r,&k->flags)||!v6r_u16(&r,&k->s0)||!v6r_u16(&r,&k->s1)||!v6r_u16(&r,&k->s2)||
        !v6r_u16(&r,&k->s3)||!v6r_u16(&r,&k->s4)||!v6r_u16(&r,&k->s5)||!v6r_u16(&r,&k->s6)||
        !v6r_u16(&r,&k->s7)||!v6r_u32(&r,&t0)||!v6r_u32(&r,&t1)||ent+t1>=no) return 0;
    k->tgt0 = ent + t1; k->valid = 1; return 1;
  } else if (sub == 2) {
    if (!v6r_u8(&r, &k->kind)) return 0;
    if (k->kind == 0) {
      if (!v6r_u8(&r,&k->flags)||!v6r_u16(&r,&k->s0)||!v6r_u16(&r,&k->s1)||!v6r_u16(&r,&k->s2)||
          !v6r_u16(&r,&k->s3)||!v6r_u16(&r,&k->s4)||!v6r_u32(&r,&t0)||!v6r_u32(&r,&t1)||
          !v6r_u32(&r,&t2)||ent+t1>=no||ent+t2>=no) return 0;
      k->tgt0 = ent + t1; k->tgt1 = ent + t2; k->valid = 1; return 1;
    } else if (k->kind == 1) {
      if (!v6r_u8(&r,&k->flags)||!v6r_u16(&r,&k->s0)||!v6r_u16(&r,&k->s1)||!v6r_u16(&r,&k->s2)||
          !v6r_u16(&r,&k->s3)||!v6r_u32(&r,&t0)||!v6r_u32(&r,&t1)||!v6r_u32(&r,&t2)||
          ent+t1>=no||ent+t2>=no) return 0;
      k->tgt0 = ent + t1; k->tgt1 = ent + t2; k->valid = 1; return 1;
    } else if (k->kind == 2) {
      if (!v6r_u8(&r,&k->flags)||!v6r_u16(&r,&k->s0)||!v6r_u16(&r,&k->s1)||!v6r_u16(&r,&k->s2)||
          !v6r_u16(&r,&k->s3)||!v6r_u16(&r,&k->s4)||!v6r_u64(&r,&k->u0)||!v6r_u32(&r,&t0)||
          !v6r_u32(&r,&t1)||!v6r_u32(&r,&t2)||!v6r_u32(&r,&t3)||ent+t1>=no||ent+t2>=no||ent+t3>=no) return 0;
      k->tgt0 = ent + t1; k->tgt1 = ent + t2; k->tgt2 = ent + t3; k->valid = 1; return 1;
    }
    return 0;
  } else if (sub == 3) {
    if (!v6r_u8(&r,&k->flags)||!v6r_u16(&r,&k->s0)||!v6r_u16(&r,&k->s1)||!v6r_u16(&r,&k->s2)||
        !v6r_u16(&r,&k->s3)||!v6r_u16(&r,&k->s4)||!v6r_u16(&r,&k->s5)||!v6r_u16(&r,&k->s6)||
        !v6r_u64(&r,&k->u0)||!v6r_u32(&r,&t0)||!v6r_u32(&r,&t1)||!v6r_u32(&r,&t2)||!v6r_u32(&r,&t3)||
        ent+t2>=no||ent+t3>=no) return 0;
    k->tgt0 = ent + t2; k->tgt1 = ent + t3; k->valid = 1; return 1;
  } else if (sub == 4) {
    if (!v6r_u8(&r,&k->width)||!v6r_u8(&r,&k->kind)||!v6r_u8(&r,&k->op_sub)||!v6r_u8(&r,&k->flags)||
        !v6r_u16(&r,&k->s0)||!v6r_u16(&r,&k->s1)||!v6r_u64(&r,&k->u0)||!v6r_u32(&r,&t0)||
        !v6r_u32(&r,&t1)||!v6r_u32(&r,&t2)||ent+t2>=no) return 0;
    V6BitExtra *bx = (V6BitExtra *)calloc(1, sizeof(V6BitExtra));
    if (!bx) return 0;
    int ok = (!(k->flags & 1) || v6r_baddr(&r, &bx->ba_dst)) && v6r_baddr(&r, &bx->ba_src0);
    if (ok && k->kind == 1) ok = v6r_inv(&r, &bx->inv_arg);
    else if (ok && k->kind == 2) ok = v6r_baddr(&r, &bx->ba_src1);
    else if (ok && k->kind == 3) { ok = v6r_inv(&r, &bx->inv_arg) && v6r_u32(&r, &t3) && ent + t3 < no; if (ok) k->tgt1 = ent + t3; }
    else if (k->kind != 0) ok = 0;
    if (!ok) { free(bx); return 0; }
    k->bx = bx; k->tgt0 = ent + t2; k->valid = 1; return 1;
  } else if (sub == 5) { k->valid = 1; return 1; }
  return 0;
}
#define V6_MS(x) ((x) = perm ? (((x) < 256) ? perm[(x)] : (x)) : (uint16_t)((x) + add))
static inline void v6_map_inv(V6InvExpr *e, uint16_t add, const uint16_t *perm) {
  if (e->leaf_kind == 0 || e->leaf_kind == 5) V6_MS(e->leaf_slot);
}
static inline void v6_map_ba(V6BitAddr *a, uint16_t add, const uint16_t *perm) {
  v6_map_inv(&a->base, add, perm); if (a->has_off) v6_map_inv(&a->off, add, perm);
}
static void v6_map_kslots(V6StdKernel *k, uint16_t add, const uint16_t *perm) {
  if (k->subop == 0) {
    V6_MS(k->s0); if (k->flags & 8) V6_MS(k->s1); if (!(k->flags & 32)) V6_MS(k->s2);
    if (k->flags & 16) V6_MS(k->s3); V6_MS(k->s4); if (k->flags & 64) V6_MS(k->s5);
    if (k->kind >= 1) V6_MS(k->s6); if (k->kind == 2 && (k->flags2 & 1)) V6_MS(k->s7);
  } else if (k->subop == 1) {
    V6_MS(k->s0); V6_MS(k->s1); V6_MS(k->s2); if (k->flags & 1) V6_MS(k->s3);
    V6_MS(k->s4); if (k->flags & 2) V6_MS(k->s5); V6_MS(k->s6); V6_MS(k->s7);
  } else if (k->subop == 2) {
    V6_MS(k->s0); V6_MS(k->s1);
    if (k->kind != 1) { V6_MS(k->s2); V6_MS(k->s3); V6_MS(k->s4); }
    else { if (k->flags & 1) V6_MS(k->s2); if (k->flags & 2) V6_MS(k->s3); }
  } else if (k->subop == 3) {
    V6_MS(k->s0); V6_MS(k->s1); V6_MS(k->s2); V6_MS(k->s3); V6_MS(k->s4); V6_MS(k->s5); V6_MS(k->s6);
  } else if (k->subop == 4 && k->bx) {
    V6_MS(k->s0); if (!(k->flags & 2)) V6_MS(k->s1);
    if (k->flags & 1) v6_map_ba(&k->bx->ba_dst, add, perm);
    v6_map_ba(&k->bx->ba_src0, add, perm);
    if (k->kind == 2) v6_map_ba(&k->bx->ba_src1, add, perm);
    if (k->kind == 1 || k->kind == 3) v6_map_inv(&k->bx->inv_arg, add, perm);
  }
}
#undef V6_MS
"""

_V6_STD_KERNEL_HANDLERS_C = r"""
/* ===== 6 VERIFIED STDLIB KERNEL COLD HANDLERS (.text.vm_cold) ===== */
#define K8_JMP(o) do { K8_RELOAD(slots); JUMP_REL(o); } while (0)
static inline int v6_trip(uint64_t i0, uint64_t lim, int incl, int i32, int rot, uint64_t *n, uint64_t *end) {
  uint64_t mx = i32 ? 0xffffffffULL : ~0ULL, eff;
  if (incl) { if (lim >= mx) return 0; eff = lim + 1; }
  else { if (i32 && lim > mx) return 0; eff = lim; }
  if (rot) {
    if (i0 >= mx) return 0;
    uint64_t i1 = i0 + 1;
    if (i1 < eff) { *n = eff - i0; *end = eff; } else { *n = 1; *end = i1; }
  } else {
    if (i0 < eff) { *n = eff - i0; *end = eff; } else { *n = 0; *end = i0; }
  }
  return 1;
}
static inline int v6_arange(uint64_t sz, uint8_t sh, uint64_t i0, uint64_t n, uint64_t b, uint64_t o, uint64_t d, int ho, int o32, uint64_t *st) {
  uint64_t e0, eE;
  if (ho) {
    if (o > ~0ULL - i0) return 0;
    e0 = o + i0; if (n > ~0ULL - e0) return 0; eE = e0 + n;
    if (o32 && eE > 0x100000000ULL) return 0;
  } else { if (n > ~0ULL - i0) return 0; e0 = i0; eE = i0 + n; }
  if (b > sz || d > sz - b) return 0;
  uint64_t bd = b + d;
  if (eE > ((sz - bd) >> sh)) return 0;
  *st = bd + (e0 << sh); return 1;
}
static inline int v6_disj(uint64_t a, uint64_t al, uint64_t b, uint64_t bl) { return (a + al <= b) || (b + bl <= a); }
static inline int v6_einv(const V6InvExpr *e, const uint64_t *sl, const uint8_t *mem, uint64_t sz, uint64_t *out) {
  uint64_t v = 0;
  if (e->leaf_kind == 0) v = sl[e->leaf_slot];
  else if (e->leaf_kind == 1) v = e->leaf_imm;
  else if (e->leaf_kind == 5) {
    uint64_t p = sl[e->leaf_slot], d = e->leaf_imm;
    if (p > sz || d > sz - p || 8ULL > sz - (p + d)) return 0;
    v = rd64(mem + p + d);
  } else return 0;
  for (uint8_t i = 0; i < e->n_steps; i++) {
    uint8_t op = e->steps[i].op; uint64_t im = e->steps[i].imm, mk = e->steps[i].mask;
    if (op == 2) v = (v * im) & mk; else if (op == 3) v = (v - im) & mk; else if (op == 4) v = (v + im) & mk;
  }
  *out = v; return 1;
}
static inline int v6_eba(const V6BitAddr *a, const uint64_t *sl, const uint8_t *mem, uint64_t sz, uint8_t sh, uint64_t i0, uint64_t n, uint64_t *st) {
  uint64_t b = 0, o = 0;
  if (!v6_einv(&a->base, sl, mem, sz, &b)) return 0;
  if (a->has_off && !v6_einv(&a->off, sl, mem, sz, &o)) return 0;
  return v6_arange(sz, sh, i0, n, b, o, a->disp, a->has_off, a->off32, st);
}
static inline int v6_idj(const V6InvExpr *e, const uint64_t *sl, uint64_t d, uint64_t dl) {
  return e->leaf_kind != 5 || v6_disj(d, dl, sl[e->leaf_slot] + e->leaf_imm, 8);
}
static inline int v6_bdj(const V6BitAddr *a, const uint64_t *sl, uint64_t d, uint64_t dl) {
  return v6_idj(&a->base, sl, d, dl) && (!a->has_off || v6_idj(&a->off, sl, d, dl));
}

H_COLD static lean_object* h_k_mem(H_ARGS) {
  const V6StdKernel *k = (const V6StdKernel *)(uintptr_t)p_u64(pc->b);
  uint64_t sz = (uint64_t)ctx->mem_len, i0 = slots[k->s0], n = 0, iE = 0;
  uint64_t lim = (k->flags & 32) ? k->u0 : slots[k->s2];
  int i32 = (k->flags >> 1) & 1;
  if (!v6_trip(i0, lim, k->flags & 1, i32, (k->flags >> 2) & 1, &n, &iE)) { NEXT2(); }
  if (n == 0) { K8_JMP(p_i32(pc->b + 8)); }
  uint64_t di0 = (k->flags & 8) ? slots[k->s1] : i0;
  if ((k->flags & 8) && (i32 ? (di0 > 0xffffffffULL || n > 0xffffffffULL - di0) : (n > ~0ULL - di0))) { NEXT2(); }
  uint8_t sh = (k->width == 2) ? 3 : ((k->width == 1) ? 2 : 0);
  uint64_t dst = 0, blen = n << sh, doff = (k->flags & 64) ? slots[k->s5] : 0;
  if (!v6_arange(sz, sh, di0, n, slots[k->s4], doff, k->u3, (k->flags >> 6) & 1, (k->flags >> 7) & 1, &dst)) { NEXT2(); }
  if (k->kind == 2) {
    uint64_t src = 0, soff = (k->flags2 & 1) ? slots[k->s7] : 0;
    if (!v6_arange(sz, sh, i0, n, slots[k->s6], soff, k->u2, k->flags2 & 1, (k->flags2 >> 1) & 1, &src)) { NEXT2(); }
    if (dst != src && !v6_disj(dst, blen, src, blen)) { NEXT2(); }
    if (dst != src) memcpy(mem + dst, mem + src, (size_t)blen);
  } else {
    uint64_t v = (k->kind == 0) ? k->u2 : slots[k->s6];
    uint64_t mk = (k->width == 2) ? ~0ULL : ((k->width == 1) ? 0xffffffffULL : 0xffULL);
    if ((v & mk) == 0) memset(mem + dst, 0, (size_t)blen);
    else if (k->width == 0) memset(mem + dst, (int)(v & 0xff), (size_t)blen);
    else if (k->width == 1) {
      uint32_t v32 = (uint32_t)v; uint64_t v64 = (uint64_t)v32 | ((uint64_t)v32 << 32);
      uint8_t *d = mem + dst; uint64_t q = 0;
      for (; q + 1 < n; q += 2) wr64(d + q * 4, v64);
      if (q < n) wr32(d + q * 4, v32);
    } else { uint8_t *d = mem + dst; for (uint64_t q = 0; q < n; q++) wr64(d + q * 8, v); }
  }
  slots[k->s0] = iE;
  if (k->flags & 8) slots[k->s1] = di0 + n;
  if (k->flags & 16) slots[k->s3] = k->u1;
  K8_JMP(p_i32(pc->b + 8));
}

H_COLD static lean_object* h_k_limb_add(H_ARGS) {
  const V6StdKernel *k = (const V6StdKernel *)(uintptr_t)p_u64(pc->b);
  uint64_t sz = (uint64_t)ctx->mem_len, i = slots[k->s0], lim = slots[k->s1];
  uint64_t ab = slots[k->s2], al = (k->flags & 1) ? slots[k->s3] : 0;
  uint64_t bb = slots[k->s4], bl = (k->flags & 2) ? slots[k->s5] : 0, ob = slots[k->s6], c = slots[k->s7] != 0;
  int ca = k->flags & 1, cb = (k->flags >> 1) & 1;
  if (i == ~0ULL) { NEXT2(); }
  uint64_t a0 = ab + (i << 3), b0 = bb + (i << 3), o0 = ob + (i << 3), i1 = i + 1;
  if (o0 > sz || sz - o0 < 8 || ((!ca || i < al) && (a0 > sz || sz - a0 < 8)) || ((!cb || i < bl) && (b0 > sz || sz - b0 < 8))) { NEXT2(); }
  if (i1 < lim) {
    uint64_t hA = ca ? (al < lim ? al : lim) : lim, hB = cb ? (bl < lim ? bl : lim) : lim;
    if (ob > sz || lim > ((sz - ob) >> 3) || (i1 < hA && (ab > sz || hA > ((sz - ab) >> 3))) || (i1 < hB && (bb > sz || hB > ((sz - bb) >> 3)))) { NEXT2(); }
  }
  do {
    uint64_t va = (!ca || i < al) ? rd64(mem + ab + (i << 3)) : 0, vb = (!cb || i < bl) ? rd64(mem + bb + (i << 3)) : 0;
    uint64_t s1 = va + vb, s2 = s1 + c;
    c = (s1 < va) | (s2 < s1); wr64(mem + ob + (i << 3), s2); i++;
  } while (i < lim);
  slots[k->s0] = i; slots[k->s7] = c; K8_JMP(p_i32(pc->b + 8));
}

H_COLD static lean_object* h_k_scan_in(H_ARGS) {
  const uint8_t *pb = pc->b; uint64_t sz = (uint64_t)ctx->mem_len;
  uint8_t s0 = pb[0], s1 = pb[1], s2 = pb[2], s3 = pb[3], s4 = pb[4], knd = pb[5], fl = pb[6];
  if (knd == 0) {
    uint64_t i = slots[s0], lim = slots[s1], base = slots[s2], mk = slots[s3];
    if ((fl & 1) ? (i >= 0xffffffffULL || lim > 0xffffffffULL) : (i == ~0ULL)) { NEXT2(); }
    uint64_t a0 = base + (i << 3);
    if (a0 > sz || sz - a0 < 8 || (i + 1 < lim && (base > sz || lim > ((sz - base) >> 3)))) { NEXT2(); }
    const uint8_t *p = mem + base;
    do {
      uint64_t v = rd64(p + (i << 3)) & mk;
      if (v != 0) { slots[s0] = i; slots[s4] = v; K8_JMP(p_i32(pb + 8)); }
      i++;
    } while (i < lim);
    slots[s0] = i; slots[s4] = 0; K8_JMP(p_i32(pb + 12));
  } else {
    uint64_t p = slots[s0], end = slots[s1];
    if (p > end || end > sz) { NEXT2(); }
    if (p == end) { K8_JMP(p_i32(pb + 8)); }
    while (p < end) {
      uint8_t c = mem[p];
      if (c == 0x20 || (uint8_t)(c - 9) < 5) { p++; continue; }
      slots[s0] = p; if (fl & 1) slots[s2] = c; if (fl & 2) slots[s3] = p + 1;
      K8_JMP(p_i32(pb + 12));
    }
    slots[s0] = p; if (fl & 1) slots[s2] = mem[p - 1]; if (fl & 2) slots[s3] = p;
    K8_JMP(p_i32(pb + 8));
  }
}
H_COLD static lean_object* h_k_scan_dec(H_ARGS) {
  const V6StdKernel *k = (const V6StdKernel *)(uintptr_t)p_u64(pc->b);
  uint64_t sz = (uint64_t)ctx->mem_len, p = slots[k->s0], end = slots[k->s1], val = slots[k->s2], lim = k->u0;
  if (((k->flags & 1) ? (p >= end) : (p > end)) || end > sz) { NEXT2(); }
  if (p == end) { K8_JMP(p_i32(pc->b + 16)); }
  while (p < end) {
    uint8_t c = mem[p]; uint64_t d = (uint64_t)c - 48ULL;
    if (d >= 10ULL) { slots[k->s0] = p; slots[k->s2] = val; slots[k->s3] = c; slots[k->s4] = d; K8_JMP(p_i32(pc->b + 8)); }
    val = val * 10ULL + d;
    if (val >= lim) { slots[k->s0] = p; slots[k->s2] = val; slots[k->s3] = c; slots[k->s4] = d; K8_JMP(p_i32(pc->b + 12)); }
    p++;
  }
  uint8_t lc = mem[p - 1];
  slots[k->s0] = p; slots[k->s2] = val; slots[k->s3] = lc; slots[k->s4] = (uint64_t)lc - 48ULL;
  K8_JMP(p_i32(pc->b + 16));
}

H_COLD static lean_object* h_k_leb128(H_ARGS) {
  const uint8_t *pb = pc->b;
  uint8_t s0 = pb[0], s1 = pb[1], s2 = pb[2], s3 = pb[3], fl = pb[4], msh = pb[5];
  uint64_t sz = (uint64_t)ctx->mem_len, ptr = slots[s0], end = slots[s1], acc = slots[s2], sh = slots[s3];
  int cge = fl & 1, rot = (fl >> 1) & 1, sx = (fl >> 2) & 1;
  if (__builtin_expect(msh > 70 || sh > 0xfffffffffffffff8ULL, 0)) { NEXT2(); }
  if (!rot && (cge ? (end <= ptr) : (ptr == end))) { K8_JMP(p_i32(pb + 12)); }
  if (__builtin_expect(ptr >= sz, 0)) { NEXT2(); }
  uint8_t b0 = mem[ptr]; uint64_t p1 = ptr + 1, a1 = acc | (((uint64_t)(b0 & 0x7f)) << (sh & 63));
  if (__builtin_expect((b0 & 0x80) == 0, 1)) {
    if (__builtin_expect(sx && (b0 & 0x40), 0)) { sh += 7; if (sh < 64) a1 |= (~0ULL) << (sh & 63); }
    slots[s0] = p1; slots[s2] = a1; slots[s3] = sh; K8_JMP(p_i32(pb + 8));
  }
  sh += 7;
  if (__builtin_expect(sh >= msh, 0)) { slots[s0] = p1; slots[s2] = a1; slots[s3] = sh; K8_JMP(p_i32(pb + 12)); }
  if (__builtin_expect((cge ? (p1 < end) : (p1 != end)) && p1 < sz, 1)) {
    uint8_t b1 = mem[p1]; uint64_t p2 = p1 + 1, a2 = a1 | (((uint64_t)(b1 & 0x7f)) << (sh & 63));
    if (__builtin_expect((b1 & 0x80) == 0, 1)) {
      if (__builtin_expect(sx && (b1 & 0x40), 0)) { sh += 7; if (sh < 64) a2 |= (~0ULL) << (sh & 63); }
      slots[s0] = p2; slots[s2] = a2; slots[s3] = sh; K8_JMP(p_i32(pb + 8));
    }
    sh += 7;
    if (sh >= msh) { slots[s0] = p2; slots[s2] = a2; slots[s3] = sh; K8_JMP(p_i32(pb + 12)); }
    ptr = p2; acc = a2;
  } else { ptr = p1; acc = a1; }
  for (int rem = 9; rem > 0; rem--) {
    if (cge ? (end <= ptr) : (ptr == end)) { slots[s0] = ptr; slots[s2] = acc; slots[s3] = sh; K8_JMP(p_i32(pb + 12)); }
    if (__builtin_expect(ptr >= sz, 0)) { NEXT2(); }
    uint8_t b = mem[ptr++]; acc |= (((uint64_t)(b & 0x7f)) << (sh & 63));
    if ((b & 0x80) == 0) {
      if (sx && (b & 0x40)) { sh += 7; if (sh < 64) acc |= (~0ULL) << (sh & 63); }
      slots[s0] = ptr; slots[s2] = acc; slots[s3] = sh; K8_JMP(p_i32(pb + 8));
    }
    sh += 7; if (sh >= msh) { slots[s0] = ptr; slots[s2] = acc; slots[s3] = sh; K8_JMP(p_i32(pb + 12)); }
  }
  NEXT2();
}

#define V6_BU(sz_, rd_, wr_, OP, MV) for (uint64_t q = 0; q < n; q++) wr_(dp + q * (sz_), rd_(sp + q * (sz_)) OP (MV))
#define V6_BB(sz_, rd_, wr_, OP) for (uint64_t q = 0; q < n; q++) wr_(dp + q * (sz_), rd_(sa + q * (sz_)) OP rd_(sb + q * (sz_)))
#define V6_SC(sz_, rd_, COND) for (uint64_t q = 0; q < n; q++) { uint64_t v = (uint64_t)rd_(p + q * (sz_)); if (COND) { slots[k->s0] = i0 + q; K8_JMP(p_i32(pc->b + 12)); } }

H_COLD static lean_object* h_k_membit(H_ARGS) {
  const V6StdKernel *k = (const V6StdKernel *)(uintptr_t)p_u64(pc->b);
  const V6BitExtra *bx = k->bx; if (!bx) { NEXT2(); }
  uint64_t sz = (uint64_t)ctx->mem_len, i0 = slots[k->s0], n = 0, iE = 0;
  uint64_t lim = (k->flags & 2) ? k->u0 : slots[k->s1];
  if (!v6_trip(i0, lim, (k->flags >> 2) & 1, (k->flags >> 3) & 1, (k->flags >> 4) & 1, &n, &iE)) { NEXT2(); }
  if (n == 0) { slots[k->s0] = i0; K8_JMP(p_i32(pc->b + 8)); }
  uint8_t sh = (k->width == 2) ? 3 : ((k->width == 1) ? 2 : 0), op = k->op_sub;
  uint64_t blen = n << sh, dst = 0, s0 = 0;
  if (k->kind == 3) {
    uint64_t arg = 0;
    if (!v6_eba(&bx->ba_src0, slots, mem, sz, sh, i0, n, &s0) || !v6_einv(&bx->inv_arg, slots, mem, sz, &arg)) { NEXT2(); }
    const uint8_t *p = mem + s0;
    if (k->width == 2) {
      if (op == 0) { V6_SC(8, rd64, (v & arg) != 0); } else if (op == 1) { V6_SC(8, rd64, (v & arg) == 0); }
      else if (op == 2) { V6_SC(8, rd64, v == arg); } else { V6_SC(8, rd64, v != arg); }
    } else {
      if (op == 0) { V6_SC(4, rd32, (v & arg) != 0); } else if (op == 1) { V6_SC(4, rd32, (v & arg) == 0); }
      else if (op == 2) { V6_SC(4, rd32, v == arg); } else { V6_SC(4, rd32, v != arg); }
    }
    slots[k->s0] = iE; K8_JMP(p_i32(pc->b + 8));
  }
  if (!(k->flags & 1) || !v6_eba(&bx->ba_dst, slots, mem, sz, sh, i0, n, &dst) ||
      !v6_eba(&bx->ba_src0, slots, mem, sz, sh, i0, n, &s0) ||
      !v6_bdj(&bx->ba_dst, slots, dst, blen) || !v6_bdj(&bx->ba_src0, slots, dst, blen)) { NEXT2(); }
  if (k->kind == 0) {
    if (dst != s0 && !v6_disj(dst, blen, s0, blen)) { NEXT2(); }
    if (dst != s0) memcpy(mem + dst, mem + s0, (size_t)blen);
  } else if (k->kind == 1) {
    uint64_t mv = 0;
    if (!v6_einv(&bx->inv_arg, slots, mem, sz, &mv) || !v6_idj(&bx->inv_arg, slots, dst, blen)) { NEXT2(); }
    uint8_t *dp = mem + dst; const uint8_t *sp = mem + s0;
    if (k->width == 2) { if (op == 0) V6_BU(8, rd64, wr64, &, mv); else if (op == 1) V6_BU(8, rd64, wr64, |, mv); else V6_BU(8, rd64, wr64, ^, mv); }
    else { uint32_t m32 = (uint32_t)mv; if (op == 0) V6_BU(4, rd32, wr32, &, m32); else if (op == 1) V6_BU(4, rd32, wr32, |, m32); else V6_BU(4, rd32, wr32, ^, m32); }
  } else {
    uint64_t s1 = 0;
    if (!v6_eba(&bx->ba_src1, slots, mem, sz, sh, i0, n, &s1) || !v6_bdj(&bx->ba_src1, slots, dst, blen)) { NEXT2(); }
    uint8_t *dp = mem + dst; const uint8_t *sa = mem + s0, *sb = mem + s1;
    if (k->width == 2) { if (op == 0) V6_BB(8, rd64, wr64, &); else if (op == 1) V6_BB(8, rd64, wr64, |); else V6_BB(8, rd64, wr64, ^); }
    else { if (op == 0) V6_BB(4, rd32, wr32, &); else if (op == 1) V6_BB(4, rd32, wr32, |); else V6_BB(4, rd32, wr32, ^); }
  }
  slots[k->s0] = iE; K8_JMP(p_i32(pc->b + 8));
}
#undef V6_BU
#undef V6_BB
#undef V6_SC

static inline uint64_t v6_gcd64(uint64_t u, uint64_t v) {
  if (!u) return v; if (!v) return u;
  int sh = __builtin_ctzll(u | v); u >>= __builtin_ctzll(u);
  do { v >>= __builtin_ctzll(v); if (u > v) { uint64_t t = u; u = v; v = t; } v -= u; } while (v);
  return u << sh;
}
static int v6_dec_nat(const uint8_t *mem, uint64_t sz, uint64_t w, uint64_t *lp, size_t *no, uint64_t *sc) {
  if (w & 1ULL) { uint64_t v = w >> 1; *sc = v; *lp = 0; *no = v ? 1 : 0; return 1; }
  if (!w || (w & 7ULL) || w > sz || sz - w < 16ULL) return 0;
  uint64_t h = rd64(mem + w), mw = rd64(mem + w + 8), n = mw >> 32;
  if ((h >> 56) != 250ULL || ((h >> 48) & 0xffULL) || (h & 0x80000000ULL) || n != (mw & 0xffffffffULL) || n < 1 || n > 0x01fffffdULL) return 0;
  uint64_t pl = w + 16ULL, nb = n << 3;
  if (pl > sz || nb > sz - pl) return 0;
  uint64_t top = rd64(mem + pl + ((n - 1) << 3));
  if (!top || (n == 1 && top < 0x8000000000000000ULL)) return 0;
  *lp = pl; *no = (size_t)n; *sc = top; return 1;
}
static size_t v6_ltrim(const uint64_t *a, size_t n) { while (n && !a[n - 1]) n--; return n; }
static int v6_lcmp(const uint64_t *a, size_t na, const uint64_t *b, size_t nb) {
  if (na != nb) return na < nb ? -1 : 1;
  for (size_t i = na; i > 0; i--) if (a[i - 1] != b[i - 1]) return a[i - 1] < b[i - 1] ? -1 : 1;
  return 0;
}
static size_t v6_lctz(const uint64_t *a, size_t n) {
  for (size_t i = 0; i < n; i++) if (a[i]) return i * 64 + (size_t)__builtin_ctzll(a[i]);
  return n * 64;
}
static size_t v6_lrsh(uint64_t *a, size_t n, size_t bits) {
  size_t w = bits >> 6, b = bits & 63; if (w >= n) return 0;
  size_t nn = n - w;
  if (!b) memmove(a, a + w, nn * 8);
  else { for (size_t i = 0; i + 1 < nn; i++) a[i] = (a[i + w] >> b) | (a[i + w + 1] << (64 - b)); a[nn - 1] = a[n - 1] >> b; }
  return v6_ltrim(a, nn);
}
static size_t v6_lsub(uint64_t *a, size_t na, const uint64_t *b, size_t nb) {
  uint64_t bw = 0;
  for (size_t i = 0; i < na; i++) { uint64_t av = a[i], bv = i < nb ? b[i] : 0, nb2 = (av < bv) | ((av == bv) & bw); a[i] = av - bv - bw; bw = nb2; }
  return v6_ltrim(a, na);
}
static size_t v6_llsh(uint64_t *a, size_t n, size_t bits) {
  if (!n || !bits) return n;
  size_t w = bits >> 6, b = bits & 63;
  if (!b) { memmove(a + w, a, n * 8); memset(a, 0, w * 8); return n + w; }
  a[n + w] = a[n - 1] >> (64 - b);
  for (size_t i = n; i > 0; i--) a[i - 1 + w] = (a[i - 1] << b) | (i > 1 ? (a[i - 2] >> (64 - b)) : 0);
  memset(a, 0, w * 8); return v6_ltrim(a, n + w + 1);
}
static size_t v6_gcd_limbs(uint64_t *u, size_t nu, uint64_t *v, size_t nv, uint64_t *out) {
  nu = v6_ltrim(u, nu); nv = v6_ltrim(v, nv);
  if (!nu) { memcpy(out, v, nv * 8); return nv; }
  if (!nv) { memcpy(out, u, nu * 8); return nu; }
  size_t ku = v6_lctz(u, nu), kv = v6_lctz(v, nv), k = ku < kv ? ku : kv;
  nu = v6_lrsh(u, nu, ku); nv = v6_lrsh(v, nv, kv);
  while (nu > 1 || nv > 1) {
    int c = v6_lcmp(u, nu, v, nv); if (!c) break;
    if (c > 0) { uint64_t *tp = u; u = v; v = tp; size_t tn = nu; nu = nv; nv = tn; }
    nv = v6_lsub(v, nv, u, nu); if (!nv) break;
    nv = v6_lrsh(v, nv, v6_lctz(v, nv));
  }
  size_t ng = (nu == 1 && nv == 1) ? ((out[0] = v6_gcd64(u[0], v[0])) ? 1 : 0) : (memcpy(out, u, nu * 8), nu);
  return v6_llsh(out, ng, k);
}
static int v6_alloc_mpz(uint8_t *mem, uint64_t sz, uint64_t rt, const uint64_t *g, size_t tg, uint64_t *res) {
  uint64_t nU = (uint64_t)tg, szB = 16ULL + (nU << 3), cls = szB >> 3;
  uint64_t fl = (cls < 64ULL) ? rd64(mem + rt + 33024ULL + (cls << 3)) : rd64(mem + rt + 33536ULL);
  uint64_t cur = rd64(mem + rt + 33552ULL), end_ = rd64(mem + rt + 33560ULL);
  if (nU > 0x01fffffdULL || fl || !cur || (cur & 7ULL) || cur > end_ || szB > end_ - cur ||
      end_ >= 0x1000000000000ULL || !v6_disj(cur, szB, rt, 33688ULL) || cur > sz || szB > sz - cur) return 0;
  uint64_t lv = rd64(mem + rt + 33624ULL) + 1ULL, pk = rd64(mem + rt + 33632ULL);
  wr64(mem + rt + 33552ULL, cur + szB);
  wr64(mem + rt + 33608ULL, rd64(mem + rt + 33608ULL) + 1ULL);
  wr64(mem + rt + 33664ULL, rd64(mem + rt + 33664ULL) + szB);
  wr64(mem + rt + 33624ULL, lv); if (pk < lv) wr64(mem + rt + 33632ULL, lv);
  uint64_t cs = (szB < 65536ULL) ? szB : 0ULL;
  wr64(mem + cur, 1ULL | (cs << 32) | (250ULL << 56));
  wr64(mem + cur + 8, nU | (nU << 32));
  memcpy(mem + cur + 16, g, tg * 8); *res = cur; return 1;
}

H_COLD static lean_object* h_k_natgcd(H_ARGS) {
  if (__builtin_expect(ctx->cur_ret_count != 1, 0)) { NEXT2(); }
  uint64_t sz = (uint64_t)ctx->mem_len, rt = slots[0], pa = 0, pb = 0, sa = 0, sb = 0, res = 1;
  size_t na = 0, nb = 0;
  if (!v6_dec_nat(mem, sz, slots[1], &pa, &na, &sa) || !v6_dec_nat(mem, sz, slots[2], &pb, &nb, &sb)) { NEXT2(); }
  if (na || nb) {
    size_t need = !na ? nb : (!nb ? na : 4 * (na > nb ? na : nb));
    if (!rt || (rt & 7ULL) || rt > sz || sz - rt < 33688ULL) { NEXT2(); }
    uint64_t scr = rd64(mem + rt + 33672ULL), scap = rd64(mem + rt + 33680ULL);
    if (!scr || (scr & 7ULL) || scap < (uint64_t)need || scap >= 0x10000000ULL || scr > sz || (scap << 3) > sz - scr) { NEXT2(); }
    if (na <= 1 && nb <= 1) {
      uint64_t g = v6_gcd64(na ? (pa ? rd64(mem + pa) : sa) : 0, nb ? (pb ? rd64(mem + pb) : sb) : 0);
      if (g < 0x8000000000000000ULL) res = (g << 1) | 1ULL;
      else if (!v6_alloc_mpz(mem, sz, rt, &g, 1, &res)) { NEXT2(); }
    } else {
      size_t m = (na > nb ? na : nb) + 2;
      uint64_t *buf = (uint64_t *)calloc(m * 3, sizeof(uint64_t));
      if (!buf) { NEXT2(); }
      uint64_t *u = buf, *v = buf + m, *g = buf + m * 2;
      if (na) { if (pa) memcpy(u, mem + pa, na * 8); else u[0] = sa; }
      if (nb) { if (pb) memcpy(v, mem + pb, nb * 8); else v[0] = sb; }
      size_t tg = v6_gcd_limbs(u, na, v, nb, g);
      int ok = 1;
      if (!tg) res = 1ULL;
      else if (tg == 1 && g[0] < 0x8000000000000000ULL) res = (g[0] << 1) | 1ULL;
      else ok = v6_alloc_mpz(mem, sz, rt, g, tg, &res);
      free(buf); if (!ok) { NEXT2(); }
    }
  }
  if (__builtin_expect(csp == ctx->cstack_base, 0)) { slots[0] = res; return build_ret_pair_cold(ctx, slots, 0, 1); }
  csp--; uint64_t *cs = csp->caller_slots; cs[csp->ret_base] = res;
  ctx->cur_ret_count = csp->caller_ret_count; K8_RELOAD(cs); TAIL_CALL(csp->ret_pc, cs);
}

static Handler v6_emit_std_ins(const V6StdKernel *kd, uint8_t *b) {
  if (kd->subop == 3) {
    b[0]=(uint8_t)kd->s0; b[1]=(uint8_t)kd->s1; b[2]=(uint8_t)kd->s2; b[3]=(uint8_t)kd->s3;
    b[4]=kd->flags; b[5]=(kd->u0 > 70ULL) ? 255 : (uint8_t)kd->u0; return h_k_leb128;
  }
  if (kd->subop == 2 && kd->kind < 2) {
    b[0]=(uint8_t)kd->s0; b[1]=(uint8_t)kd->s1; b[2]=(uint8_t)kd->s2; b[3]=(uint8_t)kd->s3;
    b[4]=(uint8_t)kd->s4; b[5]=kd->kind; b[6]=kd->flags; return h_k_scan_in;
  }
  put_u64(b, (uint64_t)(uintptr_t)kd);
  static const Handler t[6] = { h_k_mem, h_k_limb_add, h_k_scan_dec, h_k_leb128, h_k_membit, h_k_natgcd };
  return (kd->subop < 6) ? t[kd->subop] : NULL;
}
#undef K8_JMP
"""


def _patch_v6_std_kernels(raw_c: str, cold_c: str, lower_c: str, entry_c: str) -> tuple[str, str, str, str]:
    for tag, old, new in (
        ("RawProg0", "typedef struct RawProg {", _V6_STD_KERNEL_TYPES_AND_PARSE_C + "\ntypedef struct RawProg {"),
        ("RawProg", "    uint32_t *op_to_fn;\n} RawProg;",
         "    uint32_t *op_to_fn; int32_t *op_kernel; V6StdKernel *kernels; size_t n_kernels;\n} RawProg;"),
        ("dec_alloc", "    memset(rp.op_to_fn, 0xff, (n + 1) * sizeof(uint32_t));",
         "    memset(rp.op_to_fn, 0xff, (n + 1) * sizeof(uint32_t));\n"
         "    rp.op_kernel = (int32_t *)malloc((n + 1) * sizeof(int32_t));\n"
         "    for (size_t i = 0; i <= n; i++) rp.op_kernel[i] = -1;\n"
         "    if (lean_ctor_num_objs(env) >= 5) { size_t ns = lean_array_size(lean_ctor_get(env, 4)); rp.n_kernels = ns; rp.kernels = (V6StdKernel *)calloc(ns ? ns : 1, sizeof(V6StdKernel)); }"),
        ("dec_std", "    if (n > 0) rp.is_target[0] = 1;",
         "    if (n > 0) rp.is_target[0] = 1;\n"
         "    if (rp.n_kernels > 0 && lean_ctor_num_objs(env) >= 5) {\n"
         "      lean_object *sa = lean_ctor_get(env, 4);\n"
         "      for (size_t ki = 0; ki < rp.n_kernels; ki++) {\n"
         "        lean_object *ba = lp_LeanQbe_LeanQbe_T_FastInterp_packStdKernelFlat(lean_array_uget_borrowed(sa, ki));\n"
         "        if (v6_parse_std_kernel(lean_sarray_cptr(ba), lean_sarray_size(ba), rp.fns, nf, n, &rp.kernels[ki])) {\n"
         "          V6StdKernel *kk = &rp.kernels[ki];\n"
         "          if (kk->tgt0 < n) rp.is_target[kk->tgt0] = 1; if (kk->tgt1 < n) rp.is_target[kk->tgt1] = 1; if (kk->tgt2 < n) rp.is_target[kk->tgt2] = 1;\n"
         "        } lean_dec_ref(ba);\n"
         "      }\n"
         "    }"),
        ("dec_130", "            case 128: case 129: case 255:\n                decode_cold_instr(lean_array_uget_borrowed(cold_arr, imm32), r); break;",
         "            case 128: case 129: case 255:\n                decode_cold_instr(lean_array_uget_borrowed(cold_arr, imm32), r); break;\n"
         "            case 130: { decode_cold_instr(lean_array_uget_borrowed(cold_arr, imm32), r); uint16_t ki = (uint16_t)b2 | ((uint16_t)b3 << 8); if ((size_t)ki < rp.n_kernels && rp.kernels[ki].valid) { rp.op_kernel[i] = (int32_t)ki; rp.is_target[i] = 1; } break; }"),
        ("free_rp", "static void free_raw_prog(RawProg *rp) { free(rp->ops); free(rp->fns); free(rp->is_target); free(rp->op_to_fn); }",
         "static void free_raw_prog(RawProg *rp) { free(rp->ops); free(rp->fns); free(rp->is_target); free(rp->op_to_fn); free(rp->op_kernel); v6_free_kernels(rp->kernels, rp->n_kernels); }"),
        ("inl_grd", "            if (rp->ops[p].tag == RT_CALL) { ok = 0; break; }",
         "            if (rp->op_kernel && rp->op_kernel[p] >= 0 && rp->kernels[rp->op_kernel[p]].subop >= 5) { ok = 0; break; }\n"
         "            if (rp->ops[p].tag == RT_CALL) { ok = 0; break; }"),
        ("inl_all", "    RawOp *nops = (RawOp *)calloc(cap, sizeof(RawOp));\n    RawFn *nfns = (RawFn *)calloc(rp->n_fns, sizeof(RawFn));",
         "    RawOp *nops = (RawOp *)calloc(cap, sizeof(RawOp));\n"
         "    int32_t *nok = (int32_t *)malloc(cap * sizeof(int32_t)); for (size_t i = 0; i < cap; i++) nok[i] = -1;\n"
         "    size_t nkc = rp->n_kernels + total_qual * 2 + 16, nkn = rp->n_kernels;\n"
         "    V6StdKernel *nk = (V6StdKernel *)calloc(nkc, sizeof(V6StdKernel)); uint8_t *nkd = (uint8_t *)calloc(nkc, 1);\n"
         "    if (rp->n_kernels && rp->kernels) memcpy(nk, rp->kernels, rp->n_kernels * sizeof(V6StdKernel));\n"
         "    RawFn *nfns = (RawFn *)calloc(rp->n_fns, sizeof(RawFn));"),
        ("inl_cp", "                if (nlen + 8 >= cap) { cap *= 2; nops = (RawOp *)realloc(nops, cap * sizeof(RawOp)); }\n                nops[nlen] = *r;",
         "                if (nlen + 8 >= cap) { size_t oc = cap; cap *= 2; nops = (RawOp *)realloc(nops, cap * sizeof(RawOp)); nok = (int32_t *)realloc(nok, cap * sizeof(int32_t)); for (size_t z = oc; z < cap; z++) nok[z] = -1; }\n"
         "                nops[nlen] = *r; nok[nlen] = rp->op_kernel ? rp->op_kernel[p] : -1;"),
        ("inl_gr", "            if (nlen + cclen + car + cns + crc * 4 + 16 >= cap) { cap = cap * 2 + cclen + cns + 64; nops = (RawOp *)realloc(nops, cap * sizeof(RawOp)); }",
         "            if (nlen + cclen + car + cns + crc * 4 + 16 >= cap) { size_t oc = cap; cap = cap * 2 + cclen + cns + 64; nops = (RawOp *)realloc(nops, cap * sizeof(RawOp)); nok = (int32_t *)realloc(nok, cap * sizeof(int32_t)); for (size_t z = oc; z < cap; z++) nok[z] = -1; }"),
        ("inl_cl", "                RawOp cr = rp->ops[cent + q]; shift_raw_op_slots(&cr, base);",
         "                if (rp->op_kernel && rp->op_kernel[cent + q] >= 0) {\n"
         "                  if (nkn >= nkc) { size_t okc = nkc; nkc = nkc * 2 + 16; nk = (V6StdKernel *)realloc(nk, nkc * sizeof(V6StdKernel)); nkd = (uint8_t *)realloc(nkd, nkc); memset(nkd + okc, 0, nkc - okc); }\n"
         "                  nk[nkn] = rp->kernels[rp->op_kernel[cent + q]];\n"
         "                  if (nk[nkn].bx) { V6BitExtra *cb = (V6BitExtra *)malloc(sizeof(V6BitExtra)); if (cb) *cb = *nk[nkn].bx; nk[nkn].bx = cb; }\n"
         "                  v6_map_kslots(&nk[nkn], base, NULL); nkd[nkn] = 1; nok[nlen] = (int32_t)nkn++;\n"
         "                }\n                RawOp cr = rp->ops[cent + q]; shift_raw_op_slots(&cr, base);"),
        ("inl_rm", "                    if (!is_ret_jmp) nops[idx].tgt = c_map[nops[idx].tgt - cent];\n                }\n            }",
         "                    if (!is_ret_jmp) nops[idx].tgt = c_map[nops[idx].tgt - cent];\n                }\n"
         "                if (nok[idx] >= 0) { V6StdKernel *ck = &nk[nok[idx]];\n"
         "                  if (ck->tgt0 != UINT32_MAX) ck->tgt0 = (ck->tgt0 >= cent && ck->tgt0 < cent + cclen) ? c_map[ck->tgt0 - cent] : UINT32_MAX;\n"
         "                  if (ck->tgt1 != UINT32_MAX) ck->tgt1 = (ck->tgt1 >= cent && ck->tgt1 < cent + cclen) ? c_map[ck->tgt1 - cent] : UINT32_MAX;\n"
         "                  if (ck->tgt2 != UINT32_MAX) ck->tgt2 = (ck->tgt2 >= cent && ck->tgt2 < cent + cclen) ? c_map[ck->tgt2 - cent] : UINT32_MAX;\n"
         "                }\n            }"),
        ("inl_fn", "    for (size_t p = 0; p < nlen; p++) {\n        if (raw_is_branch(nops[p].tag) && nops[p].tgt < nlen) ntgt[nops[p].tgt] = 1;\n        if (nops[p].tag == RT_CALL && p + 1 < nlen) ntgt[p + 1] = 1;\n    }\n    free(rp->ops); free(rp->fns); free(rp->is_target); free(rp->op_to_fn);\n    rp->ops = nops; rp->n_ops = nlen; rp->fns = nfns; rp->is_target = ntgt; rp->op_to_fn = no2f;",
         "    for (size_t ki = 0; ki < nkn; ki++) if (nk[ki].valid && !nkd[ki]) {\n"
         "      if (nk[ki].tgt0 != UINT32_MAX) nk[ki].tgt0 = orig_to_new[nk[ki].tgt0];\n"
         "      if (nk[ki].tgt1 != UINT32_MAX) nk[ki].tgt1 = orig_to_new[nk[ki].tgt1];\n"
         "      if (nk[ki].tgt2 != UINT32_MAX) nk[ki].tgt2 = orig_to_new[nk[ki].tgt2];\n"
         "    }\n"
         "    for (size_t p = 0; p < nlen; p++) {\n"
         "      if (raw_is_branch(nops[p].tag) && nops[p].tgt < nlen) ntgt[nops[p].tgt] = 1;\n"
         "      if (nops[p].tag == RT_CALL && p + 1 < nlen) ntgt[p + 1] = 1;\n"
         "      if (nok[p] >= 0) { ntgt[p] = 1; const V6StdKernel *ck = &nk[nok[p]]; if (ck->tgt0 < nlen) ntgt[ck->tgt0] = 1; if (ck->tgt1 < nlen) ntgt[ck->tgt1] = 1; if (ck->tgt2 < nlen) ntgt[ck->tgt2] = 1; }\n"
         "    }\n"
         "    free(nkd); free(rp->ops); free(rp->fns); free(rp->is_target); free(rp->op_to_fn); free(rp->op_kernel); free(rp->kernels);\n"
         "    rp->ops = nops; rp->n_ops = nlen; rp->fns = nfns; rp->is_target = ntgt; rp->op_to_fn = no2f; rp->op_kernel = nok; rp->kernels = nk; rp->n_kernels = nkn;"),
    ):
        raw_c = _v6_must_replace(raw_c, old, new, tag)

    cold_c = cold_c + _V6_STD_KERNEL_HANDLERS_C
    lower_c = _v6_must_replace(
        lower_c, "                default: break;\n            }\n        }\n    }\n}",
        "                default: break;\n            }\n        }\n"
        "        if (rp->op_kernel) for (uint32_t p = ent; p < end; p++) if (rp->op_kernel[p] >= 0 && rp->kernels[rp->op_kernel[p]].valid) v6_map_kslots(&rp->kernels[rp->op_kernel[p]], 0, perm);\n    }\n}",
        "renumber_k",
    )
    for tag, old, new in (
        ("CProg", "    FnMeta *fns;\n    size_t n_fns;\n    uint8_t fallback_only;\n} CompiledProg;",
         "    FnMeta *fns; size_t n_fns; V6StdKernel *kernels; size_t n_kernels; uint8_t fallback_only;\n} CompiledProg;"),
        ("free_c", "static void free_compiled(CompiledProg *c) { free(c->code); free(c->pc_map); free(c->fns); memset(c, 0, sizeof(*c)); }",
         "static void free_compiled(CompiledProg *c) { free(c->code); free(c->pc_map); free(c->fns); v6_free_kernels(c->kernels, c->n_kernels); memset(c, 0, sizeof(*c)); }"),
        ("xfer_k", "    size_t pos = 0;", "    cp.kernels = rp.kernels; cp.n_kernels = rp.n_kernels; rp.kernels = NULL; rp.n_kernels = 0;\n    size_t pos = 0;"),
        ("emit_1",
         "        uint8_t sink = fn_sink[fi], zero = fn_zero[fi];\n        UOp mk_u; int kl = 0;\n        if ((kl = try_emit_limb_addc_cond_kernel(&rp, live_out, ebb_st, fn_end, &mk_u)) > 0 ||",
         "        uint8_t sink = fn_sink[fi], zero = fn_zero[fi]; int has_kp = 0;\n"
         "        if (rp.op_kernel && rp.op_kernel[ebb_st] >= 0 && cp.kernels) {\n"
         "          const V6StdKernel *kd = &cp.kernels[rp.op_kernel[ebb_st]];\n"
         "          if (kd->valid) {\n"
         "            memset(cp.code[pos].b, 0, 24);\n"
         "            Handler kh = v6_emit_std_ins(kd, cp.code[pos].b);\n"
         "            if (kh) {\n"
         "              new_pc_map[ebb_st] = (uint32_t)pos; cp.code[pos].fn = kh;\n"
         "              if (kd->tgt0 != UINT32_MAX) brs[n_br++] = (BrPatch){ (uint32_t)pos, kd->tgt0, 16 };\n"
         "              if (kd->tgt1 != UINT32_MAX) brs[n_br++] = (BrPatch){ (uint32_t)pos, kd->tgt1, 20 };\n"
         "              if (kd->tgt2 != UINT32_MAX) brs[n_br++] = (BrPatch){ (uint32_t)pos, kd->tgt2, 24 };\n"
         "              if (n_meta >= cap_meta) { cap_meta = cap_meta * 2 + 256; meta = (InsMeta *)realloc(meta, cap_meta * sizeof(InsMeta)); }\n"
         "              meta[n_meta++] = (InsMeta){ (uint32_t)pos, 2 }; pos += 2; has_kp = 1;\n"
         "            }\n"
         "          }\n"
         "        }\n"
         "        UOp mk_u; int kl = 0;\n"
         "        if (!has_kp && ((kl = try_emit_limb_addc_cond_kernel(&rp, live_out, ebb_st, fn_end, &mk_u)) > 0 ||"),
        ("emit_2", "(kl = try_emit_addmul1_v6(&rp, live_out, ebb_st, fn_end, &mk_u)) > 0) {",
         "(kl = try_emit_addmul1_v6(&rp, live_out, ebb_st, fn_end, &mk_u)) > 0)) {"),
        ("emit_3", "if ((kl = try_emit_scan_kernel(&rp, live_out, ebb_st, fn_end, sink, &mk_u, &scan_br2, &scan_br3)) > 0) {",
         "if (!has_kp && (kl = try_emit_scan_kernel(&rp, live_out, ebb_st, fn_end, sink, &mk_u, &scan_br2, &scan_br3)) > 0) {"),
        ("emit_4", "if (try_emit_std_kernel(&rp, live_out, ebb_st, first_en, sink, &mk_u)) {",
         "if (!has_kp && try_emit_std_kernel(&rp, live_out, ebb_st, first_en, sink, &mk_u)) {"),
        ("no_td", "                if (tgt < fn_ent || tgt >= fn_end) break;",
         "                if (tgt < fn_ent || tgt >= fn_end || (rp.op_kernel && rp.op_kernel[tgt] >= 0)) break;"),
        ("pcmap", "        for (uint32_t p = ebb_st; p < ebb_en; p++) new_pc_map[p] = (uint32_t)pos;",
         "        for (uint32_t p = ebb_st; p < ebb_en; p++) if (!has_kp || p > ebb_st) new_pc_map[p] = (uint32_t)pos;"),
    ):
        entry_c = _v6_must_replace(entry_c, old, new, tag)
    return raw_c, cold_c, lower_c, entry_c



def _emit_v6_engine_c(*, mode: str, is_pc_byte: bool) -> str:
    rmode, acc_mode, inline_max, do_clone, zen5_clone, arm64_k8 = _resolve_v6_profile(mode)
    rules = list(dict.fromkeys(_parse_rule(s) for s in _V6_RULE_STRS))
    prim_names = list(_V6_PRIMS.keys())
    singles = [((p, None),) for p in prim_names]
    all_rules = singles + rules
    clone_spec = (_V6_CLONE_SPEC_ZEN5 if zen5_clone else _V6_CLONE_SPEC) if do_clone else ()
    clone_map = {n: (k, m) for n, k, m in clone_spec}
    max_k = max((k for _, k, _ in clone_spec), default=8)
    role_id = {"a": 1, "b": 2, "c": 3, "v": 4, "self": 5}

    def gen_handler(
        rule: tuple[tuple[str, str | None], ...],
        *,
        suffix: str = "",
        clone_k: int | None = None,
        acc_role0: str | None = None,
        acc_role1: str | None = None,
        k8_slot: int | None = None,
        k8_role: str | None = None,
    ) -> str:
        nslots = _ins_slots(rule)
        nm = f"NEXT{nslots}"
        name = _rule_hname(rule) + suffix
        lines = [f"H_HOT static lean_object* {name}(H_ARGS) {{"]
        if clone_k is not None:
            lines.append(f'    __asm__ volatile("" :: "i"({clone_k}));')
        off = 0
        for idx, (k, ch) in enumerate(rule):
            psz, _, has_out = _V6_PRIMS[k]
            is_last = idx == len(rule) - 1
            in_v = f"_r{idx - 1}" if ch else None
            in_v2, ch2, cur_ch, wt_vs, wt_slot = None, None, ch, None, None
            if idx == 0 and k8_slot is not None and k8_role is not None:
                vs = f"_vs{k8_slot}"
                if k8_role == "self":
                    in_v = vs
                    cur_ch = "a" if k == "INCJLT" else "b"
                    wt_vs = vs
                    wt_slot = k8_slot
                else:
                    in_v = vs
                    cur_ch = k8_role
            elif idx == 0 and acc_role0 is not None:
                if acc_role0.startswith("r1:"):
                    in_v, cur_ch = "r1", acc_role0[3:]
                else:
                    in_v, cur_ch = "r0", acc_role0
                if acc_role1 is not None:
                    in_v2, ch2 = "r1", acc_role1
            out_v = f"_r{idx}" if (idx + 1 < len(rule) and rule[idx + 1][1] is not None) else None
            if out_v:
                lines.append(f"    uint64_t {out_v};")
            sa = 1 if (acc_mode == 1 and is_last and has_out) else (2 if (acc_mode == 2 and has_out) else 0)
            code = _prim_code(
                k, f"pc->b + {off}",
                in_var=in_v, chain_role=cur_ch, out_var=out_v, next_macro=nm,
                is_last=is_last, set_acc=sa, in_var2=in_v2, chain_role2=ch2,
                wt_vs=wt_vs, wt_slot=wt_slot,
            )
            if out_v:
                code = code.replace(f"uint64_t {out_v} = ", f"{out_v} = ")
            lines.append("    " + code)
            off += psz
        if not _V6_PRIMS[rule[-1][0]][1]:
            lines.append(f"    {nm}();")
        lines.append("}")
        return "\n".join(lines)

    h_chunks: list[str] = []
    for r in all_rules:
        rn = _rule_hname(r)
        h_chunks.append(gen_handler(r, clone_k=0 if rn in clone_map else None))
        if rn in clone_map:
            for ck in range(1, clone_map[rn][0]):
                h_chunks.append(gen_handler(r, suffix=f"_cl{ck}", clone_k=ck))

    acc1_entries: list[str] = []
    acc_r2_entries: list[str] = []
    acc2_entries: list[str] = []
    acc_r1_entries: list[str] = []
    k8_entries: list[str] = []

    if acc_mode >= 1:
        for k, r0_role in _V6_ACC1_CONSUMERS:
            r = ((k, None),)
            sfx = f"_acc_{r0_role}"
            h_chunks.append(gen_handler(r, suffix=sfx, acc_role0=r0_role))
            acc1_entries.append(f"    {{ UK_{k}, {role_id[r0_role]}, {_rule_hname(r)}{sfx} }},")
        for r_str, r0_role in _V6_ACC_R2_TILES:
            rt = _parse_rule(r_str)
            if rt in rules:
                sfx = f"_acc_{r0_role}"
                h_chunks.append(gen_handler(rt, suffix=sfx, acc_role0=r0_role))
                acc_r2_entries.append(f"    {{ {_rule_hname(rt)}, {role_id[r0_role]}, {_rule_hname(rt)}{sfx} }},")
    if acc_mode >= 2:
        for k, r0_role, r1_role in _V6_ACC2_CONSUMERS:
            r = ((k, None),)
            sfx = f"_acc2_{r0_role}{r1_role}"
            h_chunks.append(gen_handler(r, suffix=sfx, acc_role0=r0_role, acc_role1=r1_role))
            acc2_entries.append(f"    {{ UK_{k}, {role_id[r0_role]}, {role_id[r1_role]}, {_rule_hname(r)}{sfx} }},")
        for k, r1_role in _V6_ACC_R1_CONSUMERS:
            r = ((k, None),)
            sfx = f"_accr1_{r1_role}"
            h_chunks.append(gen_handler(r, suffix=sfx, acc_role0=f"r1:{r1_role}"))
            acc_r1_entries.append(f"    {{ UK_{k}, {role_id[r1_role]}, {_rule_hname(r)}{sfx} }},")
    if arm64_k8:
        for k, krole, max_s in _V6_K8_SPEC:
            r = ((k, None),)
            for s in range(max_s):
                sfx = f"_k8_{krole}{s}"
                h_chunks.append(gen_handler(r, suffix=sfx, k8_slot=s, k8_role=krole))
                k8_entries.append(f"    {{ UK_{k}, {role_id[krole]}, {s}, {_rule_hname(r)}{sfx} }},")

    cf_rows: list[str] = []
    for rn, K, cmode in clone_spec:
        if any(_rule_hname(r) == rn for r in all_rules):
            fns_l = [rn] + [f"{rn}_cl{ck}" for ck in range(1, K)] + ["NULL"] * (max_k - K)
            cf_rows.append(f"    {{ {K}, {cmode}, {{ " + ", ".join(fns_l) + " } },")

    enum_lines = [f"    UK_{p} = {i}," for i, p in enumerate(prim_names)]
    enum_lines.extend([f"    UK_COUNT = {len(prim_names)},", "    UK_FALLBACK = 255"])
    sz_init = ", ".join(str(_V6_PRIMS[p][0]) for p in prim_names)
    broff_init = ", ".join(str(0 if p == "JMP" else (4 if _V6_PRIMS[p][1] else -1)) for p in prim_names)
    out_init = ", ".join("1" if _V6_PRIMS[p][2] else "0" for p in prim_names)
    u1_fn = ", ".join(_rule_hname(((p, None),)) for p in prim_names)
    u1_sl = ", ".join(str(_ins_slots(((p, None),))) for p in prim_names)

    def cr_i(ch: str | None) -> int:
        return 0 if ch is None else role_id[ch]

    r2 = sorted([r for r in rules if len(r) == 2], key=lambda r: (0 if r[1][1] else 1))
    r3 = sorted([r for r in rules if len(r) == 3], key=lambda r: -sum(1 for _, c in r if c))
    r4 = sorted([r for r in rules if len(r) == 4], key=lambda r: -sum(1 for _, c in r if c))
    r2_e = [f"    {{ UK_{r[0][0]}, UK_{r[1][0]}, {cr_i(r[1][1])}, {_ins_slots(r)}, {_rule_hname(r)} }}," for r in r2]
    r3_e = [f"    {{ UK_{r[0][0]}, UK_{r[1][0]}, UK_{r[2][0]}, {cr_i(r[1][1])}, {cr_i(r[2][1])}, {_ins_slots(r)}, {_rule_hname(r)} }}," for r in r3]
    r4_e = [f"    {{ UK_{r[0][0]}, UK_{r[1][0]}, UK_{r[2][0]}, UK_{r[3][0]}, {cr_i(r[1][1])}, {cr_i(r[2][1])}, {cr_i(r[3][1])}, {_ins_slots(r)}, {_rule_hname(r)} }}," for r in r4]

    if arm64_k8:
        extra_params = ", uint64_t _vs0, uint64_t _vs1, uint64_t _vs2, uint64_t _vs3, uint64_t _vs4, uint64_t _vs5, uint64_t _vs6, uint64_t _vs7"
        extra_pass = ", _vs0, _vs1, _vs2, _vs3, _vs4, _vs5, _vs6, _vs7"
        k8_reload_macro = "#define K8_RELOAD(s) do { _vs0=(s)[0]; _vs1=(s)[1]; _vs2=(s)[2]; _vs3=(s)[3]; _vs4=(s)[4]; _vs5=(s)[5]; _vs6=(s)[6]; _vs7=(s)[7]; } while (0)"
    else:
        extra_params = ""
        extra_pass = ""
        k8_reload_macro = "#define K8_RELOAD(s) do {} while (0)"

    header_c = f"""
{OPT_MARKER_V6}
/* profile={rmode} is_pc_byte={1 if is_pc_byte else 0} acc={acc_mode} k8={1 if arm64_k8 else 0} */
#define P64_IS_PC_BYTE {1 if is_pc_byte else 0}
#define V6_ACC_MODE {acc_mode}
#define V6_INLINE_MAX {inline_max}
#define V6_ARM64_K8 {1 if arm64_k8 else 0}

#if defined(__clang__)
#  define P64_MTAIL __attribute__((musttail))
#  if !defined(P64_V6_NO_PRESERVE_NONE)
#    define P64_PNONE __attribute__((preserve_none))
#  else
#    define P64_PNONE
#  endif
#else
#  define P64_PNONE
#  define P64_MTAIL
#endif

struct Ins;
struct VmCtx;
struct CallFrame;

typedef lean_object* (*Handler)(
    struct VmCtx *ctx, struct CallFrame *csp, uint64_t r0, uint64_t r1,
    const struct Ins *pc, uint64_t *slots, uint8_t *mem{extra_params}
) P64_PNONE;

typedef struct Ins {{ Handler fn; uint8_t b[8]; }} Ins;
typedef struct CallFrame {{ const Ins *ret_pc; uint64_t *caller_slots; uint16_t ret_base, caller_ret_count; }} CallFrame;
typedef struct FnMeta {{
    const Ins *entry_pc; uint32_t entry_rpc, end_rpc;
    uint16_t arity, ret_count, num_slots, stride; uint8_t zero_slot, sink_slot; uint16_t pad;
}} FnMeta;
typedef struct VmCtx {{
    FnMeta *fns; CallFrame *cstack_base, *cstack_end; uint64_t *vslots_base, *vslots_end;
    lean_object *mem_obj; size_t mem_len; uint16_t cur_ret_count; uint8_t dirty_ok, pad;
}} VmCtx;

#define H_HOT  P64_PNONE __attribute__((noinline, section(".text.vm_hot")))
#define H_COLD P64_PNONE __attribute__((noinline, cold, section(".text.vm_cold")))
#define H_ARGS struct VmCtx *ctx, struct CallFrame *csp, uint64_t r0, uint64_t r1, const Ins *pc, uint64_t *slots, uint8_t *mem{extra_params}
#define TAIL_CALL(nxt, sl) do {{ P64_MTAIL return (nxt)->fn(ctx, csp, r0, r1, (nxt), (sl), mem{extra_pass}); }} while (0)
#define TAIL_CALL_FN(fn_, pc_, sl_) do {{ P64_MTAIL return (fn_)(ctx, csp, r0, r1, (pc_), (sl_), mem{extra_pass}); }} while (0)
#define NEXT1() do {{ const Ins *_n = pc + 1; TAIL_CALL(_n, slots); }} while (0)
#define NEXT2() do {{ const Ins *_n = pc + 2; TAIL_CALL(_n, slots); }} while (0)
#define NEXT3() do {{ const Ins *_n = pc + 3; TAIL_CALL(_n, slots); }} while (0)
#define JUMP_REL(off) do {{ const Ins *_n = (const Ins *)((const char *)pc + (intptr_t)(off)); TAIL_CALL(_n, slots); }} while (0)
{k8_reload_macro}
"""

    tables_c = f"""
/* ======================== V6 HOT HANDLERS + TILER TABLES ======================== */
{chr(10).join(h_chunks)}

enum {{
{chr(10).join(enum_lines)}
}};
enum {{ CR_NONE = 0, CR_A = 1, CR_B = 2, CR_C = 3, CR_V = 4 }};
static const uint8_t g_uk_sz[UK_COUNT] = {{ {sz_init} }};
static const int8_t  g_uk_broff[UK_COUNT] = {{ {broff_init} }};
static const uint8_t g_uk_out[UK_COUNT] = {{ {out_init} }};
static const Handler g_u1_fn[UK_COUNT] = {{ {u1_fn} }};
static const uint8_t g_u1_sl[UK_COUNT] = {{ {u1_sl} }};

typedef struct CloneFam {{ uint8_t K, mode; Handler fns[{max_k}]; }} CloneFam;
static const CloneFam g_clones[] = {{
{chr(10).join(cf_rows)}
    {{ 0, 0, {{ NULL }} }}
}};
static const size_t g_n_clones = {len(cf_rows)};

typedef struct AccEnt {{ uint8_t kind, role; Handler fn; }} AccEnt;
static const AccEnt g_acc1[] = {{
{chr(10).join(acc1_entries)}
    {{ 255, 0, NULL }}
}};
static const size_t g_n_acc1 = {len(acc1_entries)};
static const AccEnt g_acc_r1[] = {{
{chr(10).join(acc_r1_entries)}
    {{ 255, 0, NULL }}
}};
static const size_t g_n_acc_r1 = {len(acc_r1_entries)};
typedef struct Acc2Ent {{ uint8_t kind, r0_role, r1_role; Handler fn; }} Acc2Ent;
static const Acc2Ent g_acc2[] = {{
{chr(10).join(acc2_entries)}
    {{ 255, 0, 0, NULL }}
}};
static const size_t g_n_acc2 = {len(acc2_entries)};
typedef struct AccR2Ent {{ Handler orig_fn; uint8_t role; Handler acc_fn; }} AccR2Ent;
static const AccR2Ent g_acc_r2[] = {{
{chr(10).join(acc_r2_entries)}
    {{ NULL, 0, NULL }}
}};
static const size_t g_n_acc_r2 = {len(acc_r2_entries)};
typedef struct K8Ent {{ uint8_t kind, role, slot; Handler fn; }} K8Ent;
static const K8Ent g_k8[] = {{
{chr(10).join(k8_entries)}
    {{ 255, 0, 0, NULL }}
}};
static const size_t g_n_k8 = {len(k8_entries)};

typedef struct Rule2 {{ uint8_t k0, k1, cr1, sl; Handler fn; }} Rule2;
typedef struct Rule3 {{ uint8_t k0, k1, k2, cr1, cr2, sl; Handler fn; }} Rule3;
typedef struct Rule4 {{ uint8_t k0, k1, k2, k3, cr1, cr2, cr3, sl; Handler fn; }} Rule4;
static const Rule2 g_r2[] = {{
{chr(10).join(r2_e)}
}};
static const Rule3 g_r3[] = {{
{chr(10).join(r3_e)}
}};
static const Rule4 g_r4[] = {{
{chr(10).join(r4_e)}
}};

static int16_t g_r2_head[UK_COUNT][UK_COUNT], g_r2_next[sizeof(g_r2)/sizeof(g_r2[0]) + 1];
static int16_t g_r3_head[UK_COUNT][UK_COUNT], g_r3_next[sizeof(g_r3)/sizeof(g_r3[0]) + 1];
static int16_t g_r4_head[UK_COUNT][UK_COUNT], g_r4_next[sizeof(g_r4)/sizeof(g_r4[0]) + 1];
static int g_tables_init = 0;

static void init_u_tables(void) {{
    if (g_tables_init) return;
    g_tables_init = 1;
    memset(g_r2_head, -1, sizeof(g_r2_head));
    for (int i = (int)(sizeof(g_r2)/sizeof(g_r2[0])) - 1; i >= 0; i--) {{ g_r2_next[i] = g_r2_head[g_r2[i].k0][g_r2[i].k1]; g_r2_head[g_r2[i].k0][g_r2[i].k1] = (int16_t)i; }}
    memset(g_r3_head, -1, sizeof(g_r3_head));
    for (int i = (int)(sizeof(g_r3)/sizeof(g_r3[0])) - 1; i >= 0; i--) {{ g_r3_next[i] = g_r3_head[g_r3[i].k0][g_r3[i].k1]; g_r3_head[g_r3[i].k0][g_r3[i].k1] = (int16_t)i; }}
    memset(g_r4_head, -1, sizeof(g_r4_head));
    for (int i = (int)(sizeof(g_r4)/sizeof(g_r4[0])) - 1; i >= 0; i--) {{ g_r4_next[i] = g_r4_head[g_r4[i].k0][g_r4[i].k1]; g_r4_head[g_r4[i].k0][g_r4[i].k1] = (int16_t)i; }}
}}

typedef struct UOp {{ uint8_t kind, fb_slots; int8_t fb_broff; uint8_t out_slot; Handler fb_fn; uint32_t br_tgt; uint8_t payload[24]; }} UOp;

static inline int check_chain(const UOp *prev, const UOp *cur, uint8_t cr) {{
    if (cr == CR_NONE) return 1;
    if (prev->kind >= UK_COUNT || !g_uk_out[prev->kind]) return 0;
    uint8_t po = prev->out_slot;
    if (po == 255) return 0;
    if (cr == CR_A || cr == CR_V) return cur->payload[0] == po;
    if (cr == CR_B) return cur->payload[1] == po;
    if (cr == CR_C) return cur->payload[2] == po;
    return 0;
}}
static inline int check_acc_role(const UOp *cur, uint8_t cr, uint8_t s) {{
    if (cr == CR_A || cr == CR_V) return cur->payload[0] == s;
    if (cr == CR_B) return cur->payload[1] == s;
    if (cr == CR_C) return cur->payload[2] == s;
    return 0;
}}
static inline const Rule2 *match_r2(const UOp *u0, const UOp *u1) {{
    if (u0->kind >= UK_COUNT || u1->kind >= UK_COUNT) return NULL;
    for (int16_t i = g_r2_head[u0->kind][u1->kind]; i >= 0; i = g_r2_next[i]) if (check_chain(u0, u1, g_r2[i].cr1)) return &g_r2[i];
    return NULL;
}}
static inline const Rule3 *match_r3(const UOp *u0, const UOp *u1, const UOp *u2) {{
    if (u0->kind >= UK_COUNT || u1->kind >= UK_COUNT || u2->kind >= UK_COUNT) return NULL;
    for (int16_t i = g_r3_head[u0->kind][u1->kind]; i >= 0; i = g_r3_next[i])
        if (g_r3[i].k2 == u2->kind && check_chain(u0, u1, g_r3[i].cr1) && check_chain(u1, u2, g_r3[i].cr2)) return &g_r3[i];
    return NULL;
}}
static inline const Rule4 *match_r4(const UOp *u0, const UOp *u1, const UOp *u2, const UOp *u3) {{
    if (u0->kind >= UK_COUNT || u1->kind >= UK_COUNT || u2->kind >= UK_COUNT || u3->kind >= UK_COUNT) return NULL;
    for (int16_t i = g_r4_head[u0->kind][u1->kind]; i >= 0; i = g_r4_next[i])
        if (g_r4[i].k2 == u2->kind && g_r4[i].k3 == u3->kind && check_chain(u0, u1, g_r4[i].cr1) && check_chain(u1, u2, g_r4[i].cr2) && check_chain(u2, u3, g_r4[i].cr3)) return &g_r4[i];
    return NULL;
}}
"""
    raw_c, cold_c, lower_c, entry_c = _patch_v6_std_kernels(
        _V6_RAW_DECODE_AND_LIVE_C,
        _V6_KERNELS_AND_COLD_C,
        _V6_MATCH_AND_LOWER_C,
        _V6_COMPILE_AND_ENTRY_C,
    )
    return header_c + raw_c + cold_c + tables_c + lower_c + entry_c


def transform_pack64_c(
    src: str,
    *,
    min_arms: int = 64,
    allow_already_transformed: bool = False,
    mode: str = "256",
) -> tuple[str, TransformStats]:
    """Rewrite `runPackedLoop` into 256-way threaded/switch OR V6 pure-bytecode EBB VM."""
    if any(m in src for m in (OPT_MARKER_V6, OPT_MARKER_THREADED_256, OPT_MARKER_256, OPT_MARKER_128)):
        if allow_already_transformed:
            mtag = "v6" if OPT_MARKER_V6 in src else ("128" if OPT_MARKER_128 in src else "256")
            tsize = 128 if mtag == "128" else 256
            return src, TransformStats("already_transformed", "", tsize, True, 0, tsize, mtag)
        raise ValueError("input C file already contains opt_pack64_c transform marker")
    if mode not in ALL_MODES:
        raise ValueError(f"unsupported switch mode `{mode}` (expected {', '.join(ALL_MODES)})")

    matches = list(FUNC_DEF_RE.finditer(src))
    if not matches:
        raise ValueError("could not find `runPackedLoop` definition in C source")
    target = next((m for m in matches if m.group(1).endswith("___redArg")), matches[0])
    func_name, param_str = target.group(1), target.group(2)
    open_brace = target.end() - 1
    close_brace = _find_matching_brace(src, open_brace)

    func_body = src[open_brace + 1 : close_brace]
    span_start, span_end, op_var, rungs, fallback_body = _parse_dispatch_ladder(
        func_body, min_arms=min_arms
    )
    outer_declared = {rungs[0][1], rungs[0][2]}
    known: dict[str, int] = {}
    arms: dict[int, str] = {}
    for kv, kvar, eqvar, arm_body in rungs:
        known[kvar] = kv
        known[eqvar] = 1
        arms[kv] = _materialize_ladder_consts(arm_body, known, outer_declared)
        known[eqvar] = 0
    fallback_body = _materialize_ladder_consts(fallback_body, known, outer_declared)

    params = _parse_params(param_str)
    pc_param_name = params[2][1]
    is_pc_byte = ("pcByte" in pc_param_name) or (
        f"lean_byte_array_uget({params[1][1]}, {pc_param_name})" in func_body[: span_start + 300]
    )

    if mode in V6_MODES:
        unknown = sorted(set(arms.keys()) - KNOWN_V6_OPCODES)
        if unknown:
            raise ValueError(f"Pack64VM.c contains opcode(s) {unknown} unsupported by V6 decoder")
        switch_code, has_cold_255 = _build_switch_256(op_var, arms, fallback_body)
        fb_body, inlined_jps = _inline_shared_tail_jps(
            func_body[:span_start] + switch_code + func_body[span_end:]
        )
        fb_def = (
            'static __attribute__((section(".text.vm_cold"), noinline, cold)) '
            f"lean_object* p64_v6_fallback_loop({param_str}) {{{fb_body}}}\n"
        )
        engine_c = _emit_v6_engine_c(mode=mode, is_pc_byte=is_pc_byte)
        pnames = [p[1] for p in params]
        wrapper = (
            f"\n  return p64_v6_entry({pnames[0]}, {pnames[1]}, {pnames[2]}, "
            f"{pnames[3]}, {pnames[4]}, {pnames[5]});\n"
        )
        out_src = (
            src[: target.start()] + fb_def + engine_c
            + src[target.start() : open_brace + 1] + wrapper + src[close_brace:]
        )
        rmode = _resolve_v6_profile(mode)[0]
        return out_src, TransformStats(
            func_name=func_name, op_var=op_var, num_arms=len(arms),
            has_cold_255=has_cold_255, inlined_jps=inlined_jps,
            table_size=256, mode=rmode, is_pc_byte=is_pc_byte,
        )

    use_threaded = mode in ("256", "threaded256", "auto")
    if use_threaded:
        m_uget = re.search(
            rf"\b{re.escape(op_var)}\s*=\s*lean_byte_array_uget\(\s*"
            r"([A-Za-z_][A-Za-z0-9_]*)\s*,\s*([^;()]+)\s*\)\s*;",
            func_body[:span_start],
        )
        if not m_uget:
            raise ValueError(
                f"could not locate `{op_var} = lean_byte_array_uget(w, pc)` before dispatch ladder"
            )
        w_var, pc_expr = m_uget.group(1).strip(), m_uget.group(2).strip()
        switch_code, has_cold_255 = _build_threaded_256(op_var, w_var, pc_expr, arms, fallback_body)
        table_size = 256
    elif mode == "128":
        switch_code, has_cold_255 = _build_switch_128(op_var, arms, fallback_body)
        table_size = 128
    else:
        switch_code, has_cold_255 = _build_switch_256(op_var, arms, fallback_body)
        table_size = 256

    new_body = func_body[:span_start] + switch_code + func_body[span_end:]
    new_body, inlined_jps = _inline_shared_tail_jps(new_body)
    if use_threaded:
        new_body = re.sub(r"\bgoto\s+_start\s*;", "_P64_DISPATCH();", new_body)
        new_body += "\n#undef _P64_CASE\n#undef _P64_DEFAULT\n#undef _P64_BREAK\n#undef _P64_DISPATCH\n"

    out_src = src[: open_brace + 1] + new_body + src[close_brace:]
    return out_src, TransformStats(
        func_name=func_name, op_var=op_var, num_arms=len(arms),
        has_cold_255=has_cold_255, inlined_jps=inlined_jps,
        table_size=table_size, mode=mode, is_pc_byte=is_pc_byte,
    )


def load_pack64_leanc_args(root: Path, mode: str = "256") -> list[str]:
    """Read `moreLeancArgs` for `LeanQbePack64VM` from `lakefile.toml` (or V6 `-Os` defaults)."""
    if mode in V6_MODES:
        return list(V6_LEANC_ARGS)
    lf = root / "lakefile.toml"
    if lf.is_file():
        data = tomllib.loads(lf.read_text(encoding="utf-8"))
        for lib in data.get("lean_lib", []):
            if lib.get("name") == "LeanQbePack64VM":
                args = lib.get("moreLeancArgs")
                if isinstance(args, list) and args:
                    return [str(a) for a in args]
    return list(DEFAULT_LEANC_ARGS)


def find_lean_toolchain_dir(root: Path) -> Path:
    elan = shutil.which("elan")
    if elan:
        res = subprocess.run(
            [elan, "which", "lean"], cwd=str(root), capture_output=True, text=True, check=False
        )
        if res.returncode == 0 and res.stdout.strip():
            tc = Path(res.stdout.strip()).resolve().parent.parent
            if (tc / "include" / "lean" / "lean.h").is_file():
                return tc
    lean_bin = shutil.which("lean")
    if lean_bin:
        tc = Path(lean_bin).resolve().parent.parent
        if (tc / "include" / "lean" / "lean.h").is_file():
            return tc
    raise RuntimeError("could not locate Lean toolchain directory")


def atomic_write_text(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix=f".{path.name}.", dir=str(path.parent))
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            fh.write(text)
        os.replace(tmp_name, path)
    except BaseException:
        if os.path.exists(tmp_name):
            os.unlink(tmp_name)
        raise


def compile_pack64_vm_obj(
    opt_c_path: Path,
    out_obj_path: Path,
    root: Path,
    *,
    export_syms: bool = True,
    mode: str = "256",
    extra_flags: list[str] | None = None,
) -> None:
    """Compile `opt_c_path` to `out_obj_path` atomically with `LeanQbePack64VM` / V6 flags."""
    tc = find_lean_toolchain_dir(root)
    clang = tc / "bin" / "clang"
    if not clang.is_file():
        raise RuntimeError(f"missing toolchain clang at `{clang}`")
    inc_dir = tc / "include"
    leanc_args = load_pack64_leanc_args(root, mode=mode)
    env = dict(os.environ)
    env.pop("C_INCLUDE_PATH", None)

    out_obj_path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_obj = tempfile.mkstemp(prefix=f".{out_obj_path.name}.", suffix=".o", dir=str(out_obj_path.parent))
    os.close(fd)
    try:
        cmd = [
            str(clang), "-c", "-o", tmp_obj, str(opt_c_path),
            "-I", str(inc_dir), "-fdata-sections", "-ffunction-sections", "-fPIC",
            "--sysroot", str(tc), "-nostdinc", "-isystem", str(inc_dir / "clang"),
            *leanc_args, *(extra_flags or []),
        ]
        if export_syms:
            cmd.append("-DLEAN_EXPORTING")
        subprocess.run(cmd, check=True, env=env)
        os.replace(tmp_obj, out_obj_path)
    except BaseException:
        if os.path.exists(tmp_obj):
            os.unlink(tmp_obj)
        raise


def run_cli(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    ap.add_argument("input", nargs="?", default=None, help="Input Pack64VM.c path")
    ap.add_argument("-o", "--output", default=None, help="Output transformed C path")
    ap.add_argument("--in-place", action="store_true", help="Atomically rewrite input C file")
    ap.add_argument(
        "--build",
        action="store_true",
        help="Transform .lake/build/ir/.../Pack64VM.c -> Pack64VM.opt.c and compile .c.o.export",
    )
    ap.add_argument("--check", action="store_true", help="Validate transform without writing")
    ap.add_argument("--root", default=None, help="Repo root (default: parent of scripts/)")
    ap.add_argument("--min-arms", type=int, default=64, help="Minimum expected dispatch arms")
    ap.add_argument(
        "--mode",
        choices=ALL_MODES,
        default="256",
        help="Dispatch mode: 256/threaded256/switch256/128/auto or v6/v6-zen5/v6-arm64/v6-arm64-k8/v6-auto",
    )
    args = ap.parse_args(argv)

    root = Path(args.root).resolve() if args.root else Path(__file__).resolve().parent.parent
    default_c = root / ".lake/build/ir/LeanQbe/T/FastInterp/Pack64VM.c"
    in_path = Path(args.input).resolve() if args.input else default_c

    if not in_path.is_file():
        print(f"ERROR: missing input C file `{in_path}`", file=sys.stderr)
        return 1

    src = in_path.read_text(encoding="utf-8")
    try:
        out_src, stats = transform_pack64_c(src, min_arms=args.min_arms, mode=args.mode)
    except ValueError as exc:
        print(f"ERROR: opt_pack64_c failed on `{in_path}`: {exc}", file=sys.stderr)
        return 1

    if args.check:
        print(
            f"opt_pack64_c: check OK ({stats.func_name}; mode={stats.mode}, op_var={stats.op_var}, "
            f"arms={stats.num_arms}, table={stats.table_size}, pcByte={stats.is_pc_byte}, "
            f"cold_255={stats.has_cold_255}, inlined_jps={stats.inlined_jps})"
        )
        return 0

    if args.build:
        ir_dir = in_path.parent
        opt_c = Path(args.output).resolve() if args.output else (ir_dir / "Pack64VM.opt.c")
        atomic_write_text(opt_c, out_src)
        obj_export = ir_dir / "Pack64VM.c.o.export"
        compile_pack64_vm_obj(opt_c, obj_export, root, export_syms=True, mode=stats.mode)
        obj_noexport = ir_dir / "Pack64VM.c.o"
        if obj_noexport.is_file():
            compile_pack64_vm_obj(opt_c, obj_noexport, root, export_syms=False, mode=stats.mode)
        print(
            f"opt_pack64_c: built {obj_export.name} ({stats.func_name}; mode={stats.mode}, "
            f"arms={stats.num_arms}, table={stats.table_size}, pcByte={stats.is_pc_byte}, "
            f"cold_255={stats.has_cold_255}, inlined_jps={stats.inlined_jps})"
        )
        return 0

    if args.in_place:
        atomic_write_text(in_path, out_src)
    elif args.output:
        atomic_write_text(Path(args.output).resolve(), out_src)
    else:
        sys.stdout.write(out_src)
        return 0

    print(
        f"opt_pack64_c: OK ({stats.func_name}; mode={stats.mode}, arms={stats.num_arms}, "
        f"cold_255={stats.has_cold_255}, inlined_jps={stats.inlined_jps})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(run_cli())
