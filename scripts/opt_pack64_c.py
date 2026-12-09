#!/usr/bin/env python3
"""Pure-bytecode C-level pass for Lean-generated `Pack64VM.c` (threaded256 & V6 EBB/K=8).

Modes:
  - `256` / `threaded256` / `switch256` / `128` / `auto`: legacy dispatch-ladder -> switch/goto
    transform (100% backwards-compatible with `scripts/check_pack64_vm.py` and unit tests).
  - `v6`: x86-64 Zen 3/5 Op-Cache safe (`<= 23 KiB` `.text.vm_hot`, `0` spills) pure-bytecode
    direct-threaded EBB VM with `%r14` accumulator, zero-spill `h_call`/`h_ret`, branchless
    12-insn `CMOV`, local `cmp`-sinking, 2-pass decode-time leaf inlining (`<= 64` ops),
    bitwise/equality commutative canon, hot 64-bit bitops, and `.text.vm_cold` verified stdlib
    kernels (`MemKernel`, `LimbAddKernel`, `ScanKernel`, `Leb128Kernel`, `MemBitKernel`,
    `NatGcdKernel`) + BigNum 4x/1x cold matchers.
  - `v6-zen5`: Zen 5 `32 KiB` Op-Cache profile (`%r14` 1-reg accumulator + 0-store dead-intermediate
    chaining + static `h_ret{0,1,2}` + `runPackedSafe` fast entry + 16-way cloning).
  - `v6-arm64`: AArch64 `--no-clone` + LDP-pipelined payload word (`<= 32 KiB`, `0 bl`, `0 sp`).
  - `v6-arm64-v2`: AArch64 Neoverse-V2 `-O2` profile (LDP-pipelined payload word `pw` in `x23`,
    `__restrict__`, zero-`cset` `JS8`/`JBIT31`, full cloning, `<= 32 KiB`, 100% 16B-aligned, `0 bl`, `0 sp`).
  - `v6-arm64-k8`: legacy AArch64 `K=8` `preserve_none` 15-GPR pinning profile.
  - `v6-auto`: selects `v6-arm64-v2` on aarch64 and `v6-zen5` on x86-64.

100% pure-bytecode interpreter pass: ZERO JIT, ZERO native compilation, ZERO input-program
knowledge, ZERO Lean TCB changes.
"""

from __future__ import annotations

import argparse
import os
import platform
import re
import subprocess
import sys
import tempfile
import tomllib
from dataclasses import dataclass
from pathlib import Path
_scripts_dir = str(Path(__file__).resolve().parent)
if _scripts_dir not in sys.path:
    sys.path.insert(0, _scripts_dir)
from _common import find_lean_toolchain_dir
from _opt_pack64_v6_lower import _V6_MATCH_AND_LOWER_C
from _opt_pack64_v6_rt import (
    _V6_COMPILE_AND_ENTRY_C,
    _V6_KERNELS_AND_COLD_C,
    _V6_RAW_DECODE_AND_LIVE_C,
)
from _opt_pack64_v6_std_kernels import (
    _V6_STD_KERNEL_HANDLERS_C,
    _V6_STD_KERNEL_TYPES_AND_PARSE_C,
)

OPT_MARKER_128 = "/* opt_pack64_c: unified 128-way threaded switch */"
OPT_MARKER_256 = "/* opt_pack64_c: unified 256-way threaded switch */"
OPT_MARKER_THREADED_256 = "/* opt_pack64_c: unified 256-way direct-threaded dispatch */"
OPT_MARKER_V6 = "/* opt_pack64_c: V6 pure-bytecode direct-threaded EBB VM */"
OPT_MARKER = OPT_MARKER_THREADED_256

V6_MODES = ("v6", "v6-zen5", "v6-arm64", "v6-arm64-v2", "v6-arm64-k8", "v6-auto")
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

KNOWN_V6_OPCODES: frozenset[int] = frozenset(list(range(127)) + [128, 129, 130, 131, 132, 133, 134, 135, 255])

FUNC_DEF_RE = re.compile(
    r"LEAN_EXPORT\s+lean_object\*\s+"
    r"(lp_[A-Za-z0-9_]*runPackedLoop(?:___redArg)?)\s*\(([^;{}]*)\)\s*\{"
)
SAFE_FUNC_DEF_RE = re.compile(
    r"LEAN_EXPORT\s+lean_object\*\s+"
    r"(lp_[A-Za-z0-9_]*runPackedSafe___redArg)\s*\(([^;{}]*)\)\s*\{"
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
SWITCH_DISPATCH_RE = re.compile(
    r"(?:(?P<t>\w+)\s*=\s*(?P<f>\w*(?:packOpOfByte|PackOp_ofByte))\(\s*(?P<o>\w+)\s*\)\s*;\s*"
    r"switch\s*\(\s*(?P=t)\s*\)|switch\s*\(\s*(?:\(\s*uint(?:8|16)_t\s*\)\s*)?(?P<o2>\w+)\s*\))\s*\{"
)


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


def _skip_c_noncode(t: str, i: int) -> int:
    """Advance past C comments and quoted literals starting at `i`."""
    n = len(t)
    while i < n:
        if t.startswith("//", i): nl = t.find("\n", i + 2); i = n if nl < 0 else nl + 1
        elif t.startswith("/*", i):
            if (e := t.find("*/", i + 2)) < 0: raise ValueError("unterminated C block comment")
            i = e + 2
        elif t[i] in ('"', "'"):
            q, i = t[i], i + 1
            while i < n and t[i] != q: i += 2 if t[i] == "\\" else 1
            i = min(i + 1, n)
        else: break
    return i


def _find_matching_brace(text: str, open_idx: int) -> int:
    if open_idx >= len(text) or text[open_idx] != "{": raise ValueError(f"expected '{{' at index {open_idx}")
    depth, i, n = 0, open_idx, len(text)
    while i < n:
        if (j := _skip_c_noncode(text, i)) != i: i = j; continue
        depth += (text[i] == "{") - (text[i] == "}")
        if depth == 0: return i
        i += 1
    raise ValueError(f"unmatched '{{' starting at index {open_idx}")


def _extract_if_else_pair(body: str, open_then: int) -> tuple[str, str, int]:
    close_then = _find_matching_brace(body, open_then)
    then_inner = body[open_then + 1 : close_then]
    m_else = ELSE_OPEN_RE.match(body, close_then + 1)
    if not m_else: raise ValueError(f"expected `else {{` after `}}` at offset {close_then}")
    open_else = m_else.end() - 1
    close_else = _find_matching_brace(body, open_else)
    return then_inner, body[open_else + 1 : close_else], close_else + 1


def _parse_packop_tag_map(src: str, fn: str) -> dict[int, int]:
    """Map `PackOp` tag -> wire byte if `fn` is defined as a C ladder in `src`."""
    m = re.search(rf"\b{re.escape(fn)}\s*\([^;{{}}]*\)\s*\{{", src)
    if not m or not FIRST_RUNG_RE.search(fb := src[m.end() : _find_matching_brace(src, m.end() - 1)]): return {}
    _, _, _, arms, rem = _parse_dispatch_ladder(fb, 1)
    rr = re.compile(r"(?:=\s*([0-9]+)\s*;\s*return\s+\w+|\breturn\s+([0-9]+))\s*;")
    tm = {int(r.group(1) or r.group(2)): b for b, a in arms.items() if (r := rr.search(a))}
    if (fm := rr.search(rem)) and (dt := int(fm.group(1) or fm.group(2))) not in tm:
        miss = sorted(set(range(256)) - set(arms))
        if len(miss) == 1 or dt == 255: tm[dt] = miss[0] if len(miss) == 1 else 255
    return tm


def _parse_switch_dispatch(src: str, body: str, min_arms: int) -> tuple[int, int, str, dict[int, str], str]:
    """Parse `packOpOfByte` + `switch(tag)` or direct `switch(op)` opcode dispatch."""
    cands = sorted(SWITCH_DISPATCH_RE.finditer(body), key=lambda m: (not m.group("f"), m.start()))
    if not cands: raise ValueError("could not locate `lean_uint8_dec_eq` or `switch`")
    lbl_re, brk_re, err = re.compile(r"\b(?:case\s+([0-9]+)|default)\s*:"), re.compile(r"(?:(?<=;)|(?<=\})|^)\s*break\s*;\s*$"), None
    for ms in cands:
        op, fn, tv = ms.group("o") or ms.group("o2"), ms.group("f") or "", ms.group("t") or ""
        sc = _find_matching_brace(body, ms.end() - 1)
        sw, tm, i, hits = body[ms.end() : sc], (_parse_packop_tag_map(src, fn) if fn else {}), 0, []
        while i < len(sw):
            if (j := _skip_c_noncode(sw, i)) != i: i = j
            elif sw[i] == "{": i = _find_matching_brace(sw, i) + 1
            elif (ml := lbl_re.match(sw, i)): hits.append((ml.start(), ml.end(), ml.group(1))); i = ml.end()
            else: i += 1
        arms, fb, lbls = {}, "", []
        for k, (_, he, t) in enumerate(hits):
            lbls.append(t)
            seg = sw[he : hits[k + 1][0] if k + 1 < len(hits) else len(sw)].strip()
            if not seg: continue
            if (s0 := seg.find("{", _skip_c_noncode(seg, 0))) >= 0 and not seg[_skip_c_noncode(seg, 0):s0].strip():
                seg = seg[s0 + 1 : _find_matching_brace(seg, s0)]
            arm = brk_re.sub("", seg).strip()
            for x in lbls:
                if x is None: fb = arm
                elif (kv := tm.get(int(x), int(x))) in arms: raise ValueError(f"duplicate opcode {kv}")
                else: arms[kv] = f"{tv} = {x};\n{arm}" if tv and re.search(rf"\b{re.escape(tv)}\b", arm) else arm
            lbls = []
        if len(arms) >= min_arms: return ms.start(), sc + 1, op, arms, fb
        err = ValueError(f"dispatch switch has only {len(arms)} arms (< required {min_arms})")
    raise err  # type: ignore[misc]


def _parse_dispatch_ladder(
    body: str, min_arms: int, src: str = ""
) -> tuple[int, int, str, dict[int, str], str]:
    m0 = FIRST_RUNG_RE.search(body)
    if not m0:
        return _parse_switch_dispatch(src, body, min_arms)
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
    outer_declared = {rungs[0][1], rungs[0][2]}
    known: dict[str, int] = {}
    arms: dict[int, str] = {}
    for kv, kvar, eqvar, arm_body in rungs:
        known[kvar], known[eqvar] = kv, 1
        arms[kv] = _materialize_ladder_consts(arm_body, known, outer_declared)
        known[eqvar] = 0
    return span_start, span_end, op_var, arms, _materialize_ladder_consts(fallback_body, known, outer_declared)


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
        if re.search(r"\breturn\b|^[A-Za-z_][A-Za-z0-9_]*:\s*(?:\{|$)", inner, re.M):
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
        f"#define _P64_DISPATCH() do {{ {op_var} = lean_byte_array_uget({w_var}, {pc_expr}); "
        f"goto *_p64_jt[(uint8_t)({op_var})]; }} while (0)",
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
    "JUGT_RI64": (16, True,  False),
    "JULT_RI64": (16, True,  False),
    "J_RANGE8":  (8,  True,  False),
    "J_WS8":     (8,  True,  False),
}

_V6_PSEUDO_PRIMS: dict[str, tuple[int, bool, bool]] = {
    **_V6_PRIMS,
    "JS8_GE0":   (8,  True,  False),
    "JS8_GT0":   (8,  True,  False),
    "JBIT31_T":  (12, True,  False),
    "JBIT31_F":  (12, True,  False),
}

# Compact rule specification: "K0|role:K1|..." (Wave-5 surgical 1-for-1 swap).
_V6_RULE_STRS: tuple[str, ...] = (
    # 1. Hot 0-STLF Load + Branch
    "LD1|a:JEQ_RI8", "LD1S|a:JEQ_RI8", "LD1|a:JS8", "LD1S|a:JS8", "LD1|a:JTST8",
    "LD4|a:JEQ_RI8", "LD4S|a:JEQ_RI8", "LD4|a:JEQ_RI32", "LD4S|a:JEQ_RI32",
    "LD4|a:JLT_RR", "LD4S|a:JLT_RR", "LD4|a:JEQ_RR", "LD4|a:JTST8", "LD4|a:JTST32",
    "LD4S|a:JTST8", "LD8|a:JEQ_RI8", "LD8|a:JLT_RR", "LD8S|a:JLT_RR", "LD8|a:JEQ_RR",
    "LD8S|a:JEQ_RR", "LD4|JLT_RR",
    # 2. EBB Branch-Crossing Pairs
    "JEQ_RI8|ADD64I", "JEQ_RI8|ADD32I", "JEQ_RI8|MOVI32", "JEQ_RI8|LD4", "JEQ_RI8|LD8",
    "JEQ_RI8|SHRAND", "JEQ_RI8|LEA64", "JEQ_RI8|ST4", "JEQ_RI8|JEQ_RI8",
    "JEQ_RI8|JLT_RR", "JEQ_RI8|JTST8", "JLT_RR|LD4", "JLT_RR|LD8", "JLT_RR|ST4", "JLT_RR|ADD64I",
    "JLT_RR|ADD32I", "JLT_RR|LEA64", "JLT_RR|MOVI32", "JLT_RR|SHRAND", "JLT_RR|INCJLT",
    "JLT_RR|JLT_RR", "JEQ_RI32|LD4", "JEQ_RI32|ST4", "JEQ_RI32|ADD64I",
    "JLT_RI32|JLT_RI32", "JLT_RI32|ADD64I", "JTST32|LD4", "JTST8|ADD64I", "JS8|ADD64I",
    "JEQ_RR|LD4", "JEQ_RR|ADD64I", "JEQ_RR|LD1", "JLT_RI8|ADD64I", "JLT_RI8|JMP",
    # 3. 0-STLF ALU/LEA + Branch
    "ADD64I|a:JLT_RR", "ADD64I|a:JEQ_RR", "ADD64I|a:JEQ_RI8", "ADD64I|a:JLT_RI8",
    "ADD64I|JLT_RR", "ADD64I|JEQ_RI8", "ADD64I|JS64", "ADD32I|a:JLT_RR", "ADD32I|a:JEQ_RI8",
    "ADD32I|a:JLT_RI8", "LEA64|a:JLT_RR", "LEA64|a:JEQ_RI8", "LEA32|a:JLT_RR",
    "SHRAND|a:JLT_RR", "SHRAND|a:JEQ_RI8", "SHRAND|JTST32", "BITR|a:JEQ_RI8", "SUB32|a:JLT_RR",
    # 4. 0-STLF Chained ALU/Addr/Load/Store
    "ADD32I|c:LD4", "ADD32I|c:LD4S", "LEA32|c:LD4",
    "LEA64|b:LD4", "LEA64|c:LD4", "LEA64|b:LD8", "LEA64|b:ST8", "SHRAND|c:LD4", "SHRAND|c:LD4S",
    "SHRAND|c:LD1S", "ADD32I|c:LEA64", "LEA32|c:LEA64", "SHRAND|c:LEA64",
    "LD4|b:SHRAND", "LD4S|b:SHRAND", "LD4|b:SHRXOR", "LD4|b:ADD32I", "LD4|b:ADD64I",
    "LD4|c:LEA64", "LD4|b:BITR", "LD4|v:ST4", "LD8|b:SHRAND", "LD8|v:ST8",
    "ADD32I|v:ST4", "SHROR|v:ST4", "BITR|v:ST4", "SHRXOR|c:ST1", "SHRXOR|c:ST1I",
    "MULI32|b:ADD32I", "MULI32|c:LEA64", "BITR|b:BITR", "SHRAND|b:BITR", "SHRAND|b:SHROR",
    "SHRAND|b:XOR_RR", "SHRAND|b:XOR_RR|b:AND_RR",
    "SELECT|SELECT", "CMP_RR|b:SELECT", "CMP_RI8|b:SELECT",
    # 5. Parallel Independent Pairs
    "LD4|LD4", "LD4|LD4S", "LD4S|LD4", "LD4S|LD4S", "LD8|LD8",
    "ST4|ST4", "ST4|ST4S", "ST4|ST4I", "ST4I|ST4", "ST8|ST8", "ST1I|ST1I",
    "ST4|LD4", "ST4|ADD64I", "ST4|ADD32I", "ST4|JLT_RR",
    "ST4|INCJLT", "ST8|INCJLT", "ADD64I|ADD64I", "ADD32I|ADD32I",
    "ADD64I|LEA64", "LEA64|ADD64I", "ADD64I|ST8", "ADD64I|LD8D", "ADD64I|SHRAND",
    "LEA64|LEA64", "LEA64|LEA32", "LEA32|LEA32", "LD4|ADD64I", "LD4|ADD32I",
    "LD4S|ADD64I", "LD4S|LEA64", "SHRAND|SHRAND", "SHRAND|ST4", "SHRAND|ADD64I",
    "MOVI32|MOVI32", "ADD64I|MOVI32", "ADD32I|INCJLT", "LEA32|SHRAND",
    # 6. Op + JMP
    "ADD64I|JMP", "ADD32I|JMP", "MOVI32|JMP", "ST4|JMP", "ST8|JMP",
    # 7. High-Impact 0-STLF Triples (BB + EBB Superblock)
    "LD1S|a:JEQ_RI8|MOVI32", "LD1|a:JEQ_RI8|LD4", "LD1|a:JEQ_RI8|ADD64I",
    "LD4|a:JEQ_RI8|ADD64I", "LD4S|a:JEQ_RI32|LD4",
    "LD4|a:JTST32|ADD64I", "LD4S|a:JEQ_RI32|ADD64I", "JEQ_RI8|JEQ_RI8|ADD64I",
    "LD4|a:JLT_RR|ADD64I", "JLT_RR|ST4|JMP",
    "JEQ_RI8|ADD64I|JMP", "JEQ_RI8|ADD32I|JMP", "JEQ_RI8|MOVI32|JMP",
    "JLT_RR|LD4|a:JLT_RR", "JLT_RR|LD4|a:JEQ_RI8",
    "LD1|a:JS8|ADD64I", "LEA64|b:LD4|a:JEQ_RI8", "LEA64|b:LD4|a:JLT_RR",
    "LD4|c:LD1|a:JEQ_RI8", "LD4|LD1|a:JS8", "LD4|LD4|LD4",
    "LD4|b:SHRAND|a:JLT_RR", "LD4|b:SHRAND|c:LD4", "LD8|b:SHRAND|a:JLT_RR",
    "LD4|b:ADD32I|v:ST4", "ST4|ST4|ST4", "ST4|ST4|ADD64I",
    "ST4|ADD64I|a:JLT_RR", "ST4|ADD32I|JMP", "ST8|ADD32I|JMP", "ST8|JEQ_RI8|ADD64I",
    "LD4|b:CMP_RR|b:BITR", "LD4|c:LEA32|a:JEQ_RR",
    "ST1I|SHRXOR|c:ST1I", "LD8|LD8|LD8",
    "ADD64I|ADD64I|JMP", "MULI32|ADD32I|c:LEA64",
    # 8. High-Impact 0-STLF Quads
    "ST4|ST4|ST4|ST4", "ADD64I|SHRAND|c:LD1S|a:JEQ_RI8",
    "BITR|b:BITR|LD1S|a:JS8", "ST4|ST4|ADD64I|JLT_RR",
    "LEA64|c:LD4|LD1|a:JS8", "LEA64|c:LD4|JLT_RR|INCJLT",
    "LD1|a:JEQ_RI8|LD1|a:JEQ_RI8", "LEA32|c:LD4S|ADD32I|c:LD4S",
)

# 0-Store dead-intermediate 2-op rules: (rule_str, other_read_role_in_u1_or_None)
_V6_NOSTORE_2OP: tuple[tuple[str, str | None], ...] = (
    ("LD1|a:JS8", None),
    ("LD4|a:JLT_RR", "b"),
    ("LD4|a:JEQ_RI8", None),
    ("LD4|a:JTST32", None),
    ("LEA64|b:LD4", "c"),
    ("LEA64|c:LD4", "b"),
    ("LD4|b:SHRAND", None),
    ("SHRAND|c:LD4", "b"),
)

# Zero-CSET specialized branch rules: (pseudo_rule_str, base_rule_str, has_ns0, spec_tag)
# spec_tag: 1=JS8_GE0(fl==3), 2=JS8_GT0(fl==0), 3=JBIT31_T(0x80000000,inv==0), 4=JBIT31_F(0x80000000,inv==1)
_V6_SPEC_BR_RULES: tuple[tuple[str, str, bool, int], ...] = (
    ("LD1|a:JS8_GE0", "LD1|a:JS8", True, 1),
    ("LD1|a:JS8_GT0", "LD1|a:JS8", True, 2),
    ("LD4|a:JBIT31_T", "LD4|a:JTST32", True, 3),
    ("LD1|a:JS8_GE0|ADD64I", "LD1|a:JS8|ADD64I", False, 1),
    ("LD4|a:JBIT31_T|ADD64I", "LD4|a:JTST32|ADD64I", False, 3),
    ("LEA64|c:LD4|LD1|a:JS8_GE0", "LEA64|c:LD4|LD1|a:JS8", False, 1),
)

_V6_ACC1_CONSUMERS: tuple[tuple[str, str], ...] = (
    ("JEQ_RR", "a"), ("JEQ_RI8", "a"), ("JEQ_RI32", "a"),
    ("JLT_RI8", "a"), ("JTST8", "a"), ("JS8", "a"), ("LD4", "b"), ("LD4", "c"),
    ("LD1", "c"), ("ADD64I", "b"), ("ADD32I", "b"), ("LEA64", "b"),
    ("LEA64", "c"), ("SHRAND", "b"), ("ST4", "v"), ("ST8", "v"),
    ("JULT_RR", "a"), ("JUGE_RR", "a"), ("JNE_RI8", "a"), ("JNE_RI32", "a"),
    ("LD4D", "b"), ("LD8D", "b"), ("LD1D", "b"),
    ("JUGT_RI64", "a"), ("JULT_RI64", "a"),
)
_V6_ACC_R2_TILES: tuple[tuple[str, str], ...] = (
    ("LD4|a:JEQ_RI8", "b"),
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
    ("h_u_LD4__a_JTST32", 4, 1), ("h_u_LD8S__a_JEQ_RR", 4, 1),
    ("h_u_LEA64", 8, 2), ("h_u_ADD64I", 8, 2), ("h_u_SHRAND", 8, 2),
    ("h_u_MOVI32", 8, 2), ("h_u_LD8D", 4, 2), ("h_u_LD8", 4, 2),
)
_V6_CLONE_SPEC_ARM64_V2: tuple[tuple[str, int, int], ...] = (
    ("h_u_JULT_RR", 4, 1), ("h_u_JUGE_RR", 4, 1), ("h_u_JEQ_RI8", 4, 1),
    ("h_u_JNE_RI8", 4, 1), ("h_u_JEQ_RI32", 4, 1), ("h_u_JNE_RI32", 4, 1),
    ("h_u_LD4__a_JTST32", 2, 1), ("h_u_LD8S__a_JEQ_RR", 2, 1),
    ("h_u_LEA64", 8, 2), ("h_u_ADD64I", 8, 2), ("h_u_SHRAND", 8, 2),
    ("h_u_MOVI32", 8, 2), ("h_u_LD8D", 4, 2), ("h_u_LD8", 4, 2),
    ("h_u_LD4", 4, 2), ("h_u_LD4D", 4, 2), ("h_u_INCJLT", 4, 1), ("h_u_ST4", 4, 2),
)
_V6_CLONE_SPEC_ZEN5: tuple[tuple[str, int, int], ...] = (
    ("h_u_JULT_RR", 8, 1), ("h_u_JUGE_RR", 8, 1), ("h_u_JEQ_RI8", 8, 1),
    ("h_u_JNE_RI8", 8, 1), ("h_u_JEQ_RI32", 8, 1), ("h_u_JNE_RI32", 8, 1),
    ("h_u_LD4__a_JTST32", 4, 1), ("h_u_LD8S__a_JEQ_RR", 4, 1),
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
    tot = sum(_V6_PSEUDO_PRIMS[k][0] for k, _ in rule)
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
    is_first: bool = False,
    omit_store: bool = False,
) -> str:
    ov_decl = f"uint64_t {out_var} = " if out_var else "uint64_t _v = "
    ov = out_var or "_v"

    def rd(role: str, slot_expr: str) -> str:
        if chain_role == role and in_var:
            return in_var
        if chain_role2 == role and in_var2:
            return in_var2
        return slot_expr

    rb, rc = rd("b", "slots[P_B(1)]"), rd("c", "slots[P_B(2)]")
    ra, rv = rd("a", "slots[P_B(0)]"), rd("v", "slots[P_B(0)]")
    ft = f" else {next_macro}();" if is_last else ""
    wt = f" {wt_vs} = {ov};" if wt_vs else ""
    acc = f" r0 = {ov};" if set_acc == 1 else (f" r1 = r0; r0 = {ov};" if set_acc == 2 else "")
    dst_slot = f"slots[{wt_slot}]" if wt_slot is not None else "slots[P_B(0)]"
    st_out = f"{wt}{acc}".lstrip() if omit_store else f"{dst_slot} = {ov};{wt}{acc}"
    i4 = "P_INIT4_0" if is_first else "P_INIT4"
    i8 = "P_INIT8_0" if is_first else "P_INIT8"
    i12 = "P_INIT12_0" if is_first else "P_INIT12"
    i16 = "P_INIT16_0" if is_first else "P_INIT16"

    if kind == "J_RANGE8":
        return f"{{ {i8}({p_expr}); if ((uint32_t)(({ra} - (uint64_t)P_B(1)) < (uint64_t)P_B(2)) ^ P_B(3)) {{ JUMP_REL(P_I32_4()); }}{ft} }}"
    if kind == "J_WS8":
        return f"{{ {i8}({p_expr}); uint64_t _x = {ra}; uint8_t _f = P_B(3); if ((uint32_t)((_x == (uint64_t)P_B(1)) | ((_x - (uint64_t)P_B(2)) < (uint64_t)(_f >> 1))) ^ (_f & 1U)) {{ JUMP_REL(P_I32_4()); }}{ft} }}"
    if kind == "JS8_GE0":
        return f"{{ {i8}({p_expr}); if (!({ra} & 0x80ULL)) {{ JUMP_REL(P_I32_4()); }}{ft} }}"
    if kind == "JS8_GT0":
        return f"{{ {i8}({p_expr}); if ((int8_t)(uint8_t){ra} > 0) {{ JUMP_REL(P_I32_4()); }}{ft} }}"
    if kind == "JBIT31_T":
        return f"{{ {i8}({p_expr}); if ({ra} & 0x80000000ULL) {{ JUMP_REL(P_I32_4()); }}{ft} }}"
    if kind == "JBIT31_F":
        return f"{{ {i8}({p_expr}); if (!({ra} & 0x80000000ULL)) {{ JUMP_REL(P_I32_4()); }}{ft} }}"
    if kind == "ADD64I":
        return f"{{ {i8}({p_expr}); {ov_decl}{rb} + P_I32_4(); {st_out} }}"
    if kind == "ADD32I":
        return f"{{ {i8}({p_expr}); {ov_decl}(uint32_t)({rb} + P_U32_4()); {st_out} }}"
    if kind == "MOVI32":
        return f"{{ {i8}({p_expr}); {ov_decl}(uint64_t)P_U32_4(); {st_out} }}"
    if kind == "LEA64":
        return f"{{ {i8}({p_expr}); {ov_decl}{rb} + ({rc} << P_B(3)) + P_I32_4(); {st_out} }}"
    if kind == "LEA32":
        return f"{{ {i8}({p_expr}); {ov_decl}(uint32_t)({rb} + ({rc} << P_B(3)) + P_U32_4()); {st_out} }}"
    if kind == "SHRAND":
        return f"{{ {i8}({p_expr}); uint64_t _m = (uint64_t)P_U32_4() | ((uint64_t)(int64_t)P_I8(3) << 32); {ov_decl}({rb} >> P_B(2)) & _m; {st_out} }}"
    if kind == "SHRXOR":
        return f"{{ {i8}({p_expr}); {ov_decl}({rb} >> P_B(2)) ^ (uint64_t)P_U32_4(); {st_out} }}"
    if kind == "SHROR":
        return f"{{ {i8}({p_expr}); {ov_decl}({rb} >> P_B(2)) | (uint64_t)P_U32_4(); {st_out} }}"
    if kind == "BITR":
        return f"{{ {i4}({p_expr}); uint64_t _x = {rb}, _y = {rc}; uint8_t _t = P_B(3); uint64_t _ma = -(uint64_t)(_t & 1), _mx = -(uint64_t)((_t >> 1) & 1); {ov_decl}((_x & _y) & _ma) | ((_x ^ _y) & _mx); {st_out} }}"
    if kind == "AND_RR":
        return f"{{ {i4}({p_expr}); {ov_decl}{rb} & {rc}; {st_out} }}"
    if kind == "OR_RR":
        return f"{{ {i4}({p_expr}); {ov_decl}{rb} | {rc}; {st_out} }}"
    if kind == "XOR_RR":
        return f"{{ {i4}({p_expr}); {ov_decl}{rb} ^ {rc}; {st_out} }}"
    if kind == "SUB32":
        return f"{{ {i4}({p_expr}); {ov_decl}(uint32_t)({rb} - {rc}); {st_out} }}"
    if kind == "SUB64":
        return f"{{ {i4}({p_expr}); {ov_decl}{rb} - {rc}; {st_out} }}"
    if kind == "MULI32":
        return f"{{ {i8}({p_expr}); {ov_decl}(uint32_t)({rb} * (uint64_t)P_U32_4()); {st_out} }}"
    if kind == "LD4":
        return f"{{ {i8}({p_expr}); {ov_decl}rd32(mem + (uint64_t)({rb} + ({rc} << 2) + P_I32_4())); {st_out} }}"
    if kind == "LD4D":
        return f"{{ {i8}({p_expr}); {ov_decl}rd32(mem + (uint64_t)({rb} + P_I32_4())); {st_out} }}"
    if kind == "LD4S":
        return f"{{ {i8}({p_expr}); uint64_t _t0 = {rc} << 2; slots[P_B(5)] = _t0; uint64_t _ad = (uint64_t)({rb} + _t0 + P_I16_6()); slots[P_B(4)] = _ad; {ov_decl}rd32(mem + _ad); {st_out} }}"
    if kind == "LD8":
        return f"{{ {i8}({p_expr}); {ov_decl}rd64(mem + (uint64_t)({rb} + ({rc} << 3) + P_I32_4())); {st_out} }}"
    if kind == "LD8D":
        return f"{{ {i8}({p_expr}); {ov_decl}rd64(mem + (uint64_t)({rb} + P_I32_4())); {st_out} }}"
    if kind == "LD8S":
        return f"{{ {i8}({p_expr}); uint64_t _t0 = {rc} << 3; slots[P_B(5)] = _t0; uint64_t _ad = (uint64_t)({rb} + _t0 + P_I16_6()); slots[P_B(4)] = _ad; {ov_decl}rd64(mem + _ad); {st_out} }}"
    if kind == "LD1":
        return f"{{ {i8}({p_expr}); {ov_decl}mem[(uint64_t)({rb} + {rc} + P_I32_4())]; {st_out} }}"
    if kind == "LD1D":
        return f"{{ {i8}({p_expr}); {ov_decl}mem[(uint64_t)({rb} + P_I32_4())]; {st_out} }}"
    if kind == "LD1S":
        return f"{{ {i8}({p_expr}); uint64_t _ad = (uint64_t)({rb} + {rc} + P_I16_6()); slots[P_B(4)] = _ad; {ov_decl}mem[_ad]; {st_out} }}"
    if kind == "ST4":
        return f"{{ {i8}({p_expr}); wr32(mem + (uint64_t)({rb} + ({rc} << 2) + P_I32_4()), (uint32_t){rv}); }}"
    if kind == "ST4S":
        return f"{{ {i8}({p_expr}); uint64_t _t0 = {rc} << 2; slots[P_B(5)] = _t0; uint64_t _ad = (uint64_t)({rb} + _t0 + P_I16_6()); slots[P_B(4)] = _ad; wr32(mem + _ad, (uint32_t){rv}); }}"
    if kind == "ST4I":
        return f"{{ {i8}({p_expr}); uint32_t _im = P_U32_4(); uint64_t _ad = (uint64_t)(slots[P_B(0)] + (slots[P_B(1)] << P_B(2))); slots[P_B(3)] = _im; wr32(mem + _ad, _im); }}"
    if kind == "ST1":
        return f"{{ {i8}({p_expr}); mem[(uint64_t)({rb} + {rc} + P_I32_4())] = (uint8_t){rv}; }}"
    if kind == "ST1I":
        return f"{{ {i8}({p_expr}); mem[(uint64_t)({rb} + {rc} + P_I32_4())] = P_B(0); }}"
    if kind == "ST8":
        return f"{{ {i8}({p_expr}); wr64(mem + (uint64_t)({rb} + ({rc} << 3) + P_I32_4()), {rv}); }}"
    if kind == "SELECT":
        return f"{{ {i4}({p_expr}); {ov_decl}{rb} ? slots[P_B(2)] : slots[P_B(3)]; {st_out} }}"
    if kind == "CMOV_EQ":
        return f"{{ {i8}({p_expr}); {ov_decl}({rb} == {rc}) ? slots[P_B(3)] : slots[P_B(4)]; {st_out} }}"
    if kind == "CMOV_LT":
        return f"{{ {i8}({p_expr}); {ov_decl}({rb} < {rc}) ? slots[P_B(3)] : slots[P_B(4)]; {st_out} }}"
    if kind == "CMOV_EQI8":
        return f"{{ {i8}({p_expr}); {ov_decl}({rb} == (uint64_t)P_B(2)) ? slots[P_B(3)] : slots[P_B(4)]; {st_out} }}"
    if kind == "CMOV_LTI8":
        return f"{{ {i8}({p_expr}); {ov_decl}({rb} < (uint64_t)P_B(2)) ? slots[P_B(3)] : slots[P_B(4)]; {st_out} }}"
    if kind in ("CMP_RR", "CMP_RI8"):
        rhs = rc if kind == "CMP_RR" else "(uint64_t)P_B(2)"
        return (
            f"{{ {i4}({p_expr}); uint64_t _a = {rb}, _b = {rhs}; uint8_t _op = P_B(3); uint32_t _c;"
            f" if (_op < 2) _c = (uint32_t)(_a == _b) ^ _op;"
            f" else {{ uint64_t _x = (_op==3||_op==4)?_b:_a, _y = (_op==3||_op==4)?_a:_b; _c = (uint32_t)(_x < _y) ^ (_op==3||_op==5); }}"
            f" {ov_decl}(uint64_t)_c; {st_out} }}"
        )
    if kind == "JLT_RR":
        return f"{{ {i8}({p_expr}); if ((uint32_t)({ra} < {rb}) ^ P_B(2)) {{ JUMP_REL(P_I32_4()); }}{ft} }}"
    if kind == "JULT_RR":
        return f"{{ {i8}({p_expr}); if ({ra} < {rb}) {{ JUMP_REL(P_I32_4()); }}{ft} }}"
    if kind == "JUGE_RR":
        return f"{{ {i8}({p_expr}); if ({ra} >= {rb}) {{ JUMP_REL(P_I32_4()); }}{ft} }}"
    if kind == "JEQ_RR":
        return f"{{ {i8}({p_expr}); if ((uint32_t)({ra} == {rb}) ^ P_B(2)) {{ JUMP_REL(P_I32_4()); }}{ft} }}"
    if kind == "JEQ_RI8":
        return f"{{ {i8}({p_expr}); if ((uint32_t)({ra} == (uint64_t)P_B(2)) ^ P_B(1)) {{ JUMP_REL(P_I32_4()); }}{ft} }}"
    if kind == "JNE_RI8":
        return f"{{ {i8}({p_expr}); if ({ra} != (uint64_t)P_B(2)) {{ JUMP_REL(P_I32_4()); }}{ft} }}"
    if kind == "JLT_RI8":
        return f"{{ {i8}({p_expr}); uint64_t _aa = {ra}, _bb = (uint64_t)P_B(2); uint32_t _lt = P_B(3) ? (_bb < _aa) : (_aa < _bb); if (_lt ^ P_B(1)) {{ JUMP_REL(P_I32_4()); }}{ft} }}"
    if kind == "JEQ_RI32":
        return f"{{ {i12}({p_expr}); if ((uint32_t)({ra} == (uint64_t)P_U32_8()) ^ P_B(1)) {{ JUMP_REL(P_I32_4()); }}{ft} }}"
    if kind == "JNE_RI32":
        return f"{{ {i12}({p_expr}); if ({ra} != (uint64_t)P_U32_8()) {{ JUMP_REL(P_I32_4()); }}{ft} }}"
    if kind == "JLT_RI32":
        return f"{{ {i12}({p_expr}); uint64_t _aa = {ra}, _bb = (uint64_t)P_U32_8(); uint32_t _lt = P_B(2) ? (_bb < _aa) : (_aa < _bb); if (_lt ^ P_B(1)) {{ JUMP_REL(P_I32_4()); }}{ft} }}"
    if kind == "JTST8":
        return f"{{ {i8}({p_expr}); if ((uint32_t)(({ra} & (uint64_t)P_B(2)) != 0) ^ P_B(1)) {{ JUMP_REL(P_I32_4()); }}{ft} }}"
    if kind == "JTST32":
        return f"{{ {i12}({p_expr}); if ((uint32_t)(({ra} & (uint64_t)P_U32_8()) != 0) ^ P_B(1)) {{ JUMP_REL(P_I32_4()); }}{ft} }}"
    if kind == "JS8":
        return f"{{ {i8}({p_expr}); uint8_t _vv = (uint8_t){ra}; uint8_t _fl = P_B(1); uint32_t _c = (_fl & 2) ? ((_vv >> 7) & 1U) : ((uint32_t)((uint8_t)(_vv - 1) < 0x7fU)); if (_c ^ (_fl & 1U)) {{ JUMP_REL(P_I32_4()); }}{ft} }}"
    if kind == "JS64":
        return f"{{ {i8}({p_expr}); uint64_t _vv = {ra}; uint8_t _fl = P_B(1); uint32_t _c = (_fl & 2) ? (uint32_t)(_vv >> 63) : (uint32_t)((_vv - 1ULL) < 0x7fffffffffffffffULL); if (_c ^ (_fl & 1U)) {{ JUMP_REL(P_I32_4()); }}{ft} }}"
    if kind == "JUGT_RI64":
        return f"{{ {i16}({p_expr}); if ({ra} > P_U64_8()) {{ JUMP_REL(P_I32_4()); }}{ft} }}"
    if kind == "JULT_RI64":
        return f"{{ {i16}({p_expr}); if ({ra} < P_U64_8()) {{ JUMP_REL(P_I32_4()); }}{ft} }}"
    if kind == "INCJLT":
        src_i = in_var if (chain_role == "a" and in_var) else "slots[P_B(0)]"
        return f"{{ {i8}({p_expr}); uint64_t _v = {src_i} + 1; if (P_B(2)) _v = (uint32_t)_v; {dst_slot} = _v;{wt} if (_v < slots[P_B(1)]) {{ JUMP_REL(P_I32_4()); }}{ft} }}"
    if kind == "JMP":
        return f"{{ {i4}({p_expr}); JUMP_REL(P_I32_0()); }}"
    raise ValueError(kind)


def _resolve_v6_profile(mode: str) -> tuple[str, int, int, bool, bool, bool]:
    """Return `(resolved_mode, acc_mode, inline_max, do_clone, zen5_clone, arm64_k8)`."""
    if mode == "v6-auto":
        mach = platform.machine().lower()
        mode = "v6-arm64-v2" if mach in ("aarch64", "arm64") else "v6-zen5"
    if mode == "v6":
        return mode, 1, 96, True, False, False
    if mode == "v6-zen5":
        return mode, 1, 96, True, True, False
    if mode == "v6-arm64-v2":
        return mode, 1, 96, True, False, False
    if mode == "v6-arm64":
        return mode, 1, 96, False, False, False
    if mode == "v6-arm64-k8":
        return mode, 0, 96, False, False, True
    raise ValueError(f"unknown V6 profile `{mode}`")


_V6_BIGNUM_COLD_C = r"""
/* Verified opcode 128 (`LimbKernelDesc`) & 129 (`NatDivKernel`) + BigNum 4x/1x cold kernels */
H_COLD static lean_object* h_limb_desc_loop(H_ARGS) {
    const uint8_t *pb = (const uint8_t *)pc + 8;
    uint64_t idx = slots[pb[0]], lim = slots[pb[1]], obase = slots[pb[2]], carry = slots[pb[3]] != 0;
    uint8_t fl = pb[4], is_sub = fl & 1, is_rot = (fl >> 1) & 1, kA = (fl >> 2) & 3, kB = (fl >> 4) & 3;
    uint64_t pA = kA ? slots[pb[5]] : 0, lA = (kA == 2) ? slots[pb[6]] : 0;
    uint64_t pB = kB ? slots[pb[7]] : 0, lB = (kB == 2) ? slots[pb[8]] : 0;
    if (is_rot || idx < lim) {
        do {
            uint64_t va = (kA == 0) ? 0 : ((kA == 1 || idx < lA) ? rd64(mem + (uint64_t)(pA + (idx << 3))) : 0);
            uint64_t vb = (kB == 0) ? 0 : ((kB == 1 || idx < lB) ? rd64(mem + (uint64_t)(pB + (idx << 3))) : 0);
            if (!is_sub) {
                uint64_t s1 = va + vb, s2 = s1 + carry;
                carry = (s1 < va) | (s2 < s1); wr64(mem + (uint64_t)(obase + (idx << 3)), s2);
            } else {
                uint64_t bout = (va < vb) | ((va == vb) & carry);
                wr64(mem + (uint64_t)(obase + (idx << 3)), va - vb - carry); carry = bout;
            }
            idx++;
        } while (idx < lim);
        slots[pb[0]] = idx; slots[pb[3]] = carry;
    }
    JUMP_REL(p_i32(pb + 12));
}

H_COLD static lean_object* h_nat_divmod(H_ARGS) {
    if (ctx->cur_ret_count != 0) NEXT1();
    uint64_t a = slots[0], na = slots[1], b = slots[2], nb = slots[3], q = slots[4], r = slots[5], sz = ctx->mem_len;
    uint64_t aB = na << 3, bB = nb << 3;
    int ok = (na >= 4 && na < 0x10000000ULL && nb >= 2 && nb < 0x10000000ULL &&
              a <= sz && aB <= sz - a && b <= sz && bB <= sz - b && q <= sz && aB <= sz - q && r <= sz && bB <= sz - r &&
              (q + aB <= a || a + aB <= q) && (q + aB <= b || b + bB <= q) &&
              (r + bB <= a || a + aB <= r) && (r + bB <= b || b + bB <= r) &&
              (q + aB <= r || r + bB <= q) && (a + aB <= b || b + bB <= a) &&
              rd64(mem + (uint64_t)(b + ((nb - 1) << 3))) != 0);
    if (!ok) NEXT1();
    memset(mem + q, 0, (size_t)aB); memset(mem + r, 0, (size_t)bB);
    for (uint64_t w = na; w > 0; w--) {
        uint64_t aw = rd64(mem + (uint64_t)(a + ((w - 1) << 3))), qw = 0;
        for (int bit = 63; bit >= 0; bit--) {
            uint64_t c = (aw >> bit) & 1ULL;
            for (uint64_t i = 0; i < nb; i++) {
                uint64_t rv = rd64(mem + (uint64_t)(r + (i << 3)));
                wr64(mem + (uint64_t)(r + (i << 3)), (rv << 1) | c); c = rv >> 63;
            }
            int ge = (c != 0);
            if (!ge) {
                ge = 1;
                for (uint64_t i = nb; i > 0; i--) {
                    uint64_t rv = rd64(mem + (uint64_t)(r + ((i - 1) << 3))), bv = rd64(mem + (uint64_t)(b + ((i - 1) << 3)));
                    if (rv != bv) { ge = (rv > bv); break; }
                }
            }
            if (ge) {
                uint64_t bo = 0;
                for (uint64_t i = 0; i < nb; i++) {
                    uint64_t rv = rd64(mem + (uint64_t)(r + (i << 3))), bv = rd64(mem + (uint64_t)(b + (i << 3)));
                    uint64_t nb2 = (rv < bv) | ((rv == bv) & bo);
                    wr64(mem + (uint64_t)(r + (i << 3)), rv - bv - bo); bo = nb2;
                }
                qw |= (1ULL << bit);
            }
        }
        wr64(mem + (uint64_t)(q + ((w - 1) << 3)), qw);
    }
    if (csp == ctx->cstack_base) return build_ret_pair_cold(ctx, slots, 0, 0);
    csp--;
    uint64_t *cs = csp->caller_slots; ctx->cur_ret_count = csp->caller_ret_count;
    K8_RELOAD(cs);
    const Ins *nxt = csp->ret_pc;
    TAIL_CALL(nxt, cs);
}

H_COLD static lean_object* h_limb_addsub4_loop(H_ARGS) {
    uint64_t idx = slots[pc->b[0]], lim = slots[pc->b[1]], abase = slots[pc->b[2]], bbase = slots[pc->b[3]], obase = slots[pc->b[4]];
    uint64_t carry = slots[pc->b[5]] != 0; uint8_t is_sub = pc->b[6];
    do {
        for (uint64_t k = 0; k < 4; k++) {
            uint64_t off = (idx + k) << 3;
            uint64_t va = rd64(mem + (uint64_t)(abase + off)), vb = rd64(mem + (uint64_t)(bbase + off));
            if (!is_sub) { uint64_t s1 = va + vb, s2 = s1 + carry; carry = (s1 < va) | (s2 < s1); wr64(mem + (uint64_t)(obase + off), s2); }
            else { uint64_t bo = (va < vb) | ((va == vb) & carry); wr64(mem + (uint64_t)(obase + off), va - vb - carry); carry = bo; }
        }
        idx += 4;
    } while (idx < lim);
    slots[pc->b[0]] = idx; slots[pc->b[5]] = carry; NEXT1();
}
H_COLD static lean_object* h_limb_mul1_loop(H_ARGS) {
    uint64_t j = slots[pc->b[0]], lim = slots[pc->b[1]], bbase = slots[pc->b[2]], obase = slots[pc->b[3]];
    uint64_t ai = slots[pc->b[4]], carry = slots[pc->b[5]], z = pc->b[7] ? 0 : slots[pc->b[6]];
    if (z == 0) {
        do {
            uint64_t off = j << 3, bj = rd64(mem + (uint64_t)(bbase + off));
            unsigned __int128 p = (unsigned __int128)bj * (unsigned __int128)ai + (unsigned __int128)carry;
            wr64(mem + (uint64_t)(obase + off), (uint64_t)p); carry = (uint64_t)(p >> 64); j++;
        } while (j < lim);
    } else {
        do {
            uint64_t off = j << 3, bj = rd64(mem + (uint64_t)(bbase + off));
            unsigned __int128 p = (unsigned __int128)bj * (unsigned __int128)ai;
            uint64_t lo = (uint64_t)p, hi = (uint64_t)(p >> 64), s1 = lo + carry, s2 = s1 + 1, c1 = (s1 < lo) | (s2 < s1);
            wr64(mem + (uint64_t)(obase + off), s2); carry = hi + z + c1; j++;
        } while (j < lim);
    }
    slots[pc->b[0]] = j; slots[pc->b[5]] = carry; if (pc->b[7]) slots[pc->b[6]] = 0; NEXT1();
}
H_COLD static lean_object* h_limb_mul4_loop(H_ARGS) {
    uint64_t j = slots[pc->b[0]], lim = slots[pc->b[1]], bbase = slots[pc->b[2]], obase = slots[pc->b[3]];
    uint64_t ai = slots[pc->b[4]], carry = slots[pc->b[5]], z = pc->b[7] ? 0 : slots[pc->b[6]];
    if (z == 0) {
        do {
            for (uint64_t k = 0; k < 4; k++) {
                uint64_t off = (j + k) << 3, bj = rd64(mem + (uint64_t)(bbase + off));
                unsigned __int128 p = (unsigned __int128)bj * (unsigned __int128)ai + (unsigned __int128)carry;
                wr64(mem + (uint64_t)(obase + off), (uint64_t)p); carry = (uint64_t)(p >> 64);
            }
            j += 4;
        } while (j < lim);
    } else {
        do {
            uint64_t h = carry, c = 1;
            for (uint64_t k = 0; k < 4; k++) {
                uint64_t off = (j + k) << 3, bj = rd64(mem + (uint64_t)(bbase + off));
                unsigned __int128 p = (unsigned __int128)bj * (unsigned __int128)ai;
                uint64_t lo = (uint64_t)p, hi = (uint64_t)(p >> 64), s1 = lo + h, s2 = s1 + c;
                c = (s1 < lo) | (s2 < s1); wr64(mem + (uint64_t)(obase + off), s2); h = hi;
            }
            carry = h + z + c; j += 4;
        } while (j < lim);
    }
    slots[pc->b[0]] = j; slots[pc->b[5]] = carry; if (pc->b[7]) slots[pc->b[6]] = 0; NEXT1();
}
H_COLD static lean_object* h_limb_addmul1_z_loop(H_ARGS) {
    uint64_t j = slots[pc->b[0]], lim = slots[pc->b[1]], bbase = slots[pc->b[2]], obase = slots[pc->b[3]];
    uint64_t ai = slots[pc->b[4]], carry = slots[pc->b[5]], z = pc->b[7] ? 0 : slots[pc->b[6]];
    if (z == 0) {
        do {
            uint64_t off = j << 3, bj = rd64(mem + (uint64_t)(bbase + off)), ov = rd64(mem + (uint64_t)(obase + off));
            unsigned __int128 sum = (unsigned __int128)ai * (unsigned __int128)bj + (unsigned __int128)ov + (unsigned __int128)carry;
            wr64(mem + (uint64_t)(obase + off), (uint64_t)sum); carry = (uint64_t)(sum >> 64); j++;
        } while (j < lim);
    } else {
        do {
            uint64_t off = j << 3, bj = rd64(mem + (uint64_t)(bbase + off)), ov = rd64(mem + (uint64_t)(obase + off));
            unsigned __int128 p = (unsigned __int128)ai * (unsigned __int128)bj;
            uint64_t lo = (uint64_t)p, hi = (uint64_t)(p >> 64);
            uint64_t s1 = lo + carry, s2 = s1 + 1, ca = (s1 < lo) | (s2 < s1);
            uint64_t t1 = ov + s2, t2 = t1 + 1, cb = (t1 < ov) | (t2 < t1);
            wr64(mem + (uint64_t)(obase + off), t2); carry = (hi + z + ca) + z + cb; j++;
        } while (j < lim);
    }
    slots[pc->b[0]] = j; slots[pc->b[5]] = carry; if (pc->b[7]) slots[pc->b[6]] = 0; NEXT1();
}
H_COLD static lean_object* h_limb_addmul4_loop(H_ARGS) {
    uint64_t j = slots[pc->b[0]], lim = slots[pc->b[1]], bbase = slots[pc->b[2]], obase = slots[pc->b[3]];
    uint64_t ai = slots[pc->b[4]], carry = slots[pc->b[5]], z = slots[pc->b[6]];
    if (z == 0) {
        do {
            for (uint64_t k = 0; k < 4; k++) {
                uint64_t off = (j + k) << 3, bj = rd64(mem + (uint64_t)(bbase + off)), ov = rd64(mem + (uint64_t)(obase + off));
                unsigned __int128 sum = (unsigned __int128)ai * (unsigned __int128)bj + (unsigned __int128)ov + (unsigned __int128)carry;
                wr64(mem + (uint64_t)(obase + off), (uint64_t)sum); carry = (uint64_t)(sum >> 64);
            }
            j += 4;
        } while (j < lim);
    } else {
        do {
            uint64_t h = carry, ca = 1, cb = 1;
            for (uint64_t k = 0; k < 4; k++) {
                uint64_t off = (j + k) << 3, bj = rd64(mem + (uint64_t)(bbase + off)), ov = rd64(mem + (uint64_t)(obase + off));
                unsigned __int128 p = (unsigned __int128)ai * (unsigned __int128)bj;
                uint64_t lo = (uint64_t)p, hi = (uint64_t)(p >> 64);
                uint64_t s1 = lo + h, s2 = s1 + ca; ca = (s1 < lo) | (s2 < s1);
                uint64_t t1 = ov + s2, t2 = t1 + cb; cb = (t1 < ov) | (t2 < t1);
                wr64(mem + (uint64_t)(obase + off), t2); h = hi;
            }
            carry = (h + z + ca) + z + cb; j += 4;
        } while (j < lim);
    }
    slots[pc->b[0]] = j; slots[pc->b[5]] = carry; NEXT1();
}
H_COLD static lean_object* h_limb_mulsub1_loop(H_ARGS) {
    uint64_t j = slots[pc->b[0]], nb = slots[pc->b[1]], bbase = slots[pc->b[2]], ubase = slots[pc->b[3]];
    uint64_t qh = slots[pc->b[4]], bo = slots[pc->b[5]], z = slots[pc->b[6]], zc = (z != 0);
    do {
        uint64_t off = j << 3, bv = rd64(mem + (uint64_t)(bbase + off)), uv = rd64(mem + (uint64_t)(ubase + off));
        unsigned __int128 p = (unsigned __int128)bv * (unsigned __int128)qh;
        uint64_t lo = (uint64_t)p, hi = (uint64_t)(p >> 64);
        uint64_t s1 = lo + bo, s2 = s1 + zc, c1 = (s1 < lo) | (s2 < s1);
        uint64_t b1 = (uv < s2) | ((uv == s2) & zc);
        wr64(mem + (uint64_t)(ubase + off), uv - s2 - zc);
        bo = (hi + z + c1) + z + b1; j++;
    } while (j < nb);
    slots[pc->b[0]] = j; slots[pc->b[5]] = bo; NEXT1();
}
H_COLD static lean_object* h_limb_mulsub4_loop(H_ARGS) {
    uint64_t j = slots[pc->b[0]], nb = slots[pc->b[1]], bbase = slots[pc->b[2]], ubase = slots[pc->b[3]];
    uint64_t qh = slots[pc->b[4]], bo = slots[pc->b[5]], z = slots[pc->b[6]], zc = (z != 0);
    do {
        uint64_t pv[4], h = bo, ca = zc;
        for (uint64_t k = 0; k < 4; k++) {
            unsigned __int128 p = (unsigned __int128)rd64(mem + (uint64_t)(bbase + ((j + k) << 3))) * (unsigned __int128)qh;
            uint64_t lo = (uint64_t)p, hi = (uint64_t)(p >> 64), s1 = lo + h, s2 = s1 + ca;
            ca = (s1 < lo) | (s2 < s1); pv[k] = s2; h = hi;
        }
        uint64_t c_hi = h + z + ca, br = zc;
        for (uint64_t k = 0; k < 4; k++) {
            uint64_t off = (j + k) << 3, uv = rd64(mem + (uint64_t)(ubase + off));
            uint64_t nb2 = (uv < pv[k]) | ((uv == pv[k]) & br);
            wr64(mem + (uint64_t)(ubase + off), uv - pv[k] - br); br = nb2;
        }
        bo = c_hi + z + br; j += 4;
    } while (nb >= j + 4);
    slots[pc->b[0]] = j; slots[pc->b[5]] = bo; NEXT1();
}
"""

_V6_P0_SOUND_COLD_C = r"""
static int v6_std_seplogic_enabled(void) {
    const char *e = getenv("FI_V6_SEPLOGIC_KERNELS");
    return e && e[0] == '1' && e[1] == '\0';
}

#define PB ((const uint8_t *)pc + 8)
H_COLD static lean_object* h_c_ld_gen(H_ARGS) {
    const uint8_t *pb = PB;
    uint64_t idx = pb[5] ? (slots[pb[2]] << pb[4]) : 0ULL;
    uint64_t ad = (uint64_t)(slots[pb[1]] + idx + p_u64(pb + 16));
    uint64_t v = 0;
    if (pb[3] == 1) v = mem[ad];
    else if (pb[3] == 2) v = rd16(mem + ad);
    else if (pb[3] == 4) v = rd32(mem + ad);
    else v = rd64(mem + ad);
    slots[pb[0]] = v & p_u64(pb + 8);
    NEXT2();
}
H_COLD static lean_object* h_c_addc64(H_ARGS) { uint64_t va=slots[PB[2]], vb=slots[PB[3]], cin=slots[PB[4]]!=0, s1=va+vb, s2=s1+cin; slots[PB[0]]=s2; slots[PB[1]]=(s1<va)|(s2<s1); NEXT1(); }
H_COLD static lean_object* h_c_addc_gen(H_ARGS) { uint64_t mask=p_u64(PB+8), va=slots[PB[2]], vb=slots[PB[3]], cin=slots[PB[4]]!=0; if (PB[5]==64) { uint64_t s1=va+vb, s2=s1+cin; slots[PB[0]]=s2; slots[PB[1]]=(s1<va)|(s2<s1); } else { uint64_t s=va+vb+cin; slots[PB[0]]=s&mask; slots[PB[1]]=s>mask; } NEXT2(); }
H_COLD static lean_object* h_c_subb64(H_ARGS) { uint64_t va=slots[PB[2]], vb=slots[PB[3]], cin=slots[PB[4]]!=0, bout=(va<vb)|((va==vb)&cin); slots[PB[0]]=va-vb-cin; slots[PB[1]]=bout; NEXT1(); }
H_COLD static lean_object* h_c_subb_gen(H_ARGS) { uint64_t mask=p_u64(PB+8), va=slots[PB[2]], vb=slots[PB[3]], cin=slots[PB[4]]!=0, bout=(va<vb)|((va==vb)&cin); slots[PB[0]]=(va-vb-cin)&mask; slots[PB[1]]=bout; NEXT2(); }
H_COLD static lean_object* h_c_umulw64(H_ARGS) { unsigned __int128 p=(unsigned __int128)slots[PB[2]]*slots[PB[3]]; slots[PB[0]]=(uint64_t)p; slots[PB[1]]=(uint64_t)(p>>64); NEXT1(); }
H_COLD static lean_object* h_c_umulw_gen(H_ARGS) { uint64_t mask=p_u64(PB+8), a=slots[PB[2]], b=slots[PB[3]]; uint8_t n=PB[4]; if(n==64){ unsigned __int128 p=(unsigned __int128)a*b; slots[PB[0]]=(uint64_t)p; slots[PB[1]]=(uint64_t)(p>>64); } else if(n<=32){ uint64_t p=a*b; slots[PB[0]]=p&mask; slots[PB[1]]=p>>n; } else { unsigned __int128 p=(unsigned __int128)a*b; slots[PB[0]]=(uint64_t)p&mask; slots[PB[1]]=(uint64_t)(p>>n)&mask; } NEXT2(); }
H_COLD static lean_object* h_c_smulw_gen(H_ARGS) { uint64_t mask=p_u64(PB+8); int64_t sa=vm_sext64(PB[5],slots[PB[2]]), sb=vm_sext64(PB[5],slots[PB[3]]); __int128 p=(__int128)sa*sb; if(PB[4]==64){ slots[PB[0]]=(uint64_t)p; slots[PB[1]]=(uint64_t)(p>>64); } else { slots[PB[0]]=(uint64_t)p&mask; slots[PB[1]]=(uint64_t)(p>>PB[4])&mask; } NEXT2(); }
H_COLD static lean_object* h_c_udiv(H_ARGS)  { uint64_t b=slots[PB[2]]; if(__builtin_expect(!b,0))abort(); slots[PB[0]] = slots[PB[1]] / b; NEXT1(); }
H_COLD static lean_object* h_c_urem(H_ARGS)  { uint64_t b=slots[PB[2]]; if(__builtin_expect(!b,0))abort(); slots[PB[0]] = slots[PB[1]] % b; NEXT1(); }
H_COLD static lean_object* h_c_udiv0(H_ARGS) { uint64_t b = slots[PB[2]]; slots[PB[0]] = b ? (slots[PB[1]] / b) : 0; NEXT1(); }
H_COLD static lean_object* h_c_sdiv_gen(H_ARGS)  { int64_t sa=vm_sext64(PB[3],slots[PB[1]]), sb=vm_sext64(PB[3],slots[PB[2]]); if(__builtin_expect(sb==0||(sa==INT64_MIN&&sb==-1),0))abort(); slots[PB[0]]=(uint64_t)(sa/sb)&p_u64(PB+8); NEXT2(); }
H_COLD static lean_object* h_c_srem_gen(H_ARGS)  { int64_t sa=vm_sext64(PB[3],slots[PB[1]]), sb=vm_sext64(PB[3],slots[PB[2]]); if(__builtin_expect(sb==0||(sa==INT64_MIN&&sb==-1),0))abort(); slots[PB[0]]=(uint64_t)(sa%sb)&p_u64(PB+8); NEXT2(); }
H_COLD static lean_object* h_c_sdiv0_gen(H_ARGS) { int64_t sa=vm_sext64(PB[3],slots[PB[1]]), sb=vm_sext64(PB[3],slots[PB[2]]); uint64_t r=sb?((sa==INT64_MIN&&sb==-1)?(uint64_t)INT64_MIN:(uint64_t)(sa/sb)):0ULL; slots[PB[0]]=r&p_u64(PB+8); NEXT2(); }
H_COLD static lean_object* h_c_clz(H_ARGS)    { uint64_t x = slots[PB[1]]; slots[PB[0]] = (x ? (uint64_t)__builtin_clzll(x) : 64) - PB[2]; NEXT1(); }
H_COLD static lean_object* h_c_ctz(H_ARGS)    { uint64_t x = slots[PB[1]]; uint64_t c = x ? (uint64_t)__builtin_ctzll(x) : 64; slots[PB[0]] = c > PB[2] ? PB[2] : c; NEXT1(); }
H_COLD static lean_object* h_c_popcnt(H_ARGS) { slots[PB[0]] = (uint64_t)__builtin_popcountll(slots[PB[1]]); NEXT1(); }
H_COLD static lean_object* h_c_bswap(H_ARGS)  { slots[PB[0]] = __builtin_bswap64(slots[PB[1]]) >> PB[2]; NEXT1(); }
H_COLD static lean_object* h_c_ld2(H_ARGS)    { slots[PB[0]] = rd16(mem + slots[PB[1]]); NEXT1(); }
H_COLD static lean_object* h_c_ldBool(H_ARGS) { slots[PB[0]] = mem[slots[PB[1]]] != 0; NEXT1(); }
H_COLD static lean_object* h_c_st2(H_ARGS)    { wr16(mem + slots[PB[1]], (uint16_t)slots[PB[0]]); NEXT1(); }
H_COLD static lean_object* h_c_ld4x_u(H_ARGS) { slots[PB[0]] = rd32(mem + (uint64_t)(slots[PB[1]] + (slots[PB[2]] << 2) + p_u64(PB + 8))); NEXT2(); }
H_COLD static lean_object* h_c_ld1x_u(H_ARGS) { slots[PB[0]] = mem[(uint64_t)(slots[PB[1]] + slots[PB[2]] + p_u64(PB + 8))]; NEXT2(); }
H_COLD static lean_object* h_c_ld8d_u(H_ARGS) { slots[PB[0]] = rd64(mem + (uint64_t)(slots[PB[1]] + p_u64(PB + 8))); NEXT2(); }
H_COLD static lean_object* h_c_st4x_u(H_ARGS) { wr32(mem + (uint64_t)(slots[PB[1]] + (slots[PB[2]] << 2) + p_u64(PB + 8)), (uint32_t)slots[PB[0]]); NEXT2(); }
H_COLD static lean_object* h_c_st1x_u(H_ARGS) { mem[(uint64_t)(slots[PB[1]] + slots[PB[2]] + p_u64(PB + 8))] = (uint8_t)slots[PB[0]]; NEXT2(); }
H_COLD static lean_object* h_c_st8d_u(H_ARGS) { wr64(mem + (uint64_t)(slots[PB[1]] + p_u64(PB + 8)), slots[PB[0]]); NEXT2(); }
H_COLD static lean_object* h_c_jeqI64(H_ARGS) { if (slots[PB[0]] == p_u64(PB + 8)) JUMP_REL(p_i32(PB + 4)); else NEXT2(); }
H_COLD static lean_object* h_c_jneI64(H_ARGS) { if (slots[PB[0]] != p_u64(PB + 8)) JUMP_REL(p_i32(PB + 4)); else NEXT2(); }
H_COLD static lean_object* h_c_jtst64(H_ARGS) { if ((slots[PB[0]] & p_u64(PB + 8)) != 0) JUMP_REL(p_i32(PB + 4)); else NEXT2(); }
H_COLD static lean_object* h_c_jntst64(H_ARGS){ if ((slots[PB[0]] & p_u64(PB + 8)) == 0) JUMP_REL(p_i32(PB + 4)); else NEXT2(); }
H_COLD static lean_object* h_c_jcmpI_gen(H_ARGS){ if (vm_eval_cmp(PB[1], PB[2], slots[PB[0]], p_u64(PB + 8))) JUMP_REL(p_i32(PB + 4)); else NEXT2(); }
H_COLD static lean_object* h_c_jcmp_gen(H_ARGS) { if (vm_eval_cmp(PB[2], PB[3], slots[PB[0]], slots[PB[1]])) JUMP_REL(p_i32(PB + 4)); else NEXT1(); }
H_COLD static lean_object* h_c_jvgt(H_ARGS)   { uint64_t v = mem[(uint64_t)(slots[PB[0]] + slots[PB[1]])]; if ((v - 1) < 0x7fULL) JUMP_REL(p_i32(PB + 4)); else NEXT1(); }
H_COLD static lean_object* h_c_jvge(H_ARGS)   { if ((mem[(uint64_t)(slots[PB[0]] + slots[PB[1]])] & 0x80) == 0) JUMP_REL(p_i32(PB + 4)); else NEXT1(); }
H_COLD static lean_object* h_c_trap(H_ARGS)   { abort(); }
#undef PB
"""

_V6_P0_SOUND_GROW_C = r"""
static CallFrame* v6_grow_cstack(VmCtx *ctx, CallFrame *csp) {
    size_t depth = (size_t)(csp - g_v6_cstack);
    size_t new_cap = g_v6_cstack_cap ? g_v6_cstack_cap : 16384U;
    while (depth + 8U > new_cap) {
        if (new_cap > (~(size_t)0 / 2U) / sizeof(CallFrame)) abort();
        new_cap *= 2U;
    }
    CallFrame *nb = (CallFrame *)realloc(g_v6_cstack, new_cap * sizeof(CallFrame));
    if (!nb) abort();
    g_v6_cstack = nb;
    g_v6_cstack_cap = new_cap;
    ctx->cstack_base = nb;
    ctx->cstack_end = nb + (new_cap - 4U);
    return nb + depth;
}

static uint64_t* v6_grow_vslots(VmCtx *ctx, CallFrame *csp, uint64_t *slots, size_t need_slots) {
    size_t depth = (size_t)(csp - ctx->cstack_base);
    size_t cur_off = (size_t)(slots - g_v6_vslots);
    if (cur_off > g_v6_vslots_cap || need_slots > (~(size_t)0 / sizeof(uint64_t)) - cur_off) abort();
    size_t total_need = cur_off + need_slots;
    if (total_need <= g_v6_vslots_cap) return slots;
    size_t new_cap = g_v6_vslots_cap ? g_v6_vslots_cap : 262144U;
    while (new_cap < total_need) {
        if (new_cap > (~(size_t)0 / 2U) / sizeof(uint64_t)) abort();
        new_cap *= 2U;
    }
    size_t *offs = depth ? (size_t *)malloc(depth * sizeof(size_t)) : NULL;
    if (depth && !offs) abort();
    for (size_t k = 0; k < depth; k++) offs[k] = (size_t)(ctx->cstack_base[k].caller_slots - g_v6_vslots);
    uint64_t *nv = (uint64_t *)realloc(g_v6_vslots, new_cap * sizeof(uint64_t));
    if (!nv) abort();
    memset(nv + g_v6_vslots_cap, 0, (new_cap - g_v6_vslots_cap) * sizeof(uint64_t));
    g_v6_vslots = nv;
    g_v6_vslots_cap = new_cap;
    ctx->vslots_base = nv;
    ctx->vslots_end = nv + new_cap;
    for (size_t k = 0; k < depth; k++) ctx->cstack_base[k].caller_slots = nv + offs[k];
    free(offs);
    return nv + cur_off;
}
"""


def _emit_v6_engine_c(*, mode: str, is_pc_byte: bool) -> str:
    rmode, acc_mode, inline_max, do_clone, zen5_clone, arm64_k8 = _resolve_v6_profile(mode)
    rules = list(dict.fromkeys(_parse_rule(s) for s in _V6_RULE_STRS))
    prim_names = list(_V6_PRIMS.keys())
    singles = [((p, None),) for p in prim_names]
    all_rules = singles + rules
    if do_clone:
        clone_spec = (
            _V6_CLONE_SPEC_ZEN5 if zen5_clone
            else (_V6_CLONE_SPEC_ARM64_V2 if rmode == "v6-arm64-v2" else _V6_CLONE_SPEC)
        )
    else:
        clone_spec = ()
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
        omit_store0: bool = False,
    ) -> str:
        nslots = _ins_slots(rule)
        nm = f"NEXT{nslots}"
        name = _rule_hname(rule) + suffix
        lines = [f"H_HOT static lean_object* {name}(H_ARGS) {{"]
        if clone_k is not None:
            lines.append(f'    __asm__ volatile("" :: "i"({clone_k}));')
        off = 0
        for idx, (k, ch) in enumerate(rule):
            psz, _, has_out = _V6_PSEUDO_PRIMS[k]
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
                k, f"((const uint8_t *)pc + {8 + off})",
                in_var=in_v, chain_role=cur_ch, out_var=out_v, next_macro=nm,
                is_last=is_last, set_acc=sa, in_var2=in_v2, chain_role2=ch2,
                wt_vs=wt_vs, wt_slot=wt_slot, is_first=(idx == 0),
                omit_store=(omit_store0 and idx == 0),
            )
            if out_v:
                code = code.replace(f"uint64_t {out_v} = ", f"{out_v} = ")
            lines.append("    " + code)
            off += psz
        if not _V6_PSEUDO_PRIMS[rule[-1][0]][1]:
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

    ns2_entries: list[str] = []
    for r_str, other_role in _V6_NOSTORE_2OP:
        rt = _parse_rule(r_str)
        if rt in rules:
            rn = _rule_hname(rt)
            h_chunks.append(gen_handler(rt, suffix="_ns0", omit_store0=True))
            ocr = 0 if other_role is None else role_id[other_role]
            ns2_entries.append(f"    {{ {rn}, {rn}_ns0, {ocr} }},")

    spec_br_entries: list[str] = []
    if rmode.startswith("v6-arm64") and not arm64_k8:
        for p_str, b_str, has_ns0, stag in _V6_SPEC_BR_RULES:
            prt = _parse_rule(p_str)
            brt = _parse_rule(b_str)
            if brt in rules:
                prn = _rule_hname(prt)
                brn = _rule_hname(brt)
                b_idx = 3 if len(brt) == 4 else 1
                h_chunks.append(gen_handler(prt))
                spec_br_entries.append(f"    {{ {brn}, {prn}, {b_idx}, {stag} }},")
                if has_ns0:
                    h_chunks.append(gen_handler(prt, suffix="_ns0", omit_store0=True))
                    spec_br_entries.append(f"    {{ {brn}_ns0, {prn}_ns0, {b_idx}, {stag} }},")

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
#if defined(__BYTE_ORDER__) && defined(__ORDER_LITTLE_ENDIAN__) && (__BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__)
#  error "opt_pack64_c V6 requires a little-endian host"
#endif
#define P64_IS_PC_BYTE {1 if is_pc_byte else 0}
#define V6_ACC_MODE {acc_mode}
#define V6_INLINE_MAX {inline_max}
#define V6_ARM64_K8 {1 if arm64_k8 else 0}
#if defined(__aarch64__) && !V6_ARM64_K8 && V6_ACC_MODE == 1
#  define V6_PW_PIPE 1
#  define V6_R __restrict__
#else
#  define V6_PW_PIPE 0
#  define V6_R
#endif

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

extern void *malloc(size_t);
extern void *calloc(size_t, size_t);
extern void *realloc(void *, size_t);
extern void free(void *);
extern void *memcpy(void *, const void *, size_t);
extern void *memset(void *, int, size_t);
extern void *memmove(void *, const void *, size_t);
extern void abort(void);
extern char *getenv(const char *);

struct Ins;
struct VmCtx;
struct CallFrame;
struct CompiledProg;

typedef struct V6Src {{
    lean_object *w_obj; const uint8_t *wb; size_t wsz;
    lean_object *fns_arr; lean_object *consts_obj; const uint8_t *cb;
    lean_object *cold_arr; lean_object *limbs_arr; lean_object *std_arr;
}} V6Src;

typedef lean_object* (*Handler)(
    struct VmCtx * V6_R ctx, struct CallFrame * V6_R csp, uint64_t r0, uint64_t r1,
    const struct Ins * V6_R pc, uint64_t * V6_R slots, uint8_t * V6_R mem{extra_params}
) P64_PNONE;

typedef struct Ins {{ Handler fn; union {{ uint8_t b[8]; uint64_t w; }}; }} Ins;
_Static_assert(sizeof(Handler) == 8 && sizeof(Ins) == 16 && __builtin_offsetof(Ins, b) == 8, "Ins layout");
typedef struct CallFrame {{ const Ins *ret_pc; uint64_t *caller_slots; uint16_t ret_base, caller_ret_count; }} CallFrame;
typedef struct FnMeta {{
    const Ins *entry_pc; uint32_t entry_rpc, end_rpc;
    uint16_t arity, ret_count, num_slots, stride; uint8_t zero_slot, sink_slot; uint16_t pad;
}} FnMeta;
typedef struct VmCtx {{
    FnMeta *fns; CallFrame *cstack_base, *cstack_end; uint64_t *vslots_base, *vslots_end;
    lean_object *mem_obj; size_t mem_len; uint16_t cur_ret_count; uint16_t pad;
    struct CompiledProg *prog; V6Src src;
}} VmCtx;

#define H_HOT  P64_PNONE __attribute__((noinline, section(".text.vm_hot")))
#define H_COLD P64_PNONE __attribute__((noinline, cold, section(".text.vm_cold")))
#define H_ARGS struct VmCtx * V6_R ctx, struct CallFrame * V6_R csp, uint64_t r0, uint64_t r1, const Ins * V6_R pc, uint64_t * V6_R slots, uint8_t * V6_R mem{extra_params}
static int v6_std_seplogic_enabled(void);
static CallFrame* v6_grow_cstack(VmCtx *ctx, CallFrame *csp);
static uint64_t* v6_grow_vslots(VmCtx *ctx, CallFrame *csp, uint64_t *slots, size_t need_slots);
H_COLD static lean_object* h_c_ld_gen(H_ARGS);
#if V6_PW_PIPE
#  define TAIL_CALL(nxt, sl) do {{ const Ins *_nx = (nxt); Handler _f = _nx->fn; uint64_t _nw = _nx->w; P64_MTAIL return _f(ctx, csp, r0, _nw, _nx, (sl), mem{extra_pass}); }} while (0)
#  define TAIL_CALL_FN(fn_, pc_, sl_) do {{ const Ins *_px = (pc_); P64_MTAIL return (fn_)(ctx, csp, r0, _px->w, _px, (sl_), mem{extra_pass}); }} while (0)
#else
#  define TAIL_CALL(nxt, sl) do {{ P64_MTAIL return (nxt)->fn(ctx, csp, r0, r1, (nxt), (sl), mem{extra_pass}); }} while (0)
#  define TAIL_CALL_FN(fn_, pc_, sl_) do {{ P64_MTAIL return (fn_)(ctx, csp, r0, r1, (pc_), (sl_), mem{extra_pass}); }} while (0)
#endif
#define NEXT1() do {{ const Ins *_n = pc + 1; TAIL_CALL(_n, slots); }} while (0)
#define NEXT2() do {{ const Ins *_n = pc + 2; TAIL_CALL(_n, slots); }} while (0)
#define NEXT3() do {{ const Ins *_n = pc + 3; TAIL_CALL(_n, slots); }} while (0)
#define JUMP_REL(off) do {{ const Ins *_n = (const Ins *)((const char *)pc + (intptr_t)(off)); TAIL_CALL(_n, slots); }} while (0)
#if defined(__aarch64__)
#  if V6_PW_PIPE
#    define P_INIT4_0(p)  uint64_t _pw = r1
#    define P_INIT8_0(p)  uint64_t _pw = r1
#    define P_INIT12_0(p) uint64_t _pw = r1; uint32_t _im12 = p_u32((p) + 8)
#    define P_INIT16_0(p) uint64_t _pw = r1; uint64_t _im16 = p_u64((p) + 8)
#  else
#    define P_INIT4_0(p)  uint32_t _pw = p_u32(p)
#    define P_INIT8_0(p)  uint64_t _pw = p_u64(p)
#    define P_INIT12_0(p) const uint8_t *_p12 = (p); uint64_t _pw = p_u64(_p12); uint32_t _im12 = p_u32(_p12 + 8)
#    define P_INIT16_0(p) const uint8_t *_p16 = (p); uint64_t _pw = p_u64(_p16); uint64_t _im16 = p_u64(_p16 + 8)
#  endif
#  define P_INIT4(p)  uint32_t _pw = p_u32(p)
#  define P_INIT8(p)  uint64_t _pw = p_u64(p)
#  define P_INIT12(p) const uint8_t *_p12 = (p); uint64_t _pw = p_u64(_p12); uint32_t _im12 = p_u32(_p12 + 8)
#  define P_INIT16(p) const uint8_t *_p16 = (p); uint64_t _pw = p_u64(_p16); uint64_t _im16 = p_u64(_p16 + 8)
#  define P_B(i)      ((uint8_t)((_pw >> ((i) * 8)) & 0xffU))
#  define P_I8(i)     ((int8_t)((_pw >> ((i) * 8)) & 0xffU))
#  define P_I16_6()   ((int64_t)_pw >> 48)
#  define P_I32_4()   ((int64_t)_pw >> 32)
#  define P_U32_4()   ((uint32_t)(_pw >> 32))
#  define P_I32_0()   ((int32_t)_pw)
#  define P_U32_8()   (_im12)
#  define P_U64_8()   (_im16)
#else
#  define P_INIT4_0(p)  const uint8_t *_p = (p)
#  define P_INIT8_0(p)  const uint8_t *_p = (p)
#  define P_INIT12_0(p) const uint8_t *_p = (p)
#  define P_INIT16_0(p) const uint8_t *_p = (p)
#  define P_INIT4(p)  const uint8_t *_p = (p)
#  define P_INIT8(p)  const uint8_t *_p = (p)
#  define P_INIT12(p) const uint8_t *_p = (p)
#  define P_INIT16(p) const uint8_t *_p = (p)
#  define P_B(i)      (_p[i])
#  define P_I8(i)     ((int8_t)_p[i])
#  define P_I16_6()   ((int64_t)p_i16(_p + 6))
#  define P_I32_4()   ((int64_t)p_i32(_p + 4))
#  define P_U32_4()   (p_u32(_p + 4))
#  define P_I32_0()   (p_i32(_p))
#  define P_U32_8()   (p_u32(_p + 8))
#  define P_U64_8()   (p_u64(_p + 8))
#endif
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

typedef struct UOp {{ uint8_t kind, fb_slots; int8_t fb_broff; uint8_t out_slot; Handler fb_fn; uint32_t br_tgt; uint8_t payload[24]; Live256 lv_after; }} UOp;

typedef struct Ns2Ent {{ Handler orig_fn, ns_fn; uint8_t other_cr; }} Ns2Ent;
static const Ns2Ent g_ns2[] = {{
{chr(10).join(ns2_entries)}
    {{ NULL, NULL, 0 }}
}};
static const size_t g_n_ns2 = {len(ns2_entries)};

typedef struct SpecBrEnt {{ Handler orig_fn, spec_fn; uint8_t br_idx, stag; }} SpecBrEnt;
static const SpecBrEnt g_spec_br[] = {{
{chr(10).join(spec_br_entries)}
    {{ NULL, NULL, 0, 0 }}
}};
static const size_t g_n_spec_br = {len(spec_br_entries)};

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
    return (
        header_c
        + _V6_STD_KERNEL_TYPES_AND_PARSE_C
        + _V6_RAW_DECODE_AND_LIVE_C
        + _V6_KERNELS_AND_COLD_C
        + _V6_BIGNUM_COLD_C
        + _V6_P0_SOUND_COLD_C
        + _V6_STD_KERNEL_HANDLERS_C
        + tables_c
        + _V6_W5_LOWER_HELPERS_C
        + _V6_MATCH_AND_LOWER_C
        + _V6_COMPILE_AND_ENTRY_C
        + _V6_P0_SOUND_GROW_C
    )


_V6_W5_LOWER_HELPERS_C = r"""
static inline int v6_is_pure_op_tag(uint8_t tag) {
    switch (tag) {
        case RT_ADDM: case RT_SUBM: case RT_MULM: case RT_NEGM: case RT_NOTM:
        case RT_AND: case RT_OR: case RT_XOR: case RT_SHLM: case RT_LSHR: case RT_ASHR: case RT_ROTL: case RT_ROTR:
        case RT_ADDI: case RT_SUBI: case RT_MULI: case RT_ANDI: case RT_ORI: case RT_XORI:
        case RT_SHLI: case RT_LSHRI: case RT_ASHRI: case RT_ROTLI: case RT_ROTRI:
        case RT_MOV: case RT_MOVI: case RT_CMP: case RT_CMPI: case RT_SELECT:
        case RT_ZEXT: case RT_SEXT: case RT_TRUNC: case RT_CLZ: case RT_CTZ: case RT_POPCNT: case RT_BSWAP:
            return 1;
        default: return 0;
    }
}

static inline void v6_sink_local_addr(const RawProg *rp, RawOp *bb_seq, size_t slen) {
    for (size_t k = 0; k + 3 < slen; k++) {
        if (bb_seq[k].tag == RT_SHLI && bb_seq[k].mask == ~0ULL && (bb_seq[k].aux1 == 2 || bb_seq[k].aux1 == 3) &&
            bb_seq[k+1].tag == RT_ADDM && bb_seq[k+1].mask == ~0ULL &&
            ((bb_seq[k+1].s1 == bb_seq[k].s0) ^ (bb_seq[k+1].s2 == bb_seq[k].s0))) {
            uint16_t tsh = bb_seq[k].s0, tad = bb_seq[k+1].s0, idx_s = bb_seq[k].s1;
            uint16_t base_s = (bb_seq[k+1].s1 == tsh) ? bb_seq[k+1].s2 : bb_seq[k+1].s1;
            RawOp *mid = &bb_seq[k+2], *memop = &bb_seq[k+3];
            int is_m = ((bb_seq[k].aux1 == 2 && (memop->tag == RT_LD4 || memop->tag == RT_ST4)) ||
                        (bb_seq[k].aux1 == 3 && (memop->tag == RT_LD8 || memop->tag == RT_ST8))) && memop->s1 == tad;
            if (is_m && v6_is_pure_op_tag(mid->tag)) {
                Live256 md, mu; raw_op_defs_uses(rp, mid, &md, &mu);
                if (!lv_get(&mu, tsh) && !lv_get(&mu, tad) && !lv_get(&md, tsh) && !lv_get(&md, tad) &&
                    !lv_get(&md, idx_s) && !lv_get(&md, base_s)) {
                    RawOp s0 = bb_seq[k], s1 = bb_seq[k+1], m0 = bb_seq[k+2];
                    bb_seq[k] = m0; bb_seq[k+1] = s0; bb_seq[k+2] = s1;
                }
            }
        }
    }
}

static size_t v6_try_w5_peep(const RawOp *seq, const Live256 *lv, size_t i, size_t n, uint8_t sink, UOp *u) {
    const RawOp *r0 = &seq[i];
    if (i + 8 < n && r0->tag == RT_SEXT && r0->aux1 == 32 && r0->mask == ~0ULL &&
        seq[i+1].tag == RT_ASHRI && seq[i+1].aux1 == 63 && seq[i+1].aux2 == 0 && seq[i+1].mask == ~0ULL && seq[i+1].s1 == r0->s0 &&
        seq[i+2].tag == RT_XOR && seq[i+2].mask == ~0ULL && ((seq[i+2].s1 == r0->s0 && seq[i+2].s2 == seq[i+1].s0) || (seq[i+2].s2 == r0->s0 && seq[i+2].s1 == seq[i+1].s0)) &&
        seq[i+3].tag == RT_SUBM && seq[i+3].mask == ~0ULL && seq[i+3].s1 == seq[i+2].s0 && seq[i+3].s2 == seq[i+1].s0 &&
        r0->s0 != seq[i+1].s0 &&
        seq[i+4].tag == RT_ADDM && seq[i+4].mask == ~0ULL && ((seq[i+4].s1 == seq[i+3].s0) ^ (seq[i+4].s2 == seq[i+3].s0)) &&
        seq[i+5].tag == RT_LD1 && (seq[i+5].mask & 0xffULL) == 0xffULL && seq[i+5].s1 == seq[i+4].s0 &&
        seq[i+6].tag == RT_SEXT && seq[i+6].aux1 == 56 && seq[i+6].mask == ~0ULL && seq[i+6].s1 == seq[i+5].s0 &&
        seq[i+7].tag == RT_XOR && seq[i+7].mask == ~0ULL && ((seq[i+7].s1 == seq[i+6].s0 && seq[i+7].s2 == seq[i+1].s0) || (seq[i+7].s2 == seq[i+6].s0 && seq[i+7].s1 == seq[i+1].s0)) &&
        seq[i+8].tag == RT_SUBM && seq[i+8].mask == ~0ULL && seq[i+8].s1 == seq[i+7].s0 && seq[i+8].s2 == seq[i+1].s0) {
        uint16_t res_s = seq[i+8].s0, sx_s = r0->s0, m_s = seq[i+1].s0, ad_s = seq[i+4].s0;
        uint16_t vb_s = (seq[i+4].s1 == seq[i+3].s0) ? seq[i+4].s2 : seq[i+4].s1;
        int m_safe = (m_s != seq[i+2].s0 && m_s != seq[i+3].s0 && m_s != ad_s &&
                      m_s != seq[i+5].s0 && m_s != seq[i+6].s0 && m_s != seq[i+7].s0);
        int dead_ok = m_safe &&
                      (!lv_get(&lv[i+8], seq[i+2].s0) || seq[i+2].s0 == res_s || seq[i+2].s0 == ad_s) &&
                      (!lv_get(&lv[i+8], seq[i+3].s0) || seq[i+3].s0 == res_s || seq[i+3].s0 == ad_s) &&
                      (!lv_get(&lv[i+8], seq[i+5].s0) || seq[i+5].s0 == res_s) &&
                      (!lv_get(&lv[i+8], seq[i+6].s0) || seq[i+6].s0 == res_s) &&
                      (!lv_get(&lv[i+8], seq[i+7].s0) || seq[i+7].s0 == res_s) &&
                      (!lv_get(&lv[i+8], sx_s) || sx_s == res_s || (sx_s != ad_s && sx_s != m_s)) &&
                      vb_s != sx_s && vb_s != m_s && vb_s != seq[i+3].s0 && vb_s != seq[i+2].s0;
        if (dead_ok) {
            u->fb_fn = h_c_abs32_ld1_cneg; u->fb_slots = 1; u->fb_broff = -1; u->out_slot = (uint8_t)res_s;
            u->payload[0] = (uint8_t)res_s; u->payload[1] = (uint8_t)r0->s1; u->payload[2] = (uint8_t)vb_s;
            u->payload[3] = (lv_get(&lv[i+8], sx_s) && sx_s != res_s) ? (uint8_t)sx_s : sink;
            u->payload[4] = (lv_get(&lv[i+8], m_s) && m_s != res_s) ? (uint8_t)m_s : sink;
            u->payload[5] = (lv_get(&lv[i+8], ad_s) && ad_s != res_s) ? (uint8_t)ad_s : sink;
            return 9;
        }
    }
    if (i + 3 < n && r0->tag == RT_CMPI && seq[i+1].tag == RT_CMPI && seq[i+2].tag == RT_AND && (seq[i+2].mask & 1ULL) == 1ULL &&
        (seq[i+3].tag == RT_JNZ || ((seq[i+3].tag == RT_JEQI || seq[i+3].tag == RT_JNEI) && seq[i+3].imm == 0)) &&
        r0->s1 == seq[i+1].s1 && r0->s0 != r0->s1 && seq[i+1].s0 != r0->s1 && r0->s0 != seq[i+1].s0 &&
        ((seq[i+2].s1 == r0->s0 && seq[i+2].s2 == seq[i+1].s0) || (seq[i+2].s2 == r0->s0 && seq[i+2].s1 == seq[i+1].s0)) &&
        seq[i+3].s0 == seq[i+2].s0 &&
        !lv_get(&lv[i+3], r0->s0) && !lv_get(&lv[i+3], seq[i+1].s0) && !lv_get(&lv[i+3], seq[i+2].s0)) {
        int64_t lo = -1, hi = -1;
        for (int k2 = 0; k2 < 2; k2++) {
            const RawOp *rc = (k2 == 0) ? r0 : &seq[i+1];
            if (rc->aux1 == 2 && rc->imm < 256) hi = (int64_t)rc->imm;
            else if (rc->aux1 == 3 && rc->imm < 255) hi = (int64_t)rc->imm + 1;
            else if (rc->aux1 == 5 && rc->imm < 256) lo = (int64_t)rc->imm;
            else if (rc->aux1 == 4 && rc->imm < 255) lo = (int64_t)rc->imm + 1;
        }
        if (lo >= 0 && hi > lo && (hi - lo) < 256) {
            u->kind = UK_J_RANGE8; u->payload[0] = (uint8_t)r0->s1; u->payload[1] = (uint8_t)lo;
            u->payload[2] = (uint8_t)(hi - lo); u->payload[3] = (seq[i+3].tag == RT_JEQI) ? 1 : 0;
            u->br_tgt = seq[i+3].tgt;
            return 4;
        }
    }
    if (i + 4 < n && r0->tag == RT_CMPI && r0->aux1 == 0 && r0->imm < 256 &&
        (seq[i+1].tag == RT_SUBI || seq[i+1].tag == RT_ADDI) && seq[i+1].mask == ~0ULL && seq[i+1].s1 == r0->s1 &&
        r0->s0 != r0->s1 && seq[i+1].s0 != r0->s1 && seq[i+1].s0 != r0->s0 && seq[i+2].s0 != r0->s0 &&
        seq[i+2].tag == RT_CMPI && seq[i+2].aux1 == 2 && seq[i+2].imm < 128 && seq[i+2].s1 == seq[i+1].s0 &&
        seq[i+3].tag == RT_OR && (seq[i+3].mask & 1ULL) == 1ULL && ((seq[i+3].s1 == r0->s0 && seq[i+3].s2 == seq[i+2].s0) || (seq[i+3].s2 == r0->s0 && seq[i+3].s1 == seq[i+2].s0)) &&
        (seq[i+4].tag == RT_JNZ || ((seq[i+4].tag == RT_JEQI || seq[i+4].tag == RT_JNEI) && seq[i+4].imm == 0)) &&
        seq[i+4].s0 == seq[i+3].s0 &&
        !lv_get(&lv[i+4], r0->s0) && !lv_get(&lv[i+4], seq[i+1].s0) && !lv_get(&lv[i+4], seq[i+2].s0) && !lv_get(&lv[i+4], seq[i+3].s0)) {
        uint64_t lo = (seq[i+1].tag == RT_SUBI) ? seq[i+1].imm : (0ULL - seq[i+1].imm);
        if (lo < 256) {
            uint8_t inv = (seq[i+4].tag == RT_JEQI) ? 1 : 0;
            u->kind = UK_J_WS8; u->payload[0] = (uint8_t)r0->s1; u->payload[1] = (uint8_t)r0->imm;
            u->payload[2] = (uint8_t)lo; u->payload[3] = (uint8_t)(((uint8_t)seq[i+2].imm << 1) | inv);
            u->br_tgt = seq[i+4].tgt;
            return 5;
        }
    }
    if (i + 5 < n && r0->tag == RT_CMPI && seq[i+1].tag == RT_CMPI && seq[i+2].tag == RT_AND && (seq[i+2].mask & 1ULL) == 1ULL &&
        seq[i+3].tag == RT_CMPI && seq[i+3].aux1 == 0 && seq[i+3].imm < 256 && seq[i+3].s1 == r0->s1 &&
        r0->s1 == seq[i+1].s1 && r0->s0 != r0->s1 && seq[i+1].s0 != r0->s1 && r0->s0 != seq[i+1].s0 &&
        seq[i+2].s0 != r0->s1 && seq[i+3].s0 != seq[i+2].s0 &&
        ((seq[i+2].s1 == r0->s0 && seq[i+2].s2 == seq[i+1].s0) || (seq[i+2].s2 == r0->s0 && seq[i+2].s1 == seq[i+1].s0)) &&
        seq[i+4].tag == RT_OR && (seq[i+4].mask & 1ULL) == 1ULL && ((seq[i+4].s1 == seq[i+2].s0 && seq[i+4].s2 == seq[i+3].s0) || (seq[i+4].s2 == seq[i+2].s0 && seq[i+4].s1 == seq[i+3].s0)) &&
        (seq[i+5].tag == RT_JNZ || ((seq[i+5].tag == RT_JEQI || seq[i+5].tag == RT_JNEI) && seq[i+5].imm == 0)) &&
        seq[i+5].s0 == seq[i+4].s0 &&
        !lv_get(&lv[i+5], r0->s0) && !lv_get(&lv[i+5], seq[i+1].s0) && !lv_get(&lv[i+5], seq[i+2].s0) &&
        !lv_get(&lv[i+5], seq[i+3].s0) && !lv_get(&lv[i+5], seq[i+4].s0)) {
        int64_t lo = -1, hi = -1;
        for (int k2 = 0; k2 < 2; k2++) {
            const RawOp *rc = (k2 == 0) ? r0 : &seq[i+1];
            if (rc->aux1 == 2 && rc->imm < 256) hi = (int64_t)rc->imm;
            else if (rc->aux1 == 3 && rc->imm < 255) hi = (int64_t)rc->imm + 1;
            else if (rc->aux1 == 5 && rc->imm < 256) lo = (int64_t)rc->imm;
            else if (rc->aux1 == 4 && rc->imm < 255) lo = (int64_t)rc->imm + 1;
        }
        if (lo >= 0 && hi > lo && (hi - lo) < 128) {
            uint8_t inv = (seq[i+5].tag == RT_JEQI) ? 1 : 0;
            u->kind = UK_J_WS8; u->payload[0] = (uint8_t)r0->s1; u->payload[1] = (uint8_t)seq[i+3].imm;
            u->payload[2] = (uint8_t)lo; u->payload[3] = (uint8_t)(((uint8_t)(hi - lo) << 1) | inv);
            u->br_tgt = seq[i+5].tgt;
            return 6;
        }
    }
    return 0;
}
"""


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
    span_start, span_end, op_var, arms, fallback_body = _parse_dispatch_ladder(
        func_body, min_arms=min_arms, src=src
    )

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
        m_safe = SAFE_FUNC_DEF_RE.search(out_src, target.start())
        if m_safe:
            sparams = [p[1] for p in _parse_params(m_safe.group(2))]
            shook = (
                f"\n  {{ lean_object *_v6_fr = p64_v6_run_safe_fast("
                f"{sparams[0]}, {sparams[1]}, {sparams[2]}, {sparams[3]}, {sparams[4]}, {sparams[5]}); "
                f"if (_v6_fr) return _v6_fr; }}\n"
            )
            out_src = out_src[: m_safe.end()] + shook + out_src[m_safe.end() :]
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
        m_start = re.search(r"\b_start\s*:", func_body[:span_start])
        pro_start = m_start.end() if m_start else 0
        if m_uget.start() < pro_start:
            raise ValueError("threaded256 requires opcode uget inside `_start:` loop prologue")
        prologue = re.sub(r"/\*.*?\*/|//[^\n]*", "", func_body[pro_start:span_start], flags=re.S)
        prologue = prologue.replace("{", "").replace("}", "")
        uget_stmt_re = re.compile(
            rf"^{re.escape(op_var)}\s*=\s*lean_byte_array_uget\(\s*"
            rf"{re.escape(m_uget.group(1).strip())}\s*,\s*{re.escape(m_uget.group(2).strip())}\s*\)$"
        )
        decl_re = re.compile(
            r"^(?:const\s+)?(?:(?:un)?signed\s+)?(?:uint(?:8|16|32|64)_t|int(?:8|16|32|64)_t|size_t|int|lean_object)"
            r"(?:\s*\*+\s*|\s+)(?:\*+\s*)?[A-Za-z_][A-Za-z0-9_]*(?:\s*,\s*(?:\*+\s*)?[A-Za-z_][A-Za-z0-9_]*)*$"
        )
        for stmt in (s.strip() for s in prologue.split(";")):
            if not stmt or uget_stmt_re.match(stmt) or decl_re.match(stmt):
                continue
            raise ValueError(f"threaded256 rejected impure `_start` prologue statement `{stmt}`")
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
    """Read `moreLeancArgs` for `LeanQbePack64VM` from `lakefile.toml` (or V6 defaults)."""
    if mode in ("v6-arm64-v2", "v6-arm64"):
        return ["-O2", "-DNDEBUG"]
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
        help="Dispatch mode: 256/threaded256/switch256/128/auto or v6/v6-zen5/v6-arm64-v2/v6-arm64/v6-arm64-k8/v6-auto",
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

    summary = (
        f"({stats.func_name}; mode={stats.mode}, op_var={stats.op_var}, "
        f"arms={stats.num_arms}, table={stats.table_size}, pcByte={stats.is_pc_byte}, "
        f"cold_255={stats.has_cold_255}, inlined_jps={stats.inlined_jps})"
    )
    if args.check:
        print(f"opt_pack64_c: check OK {summary}")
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
        print(f"opt_pack64_c: built {obj_export.name} {summary}")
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
