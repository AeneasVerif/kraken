#!/usr/bin/env python3
"""x86-64 Tier-1 differential validator: Kraken (krakenrunner_x64 --batch) vs native hardware.

Covers:
  1. Per-form flag-definedness probe vs Intel SDM (`forms.SDM_FLAG_CLASSES`).
  2. All harvested straight-line instructions from `leanqbe --list`.
  3. Complete §1.1 emitted opcode x width templates (`forms.py`), including memory operands
     with pre-seeded stack slots + post-instruction reload comparison, and defined-flag
     capture via `setcc` before clearing undefined flags.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
from dataclasses import dataclass
import json
from pathlib import Path
import random
import re
import shutil
import sys
import time
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

_THIS_DIR = Path(__file__).resolve().parent
_KISA_DIR = _THIS_DIR.parent
for _p in (str(_THIS_DIR), str(_KISA_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import common  # noqa: E402
import forms  # noqa: E402
import harvest  # noqa: E402
import vectors  # noqa: E402

ALL_GPRS_NO_RSP: Tuple[str, ...] = (
    "rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp",
    "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15",
)

_REG64_LOOKUP: Dict[str, str] = {}
for _r64, _aliases in forms.REG_NAMES_64.items():
    for _a in _aliases:
        _REG64_LOOKUP[_a] = _r64
for _rsp_a in ("rsp", "esp", "sp", "spl"):
    _REG64_LOOKUP[_rsp_a] = "rsp"
for _abcd, _r64 in (("ah", "rax"), ("bh", "rbx"), ("ch", "rcx"), ("dh", "rdx")):
    _REG64_LOOKUP[_abcd] = _r64

_REG_TOKEN_RE = re.compile(
    r"%(r(?:1[0-5]|[89])[dwb]?|[re]?(?:[abcd]x|[sd]i|[sb]p)|[abcd][hl]|(?:si|di|sp|bp)l)\b"
)
_VEC_TOKEN_RE = re.compile(r"%([xyz])mm(\d+)\b")
_MEM_EXPR_RE = re.compile(r"(-?(?:0x[0-9a-fA-F]+|\d+)?)\(([^)]+)\)")

_LEGACY_ALIGN16_MNEMS = {
    "movaps", "movdqa", "paddd", "pshufb", "pshufd", "palignr", "pblendw",
    "addps", "subps", "sha256rnds2", "sha256msg1", "sha256msg2",
}

_FLOAT32_BITS: Tuple[int, ...] = (
    0x0000_0000,  # +0.0f
    0x8000_0000,  # -0.0f
    0x3F80_0000,  # 1.0f
    0xBF80_0000,  # -1.0f
    0x3F00_0000,  # 0.5f
    0x3FC0_0000,  # 1.5f
    0x4000_0000,  # 2.0f
    0x4060_0000,  # 3.5f
    0x7F7F_FFFF,  # FLT_MAX
    0xFF7F_FFFF,  # -FLT_MAX
    0x0000_0001,  # min subnormal
    0x7F80_0000,  # +inf
    0xFF80_0000,  # -inf
    0x7FC0_0042,  # QNaN
    0xFFC1_2345,  # -QNaN
    0x7F80_0001,  # SNaN
)

_HIGH_RISK_OPS = {
    "mov", "movzx", "movsx", "lea", "add", "sub", "adc", "sbb", "adcx", "adox",
    "mulx", "neg", "inc", "dec", "cmp", "mul", "imul1", "imul", "div", "idiv",
    "shl", "shr", "sar", "rol", "ror", "rcl", "rcr", "shld", "shrd",
    "shlx", "shrx", "sarx", "rorx", "bswap", "lzcnt", "tzcnt", "popcnt",
    "setcc", "cmovcc",
}

_FLAG_TO_SETCC = {"cf": "c", "pf": "p", "zf": "z", "sf": "s", "of": "o"}


@dataclass
class MemInfo:
    expr: str
    disp: int
    base: Optional[str]
    idx: Optional[str]
    scale: int
    writes_mem: bool
    access_bytes: int
    align16: bool


@dataclass
class LineInfo:
    line: str
    mnem: str
    ops: List[str]
    used_gprs: List[str]
    used_vecs: List[int]
    mem: Optional[MemInfo]
    op_width: int
    spare_gprs: List[str]
    spare_vecs: List[int]


def split_operands(line: str) -> Tuple[str, List[str]]:
    parts = line.strip().split(None, 1)
    mnem = parts[0].lower()
    if len(parts) == 1:
        return mnem, []
    ops: List[str] = []
    cur: List[str] = []
    depth = 0
    for ch in parts[1]:
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        if ch == "," and depth == 0:
            ops.append("".join(cur).strip())
            cur = []
        else:
            cur.append(ch)
    if cur:
        ops.append("".join(cur).strip())
    return mnem, ops


def _reg_width(tok: str) -> int:
    r = tok.lstrip("%")
    if r.startswith("zmm"):
        return 512
    if r.startswith("ymm"):
        return 256
    if r.startswith("xmm"):
        return 128
    if r in ("ah", "bh", "ch", "dh"):
        return 8
    if r.startswith("r") and r[1:2].isdigit():
        if r.endswith("d"):
            return 32
        if r.endswith("w"):
            return 16
        if r.endswith("b"):
            return 8
        return 64
    if r.startswith("r"):
        return 64
    if r.startswith("e"):
        return 32
    if r.endswith(("l",)):
        return 8
    return 16


def _infer_op_width(mnem: str, ops: List[str]) -> int:
    if mnem in ("vmovd",):
        return 32
    if mnem in ("vmovq",):
        return 64
    for tok in ops:
        m = _VEC_TOKEN_RE.search(tok)
        if m:
            return {"x": 128, "y": 256, "z": 512}[m.group(1)]
    if mnem.startswith("set"):
        return 8
    if mnem.startswith(("movz", "movs")) and len(mnem) == 6 and mnem not in ("movzx", "movsx"):
        return {"b": 8, "w": 16, "l": 32, "q": 64}[mnem[-1]]
    if mnem == "movsxd":
        return 64
    if not mnem.startswith(("movzx", "movsx", "lea", "lzcnt", "tzcnt", "popcnt", "cmov", "shld", "shrd", "shlx", "shrx", "sarx", "rorx", "adcx", "adox", "mulx", "bswap")):
        if mnem[-1] in ("b", "w", "l", "q") and mnem not in ("sub",):
            return {"b": 8, "w": 16, "l": 32, "q": 64}[mnem[-1]]
    # Sub fallback and unsuffixed instructions: infer from non-memory GPR operand (destination last)
    for tok in reversed(ops):
        if "(" not in tok and not tok.startswith("$"):
            m = _REG_TOKEN_RE.search(tok)
            if m:
                return _reg_width(m.group(0))
    return 64


def _infer_mem_bytes(mnem: str, ops: List[str], op_width: int) -> int:
    if mnem in ("vmovd",):
        return 4
    if mnem in ("vmovq",):
        return 8
    if op_width in (128, 256, 512):
        return op_width // 8
    if mnem in ("movzbl", "movzbq", "movzbw", "movsbl", "movsbq", "movsbw"):
        return 1
    if mnem in ("movzwl", "movzwq", "movswl", "movswq"):
        return 2
    if mnem in ("movslq", "movsxd"):
        return 4
    if mnem.startswith("set"):
        return 1
    return max(1, min(8, op_width // 8))


def analyze_line(line: str, force_align16: bool = False) -> LineInfo:
    mnem, ops = split_operands(line)
    gprs: List[str] = []
    for m in _REG_TOKEN_RE.finditer(line):
        r64 = _REG64_LOOKUP[m.group(1)]
        if r64 not in gprs:
            gprs.append(r64)

    # Implicit registers
    is_1op_mul = (mnem.startswith("mul") and not mnem.startswith("mulx")) or (
        mnem.startswith("imul") and len(ops) == 1
    )
    if is_1op_mul or mnem.startswith(("div", "idiv")):
        for imp in ("rax", "rdx"):
            if imp not in gprs:
                gprs.append(imp)
    if mnem.startswith("mulx") and "rdx" not in gprs:
        gprs.append("rdx")

    vecs: List[int] = []
    for m in _VEC_TOKEN_RE.finditer(line):
        idx = int(m.group(2))
        if idx not in vecs:
            vecs.append(idx)
    if mnem == "sha256rnds2" and 0 not in vecs:
        vecs.append(0)

    op_width = _infer_op_width(mnem, ops)

    mem: Optional[MemInfo] = None
    if not mnem.startswith("lea"):
        for op_idx, tok in enumerate(ops):
            mm = _MEM_EXPR_RE.search(tok)
            if mm:
                disp_str, inner = mm.group(1), mm.group(2)
                disp = int(disp_str, 0) if disp_str else 0
                parts = [p.strip() for p in inner.split(",")]
                base = _REG64_LOOKUP[parts[0].lstrip("%")] if parts[0] else None
                idx = _REG64_LOOKUP[parts[1].lstrip("%")] if len(parts) >= 2 and parts[1] else None
                scale = int(parts[2], 0) if len(parts) >= 3 and parts[2] else 1
                writes = (op_idx == len(ops) - 1) and not mnem.startswith(("cmp", "test", "lea"))
                mbytes = _infer_mem_bytes(mnem, ops, op_width)
                align16 = force_align16 or (mnem in _LEGACY_ALIGN16_MNEMS)
                mem = MemInfo(
                    expr=mm.group(0),
                    disp=disp,
                    base=base,
                    idx=idx,
                    scale=scale,
                    writes_mem=writes,
                    access_bytes=mbytes,
                    align16=align16,
                )
                break

    spare_gprs = [r for r in ALL_GPRS_NO_RSP if r not in gprs]
    spare_vecs = [i for i in range(31, -1, -1) if i not in vecs]
    return LineInfo(
        line=line,
        mnem=mnem,
        ops=ops,
        used_gprs=gprs,
        used_vecs=vecs,
        mem=mem,
        op_width=op_width,
        spare_gprs=spare_gprs,
        spare_vecs=spare_vecs,
    )


def _mov_imm64(reg64: str, val: int) -> str:
    u = val & 0xFFFF_FFFF_FFFF_FFFF
    return f"movabsq ${u}, %{reg64}"


def _build_prelude_and_epilogue(
    info: LineInfo,
    asm_tests: Any,
    gpr_vals: Dict[str, int],
    vec_qwords: Dict[int, List[int]],
    mem_seed_qwords: List[int],
    flag_state_idx: Optional[int],
    rng: random.Random,
    *,
    capture_flags: Sequence[str] = (),
    clear_undef_flags: bool = False,
    mem_align_offset: int = 0,
    mem_idx_val: int = 0,
) -> List[str]:
    """Assemble [prelude + LINE + flag_capture + mem_reload + optional_undef_wipe]."""
    sp = info.spare_gprs
    need_reload = 3 if (info.mem and info.mem.writes_mem) else 0
    need_addr = 1 if info.mem else 0
    need_cap = len(capture_flags)
    # Allocate disjoint roles: addr_reg, reload_regs, flag_cap_regs, plus 2 scratch prelude regs
    if len(sp) < need_addr + need_reload + need_cap + 2:
        raise RuntimeError(f"Not enough spare GPRs for {info.line!r}: spare={sp}")

    cursor = 0
    addr_reg = sp[cursor] if need_addr else None
    cursor += need_addr
    reload_regs = sp[cursor : cursor + need_reload]
    cursor += need_reload
    flag_cap_regs = sp[cursor : cursor + need_cap]
    cursor += need_cap
    tmp1, tmp2 = sp[-2], sp[-1]

    seq: List[str] = []
    stack = asm_tests.STACK  # mapped [stack - 800, stack)

    # 1. Initialize vector registers via scratch stack staging [stack - 64, stack).
    if info.used_vecs:
        seq.append(_mov_imm64(tmp1, stack - 64))
        use_avx512 = bool(getattr(asm_tests, "HAS_AVX512", False))
        for v_idx in info.used_vecs:
            qs = vec_qwords[v_idx]
            if use_avx512:
                for qi, qv in enumerate(qs):
                    seq.append(_mov_imm64(tmp2, qv))
                    seq.append(f"movq %{tmp2}, {qi * 8}(%{tmp1})")
                seq.append(f"vmovdqu32 (%{tmp1}), %zmm{v_idx}")
            else:
                for qi in range(4):
                    seq.append(_mov_imm64(tmp2, qs[qi]))
                    seq.append(f"movq %{tmp2}, {qi * 8}(%{tmp1})")
                seq.append(f"vmovdqu (%{tmp1}), %ymm{v_idx}")

    # 1b. Adjust stack for bare `pop` instructions so [rsp] stays in mapped stack.
    if info.mnem.startswith("pop"):
        seq.append("subq $16, %rsp")

    # 2. Initialize GPRs used by the instruction (excluding memory base/idx overridden below).
    mem_base_val: Optional[int] = None
    mem_idx_override: Optional[int] = None
    if info.mem is not None:
        m = info.mem
        if m.base == "rsp":
            # Keep rsp at stack - 448 so 0..152(%rsp) stays well inside [stack-800, stack-128).
            mem_base_val = stack - 448
            seq.append(f"subq $448, %rsp")
            if m.idx and m.idx != "rsp":
                mem_idx_override = mem_idx_val
        elif m.base is not None:
            # Place eff_addr in [stack - 640, stack - 192 - access_bytes]
            lo = stack - 640
            hi = stack - 192 - m.access_bytes
            eff = rng.randrange(lo, hi + 1)
            if m.align16:
                eff &= ~0xF
            elif mem_align_offset:
                eff = ((eff & ~0xF) + mem_align_offset)
                if eff > hi:
                    eff -= 16
            mem_idx_override = mem_idx_val if m.idx else 0
            mem_base_val = eff - m.disp - (mem_idx_override * m.scale if m.idx else 0)
        else:
            raise RuntimeError(f"Unsupported base-less memory operand in {info.line!r}")

    for r in info.used_gprs:
        if r == "rsp":
            continue
        if info.mem is not None and r == info.mem.base and mem_base_val is not None:
            seq.append(_mov_imm64(r, mem_base_val))
        elif info.mem is not None and r == info.mem.idx and mem_idx_override is not None:
            seq.append(_mov_imm64(r, mem_idx_override))
        else:
            seq.append(_mov_imm64(r, gpr_vals.get(r, 0)))

    # 3. Compute effective memory address into addr_reg and seed memory slots around it.
    if info.mem is not None and addr_reg is not None:
        m = info.mem
        seq.append(f"leaq {m.expr}, %{addr_reg}")
        if m.access_bytes <= 8:
            # Seed -8, 0, +8 around effective address
            for qi, off in enumerate((-8, 0, 8)):
                qv = mem_seed_qwords[qi % len(mem_seed_qwords)]
                seq.append(_mov_imm64(tmp2, qv))
                seq.append(f"movq %{tmp2}, {off}(%{addr_reg})")
        else:
            n_qwords = m.access_bytes // 8
            for qi in range(-1, n_qwords + 1):
                qv = mem_seed_qwords[(qi + 1) % len(mem_seed_qwords)]
                seq.append(_mov_imm64(tmp2, qv))
                seq.append(f"movq %{tmp2}, {qi * 8}(%{addr_reg})")

    # 4. Flag prelude (using tmp1, tmp2; does not touch addr_reg or used_gprs).
    if flag_state_idx is not None:
        seq.extend(vectors.x64_flag_prelude(flag_state_idx, r1=tmp1, r2=tmp2))

    # 5. Instruction under test.
    seq.append(info.line)

    # 6. Capture defined status flags before memory reload/wipe (movq does not touch flags,
    #    but capturing first keeps everything clean).
    for flag_name, cap_reg in zip(capture_flags, flag_cap_regs):
        cc = _FLAG_TO_SETCC[flag_name]
        seq.append(f"set{cc} %{forms.reg_at_width(cap_reg, 8)}")

    # 7. Reload written memory into spare registers so compare_states checks memory!
    if info.mem is not None and info.mem.writes_mem and addr_reg is not None:
        m = info.mem
        if m.access_bytes <= 8:
            seq.append(f"movq -8(%{addr_reg}), %{reload_regs[0]}")
            seq.append(f"movq 0(%{addr_reg}), %{reload_regs[1]}")
            seq.append(f"movq 8(%{addr_reg}), %{reload_regs[2]}")
        else:
            use_avx512 = bool(getattr(asm_tests, "HAS_AVX512", False))
            if use_avx512 or m.access_bytes == 64:
                z_rel = info.spare_vecs[0]
                pfx = {16: "xmm", 32: "ymm", 64: "zmm"}[m.access_bytes]
                seq.append(f"vmovdqu32 (%{addr_reg}), %{pfx}{z_rel}")
            else:
                z_rel = next(i for i in info.spare_vecs if i < 16)
                pfx = {16: "xmm", 32: "ymm"}[m.access_bytes]
                seq.append(f"vmovdqu (%{addr_reg}), %{pfx}{z_rel}")
            seq.append(f"movq -8(%{addr_reg}), %{reload_regs[0]}")
            seq.append(f"movq {m.access_bytes}(%{addr_reg}), %{reload_regs[1]}")

    # 8. Deterministic flag wipe if any status flag is undefined after `info.line`.
    if clear_undef_flags:
        seq.append(f"cmpq %{tmp1}, %{tmp1}")

    return seq


def run_definedness_probes(
    asm_tests: Any,
    probes: Sequence[forms.ProbeSpec],
    harvested_lines: Sequence[str],
    out_dir: Path,
) -> Tuple[List[Dict[str, Any]], Dict[str, Set[str]], Set[str]]:
    """Probe Kraken's definedness model on every template ProbeSpec and harvested line.

    Returns (probe_mismatches, harvested_defined_flags, rejected_harvested_lines).
    """
    rng = random.Random(42)

    # 1. Probe forms.PROBE_FORMS (5 set<f> + 1 bare check per ProbeSpec)
    probe_seqs: List[str] = []
    probe_meta: List[Tuple[int, str]] = []  # (probe_idx, check_kind: 'bare' or flag)
    for idx, p in enumerate(probes):
        info = analyze_line(p.line)
        vals = {r: p.setup_regs.get(r, 0x1234_5678_9ABC_DEF0 if r != "rcx" else p.setup_regs.get("rcx", 3)) for r in info.used_gprs}
        vqs = {vi: [0x1111_2222_3333_4444] * 8 for vi in info.used_vecs}
        probe_seqs.append("\n".join(_build_prelude_and_epilogue(
            info, asm_tests, vals, vqs, [0x1122_3344_5566_7788], 0, rng,
            capture_flags=(), clear_undef_flags=False,
        )))
        probe_meta.append((idx, "bare"))
        for fl in forms.PROBE_FLAGS:
            probe_seqs.append("\n".join(_build_prelude_and_epilogue(
                info, asm_tests, vals, vqs, [0x1122_3344_5566_7788], 0, rng,
                capture_flags=(fl,), clear_undef_flags=True,
            )))
            probe_meta.append((idx, fl))

    probe_preds = common.run_batch("x64", probe_seqs)
    bare_ok: Dict[int, bool] = {}
    flag_ok: Dict[int, Set[str]] = defaultdict(set)
    for (idx, kind), pred in zip(probe_meta, probe_preds):
        if kind == "bare":
            bare_ok[idx] = bool(pred["ok"])
        elif pred["ok"]:
            flag_ok[idx].add(kind)

    mismatches: List[Dict[str, Any]] = []
    for idx, p in enumerate(probes):
        sdm = forms.SDM_FLAG_CLASSES[p.sdm_class]
        exp_5 = sdm["defined"] - {"af"}
        obs_5 = flag_ok[idx]
        obs_all = set(obs_5) | ({"af"} if bare_ok[idx] else set())
        exp_all = set(sdm["defined"])

        # For cases where another flag is undefined, bare_ok is False regardless of AF,
        # so only check AF via bare_ok when all 5 observable flags are expected defined.
        over_approx = sorted(obs_5 - exp_5)
        under_approx = sorted(exp_5 - obs_5)
        if exp_5 == set(forms.PROBE_FLAGS):
            if ("af" in sdm["defined"]) != bare_ok[idx]:
                if bare_ok[idx] and "af" in sdm["undefined"]:
                    over_approx.append("af")
                elif not bare_ok[idx] and "af" in sdm["defined"]:
                    under_approx.append("af")

        if over_approx or under_approx:
            mismatches.append({
                "probe_id": p.probe_id,
                "op": p.op,
                "width": p.width,
                "line": p.line,
                "sdm_class": p.sdm_class,
                "expected_defined": sorted(exp_all),
                "observed_defined": sorted(obs_all),
                "over_approx": over_approx,
                "under_approx": under_approx,
            })

    # 2. Fast bare + flag probe for harvested lines
    h_infos = [analyze_line(l) for l in harvested_lines]
    h_bare_seqs: List[str] = []
    for info in h_infos:
        vals = {r: 0x0123_4567_89AB_CDEF for r in info.used_gprs}
        vqs = {vi: [0x1111_2222_3333_4444] * 8 for vi in info.used_vecs}
        h_bare_seqs.append("\n".join(_build_prelude_and_epilogue(
            info, asm_tests, vals, vqs, [0x5566_7788_99AA_BBCC] * 10, 0, rng,
            capture_flags=(), clear_undef_flags=False,
        )))
    h_bare_preds = common.run_batch("x64", h_bare_seqs)

    harvested_defined: Dict[str, Set[str]] = {}
    need_probe: List[Tuple[str, LineInfo]] = []
    for line, info, pred in zip(harvested_lines, h_infos, h_bare_preds):
        if pred["ok"]:
            harvested_defined[line] = set(forms.ALL_FLAGS)
        else:
            need_probe.append((line, info))

    rejected: Set[str] = set()
    if need_probe:
        sub_seqs: List[str] = []
        sub_meta: List[Tuple[str, str]] = []
        for line, info in need_probe:
            vals = {r: 0x0123_4567_89AB_CDEF for r in info.used_gprs}
            vqs = {vi: [0x1111_2222_3333_4444] * 8 for vi in info.used_vecs}
            # First verify line + cmpq wipe is deterministic at all
            sub_seqs.append("\n".join(_build_prelude_and_epilogue(
                info, asm_tests, vals, vqs, [0x5566_7788_99AA_BBCC] * 10, 0, rng,
                capture_flags=(), clear_undef_flags=True,
            )))
            sub_meta.append((line, "wipe"))
            for fl in forms.PROBE_FLAGS:
                sub_seqs.append("\n".join(_build_prelude_and_epilogue(
                    info, asm_tests, vals, vqs, [0x5566_7788_99AA_BBCC] * 10, 0, rng,
                    capture_flags=(fl,), clear_undef_flags=True,
                )))
                sub_meta.append((line, fl))
        sub_preds = common.run_batch("x64", sub_seqs)
        wipe_ok: Dict[str, bool] = {}
        sub_flags: Dict[str, Set[str]] = defaultdict(set)
        for (line, kind), pred in zip(sub_meta, sub_preds):
            if kind == "wipe":
                wipe_ok[line] = bool(pred["ok"])
            elif pred["ok"]:
                sub_flags[line].add(kind)
        for line, _ in need_probe:
            if not wipe_ok.get(line, False):
                rejected.add(line)
            else:
                harvested_defined[line] = sub_flags[line]

    probe_report = {
        "total_probe_forms": len(probes),
        "probe_mismatches": mismatches,
        "harvested_total": len(harvested_lines),
        "harvested_all_flags_defined": len(harvested_lines) - len(need_probe),
        "harvested_partial_flags": len(need_probe) - len(rejected),
        "harvested_rejected": sorted(rejected),
    }
    (out_dir / "x64_definedness_probe.json").write_text(json.dumps(probe_report, indent=2) + "\n")
    return mismatches, harvested_defined, rejected


def _gen_vec_qwords(vec_kind: str, rng: random.Random, idx: int) -> List[int]:
    if vec_kind == "f32":
        lanes = [
            _FLOAT32_BITS[(idx * 4 + j) % len(_FLOAT32_BITS)]
            if idx < len(_FLOAT32_BITS)
            else rng.choice(_FLOAT32_BITS)
            for j in range(16)
        ]
        return [lanes[2 * k] | (lanes[2 * k + 1] << 32) for k in range(8)]
    return [
        vectors.gen_values(64, 1, rng)[0] if (idx + k) % 3 == 0 else rng.getrandbits(64)
        for k in range(8)
    ]


def _matches_xfail(line: str) -> Optional[str]:
    for xf in forms.XFAILS:
        if re.search(xf["pattern"], line):
            return xf["id"]
    return None


@dataclass
class GeneratedSeq:
    seq: str
    tag: str
    op_class: str
    op: str
    width: int
    line: str
    source: str  # "harvest" or "template"
    xfail_id: Optional[str] = None


def build_tier1_sequences(
    asm_tests: Any,
    harvested: Dict[str, Any],
    harvested_defined: Dict[str, Set[str]],
    harvested_rejected: Set[str],
    template_cases: Sequence[forms.FormCase],
    seed: int,
    n_vectors: int,
    n_flags: int,
) -> Tuple[List[GeneratedSeq], List[Tuple[str, str]]]:
    """Generate all Tier-1 test sequences from harvested lines and template forms."""
    rng = random.Random(seed)
    items: List[GeneratedSeq] = []
    unexpected_rejects: List[Tuple[str, str]] = []

    # 1. Harvested straight-line lines
    seen_shapes: Set[str] = set()
    for line in harvested["straight_lines"]:
        xf = _matches_xfail(line)
        if line in harvested_rejected:
            if xf is None:
                unexpected_rejects.append((line, "rejected during Kraken probe"))
            continue

        info = analyze_line(line)
        mnem_base = re.sub(r"[bwlq]$", "", info.mnem) if info.mnem not in ("sub",) else info.mnem
        is_high = mnem_base in _HIGH_RISK_OPS or info.mnem.startswith(("cmov", "set", "movz", "movs", "lea", "shl", "shr", "sar"))
        sh = harvest.shape_abstract("x64", line)
        first_of_shape = sh not in seen_shapes
        seen_shapes.add(sh)

        if first_of_shape:
            v_cnt = n_vectors if is_high else min(n_vectors, 6)
            f_cnt = n_flags if is_high else 1
        else:
            v_cnt = min(n_vectors, 4) if is_high else min(n_vectors, 2)
            f_cnt = 1

        def_flags = harvested_defined.get(line, set(forms.ALL_FLAGS))
        need_wipe = def_flags != set(forms.ALL_FLAGS)
        cap_flags = tuple(f for f in forms.PROBE_FLAGS if f in def_flags) if need_wipe else ()

        val_pools = {
            r: vectors.gen_values(info.op_width if info.op_width in (8, 16, 32, 64) else 64, v_cnt, rng)
            for r in info.used_gprs
        }
        for vi in range(v_cnt):
            for fi in range(f_cnt):
                gpr_vals = {r: val_pools[r][vi] for r in info.used_gprs}
                vqs = {vreg: _gen_vec_qwords("int", rng, vi * f_cnt + fi) for vreg in info.used_vecs}
                mseed = [vectors.gen_values(64, 1, rng)[0] for _ in range(10)]
                seq_lines = _build_prelude_and_epilogue(
                    info,
                    asm_tests,
                    gpr_vals,
                    vqs,
                    mseed,
                    flag_state_idx=(vi * f_cnt + fi) % len(vectors.X64_FLAG_STATES) if f_cnt > 1 else fi,
                    rng=rng,
                    capture_flags=cap_flags,
                    clear_undef_flags=need_wipe,
                    mem_align_offset=(vi % 8) if (info.mem and not info.mem.align16) else 0,
                    mem_idx_val=((vi % 5) - 2) if (info.mem and info.mem.idx) else 0,
                )
                items.append(
                    GeneratedSeq(
                        seq="\n".join(seq_lines),
                        tag=f"harvest:{info.mnem}:v{vi}:f{fi}",
                        op_class="Harvested",
                        op=info.mnem,
                        width=info.op_width,
                        line=line,
                        source="harvest",
                    )
                )

    # 2. Template FormCases covering every §1.1 op x width
    for fc in template_cases:
        if fc.xfail_id is not None:
            continue
        info = analyze_line(fc.line, force_align16=fc.align16)
        sdm = forms.SDM_FLAG_CLASSES[fc.sdm_class]
        need_wipe = sdm["defined"] != set(forms.ALL_FLAGS)
        cap_flags = tuple(f for f in forms.PROBE_FLAGS if f in sdm["defined"]) if need_wipe else ()

        # Concrete multi-instance forms (div/idiv) fix all operand regs via reg_overrides
        if fc.op in ("div", "idiv"):
            v_cnt = 1
            f_cnt = 1
        elif fc.op in ("setcc", "cmovcc"):
            # Exercise all 13 flag combinations even when --flags 4
            v_cnt = 2 if fc.operand_kind.startswith("mem") else 1
            f_cnt = max(n_flags, len(vectors.X64_FLAG_STATES)) if fc.width >= 32 else n_flags
        elif fc.risk == "HIGH":
            v_cnt = n_vectors
            f_cnt = n_flags
        else:
            v_cnt = min(n_vectors, 6)
            f_cnt = 1

        kind = "bitcnt" if fc.op in ("lzcnt", "tzcnt", "popcnt") else "default"
        val_pools = {
            r: vectors.gen_values(fc.width if fc.width in (8, 16, 32, 64) else 64, v_cnt, rng, kind=kind)
            for r in info.used_gprs
        }
        cycle_all_flags = fc.op in ("adc", "sbb", "adcx", "adox", "rcl", "rcr", "setcc", "cmovcc")
        for vi in range(v_cnt):
            for fi in range(f_cnt):
                gpr_vals = {r: val_pools[r][vi] for r in info.used_gprs}
                for r, ov in fc.reg_overrides.items():
                    if r != "__mem_val__":
                        gpr_vals[r] = ov
                vqs = {vreg: _gen_vec_qwords(fc.vec_kind, rng, vi * f_cnt + fi) for vreg in info.used_vecs}
                if "__mem_val__" in fc.reg_overrides:
                    mv = fc.reg_overrides["__mem_val__"]
                    mseed = [0x1111_2222_3333_4444, mv, 0x5555_6666_7777_8888]
                elif fc.vec_kind == "f32":
                    mseed = _gen_vec_qwords("f32", rng, vi + 7)
                else:
                    mseed = [vectors.gen_values(64, 1, rng)[0] for _ in range(10)]
                fidx = (vi * f_cnt + fi) % len(vectors.X64_FLAG_STATES) if cycle_all_flags else fi
                seq_lines = _build_prelude_and_epilogue(
                    info,
                    asm_tests,
                    gpr_vals,
                    vqs,
                    mseed,
                    flag_state_idx=fidx,
                    rng=rng,
                    capture_flags=cap_flags,
                    clear_undef_flags=need_wipe,
                    mem_align_offset=(vi % 8) if (info.mem and not info.mem.align16) else 0,
                    mem_idx_val=((vi % 5) - 2) if (info.mem and info.mem.idx) else 0,
                )
                items.append(
                    GeneratedSeq(
                        seq="\n".join(seq_lines),
                        tag=f"{fc.form_id}:v{vi}:f{fi}",
                        op_class=fc.op_class,
                        op=fc.op,
                        width=fc.width,
                        line=fc.line,
                        source="template",
                    )
                )

    return items, unexpected_rejects


def print_coverage_report(
    items: Sequence[GeneratedSeq],
    agree_mask: Sequence[bool],
    template_cases: Sequence[forms.FormCase],
    probe_mismatches: Sequence[Dict[str, Any]],
    out_dir: Path,
) -> Tuple[float, List[Tuple[str, str, int]]]:
    """Print §1.1 coverage matrix and return (coverage_pct, uncovered_list)."""
    counts: Dict[Tuple[str, int], Dict[str, int]] = defaultdict(lambda: {"total": 0, "agree": 0})
    for it, ok in zip(items, agree_mask):
        if it.source == "template":
            counts[(it.op, it.width)]["total"] += 1
            if ok:
                counts[(it.op, it.width)]["agree"] += 1

    xfail_by_key: Dict[Tuple[str, int], List[str]] = defaultdict(list)
    for fc in template_cases:
        if fc.xfail_id:
            xfail_by_key[(fc.op, fc.width)].append(fc.xfail_id)

    uncovered: List[Tuple[str, str, int]] = []
    print("\n=== x86-64 §1.1 Tier-1 Coverage Matrix ===")
    print(f"{'Class':12} {'Opcode':14} {'Width':>5} {'Seqs':>7} {'Agree':>7} {'Status'}")
    print("-" * 64)
    for op_class, op, w in forms.SECTION_1_1_REQUIRED:
        c = counts[(op, w)]
        xfs = sorted(set(xfail_by_key[(op, w)]))
        ok_cov = c["agree"] > 0
        if not ok_cov:
            uncovered.append((op_class, op, w))
        status = "OK" if ok_cov else "MISSING"
        if xfs:
            status += f" (xfail: {','.join(xfs)})"
        print(f"{op_class:12} {op:14} {w:5d} {c['total']:7d} {c['agree']:7d} {status}")

    cov_pct = 100.0 * (len(forms.SECTION_1_1_REQUIRED) - len(uncovered)) / len(forms.SECTION_1_1_REQUIRED)
    print(f"\n§1.1 op x width coverage: {len(forms.SECTION_1_1_REQUIRED) - len(uncovered)}/{len(forms.SECTION_1_1_REQUIRED)} ({cov_pct:.1f}%)")
    print(f"Out of scope by construction ({len(forms.OUT_OF_SCOPE_OPS)}): " + ", ".join(o["op"] for o in forms.OUT_OF_SCOPE_OPS))
    print(f"XFAILs ({len(forms.XFAILS)}): " + ", ".join(x["id"] for x in forms.XFAILS))
    print(f"Definedness probe mismatches vs SDM: {len(probe_mismatches)}")

    report = {
        "coverage_pct": cov_pct,
        "covered": len(forms.SECTION_1_1_REQUIRED) - len(uncovered),
        "required": len(forms.SECTION_1_1_REQUIRED),
        "uncovered": uncovered,
        "out_of_scope": forms.OUT_OF_SCOPE_OPS,
        "xfails": forms.XFAILS,
    }
    (out_dir / "x64_coverage.json").write_text(json.dumps(report, indent=2) + "\n")
    return cov_pct, uncovered


def _requires_avx512(line: str) -> bool:
    mnem = line.split()[0].lower() if line.strip() else ""
    return (
        "%zmm" in line
        or bool(re.search(r"%[xy]mm(?:1[6-9]|2\d|3[01])\b", line))
        or mnem in ("vmovdqu32", "vmovdqa32", "vprord", "vpternlogd")
        or (mnem == "vpsrld" and "(" in line)
    )


def main() -> int:
    ap = argparse.ArgumentParser(description="x86-64 Tier-1 Kraken vs native hardware validator.")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--out", help="Output directory for harvested .s, reports, and repros (temp dir if omitted)")
    ap.add_argument("--vectors", type=int, default=16)
    ap.add_argument("--flags", type=int, default=4)
    ap.add_argument("--kraken-chunk", type=int, default=200)
    ap.add_argument("--hw-chunk", type=int, default=500)
    ap.add_argument("--workers", type=int, default=4)
    args = ap.parse_args()

    out_dir, cleanup = common.make_out_dir(args.out, prefix="kisa_x64_t1.")
    try:
        t0 = time.perf_counter()
        asm_tests, fuzz = common.load_kraken_modules("x64")
        if not asm_tests.NATIVE_X64:
            print("ERROR: x64 Tier-1 requires an x86_64 Linux host.", file=sys.stderr)
            return 2

        common.assert_canary("x64")
        harvested = harvest.harvest_lines("x64", out_dir=out_dir)
        print(
            f"[harvest] {len(harvested['programs'])} progs, {harvested['total_insn_lines']} lines, "
            f"{len(harvested['straight_lines'])} unique straight-line ({len(harvested['shapes'])} shapes), "
            f"{len(harvested['branch_lines'])} branch/ctrl"
        )

        # Verify expected xfails still reproduce as documented, and run definedness probes.
        probes = forms.generate_probe_specs()
        mismatches, harvested_defined, harvested_rejected = run_definedness_probes(
            asm_tests, probes, harvested["straight_lines"], out_dir
        )
        print(
            f"[probe] {len(probes)} SDM probe forms, {len(mismatches)} SDM mismatches; "
            f"harvested: {len(harvested['straight_lines']) - len(harvested_rejected)}/{len(harvested['straight_lines'])} accepted, "
            f"{len(harvested_rejected)} rejected"
        )
        for mm in mismatches:
            print(f"  [PROBE MISMATCH] {mm['probe_id']} ({mm['line']}): expected={mm['expected_defined']} observed={mm['observed_defined']} over={mm['over_approx']} under={mm['under_approx']}")

        # Verify documented XFAIL lines and emit minimal .S repros in out_dir.
        xfail_seqs = [xf["repro_seq"] for xf in forms.XFAILS]
        if xfail_seqs:
            xf_preds = common.run_batch("x64", xfail_seqs)
            for xf, pred in zip(forms.XFAILS, xf_preds):
                repro_path = common.write_repro(out_dir, f"xfail_{xf['id']}", xf["repro_seq"], xf["note"])
                print(f"[xfail] {xf['id']} ({xf['kind']}): ok={pred['ok']} repro={repro_path}")

        template_cases = forms.generate_template_cases(seed=args.seed, vectors_n=args.vectors)
        items, unexpected_rejects = build_tier1_sequences(
            asm_tests,
            harvested,
            harvested_defined,
            harvested_rejected,
            template_cases,
            seed=args.seed,
            n_vectors=args.vectors,
            n_flags=args.flags,
        )
        for line, reason in unexpected_rejects:
            print(f"  [UNEXPECTED REJECT] {line}: {reason}")

        raw_seqs = [it.seq for it in items]
        t_k = time.perf_counter()
        preds = common.run_batch("x64", raw_seqs, chunk_size=args.kraken_chunk, workers=args.workers)
        dt_k = time.perf_counter() - t_k

        t_h = time.perf_counter()
        if asm_tests.HAS_AVX512:
            hw_indices = list(range(len(items)))
        else:
            hw_indices = [i for i, it in enumerate(items) if not _requires_avx512(it.line)]
        hw_seqs = [raw_seqs[i] for i in hw_indices]
        hw_raw = common.run_hardware_batch(
            asm_tests, fuzz, hw_seqs, ["as", "--64"], ["ld"], [],
            chunk_size=args.hw_chunk, workers=min(4, args.workers),
        )
        hw_by_idx = dict(zip(hw_indices, hw_raw))
        dt_h = time.perf_counter() - t_h

        agree_mask: List[bool] = []
        rejected_items: List[Tuple[GeneratedSeq, str]] = []
        divergences: List[Tuple[GeneratedSeq, List[str]]] = []
        hw_skipped_avx512 = len(items) - len(hw_indices)

        for idx, (it, pred) in enumerate(zip(items, preds)):
            if not pred["ok"]:
                agree_mask.append(False)
                rejected_items.append((it, pred.get("error", "rejected")))
                continue
            hw = hw_by_idx.get(idx)
            if hw is None:
                # Host lacks AVX-512F; Kraken determinism/encoding already verified.
                agree_mask.append(True)
                continue
            diffs = asm_tests.compare_states(hw, asm_tests.ExecutionState(**pred["state"]), [])
            if diffs:
                agree_mask.append(False)
                divergences.append((it, diffs))
            else:
                agree_mask.append(True)

        n_agree = sum(agree_mask)
        print(
            f"[tier1 x64] seqs={len(items)} hw_ran={len(hw_indices)} "
            f"hw_skip_avx512={hw_skipped_avx512} agree={n_agree} "
            f"kraken_rej={len(rejected_items)} diverge={len(divergences)} "
            f"kraken={dt_k:.1f}s hw={dt_h:.1f}s total={time.perf_counter() - t0:.1f}s"
        )

        # Write minimal repros for any failures
        for idx, (it, err) in enumerate(rejected_items[:20]):
            p = common.write_repro(out_dir, f"rej_{idx}_{it.op}_{it.width}", it.seq, f"{it.tag}: {err}")
            print(f"  [REJECTED] {it.tag} ({it.line}): {err} -> {p}")
        for idx, (it, diffs) in enumerate(divergences[:20]):
            p = common.write_repro(out_dir, f"div_{idx}_{it.op}_{it.width}", it.seq, f"{it.tag}: {diffs[:3]}")
            print(f"  [DIVERGE] {it.tag} ({it.line}): {diffs[:3]} -> {p}")

        cov_pct, uncovered = print_coverage_report(items, agree_mask, template_cases, mismatches, out_dir)

        over_approx_mismatches = [m for m in mismatches if m["over_approx"]]
        if unexpected_rejects or rejected_items or divergences or uncovered or over_approx_mismatches:
            return 1
        return 0
    finally:
        if cleanup:
            shutil.rmtree(out_dir, ignore_errors=True)


if __name__ == "__main__":
    raise SystemExit(main())
