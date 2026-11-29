#!/usr/bin/env python3
"""Tier-1 AArch64 differential ISA validator: Kraken vs `qemu-aarch64`.

Runs both harvested `leanqbe-arm64` instructions (register-only and memory) and
hand-written `forms.py` templates covering every §1.2 emitted opcode × width across
seeded boundary/random register vectors, NZCV flag preludes, and memory reload checks.
"""

from __future__ import annotations

import argparse
import json
import os
import random
import re
import sys
import tempfile
import time
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parents[3]
for _p in (str(REPO_ROOT / "test"), str(REPO_ROOT / "test/kraken_isa")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from kraken_isa.arm64 import _bootstrap as _bs  # noqa: E402
from kraken_isa.arm64 import forms  # noqa: E402

try:
    from test.kraken_isa import common, vectors, harvest  # type: ignore  # noqa: E402
except ImportError:
    try:
        from kraken_isa import common, vectors, harvest  # type: ignore  # noqa: E402
    except ImportError:
        common, vectors, harvest = _bs.common, _bs.vectors, _bs.harvest


# Resolve helpers with safe fallback to `_bootstrap` if W1 shared modules differ in signature.
load_arm64_harness = getattr(common, "load_arm64_harness", _bs.load_arm64_harness)
assert_canary_arm64 = getattr(common, "assert_canary_arm64", _bs.assert_canary_arm64)
run_kraken_batch = getattr(common, "run_kraken_batch", _bs.run_kraken_batch)
run_hardware_arm64 = getattr(common, "run_hardware_arm64", _bs.run_hardware_arm64)
harvest_arm64 = getattr(harvest, "harvest_arm64", _bs.harvest_arm64)
select_nzcv_states = getattr(vectors, "select_nzcv_states", _bs.select_nzcv_states)
sample_values = getattr(vectors, "sample_values", _bs.sample_values)
sample_pairs = getattr(vectors, "sample_pairs", _bs.sample_pairs)
sample_triples = getattr(vectors, "sample_triples", _bs.sample_triples)

MEM_ARENA_OFFSET = 512  # STACK - 512 keeps [STACK - 544, STACK - 256) inside [STACK - 800, STACK)
SPARE_POOL = [f"x{i}" for i in range(19, 30)]

MEM_BRACKET_RE = re.compile(
    r"^\s*(?P<mn>[a-z0-9]+)\s+(?P<regs>[^,\[]+(?:,\s*[^,\[]+)?)\s*,\s*\[(?P<inside>[^\]]+)\](?P<post>.*)$",
    re.I,
)


@dataclass(frozen=True)
class SeqCase:
    op: str
    width: str
    source: str  # "harvest_reg" | "harvest_mem" | "template_reg" | "template_mem"
    line: str
    seq: str
    tag: str = ""
    emitted: bool = True


def emit_mov_imm64(reg: str, val: int) -> List[str]:
    """Load 64-bit unsigned integer into `reg` using minimal `movz`/`movk` without touching flags."""
    v = val & 0xFFFFFFFFFFFFFFFF
    out = [f"movz {reg}, #{v & 0xFFFF}, lsl #0"]
    for k in (1, 2, 3):
        chunk = (v >> (16 * k)) & 0xFFFF
        if chunk:
            out.append(f"movk {reg}, #{chunk}, lsl #{16 * k}")
    return out


def emit_flag_prelude(nzcv: int, scratch: str = "x27") -> List[str]:
    """Set exact 4-bit NZCV (`0..15`) without modifying any GPR."""
    return [
        f"subs xzr, {scratch}, {scratch}",
        f"ccmp {scratch}, {scratch}, #{nzcv}, ne",
    ]


def apply_mem_extend(val: int, extend: str, shift: int) -> int:
    """Compute exact 64-bit `(extend(val) << shift) mod 2^64` matching AArch64 `[Xn, Rm, ext #sh]`."""
    ext_l = extend.lower()
    if ext_l == "uxtw":
        e = val & 0xFFFFFFFF
    elif ext_l == "sxtw":
        v32 = val & 0xFFFFFFFF
        e = v32 - (1 << 32) if (v32 & (1 << 31)) else v32
    elif ext_l in ("uxtx", "lsl"):
        e = val & 0xFFFFFFFFFFFFFFFF
    elif ext_l == "sxtx":
        v64 = val & 0xFFFFFFFFFFFFFFFF
        e = v64 - (1 << 64) if (v64 & (1 << 63)) else v64
    else:
        raise ValueError(f"Unknown mem extend: {extend}")
    return (e << shift) & 0xFFFFFFFFFFFFFFFF


def _pick_spares(used_regs: Sequence[str], count: int) -> List[str]:
    used = {r.lower() for r in used_regs}
    spares = [r for r in SPARE_POOL if r not in used]
    if len(spares) < count:
        for i in range(30):
            cand = f"x{i}"
            if cand not in used and cand not in spares:
                spares.append(cand)
            if len(spares) >= count:
                break
    return spares[:count]


def _seed_memory_block(
    seed_base: int,
    pat0: int,
    pat1: int,
    ptr_reg: str,
    val0_reg: str,
    val1_reg: str,
) -> List[str]:
    """Seed 48 bytes `[seed_base, seed_base + 48)` with varied patterns via `stp`."""
    ins = []
    ins.extend(emit_mov_imm64(ptr_reg, seed_base))
    ins.extend(emit_mov_imm64(val0_reg, pat0))
    ins.extend(emit_mov_imm64(val1_reg, pat1))
    ins.append(f"stp {val0_reg}, {val1_reg}, [{ptr_reg}, #0]")
    ins.append(f"stp {val0_reg}, {val1_reg}, [{ptr_reg}, #16]")
    ins.append(f"stp {val1_reg}, {val0_reg}, [{ptr_reg}, #32]")
    return ins


def _reload_memory_block(seed_base: int, ptr_reg: str, out_regs: Sequence[str]) -> List[str]:
    """Reload `[seed_base, seed_base + 48)` into 6 spare GPRs so memory stores are checked."""
    assert len(out_regs) == 6
    ins = emit_mov_imm64(ptr_reg, seed_base)
    ins.append(f"ldp {out_regs[0]}, {out_regs[1]}, [{ptr_reg}, #0]")
    ins.append(f"ldp {out_regs[2]}, {out_regs[3]}, [{ptr_reg}, #16]")
    ins.append(f"ldp {out_regs[4]}, {out_regs[5]}, [{ptr_reg}, #32]")
    return ins


def _pack_mem_pattern(v: int, access_bytes: int, lane_off: int) -> int:
    """Place boundary value `v` at byte offset `lane_off` while keeping neighbors distinct."""
    mask = (1 << (8 * access_bytes)) - 1
    base_pat = 0xA5965A693C2D1E0F
    shift = (lane_off & 7) * 8
    cleared = base_pat & ~((mask << shift) & 0xFFFFFFFFFFFFFFFF)
    return cleared | (((v & mask) << shift) & 0xFFFFFFFFFFFFFFFF)


def _gen_reg_form_cases(
    form: forms.RegForm,
    rng: random.Random,
    n_vectors: int,
    nzcvs: Sequence[int],
) -> List[SeqCase]:
    vec_n = n_vectors if form.risk == "HIGH" else min(n_vectors, 6)
    flag_list = nzcvs if form.use_flags else (nzcvs[0],)

    n_regs = len(form.init_regs)
    if n_regs == 0:
        tuples: List[Tuple[int, ...]] = [()]
    elif n_regs == 1:
        tuples = [(v,) for v in sample_values(rng, vec_n, form.vec_kind, 64 if form.width == "W64" else 32)]
    elif n_regs == 2:
        tuples = list(sample_pairs(rng, vec_n, form.vec_kind, 64 if form.width == "W64" else 32))
    else:
        triples = sample_triples(rng, vec_n, form.vec_kind, 64 if form.width == "W64" else 32)
        if n_regs == 3:
            tuples = list(triples)
        else:
            extra = sample_values(rng, vec_n, form.vec_kind, 64 if form.width == "W64" else 32)
            tuples = [(*t, extra[i]) for i, t in enumerate(triples)]

    cases: List[SeqCase] = []
    for vec in tuples:
        reg_pre: List[str] = ["sub sp, sp, #384"] if form.sp_init else []
        for r, v in zip(form.init_regs, vec):
            reg_pre.extend(emit_mov_imm64(r, v))
        for nzcv in flag_list:
            seq_lines = reg_pre + emit_flag_prelude(nzcv) + [form.line]
            cases.append(SeqCase(
                op=form.op,
                width=form.width,
                source="template_reg",
                line=form.line,
                seq="\n".join(seq_lines),
                tag=f"{form.tag}:nzcv={nzcv}",
                emitted=form.emitted,
            ))
    return cases


def _gen_mem_form_cases(
    form: forms.MemForm,
    rng: random.Random,
    n_vectors: int,
    stack_addr: int,
) -> List[SeqCase]:
    mem_base = stack_addr - MEM_ARENA_OFFSET  # STACK - 512, 16-byte aligned
    vec_n = min(n_vectors, 16) if form.risk == "HIGH" else min(n_vectors, 6)
    vals = sample_values(rng, vec_n, "extend" if form.op in ("LDRSB", "LDRSH", "LDRSW") else "general",
                         64 if form.width == "W64" else 32)
    idx_choices = [0, 1, 2, 0xDEADBEEF00000001, 0xDEADBEEF80000001, 0xFFFFFFFF, 0xFFFFFFFE, 0x80000000]
    cases: List[SeqCase] = []

    for i, v in enumerate(vals):
        if form.is_lit_pool:
            pre = emit_mov_imm64("x0", v)
            cases.append(SeqCase(
                op=form.op, width=form.width, source="template_mem",
                line=form.line, seq="\n".join(pre + [form.line]),
                tag=f"{form.mode}:{form.tag}", emitted=form.emitted,
            ))
            continue

        # Vary byte alignment offset for byte/halfword/unscaled accesses.
        lane_off = (i % 4) if form.access_bytes == 1 else ((i % 2) * 2 if form.access_bytes == 2 else 0)
        if form.is_sp:
            # SP must remain 16-byte aligned; seed [mem_base - 16, mem_base + 32) so pre -16, base 0, and +16 all hit seeded bytes.
            seed_base = mem_base - 16
            pat0 = _pack_mem_pattern(v, min(form.access_bytes, 8), 0)
            pat1 = _pack_mem_pattern(v ^ 0x5555555555555555, min(form.access_bytes, 8), 0)
            pre = _seed_memory_block(seed_base, pat0, pat1, "x26", "x24", "x25")
            pre.append(f"sub sp, sp, #{MEM_ARENA_OFFSET}")
        else:
            target_addr = mem_base + 16 + lane_off
            seed_base = mem_base  # covers [mem_base, mem_base + 48): -16 .. +32 around target
            pat0 = _pack_mem_pattern(v, min(form.access_bytes, 8), lane_off)
            pat1 = _pack_mem_pattern(~v & 0xFFFFFFFFFFFFFFFF, min(form.access_bytes, 8), lane_off)
            pre = _seed_memory_block(seed_base, pat0, pat1, "x26", "x24", "x25")

            if form.idx_reg is not None:
                idx_val = idx_choices[i % len(idx_choices)]
                eff_idx = apply_mem_extend(idx_val, form.idx_extend or "uxtx", form.idx_shift)
                base_val = (target_addr - eff_idx) & 0xFFFFFFFFFFFFFFFF
                pre.extend(emit_mov_imm64(form.idx_reg, idx_val))
                pre.extend(emit_mov_imm64(form.base_reg, base_val))
            elif form.writeback == "post":
                pre.extend(emit_mov_imm64(form.base_reg, target_addr))
            else:
                pre.extend(emit_mov_imm64(form.base_reg, (target_addr - form.imm_offset) & 0xFFFFFFFFFFFFFFFF))

        for r in form.init_regs:
            val_r = (v ^ 0x1111111111111111) if r == "x1" else (0xDEADBEEFCAFEBABE if not form.is_write else v)
            pre.extend(emit_mov_imm64(r, val_r))

        epi = _reload_memory_block(seed_base, "x26", [f"x{k}" for k in range(20, 26)]) if form.is_write else []
        cases.append(SeqCase(
            op=form.op, width=form.width, source="template_mem",
            line=form.line, seq="\n".join(pre + [form.line] + epi),
            tag=form.mode, emitted=form.emitted,
        ))
    return cases


def _gen_harvest_reg_cases(
    lines: Sequence[str],
    rng: random.Random,
    n_vectors: int,
    nzcvs: Sequence[int],
) -> List[SeqCase]:
    all_gprs = [f"x{i}" for i in range(31)]
    cases: List[SeqCase] = []
    for line in lines:
        op, w = forms.classify_line(line)
        used = forms.extract_gpr_nums(line, include_sp=False) or all_gprs[:2]
        is_flag_reader = op in forms.FLAG_READING_OPS
        flag_list = nzcvs if is_flag_reader else (nzcvs[0],)
        has_sp = bool(re.search(r"\bw?sp\b", line, re.I))
        vals_lists = [sample_values(rng, n_vectors, "general", 64 if w == "W64" else 32) for _ in used]
        for vi in range(n_vectors):
            pre: List[str] = ["sub sp, sp, #384"] if has_sp else []
            for ri, r in enumerate(used):
                pre.extend(emit_mov_imm64(r, vals_lists[ri][vi]))
            for nzcv in flag_list:
                cases.append(SeqCase(
                    op=op, width=w, source="harvest_reg",
                    line=line, seq="\n".join(pre + emit_flag_prelude(nzcv) + [line]),
                    tag=f"nzcv={nzcv}", emitted=True,
                ))
    return cases


def _parse_harvest_mem(line: str) -> Optional[Tuple[str, List[str], str, Optional[str], Optional[str], int, int]]:
    m = MEM_BRACKET_RE.match(line)
    if not m:
        return None
    mn = m.group("mn").lower()
    xfer_regs = forms.extract_gpr_nums(m.group("regs"), include_sp=False)
    inside = [p.strip() for p in m.group("inside").split(",")]
    base_tok = inside[0].lower()
    base_reg = "sp" if base_tok == "sp" else ("x" + base_tok[1:])
    idx_reg: Optional[str] = None
    idx_ext: Optional[str] = None
    idx_sh = 0
    imm_off = 0
    if len(inside) >= 2:
        second = inside[1]
        if second.startswith("#"):
            imm_off = int(second[1:], 0)
        else:
            idx_reg = "x" + second.lower()[1:]
            idx_ext = "uxtw" if second.lower().startswith("w") else "uxtx"
            if len(inside) >= 3:
                mod = inside[2].lower().split()
                idx_ext = mod[0]
                if len(mod) >= 2 and mod[1].startswith("#"):
                    idx_sh = int(mod[1][1:], 0)
    return (mn, xfer_regs, base_reg, idx_reg, idx_ext, idx_sh, imm_off)


def _gen_harvest_mem_cases(
    lines: Sequence[str],
    rng: random.Random,
    n_mem_vecs: int,
    stack_addr: int,
) -> List[SeqCase]:
    mem_base = stack_addr - MEM_ARENA_OFFSET  # STACK - 512
    cases: List[SeqCase] = []
    for line in lines:
        parsed = _parse_harvest_mem(line)
        if parsed is None:
            continue
        mn, xfer_regs, base_reg, idx_reg, idx_ext, idx_sh, imm_off = parsed
        op, w = forms.classify_line(line)
        is_write = mn in harvest.MEM_WRITE_MNEMONICS
        used_gprs = forms.extract_gpr_nums(line, include_sp=False)
        spares = _pick_spares(used_gprs, 9)  # 1 ptr + 2 init vals + 6 reload regs
        ptr_reg, vreg0, vreg1 = spares[0], spares[1], spares[2]
        reload_regs = spares[3:9]

        vals = sample_values(rng, n_mem_vecs, "general", 64 if w == "W64" else 32)
        for i, v in enumerate(vals):
            if base_reg == "sp":
                eff_addr = mem_base + imm_off
                seed_base = (eff_addr & ~15) - 16
                pre = _seed_memory_block(seed_base, v, ~v & 0xFFFFFFFFFFFFFFFF, ptr_reg, vreg0, vreg1)
                pre.append(f"sub sp, sp, #{MEM_ARENA_OFFSET}")
            elif idx_reg is not None:
                eff_addr = mem_base + 32
                seed_base = mem_base + 16
                idx_val = [0, 1, 2, 3, 0xDEADBEEF00000001, 0xFFFFFFFF][i % 6]
                eff_idx = apply_mem_extend(idx_val, idx_ext or "uxtx", idx_sh)
                base_val = (eff_addr - eff_idx) & 0xFFFFFFFFFFFFFFFF
                pre = _seed_memory_block(seed_base, v, ~v & 0xFFFFFFFFFFFFFFFF, ptr_reg, vreg0, vreg1)
                pre.extend(emit_mov_imm64(idx_reg, idx_val))
                pre.extend(emit_mov_imm64(base_reg, base_val))
            else:
                eff_addr = mem_base + 32 + imm_off
                seed_base = (eff_addr & ~15) - 16
                pre = _seed_memory_block(seed_base, v, ~v & 0xFFFFFFFFFFFFFFFF, ptr_reg, vreg0, vreg1)
                pre.extend(emit_mov_imm64(base_reg, mem_base + 32))

            for k, r in enumerate(xfer_regs):
                if r not in (base_reg, idx_reg):
                    val_r = v ^ (0x1111111111111111 * k) if is_write else 0xDEADBEEFCAFEBABE
                    pre.extend(emit_mov_imm64(r, val_r))

            epi = _reload_memory_block(seed_base, ptr_reg, reload_regs) if is_write else []
            cases.append(SeqCase(
                op=op, width=w, source="harvest_mem",
                line=line, seq="\n".join(pre + [line] + epi),
                tag="harvest_mem", emitted=True,
            ))
    return cases


def _is_xfail(case: SeqCase) -> Optional[str]:
    for key in (f"{case.op}:{case.width}:{case.tag}", f"{case.op}:{case.width}", case.line):
        if key in forms.XFAILS:
            return forms.XFAILS[key]
    return None


def _write_repro(out_dir: Path, idx: int, case: SeqCase, diffs: Sequence[str]) -> Path:
    repro_dir = out_dir / "repros"
    repro_dir.mkdir(parents=True, exist_ok=True)
    p = repro_dir / f"diverge_{idx:04d}_{case.op}_{case.width}.S"
    hdr = "\n".join(f"// DIFF: {d}" for d in diffs[:10])
    p.write_text(f"// op={case.op} width={case.width} source={case.source} tag={case.tag}\n{hdr}\n{case.seq}\n")
    return p


def run_tier1(seed: int, out_dir: Path, n_vectors: int, n_flags: int, skip_harvest: bool = False) -> int:
    t0 = time.perf_counter()
    out_dir.mkdir(parents=True, exist_ok=True)
    asm_tests, _ = load_arm64_harness()
    assert_canary_arm64()

    rng = random.Random(seed)
    nzcvs = select_nzcv_states(n_flags)

    cases: List[SeqCase] = []
    harvest_counts: Dict[Tuple[str, str], int] = defaultdict(int)
    template_counts: Dict[Tuple[str, str], int] = defaultdict(int)

    if not skip_harvest:
        corpus = harvest_arm64(out_dir=out_dir)
        for l in corpus.reg_lines:
            harvest_counts[forms.classify_line(l)] += 1
        for l in corpus.mem_lines:
            harvest_counts[forms.classify_line(l)] += 1
        cases.extend(_gen_harvest_reg_cases(corpus.reg_lines, rng, n_vectors, nzcvs))
        cases.extend(_gen_harvest_mem_cases(corpus.mem_lines, rng, min(n_vectors, 8), asm_tests.STACK))

    for rf in forms.REG_FORMS:
        template_counts[rf.key] += 1
        cases.extend(_gen_reg_form_cases(rf, rng, n_vectors, nzcvs))
    for mf in forms.MEM_FORMS:
        template_counts[mf.key] += 1
        cases.extend(_gen_mem_form_cases(mf, rng, n_vectors, asm_tests.STACK))

    t_gen = time.perf_counter() - t0
    seqs = [c.seq for c in cases]
    print(f"[arm64-tier1] generated {len(seqs)} seqs in {t_gen:.1f}s (seed={seed}, vectors={n_vectors}, flags={len(nzcvs)})")

    tk0 = time.perf_counter()
    k_preds = run_kraken_batch(seqs, chunk_size=100, workers=8)
    tk = time.perf_counter() - tk0
    print(f"[arm64-tier1] krakenrunner_aarch64: {len(seqs)} seqs in {tk:.1f}s ({len(seqs)/max(tk, 1e-6):.0f} seq/s)")

    th0 = time.perf_counter()
    hw_states = run_hardware_arm64(seqs, chunk_size=500, workers=4)
    th = time.perf_counter() - th0
    print(f"[arm64-tier1] qemu-aarch64: {len(seqs)} seqs in {th:.1f}s ({len(seqs)/max(th, 1e-6):.0f} seq/s)")

    stats: Dict[Tuple[str, str], Dict[str, int]] = defaultdict(
        lambda: {"seqs": 0, "agree": 0, "rejected": 0, "xfail": 0, "diverge": 0}
    )
    divergences: List[Tuple[SeqCase, List[str], Path]] = []

    for idx, (case, kp, hw) in enumerate(zip(cases, k_preds, hw_states)):
        st = stats[(case.op, case.width)]
        st["seqs"] += 1
        xf_reason = _is_xfail(case)
        if not kp.get("ok"):
            if xf_reason:
                st["xfail"] += 1
            else:
                st["rejected"] += 1
                diffs = [f"Kraken rejected: {kp.get('error')}"]
                rp = _write_repro(out_dir, idx, case, diffs)
                divergences.append((case, diffs, rp))
            continue

        diffs = asm_tests.compare_states(hw, asm_tests.ExecutionState(**kp["state"]), [])
        if diffs:
            if xf_reason:
                st["xfail"] += 1
            else:
                st["diverge"] += 1
                rp = _write_repro(out_dir, idx, case, diffs)
                divergences.append((case, diffs, rp))
        else:
            st["agree"] += 1

    # Coverage Report across all §1.2 straight-line (op, width) pairs + extras
    print("\n=== AArch64 §1.2 Tier-1 Batch Coverage Report ===")
    print(f"{'Op':10s} {'W':4s} {'Harv':>5s} {'Tmpl':>5s} {'Seqs':>7s} {'Agree':>7s} {'XFail':>6s} {'Div/Rej':>8s} Status")
    print("-" * 72)

    covered_1_2 = 0
    for op, w in forms.SECTION_1_2_BATCH_KEYS:
        st = stats[(op, w)]
        h_cnt = harvest_counts.get((op, w), 0)
        t_cnt = template_counts.get((op, w), 0)
        bad = st["diverge"] + st["rejected"]
        if st["seqs"] > 0 and bad == 0:
            covered_1_2 += 1
            status = "XFAIL" if st["xfail"] > 0 and st["agree"] == 0 else "PASS"
        elif st["seqs"] == 0:
            status = "MISSING"
        else:
            status = "FAIL"
        print(f"{op:10s} {w:4s} {h_cnt:5d} {t_cnt:5d} {st['seqs']:7d} {st['agree']:7d} {st['xfail']:6d} {bad:8d} {status}")

    extra_keys = sorted(k for k in stats if k not in set(forms.SECTION_1_2_BATCH_KEYS))
    if extra_keys:
        print("\n--- Additional Snippet / Non-§1.2 Ops Tested ---")
        for op, w in extra_keys:
            st = stats[(op, w)]
            bad = st["diverge"] + st["rejected"]
            status = "PASS" if (st["seqs"] > 0 and bad == 0) else "FAIL"
            print(f"{op:10s} {w:4s} {harvest_counts.get((op,w),0):5d} {template_counts.get((op,w),0):5d} "
                  f"{st['seqs']:7d} {st['agree']:7d} {st['xfail']:6d} {bad:8d} {status}")

    tot_seqs = len(cases)
    tot_agree = sum(s["agree"] for s in stats.values())
    tot_xfail = sum(s["xfail"] for s in stats.values())
    tot_bad = sum(s["diverge"] + s["rejected"] for s in stats.values())
    cov_pct = 100.0 * covered_1_2 / len(forms.SECTION_1_2_BATCH_KEYS)
    wall = time.perf_counter() - t0

    print("\n=== Summary ===")
    print(
        f"Batch §1.2 coverage: {covered_1_2}/{len(forms.SECTION_1_2_BATCH_KEYS)} ({cov_pct:.1f}%) "
        f"[+ {len(forms.SECTION_1_2_BRANCH_KEYS)} branch ops in branch_files.py]"
    )
    print(
        f"Total seqs={tot_seqs} agree={tot_agree} xfail={tot_xfail} "
        f"diverge/reject={tot_bad} wall={wall:.1f}s"
    )

    summary_json = {
        "seed": seed,
        "vectors": n_vectors,
        "flags": len(nzcvs),
        "total_seqs": tot_seqs,
        "agree": tot_agree,
        "xfail": tot_xfail,
        "diverge_or_reject": tot_bad,
        "batch_1_2_covered": covered_1_2,
        "batch_1_2_total": len(forms.SECTION_1_2_BATCH_KEYS),
        "wall_seconds": round(wall, 2),
        "per_op": {f"{op}:{w}": dict(st) for (op, w), st in sorted(stats.items())},
    }
    (out_dir / "tier1_coverage.json").write_text(json.dumps(summary_json, indent=2) + "\n")

    if divergences:
        print("\n=== Divergences (first 10) ===")
        for case, diffs, rp in divergences[:10]:
            print(f"  [{case.op} {case.width}] {case.line} (repro: {rp})")
            for d in diffs[:4]:
                print(f"    {d}")
        return 1
    if covered_1_2 != len(forms.SECTION_1_2_BATCH_KEYS):
        print("ERROR: incomplete §1.2 straight-line coverage!")
        return 1
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Tier-1 AArch64 ISA validation (Kraken vs qemu-aarch64)")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--out", type=Path, default=None)
    ap.add_argument("--vectors", type=int, default=16)
    ap.add_argument("--flags", type=int, default=4)
    ap.add_argument("--skip-harvest", action="store_true")
    args = ap.parse_args()

    if args.out is not None:
        return run_tier1(args.seed, args.out, args.vectors, args.flags, skip_harvest=args.skip_harvest)
    with tempfile.TemporaryDirectory(prefix="kisa_arm64_") as tmp:
        return run_tier1(args.seed, Path(tmp), args.vectors, args.flags, skip_harvest=args.skip_harvest)


if __name__ == "__main__":
    sys.exit(main())
