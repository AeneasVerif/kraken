#!/usr/bin/env python3
"""Tier-1A FastInterp (FI-5): 8-Suite Generic Pack64 SuperOp Miner.

Mines generic C0/bytecode 1-gram, 2-gram, 3-gram, and 4-gram frequencies across all 8
FastInterp suites (`Collatz`, `UnionFind`, `LRAT`, `BigNum`, `Arisca`, `Bitblast`,
`Cec`, `Kissat`) without program-specific constants or overfitting to Kissat.

Discovers and evaluates top generic single-word 64-bit `Pack64` superinstructions
(`<= 6` operand bytes + `1`-byte opcode <= 7 bytes), verifying:
  - CFG single-entry straight-line safety (zero interior jump/call-return targets),
  - Exact per-function backward slot liveness (dead-temp vs live-dest-preserving),
  - 64-bit word operand-byte fit (`<= 6` operand bytes using verified bounds),
  - Exact non-overlapping weighted-interval DP dispatch reduction (`-X%`) per suite
    and equal-weighted / dispatch-weighted overall on top of `Pack64VM HEAD` (`K=32`),
  - Joint Primary-42 re-ranking after integrating the top generic superops.
"""

from __future__ import annotations

import sys

sys.dont_write_bytecode = True

import argparse
import bisect
import json
import pathlib
import re
from collections import Counter, defaultdict
from dataclasses import dataclass
from typing import Any

SUITE_SPECS: dict[str, tuple[str, list[tuple[str, int]]]] = {
    "Collatz": ("collatz_sweep", [("collatz_sweep", 1)]),
    "UnionFind": ("uf", [("uf_call", 1), ("uf_inline", 1)]),
    "LRAT": ("lrat", [("lrat_chain", 1)]),
    "BigNum": (
        "bignum",
        [
            ("bignum_mul16", 1000),
            ("bignum_mul64", 100),
            ("bignum_add64", 2000),
            ("bignum_divmod64_32", 100),
        ],
    ),
    "Arisca": ("arisca", [("arisca_u16", 1)]),
    "Bitblast": ("bv", [("bv_dist5", 1)]),
    "Cec": ("cec", [("cec_mul5", 1)]),
    "Kissat": (
        "kissat",
        [
            ("kissat_00_php_4_3", 1),
            ("kissat_01_php_5_4", 1),
            ("kissat_02_php_6_5", 1),
            ("kissat_03_php_7_6", 1),
            ("kissat_04_r3sat_50_200_sat", 1),
            ("kissat_05_r3sat_75_320_sat", 1),
            ("kissat_06_r3sat_50_230_unsat", 1),
            ("kissat_07_r3sat_100_426_unsat", 1),
            ("kissat_08_c01_bva_prod6", 1),
            ("kissat_09_c02_miter_add16", 1),
            ("kissat_10_c03_sweep_cone230", 1),
            ("kissat_11_c04_xor3_sys_n60", 1),
            ("kissat_12_c04_urquhart_u4", 1),
            ("kissat_13_c06_deep_chrono_180", 1),
            ("kissat_14_c08_pebbling_h8", 1),
            ("kissat_15_c08_schur_3_14", 1),
            ("kissat_16_c08_mycielski5_4col", 1),
            ("kissat_17_c09_big_backbone_500", 1),
        ],
    ),
}

CTRL_OPS = {
    "jmp", "jnz", "call", "ret", "trap",
    "jeq", "jne", "jult", "juge", "jeqI", "jneI",
    "jtst", "jntst", "jvgt", "jvge", "jsgt8", "jslt8", "incjlt",
}
BR_OPS = CTRL_OPS - {"jmp", "call", "ret", "trap"}
FULL64 = 0xFFFFFFFFFFFFFFFF
MASK32 = 0xFFFFFFFF
MASK8 = 0xFF


@dataclass(frozen=True)
class SuperOpMeta:
    name: str
    arity: int
    operand_bytes: int
    layout: str
    liveness: str
    semantics: str


CANDIDATE_META: dict[str, SuperOpMeta] = {
    "st8x_incjlt": SuperOpMeta(
        "st8x_incjlt", 4, 6,
        "op:1 + v:1 + b:1 + i:1 + lim:1 + rel16:2 (6B ops)",
        "dead(d_shl, d_add)",
        "mem[b+(i<<<3)]:=v; i+=1; if i<lim goto rel16",
    ),
    "incjlt32": SuperOpMeta(
        "incjlt32", 2, 6,
        "op:1 + i:1 + lim:1 + tgt32:4 (or rel16=4B)",
        "none (live i updated in place)",
        "i:=(i+1)&&&u32; if i<lim goto tgt",
    ),
    "st8_incjlt": SuperOpMeta(
        "st8_incjlt", 2, 6,
        "op:1 + v:1 + p:1 + i:1 + lim:1 + rel16:2 (6B ops)",
        "none",
        "mem64[p]:=v; i+=1; if i<lim goto rel16",
    ),
    "st8x": SuperOpMeta(
        "st8x", 3, 5,
        "op:1 + v:1 + b:1 + i:1 + disp16:2 (5B ops; 3B if disp=0)",
        "dead(d_shl, d_add)",
        "mem64[b+(i<<<3)+disp16]:=v",
    ),
    "addI_self_jcc": SuperOpMeta(
        "addI_self_jcc", 2, 6,
        "op:1 + a:1 + b:1 + imm8:1 + cmp_w:1 + rel16:2 (6B ops)",
        "none (a updated live)",
        "a:=(a+s/uimm8)&&&w; if cmp(a,b) goto rel16 (excl. incjlt32)",
    ),
    "addI_cmpI8_self_jnz": SuperOpMeta(
        "addI_cmpI8_self_jnz", 3, 6,
        "op:1 + a:1 + immA8:1 + immB8:1 + cmp_w:1 + rel16:2 (6B ops)",
        "dead(t_cmp)",
        "a:=(a+immA)&&&w; if cmp(a,immB) goto rel16",
    ),
    "addI_self_jnz": SuperOpMeta(
        "addI_self_jnz", 2, 5,
        "op:1 + d:1 + a:1 + imm8:1 + rel16:2 (5B ops, w in op)",
        "none (d written live)",
        "d:=(a+imm8)&&&64; if d!=0 goto rel16",
    ),
    "subI_self_jnz": SuperOpMeta(
        "subI_self_jnz", 2, 5,
        "op:1 + d:1 + a:1 + imm8:1 + rel16:2 (5B ops; 3B if d==a,imm=1)",
        "none (d written live)",
        "d:=(a-imm8)&&&64; if d!=0 goto rel16",
    ),
    "trunc32_st4": SuperOpMeta(
        "trunc32_st4", 2, 2,
        "op:1 + v:1 + p:1 (2B ops)",
        "dead(d_trunc)",
        "mem32[p]:=v (eliminates redundant trunc32 before st4)",
    ),
    "trunc8_st1": SuperOpMeta(
        "trunc8_st1", 2, 2,
        "op:1 + v:1 + p:1 (2B ops)",
        "dead(d_trunc)",
        "mem8[p]:=v (eliminates redundant trunc8 before st1)",
    ),
    "and_jneI0": SuperOpMeta(
        "and_jneI0", 2, 6,
        "op:1 + a:1 + b:1 + tgt32:4 (6B ops; 4B w/ rel16)",
        "deadBr(d_and)",
        "if (a&&&b)!=0 goto tgt",
    ),
    "and_jeqI0": SuperOpMeta(
        "and_jeqI0", 2, 6,
        "op:1 + a:1 + b:1 + tgt32:4 (6B ops; 4B w/ rel16)",
        "deadBr(d_and)",
        "if (a&&&b)==0 goto tgt",
    ),
    "cmpI8_jnz": SuperOpMeta(
        "cmpI8_jnz", 2, 5,
        "op:1 + a:1 + cmp_sh:1 + imm8:1 + rel16:2 (5B ops)",
        "deadBr(d_cmp)",
        "if cmpI(cmp_sh, a, imm8) goto rel16",
    ),
    "cmpIpool16_jnz": SuperOpMeta(
        "cmpIpool16_jnz", 2, 6,
        "op:1 + a:1 + cmp_sh:1 + pool16:2 + rel16:2 (6B ops)",
        "deadBr(d_cmp)",
        "if cmpI(cmp_sh, a, consts[pool16]) goto rel16",
    ),
    "shl2_addM64": SuperOpMeta(
        "shl2_addM64", 2, 3,
        "op:1 + d:1 + b:1 + i:1 (3B ops)",
        "dead(d_shl) or dual-write",
        "d:=b+(i<<<2) (4B-scaled address calc)",
    ),
    "addM64_st4": SuperOpMeta(
        "addM64_st4", 2, 3,
        "op:1 + v:1 + b:1 + off:1 (3B ops)",
        "dead(d_add)",
        "mem32[b+off]:=v",
    ),
    "addM64_st8": SuperOpMeta(
        "addM64_st8", 2, 3,
        "op:1 + v:1 + b:1 + off:1 (3B ops)",
        "dead(d_add)",
        "mem64[b+off]:=v",
    ),
    "addM64_ld1": SuperOpMeta(
        "addM64_ld1", 2, 3,
        "op:1 + d:1 + b:1 + off:1 (3B ops)",
        "dead(d_add)",
        "d:=mem8[b+off]",
    ),
    "addI64_ld1": SuperOpMeta(
        "addI64_ld1", 2, 6,
        "op:1 + d:1 + b:1 + disp32:4 (6B ops)",
        "dead(d_add)",
        "d:=mem8[b+disp32] (ld1d)",
    ),
    "addI64_ld4": SuperOpMeta(
        "addI64_ld4", 2, 6,
        "op:1 + d:1 + b:1 + disp32:4 (6B ops)",
        "dead(d_add)",
        "d:=mem32[b+disp32] (ld4d)",
    ),
    "addI64_st4": SuperOpMeta(
        "addI64_st4", 2, 6,
        "op:1 + v:1 + b:1 + disp32:4 (6B ops)",
        "dead(d_add)",
        "mem32[b+disp32]:=v (st4d)",
    ),
    "ld4x_jtst_pool16": SuperOpMeta(
        "ld4x_jtst_pool16", 2, 6,
        "op:1 + b:1 + i:1 + pool16:2 + rel16:2 (6B ops, disp=0)",
        "deadBr(d_ld)",
        "if (mem32[b+(i<<<2)]&&&consts[pool16])!=0 goto rel16",
    ),
    "ld1x_cmpI8_jnz": SuperOpMeta(
        "ld1x_cmpI8_jnz", 3, 6,
        "op:1 + b:1 + i:1 + cmp_sh:1 + imm8:1 + rel16:2 (6B ops, disp=0)",
        "deadBr(d_ld, d_cmp)",
        "if cmp(mem8[b+i], imm8) goto rel16",
    ),
    "ld_cmpI8_jnz": SuperOpMeta(
        "ld_cmpI8_jnz", 3, 6,
        "op:1 + b:1 + sz_cmp_sh:1 + imm8:1 + rel16:2 (+1B d opt <=6B)",
        "deadBr(d_ld, d_cmp)",
        "if cmp(mem{1,4,8}[b], imm8) goto rel16",
    ),
    "ld_juge": SuperOpMeta(
        "ld_juge", 2, 6,
        "op:1 + d:1 + b:1 + rhs:1 + sz:1 + rel16:2 (6B ops; keeps d live)",
        "none (d written)",
        "d:=mem{4,8}[b]; if d>=u rhs goto rel16",
    ),
    "ld_jult": SuperOpMeta(
        "ld_jult", 2, 6,
        "op:1 + d:1 + b:1 + rhs:1 + sz:1 + rel16:2 (6B ops; keeps d live)",
        "none (d written)",
        "d:=mem{4,8}[b]; if d<u rhs goto rel16",
    ),
    "ld_jccI8": SuperOpMeta(
        "ld_jccI8", 2, 6,
        "op:1 + d:1 + b:1 + imm8:1 + sz_eqne:1 + rel16:2 (6B ops; keeps d live)",
        "none (d written)",
        "d:=mem{1,4,8}[b]; if d==/!=imm8 goto rel16",
    ),
    "ld_jne_jeq": SuperOpMeta(
        "ld_jne_jeq", 2, 6,
        "op:1 + d:1 + b:1 + rhs:1 + sz_eqne:1 + rel16:2 (6B ops; keeps d live)",
        "none (d written)",
        "d:=mem{4,8}[b]; if d==/!=rhs goto rel16",
    ),
    "addI_jcc_live": SuperOpMeta(
        "addI_jcc_live", 2, 6,
        "op:1 + d:1 + a:1 + rhs:1 + imm8_cmp:1 + rel16:2 (6B ops)",
        "none (d written)",
        "d:=(a+imm4)&&&w; if cmp(d,rhs) goto rel16",
    ),
    "st4_incjlt": SuperOpMeta(
        "st4_incjlt", 2, 6,
        "op:1 + v:1 + p:1 + i:1 + lim:1 + rel16:2 (6B ops)",
        "none",
        "mem32[p]:=v; i+=1; if i<lim goto rel16",
    ),
    "st4x_shl2": SuperOpMeta(
        "st4x_shl2", 3, 5,
        "op:1 + v:1 + b:1 + i:1 + disp16:2 (5B ops)",
        "dead(d_shl, d_add)",
        "mem32[b+(i<<<2)+disp16]:=v",
    ),
    "addM64_st8_incjlt": SuperOpMeta(
        "addM64_st8_incjlt", 3, 6,
        "op:1 + v:1 + b:1 + i:1 + lim:1 + rel16:2 (6B ops when idx=i)",
        "dead(d_add)",
        "mem64[b+i]:=v; i+=1; if i<lim goto rel16",
    ),
    "ld1_inc1": SuperOpMeta(
        "ld1_inc1", 2, 3,
        "op:1 + d:1 + p_out:1 + p_in:1 (3B ops)",
        "none",
        "d:=mem8[p_in]; p_out:=p_in+1 (cursor *p++)",
    ),
    "andI8_jnz": SuperOpMeta(
        "andI8_jnz", 2, 6,
        "op:1 + a:1 + imm8:1 + tgt32:4 (6B ops)",
        "deadBr(d_and)",
        "if (a&&&imm8)!=0 goto tgt",
    ),
    "lshrI_jneI8": SuperOpMeta(
        "lshrI_jneI8", 2, 6,
        "op:1 + d:1 + a:1 + amt:1 + imm8:1 + rel16:2 (6B ops)",
        "none (d written)",
        "d:=a>>>amt; if d!=imm8 goto rel16",
    ),
    "lshrI_incjlt_self": SuperOpMeta(
        "lshrI_incjlt_self", 2, 6,
        "op:1 + d:1 + amt:1 + i:1 + lim:1 + rel16:2 (6B ops when d==a)",
        "none",
        "d:=d>>>amt; i+=1; if i<lim goto rel16",
    ),
    "cmp_jnz": SuperOpMeta(
        "cmp_jnz", 2, 5,
        "op:1 + a:1 + b:1 + cmp_sh:1 + rel16:2 (5B ops)",
        "deadBr(d_cmp)",
        "if cmp(cmp_sh, a, b) goto rel16",
    ),
    "sext_ashr63_abs32": SuperOpMeta(
        "sext_ashr63_abs32", 4, 2,
        "op:1 + d:1 + a:1 (2B ops; replaces 2 cold + 2 ALU!)",
        "dead(t_sext, t_mask, t_xor)",
        "d:=abs(sext32(a))",
    ),
}


def parse_existing_super_table(root: pathlib.Path) -> dict[int, tuple[int, int, tuple[str, ...]]]:
    sup_src = (root / "LeanQbe/T/FastInterp/SuperOpSpec.lean").read_text(encoding="utf-8")
    out: dict[int, tuple[int, int, tuple[str, ...]]] = {}
    for sid, m in enumerate(
        re.finditer(r"⟨\s*(\d+)\s*,\s*\.(pair|triple)\s+([^\n⟩]+)⟩", sup_src), start=1
    ):
        out[sid] = (int(m.group(1)), 2 if m.group(2) == "pair" else 3, tuple(p.lstrip(".") for p in m.group(3).split()))
    return out


def uses_defs(ins: dict[str, Any]) -> tuple[list[int], list[int]]:
    op = ins["op"]
    if op in ("trap", "jmp"):
        return [], []
    if op == "call":
        return [ins["a"] + i for i in range(6)], [ins["d"]]
    if op == "ret":
        return [ins["a"]], []
    if op in ("jnz", "jeqI", "jneI", "jtst", "jntst", "jsgt8", "jslt8"):
        return [ins["a"]], []
    if op in ("jeq", "jne", "jult", "juge"):
        return [ins["a"], ins["b"]], []
    if op in ("jvgt", "jvge"):
        return [ins["b"], ins["c"]], []
    if op == "incjlt":
        return [ins["a"], ins["b"]], [ins["a"]]
    if op in ("st1", "st2", "st4", "st8", "st8d"):
        return [ins["a"], ins["b"]], []
    if op in ("st4x", "st1x"):
        return [ins["a"], ins["b"], ins["c"]], []
    if op in ("ld4x", "ld1x"):
        return [ins["b"], ins["c"]], [ins["d"]]
    if op == "ld8d":
        return [ins["b"]], [ins["d"]]
    return [ins[k] for k in ("a", "b", "c") if k in ins], [ins[k] for k in ("d", "d2") if k in ins]


def compute_cfg_and_liveness(insns: list[dict[str, Any]]) -> tuple[list[bool], list[int]]:
    """Compute CFG superTargets and per-PC backward liveness bitmasks."""
    n = len(insns)
    tgts = [False] * n
    for i, ins in enumerate(insns):
        if ins.get("entry"):
            tgts[i] = True
        if "tgt" in ins and 0 <= ins["tgt"] < n:
            tgts[ins["tgt"]] = True
        if ins["op"] == "call" and i + 1 < n:
            tgts[i + 1] = True

    live_in = [0] * n
    fn_groups: dict[int, list[int]] = defaultdict(list)
    for idx, ins in enumerate(insns):
        fn_groups[ins["fn"]].append(idx)

    for pcs in fn_groups.values():
        entry = pcs[0]
        m = len(pcs)
        fn_ins = [insns[p] for p in pcs]
        li = [0] * m
        ud = [uses_defs(ins) for ins in fn_ins]
        succs: list[tuple[int, ...]] = []
        for k, ins in enumerate(fn_ins):
            op = ins["op"]
            if op in ("ret", "trap"):
                succs.append(())
            elif op == "jmp":
                t = ins["tgt"] - entry
                succs.append((t,) if 0 <= t < m else ())
            elif op in BR_OPS:
                t = ins["tgt"] - entry
                s = ([k + 1] if k + 1 < m else []) + ([t] if 0 <= t < m else [])
                succs.append(tuple(s))
            else:
                succs.append((k + 1,) if k + 1 < m else ())
        changed = True
        while changed:
            changed = False
            for k in range(m - 1, -1, -1):
                out = 0
                for sk in succs[k]:
                    out |= li[sk]
                u, d = ud[k]
                dm = 0
                for s in d:
                    dm |= 1 << s
                um = 0
                for s in u:
                    um |= 1 << s
                ni = um | (out & ~dm)
                if ni != li[k]:
                    li[k] = ni
                    changed = True
        for off, p in enumerate(pcs):
            live_in[p] = li[off]
    return tgts, live_in


def is_dead_end(insns: list[dict[str, Any]], live_in: list[int], pc_last: int, slot: int | None) -> bool:
    if slot is None:
        return True
    ins = insns[pc_last]
    fn_id = ins["fn"]
    if pc_last + 1 < len(insns) and insns[pc_last + 1]["fn"] == fn_id:
        if (live_in[pc_last + 1] >> slot) & 1:
            return False
    if "tgt" in ins and ins["op"] in BR_OPS:
        t = ins["tgt"]
        if 0 <= t < len(insns) and insns[t]["fn"] == fn_id:
            if (live_in[t] >> slot) & 1:
                return False
    return True


def ins_sig(ins: dict[str, Any]) -> str:
    """Compact generic signature for n-gram census (strips program constants >255)."""
    op = ins["op"]
    m = ins.get("m")
    w = "64" if m == FULL64 else ("32" if m == MASK32 else ("8" if m == MASK8 else ""))
    if op in ("addM", "subM", "mulM", "negM", "notM", "shlM", "ashr", "sext", "trunc", "ld1", "ld4", "ld8"):
        return f"{op}{w}"
    if op in ("addI", "subI", "mulI"):
        imm = ins.get("imm", 0)
        tag = f"_{imm}" if imm in (1, 2, 4, 8) else ("_imm8" if imm < 256 else "_immBig")
        return f"{op}{w}{tag}"
    if op == "shlI":
        amt = ins.get("amt", 0)
        return f"shlI{w}_{amt}" if amt in (1, 2, 3, 4) else f"shlI{w}"
    if op == "lshrI":
        amt = ins.get("amt", 0)
        return f"lshrI_{amt}" if amt in (1, 2, 3) else "lshrI"
    if op in ("cmp", "cmpI"):
        cnames = ["eq", "ne", "ult", "ule", "ugt", "uge", "slt", "sle", "sgt", "sge"]
        cn = cnames[ins["cmp"]] if ins["cmp"] < 10 else str(ins["cmp"])
        return f"{op}_{cn}"
    return op


def match_candidates_at(
    insns: list[dict[str, Any]],
    tgts: list[bool],
    live_in: list[int],
    pc: int,
) -> list[str]:
    """Return generic Pack64 (<=6B operand) candidate names valid at CFG-safe `pc`."""
    n = len(insns)
    fn = insns[pc]["fn"]
    out: list[str] = []

    def can_fuse(k: int) -> bool:
        if pc + k > n or insns[pc + k - 1]["fn"] != fn:
            return False
        for j in range(k - 1):
            if insns[pc + j]["op"] in CTRL_OPS or tgts[pc + j + 1]:
                return False
        return True

    def rel_ok(br_ins: dict[str, Any]) -> bool:
        return "tgt" in br_ins and abs(br_ins["tgt"] - br_ins["pc"]) <= 32767

    # 4-op patterns
    if can_fuse(4):
        i0, i1, i2, i3 = insns[pc], insns[pc + 1], insns[pc + 2], insns[pc + 3]
        if (
            i0["op"] == "shlI" and i0["amt"] == 3 and i0["m"] == FULL64
            and i1["op"] == "addM" and i1["m"] == FULL64 and i0["d"] in (i1["a"], i1["b"])
            and i2["op"] == "st8" and i2["b"] == i1["d"]
            and i3["op"] == "incjlt" and rel_ok(i3)
        ):
            idx_slot = i0["a"]
            if idx_slot == i3["a"] and is_dead_end(insns, live_in, pc + 3, i0["d"]) and is_dead_end(insns, live_in, pc + 3, i1["d"]):
                out.append("st8x_incjlt")

        if (
            i0["op"] == "sext" and i0["sh"] == 32 and i0["m"] == FULL64
            and i1["op"] == "ashrI" and i1["amt"] == 63 and i1["m"] == FULL64 and i1["a"] == i0["d"]
            and i2["op"] == "xor" and {i2["a"], i2["b"]} == {i0["d"], i1["d"]}
            and i3["op"] == "subM" and i3["m"] == FULL64 and i3["a"] == i2["d"] and i3["b"] == i1["d"]
        ):
            if (
                is_dead_end(insns, live_in, pc + 3, i0["d"])
                and is_dead_end(insns, live_in, pc + 3, i1["d"])
                and (i2["d"] == i3["d"] or is_dead_end(insns, live_in, pc + 3, i2["d"]))
            ):
                out.append("sext_ashr63_abs32")

    # 3-op patterns
    if can_fuse(3):
        i0, i1, i2 = insns[pc], insns[pc + 1], insns[pc + 2]
        if (
            i0["op"] == "shlI" and i0["amt"] == 3 and i0["m"] == FULL64
            and i1["op"] == "addM" and i1["m"] == FULL64 and i0["d"] in (i1["a"], i1["b"])
            and i2["op"] == "st8" and i2["b"] == i1["d"]
        ):
            if is_dead_end(insns, live_in, pc + 2, i0["d"]) and is_dead_end(insns, live_in, pc + 2, i1["d"]):
                out.append("st8x")

        if (
            i0["op"] == "shlI" and i0["amt"] == 2 and i0["m"] == FULL64
            and i1["op"] == "addM" and i1["m"] == FULL64 and i0["d"] in (i1["a"], i1["b"])
            and i2["op"] == "st4" and i2["b"] == i1["d"]
        ):
            if is_dead_end(insns, live_in, pc + 2, i0["d"]) and is_dead_end(insns, live_in, pc + 2, i1["d"]):
                out.append("st4x_shl2")

        if (
            i0["op"] == "addM" and i0["m"] == FULL64
            and i1["op"] == "st8" and i1["b"] == i0["d"]
            and i2["op"] == "incjlt" and rel_ok(i2)
        ):
            if i2["a"] in (i0["a"], i0["b"]) and is_dead_end(insns, live_in, pc + 2, i0["d"]):
                out.append("addM64_st8_incjlt")

        if (
            i0["op"] in ("addI", "subI") and i0["imm"] < 256
            and i1["op"] == "cmpI" and i1["imm"] < 256 and i1["a"] == i0["d"]
            and i2["op"] == "jnz" and i2["a"] == i1["d"] and rel_ok(i2)
        ):
            if (i0["d"] == i0["a"] or is_dead_end(insns, live_in, pc + 2, i0["d"])) and is_dead_end(insns, live_in, pc + 2, i1["d"]):
                out.append("addI_cmpI8_self_jnz")

        if (
            i0["op"] == "ld1x" and i0["disp"] == 0
            and i1["op"] == "cmpI" and i1["imm"] < 256 and i1["a"] == i0["d"]
            and i2["op"] == "jnz" and i2["a"] == i1["d"] and rel_ok(i2)
        ):
            if is_dead_end(insns, live_in, pc + 2, i0["d"]) and is_dead_end(insns, live_in, pc + 2, i1["d"]):
                out.append("ld1x_cmpI8_jnz")

        if (
            i0["op"] in ("ld1", "ld4", "ld8")
            and i1["op"] == "cmpI" and i1["imm"] < 256 and i1["a"] == i0["d"]
            and i2["op"] == "jnz" and i2["a"] == i1["d"] and rel_ok(i2)
        ):
            if is_dead_end(insns, live_in, pc + 2, i0["d"]) and is_dead_end(insns, live_in, pc + 2, i1["d"]):
                out.append("ld_cmpI8_jnz")

    # 2-op patterns
    if can_fuse(2):
        i0, i1 = insns[pc], insns[pc + 1]
        if (
            i0["op"] == "addI" and i0["m"] == MASK32 and i0["imm"] == 1
            and i0["d"] == i0["a"] and i1["op"] == "jult" and i1["a"] == i0["d"]
        ):
            out.append("incjlt32")

        if i0["op"] == "st8" and i1["op"] == "incjlt" and rel_ok(i1):
            out.append("st8_incjlt")

        if i0["op"] == "st4" and i1["op"] == "incjlt" and rel_ok(i1):
            out.append("st4_incjlt")

        if i0["op"] in ("addI", "subI") and i0["imm"] < 256 and i1["op"] in ("jult", "juge", "jeq", "jne") and rel_ok(i1):
            if i0["d"] in (i1["a"], i1["b"]):
                is_incjlt32 = (
                    i0["op"] == "addI" and i0["m"] == MASK32 and i0["imm"] == 1
                    and i0["d"] == i0["a"] and i1["op"] == "jult" and i1["a"] == i0["d"]
                )
                if not is_incjlt32:
                    if i0["d"] == i0["a"]:
                        out.append("addI_self_jcc")
                    elif i0["imm"] < 16:
                        out.append("addI_jcc_live")

        if i0["op"] == "addI" and i0["m"] == FULL64 and i0["imm"] < 256 and i1["op"] == "jnz" and i1["a"] == i0["d"] and rel_ok(i1):
            out.append("addI_self_jnz")

        if i0["op"] == "subI" and i0["m"] == FULL64 and i0["imm"] < 256 and i1["op"] == "jnz" and i1["a"] == i0["d"] and rel_ok(i1):
            out.append("subI_self_jnz")

        if i0["op"] == "trunc" and i0["m"] == MASK32 and i1["op"] == "st4" and i0["d"] == i1["a"]:
            if is_dead_end(insns, live_in, pc + 1, i0["d"]):
                out.append("trunc32_st4")

        if i0["op"] == "trunc" and i0["m"] == MASK8 and i1["op"] == "st1" and i0["d"] == i1["a"]:
            if is_dead_end(insns, live_in, pc + 1, i0["d"]):
                out.append("trunc8_st1")

        if i0["op"] == "and" and i1["op"] == "jneI" and i1["imm"] == 0 and i0["d"] == i1["a"]:
            if is_dead_end(insns, live_in, pc + 1, i0["d"]):
                out.append("and_jneI0")

        if i0["op"] == "and" and i1["op"] == "jeqI" and i1["imm"] == 0 and i0["d"] == i1["a"]:
            if is_dead_end(insns, live_in, pc + 1, i0["d"]):
                out.append("and_jeqI0")

        if i0["op"] == "andI" and i0["imm"] < 256 and i1["op"] == "jnz" and i0["d"] == i1["a"]:
            if is_dead_end(insns, live_in, pc + 1, i0["d"]):
                out.append("andI8_jnz")

        if i0["op"] == "cmpI" and i1["op"] == "jnz" and i0["d"] == i1["a"] and rel_ok(i1):
            if is_dead_end(insns, live_in, pc + 1, i0["d"]):
                if i0["imm"] < 256:
                    out.append("cmpI8_jnz")
                else:
                    out.append("cmpIpool16_jnz")

        if i0["op"] == "cmp" and i1["op"] == "jnz" and i0["d"] == i1["a"] and rel_ok(i1):
            if is_dead_end(insns, live_in, pc + 1, i0["d"]):
                out.append("cmp_jnz")

        if i0["op"] == "shlI" and i0["amt"] == 2 and i0["m"] == FULL64 and i1["op"] == "addM" and i1["m"] == FULL64:
            if i0["d"] in (i1["a"], i1["b"]) and (i0["d"] == i1["d"] or is_dead_end(insns, live_in, pc + 1, i0["d"])):
                out.append("shl2_addM64")

        if i0["op"] == "addM" and i0["m"] == FULL64:
            if i1["op"] == "st4" and i1["b"] == i0["d"] and is_dead_end(insns, live_in, pc + 1, i0["d"]):
                out.append("addM64_st4")
            elif i1["op"] == "st8" and i1["b"] == i0["d"] and is_dead_end(insns, live_in, pc + 1, i0["d"]):
                out.append("addM64_st8")
            elif i1["op"] == "ld1" and i1["a"] == i0["d"] and is_dead_end(insns, live_in, pc + 1, i0["d"]):
                out.append("addM64_ld1")

        if i0["op"] == "addI" and i0["m"] == FULL64 and i0["imm"] <= MASK32:
            if i1["op"] == "ld1" and i1["a"] == i0["d"] and is_dead_end(insns, live_in, pc + 1, i0["d"]):
                out.append("addI64_ld1")
            elif i1["op"] == "ld4" and i1["a"] == i0["d"] and is_dead_end(insns, live_in, pc + 1, i0["d"]):
                out.append("addI64_ld4")
            elif i1["op"] == "st4" and i1["b"] == i0["d"] and is_dead_end(insns, live_in, pc + 1, i0["d"]):
                out.append("addI64_st4")

        if i0["op"] == "ld4x" and i0["disp"] == 0 and i1["op"] in ("jtst", "jntst") and i0["d"] == i1["a"] and rel_ok(i1):
            if is_dead_end(insns, live_in, pc + 1, i0["d"]):
                out.append("ld4x_jtst_pool16")

        if i0["op"] in ("ld4", "ld8") and rel_ok(i1):
            if i1["op"] == "juge" and i0["d"] in (i1["a"], i1["b"]):
                out.append("ld_juge")
            elif i1["op"] == "jult" and i0["d"] in (i1["a"], i1["b"]):
                out.append("ld_jult")
            elif i1["op"] in ("jeq", "jne") and i0["d"] in (i1["a"], i1["b"]):
                out.append("ld_jne_jeq")

        if i0["op"] in ("ld1", "ld4", "ld8") and i1["op"] in ("jeqI", "jneI") and i1["imm"] < 256 and i0["d"] == i1["a"] and rel_ok(i1):
            out.append("ld_jccI8")

        if i0["op"] == "ld1" and i1["op"] == "addI" and i1["imm"] == 1 and i1["m"] == FULL64 and i1["a"] == i0["a"]:
            if i0["d"] != i0["a"]:
                out.append("ld1_inc1")

        if i0["op"] == "lshrI" and i1["op"] == "jneI" and i1["imm"] < 256 and i0["d"] == i1["a"] and rel_ok(i1):
            out.append("lshrI_jneI8")

        if i0["op"] == "lshrI" and i1["op"] == "incjlt" and rel_ok(i1) and i0["d"] == i0["a"]:
            out.append("lshrI_incjlt_self")

    return out


def solve_weighted_interval_saved(spans: list[tuple[Any, ...]]) -> tuple[int, list[tuple[Any, ...]]]:
    """Solve exact maximum non-overlapping dispatch savings via weighted interval scheduling."""
    if not spans:
        return 0, []
    by_end: dict[int, list[tuple[int, int, int]]] = defaultdict(list)
    for idx, sp in enumerate(spans):
        pc, arity, saved = sp[0], sp[1], sp[2]
        by_end[pc + arity - 1].append((pc, saved, idx))

    ends = sorted(by_end.keys())
    dp_idx = [-1]
    dp_val = [0]
    choice: list[tuple[int, int | None]] = []  # (prev_dp_pos, span_idx or None)

    for e in ends:
        best_v = dp_val[-1]
        best_prev = len(dp_val) - 1
        best_span: int | None = None
        for start, sv, sp_idx in by_end[e]:
            pos = bisect.bisect_right(dp_idx, start - 1) - 1
            cand_v = dp_val[pos] + sv
            if cand_v > best_v:
                best_v = cand_v
                best_prev = pos
                best_span = sp_idx
        dp_idx.append(e)
        dp_val.append(best_v)
        choice.append((best_prev, best_span))

    selected: list[tuple[int, int, int]] = []
    cur = len(choice) - 1
    while cur >= 0:
        prev_pos, sp_idx = choice[cur]
        if sp_idx is not None:
            selected.append(spans[sp_idx])
        cur = prev_pos - 1
    selected.reverse()
    return dp_val[-1], selected


def load_suite_prog_and_dyn(
    trace_dir: pathlib.Path,
    super_entries: dict[int, tuple[int, int, tuple[str, ...]]],
) -> dict[str, dict[str, Any]]:
    data: dict[str, dict[str, Any]] = {}
    for sname, (prog_name, runs) in SUITE_SPECS.items():
        with (trace_dir / f"prog_{prog_name}.jsonl").open(encoding="utf-8") as f:
            insns = [json.loads(ln) for ln in f]
        n = len(insns)
        tgts, live_in = compute_cfg_and_liveness(insns)
        agg = [0] * n
        raw_steps = 0
        for tag, w in runs:
            with (trace_dir / f"dyn_{tag}.tsv").open(encoding="utf-8") as f:
                for ln in f:
                    if ln.startswith("# meta"):
                        for tok in ln.split():
                            if tok.startswith("steps="):
                                raw_steps += int(tok.split("=", 1)[1]) * w
                    elif ln.startswith("P\t"):
                        ps = ln.split("\t")
                        agg[int(ps[1])] += int(ps[2]) * w

        # Existing K=32 superTable spans (for base Pack64VM HEAD accounting).
        exist_spans: list[tuple[int, int, int, str]] = []
        i = 0
        while i < n:
            sid = int(insns[i]["sup_p0a"])
            if sid > 0:
                opc, ar, _ = super_entries[sid]
                if agg[i] > 0:
                    exist_spans.append((i, ar, agg[i] * (ar - 1), f"OP:{opc}"))
                i += ar
            else:
                i += 1
        base_saved = sum(sv for _, _, sv, _ in exist_spans)
        vm_steps = raw_steps - base_saved

        # Match candidates only at dynamic executed PCs.
        cand_spans: dict[str, list[tuple[int, int, int, str]]] = defaultdict(list)
        sigs = [ins_sig(ins) for ins in insns]
        ngram_cnts: dict[int, Counter[tuple[str, ...]]] = {
            1: Counter(),
            2: Counter(),
            3: Counter(),
            4: Counter(),
        }
        trace_ngrams: dict[int, Counter[tuple[str, ...]]] = {2: Counter(), 3: Counter(), 4: Counter()}
        for pc, cnt in enumerate(agg):
            if cnt == 0:
                continue
            ngram_cnts[1][(sigs[pc],)] += cnt
            for k in (2, 3, 4):
                st = pc - (k - 1)
                if st >= 0 and insns[st]["fn"] == insns[pc]["fn"]:
                    if all(insns[j]["op"] not in CTRL_OPS and not tgts[j + 1] for j in range(st, pc)):
                        ngram_cnts[k][tuple(sigs[st : pc + 1])] += cnt
            for cname in match_candidates_at(insns, tgts, live_in, pc):
                ar = CANDIDATE_META[cname].arity
                lbl = "OP:6" if cname == "trunc32_st4" else ("OP:77" if cname == "trunc8_st1" else f"FI5:{cname}")
                cand_spans[cname].append((pc, ar, cnt * (ar - 1), lbl))

        for tag, w in runs:
            with (trace_dir / f"dyn_{tag}.tsv").open(encoding="utf-8") as f:
                for ln in f:
                    if ln.startswith("N"):
                        ps = ln.split("\t")
                        k_ng = int(ps[0][1:])
                        pcs = [int(x) for x in ps[1:-1]]
                        c_ng = int(ps[-1]) * w
                        trace_ngrams[k_ng][tuple(sigs[p] for p in pcs)] += c_ng

        data[sname] = {
            "insns": insns,
            "tgts": tgts,
            "n": n,
            "agg": agg,
            "raw_steps": raw_steps,
            "vm_steps": vm_steps,
            "exist_spans": exist_spans,
            "cand_spans": cand_spans,
            "ngrams": ngram_cnts,
            "trace_ngrams": trace_ngrams,
        }
    return data


def mine_top_superops(
    suite_data: dict[str, dict[str, Any]],
    top_k: int,
    min_suites: int,
    weighting: str,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]], dict[str, Any]]:
    """Run exact non-overlapping DP screening + greedy marginal selection across 8 suites."""
    all_cands = sorted(CANDIDATE_META.keys())
    tot_vm = sum(d["vm_steps"] for d in suite_data.values())
    tot_raw = sum(d["raw_steps"] for d in suite_data.values())

    def weight_vec() -> dict[str, float]:
        if weighting == "equal":
            return {s: 1.0 / len(suite_data) for s in suite_data}
        return {s: suite_data[s]["vm_steps"] / max(1, tot_vm) for s in suite_data}

    wvec = weight_vec()

    # 1. Standalone marginal evaluation on top of Pack64VM HEAD (K=32).
    standalone: list[dict[str, Any]] = []
    for cname in all_cands:
        inc_pct: dict[str, float] = {}
        raw_pct: dict[str, float] = {}
        inc_tot_saved = 0
        for s, d in suite_data.items():
            comb = list(d["exist_spans"]) + list(d["cand_spans"].get(cname, []))
            best_saved, _ = solve_weighted_interval_saved(comb)
            base_saved = d["raw_steps"] - d["vm_steps"]
            inc_sv = best_saved - base_saved
            only_saved, _ = solve_weighted_interval_saved(list(d["cand_spans"].get(cname, [])))
            inc_pct[s] = 100.0 * inc_sv / max(1, d["vm_steps"])
            raw_pct[s] = 100.0 * only_saved / max(1, d["raw_steps"])
            inc_tot_saved += inc_sv
        n_suites = sum(1 for v in inc_pct.values() if v >= 0.05)
        n_any = sum(1 for v in inc_pct.values() if v > 0.0)
        eq8_inc = sum(inc_pct.values()) / len(suite_data)
        w_score = sum(wvec[s] * inc_pct[s] for s in suite_data)
        standalone.append(
            {
                "name": cname,
                "meta": CANDIDATE_META[cname].__dict__,
                "suites_ge_005pct": n_suites,
                "suites_nonzero": n_any,
                "standalone_inc_eq8_pct": eq8_inc,
                "standalone_inc_tot_pct": 100.0 * inc_tot_saved / max(1, tot_vm),
                "weighted_score": w_score,
                "inc_per_suite_pct": inc_pct,
                "only_raw_per_suite_pct": raw_pct,
            }
        )
    standalone.sort(key=lambda r: (-r["weighted_score"], -r["standalone_inc_tot_pct"], r["name"]))

    # 2. Greedy marginal DP selection with strict `min_suites` generality guard.
    eligible = [r["name"] for r in standalone if r["suites_nonzero"] >= min_suites]
    current_spans = {s: list(d["exist_spans"]) for s, d in suite_data.items()}
    current_saved = {s: d["raw_steps"] - d["vm_steps"] for s, d in suite_data.items()}
    chosen_trace: list[dict[str, Any]] = []
    remaining = set(eligible)

    for step_idx in range(1, top_k + 1):
        best_cand = None
        best_metric = -1.0
        best_new_saved: dict[str, int] = {}
        best_marginal: dict[str, float] = {}
        best_tot_saved_inc = 0
        for cname in sorted(remaining):
            marg_pct: dict[str, float] = {}
            new_sv_map: dict[str, int] = {}
            tot_inc = 0
            for s, d in suite_data.items():
                sp = d["cand_spans"].get(cname, [])
                if not sp:
                    new_sv_map[s] = current_saved[s]
                    marg_pct[s] = 0.0
                    continue
                sv, _ = solve_weighted_interval_saved(current_spans[s] + sp)
                diff = sv - current_saved[s]
                new_sv_map[s] = sv
                marg_pct[s] = 100.0 * diff / max(1, d["vm_steps"])
                tot_inc += diff
            metric = sum(wvec[s] * marg_pct[s] for s in suite_data)
            if metric > best_metric + 1e-12:
                best_metric = metric
                best_cand = cname
                best_new_saved = new_sv_map
                best_marginal = marg_pct
                best_tot_saved_inc = tot_inc
        if best_cand is None or best_metric <= 1e-9:
            break
        remaining.remove(best_cand)
        for s, d in suite_data.items():
            sp = d["cand_spans"].get(best_cand, [])
            if sp:
                current_spans[s] = current_spans[s] + sp
                current_saved[s] = best_new_saved[s]
        cum_red_vs_vm = {
            s: 100.0 * (current_saved[s] - (d["raw_steps"] - d["vm_steps"])) / max(1, d["vm_steps"])
            for s, d in suite_data.items()
        }
        chosen_trace.append(
            {
                "rank": step_idx,
                "name": best_cand,
                "meta": CANDIDATE_META[best_cand].__dict__,
                "marginal_eq8_pct": sum(best_marginal.values()) / len(suite_data),
                "marginal_tot_pct": 100.0 * best_tot_saved_inc / max(1, tot_vm),
                "marginal_per_suite_pct": best_marginal,
                "cumulative_inc_eq8_pct": sum(cum_red_vs_vm.values()) / len(suite_data),
                "cumulative_inc_per_suite_pct": cum_red_vs_vm,
            }
        )

    # 3. Compute exact final post-selected DP tiling per suite AND joint Primary-42!
    final_summary: dict[str, Any] = {"per_suite": {}, "overall": {}, "joint_primary42": {}}
    tot_new_vm = 0
    post_op_counts: dict[str, Counter[str]] = {s: Counter() for s in suite_data}
    for s, d in suite_data.items():
        sv_final, chosen_spans = solve_weighted_interval_saved(current_spans[s])
        insns = d["insns"]
        agg = d["agg"]
        n = d["n"]
        suppressed = [False] * n
        head_lbl: dict[int, str] = {}
        for sp in chosen_spans:
            pc_h, ar_h, _sv, lbl = sp
            head_lbl[pc_h] = lbl
            for j in range(1, ar_h):
                if pc_h + j < n:
                    suppressed[pc_h + j] = True
        for pc, cnt in enumerate(agg):
            if cnt == 0 or suppressed[pc]:
                continue
            if pc in head_lbl:
                post_op_counts[s][head_lbl[pc]] += cnt
            else:
                pop = int(insns[pc]["pack_p0a"])
                if pop == 255:
                    op = insns[pc]["op"]
                    if op == "jvgt": pop = 112
                    elif op == "jsgt8": pop = 113
                    elif op == "andI": pop = 82
                    elif op == "movI": pop = 87
                    elif op == "orI": pop = 92
                post_op_counts[s][f"OP:{pop}"] += cnt

        new_vm = d["raw_steps"] - sv_final
        tot_new_vm += new_vm
        inc_pct = 100.0 * (d["vm_steps"] - new_vm) / max(1, d["vm_steps"])
        tot_pct = 100.0 * (d["raw_steps"] - new_vm) / max(1, d["raw_steps"])
        final_summary["per_suite"][s] = {
            "raw_steps": d["raw_steps"],
            "head_vm_steps": d["vm_steps"],
            "new_vm_steps": new_vm,
            "super32_only_red_pct": 100.0 * (d["raw_steps"] - d["vm_steps"]) / max(1, d["raw_steps"]),
            "fi5_incremental_red_pct": inc_pct,
            "combined_vs_raw_red_pct": tot_pct,
        }
    eq8_inc = sum(v["fi5_incremental_red_pct"] for v in final_summary["per_suite"].values()) / len(suite_data)
    eq8_comb = sum(v["combined_vs_raw_red_pct"] for v in final_summary["per_suite"].values()) / len(suite_data)
    final_summary["overall"] = {
        "tot_raw_steps": tot_raw,
        "tot_head_vm_steps": tot_vm,
        "tot_new_vm_steps": tot_new_vm,
        "eq8_incremental_red_pct": eq8_inc,
        "tot_weighted_incremental_red_pct": 100.0 * (tot_vm - tot_new_vm) / max(1, tot_vm),
        "eq8_combined_vs_raw_red_pct": eq8_comb,
        "tot_weighted_combined_vs_raw_red_pct": 100.0 * (tot_raw - tot_new_vm) / max(1, tot_raw),
    }

    # Joint Primary-42 (41 fast + OP:255 cold escape) on post-FI5 VM dispatch stream.
    all_post_ops: set[str] = set()
    for c in post_op_counts.values():
        all_post_ops.update(c.keys())
    all_post_ops.discard("OP:255")
    scored_post = []
    for key in all_post_ops:
        sh = {s: post_op_counts[s][key] / max(1, final_summary["per_suite"][s]["new_vm_steps"]) for s in suite_data}
        sc = sum(wvec[s] * sh[s] for s in suite_data)
        scored_post.append((sc, key, sh))
    scored_post.sort(reverse=True)
    top41 = {k for _, k, _ in scored_post[:41]}
    joint_ps = {}
    for s in suite_data:
        nvm = max(1, final_summary["per_suite"][s]["new_vm_steps"])
        pri = sum(post_op_counts[s][k] for k in top41)
        cold = post_op_counts[s]["OP:255"]
        sec = nvm - pri - cold
        joint_ps[s] = {
            "primary_pct": 100.0 * pri / nvm,
            "secondary_pct": 100.0 * sec / nvm,
            "cold_pct": 100.0 * cold / nvm,
            "miss_pct": 100.0 * (sec + cold) / nvm,
        }
    final_summary["joint_primary42"] = {
        "top41": [
            {"id": k, "eq8_pct": 100.0 * sum(sh.values()) / len(suite_data)}
            for _, k, sh in scored_post[:41]
        ],
        "fi5_in_primary42": [k for _, k, _ in scored_post[:41] if k.startswith("FI5:")],
        "eq8_primary_pct": sum(v["primary_pct"] for v in joint_ps.values()) / len(suite_data),
        "eq8_secondary_pct": sum(v["secondary_pct"] for v in joint_ps.values()) / len(suite_data),
        "eq8_cold_pct": sum(v["cold_pct"] for v in joint_ps.values()) / len(suite_data),
        "per_suite": joint_ps,
    }
    return standalone, chosen_trace, final_summary


def aggregate_ngrams(
    suite_data: dict[str, dict[str, Any]], k: int, field: str = "ngrams", top_n: int = 20
) -> list[dict[str, Any]]:
    cands: set[tuple[str, ...]] = set()
    for d in suite_data.values():
        for tup, _ in d[field][k].most_common(40):
            cands.add(tup)
    rows = []
    for tup in cands:
        sh = {s: 100.0 * d[field][k][tup] / max(1, d["raw_steps"]) for s, d in suite_data.items()}
        eq8 = sum(sh.values()) / len(suite_data)
        n_pos = sum(1 for v in sh.values() if v >= 0.05)
        rows.append({"ngram": " -> ".join(tup), "eq8_pct": eq8, "suites_ge_005pct": n_pos, "per_suite_pct": sh})
    rows.sort(key=lambda r: (-r["eq8_pct"], -r["suites_ge_005pct"], r["ngram"]))
    return rows[:top_n]


def run_self_test(root: pathlib.Path) -> None:
    se = parse_existing_super_table(root)
    assert len(se) == 32, f"Expected 32 superTable entries, got {len(se)}"
    for name, meta in CANDIDATE_META.items():
        assert meta.operand_bytes <= 6, f"{name} exceeds 6 operand bytes: {meta.operand_bytes}"
        assert 2 <= meta.arity <= 4, f"{name} bad arity: {meta.arity}"
    # Verify weighted interval DP non-overlap property on overlapping test intervals.
    sv, picked = solve_weighted_interval_saved([(0, 2, 10), (1, 3, 25), (3, 2, 10), (4, 2, 12)])
    assert sv == 37 and [(p, l) for p, l, _ in picked] == [(1, 3), (4, 2)], (sv, picked)
    print(f"self-test OK: superTable={len(se)} candidates={len(CANDIDATE_META)} (all <= 6B ops) DP OK")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--root", type=pathlib.Path, default=pathlib.Path(__file__).resolve().parents[3])
    ap.add_argument("--trace-dir", type=pathlib.Path)
    ap.add_argument("--top-k", type=int, default=20, help="Number of incremental generic superops to select (15-25)")
    ap.add_argument("--min-suites", type=int, default=2, help="Minimum active suites for cross-suite selection")
    ap.add_argument("--weighting", choices=("equal", "total"), default="equal")
    ap.add_argument("--json-out", type=pathlib.Path)
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()

    if args.self_test:
        run_self_test(args.root)
        return 0
    if not args.trace_dir:
        ap.error("--trace-dir is required unless --self-test is passed")

    super_entries = parse_existing_super_table(args.root)
    suite_data = load_suite_prog_and_dyn(args.trace_dir, super_entries)

    print("=== Pre-SuperTable CFG-Safe N-Gram Top 12 (Equal-Weighted 8-Suite Mean % of Raw VM.stepSafe) ===")
    top_ngrams = {}
    for k in (1, 2, 3, 4):
        rows = aggregate_ngrams(suite_data, k, top_n=15)
        top_ngrams[str(k)] = rows
        print(f"  -- {k}-gram --")
        for r in rows[:10]:
            print(f"    eq8={r['eq8_pct']:5.2f}% suites={r['suites_ge_005pct']} | {r['ngram']}")

    trace_ngrams_agg = {
        str(k): aggregate_ngrams(suite_data, k, field="trace_ngrams", top_n=15) for k in (2, 3, 4)
    }

    standalone, chosen_trace, final_summary = mine_top_superops(
        suite_data, args.top_k, args.min_suites, args.weighting
    )

    print(
        f"\n=== Greedy Non-Overlapping DP Selection: Top-{len(chosen_trace)} Generic Pack64 SuperOps "
        f"(<=6B ops, >={args.min_suites} suites, weighting={args.weighting}) ==="
    )
    for row in chosen_trace:
        ps = row["marginal_per_suite_pct"]
        m = row["meta"]
        print(
            f"  {row['rank']:2d}. {row['name']:22s} ({m['arity']}op,{m['operand_bytes']}B) "
            f"dEq8=-{row['marginal_eq8_pct']:4.2f}% dTot=-{row['marginal_tot_pct']:4.2f}% "
            f"CumEq8=-{row['cumulative_inc_eq8_pct']:5.2f}% | "
            f"LR=-{ps['LRAT']:4.2f}% Ar=-{ps['Arisca']:4.2f}% UF=-{ps['UnionFind']:4.2f}% "
            f"BN=-{ps['BigNum']:4.2f}% Co=-{ps['Collatz']:4.2f}% Ki=-{ps['Kissat']:4.2f}%"
        )

    single_suite = [r for r in standalone if r["suites_nonzero"] == 1 and r["standalone_inc_eq8_pct"] > 0.05]
    if single_suite:
        print("\n=== Single-Suite High-Value Candidates (Excluded from >=2-Suite Core Set to Avoid Overfitting) ===")
        for r in single_suite[:6]:
            best_s = max(r["inc_per_suite_pct"], key=r["inc_per_suite_pct"].get)
            print(
                f"  {r['name']:22s} ({r['meta']['arity']}op,{r['meta']['operand_bytes']}B) "
                f"dEq8=-{r['standalone_inc_eq8_pct']:4.2f}% ({best_s}=-{r['inc_per_suite_pct'][best_s]:.2f}%)"
            )

    print("\n=== Predicted Dynamic Dispatch Reduction per Suite (Exact DP over All Basic Blocks) ===")
    for s, v in final_summary["per_suite"].items():
        print(
            f"  {s:10s}: raw={v['raw_steps']:13,d} headVM={v['head_vm_steps']:13,d} -> newVM={v['new_vm_steps']:13,d} "
            f"| inc_over_HEAD=-{v['fi5_incremental_red_pct']:5.2f}% (super32=-{v['super32_only_red_pct']:5.2f}%, "
            f"total_vs_raw=-{v['combined_vs_raw_red_pct']:5.2f}%)"
        )
    ov = final_summary["overall"]
    print(
        f"  {'EQ8-MEAN':10s}: inc_over_HEAD=-{ov['eq8_incremental_red_pct']:5.2f}% "
        f"(total_vs_raw=-{ov['eq8_combined_vs_raw_red_pct']:5.2f}%)"
    )
    print(
        f"  {'TOT-WGHT':10s}: raw={ov['tot_raw_steps']:13,d} headVM={ov['tot_head_vm_steps']:13,d} "
        f"-> newVM={ov['tot_new_vm_steps']:13,d} | inc_over_HEAD=-{ov['tot_weighted_incremental_red_pct']:5.2f}% "
        f"(total_vs_raw=-{ov['tot_weighted_combined_vs_raw_red_pct']:5.2f}%)"
    )

    jp = final_summary["joint_primary42"]
    print(
        f"\n=== Joint Post-FI5 SuperOps + Primary-42 Re-Ranking "
        f"(FI-5 ops entering Primary-42: {len(jp['fi5_in_primary42'])}) ==="
    )
    print(f"  Promoted new FI-5 superops into Prim-42: {jp['fi5_in_primary42']}")
    print(
        f"  EQ8-MEAN Post-FI5 Prim-42: Prim={jp['eq8_primary_pct']:.2f}% "
        f"Sec={jp['eq8_secondary_pct']:.2f}% Cold={jp['eq8_cold_pct']:.2f}%"
    )
    for s, pv in jp["per_suite"].items():
        print(
            f"    {s:10s}: Prim={pv['primary_pct']:6.2f}% Sec={pv['secondary_pct']:6.2f}% "
            f"Cold={pv['cold_pct']:5.2f}% Miss={pv['miss_pct']:6.2f}%"
        )

    if args.json_out:
        payload = {
            "weighting": args.weighting,
            "top_k": args.top_k,
            "min_suites": args.min_suites,
            "ngrams": top_ngrams,
            "trace_ngrams": trace_ngrams_agg,
            "standalone_candidates": standalone,
            "selected_superops": chosen_trace,
            "single_suite_notables": single_suite,
            "final_reduction_summary": final_summary,
        }
        args.json_out.write_text(json.dumps(payload, indent=2), encoding="utf-8")
        print(f"\nWrote JSON output -> {args.json_out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
