#!/usr/bin/env python3
"""Tier-1A FastInterp (FI-5): 8-Suite Primary-42/64/80 Opcode Re-Ranker.

Reads `Pack64.lean`, `Pack64VMStep.lean`, and `SuperOpSpec.lean` (read-only) along with
per-suite static bytecode dumps (`prog_*.jsonl`) and exact `VM.stepSafe` dynamic execution
traces (`dyn_*.tsv`) across all 8 FastInterp suites (`Collatz`, `UnionFind`, `LRAT`,
`BigNum`, `Arisca`, `Bitblast`, `Cec`, `Kissat`).

Quantifies exact Primary (`0..40`) vs Secondary (`41..113`) vs Cold (`255`) dynamic
dispatch hit/miss breakdowns (explicitly spotlighting LRAT `50.67x` and Arisca `35.85x`),
computes optimal 42-arm (single-table SimplifyCFG limit), 64-arm, and 80-arm primary
dispatch tables minimizing equal-weighted 8-suite secondary/cold misses (and compares vs
total-dispatch weighting and cold-promotion ceilings).
"""

from __future__ import annotations

import sys

sys.dont_write_bytecode = True

import argparse
import json
import math
import pathlib
import re
from collections import Counter
from dataclasses import dataclass
from typing import Any

# Canonical 8-suite trace workload definitions matching `bench/fastinterp/solvers.sh`.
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

BASE_OPCODE_NAMES: dict[int, str] = {
    0: "jult", 1: "jeqI8", 3: "juge", 4: "ld4x", 6: "st4", 9: "addM64",
    10: "movI32", 11: "addI64", 12: "lshrI", 13: "jnz", 16: "mov",
    17: "addI32", 18: "ld8d", 21: "shlI32", 22: "st4x", 25: "ld4",
    26: "andI32", 27: "jneI8", 28: "ld8", 29: "shlI64", 31: "xorI32",
    32: "or", 34: "jneI_pool", 35: "jeq", 37: "trunc32", 39: "subI64",
    41: "ld1", 42: "st8", 44: "xor", 45: "jmp", 46: "jne", 47: "mulI32",
    48: "and", 50: "jtst_pool", 51: "addM32", 57: "mulI64", 58: "subI32",
    61: "jtst8", 65: "subM64", 66: "ld1x", 67: "jeqI_pool", 68: "ret",
    70: "call", 72: "jntst8", 74: "cmpIuge32", 75: "orI32", 77: "st1",
    78: "cmpIult32", 80: "mulM64", 81: "lshr", 82: "andI_pool16",
    83: "shlM64", 84: "subM32", 85: "addc64", 86: "cmpIuge_pool",
    87: "movI_pool16", 88: "cmpIsge8", 89: "umulw64", 90: "cmpIeq32",
    91: "jvge", 92: "orI_pool16", 93: "notM64", 94: "cmpIne32", 95: "st8d",
    96: "trunc8", 97: "jntst_pool", 98: "jslt8", 99: "cmpIult_pool",
    100: "cmp_eq", 101: "cmpIslt64_32", 102: "st1x", 103: "incjlt",
    104: "cmp_uge", 105: "cmp_ugt", 106: "cmp_ule", 107: "subb64",
    108: "cmpIule32", 109: "cmpIugt32", 110: "cmp_ult", 111: "cmp_ne",
    112: "jvgt", 113: "jsgt8", 255: "COLD(255)",
}


@dataclass(frozen=True)
class Pack64Spec:
    primary_ops: list[int]
    secondary_ops: list[int]
    super_entries: dict[int, tuple[int, int, tuple[str, ...]]]
    op_labels: dict[int, str]


@dataclass
class SuiteStats:
    name: str
    static_ins: int
    raw_steps: int
    vm_steps: int
    p0a_counts: Counter[int]
    head_counts: Counter[int]
    cold_reasons: Counter[tuple[str, Any, Any, Any, Any, Any]]

    def tier_breakdown(self, spec: Pack64Spec, counts: Counter[int]) -> dict[str, float]:
        pri_set = set(spec.primary_ops) - {255}
        sec_set = set(spec.secondary_ops)
        pri = sum(v for k, v in counts.items() if k in pri_set)
        sec = sum(v for k, v in counts.items() if k in sec_set)
        cold = counts[255]
        tot = max(1, self.vm_steps)
        return {
            "primary_pct": 100.0 * pri / tot,
            "secondary_pct": 100.0 * sec / tot,
            "cold_pct": 100.0 * cold / tot,
            "miss_pct": 100.0 * (sec + cold) / tot,
            "super32_saved_pct": 100.0 * (self.raw_steps - self.vm_steps) / max(1, self.raw_steps),
        }


def parse_pack64_spec(root: pathlib.Path) -> Pack64Spec:
    """Parse current Primary, Secondary, and SuperTable specs from Lean sources."""
    step_src = (root / "LeanQbe/T/FastInterp/Pack64VMStep.lean").read_text(encoding="utf-8")
    sup_src = (root / "LeanQbe/T/FastInterp/SuperOpSpec.lean").read_text(encoding="utf-8")

    head_part, tail_part = step_src.split("def stepPacked", 1)
    sec_part = head_part.split("def stepPackSecondary", 1)[1]
    sec_ops = sorted(set(int(x) for x in re.findall(r"^\s*\|\s*(\d+)\s*=>", sec_part, re.M)))
    m_pri = re.search(r"match hOp : pb0 w hf with(.*?)\n\s*\|\s*_\s*=>", tail_part, re.S)
    if not m_pri:
        raise RuntimeError("Could not parse primary match block in Pack64VMStep.lean")
    pri_ops = sorted(set(int(x) for x in re.findall(r"^\s*\|\s*(\d+)\s*=>", m_pri.group(1), re.M)))

    super_entries: dict[int, tuple[int, int, tuple[str, ...]]] = {}
    for sid, m in enumerate(
        re.finditer(r"⟨\s*(\d+)\s*,\s*\.(pair|triple)\s+([^\n⟩]+)⟩", sup_src), start=1
    ):
        opc = int(m.group(1))
        arity = 2 if m.group(2) == "pair" else 3
        parts = tuple(p.lstrip(".") for p in m.group(3).split())
        super_entries[sid] = (opc, arity, parts)

    op_labels = dict(BASE_OPCODE_NAMES)
    for opc, _ar, parts in super_entries.values():
        op_labels[opc] = "SUPER(" + ",".join(parts) + ")"
    return Pack64Spec(pri_ops, sec_ops, super_entries, op_labels)


def load_prog_jsonl(path: pathlib.Path) -> list[dict[str, Any]]:
    with path.open(encoding="utf-8") as f:
        return [json.loads(line) for line in f]


def load_dyn_tsv(path: pathlib.Path) -> tuple[int, dict[int, int]]:
    steps = 0
    pc_exec: dict[int, int] = {}
    with path.open(encoding="utf-8") as f:
        for line in f:
            if line.startswith("# meta"):
                for tok in line.split():
                    if tok.startswith("steps="):
                        steps = int(tok.split("=", 1)[1])
                continue
            if line.startswith("P\t"):
                parts = line.split("\t")
                pc_exec[int(parts[1])] = int(parts[2])
    return steps, pc_exec


def map_p0a_to_head_opcode(ins: dict[str, Any]) -> int:
    """Map `5f09f8800` traced `pack_p0a` to `HEAD (94fd7ccf5)` opcodes (`112/113/decC16`)."""
    pop = int(ins["pack_p0a"])
    if pop != 255:
        return pop
    op = ins["op"]
    if op == "jvgt":
        return 112
    if op == "jsgt8":
        return 113
    # HEAD's decC16 widens const pool indices from 8-bit (256) to 16-bit (65536) for 82/87/92;
    # all 8 benchmark Progs have <= 80414 insns so pool count is strictly < 65536.
    if op == "andI":
        return 82
    if op == "movI":
        return 87
    if op == "orI":
        return 92
    return 255


def cold_signature(ins: dict[str, Any]) -> tuple[str, Any, Any, Any, Any, Any]:
    op = ins["op"]
    return (op, ins.get("cmp"), ins.get("m"), ins.get("sh"), ins.get("amt"), ins.get("n"))


def collect_suite_stats(trace_dir: pathlib.Path, spec: Pack64Spec) -> dict[str, SuiteStats]:
    out: dict[str, SuiteStats] = {}
    for sname, (prog_name, runs) in SUITE_SPECS.items():
        insns = load_prog_jsonl(trace_dir / f"prog_{prog_name}.jsonl")
        n = len(insns)
        suppressed = [False] * n
        i = 0
        while i < n:
            sid = int(insns[i]["sup_p0a"])
            if sid > 0:
                _opc, arity, _parts = spec.super_entries[sid]
                for j in range(1, arity):
                    if i + j < n:
                        suppressed[i + j] = True
                i += arity
            else:
                i += 1

        raw_steps = 0
        vm_steps = 0
        p0a_counts: Counter[int] = Counter()
        head_counts: Counter[int] = Counter()
        cold_reasons: Counter[tuple[str, Any, Any, Any, Any, Any]] = Counter()

        for tag, weight in runs:
            steps, pc_exec = load_dyn_tsv(trace_dir / f"dyn_{tag}.tsv")
            raw_steps += steps * weight
            for pc, ex in pc_exec.items():
                if suppressed[pc]:
                    continue
                cnt = ex * weight
                vm_steps += cnt
                ins = insns[pc]
                p0a_counts[int(ins["pack_p0a"])] += cnt
                hop = map_p0a_to_head_opcode(ins)
                head_counts[hop] += cnt
                if hop == 255:
                    cold_reasons[cold_signature(ins)] += cnt

        out[sname] = SuiteStats(sname, n, raw_steps, vm_steps, p0a_counts, head_counts, cold_reasons)
    return out


def suite_weights(stats: dict[str, SuiteStats], mode: str) -> dict[str, float]:
    if mode == "equal":
        return {s: 1.0 / len(stats) for s in stats}
    if mode == "total":
        tot = sum(st.vm_steps for st in stats.values())
        return {s: stats[s].vm_steps / max(1, tot) for s in stats}
    raise ValueError(f"Unsupported weighting mode: {mode}")


def rank_opcodes(
    stats: dict[str, SuiteStats],
    spec: Pack64Spec,
    weights: dict[str, float],
    include_cold: bool = False,
) -> list[dict[str, Any]]:
    """Rank all observed Pack64 opcodes descending by weighted VM dispatch share."""
    all_ops: set[int] = set()
    for st in stats.values():
        all_ops.update(st.head_counts.keys())
    if not include_cold:
        all_ops.discard(255)

    pri_set = set(spec.primary_ops) - {255}
    ranked = []
    for opc in all_ops:
        per_suite = {s: st.head_counts[opc] / max(1, st.vm_steps) for s, st in stats.items()}
        w_score = sum(weights[s] * per_suite[s] for s in stats)
        eq8 = sum(per_suite.values()) / len(stats)
        tot_share = sum(st.head_counts[opc] for st in stats.values()) / max(
            1, sum(st.vm_steps for st in stats.values())
        )
        tier = "COLD" if opc == 255 else ("PRI" if opc in pri_set else "SEC")
        ranked.append(
            {
                "op": opc,
                "label": spec.op_labels.get(opc, f"op_{opc}"),
                "tier_cur": tier,
                "weighted_share": w_score,
                "eq8_share": eq8,
                "tot_share": tot_share,
                "per_suite": per_suite,
            }
        )
    ranked.sort(key=lambda r: (-r["weighted_share"], -r["tot_share"], r["op"]))
    return ranked


def simulate_primary_arms(
    stats: dict[str, SuiteStats],
    ranked_noncold: list[dict[str, Any]],
    arms: int,
    reserve_cold_slot: bool = True,
) -> dict[str, Any]:
    """Simulate a Primary dispatch table of size `arms` (reserving slot 255 when configured)."""
    n_fast = arms - 1 if reserve_cold_slot else arms
    chosen = [r["op"] for r in ranked_noncold[:n_fast]]
    chosen_set = set(chosen)
    per_suite = {}
    for sname, st in stats.items():
        pri_fast = sum(st.head_counts[op] for op in chosen_set)
        cold = st.head_counts[255]
        sec = st.vm_steps - pri_fast - cold
        tot = max(1, st.vm_steps)
        per_suite[sname] = {
            "primary_fast_pct": 100.0 * pri_fast / tot,
            "secondary_pct": 100.0 * sec / tot,
            "cold_pct": 100.0 * cold / tot,
            "miss_pct": 100.0 * (sec + cold) / tot,
            "sec_miss_only_pct": 100.0 * sec / tot,
        }
    eq8_pri = sum(v["primary_fast_pct"] for v in per_suite.values()) / len(per_suite)
    eq8_sec = sum(v["secondary_pct"] for v in per_suite.values()) / len(per_suite)
    eq8_cold = sum(v["cold_pct"] for v in per_suite.values()) / len(per_suite)
    eq8_miss = sum(v["miss_pct"] for v in per_suite.values()) / len(per_suite)
    return {
        "arms": arms,
        "fast_opcodes": chosen,
        "reserve_cold_slot": reserve_cold_slot,
        "eq8_primary_fast_pct": eq8_pri,
        "eq8_secondary_pct": eq8_sec,
        "eq8_cold_pct": eq8_cold,
        "eq8_miss_pct": eq8_miss,
        "per_suite": per_suite,
    }


def cold_label(sig: tuple[str, Any, Any, Any, Any, Any]) -> str:
    op, cmp_c, m, sh, amt, n = sig
    if op == "sext":
        return f"sext_sh{sh}_w{64 if m == 0xffffffffffffffff else 32}"
    if op == "ashrI":
        return f"ashrI_amt{amt}_sh{sh}"
    if op == "cmpI":
        cnames = ["eq", "ne", "ult", "ule", "ugt", "uge", "slt", "sle", "sgt", "sge"]
        cn = cnames[cmp_c] if isinstance(cmp_c, int) and cmp_c < 10 else str(cmp_c)
        return f"cmpI_{cn}_sh{sh}"
    if op in ("addI", "mulI", "subI"):
        w = 64 if m == 0xffffffffffffffff else 32
        return f"{op}{w}_imm64"
    w = f"_{64 if m == 0xffffffffffffffff else 32}" if m is not None else (f"_n{n}" if n is not None else "")
    return f"{op}{w}"


def simulate_cold_promotion(
    stats: dict[str, SuiteStats],
    spec: Pack64Spec,
    weights: dict[str, float],
    arms: int,
    promote_top_k: int = 8,
) -> dict[str, Any]:
    """Upper bound if top generic Cold(255) families receive packed encodings and compete for Primary."""
    cold_fams: Counter[str] = Counter()
    fam_per_suite: dict[str, Counter[str]] = {s: Counter() for s in stats}
    for s, st in stats.items():
        for sig, cnt in st.cold_reasons.items():
            lbl = cold_label(sig)
            cold_fams[lbl] += cnt
            fam_per_suite[s][lbl] += cnt

    # Rank cold families by weighted share across suites.
    cand_fams = sorted(
        cold_fams.keys(),
        key=lambda lbl: -sum(weights[s] * fam_per_suite[s][lbl] / max(1, stats[s].vm_steps) for s in stats),
    )[:promote_top_k]

    items: list[tuple[str, dict[str, float]]] = []
    for r in rank_opcodes(stats, spec, weights, include_cold=False):
        items.append((f"{r['op']}:{r['label']}", r["per_suite"]))
    for lbl in cand_fams:
        items.append((f"COLD+:{lbl}", {s: fam_per_suite[s][lbl] / max(1, stats[s].vm_steps) for s in stats}))
    items.sort(key=lambda kv: -sum(weights[s] * kv[1][s] for s in stats))

    n_fast = arms - 1
    chosen = items[:n_fast]
    chosen_names = {k for k, _ in chosen}
    rem_cold_pct_by_suite = {}
    sec_pct_by_suite = {}
    pri_pct_by_suite = {}
    for s, st in stats.items():
        pri_sh = sum(sh[s] for k, sh in chosen)
        promoted_cold_sh = sum(fam_per_suite[s][lbl] / max(1, st.vm_steps) for lbl in cand_fams)
        rem_cold_sh = max(0.0, st.head_counts[255] / max(1, st.vm_steps) - promoted_cold_sh)
        sec_sh = max(0.0, 1.0 - pri_sh - rem_cold_sh)
        pri_pct_by_suite[s] = 100.0 * pri_sh
        sec_pct_by_suite[s] = 100.0 * sec_sh
        rem_cold_pct_by_suite[s] = 100.0 * rem_cold_sh
    return {
        "arms": arms,
        "promoted_cold": cand_fams,
        "chosen_top": [k for k, _ in chosen],
        "eq8_primary_pct": sum(pri_pct_by_suite.values()) / len(stats),
        "eq8_secondary_pct": sum(sec_pct_by_suite.values()) / len(stats),
        "eq8_cold_pct": sum(rem_cold_pct_by_suite.values()) / len(stats),
        "per_suite": {
            s: {
                "primary_pct": pri_pct_by_suite[s],
                "secondary_pct": sec_pct_by_suite[s],
                "cold_pct": rem_cold_pct_by_suite[s],
                "miss_pct": sec_pct_by_suite[s] + rem_cold_pct_by_suite[s],
            }
            for s in stats
        },
        "promoted_into_primary": [k for k in chosen_names if k.startswith("COLD+:")],
    }


def run_self_test(root: pathlib.Path) -> None:
    spec = parse_pack64_spec(root)
    assert len(spec.primary_ops) == 42, f"Expected 42 primary literal arms, got {len(spec.primary_ops)}"
    assert len(spec.secondary_ops) == 73, f"Expected 73 secondary arms, got {len(spec.secondary_ops)}"
    assert len(spec.super_entries) == 32, f"Expected 32 superTable entries, got {len(spec.super_entries)}"
    assert set(spec.primary_ops).isdisjoint(set(spec.secondary_ops)), "Primary and Secondary overlap"
    assert 255 in spec.primary_ops, "Expected 255 cold escape in primary literal arms"
    print(
        f"self-test OK: primary_arms={len(spec.primary_ops)} secondary_arms={len(spec.secondary_ops)} "
        f"superTable={len(spec.super_entries)}"
    )


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--root",
        type=pathlib.Path,
        default=pathlib.Path(__file__).resolve().parents[3],
        help="LeanQbe repository root",
    )
    ap.add_argument("--trace-dir", type=pathlib.Path, help="Directory with prog_*.jsonl and dyn_*.tsv traces")
    ap.add_argument("--arms", default="42,64,80", help="Comma-separated primary arm budgets to solve")
    ap.add_argument("--weighting", choices=("equal", "total"), default="equal", help="8-suite objective weighting")
    ap.add_argument("--json-out", type=pathlib.Path, help="Optional path to write full JSON summary")
    ap.add_argument("--self-test", action="store_true", help="Validate Lean Pack64 spec parsing and exit")
    args = ap.parse_args()

    if args.self_test:
        run_self_test(args.root)
        return 0
    if not args.trace_dir:
        ap.error("--trace-dir is required unless --self-test is passed")

    spec = parse_pack64_spec(args.root)
    stats = collect_suite_stats(args.trace_dir, spec)
    weights = suite_weights(stats, args.weighting)
    arms_list = [int(x.strip()) for x in args.arms.split(",") if x.strip()]

    print("=== Current Pack64VM HEAD (94fd7ccf5) Baseline: Primary(0..40) / Secondary(41..113) / Cold(255) ===")
    base_pri_eq = []
    base_sec_eq = []
    base_cold_eq = []
    base_miss_eq = []
    for sname, st in stats.items():
        b = st.tier_breakdown(spec, st.head_counts)
        b_p0a = st.tier_breakdown(spec, st.p0a_counts)
        base_pri_eq.append(b["primary_pct"])
        base_sec_eq.append(b["secondary_pct"])
        base_cold_eq.append(b["cold_pct"])
        base_miss_eq.append(b["miss_pct"])
        note = ""
        if sname == "LRAT":
            note = " [SPOTLIGHT 50.67x vs C]"
        elif sname == "Arisca":
            note = " [SPOTLIGHT 35.85x vs C]"
        print(
            f"  {sname:10s}: VM_steps={st.vm_steps:13,d} Prim={b['primary_pct']:6.2f}% "
            f"Sec={b['secondary_pct']:6.2f}% Cold={b['cold_pct']:5.2f}% Miss={b['miss_pct']:6.2f}% "
            f"(super32={b['super32_saved_pct']:5.2f}%, p0a_cold={b_p0a['cold_pct']:5.2f}%){note}"
        )

    tot_vm = sum(st.vm_steps for st in stats.values())
    pri_tot = 100.0 * sum(
        sum(st.head_counts[op] for op in set(spec.primary_ops) - {255}) for st in stats.values()
    ) / tot_vm
    sec_tot = 100.0 * sum(sum(st.head_counts[op] for op in spec.secondary_ops) for st in stats.values()) / tot_vm
    cold_tot = 100.0 * sum(st.head_counts[255] for st in stats.values()) / tot_vm
    print(
        f"  {'EQ8-MEAN':10s}:              Prim={sum(base_pri_eq)/8:6.2f}% "
        f"Sec={sum(base_sec_eq)/8:6.2f}% Cold={sum(base_cold_eq)/8:5.2f}% Miss={sum(base_miss_eq)/8:6.2f}%"
    )
    print(
        f"  {'TOT-WGHT':10s}: VM_steps={tot_vm:13,d} Prim={pri_tot:6.2f}% "
        f"Sec={sec_tot:6.2f}% Cold={cold_tot:5.2f}% Miss={sec_tot + cold_tot:6.2f}%"
    )

    ranked_all = rank_opcodes(stats, spec, weights, include_cold=True)
    ranked_noncold = [r for r in ranked_all if r["op"] != 255]

    print(f"\n=== Ranked Opcodes Across All 8 Suites (weighting={args.weighting}) ===")
    for idx, r in enumerate(ranked_all[:48], 1):
        ps = r["per_suite"]
        print(
            f"  {idx:2d}. op={r['op']:3d} [{r['tier_cur']:4s}] {r['label']:26s} "
            f"wght={100*r['weighted_share']:5.2f}% eq8={100*r['eq8_share']:5.2f}% | "
            f"LR={100*ps['LRAT']:5.2f}% Ar={100*ps['Arisca']:5.2f}% UF={100*ps['UnionFind']:5.2f}% "
            f"Kis={100*ps['Kissat']:5.2f}%"
        )

    opt_tables: dict[int, dict[str, Any]] = {}
    promo_tables: dict[int, dict[str, Any]] = {}
    for arms in arms_list:
        res = simulate_primary_arms(stats, ranked_noncold, arms, reserve_cold_slot=True)
        opt_tables[arms] = res
        cur_sec_eq = sum(base_sec_eq) / 8.0
        delta_sec = res["eq8_secondary_pct"] - cur_sec_eq
        lrat_res = res["per_suite"]["LRAT"]
        aris_res = res["per_suite"]["Arisca"]
        print(
            f"\n=== Optimal {arms}-Arm Primary Table (1..{arms-1} fast + 255 cold-escape, weighting={args.weighting}) ==="
        )
        print(
            f"  EQ8: PrimFast={res['eq8_primary_fast_pct']:.2f}% Sec={res['eq8_secondary_pct']:.2f}% "
            f"(dSec={delta_sec:+.2f}pp) Cold={res['eq8_cold_pct']:.2f}% TotMiss={res['eq8_miss_pct']:.2f}%"
        )
        print(
            f"  LRAT: Prim={lrat_res['primary_fast_pct']:.2f}% Sec={lrat_res['secondary_pct']:.2f}% "
            f"Cold={lrat_res['cold_pct']:.2f}% Miss={lrat_res['miss_pct']:.2f}% | "
            f"Arisca: Prim={aris_res['primary_fast_pct']:.2f}% Sec={aris_res['secondary_pct']:.2f}% "
            f"Cold={aris_res['cold_pct']:.2f}% Miss={aris_res['miss_pct']:.2f}%"
        )
        promo = simulate_cold_promotion(stats, spec, weights, arms, promote_top_k=8)
        promo_tables[arms] = promo
        print(
            f"  With Top-8 Cold Promotions ({len(promo['promoted_into_primary'])} in Prim-{arms}): "
            f"EQ8 Prim={promo['eq8_primary_pct']:.2f}% Sec={promo['eq8_secondary_pct']:.2f}% "
            f"Cold={promo['eq8_cold_pct']:.2f}% Miss={promo['eq8_secondary_pct']+promo['eq8_cold_pct']:.2f}% | "
            f"LRAT Miss={promo['per_suite']['LRAT']['miss_pct']:.2f}%"
        )
        print("  Per-Suite Optimal Table Breakdown:")
        for sname, pv in res["per_suite"].items():
            b = stats[sname].tier_breakdown(spec, stats[sname].head_counts)
            print(
                f"    {sname:10s}: Prim {b['primary_pct']:5.2f}% -> {pv['primary_fast_pct']:5.2f}% "
                f"(Sec {b['secondary_pct']:5.2f}% -> {pv['secondary_pct']:5.2f}%, Cold {pv['cold_pct']:5.2f}%)"
            )

    # Highlight swaps relative to current Primary-42
    cur_pri = set(spec.primary_ops) - {255}
    opt41 = set(opt_tables[42]["fast_opcodes"]) if 42 in opt_tables else set()
    if opt41:
        promoted = sorted(opt41 - cur_pri, key=lambda o: -sum(weights[s] * stats[s].head_counts[o] / stats[s].vm_steps for s in stats))
        demoted = sorted(cur_pri - opt41, key=lambda o: sum(weights[s] * stats[s].head_counts[o] / stats[s].vm_steps for s in stats))
        print(f"\n=== Primary-42 Re-Ranking Swaps ({len(promoted)} promoted, {len(demoted)} demoted) ===")
        for p, d in zip(promoted, demoted):
            print(f"  PROMOTE op={p:3d} ({spec.op_labels[p]:24s})  <-->  DEMOTE op={d:3d} ({spec.op_labels[d]:24s})")

    if args.json_out:
        payload = {
            "weighting": args.weighting,
            "baseline_head": {s: st.tier_breakdown(spec, st.head_counts) for s, st in stats.items()},
            "baseline_p0a": {s: st.tier_breakdown(spec, st.p0a_counts) for s, st in stats.items()},
            "vm_steps": {s: st.vm_steps for s, st in stats.items()},
            "raw_steps": {s: st.raw_steps for s, st in stats.items()},
            "cold_breakdown_head": {
                s: [{"sig": cold_label(k), "count": v, "pct": 100.0 * v / st.vm_steps}
                    for k, v in st.cold_reasons.most_common(12)]
                for s, st in stats.items()
            },
            "ranked_opcodes": ranked_all,
            "optimal_tables": opt_tables,
            "cold_promotion_ceilings": promo_tables,
        }
        args.json_out.write_text(json.dumps(payload, indent=2), encoding="utf-8")
        print(f"\nWrote JSON output -> {args.json_out}")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
