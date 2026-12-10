#!/usr/bin/env python3
"""Analyzer for `sundance_bench_v1` multi-lane benchmarks & 4-stage proof overhead (`SUN-ROAD-8`).

Computes:
  1. Per-lane & per-theory solved counts (`SAT`, `UNSAT`, `UNKNOWN`, `TIMEOUT`, `OOM`, `ERR`),
     PAR-2 scores, and pairwise common-solved `W-GM` / `W-AM` ratios (`20.0 ms` floor + unclamped).
  2. Zero-tolerance soundness audit (`0` SAT/UNSAT contradictions, `100%` valid SAT models,
     `100%` `cpc_check_sundance_core_bytes == 1` acceptance on certified UNSAT proofs).
  3. Complete **4-stage proof-emission & certificate-checking overhead breakdown**:
       Stage 1: `solve_only_ms`      (raw solver without proof emission or checking)
       Stage 2: `solve_emit_ms`      (solver with `CPCP` proof emission, `emit_overhead_pct`)
       Stage 3: `check_ms`           (`cpc_check_sundance_core_bytes` standalone time, reported as
                                      `check_overhead_vs_solve_pct` and `check_pct_of_certified`)
       Stage 4: `total_certified_ms` (`solve_emit_ms + check_ms`, `total_certified_ratio`
                                      `total_certified / solve_only`)
     broken down across all 8 canonical theories (`Prop`, `QF_UF`, `QF_LRA`, `QF_LIA`, `QF_LIRA`,
     `QF_DT`, `QF_BV`, `Quant`) AND across all checker lanes (`sun_chk_qbe`, `sun_chk_c0`,
     `sun_chk_fi`).

Pure Python 3 stdlib only.
"""
from __future__ import annotations

import argparse
import json
import lzma
import math
from pathlib import Path
import statistics
import sys
from typing import Any, Iterable, Sequence

sys.dont_write_bytecode = True

CANONICAL_THEORIES: tuple[str, ...] = (
    "Prop",
    "QF_UF",
    "QF_LRA",
    "QF_LIA",
    "QF_LIRA",
    "QF_DT",
    "QF_BV",
    "Quant",
)

ARCHIVE_THEORIES: tuple[str, ...] = (
    "Prop",
    "QF_UF",
    "QF_LRA",
    "QF_LIA",
    "QF_LIRA",
    "QF_DT",
    "QF_BV",
    "QF_Array",
    "Quant",
    "Other",
)

# Maps all 41 SMT-LIB2 archive logics (plus canonical tags) into the 10 Sundance families.
LOGIC_TO_THEORY: dict[str, str] = {
    "PROP": "Prop",
    "QF_BOOL": "Prop",
    "BOOL": "Prop",
    "QF_UF": "QF_UF",
    "QF_LRA": "QF_LRA",
    "QF_RDL": "QF_LRA",
    "QF_LIA": "QF_LIA",
    "QF_IDL": "QF_LIA",
    "QF_LIRA": "QF_LIRA",
    "QF_UFLIA": "QF_LIRA",
    "QF_UFLRA": "QF_LIRA",
    "QF_UFLIRA": "QF_LIRA",
    "QF_UFIDL": "QF_LIRA",
    "QF_DT": "QF_DT",
    "QF_UFDT": "QF_DT",
    "QF_UFDTLIA": "QF_DT",
    "QF_UFDTLIRA": "QF_DT",
    "QF_UFBVDT": "QF_DT",
    "QF_BV": "QF_BV",
    "QF_UFBV": "QF_BV",
    "QF_AX": "QF_Array",
    "QF_ALIA": "QF_Array",
    "QF_AUFLIA": "QF_Array",
    "QF_ABV": "QF_Array",
    "QF_AUFBV": "QF_Array",
    "QF_ARRAY": "QF_Array",
    "QUANT": "Quant",
    "UF": "Quant",
    "LIA": "Quant",
    "LRA": "Quant",
    "BV": "Quant",
    "UFLIA": "Quant",
    "UFLRA": "Quant",
    "UFIDL": "Quant",
    "UFBV": "Quant",
    "UFDT": "Quant",
    "UFDTLIA": "Quant",
    "UFDTLIRA": "Quant",
    "ABV": "Quant",
    "ALIA": "Quant",
    "AUFLIA": "Quant",
    "AUFLIRA": "Quant",
    "AUFBVFPDTNIRA": "Quant",
    "QF_NIA": "Other",
    "QF_SLIA": "Other",
    "OTHER": "Other",
}

CHECKER_LANE_FIELD_MAP: dict[str, str] = {
    "sun_chk_qbe": "check_native_ms",
    "sun_chk_c0": "check_c0_ms",
    "sun_chk_fi": "check_fi_ms",
}

REQUIRED_SCHEMA = "sundance_bench_v1"
DEFAULT_GM_FLOOR_MS = 20.0
CHECKER_GM_FLOOR_MS = 1.0
UNCLAMPED_FLOOR_MS = 1e-4


def canonicalize_theory(raw_logic: str) -> str:
    """Map raw SMT-LIB2 logic / manifest theory tag into the canonical Sundance families."""
    u = (raw_logic or "").strip()
    mapped = LOGIC_TO_THEORY.get(u.upper())
    if mapped is not None:
        return mapped
    return u or "Unknown"


def canonical_instance_id(rec: dict[str, Any]) -> str:
    """Return normalized instance key preferring `instance_id` over `instance`."""
    val = rec.get("instance_id")
    if val is not None and str(val).strip():
        return str(val)
    inst = rec.get("instance")
    if inst is not None and str(inst).strip():
        return str(inst)
    raise ValueError("sundance_bench_v1 record missing both 'instance_id' and 'instance'")


def normalize_arch(raw_arch: Any, lane: str = "") -> str:
    """Normalize architecture tag to `x86_64` or `aarch64`."""
    low = str(raw_arch or "").strip().lower()
    if low in ("aarch64", "arm64", "arm"):
        return "aarch64"
    if low in ("x86_64", "x64", "x86-64", "amd64"):
        return "x86_64"
    ln = lane.strip().lower()
    if ln.endswith(("_arm64", "_aarch64")):
        return "aarch64"
    return "x86_64"


def load_jsonl_records(paths: Sequence[Path]) -> list[dict[str, Any]]:
    """Load and schema-check `sundance_bench_v1` JSONL (or `.jsonl.xz`) records."""
    records: list[dict[str, Any]] = []
    for p in paths:
        raw_text = (
            lzma.decompress(p.read_bytes()).decode("utf-8")
            if p.suffix == ".xz"
            else p.read_text(encoding="utf-8")
        )
        for line_no, raw in enumerate(raw_text.splitlines(), start=1):
            s = raw.strip()
            if not s:
                continue
            rec = json.loads(s)
            if rec.get("schema") != REQUIRED_SCHEMA:
                raise ValueError(
                    f"{p}:{line_no}: expected schema {REQUIRED_SCHEMA!r}, got {rec.get('schema')!r}"
                )
            canonical_instance_id(rec)
            raw_th = rec.get("raw_logic") or rec.get("theory") or "Unknown"
            rec["raw_logic"] = raw_th
            rec["theory"] = canonicalize_theory(str(rec.get("theory") or raw_th))
            records.append(rec)
    if not records:
        raise ValueError("No sundance_bench_v1 records loaded")
    return records


def _dedup_median_reps(records: Sequence[dict[str, Any]]) -> list[dict[str, Any]]:
    """Aggregate repeated `(arch, lane, instance_id)` runs by median `solve_ms`."""
    grouped: dict[tuple[str, str, str], list[dict[str, Any]]] = {}
    order: list[tuple[str, str, str]] = []
    for r in records:
        ln = str(r["lane"])
        key = (normalize_arch(r.get("arch"), ln), ln, canonical_instance_id(r))
        if key not in grouped:
            grouped[key] = []
            order.append(key)
        grouped[key].append(r)

    out: list[dict[str, Any]] = []
    num_fields = (
        "solve_ms",
        "solve_only_ms",
        "solve_emit_ms",
        "proof_emit_ms",
        "check_ms",
        "check_native_ms",
        "check_c0_ms",
        "check_fi_ms",
        "total_certified_ms",
        "e2e_self_cert_ms",
    )
    for key in order:
        grp = grouped[key]
        merged = dict(grp[0])
        merged["theory"] = canonicalize_theory(str(merged.get("theory") or merged.get("raw_logic") or "Unknown"))
        if len(grp) == 1:
            out.append(merged)
            continue
        for nf in num_fields:
            vals = [float(x[nf]) for x in grp if x.get(nf) is not None]
            if vals:
                merged[nf] = statistics.median(vals)
        out.append(merged)
    return out


def _safe_ratio_pct(num: float, den: float) -> float | None:
    if den <= 0.0:
        return None
    return 100.0 * num / den


def _geomean_ratios(pairs: Sequence[tuple[float, float]], floor_ms: float) -> float | None:
    if not pairs:
        return None
    acc = sum(math.log(max(floor_ms, a) / max(floor_ms, b)) for a, b in pairs)
    return math.exp(acc / len(pairs))


def audit_integrity(
    records: Sequence[dict[str, Any]],
    check_expected: bool = False,
) -> dict[str, Any]:
    """Check 0 SAT/UNSAT contradictions across lanes, 100% valid SAT models, 100% valid UNSAT certs.

    Matches `scripts/sundance/diff_oracle.py` (`check_expected=False` by default): manifest
    `expected_status` stratification hints are tracked advisory-only in `expected_hint_mismatches`
    unless `check_expected=True`, while any cross-lane `sat` vs `unsat` disagreement, falsified
    SAT model, or rejected certified UNSAT proof is always a hard integrity failure.
    """
    by_inst_verdicts: dict[str, dict[str, str]] = {}
    contradictions: list[dict[str, Any]] = []
    expected_mismatches: list[dict[str, Any]] = []
    invalid_models: list[dict[str, Any]] = []
    invalid_certs: list[dict[str, Any]] = []

    for r in records:
        lane = str(r["lane"])
        inst = canonical_instance_id(r)
        v = str(r.get("verdict", "unknown")).lower()
        lane_key = f"{normalize_arch(r.get('arch'), lane)}:{lane}" if r.get("arch") else lane
        if v in ("sat", "unsat"):
            by_inst_verdicts.setdefault(inst, {})[lane_key] = v
            exp = r.get("expected_status")
            if exp in ("sat", "unsat") and exp != v:
                item = {"instance": inst, "lane": lane, "verdict": v, "expected": exp}
                expected_mismatches.append(item)
                if check_expected:
                    contradictions.append(item)
        if lane.startswith("sun_chk_"):
            if r.get("check_rc") != 1:
                invalid_certs.append({"instance": inst, "lane": lane, "check_rc": r.get("check_rc")})
            continue
        if v == "sat" and r.get("model_ok") is False:
            invalid_models.append({"instance": inst, "lane": lane})
        if (
            (v == "unsat" and r.get("proof_mode") == "cpcp_checked" and r.get("check_rc") != 1)
            or (r.get("proof_mode") == "cpcp_checked" and r.get("check_rc") == 0)
            or r.get("error_tag") == "cert_check_failed"
        ):
            invalid_certs.append({"instance": inst, "lane": lane, "check_rc": r.get("check_rc")})

    for inst, lmap in by_inst_verdicts.items():
        vals = set(lmap.values())
        if "sat" in vals and "unsat" in vals:
            contradictions.append({"instance": inst, "lanes": dict(lmap)})

    return {
        "integrity_ok": not (contradictions or invalid_models or invalid_certs),
        "contradiction_count": len(contradictions),
        "expected_hint_mismatch_count": len(expected_mismatches),
        "invalid_model_count": len(invalid_models),
        "invalid_cert_count": len(invalid_certs),
        "contradictions": contradictions[:20],
        "expected_hint_mismatches": expected_mismatches[:20],
        "invalid_models": invalid_models[:20],
        "invalid_certs": invalid_certs[:20],
    }


def compute_solver_metrics(
    records: Sequence[dict[str, Any]],
    gm_floor_ms: float = DEFAULT_GM_FLOOR_MS,
    ref_lane: str | None = None,
) -> dict[str, Any]:
    """Compute overall and per-theory PAR-2, solved counts, and pairwise `W-GM` / `W-AM`."""
    solver_recs = [r for r in records if not str(r["lane"]).startswith("sun_chk_")]
    if not solver_recs:
        return {"lanes": [], "overall": {}, "by_theory": {}, "ref_lane": None}

    lanes: list[str] = []
    for r in solver_recs:
        ln = str(r["lane"])
        if ln not in lanes:
            lanes.append(ln)

    chosen_ref = ref_lane if (ref_lane in lanes) else (
        "sun_c0_x64" if "sun_c0_x64" in lanes else (
            "sun_c0_arm64" if "sun_c0_arm64" in lanes else lanes[0]
        )
    )

    def summarize_subset(sub_recs: Sequence[dict[str, Any]]) -> dict[str, dict[str, Any]]:
        by_lane: dict[str, dict[str, dict[str, Any]]] = {ln: {} for ln in lanes}
        all_insts: list[str] = []
        seen_insts: set[str] = set()
        for r in sub_recs:
            inst = canonical_instance_id(r)
            if inst not in seen_insts:
                seen_insts.add(inst)
                all_insts.append(inst)
            by_lane[str(r["lane"])][inst] = r

        n_inst = len(all_insts)
        if n_inst == 0:
            return {}

        ref_map = by_lane.get(chosen_ref, {})
        res: dict[str, dict[str, Any]] = {}
        for ln in lanes:
            lmap = by_lane[ln]
            sat_c = unsat_c = unk_c = to_c = oom_c = err_c = 0
            par2_sum_s = 0.0
            solved_ms: list[float] = []
            common_pairs: list[tuple[float, float]] = []

            for inst in all_insts:
                rec = lmap.get(inst)
                timeout_s = float(rec["timeout_s"]) if rec and rec.get("timeout_s") else 5.0
                if rec is None:
                    unk_c += 1
                    par2_sum_s += 2.0 * timeout_s
                    continue
                v = str(rec.get("verdict", "unknown")).lower()
                t_ms = float(rec.get("solve_ms") or 0.0)
                if v in ("sat", "unsat") and t_ms <= timeout_s * 1000.0 + 1e-3:
                    if v == "sat":
                        sat_c += 1
                    else:
                        unsat_c += 1
                    solved_ms.append(t_ms)
                    par2_sum_s += min(timeout_s, t_ms / 1000.0)
                    r_rec = ref_map.get(inst)
                    if r_rec is not None:
                        rv = str(r_rec.get("verdict", "unknown")).lower()
                        rt_ms = float(r_rec.get("solve_ms") or 0.0)
                        if rv in ("sat", "unsat") and rt_ms <= timeout_s * 1000.0 + 1e-3:
                            common_pairs.append((t_ms, rt_ms))
                else:
                    if v == "timeout":
                        to_c += 1
                    elif v == "oom":
                        oom_c += 1
                    elif v in ("error", "err"):
                        err_c += 1
                    else:
                        unk_c += 1
                    par2_sum_s += 2.0 * timeout_s

            w_gm = 1.0 if ln == chosen_ref else _geomean_ratios(common_pairs, gm_floor_ms)
            w_gm_raw = 1.0 if ln == chosen_ref else _geomean_ratios(common_pairs, UNCLAMPED_FLOOR_MS)
            sum_a = sum(a for a, _ in common_pairs)
            sum_b = sum(b for _, b in common_pairs)
            w_am = 1.0 if ln == chosen_ref else ((sum_a / sum_b) if sum_b > 0.0 else None)

            res[ln] = {
                "n_total": n_inst,
                "solved": sat_c + unsat_c,
                "solved_pct": round(100.0 * (sat_c + unsat_c) / n_inst, 2),
                "sat": sat_c,
                "unsat": unsat_c,
                "unknown": unk_c,
                "timeout": to_c,
                "oom": oom_c,
                "error": err_c,
                "par2_s": round(par2_sum_s / n_inst, 6),
                "par2_ms": round(1000.0 * par2_sum_s / n_inst, 3),
                "median_solve_ms": round(statistics.median(solved_ms), 4) if solved_ms else None,
                "total_solve_ms": round(sum(solved_ms), 4),
                "ref_lane": chosen_ref,
                "common_solved": len(common_pairs),
                "w_gm": round(w_gm, 4) if w_gm is not None else None,
                "w_gm_unclamped": round(w_gm_raw, 4) if w_gm_raw is not None else None,
                "w_am": round(w_am, 4) if w_am is not None else None,
            }
        return res

    overall = summarize_subset(solver_recs)
    by_theory: dict[str, dict[str, dict[str, Any]]] = {}
    present_theories = list(ARCHIVE_THEORIES)
    for r in solver_recs:
        th = canonicalize_theory(str(r.get("theory") or r.get("raw_logic") or "Unknown"))
        if th not in present_theories:
            present_theories.append(th)
    for th in present_theories:
        sub = [
            r
            for r in solver_recs
            if canonicalize_theory(str(r.get("theory") or r.get("raw_logic") or "Unknown")) == th
        ]
        if sub:
            by_theory[th] = summarize_subset(sub)

    return {
        "lanes": lanes,
        "ref_lane": chosen_ref,
        "gm_floor_ms": gm_floor_ms,
        "overall": overall,
        "by_theory": by_theory,
    }


def _extract_checker_timings(
    records: Sequence[dict[str, Any]],
) -> dict[tuple[str, str], dict[str, float]]:
    """Index standalone checker timings `(arch, instance) -> {checker_lane: check_ms}`.

    Pulls both from dedicated `lane in ('sun_chk_qbe', 'sun_chk_c0', 'sun_chk_fi')` records
    AND from inline `check_native_ms` / `check_c0_ms` / `check_fi_ms` fields on solver records.
    """
    out: dict[tuple[str, str], dict[str, float]] = {}
    for r in records:
        ln = str(r["lane"])
        arch = normalize_arch(r.get("arch"), ln)
        inst = canonical_instance_id(r)
        slot = out.setdefault((arch, inst), {})
        if ln in CHECKER_LANE_FIELD_MAP:
            val = r.get("check_ms")
            if val is None:
                val = r.get(CHECKER_LANE_FIELD_MAP[ln])
            if val is not None and r.get("check_rc") == 1:
                slot.setdefault(ln, float(val))
        else:
            for chk_ln, fld in CHECKER_LANE_FIELD_MAP.items():
                if r.get(fld) is not None and r.get("check_rc") == 1:
                    slot.setdefault(chk_ln, float(r[fld]))
    return out


def _summarize_4stage_group(rows: Sequence[dict[str, float]]) -> dict[str, Any]:
    """Aggregate 4-stage proof-emission + certificate-checking metrics over `rows`."""
    if not rows:
        return {"count": 0}
    n = len(rows)
    s_only = [r["solve_only_ms"] for r in rows]
    s_emit = [r["solve_emit_ms"] for r in rows]
    s_chk = [r["check_ms"] for r in rows]
    s_tot = [r["total_certified_ms"] for r in rows]

    sum_only = sum(s_only)
    sum_emit = sum(s_emit)
    sum_chk = sum(s_chk)
    sum_tot = sum(s_tot)
    sum_prob_b = sum(r.get("prob_bytes", 0.0) for r in rows)
    sum_cert_b = sum(r.get("cert_bytes", 0.0) for r in rows)
    sum_steps = sum(r.get("cert_steps", 0.0) for r in rows)

    inst_emit_pct = [
        100.0 * (r["solve_emit_ms"] - r["solve_only_ms"]) / max(UNCLAMPED_FLOOR_MS, r["solve_only_ms"])
        for r in rows
    ]
    inst_chk_vs_solve_pct = [
        100.0 * r["check_ms"] / max(UNCLAMPED_FLOOR_MS, r["solve_only_ms"])
        for r in rows
    ]
    inst_chk_share_pct = [
        100.0 * r["check_ms"] / max(UNCLAMPED_FLOOR_MS, r["total_certified_ms"])
        for r in rows
    ]
    inst_tot_ratio = [
        r["total_certified_ms"] / max(UNCLAMPED_FLOOR_MS, r["solve_only_ms"])
        for r in rows
    ]
    gm_tot_ratio = _geomean_ratios(
        [(r["total_certified_ms"], r["solve_only_ms"]) for r in rows],
        UNCLAMPED_FLOOR_MS,
    )

    return {
        "count": n,
        "sum_solve_only_ms": round(sum_only, 4),
        "sum_solve_emit_ms": round(sum_emit, 4),
        "sum_emit_delta_ms": round(sum_emit - sum_only, 4),
        "sum_check_ms": round(sum_chk, 4),
        "sum_total_certified_ms": round(sum_tot, 4),
        "mean_solve_only_ms": round(sum_only / n, 4),
        "mean_solve_emit_ms": round(sum_emit / n, 4),
        "mean_check_ms": round(sum_chk / n, 4),
        "mean_total_certified_ms": round(sum_tot / n, 4),
        "median_solve_only_ms": round(statistics.median(s_only), 4),
        "median_solve_emit_ms": round(statistics.median(s_emit), 4),
        "median_check_ms": round(statistics.median(s_chk), 4),
        "median_total_certified_ms": round(statistics.median(s_tot), 4),
        "emit_overhead_pct": round(
            100.0 * (sum_emit - sum_only) / max(UNCLAMPED_FLOOR_MS, sum_only), 2
        ),
        "median_emit_overhead_pct": round(statistics.median(inst_emit_pct), 2),
        "check_overhead_vs_solve_pct": round(
            100.0 * sum_chk / max(UNCLAMPED_FLOOR_MS, sum_only), 2
        ),
        "median_check_overhead_vs_solve_pct": round(
            statistics.median(inst_chk_vs_solve_pct), 2
        ),
        "check_pct_of_total_certified": round(
            100.0 * sum_chk / max(UNCLAMPED_FLOOR_MS, sum_tot), 2
        ),
        "median_check_pct_of_total_certified": round(
            statistics.median(inst_chk_share_pct), 2
        ),
        "total_certified_over_solve_only_ratio": round(
            sum_tot / max(UNCLAMPED_FLOOR_MS, sum_only), 4
        ),
        "geomean_total_certified_over_solve_only_ratio": round(
            gm_tot_ratio if gm_tot_ratio is not None else 1.0, 4
        ),
        "median_total_certified_over_solve_only_ratio": round(
            statistics.median(inst_tot_ratio), 4
        ),
        "total_certified_overhead_pct": round(
            100.0 * (sum_tot - sum_only) / max(UNCLAMPED_FLOOR_MS, sum_only), 2
        ),
        "total_prob_bytes": int(sum_prob_b),
        "total_cert_bytes": int(sum_cert_b),
        "total_cert_steps": int(sum_steps),
        "cert_over_prob_bytes_ratio": (
            round(sum_cert_b / sum_prob_b, 3) if sum_prob_b > 0 else None
        ),
        "check_throughput_mb_per_s": (
            round((sum_cert_b / (1024.0 * 1024.0)) / (sum_chk / 1000.0), 3)
            if sum_chk > 0.0
            else None
        ),
        "check_steps_per_ms": round(sum_steps / sum_chk, 2) if sum_chk > 0.0 else None,
    }


def compute_4stage_proof_overhead(records: Sequence[dict[str, Any]]) -> dict[str, Any]:
    """Compute the 4-stage proof-emission & certificate-checking breakdown across theories & lanes."""
    chk_index = _extract_checker_timings(records)
    sundance_solver_recs = [
        r
        for r in records
        if str(r["lane"]).startswith("sun_")
        and not str(r["lane"]).startswith("sun_chk_")
        and str(r.get("verdict", "")).lower() == "unsat"
        and r.get("check_rc") == 1
        and r.get("solve_only_ms") is not None
        and r.get("solve_emit_ms") is not None
    ]

    solver_lanes: list[str] = []
    for r in sundance_solver_recs:
        ln = str(r["lane"])
        if ln not in solver_lanes:
            solver_lanes.append(ln)

    checker_lanes_present: list[str] = []
    for chk_ln in ("sun_chk_qbe", "sun_chk_c0", "sun_chk_fi"):
        if any(chk_ln in m for m in chk_index.values()):
            checker_lanes_present.append(chk_ln)

    # Default paired checker lane for each solver lane (qbe -> sun_chk_qbe, c0 -> sun_chk_c0).
    def default_checker_for(sol_lane: str) -> str:
        if "_c0" in sol_lane and "sun_chk_c0" in checker_lanes_present:
            return "sun_chk_c0"
        if "sun_chk_qbe" in checker_lanes_present:
            return "sun_chk_qbe"
        return checker_lanes_present[0] if checker_lanes_present else "inline"

    theory_order = list(CANONICAL_THEORIES)
    present_set = {
        canonicalize_theory(str(r.get("theory") or r.get("raw_logic") or "Unknown"))
        for r in sundance_solver_recs
    }
    for th in ARCHIVE_THEORIES:
        if th in present_set and th not in theory_order:
            theory_order.append(th)
    for th in sorted(present_set):
        if th not in theory_order:
            theory_order.append(th)

    by_solver_lane: dict[str, Any] = {}
    for sol_lane in solver_lanes:
        l_recs = [r for r in sundance_solver_recs if str(r["lane"]) == sol_lane]
        paired_chk = default_checker_for(sol_lane)

        def build_rows(sub_recs: Sequence[dict[str, Any]], chk_lane: str) -> list[dict[str, float]]:
            rows: list[dict[str, float]] = []
            for r in sub_recs:
                arch = normalize_arch(r.get("arch"), str(r["lane"]))
                inst = canonical_instance_id(r)
                c_ms = chk_index.get((arch, inst), {}).get(chk_lane)
                if c_ms is None and chk_lane == "inline" and r.get("check_ms") is not None:
                    c_ms = float(r["check_ms"])
                if c_ms is None:
                    continue
                s_only = float(r["solve_only_ms"])
                s_emit = float(r["solve_emit_ms"])
                rows.append({
                    "solve_only_ms": s_only,
                    "solve_emit_ms": s_emit,
                    "check_ms": c_ms,
                    "total_certified_ms": s_emit + c_ms,
                    "prob_bytes": float(r.get("prob_bytes") or 0),
                    "cert_bytes": float(r.get("cert_bytes") or 0),
                    "cert_steps": float(r.get("cert_steps") or 0),
                })
            return rows

        per_theory: dict[str, Any] = {}
        for th in theory_order:
            th_recs = [
                r
                for r in l_recs
                if canonicalize_theory(str(r.get("theory") or r.get("raw_logic") or "Unknown")) == th
            ]
            per_theory[th] = _summarize_4stage_group(build_rows(th_recs, paired_chk))

        across_checkers: dict[str, Any] = {}
        for chk_ln in checker_lanes_present:
            chk_rows = build_rows(l_recs, chk_ln)
            chk_by_th: dict[str, Any] = {}
            for th in theory_order:
                th_recs = [
                    r
                    for r in l_recs
                    if canonicalize_theory(str(r.get("theory") or r.get("raw_logic") or "Unknown")) == th
                ]
                chk_by_th[th] = _summarize_4stage_group(build_rows(th_recs, chk_ln))
            across_checkers[chk_ln] = {
                "overall": _summarize_4stage_group(chk_rows),
                "by_theory": chk_by_th,
            }

        by_solver_lane[sol_lane] = {
            "paired_checker_lane": paired_chk,
            "overall": _summarize_4stage_group(build_rows(l_recs, paired_chk)),
            "by_theory": per_theory,
            "by_checker_lane": across_checkers,
        }

    # Direct checker-lane pairwise comparison (`sun_chk_qbe` vs `sun_chk_c0` vs `sun_chk_fi`).
    checker_comparison: dict[str, Any] = {}
    ref_chk = "sun_chk_c0" if "sun_chk_c0" in checker_lanes_present else (
        checker_lanes_present[0] if checker_lanes_present else None
    )
    if ref_chk is not None:
        for chk_ln in checker_lanes_present:
            vals = [m[chk_ln] for m in chk_index.values() if chk_ln in m]
            pairs = [
                (m[chk_ln], m[ref_chk])
                for m in chk_index.values()
                if chk_ln in m and ref_chk in m
            ]
            w_gm_1ms = 1.0 if chk_ln == ref_chk else _geomean_ratios(pairs, CHECKER_GM_FLOOR_MS)
            w_gm_raw = 1.0 if chk_ln == ref_chk else _geomean_ratios(pairs, UNCLAMPED_FLOOR_MS)
            sum_a = sum(a for a, _ in pairs)
            sum_b = sum(b for _, b in pairs)
            checker_comparison[chk_ln] = {
                "verified_certs": len(vals),
                "ref_checker": ref_chk,
                "sum_check_ms": round(sum(vals), 4),
                "mean_check_ms": round(sum(vals) / len(vals), 4) if vals else None,
                "median_check_ms": round(statistics.median(vals), 4) if vals else None,
                "w_gm_1ms": round(w_gm_1ms, 4) if w_gm_1ms is not None else None,
                "w_gm_unclamped": round(w_gm_raw, 4) if w_gm_raw is not None else None,
                "w_am": round(sum_a / sum_b, 4) if sum_b > 0.0 else None,
            }

    return {
        "solver_lanes": solver_lanes,
        "checker_lanes": checker_lanes_present,
        "canonical_theories": list(CANONICAL_THEORIES),
        "theories": theory_order,
        "by_solver_lane": by_solver_lane,
        "checker_lane_comparison": checker_comparison,
    }


def analyze_records(
    records: Sequence[dict[str, Any]],
    gm_floor_ms: float = DEFAULT_GM_FLOOR_MS,
    ref_lane: str | None = None,
) -> dict[str, Any]:
    """Run full integrity, solver PAR-2/W-GM, and 4-stage proof-overhead analysis."""
    deduped = _dedup_median_reps(records)
    first = deduped[0]
    return {
        "schema": "sundance_analysis_v1",
        "run_id": first.get("run_id", ""),
        "git_sha": first.get("git_sha", ""),
        "suite_tier": first.get("suite_tier", "dev"),
        "raw_record_count": len(records),
        "deduped_record_count": len(deduped),
        "integrity": audit_integrity(deduped),
        "solver": compute_solver_metrics(deduped, gm_floor_ms=gm_floor_ms, ref_lane=ref_lane),
        "proof_overhead_4stage": compute_4stage_proof_overhead(deduped),
    }


def format_analysis_markdown(report: dict[str, Any]) -> str:
    """Format human-readable Markdown report highlighting 4-stage proof & checker overhead."""
    integ = report["integrity"]
    sol = report["solver"]
    prf = report["proof_overhead_4stage"]

    lines = [
        f"# Sundance Multi-Lane Benchmark & 4-Stage Proof-Overhead Report (`{report['suite_tier']}`)",
        "",
        f"- **Run ID / Commit:** `{report['run_id']}` (`{report['git_sha']}`)",
        f"- **Integrity Gate:** **{'PASS' if integ['integrity_ok'] else 'FAIL'}** "
        f"(`contradictions={integ['contradiction_count']}`, "
        f"`invalid_models={integ['invalid_model_count']}`, "
        f"`invalid_certs={integ['invalid_cert_count']}`)",
        "",
        "## 1. Overall Solver Lane Summary (PAR-2 & Common-Solved `W-GM`)",
        "",
        "| Lane | Solved / Total | SAT | UNSAT | UNK | TO | PAR-2 (s) | Common | `W-GM` (20ms) | `W-GM` (raw) | `W-AM` |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for ln in sol["lanes"]:
        st = sol["overall"][ln]
        wgm = f"{st['w_gm']:.4f}x" if st["w_gm"] is not None else "-"
        wgm_r = f"{st['w_gm_unclamped']:.4f}x" if st["w_gm_unclamped"] is not None else "-"
        wam = f"{st['w_am']:.4f}x" if st["w_am"] is not None else "-"
        lines.append(
            f"| `{ln}` | `{st['solved']} / {st['n_total']}` ({st['solved_pct']:.1f}%) | "
            f"`{st['sat']}` | `{st['unsat']}` | `{st['unknown']}` | `{st['timeout']}` | "
            f"`{st['par2_s']:.4f}` | `{st['common_solved']}` | `{wgm}` | `{wgm_r}` | `{wam}` |"
        )

    lines.extend([
        "",
        "## 2. Per-Theory Solved & PAR-2 Breakdown",
        "",
        "| Theory | Lane | Solved / N | SAT | UNSAT | PAR-2 (ms) | Median Solve (ms) | `W-GM` (raw) |",
        "|---|---|---:|---:|---:|---:|---:|---:|",
    ])
    for th, lmap in sol["by_theory"].items():
        for ln in sol["lanes"]:
            if ln not in lmap:
                continue
            st = lmap[ln]
            med = f"{st['median_solve_ms']:.3f}" if st["median_solve_ms"] is not None else "-"
            wgm_r = f"{st['w_gm_unclamped']:.4f}x" if st["w_gm_unclamped"] is not None else "-"
            lines.append(
                f"| `{th}` | `{ln}` | `{st['solved']}/{st['n_total']}` | `{st['sat']}` | "
                f"`{st['unsat']}` | `{st['par2_ms']:.3f}` | `{med}` | `{wgm_r}` |"
            )

    primary_sol = (
        "sun_qbe_x64"
        if "sun_qbe_x64" in prf["solver_lanes"]
        else (prf["solver_lanes"][0] if prf["solver_lanes"] else None)
    )
    if primary_sol is not None:
        ps = prf["by_solver_lane"][primary_sol]
        pchk = ps["paired_checker_lane"]
        lines.extend([
            "",
            f"## 3. 4-Stage Proof-Emission & Certificate-Checking Overhead (`{primary_sol}` + `{pchk}`)",
            "",
            "| Theory | Cert UNSAT | `solve_only_ms` (sum / med) | `solve_emit_ms` (sum / `emit_ovh%`) | "
            "`check_ms` (sum / `% vs solve` / `% of cert`) | `total_certified_ms` (sum / `cert/solve`) |",
            "|---|---:|---:|---:|---:|---:|",
        ])
        theory_rows = prf.get("theories") or list(CANONICAL_THEORIES)
        for label, st in [*( (th, ps["by_theory"][th]) for th in theory_rows if th in ps["by_theory"] ), ("**ALL**", ps["overall"])]:
            if st.get("count", 0) == 0:
                lines.append(f"| {label} | `0` | - | - | - | - |")
                continue
            lines.append(
                f"| {label} | `{st['count']}` | "
                f"`{st['sum_solve_only_ms']:.3f}` / `{st['median_solve_only_ms']:.3f}` | "
                f"`{st['sum_solve_emit_ms']:.3f}` (`{st['emit_overhead_pct']:+.1f}%`) | "
                f"`{st['sum_check_ms']:.3f}` (`+{st['check_overhead_vs_solve_pct']:.1f}%` vs solve, "
                f"`{st['check_pct_of_total_certified']:.1f}%` of total) | "
                f"`{st['sum_total_certified_ms']:.3f}` (`{st['total_certified_over_solve_only_ratio']:.3f}x`) |"
            )

        if ps["by_checker_lane"]:
            lines.extend([
                "",
                f"## 4. Checker-Lane Overhead Comparison on `{primary_sol}` Certified UNSAT Proofs",
                "",
                "| Checker Lane | Verified N | `solve_only_ms` (sum) | `solve_emit_ms` (sum) | "
                "`check_ms` (sum / med) | `check_ovh%` vs `solve_only` | `check%` of `total_certified` | "
                "`total_certified / solve_only` | Throughput (MB/s) |",
                "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
            ])
            for chk_ln, cdata in ps["by_checker_lane"].items():
                ov = cdata["overall"]
                if ov.get("count", 0) == 0:
                    continue
                tp = (
                    f"{ov['check_throughput_mb_per_s']:.2f}"
                    if ov.get("check_throughput_mb_per_s") is not None
                    else "-"
                )
                lines.append(
                    f"| `{chk_ln}` | `{ov['count']}` | `{ov['sum_solve_only_ms']:.3f}` | "
                    f"`{ov['sum_solve_emit_ms']:.3f}` | "
                    f"`{ov['sum_check_ms']:.3f}` / `{ov['median_check_ms']:.3f}` | "
                    f"`+{ov['check_overhead_vs_solve_pct']:.1f}%` "
                    f"(med `+{ov['median_check_overhead_vs_solve_pct']:.1f}%`) | "
                    f"`{ov['check_pct_of_total_certified']:.1f}%` "
                    f"(med `{ov['median_check_pct_of_total_certified']:.1f}%`) | "
                    f"`{ov['total_certified_over_solve_only_ratio']:.3f}x` "
                    f"(gm `{ov['geomean_total_certified_over_solve_only_ratio']:.3f}x`) | `{tp}` |"
                )

    return "\n".join(lines) + "\n"


def build_arg_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(
        description="Analyze sundance_bench_v1 JSONL results and 4-stage certificate-checking overhead."
    )
    ap.add_argument("jsonl", nargs="+", type=Path, help="Input sundance_bench_v1 JSONL file(s).")
    ap.add_argument("--gm-floor-ms", type=float, default=DEFAULT_GM_FLOOR_MS)
    ap.add_argument("--ref-lane", default=None)
    ap.add_argument("--json-out", type=Path, default=None)
    ap.add_argument("--markdown-out", type=Path, default=None)
    ap.add_argument(
        "--fail-on-integrity",
        action="store_true",
        default=True,
        help="Exit non-zero if any SAT/UNSAT contradiction, bad model, or bad UNSAT cert is found.",
    )
    return ap


def main(argv: Sequence[str] | None = None) -> int:
    ap = build_arg_parser()
    args = ap.parse_args(argv)
    recs = load_jsonl_records(args.jsonl)
    report = analyze_records(recs, gm_floor_ms=args.gm_floor_ms, ref_lane=args.ref_lane)
    md = format_analysis_markdown(report)

    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    if args.markdown_out is not None:
        args.markdown_out.parent.mkdir(parents=True, exist_ok=True)
        args.markdown_out.write_text(md, encoding="utf-8")
    else:
        sys.stdout.write(md)

    if args.fail_on_integrity and not report["integrity"]["integrity_ok"]:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
