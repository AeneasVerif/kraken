#!/usr/bin/env python3
"""Measure-First Compiler Delta Evaluator & Self-Correcting Prediction Ledger.

Implements section 5.3 (self-correcting kappa update and MODEL-BROKEN checks) and
section 7.2 (paired log-ratios, stratified bootstrap CIs, sentinel/overfit/semantic
gates, optional PMU/PC-hist deltas, JSONL ledger append, and Markdown summary) of
0handoff/C3/optimization_selection_methodology.md using only Python stdlib.
"""

from __future__ import annotations

import argparse
import datetime
import json
import math
import random
import statistics
import sys
from collections import defaultdict
from pathlib import Path
from typing import Any


# Section 3.1 conservative lower-bound prior conversion factors kappa per (class, isa)
KAPPA_PRIORS: dict[str, dict[str, float]] = {
    "x86_64": {
        "K-ALG": 0.90,
        "K-SPILL": 0.50,
        "K-BR": 0.70,
        "K-ALU": 0.25,
        "K-FILL": 0.60,
        "K-FE": 0.05,
        "K-MEM": 0.30,
        "UNCLASSIFIED": 0.38,
    },
    "aarch64": {
        "K-ALG": 0.60,
        "K-SPILL": 0.30,
        "K-BR": 0.70,
        "K-ALU": 0.15,
        "K-FILL": 0.60,
        "K-FE": 0.05,
        "K-MEM": 0.10,
        "UNCLASSIFIED": 0.38,
    },
}

WALL_FLOOR_MS = 20.0
REGIME_REGRESS_WARN = 1.005


def get_kappa_prior(kclass: str, isa: str) -> float:
    """Return prior kappa for (stall class, ISA)."""
    isa_map = KAPPA_PRIORS.get(isa, KAPPA_PRIORS["x86_64"])
    return isa_map.get(kclass, isa_map["UNCLASSIFIED"])


def load_jsonl(path: Path) -> list[dict[str, Any]]:
    """Read non-empty JSON lines from a JSONL file."""
    if not path.is_file():
        return []
    rows: list[dict[str, Any]] = []
    with path.open("r", encoding="utf-8") as fh:
        for idx, raw in enumerate(fh, start=1):
            line = raw.strip()
            if not line:
                continue
            try:
                rows.append(json.loads(line))
            except json.JSONDecodeError as exc:
                raise ValueError(f"{path}:{idx}: invalid JSONL: {exc}") from exc
    return rows


def append_jsonl(path: Path, row: dict[str, Any]) -> None:
    """Append one compact JSON record to a JSONL file."""
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(row, separators=(",", ":")) + "\n")


def load_raw_trials(run_dir: Path) -> dict[tuple[str, str], dict[str, Any]]:
    """Aggregate raw_trials.jsonl reps by median wall_ms per (cnf_id, solver)."""
    trials_path = run_dir / "raw_trials.jsonl"
    if not trials_path.is_file():
        raise FileNotFoundError(f"missing {trials_path}")
    grouped: dict[tuple[str, str], list[dict[str, Any]]] = defaultdict(list)
    for rec in load_jsonl(trials_path):
        cnf = str(rec.get("id") or rec.get("cnf") or "")
        solver = str(rec.get("solver") or "")
        if not cnf or not solver:
            raise ValueError(f"raw trial missing id/solver: {rec}")
        grouped[(cnf, solver)].append(rec)

    agg: dict[tuple[str, str], dict[str, Any]] = {}
    for key, reps in grouped.items():
        walls = [float(r["wall_ms"]) for r in reps]
        med_wall = float(statistics.median(walls))
        solved_votes = sum(1 for r in reps if _is_solved(r))
        solved = solved_votes > len(reps) / 2
        cfls = [int(r["conflicts"]) for r in reps if "conflicts" in r and r["conflicts"] is not None]
        med_cfl = int(statistics.median(cfls)) if cfls else None
        timeouts = [float(r.get("timeout_ms", 20000.0)) for r in reps]
        timeout_ms = float(statistics.median(timeouts))
        pmu = {}
        for pmu_key in ("insns", "cycles", "branch_misses", "cache_misses"):
            vals = [float(r[pmu_key]) for r in reps if pmu_key in r and r[pmu_key] is not None]
            if vals:
                pmu[pmu_key] = float(statistics.median(vals))
        agg[key] = {
            "wall_ms": med_wall,
            "solved": solved,
            "conflicts": med_cfl,
            "timeout_ms": timeout_ms,
            "pmu": pmu,
        }
    return agg


def _is_solved(rec: dict[str, Any]) -> bool:
    if "solved" in rec:
        return bool(rec["solved"])
    status = str(rec.get("status", "")).upper()
    return status in ("SAT", "UNSAT", "SOLVED", "10", "20") and not rec.get("timed_out", False)


def load_pc_hist(path: Path) -> dict[str, float]:
    """Load optional tab/whitespace-separated pc_hist_<solver>.tsv -> {fn: share}."""
    if not path.is_file():
        return {}
    shares: dict[str, float] = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        s = line.strip()
        if not s or s.startswith("#"):
            continue
        parts = s.split()
        if len(parts) < 2:
            continue
        try:
            share = float(parts[0].rstrip("%"))
            fn = parts[-1]
        except ValueError:
            try:
                fn = parts[0]
                share = float(parts[1].rstrip("%"))
            except ValueError:
                continue
        shares[fn] = shares.get(fn, 0.0) + share
    return shares


def percentile_ci(samples: list[float], lo_q: float = 0.025, hi_q: float = 0.975) -> list[float]:
    """Return sorted percentile [lo, hi] from bootstrap samples."""
    if not samples:
        return [1.0, 1.0]
    ordered = sorted(samples)
    n = len(ordered)
    lo_idx = min(n - 1, max(0, int(math.floor(lo_q * (n - 1)))))
    hi_idx = min(n - 1, max(0, int(math.ceil(hi_q * (n - 1)))))
    return [ordered[lo_idx], ordered[hi_idx]]


def _gm_from_logs(logs: list[float]) -> float:
    return math.exp(sum(logs) / len(logs)) if logs else 1.0


def _weighted_gm(items: list[tuple[float, float]]) -> float:
    tot_w = sum(w for _, w in items)
    if tot_w <= 0.0:
        return 1.0
    return math.exp(sum(w * r for r, w in items) / tot_w)


def _par2_ms(entry: dict[str, Any]) -> float:
    if entry["solved"]:
        return float(entry["wall_ms"])
    return 2.0 * float(entry["timeout_ms"])


def compute_kappa_state(
    ledger_rows: list[dict[str, Any]], kclass: str, isa: str
) -> dict[str, Any]:
    """Compute self-correcting kappa update and MODEL-BROKEN flag per section 5.3."""
    k_prior = get_kappa_prior(kclass, isa)
    obs: list[tuple[float, float]] = []
    rhos: list[float] = []
    for row in ledger_rows:
        if row.get("kind") == "AA":
            continue
        if row.get("class") != kclass or row.get("isa") != isa:
            continue
        rho = row.get("rho_gm")
        pred = row.get("pred") or {}
        k_used = pred.get("kappa")
        if rho is not None and k_used is not None:
            r_val = float(rho)
            k_val = float(k_used)
            obs.append((r_val * k_val, r_val))
            rhos.append(r_val)
    n = len(obs)
    if n == 0:
        k_new = k_prior
    else:
        med_rk = float(statistics.median([rk for rk, _ in obs]))
        k_new = (n * med_rk + 3.0 * k_prior) / (n + 3.0)
    last5 = rhos[-5:]
    model_broken = len(last5) >= 5 and float(statistics.median(last5)) < 0.5
    under_funded = len(last5) >= 5 and float(statistics.median(last5)) > 1.5
    return {
        "prior": k_prior,
        "updated": round(k_new, 4),
        "n_obs": n,
        "model_broken": model_broken,
        "under_funded": under_funded,
    }


def latest_aa_halfwidth(
    ledger_rows: list[dict[str, Any]], isa: str, genus: str
) -> float | None:
    """Return latest A/A dead-band half-width from ledger for (isa, genus), if any."""
    hw: float | None = None
    for row in ledger_rows:
        if row.get("kind") != "AA":
            continue
        if row.get("isa") != isa or row.get("genus") != genus:
            continue
        meas = row.get("meas") or {}
        ci = meas.get("gm_ci")
        if isinstance(ci, list) and len(ci) == 2:
            hw = 0.5 * abs(math.log(float(ci[1])) - math.log(float(ci[0])))
    return hw


def evaluate_delta(args: argparse.Namespace) -> tuple[dict[str, Any], dict[str, Any]]:
    """Evaluate paired trials against strata, compute bootstrap CIs, gates, and ledger row."""
    run_dir = Path(args.run_dir)
    strata_raw = json.loads(Path(args.strata).read_text(encoding="utf-8"))
    if "strata" in strata_raw and isinstance(strata_raw["strata"], dict):
        strata: dict[str, dict[str, Any]] = strata_raw["strata"]
    else:
        strata = strata_raw

    trials = load_raw_trials(run_dir)
    ledger_path = Path(args.ledger)
    ledger_rows = load_jsonl(ledger_path)

    all_ids = sorted(set(strata.keys()) & {c for c, _ in trials.keys()})
    if not all_ids:
        raise ValueError("no overlapping benchmark IDs between --strata and raw_trials.jsonl")

    # Classify panels, sentinels, paired ratios, AM/PAR2, conflict diffs, PMU
    sentinel_failures: list[str] = []
    panel_records: list[dict[str, Any]] = []
    cfl_identical = True
    cfl_diffs = 0
    solved_base_cnt = 0
    solved_cand_cnt = 0
    sum_base_am = 0.0
    sum_cand_am = 0.0
    sum_base_par2 = 0.0
    sum_cand_par2 = 0.0
    cfl_logs: list[float] = []
    pmu_logs: dict[str, list[float]] = defaultdict(list)

    for cid in all_ids:
        b_rec = trials.get((cid, args.base))
        c_rec = trials.get((cid, args.cand))
        if b_rec is None or c_rec is None:
            continue
        meta = strata[cid]
        split = str(meta.get("split", "core"))
        cell = str(meta.get("cell", "default"))
        weight_u = float(meta.get("weight_union", 1.0))
        regime = str(meta.get("regime", cell.split("_")[0] if "_" in cell else "all"))
        corpus = str(meta.get("corpus", "all"))
        verdict_label = str(meta.get("verdict", "UNKNOWN"))

        b_ok, c_ok = b_rec["solved"], c_rec["solved"]
        b_wall, c_wall = max(0.001, b_rec["wall_ms"]), max(0.001, c_rec["wall_ms"])
        b_cfl, c_cfl = b_rec["conflicts"], c_rec["conflicts"]

        if b_ok and c_ok and b_cfl is not None and c_cfl is not None:
            if b_cfl != c_cfl:
                cfl_identical = False
                cfl_diffs += 1
            if b_cfl > 0 and c_cfl > 0:
                cfl_logs.append(math.log(c_cfl / b_cfl))

        if split == "sentinel":
            if b_ok and not c_ok:
                sentinel_failures.append(f"{cid}:lost_solve")
            elif c_wall / b_wall > 1.5:
                sentinel_failures.append(f"{cid}:wall_{c_wall / b_wall:.2f}x")
            elif (
                b_cfl is not None
                and c_cfl is not None
                and b_cfl > 0
                and (c_cfl / b_cfl) > 3.0
            ):
                sentinel_failures.append(f"{cid}:cfl_{c_cfl / b_cfl:.2f}x")
            continue

        if b_ok:
            solved_base_cnt += 1
        if c_ok:
            solved_cand_cnt += 1
        b_p2 = _par2_ms(b_rec)
        c_p2 = _par2_ms(c_rec)
        sum_base_am += b_wall
        sum_cand_am += c_wall
        sum_base_par2 += b_p2
        sum_cand_par2 += c_p2

        for pk in ("insns", "cycles", "branch_misses", "cache_misses"):
            bv = b_rec["pmu"].get(pk)
            cv = c_rec["pmu"].get(pk)
            if bv is not None and cv is not None and bv > 0 and cv > 0:
                pmu_logs[pk].append(math.log(cv / bv))

        if b_ok and c_ok and (b_wall >= WALL_FLOOR_MS or c_wall >= WALL_FLOOR_MS):
            panel_records.append(
                {
                    "id": cid,
                    "cell": cell,
                    "split": split,
                    "weight": weight_u,
                    "regime": regime,
                    "corpus": corpus,
                    "verdict": verdict_label,
                    "log_r": math.log(c_wall / b_wall),
                    "b_wall": b_wall,
                    "c_wall": c_wall,
                    "b_par2": b_p2,
                    "c_par2": c_p2,
                }
            )

    gm = _gm_from_logs([p["log_r"] for p in panel_records])
    gm_union = _weighted_gm([(p["log_r"], p["weight"]) for p in panel_records])
    am_ratio = (sum_cand_am / sum_base_am) if sum_base_am > 0 else 1.0
    par2_ratio = (sum_cand_par2 / sum_base_par2) if sum_base_par2 > 0 else 1.0
    cfl_gm = _gm_from_logs(cfl_logs)

    # Stratified bootstrap by cell
    by_cell: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for rec in panel_records:
        by_cell[rec["cell"]].append(rec)

    rng = random.Random(args.seed)
    boot_gm: list[float] = []
    boot_ugm: list[float] = []
    boot_am: list[float] = []
    boot_core: list[float] = []
    boot_fresh: list[float] = []

    cell_keys = sorted(by_cell.keys())
    if args.boot > 0 and panel_records:
        for _ in range(args.boot):
            drawn: list[dict[str, Any]] = []
            for ck in cell_keys:
                bucket = by_cell[ck]
                drawn.extend(rng.choices(bucket, k=len(bucket)))
            boot_gm.append(_gm_from_logs([d["log_r"] for d in drawn]))
            boot_ugm.append(_weighted_gm([(d["log_r"], d["weight"]) for d in drawn]))
            sb = sum(d["b_wall"] for d in drawn)
            sc = sum(d["c_wall"] for d in drawn)
            boot_am.append((sc / sb) if sb > 0 else 1.0)
            core_logs = [d["log_r"] for d in drawn if d["split"] == "core"]
            fresh_logs = [d["log_r"] for d in drawn if d["split"] == "fresh"]
            if core_logs:
                boot_core.append(_gm_from_logs(core_logs))
            if fresh_logs:
                boot_fresh.append(_gm_from_logs(fresh_logs))

    gm_ci = [round(x, 6) for x in percentile_ci(boot_gm or [gm])]
    ugm_ci = [round(x, 6) for x in percentile_ci(boot_ugm or [gm_union])]
    am_ci = [round(x, 6) for x in percentile_ci(boot_am or [am_ratio])]

    core_logs_all = [p["log_r"] for p in panel_records if p["split"] == "core"]
    fresh_logs_all = [p["log_r"] for p in panel_records if p["split"] == "fresh"]
    overfit_flag = False
    if core_logs_all and fresh_logs_all:
        core_mean_log = sum(core_logs_all) / len(core_logs_all)
        fresh_mean_log = sum(fresh_logs_all) / len(fresh_logs_all)
        core_ci = percentile_ci(boot_core or [math.exp(core_mean_log)])
        half_w = max(1e-6, 0.5 * abs(math.log(core_ci[1]) - math.log(core_ci[0])))
        if abs(core_mean_log - fresh_mean_log) > half_w:
            overfit_flag = True

    def group_gm(field: str) -> dict[str, float]:
        buckets: dict[str, list[float]] = defaultdict(list)
        for p in panel_records:
            buckets[p[field]].append(p["log_r"])
        return {k: round(_gm_from_logs(v), 6) for k, v in sorted(buckets.items())}

    by_regime = group_gm("regime")
    by_corpus = group_gm("corpus")
    by_verdict = group_gm("verdict")
    regime_regressions = [k for k, v in by_regime.items() if v > REGIME_REGRESS_WARN]

    # Dynamic PC histogram delta (optional)
    dynamic_fn_share_delta: float | None = None
    top_fn_deltas: list[tuple[str, float]] = []
    pc_base = load_pc_hist(run_dir / f"pc_hist_{args.base}.tsv")
    pc_cand = load_pc_hist(run_dir / f"pc_hist_{args.cand}.tsv")
    if pc_base and pc_cand:
        all_fns = set(pc_base.keys()) | set(pc_cand.keys())
        diffs = [(fn, pc_cand.get(fn, 0.0) - pc_base.get(fn, 0.0)) for fn in all_fns]
        diffs.sort(key=lambda item: abs(item[1]), reverse=True)
        top_fn_deltas = diffs[:15]
        if args.target_fn:
            dynamic_fn_share_delta = round(
                pc_cand.get(args.target_fn, 0.0) - pc_base.get(args.target_fn, 0.0), 4
            )

    k_state = compute_kappa_state(ledger_rows, args.kclass, args.arch)
    k_used = args.kappa if args.kappa is not None else k_state["updated"]
    aa_hw = latest_aa_halfwidth(ledger_rows, args.arch, args.genus)

    # Prediction realization rho = ln(meas.gm) / ln(1 - pred_gm / 100)
    rho_gm: float | None = None
    if args.pred_gm > 0.0 and args.pred_gm < 100.0 and gm > 0.0:
        pred_ratio = 1.0 - args.pred_gm / 100.0
        denom = math.log(pred_ratio)
        if abs(denom) > 1e-12:
            rho_gm = round(math.log(gm) / denom, 4)

    if args.track == "compiler" and not cfl_identical:
        verdict = "SEMANTIC-DIFF"
    elif sentinel_failures:
        verdict = "FAIL-SENTINEL"
    elif gm_ci[1] < 1.0:
        verdict = "WIN"
    elif gm_ci[0] > 1.0:
        verdict = "LOSS"
    else:
        verdict = "NEUTRAL"

    sentinels_status = "pass" if not sentinel_failures else "fail:" + ",".join(sentinel_failures)
    solved_delta = solved_cand_cnt - solved_base_cnt
    now_ts = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

    activation_obj: dict[str, Any] = {"static": args.activation}
    if dynamic_fn_share_delta is not None:
        activation_obj["dynamic_fn_share_delta"] = dynamic_fn_share_delta

    pmu_ratios = {k: round(_gm_from_logs(v), 6) for k, v in sorted(pmu_logs.items())}

    row: dict[str, Any] = {
        "ts": now_ts,
        "kind": args.kind,
        "item": args.item,
        "track": args.track,
        "class": args.kclass,
        "isa": args.arch,
        "genus": args.genus,
        "tuple": {
            "c0": args.c0_tag,
            "compiler": args.compiler_tag,
            "manifest": args.manifest_tag,
        },
        "pred": {
            "gm": [args.pred_gm_lo, args.pred_gm],
            "am": [args.pred_am_lo, args.pred_am],
            "kappa": k_used,
        },
        "meas": {
            "gm": round(gm, 6),
            "gm_ci": gm_ci,
            "gm_union": round(gm_union, 6),
            "gm_union_ci": ugm_ci,
            "am": round(am_ratio, 6),
            "am_ci": am_ci,
            "par2": round(par2_ratio, 6),
            "cfl_gm": round(cfl_gm, 6),
            "solved_delta": solved_delta,
            "by_regime": by_regime,
            "by_corpus": by_corpus,
            "by_verdict": by_verdict,
            "pmu_gm": pmu_ratios,
            "cfl_identical": cfl_identical,
            "cfl_diffs": cfl_diffs,
            "sentinels": sentinels_status,
            "overfit_flag": overfit_flag,
        },
        "activation": activation_obj,
        "rho_gm": rho_gm,
        "verdict": verdict,
    }

    if not args.dry_run:
        append_jsonl(ledger_path, row)

    diag = {
        "panel_n": len(panel_records),
        "kappa_state": compute_kappa_state(ledger_rows + ([row] if not args.dry_run else []), args.kclass, args.arch),
        "aa_halfwidth": aa_hw,
        "regime_regressions": regime_regressions,
        "top_fn_deltas": top_fn_deltas,
    }
    return row, diag


def format_markdown_summary(row: dict[str, Any], diag: dict[str, Any]) -> str:
    """Render a compact paste-ready Markdown summary for the board."""
    m = row["meas"]
    ks = diag["kappa_state"]
    aa = "none" if diag["aa_halfwidth"] is None else f"{diag['aa_halfwidth'] * 100:.2f}%"
    flags: list[str] = []
    if ks["model_broken"]:
        flags.append("MODEL-BROKEN")
    if ks["under_funded"]:
        flags.append("UNDER-FUNDED")
    if diag["regime_regressions"]:
        flags.append("REGIME-REGRESS:" + ",".join(diag["regime_regressions"]))
    lines = [
        f"### Eval Opt Delta — `{row['item']}` ({row['isa']}/{row['genus']}, class `{row['class']}`)",
        f"- **Verdict:** `{row['verdict']}` | **Sentinels:** `{m['sentinels']}` | "
        f"**Cfl identical:** `{m['cfl_identical']}` | **Overfit?:** `{m['overfit_flag']}`",
        f"- **Panel (`n={diag['panel_n']}`):** GM `{m['gm']:.4f}` {m['gm_ci']} | "
        f"Union-GM `{m['gm_union']:.4f}` {m['gm_union_ci']}",
        f"- **AM & Solve:** AM `{m['am']:.4f}` {m['am_ci']} | PAR-2 `{m['par2']:.4f}` | "
        f"Solved Δ `{m['solved_delta']:+d}` | Cfl-GM `{m['cfl_gm']:.4f}`",
        f"- **Regime GM:** {m['by_regime']} | **A/A dead-band:** `{aa}`",
        f"- **Realization:** `rho_gm={row['rho_gm']}` | κ_used=`{row['pred']['kappa']}` -> "
        f"κ_next=`{ks['updated']}` (`n={ks['n_obs']}`, prior={ks['prior']})"
        + (f" | **Flags:** {','.join(flags)}" if flags else ""),
        f"- **Activation:** `{row['activation']}`",
    ]
    return "\n".join(lines)


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--run-dir", required=True, help="Directory with raw_trials.jsonl")
    p.add_argument("--strata", required=True, help="JSON mapping benchmark id -> stratum info")
    p.add_argument("--base", default="base", help="Baseline solver name")
    p.add_argument("--cand", default="cand", help="Candidate solver name")
    p.add_argument("--arch", default="x86_64", help="Target ISA (x86_64|aarch64)")
    p.add_argument("--genus", default="turin", help="Host CPU genus")
    p.add_argument("--track", default="compiler", choices=("compiler", "c0"))
    p.add_argument("--kind", default="eval", choices=("eval", "AA"))
    p.add_argument("--item", required=True, help="Optimization item ID")
    p.add_argument("--class", dest="kclass", default="UNCLASSIFIED", help="Stall class K-*")
    p.add_argument("--pred-gm-lo", type=float, default=0.0, help="Predicted conservative GM %")
    p.add_argument("--pred-gm", type=float, default=0.0, help="Predicted central GM %")
    p.add_argument("--pred-am-lo", type=float, default=0.0, help="Predicted conservative AM %")
    p.add_argument("--pred-am", type=float, default=0.0, help="Predicted central AM %")
    p.add_argument("--kappa", type=float, default=None, help="Override kappa used")
    p.add_argument("--activation", default="", help="Static activation guard metric")
    p.add_argument("--target-fn", default=None, help="Target function name for PC hist delta")
    p.add_argument("--c0-tag", default="Src.Full@eb5b9fc4")
    p.add_argument("--compiler-tag", default="eb5b9fc4")
    p.add_argument("--manifest-tag", default="canary_e1")
    p.add_argument("--ledger", default="bench/compiler_ledger.jsonl", help="JSONL ledger path")
    p.add_argument("--boot", type=int, default=10000, help="Stratified bootstrap resamples")
    p.add_argument("--seed", type=int, default=0, help="Deterministic bootstrap PRNG seed")
    p.add_argument("--dry-run", action="store_true", help="Do not append to --ledger")
    return p


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    row, diag = evaluate_delta(args)
    print(format_markdown_summary(row, diag))
    return 0


if __name__ == "__main__":
    sys.exit(main())
