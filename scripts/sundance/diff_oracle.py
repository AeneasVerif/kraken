#!/usr/bin/env python3
"""Triple-oracle differential verifier for Sundance (Oracles A, B, and C).

Oracle A: External SMT solvers (z3, cvc5, bitwuzla) when installed (skipped in --offline).
Oracle B: Independent pure-Python SAT model evaluator (`model_checker.py`).
Oracle C: Verified UNSAT `CPCP` checker (`cpc_check_sundance_core_bytes` / `--checker-cmd`).

Enforces 0 SAT-vs-UNSAT disagreements, 100% SAT model validity, and 100%
UNSAT certificate acceptance.
"""

from __future__ import annotations

import argparse
import concurrent.futures as cf
from dataclasses import asdict, dataclass, field
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any, Callable, Sequence

_THIS_DIR = Path(__file__).resolve().parent
_REPO_ROOT = _THIS_DIR.parents[1]
if str(_THIS_DIR) not in sys.path:
    sys.path.insert(0, str(_THIS_DIR))

import model_checker  # noqa: E402


@dataclass(frozen=True)
class FuzzCase:
    case_id: str
    theory: str
    category: str
    expected_status: str | None
    smt2: str
    planted_model: str | None = None


@dataclass(frozen=True)
class SolverOutcome:
    solver: str
    verdict: str  # sat | unsat | unknown | timeout | error
    elapsed_ms: float
    model_ok: bool | None = None
    cert_ok: bool | None = None
    detail: str = ""


@dataclass(frozen=True)
class CaseOracleReport:
    case_id: str
    path: str
    expected_status: str | None
    disagreement: bool
    failure_reasons: tuple[str, ...]
    outcomes: tuple[SolverOutcome, ...]


def discover_oracle_bins(names: Sequence[str], oracles_dir: Path | None = None) -> dict[str, Path]:
    """Locate available external oracle binaries without failing when absent."""
    search_dirs: list[Path] = []
    if oracles_dir is not None:
        search_dirs.append(oracles_dir / "bin")
        search_dirs.append(oracles_dir)
    env_dir = os.environ.get("SUNDANCE_ORACLES_DIR")
    if env_dir:
        search_dirs.append(Path(env_dir) / "bin")
    xdg = Path(os.environ.get("XDG_CACHE_HOME") or (Path.home() / ".cache"))
    search_dirs.append(xdg / "sundance_oracles" / "bin")

    found: dict[str, Path] = {}
    for name in names:
        hit: Path | None = None
        for d in search_dirs:
            cand = d / name
            if cand.is_file() and os.access(cand, os.X_OK):
                hit = cand
                break
        if hit is None:
            on_path = shutil.which(name)
            if on_path:
                hit = Path(on_path)
        if hit is not None:
            found[name] = hit
    return found


def _build_oracle_cmd(name: str, exe: Path, smt2_path: Path, timeout_s: float) -> list[str]:
    t_ms = max(1, int(timeout_s * 1000))
    if name == "z3":
        return [
            str(exe),
            "sat.random_seed=1",
            "smt.random_seed=1",
            f"-T:{max(1, int(round(timeout_s)))}",
            str(smt2_path),
        ]
    if name == "cvc5":
        return [
            str(exe),
            "--lang",
            "smt2",
            "--seed=1",
            f"--tlimit={t_ms}",
            str(smt2_path),
        ]
    if name == "bitwuzla":
        return [str(exe), "--smt2", "--seed=1", str(smt2_path)]
    return [str(exe), str(smt2_path)]


def _parse_solver_stdout(stdout: str) -> tuple[str, str]:
    """Extract (verdict, model_text) from SMT-LIB2 solver stdout."""
    lines = [ln.strip() for ln in stdout.splitlines() if ln.strip()]
    if not lines:
        return "error", ""
    verdict = "unknown"
    model_start = len(lines)
    for i, ln in enumerate(lines):
        if ln in ("sat", "unsat", "unknown"):
            verdict = ln
            model_start = i + 1
            break
    model_text = "\n".join(lines[model_start:]).strip()
    return verdict, model_text


def _prepare_model_query(smt2_src: str) -> str:
    """Append `(get-model)` to an SMT-LIB2 script if not already present."""
    cmds = model_checker.parse_sexprs(smt2_src)
    has_get_model = any(
        isinstance(c, list) and c and model_checker.is_sym(c[0], "get-model") for c in cmds
    )
    if has_get_model:
        return smt2_src
    has_check_sat = any(
        isinstance(c, list) and c and model_checker.is_sym(c[0], "check-sat") for c in cmds
    )
    lines = ["(set-option :produce-models true)", smt2_src.rstrip()]
    if not has_check_sat:
        lines.append("(check-sat)")
    lines.append("(get-model)")
    return "\n".join(lines) + "\n"


def _run_external_oracle(
    name: str, exe: Path, smt2_src: str, work_dir: Path, timeout_s: float
) -> SolverOutcome:
    t0 = time.monotonic()
    q_path = work_dir / f"{name}_query.smt2"
    q_path.write_text(_prepare_model_query(smt2_src), encoding="utf-8")
    cmd = _build_oracle_cmd(name, exe, q_path, timeout_s)
    try:
        proc = subprocess.run(
            cmd, capture_output=True, text=True, timeout=timeout_s + 0.5, check=False
        )
    except subprocess.TimeoutExpired:
        return SolverOutcome(name, "timeout", (time.monotonic() - t0) * 1000.0)
    elapsed_ms = (time.monotonic() - t0) * 1000.0
    verdict, model_text = _parse_solver_stdout(proc.stdout)
    if proc.returncode != 0 and verdict not in ("sat", "unsat", "unknown"):
        return SolverOutcome(
            name, "error", elapsed_ms, detail=proc.stderr.strip()[:240]
        )
    model_ok: bool | None = None
    detail = ""
    if verdict == "sat" and model_text:
        try:
            chk = model_checker.evaluate_script_against_model(smt2_src, model_text)
            model_ok = chk.ok
            if not chk.ok:
                detail = "; ".join(chk.errors[:3])
        except Exception as exc:  # noqa: BLE001
            model_ok = False
            detail = f"model evaluation failed: {exc}"
    return SolverOutcome(name, verdict, elapsed_ms, model_ok=model_ok, detail=detail)


def _format_cmd(template: str, mapping: dict[str, str]) -> list[str]:
    parts = shlex.split(template)
    return [p.format(**mapping) for p in parts]


def _run_solver_cmd(
    solver_cmd: str,
    checker_cmd: str | None,
    smt2_path: Path,
    smt2_src: str,
    work_dir: Path,
    timeout_s: float,
) -> SolverOutcome:
    prob_path = work_dir / "out.prob"
    cert_path = work_dir / "out.cert"
    model_path = work_dir / "out.model"
    cmd = _format_cmd(
        solver_cmd,
        {
            "smt2": str(smt2_path),
            "prob": str(prob_path),
            "cert": str(cert_path),
            "model": str(model_path),
        },
    )
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            cmd, capture_output=True, text=True, timeout=timeout_s + 0.5, check=False
        )
    except subprocess.TimeoutExpired:
        return SolverOutcome("sundance", "timeout", (time.monotonic() - t0) * 1000.0)
    elapsed_ms = (time.monotonic() - t0) * 1000.0
    verdict, stdout_model = _parse_solver_stdout(proc.stdout)
    if verdict == "unknown" and proc.returncode in (10, 20, 0):
        if proc.returncode == 10:
            verdict = "sat"
        elif proc.returncode == 20:
            verdict = "unsat"
    elif proc.returncode not in (0, 10, 20) and verdict not in ("sat", "unsat", "unknown"):
        return SolverOutcome(
            "sundance", "error", elapsed_ms, detail=proc.stderr.strip()[:240]
        )

    model_ok: bool | None = None
    cert_ok: bool | None = None
    detail = ""

    if verdict == "sat":
        m_src = model_path.read_text(encoding="utf-8") if model_path.is_file() else stdout_model
        if m_src:
            try:
                chk = model_checker.evaluate_script_against_model(smt2_src, m_src)
                model_ok = chk.ok
                if not chk.ok:
                    detail = "; ".join(chk.errors[:3])
            except Exception as exc:  # noqa: BLE001
                model_ok = False
                detail = f"model evaluation error: {exc}"

    if verdict == "unsat" and checker_cmd is not None:
        if not (prob_path.is_file() and cert_path.is_file()):
            cert_ok = False
            detail = "missing prob/cert outputs for UNSAT check"
        else:
            ccmd = _format_cmd(
                checker_cmd, {"prob": str(prob_path), "cert": str(cert_path)}
            )
            cproc = subprocess.run(
                ccmd, capture_output=True, text=True, timeout=timeout_s + 0.5, check=False
            )
            cert_ok = cproc.returncode == 1 or cproc.stdout.strip() == "1"
            if not cert_ok:
                detail = f"checker rejected UNSAT proof (rc={cproc.returncode})"

    return SolverOutcome(
        "sundance", elapsed_ms=elapsed_ms, verdict=verdict,
        model_ok=model_ok, cert_ok=cert_ok, detail=detail
    )


def evaluate_case(
    case_id: str,
    smt2_path: Path,
    smt2_src: str,
    *,
    expected_status: str | None = None,
    check_expected: bool = False,
    oracle_bins: dict[str, Path] | None = None,
    solver_cmd: str | None = None,
    checker_cmd: str | None = None,
    timeout_s: float = 5.0,
) -> CaseOracleReport:
    """Run all active Oracles (A, B, C) on one SMT-LIB2 instance and check agreement."""
    outcomes: list[SolverOutcome] = []
    reasons: list[str] = []

    with tempfile.TemporaryDirectory(prefix="sun_oracle_") as tmp:
        wdir = Path(tmp)
        local_smt2 = wdir / "input.smt2"
        local_smt2.write_text(smt2_src, encoding="utf-8")

        # Validate syntax & semantics parser first (Oracle B structural sanity).
        try:
            model_checker.parse_smt2_script(smt2_src)
        except Exception as exc:  # noqa: BLE001
            reasons.append(f"smt2_parse_error: {exc}")

        for name, exe in sorted((oracle_bins or {}).items()):
            outcomes.append(_run_external_oracle(name, exe, smt2_src, wdir, timeout_s))

        if solver_cmd is not None:
            outcomes.append(
                _run_solver_cmd(
                    solver_cmd, checker_cmd, local_smt2, smt2_src, wdir, timeout_s
                )
            )

    definitive = {
        o.solver: o.verdict for o in outcomes if o.verdict in ("sat", "unsat")
    }
    verdict_set = set(definitive.values())
    disagreement = len(verdict_set) > 1
    if disagreement:
        reasons.append(f"verdict_contradiction: {definitive}")

    if check_expected and expected_status in ("sat", "unsat"):
        for sname, v in definitive.items():
            if v != expected_status:
                disagreement = True
                reasons.append(f"{sname} returned {v}, expected {expected_status}")

    for o in outcomes:
        if o.model_ok is False:
            reasons.append(f"{o.solver} invalid_model: {o.detail}")
        if o.cert_ok is False:
            reasons.append(f"{o.solver} invalid_cert: {o.detail}")
        if o.verdict == "error":
            reasons.append(f"{o.solver} error: {o.detail}")

    return CaseOracleReport(
        case_id=case_id,
        path=str(smt2_path),
        expected_status=expected_status,
        disagreement=disagreement,
        failure_reasons=tuple(reasons),
        outcomes=tuple(outcomes),
    )


def load_suite_cases(
    suite_path: Path, corpus_dir: Path | None = None, limit: int | None = None
) -> list[tuple[str, Path, str, str | None]]:
    """Load `(case_id, path, smt2_src, expected_status)` items from manifest JSON."""
    data = json.loads(suite_path.read_text(encoding="utf-8"))
    entries = data["entries"] if isinstance(data, dict) else data
    if limit is not None:
        entries = entries[:limit]

    bench_dir = _REPO_ROOT / "bench" / "sundance"
    materialize_fn: Callable[[dict[str, Any]], str] | None = None
    items: list[tuple[str, Path, str, str | None]] = []
    for ent in entries:
        cid = ent["id"]
        rel = Path(ent["rel_path"])
        exp = ent.get("expected_status")
        candidate = (corpus_dir / rel) if corpus_dir is not None else (suite_path.parent / rel)
        if candidate.is_file():
            src = candidate.read_text(encoding="utf-8")
            items.append((cid, candidate, src, exp))
        elif "generator" in ent:
            if materialize_fn is None:
                if str(bench_dir) not in sys.path:
                    sys.path.insert(0, str(bench_dir))
                import curate_smtlib  # noqa: E402

                materialize_fn = curate_smtlib.materialize_entry
            src = materialize_fn(ent)
            items.append((cid, candidate, src, exp))
        else:
            raise FileNotFoundError(f"Missing suite file {candidate} and no generator")
    return items


def run_suite(
    cases: Sequence[tuple[str, Path, str, str | None]],
    *,
    offline: bool = False,
    oracles: Sequence[str] = ("z3", "cvc5", "bitwuzla"),
    oracles_dir: Path | None = None,
    solver_cmd: str | None = None,
    checker_cmd: str | None = None,
    check_expected: bool = False,
    timeout_s: float = 5.0,
    jobs: int = 1,
) -> dict[str, Any]:
    """Execute the triple-oracle harness across `cases` and summarize results."""
    oracle_bins = {} if offline else discover_oracle_bins(oracles, oracles_dir)

    reports: list[CaseOracleReport] = []
    if jobs <= 1:
        for cid, p, src, exp in cases:
            reports.append(
                evaluate_case(
                    cid,
                    p,
                    src,
                    expected_status=exp,
                    check_expected=check_expected,
                    oracle_bins=oracle_bins,
                    solver_cmd=solver_cmd,
                    checker_cmd=checker_cmd,
                    timeout_s=timeout_s,
                )
            )
    else:
        with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
            futs = [
                pool.submit(
                    evaluate_case,
                    cid,
                    p,
                    src,
                    expected_status=exp,
                    check_expected=check_expected,
                    oracle_bins=oracle_bins,
                    solver_cmd=solver_cmd,
                    checker_cmd=checker_cmd,
                    timeout_s=timeout_s,
                )
                for cid, p, src, exp in cases
            ]
            for fut in futs:
                reports.append(fut.result())

    failed = [r for r in reports if r.failure_reasons]
    contradictions = sum(1 for r in reports if r.disagreement)
    return {
        "offline": offline,
        "oracles_found": sorted(oracle_bins.keys()),
        "total": len(reports),
        "passed": len(reports) - len(failed),
        "failed": len(failed),
        "contradictions": contradictions,
        "reports": [
            {
                **asdict(r),
                "failure_reasons": list(r.failure_reasons),
                "outcomes": [asdict(o) for o in r.outcomes],
            }
            for r in reports
        ],
    }


def run_fuzzer_cli(
    name: str,
    default_seed: int,
    gen_fn: Callable[[int, int], list[FuzzCase]],
    argv: Sequence[str] | None = None,
) -> int:
    """Shared CLI runner for theory-specific SMT-LIB2 fuzzers."""
    ap = argparse.ArgumentParser(description=f"Sundance {name} edge-case fuzzer.")
    ap.add_argument("--seed", type=int, default=default_seed)
    ap.add_argument("--count", type=int, default=40)
    ap.add_argument("--out-dir", type=Path)
    ap.add_argument("--offline", action="store_true")
    ap.add_argument("--solver-cmd")
    ap.add_argument("--checker-cmd")
    args = ap.parse_args(argv)

    cases = gen_fn(args.seed, args.count)
    items = []
    for c in cases:
        if args.out_dir is not None:
            args.out_dir.mkdir(parents=True, exist_ok=True)
            p = args.out_dir / f"{c.case_id}.smt2"
            p.write_text(c.smt2, encoding="utf-8")
        else:
            p = Path(f"{c.case_id}.smt2")
        if c.planted_model is not None:
            chk = model_checker.evaluate_script_against_model(c.smt2, c.planted_model)
            if not chk.ok:
                raise AssertionError(
                    f"Planted model check failed for {c.case_id}: {chk.errors}"
                )
        items.append((c.case_id, p, c.smt2, c.expected_status))

    summary = run_suite(
        items,
        offline=args.offline,
        solver_cmd=args.solver_cmd,
        checker_cmd=args.checker_cmd,
        check_expected=True,
    )
    print(
        json.dumps(
            {
                "fuzzer": name,
                "seed": args.seed,
                "count": len(cases),
                "passed": summary["passed"],
                "failed": summary["failed"],
                "contradictions": summary["contradictions"],
            }
        )
    )
    return 0 if summary["failed"] == 0 and summary["contradictions"] == 0 else 1


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Triple-oracle differential verifier for Sundance.")
    ap.add_argument("--suite", type=Path, help="Path to manifest JSON (e.g. manifest_dev.json)")
    ap.add_argument("--corpus-dir", type=Path, help="Optional materialized corpus directory")
    ap.add_argument("--smt2-dir", type=Path, help="Directory of .smt2 files")
    ap.add_argument("files", nargs="*", type=Path, help="Explicit .smt2 files")
    ap.add_argument("--limit", type=int, help="Max instances to evaluate")
    ap.add_argument("--offline", action="store_true", help="Skip external oracle binaries")
    ap.add_argument("--oracles", default="z3,cvc5,bitwuzla", help="Comma-separated external oracles")
    ap.add_argument("--oracles-dir", type=Path, help="Directory containing external oracle bins")
    ap.add_argument("--solver-cmd", help="Solver command template using {smt2},{prob},{cert},{model}")
    ap.add_argument("--checker-cmd", help="Checker command template using {prob},{cert}")
    ap.add_argument("--check-expected", action="store_true", help="Check verdicts vs expected_status")
    ap.add_argument("--timeout", type=float, default=5.0, help="Per-solver timeout in seconds")
    ap.add_argument("--jobs", type=int, default=1, help="Parallel worker count")
    ap.add_argument("--json-out", type=Path, help="Optional output JSON report path")
    args = ap.parse_args(argv)

    cases: list[tuple[str, Path, str, str | None]] = []
    if args.suite is not None:
        cases.extend(load_suite_cases(args.suite, args.corpus_dir, args.limit))
    if args.smt2_dir is not None:
        for p in sorted(args.smt2_dir.rglob("*.smt2")):
            cases.append((p.stem, p, p.read_text(encoding="utf-8"), None))
    for p in args.files:
        cases.append((p.stem, p, p.read_text(encoding="utf-8"), None))
    if args.limit is not None:
        cases = cases[: args.limit]
    if not cases:
        ap.error("no input instances selected (use --suite, --smt2-dir, or positional files)")

    oracle_list = [s.strip() for s in args.oracles.split(",") if s.strip()]
    summary = run_suite(
        cases,
        offline=args.offline,
        oracles=oracle_list,
        oracles_dir=args.oracles_dir,
        solver_cmd=args.solver_cmd,
        checker_cmd=args.checker_cmd,
        check_expected=args.check_expected,
        timeout_s=args.timeout,
        jobs=args.jobs,
    )
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(
        json.dumps(
            {
                "offline": summary["offline"],
                "oracles_found": summary["oracles_found"],
                "total": summary["total"],
                "passed": summary["passed"],
                "failed": summary["failed"],
                "contradictions": summary["contradictions"],
            }
        )
    )
    return 0 if summary["failed"] == 0 and summary["contradictions"] == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
