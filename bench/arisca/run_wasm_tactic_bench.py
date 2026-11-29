#!/usr/bin/env python3
"""Zero-bloat benchmark harness for LeanQbe's `arisca_wasm_decide` tactic.

Part A compares `arisca_wasm_decide` (cold `.so` synthesis vs warm `.so` cache
hit, breaking out `reflect_blast_ms`, `so_ms`, `runner_ms`, `solve_ms`, and
`proof_ms`) head-to-head against Lean `Std.Tactic.BVDecide` across bitwidths
`2, 4, 8, 16, 32, 64` for every ported arithmetic family.

Part B evaluates external `.aig` benchmarks read at runtime from `--aig-dir` or
`$ARISCA_BENCH_DIR` (with graceful skip when absent; ZERO `.aig` files in git),
comparing Track 1A `libwasm_arisca_valid.so` (`pilot_runner_v2`), native C++20
`arisca-certgen` + verified C0 `arisca_check_cli`, and upstream Rust summaries.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import os
import platform
import re
import resource
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[2]
DEFAULT_WASM_DIR = Path("/tmp/leanqbe_wasm_arisca_pilot")
DEFAULT_FULL_WASM_DIR = Path("/tmp/leanqbe_wasm_arisca_full")
DEFAULT_OUT_DIR = Path("/tmp/arisca_wasm_tactic_bench_out")
GM_FLOOR_MS = 1.0

FULL_RUNNER_C = r"""#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

typedef struct { uint64_t mem_base; uint64_t mem_len; uint64_t mem_cap; } WasmVmCtx;
typedef struct { const uint8_t *aig; uint64_t aig_len; uint64_t spec; } ArBytesDesc;
typedef uint64_t (*full_bytes_fn_t)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

static double now_ms(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec * 1e3 + (double)ts.tv_nsec * 1e-6;
}

static uint64_t run_once(full_bytes_fn_t fn, const ArBytesDesc *bdesc,
    size_t wsz, size_t wcap, size_t work_sz, uint64_t fuel, double *ms_out) {
  uint8_t *wmem = (uint8_t *)calloc(1, wcap);
  uint8_t *work = (uint8_t *)calloc(1, work_sz);
  if (!wmem || !work) { free(wmem); free(work); return 999ULL; }
  WasmVmCtx vm = { (uint64_t)(uintptr_t)wmem, (uint64_t)wsz, (uint64_t)wcap };
  double t0 = now_ms();
  uint64_t rc = fn((uint64_t)(uintptr_t)bdesc, (uint64_t)(uintptr_t)&vm, fuel,
                   (uint64_t)(uintptr_t)work, (uint64_t)work_sz);
  *ms_out = now_ms() - t0;
  free(wmem);
  free(work);
  return rc;
}

int main(int argc, char **argv) {
  if (argc != 4) return 2;
  void *h = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
  if (!h) { fprintf(stderr, "dlopen: %s\n", dlerror()); return 3; }
  full_bytes_fn_t fn = (full_bytes_fn_t)dlsym(h, "arisca_full_solve_and_check_bytes");
  if (!fn) { fprintf(stderr, "dlsym failed\n"); dlclose(h); return 4; }
  FILE *f = fopen(argv[2], "rb");
  if (!f) { perror("fopen"); dlclose(h); return 5; }
  fseek(f, 0, SEEK_END);
  long sz = ftell(f);
  fseek(f, 0, SEEK_SET);
  if (sz <= 0) { fclose(f); dlclose(h); return 6; }
  uint8_t *aig = (uint8_t *)malloc((size_t)sz + 1);
  if (!aig || fread(aig, 1, (size_t)sz, f) != (size_t)sz) {
    free(aig); fclose(f); dlclose(h); return 7;
  }
  aig[sz] = 0;
  fclose(f);
  uint64_t spec = strtoull(argv[3], NULL, 10);
  ArBytesDesc bdesc = { aig, (uint64_t)sz, spec };
  double solve_ms = 0.0;
  uint64_t rc = run_once(fn, &bdesc, 64ULL << 20, 64ULL << 20, 16ULL << 20, 200000000ULL, &solve_ms);
  if (rc != 20ULL) {
    rc = run_once(fn, &bdesc, 512ULL << 20, 512ULL << 20, 512ULL << 20, 4000000000ULL, &solve_ms);
  }
  if (rc != 20ULL) {
    rc = run_once(fn, &bdesc, 1024ULL << 20, 1024ULL << 20, 1024ULL << 20, 16000000000ULL, &solve_ms);
  }
  printf("RESULT=%llu SOLVE_MS=%.3f\n", (unsigned long long)rc, solve_ms);
  free(aig);
  dlclose(h);
  return rc == 20ULL ? 0 : 1;
}
"""

PROFILE_RE = re.compile(
    r"\[arisca_wasm_profile\]\s+"
    r"w=(\d+)\s+A=(\d+)\s+vars=(\d+)\s+steps=(\d+)\s+"
    r"reflect_blast_ms=([0-9.]+)\s+so_ms=([0-9.]+)\s+"
    r"runner_ms=([0-9.]+)\s+solve_ms=([0-9.]+)\s+"
    r"proof_ms=([0-9.]+)\s+total_ms=([0-9.]+)"
)
SIMP_MS_RE = re.compile(r"\[simp_ms\]\s+([0-9.]+)")
BVD_MS_RE = re.compile(r"\[bv_decide_ms\]\s+([0-9.]+)")
RUNNER_RE = re.compile(r"RESULT=(\d+)\s+SOLVE_MS=([0-9.]+)")
CERTGEN_RE = re.compile(
    r"status=(\S+)\s+search_ms=(\d+)\s+check_ms=(\d+)\s+"
    r"cert_bytes=(\d+)\s+max_terms=(\d+)\s+steps=(\d+)"
)
CHECK_CLI_RE = re.compile(r"status=(\S+)\s+rc=(\d+)\s+check_ms=([0-9.]+)")


def build_part_a_cases(widths_csv: str) -> list[dict[str, Any]]:
    """Build parameterized scaling matrix across all arithmetic families."""
    all_w = [int(x) for x in widths_csv.split(",") if x.strip()]
    w_set = set(all_w)
    cases: list[dict[str, Any]] = []

    def add(fam: str, w: int, vars_decl: str, lhs: str, rhs: str,
            simp_defs: list[str] | None = None, let_prefix: str = "") -> None:
        cases.append({
            "family": fam,
            "width": w,
            "vars_decl": vars_decl,
            "lhs": lhs,
            "rhs": rhs,
            "simp_defs": simp_defs or [],
            "let_prefix": let_prefix,
        })

    for w in all_w:
        add("adder_3", w, f"(a b c : BitVec {w})", "a + b + c", "c + b + a")
        add("adder_cin", w, f"(cin : BitVec 1) (a b : BitVec {w})",
            f"cin.setWidth {w} + a + b", f"a + b + cin.setWidth {w}")
        add("mul_comm", w, f"(a b : BitVec {w})", "a * b", "b * a")
        add("shift_add_mul", w, f"(a b : BitVec {w})",
            f"shiftAddMul {w} a b", "a * b",
            ["shiftAddMul", "shiftAddMulLoop", "Nat.reduceAdd"])
        add("mul_trunc", w, f"(a b : BitVec {w})",
            f"(a.zeroExtend {2 * w} * b.zeroExtend {2 * w}).truncate {w}",
            "a * b")
        add("mac", w, f"(a b c : BitVec {w})", "a * b + c", "c + b * a")
        add("dot4", w, f"(a0 a1 a2 a3 b0 b1 b2 b3 : BitVec {w})",
            "dotProd4 a0 a1 a2 a3 b0 b1 b2 b3",
            "dotProd4 b3 b2 b1 b0 a3 a2 a1 a0", ["dotProd4"])
        if w <= 32:
            add("ripple_add", w, f"(a b : BitVec {w})",
                f"rippleAdd {w} a b 0#1", "a + b",
                ["rippleAdd", "rippleAddLoop", "faSum", "faCarry",
                 "Nat.reduceAdd"])
        if w >= 4 and w <= 16:
            add("cla_add", w, f"(a b : BitVec {w})",
                f"claAdd {w} a b", "a + b",
                ["claAdd", "claAddLoop", "cla4Block",
                 "Nat.reduceDiv", "Nat.reduceMul", "Nat.reduceAdd"])
        if w <= 4:
            add("array_mul", w, f"(a b : BitVec {w})",
                f"arrayMul {w} a b", "a * b",
                ["arrayMul", "arrayMulLoop", "rippleAdd", "rippleAddLoop",
                 "faSum", "faCarry", "Nat.reduceAdd"])
        if w >= 4:
            add("split_limb_mul", w, f"(a b : BitVec {w})",
                f"splitLimbMul {w // 2} a b", "a * b",
                ["splitLimbMul", "Nat.reduceAdd"])
            add("karatsuba_mul", w, f"(a b : BitVec {w})",
                f"karatsubaMul {w // 2} a b", "a * b",
                ["karatsubaMul", "Nat.reduceAdd"])
            add("mba_add", w, f"(x y : BitVec {w})",
                f"(x ^^^ y) + 2#{w} * (x &&& y)", "x + y")
            add("mba_mul", w, f"(x y : BitVec {w})",
                f"((x ||| y) + (x &&& y) - y) * "
                f"((x ^^^ y) + 2#{w} * (x &&& y) - x)", "x * y")
        if w % 2 == 0 and w <= 32:
            add("booth4_mul", w, f"(a b : BitVec {w})",
                f"booth4Mul {w} a b", "a * b",
                ["booth4Mul", "booth4Loop", "bvMux",
                 "Nat.reduceDiv", "Nat.reduceMul", "Nat.reduceAdd"])

    for w in (2, 4, 5):
        if w in w_set or w == 5:
            add("restoring_div", w, f"(num den : BitVec {w})",
                f"(let qr := restoringDivRem {w} num den; "
                f"qr.1.zeroExtend {2 * w} * den.zeroExtend {2 * w} + "
                f"qr.2.zeroExtend {2 * w})",
                f"num.zeroExtend {2 * w}",
                ["restoringDivRem", "restoringDivLoop", "bvGeBit", "bvMux",
                 "Nat.reduceAdd"])
    return cases


def render_arisca_lean(case: dict[str, Any]) -> str:
    """Render an isolated single-theorem Lean file for `arisca_wasm_decide`."""
    return (
        "module\n\n"
        "import LeanQbeTest.T.WasmAriscaPilotTacticCore\n"
        "import LeanQbeTest.T.WasmAriscaCircuitGen\n"
        "meta import LeanQbeTest.T.WasmAriscaPilotTactic\n\n"
        "set_option maxHeartbeats 800000\n"
        "open LeanQbeTest.T.WasmAriscaCircuitGen\n\n"
        f"theorem bench_goal {case['vars_decl']} :\n"
        f"    {case['lhs']} = {case['rhs']} := by\n"
        "  arisca_wasm_decide\n"
    )


def render_bv_decide_lean(case: dict[str, Any]) -> str:
    """Render an isolated single-theorem Lean file for `Std.Tactic.BVDecide`."""
    simp_part = ""
    if case["simp_defs"]:
        defs = ", ".join(case["simp_defs"])
        simp_part = f"  bench_simp (simp only [{defs}])\n"
    return (
        "import LeanQbeTest.T.WasmAriscaCircuitGen\n"
        "import Std.Tactic.BVDecide\n"
        "import Lean.Elab.Tactic\n\n"
        "set_option maxHeartbeats 800000\n"
        "open Lean Elab Tactic in\n"
        "elab \"bench_simp \" tac:tactic : tactic => do\n"
        "  let t0 ← IO.monoNanosNow\n"
        "  evalTactic tac\n"
        "  let t1 ← IO.monoNanosNow\n"
        "  IO.eprintln s!\"[simp_ms] {Float.ofNat (t1 - t0) / 1000000.0}\"\n\n"
        "open Lean Elab Tactic in\n"
        "elab \"bench_bvd \" tac:tactic : tactic => do\n"
        "  let t0 ← IO.monoNanosNow\n"
        "  evalTactic tac\n"
        "  let t1 ← IO.monoNanosNow\n"
        "  IO.eprintln s!\"[bv_decide_ms] {Float.ofNat (t1 - t0) / 1000000.0}\"\n\n"
        "open LeanQbeTest.T.WasmAriscaCircuitGen\n\n"
        f"theorem bench_goal {case['vars_decl']} :\n"
        f"    {case['lhs']} = {case['rhs']} := by\n"
        f"{simp_part}"
        "  bench_bvd bv_decide\n"
    )


def wrap_cmd(cmd: list[str], extra_env: dict[str, str] | None = None,
             use_systemd: bool = False) -> tuple[list[str], dict[str, str]]:
    """Apply `LEAN_NUM_THREADS=4` and optional `systemd-run` memory cap."""
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "4"
    if extra_env:
        env.update(extra_env)
    if not use_systemd:
        return cmd, env
    env_pairs = ["LEAN_NUM_THREADS=4"]
    if extra_env:
        env_pairs.extend(f"{k}={v}" for k, v in extra_env.items())
    prefix = [
        "systemd-run", "--user", "--scope", "--slice=leanqbe-builds.slice",
        "-p", "MemoryMax=24G", "-p", "OOMPolicy=kill",
        "env", *env_pairs,
    ]
    return prefix + cmd, os.environ.copy()


def run_timed(cmd: list[str], cwd: Path, timeout_s: int,
              extra_env: dict[str, str] | None = None,
              use_systemd: bool = False) -> dict[str, Any]:
    """Execute a subprocess with hard timeout and wall-clock/stderr capture."""
    full_cmd, env = wrap_cmd(cmd, extra_env, use_systemd=use_systemd)
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            full_cmd, cwd=str(cwd), env=env,
            capture_output=True, text=True, timeout=timeout_s
        )
        wall_ms = (time.monotonic() - t0) * 1000.0
        return {
            "rc": proc.returncode,
            "timed_out": False,
            "wall_ms": wall_ms,
            "stdout": proc.stdout,
            "stderr": proc.stderr,
        }
    except subprocess.TimeoutExpired as exc:
        wall_ms = (time.monotonic() - t0) * 1000.0
        out = exc.stdout.decode(errors="replace") if isinstance(exc.stdout, bytes) else (exc.stdout or "")
        err = exc.stderr.decode(errors="replace") if isinstance(exc.stderr, bytes) else (exc.stderr or "")
        return {
            "rc": 124,
            "timed_out": True,
            "wall_ms": wall_ms,
            "stdout": out,
            "stderr": err,
        }


def run_part_a(args: argparse.Namespace, out_dir: Path,
               use_systemd: bool) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    """Run Part A head-to-head tactic scaling and cold vs warm `.so` probe."""
    cases = build_part_a_cases(args.widths)
    lean_tmp = out_dir / "lean_tmp"
    lean_tmp.mkdir(parents=True, exist_ok=True)
    wasm_dir = Path(args.wasm_dir)
    wasm_dir.mkdir(parents=True, exist_ok=True)

    # Resolve `lean` binary and `LEAN_PATH` once to avoid per-invocation `lake` overhead
    lean_bin = subprocess.check_output(
        ["lake", "env", "which", "lean"], cwd=str(REPO_ROOT), text=True
    ).strip()
    lean_path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=str(REPO_ROOT), text=True
    ).strip()

    # Ensure warm cache exists before measuring warm runs
    warm_seed = next(c for c in cases if c["family"] == "mul_comm" and c["width"] == 8)
    seed_path = lean_tmp / "seed_warm.lean"
    seed_path.write_text(render_arisca_lean(warm_seed))
    run_timed(
        [lean_bin, str(seed_path)], REPO_ROOT, max(60, args.timeout_sec),
        {
            "LEAN_PATH": lean_path,
            "ARISCA_WASM_DIR": str(wasm_dir),
            "ARISCA_WASM_PROFILE": "1",
            "ARISCA_TRACK": args.track,
        },
        use_systemd=use_systemd,
    )

    cold_rows: list[dict[str, Any]] = []
    if not args.warm_only:
        for cw in (64,):
            c_case = next((c for c in cases if c["family"] == "mul_comm" and c["width"] == cw), None)
            if c_case is None:
                continue
            cold_dir = Path(tempfile.mkdtemp(prefix=f"arisca_cold_w{cw}_"))
            try:
                lp = lean_tmp / f"cold_mul_{cw}.lean"
                lp.write_text(render_arisca_lean(c_case))
                res = run_timed(
                    [lean_bin, str(lp)], REPO_ROOT, max(120, args.timeout_sec),
                    {
                        "LEAN_PATH": lean_path,
                        "ARISCA_WASM_DIR": str(cold_dir),
                        "ARISCA_WASM_PROFILE": "1",
                        "ARISCA_TRACK": args.track,
                    },
                    use_systemd=use_systemd,
                )
                combined = res["stdout"] + "\n" + res["stderr"]
                m = PROFILE_RE.search(combined)
                cold_rows.append({
                    "mode": "cold_so",
                    "family": c_case["family"],
                    "width": cw,
                    "status": "PASS" if res["rc"] == 0 and m else "FAIL",
                    "wall_ms": round(res["wall_ms"], 3),
                    "so_ms": float(m.group(6)) if m else None,
                    "reflect_blast_ms": float(m.group(5)) if m else None,
                    "runner_ms": float(m.group(7)) if m else None,
                    "solve_ms": float(m.group(8)) if m else None,
                    "proof_ms": float(m.group(9)) if m else None,
                    "tactic_total_ms": float(m.group(10)) if m else None,
                })
                print(f"[cold] mul_comm w={cw}: {cold_rows[-1]['status']} "
                      f"wall={cold_rows[-1]['wall_ms']:.1f}ms so={cold_rows[-1]['so_ms']}",
                      flush=True)
            finally:
                shutil.rmtree(cold_dir, ignore_errors=True)

    rows: list[dict[str, Any]] = []
    bvd_timed_out_families: set[str] = set()
    for idx, case in enumerate(cases):
        fam, w = case["family"], case["width"]
        # 1. arisca_wasm_decide (warm .so cache)
        ap = lean_tmp / f"a_{fam}_{w}.lean"
        ap.write_text(render_arisca_lean(case))
        ares = run_timed(
            [lean_bin, str(ap)], REPO_ROOT, args.timeout_sec,
            {
                "LEAN_PATH": lean_path,
                "ARISCA_WASM_DIR": str(wasm_dir),
                "ARISCA_WASM_PROFILE": "1",
                "ARISCA_TRACK": args.track,
            },
            use_systemd=use_systemd,
        )
        acomb = (ares["stdout"] + "\n" + ares["stderr"]).strip()
        am = PROFILE_RE.search(acomb)
        if ares["timed_out"]:
            astatus = "TIMEOUT"
        elif ares["rc"] == 0 and am:
            astatus = "PASS"
        elif "RESULT=0" in acomb:
            astatus = "PILOT_CAP"
        else:
            astatus = "FAIL"

        rows.append({
            "tactic": "arisca_wasm_decide",
            "family": fam,
            "width": w,
            "status": astatus,
            "wall_ms": round(ares["wall_ms"], 3),
            "tactic_ms": float(am.group(10)) if am else None,
            "simp_ms": 0.0 if am else None,
            "solver_ms": float(am.group(8)) if am else None,
            "reflect_blast_ms": float(am.group(5)) if am else None,
            "so_ms": float(am.group(6)) if am else None,
            "runner_ms": float(am.group(7)) if am else None,
            "proof_ms": float(am.group(9)) if am else None,
            "aig_ands": int(am.group(2)) if am else None,
            "dag_steps": int(am.group(4)) if am else None,
            "note": "" if astatus == "PASS" else (acomb.splitlines()[-1] if acomb else ""),
        })

        # 2. bv_decide
        if args.skip_higher_after_timeout and fam in bvd_timed_out_families:
            rows.append({
                "tactic": "bv_decide",
                "family": fam,
                "width": w,
                "status": "TIMEOUT_INFER",
                "wall_ms": float(args.timeout_sec * 1000),
                "tactic_ms": None,
                "simp_ms": None,
                "solver_ms": None,
                "reflect_blast_ms": None,
                "so_ms": None,
                "runner_ms": None,
                "proof_ms": None,
                "aig_ands": None,
                "dag_steps": None,
                "note": f"inferred > {args.timeout_sec}s from smaller width timeout",
            })
        else:
            bp = lean_tmp / f"b_{fam}_{w}.lean"
            bp.write_text(render_bv_decide_lean(case))
            bres = run_timed(
                [lean_bin, str(bp)], REPO_ROOT, args.timeout_sec,
                {"LEAN_PATH": lean_path},
                use_systemd=use_systemd,
            )
            bcomb = (bres["stdout"] + "\n" + bres["stderr"]).strip()
            sm = SIMP_MS_RE.search(bcomb)
            bm = BVD_MS_RE.search(bcomb)
            simp_ms = float(sm.group(1)) if sm else 0.0
            bvd_ms = float(bm.group(1)) if bm else None
            bstatus = "TIMEOUT" if bres["timed_out"] else ("PASS" if bres["rc"] == 0 and bm else "FAIL")
            if bstatus == "TIMEOUT":
                bvd_timed_out_families.add(fam)
            rows.append({
                "tactic": "bv_decide",
                "family": fam,
                "width": w,
                "status": bstatus,
                "wall_ms": round(bres["wall_ms"], 3),
                "tactic_ms": round(simp_ms + bvd_ms, 3) if bvd_ms is not None else None,
                "simp_ms": round(simp_ms, 3) if sm else 0.0,
                "solver_ms": round(bvd_ms, 3) if bvd_ms is not None else None,
                "reflect_blast_ms": None,
                "so_ms": None,
                "runner_ms": None,
                "proof_ms": None,
                "aig_ands": None,
                "dag_steps": None,
                "note": "" if bstatus == "PASS" else (bcomb.splitlines()[-1] if bcomb else ""),
            })
        a_r, b_r = rows[-2], rows[-1]
        if (idx + 1) % 10 == 0 or idx + 1 == len(cases):
            write_csv(out_dir / "part_a_tactic_head_to_head.csv", rows)
        print(
            f"[{idx+1}/{len(cases)}] {fam:16s} w={w:<3d} | "
            f"arisca={a_r['status']:9s} (tac={a_r['tactic_ms']}ms wall={a_r['wall_ms']:.0f}ms) | "
            f"bv_decide={b_r['status']:13s} (tac={b_r['tactic_ms']}ms wall={b_r['wall_ms']:.0f}ms)",
            flush=True,
        )
    return rows, cold_rows


def compute_wgm_wam(rows: list[dict[str, Any]], timeout_s: float) -> dict[str, Any]:
    """Compute exact LeanQbe W-GM, W-AM, I-GM, I-AM, and PAR-2 summaries."""
    by_key: dict[tuple[str, int], dict[str, dict[str, Any]]] = {}
    for r in rows:
        by_key.setdefault((r["family"], r["width"]), {})[r["tactic"]] = r

    wall_ratios: list[float] = []
    tac_ratios: list[float] = []
    arisca_wall_mut: list[float] = []
    bvd_wall_mut: list[float] = []
    arisca_tac_mut: list[float] = []
    bvd_tac_mut: list[float] = []
    par2_a = 0.0
    par2_b = 0.0
    solved_a = 0
    solved_b = 0
    total = len(by_key)
    cap_ms = timeout_s * 1000.0

    for _k, d in sorted(by_key.items()):
        ra = d.get("arisca_wasm_decide")
        rb = d.get("bv_decide")
        if ra and ra["status"] == "PASS":
            solved_a += 1
            par2_a += min(timeout_s, ra["wall_ms"] / 1000.0)
        else:
            par2_a += 2.0 * timeout_s
        if rb and rb["status"] == "PASS":
            solved_b += 1
            par2_b += min(timeout_s, rb["wall_ms"] / 1000.0)
        else:
            par2_b += 2.0 * timeout_s

        if ra and rb and ra["status"] == "PASS" and rb["status"] == "PASS":
            wa = max(GM_FLOOR_MS, min(cap_ms, ra["wall_ms"]))
            wb = max(GM_FLOOR_MS, min(cap_ms, rb["wall_ms"]))
            wall_ratios.append(math.log(wa / wb))
            arisca_wall_mut.append(wa)
            bvd_wall_mut.append(wb)
            if ra["tactic_ms"] is not None and rb["tactic_ms"] is not None:
                ta = max(GM_FLOOR_MS, min(cap_ms, ra["tactic_ms"]))
                tb = max(GM_FLOOR_MS, min(cap_ms, rb["tactic_ms"]))
                tac_ratios.append(math.log(ta / tb))
                arisca_tac_mut.append(ta)
                bvd_tac_mut.append(tb)

    w_gm = math.exp(sum(wall_ratios) / len(wall_ratios)) if wall_ratios else None
    w_am = (sum(arisca_wall_mut) / sum(bvd_wall_mut)) if bvd_wall_mut else None
    i_gm = math.exp(sum(tac_ratios) / len(tac_ratios)) if tac_ratios else None
    i_am = (sum(arisca_tac_mut) / sum(bvd_tac_mut)) if bvd_tac_mut else None

    # Winsorized summary across all instances (including TIMEOUT / PILOT_CAP capped at timeout)
    win_logs: list[float] = []
    win_a: list[float] = []
    win_b: list[float] = []
    for _k, d in sorted(by_key.items()):
        ra, rb = d.get("arisca_wasm_decide"), d.get("bv_decide")
        if not ra or not rb:
            continue
        wa = ra["wall_ms"] if ra["status"] == "PASS" else cap_ms
        wb = rb["wall_ms"] if rb["status"] == "PASS" else cap_ms
        wa = max(GM_FLOOR_MS, min(cap_ms, wa))
        wb = max(GM_FLOOR_MS, min(cap_ms, wb))
        win_logs.append(math.log(wa / wb))
        win_a.append(wa)
        win_b.append(wb)

    return {
        "n_total": total,
        "n_mutual": len(wall_ratios),
        "solved_arisca": solved_a,
        "solved_bv_decide": solved_b,
        "par2_arisca_s": round(par2_a / total, 4) if total else None,
        "par2_bv_decide_s": round(par2_b / total, 4) if total else None,
        "mutual_w_gm_arisca_over_bvd": round(w_gm, 4) if w_gm else None,
        "mutual_w_am_arisca_over_bvd": round(w_am, 4) if w_am else None,
        "mutual_i_gm_arisca_over_bvd": round(i_gm, 4) if i_gm else None,
        "mutual_i_am_arisca_over_bvd": round(i_am, 4) if i_am else None,
        "all_winsorized_w_gm_arisca_over_bvd": round(math.exp(sum(win_logs) / len(win_logs)), 4) if win_logs else None,
        "all_winsorized_w_am_arisca_over_bvd": round(sum(win_a) / sum(win_b), 4) if win_b else None,
    }


def load_upstream_results(results_dir: Path | None) -> dict[str, dict[str, Any]]:
    """Parse upstream `default.summary` and `art_default.summary` if provided."""
    out: dict[str, dict[str, Any]] = {}
    if not results_dir or not results_dir.is_dir():
        return out
    for fname in ("default.summary", "art_default.summary"):
        p = results_dir / fname
        if not p.is_file():
            continue
        for line in p.read_text(errors="replace").splitlines():
            parts = line.strip().split()
            if not parts:
                continue
            key = parts[0].removesuffix(".aig")
            ok_m = re.search(r"\bok=(\d+)", line)
            el_m = re.search(r"\bELAPSED\s+([0-9.]+)", line)
            mp_m = re.search(r"\bmaxpoly=(\d+)", line)
            ab_m = re.search(r"\bart_bytes=(\d+)", line)
            out.setdefault(key, {})[fname] = {
                "ok": int(ok_m.group(1)) if ok_m else 0,
                "elapsed_s": float(el_m.group(1)) if el_m else None,
                "maxpoly": int(mp_m.group(1)) if mp_m else None,
                "art_bytes": int(ab_m.group(1)) if ab_m else None,
            }
    return out


def read_aig_header(path: Path) -> tuple[int, int, int, int, int]:
    """Read binary/ASCII AIGER header `(M, I, L, O, A)` cleanly."""
    with path.open("rb") as f:
        hdr = f.readline().decode("ascii", errors="replace").strip().split()
    if len(hdr) >= 6 and hdr[0] in ("aig", "aag"):
        return tuple(int(hdr[i]) for i in range(1, 6))  # type: ignore[return-value]
    return (0, 0, 0, 0, 0)


def resolve_full_so(wasm_dir: Path) -> Path | None:
    """Resolve Track-1B live `.so` inside `wasm_dir` for the host architecture."""
    arch = "arm64" if platform.machine() in ("aarch64", "arm64") else "x64"
    for cand in (
        wasm_dir / "libarisca_wasm_full.so",
        wasm_dir / f"libarisca_wasm_full_{arch}.so",
    ):
        if cand.is_file():
            return cand
    return None


def ensure_full_runner(out_dir: Path) -> Path | None:
    """Compile on-demand C runner for Track-1B `arisca_full_solve_and_check_bytes` in `out_dir`."""
    c_path = out_dir / "full_runner_v1.c"
    bin_path = out_dir / "full_runner_v1"
    if bin_path.is_file():
        return bin_path
    c_path.write_text(FULL_RUNNER_C)
    cc = shutil.which("clang") or shutil.which("gcc") or "cc"
    res = subprocess.run([cc, "-O2", str(c_path), "-ldl", "-o", str(bin_path)], capture_output=True)
    return bin_path if res.returncode == 0 and bin_path.is_file() else None


def run_part_b(args: argparse.Namespace, out_dir: Path,
               use_systemd: bool) -> dict[str, Any]:
    """Run Part B external AIG comparison harness via `--aig-dir`."""
    aig_root_str = args.aig_dir or os.environ.get("ARISCA_BENCH_DIR", "")
    if not aig_root_str or not Path(aig_root_str).is_dir():
        msg = (
            "[SKIP] Part B skipped cleanly: `--aig-dir` / `$ARISCA_BENCH_DIR` "
            f"not provided or absent ({aig_root_str!r})."
        )
        print(msg, flush=True)
        return {"skipped": True, "reason": msg, "examples": [], "multipliers": []}

    aig_root = Path(aig_root_str)
    wasm_dir = Path(args.wasm_dir)
    runner = wasm_dir / "pilot_runner_v2"
    so_path = wasm_dir / "libwasm_arisca_valid.so"
    has_pilot = runner.is_file() and so_path.is_file()
    full_so = resolve_full_so(wasm_dir)
    full_runner = ensure_full_runner(out_dir) if full_so is not None else None
    has_full = full_so is not None and full_runner is not None
    spec_override = None if args.spec == "auto" else int(args.spec)
    certgen = Path(args.certgen) if args.certgen else None
    check_cli = Path(args.check_cli) if args.check_cli else None
    upstream = load_upstream_results(Path(args.results_dir) if args.results_dir else None)

    ex_dir = aig_root / "arisca" / "examples"
    if not ex_dir.is_dir():
        ex_dir = aig_root / "examples"
    mb_dir = aig_root / "Multiplier-Benchmark"
    if not mb_dir.is_dir():
        mb_dir = aig_root

    examples_spec = {
        "adder.aig": ("[1]+[256]+[256]", None),
        "divider.aig": ("[5]=o[5]*[5]+o[5]", None),
        "dotproduct.aig": ("16x([8]*[8])", None),
        "iccad22a_test17.aig": ("o[33:0]=-[31:0]+[32:31]-2", None),
        "mac.aig": ("[63]*[65]+[128]", None),
        "multiplier_simple.aig": ("[64]*[64]", 0),
        "multiplier_truncated.aig": ("[63]*[65] (O=120)", None),
    }

    ex_rows: list[dict[str, Any]] = []
    if ex_dir.is_dir():
        for name, (spec_str, certgen_spec) in examples_spec.items():
            p = ex_dir / name
            if not p.is_file():
                continue
            m, i_cnt, _l, o_cnt, a_cnt = read_aig_header(p)
            pilot_status, pilot_ms, pilot_reason = "SKIP", None, "no pilot_runner_v2"
            if has_pilot:
                if o_cnt % 2 != 0:
                    pilot_status, pilot_reason = "OUT_OF_SCOPE", f"odd_O={o_cnt} (Track1A requires SPEC_MITER O=2w)"
                elif o_cnt // 2 > 128:
                    pilot_status, pilot_reason = "OUT_OF_SCOPE", f"w={o_cnt//2}>128"
                else:
                    pr = run_timed([str(runner), str(so_path), str(p)], REPO_ROOT, args.timeout_sec, use_systemd=use_systemd)
                    rm = RUNNER_RE.search(pr["stdout"])
                    if pr["rc"] == 0 and rm and rm.group(1) == "20":
                        pilot_status, pilot_ms, pilot_reason = "PASS", float(rm.group(2)), "ok"
                    else:
                        pilot_status = "OUT_OF_SCOPE"
                        pilot_ms = float(rm.group(2)) if rm else round(pr["wall_ms"], 3)
                        pilot_reason = f"rc={rm.group(1) if rm else pr['rc']} (SPEC_MITER mismatch/budget)"

            t1b_spec = spec_override if spec_override is not None else certgen_spec
            t1b_status, t1b_ms, t1b_reason = "SKIP", None, "no libarisca_wasm_full.so"
            if has_full:
                if t1b_spec is None:
                    t1b_status, t1b_reason = "OUT_OF_SCOPE", "no multiplier spec (use --spec 0|1|2)"
                else:
                    fr = run_timed(
                        [str(full_runner), str(full_so), str(p), str(t1b_spec)],
                        REPO_ROOT, args.timeout_sec, use_systemd=use_systemd,
                    )
                    fm = RUNNER_RE.search(fr["stdout"])
                    if fr["timed_out"]:
                        t1b_status, t1b_reason = "TIMEOUT", "timeout"
                    elif fr["rc"] == 0 and fm and fm.group(1) == "20":
                        t1b_status, t1b_ms, t1b_reason = "PASS", float(fm.group(2)), "ok"
                    else:
                        t1b_status = "FAIL"
                        t1b_ms = float(fm.group(2)) if fm else round(fr["wall_ms"], 3)
                        t1b_reason = f"rc={fm.group(1) if fm else fr['rc']}"

            cg_status, cg_search_ms, cg_chk_ms, c0_status, c0_chk_ms, cert_bytes = (
                "OUT_OF_SCOPE", None, None, "SKIP", None, None
            )
            eff_cg_spec = spec_override if spec_override is not None else certgen_spec
            if certgen and certgen.is_file() and eff_cg_spec is not None:
                art_tmp = out_dir / f"{p.stem}.art"
                cr = run_timed(
                    [str(certgen), "--format", "aig", "--spec", str(eff_cg_spec),
                     "--input", str(p), "--output", str(art_tmp)],
                    REPO_ROOT, args.timeout_sec, use_systemd=use_systemd,
                )
                cm = CERTGEN_RE.search(cr["stderr"])
                if cr["rc"] == 0 and cm and cm.group(1) == "ok":
                    cg_status = "PASS"
                    cg_search_ms = int(cm.group(2))
                    cg_chk_ms = int(cm.group(3))
                    cert_bytes = int(cm.group(4))
                    if check_cli and check_cli.is_file() and art_tmp.is_file():
                        kr = run_timed(
                            [str(check_cli), "--aig", str(p), "--art", str(art_tmp),
                             "--work-mb", "512"],
                            REPO_ROOT, args.timeout_sec, use_systemd=use_systemd,
                        )
                        km = CHECK_CLI_RE.search(kr["stdout"])
                        if kr["rc"] == 0 and km and km.group(2) == "20":
                            c0_status = "ACCEPT"
                            c0_chk_ms = float(km.group(3))
                        else:
                            c0_status = "TIMEOUT" if kr["timed_out"] else f"FAIL({kr['rc']})"
                else:
                    cg_status = "TIMEOUT" if cr["timed_out"] else "FAIL"
                art_tmp.unlink(missing_ok=True)

            ex_rows.append({
                "circuit": name,
                "I": i_cnt, "O": o_cnt, "A": a_cnt,
                "upstream_spec": spec_str,
                "track1a_status": pilot_status,
                "track1a_solve_ms": pilot_ms,
                "track1a_reason": pilot_reason,
                "track1b_spec": t1b_spec,
                "track1b_status": t1b_status,
                "track1b_solve_ms": t1b_ms,
                "track1b_reason": t1b_reason,
                "certgen_status": cg_status,
                "certgen_search_ms": cg_search_ms,
                "c0_status": c0_status,
                "c0_check_ms": c0_chk_ms,
                "cert_bytes": cert_bytes,
            })
        write_csv(out_dir / "part_b_examples.csv", ex_rows)

    # Multiplier-Benchmark stratified slice
    mul_paths: list[tuple[str, Path]] = []
    if args.sample_list and Path(args.sample_list).is_file():
        for line in Path(args.sample_list).read_text().splitlines():
            rel = line.strip()
            if rel and (mb_dir / rel).is_file():
                mul_paths.append((rel, mb_dir / rel))
    else:
        for sign in ("unsigned", "signed"):
            for suite in ("aoki", "genmul", "multgen"):
                bdir = mb_dir / sign / suite
                if not bdir.is_dir():
                    continue
                files = sorted(bdir.glob("*.aig"))
                for p in files[: args.max_per_bucket]:
                    mul_paths.append((f"{sign}/{suite}/{p.name}", p))

    mul_rows: list[dict[str, Any]] = []
    for idx, (rel, p) in enumerate(mul_paths):
        is_signed = rel.startswith("signed/")
        spec_id = spec_override if spec_override is not None else (1 if is_signed else 0)
        _m, i_cnt, _l, o_cnt, a_cnt = read_aig_header(p)
        up_key = rel.removesuffix(".aig").replace("/", "_")
        up_info = upstream.get(up_key, {})
        up_def = up_info.get("default.summary", {})
        up_art = up_info.get("art_default.summary", {})

        pilot_status, pilot_ms = "SKIP", None
        if has_pilot:
            if is_signed:
                pilot_status = "OUT_OF_SCOPE_SIGNED"
            else:
                pr = run_timed([str(runner), str(so_path), str(p)], REPO_ROOT, args.timeout_sec, use_systemd=use_systemd)
                rm = RUNNER_RE.search(pr["stdout"])
                pilot_ms = float(rm.group(2)) if rm else round(pr["wall_ms"], 3)
                pilot_status = "PASS" if (pr["rc"] == 0 and rm and rm.group(1) == "20") else "OUT_OF_SCOPE_SPEC0"

        t1b_status, t1b_ms = "SKIP", None
        if has_full:
            fr = run_timed(
                [str(full_runner), str(full_so), str(p), str(spec_id)],
                REPO_ROOT, args.timeout_sec, use_systemd=use_systemd,
            )
            fm = RUNNER_RE.search(fr["stdout"])
            t1b_ms = float(fm.group(2)) if fm else round(fr["wall_ms"], 3)
            if fr["timed_out"]:
                t1b_status = "TIMEOUT"
            elif fr["rc"] == 0 and fm and fm.group(1) == "20":
                t1b_status = "PASS"
            else:
                t1b_status = f"FAIL({fm.group(1) if fm else fr['rc']})"

        cg_status, cg_search_ms, c0_status, c0_chk_ms, cert_bytes, max_terms = (
            "SKIP", None, "SKIP", None, None, None
        )
        if certgen and certgen.is_file():
            art_tmp = out_dir / f"mb_{idx}.art"
            cr = run_timed(
                [str(certgen), "--format", "aig", "--spec", str(spec_id),
                 "--input", str(p), "--output", str(art_tmp),
                 "--deadline-ms", str(args.timeout_sec * 1000)],
                REPO_ROOT, args.timeout_sec + 2, use_systemd=use_systemd,
            )
            cm = CERTGEN_RE.search(cr["stderr"])
            if cr["rc"] == 0 and cm and cm.group(1) == "ok":
                cg_status = "PASS"
                cg_search_ms = int(cm.group(2))
                cert_bytes = int(cm.group(4))
                max_terms = int(cm.group(5))
                if check_cli and check_cli.is_file() and art_tmp.is_file():
                    kr = run_timed(
                        [str(check_cli), "--aig", str(p), "--art", str(art_tmp),
                         "--work-mb", "512"],
                        REPO_ROOT, args.timeout_sec, use_systemd=use_systemd,
                    )
                    km = CHECK_CLI_RE.search(kr["stdout"])
                    if kr["rc"] == 0 and km and km.group(2) == "20":
                        c0_status = "ACCEPT"
                        c0_chk_ms = float(km.group(3))
                    else:
                        c0_status = "TIMEOUT" if kr["timed_out"] else f"FAIL({kr['rc']})"
            else:
                cg_status = "TIMEOUT" if cr["timed_out"] else f"FAIL({cm.group(1) if cm else cr['rc']})"
            art_tmp.unlink(missing_ok=True)

        mul_rows.append({
            "circuit": rel,
            "signed": int(is_signed),
            "spec_id": spec_id,
            "I": i_cnt, "O": o_cnt, "A": a_cnt,
            "track1a_status": pilot_status,
            "track1a_ms": pilot_ms,
            "track1b_status": t1b_status,
            "track1b_ms": t1b_ms,
            "certgen_status": cg_status,
            "certgen_search_ms": cg_search_ms,
            "c0_status": c0_status,
            "c0_check_ms": c0_chk_ms,
            "certgen_total_ms": round((cg_search_ms or 0) + (c0_chk_ms or 0.0), 3) if (cg_status == "PASS" and c0_status == "ACCEPT") else None,
            "cert_bytes": cert_bytes,
            "max_terms": max_terms,
            "upstream_rust_ok": up_def.get("ok"),
            "upstream_rust_ms": round(up_def["elapsed_s"] * 1000.0, 1) if up_def.get("elapsed_s") else None,
            "upstream_art_ok": up_art.get("ok"),
            "upstream_art_ms": round(up_art["elapsed_s"] * 1000.0, 1) if up_art.get("elapsed_s") else None,
        })
        if (idx + 1) % 10 == 0 or idx + 1 == len(mul_paths):
            write_csv(out_dir / "part_b_multiplier_bench.csv", mul_rows)
            print(f"[PartB {idx+1}/{len(mul_paths)}] {rel}: certgen={cg_status} "
                  f"search={cg_search_ms}ms c0={c0_status}({c0_chk_ms}ms)", flush=True)

    return {"skipped": False, "examples": ex_rows, "multipliers": mul_rows}


def write_csv(path: Path, rows: list[dict[str, Any]]) -> None:
    """Write dict rows to CSV in `--out-dir` cleanly."""
    if not rows:
        return
    with path.open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        w.writeheader()
        w.writerows(rows)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--track", choices=("1a", "1b"), default="1a")
    ap.add_argument("--spec", choices=("auto", "0", "1", "2"), default="auto")
    ap.add_argument("--part", choices=("all", "a", "b"), default="all")
    ap.add_argument("--widths", default="2,4,8,16,32,64")
    ap.add_argument("--timeout-sec", type=int, default=12)
    ap.add_argument("--warm-only", action="store_true")
    ap.add_argument("--skip-higher-after-timeout", action="store_true")
    ap.add_argument("--aig-dir", default="")
    ap.add_argument("--results-dir", default="")
    ap.add_argument("--sample-list", default="")
    ap.add_argument("--max-per-bucket", type=int, default=5)
    ap.add_argument("--certgen", default=os.environ.get("ARISCA_CERTGEN", ""))
    ap.add_argument("--check-cli", default=os.environ.get("ARISCA_CHECK_CLI", ""))
    ap.add_argument("--wasm-dir", default="")
    ap.add_argument("--out-dir", default=str(DEFAULT_OUT_DIR))
    ap.add_argument("--no-systemd-run", action="store_true")
    args = ap.parse_args()
    if not args.wasm_dir:
        args.wasm_dir = str(DEFAULT_FULL_WASM_DIR if args.track == "1b" else DEFAULT_WASM_DIR)

    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    use_systemd = (not args.no_systemd_run) and (not os.environ.get("ARISCA_IN_SYSTEMD_SCOPE"))

    summary_path = out_dir / "summary.json"
    summary: dict[str, Any] = {}
    if summary_path.is_file():
        try:
            summary = json.loads(summary_path.read_text())
        except json.JSONDecodeError:
            summary = {}
    summary["track"] = args.track
    summary["spec"] = args.spec
    summary["bv_decide_qbe_available"] = False
    if args.part in ("all", "a"):
        part_a_rows, cold_rows = run_part_a(args, out_dir, use_systemd)
        write_csv(out_dir / "part_a_tactic_head_to_head.csv", part_a_rows)
        write_csv(out_dir / "part_a_cold_compile.csv", cold_rows)
        summary["part_a"] = compute_wgm_wam(part_a_rows, float(args.timeout_sec))
        summary["cold_compile"] = cold_rows
        print("Part A Summary:", json.dumps(summary["part_a"], indent=2), flush=True)

    if args.part in ("all", "b"):
        part_b = run_part_b(args, out_dir, use_systemd)
        write_csv(out_dir / "part_b_examples.csv", part_b["examples"])
        write_csv(out_dir / "part_b_multiplier_bench.csv", part_b["multipliers"])
        summary["part_b"] = {
            "skipped": part_b["skipped"],
            "examples_n": len(part_b["examples"]),
            "multipliers_n": len(part_b["multipliers"]),
        }

    (out_dir / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(f"Wrote outputs to {out_dir}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
