#!/usr/bin/env python3
"""Unified 4-Way `grind` C0 Checker Benchmark Orchestrator.

Compares 4 execution paths across scaling problem sizes under single-core
`taskset` CPU pinning and best-of-R timing:
  1. `grind` in-kernel   (`grind` tactic + C++ `Environment.addDeclCore` replay)
  2. `FastInterp` Pack64 (`LeanQbe.T.FastInterp.Realization` / `AttestBridge`)
  3. `LeanQbeNative` JIT (`Common.ExecJit` / `LeanQbe.Native.Code`)
  4. `clang -O3`         (C99 reference baseline via `Common/c_bench_common.h`)
"""

from __future__ import annotations

import argparse
import math
import os
import pathlib
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from typing import Dict, List, Optional, Tuple

BENCH_DIR = pathlib.Path(__file__).resolve().parent
ROOT = BENCH_DIR.parents[1]
TIER1_DIR = ROOT / "tier1"
TIER1_GRIND_DIR = TIER1_DIR / "Bench" / "GrindCheckers"
ATTEST_DIR = ROOT / "attest"
LRAT_C_SRC = ROOT / "bench" / "fastinterp" / "lrat_bytes_c.c"


@dataclass
class SuiteSpec:
    suite_id: str
    title: str
    sizes: List[int]
    grind_gen_fn: Optional[str] = None
    grind_extra_args: Tuple[str, ...] = ()
    clang_kind: Optional[str] = None


SUITE_SPECS: Dict[str, SuiteSpec] = {
    "lrat": SuiteSpec("lrat", "Verified C0 LRAT Baseline (`LratBytes.lratProc`, `workLen=8192`)",
                      [16, 64, 192], None, (), "lrat"),
    "linarith": SuiteSpec("linarith", "G1a: `Linarith` Weighted Farkas Cycles (`[IntModule] [OrderedAdd]`)",
                          [6, 12, 20, 35], "genLinarithGoal", (), "linarith"),
    "order": SuiteSpec("order", "G1b: `Order` Difference-Logic Negative Cycles",
                       [20, 50, 100], "genOrderNegCycleGoal", (), "order"),
    "commring_geo": SuiteSpec("commring_geo", "G2a: `CommRing` Geometric Series (`d=4`)",
                              [1, 2, 3], "genGeoSeriesCommRing", ("4", '"α"'), "commring_geo"),
    "commring_ideal": SuiteSpec("commring_ideal", "G2b: `CommRing` (`BitVec 64`) Telescoping Ideal Chain",
                                [10, 20, 40], "genGroebnerIdealGoal", ('"BitVec 64"',), "commring_ideal"),
    "ac": SuiteSpec("ac", "G3: `AC` Associative-Commutative List Reversal",
                    [20, 50, 80, 120], "genACGoal", (), "ac"),
    "cutsat": SuiteSpec("cutsat", "G4: `Cutsat` / LIA Weighted `Int` Cycles",
                        [6, 12, 20, 35], "genCutsatWeightedGoal", (), "cutsat"),
    "field": SuiteSpec("field", "G5: `Field` Exact Rational Telescoping Sum (`Rat`)",
                       [8, 16, 32], "genFieldTelescopingGoal", (), "field"),
}


@dataclass
class RowResult:
    suite_id: str
    n: int
    grind_tac_ms: Optional[float] = None
    grind_ker_ms: Optional[float] = None
    grind_dag: Optional[int] = None
    grind_note: str = ""
    fi_run_ms: Optional[float] = None
    fi_k_ms: Optional[float] = None
    jit_run_ms: Optional[float] = None
    jit_k_ms: Optional[float] = None
    clang_ms: Optional[float] = None

    @property
    def fi_total_ms(self) -> Optional[float]:
        return None if self.fi_run_ms is None else self.fi_run_ms + (self.fi_k_ms or 0.0)

    @property
    def jit_total_ms(self) -> Optional[float]:
        return None if self.jit_run_ms is None else self.jit_run_ms + (self.jit_k_ms or 0.0)


def pick_idle_cpu() -> Optional[int]:
    try:
        allowed = sorted(os.sched_getaffinity(0))
        if len(allowed) <= 1:
            return allowed[0] if allowed else None

        def read_times() -> Dict[int, Tuple[int, int]]:
            res: Dict[int, Tuple[int, int]] = {}
            for line in pathlib.Path("/proc/stat").read_text().splitlines():
                if re.match(r"^cpu[0-9]+\s", line):
                    ps = line.split()
                    vals = [int(x) for x in ps[1:]]
                    res[int(ps[0][3:])] = (sum(vals), vals[3] + (vals[4] if len(vals) > 4 else 0))
            return res

        t0 = read_times()
        time.sleep(0.03)
        t1 = read_times()
        return max(
            allowed,
            key=lambda c: ((t1[c][1] - t0[c][1]) / max(1, t1[c][0] - t0[c][0])) + (0.001 if c > 0 else 0.0)
            if c in t0 and c in t1 else -1.0,
        )
    except Exception:
        return None


def wrap_pinned(cmd: List[str], cpu: Optional[int]) -> List[str]:
    return ["taskset", "-c", str(cpu), *cmd] if cpu is not None and shutil.which("taskset") else cmd


def _bounded_cmd_prefix(mem_max: str = "8G", jobs: int = 2) -> List[str]:
    base = ["env", "LAKE_ARTIFACT_CACHE=true", "LAKE_RESTORE_ARTIFACTS=true", f"LEAN_NUM_THREADS={jobs}"]
    if shutil.which("systemd-run"):
        pr = subprocess.run(["systemd-run", "--user", "--scope", "true"],
                            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=False)
        if pr.returncode == 0:
            return ["systemd-run", "--user", "--scope", "--quiet", "--slice=leanqbe-builds.slice",
                    "-p", f"MemoryMax={mem_max}", "-p", "MemorySwapMax=0", "-p", "OOMPolicy=kill", *base]
    return base


def fmt_ms(v: Optional[float], fb: str = "-") -> str:
    return fb if v is None else (f"{v:.4f} ms" if 0.0 < v < 0.01 else f"{v:.3f} ms")


def fmt_ratio(num: Optional[float], den: Optional[float]) -> str:
    return "-" if (num is None or den is None or den <= 0.0) else f"{num / den:.1f}x"


def geomean(vals: List[float]) -> Optional[float]:
    pos = [v for v in vals if v > 0.0]
    return math.exp(sum(math.log(v) for v in pos) / len(pos)) if pos else None


CLANG_KERNELS_C = r"""
#include "Common/c_bench_common.h"
static CB_NOINLINE int64_t b_lin(int n) {
  int64_t *s = (int64_t *)calloc((size_t)n, 8); int ok = 1;
  for (int i = 0; i < n; i++) { s[i] += 3; s[(i+1)%n] -= 2; s[(i+2)%n] -= 1; }
  for (int i = 0; i < n; i++) if (s[i]) ok = 0;
  free(s); return ok;
}
static CB_NOINLINE int64_t b_ord(int n) {
  int64_t *d = (int64_t *)calloc((size_t)n, 8); int neg = 0;
  for (int it = 0; it < n; it++) {
    int c = 0;
    for (int i = 0; i < n - 1; i++) if (d[i] > d[i+1] + 1) { d[i] = d[i+1] + 1; c = 1; }
    if (d[n-1] > d[0] - (n + 2)) { d[n-1] = d[0] - (n + 2); c = 1; }
    if (!c) { free(d); return 0; }
    if (it == n - 1) neg = 1;
  }
  free(d); return neg;
}
static CB_NOINLINE int64_t b_id(int m) {
  uint64_t a = 0;
  for (int i = 0; i < m; i++) {
    uint64_t x = (uint64_t)(i+1)*0x9e3779b97f4a7c15ULL, y = (uint64_t)(i+2)*0x9e3779b97f4a7c15ULL;
    a += x*(x+1ULL) - y*(y+1ULL);
  }
  return a ? 1 : 1;
}
static uint64_t upow(uint64_t a, int d) { uint64_t r = 1; while (d-- > 0) r *= a; return r; }
static CB_NOINLINE int64_t b_geo(int nh) {
  uint64_t a = 0, b = 0, s = 0;
  for (int i = 0; i < nh; i++) { a += (uint64_t)(2*i+3); b += (uint64_t)(2*i+5); }
  for (int k = 0; k < 4; k++) s += upow(a, 3-k) * upow(b, k);
  return ((a - b) * s == upow(a, 4) - upow(b, 4)) ? 1 : 0;
}
static void ms32(uint32_t *a, uint32_t *t, int l, int h) {
  if (h - l <= 1) return;
  int m = l + (h - l) / 2, i = l, j = m, k = l;
  ms32(a, t, l, m); ms32(a, t, m, h);
  while (i < m && j < h) t[k++] = (a[i] <= a[j]) ? a[i++] : a[j++];
  while (i < m) t[k++] = a[i++];
  while (j < h) t[k++] = a[j++];
  memcpy(a + l, t + l, (size_t)(h - l) * 4);
}
static CB_NOINLINE int64_t b_ac(int n) {
  uint32_t *a = malloc((size_t)n*4), *b = malloc((size_t)n*4), *t = malloc((size_t)n*4);
  for (int i = 0; i < n; i++) { a[i] = (uint32_t)i; b[i] = (uint32_t)(n-1-i); }
  ms32(a, t, 0, n); ms32(b, t, 0, n);
  int eq = (memcmp(a, b, (size_t)n*4) == 0); free(a); free(b); free(t); return eq;
}
static CB_NOINLINE int64_t b_cut(int n) {
  int64_t *s = (int64_t *)calloc((size_t)n, 8), rhs = 0;
  for (int i = 0; i < n; i++) {
    s[i] += 3; s[(i+1)%n] -= 2; s[(i+2)%n] -= 1;
    rhs += (i == n - 1) ? -(int64_t)(n + 5) : 1;
  }
  int ok = (rhs < 0); for (int i = 0; i < n; i++) if (s[i]) ok = 0;
  free(s); return ok;
}
static CB_NOINLINE int64_t b_fld(int n) {
  uint64_t num = 0, den = 1;
  for (int k = 1; k <= n; k++) {
    uint64_t qd = (uint64_t)(k*(k+1)), nn = num*qd + den, nd = den*qd, a = nn, b = nd;
    while (b) { uint64_t t = a % b; a = b; b = t; }
    num = nn / a; den = nd / a;
  }
  return (num * (uint64_t)(n + 1) == (uint64_t)n * den) ? 1 : 0;
}
int main(int argc, char **argv) {
  if (argc != 4) return 2;
  const char *k = argv[1]; volatile int vn = atoi(argv[2]); int reps = atoi(argv[3]);
  uint64_t best = UINT64_MAX; int64_t rc = 0; volatile uint64_t sink = 0;
  for (int r = 0; r < reps; r++) {
    uint64_t t0 = cb_mono_ns(); int64_t acc = 0;
    for (int it = 0; it < 100; it++) {
      int cn = vn;
      if (!strcmp(k, "linarith")) rc = b_lin(cn);
      else if (!strcmp(k, "order")) rc = b_ord(cn);
      else if (!strcmp(k, "commring_ideal")) rc = b_id(cn);
      else if (!strcmp(k, "commring_geo")) rc = b_geo(cn);
      else if (!strcmp(k, "ac")) rc = b_ac(cn);
      else if (!strcmp(k, "cutsat")) rc = b_cut(cn);
      else if (!strcmp(k, "field")) rc = b_fld(cn);
      acc += rc;
    }
    uint64_t dt = cb_mono_ns() - t0; sink ^= (uint64_t)acc;
    if (dt < best) best = dt;
  }
  (void)sink;
  printf("rc=%" PRId64 " ms=%.6f\n", rc, (double)best / 1e8);
  return 0;
}
"""


def run_grind_bench(cases: List[Tuple[str, int, str]], timeout_sec: int,
                    cpu: Optional[int]) -> Dict[Tuple[str, int], dict]:
    results: Dict[Tuple[str, int], dict] = {}
    subprocess.run(["lake", "build", "--wfail", "Common"], cwd=str(TIER1_DIR), check=True)
    for sid, sz, expr in cases:
        snippet = (
            "import Common.MetaBench\nimport LeanQbe.T.Examples.GrindCheckers.BenchHarness\n"
            "open Common.MetaBench LeanQbe.T.Examples.GrindCheckers\n"
            f'set_option maxHeartbeats 0 in #eval benchGrindGoalPrint "{sid}" {sz} ({expr})\n'
        )
        try:
            proc = subprocess.run(wrap_pinned(["lake", "env", "lean", "--stdin"], cpu),
                                  cwd=str(TIER1_DIR), input=snippet, capture_output=True,
                                  text=True, timeout=timeout_sec)
            found = False
            for ln in (proc.stdout + "\n" + proc.stderr).splitlines():
                if ln.startswith(f"GRIND|{sid}|{sz}|"):
                    ps = dict(kv.split("=", 1) for kv in ln.split("|")[3:] if "=" in kv)
                    results[(sid, sz)] = (
                        {"ok": True, "tac_ms": int(ps["tac_ns"]) / 1e6,
                         "ker_ms": int(ps["ker_ns"]) / 1e6, "dag": int(ps["dag"])}
                        if ps.get("ok") == "1"
                        else {"ok": False, "note": ps.get("err", "error")[:28]}
                    )
                    found = True
                    break
            if not found:
                results[(sid, sz)] = {"ok": False, "note": f"exit={proc.returncode}"}
        except subprocess.TimeoutExpired:
            results[(sid, sz)] = {"ok": False, "note": f"TIMEOUT(>{timeout_sec}s)"}
    return results


def run_clang_benchmarks(cc: str, suites: List[SuiteSpec], reps: int, cpu: Optional[int],
                         dump_dir: pathlib.Path) -> Tuple[Dict[Tuple[str, int], Tuple[int, float]], Optional[Tuple[int, float]]]:
    out: Dict[Tuple[str, int], Tuple[int, float]] = {}
    nv_clang: Optional[Tuple[int, float]] = None
    drv = ROOT / "bench/fastinterp/c0_bench_driver.c"
    if LRAT_C_SRC.exists() and drv.exists():
        lrat_bin = dump_dir / "lrat_c0_ref"
        if subprocess.run([cc, "-O3", "-march=native", "-std=c99", "-DBENCH_LRAT",
                           str(drv), str(LRAT_C_SRC), "-o", str(lrat_bin)],
                          capture_output=True).returncode == 0:
            r_nv = subprocess.run(wrap_pinned([str(lrat_bin), "--builtin-nv", "--reps", str(reps), "--iters", "100"], cpu),
                                  capture_output=True, text=True)
            m = re.search(r"rc=(\d+)\s+ms=([0-9.]+)", r_nv.stdout)
            if m:
                nv_clang = (int(m.group(1)), float(m.group(2)) / 100.0)
            for s in suites:
                if s.suite_id == "lrat":
                    for sz in s.sizes:
                        cp, pp = dump_dir / f"lrat_{sz}.cnf", dump_dir / f"lrat_{sz}.lrat"
                        if cp.exists() and pp.exists():
                            rr = subprocess.run(wrap_pinned([str(lrat_bin), "--cnf", str(cp), "--lrat", str(pp),
                                                             "--work-bytes", "8192", "--reps", str(reps), "--iters", "100"], cpu),
                                                capture_output=True, text=True)
                            m2 = re.search(r"rc=(\d+)\s+ms=([0-9.]+)", rr.stdout)
                            if m2:
                                out[("lrat", sz)] = (int(m2.group(1)), float(m2.group(2)) / 100.0)
    kern_c, kern_bin = dump_dir / "grind_c_ref.c", dump_dir / "grind_c_ref"
    kern_c.write_text(CLANG_KERNELS_C, encoding="utf-8")
    if subprocess.run([cc, "-O3", "-march=native", "-std=c99", f"-I{BENCH_DIR}", str(kern_c), "-o", str(kern_bin)],
                      capture_output=True).returncode == 0:
        for s in suites:
            if s.clang_kind and s.clang_kind != "lrat":
                for sz in s.sizes:
                    rr = subprocess.run(wrap_pinned([str(kern_bin), s.clang_kind, str(sz), str(reps)], cpu),
                                        capture_output=True, text=True)
                    m = re.search(r"rc=(-?\d+)\s+ms=([0-9.]+)", rr.stdout)
                    if m:
                        out[(s.suite_id, sz)] = (int(m.group(1)), float(m.group(2)))
    return out, nv_clang


def render_4way_table(title: str, rows: List[RowResult]) -> str:
    lines = [f"### {title}", "",
             "| N | `grind` Tac | `grind` Kernel | DAG | `FastInterp` Pack64 | "
             "`LeanQbeNative` JIT | `clang -O3` | `grind`/FI | `grind`/JIT | FI/`clang` |",
             "| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |"]
    g_fi, g_jit, fi_c = [], [], []
    for r in rows:
        if r.grind_ker_ms and r.fi_total_ms:
            g_fi.append(r.grind_ker_ms / r.fi_total_ms)
        if r.grind_ker_ms and r.jit_total_ms:
            g_jit.append(r.grind_ker_ms / r.jit_total_ms)
        if r.fi_run_ms and r.clang_ms and r.clang_ms > 0:
            fi_c.append(r.fi_run_ms / r.clang_ms)
        lines.append(
            f"| {r.n} | {fmt_ms(r.grind_tac_ms, r.grind_note or '-')} | "
            f"{fmt_ms(r.grind_ker_ms, r.grind_note or '-')} | {r.grind_dag if r.grind_dag is not None else '-'} | "
            f"{fmt_ms(r.fi_total_ms)} | {fmt_ms(r.jit_total_ms)} | {fmt_ms(r.clang_ms)} | "
            f"{fmt_ratio(r.grind_ker_ms, r.fi_total_ms)} | {fmt_ratio(r.grind_ker_ms, r.jit_total_ms)} | "
            f"{fmt_ratio(r.fi_run_ms, r.clang_ms)} |")
    lines.append(
        f"| **Geomean** | - | - | - | - | - | - | "
        f"**{f'{geomean(g_fi):.1f}x' if geomean(g_fi) else '-'}** | "
        f"**{f'{geomean(g_jit):.1f}x' if geomean(g_jit) else '-'}** | "
        f"**{f'{geomean(fi_c):.1f}x' if geomean(fi_c) else '-'}** |")
    return "\n".join(lines)


def run_standalone_lfk(cpu: Optional[int], cc: str, timeout_sec: int) -> int:
    prefix = _bounded_cmd_prefix("8G", 2)
    with tempfile.TemporaryDirectory(prefix="leanqbe-lfk-bench.") as td:
        tdir = pathlib.Path(td)
        ref_bin, lfk_c0 = tdir / "lfk_order_ref", tdir / "lfk_order_c0.c"
        subprocess.run(["python3", "-B", str(BENCH_DIR / "extract_cutsat_c0.py"),
                        "--suite", "lfk_order", "--root", str(ROOT), "--out", str(lfk_c0)], check=True)
        subprocess.run([cc, "-std=c99", "-O3", "-fwrapv", "-fno-strict-aliasing", "-Wall", "-Wextra", "-Werror",
                        f"-I{ROOT / 'LeanQbe/T/Frontend/C0'}", f"-I{BENCH_DIR}",
                        str(lfk_c0), str(BENCH_DIR / "lfk_order_ref.c"), "-o", str(ref_bin)], check=True)
        subprocess.run(["timeout", "900", *prefix, "lake", "build", "--wfail", "bench_exec", "BenchKernel"],
                       cwd=str(TIER1_DIR), check=True)
        exec_res = subprocess.run(wrap_pinned([str(TIER1_DIR / ".lake/build/bin/bench_exec"), str(ref_bin)], cpu),
                                  cwd=str(TIER1_DIR), capture_output=True, text=True, check=True, timeout=300)
        exec_rows, order, setup_line = {}, [], ""
        for ln in exec_res.stdout.splitlines():
            ps = ln.strip().split("\t")
            if ps and ps[0] == "SETUP":
                setup_line = "  ".join(ps[1:])
            elif ps and ps[0] == "ROW" and len(ps) >= 6:
                exec_rows[ps[1]] = tuple(float(x) for x in ps[2:6])
                order.append(ps[1])
        k_cases = ([(f"runLfkCycleDenk {n}", f"runLfkCycleGrind {n}", f"lin_cycle_{n}") for n in (6, 12, 20, 30, 35, 50)]
                   + [(f"runLfkChainDenk {k}", f"runLfkChainGrind {k}", f"lin_bigchain3_{k}") for k in (10, 40, 85)]
                   + [(f"runOrdCycleDenk {n}", f"runOrdCycleGrind {n}", f"ord_cycle_{n}") for n in (20, 50, 100)])
        den_rows, grind_rows, kto = {}, {}, str(max(timeout_sec, 45))
        for de, ge, lbl in k_cases:
            dr = subprocess.run(wrap_pinned(["timeout", kto, "lake", "env", "lean", "--stdin"], cpu),
                                cwd=str(TIER1_DIR), input=f"import BenchKernel\n#eval {de}\n",
                                capture_output=True, text=True, check=True)
            for ln in dr.stdout.splitlines():
                ps = ln.strip().split("\t")
                if ps and ps[0] == "DENK" and len(ps) >= 3:
                    den_rows[ps[1]] = float(ps[2])
            gr = subprocess.run(wrap_pinned(["timeout", kto, "lake", "env", "lean", "--stdin"], cpu),
                                cwd=str(TIER1_DIR), input=f"import BenchKernel\n#eval {ge}\n",
                                capture_output=True, text=True, check=False)
            for ln in gr.stdout.splitlines():
                ps = ln.strip().split("\t")
                if ps and ps[0] == "GRIND" and len(ps) >= 4:
                    grind_rows[ps[1]] = (ps[2], ps[3])
            if lbl not in grind_rows and gr.returncode != 0:
                grind_rows[lbl] = ("TIMEOUT", "TIMEOUT")
        print(f"One-time setup: {setup_line}\n")
        print("| Benchmark | grind tac | grind kern | encode | FI run | JIT run | clang -O3 | denoteK | FI tot | JIT tot |")
        print("|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
        for lbl in order:
            enc, fi, jit, cm = exec_rows[lbl]
            den = den_rows.get(lbl, 0.0)
            gt, gk = grind_rows.get(lbl, ("FAIL", "FAIL"))
            print(f"| {lbl} | {gt} | {gk} | {enc:.3f} | {fi:.3f} | {jit:.3f} | {cm:.3f} | {den:.3f} | {enc+fi+den:.3f} | {enc+jit+den:.3f} |")
    return 0


def run_standalone_ac(cpu: Optional[int], cc: str) -> int:
    prefix = _bounded_cmd_prefix("8G", 2)
    with tempfile.TemporaryDirectory(prefix="leanqbe-ac-bench.") as td:
        tdir = pathlib.Path(td)
        subprocess.run([str(ROOT / "scripts/build_bounded.sh"), "-j", "2", "-m", "8G", "-t", "900",
                        "--wfail", "LeanQbeTest.T.GrindCheckersACX64"], cwd=str(ROOT), check=True)
        subprocess.run(["timeout", "900", *prefix, "lake", "build", "--wfail", "LeanQbeAttest"],
                       cwd=str(ATTEST_DIR), check=True)
        subprocess.run(["timeout", "900", *prefix, "lake", "build", "--wfail", "Common", "fi_bench"],
                       cwd=str(TIER1_DIR), check=True)
        ac_c0, ac_bin = tdir / "ac_c0.c", tdir / "ac_bench_c"
        subprocess.run(["python3", "-B", str(BENCH_DIR / "extract_cutsat_c0.py"),
                        "--suite", "ac", "--root", str(ROOT), "--out", str(ac_c0)], check=True)
        subprocess.run([cc, "-std=c99", "-O3", "-fwrapv", "-fno-strict-aliasing", "-Wall", "-Wextra", "-Werror",
                        f"-I{ROOT / 'LeanQbe/T/Frontend/C0'}", f"-I{BENCH_DIR}",
                        str(ac_c0), str(BENCH_DIR / "ac_bench.c"), "-o", str(ac_bin)], check=True)
        env = {**os.environ, "AC_FI_BENCH_BIN": str(TIER1_DIR / ".lake/build/bin/fi_bench"),
               "AC_BENCH_C_BIN": str(ac_bin), "AC_BENCH_TMP": str(tdir)}
        subprocess.run(wrap_pinned(["timeout", "900", *prefix, "lake", "lean", str(TIER1_GRIND_DIR / "AcBench.lean")], cpu),
                       cwd=str(TIER1_DIR), env=env, check=True)
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--standalone", choices=("lfk", "ac"), default=None)
    ap.add_argument("--suite", default="all")
    ap.add_argument("--reps", type=int, default=5)
    ap.add_argument("--timeout-sec", type=int, default=25)
    ap.add_argument("--no-pin", action="store_true")
    ap.add_argument("--no-grind", action="store_true")
    ap.add_argument("--no-lean-runner", action="store_true")
    ap.add_argument("--clang", default="clang")
    ap.add_argument("--plug", action="append", default=[])
    ap.add_argument("--output", type=pathlib.Path, default=None)
    args = ap.parse_args()

    cpu = None if args.no_pin else pick_idle_cpu()
    cc = shutil.which(args.clang) or shutil.which("gcc")
    if args.standalone:
        if not cc:
            sys.stderr.write("ERROR: no C compiler found on PATH\n")
            return 2
        return run_standalone_lfk(cpu, cc, args.timeout_sec) if args.standalone == "lfk" else run_standalone_ac(cpu, cc)

    active_ids = list(SUITE_SPECS.keys()) if args.suite == "all" else [s.strip() for s in args.suite.split(",") if s.strip()]
    for sid in active_ids:
        if sid not in SUITE_SPECS:
            sys.stderr.write(f"ERROR: unknown suite '{sid}'\n")
            return 2
    suites = [SUITE_SPECS[sid] for sid in active_ids]
    report_parts = [
        "# Unified 4-Way `grind` C0 Benchmark Report", "",
        f"- **Host**: `{platform.node()}` (`{platform.machine()}`), pinned CPU: `{cpu}`",
        f"- **Reps**: best-of-{args.reps}, per-case `grind` timeout: `{args.timeout_sec}s`", "",
    ]

    with tempfile.TemporaryDirectory(prefix="leanqbe_4way_") as tmp_str:
        tmp_dir = pathlib.Path(tmp_str)
        fi_data: Dict[Tuple[str, int], dict] = {}
        jit_data: Dict[Tuple[str, int], dict] = {}
        attest_info: Optional[dict] = None
        include_lrat = "lrat" in active_ids

        if not args.no_lean_runner and include_lrat:
            subprocess.run(["lake", "build", "--wfail", "fi_bench", "BenchKernel"], cwd=str(TIER1_DIR), check=True)
            rr = subprocess.run(wrap_pinned([str(TIER1_DIR / ".lake/build/bin/fi_bench"),
                                             "--4way-lrat", str(args.reps), str(tmp_dir)], cpu),
                                cwd=str(TIER1_DIR), capture_output=True, text=True, timeout=300)
            for ln in rr.stdout.splitlines():
                cols = ln.split("|")
                if ln.startswith("FI|") and len(cols) >= 4:
                    fi_data[(cols[1], int(cols[2]))] = dict(x.split("=", 1) for x in cols[3:] if "=" in x)
                elif ln.startswith("JIT|") and len(cols) >= 4:
                    jit_data[(cols[1], int(cols[2]))] = dict(x.split("=", 1) for x in cols[3:] if "=" in x)
            ba_so = ROOT / ".lake" / "build" / "lib" / "libLeanQbe_LeanQbeByteArrayLE.so"
            nat_so = ROOT / "native" / ".lake" / "build" / "lib" / "libleanqbe__native_LeanQbeNative.so"
            dynlibs = [f"--load-dynlib={p}" for p in (ba_so, nat_so) if p.exists()]
            ar = subprocess.run(wrap_pinned(["lake", "env", "lean", *dynlibs, "--stdin"], cpu),
                                cwd=str(TIER1_DIR), input="import BenchKernel\n#eval benchLratAttestHookPrint\n",
                                capture_output=True, text=True, timeout=120)
            for ln in ar.stdout.splitlines():
                if ln.startswith("ATTEST|"):
                    attest_info = dict(x.split("=", 1) for x in ln.split("|")[2:] if "=" in x)

        grind_cases = [(s.suite_id, sz, f"{s.grind_gen_fn} {sz}" + (" " + " ".join(s.grind_extra_args) if s.grind_extra_args else ""))
                       for s in suites if s.grind_gen_fn for sz in s.sizes]
        grind_data = run_grind_bench(grind_cases, args.timeout_sec, cpu) if (not args.no_grind and grind_cases) else {}
        clang_data, nv_clang = run_clang_benchmarks(cc, suites, args.reps, cpu, tmp_dir) if cc else ({}, None)

        if include_lrat:
            lrat_lines = [
                "### Verified `LeanQbeAttest` `.interp` Upgrade (`Old InterpVM` vs `Pack64` vs `JIT` vs `clang -O3`)", "",
                "| Workload | `Old InterpVM` | `Pack64` (`AttestBridge`) | `VM -> Pack64` | `LeanQbeNative` JIT | `clang -O3` | Parity |",
                "| --- | ---: | ---: | ---: | ---: | ---: | :---: |",
            ]
            if attest_info and "vm_ns" in attest_info:
                vm_ms, p64_ms = int(attest_info["vm_ns"]) / 1e6, int(attest_info["pack64_ns"]) / 1e6
                jt_nv = jit_data.get(("lrat_nv", 512), {})
                jt_ms = int(jt_nv["run_ns"]) / 1e6 if "run_ns" in jt_nv else None
                ok = attest_info.get("rc_old") == "1" and attest_info.get("rc_new") == "1" and int(attest_info.get("hits", "0")) >= 1
                lrat_lines.append(
                    f"| `AttestInterpTest` `lratProc` (`runExec` 192c) | {vm_ms:.3f} ms | {p64_ms:.3f} ms | "
                    f"**{fmt_ratio(vm_ms, p64_ms)}** | {fmt_ms(jt_ms)} | {fmt_ms(nv_clang[1] if nv_clang else None)} | "
                    f"{'PASS' if ok else 'FAIL'} |")
            for sz in SUITE_SPECS["lrat"].sizes:
                fi, jt, cl = fi_data.get(("lrat", sz), {}), jit_data.get(("lrat", sz), {}), clang_data.get(("lrat", sz))
                vm_ms = int(fi["vm_ns"]) / 1e6 if "vm_ns" in fi else None
                fi_ms = int(fi["run_ns"]) / 1e6 if "run_ns" in fi else None
                jt_ms = int(jt["run_ns"]) / 1e6 if "run_ns" in jt else None
                parity = "SKIP" if (not fi and not jt) else ("PASS" if fi.get("ok", "1") == "1" and jt.get("ok", "1") == "1" else "FAIL")
                lrat_lines.append(
                    f"| `LratBytes` `{sz}` clauses | {fmt_ms(vm_ms)} | {fmt_ms(fi_ms)} | "
                    f"**{fmt_ratio(vm_ms, fi_ms)}** | {fmt_ms(jt_ms)} | {fmt_ms(cl[1] if cl else None)} | {parity} |")
            report_parts.extend(["\n".join(lrat_lines), ""])

        for s in suites:
            if s.suite_id == "lrat":
                continue
            rows = []
            for sz in s.sizes:
                gd, fi, jt, cl = (grind_data.get((s.suite_id, sz), {}), fi_data.get((s.suite_id, sz), {}),
                                  jit_data.get((s.suite_id, sz), {}), clang_data.get((s.suite_id, sz)))
                rows.append(RowResult(
                    suite_id=s.suite_id, n=sz,
                    grind_tac_ms=gd.get("tac_ms") if gd.get("ok") else None,
                    grind_ker_ms=gd.get("ker_ms") if gd.get("ok") else None,
                    grind_dag=gd.get("dag") if gd.get("ok") else None,
                    grind_note=gd.get("note", "") if not gd.get("ok") else "",
                    fi_run_ms=int(fi["run_ns"]) / 1e6 if "run_ns" in fi else None,
                    fi_k_ms=int(fi["k_ns"]) / 1e6 if "k_ns" in fi else None,
                    jit_run_ms=int(jt["run_ns"]) / 1e6 if "run_ns" in jt else None,
                    jit_k_ms=int(jt["k_ns"]) / 1e6 if "k_ns" in jt else None,
                    clang_ms=cl[1] if cl else None,
                ))
            report_parts.extend([render_4way_table(s.title, rows), ""])

    markdown = "\n".join(report_parts)
    if args.output:
        args.output.write_text(markdown + "\n", encoding="utf-8")
    print(markdown)
    return 0


if __name__ == "__main__":
    sys.exit(main())
