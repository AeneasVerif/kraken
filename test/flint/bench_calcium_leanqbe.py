#!/usr/bin/env python3
"""Side-by-side native x86-64 benchmark: LeanQbe-compiled Calcium vs GCC -O3.

Assumes `LeanQbe.T.Examples.Flint.Src.{CalciumModule,CaCert}`, `LeanQbe.T.Amd64.{Isa,
PrintATTAlign}`, `LeanQbe.T.MainInline`, and `LeanQbe.T.Driver` are already built (never invokes
`lake build`). Emits x86-64 AT&T assembly for all 503 functions (`flintCalciumModule.fns ++
flintCaCert_fns`) via `lake env lean --run`, links with the exact same `HARNESS_C` from
`test_calcium_examples.py`, compares against `gcc -O3` on all 8 official Calcium documentation
examples + all 16 live `CaCert` checks + 8 tampered rejections, and prints a side-by-side latency
table (`gcc -O3` ms vs `LeanQbe x86-64` ms vs ratio).

Usage:
  python3 test/flint/bench_calcium_leanqbe.py [--runs 3] [--save-asm PATH] [--no-inline]
"""

from __future__ import annotations

import argparse
import re
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import test_calcium_examples as tce  # noqa: E402

ROOT = tce.ROOT
FLINT_SRC = tce.FLINT_SRC
BIGNUM_SRC = tce.BIGNUM_SRC
LCNF_BN = tce.LCNF_BN
C0_H = tce.C0_H

EMIT_LEAN_TMPL = r"""import LeanQbe.T.MainInline
import LeanQbe.T.Driver
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Amd64.PrintATTAlign
import LeanQbe.T.Examples.Flint.Src.CalciumModule
import LeanQbe.T.Examples.Flint.Src.CaCert

set_option autoImplicit false

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Flint.Src.CalciumModule
open LeanQbe.T.Examples.Flint.Src.CaCert

def main (args : List String) : IO Unit := do
  let [outPath, mode] := args
    | throw (IO.userError "usage: emit_calcium_x64.lean <out.s> <inline|no-inline>")
  let fullMod : Module := ⟨flintCalciumModule.fns ++ flintCaCert_fns, [], []⟩
  let fns :=
    if mode == "no-inline" then fullMod.fns
    else (fullMod.optInlinePolicy InlinePolicy.generic).fns
  let t0 ← IO.monoMsNow
  let dirs ← match Driver.compileFnsWith {} x64Isa x64LegalTarget fns with
    | .ok d => pure d
    | .error e => throw (IO.userError s!"compileFns x86_64/Calcium: {e}")
  let asm := Driver.emitAsm (fun c => toATTAligned c ++ "\n") fns dirs
  IO.FS.writeFile outPath asm
  IO.println s!"emitted x86_64/Calcium+CaCert ({fns.length} fns) in {(← IO.monoMsNow) - t0} ms"
"""

SUMMARY_ROW_RE = re.compile(r"^\s+(.+?)\s+:\s+([0-9]+(?:\.[0-9]+)?)\s+ms\s*$")


def parse_summary_table(stdout: str) -> list[tuple[str, float]]:
    rows: list[tuple[str, float]] = []
    in_table = False
    for line in stdout.splitlines():
        if line.strip() == "=== Summary Table ===":
            in_table = True
            continue
        if in_table:
            m = SUMMARY_ROW_RE.match(line)
            if m:
                rows.append((m.group(1).strip(), float(m.group(2))))
            elif rows:
                break
    if not rows:
        raise RuntimeError(f"Could not parse summary table from output:\n{stdout}")
    return rows


def verify_run_output(label: str, stdout: str) -> list[tuple[str, float]]:
    if "ALL 8 CALCIUM EXAMPLES + LIVE CACERT CERTIFICATION PASSED!" not in stdout:
        raise AssertionError(f"{label}: missing PASS sentinel!\n{stdout}")
    if "CaCert live checks: 16 PASS, 8 tampered REJECT" not in stdout:
        raise AssertionError(f"{label}: missing CaCert live-check summary!\n{stdout}")
    tce.verify_balls(stdout)
    return parse_summary_table(stdout)


def write_headers_and_harness(td: Path) -> Path:
    headers = [
        ("c0_std_bignum.h", BIGNUM_SRC / "BigInt.lean", 'c0_header! "c0_std_bignum.h" '),
        ("flint_types.h", FLINT_SRC / "Header.lean", 'c0_header! "flint_types.h" '),
        ("flint_poly_types.h", FLINT_SRC / "PolyHeader.lean",
         'c0_header! "flint_poly_types.h" '),
        ("flint_arb_types.h", FLINT_SRC / "ArbHeader.lean",
         'c0_header! "flint_arb_types.h" '),
        ("flint_qqbar_types.h", FLINT_SRC / "QqbarHeader.lean",
         'c0_header! "flint_qqbar_types.h" '),
        ("flint_ca_types.h", FLINT_SRC / "CaHeader.lean", 'c0_header! "flint_ca_types.h" '),
    ]
    for hname, path, marker in headers:
        (td / hname).write_text(tce.extract_c0_str(path, marker), encoding="utf-8")

    hf = td / "harness.c"
    hf.write_text(tce.HARNESS_C, encoding="utf-8")
    h_obj = td / "harness.o"
    subprocess.run(
        [
            "gcc", "-std=c11", "-O3", "-fno-pie",
            "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-Wno-unused-but-set-variable",
            f"-I{C0_H}", f"-I{td}", "-c", str(hf), "-o", str(h_obj),
        ],
        check=True,
    )
    return h_obj


def build_gcc_o3_binary(td: Path, harness_obj: Path) -> Path:
    bn_c = td / "bignum.c"
    bn_c.write_text(
        '#include "c0.h"\n#include "c0_std_bignum.h"\n'
        + tce.extract_bn_prims(LCNF_BN) + "\n"
        + tce.extract_c0_str(BIGNUM_SRC / "BigInt.lean", "bi_c0! biLimbOps ") + "\n"
        + tce.extract_c0_str(BIGNUM_SRC / "BigInt.lean", "bi_c0! biCore ").replace(
            '#include "c0_std_bignum.h"', ""
        ) + "\n"
        + tce.extract_c0_str(BIGNUM_SRC / "BigRat.lean", "br_c0! brCore ").replace(
            '#include "c0_std_bignum.h"', ""
        ) + "\n",
        encoding="utf-8",
    )
    strict_flags = [
        "-std=c11", "-O3", "-fno-pie",
        "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-Wno-unused-but-set-variable",
        f"-I{C0_H}", f"-I{td}",
    ]
    flint_units = [
        ("Mag", "flint_c0! flintMag "),
        ("Arf", "flint_c0! flintArf "),
        ("Arb", "flint_c0! flintArb "),
        ("Acb", "flint_c0! flintAcb "),
        ("FmpzPoly", "flint_c0! flintFmpzPoly "),
        ("FmpqPoly", "flint_c0! flintFmpqPoly "),
        ("FmpqMat", "flint_c0! flintFmpqMat "),
        ("FmpzMpoly", "flint_c0! flintFmpzMpoly "),
        ("Qqbar", "flint_c0! flintQqbar "),
        ("QqbarRoots", "flint_c0! flintQqbarRoots "),
        ("CaField", "flint_c0! flintCaField "),
        ("Ca", "flint_c0! flintCa "),
        ("CaPoly", "flint_c0! flintCaPoly "),
        ("CaMat", "flint_c0! flintCaMat "),
        ("CaCert", "flint_c0! flintCaCert "),
    ]
    objs: list[str] = []
    for unit, marker in flint_units:
        cf = td / f"{unit}.c"
        obj = td / f"{unit}.o"
        cf.write_text(
            '#include "c0.h"\n' + tce.extract_c0_str(FLINT_SRC / f"{unit}.lean", marker) + "\n",
            encoding="utf-8",
        )
        extra = ["-Wno-unused-parameter"] if unit == "CaCert" else []
        subprocess.run(["gcc", *strict_flags, *extra, "-c", str(cf), "-o", str(obj)], check=True)
        objs.append(str(obj))

    bn_obj = td / "bignum.o"
    subprocess.run(
        ["gcc", "-std=c11", "-O3", "-fno-pie", f"-I{C0_H}", f"-I{td}",
         "-c", str(bn_c), "-o", str(bn_obj)],
        check=True,
    )
    objs.append(str(bn_obj))
    objs.append(str(harness_obj))

    exe = td / "calcium_gcc_o3"
    subprocess.run(["gcc", "-no-pie", *objs, "-o", str(exe)], check=True)
    return exe


def build_leanqbe_x64_binary(
    td: Path, harness_obj: Path, no_inline: bool, save_asm: Path | None
) -> tuple[Path, float, int]:
    emit_lean = td / "emit_calcium_x64.lean"
    emit_lean.write_text(EMIT_LEAN_TMPL, encoding="utf-8")
    asm_path = save_asm if save_asm is not None else (td / "calcium_qbe.s")
    mode = "no-inline" if no_inline else "inline"

    t0 = time.monotonic()
    res = subprocess.run(
        ["lake", "env", "lean", "--run", str(emit_lean), str(asm_path), mode],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    emit_ms = (time.monotonic() - t0) * 1000.0
    if res.returncode != 0:
        sys.stderr.write(res.stdout)
        sys.stderr.write(res.stderr)
        raise RuntimeError(f"LeanQbe x86-64 emission failed (rc={res.returncode})")
    if res.stdout.strip():
        print(f"[LeanQbe emit] {res.stdout.strip()}")

    asm_bytes = asm_path.stat().st_size
    qbe_obj = td / "calcium_qbe.o"
    subprocess.run(["gcc", "-c", str(asm_path), "-o", str(qbe_obj)], check=True)
    exe = td / "calcium_leanqbe_x64"
    subprocess.run(["gcc", "-no-pie", str(qbe_obj), str(harness_obj), "-o", str(exe)], check=True)
    return exe, emit_ms, asm_bytes


def run_benchmark(label: str, exe: Path, runs: int) -> list[tuple[str, float]]:
    all_runs: list[list[tuple[str, float]]] = []
    for _ in range(runs):
        res = subprocess.run([str(exe)], capture_output=True, text=True)
        if res.returncode != 0:
            sys.stderr.write(res.stdout)
            sys.stderr.write(res.stderr)
            raise RuntimeError(f"{label} exited with code {res.returncode}")
        all_runs.append(verify_run_output(label, res.stdout))
    names = [nm for nm, _ in all_runs[0]]
    medians: list[tuple[str, float]] = []
    for idx, nm in enumerate(names):
        vals = [run[idx][1] for run in all_runs]
        medians.append((nm, statistics.median(vals)))
    return medians


def main() -> int:
    ap = argparse.ArgumentParser(description="Benchmark LeanQbe x86-64 vs GCC -O3 on Calcium.")
    ap.add_argument("--runs", type=int, default=3, help="Number of timed runs (median reported)")
    ap.add_argument("--no-inline", action="store_true", help="Skip InlinePolicy.generic")
    ap.add_argument("--save-asm", type=Path, default=None, help="Copy emitted .s to PATH")
    args = ap.parse_args()

    if args.runs < 1:
        raise ValueError("--runs must be >= 1")

    with tempfile.TemporaryDirectory(prefix="flint_ca_bench_") as tmp:
        td = Path(tmp)
        harness_obj = write_headers_and_harness(td)
        gcc_exe = build_gcc_o3_binary(td, harness_obj)
        qbe_exe, emit_ms, asm_bytes = build_leanqbe_x64_binary(
            td, harness_obj, args.no_inline, args.save_asm
        )
        gcc_rows = run_benchmark("gcc -O3", gcc_exe, args.runs)
        qbe_rows = run_benchmark("LeanQbe x86-64", qbe_exe, args.runs)

    print(
        f"\n=== Native x86-64 Benchmark: LeanQbe vs GCC -O3 "
        f"(median of {args.runs} run(s), asm={asm_bytes:,} B, emit={emit_ms:.0f} ms) ==="
    )
    print(f"  {'Example':<36s} | {'GCC -O3 (ms)':>12s} | {'LeanQbe (ms)':>12s} | {'Ratio':>8s}")
    print(f"  {'-' * 36}-+-{'-' * 12}-+-{'-' * 12}-+-{'-' * 8}")
    for (nm, g_ms), (_, q_ms) in zip(gcc_rows, qbe_rows):
        ratio = (q_ms / g_ms) if g_ms > 0.0 else 0.0
        print(f"  {nm:<36s} | {g_ms:12.2f} | {q_ms:12.2f} | {ratio:7.2f}x")
    print("\nBOTH GCC -O3 AND LEANQBE X86-64 PASSED ALL 8 CALCIUM EXAMPLES + 16/8 CACERT CHECKS!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
