#!/usr/bin/env python3
"""Exact Curve-Curve Intersection (`cci`) & Parametric CGS/CAD Demo on LeanQbe Verified FLINT 3.

Builds and runs the 10-scenario exact algebraic geometry suite + interactive CLI against
LeanQbe's verified FLINT 3 / Arb / QQbar / FmpzMpoly C0 stack:
  - Strict C11 GCC -O2 + UBSan + ASan + LSan verification (--sanitize / default)
  - GCC -O3 benchmark + optional LeanQbe native x86-64 comparison (--leanqbe)
  - Arbitrary bivariate CLI (--cci "f" "g" [--desmos]) and 1-param CGS/CAD CLI (--cgs1 "f" "g")
  - Exact JSON export (--json /path/to/out.json) for interactive visualization

Usage:
  python3 -B LeanQbe/T/Examples/Flint/test/curve_intersect/run_curve_intersect_demo.py --verbose --desmos
  python3 -B LeanQbe/T/Examples/Flint/test/curve_intersect/run_curve_intersect_demo.py --leanqbe --runs 3
  python3 -B LeanQbe/T/Examples/Flint/test/curve_intersect/run_curve_intersect_demo.py --cci "y^2-x^3" "x^2-x+y^2" --desmos
  python3 -B LeanQbe/T/Examples/Flint/test/curve_intersect/run_curve_intersect_demo.py --cgs1 "y-x^2" "(x-1)^2+y^2-a"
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

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[5]
FLINT_SRC = ROOT / "LeanQbe" / "T" / "Examples" / "Flint" / "Src"
BIGNUM_SRC = ROOT / "LeanQbe" / "T" / "Std" / "BigNum" / "Src"
LCNF_BN = ROOT / "LeanQbe" / "T" / "LeanLCNF" / "LcnfC0BigNum.lean"
C0_H = ROOT / "LeanQbe" / "T" / "Frontend" / "C0"

FLINT_UNITS = [
    ("Mag", "flint_c0! flintMag "),
    ("Arf", "flint_c0! flintArf "),
    ("Arb", "flint_c0! flintArb "),
    ("Acb", "flint_c0! flintAcb "),
    ("FmpzPoly", "flint_c0! flintFmpzPoly "),
    ("FmpqPoly", "flint_c0! flintFmpqPoly "),
    ("FmpzMpoly", "flint_c0! flintFmpzMpoly "),
    ("Qqbar", "flint_c0! flintQqbar "),
    ("QqbarRoots", "flint_c0! flintQqbarRoots "),
]

EMIT_LEAN_TMPL = r"""import LeanQbe.T.MainInline
import LeanQbe.T.Driver
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Amd64.PrintATTAlign
import LeanQbe.T.Examples.Flint.Src.QqbarRoots
import LeanQbe.T.Examples.Flint.Src.FmpzMpoly

set_option autoImplicit false

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Flint.Src.QqbarRoots
open LeanQbe.T.Examples.Flint.Src.FmpzMpoly

def main (args : List String) : IO Unit := do
  let [outPath, mode] := args
    | throw (IO.userError "usage: emit_cci_flint_x64.lean <out.s> <inline|no-inline>")
  let m : Module := ⟨flintQqbarRootsMod.fns ++ flintFmpzMpoly_fns, [], [], []⟩
  let fns :=
    if mode == "no-inline" then m.fns
    else (m.optInlinePolicy InlinePolicy.generic).fns
  let t0 ← IO.monoMsNow
  let mut parts : Array String := #[]
  for fn in fns do
    let dirs ← match Driver.compileFnsWith {} x64Isa x64LegalTarget [fn] with
      | .ok d => pure d
      | .error e => throw (IO.userError s!"compileFns x86_64/FLINT-CCI ({fn.name}): {e}")
    parts := parts.push (Driver.emitAsm (fun c => toATTAligned c ++ "\n") [fn] dirs)
  IO.FS.writeFile outPath (String.intercalate "\n" parts.toList)
  IO.println s!"emitted x86_64/FLINT-CCI ({fns.length} fns) in {(← IO.monoMsNow) - t0} ms"
"""


def extract_c0_str(path: Path, marker: str) -> str:
    txt = path.read_text(encoding="utf-8")
    idx = txt.find(marker)
    if idx < 0:
        raise RuntimeError(f"Marker {marker!r} not found in {path}")
    q = txt.find('"', idx + len(marker))
    if q < 0:
        raise RuntimeError(f"Opening quote not found after {marker!r} in {path}")
    i = q + 1
    out: list[str] = []
    while i < len(txt):
        c = txt[i]
        if c == "\\" and i + 1 < len(txt):
            nxt = txt[i + 1]
            if nxt == '"':
                out.append('"')
                i += 2
                continue
            if nxt == "\\":
                out.append("\\")
                i += 2
                continue
            if nxt == "n":
                out.append("\n")
                i += 2
                continue
        if c == '"':
            return "".join(out)
        out.append(c)
        i += 1
    raise RuntimeError(f"Unterminated string after {marker!r} in {path}")


def extract_bn_prims(path: Path) -> str:
    src = extract_c0_str(path, "rt_r1_c0! rtR1 ")
    names = [
        "bn_trim", "bn_copy", "bn_zero", "bn_cmp_fixed",
        "bn_cmp", "bn_add", "bn_add_one", "bn_sub", "bn_mul", "bn_divmod",
    ]
    out: list[str] = []
    for nm in names:
        m = re.search(rf"^(?:u64|i64|void)\s+{nm}\s*\([^)]*\)\s*\{{", src, re.M)
        if not m:
            raise RuntimeError(f"Function {nm} not found in {path}")
        start = m.start()
        depth = 0
        j = m.end() - 1
        while j < len(src):
            if src[j] == "{":
                depth += 1
            elif src[j] == "}":
                depth -= 1
                if depth == 0:
                    out.append(src[start : j + 1])
                    break
            j += 1
    return "\n\n".join(out)


def write_flint_headers(td: Path) -> None:
    headers = [
        ("c0_std_bignum.h", BIGNUM_SRC / "BigInt.lean", 'c0_header! "c0_std_bignum.h" '),
        ("flint_types.h", FLINT_SRC / "Header.lean", 'c0_header! "flint_types.h" '),
        ("flint_poly_types.h", FLINT_SRC / "PolyHeader.lean", 'c0_header! "flint_poly_types.h" '),
        ("flint_arb_types.h", FLINT_SRC / "ArbHeader.lean", 'c0_header! "flint_arb_types.h" '),
        ("flint_qqbar_types.h", FLINT_SRC / "QqbarHeader.lean",
         'c0_header! "flint_qqbar_types.h" '),
    ]
    for hname, path, marker in headers:
        (td / hname).write_text(extract_c0_str(path, marker), encoding="utf-8")


def write_bignum_c(td: Path) -> Path:
    bn_c = td / "bignum.c"
    bn_c.write_text(
        '#include "c0.h"\n#include "c0_std_bignum.h"\n'
        + extract_bn_prims(LCNF_BN) + "\n"
        + extract_c0_str(BIGNUM_SRC / "BigInt.lean", "bi_c0! biCore ").replace(
            '#include "c0_std_bignum.h"', ""
        ) + "\n"
        + extract_c0_str(BIGNUM_SRC / "BigRat.lean", "br_c0! brCore ").replace(
            '#include "c0_std_bignum.h"', ""
        ) + "\n",
        encoding="utf-8",
    )
    return bn_c


def build_demo(td: Path, sanitize: bool) -> tuple[Path, list[str]]:
    write_flint_headers(td)
    bn_c = write_bignum_c(td)

    opt = "-O2" if sanitize else "-O3"
    san_flags = (
        ["-fsanitize=undefined,address,signed-integer-overflow,shift",
         "-fno-sanitize-recover=all"]
        if sanitize
        else ["-fno-pie"]
    )
    strict_flags = [
        "-std=c11", opt, *san_flags,
        "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-Wno-unused-but-set-variable",
        f"-I{C0_H}", f"-I{td}", f"-I{HERE}",
    ]

    flint_objs: list[str] = []
    for unit, marker in FLINT_UNITS:
        cf = td / f"{unit}.c"
        obj = td / f"{unit}.o"
        cf.write_text(
            '#include "c0.h"\n' + extract_c0_str(FLINT_SRC / f"{unit}.lean", marker) + "\n",
            encoding="utf-8",
        )
        subprocess.run(["gcc", *strict_flags, "-c", str(cf), "-o", str(obj)], check=True)
        flint_objs.append(str(obj))

    bn_obj = td / "bignum.o"
    subprocess.run(
        ["gcc", "-std=c11", opt, *san_flags, f"-I{C0_H}", f"-I{td}",
         "-c", str(bn_c), "-o", str(bn_obj)],
        check=True,
    )
    flint_objs.append(str(bn_obj))

    app_objs: list[str] = []
    for src_name in ["flint_cci_core.c", "flint_cgs.c", "demo_main.c"]:
        obj = td / (Path(src_name).stem + ".o")
        subprocess.run(
            ["gcc", *strict_flags, "-c", str(HERE / src_name), "-o", str(obj)],
            check=True,
        )
        app_objs.append(str(obj))

    exe = td / ("curve_intersect_san" if sanitize else "curve_intersect_o3")
    link_flags = [*san_flags] if sanitize else ["-no-pie"]
    subprocess.run(["gcc", *link_flags, *flint_objs, *app_objs, "-lm", "-o", str(exe)], check=True)
    return exe, app_objs


def build_leanqbe_demo(td: Path, app_objs: list[str], no_inline: bool) -> tuple[Path, float, int]:
    emit_lean = td / "emit_cci_flint_x64.lean"
    emit_lean.write_text(EMIT_LEAN_TMPL, encoding="utf-8")
    asm_path = td / "flint_cci_qbe.s"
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
    qbe_obj = td / "flint_cci_qbe.o"
    subprocess.run(["gcc", "-c", str(asm_path), "-o", str(qbe_obj)], check=True)
    exe = td / "curve_intersect_leanqbe_x64"
    subprocess.run(["gcc", "-no-pie", str(qbe_obj), *app_objs, "-lm", "-o", str(exe)], check=True)
    return exe, emit_ms, asm_bytes


def run_timed(label: str, exe: Path, extra_args: list[str], runs: int) -> tuple[list[tuple[str, float]], str]:
    samples: list[list[tuple[str, float]]] = []
    last_out = ""
    for _ in range(runs):
        res = subprocess.run([str(exe), *extra_args], capture_output=True, text=True)
        if res.returncode != 0:
            sys.stderr.write(res.stdout)
            sys.stderr.write(res.stderr)
            raise RuntimeError(f"{label} failed with rc={res.returncode}")
        last_out = res.stdout
        if "ALL 10 FLINT CURVE-INTERSECT & PARAMETRIC CGS/CAD SCENARIOS PASSED!" not in res.stdout:
            raise AssertionError(f"{label}: missing PASS sentinel!\n{res.stdout}")
        rows: list[tuple[str, float]] = []
        for line in res.stdout.splitlines():
            m = re.match(r"^DEMO\s+(\S+)\s+([0-9.]+)$", line)
            if m:
                rows.append((m.group(1), float(m.group(2))))
        if len(rows) != 11:
            raise RuntimeError(f"{label}: expected 11 DEMO rows, got {len(rows)}\n{res.stdout}")
        samples.append(rows)
    names = [nm for nm, _ in samples[0]]
    return [(nm, statistics.median(r[i][1] for r in samples)) for i, nm in enumerate(names)], last_out


def main() -> int:
    ap = argparse.ArgumentParser(description="LeanQbe Verified FLINT 3 Curve-Intersect & CGS/CAD Demo")
    ap.add_argument("--verbose", "-v", action="store_true", help="Print detailed mathematical output")
    ap.add_argument("--desmos", action="store_true", help="Print Desmos-pasteable expressions")
    ap.add_argument("--json", type=str, default=None, help="Write exact JSON output to file")
    ap.add_argument("--leanqbe", action="store_true", help="Benchmark GCC -O3 vs LeanQbe native x86-64")
    ap.add_argument("--runs", type=int, default=3, help="Runs for median timing in --leanqbe mode")
    ap.add_argument("--inline", action="store_true", help="Enable InlinePolicy.generic in LeanQbe mode")
    ap.add_argument("--self-test", action="store_true",
                    help="Run Audit R106 regression self-tests under UBSan+ASan+LSan")
    ap.add_argument("--cci", nargs=2, metavar=("F", "G"),
                    help="Intersect two bivariate curves f(x,y)=0, g(x,y)=0")
    ap.add_argument("--cgs1", nargs=2, metavar=("F", "G"),
                    help="Run 1-parameter CGS + Real Bifurcation CAD on f(x,y,a)=0, g(x,y,a)=0")
    args = ap.parse_args()

    with tempfile.TemporaryDirectory(prefix="flint_cci_demo_") as tmp:
        td = Path(tmp)
        if args.self_test:
            exe, _ = build_demo(td, sanitize=True)
            res = subprocess.run([str(exe), "--self-test"])
            return res.returncode

        if args.cci or args.cgs1:
            exe, _ = build_demo(td, sanitize=True)
            cmd = [str(exe)]
            if args.cci:
                cmd += ["--cci", args.cci[0], args.cci[1]]
                if args.desmos:
                    cmd.append("--desmos")
            else:
                cmd += ["--cgs1", args.cgs1[0], args.cgs1[1]]
            res = subprocess.run(cmd)
            return res.returncode

        if not args.leanqbe:
            san_exe, _ = build_demo(td, sanitize=True)
            st_res = subprocess.run([str(san_exe), "--self-test"], capture_output=True, text=True)
            if st_res.returncode != 0 or "ALL 5 CURVE-INTERSECT R106 SELF-TESTS PASSED!" not in st_res.stdout:
                sys.stderr.write(st_res.stdout + st_res.stderr)
                raise RuntimeError(f"self-test failed with rc={st_res.returncode}")
            extra: list[str] = []
            if args.verbose:
                extra.append("--verbose")
            if args.desmos:
                extra.append("--desmos")
            if args.json:
                extra += ["--json", args.json]
            rows, out = run_timed("gcc -O2 UBSan+ASan+LSan", san_exe, extra, 1)
            if args.verbose:
                for line in out.splitlines():
                    if not line.startswith("DEMO "):
                        print(line)
            print("\n=== Verified FLINT 3 Curve-Intersect & Parametric CGS/CAD (GCC -O2 UBSan+ASan+LSan) ===")
            for nm, ms in rows:
                print(f"  {nm:<30s}: {ms:10.3f} ms")
            print("ALL 10 SCENARIOS PASSED (UBSan+ASan+LSan CLEAN)!")
            return 0

        gcc_exe, app_objs = build_demo(td, sanitize=False)
        qbe_exe, emit_ms, asm_bytes = build_leanqbe_demo(td, app_objs, not args.inline)
        extra_j = ["--json", args.json] if args.json else []
        gcc_rows, _ = run_timed("gcc -O3", gcc_exe, extra_j, args.runs)
        qbe_rows, _ = run_timed("LeanQbe x86-64", qbe_exe, [], args.runs)

    print(
        f"\n=== Curve-Intersect & CGS/CAD: LeanQbe x86-64 vs GCC -O3 "
        f"(median of {args.runs} run(s), asm={asm_bytes:,} B, emit={emit_ms:.0f} ms) ==="
    )
    print(f"  {'Scenario':<30s} | {'GCC -O3 (ms)':>12s} | {'LeanQbe (ms)':>12s} | {'Ratio':>8s}")
    print(f"  {'-' * 30}-+-{'-' * 12}-+-{'-' * 12}-+-{'-' * 8}")
    for (nm, g_ms), (_, q_ms) in zip(gcc_rows, qbe_rows):
        ratio = (q_ms / g_ms) if g_ms > 0.0 else 0.0
        print(f"  {nm:<30s} | {g_ms:12.2f} | {q_ms:12.2f} | {ratio:7.2f}x")
    print("\nBOTH GCC -O3 AND LEANQBE X86-64 PASSED ALL 10 SCENARIOS!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
