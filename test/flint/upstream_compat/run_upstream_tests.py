#!/usr/bin/env python3
"""Upstream FLINT 3 / Arb / QQbar / Calcium `t-*.c` test-suite runner.

Extracts LeanQbe's verified C0 sources from `LeanQbe/T/Examples/Flint/Src/*.lean`
and `LeanQbe/T/Std/BigNum/Src/*.lean`, builds a static library + C11 compatibility
shim (`flint_compat_core.c`, `flint_compat_poly.c`, `flint_compat_ca.c`), and compiles & runs
unmodified upstream FLINT 3 `t-*.c` tests under strict UBSan+ASan+LSan (`-fsanitize=undefined,address`).

Also supports `--leanqbe-qqbar` to compile & run upstream `qqbar/test/t-*.c` tests
directly linked against LeanQbe-emitted native x86-64 object code!
"""

from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
COMPAT_DIR = Path(__file__).resolve().parent
COMPAT_INC = COMPAT_DIR / "include"
FLINT_SRC = ROOT / "LeanQbe" / "T" / "Examples" / "Flint" / "Src"
BIGNUM_SRC = ROOT / "LeanQbe" / "T" / "Std" / "BigNum" / "Src"
LCNF_BN = ROOT / "LeanQbe" / "T" / "LeanLCNF" / "LcnfC0BigNum.lean"
C0_H = ROOT / "LeanQbe" / "T" / "Frontend" / "C0"
UPSTREAM_DEFAULT = Path(os.environ.get("FLINT_UPSTREAM_DIR", "")) if os.environ.get("FLINT_UPSTREAM_DIR") else None

# Curated upstream t-*.c test suites per subsystem (unmodified upstream files).
UPSTREAM_TESTS: dict[str, list[str]] = {
    "qqbar": [
        "t-add.c",
        "t-sub.c",
        "t-mul.c",
        "t-inv.c",
        "t-abs.c",
        "t-abs2.c",
        "t-re_im.c",
        "t-sgn_re.c",
        "t-csgn.c",
        "t-cmp_re.c",
        "t-cmp_im.c",
        "t-cmpabs.c",
        "t-cmpabs_re.c",
        "t-cmpabs_im.c",
        "t-pow_ui.c",
        "t-pow_si.c",
        "t-mul_2exp_si.c",
        "t-root_of_unity.c",
        "t-get_acb.c",
        "t-roots_fmpz_poly.c",
        "t-real_roots_fmpz_poly.c",
    ],
    "mag": [
        "t-add.c",
        "t-cmp.c",
        "t-cmp_2exp_si.c",
        "t-mul.c",
        "t-mul_2exp_si.c",
        "t-div.c",
        "t-div_lower.c",
        "t-mul_lower.c",
        "t-sqrt.c",
        "t-pow_ui.c",
        "t-geom_series.c",
        "t-sub_lower.c",
    ],
    "arf": [
        "t-cmp.c",
        "t-cmpabs.c",
        "t-add.c",
        "t-sub.c",
        "t-mul.c",
        "t-div.c",
        "t-sqrt.c",
    ],
    "arb": [
        "t-add.c",
        "t-sub.c",
        "t-mul.c",
        "t-div.c",
        "t-sqrt.c",
        "t-pow_ui.c",
        "t-exp.c",
        "t-log.c",
        "t-sin_cos.c",
        "t-atan.c",
        "t-atanh.c",
        "t-const_pi.c",
        "t-const_log2.c",
        "t-overlaps.c",
    ],
    "acb": [
        "t-mul.c",
        "t-div.c",
        "t-inv.c",
        "t-sqrt.c",
        "t-exp.c",
        "t-log.c",
        "t-sin_cos.c",
        "t-atan.c",
        "t-atanh.c",
    ],
    "fmpz_poly": [
        "t-add.c",
        "t-sub.c",
        "t-mul.c",
        "t-neg.c",
        "t-content.c",
        "t-primitive_part.c",
        "t-derivative.c",
        "t-divexact.c",
        "t-gcd.c",
        "t-inflate.c",
        "t-cyclotomic.c",
        "t-evaluate_fmpq.c",
        "t-resultant.c",
    ],
    "fmpq_poly": [
        "t-add.c",
        "t-sub.c",
        "t-mul.c",
        "t-neg.c",
        "t-make_monic.c",
        "t-divrem.c",
        "t-div.c",
        "t-rem.c",
        "t-gcd.c",
        "t-xgcd.c",
        "t-invmod.c",
    ],
    "fmpq_mat": [
        "t-init_clear.c",
        "t-one.c",
        "t-is_one.c",
        "t-add.c",
        "t-sub.c",
        "t-neg.c",
        "t-mul.c",
        "t-trace.c",
        "t-det.c",
        "t-charpoly.c",
    ],
    "fmpz_mpoly": [
        "t-init.c",
        "t-add_sub.c",
        "t-mul.c",
        "t-divides.c",
    ],
    "ca": [
        "t-ctx_init_clear.c",
        "t-init_clear.c",
        "t-add.c",
        "t-sub.c",
        "t-mul.c",
        "t-div.c",
        "t-neg.c",
        "t-conj.c",
        "t-re_im.c",
        "t-sqrt.c",
        "t-exp.c",
        "t-log.c",
        "t-sin_cos.c",
    ],
    "ca_poly": [
        "t-mul.c",
        "t-evaluate.c",
    ],
    "ca_mat": [
        "t-mul.c",
        "t-dft.c",
        "t-det.c",
        "t-charpoly.c",
    ],
}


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


def extract_headers(td: Path) -> None:
    (td / "flint_types.h").write_text(
        extract_c0_str(FLINT_SRC / "Header.lean", 'c0_header! "flint_types.h" '),
        encoding="utf-8",
    )
    (td / "c0_std_bignum.h").write_text(
        extract_c0_str(BIGNUM_SRC / "BigInt.lean", 'c0_header! "c0_std_bignum.h" '),
        encoding="utf-8",
    )
    (td / "flint_poly_types.h").write_text(
        extract_c0_str(FLINT_SRC / "PolyHeader.lean", 'c0_header! "flint_poly_types.h" '),
        encoding="utf-8",
    )
    (td / "flint_arb_types.h").write_text(
        extract_c0_str(FLINT_SRC / "ArbHeader.lean", 'c0_header! "flint_arb_types.h" '),
        encoding="utf-8",
    )
    (td / "flint_qqbar_types.h").write_text(
        extract_c0_str(FLINT_SRC / "QqbarHeader.lean", 'c0_header! "flint_qqbar_types.h" '),
        encoding="utf-8",
    )
    (td / "flint_ca_types.h").write_text(
        extract_c0_str(FLINT_SRC / "CaHeader.lean", 'c0_header! "flint_ca_types.h" '),
        encoding="utf-8",
    )


def build_gcc_verified_lib(td: Path, sanitize: bool = True) -> tuple[Path, list[Path]]:
    extract_headers(td)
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
    units = [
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
    ]
    flags = ["-std=c11", "-O2", f"-I{C0_H}", f"-I{td}"]
    if sanitize:
        flags += ["-fsanitize=undefined,address", "-fno-sanitize-recover=all"]
    objs: list[str] = []
    for nm, mk in units:
        cf = td / f"{nm}.c"
        cf.write_text('#include "c0.h"\n' + extract_c0_str(FLINT_SRC / f"{nm}.lean", mk) + "\n",
                      encoding="utf-8")
        obj = td / f"{nm}.o"
        subprocess.run(["gcc", *flags, "-c", str(cf), "-o", str(obj)], check=True)
        objs.append(str(obj))
    bn_obj = td / "bignum.o"
    subprocess.run(["gcc", *flags, "-c", str(bn_c), "-o", str(bn_obj)], check=True)
    objs.append(str(bn_obj))
    lib_a = td / "libverified_flint.a"
    subprocess.run(["ar", "rcs", str(lib_a), *objs], check=True)

    compat_objs: list[Path] = []
    for cname in ["flint_compat_core", "flint_compat_poly", "flint_compat_ca"]:
        cobj = td / f"{cname}.o"
        subprocess.run(
            ["gcc", *flags, "-Wall", "-Wextra", "-Wno-unused-parameter",
             f"-I{COMPAT_DIR}", "-c", str(COMPAT_DIR / f"{cname}.c"), "-o", str(cobj)],
            check=True,
        )
        compat_objs.append(cobj)
    return lib_a, compat_objs


def build_leanqbe_qqbar_obj(td: Path) -> tuple[Path, list[Path]]:
    extract_headers(td)
    emit_lean = td / "emit_qqbar_x64.lean"
    emit_lean.write_text(
        "\n".join([
            "import LeanQbe.T.MainInline",
            "import LeanQbe.T.Driver",
            "import LeanQbe.T.Amd64.Isa",
            "import LeanQbe.T.Amd64.PrintATTAlign",
            "import LeanQbe.T.Examples.Flint.Src.FmpqMat",
            "import LeanQbe.T.Examples.Flint.Src.FmpzMpoly",
            "import LeanQbe.T.Examples.Flint.Src.QqbarRoots",
            "open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Flint.Src.FmpqMat LeanQbe.T.Examples.Flint.Src.FmpzMpoly LeanQbe.T.Examples.Flint.Src.QqbarRoots",
            "def main (args : List String) : IO Unit := do",
            "  let [outPath] := args | throw (IO.userError \"usage\")",
            "  let m : Module := ⟨flintQqbarRootsMod.fns ++ flintFmpqMat_fns ++ flintFmpzMpoly_fns, [], []⟩",
            "  let fns := (m.optInlinePolicy InlinePolicy.generic).fns",
            "  let dirs ← match Driver.compileFnsWith {} x64Isa x64LegalTarget fns with",
            "    | .ok d => pure d",
            "    | .error e => throw (IO.userError e)",
            "  IO.FS.writeFile outPath (Driver.emitAsm (fun c => toATTAligned c ++ \"\\n\") fns dirs)",
        ]) + "\n",
        encoding="utf-8",
    )
    asm_s = td / "qqbar_qbe.s"
    subprocess.run(
        ["systemd-run", "--user", "--scope", "-p", "MemoryMax=8G",
         "env", "LEAN_NUM_THREADS=2",
         "lake", "env", "lean", "--run", str(emit_lean), str(asm_s)],
        cwd=ROOT,
        check=True,
    )
    qbe_obj = td / "qqbar_qbe.o"
    subprocess.run(["gcc", "-c", "-no-pie", str(asm_s), "-o", str(qbe_obj)], check=True)
    compat_objs: list[Path] = []
    for cname in ["flint_compat_core", "flint_compat_poly"]:
        cobj = td / f"{cname}_qbe.o"
        subprocess.run(
            ["gcc", "-std=c11", "-O2", "-fno-pie", "-DFLINT_COMPAT_QQBAR_ONLY",
             f"-I{C0_H}", f"-I{td}", f"-I{COMPAT_DIR}",
             "-c", str(COMPAT_DIR / f"{cname}.c"), "-o", str(cobj)],
            check=True,
        )
        compat_objs.append(cobj)
    return qbe_obj, compat_objs


def run_one_test(
    test_c: Path,
    td: Path,
    lib_or_obj: Path,
    compat_objs: list[Path],
    sanitize: bool,
    no_pie: bool,
    multiplier: float,
    timeout: int,
) -> tuple[str, float, str]:
    exe = td / f"test_{test_c.parent.parent.name}_{test_c.stem}"
    cflags = ["-std=c11", "-O2", f"-I{COMPAT_INC}", "-Wno-unused-variable",
              "-Wno-unused-but-set-variable", "-Wno-sign-compare", "-Wno-format"]
    if sanitize:
        cflags += ["-fsanitize=undefined,address", "-fno-sanitize-recover=all"]
    if no_pie:
        cflags += ["-no-pie"]
    cmd = ["gcc", *cflags, str(test_c), *[str(o) for o in compat_objs], str(lib_or_obj), "-lm", "-o", str(exe)]
    c_res = subprocess.run(cmd, capture_output=True, text=True)
    if c_res.returncode != 0:
        err_lines = [l for l in c_res.stderr.splitlines() if "error:" in l or "undefined reference" in l]
        summary = " | ".join(err_lines[:3]) if err_lines else c_res.stderr.strip()[:200]
        return "COMPILE_ERR", 0.0, summary
    env = os.environ.copy()
    env["FLINT_TEST_MULTIPLIER"] = str(multiplier)
    env["ASAN_OPTIONS"] = "detect_leaks=1:halt_on_error=1"
    t0 = time.monotonic()
    try:
        r = subprocess.run([str(exe)], capture_output=True, text=True, timeout=timeout, env=env)
    except subprocess.TimeoutExpired:
        return "TIMEOUT", float(timeout), f"exceeded {timeout}s"
    dt = time.monotonic() - t0
    if r.returncode != 0:
        msg = (r.stderr + "\n" + r.stdout).strip()
        return "FAIL", dt, msg[-300:]
    return "PASS", dt, ""


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--upstream", type=Path, default=UPSTREAM_DEFAULT)
    ap.add_argument("--module", action="append", help="Subsystem(s) to run (default: all)")
    ap.add_argument("--subsystems", help="Comma-separated subsystem(s) to run (default: all)")
    ap.add_argument("--multiplier", type=float, default=1.0)
    ap.add_argument("--timeout", type=int, default=30)
    ap.add_argument("--no-sanitize", action="store_true")
    ap.add_argument("--leanqbe-qqbar", action="store_true",
                    help="Emit LeanQbe native x86-64 qqbar object and run upstream qqbar tests")
    args = ap.parse_args()

    if args.upstream is None or not args.upstream.exists():
        print(
            f"ERROR: upstream FLINT 3 repo not found (pass --upstream <dir> or set FLINT_UPSTREAM_DIR): {args.upstream}",
            file=sys.stderr,
        )
        return 2

    with tempfile.TemporaryDirectory(prefix="flint_upstream_run_") as td_s:
        td = Path(td_s)
        if args.leanqbe_qqbar:
            print("Building LeanQbe native x86-64 qqbar object...")
            t0 = time.monotonic()
            qbe_obj, compat_objs = build_leanqbe_qqbar_obj(td)
            print(f"Emitted LeanQbe native x86-64 object in {time.monotonic() - t0:.2f}s")
            mods = ["qqbar"]
            sanitize = False
            no_pie = True
            lib_or_obj = qbe_obj
        else:
            sanitize = not args.no_sanitize
            no_pie = False
            print(f"Building verified C0 library (UBSan+ASan={sanitize})...")
            t0 = time.monotonic()
            lib_or_obj, compat_objs = build_gcc_verified_lib(td, sanitize=sanitize)
            print(f"Built libverified_flint.a + flint_compat_{{core,poly,ca}}.o in {time.monotonic() - t0:.2f}s")
            mods: list[str] = []
            if args.module:
                mods.extend(args.module)
            if args.subsystems:
                mods.extend([s.strip() for s in args.subsystems.split(",") if s.strip()])
            if not mods:
                mods = list(UPSTREAM_TESTS.keys())

        totals = {"PASS": 0, "FAIL": 0, "TIMEOUT": 0, "COMPILE_ERR": 0, "SKIP": 0}
        per_mod: dict[str, dict[str, int]] = {}
        for mod in mods:
            tests = UPSTREAM_TESTS.get(mod, [])
            mstats = {"PASS": 0, "FAIL": 0, "TIMEOUT": 0, "COMPILE_ERR": 0, "SKIP": 0}
            print(f"\n=== {mod} ({len(tests)} upstream tests) ===")
            for tname in tests:
                tpath = args.upstream / "src" / mod / "test" / tname
                if not tpath.exists():
                    print(f"  [SKIP] {mod}/{tname} (not found)")
                    mstats["SKIP"] += 1
                    totals["SKIP"] += 1
                    continue
                status, dt, msg = run_one_test(
                    tpath, td, lib_or_obj, compat_objs, sanitize, no_pie, args.multiplier, args.timeout
                )
                mstats[status] += 1
                totals[status] += 1
                tag = f"{status:11s}"
                if status == "PASS":
                    print(f"  [{tag}] {mod}/{tname:32s} ({dt:.2f}s)")
                else:
                    print(f"  [{tag}] {mod}/{tname:32s} ({dt:.2f}s) :: {msg}")
            per_mod[mod] = mstats

        print("\n=== SUMMARY ===")
        print(f"  {'Module':12s} | {'PASS':>5s} | {'FAIL':>5s} | {'TMO':>4s} | {'CERR':>4s} | {'SKIP':>4s}")
        print(f"  {'-'*12}-+-{'-'*5}-+-{'-'*5}-+-{'-'*4}-+-{'-'*4}-+-{'-'*4}")
        for mod, st in per_mod.items():
            print(
                f"  {mod:12s} | {st['PASS']:5d} | {st['FAIL']:5d} | {st['TIMEOUT']:4d} | "
                f"{st['COMPILE_ERR']:4d} | {st['SKIP']:4d}"
            )
        print(f"  {'-'*12}-+-{'-'*5}-+-{'-'*5}-+-{'-'*4}-+-{'-'*4}-+-{'-'*4}")
        print(
            f"  {'TOTAL':12s} | {totals['PASS']:5d} | {totals['FAIL']:5d} | {totals['TIMEOUT']:4d} | "
            f"{totals['COMPILE_ERR']:4d} | {totals['SKIP']:4d}"
        )
        ok = (
            totals["PASS"] > 0
            and totals["FAIL"] == 0
            and totals["TIMEOUT"] == 0
            and totals["COMPILE_ERR"] == 0
            and totals["SKIP"] == 0
        )
        return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
