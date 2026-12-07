#!/usr/bin/env python3
"""Dual-ISA 8-suite C0 assembly census profiler (`clang -O3` vs `LeanQbe`).

Orchestrates compiling all 8 C0 suites (`Collatz`, `LRAT`, `UnionFind`, `BigNum`,
`Arisca`, `Bitblast`, `Cec`, `Kissat`) on x86-64 and/or AArch64 with both
`clang -O3` / `aarch64-clang -O3` and `LeanQbe` (`x64Isa` / `armIsa`), runs
`asm_census.py` and `dup_edge_blocks.py`, and emits unified Markdown + JSON
dual-ISA census reports.

Pure Python 3 stdlib only (no third-party dependencies).
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import datetime
import hashlib
import json
import math
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any

sys.dont_write_bytecode = True

PERF_DIR = pathlib.Path(__file__).resolve().parent
ROOT = PERF_DIR.parents[1]
if str(PERF_DIR) not in sys.path:
    sys.path.insert(0, str(PERF_DIR))

import asm_census as ac  # noqa: E402
import dup_edge_blocks as deb  # noqa: E402

SUITES_ALL: list[str] = [
    "Collatz", "LRAT", "UnionFind", "BigNum", "Arisca", "Bitblast", "Cec", "Kissat",
]
SUITE_KEYS: dict[str, str] = {
    "collatz": "Collatz",
    "lrat": "LRAT",
    "uf": "UnionFind",
    "unionfind": "UnionFind",
    "bignum": "BigNum",
    "arisca": "Arisca",
    "bitblast": "Bitblast",
    "bv": "Bitblast",
    "cec": "Cec",
    "kissat": "Kissat",
}

COLLATZ_FNS = {"collatz_check", "collatz_sweep"}
UF_FNS_QBE = {"find", "union", "unionInline", "uf_bench_run"}
UF_FNS_C = {"find", "uf_union_c", "unionInline", "uf_bench_run"}
UF_ALIAS = {"uf_union_c": "union"}


def geomean(xs: list[float]) -> float:
    valid = [x for x in xs if x is not None and x > 0.0 and not math.isnan(x) and not math.isinf(x)]
    if not valid:
        return float("nan")
    return math.exp(sum(math.log(x) for x in valid) / len(valid))


def parse_suites(raw: str) -> list[str]:
    if raw.strip().lower() in ("all", "*"):
        return list(SUITES_ALL)
    out: list[str] = []
    for tok in raw.split(","):
        k = tok.strip().lower()
        if not k:
            continue
        if k not in SUITE_KEYS:
            raise ValueError(f"Unknown suite '{tok}' (expected one of {', '.join(SUITES_ALL)})")
        name = SUITE_KEYS[k]
        if name not in out:
            out.append(name)
    if not out:
        raise ValueError("No suites selected")
    return out


def parse_arches(raw: str) -> list[str]:
    low = raw.strip().lower()
    if low in ("both", "all"):
        return ["x86_64", "aarch64"]
    out: list[str] = []
    for tok in raw.split(","):
        if not tok.strip():
            continue
        a = ac.normalize_arch(tok)
        if a not in out:
            out.append(a)
    if not out:
        raise ValueError("No architectures selected")
    return out


def _run(cmd: list[str], cwd: pathlib.Path | None = None, env: dict[str, str] | None = None,
         timeout: float = 180.0) -> subprocess.CompletedProcess[str]:
    res = subprocess.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        env=env,
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )
    if res.returncode != 0:
        raise RuntimeError(
            f"Command failed (rc={res.returncode}): {' '.join(cmd)}\n"
            f"stdout:\n{res.stdout}\nstderr:\n{res.stderr}"
        )
    return res


def _csrc_digest(csrc: pathlib.Path) -> str:
    return hashlib.sha256(csrc.read_bytes()).hexdigest()


def _csrc_needs_cc(csrc: pathlib.Path, ko: pathlib.Path) -> tuple[bool, str]:
    """Return `(needs_compile, sha256)` using content hash (immune to Lake hardlink mtimes)."""
    digest = _csrc_digest(csrc)
    stamp = ko.with_suffix(".o.sha256")
    if ko.is_file() and stamp.is_file():
        try:
            if stamp.read_text(encoding="utf-8").strip() == digest:
                return False, digest
        except OSError:
            pass
    return True, digest


def _compile_csrc_o1(
    leanc_bin: str,
    csrc: pathlib.Path,
    ko: pathlib.Path,
    digest: str,
    root: pathlib.Path,
    env: dict[str, str],
    timeout: float = 600.0,
) -> None:
    tmp_o = ko.with_suffix(".o.tmp")
    _run(
        [leanc_bin, "-c", "-O1", "-DLEAN_EXPORTING", str(csrc), "-o", str(tmp_o)],
        cwd=root,
        env=env,
        timeout=timeout,
    )
    os.replace(tmp_o, ko)
    ko.with_suffix(".o.sha256").write_text(digest + "\n", encoding="utf-8")


def _build_clang_suite_objs(
    root: pathlib.Path,
    arch: str,
    suites: list[str],
    work_dir: pathlib.Path,
    jobs: int,
) -> dict[str, dict[str, Any]]:
    """Compile all selected C0 baselines with `clang -O3` / `aarch64-clang -O3`."""
    cc_bin = ac.find_cc(arch)
    c0_flags = [
        "-std=c99", "-O3", "-fwrapv", "-fno-strict-aliasing",
        "-Wall", "-Wextra", "-Werror", "-Wno-unused-variable", "-Wno-unused-parameter",
        "-Wno-unused-command-line-argument",
        f"-I{root / 'LeanQbe/T/Frontend/C0'}",
    ]
    drv_flags = [
        "-std=c99", "-O3", "-Wall", "-Wextra", "-Werror",
        "-Wno-unused-command-line-argument",
    ]
    drv_c = root / "bench/fastinterp/c0_bench_driver.c"

    c_dir = work_dir / f"clang_{arch}"
    c_dir.mkdir(parents=True, exist_ok=True)
    ext_dir = work_dir / "c0_ext"
    ext_dir.mkdir(parents=True, exist_ok=True)
    ks_split = work_dir / "kissat_split"

    need_ext = any(s in suites for s in ("Arisca", "BigNum", "Bitblast", "Cec"))
    if need_ext and not (ext_dir / "arisca_c0.c").is_file():
        _run([
            sys.executable, "-B", str(root / "bench/fastinterp/extract_c0_prog.py"),
            "--root", str(root), "--out-dir", str(ext_dir), "--target", "all",
        ])

    if "Kissat" in suites and not (ks_split / "kissat_common.h").is_file():
        _run([
            sys.executable, "-B", str(root / "bench/kissat/extract_c0_direct.py"),
            "--target", "fidelity", "--split-dir", str(ks_split),
        ])

    tasks: list[tuple[str, list[str], pathlib.Path]] = []
    suite_specs: dict[str, dict[str, Any]] = {}

    if "Collatz" in suites:
        obj = c_dir / "collatz_c.o"
        tasks.append(("collatz_c", [cc_bin, *drv_flags, "-DBENCH_COLLATZ", "-DCOLLATZ_IN_C", "-c", str(drv_c), "-o", str(obj)], obj))
        suite_specs["Collatz"] = {"objs": [obj], "include_fns": COLLATZ_FNS, "alias_map": None}

    if "LRAT" in suites:
        obj = c_dir / "lrat_c.o"
        tasks.append(("lrat_c", [cc_bin, *c0_flags, "-c", str(root / "bench/fastinterp/lrat_bytes_c.c"), "-o", str(obj)], obj))
        suite_specs["LRAT"] = {"objs": [obj], "include_fns": None, "alias_map": None}

    if "UnionFind" in suites:
        obj = c_dir / "uf_c.o"
        tasks.append(("uf_c", [cc_bin, *drv_flags, "-DBENCH_UF", "-DUF_IN_C", "-c", str(drv_c), "-o", str(obj)], obj))
        suite_specs["UnionFind"] = {"objs": [obj], "include_fns": UF_FNS_C, "alias_map": UF_ALIAS}

    if "BigNum" in suites:
        o0 = c_dir / "bignum_r0.o"
        o1 = c_dir / "bignum_r1.o"
        tasks.append(("bignum_r0", [cc_bin, *c0_flags, "-c", str(ext_dir / "bignum_r0.c"), "-o", str(o0)], o0))
        tasks.append(("bignum_r1", [cc_bin, *c0_flags, "-c", str(ext_dir / "bignum_r1.c"), "-o", str(o1)], o1))
        suite_specs["BigNum"] = {"objs": [o0, o1], "include_fns": None, "alias_map": None}

    if "Arisca" in suites:
        obj = c_dir / "arisca_c.o"
        tasks.append(("arisca_c", [cc_bin, *c0_flags, "-c", str(ext_dir / "arisca_c0.c"), "-o", str(obj)], obj))
        suite_specs["Arisca"] = {"objs": [obj], "include_fns": None, "alias_map": None}

    if "Bitblast" in suites:
        obj = c_dir / "bitblast_c.o"
        tasks.append(("bitblast_c", [cc_bin, *c0_flags, "-c", str(ext_dir / "bitblast_c0.c"), "-o", str(obj)], obj))
        suite_specs["Bitblast"] = {"objs": [obj], "include_fns": None, "alias_map": None}

    if "Cec" in suites:
        obj = c_dir / "cec_c.o"
        tasks.append(("cec_c", [cc_bin, *c0_flags, "-c", str(ext_dir / "cec_c0.c"), "-o", str(obj)], obj))
        suite_specs["Cec"] = {"objs": [obj], "include_fns": None, "alias_map": None}

    if "Kissat" in suites:
        ks_srcs = sorted(ks_split.glob("src_*.c"))
        ks_objs: list[pathlib.Path] = []
        for src in ks_srcs:
            obj = c_dir / f"kissat_{src.stem}.o"
            ks_objs.append(obj)
            tasks.append((src.stem, [cc_bin, *c0_flags, f"-I{ks_split}", "-c", str(src), "-o", str(obj)], obj))
        suite_specs["Kissat"] = {"objs": ks_objs, "include_fns": None, "alias_map": None}

    with ThreadPoolExecutor(max_workers=jobs) as ex:
        futs = [ex.submit(_run, cmd) for _, cmd, _ in tasks]
        for fut in futs:
            fut.result()

    return suite_specs


def _emit_leanqbe_sources(
    root: pathlib.Path,
    arches: list[str],
    suites: list[str],
    work_dir: pathlib.Path,
    jobs: int,
    opt_flags: str = "",
    no_loop_align: bool = False,
    lrat_policy: str = "b5",
    emit_bin_cache: pathlib.Path | None = None,
) -> dict[str, dict[str, pathlib.Path]]:
    """Build (if needed) fast parallel per-arch LeanQbe emitters and emit `.s` files."""
    qbe_dir = work_dir / "qbe_asm"
    qbe_dir.mkdir(parents=True, exist_ok=True)
    emit_obj_dir = work_dir / "emit_obj"
    emit_obj_dir.mkdir(parents=True, exist_ok=True)

    suite_mods = {
        "Collatz": ["LeanQbe.T.Examples.Native.Collatz"],
        "LRAT": ["LeanQbe.T.Examples.LratBytes.Spec.Lib.Module"],
        "UnionFind": ["LeanQbe.T.Examples.UnionFindProg"],
        "BigNum": ["LeanQbe.T.LeanLCNF.LcnfC0Full", "LeanQbe.T.Examples.FastInterp.BigNumFiPrepass"],
        "Arisca": ["LeanQbe.T.Examples.Arisca.Src.Module", "LeanQbe.T.Examples.FastInterp.AriscaFi"],
        "Bitblast": ["LeanQbe.T.Examples.Bitblast.Src.Full", "LeanQbe.T.Examples.FastInterp.BvFi"],
        "Cec": ["LeanQbe.T.Examples.Cec.Src.Module", "LeanQbe.T.Examples.FastInterp.CecFi"],
        "Kissat": ["LeanQbe.T.Examples.Kissat.Src.Full", "LeanQbe.T.Examples.Kissat.Src.InlPolicy"],
    }
    arch_mods = {
        "x86_64": ["LeanQbe.T.Amd64.Isa", "LeanQbe.T.Amd64.PrintATTAlign"],
        "aarch64": ["LeanQbe.T.Arm64.Isa", "LeanQbe.T.Arm64.PrintAlign"],
    }

    build_targets = ["LeanQbe.T.MainInline", "LeanQbe.T.Driver"]
    for a in arches:
        build_targets.extend(arch_mods[a])
    for s in SUITES_ALL:
        build_targets.extend(suite_mods[s])

    unique_targets = list(dict.fromkeys(build_targets))
    need_build = False
    for arch in arches:
        eb = (
            emit_bin_cache.parent / f"{emit_bin_cache.name}_{arch}"
            if emit_bin_cache is not None
            else work_dir / "bin" / f"EmitCensus_{arch}"
        )
        if not eb.is_file():
            need_build = True
            break
    if need_build:
        _run(
            ["bash", str(root / "scripts/build_bounded.sh"), "-j", str(jobs), "-m", "24G", "-t", "1200", "--wfail", *unique_targets],
            cwd=root,
            timeout=1200.0,
        )

    out: dict[str, dict[str, pathlib.Path]] = {a: {} for a in arches}
    for arch in arches:
        (qbe_dir / arch).mkdir(parents=True, exist_ok=True)
        if emit_bin_cache is not None:
            emit_bin = emit_bin_cache.parent / f"{emit_bin_cache.name}_{arch}"
        else:
            emit_bin = work_dir / "bin" / f"EmitCensus_{arch}"
        emit_bin.parent.mkdir(parents=True, exist_ok=True)

        if not emit_bin.is_file():
            emit_lean = work_dir / f"EmitCensus_{arch}.lean"
            probe_lean = work_dir / f"ClosureProbe_{arch}.lean"
            isa_mod = "LeanQbe.T.Amd64.Isa" if arch == "x86_64" else "LeanQbe.T.Arm64.Isa"
            pr_mod = "LeanQbe.T.Amd64.PrintATTAlign" if arch == "x86_64" else "LeanQbe.T.Arm64.PrintAlign"
            arch_ns = "LeanQbe.T.Amd64" if arch == "x86_64" else "LeanQbe.T.Arm64"
            isa_expr = "x64Isa" if arch == "x86_64" else "armIsa"
            legal_expr = "x64LegalTarget" if arch == "x86_64" else "armLegalTarget"
            aligned_fn = "toATTAligned" if arch == "x86_64" else '(fun c => ".p2align 2\\n" ++ toAsmAligned c)'
            unaligned_fn = (
                "toATTWithAlign none c (some entryAlignDirective) none"
                if arch == "x86_64"
                else '".p2align 2\\n" ++ toAsmWithAlign none c (some entryAlignDirective)'
            )

            imports = [
                "import LeanQbe.T.Notation",
                "import LeanQbe.T.MainInline",
                "import LeanQbe.T.Driver",
                f"import {isa_mod}",
                f"import {pr_mod}",
                "import LeanQbe.T.Examples.Native.Collatz",
                "import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module",
                "import LeanQbe.T.Examples.UnionFindProg",
                "import LeanQbe.T.LeanLCNF.LcnfC0Full",
                "import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass",
                "import LeanQbe.T.Examples.Arisca.Src.Module",
                "import LeanQbe.T.Examples.FastInterp.AriscaFi",
                "import LeanQbe.T.Examples.Bitblast.Src.Full",
                "import LeanQbe.T.Examples.FastInterp.BvFi",
                "import LeanQbe.T.Examples.Cec.Src.Module",
                "import LeanQbe.T.Examples.FastInterp.CecFi",
                "import LeanQbe.T.Examples.Kissat.Src.Full",
                "import LeanQbe.T.Examples.Kissat.Src.InlPolicy",
            ]
            emit_src = "\n".join([
                *imports,
                "",
                "set_option autoImplicit false",
                "",
                f"open LeanQbe.T {arch_ns}",
                "open LeanQbe.T.Examples.Native.Collatz",
                "open LeanQbe.T.Examples.LratBytes",
                "open LeanQbe.T.Examples.UnionFind",
                "open LeanQbe.T.LeanLCNF",
                "open LeanQbe.T.Examples.FastInterp",
                "open LeanQbe.T.Examples.Arisca.Src.Module",
                "open LeanQbe.T.Examples.Bitblast.Src.Full",
                "open LeanQbe.T.Examples.Cec.Src.Module",
                "open LeanQbe.T.Examples.Kissat.Src.Full",
                "open LeanQbe.T.Examples.Kissat.Src.InlPolicy",
                "",
                """private def collatzSweepFn : Fn :=
  tqbe $collatz_sweep(%lim:l, %fuel:l) -> l {
    loop @sw(%k:l = %lim) {
      %done =b ceql %k, 0
      jnz %done, { ret 1 }, {
        %r =l call $collatz_check(%k, %fuel)
        %bad =b ceql %r, 0
        jnz %bad, { ret 0 }, {
          %k1 =l sub %k, 1
          continue @sw(%k1)
        }
      }
    }
  }

private def ufSplitMixK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (seed mask : V i64) (k : V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %ns =l add %seed, 0x9e3779b97f4a7c15
    %t1 =l shr %ns, 30
    %t2 =l xor %ns, %t1
    %t3 =l mul %t2, 0xbf58476d1ce4e5b9
    %t4 =l shr %t3, 27
    %t5 =l xor %t3, %t4
    %t6 =l mul %t5, 0x94d049bb133111eb
    %t7 =l shr %t6, 31
    %z =l xor %t6, %t7
    %idx =l and %z, %mask
    ⟨k ns idx⟩
  }

private def ufBenchRunFn : Fn :=
  tqbe $uf_bench_run(%p:l, %cnt:l, %rounds:l, %use_inl:l) -> l {
    %zcnt =b ceql %cnt, 0
    jnz %zcnt, { ret 0 }, {
      %mask =l sub %cnt, 1
      %p2chk =l and %cnt, %mask
      %notp2 =b cnel %p2chk, 0
      jnz %notp2, { ret 0 }, {
        %pairs =l shr %cnt, 1
        %queries =l shl %cnt, 1
        loop @rlp(%remR:l = %rounds, %seed:l = 0x123456789abcdef0, %chk:l = 0) {
          %rdone =b ceql %remR, 0
          jnz %rdone, { ret %chk }, {
            loop @ilp(%i:l = 0) {
              %ilt =b cultl %i, %cnt
              jnz %ilt, {
                %ioff =l shl %i, 3
                %ia =l add %p, %ioff
                store %i, %ia
                %i1 =l add %i, 1
                continue @ilp(%i1)
              }, {
                loop @ulp(%remU:l = %pairs, %sU:l = %seed) {
                  %udone =b ceql %remU, 0
                  jnz %udone, {
                    loop @flp(%remF:l = %queries, %sF:l = %sU, %cF:l = %chk) {
                      %fdone =b ceql %remF, 0
                      jnz %fdone, {
                        %remR1 =l sub %remR, 1
                        continue @rlp(%remR1, %sF, %cF)
                      }, {
                        %nsF:l, %x:l <- ufSplitMixK(%sF, %mask)
                        %root =l call $find(%p, %x)
                        %cm =l mul %cF, 1315423911
                        %cF1 =l xor %cm, %root
                        %remF1 =l sub %remF, 1
                        continue @flp(%remF1, %nsF, %cF1)
                      }
                    }
                  }, {
                    %s1:l, %a:l <- ufSplitMixK(%sU, %mask)
                    %s2:l, %b:l <- ufSplitMixK(%s1, %mask)
                    %remU1 =l sub %remU, 1
                    %isinl =b cnel %use_inl, 0
                    jnz %isinl, {
                      call $unionInline(%p, %a, %b)
                      continue @ulp(%remU1, %s2)
                    }, {
                      call $union(%p, %a, %b)
                      continue @ulp(%remU1, %s2)
                    }
                  }
                }
              }
            }
          }
        }
      }
    }
  }
""",
                f"""private def emitOne (cfg : OptConfig) (alignFlag suite outPath : String) (fns : List Fn) : IO Unit := do
  let t0 ← IO.monoMsNow
  let dirs ← match Driver.compileFnsWith cfg {isa_expr} {legal_expr} fns with
    | .ok d => pure d
    | .error e => throw (IO.userError s!"compileFns {arch}/{{suite}}: {{e}}")
  let pr := if alignFlag == "no-loop-align" then
    (fun c => ({unaligned_fn}) ++ "\\n")
  else
    (fun c => ({aligned_fn} c) ++ "\\n")
  IO.FS.writeFile outPath (Driver.emitAsm pr fns dirs)
  IO.println s!"  emitted {arch}/{{suite}} ({{fns.length}} fns) in {{(← IO.monoMsNow) - t0}} ms"

def main (args : List String) : IO Unit := do
  let [suitesCsv, optSpec, alignFlag, lratPolicy, outDir] := args
    | throw (IO.userError "usage: EmitCensus <suites> <optSpec> <align> <lratPolicy> <outDir>")
  let cfg ← if optSpec == "default" then pure {{}} else
    match Driver.parseOptFlags {{}} optSpec with
    | .ok c => pure c
    | .error e => throw (IO.userError e)
  for s in suitesCsv.splitOn "," do
    if s.isEmpty then pure ()
    else if s == "Collatz" then
      emitOne cfg alignFlag s s!"{{outDir}}/collatz_qbe.s" (({{ fns := [collatzCheckFn, collatzSweepFn] }} : Module).optInline).fns
    else if s == "LRAT" then
      let fns := if lratPolicy == "b5" then (lratBytesModule.optInlinePolicy InlinePolicy.b5).fns else (lratBytesModule.optInline).fns
      emitOne cfg alignFlag s s!"{{outDir}}/lrat_qbe.s" fns
    else if s == "UnionFind" then
      emitOne cfg alignFlag s s!"{{outDir}}/unionfind_qbe.s" (ufFns ++ [ufBenchRunFn])
    else if s == "BigNum" then
      emitOne cfg alignFlag s s!"{{outDir}}/bignum_qbe.s" (bignumFiMod.optInline).fns
    else if s == "Arisca" then
      emitOne cfg alignFlag s s!"{{outDir}}/arisca_qbe.s" (ariscaFiMod.optInlinePolicy InlinePolicy.generic).fns
    else if s == "Bitblast" then
      emitOne cfg alignFlag s s!"{{outDir}}/bitblast_qbe.s" ((bitblastModule.optInlinePolicy InlinePolicy.generic).fns ++ [bv_solve_fi])
    else if s == "Cec" then
      emitOne cfg alignFlag s s!"{{outDir}}/cec_qbe.s" ((cecCoreModule.optInlinePolicy InlinePolicy.generic).fns ++ [cec_check_fi])
    else if s == "Kissat" then
      emitOne cfg alignFlag s s!"{{outDir}}/kissat_qbe.s" (kissatModule.optInlinePolicy kissatInlPolicy).fns
    else
      throw (IO.userError s!"unknown suite {{s}}")
""",
            ])
            emit_lean.write_text(emit_src, encoding="utf-8")

            probe_src = "\n".join([
                "import Lean",
                *[x for x in imports if x != "import LeanQbe.T.Notation"],
                "open Lean in",
                "#eval show CoreM Unit from do",
                '  for n in (← getEnv).header.moduleNames do IO.println s!"MOD {n}"',
                "",
            ])
            probe_lean.write_text(probe_src, encoding="utf-8")

            closure_out = _run(["lake", "env", "lean", str(probe_lean)], cwd=root, timeout=600.0).stdout
            mods = [ln[4:].strip() for ln in closure_out.splitlines() if ln.startswith("MOD ")]
            kir = root / ".lake/build/ir"

            emit_objs: list[str] = []
            cc_jobs: list[tuple[pathlib.Path, pathlib.Path, str]] = []
            missing_ir: list[str] = []
            for m in mods:
                if not m.startswith(("LeanQbe", "Kraken")):
                    continue
                rel = m.replace(".", "/")
                csrc = kir / f"{rel}.c"
                if csrc.is_file():
                    ko = emit_obj_dir / f"{m.replace('.', '_')}.o"
                    emit_objs.append(str(ko))
                    needs, digest = _csrc_needs_cc(csrc, ko)
                    if needs:
                        cc_jobs.append((csrc, ko, digest))
                else:
                    missing_ir.append(f"+{m}:c")

            if missing_ir:
                _run(
                    ["bash", str(root / "scripts/build_bounded.sh"), "-j", str(jobs), "-m", "24G", "-t", "600", "--wfail", *missing_ir],
                    cwd=root,
                    timeout=600.0,
                )
                emit_objs = []
                cc_jobs = []
                for m in mods:
                    if not m.startswith(("LeanQbe", "Kraken")):
                        continue
                    rel = m.replace(".", "/")
                    csrc = kir / f"{rel}.c"
                    ko = emit_obj_dir / f"{m.replace('.', '_')}.o"
                    emit_objs.append(str(ko))
                    needs, digest = _csrc_needs_cc(csrc, ko)
                    if needs:
                        cc_jobs.append((csrc, ko, digest))

            if cc_jobs:
                clean_env = {k: v for k, v in os.environ.items() if k not in ("CC", "LEAN_CC")}
                with ThreadPoolExecutor(max_workers=jobs) as ex:
                    futs = [
                        ex.submit(
                            _compile_csrc_o1,
                            "leanc",
                            csrc,
                            ko,
                            digest,
                            root,
                            clean_env,
                            600.0,
                        )
                        for csrc, ko, digest in cc_jobs
                    ]
                    for fut in futs:
                        fut.result()

            emit_c = emit_obj_dir / f"EmitCensus_{arch}.c"
            emit_o = emit_obj_dir / f"EmitCensus_{arch}.o"
            clean_env = {k: v for k, v in os.environ.items() if k not in ("CC", "LEAN_CC")}
            _run(["lake", "env", "lean", "-R", str(work_dir), "-c", str(emit_c), str(emit_lean)], cwd=root, timeout=600.0)
            _run(["leanc", "-c", "-O1", str(emit_c), "-o", str(emit_o)], cwd=root, env=clean_env, timeout=600.0)
            _run(["leanc", "-o", str(emit_bin), *emit_objs, str(emit_o)], cwd=root, env=clean_env, timeout=600.0)

        _run([
            str(emit_bin),
            ",".join(suites),
            opt_flags or "default",
            "no-loop-align" if no_loop_align else "align",
            lrat_policy,
            str(qbe_dir / arch),
        ], cwd=root, timeout=900.0)

        for s in suites:
            out[arch][s] = qbe_dir / arch / f"{s.lower()}_qbe.s"
    return out


def assemble_qbe_objs(
    arch: str,
    asm_map: dict[str, pathlib.Path],
    work_dir: pathlib.Path,
    jobs: int,
) -> dict[str, pathlib.Path]:
    """Assemble LeanQbe `.s` files into `.o` object files."""
    cc_bin = ac.find_cc(arch)
    obj_dir = work_dir / f"qbe_obj_{arch}"
    obj_dir.mkdir(parents=True, exist_ok=True)
    out: dict[str, pathlib.Path] = {}
    tasks: list[tuple[str, list[str], pathlib.Path]] = []
    for suite, s_path in asm_map.items():
        o_path = obj_dir / f"{suite.lower()}_qbe.o"
        out[suite] = o_path
        cmd = [cc_bin]
        if "clang" in pathlib.Path(cc_bin).name:
            cmd.append("-Wno-unused-command-line-argument")
        cmd.extend(["-c", str(s_path), "-o", str(o_path)])
        tasks.append((suite, cmd, o_path))
    with ThreadPoolExecutor(max_workers=jobs) as ex:
        futs = [ex.submit(_run, cmd) for _, cmd, _ in tasks]
        for fut in futs:
            fut.result()
    return out


def profile_suite(
    arch: str,
    suite: str,
    clang_spec: dict[str, Any],
    qbe_obj: pathlib.Path,
    qbe_asm: pathlib.Path,
) -> dict[str, Any]:
    """Run `asm_census` and `dup_edge_blocks` on one `(arch, suite)` pair."""
    c_rep = ac.census_files(
        clang_spec["objs"],
        arch=arch,
        include_fns=clang_spec["include_fns"],
        alias_map=clang_spec["alias_map"],
    )
    q_inc = UF_FNS_QBE if suite == "UnionFind" else (COLLATZ_FNS if suite == "Collatz" else None)
    q_rep = ac.census_files([qbe_obj], arch=arch, include_fns=q_inc)
    cmp_matched = ac.compare_reports(c_rep, q_rep, matched_only=True)
    cmp_all = ac.compare_reports(c_rep, q_rep, matched_only=False) if suite == "BigNum" else None

    q_layout_obj = deb.analyze_files([qbe_obj], arch=arch, include_fns=q_inc)
    c_layout_obj = deb.analyze_files(
        clang_spec["objs"],
        arch=arch,
        include_fns=clang_spec["include_fns"],
    )
    q_layout_asm = deb.analyze_files([qbe_asm], arch=arch, include_fns=q_inc)

    return {
        "suite": suite,
        "arch": arch,
        "matched": cmp_matched,
        "full_module": cmp_all,
        "leanqbe_layout_obj": q_layout_obj,
        "leanqbe_layout_asm": q_layout_asm,
        "clang_layout_obj": c_layout_obj,
    }


def run_profile(
    arches: list[str],
    suites: list[str],
    work_dir: pathlib.Path,
    jobs: int,
    opt_flags: str = "",
    no_loop_align: bool = False,
    lrat_policy: str = "b5",
    emit_bin_cache: pathlib.Path | None = None,
) -> dict[str, Any]:
    """Execute full dual-arch compilation + census + layout analysis."""
    t0 = time.time()
    qbe_asms = _emit_leanqbe_sources(
        ROOT, arches, suites, work_dir, jobs=jobs,
        opt_flags=opt_flags, no_loop_align=no_loop_align,
        lrat_policy=lrat_policy, emit_bin_cache=emit_bin_cache,
    )

    per_arch: dict[str, Any] = {}
    for arch in arches:
        clang_specs = _build_clang_suite_objs(ROOT, arch, suites, work_dir, jobs=jobs)
        qbe_objs = assemble_qbe_objs(arch, qbe_asms[arch], work_dir, jobs=jobs)
        suite_docs: dict[str, Any] = {}
        for s in suites:
            suite_docs[s] = profile_suite(
                arch, s, clang_specs[s], qbe_objs[s], qbe_asms[arch][s],
            )
        text_ratios = [
            suite_docs[s]["matched"]["text_ratio"]
            for s in suites
            if suite_docs[s]["matched"]["text_ratio"] is not None
        ]
        code_ratios = [
            suite_docs[s]["matched"]["code_ratio"]
            for s in suites
            if suite_docs[s]["matched"]["code_ratio"] is not None
        ]
        insn_ratios = [
            suite_docs[s]["matched"]["insn_ratio"]
            for s in suites
            if suite_docs[s]["matched"]["insn_ratio"] is not None
        ]
        per_arch[arch] = {
            "suites": suite_docs,
            "geomean_text_ratio": round(geomean(text_ratios), 4) if text_ratios else None,
            "geomean_code_ratio": round(geomean(code_ratios), 4) if code_ratios else None,
            "geomean_insn_ratio": round(geomean(insn_ratios), 4) if insn_ratios else None,
        }

    git_rev = _run(["git", "-C", str(ROOT), "rev-parse", "--short=9", "HEAD"]).stdout.strip()
    return {
        "schema_version": 1,
        "created_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "git_rev": git_rev,
        "arches": arches,
        "suites": suites,
        "opt_flags": opt_flags or "default",
        "no_loop_align": no_loop_align,
        "lrat_policy": lrat_policy,
        "elapsed_s": round(time.time() - t0, 2),
        "per_arch": per_arch,
    }


def format_dual_markdown(doc: dict[str, Any]) -> str:
    """Format the 8-suite dual-ISA census report as clean Markdown."""
    arches = doc["arches"]
    suites = doc["suites"]
    lines = [
        f"## 8-Suite Dual-Arch Static Assembly Census (`{doc['git_rev']}`)",
        "",
        f"- **Config:** `opt_flags={doc['opt_flags']}`, `no_loop_align={doc['no_loop_align']}`, `lrat_policy={doc['lrat_policy']}`",
        "",
    ]

    if "x86_64" in arches and "aarch64" in arches:
        x_s = doc["per_arch"]["x86_64"]["suites"]
        a_s = doc["per_arch"]["aarch64"]["suites"]
        lines.extend([
            "### 1. Summary Table (`.text` Bytes & Active Insns, Matched Functions)",
            "",
            "| Suite | Fns | x64 clang B | x64 QBE B | x64 B Ratio | x64 Insns Ratio | ARM64 clang B | ARM64 QBE B | ARM64 B Ratio | ARM64 Insns Ratio |",
            "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
        ])
        for s in suites:
            xm = x_s[s]["matched"]
            am = a_s[s]["matched"]
            xc, xq = xm["clang_total"], xm["leanqbe_total"]
            ac_, aq = am["clang_total"], am["leanqbe_total"]
            lines.append(
                f"| **{s}** | {xm['common_fn_count']} | {xc['text_bytes']:,} | {xq['text_bytes']:,} | "
                f"**{xm['text_ratio']:.3f}x** | {xm['insn_ratio']:.3f}x | "
                f"{ac_['text_bytes']:,} | {aq['text_bytes']:,} | "
                f"**{am['text_ratio']:.3f}x** | {am['insn_ratio']:.3f}x |"
            )
        xg_b = doc["per_arch"]["x86_64"]["geomean_text_ratio"]
        xg_i = doc["per_arch"]["x86_64"]["geomean_insn_ratio"]
        ag_b = doc["per_arch"]["aarch64"]["geomean_text_ratio"]
        ag_i = doc["per_arch"]["aarch64"]["geomean_insn_ratio"]
        lines.append(
            f"| **8-Suite Geomean** | - | - | - | **{xg_b:.3f}x** | **{xg_i:.3f}x** | - | - | **{ag_b:.3f}x** | **{ag_i:.3f}x** |"
        )
        lines.append("")

    for arch in arches:
        ad = doc["per_arch"][arch]
        lines.extend([
            f"### {arch} Detailed Breakdown (Geomean `.text`={ad['geomean_text_ratio']:.3f}x, Code={ad['geomean_code_ratio']:.3f}x, Insns={ad['geomean_insn_ratio']:.3f}x)",
            "",
        ])
        if arch == "x86_64":
            lines.extend([
                "| Suite | Fns | clang B | QBE B | B Ratio | NOP B | Spills+Rel (C/Q) | reg_mov (C/Q) | cmov+set (C/Q) | lea (C/Q) | SIMD (C/Q) | uncond_jmp (C/Q) | Tramp+CopyT | FallNOP B |",
                "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
            ])
            for s in suites:
                m = ad["suites"][s]["matched"]
                c, q = m["clang_total"], m["leanqbe_total"]
                lt = ad["suites"][s]["leanqbe_layout_obj"]["total"]
                lines.append(
                    f"| **{s}** | {m['common_fn_count']} | {c['text_bytes']:,} | {q['text_bytes']:,} | "
                    f"{m['text_ratio']:.3f}x | {q['nop_bytes']:,} | "
                    f"{c['stack_mem_ops']:,}/{q['stack_mem_ops']:,} | "
                    f"{c['reg_mov']:,}/{q['reg_mov']:,} | "
                    f"{c['cond_ops']:,}/{q['cond_ops']:,} | "
                    f"{c['lea']:,}/{q['lea']:,} | "
                    f"{c['simd_vec']:,}/{q['simd_vec']:,} | "
                    f"{c['uncond_br']:,}/{q['uncond_br']:,} | "
                    f"{lt['jump_trampolines']}+{lt['copy_trampolines']} | {lt['fallthrough_align_nop_bytes']:,} |"
                )
        else:
            lines.extend([
                "| Suite | Fns | clang B | QBE B | B Ratio | NOP B | LitPool B | Spills+Rel (C/Q) | reg_mov (C/Q) | csel+ccmp (C/Q) | add x16 / lit_ldr | Pair% (C/Q) | SIMD (C/Q) | Tramp+CopyT | FallNOP B |",
                "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
            ])
            for s in suites:
                m = ad["suites"][s]["matched"]
                c, q = m["clang_total"], m["leanqbe_total"]
                lt = ad["suites"][s]["leanqbe_layout_obj"]["total"]
                lines.append(
                    f"| **{s}** | {m['common_fn_count']} | {c['text_bytes']:,} | {q['text_bytes']:,} | "
                    f"{m['text_ratio']:.3f}x | {q['nop_bytes']:,} | {q['lit_pool_bytes']:,} | "
                    f"{c['stack_mem_ops']:,}/{q['stack_mem_ops']:,} | "
                    f"{c['reg_mov']:,}/{q['reg_mov']:,} | "
                    f"{c['cond_ops']:,}/{q['cond_ops']:,} | "
                    f"{q['add_x16']:,} / {q['pc_lit_ldr']:,} | "
                    f"{c['pair_slot_ratio']*100:.0f}%/{q['pair_slot_ratio']*100:.0f}% | "
                    f"{c['simd_vec']:,}/{q['simd_vec']:,} | "
                    f"{lt['jump_trampolines']}+{lt['copy_trampolines']} | {lt['fallthrough_align_nop_bytes']:,} |"
                )
        lines.append("")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Run dual-ISA 8-suite C0 assembly census (clang -O3 vs LeanQbe)."
    )
    ap.add_argument("--arch", default="both", help="x86_64|aarch64|both (default: both)")
    ap.add_argument("--suites", default="all", help="Comma-separated suites or 'all'")
    ap.add_argument("-j", "--jobs", type=int, default=min(16, os.cpu_count() or 8), help="Parallel compile workers")
    ap.add_argument("--opt-flags", default="", help="Optional LeanQbe --opt-flags spec (e.g. no-merge-rets)")
    ap.add_argument("--no-loop-align", action="store_true", help="Disable LeanQbe loop-header alignment")
    ap.add_argument("--lrat-policy", choices=["b5", "const40"], default="b5", help="LRAT inline policy")
    ap.add_argument("--work-dir", type=pathlib.Path, default=None, help="Keep intermediates in this directory")
    ap.add_argument("--emit-bin-cache", type=pathlib.Path, default=None, help="Reusable path for compiled EmitDualCensus")
    ap.add_argument("--out-json", type=pathlib.Path, default=None, help="Write JSON report")
    ap.add_argument("--out-md", type=pathlib.Path, default=None, help="Write Markdown report")
    ap.add_argument("--format", choices=["md", "json"], default="md", help="Stdout format")
    args = ap.parse_args(argv)

    arches = parse_arches(args.arch)
    suites = parse_suites(args.suites)

    if args.work_dir:
        wdir = args.work_dir.resolve()
        wdir.mkdir(parents=True, exist_ok=True)
        doc = run_profile(
            arches, suites, wdir, jobs=args.jobs,
            opt_flags=args.opt_flags, no_loop_align=args.no_loop_align,
            lrat_policy=args.lrat_policy, emit_bin_cache=args.emit_bin_cache,
        )
    else:
        with tempfile.TemporaryDirectory(prefix="c0_8suite_profile_") as td:
            doc = run_profile(
                arches, suites, pathlib.Path(td), jobs=args.jobs,
                opt_flags=args.opt_flags, no_loop_align=args.no_loop_align,
                lrat_policy=args.lrat_policy, emit_bin_cache=args.emit_bin_cache,
            )

    md_txt = format_dual_markdown(doc)
    if args.out_json:
        args.out_json.parent.mkdir(parents=True, exist_ok=True)
        args.out_json.write_text(json.dumps(doc, indent=2) + "\n", encoding="utf-8")
    if args.out_md:
        args.out_md.parent.mkdir(parents=True, exist_ok=True)
        args.out_md.write_text(md_txt + "\n", encoding="utf-8")

    if args.format == "json":
        print(json.dumps(doc, indent=2))
    else:
        print(md_txt)
    return 0


if __name__ == "__main__":
    sys.exit(main())
