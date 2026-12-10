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
import os
import pathlib
import subprocess
import sys
import tempfile
import time
from typing import Any

sys.dont_write_bytecode = True

PERF_DIR = pathlib.Path(__file__).resolve().parent
ROOT = PERF_DIR.parents[1]
for _p in (str(PERF_DIR), str(ROOT / "test/common")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import asm_census as ac  # noqa: E402
from bench_util import geomean, parse_arch_list as parse_arches  # noqa: E402
import dup_edge_blocks as deb  # noqa: E402
import link_native  # noqa: E402

SUNDANCE_CHECK_SUITE = "SundanceCheck"
CHECKCORE_EXT_SUITE = "CheckCoreExt"
SUITES_ALL: list[str] = [
    "Collatz", "LRAT", "UnionFind", "BigNum", "Arisca", "Bitblast", "Cec", "Kissat",
]
SUITES_WITH_SUNDANCE: list[str] = [*SUITES_ALL, SUNDANCE_CHECK_SUITE]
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
    "sundancecheck": SUNDANCE_CHECK_SUITE,
    "sundance_check": SUNDANCE_CHECK_SUITE,
    "sundance-check": SUNDANCE_CHECK_SUITE,
    "checkcore": CHECKCORE_EXT_SUITE,
    "checkcoreext": CHECKCORE_EXT_SUITE,
    "checkcore_ext": CHECKCORE_EXT_SUITE,
    "checkcore-ext": CHECKCORE_EXT_SUITE,
}

COLLATZ_FNS = {"collatz_check", "collatz_sweep"}
UF_FNS_QBE = {"find", "union", "unionInline", "uf_bench_run"}
UF_FNS_C = {"find", "uf_union_c", "unionInline", "uf_bench_run"}
UF_ALIAS = {"uf_union_c": "union"}

SUITE_MODS: dict[str, list[str]] = {
    "Collatz": ["LeanQbe.T.Examples.Native.Collatz"],
    "LRAT": ["LeanQbe.T.Examples.LratBytes.Spec.Lib.Module"],
    "UnionFind": ["LeanQbe.T.Examples.UnionFindProg"],
    "BigNum": ["LeanQbe.T.LeanLCNF.LcnfC0Full", "LeanQbe.T.Examples.FastInterp.BigNumFiPrepass"],
    "Arisca": ["LeanQbe.T.Examples.Arisca.Src.Module", "LeanQbe.T.Examples.FastInterp.AriscaFi"],
    "Bitblast": ["LeanQbe.T.Examples.Bitblast.Src.Full", "LeanQbe.T.Examples.FastInterp.BvFi"],
    "Cec": ["LeanQbe.T.Examples.Cec.Src.Module", "LeanQbe.T.Examples.FastInterp.CecFi"],
    "Kissat": ["LeanQbe.T.Examples.Kissat.Src.Full", "LeanQbe.T.Examples.Kissat.Src.InlPolicy"],
    SUNDANCE_CHECK_SUITE: ["LeanQbe.T.Examples.Sundance.Check.Full"],
    CHECKCORE_EXT_SUITE: ["LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia"],
}
ARCH_MODS: dict[str, list[str]] = {
    "x86_64": ["LeanQbe.T.Amd64.Isa", "LeanQbe.T.Amd64.PrintATTAlign"],
    "aarch64": ["LeanQbe.T.Arm64.Isa", "LeanQbe.T.Arm64.PrintAlign"],
}


def suite_build_targets(arches: list[str], suites: list[str] = SUITES_ALL) -> list[str]:
    targets = ["LeanQbe.T.MainInline", "LeanQbe.T.Driver"]
    for a in arches:
        targets.extend(ARCH_MODS[a])
    for s in suites:
        targets.extend(SUITE_MODS[s])
    return list(dict.fromkeys(targets))


def parse_suites(
    raw: str,
    *,
    include_sundance_check: bool = False,
    include_checkcore_ext: bool = False,
) -> list[str]:
    if raw.strip().lower() in ("all", "*"):
        out = list(SUITES_WITH_SUNDANCE if include_sundance_check else SUITES_ALL)
        if include_checkcore_ext and CHECKCORE_EXT_SUITE not in out:
            out.append(CHECKCORE_EXT_SUITE)
        return out
    out = []
    for tok in raw.split(","):
        k = tok.strip().lower()
        if not k:
            continue
        if k not in SUITE_KEYS:
            raise ValueError(
                f"Unknown suite '{tok}' (expected one of {', '.join([*SUITES_WITH_SUNDANCE, CHECKCORE_EXT_SUITE])})"
            )
        name = SUITE_KEYS[k]
        if name not in out:
            out.append(name)
    if include_sundance_check and SUNDANCE_CHECK_SUITE not in out:
        out.append(SUNDANCE_CHECK_SUITE)
    if include_checkcore_ext and CHECKCORE_EXT_SUITE not in out:
        out.append(CHECKCORE_EXT_SUITE)
    if not out:
        raise ValueError("No suites selected")
    return out


def _unescape_lean_c0_str(raw: str) -> str:
    return (
        raw.replace('\\"', '"')
        .replace("\\n", "\n")
        .replace("\\t", "\t")
        .replace("\\\\", "\\")
    )


def _c0_header_re():
    import re
    return re.compile(r'c0_header!\s+"([^"]+)"\s+"((?:\\.|[^"\\])*)"', re.S)


def _c0_block_re():
    import re
    return re.compile(
        r'(?:(?:sundance_c0!|grind_c0!|rt_r1_c0!|bitblast_c0!)(?:\s*\([^)]*\))?\s+([A-Za-z0-9_]+)'
        r'|(?:run_cmd\s+)?elabProjectC0(?:\s*\([^)]*\))?\s+`([A-Za-z0-9_]+))'
        r'\s+"((?:\\.|[^"\\])*)"',
        re.S,
    )


BITBLAST_CORE_LEAN_FILES: list[str] = [
    "LeanQbe/T/Examples/Bitblast/Src/Validate.lean",
    "LeanQbe/T/Examples/Bitblast/Src/Aig.lean",
    "LeanQbe/T/Examples/Bitblast/Src/Tseitin.lean",
    "LeanQbe/T/Examples/Bitblast/Src/OpsCore.lean",
    "LeanQbe/T/Examples/Bitblast/Src/OpsShiftMul.lean",
    "LeanQbe/T/Examples/Bitblast/Src/OpsDivCpop.lean",
    "LeanQbe/T/Examples/Bitblast/Src/Driver.lean",
]


def _extract_c0_headers(
    root: pathlib.Path, rel_files: list[str], inc_dir: pathlib.Path
) -> None:
    inc_dir.mkdir(parents=True, exist_ok=True)
    hdr_re = _c0_header_re()
    for rel in rel_files:
        hdr_txt = (root / rel).read_text(encoding="utf-8")
        for m in hdr_re.finditer(hdr_txt):
            (inc_dir / m.group(1)).write_text(
                f"#pragma once\n{_unescape_lean_c0_str(m.group(2))}\n", encoding="utf-8"
            )


def _extract_bn_c0(
    root: pathlib.Path, wanted_bn: set[str], dest: pathlib.Path
) -> pathlib.Path:
    import re

    if dest.is_file():
        return dest
    blk_re = _c0_block_re()
    r1_txt = (root / "LeanQbe/T/LeanLCNF/LcnfC0BigNum.lean").read_text(encoding="utf-8")
    r1_m = blk_re.search(r1_txt)
    if not r1_m:
        raise RuntimeError("Failed to locate rt_r1_c0! block in LcnfC0BigNum.lean")
    r1_body = _unescape_lean_c0_str(r1_m.group(3))
    fn_re = re.compile(
        r"^(?:u64|i64|u32|i32|void|bool)\s+(bn_[A-Za-z0-9_]+)\s*\([^)]*\)\s*\{", re.M
    )
    kept = ['#include "c0.h"\n']
    seen_bn: set[str] = set()
    for fm in fn_re.finditer(r1_body):
        fn_name = fm.group(1)
        if fn_name not in wanted_bn:
            continue
        seen_bn.add(fn_name)
        pos = fm.end() - 1
        depth = 0
        while pos < len(r1_body):
            if r1_body[pos] == "{":
                depth += 1
            elif r1_body[pos] == "}":
                depth -= 1
                if depth == 0:
                    pos += 1
                    break
            pos += 1
        kept.append(r1_body[fm.start() : pos])
    missing = wanted_bn - seen_bn
    if missing:
        raise RuntimeError(f"Missing BigNum functions in LcnfC0BigNum.lean: {sorted(missing)}")
    dest.write_text("\n\n".join(kept) + "\n", encoding="utf-8")
    return dest


def _dump_c0_tu(
    root: pathlib.Path,
    rel_files: list[str],
    dest: pathlib.Path,
    *,
    only_blocks: dict[str, set[str]] | None = None,
    drop_fns: set[str] | None = None,
    weak_fn_prefix: str | None = None,
) -> pathlib.Path:
    import re

    if dest.is_file():
        return dest
    blk_re = _c0_block_re()
    fn_def_re = re.compile(
        r"^(?:u64|i64|u32|i32|u8|i8|void|bool)\s+([A-Za-z0-9_]+)\s*\([^;{}]*\)\s*\{", re.M
    )
    parts = ['#include "c0.h"\n']
    for rel in rel_files:
        txt = (root / rel).read_text(encoding="utf-8")
        allowed = only_blocks.get(rel) if only_blocks else None
        matched = 0
        for bm in blk_re.finditer(txt):
            bname = bm.group(1) or bm.group(2)
            if allowed is not None and bname not in allowed:
                continue
            matched += 1
            body = _unescape_lean_c0_str(bm.group(3))
            if drop_fns:
                for dfn in drop_fns:
                    pat = re.compile(
                        rf"^(?:u64|i64|u32|i32|u8|i8|void|bool)\s+{re.escape(dfn)}\s*\([^;{{}}]*\)\s*\{{",
                        re.M,
                    )
                    dm = pat.search(body)
                    if dm:
                        pos = dm.end() - 1
                        depth = 0
                        while pos < len(body):
                            if body[pos] == "{":
                                depth += 1
                            elif body[pos] == "}":
                                depth -= 1
                                if depth == 0:
                                    pos += 1
                                    break
                            pos += 1
                        body = body[: dm.start()] + body[pos:]
            if weak_fn_prefix and rel in BITBLAST_CORE_LEAN_FILES:
                pragmas = [
                    f"#pragma weak {fm.group(1)}"
                    for fm in fn_def_re.finditer(body)
                    if fm.group(1).startswith(weak_fn_prefix)
                ]
                if pragmas:
                    body = "\n".join(pragmas) + "\n" + body
            parts.append(f"/* {rel}:{bname} */\n{body}\n")
        if matched == 0:
            raise RuntimeError(f"Failed to extract C0 block(s) from {rel} (allowed={allowed})")
    dest.write_text("\n".join(parts), encoding="utf-8")
    return dest


def extract_sundance_check_c0(
    root: pathlib.Path, out_dir: pathlib.Path
) -> tuple[pathlib.Path, list[pathlib.Path]]:
    """Extract pure C99 C0 TUs for `sundanceCheckModule` (145 verified functions)."""
    inc_dir = out_dir / "sundance_chk_inc"
    _extract_c0_headers(root, ["LeanQbe/T/Examples/Sundance/Check/Header.lean"], inc_dir)
    bn_c = _extract_bn_c0(
        root,
        {"bn_trim", "bn_copy", "bn_zero", "bn_cmp_fixed", "bn_cmp", "bn_add", "bn_mul"},
        out_dir / "sundance_chk_bn.c",
    )
    sub_c = _dump_c0_tu(
        root,
        [
            "LeanQbe/T/Examples/GrindCheckers/CC/Program.lean",
            "LeanQbe/T/Examples/GrindCheckers/Linarith/LfkProgram.lean",
            "LeanQbe/T/Examples/GrindCheckers/Linarith/OrderProgram.lean",
            "LeanQbe/T/Examples/GrindCheckers/BvPoly/Program.lean",
        ],
        out_dir / "sundance_chk_sub.c",
    )
    chk_c = _dump_c0_tu(
        root,
        [
            "LeanQbe/T/Examples/Sundance/Check/Validate.lean",
            "LeanQbe/T/Examples/Sundance/Check/Rules.lean",
            "LeanQbe/T/Examples/Sundance/Check/SubCcLfk.lean",
            "LeanQbe/T/Examples/Sundance/Check/SubBvpLrat.lean",
            "LeanQbe/T/Examples/Sundance/Check/Full.lean",
        ],
        out_dir / "sundance_chk_core.c",
    )
    return inc_dir, [root / "bench/fastinterp/lrat_bytes_c.c", bn_c, sub_c, chk_c]


def extract_checkcore_ext_c0(
    root: pathlib.Path, out_dir: pathlib.Path
) -> tuple[pathlib.Path, list[pathlib.Path]]:
    """Extract pure C99 C0 TUs for unified `checkCoreExtMod` (`cpc_check_sundance_core_bytes`)."""
    inc_dir = out_dir / "checkcore_ext_inc"
    _extract_c0_headers(
        root,
        [
            "LeanQbe/T/Examples/Cpc/CheckCore/Src/Header.lean",
            "LeanQbe/T/Examples/Cpc/CheckCore/Src/RulesHeader.lean",
            "LeanQbe/T/Examples/Bitblast/Src/Header.lean",
        ],
        inc_dir,
    )
    bn_c = _extract_bn_c0(
        root,
        {
            "bn_trim", "bn_copy", "bn_zero", "bn_cmp_fixed", "bn_cmp",
            "bn_add", "bn_add_one", "bn_sub", "bn_mul", "bn_divmod",
        },
        out_dir / "checkcore_ext_bn.c",
    )
    sub_c = _dump_c0_tu(
        root,
        [
            "LeanQbe/T/Examples/GrindCheckers/CC/Program.lean",
            "LeanQbe/T/Examples/GrindCheckers/Linarith/LfkProgram.lean",
            "LeanQbe/T/Examples/GrindCheckers/Linarith/OrderProgram.lean",
            "LeanQbe/T/Examples/GrindCheckers/BvPoly/Program.lean",
            "LeanQbe/T/Examples/GrindCheckers/AC/Program.lean",
            "LeanQbe/T/Examples/GrindCheckers/Cutsat/ProgramFast.lean",
            "LeanQbe/T/Examples/GrindCheckers/Cutsat/ProgramBn.lean",
            "LeanQbe/T/Examples/GrindCheckers/CommRing/MonProg.lean",
            "LeanQbe/T/Examples/GrindCheckers/CommRing/Bv64Prog.lean",
            "LeanQbe/T/Examples/GrindCheckers/CommRing/IntProg.lean",
            *BITBLAST_CORE_LEAN_FILES,
        ],
        out_dir / "checkcore_ext_sub.c",
        drop_fns={"bv_solve_bytes"},
        weak_fn_prefix="bv_",
    )
    # Guard against duplicate `cpc_dispatch_rule`: skip `DispatchFail.cpc_replay_dispatch_fail`
    # and `CtrlEntry.cpc_replay_ctrl_entry` in `Replay.lean` (`SubAcCrpLia.lean` defines it).
    chk_c = _dump_c0_tu(
        root,
        [
            "LeanQbe/T/Examples/Cpc/CheckCore/Src/Validate.lean",
            "LeanQbe/T/Examples/Cpc/CheckCore/Src/ValidateExt.lean",
            "LeanQbe/T/Examples/Cpc/CheckCore/Src/Rules.lean",
            "LeanQbe/T/Examples/Cpc/CheckCore/Src/SubCcLfk.lean",
            "LeanQbe/T/Examples/Cpc/CheckCore/Src/SubBvpLrat.lean",
            "LeanQbe/T/Examples/Cpc/CheckCore/Src/SubArt.lean",
            "LeanQbe/T/Examples/Cpc/CheckCore/Src/Replay.lean",
            "LeanQbe/T/Examples/Cpc/CheckCore/Src/SubAcCrpLia.lean",
        ],
        out_dir / "checkcore_ext_core.c",
        only_blocks={"LeanQbe/T/Examples/Cpc/CheckCore/Src/Replay.lean": {"cpc_replay"}},
    )
    return inc_dir, [root / "bench/fastinterp/lrat_bytes_c.c", bn_c, sub_c, chk_c]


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

    if SUNDANCE_CHECK_SUITE in suites:
        sc_inc, sc_srcs = extract_sundance_check_c0(root, ext_dir)
        sc_objs: list[pathlib.Path] = []
        for src in sc_srcs:
            obj = c_dir / f"sundancechk_{src.stem}.o"
            sc_objs.append(obj)
            tasks.append((
                f"sundancechk_{src.stem}",
                [cc_bin, *c0_flags, "-Wno-unused-function", f"-I{sc_inc}", "-c", str(src), "-o", str(obj)],
                obj,
            ))
        suite_specs[SUNDANCE_CHECK_SUITE] = {"objs": sc_objs, "include_fns": None, "alias_map": None}

    if CHECKCORE_EXT_SUITE in suites:
        cc_inc, cc_srcs = extract_checkcore_ext_c0(root, ext_dir)
        cc_objs: list[pathlib.Path] = []
        for src in cc_srcs:
            obj = c_dir / f"checkcoreext_{src.stem}.o"
            cc_objs.append(obj)
            tasks.append((
                f"checkcoreext_{src.stem}",
                [cc_bin, *c0_flags, "-Wno-unused-function", f"-I{cc_inc}", "-c", str(src), "-o", str(obj)],
                obj,
            ))
        suite_specs[CHECKCORE_EXT_SUITE] = {"objs": cc_objs, "include_fns": None, "alias_map": None}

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

    has_sundance = SUNDANCE_CHECK_SUITE in suites
    has_checkcore = CHECKCORE_EXT_SUITE in suites
    emit_suite_universe = list(SUITES_WITH_SUNDANCE if has_sundance else SUITES_ALL)
    if has_checkcore and CHECKCORE_EXT_SUITE not in emit_suite_universe:
        emit_suite_universe.append(CHECKCORE_EXT_SUITE)
    stem_sfx = f"{'9' if has_sundance else ''}{'Ext' if has_checkcore else ''}"
    emit_stem = f"EmitCensus{stem_sfx}"
    unique_targets = suite_build_targets(arches, emit_suite_universe)
    need_build = False
    for arch in arches:
        eb = (
            emit_bin_cache.parent / f"{emit_bin_cache.name}{stem_sfx}_{arch}"
            if emit_bin_cache is not None
            else work_dir / "bin" / f"{emit_stem}_{arch}"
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
            emit_bin = emit_bin_cache.parent / f"{emit_bin_cache.name}{stem_sfx}_{arch}"
        else:
            emit_bin = work_dir / "bin" / f"{emit_stem}_{arch}"
        emit_bin.parent.mkdir(parents=True, exist_ok=True)

        if not emit_bin.is_file():
            emit_lean = work_dir / f"{emit_stem}_{arch}.lean"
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
                *(["import LeanQbe.T.Examples.Sundance.Check.Full"] if has_sundance else []),
                *(["import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia"] if has_checkcore else []),
            ]
            sundance_open = [
                *(["open LeanQbe.T.Examples.Sundance.Check"] if has_sundance else []),
                *(["open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia"] if has_checkcore else []),
            ]
            sundance_branch = (
                '    else if s == "SundanceCheck" then\n'
                '      emitOne cfg alignFlag s s!"{outDir}/sundancecheck_qbe.s" '
                "(sundanceCheckModule.optInlinePolicy InlinePolicy.generic).fns\n"
                if has_sundance
                else ""
            )
            checkcore_branch = (
                '    else if s == "CheckCoreExt" then\n'
                '      emitOne cfg alignFlag s s!"{outDir}/checkcoreext_qbe.s" '
                "(checkCoreExtMod.optInlinePolicy InlinePolicy.generic).fns\n"
                if has_checkcore
                else ""
            )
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
                *sundance_open,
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
{sundance_branch}{checkcore_branch}    else
      throw (IO.userError s!"unknown suite {{s}}")
""",
            ])
            emit_lean.write_text(emit_src, encoding="utf-8")
            link_native.link_executables(
                root,
                emit_bin.parent,
                [(emit_bin.name, str(emit_lean))],
                obj_dir=emit_obj_dir,
                skip_build=False,
                use_build_bounded=True,
                jobs=jobs,
            )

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
    """Format the 8-suite (or 9-suite with SundanceCheck) dual-ISA census report as Markdown."""
    arches = doc["arches"]
    suites = doc["suites"]
    suite_tag = "9-Suite" if (len(suites) == 9 and SUNDANCE_CHECK_SUITE in suites) else "8-Suite"
    lines = [
        f"## {suite_tag} Dual-Arch Static Assembly Census (`{doc['git_rev']}`)",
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
            f"| **{suite_tag} Geomean** | - | - | - | **{xg_b:.3f}x** | **{xg_i:.3f}x** | - | - | **{ag_b:.3f}x** | **{ag_i:.3f}x** |"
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
    ap.add_argument(
        "--include-sundance-check",
        action="store_true",
        help="Include optional 9th C0 suite SundanceCheck (default: off)",
    )
    ap.add_argument(
        "--include-checkcore-ext",
        action="store_true",
        help="Include optional unified 292-fn CheckCoreExt suite (default: off)",
    )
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
    suites = parse_suites(
        args.suites,
        include_sundance_check=args.include_sundance_check,
        include_checkcore_ext=args.include_checkcore_ext,
    )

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
