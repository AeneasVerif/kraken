# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 LeanQbe Contributors
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
"""Lazy, content-hashed PIC compiler & cache manager for `pybrep_query`.

Compiles:
  1. A symbol-isolated `-fPIC` static archive `libflint_vr_pic_<hash>.a` from
     LeanQbe-verified FLINT C0 sources (`QqbarCert` + `Groebner`) plus the
     `flint_valid_range`, `flint_solve`, and `brep_dm_owen` C11 runtimes using
     `ld -r` + `objcopy --keep-global-symbols`, keeping ONLY the 12 public
     entrypoints (4 `flint_vr_*` + 6 `flint_solve_*`/`flint_nf_*` + 2
     `brep_dm_*`, or 4 when `flint_solve` sources are absent) — guaranteeing
     zero `bi_*`/`br_*` symbol collisions.
  2. The shared library `libpybrep_bridge_<hash>.so` linking `brep_exact_core.c`,
     `constraints_solve.c`, `pybrep_bridge.c`, `pybrep_bridge_v02.c`,
     `pybrep_bridge_v03.c`, `pybrep_bridge_wp3d.c`, all 7 verified x86-64
     objects (when enabled), and `libflint_vr_pic_<hash>.a`.

All build intermediates and outputs live strictly under a UID-scoped cache
directory (`Path(tempfile.gettempdir()) / f"pybrep_query_cache_{os.getuid()}"`,
mode `0o700`, or `PYBREP_CACHE_DIR` outside the repository tree).
"""

from __future__ import annotations

import concurrent.futures
import hashlib
import importlib.util
import os
import platform
import shutil
import stat
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

PYTHON_DIR = Path(__file__).resolve().parent
QUERY_DIR = PYTHON_DIR.parent
QUERY_RUNTIME_DIR = QUERY_DIR / "runtime"
BREP_DIR = QUERY_DIR.parent
BREP_RUNTIME_DIR = BREP_DIR / "runtime"

CACHE_DIR = Path(tempfile.gettempdir()) / f"pybrep_query_cache_{os.getuid()}"
BUILD_SCHEMA_VERSION = "pybrep_bridge_v10"
MAX_COMPILE_WORKERS = 4

VERIFIED_X64_TARGETS: tuple[tuple[str, str, str], ...] = (
    (
        "pure_gpr_full",
        "verified_brep_pure_gpr_full_x64",
        "LeanQbe/T/Examples/BRep/Amd64/NativeBRepPureGprFull.lean",
    ),
    (
        "constraints_solve",
        "verified_brep_constraints_solve_x64",
        "LeanQbe/T/Examples/BRep/Query/Amd64/NativeConstraintsSolve.lean",
    ),
    (
        "step_export",
        "verified_brep_step_export_x64",
        "LeanQbe/T/Examples/BRep/Amd64/NativeBRepStepExport.lean",
    ),
    (
        "validmap2d_cert",
        "verified_brep_validmap2d_cert_x64",
        "LeanQbe/T/Examples/BRep/Amd64/NativeValidMap2DCert.lean",
    ),
    (
        "slvs1_krawczyk",
        "verified_slvs1_krawczyk_x64",
        "LeanQbe/T/Examples/NumOpt/Amd64/NativeSlvs1Krawczyk.lean",
    ),
    (
        "rur_nfp",
        "verified_brep_rur_nfp_x64",
        "LeanQbe/T/Examples/BRep/Amd64/NativeBRepRurNfp.lean",
    ),
    (
        "slvs2_krawczyk",
        "verified_slvs2_krawczyk_x64",
        "LeanQbe/T/Examples/NumOpt/Amd64/NativeSlvs2Krawczyk.lean",
    ),
)

STEP_VERIFY_X64_TARGET: tuple[str, str, str] = (
    "step_verify",
    "verified_brep_step_verify_x64",
    "LeanQbe/T/Examples/BRep/Amd64/NativeBRepStepVerify.lean",
)

PROFILE_PROD_X64_TARGET: tuple[str, str, str] = (
    "profile_prod",
    "verified_brep_profile_prod_x64",
    "LeanQbe/T/Examples/BRep/Amd64/NativeBRepProfileProd.lean",
)

ANALYTIC_TOTAL_X64_TARGET: tuple[str, str, str] = (
    "analytic_total",
    "verified_brep_analytic_total_x64",
    "LeanQbe/T/Examples/BRep/Amd64/NativeBRepAnalyticTotal.lean",
)

QUADRIC_CSG_PROD_X64_TARGET: tuple[str, str, str] = (
    "quadric_csg_prod",
    "verified_brep_quadric_csg_prod_x64",
    "LeanQbe/T/Examples/BRep/Amd64/NativeBRepQuadricCsgProd.lean",
)

ALL_VERIFIED_X64_TARGETS: tuple[tuple[str, str, str], ...] = (
    *VERIFIED_X64_TARGETS,
    STEP_VERIFY_X64_TARGET,
    PROFILE_PROD_X64_TARGET,
    ANALYTIC_TOTAL_X64_TARGET,
    QUADRIC_CSG_PROD_X64_TARGET,
)

VERIFIED_X64_C0_SOURCES: tuple[str, ...] = (
    "LeanQbe/T/Examples/BRep/Src/PureGprFull.lean",
    "LeanQbe/T/Examples/BRep/Src/Tier0.lean",
    "LeanQbe/T/Examples/BRep/Src/CertCheck.lean",
    "LeanQbe/T/Examples/BRep/Src/CertCheckV2.lean",
    "LeanQbe/T/Examples/BRep/Src/PointInFace.lean",
    "LeanQbe/T/Examples/BRep/Src/QuadricSurf.lean",
    "LeanQbe/T/Examples/BRep/Src/UvArrange.lean",
    "LeanQbe/T/Examples/BRep/Src/ShellExport.lean",
    "LeanQbe/T/Examples/BRep/Src/TopoName.lean",
    "LeanQbe/T/Examples/BRep/Src/StepExport.lean",
    "LeanQbe/T/Examples/BRep/Src/StepVerify.lean",
    "LeanQbe/T/Examples/BRep/Src/ProfileProd.lean",
    "LeanQbe/T/Examples/BRep/Src/AnalyticTotal.lean",
    "LeanQbe/T/Examples/BRep/Src/QuadricCsgProd.lean",
    "LeanQbe/T/Examples/BRep/Src/NumFieldPrim.lean",
    "LeanQbe/T/Examples/BRep/Src/RurNfpMod.lean",
    "LeanQbe/T/Examples/BRep/Query/Src/ConstraintsSolve.lean",
    "LeanQbe/T/Examples/BRep/Query/Src/ValidMap2DCert.lean",
    "LeanQbe/T/Examples/BRep/Query/Src/RurCheck.lean",
    "LeanQbe/T/Examples/NumOpt/Slvs/Src/KrawczykCheck.lean",
    "LeanQbe/T/Examples/NumOpt/Slvs/Src/Slvs2KrawczykCheck.lean",
    "LeanQbe/T/Examples/NumOpt/Slvs/Src/c0/slvs2_krawczyk_checker.h",
    "LeanQbe/T/Examples/Flint/Src/FmpqPoly.lean",
    "LeanQbe/T/Examples/Flint/Src/QqbarRoots.lean",
)

FLINT_VR_EXPORTED_SYMS = (
    "flint_vr_isolate_factors_i64",
    "flint_vr_isolate_poly_i64",
    "flint_vr_check_ideal_mem_i64",
    "flint_vr_buchberger_elim_i64",
)

FLINT_SOLVE_EXPORTED_SYMS = (
    "flint_solve_system",
    "flint_solve_result_free",
    "flint_nf_join_primitive",
    "flint_nf_join_free",
    "flint_nf_eval_sign",
    "flint_solve_check_rur_cert",
)

BREP_DM_OWEN_EXPORTED_SYMS = (
    "brep_dm_solve_system",
    "brep_dm_check_rur_cert_sparse",
)

FLINT_EXPORTED_SYMS = FLINT_VR_EXPORTED_SYMS + FLINT_SOLVE_EXPORTED_SYMS

FLINT_SOLVE_C_SOURCES = (
    "flint_solve_nf.c",
    "flint_solve_gb.c",
    "flint_solve_rur.c",
    "flint_solve.c",
)

FLINT_HEADERS = (
    ("c0_std_bignum.h", "bignum", "BigInt.lean", 'c0_header! "c0_std_bignum.h" '),
    ("flint_types.h", "flint", "Header.lean", 'c0_header! "flint_types.h" '),
    ("flint_poly_types.h", "flint", "PolyHeader.lean", 'c0_header! "flint_poly_types.h" '),
    ("flint_arb_types.h", "flint", "ArbHeader.lean", 'c0_header! "flint_arb_types.h" '),
    ("flint_qqbar_types.h", "flint", "QqbarHeader.lean", 'c0_header! "flint_qqbar_types.h" '),
)

FLINT_UNITS = (
    ("Mag", "flint_c0! flintMag "),
    ("Arf", "flint_c0! flintArf "),
    ("Arb", "flint_c0! flintArb "),
    ("Acb", "flint_c0! flintAcb "),
    ("FmpzPoly", "flint_c0! flintFmpzPoly "),
    ("FmpqPoly", "flint_c0! flintFmpqPoly "),
    ("FmpqMat", "flint_c0! flintFmpqMat "),
    ("FmpzMpoly", "flint_c0! flintFmpzMpoly "),
    ("Groebner", "flint_c0! flintGroebner "),
    ("Qqbar", "flint_c0! flintQqbar "),
    ("QqbarRoots", "flint_c0! flintQqbarRoots "),
    ("QqbarCert", "flint_c0! flintQqbarCert "),
)

_LAST_BUILD_INFO: dict[str, Any] = {}


def detect_repo_root() -> Path:
    """Resolve the repository root dynamically relative to this file."""
    for p in PYTHON_DIR.parents:
        if (p / "LeanQbe" / "T" / "Examples" / "Flint" / "Src").is_dir():
            return p
    return BREP_DIR.parents[3]


def has_flint_solve_sources() -> bool:
    """Return True iff `flint_solve.h`, `flint_solve_internal.h`, and all 4 C sources exist."""
    needed = ["flint_solve.h", "flint_solve_internal.h", *FLINT_SOLVE_C_SOURCES]
    return all((QUERY_RUNTIME_DIR / name).is_file() for name in needed)


def has_dm_owen_sources() -> bool:
    """Return True iff `brep_dm_owen.h` and `brep_dm_owen.c` exist in `Query/runtime`."""
    return (QUERY_RUNTIME_DIR / "brep_dm_owen.h").is_file() and (
        QUERY_RUNTIME_DIR / "brep_dm_owen.c"
    ).is_file()


def _ensure_secure_cache_dir(target: Path, repo_root: Path) -> Path:
    """Validate and create a UID-owned `0o700` non-symlink cache directory outside `repo_root`."""
    uid = os.getuid()
    repo_resolved = repo_root.resolve()

    if target.exists() or target.is_symlink():
        st = os.lstat(target)
        if stat.S_ISLNK(st.st_mode):
            raise PermissionError(f"Refusing symlink cache directory: {target}")
        if not stat.S_ISDIR(st.st_mode):
            raise ValueError(f"Cache path is not a directory: {target}")
        if st.st_uid != uid:
            raise PermissionError(
                f"Refusing cache directory owned by uid {st.st_uid} (expected {uid}): {target}"
            )
        if st.st_mode & 0o077:
            os.chmod(target, 0o700)
        resolved = target.resolve()
        if resolved == repo_resolved or resolved.is_relative_to(repo_resolved):
            raise ValueError(f"Refusing cache directory inside repository tree: {target}")
        return resolved

    candidate_resolved = target.resolve()
    if candidate_resolved == repo_resolved or candidate_resolved.is_relative_to(repo_resolved):
        raise ValueError(f"Refusing cache directory inside repository tree: {target}")

    os.makedirs(target, mode=0o700, exist_ok=True)
    st = os.lstat(target)
    if stat.S_ISLNK(st.st_mode) or not stat.S_ISDIR(st.st_mode) or st.st_uid != uid:
        raise PermissionError(f"Cache directory failed post-create ownership check: {target}")
    if st.st_mode & 0o077:
        os.chmod(target, 0o700)
    return target.resolve()


def resolve_cache_dir(repo_root: Path | None = None) -> Path:
    """Resolve and secure the active build cache directory (`PYBREP_CACHE_DIR` or UID-scoped `/tmp`)."""
    root = detect_repo_root() if repo_root is None else repo_root
    env_dir = os.environ.get("PYBREP_CACHE_DIR", "").strip()
    target = (
        Path(env_dir).expanduser()
        if env_dir
        else Path(tempfile.gettempdir()) / f"pybrep_query_cache_{os.getuid()}"
    )
    return _ensure_secure_cache_dir(target, root)


def _load_flint_extractors() -> tuple[Any, Any]:
    """Import `extract_c0_str` and `extract_bn_prims` from `../runtime/build_flint_vr.py`
    without writing bytecode inside the repository tree."""
    builder_path = QUERY_RUNTIME_DIR / "build_flint_vr.py"
    if not builder_path.is_file():
        raise FileNotFoundError(f"Missing FLINT builder script: {builder_path}")
    prev_dont_write = sys.dont_write_bytecode
    sys.dont_write_bytecode = True
    try:
        spec = importlib.util.spec_from_file_location("_pybrep_flint_vr_builder", builder_path)
        if spec is None or spec.loader is None:
            raise RuntimeError(f"Could not create module spec for {builder_path}")
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        return mod.extract_c0_str, mod.extract_bn_prims
    finally:
        sys.dont_write_bytecode = prev_dont_write


def _hash_files(tag: str, paths: list[Path]) -> str:
    h = hashlib.sha256()
    h.update(BUILD_SCHEMA_VERSION.encode("utf-8"))
    h.update(b"\0")
    h.update(tag.encode("utf-8"))
    for p in paths:
        h.update(b"\0")
        h.update(p.name.encode("utf-8"))
        h.update(b"\0")
        h.update(p.read_bytes())
    return h.hexdigest()[:16]


def _run_cmd(cmd: list[str]) -> subprocess.CompletedProcess[str]:
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        msg = (
            f"Command failed (rc={proc.returncode}): {' '.join(cmd)}\n"
            f"--- stdout ---\n{proc.stdout}\n--- stderr ---\n{proc.stderr}"
        )
        raise RuntimeError(msg)
    return proc


def _flint_source_paths(repo_root: Path, include_solve: bool) -> list[Path]:
    flint_src = repo_root / "LeanQbe" / "T" / "Examples" / "Flint" / "Src"
    bignum_src = repo_root / "LeanQbe" / "T" / "Std" / "BigNum" / "Src"
    lcnf_bn = repo_root / "LeanQbe" / "T" / "LeanLCNF" / "LcnfC0BigNum.lean"
    c0_h = repo_root / "LeanQbe" / "T" / "Frontend" / "C0" / "c0.h"

    paths: list[Path] = [
        c0_h,
        lcnf_bn,
        bignum_src / "BigInt.lean",
        bignum_src / "BigRat.lean",
        QUERY_RUNTIME_DIR / "flint_valid_range.h",
        QUERY_RUNTIME_DIR / "flint_valid_range.c",
        QUERY_RUNTIME_DIR / "build_flint_vr.py",
    ]
    if include_solve:
        paths.append(QUERY_RUNTIME_DIR / "flint_solve.h")
        paths.append(QUERY_RUNTIME_DIR / "flint_solve_internal.h")
        for src_name in FLINT_SOLVE_C_SOURCES:
            paths.append(QUERY_RUNTIME_DIR / src_name)
        if has_dm_owen_sources():
            paths.append(QUERY_RUNTIME_DIR / "brep_dm_owen.h")
            paths.append(QUERY_RUNTIME_DIR / "brep_dm_owen.c")
    for _, kind, fname, _ in FLINT_HEADERS:
        if kind == "flint":
            paths.append(flint_src / fname)
    for unit, _ in FLINT_UNITS:
        paths.append(flint_src / f"{unit}.lean")
    return paths


def ensure_flint_vr_pic_archive(
    force: bool = False,
    rur_nfp_obj: Path | None = None,
    use_asan: bool = False,
) -> tuple[Path, str]:
    """Build or return cached symbol-isolated `-fPIC` `libflint_vr_pic_<hash>.a`."""
    repo_root = detect_repo_root()
    cache_dir = resolve_cache_dir(repo_root)
    include_solve = has_flint_solve_sources()
    include_dm = include_solve and has_dm_owen_sources()
    exported_syms = (
        (FLINT_EXPORTED_SYMS + BREP_DM_OWEN_EXPORTED_SYMS)
        if include_dm
        else (FLINT_EXPORTED_SYMS if include_solve else FLINT_VR_EXPORTED_SYMS)
    )
    use_rur_x64 = include_solve and rur_nfp_obj is not None and rur_nfp_obj.is_file()
    dm_suffix = "_dm" if include_dm else ""
    base_tag = (
        (f"flint_vr_solve{dm_suffix}_rurx64_pic_O2" if use_rur_x64 else f"flint_vr_solve{dm_suffix}_pic_O2")
        if include_solve
        else "flint_vr_pic_O2"
    )
    tag = f"{base_tag}_asan" if use_asan else base_tag
    src_paths = _flint_source_paths(repo_root, include_solve=include_solve)
    if use_rur_x64 and rur_nfp_obj is not None:
        src_paths.append(rur_nfp_obj)
    flint_hash = _hash_files(tag, src_paths)

    archive_path = cache_dir / f"libflint_vr_pic_{flint_hash}.a"
    if archive_path.is_file() and not force:
        return archive_path, flint_hash

    extract_c0_str, extract_bn_prims = _load_flint_extractors()
    flint_src = repo_root / "LeanQbe" / "T" / "Examples" / "Flint" / "Src"
    bignum_src = repo_root / "LeanQbe" / "T" / "Std" / "BigNum" / "Src"
    lcnf_bn = repo_root / "LeanQbe" / "T" / "LeanLCNF" / "LcnfC0BigNum.lean"
    c0_h_dir = repo_root / "LeanQbe" / "T" / "Frontend" / "C0"

    tmp_dir = Path(tempfile.mkdtemp(prefix=f"flint_vr_pic_{flint_hash}_", dir=str(cache_dir)))
    try:
        for hname, kind, fname, marker in FLINT_HEADERS:
            base = bignum_src if kind == "bignum" else flint_src
            (tmp_dir / hname).write_text(extract_c0_str(base / fname, marker), encoding="utf-8")

        bn_c = tmp_dir / "bignum.c"
        bn_c.write_text(
            '#include "c0.h"\n#include "c0_std_bignum.h"\n'
            + extract_bn_prims(lcnf_bn)
            + "\n"
            + extract_c0_str(bignum_src / "BigInt.lean", "bi_c0! biCore ").replace(
                '#include "c0_std_bignum.h"', ""
            )
            + "\n"
            + extract_c0_str(bignum_src / "BigRat.lean", "br_c0! brCore ").replace(
                '#include "c0_std_bignum.h"', ""
            )
            + "\n",
            encoding="utf-8",
        )

        san_flags = (
            ["-g", "-fsanitize=address,undefined", "-fno-omit-frame-pointer"]
            if use_asan
            else []
        )
        strict_flags = [
            "-std=c11",
            "-O2",
            "-fPIC",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-Wpedantic",
            "-Wno-unused-but-set-variable",
            *san_flags,
            f"-I{c0_h_dir}",
            f"-I{tmp_dir}",
            f"-I{QUERY_RUNTIME_DIR}",
        ]

        compile_jobs: list[tuple[list[str], Path]] = []
        for unit, marker in FLINT_UNITS:
            cf = tmp_dir / f"{unit}.c"
            obj = tmp_dir / f"{unit}.o"
            cf.write_text(
                '#include "c0.h"\n' + extract_c0_str(flint_src / f"{unit}.lean", marker) + "\n",
                encoding="utf-8",
            )
            compile_jobs.append((["gcc", *strict_flags, "-c", str(cf), "-o", str(obj)], obj))

        bn_obj = tmp_dir / "bignum.o"
        compile_jobs.append(
            (
                [
                    "gcc",
                    "-std=c11",
                    "-O2",
                    "-fPIC",
                    *san_flags,
                    f"-I{c0_h_dir}",
                    f"-I{tmp_dir}",
                    "-c",
                    str(bn_c),
                    "-o",
                    str(bn_obj),
                ],
                bn_obj,
            )
        )

        vr_obj = tmp_dir / "flint_valid_range.o"
        compile_jobs.append(
            (
                [
                    "gcc",
                    *strict_flags,
                    "-c",
                    str(QUERY_RUNTIME_DIR / "flint_valid_range.c"),
                    "-o",
                    str(vr_obj),
                ],
                vr_obj,
            )
        )

        if include_solve:
            solve_flags = [
                "-std=c11",
                "-O2",
                "-fPIC",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-Wpedantic",
                *(["-DFLINT_SOLVE_LINK_VERIFIED_RUR_X64"] if use_rur_x64 else []),
                *san_flags,
                f"-I{c0_h_dir}",
                f"-I{tmp_dir}",
                f"-I{QUERY_RUNTIME_DIR}",
            ]
            solve_srcs = list(FLINT_SOLVE_C_SOURCES)
            if include_dm:
                solve_srcs.append("brep_dm_owen.c")
            for src_name in solve_srcs:
                sobj = tmp_dir / f"{Path(src_name).stem}.o"
                compile_jobs.append(
                    (
                        [
                            "gcc",
                            *solve_flags,
                            "-c",
                            str(QUERY_RUNTIME_DIR / src_name),
                            "-o",
                            str(sobj),
                        ],
                        sobj,
                    )
                )

        with concurrent.futures.ThreadPoolExecutor(max_workers=MAX_COMPILE_WORKERS) as pool:
            futs = [pool.submit(_run_cmd, cmd) for cmd, _ in compile_jobs]
            for fut in futs:
                fut.result()

        objs = [str(obj) for _, obj in compile_jobs]
        if use_rur_x64 and rur_nfp_obj is not None:
            objs.append(str(rur_nfp_obj))
        merged_o = tmp_dir / "flint_vr_merged.o"
        isolated_o = tmp_dir / "flint_vr_isolated.o"
        keep_file = tmp_dir / "keep_syms.txt"
        keep_file.write_text("\n".join(exported_syms) + "\n", encoding="utf-8")

        _run_cmd(["ld", "-r", *objs, "-o", str(merged_o)])
        _run_cmd(
            [
                "objcopy",
                f"--keep-global-symbols={keep_file}",
                str(merged_o),
                str(isolated_o),
            ]
        )

        nm_res = _run_cmd(["nm", "--defined-only", "-g", str(isolated_o)])
        exported = [line.split()[-1] for line in nm_res.stdout.splitlines() if line.strip()]
        bad = [
            s
            for s in exported
            if s not in exported_syms
            and not (use_asan and (s.startswith("__asan") or s.startswith("__ubsan")))
        ]
        missing = [s for s in exported_syms if s not in exported]
        if bad or missing:
            raise RuntimeError(
                f"FLINT PIC archive symbol isolation mismatch: leaked={bad}, missing={missing}"
            )

        tmp_archive = cache_dir / f".libflint_vr_pic_{flint_hash}.{os.getpid()}.tmp.a"
        if tmp_archive.exists():
            tmp_archive.unlink()
        _run_cmd(["ar", "rcs", str(tmp_archive), str(isolated_o)])
        os.replace(tmp_archive, archive_path)
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)

    return archive_path, flint_hash


def _verified_x64_source_paths(repo_root: Path) -> list[Path]:
    paths: list[Path] = [
        repo_root / "scripts" / "EmitAsmCommon.lean",
        repo_root / "scripts" / "EmitBRepAsm.lean",
        repo_root / "scripts" / "EmitStepVerifyAsm.lean",
        repo_root / "scripts" / "EmitProfileProdAsm.lean",
        repo_root / "scripts" / "EmitAnalyticTotalAsm.lean",
        repo_root / "scripts" / "EmitQuadricCsgProdAsm.lean",
    ]
    olean_root = repo_root / ".lake" / "build" / "lib" / "lean"
    for _, _, rel in ALL_VERIFIED_X64_TARGETS:
        p = repo_root / rel
        if p.is_file():
            paths.append(p)
        lit = p.with_suffix("") / "Lit.lean"
        if lit.is_file():
            paths.append(lit)
        # Hash compiled .olean artifacts (which hold the actual verified machine-code bytes)
        # so recompiling any verified target invalidates the emitted .o cache.
        rel_path = Path(rel)
        top_olean = olean_root / rel_path.with_suffix(".olean")
        if top_olean.is_file():
            paths.append(top_olean)
        lit_olean = olean_root / rel_path.with_suffix("") / "Lit.olean"
        if lit_olean.is_file():
            paths.append(lit_olean)
    for src_rel in VERIFIED_X64_C0_SOURCES:
        sp = repo_root / src_rel
        if sp.is_file():
            paths.append(sp)
    return paths


def ensure_verified_x64_objects(force: bool = False) -> tuple[list[Path], str]:
    """Emit (or reuse cached) kernel-verified relocation-free SysV x86-64 `.o` objects."""
    repo_root = detect_repo_root()
    cache_dir = resolve_cache_dir(repo_root)

    prebuilt_dir = os.environ.get("PYBREP_VERIFIED_X64_OBJ_DIR", "").strip()
    if prebuilt_dir and not force:
        pdir = Path(prebuilt_dir).expanduser()
        cand = [pdir / f"{stem}.o" for _, stem, _ in ALL_VERIFIED_X64_TARGETS]
        if all(p.is_file() for p in cand):
            vhash = _hash_files("verified_x64_prebuilt", cand)
            return cand, vhash

    src_paths = _verified_x64_source_paths(repo_root)
    vhash = _hash_files("verified_x64_objs_v2", src_paths)
    obj_dir = cache_dir / f"verified_x64_{vhash}"
    cached_objs = [obj_dir / f"{stem}.o" for _, stem, _ in ALL_VERIFIED_X64_TARGETS]
    if not force and all(p.is_file() for p in cached_objs):
        return cached_objs, vhash

    tmp_dir = Path(tempfile.mkdtemp(prefix=f"verified_x64_{vhash}_", dir=str(cache_dir)))
    try:
        common_lean = repo_root / "scripts" / "EmitAsmCommon.lean"
        common_olean = (
            repo_root / ".lake" / "build" / "lib" / "lean" / "scripts" / "EmitAsmCommon.olean"
        )
        if not common_olean.is_file() or common_olean.stat().st_mtime < common_lean.stat().st_mtime:
            common_proc = subprocess.run(
                ["lake", "build", "EmitAsmCommon"],
                cwd=str(repo_root),
                capture_output=True,
                text=True,
                check=False,
            )
            if common_proc.returncode != 0:
                raise RuntimeError(
                    f"Building EmitAsmCommon failed (rc={common_proc.returncode}):\n"
                    f"{common_proc.stdout}\n{common_proc.stderr}"
                )
        targets_csv = ",".join(t for t, _, _ in VERIFIED_X64_TARGETS)
        emit_cmd = [
            "lake",
            "env",
            "lean",
            "--run",
            str(repo_root / "scripts" / "EmitBRepAsm.lean"),
            "--targets",
            targets_csv,
            "--out-dir",
            str(tmp_dir),
        ]
        proc = subprocess.run(
            emit_cmd,
            cwd=str(repo_root),
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.returncode != 0:
            raise RuntimeError(
                f"Verified x86-64 emission failed (rc={proc.returncode}): {' '.join(emit_cmd)}\n"
                f"--- stdout ---\n{proc.stdout}\n--- stderr ---\n{proc.stderr}"
            )

        sv_stem = STEP_VERIFY_X64_TARGET[1]
        sv_s = tmp_dir / f"{sv_stem}.S"
        sv_cmd = [
            "lake",
            "env",
            "lean",
            "--run",
            str(repo_root / "scripts" / "EmitStepVerifyAsm.lean"),
            "--target",
            "step_verify",
            "--out",
            str(sv_s),
        ]
        sv_proc = subprocess.run(
            sv_cmd,
            cwd=str(repo_root),
            capture_output=True,
            text=True,
            check=False,
        )
        if sv_proc.returncode != 0:
            raise RuntimeError(
                f"Verified x86-64 step_verify emission failed (rc={sv_proc.returncode}): "
                f"{' '.join(sv_cmd)}\n--- stdout ---\n{sv_proc.stdout}\n--- stderr ---\n{sv_proc.stderr}"
            )

        pp_stem = PROFILE_PROD_X64_TARGET[1]
        pp_s = tmp_dir / f"{pp_stem}.S"
        pp_cmd = [
            "lake",
            "env",
            "lean",
            "--run",
            str(repo_root / "scripts" / "EmitProfileProdAsm.lean"),
            "--out",
            str(pp_s),
        ]
        pp_proc = subprocess.run(
            pp_cmd,
            cwd=str(repo_root),
            capture_output=True,
            text=True,
            check=False,
        )
        if pp_proc.returncode != 0:
            raise RuntimeError(
                f"Verified x86-64 profile_prod emission failed (rc={pp_proc.returncode}): "
                f"{' '.join(pp_cmd)}\n--- stdout ---\n{pp_proc.stdout}\n--- stderr ---\n{pp_proc.stderr}"
            )

        at_stem = ANALYTIC_TOTAL_X64_TARGET[1]
        at_s = tmp_dir / f"{at_stem}.S"
        at_cmd = [
            "lake",
            "env",
            "lean",
            "--run",
            str(repo_root / "scripts" / "EmitAnalyticTotalAsm.lean"),
            "--out",
            str(at_s),
        ]
        at_proc = subprocess.run(
            at_cmd,
            cwd=str(repo_root),
            capture_output=True,
            text=True,
            check=False,
        )
        if at_proc.returncode != 0:
            raise RuntimeError(
                f"Verified x86-64 analytic_total emission failed (rc={at_proc.returncode}): "
                f"{' '.join(at_cmd)}\n--- stdout ---\n{at_proc.stdout}\n--- stderr ---\n{at_proc.stderr}"
            )

        qc_stem = QUADRIC_CSG_PROD_X64_TARGET[1]
        qc_s = tmp_dir / f"{qc_stem}.S"
        qc_cmd = [
            "lake",
            "env",
            "lean",
            "--run",
            str(repo_root / "scripts" / "EmitQuadricCsgProdAsm.lean"),
            "--out",
            str(qc_s),
        ]
        qc_proc = subprocess.run(
            qc_cmd,
            cwd=str(repo_root),
            capture_output=True,
            text=True,
            check=False,
        )
        if qc_proc.returncode != 0:
            raise RuntimeError(
                f"Verified x86-64 quadric_csg_prod emission failed (rc={qc_proc.returncode}): "
                f"{' '.join(qc_cmd)}\n--- stdout ---\n{qc_proc.stdout}\n--- stderr ---\n{qc_proc.stderr}"
            )

        asm_jobs: list[tuple[list[str], Path]] = []
        for _, stem, _ in ALL_VERIFIED_X64_TARGETS:
            s_path = tmp_dir / f"{stem}.S"
            o_path = tmp_dir / f"{stem}.o"
            if not s_path.is_file():
                raise RuntimeError(f"Emitter did not produce expected file: {s_path}")
            asm_jobs.append((["gcc", "-c", str(s_path), "-o", str(o_path)], o_path))

        with concurrent.futures.ThreadPoolExecutor(max_workers=MAX_COMPILE_WORKERS) as pool:
            futs = [pool.submit(_run_cmd, cmd) for cmd, _ in asm_jobs]
            for fut in futs:
                fut.result()

        obj_dir.mkdir(mode=0o700, exist_ok=True)
        for _, stem, _ in ALL_VERIFIED_X64_TARGETS:
            src_o = tmp_dir / f"{stem}.o"
            dst_o = obj_dir / f"{stem}.o"
            tmp_o = obj_dir / f".{stem}.{os.getpid()}.tmp.o"
            shutil.copy2(src_o, tmp_o)
            os.replace(tmp_o, dst_o)
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)

    return cached_objs, vhash


def ensure_bridge_library(
    use_flint_vr: bool | None = None,
    force: bool = False,
    use_verified_x64: bool | None = None,
) -> Path:
    """Build or return cached `libpybrep_bridge_<hash>.so`."""
    override = os.environ.get("PYBREP_BRIDGE_SO", "").strip()
    if override and not force:
        override_path = Path(override)
        if override_path.is_file():
            _LAST_BUILD_INFO.clear()
            _LAST_BUILD_INFO.update(
                {
                    "so_path": str(override_path),
                    "cache_dir": str(override_path.parent),
                    "bridge_hash": "override",
                    "flint_vr_enabled": True,
                    "flint_solve_enabled": True,
                    "flint_archive": None,
                    "verified_x64_enabled": True,
                    "verified_x64_objs": [],
                    "opt_level": "override",
                    "cache_hit": True,
                }
            )
            return override_path

    if use_flint_vr is None:
        use_flint_vr = os.environ.get("PYBREP_NO_FLINT_VR", "0") != "1"
    if use_verified_x64 is None:
        is_x64 = platform.machine().lower() in ("x86_64", "amd64")
        use_verified_x64 = is_x64 and (os.environ.get("PYBREP_NO_VERIFIED_X64", "0") != "1")

    opt_level = os.environ.get("PYBREP_OPT_LEVEL", "2").strip()
    if opt_level not in ("0", "1", "2", "3"):
        opt_level = "2"
    use_asan = os.environ.get("PYBREP_ASAN", "0") == "1"

    cache_dir = resolve_cache_dir()
    verified_objs: list[Path] = []
    bridge_verified_objs: list[Path] = []
    rur_nfp_obj: Path | None = None
    verified_tag = "no_x64"
    if use_verified_x64:
        verified_objs, vhash = ensure_verified_x64_objects(force=force)
        verified_tag = f"x64_{vhash}"
        for vo in verified_objs:
            if vo.name == "verified_brep_rur_nfp_x64.o":
                rur_nfp_obj = vo
            else:
                bridge_verified_objs.append(vo)

    flint_archive: Path | None = None
    flint_tag = "no_flint_vr"
    use_flint_solve = False
    if use_flint_vr:
        flint_archive, flint_hash = ensure_flint_vr_pic_archive(
            force=force, rur_nfp_obj=rur_nfp_obj, use_asan=use_asan
        )
        use_flint_solve = has_flint_solve_sources()
        flint_tag = f"flint_vr_{'solve_' if use_flint_solve else ''}{flint_hash}"

    build_tag = f"{flint_tag}_{verified_tag}_O{opt_level}{'_asan' if use_asan else ''}"

    v02_bridge_c = PYTHON_DIR / "pybrep_bridge_v02.c"
    has_v02_c = v02_bridge_c.is_file()
    v03_bridge_c = PYTHON_DIR / "pybrep_bridge_v03.c"
    has_v03_c = v03_bridge_c.is_file()
    wp3d_bridge_c = PYTHON_DIR / "pybrep_bridge_wp3d.c"
    has_wp3d_c = wp3d_bridge_c.is_file()
    profiles_c = BREP_RUNTIME_DIR / "brep_profiles.c"
    has_profiles_c = profiles_c.is_file() and (BREP_RUNTIME_DIR / "brep_profiles.h").is_file()
    use_dm_owen = use_flint_solve and has_dm_owen_sources()

    bridge_sources = [
        BREP_RUNTIME_DIR / "brep_tier0_proto.h",
        BREP_RUNTIME_DIR / "brep_bsp3d_proto.h",
        BREP_RUNTIME_DIR / "brep_bsp3d_fastpath.inc",
        BREP_RUNTIME_DIR / "brep_poly_bool_total_proto.h",
        BREP_RUNTIME_DIR / "brep_poly_bool_total_live.inc",
        BREP_RUNTIME_DIR / "brep_analytic_total_proto.h",
        BREP_RUNTIME_DIR / "brep_analytic_total_live.inc",
        BREP_RUNTIME_DIR / "brep_quadric_csg_prod_proto.h",
        BREP_RUNTIME_DIR / "brep_quadric_csg_prod_live.inc",
        BREP_RUNTIME_DIR / "brep_step_v2_proto.h",
        BREP_RUNTIME_DIR / "brep_step_v2_live.inc",
        BREP_RUNTIME_DIR / "brep_exact_core.h",
        BREP_RUNTIME_DIR / "brep_exact_core.c",
        QUERY_RUNTIME_DIR / "constraints_solve.h",
        QUERY_RUNTIME_DIR / "constraints_solve.c",
        QUERY_RUNTIME_DIR / "constraints_solve_verified_x64.inc",
        QUERY_RUNTIME_DIR / "query_runtime_helpers.h",
        QUERY_RUNTIME_DIR / "flint_valid_range.h",
        PYTHON_DIR / "pybrep_bridge.c",
    ]
    if use_flint_solve:
        bridge_sources.append(QUERY_RUNTIME_DIR / "flint_solve.h")
    if use_dm_owen:
        bridge_sources.append(QUERY_RUNTIME_DIR / "brep_dm_owen.h")
    if has_v02_c:
        bridge_sources.append(v02_bridge_c)
    if has_profiles_c:
        for pname in (
            "brep_profiles.h",
            "brep_profiles.c",
            "brep_profiles_extrude.inc",
            "brep_profiles_revolve.inc",
            "brep_profiles_polar.inc",
            "brep_profiles_xform.inc",
            "brep_xform_prod_proto.h",
            "brep_xform_prod_live.inc",
            "brep_profile_prod_proto.h",
            "brep_profile_prod_live.inc",
        ):
            pp = BREP_RUNTIME_DIR / pname
            if pp.is_file():
                bridge_sources.append(pp)
    if has_v03_c:
        v03_hdr = PYTHON_DIR / "pybrep_bridge_v03_internal.h"
        if v03_hdr.is_file():
            bridge_sources.append(v03_hdr)
        bridge_sources.append(v03_bridge_c)
    if has_wp3d_c:
        bridge_sources.append(wp3d_bridge_c)

    bridge_hash = _hash_files(build_tag, bridge_sources)
    so_path = cache_dir / f"libpybrep_bridge_{bridge_hash}.so"

    _LAST_BUILD_INFO.clear()
    _LAST_BUILD_INFO.update(
        {
            "so_path": str(so_path),
            "cache_dir": str(cache_dir),
            "bridge_hash": bridge_hash,
            "flint_vr_enabled": bool(use_flint_vr),
            "flint_solve_enabled": bool(use_flint_solve),
            "dm_owen_enabled": bool(use_dm_owen),
            "profiles_enabled": bool(has_profiles_c and has_v03_c),
            "flint_archive": str(flint_archive) if flint_archive is not None else None,
            "verified_x64_enabled": bool(use_verified_x64),
            "verified_x64_objs": [str(p) for p in verified_objs],
            "opt_level": f"-O{opt_level}",
            "asan": bool(use_asan),
            "cache_hit": bool(so_path.is_file() and not force),
        }
    )

    if so_path.is_file() and not force:
        return so_path

    tmp_dir = Path(tempfile.mkdtemp(prefix=f"pybrep_so_{bridge_hash}_", dir=str(cache_dir)))
    try:
        vr_defs = ["-DBREP_QUERY_USE_FLINT_VR"] if use_flint_vr else []
        if use_flint_solve:
            vr_defs.append("-DPYBREP_HAVE_FLINT_SOLVE")
            vr_defs.append("-DBQ_HAS_FLINT_SOLVE=1")
            if use_dm_owen:
                vr_defs.append("-DPYBREP_HAVE_DM_OWEN")
        else:
            vr_defs.append("-DBQ_HAS_FLINT_SOLVE=0")

        x64_core_defs = (
            [
                "-DBREP_LINK_VERIFIED_X64",
                "-DBREP_LINK_VERIFIED_X64_STEP_V2",
                "-DBREP_LINK_VERIFIED_X64_PROFILE_PROD",
                "-DBREP_LINK_VERIFIED_X64_ANALYTIC_TOTAL",
                "-DBREP_LINK_VERIFIED_X64_QUADRIC_CSG_PROD",
            ]
            if use_verified_x64
            else []
        )
        x64_cs_defs = ["-DBQ_LINK_VERIFIED_X64"] if use_verified_x64 else []
        x64_bridge_defs = (
            [
                "-DBREP_LINK_VERIFIED_X64",
                "-DBREP_LINK_VERIFIED_X64_STEP_V2",
                "-DBQ_LINK_VERIFIED_X64",
                "-DBREP_LINK_VERIFIED_STEP_X64",
                "-DBREP_LINK_VERIFIED_STEP_VERIFY_X64",
                "-DBREP_LINK_VERIFIED_VM2D_X64",
                "-DBREP_LINK_VERIFIED_SLVS1_X64",
                "-DBREP_LINK_VERIFIED_SLVS2_X64",
                *(
                    ["-DBREP_LINK_VERIFIED_RUR_NFP_X64"]
                    if (use_flint_vr and use_flint_solve and rur_nfp_obj is not None)
                    else []
                ),
            ]
            if use_verified_x64
            else []
        )
        san_flags = (
            ["-g", "-fsanitize=address,undefined", "-fno-omit-frame-pointer"]
            if use_asan
            else []
        )
        opt_flag = f"-O{opt_level}"
        inc_flags = [f"-I{BREP_RUNTIME_DIR}", f"-I{QUERY_RUNTIME_DIR}", f"-I{PYTHON_DIR}"]

        core_o = tmp_dir / "brep_exact_core.o"
        cs_o = tmp_dir / "constraints_solve.o"
        br_o = tmp_dir / "pybrep_bridge.o"
        br_v02_o = tmp_dir / "pybrep_bridge_v02.o"
        prof_o = tmp_dir / "brep_profiles.o"
        br_v03_o = tmp_dir / "pybrep_bridge_v03.o"
        br_wp3d_o = tmp_dir / "pybrep_bridge_wp3d.o"

        compile_jobs = [
            [
                "gcc",
                "-std=c11",
                opt_flag,
                "-fPIC",
                "-Wall",
                "-Wextra",
                "-Wno-unused-function",
                *san_flags,
                *x64_core_defs,
                *inc_flags,
                "-c",
                str(BREP_RUNTIME_DIR / "brep_exact_core.c"),
                "-o",
                str(core_o),
            ],
            [
                "gcc",
                "-std=c11",
                opt_flag,
                "-fPIC",
                "-Wall",
                "-Wextra",
                "-Werror",
                *san_flags,
                *vr_defs,
                *x64_cs_defs,
                *inc_flags,
                "-c",
                str(QUERY_RUNTIME_DIR / "constraints_solve.c"),
                "-o",
                str(cs_o),
            ],
            [
                "gcc",
                "-std=c11",
                opt_flag,
                "-fPIC",
                "-Wall",
                "-Wextra",
                "-Werror",
                *san_flags,
                *vr_defs,
                *x64_bridge_defs,
                *inc_flags,
                "-c",
                str(PYTHON_DIR / "pybrep_bridge.c"),
                "-o",
                str(br_o),
            ],
        ]
        if has_v02_c:
            compile_jobs.append(
                [
                    "gcc",
                    "-std=c11",
                    opt_flag,
                    "-fPIC",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    *san_flags,
                    *vr_defs,
                    *x64_core_defs,
                    *inc_flags,
                    "-c",
                    str(v02_bridge_c),
                    "-o",
                    str(br_v02_o),
                ]
            )
        if has_profiles_c:
            compile_jobs.append(
                [
                    "gcc",
                    "-std=c11",
                    opt_flag,
                    "-fPIC",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    "-Wno-unused-function",
                    *san_flags,
                    *x64_core_defs,
                    *inc_flags,
                    "-c",
                    str(profiles_c),
                    "-o",
                    str(prof_o),
                ]
            )
        if has_v03_c:
            compile_jobs.append(
                [
                    "gcc",
                    "-std=c11",
                    opt_flag,
                    "-fPIC",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    *san_flags,
                    *vr_defs,
                    *x64_core_defs,
                    *inc_flags,
                    "-c",
                    str(v03_bridge_c),
                    "-o",
                    str(br_v03_o),
                ]
            )
        if has_wp3d_c:
            compile_jobs.append(
                [
                    "gcc",
                    "-std=c11",
                    opt_flag,
                    "-fPIC",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    *san_flags,
                    *vr_defs,
                    *x64_core_defs,
                    *inc_flags,
                    "-c",
                    str(wp3d_bridge_c),
                    "-o",
                    str(br_wp3d_o),
                ]
            )

        with concurrent.futures.ThreadPoolExecutor(max_workers=MAX_COMPILE_WORKERS) as pool:
            futs = [pool.submit(_run_cmd, cmd) for cmd in compile_jobs]
            for fut in futs:
                fut.result()

        tmp_so = cache_dir / f".libpybrep_bridge_{bridge_hash}.{os.getpid()}.tmp.so"
        link_cmd = [
            "gcc",
            "-shared",
            "-fPIC",
            *(["-fsanitize=address,undefined"] if use_asan else []),
            str(core_o),
            str(cs_o),
            str(br_o),
        ]
        if has_v02_c:
            link_cmd.append(str(br_v02_o))
        if has_profiles_c:
            link_cmd.append(str(prof_o))
        if has_v03_c:
            link_cmd.append(str(br_v03_o))
        if has_wp3d_c:
            link_cmd.append(str(br_wp3d_o))
        for vo in bridge_verified_objs:
            link_cmd.append(str(vo))
        if flint_archive is not None:
            link_cmd.append(str(flint_archive))
        link_cmd.extend(["-lpthread", "-lm", "-o", str(tmp_so)])
        _run_cmd(link_cmd)
        os.replace(tmp_so, so_path)
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)

    return so_path


def get_build_info() -> dict[str, Any]:
    """Return metadata from the most recent `ensure_bridge_library()` call."""
    return dict(_LAST_BUILD_INFO)


if __name__ == "__main__":
    out_so = ensure_bridge_library()
    print(f"Built/cached bridge library: {out_so}")
    print(get_build_info())
