#!/usr/bin/env python3
"""End-to-end smoke & regression suite for `KISSAT-FI-ARCHIVE-RUNNER` (`PR-R38-1`).

Validates:
  1. Cache invalidation in `bench/kissat/build_fi_archive_worker.sh`: `.lean`-vs-`.c` mtime
     freshness (for both local `.lake/build/ir` and `warm-main-wt`) and `kissat.p64` / `.olean` /
     `FiPack64Loader.c` rebuilds on edits to `KissatFiPrepass.lean` or `FastInterp/*.lean`,
     plus fast cache hits when unchanged.
  2. Unknown-verdict handling in `bench/kissat/run_fi_76k_devrez.sh`: non-SAT/UNSAT verdicts
     with non-empty timings map to `0` (unknown) rather than coercing to `10` (SAT).
  3. Extracting `kissat.p64` and building static `kissat_fi_archive_worker` (raw unmodified
     `leanc` C + ThinLTO + static `liblzma.a`, dual-arch `x86_64` + `aarch64` when sysroot is
     present) and passing `scripts/check_pack64_vm.py --elf` (`STRADDLE_64B=NO`,
     `opcode_jmp_tables=1`, `ofbyte_calls=0`).
  4. Running `kissat_fi_archive_worker` on 100+ real `.cnf.xz` tasks from
     `archive_76k/staging/tasks_full_archive_lpt.tsv` (spanning multiple eras + `Hard-10`
     sample) plus all 18 canonical `std18` `.cnf` fixtures, asserting `0` verdict disagreements
     and `100%` `model_ok == 1` on SAT.
  5. Process-isolated `setitimer(ITIMER_REAL)` timeout (`timeout_s=0.05` -> `rc=124` + respawn
     under `-j 1`), OOM-retry telemetry preservation on `SIGALRM` timeout (`rc=124`,
     `oom_retries >= 1`, `work_mb >= 64`), multi-stream `.cnf.xz` decoding, loud rejection of
     truncated `.cnf.xz` files, and Mode `A`/`B1`/`B2` orchestration + bucketed summaries.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import lzma
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import time
import unittest

sys.dont_write_bytecode = True

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
ROOT = SCRIPT_DIR.parents[1]
if str(ROOT / "scripts/perf") not in sys.path:
    sys.path.insert(0, str(ROOT / "scripts/perf"))
if str(ROOT / "scripts") not in sys.path:
    sys.path.insert(0, str(ROOT / "scripts"))

import stage_fi_8suite_static as stg_fi  # noqa: E402
from _common import find_lean_toolchain_dir  # noqa: E402

DEFAULT_ARCHIVE_STAGING = pathlib.Path(
    os.environ.get("LEANQBE_ARCHIVE_STAGING")
    or (
        pathlib.Path(os.environ.get("XDG_CACHE_HOME") or pathlib.Path.home() / ".cache")
        / "lean-qbe/archive_76k/staging"
    )
)
DEFAULT_GRTE_ARM_SYSROOT = pathlib.Path(
    "/google/src/head/depot/google3/third_party/grte/v5_arm/release/usr/grte/v5"
)
REMOTE_CNF_PREFIX = "/export/hda3/tmp/leanqbe_76k/cnfs/"

DEFAULT_STAGING_DIR = DEFAULT_ARCHIVE_STAGING
DEFAULT_JOBS = min(16, os.cpu_count() or 8)
DEFAULT_WORK_DIR = pathlib.Path("/tmp/fi_archive_worker_build")

REQUIRED_JSONL_KEYS = {
    "idx",
    "archive_id",
    "rc",
    "expected",
    "disagree",
    "model_ok",
    "wall_ms",
    "xz_ms",
    "run_ms",
    "work_mb",
    "oom_retries",
}

HARD10_SAMPLE_SUBSTRS = (
    "Break_triple_10_32",
    "vlsat3_a07",
    "rpoc_xits_15_SAT",
    "DimacsSorterHalf_32_1",
)

TIMEOUT_TARGET_SUBSTRS = (
    "minxor032",
    "vmpc_26",
    "DimacsSorter_31_0",
)

STUB_LZMA_H = """\
#ifndef STUB_LZMA_H
#define STUB_LZMA_H
#include <stddef.h>
#include <stdint.h>
typedef enum {
  LZMA_OK = 0,
  LZMA_STREAM_END = 1,
  LZMA_MEM_ERROR = 5,
  LZMA_MEMLIMIT_ERROR = 6,
  LZMA_FORMAT_ERROR = 7,
  LZMA_OPTIONS_ERROR = 8,
  LZMA_DATA_ERROR = 9,
  LZMA_BUF_ERROR = 10,
  LZMA_PROG_ERROR = 11
} lzma_ret;
typedef enum { LZMA_RUN = 0, LZMA_FINISH = 3 } lzma_action;
typedef struct {
  const uint8_t *next_in;
  size_t avail_in;
  uint8_t *next_out;
  size_t avail_out;
  void *internal;
} lzma_stream;
#define LZMA_STREAM_INIT { NULL, 0, NULL, 0, NULL }
#define LZMA_CONCATENATED 0x08U
lzma_ret lzma_stream_decoder(lzma_stream *strm, uint64_t memlimit, uint32_t flags);
lzma_ret lzma_code(lzma_stream *strm, lzma_action action);
void lzma_end(lzma_stream *strm);
#endif
"""

STUB_LZMA_C = """\
#include "lzma.h"
lzma_ret lzma_stream_decoder(lzma_stream *s, uint64_t m, uint32_t f) {
  (void)s; (void)m; (void)f; return LZMA_OK;
}
lzma_ret lzma_code(lzma_stream *s, lzma_action a) {
  (void)s; (void)a; return LZMA_STREAM_END;
}
void lzma_end(lzma_stream *s) { (void)s; }
"""

PREPASS_LEAN_TEMPLATE = """\
namespace LeanQbe.T.Examples.FastInterp
@[expose] public def dedupSyms : List Sym → List Sym → List Sym
  | seen, [] => seen.reverse
  | seen, x :: xs => if seen.contains x then dedupSyms seen xs else dedupSyms (x :: seen) xs
@[expose] public def kissatFiExtraPlan : InlPlan :=
  {plan_body}
@[expose] public def kissatFiPlan : InlPlan :=
  kissatFiExtraPlan
public def kissatFiOptDualMod : Module := default
-- marker: {tail_marker}
end LeanQbe.T.Examples.FastInterp
"""


def run_checked(
    cmd: list[str],
    *,
    cwd: pathlib.Path = ROOT,
    env: dict[str, str] | None = None,
    timeout: float = 600.0,
) -> subprocess.CompletedProcess[str]:
    res = subprocess.run(
        cmd,
        cwd=str(cwd),
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )
    if res.returncode != 0:
        raise AssertionError(
            f"Command failed (rc={res.returncode}): {' '.join(cmd)}\n"
            f"--- stdout ---\n{res.stdout}\n--- stderr ---\n{res.stderr}"
        )
    return res


def build_php_dimacs(n_pigeons: int, n_holes: int, declared_vars: int | None = None) -> bytes:
    """Generate a pigeonhole PHP(n_pigeons, n_holes) DIMACS CNF payload."""
    clauses: list[str] = []
    for p in range(n_pigeons):
        lits = [str(p * n_holes + h + 1) for h in range(n_holes)]
        clauses.append(" ".join(lits) + " 0")
    for h in range(n_holes):
        for p1 in range(n_pigeons):
            for p2 in range(p1 + 1, n_pigeons):
                clauses.append(f"-{p1 * n_holes + h + 1} -{p2 * n_holes + h + 1} 0")
    mv = declared_vars if declared_vars is not None else (n_pigeons * n_holes)
    return (f"p cnf {mv} {len(clauses)}\n" + "\n".join(clauses) + "\n").encode("utf-8")


def select_smoke_archive_rows(
    staging_dir: pathlib.Path,
    min_xz_count: int = 108,
) -> tuple[list[tuple[int, str, pathlib.Path, str, int, float]], tuple[int, str, pathlib.Path]]:
    """Deterministically select >=108 real `.cnf.xz` rows from `tasks_full_archive_lpt.tsv`
    (including Hard-10 sample + multi-bucket Suite-A + multi-era SATLIB/GBD) and 1 heavy timeout target."""
    tasks_tsv = staging_dir / "tasks_full_archive_lpt.tsv"
    cnf_dir = staging_dir / "cnfs"
    suite_csv = staging_dir.parent / "suite_a_1207_e190f461.csv"
    suite_rec = staging_dir / "suite_a_1207_reconciled.jsonl"

    assert tasks_tsv.is_file(), f"Missing 76k LPT task TSV: {tasks_tsv}"
    assert cnf_dir.is_dir(), f"Missing 76k CNF dir: {cnf_dir}"
    assert suite_csv.is_file(), f"Missing Suite-A baseline CSV: {suite_csv}"
    assert suite_rec.is_file(), f"Missing Suite-A reconciliation JSONL: {suite_rec}"

    sa_c1: dict[str, tuple[str, float]] = {}
    with open(suite_csv, encoding="utf-8") as f:
        for row in csv.DictReader(f):
            raw_t = (row.get("x64_c1_s") or "").strip()
            vt = (row.get("verdict") or "").strip().lower()
            if raw_t and vt in ("sat", "unsat"):
                sa_c1[row["id"]] = (vt, float(raw_t))

    aid_to_sa: dict[str, tuple[str, str, float, str]] = {}
    with open(suite_rec, encoding="utf-8") as f:
        for ln in f:
            if not ln.strip():
                continue
            r = json.loads(ln)
            sid = r.get("suite_a_id", "")
            aid = r.get("archive_id", "")
            if r.get("matched") and aid and sid in sa_c1:
                vt, c1_s = sa_c1[sid]
                aid_to_sa[aid] = (sid, vt, c1_s, r.get("era", ""))

    tsv_by_aid: dict[str, tuple[int, str, pathlib.Path, str, int]] = {}
    satlib_rows: list[tuple[int, str, pathlib.Path, str, int]] = []

    with open(tasks_tsv, encoding="utf-8") as f:
        for raw_ln in f:
            s = raw_ln.strip()
            if not s or s.startswith("#"):
                continue
            cols = s.split("\t")
            idx = int(cols[0])
            aid = cols[1]
            rp = cols[2]
            exp = cols[3]
            mem_mb = int(cols[4])
            local_p = (
                cnf_dir / rp[len(REMOTE_CNF_PREFIX):]
                if rp.startswith(REMOTE_CNF_PREFIX)
                else pathlib.Path(rp)
            )
            rec = (idx, aid, local_p, exp, mem_mb)
            tsv_by_aid[aid] = rec
            if aid.startswith("satlib_"):
                satlib_rows.append(rec)

    selected: list[tuple[int, str, pathlib.Path, str, int, float]] = []
    seen_aids: set[str] = set()

    def add_row(idx: int, aid: str, lp: pathlib.Path, exp: str, mem_mb: int, to_s: float = 60.0) -> None:
        if aid in seen_aids:
            return
        assert lp.is_file(), f"Missing staged .cnf.xz file: {lp}"
        seen_aids.add(aid)
        selected.append((idx, aid, lp, exp, mem_mb, to_s))

    hard10_added = 0
    for kw in HARD10_SAMPLE_SUBSTRS:
        for aid, (sid, vt, c1_s, era) in sorted(aid_to_sa.items()):
            if kw.lower() in sid.lower() and aid in tsv_by_aid and c1_s <= 0.70:
                idx, _, lp, tsv_exp, mem_mb = tsv_by_aid[aid]
                exp_use = tsv_exp if tsv_exp in ("sat", "unsat") else (vt if era != "smt_hw_sv" else tsv_exp)
                add_row(idx, aid, lp, exp_use, mem_mb, 90.0)
                hard10_added += 1
                break
    assert hard10_added >= 3, f"Expected >=3 Hard-10 sample CNFs in archive_76k, got {hard10_added}"

    timeout_target: tuple[int, str, pathlib.Path] | None = None
    for kw in TIMEOUT_TARGET_SUBSTRS:
        for aid, (sid, _, c1_s, _) in sorted(aid_to_sa.items()):
            if kw.lower() in sid.lower() and aid in tsv_by_aid and c1_s >= 0.90:
                idx, _, lp, _, _ = tsv_by_aid[aid]
                timeout_target = (idx, aid, lp)
                break
        if timeout_target is not None:
            break
    assert timeout_target is not None, "Could not locate heavy Hard-10 timeout target in archive_76k"

    bucket_caps = [
        (0.0, 0.050, 36),
        (0.050, 0.200, 18),
        (0.200, 0.400, 6),
    ]
    for lo_s, hi_s, take_n in bucket_caps:
        cands = [
            (aid, vt, c1_s)
            for aid, (_, vt, c1_s, era) in sorted(aid_to_sa.items())
            if era != "smt_hw_sv"
            and lo_s <= c1_s < hi_s
            and aid in tsv_by_aid
            and tsv_by_aid[aid][4] <= 256
            and aid not in seen_aids
        ]
        if cands:
            step = max(1.0, len(cands) / float(take_n))
            picks = [cands[min(len(cands) - 1, int(i * step))] for i in range(min(take_n, len(cands)))]
            for aid, vt, _ in picks:
                idx, _, lp, tsv_exp, mem_mb = tsv_by_aid[aid]
                exp_use = tsv_exp if tsv_exp in ("sat", "unsat") else vt
                add_row(idx, aid, lp, exp_use, mem_mb, 60.0)

    need_more = max(0, min_xz_count - len(selected))
    if need_more > 0:
        pool = satlib_rows[len(satlib_rows) // 4:]
        step = max(1.0, len(pool) / float(need_more + 4))
        for i in range(need_more + 4):
            if len(selected) >= min_xz_count:
                break
            idx, aid, lp, exp, mem_mb = pool[min(len(pool) - 1, int(i * step))]
            add_row(idx, aid, lp, exp, mem_mb, 30.0)

    assert len(selected) >= 100, f"Expected >=100 .cnf.xz tasks, selected {len(selected)}"
    return selected, timeout_target


def _write_module_c_stub(c_path: pathlib.Path, mod: str, marker: str) -> None:
    c_path.parent.mkdir(parents=True, exist_ok=True)
    init_sym = f"runtime_initialize_{mod.replace('.', '_')}"
    lines = [
        "#include <lean/lean.h>",
        f"/* mod={mod} marker={marker} */",
        f"LEAN_EXPORT lean_object* {init_sym}(uint8_t builtin) {{",
        "  (void)builtin; return lean_io_result_mk_ok(lean_box(0u));",
        "}",
    ]
    if mod == "LeanQbe.T.FastInterp.Frame":
        lines.append("LEAN_EXPORT lean_object *lp_LeanQbe_LeanQbe_T_FastInterp_Frame_regsZeros = (lean_object *)1;")
    elif mod == "LeanQbe.T.FastInterp.Pack64VM":
        lines.extend([
            f'LEAN_EXPORT const char *fi_vm_build_marker(void) {{ return "{marker}"; }}',
            "LEAN_EXPORT lean_object *lp_LeanQbe_LeanQbe_T_FastInterp_runPackedSafe___redArg(",
            "    lean_object *a, lean_object *b, lean_object *c, lean_object *d, lean_object *e, lean_object *f) {",
            "  (void)a; (void)b; (void)c; (void)d; (void)e; (void)f;",
            "  return lean_box(0u);",
            "}",
        ])
    c_path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def _setup_synthetic_build_workspace(td: pathlib.Path) -> dict[str, object]:
    """Create an isolated temporary repo + HOME + stub lake/build_bounded for cache tests."""
    repo = td / "repo"
    home = td / "home"
    warm_ir = home / ".cache/lean-qbe/warm-main-wt/.lake/build/ir"
    fake_bin = td / "fake_bin"
    lz_dir = td / "stub_lzma"
    log_path = td / "build_events.log"
    for d in (repo / "bench/kissat", repo / "scripts/perf", warm_ir, fake_bin, lz_dir):
        d.mkdir(parents=True, exist_ok=True)

    # Copy build script & C worker sources into synthetic repo.
    for fname in ("build_fi_archive_worker.sh", "kissat_fi_archive_worker.c", "work_sizing.h"):
        shutil.copy2(ROOT / "bench/kissat" / fname, repo / "bench/kissat" / fname)
    for fname in (
        "bench_util.sh",
        "bench_util.py",
        "fi_pack64_rt.c",
        "asm_census.py",
        "c0_8suite_profile.py",
        "stage_c0_8suite_static.py",
        "stage_fi_8suite_static.py",
    ):
        (repo / "scripts/perf" / fname).symlink_to(ROOT / "scripts/perf" / fname)
    for fname in ("_common.py", "_lean_lexer.py", "lean_imports.py"):
        (repo / "scripts" / fname).symlink_to(ROOT / "scripts" / fname)
    if (ROOT / "lean-toolchain").is_file():
        (repo / "lean-toolchain").symlink_to(ROOT / "lean-toolchain")

    # Stub beam_bounded.sh, check_pack64_vm.py, and build_bounded.sh.
    beam_sh = repo / "scripts/beam_bounded.sh"
    beam_sh.write_text("#!/usr/bin/env bash\nexit 0\n", encoding="utf-8")
    beam_sh.chmod(0o755)

    chk_py = repo / "scripts/check_pack64_vm.py"
    chk_py.write_text(
        "#!/usr/bin/env python3\n"
        "import sys\n"
        "print('check_pack64_vm: elf OK (stub; opcode_jmp_tables=1, ofbyte_calls=0, STRADDLE_64B=NO)')\n"
        "sys.exit(0)\n",
        encoding="utf-8",
    )
    chk_py.chmod(0o755)

    build_bounded = repo / "scripts/build_bounded.sh"
    build_bounded_src = """#!/usr/bin/env bash
exec __PYTHON__ -B - "$0" "$@" <<'PY'
import hashlib, pathlib, sys
repo = pathlib.Path(sys.argv[1]).resolve().parents[1]
argv = sys.argv[2:]
log_p = pathlib.Path(__LOG_P__)
targets = []
i = 0
while i < len(argv):
    a = argv[i]
    if a in ("-j", "-m", "-t", "--threads", "--mem", "--timeout"):
        i += 2
        continue
    if a.startswith("-"):
        i += 1
        continue
    targets.append(a)
    i += 1
with open(log_p, "a", encoding="utf-8") as fh:
    fh.write("BUILD_BOUNDED " + " ".join(targets) + "\\n")
for tgt in targets:
    mod = tgt.lstrip("+").split(":", 1)[0]
    rel = mod.replace(".", "/")
    lean_p = repo / f"{rel}.lean"
    marker = hashlib.sha256(lean_p.read_bytes()).hexdigest()[:12] if lean_p.is_file() else "none"
    ol = repo / f".lake/build/lib/lean/{rel}.olean"
    ol.parent.mkdir(parents=True, exist_ok=True)
    ol.write_text(f"olean:{mod}:{marker}\\n", encoding="utf-8")
    c_p = repo / f".lake/build/ir/{rel}.c"
    c_p.parent.mkdir(parents=True, exist_ok=True)
    init_sym = "runtime_initialize_" + mod.replace(".", "_")
    lines = [
        "#include <lean/lean.h>",
        f"/* mod={mod} marker={marker} */",
        f"LEAN_EXPORT lean_object* {init_sym}(uint8_t builtin) {{ (void)builtin; return lean_io_result_mk_ok(lean_box(0u)); }}",
    ]
    if mod == "LeanQbe.T.FastInterp.Frame":
        lines.append("LEAN_EXPORT lean_object *lp_LeanQbe_LeanQbe_T_FastInterp_Frame_regsZeros = (lean_object *)1;")
    elif mod == "LeanQbe.T.FastInterp.Pack64VM":
        lines.extend([
            f'LEAN_EXPORT const char *fi_vm_build_marker(void) {{ return "{marker}"; }}',
            "LEAN_EXPORT lean_object *lp_LeanQbe_LeanQbe_T_FastInterp_runPackedSafe___redArg(",
            "    lean_object *a, lean_object *b, lean_object *c, lean_object *d, lean_object *e, lean_object *f) {",
            "  (void)a; (void)b; (void)c; (void)d; (void)e; (void)f; return lean_box(0u);",
            "}",
        ])
    c_p.write_text("\\n".join(lines) + "\\n", encoding="utf-8")
PY
"""
    build_bounded.write_text(
        build_bounded_src.replace("__PYTHON__", sys.executable).replace("__LOG_P__", repr(str(log_path))),
        encoding="utf-8",
    )
    build_bounded.chmod(0o755)

    # Create minimal .lean source files for all closure & emit modules.
    all_mods = list(dict.fromkeys([
        *stg_fi.PACK64_VM_CLOSURE_MODULES,
        "LeanQbe.T.FastInterp.Pack64",
        "LeanQbe.T.FastInterp.RB64",
        "LeanQbe.T.FastInterp.ParallelCompile",
        "LeanQbe.T.FastInterp.IrPrepass",
        "LeanQbe.T.Inline",
        "LeanQbe.T.InlinePlan",
        "LeanQbe.T.Examples.FastInterp.KissatFi",
        "LeanQbe.T.Examples.Kissat.Src.Full",
        "LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan",
    ]))
    t0 = int(time.time()) - 1000
    for mod in all_mods:
        lp = repo / f"{mod.replace('.', '/')}.lean"
        lp.parent.mkdir(parents=True, exist_ok=True)
        if mod == "LeanQbe.T.FastInterp.Instr":
            lp.write_text("inductive Instr where\n  | halt\n  deriving Repr\n", encoding="utf-8")
        elif mod == "LeanQbe.T.FastInterp.Pack64VMStep":
            lp.write_text(
                "import LeanQbe.T.FastInterp.Pack64\n-- vm step v1\n",
                encoding="utf-8",
            )
        elif mod == "LeanQbe.T.FastInterp.Pack64VM":
            lp.write_text(
                "import LeanQbe.T.FastInterp.Pack64VMStep\n-- vm loop v1\n",
                encoding="utf-8",
            )
        else:
            lp.write_text(f"-- {mod} v1\n", encoding="utf-8")
        os.utime(lp, (t0, t0))

    prepass_p = repo / "LeanQbe/T/Examples/FastInterp/KissatFiPrepass.lean"
    prepass_p.parent.mkdir(parents=True, exist_ok=True)
    prepass_p.write_text(
        PREPASS_LEAN_TEMPLATE.format(plan_body="[]", tail_marker="init"),
        encoding="utf-8",
    )
    os.utime(prepass_p, (t0, t0))

    # Populate warm_ir with fresh `.c` files for PACK64_VM_CLOSURE_MODULES + `Pack64.c.o.export`.
    t_warm = t0 + 100
    for mod in stg_fi.PACK64_VM_CLOSURE_MODULES:
        lp = repo / f"{mod.replace('.', '/')}.lean"
        marker = hashlib.sha256(lp.read_bytes()).hexdigest()[:12]
        cp = warm_ir / f"{mod.replace('.', '/')}.c"
        _write_module_c_stub(cp, mod, marker)
        os.utime(cp, (t_warm, t_warm))

    # Compile stub liblzma.a and a warm Pack64.c.o.export in one go via toolchain clang.
    tc_dir = find_lean_toolchain_dir(ROOT)
    clang23 = str(tc_dir / "bin/clang")
    ar_bin = str(tc_dir / "bin/llvm-ar") if (tc_dir / "bin/llvm-ar").is_file() else "ar"
    (lz_dir / "lzma.h").write_text(STUB_LZMA_H, encoding="utf-8")
    (lz_dir / "stub_lzma.c").write_text(STUB_LZMA_C, encoding="utf-8")
    run_checked([
        clang23,
        "--target=x86_64-linux-gnu",
        "-isystem", str(tc_dir / "include/clang"),
        "-std=c99",
        "-fPIC",
        "-c", str(lz_dir / "stub_lzma.c"),
        "-o", str(lz_dir / "stub_lzma.o"),
    ])
    run_checked([ar_bin, "rcs", str(lz_dir / "liblzma.a"), str(lz_dir / "stub_lzma.o")])

    warm_pack64_c = warm_ir / "LeanQbe/T/FastInterp/Pack64.c"
    _write_module_c_stub(warm_pack64_c, "LeanQbe.T.FastInterp.Pack64", "warm_init")
    warm_pack64_o = warm_ir / "LeanQbe/T/FastInterp/Pack64.c.o.export"
    run_checked([str(tc_dir / "bin/leanc"), "-c", "-O1", "-DLEAN_EXPORTING", str(warm_pack64_c), "-o", str(warm_pack64_o)])
    os.utime(warm_pack64_c, (t_warm, t_warm))
    os.utime(warm_pack64_o, (t_warm, t_warm))

    # Stub `lake` on PATH (keeping real clang/leanc/llvm-ar/elan intact).
    lake_py = fake_bin / "lake"
    lake_src = """#!__PYTHON__
import hashlib, json, pathlib, re, subprocess, sys
args = sys.argv[1:]
repo = pathlib.Path.cwd()
log_p = pathlib.Path(__LOG_P__)
leanc = __LEANC__
if args[:2] == ["env", "leanc"]:
    sys.exit(subprocess.run([leanc, *args[2:]], check=False).returncode)
if args[:2] == ["env", "lean"]:
    in_lean = pathlib.Path(args[-1])
    if in_lean.name == "LinkProbe.lean":
        print("MOD LeanQbe.T.FastInterp.Pack64")
        sys.exit(0)
    if "-c" in args:
        out_c = pathlib.Path(args[args.index("-c") + 1])
        out_c.parent.mkdir(parents=True, exist_ok=True)
        if in_lean.name.startswith("FiPack64Loader"):
            pk = repo / "LeanQbe/T/FastInterp/Pack64.lean"
            pk_sha = hashlib.sha256(pk.read_bytes()).hexdigest()[:12]
            out_c.write_text(
                "#include <lean/lean.h>\\n"
                f"/* loader_pack64={pk_sha} */\\n"
                "LEAN_EXPORT lean_object *fi_p64_decode_prog(lean_object *b) { (void)b; return lean_box(0u); }\\n",
                encoding="utf-8",
            )
            with open(log_p, "a", encoding="utf-8") as fh:
                fh.write(f"LEAN_LOADER {pk_sha}\\n")
            sys.exit(0)
        if in_lean.name.startswith("EmitKissatP64"):
            txt = in_lean.read_text(encoding="utf-8")
            m_out = re.search(r'IO\\.FS\\.writeBinFile "([^"]+)"', txt)
            m_meta = re.search(r'IO\\.FS\\.writeFile "([^"]+)"', txt)
            out_p64 = m_out.group(1)
            meta_p = m_meta.group(1)
            prepass = repo / "LeanQbe/T/Examples/FastInterp/KissatFiPrepass.lean"
            pack64 = repo / "LeanQbe/T/FastInterp/Pack64.lean"
            payload_sha = hashlib.sha256(prepass.read_bytes() + b"|" + pack64.read_bytes()).hexdigest()
            blob = "LQP64V01" + payload_sha[:24]
            meta_json = '{"stem":"kissat","entry":"kissat_solve_fi","vm_ir":"fi","fns":1,"insns":1,"words_bytes":0,"consts_bytes":0,"std_kernels":0,"p64_bytes":32}\\n'
            out_c.write_text(
                "typedef struct _IO_FILE FILE;\\n"
                "extern FILE *fopen(const char *, const char *);\\n"
                "extern unsigned long fwrite(const void *, unsigned long, unsigned long, FILE *);\\n"
                "extern int fclose(FILE *);\\n"
                "int main(void) {\\n"
                f'  FILE *f1 = fopen("{out_p64}", "wb");\\n'
                f'  if (!f1) return 1; fwrite("{blob}", 1, {len(blob)}, f1); fclose(f1);\\n'
                f'  FILE *f2 = fopen("{meta_p}", "wb");\\n'
                f'  if (!f2) return 2; fwrite({json.dumps(meta_json)}, 1, {len(meta_json)}, f2); fclose(f2);\\n'
                "  return 0;\\n"
                "}\\n",
                encoding="utf-8",
            )
            with open(log_p, "a", encoding="utf-8") as fh:
                fh.write(f"LEAN_EMIT_P64 {in_lean.name} {payload_sha[:12]}\\n")
            sys.exit(0)
sys.stderr.write(f"Unexpected fake lake args: {args}\\n")
sys.exit(2)
"""
    lake_py.write_text(
        lake_src.replace("__PYTHON__", sys.executable)
        .replace("__LOG_P__", repr(str(log_path)))
        .replace("__LEANC__", repr(str(tc_dir / "bin/leanc"))),
        encoding="utf-8",
    )
    lake_py.chmod(0o755)

    env = dict(os.environ)
    env["ELAN_HOME"] = env.get("ELAN_HOME") or str(pathlib.Path.home() / ".elan")
    env["HOME"] = str(home)
    env["PATH"] = f"{fake_bin}:{env.get('PATH', '')}"
    env["LIBLZMA_A"] = str(lz_dir / "liblzma.a")
    env["LIBLZMA_INC"] = str(lz_dir)
    return {
        "repo": repo,
        "home": home,
        "warm_ir": warm_ir,
        "log_path": log_path,
        "env": env,
        "prepass_p": prepass_p,
        "work_dir": td / "work",
        "out_bin": td / "worker_x64",
        "out_p64": td / "kissat.p64",
    }


class TestFiArchiveWorker(unittest.TestCase):
    def test_cache_invalidation_on_lean_edits(self) -> None:
        with tempfile.TemporaryDirectory(prefix="test_fi_cache_inv_") as td_str:
            td = pathlib.Path(td_str)
            ctx = _setup_synthetic_build_workspace(td)
            repo: pathlib.Path = ctx["repo"]  # type: ignore[assignment]
            log_path: pathlib.Path = ctx["log_path"]  # type: ignore[assignment]
            work_dir: pathlib.Path = ctx["work_dir"]  # type: ignore[assignment]
            out_bin: pathlib.Path = ctx["out_bin"]  # type: ignore[assignment]
            out_p64: pathlib.Path = ctx["out_p64"]  # type: ignore[assignment]
            prepass_p: pathlib.Path = ctx["prepass_p"]  # type: ignore[assignment]
            env: dict[str, str] = ctx["env"]  # type: ignore[assignment]

            def run_build() -> tuple[dict, list[str]]:
                before = log_path.read_text(encoding="utf-8").splitlines() if log_path.is_file() else []
                run_checked(
                    [
                        "bash",
                        str(repo / "bench/kissat/build_fi_archive_worker.sh"),
                        "--arch", "x86_64",
                        "-o", str(out_bin),
                        "--emit-p64", str(out_p64),
                        "--work-dir", str(work_dir),
                        "-j", "4",
                    ],
                    cwd=repo,
                    env=env,
                    timeout=120.0,
                )
                after = log_path.read_text(encoding="utf-8").splitlines()
                manifest = json.loads((work_dir / "last_build_manifest.json").read_text(encoding="utf-8"))
                return manifest, after[len(before):]

            # 1. Initial build uses fresh warm_ir for VM closure, builds FiPack64Loader & kissat.p64.
            m1, ev1 = run_build()
            self.assertIn("warm-main-wt", m1["arches"]["x86_64"]["pack64_vm_c_src"])
            self.assertTrue(any(e.startswith("LEAN_EMIT_P64") for e in ev1), ev1)
            p64_sha1 = out_p64.read_bytes()

            # 2. Immediate second build with zero edits hits caches (0 Lake/build_bounded calls!).
            m2, ev2 = run_build()
            self.assertEqual(ev2, [], f"Expected full cache hit on unchanged build, got {ev2}")
            self.assertEqual(out_p64.read_bytes(), p64_sha1)

            # 3. Edit FastInterp/Pack64VM.lean -> warm_ir is now stale; must rebuild into local_ir.
            vm_lean = repo / "LeanQbe/T/FastInterp/Pack64VM.lean"
            vm_lean.write_text(
                "import LeanQbe.T.FastInterp.Pack64VMStep\n-- vm loop v2 edited\n",
                encoding="utf-8",
            )
            m3, ev3 = run_build()
            self.assertTrue(
                any("BUILD_BOUNDED" in e and "LeanQbe.T.FastInterp.Pack64VM" in e for e in ev3),
                ev3,
            )
            self.assertNotIn("warm-main-wt", m3["arches"]["x86_64"]["pack64_vm_c_src"])
            self.assertNotEqual(
                m3["arches"]["x86_64"]["pack64_vm_c_sha256"],
                m1["arches"]["x86_64"]["pack64_vm_c_sha256"],
            )

            # 4. Edit FastInterp/Pack64VMStep.lean -> local_ir is now stale; must rebuild closure C.
            step_lean = repo / "LeanQbe/T/FastInterp/Pack64VMStep.lean"
            step_lean.write_text(
                "import LeanQbe.T.FastInterp.Pack64\n-- vm step v2 edited\n",
                encoding="utf-8",
            )
            _, ev4 = run_build()
            self.assertTrue(
                any("BUILD_BOUNDED" in e and "LeanQbe.T.FastInterp.Pack64VMStep" in e for e in ev4),
                ev4,
            )

            # 5. Edit KissatFiPrepass.lean outside plan_defs -> must still invalidate kissat.p64!
            prepass_p.write_text(
                PREPASS_LEAN_TEMPLATE.format(plan_body="[]", tail_marker="edited_outside_plan"),
                encoding="utf-8",
            )
            _, ev5 = run_build()
            self.assertTrue(any(e.startswith("LEAN_EMIT_P64") for e in ev5), ev5)
            p64_sha5 = out_p64.read_bytes()
            self.assertNotEqual(p64_sha5, p64_sha1)

            # 6. Edit KissatFiPrepass.lean inside kissatFiPlan -> must invalidate kissat.p64!
            prepass_p.write_text(
                PREPASS_LEAN_TEMPLATE.format(plan_body='[("a", ["b"])]', tail_marker="edited_outside_plan"),
                encoding="utf-8",
            )
            _, ev6 = run_build()
            self.assertTrue(any(e.startswith("LEAN_EMIT_P64") for e in ev6), ev6)
            p64_sha6 = out_p64.read_bytes()
            self.assertNotEqual(p64_sha6, p64_sha5)

            # 7. Edit FastInterp/Pack64.lean -> must rebuild Pack64.olean, FiPack64Loader.c, AND kissat.p64!
            pack64_lean = repo / "LeanQbe/T/FastInterp/Pack64.lean"
            pack64_lean.write_text("-- LeanQbe.T.FastInterp.Pack64 edited v2\n", encoding="utf-8")
            _, ev7 = run_build()
            self.assertTrue(any(e.startswith("LEAN_LOADER") for e in ev7), ev7)
            self.assertTrue(any(e.startswith("LEAN_EMIT_P64") for e in ev7), ev7)
            self.assertTrue(
                any("BUILD_BOUNDED" in e and "LeanQbe.T.FastInterp.Pack64" in e for e in ev7),
                ev7,
            )
            self.assertNotEqual(out_p64.read_bytes(), p64_sha6)

    def test_warm_ir_honors_warm_main_cache_wt_and_xdg_cache_home(self) -> None:
        with tempfile.TemporaryDirectory(prefix="test_fi_warm_env_") as td_str:
            td = pathlib.Path(td_str)
            ctx = _setup_synthetic_build_workspace(td)
            repo: pathlib.Path = ctx["repo"]  # type: ignore[assignment]
            home: pathlib.Path = ctx["home"]  # type: ignore[assignment]
            orig_warm_ir: pathlib.Path = ctx["warm_ir"]  # type: ignore[assignment]
            log_path: pathlib.Path = ctx["log_path"]  # type: ignore[assignment]
            base_env: dict[str, str] = ctx["env"]  # type: ignore[assignment]

            # Move warm IR out of HOME/.cache so hardcoded Path.home() / ".cache" would fail!
            xdg_cache = td / "xdg_cache"
            xdg_warm_wt = xdg_cache / "lean-qbe" / "warm-main-wt"
            xdg_warm_wt.parent.mkdir(parents=True, exist_ok=True)
            shutil.move(str(home / ".cache" / "lean-qbe" / "warm-main-wt"), str(xdg_warm_wt))
            assert not orig_warm_ir.exists()

            # 1. XDG_CACHE_HOME resolves warm IR when WARM_MAIN_CACHE_WT is unset/empty.
            work_xdg = td / "work_xdg"
            bin_xdg = td / "worker_xdg"
            env_xdg = {
                **base_env,
                "XDG_CACHE_HOME": str(xdg_cache),
                "WARM_MAIN_CACHE_WT": "",
            }
            run_checked(
                [
                    "bash",
                    str(repo / "bench/kissat/build_fi_archive_worker.sh"),
                    "--arch", "x86_64",
                    "-o", str(bin_xdg),
                    "--work-dir", str(work_xdg),
                    "--skip-lean-build",
                    "-j", "4",
                ],
                cwd=repo,
                env=env_xdg,
                timeout=120.0,
            )
            m_xdg = json.loads((work_xdg / "last_build_manifest.json").read_text(encoding="utf-8"))
            self.assertTrue(
                m_xdg["arches"]["x86_64"]["pack64_vm_c_src"].startswith(str(xdg_warm_wt)),
                m_xdg["arches"]["x86_64"],
            )
            ev_xdg = log_path.read_text(encoding="utf-8").splitlines()
            self.assertFalse(any("BUILD_BOUNDED" in e for e in ev_xdg), ev_xdg)

            # 2. WARM_MAIN_CACHE_WT takes precedence over both XDG_CACHE_HOME and HOME/.cache.
            custom_wt = td / "custom_warm_wt"
            custom_ir = custom_wt / ".lake/build/ir"
            shutil.copytree(xdg_warm_wt / ".lake/build/ir", custom_ir)
            # Differentiate custom_wt's Pack64VM.c marker & timestamp.
            custom_vm_c = custom_ir / "LeanQbe/T/FastInterp/Pack64VM.c"
            _write_module_c_stub(custom_vm_c, "LeanQbe.T.FastInterp.Pack64VM", "custom_wt_marker")
            t_new = int(time.time()) + 100
            for p in custom_ir.rglob("*.c"):
                os.utime(p, (t_new, t_new))

            work_wt = td / "work_wt"
            bin_wt = td / "worker_wt"
            env_wt = {
                **base_env,
                "XDG_CACHE_HOME": str(xdg_cache),
                "WARM_MAIN_CACHE_WT": str(custom_wt),
            }
            run_checked(
                [
                    "bash",
                    str(repo / "bench/kissat/build_fi_archive_worker.sh"),
                    "--arch", "x86_64",
                    "-o", str(bin_wt),
                    "--work-dir", str(work_wt),
                    "--skip-lean-build",
                    "-j", "4",
                ],
                cwd=repo,
                env=env_wt,
                timeout=120.0,
            )
            m_wt = json.loads((work_wt / "last_build_manifest.json").read_text(encoding="utf-8"))
            self.assertTrue(
                m_wt["arches"]["x86_64"]["pack64_vm_c_src"].startswith(str(custom_wt)),
                m_wt["arches"]["x86_64"],
            )
            self.assertNotEqual(
                m_wt["arches"]["x86_64"]["pack64_vm_c_sha256"],
                m_xdg["arches"]["x86_64"]["pack64_vm_c_sha256"],
            )
            ev_wt = log_path.read_text(encoding="utf-8").splitlines()
            self.assertFalse(any("BUILD_BOUNDED" in e for e in ev_wt), ev_wt)

    def test_unknown_verdict_not_coerced_to_sat(self) -> None:
        with tempfile.TemporaryDirectory(prefix="test_fi_unknown_verdict_") as td_str:
            td = pathlib.Path(td_str)
            staging = td / "staging"
            staging.mkdir(parents=True)

            # Suite-A CSV with unknown/dash/empty/indet verdicts that STILL have non-empty C1 times.
            csv_path = td / "suite_a_1207_e190f461.csv"
            csv_path.write_text(
                "id,verdict,x64_c1_s,arm64_c1_s\n"
                "sa_unknown,unknown,0.120,0.140\n"
                "sa_dash,-,0.250,0.280\n"
                "sa_empty,,0.080,0.090\n"
                "sa_indet,indet,0.310,0.320\n"
                "sa_unsat,unsat,0.040,0.045\n"
                "sa_sat,sat,0.060,0.070\n",
                encoding="utf-8",
            )
            rec_path = staging / "suite_a_1207_reconciled.jsonl"
            rec_rows = [
                {"suite_a_id": "sa_unknown", "archive_id": "aid_unk_unsat", "matched": True, "era": "gbd"},
                {"suite_a_id": "sa_dash", "archive_id": "aid_dash_sat", "matched": True, "era": "gbd"},
                {"suite_a_id": "sa_empty", "archive_id": "aid_empty_unsat", "matched": True, "era": "gbd"},
                {"suite_a_id": "sa_indet", "archive_id": "aid_indet_unsat", "matched": True, "era": "gbd"},
                {"suite_a_id": "sa_unsat", "archive_id": "aid_known_unsat", "matched": True, "era": "gbd"},
            ]
            rec_path.write_text("".join(json.dumps(r) + "\n" for r in rec_rows), encoding="utf-8")

            # Paired FastInterp results: unknown-verdict rows solve as UNSAT (rc=20) or SAT (rc=10).
            # Previously, unknown verdicts with non-empty raw_t were coerced to 10 (SAT), causing bogus disagreements on UNSAT!
            res_jsonl = td / "results.jsonl"
            res_rows = [
                {"idx": 1, "archive_id": "aid_unk_unsat", "rc": 20, "expected": "unknown", "disagree": 0, "model_ok": -1, "wall_ms": 90.0},
                {"idx": 2, "archive_id": "aid_dash_sat", "rc": 10, "expected": "unknown", "disagree": 0, "model_ok": 1, "wall_ms": 110.0},
                {"idx": 3, "archive_id": "aid_empty_unsat", "rc": 20, "expected": "unknown", "disagree": 0, "model_ok": -1, "wall_ms": 70.0},
                {"idx": 4, "archive_id": "aid_indet_unsat", "rc": 20, "expected": "unknown", "disagree": 0, "model_ok": -1, "wall_ms": 150.0},
                {"idx": 5, "archive_id": "aid_known_unsat", "rc": 20, "expected": "unsat", "disagree": 0, "model_ok": -1, "wall_ms": 35.0},
            ]
            res_jsonl.write_text("".join(json.dumps(r) + "\n" for r in res_rows), encoding="utf-8")

            out_dir = td / "sum_ok"
            run_checked(
                [
                    "bash",
                    str(ROOT / "bench/kissat/run_fi_76k_devrez.sh"),
                    "--summarize-only", str(res_jsonl),
                    "--staging-dir", str(staging),
                    "--mode", "B1",
                    "--out-dir", str(out_dir),
                ],
                timeout=30.0,
            )
            doc = json.loads((out_dir / "summary.json").read_text(encoding="utf-8"))
            self.assertEqual(doc["disagreements"], 0)
            self.assertEqual(doc["all_c1_solved"]["c1_solved"], 1)
            self.assertEqual(doc["all_c1_solved"]["mutual_solved"], 1)
            unpaired = [b for b in doc["buckets"] if b["bucket"] == "unpaired/C1-TO"]
            self.assertEqual(len(unpaired), 1)
            self.assertEqual(unpaired[0]["tasks"], 4)
            self.assertEqual(unpaired[0]["c1_solved"], 0)

            # Confirm real SAT-vs-UNSAT disagreement still fails loudly (rc=1).
            rec_path.write_text(
                rec_path.read_text(encoding="utf-8")
                + json.dumps({"suite_a_id": "sa_sat", "archive_id": "aid_bad", "matched": True, "era": "gbd"})
                + "\n",
                encoding="utf-8",
            )
            res_bad = td / "results_bad.jsonl"
            res_bad.write_text(
                res_jsonl.read_text(encoding="utf-8")
                + json.dumps({"idx": 6, "archive_id": "aid_bad", "rc": 20, "expected": "unknown", "disagree": 0, "model_ok": -1, "wall_ms": 50.0})
                + "\n",
                encoding="utf-8",
            )
            bad_out = td / "sum_bad"
            proc_bad = subprocess.run(
                [
                    "bash",
                    str(ROOT / "bench/kissat/run_fi_76k_devrez.sh"),
                    "--summarize-only", str(res_bad),
                    "--staging-dir", str(staging),
                    "--mode", "B1",
                    "--out-dir", str(bad_out),
                ],
                cwd=str(ROOT),
                capture_output=True,
                text=True,
                timeout=30.0,
                check=False,
            )
            self.assertEqual(proc_bad.returncode, 1)
            bad_doc = json.loads((bad_out / "summary.json").read_text(encoding="utf-8"))
            self.assertEqual(bad_doc["disagreements"], 1)

    def test_mode_b2_summarize_emits_paired_csv_xz_and_clamps_mode_a(self) -> None:
        with tempfile.TemporaryDirectory(prefix="test_fi_b2_csv_") as td_str:
            td = pathlib.Path(td_str)
            staging = td / "staging"
            staging.mkdir(parents=True)

            # Paired C1 @15s JSONL (3 solved, 1 timeout=124, 1 pret-unknown=1) + sibling results_x64.jsonl.xz (with C4).
            c1_jsonl = td / "c1_x64_76k.jsonl"
            c1_rows = [
                {"idx": 1, "archive_id": "aid_fast", "c1_rc": 10, "c1_ms": 40.0},
                {"idx": 2, "archive_id": "aid_subms", "c1_rc": 20, "c1_ms": 0.4},
                {"idx": 3, "archive_id": "aid_slow_b2", "c1_rc": 10, "c1_ms": 12000.0},
                {"idx": 4, "archive_id": "aid_c1_to", "c1_rc": 124, "c1_ms": 15000.0},
                {"idx": 5, "archive_id": "satlib_pret_1", "c1_rc": 1, "c1_ms": 0.3},
            ]
            c1_jsonl.write_text("".join(json.dumps(r) + "\n" for r in c1_rows), encoding="utf-8")

            c4_xz = td / "results_x64.jsonl.xz"
            c4_rows = [
                {"idx": 1, "archive_id": "aid_fast", "c1": {"rc": 10, "wall_ms": 40.0}, "c4": {"rc": 10, "wall_ms": 55.0}},
                {"idx": 2, "archive_id": "aid_subms", "c1": {"rc": 20, "wall_ms": 0.4}, "c4": {"rc": 20, "wall_ms": 0.3}},
                {"idx": 3, "archive_id": "aid_slow_b2", "c1": {"rc": 10, "wall_ms": 12000.0}, "c4": {"rc": 10, "wall_ms": 13500.0}},
                {"idx": 4, "archive_id": "aid_c1_to", "c1": {"rc": 124, "wall_ms": 15000.0}, "c4": {"rc": 124, "wall_ms": 15000.0}},
                {"idx": 5, "archive_id": "satlib_pret_1", "c1": {"rc": 1, "wall_ms": 0.3}, "c4": {"rc": 1, "wall_ms": 0.3}},
            ]
            c4_xz.write_bytes(
                lzma.compress("".join(json.dumps(r) + "\n" for r in c4_rows).encode("utf-8"))
            )

            res_jsonl = td / "results.jsonl"
            res_rows = [
                {"idx": 1, "archive_id": "aid_fast", "rc": 10, "expected": "sat", "disagree": 0, "model_ok": 1, "wall_ms": 120.5},
                {"idx": 2, "archive_id": "aid_subms", "rc": 20, "expected": "unsat", "disagree": 0, "model_ok": -1, "wall_ms": 0.35},
                # Solved at 45s in Mode B2: timeout in Mode A (@15s), solved in Mode B1 (@150s)!
                {"idx": 3, "archive_id": "aid_slow_b2", "rc": 10, "expected": "sat", "disagree": 0, "model_ok": 1, "wall_ms": 45000.0},
                {"idx": 4, "archive_id": "aid_c1_to", "rc": 124, "expected": "sat", "disagree": 0, "model_ok": -1, "wall_ms": 15005.0},
                {"idx": 5, "archive_id": "satlib_pret_1", "rc": 0, "expected": "unknown", "disagree": 0, "model_ok": -1, "wall_ms": 0.5},
            ]
            res_jsonl.write_text("".join(json.dumps(r) + "\n" for r in res_rows), encoding="utf-8")

            out_dir = td / "out_b2"
            run_checked(
                [
                    "bash",
                    str(ROOT / "bench/kissat/run_fi_76k_devrez.sh"),
                    "--summarize-only", str(res_jsonl),
                    "--mode", "B2",
                    "--arch", "x86_64",
                    "--vm-ir", "rb64",
                    "--c1-results", str(c1_jsonl),
                    "--staging-dir", str(staging),
                    "--out-dir", str(out_dir),
                ],
                timeout=60.0,
            )

            doc = json.loads((out_dir / "summary.json").read_text(encoding="utf-8"))
            self.assertEqual(doc["vm_ir"], "rb64")
            self.assertEqual(doc["disagreements"], 0)
            self.assertTrue(doc["sat_model_ok_all"])
            self.assertEqual(doc["fi_solved"], 3)
            self.assertEqual(doc["mode_a_projection"]["fi_solved"], 2)

            mode_a_xz = out_dir / "survival_mode_A_15s.csv.xz"
            mode_b1_xz = out_dir / "survival_mode_B1_150s.csv.xz"
            self.assertTrue(mode_a_xz.is_file())
            self.assertTrue(mode_b1_xz.is_file())

            a_txt = lzma.decompress(mode_a_xz.read_bytes()).decode("utf-8")
            self.assertIn("# timeout_s: 15", a_txt)
            self.assertIn("# x64_cpu: AMD EPYC Zen 5", a_txt)
            a_body = [ln for ln in a_txt.splitlines() if ln and not ln.startswith("#")]
            a_rows = {r["id"]: r for r in csv.DictReader(a_body)}
            self.assertEqual(len(a_rows), 5)
            self.assertEqual(a_rows["aid_fast"]["x64_c1_ms"], "40")
            self.assertEqual(a_rows["aid_fast"]["x64_c4_ms"], "55")
            self.assertEqual(a_rows["aid_fast"]["x64_fi_ms"], "120")
            # Sub-ms solves clamp to 1 ms so plot_dual_arch_survival does not drop them.
            self.assertEqual(a_rows["aid_subms"]["x64_c1_ms"], "1")
            self.assertEqual(a_rows["aid_subms"]["x64_c4_ms"], "1")
            self.assertEqual(a_rows["aid_subms"]["x64_fi_ms"], "1")
            # 45s solve in Mode B2 is projected to timeout ("") at @15s.
            self.assertEqual(a_rows["aid_slow_b2"]["x64_c1_ms"], "12000")
            self.assertEqual(a_rows["aid_slow_b2"]["x64_fi_ms"], "")
            self.assertEqual(a_rows["aid_c1_to"]["x64_fi_ms"], "")
            self.assertEqual(a_rows["satlib_pret_1"]["x64_fi_ms"], "")

            b_txt = lzma.decompress(mode_b1_xz.read_bytes()).decode("utf-8")
            self.assertIn("# timeout_s: 150", b_txt)
            b_body = [ln for ln in b_txt.splitlines() if ln and not ln.startswith("#")]
            b_rows = {r["id"]: r for r in csv.DictReader(b_body)}
            self.assertEqual(set(b_rows.keys()), {"aid_fast", "aid_subms", "aid_slow_b2"})
            self.assertNotIn("x64_c4_ms", b_rows["aid_fast"])
            self.assertEqual(b_rows["aid_slow_b2"]["x64_fi_ms"], "45000")

    def test_run_fi_76k_devrez_readiness_guards(self) -> None:
        sh_path = ROOT / "bench/kissat/run_fi_76k_devrez.sh"
        sh_txt = sh_path.read_text(encoding="utf-8")
        self.assertNotIn("-r 1000", sh_txt)
        self.assertIn("-r 400000", sh_txt)
        self.assertIn("memory.limit_in_bytes", sh_txt)
        self.assertIn("memory.failcnt", sh_txt)
        self.assertIn("pick_live_ssh_sock", sh_txt)
        self.assertIn("ControlMaster=auto", sh_txt)
        self.assertIn("ControlPersist=4h", sh_txt)
        self.assertIn("gzip -1 -c", sh_txt)
        self.assertNotIn('scp "${DEVREZ_SSH_OPTS[@]}" "root@${COMPUTE_FQDN}:${REMOTE_DIR}/results.jsonl"', sh_txt)
        self.assertIn("TAR_STREAMS=8", sh_txt)
        self.assertIn("JOBS=160", sh_txt)
        self.assertIn('LEASE_DURATION="2h"', sh_txt)
        self.assertIn("--vm-ir", sh_txt)
        self.assertIn("--strict-silicon", sh_txt)
        self.assertIn("REMOTE_SMOKE_OK", sh_txt)
        self.assertIn("PT_DYNAMIC", sh_txt)

        help_res = run_checked(["bash", str(sh_path), "--help"], timeout=10.0)
        self.assertIn("--vm-ir", help_res.stdout)
        self.assertIn("--strict-silicon", help_res.stdout)

        bad_ir = subprocess.run(
            ["bash", str(sh_path), "--vm-ir", "bogus"],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            timeout=10.0,
            check=False,
        )
        self.assertEqual(bad_ir.returncode, 2)

    @unittest.skipUnless(
        os.environ.get("RUN_FI_ARCHIVE_E2E") == "1",
        "heavy E2E build/sweep; run test_fi_archive_worker.py directly or set RUN_FI_ARCHIVE_E2E=1",
    )
    def test_end_to_end_build_smoke_and_oom_retry_timeout(self) -> None:
        staging_dir = DEFAULT_STAGING_DIR.resolve()
        work_dir = DEFAULT_WORK_DIR.resolve()
        work_dir.mkdir(parents=True, exist_ok=True)
        has_archive_staging = (
            staging_dir.is_dir()
            and (staging_dir / "tasks_full_archive_lpt.tsv").is_file()
            and (staging_dir / "cnfs").is_dir()
        )

        with tempfile.TemporaryDirectory(prefix="test_fi_archive_worker_") as td_str:
            td = pathlib.Path(td_str)
            p64_path = td / "kissat.p64"
            build_out = td / "bins"
            build_out.mkdir(parents=True, exist_ok=True)

            dual_arch = DEFAULT_GRTE_ARM_SYSROOT.is_dir()
            arch_flag = "both" if dual_arch else "x86_64"
            print(f"[1/5] Building static kissat_fi_archive_worker (--arch {arch_flag}) + kissat.p64 ...")
            build_res = run_checked(
                [
                    "bash",
                    str(ROOT / "bench/kissat/build_fi_archive_worker.sh"),
                    "--arch", arch_flag,
                    "--out", str(build_out if dual_arch else (build_out / "kissat_fi_archive_worker_x86_64")),
                    "--emit-p64", str(p64_path),
                    "--work-dir", str(work_dir),
                    "-j", str(DEFAULT_JOBS),
                ],
                timeout=900.0,
            )
            print(build_res.stdout.strip())

            worker_x64 = build_out / "kissat_fi_archive_worker_x86_64"
            self.assertTrue(worker_x64.is_file() and os.access(worker_x64, os.X_OK), f"Missing {worker_x64}")
            self.assertEqual(p64_path.read_bytes()[:8], b"LQP64V01", "Invalid kissat.p64 header")

            chk_x64 = run_checked(
                [
                    sys.executable, "-B", str(ROOT / "scripts/check_pack64_vm.py"),
                    "--root", str(ROOT), "--elf", str(worker_x64),
                ],
                timeout=60.0,
            )
            print(f"[check_pack64_vm x86_64] {chk_x64.stdout.strip()}")
            self.assertIn("STRADDLE_64B=NO", chk_x64.stdout)
            self.assertIn("opcode_jmp_tables=1", chk_x64.stdout)
            self.assertIn("ofbyte_calls=0", chk_x64.stdout)

            if dual_arch:
                worker_arm64 = build_out / "kissat_fi_archive_worker_aarch64"
                self.assertTrue(
                    worker_arm64.is_file() and os.access(worker_arm64, os.X_OK),
                    f"Missing {worker_arm64}",
                )

            # 2. Build 100+ real .cnf.xz (when staged) + std18 uncompressed .cnf sweep TSV.
            print("[2/5] Staging archive .cnf.xz tasks + std18 ...")
            xz_rows: list[tuple[int, str, pathlib.Path, str, int, float]] = []
            timeout_target: tuple[int, str, pathlib.Path] | None = None
            if has_archive_staging:
                xz_rows, timeout_target = select_smoke_archive_rows(staging_dir, min_xz_count=108)

            std18_dir = td / "std18_cnfs"
            std18_res = run_checked(
                [
                    sys.executable, "-B", str(ROOT / "scripts/perf/bench_util.py"),
                    "stage-kissat-cnfs", "--root", str(ROOT), "--out-dir", str(std18_dir),
                ],
                timeout=60.0,
            )
            std18_paths = [pathlib.Path(ln.strip()) for ln in std18_res.stdout.splitlines() if ln.strip()]
            self.assertEqual(len(std18_paths), 18)

            sweep_tsv = td / "tasks_smoke.tsv"
            tsv_lines: list[str] = []
            for idx, aid, lp, exp, mem_mb, to_s in xz_rows:
                tsv_lines.append(f"{idx}\t{aid}\t{lp}\t{exp}\t{mem_mb}\t{to_s:.3f}\n")
            for s_idx, sp in enumerate(std18_paths, start=900000):
                stem = sp.stem
                exp = "unsat" if "unsat" in stem or stem.startswith(("php_", "c0")) else "-"
                if "sat" in stem and "unsat" not in stem:
                    exp = "sat"
                tsv_lines.append(f"{s_idx}\tstd18_{stem}\t{sp}\t{exp}\t64\t30.000\n")
            sweep_tsv.write_text("".join(tsv_lines), encoding="utf-8")

            total_tasks = len(tsv_lines)
            print(f"[3/5] Running kissat_fi_archive_worker on {total_tasks} CNFs ({len(xz_rows)} .cnf.xz + 18 std18) ...")
            sweep_jsonl = td / "results_smoke.jsonl"
            run_res = run_checked(
                [
                    str(worker_x64),
                    "--p64", str(p64_path),
                    "--tasks", str(sweep_tsv),
                    "--out", str(sweep_jsonl),
                    "-j", str(DEFAULT_JOBS),
                    "--max-work-mb", "512",
                ],
                timeout=600.0,
            )
            print(run_res.stderr.strip())

            rows = [json.loads(ln) for ln in sweep_jsonl.read_text(encoding="utf-8").splitlines() if ln.strip()]
            self.assertEqual(len(rows), total_tasks)

            sat_rows = 0
            unsat_rows = 0
            for r in rows:
                self.assertEqual(REQUIRED_JSONL_KEYS - set(r.keys()), set(), f"Missing keys in {r}")
                self.assertEqual(int(r["disagree"]), 0, f"Verdict disagreement: {r}")
                rc = int(r["rc"])
                self.assertIn(rc, (10, 20), f"Expected solve rc in (10, 20): {r}")
                if rc == 10:
                    sat_rows += 1
                    self.assertEqual(int(r["model_ok"]), 1, f"SAT model_ok != 1: {r}")
                else:
                    unsat_rows += 1
                    self.assertEqual(int(r["model_ok"]), -1, f"UNSAT model_ok != -1: {r}")
                self.assertTrue(16 <= int(r["work_mb"]) <= 512, f"Unexpected work_mb: {r}")
            if has_archive_staging:
                self.assertGreaterEqual(sat_rows, 30)
                self.assertGreaterEqual(unsat_rows, 30)

            # 3. Deliberate short timeout isolation (rc=124 + respawn), OOM-retry telemetry on
            #    SIGALRM timeout, multi-stream .cnf.xz, and truncated .cnf.xz rejection.
            print("[4/5] Verifying timeout rc=124, OOM-retry telemetry on timeout, & .xz edge cases ...")
            multistream_xz = td / "multistream_sat.cnf.xz"
            multistream_xz.write_bytes(
                lzma.compress(b"c stream 1\np cnf 3 3\n1 2 0\n")
                + lzma.compress(b"-1 3 0\n-2 -3 0\n")
            )
            fast_unsat_xz = td / "fast_unsat.cnf.xz"
            fast_unsat_xz.write_bytes(lzma.compress(b"p cnf 1 2\n1 0\n-1 0\n"))

            # Small-byte hard PHP(12, 11) with mv=200000: 16 MiB OOMs on init (<1ms) -> retries at 64 MiB -> hits SIGALRM timeout!
            oom_to_xz = td / "oom_timeout_php.cnf.xz"
            oom_to_xz.write_bytes(lzma.compress(build_php_dimacs(12, 11, declared_vars=200000)))

            if timeout_target is not None:
                to_idx, to_aid, to_path = timeout_target
            else:
                to_idx, to_aid, to_path = (2, "php_timeout_target", oom_to_xz)

            to_tsv = td / "tasks_timeout.tsv"
            to_tsv.write_text(
                f"1\tmultistream_sat\t{multistream_xz}\tsat\t64\t10.000\n"
                f"{to_idx}\t{to_aid}\t{to_path}\t-\t512\t0.050\n"
                f"3\toom_timeout_php\t{oom_to_xz}\t-\t512\t0.150\n"
                f"4\tpost_timeout_unsat\t{fast_unsat_xz}\tunsat\t64\t10.000\n",
                encoding="utf-8",
            )
            to_jsonl = td / "results_timeout.jsonl"
            to_res = run_checked(
                [
                    str(worker_x64),
                    "--p64", str(p64_path),
                    "--tasks", str(to_tsv),
                    "--out", str(to_jsonl),
                    "-j", "1",
                    "--max-work-mb", "512",
                ],
                timeout=30.0,
            )
            print(to_res.stderr.strip())
            to_rows = {
                r["archive_id"]: r
                for r in (json.loads(l) for l in to_jsonl.read_text(encoding="utf-8").splitlines() if l.strip())
            }
            self.assertEqual(len(to_rows), 4)
            self.assertEqual(to_rows["multistream_sat"]["rc"], 10)
            self.assertEqual(to_rows["multistream_sat"]["model_ok"], 1)
            self.assertEqual(to_rows[to_aid]["rc"], 124)
            self.assertLess(float(to_rows[to_aid]["wall_ms"]), 2000.0)
            self.assertEqual(to_rows["oom_timeout_php"]["rc"], 124)
            self.assertGreaterEqual(int(to_rows["oom_timeout_php"]["oom_retries"]), 1)
            self.assertGreaterEqual(int(to_rows["oom_timeout_php"]["work_mb"]), 64)
            self.assertEqual(to_rows["post_timeout_unsat"]["rc"], 20)

            trunc_xz = td / "truncated.cnf.xz"
            valid_xz_bytes = lzma.compress(b"p cnf 2 2\n1 2 0\n-1 -2 0\n")
            trunc_xz.write_bytes(valid_xz_bytes[:-12])
            trunc_tsv = td / "tasks_trunc.tsv"
            trunc_tsv.write_text(f"99\ttruncated_case\t{trunc_xz}\tsat\t64\t5.000\n", encoding="utf-8")
            trunc_proc = subprocess.run(
                [str(worker_x64), "--p64", str(p64_path), "--tasks", str(trunc_tsv), "--out", str(td / "trunc.jsonl")],
                capture_output=True,
                text=True,
                timeout=15.0,
                check=False,
            )
            self.assertNotEqual(trunc_proc.returncode, 0)

            if has_archive_staging:
                print("[5/5] Verifying run_fi_76k_devrez.sh summary & Mode A/B1/B2 orchestration ...")
                sum_dir = td / "summary_out"
                sum_res = run_checked(
                    [
                        "bash",
                        str(ROOT / "bench/kissat/run_fi_76k_devrez.sh"),
                        "--summarize-only", str(sweep_jsonl),
                        "--staging-dir", str(staging_dir),
                        "--mode", "B1",
                        "--out-dir", str(sum_dir),
                    ],
                    timeout=60.0,
                )
                print(sum_res.stdout.strip())
                sum_doc = json.loads((sum_dir / "summary.json").read_text(encoding="utf-8"))
                self.assertEqual(sum_doc["disagreements"], 0)
                self.assertTrue(sum_doc["sat_model_ok_all"])
                self.assertGreaterEqual(sum_doc["all_c1_solved"]["mutual_solved"], 40)
                self.assertIsNotNone(sum_doc["all_c1_solved"]["w_gm"])

                for mode_chk in ("A", "B1", "B2"):
                    m_dir = td / f"verify_{mode_chk}"
                    run_checked(
                        [
                            "bash",
                            str(ROOT / "bench/kissat/run_fi_76k_devrez.sh"),
                            "--verify-only",
                            "--mode", mode_chk,
                            "--sample", "25",
                            "--staging-dir", str(staging_dir),
                            "--worker-bin", str(worker_x64),
                            "--p64", str(p64_path),
                            "--out-dir", str(m_dir),
                        ],
                        timeout=60.0,
                    )
                    gen_tsv = m_dir / f"tasks_mode_{mode_chk}_local.tsv"
                    self.assertEqual(len(gen_tsv.read_text(encoding="utf-8").splitlines()), 25)

            print(
                f"SMOKE_TEST_OK: elf_x64={worker_x64.stat().st_size}B "
                f"p64={p64_path.stat().st_size}B "
                f"verified_cnfs={total_tasks} (xz={len(xz_rows)}, std18=18, sat={sat_rows}, unsat={unsat_rows}) "
                f"disagreements=0 timeout_rc124=OK oom_retries_on_timeout={to_rows['oom_timeout_php']['oom_retries']} modes_A_B1_B2=OK"
            )


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--staging-dir", type=pathlib.Path, default=DEFAULT_ARCHIVE_STAGING)
    ap.add_argument("-j", "--jobs", type=int, default=DEFAULT_JOBS)
    ap.add_argument("--work-dir", type=pathlib.Path, default=DEFAULT_WORK_DIR)
    ap.add_argument("--fast", action="store_true", help="Skip heavy E2E build/sweep test")
    args, remaining = ap.parse_known_args()
    DEFAULT_STAGING_DIR = args.staging_dir
    DEFAULT_JOBS = args.jobs
    DEFAULT_WORK_DIR = args.work_dir
    if not args.fast and os.environ.get("CHECK_NO_LAKE_TESTS") != "1":
        os.environ.setdefault("RUN_FI_ARCHIVE_E2E", "1")
    unittest.main(argv=[sys.argv[0], *remaining])
