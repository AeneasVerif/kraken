#!/usr/bin/env python3
"""End-to-end local smoke & regression suite for `KISSAT-FI-ARCHIVE-RUNNER`.

Validates:
  1. Extracting `kissat.p64` and building static `kissat_fi_archive_worker` (raw unmodified
     `leanc` C + ThinLTO + static `liblzma.a`, dual-arch `x86_64` + `aarch64` when sysroot is
     present) and passing `scripts/check_pack64_vm.py --elf` (`STRADDLE_64B=NO`,
     `opcode_jmp_tables=1`, `ofbyte_calls=0`).
  2. Running `kissat_fi_archive_worker` on 100+ real `.cnf.xz` tasks from
     `archive_76k/staging/tasks_full_archive_lpt.tsv` (spanning multiple eras + `Hard-10`
     sample) plus all 18 canonical `std18` `.cnf` fixtures, asserting `0` verdict disagreements
     and `100%` `model_ok == 1` on SAT.
  3. Process-isolated `setitimer(ITIMER_REAL)` timeout (`timeout_s=0.05` -> clean `rc=124` and
     worker respawn under `-j 1`), multi-stream `.cnf.xz` decoding, and loud rejection of
     truncated `.cnf.xz` files.
  4. Mode `A` / `B1` / `B2` task preparation and bucketed `W-GM` / `W-AM` / `Median` / `p90`
     summary generation via `bench/kissat/run_fi_76k_devrez.sh`.
"""
from __future__ import annotations

import argparse
import csv
import json
import lzma
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
ROOT = SCRIPT_DIR.parents[1]

DEFAULT_ARCHIVE_STAGING = pathlib.Path(
    "/usr/local/google/home/andreser/.gemini/jetski/brain/"
    "ad74adeb-c945-4c68-8e5a-2fcbac9e36e8/scratch/archive_76k/staging"
)
DEFAULT_GRTE_ARM_SYSROOT = pathlib.Path(
    "/google/src/head/depot/google3/third_party/grte/v5_arm/release/usr/grte/v5"
)
REMOTE_CNF_PREFIX = "/export/hda3/tmp/leanqbe_76k/cnfs/"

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
}

# Canonical Hard-10 CNFs reconciled inside archive_76k (0.19s..0.55s native C1 -> ~2s..5s FI).
HARD10_SAMPLE_SUBSTRS = (
    "Break_triple_10_32",
    "vlsat3_a07",
    "rpoc_xits_15_SAT",
    "DimacsSorterHalf_32_1",
)

# Heavy Hard-10 CNF (~2.5s native C1 -> ~30s FI) used for the 50ms timeout isolation test.
TIMEOUT_TARGET_SUBSTRS = (
    "minxor032",
    "vmpc_26",
    "DimacsSorter_31_0",
)


def run_checked(cmd: list[str], *, cwd: pathlib.Path = ROOT, timeout: float = 600.0) -> subprocess.CompletedProcess[str]:
    res = subprocess.run(
        cmd,
        cwd=str(cwd),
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
    fast_gbd_rows: list[tuple[int, str, pathlib.Path, str, int]] = []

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
            elif exp in ("sat", "unsat") and mem_mb <= 64:
                fast_gbd_rows.append(rec)

    selected: list[tuple[int, str, pathlib.Path, str, int, float]] = []
    seen_aids: set[str] = set()

    def add_row(idx: int, aid: str, lp: pathlib.Path, exp: str, mem_mb: int, to_s: float = 60.0) -> None:
        if aid in seen_aids:
            return
        assert lp.is_file(), f"Missing staged .cnf.xz file: {lp}"
        seen_aids.add(aid)
        selected.append((idx, aid, lp, exp, mem_mb, to_s))

    # 1. Explicit Hard-10 sample CNFs from archive_76k (preserving tasks_full_archive_lpt.tsv expected_verdict).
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

    # 2. Heavy timeout target CNF from Hard-10.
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

    # 3. Stratified GBD/SATLIB Suite-A real .cnf.xz rows across difficulty buckets (<50ms, 50-200ms, 0.2-0.4s).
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

    # 4. Top up to >= min_xz_count real .cnf.xz rows using stratified SATLIB rows across all SATLIB tracks.
    need_more = max(0, min_xz_count - len(selected))
    if need_more > 0:
        # Take from tail/middle of LPT SATLIB list (fast 20..100-var SATLIB instances across tracks).
        pool = satlib_rows[len(satlib_rows) // 4 :]
        step = max(1.0, len(pool) / float(need_more + 4))
        for i in range(need_more + 4):
            if len(selected) >= min_xz_count:
                break
            idx, aid, lp, exp, mem_mb = pool[min(len(pool) - 1, int(i * step))]
            add_row(idx, aid, lp, exp, mem_mb, 30.0)

    assert len(selected) >= 100, f"Expected >=100 .cnf.xz tasks, selected {len(selected)}"
    return selected, timeout_target


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--staging-dir", type=pathlib.Path, default=DEFAULT_ARCHIVE_STAGING)
    ap.add_argument("-j", "--jobs", type=int, default=min(16, os.cpu_count() or 8))
    ap.add_argument("--work-dir", type=pathlib.Path, default=pathlib.Path("/tmp/fi_archive_worker_build"))
    args = ap.parse_args()

    staging_dir = args.staging_dir.resolve()
    work_dir = args.work_dir.resolve()
    work_dir.mkdir(parents=True, exist_ok=True)

    with tempfile.TemporaryDirectory(prefix="test_fi_archive_worker_") as td_str:
        td = pathlib.Path(td_str)
        p64_path = td / "kissat.p64"
        build_out = td / "bins"
        build_out.mkdir(parents=True, exist_ok=True)

        dual_arch = DEFAULT_GRTE_ARM_SYSROOT.is_dir()
        arch_flag = "both" if dual_arch else "x86_64"
        print(f"[1/5] Building static kissat_fi_archive_worker (--arch {arch_flag}) + kissat.p64 ...")
        build_cmd = [
            "bash",
            str(ROOT / "bench/kissat/build_fi_archive_worker.sh"),
            "--arch",
            arch_flag,
            "--out",
            str(build_out if dual_arch else (build_out / "kissat_fi_archive_worker_x86_64")),
            "--emit-p64",
            str(p64_path),
            "--work-dir",
            str(work_dir),
            "-j",
            str(args.jobs),
        ]
        build_res = run_checked(build_cmd, timeout=900.0)
        print(build_res.stdout.strip())

        worker_x64 = build_out / "kissat_fi_archive_worker_x86_64"
        assert worker_x64.is_file() and os.access(worker_x64, os.X_OK), f"Missing {worker_x64}"
        assert p64_path.is_file() and p64_path.read_bytes()[:8] == b"LQP64V01", "Invalid kissat.p64 header"

        chk_x64 = run_checked(
            [sys.executable, "-B", str(ROOT / "scripts/check_pack64_vm.py"),
             "--root", str(ROOT), "--elf", str(worker_x64)],
            timeout=60.0,
        )
        print(f"[check_pack64_vm x86_64] {chk_x64.stdout.strip()}")
        assert "STRADDLE_64B=NO" in chk_x64.stdout, f"Expected STRADDLE_64B=NO, got:\n{chk_x64.stdout}"
        assert "opcode_jmp_tables=1" in chk_x64.stdout, f"Expected opcode_jmp_tables=1:\n{chk_x64.stdout}"
        assert "ofbyte_calls=0" in chk_x64.stdout, f"Expected ofbyte_calls=0:\n{chk_x64.stdout}"

        if dual_arch:
            worker_arm64 = build_out / "kissat_fi_archive_worker_aarch64"
            assert worker_arm64.is_file() and os.access(worker_arm64, os.X_OK), f"Missing {worker_arm64}"

        # 2. Build 100+ real .cnf.xz + std18 uncompressed .cnf sweep TSV.
        print("[2/5] Staging 100+ real archive .cnf.xz tasks + std18 + Hard-10 sample ...")
        xz_rows, timeout_target = select_smoke_archive_rows(staging_dir, min_xz_count=108)

        std18_dir = td / "std18_cnfs"
        std18_res = run_checked(
            [sys.executable, "-B", str(ROOT / "scripts/perf/bench_util.py"),
             "stage-kissat-cnfs", "--root", str(ROOT), "--out-dir", str(std18_dir)],
            timeout=60.0,
        )
        std18_paths = [pathlib.Path(ln.strip()) for ln in std18_res.stdout.splitlines() if ln.strip()]
        assert len(std18_paths) == 18, f"Expected 18 std18 CNFs, got {len(std18_paths)}"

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
                "-j", str(args.jobs),
                "--max-work-mb", "512",
            ],
            timeout=600.0,
        )
        print(run_res.stderr.strip())

        rows = [json.loads(ln) for ln in sweep_jsonl.read_text(encoding="utf-8").splitlines() if ln.strip()]
        assert len(rows) == total_tasks, f"Expected {total_tasks} JSONL rows, got {len(rows)}"

        sat_rows = 0
        unsat_rows = 0
        for r in rows:
            missing_k = REQUIRED_JSONL_KEYS - set(r.keys())
            assert not missing_k, f"Missing JSONL keys {missing_k} in row {r}"
            assert int(r["disagree"]) == 0, f"Verdict disagreement in row: {r}"
            rc = int(r["rc"])
            assert rc in (10, 20), f"Expected all smoke CNFs to solve (10 or 20), got: {r}"
            if rc == 10:
                sat_rows += 1
                assert int(r["model_ok"]) == 1, f"SAT row failed model_ok=1 check: {r}"
            else:
                unsat_rows += 1
                assert int(r["model_ok"]) == -1, f"Expected model_ok=-1 on UNSAT row: {r}"
            assert 16 <= int(r["work_mb"]) <= 512, f"Unexpected work_mb in row: {r}"

        assert sat_rows >= 30 and unsat_rows >= 30, (
            f"Expected balanced SAT/UNSAT coverage, got sat={sat_rows} unsat={unsat_rows}"
        )

        # 3. Deliberate short timeout isolation (timeout_s=0.05 -> rc=124 + worker respawn)
        #    plus multi-stream .cnf.xz and truncated .cnf.xz tests.
        print("[4/5] Verifying timeout_s=0.05 process isolation (rc=124 + respawn) & .xz edge cases ...")
        multistream_xz = td / "multistream_sat.cnf.xz"
        multistream_xz.write_bytes(
            lzma.compress(b"c stream 1\np cnf 3 3\n1 2 0\n")
            + lzma.compress(b"-1 3 0\n-2 -3 0\n")
        )
        fast_unsat_xz = td / "fast_unsat.cnf.xz"
        fast_unsat_xz.write_bytes(lzma.compress(b"p cnf 1 2\n1 0\n-1 0\n"))

        to_idx, to_aid, to_path = timeout_target
        to_tsv = td / "tasks_timeout.tsv"
        to_tsv.write_text(
            f"1\tmultistream_sat\t{multistream_xz}\tsat\t64\t10.000\n"
            f"{to_idx}\t{to_aid}\t{to_path}\t-\t512\t0.050\n"
            f"3\tpost_timeout_unsat\t{fast_unsat_xz}\tunsat\t64\t10.000\n",
            encoding="utf-8",
        )
        to_jsonl = td / "results_timeout.jsonl"
        # Use -j 1 to prove slot 0 cleanly terminates on SIGALRM (rc=124) and respawns for task 3!
        to_res = run_checked(
            [
                str(worker_x64),
                "--p64", str(p64_path),
                "--tasks", str(to_tsv),
                "--out", str(to_jsonl),
                "-j", "1",
            ],
            timeout=30.0,
        )
        print(to_res.stderr.strip())
        to_rows = {r["archive_id"]: r for r in (json.loads(l) for l in to_jsonl.read_text(encoding="utf-8").splitlines() if l.strip())}
        assert len(to_rows) == 3, f"Expected 3 rows from timeout test, got {to_rows}"
        assert to_rows["multistream_sat"]["rc"] == 10 and to_rows["multistream_sat"]["model_ok"] == 1
        assert to_rows[to_aid]["rc"] == 124, f"Expected rc=124 on 0.05s timeout, got {to_rows[to_aid]}"
        assert float(to_rows[to_aid]["wall_ms"]) < 2000.0, f"Timeout took too long: {to_rows[to_aid]}"
        assert to_rows["post_timeout_unsat"]["rc"] == 20, "Worker failed to respawn after SIGALRM timeout!"

        # Truncated .cnf.xz must fail loudly with non-zero exit code.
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
        assert trunc_proc.returncode != 0, "Expected non-zero exit code on truncated .cnf.xz!"

        # 4. Verify run_fi_76k_devrez.sh bucketed summary + Mode A / B1 / B2 task preparation.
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
        assert sum_doc["disagreements"] == 0
        assert sum_doc["sat_model_ok_all"] is True
        assert sum_doc["all_c1_solved"]["mutual_solved"] >= 40
        assert sum_doc["all_c1_solved"]["w_gm"] is not None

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
            assert len(gen_tsv.read_text(encoding="utf-8").splitlines()) == 25

        print(
            f"SMOKE_TEST_OK: elf_x64={worker_x64.stat().st_size}B "
            f"p64={p64_path.stat().st_size}B "
            f"verified_cnfs={total_tasks} (xz={len(xz_rows)}, std18=18, sat={sat_rows}, unsat={unsat_rows}) "
            f"disagreements=0 timeout_rc124=OK modes_A_B1_B2=OK"
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
