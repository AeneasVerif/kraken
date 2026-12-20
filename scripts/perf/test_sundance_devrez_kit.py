#!/usr/bin/env python3
"""Deterministic offline unit and integration tests for SUN-ROAD-9 DevRez kit.

Covers:
  1. `bench/sundance/remote_sundance_runner.c`: static ELF64 build, 4-stage timing
     (`solve_only_ms`, `solve_emit_ms`, `check_ms`, `total_certified_ms`, `cert_bytes`)
     in `sundance_bench_v1` JSONL, ABBA interleaving, multi-worker `--jobs`, `subArt`
     fail-close, integrity failure detection, and process-group `SIGKILL` timeouts.
  2. `scripts/perf/stage_sundance_static.py`: dry-run plan, corpus SHA-256 staging,
     and real end-to-end Sundance C0 solver + verified checker execution.
  3. `bench/sundance/run_devrez.sh`: `--verify-bins-only` (`x86_64` & `aarch64`),
     `>1h` duration guard, SmartNIC `0xd0c` rejection, and `trap cleanup EXIT`
     zero-leak `POST_AUDIT`.
  4. 9th/10th C0 compiler gates `--include-sundance-check` and unified `CheckCoreExt`
     (`292`-fn `checkCoreExtMod`, `cpc_check_sundance_core_bytes`, `0x0087 flags=1` Cutsat)
     in `c0_8suite_profile.py`, `stage_sundance_static.py`, and `run_multilane_bench.py`.
"""
from __future__ import annotations

import json
import os
import pathlib
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

PERF_DIR = pathlib.Path(__file__).resolve().parent
ROOT = PERF_DIR.parents[1]
for _p in (str(PERF_DIR), str(ROOT / "scripts/sundance"), str(ROOT / "bench/sundance")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import asm_census as ac  # noqa: E402
import bench_util as bu  # noqa: E402
import c0_8suite_profile as prof  # noqa: E402
import fuzz_cert_adversarial as fca  # noqa: E402
import gen_micro_suite  # noqa: E402
import run_multilane_bench as rmb  # noqa: E402
import stage_c0_8suite_static as stg8  # noqa: E402
import stage_sundance_static as stg_sun  # noqa: E402


def _has_aarch64_cc() -> bool:
    try:
        ac.find_cc("aarch64")
        return True
    except FileNotFoundError:
        return False


def build_lia1_cutsat_cpcp_pair() -> tuple[bytes, bytes]:
    """Build a valid CPCP v1 (`0x0087`, `flags=1`) `LIA1` Cutsat cert (`2*x <= 1 /\\ 1 <= 2*x`)."""
    prob = fca.ProbSpec(
        sorts=[fca.SortRec(0, fca.SORT_BOOL), fca.SortRec(1, fca.SORT_INT)],
        syms=[fca.SymRec(0, fca.SYM_FUN, 0, 1, 0)],
        lits=[1, 2],
        nodes=[
            fca.NodeRec(fca.NOP_SYM_REF, fca.AR_SYMREF, 1, 0, 0),       # 0: x
            fca.NodeRec(fca.NOP_INT_POS, fca.AR_LITERAL, 1, 0, 1),      # 1: 1
            fca.NodeRec(fca.NOP_INT_POS, fca.AR_LITERAL, 1, 1, 1),      # 2: 2
            fca.NodeRec(fca.NOP_INT_MUL, fca.AR_INLINE2, 1, 2, 0),      # 3: 2*x
            fca.NodeRec(fca.NOP_INT_LE, fca.AR_INLINE2, 0, 3, 1),       # 4: 2*x <= 1
            fca.NodeRec(fca.NOP_INT_LE, fca.AR_INLINE2, 0, 1, 3),       # 5: 1 <= 2*x
            fca.NodeRec(fca.NOP_BOOL_FALSE, fca.AR_INLINE0, 0, 0, 0),   # 6: false
        ],
        asserts=[4, 5],
    ).encode()

    # `LIA1` problem: hyp 0 is `2*x - 1 <= 0`, hyp 1 is `-2*x + 1 <= 0`
    lp_words = [
        0x3141494C | (1 << 32),  # LIA1 | (n_vars=1 << 32)
        2,                       # n_hyps = 2
        0 | (1 << 8), (-1) & 0xFFFFFFFFFFFFFFFF, 0, 0, 2,
        0 | (1 << 8), 1, 0, 0, (-2) & 0xFFFFFFFFFFFFFFFF,
    ]
    lp = struct.pack(f"<{len(lp_words)}Q", *lp_words)

    # `LIAC` Mode-0 certificate:
    #   id 2: CEIL_DIV(0, 2) -> x + 0 <= 0
    #   id 3: CEIL_DIV(1, 2) -> -x + 1 <= 0
    #   id 4: FARKAS(LE, [(2, 1), (3, 1)]) -> 1 <= 0
    #   UNSAT(4)
    lc_words = [
        0x4341494C, 0, 8, 2,     # LIAC magic, mode=0, max_facts=8, max_depth=2
        2, 0, 2,                 # OP_CEIL_DIV, src=0, d=2
        2, 1, 2,                 # OP_CEIL_DIV, src=1, d=2
        1, 0, 2, 2, 1, 3, 1,     # OP_FARKAS, out_kind=LE, [(2,1),(3,1)]
        6, 4,                    # OP_UNSAT, id=4
    ]
    lc = struct.pack(f"<{len(lc_words)}Q", *lc_words)
    lp_pad = fca.pad8_bytes(lp)
    lc_pad = fca.pad8_bytes(lc)
    vmap = fca.u32s_to_bytes([0, 0, 0])  # [0, 0, x0_tid=0]
    cert = fca.CertSpec(
        steps=[
            fca.StepRec(fca.STEP_ASSUME, 4, (), (0,)),
            fca.StepRec(fca.STEP_ASSUME, 5, (), (1,)),
            fca.StepRec(fca.STEP_SUB_LIA, 6, (0, 1), (0, len(lp), len(lp_pad), len(lc)), flags=1),
        ],
        aux=lp_pad + lc_pad + vmap,
        scratch_bytes=16384,
    ).encode()
    return prob, cert


def build_minimal_cpcp_bytes(opcodes: list[int]) -> bytes:
    """Build a minimal valid 64B-header CPCP v1 step stream for subcert_kinds inspection."""
    step_words: list[int] = []
    for i, opc in enumerate(opcodes):
        step_words.extend([opc & 0xFFFF, i, 0, 0])
    hdr = bytearray(64)
    struct.pack_into("<I", hdr, 0, 0x50435043)  # "CPCP"
    struct.pack_into("<I", hdr, 4, 1)           # version 1
    struct.pack_into("<I", hdr, 28, len(opcodes))
    struct.pack_into("<I", hdr, 32, len(step_words))
    body = b"".join(struct.pack("<I", w) for w in step_words)
    pad = (8 - (len(body) % 8)) % 8
    return bytes(hdr) + body + (b"\x00" * pad)


def compile_host_remote_runner(out_bin: pathlib.Path) -> pathlib.Path:
    cc_bin = stg8.resolve_cc_for_arch("x86_64")
    with tempfile.TemporaryDirectory() as td:
        base_link, _ = stg8.probe_static_linker(cc_bin, "x86_64", pathlib.Path(td))
        stg_sun.compile_remote_sundance_runner(ROOT, "x86_64", cc_bin, base_link, out_bin)
    return out_bin


MOCK_SOLVER_AND_CHECKER_C = r"""#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

static void write_bytes(const char *path, const uint8_t *buf, size_t n) {
  if (!path) return;
  FILE *f = fopen(path, "wb");
  if (!f) exit(2);
  if (n > 0 && fwrite(buf, 1, n, f) != n) exit(2);
  fclose(f);
}

static void wr32(uint8_t *p, size_t off, uint32_t v) {
  p[off] = (uint8_t)(v & 0xFFu);
  p[off + 1] = (uint8_t)((v >> 8) & 0xFFu);
  p[off + 2] = (uint8_t)((v >> 16) & 0xFFu);
  p[off + 3] = (uint8_t)((v >> 24) & 0xFFu);
}

int main(int argc, char **argv) {
#ifdef IS_CHECKER
  const char *prob_p = NULL, *cert_p = NULL;
  int exit_zero = 0;
  for (int i = 1; i < argc; i++) {
    if (strcmp(argv[i], "--work-mb") == 0) { i++; }
    else if (strcmp(argv[i], "--json") == 0) {}
    else if (strcmp(argv[i], "--exit-zero") == 0) { exit_zero = 1; }
    else if (!prob_p) prob_p = argv[i];
    else cert_p = argv[i];
  }
  FILE *cf = cert_p ? fopen(cert_p, "rb") : NULL;
  if (!cf) return 2;
  uint8_t buf[128];
  size_t n = fread(buf, 1, sizeof(buf), cf);
  fclose(cf);
  /* Reject if cert contains subArt (0x0088) or corrupt sentinel byte 0xFE at offset 60. */
  int rc = 1;
  if (n < 64 || buf[60] == 0xFEu) rc = 0;
  if (n >= 68) {
    uint32_t opc = (uint32_t)buf[64] | ((uint32_t)buf[65] << 8);
    if (opc == 0x0088u) rc = 0;
  }
  printf("{\"check_rc\":%d,\"check_ms\":0.420,\"prob_bytes\":64,\"cert_bytes\":%zu,\"cert_steps\":2}\n",
         rc, n);
  return exit_zero ? 0 : (rc == 1 ? 0 : 1);
#else
  const char *mode = "certified";
  const char *emit_prob = NULL, *emit_cert = NULL, *emit_mdl = NULL;
  const char *in_p = NULL, *mdl_in = NULL;
  for (int i = 1; i < argc; i++) {
    if (strcmp(argv[i], "--mode") == 0 && i + 1 < argc) mode = argv[++i];
    else if (strcmp(argv[i], "--work-mb") == 0 && i + 1 < argc) i++;
    else if (strcmp(argv[i], "--emit-prob") == 0 && i + 1 < argc) emit_prob = argv[++i];
    else if (strcmp(argv[i], "--emit-cert") == 0 && i + 1 < argc) emit_cert = argv[++i];
    else if (strcmp(argv[i], "--emit-model") == 0 && i + 1 < argc) emit_mdl = argv[++i];
    else if (strcmp(argv[i], "--json-telem") == 0) {}
    else if (!in_p) in_p = argv[i];
    else mdl_in = argv[i];
  }
  (void)mdl_in;
  const char *order_log = getenv("MOCK_SUN_ORDER_LOG");
  if (order_log && strcmp(mode, "solve-only") == 0 && in_p) {
    FILE *lf = fopen(order_log, "a");
    if (lf) { fprintf(lf, "%s:%s\n", LANE_TAG, in_p); fclose(lf); }
  }
  if (strcmp(mode, "check-model") == 0) {
    if (mdl_in != NULL) {
      FILE *mf = fopen(mdl_in, "rb");
      if (mf) {
        uint8_t mb[16];
        memset(mb, 0, sizeof(mb));
        (void)fread(mb, 1, sizeof(mb), mf);
        fclose(mf);
        if (mb[4] == 0xEEu) {
          printf("{\"mode\":\"check-model\",\"model_ok\":0,\"internal_ms\":0.050}\n");
          return 1;
        }
      }
    }
    printf("{\"mode\":\"check-model\",\"model_ok\":1,\"internal_ms\":0.050}\n");
    return 0;
  }
  FILE *f = fopen(in_p, "rb");
  if (!f) return 2;
  char tag[128];
  memset(tag, 0, sizeof(tag));
  (void)fread(tag, 1, sizeof(tag) - 1, f);
  fclose(f);

  if (strstr(tag, "HANG") != NULL) {
    pid_t ch = fork();
    if (ch == 0) { sleep(30); _exit(0); }
    sleep(30);
    return 0;
  }
  if (strstr(tag, "CONTRA") != NULL && strcmp(LANE_TAG, "laneB") == 0) {
    tag[0] = '\0';
    strcpy(tag, "CASE_SAT");
  }
  if (strstr(tag, "CASE_SAT") != NULL || strstr(tag, "CASE_BADMODEL") != NULL ||
      strstr(tag, "CASE_NOMODEL") != NULL) {
    if (strcmp(mode, "solve-only") == 0) {
      printf("{\"mode\":\"solve-only\",\"verdict\":\"sat\",\"rc\":10,\"engine_id\":4,\"n_nodes\":12,\"n_asserts\":2,\"internal_ms\":1.250}\n");
      return 10;
    }
    uint8_t prob[64], mdl[16];
    memset(prob, 0, sizeof(prob));
    memset(mdl, 0, sizeof(mdl));
    wr32(prob, 0, 0x31435043u);
    wr32(mdl, 0, 0x4D544153u);
    if (strstr(tag, "CASE_BADMODEL") != NULL) mdl[4] = 0xEEu;
    if (strstr(tag, "CASE_NOMODEL") == NULL) {
      write_bytes(emit_prob, prob, sizeof(prob));
      write_bytes(emit_mdl, mdl, sizeof(mdl));
    }
    printf("{\"mode\":\"solve-emit\",\"verdict\":\"sat\",\"rc\":10,\"engine_id\":4,\"n_nodes\":12,\"n_asserts\":2,\"prob_bytes\":64,\"cert_bytes\":0,\"cert_steps\":0,\"internal_ms\":1.500,\"telem_hash\":\"0x1111222233334444\"}\n");
    return 10;
  }

  int is_subart = (strstr(tag, "CASE_SUBART") != NULL);
  int is_badcert = (strstr(tag, "CASE_BADCERT") != NULL);
  if (strcmp(mode, "solve-only") == 0) {
    printf("{\"mode\":\"solve-only\",\"verdict\":\"unsat\",\"rc\":20,\"engine_id\":4,\"n_nodes\":20,\"n_asserts\":3,\"internal_ms\":2.100}\n");
    return 20;
  }
  uint8_t prob[64], cert[96];
  memset(prob, 0, sizeof(prob));
  memset(cert, 0, sizeof(cert));
  wr32(prob, 0, 0x31435043u);
  wr32(cert, 0, 0x50435043u);
  wr32(cert, 4, 1u);
  wr32(cert, 28, 2u);
  wr32(cert, 32, 8u);
  if (is_badcert) cert[60] = 0xFEu;
  wr32(cert, 64, is_subart ? 0x0088u : 0x0084u);
  wr32(cert, 80, 0x0083u);
  write_bytes(emit_prob, prob, sizeof(prob));
  write_bytes(emit_cert, cert, sizeof(cert));
  printf("{\"mode\":\"solve-emit\",\"verdict\":\"unsat\",\"rc\":20,\"engine_id\":4,\"n_nodes\":20,\"n_asserts\":3,\"prob_bytes\":64,\"cert_bytes\":96,\"cert_steps\":2,\"internal_ms\":2.750,\"telem_hash\":\"0xabcdef0123456789\"}\n");
  return 20;
#endif
}
"""


class TestSundanceDevRezKit(unittest.TestCase):
    def test_stage_sundance_dry_run_and_corpus_materialization(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-B", str(PERF_DIR / "stage_sundance_static.py"),
             "--arch", "both", "--tier", "dev", "--dry-run"],
            capture_output=True, text=True, check=True,
        )
        plan = json.loads(proc.stdout)
        self.assertEqual(plan["checker"], "checkcore")
        self.assertEqual(plan["checker_entry"], "cpc_check_sundance_core_bytes")
        self.assertEqual(plan["arches"], ["x86_64", "aarch64"])
        self.assertEqual(plan["estimated_instances"], 324)
        self.assertEqual(
            plan["binaries_per_arch"],
            ["sundance_c", "sundance_qbe", "sundance_chk_c", "sundance_chk_qbe", "remote_sundance_runner"],
        )

        proc_leg = subprocess.run(
            [sys.executable, "-B", str(PERF_DIR / "stage_sundance_static.py"),
             "--arch", "x86_64", "--tier", "dev", "--checker", "legacy", "--dry-run"],
            capture_output=True, text=True, check=True,
        )
        plan_leg = json.loads(proc_leg.stdout)
        self.assertEqual(plan_leg["checker"], "checkcore")
        self.assertEqual(plan_leg["checker_entry"], "cpc_check_sundance_core_bytes")

        with tempfile.TemporaryDirectory() as td:
            out_dir = pathlib.Path(td)
            rows = stg_sun.stage_sundance_corpus(ROOT, tier="smoke", out_dir=out_dir)
            self.assertEqual(len(rows), 16)
            smt2_rows = [r for r in rows if r["kind"] == "smt2"]
            chk_rows = [r for r in rows if r["kind"] == "cpc1_chk"]
            self.assertEqual(len(smt2_rows), 12)
            self.assertEqual(len(chk_rows), 4)
            for r in rows:
                self.assertTrue((out_dir / r["rel_path"]).is_file())
                if r["kind"] == "cpc1_chk":
                    self.assertTrue((out_dir / r["cert_rel"]).is_file())

    def test_remote_runner_static_elf64_and_cli_validation(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            runner = compile_host_remote_runner(pathlib.Path(td) / "remote_sundance_runner")
            info = bu.inspect_elf_static(runner)
            self.assertEqual(info["elf_arch"], "x86_64")
            self.assertFalse(info["has_pt_interp"])
            self.assertFalse(info["has_pt_dynamic"])

            h = subprocess.run([str(runner), "--help"], capture_output=True, text=True)
            self.assertEqual(h.returncode, 0)
            self.assertIn("--instances", h.stdout + h.stderr)

            bad = subprocess.run([str(runner), "--bogus-flag"], capture_output=True, text=True)
            self.assertEqual(bad.returncode, 2)

            miss = subprocess.run([str(runner)], capture_output=True, text=True)
            self.assertEqual(miss.returncode, 2)

    def test_remote_runner_4stage_timing_abba_and_parallel_jsonl(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdir = pathlib.Path(td)
            (tdir / "bin").mkdir()
            (tdir / "smt2").mkdir()
            (tdir / "micro").mkdir()
            runner = compile_host_remote_runner(tdir / "bin/remote_sundance_runner")
            cc = shutil.which("gcc") or shutil.which("clang")
            assert cc is not None

            mock_src = tdir / "mock.c"
            mock_src.write_text(MOCK_SOLVER_AND_CHECKER_C, encoding="utf-8")
            subprocess.run([cc, "-std=c99", "-O2", '-DLANE_TAG="laneA"', str(mock_src), "-o", str(tdir / "bin/sol_a")], check=True)
            subprocess.run([cc, "-std=c99", "-O2", '-DLANE_TAG="laneB"', str(mock_src), "-o", str(tdir / "bin/sol_b")], check=True)
            subprocess.run([cc, "-std=c99", "-O2", "-DIS_CHECKER", str(mock_src), "-o", str(tdir / "bin/chk_qbe")], check=True)

            (tdir / "smt2/u1.smt2").write_text("CASE_UNSAT\n", encoding="utf-8")
            (tdir / "smt2/s1.smt2").write_text("CASE_SAT\n", encoding="utf-8")
            (tdir / "smt2/bv_art.smt2").write_text("CASE_SUBART\n", encoding="utf-8")
            (tdir / "micro/c1.prob").write_bytes(b"CPC1" + b"\x00" * 60)
            (tdir / "micro/c1.cert").write_bytes(build_minimal_cpcp_bytes([0x0082, 0x0083]))

            inst_tsv = tdir / "instances.tsv"
            inst_tsv.write_text(
                "#id\ttheory\tkind\trel_path\tsha256\texpected\tcert_rel\n"
                "u1\tQF_LIA\tsmt2\tsmt2/u1.smt2\tsha_u1\tunsat\t-\n"
                "s1\tQF_LIA\tsmt2\tsmt2/s1.smt2\tsha_s1\tsat\t-\n"
                "bv_art\tQF_BV\tsmt2\tsmt2/bv_art.smt2\tsha_art\tany\t-\n"
                "c1\tQF_UF\tcpc1_chk\tmicro/c1.prob\tsha_c1\tunsat\tmicro/c1.cert\n",
                encoding="utf-8",
            )
            lanes_tsv = tdir / "lanes.tsv"
            lanes_tsv.write_text(
                "#lane_id\tkind\tsolver_bin\tchecker_bin\talt_checker_bin\n"
                "sun_qbe_x64\tsundance_4stage\tbin/sol_a\tbin/chk_qbe\t-\n"
                "sun_c0_x64\tsundance_4stage\tbin/sol_b\tbin/chk_qbe\t-\n"
                "sun_chk_qbe\tchecker_only\tbin/chk_qbe\t-\t-\n",
                encoding="utf-8",
            )

            order_log = tdir / "order.log"
            out_abba = tdir / "abba.jsonl"
            env = dict(os.environ)
            env["MOCK_SUN_ORDER_LOG"] = str(order_log)
            res = subprocess.run(
                [
                    str(runner), "--bundle-dir", str(tdir),
                    "--instances", str(inst_tsv), "--lanes", str(lanes_tsv),
                    "--out", str(out_abba), "--run-id", "test_run", "--git-sha", "abc123456",
                    "--arch", "x86_64", "--suite-tier", "dev",
                    "--reps", "2", "--jobs", "1", "--order", "abba", "--no-pin",
                ],
                env=env, capture_output=True, text=True, check=True,
            )
            self.assertIn("integrity_failures=0", res.stderr)

            # Verify ABBA lane interleaving (`A, B, B, A`) per smt2 instance.
            tags = [ln.split(":", 1)[0] for ln in order_log.read_text(encoding="utf-8").splitlines()]
            self.assertEqual(tags[:4], ["laneA", "laneB", "laneB", "laneA"])

            rows = [json.loads(ln) for ln in out_abba.read_text(encoding="utf-8").splitlines() if ln.strip()]
            # 3 smt2 * 2 lanes * 2 reps (12) + 1 cpc1_chk * 1 lane * 2 reps (2) = 14 rows
            self.assertEqual(len(rows), 14)
            for r in rows:
                self.assertEqual(r["schema"], "sundance_bench_v1")
                self.assertIsNone(r["error_tag"])

            u_row = next(r for r in rows if r["instance_id"] == "u1" and r["lane"] == "sun_qbe_x64")
            self.assertEqual(u_row["verdict"], "unsat")
            self.assertEqual(u_row["proof_mode"], "cpcp_checked")
            self.assertAlmostEqual(u_row["solve_only_ms"], 2.100, places=3)
            self.assertAlmostEqual(u_row["solve_emit_ms"], 2.750, places=3)
            self.assertAlmostEqual(u_row["check_ms"], 0.420, places=3)
            self.assertAlmostEqual(u_row["total_certified_ms"], 3.170, places=3)
            self.assertAlmostEqual(u_row["proof_emit_ms"], 0.650, places=3)
            self.assertEqual(u_row["cert_bytes"], 96)
            self.assertEqual(u_row["prob_bytes"], 64)
            self.assertEqual(u_row["cert_steps"], 2)
            self.assertEqual(u_row["subcert_kinds"], ["subLfk", "subLrat"])
            self.assertEqual(u_row["check_rc"], 1)

            s_row = next(r for r in rows if r["instance_id"] == "s1" and r["lane"] == "sun_qbe_x64")
            self.assertEqual(s_row["verdict"], "sat")
            self.assertEqual(s_row["proof_mode"], "model_checked")
            self.assertTrue(s_row["model_ok"])
            self.assertEqual(s_row["cert_bytes"], 0)
            self.assertAlmostEqual(s_row["check_ms"], 0.0, places=3)
            self.assertAlmostEqual(s_row["total_certified_ms"], s_row["solve_emit_ms"], places=3)

            art_row = next(r for r in rows if r["instance_id"] == "bv_art")
            self.assertEqual(art_row["verdict"], "unknown")
            self.assertEqual(art_row["proof_mode"], "subart_failclosed")
            self.assertEqual(art_row["check_rc"], 0)

            chk_row = next(r for r in rows if r["instance_id"] == "c1")
            self.assertEqual(chk_row["lane"], "sun_chk_qbe")
            self.assertEqual(chk_row["verdict"], "unsat")
            self.assertEqual(chk_row["subcert_kinds"], ["subCc", "subLrat"])
            self.assertAlmostEqual(chk_row["check_ms"], 0.420, places=3)

            # Verify parallel `--jobs 2` worker pool serializes subcert_kinds & 4-stage fields identically.
            out_par = tdir / "par.jsonl"
            subprocess.run(
                [
                    str(runner), "--bundle-dir", str(tdir),
                    "--instances", str(inst_tsv), "--lanes", str(lanes_tsv),
                    "--out", str(out_par), "--reps", "1", "--jobs", "2", "--no-pin",
                ],
                capture_output=True, text=True, check=True,
            )
            par_rows = [json.loads(ln) for ln in out_par.read_text(encoding="utf-8").splitlines() if ln.strip()]
            self.assertEqual(len(par_rows), 7)
            par_u = next(r for r in par_rows if r["instance_id"] == "u1" and r["lane"] == "sun_qbe_x64")
            self.assertEqual(par_u["subcert_kinds"], ["subLfk", "subLrat"])
            self.assertAlmostEqual(par_u["total_certified_ms"], 3.170, places=3)

    def test_remote_runner_integrity_failures_and_sigkill_timeout(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdir = pathlib.Path(td)
            (tdir / "bin").mkdir()
            (tdir / "smt2").mkdir()
            runner = compile_host_remote_runner(tdir / "bin/remote_sundance_runner")
            cc = shutil.which("gcc") or shutil.which("clang")
            assert cc is not None
            mock_src = tdir / "mock.c"
            mock_src.write_text(MOCK_SOLVER_AND_CHECKER_C, encoding="utf-8")
            subprocess.run([cc, "-std=c99", "-O2", '-DLANE_TAG="laneA"', str(mock_src), "-o", str(tdir / "bin/sol_a")], check=True)
            subprocess.run([cc, "-std=c99", "-O2", '-DLANE_TAG="laneB"', str(mock_src), "-o", str(tdir / "bin/sol_b")], check=True)
            subprocess.run([cc, "-std=c99", "-O2", "-DIS_CHECKER", str(mock_src), "-o", str(tdir / "bin/chk_qbe")], check=True)

            (tdir / "smt2/badcert.smt2").write_text("CASE_BADCERT\n", encoding="utf-8")
            (tdir / "smt2/contra.smt2").write_text("CONTRA\n", encoding="utf-8")
            (tdir / "smt2/hang.smt2").write_text("HANG\n", encoding="utf-8")

            lanes_tsv = tdir / "lanes.tsv"
            lanes_tsv.write_text(
                "#lane_id\tkind\tsolver_bin\tchecker_bin\talt_checker_bin\n"
                "sun_qbe_x64\tsundance_4stage\tbin/sol_a\tbin/chk_qbe\t-\n"
                "sun_c0_x64\tsundance_4stage\tbin/sol_b\tbin/chk_qbe\t-\n",
                encoding="utf-8",
            )

            # 1) Corrupted CPCP cert + cross-lane SAT/UNSAT contradiction -> exit 1
            inst_bad = tdir / "inst_bad.tsv"
            inst_bad.write_text(
                "badc\tQF_LIA\tsmt2\tsmt2/badcert.smt2\tsha1\tunsat\t-\n"
                "cont\tQF_LIA\tsmt2\tsmt2/contra.smt2\tsha2\tany\t-\n",
                encoding="utf-8",
            )
            out_bad = tdir / "bad.jsonl"
            r_fail = subprocess.run(
                [str(runner), "--bundle-dir", str(tdir), "--instances", str(inst_bad),
                 "--lanes", str(lanes_tsv), "--out", str(out_bad), "--no-pin"],
                capture_output=True, text=True,
            )
            self.assertEqual(r_fail.returncode, 1)
            bad_rows = [json.loads(ln) for ln in out_bad.read_text(encoding="utf-8").splitlines()]
            tags = {r["error_tag"] for r in bad_rows if r["error_tag"]}
            self.assertIn("cert_check_failed", tags)
            self.assertIn("verdict_contradiction", tags)

            # 2) Hanging process group killed cleanly at --timeout 0.25s
            inst_hang = tdir / "inst_hang.tsv"
            inst_hang.write_text("hg\tQF_LIA\tsmt2\tsmt2/hang.smt2\tsha3\tany\t-\n", encoding="utf-8")
            out_hang = tdir / "hang.jsonl"
            subprocess.run(
                [str(runner), "--bundle-dir", str(tdir), "--instances", str(inst_hang),
                 "--lanes", str(lanes_tsv), "--out", str(out_hang),
                 "--timeout", "0.25", "--no-pin"],
                capture_output=True, text=True, check=True,
            )
            hang_rows = [json.loads(ln) for ln in out_hang.read_text(encoding="utf-8").splitlines()]
            self.assertTrue(all(r["verdict"] == "timeout" for r in hang_rows))

            # 3) SAT with rejected model (`model_ok=0`) or missing model file MUST fail closed!
            (tdir / "smt2/badmdl.smt2").write_text("CASE_BADMODEL\n", encoding="utf-8")
            (tdir / "smt2/nomdl.smt2").write_text("CASE_NOMODEL\n", encoding="utf-8")
            inst_mdl = tdir / "inst_mdl.tsv"
            inst_mdl.write_text(
                "bm\tQF_DT\tsmt2\tsmt2/badmdl.smt2\tsha4\tunsat\t-\n"
                "nm\tQF_DT\tsmt2\tsmt2/nomdl.smt2\tsha5\tunsat\t-\n",
                encoding="utf-8",
            )
            out_mdl = tdir / "mdl_fc.jsonl"
            subprocess.run(
                [str(runner), "--bundle-dir", str(tdir), "--instances", str(inst_mdl),
                 "--lanes", str(lanes_tsv), "--out", str(out_mdl), "--no-pin"],
                capture_output=True, text=True, check=True,
            )
            mdl_rows = [json.loads(ln) for ln in out_mdl.read_text(encoding="utf-8").splitlines()]
            self.assertEqual(len(mdl_rows), 4)
            for mr in mdl_rows:
                self.assertEqual(mr["verdict"], "unknown")
                self.assertEqual(mr["proof_mode"], "model_failclosed")
                self.assertIs(mr["model_ok"], False)
                self.assertEqual(mr["exit_code"], 0)
                self.assertIsNone(mr["error_tag"])

    def test_real_sundance_c0_4stage_end_to_end(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bdir = pathlib.Path(td) / "bundle_x64"
            manifest = stg_sun.stage_sundance_arch_bundle(
                arch="x86_64", out_dir=bdir, tier="smoke", limit=4, jobs=8, skip_qbe=True,
            )
            self.assertEqual(manifest["checker"], "checkcore")
            self.assertEqual(manifest["checker_entry"], "cpc_check_sundance_core_bytes")
            self.assertIn("sundance_c", manifest["binaries"])
            self.assertIn("sundance_chk_c", manifest["binaries"])
            self.assertIn("remote_sundance_runner", manifest["binaries"])

            # Verify unified `checkCoreExtMod` checker on valid micro CPCP certs + `0x0087 flags=1` Cutsat.
            chk_bin = bdir / "bin/sundance_chk_c"
            cut_dir = pathlib.Path(td) / "cutsat_case"
            cut_dir.mkdir()
            cut_prob, cut_cert = build_lia1_cutsat_cpcp_pair()
            (cut_dir / "cutsat.prob").write_bytes(cut_prob)
            (cut_dir / "cutsat.cpcp").write_bytes(cut_cert)
            cut_res = subprocess.run(
                [str(chk_bin), "--json", str(cut_dir / "cutsat.prob"), str(cut_dir / "cutsat.cpcp")],
                capture_output=True, text=True, check=True,
            )
            self.assertEqual(json.loads(cut_res.stdout)["check_rc"], 1)

            bad_cert = bytearray(cut_cert)
            bad_cert[-1] ^= 0xFF
            (cut_dir / "bad.cpcp").write_bytes(bytes(bad_cert))
            bad_res = subprocess.run(
                [str(chk_bin), "--json", str(cut_dir / "cutsat.prob"), str(cut_dir / "bad.cpcp")],
                capture_output=True, text=True,
            )
            self.assertEqual(bad_res.returncode, 1)
            self.assertEqual(json.loads(bad_res.stdout)["check_rc"], 0)

            valid_micro_ids = {"micro_chk_lrat_64", "micro_chk_lrat_512", "micro_chk_dt"}
            micro_certs = [
                m for m in gen_micro_suite.generate_micro_suite()
                if m.cert_bytes is not None and m.case_id in valid_micro_ids
            ]
            self.assertEqual(len(micro_certs), 3)
            for item in micro_certs:
                assert item.prob_bytes is not None and item.cert_bytes is not None
                pp = cut_dir / f"{item.case_id}.prob"
                cp = cut_dir / f"{item.case_id}.cpcp"
                pp.write_bytes(item.prob_bytes)
                cp.write_bytes(item.cert_bytes)
                mr = subprocess.run(
                    [str(chk_bin), "--json", str(pp), str(cp)],
                    capture_output=True, text=True, check=True,
                )
                self.assertEqual(json.loads(mr.stdout)["check_rc"], 1, item.case_id)

            out_jsonl = pathlib.Path(td) / "real_results.jsonl"
            subprocess.run(
                [
                    str(bdir / "bin/remote_sundance_runner"),
                    "--bundle-dir", str(bdir),
                    "--instances", str(bdir / "instances.tsv"),
                    "--lanes", str(bdir / "lanes.tsv"),
                    "--out", str(out_jsonl),
                    "--timeout", "5.0",
                    "--no-pin",
                ],
                capture_output=True, text=True, check=True,
            )
            rows = [json.loads(ln) for ln in out_jsonl.read_text(encoding="utf-8").splitlines() if ln.strip()]
            self.assertGreaterEqual(len(rows), 8)
            self.assertTrue(all(r["error_tag"] is None for r in rows))
            unsat_rows = [r for r in rows if r["lane"] == "sun_c0_x64" and r["verdict"] == "unsat"]
            self.assertGreaterEqual(len(unsat_rows), 1)
            for ur in unsat_rows:
                self.assertEqual(ur["check_rc"], 1)
                self.assertGreater(ur["cert_bytes"], 64)
                self.assertGreaterEqual(ur["total_certified_ms"], ur["solve_emit_ms"])

    def test_run_devrez_sh_verify_bins_only_and_mocked_4layer_lifecycle(self) -> None:
        run_sh = ROOT / "bench/sundance/run_devrez.sh"
        with tempfile.TemporaryDirectory() as td:
            tdir = pathlib.Path(td)
            # 1) Compile real minimal static ELF64 binaries for x86_64 (and aarch64 if cross-CC present) and test --verify-bins-only.
            arches = ("x86_64", "aarch64") if _has_aarch64_cc() else ("x86_64",)
            for arch in arches:
                adir = tdir / f"bins_{arch}"
                adir.mkdir()
                cc = ac.find_cc(arch)
                base_link, _ = stg8.probe_static_linker(cc, arch, tdir)
                stg_sun.compile_remote_sundance_runner(
                    ROOT, arch, cc, base_link, adir / "remote_sundance_runner"
                )
                ok = subprocess.run(
                    ["bash", str(run_sh), "--verify-bins-only", arch, str(adir)],
                    capture_output=True, text=True, check=True,
                )
                self.assertIn("0 PT_INTERP", ok.stdout)

            # Wrong-arch check must fail closed.
            wrong = subprocess.run(
                ["bash", str(run_sh), "--verify-bins-only", "aarch64", str(tdir / "bins_x86_64")],
                capture_output=True, text=True,
            )
            self.assertNotEqual(wrong.returncode, 0)

            # >1h duration must be rejected before touching DevRez.
            over_dur = subprocess.run(
                ["bash", str(run_sh), "--duration", "2h", "--local-only"],
                capture_output=True, text=True,
            )
            self.assertNotEqual(over_dur.returncode, 0)
            self.assertIn("1h cap", over_dur.stderr + over_dur.stdout)

            # 2) Mocked 4-layer DevRez lifecycle (normal completion + SmartNIC 0xd0c abort -> 0 leaked leases).
            mock_bin = tdir / "mock_bin"
            mock_bin.mkdir()
            lease_state = tdir / "active_lease.txt"

            def _write_exe(name: str, body: str) -> pathlib.Path:
                p = mock_bin / name
                p.write_text("#!/usr/bin/env bash\nset -euo pipefail\n" + body + "\n", encoding="utf-8")
                p.chmod(0o755)
                return p

            _write_exe("gcertstatus", "exit 0")
            _write_exe("ssh-add", "echo 'ecdsa-sha2-nistp256 AAAAE2VjZHNh id_ecdsa_google'")
            res_par = _write_exe(
                "reservation.par",
                f"""STATE="{lease_state}"
if [[ "${{2:-}}" == "list" ]]; then
  if [[ -s "$STATE" ]]; then
    LID="$(cat "$STATE")"
    printf '[{{"reservation_id":"%s","hostnames":["athena42"]}}]\\n' "$LID"
  else
    echo '[]'
  fi
elif [[ "${{2:-}}" == "request" ]]; then
  echo 'lease-sun-99' >"$STATE"
  echo '{{"reservation_id":"lease-sun-99","hostnames":["athena42"]}}'
elif [[ "${{1:-}}" == "release" ]]; then
  rm -f "$STATE"
  echo 'released'
fi""",
            )
            ne_cli = _write_exe(
                "node_entities_cli",
                """cat <<'EOF'
Entity 0:
  type: DIORITE_ACC
  arch: ARM64
  hostname: athena42-acc
Entity 1:
  type: HOST
  arch: ARM64
  hostname: athena42-n1
EOF""",
            )
            _write_exe(
                "ssh",
                """CMD="${@: -1}"
if [[ "$CMD" == *"lscpu"* ]]; then
  if [[ "${MOCK_SMARTNIC_TRAP:-0}" == "1" ]]; then
    printf 'aarch64\\nModel name: Neoverse-N1\\nModel: 0xd0c\\nCPU(s): 16\\n'
  else
    printf 'Linux athena42-n1 aarch64\\nArchitecture: aarch64\\nModel name: Neoverse-V2\\nCPU(s): 72\\n'
  fi
elif [[ "$CMD" == *"tar -xzf"* ]]; then
  cat >/dev/null
fi""",
            )
            _write_exe(
                "scp",
                """DST="${@: -1}"
printf '{"schema":"sundance_bench_v1","verdict":"unsat","check_rc":1}\\n' >"$DST" """,
            )

            # Prepare minimal valid aarch64 bundle dir.
            arm_bundle = tdir / "arm_bundle"
            (arm_bundle / "bin").mkdir(parents=True)
            arm_runner_src = tdir / "bins_aarch64/remote_sundance_runner"
            arm_runner_dst = arm_bundle / "bin/remote_sundance_runner"
            if arm_runner_src.is_file():
                shutil.copy2(arm_runner_src, arm_runner_dst)
            else:
                import struct as _struct
                ehdr = (
                    b"\x7fELF\x02\x01\x01" + bytes(9)
                    + _struct.pack("<HHIQQQIHHHHHH", 2, 0xB7, 1, 0, 0, 0, 0, 64, 56, 0, 64, 0, 0)
                )
                arm_runner_dst.write_bytes(ehdr)
                arm_runner_dst.chmod(0o755)
            (arm_bundle / "instances.tsv").write_text("#id\ttheory\tkind\trel\tsha\texp\tcert\n", encoding="utf-8")
            (arm_bundle / "lanes.tsv").write_text("#lane\tkind\tsol\tchk\talt\n", encoding="utf-8")

            base_env = dict(
                os.environ,
                PATH=f"{mock_bin}:{os.environ.get('PATH', '')}",
                SSH_AUTH_SOCK="/tmp/mock_sock",
                SUNDANCE_DEVREZ_RES_BIN=str(res_par),
                SUNDANCE_DEVREZ_NE_BIN=str(ne_cli),
            )

            # (a) Normal mocked aarch64 DevRez run -> skips DIORITE_ACC, lands on athena42-n1, releases lease!
            out_ok = tdir / "out_ok"
            ok_run = subprocess.run(
                ["bash", str(run_sh), "--arch", "aarch64", "--tier", "dev",
                 "--bundle-dir", str(arm_bundle), "--out-dir", str(out_ok)],
                env=base_env, capture_output=True, text=True, check=True,
            )
            self.assertIn("RESOLVED COMPUTE_FQDN=athena42-n1.prod.google.com", ok_run.stdout)
            self.assertIn("POST_AUDIT: []", ok_run.stdout)
            self.assertFalse(lease_state.exists())
            self.assertTrue((out_ok / "aarch64/results.jsonl").is_file())

            # (b) SmartNIC 0xd0c 16-core trap -> aborts with rc=6 AND releases lease in EXIT trap!
            env_nic = dict(base_env, MOCK_SMARTNIC_TRAP="1")
            nic_run = subprocess.run(
                ["bash", str(run_sh), "--arch", "aarch64", "--tier", "dev",
                 "--bundle-dir", str(arm_bundle), "--out-dir", str(tdir / "out_nic")],
                env=env_nic, capture_output=True, text=True,
            )
            self.assertEqual(nic_run.returncode, 6)
            self.assertIn("Diorite SmartNIC", nic_run.stderr)
            self.assertIn("POST_AUDIT: []", nic_run.stdout)
            self.assertFalse(lease_state.exists())

    def test_9th_c0_compiler_gate_include_sundance_check(self) -> None:
        # 1) Default OFF: 8 suites, 29 workloads (100% unchanged).
        self.assertEqual(len(prof.SUITES_ALL), 8)
        self.assertEqual(prof.parse_suites("all"), prof.SUITES_ALL)
        d8 = subprocess.run(
            [sys.executable, "-B", str(PERF_DIR / "stage_c0_8suite_static.py"),
             "--arch", "both", "--dry-run"],
            capture_output=True, text=True, check=True,
        )
        doc8 = json.loads(d8.stdout)
        self.assertEqual(len(doc8["suites"]), 8)
        self.assertEqual(doc8["workloads_count"], 29)

        # 2) `--include-sundance-check`: 9 suites, 31 workloads, compiles all 292 CheckCoreExt C0 fns on x86_64 & aarch64!
        self.assertEqual(prof.parse_suites("all", include_sundance_check=True), prof.SUITES_WITH_SUNDANCE)
        self.assertEqual(stg8.expand_build_suites(["SundanceCheck"]), ["SundanceCheck"])
        self.assertEqual(
            prof.SUITE_MODS[prof.SUNDANCE_CHECK_SUITE],
            ["LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia"],
        )
        self.assertNotIn(
            "LeanQbe.T.Examples.Sundance.Check.Full",
            prof.suite_build_targets(["x86_64"], prof.SUITES_WITH_SUNDANCE),
        )
        d9 = subprocess.run(
            [sys.executable, "-B", str(PERF_DIR / "stage_c0_8suite_static.py"),
             "--arch", "both", "--include-sundance-check", "--dry-run"],
            capture_output=True, text=True, check=True,
        )
        doc9 = json.loads(d9.stdout)
        self.assertEqual(len(doc9["suites"]), 9)
        self.assertIn("SundanceCheck", doc9["suites"])
        self.assertEqual(doc9["workloads_count"], 31)

        with tempfile.TemporaryDirectory() as td:
            wdir = pathlib.Path(td)
            staged = stg8.stage_fixtures(ROOT, ["SundanceCheck"], wdir)
            self.assertEqual(len(staged), 4)
            arches = ("x86_64", "aarch64") if _has_aarch64_cc() else ("x86_64",)
            for arch in arches:
                specs = prof._build_clang_suite_objs(ROOT, arch, ["SundanceCheck"], wdir, jobs=4)
                rep = ac.census_files(specs["SundanceCheck"]["objs"], arch=arch)
                self.assertIn("cpc_check_sundance_core_bytes", rep.functions)
                self.assertGreaterEqual(len(rep.functions), 292)

    def test_checkcore_ext_c0_compiler_gate_292_fns_and_multilane_cutover(self) -> None:
        self.assertIn(prof.CHECKCORE_EXT_SUITE, prof.SUITE_MODS)
        self.assertEqual(prof.parse_suites("checkcore"), [prof.CHECKCORE_EXT_SUITE])
        with tempfile.TemporaryDirectory() as td:
            wdir = pathlib.Path(td)
            _inc_dir, c_srcs = prof.extract_checkcore_ext_c0(ROOT, wdir / "checkcore_ext_c0")
            self.assertEqual(len(c_srcs), 4)
            arches = ("x86_64", "aarch64") if _has_aarch64_cc() else ("x86_64",)
            for arch in arches:
                specs = prof._build_clang_suite_objs(ROOT, arch, [prof.CHECKCORE_EXT_SUITE], wdir, jobs=4)
                rep = ac.census_files(specs[prof.CHECKCORE_EXT_SUITE]["objs"], arch=arch)
                for sym in (
                    "cpc_check_sundance_core_bytes",
                    "cpc_dispatch_rule",
                    "cpc_check_array",
                    "bn_divmod",
                    "lia_check_bytes",
                    "crp_bv64_check",
                    "crp_int_check",
                    "ac_check_bytes",
                ):
                    self.assertIn(sym, rep.functions, f"{arch}: missing {sym}")
                self.assertGreaterEqual(len(rep.functions), 292)

        # Verify `run_multilane_bench.py` cutover defaults and Lean/C99 emission switches.
        args_def = rmb.build_arg_parser().parse_args([])
        self.assertEqual(args_def.checker, "checkcore")
        lean_cc = rmb._build_prod_emitter_lean_source("x86_64", checker="checkcore")
        self.assertIn("checkCoreExtMod", lean_cc)
        self.assertIn("cpc_check_sundance_core_bytes", lean_cc)
        self.assertIn("| .call f bs args k hint => .call (m f) bs args (mapTFlatSyms m k) hint", lean_cc)
        self.assertIn("| .roAddr sym k =>", lean_cc)
        self.assertIn("| .callTable tbl bs idx args k =>", lean_cc)
        self.assertIn("| .stackalloc sz al ts body k =>", lean_cc)
        self.assertNotIn("sundanceCheckNewFns", lean_cc)
        self.assertNotIn("Sundance.Check.Full", lean_cc)
        lean_leg = rmb._build_prod_emitter_lean_source("x86_64", checker="legacy")
        self.assertEqual(lean_leg, lean_cc)
        fi_leg = rmb._build_chk_fi_lean_source("legacy")
        self.assertEqual(fi_leg, rmb.SUN_CHK_FI_LEAN_SRC)
        self.assertNotIn("Sundance.Proofs.CheckCert", fi_leg)
        self.assertNotIn("sundance_check_bytes", rmb.SUNDANCE_SOLVER_BENCH_CLI_C)
        self.assertIn("cpc_check_sundance_core_bytes", rmb.SUNDANCE_SOLVER_BENCH_CLI_C)
        self.assertIn("SUNDANCE_CHECK_ENTRY", rmb.SUNDANCE_CHECK_BENCH_CLI_C)
        self.assertIn("checkCoreExtMod", rmb.SUN_CHK_FI_LEAN_SRC)

    def test_stage_sundance_emit_lean_inline_policy_and_sources(self) -> None:
        self.assertIn(
            "LeanQbe/T/Examples/Sundance/Src/ArrayTheory.lean",
            stg_sun.SUNDANCE_SRC_LEAN_FILES,
        )
        for arch in ("x86_64", "aarch64"):
            for checker in ("checkcore", "legacy"):
                src = stg_sun._build_emit_sundance_lean_source(arch, checker=checker)
                self.assertIn("abiPol", src)
                self.assertIn("abiMod", src)
                self.assertIn("InlinePolicy.generic with", src)
                self.assertIn("| .call f args k hint => .call f args (fun xs => lowerPopcnt64Expr (k xs)) hint", src)
                self.assertIn("fn.size > 4000", src)
                self.assertIn("sundance__build_bv_op", src)
                self.assertNotIn("none => 20", src)
                self.assertNotIn("fn.size > 1500", src)
                self.assertNotIn("Sundance.Check.Full", src)
                for sym in stg_sun._SOL_KEEP_OUT_OF_LINE:
                    self.assertIn(f'"{sym}"', src)
                for sym in stg_sun._CHK_KEEP_OUT_OF_LINE:
                    self.assertIn(f'"{sym}"', src)

    def test_theory_bitmask_parity_against_header_lean(self) -> None:
        """Verify exact THEORY_* and UNSUP_* bitmask parity against Header.lean."""
        hdr_txt = (ROOT / "LeanQbe/T/Examples/Sundance/Src/Header.lean").read_text(encoding="utf-8")

        def _eval_c_const(expr: str) -> int:
            s = expr.strip()
            m_zero = re.fullmatch(r"\(?\s*0u?\s*\)?", s)
            if m_zero:
                return 0
            m_sh = re.fullmatch(r"\(?\s*1u?\s*<<\s*(\d+)\s*\)?", s)
            if m_sh:
                return 1 << int(m_sh.group(1))
            raise AssertionError(f"Unexpected C constant expression: {expr!r}")

        header_consts: dict[str, int] = {}
        for name, expr in re.findall(
            r"static\s+constexpr\s+u32\s+((?:THEORY|UNSUP)_[A-Z0-9_]+)\s*=\s*([^;]+);",
            hdr_txt,
        ):
            header_consts[name] = _eval_c_const(expr)

        expected_names = {
            "THEORY_UF": 1 << 0,
            "THEORY_LIA": 1 << 1,
            "THEORY_LRA": 1 << 2,
            "THEORY_BV": 1 << 3,
            "THEORY_DT": 1 << 4,
            "THEORY_ARRAY": 1 << 5,
            "THEORY_QUANT": 1 << 6,
            "UNSUP_NONE": 0,
            "UNSUP_ARRAY": 1 << 0,
            "UNSUP_NONLINEAR": 1 << 1,
            "UNSUP_SEQ_STR": 1 << 2,
            "UNSUP_LAMBDA": 1 << 3,
        }
        self.assertEqual(header_consts, expected_names)

        cli_consts: dict[str, int] = {}
        for name, expr in re.findall(
            r"\b((?:THEORY|UNSUP)_[A-Z0-9_]+)\s*=\s*([^,\n}]+)",
            stg_sun.SUNDANCE_SOLVER_CLI_C,
        ):
            cli_consts[name] = _eval_c_const(expr)
        self.assertEqual(cli_consts, header_consts, "stage_sundance_static.py bitmask drift")

        bench_consts: dict[str, int] = {}
        for name, expr in re.findall(
            r"#define\s+((?:THEORY|UNSUP)_[A-Z0-9_]+)\s+([^\n]+)",
            rmb.SUNDANCE_SOLVER_BENCH_CLI_C,
        ):
            bench_consts[name] = _eval_c_const(expr)
        self.assertEqual(bench_consts, header_consts, "run_multilane_bench.py bitmask drift")

        for label, src in (
            ("stage_sundance_static.py", stg_sun.SUNDANCE_SOLVER_CLI_C),
            ("run_multilane_bench.py", rmb.SUNDANCE_SOLVER_BENCH_CLI_C),
        ):
            self.assertNotIn("(tmask & THEORY_ARRAY) != 0u", src, label)
            self.assertNotIn("unsup != 0u", src, label)
            self.assertIn("(unsup & ~UNSUP_ARRAY) != 0u", src, label)
            self.assertIn("THEORY_ARRAY", src, label)

    def test_solve_only_solve_emit_certified_parity_and_qf_ax_acceptance(self) -> None:
        """Verify solve-only, solve-emit, certified, and bench CLI parity across 6 theories + QF_AX."""
        sentinels: list[dict[str, object]] = [
            {
                "name": "qf_bv_unsat",
                "expected_rc": 20,
                "expected_eng": 2,
                "smt2": (
                    "(set-logic QF_BV)\n"
                    "(declare-const x (_ BitVec 8))\n"
                    "(declare-const y (_ BitVec 8))\n"
                    "(assert (not (= (bvadd x y) (bvadd y x))))\n"
                    "(check-sat)\n"
                ),
            },
            {
                "name": "qf_bv_sat",
                "expected_rc": 10,
                "expected_eng": 2,
                "smt2": (
                    "(set-logic QF_BV)\n"
                    "(declare-const x (_ BitVec 8))\n"
                    "(assert (= (bvadd x (_ bv3 8)) (_ bv10 8)))\n"
                    "(check-sat)\n"
                ),
            },
            {
                "name": "qf_lia_unsat",
                "expected_rc": 20,
                "expected_eng": 4,
                "smt2": "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (= (* 2 x) 1))\n(check-sat)\n",
            },
            {
                "name": "qf_lia_sat",
                "expected_rc": 10,
                "expected_eng": 4,
                "smt2": (
                    "(set-logic QF_LIA)\n(declare-const x Int)\n"
                    "(assert (<= 1 x))\n(assert (<= x 2))\n(check-sat)\n"
                ),
            },
            {
                "name": "qf_lra_unsat",
                "expected_rc": 20,
                "expected_eng": 4,
                "smt2": (
                    "(set-logic QF_LRA)\n(declare-const r Real)\n"
                    "(assert (>= r 3.0))\n(assert (<= (* 2.0 r) 5.0))\n(check-sat)\n"
                ),
            },
            {
                "name": "qf_lra_sat",
                "expected_rc": 10,
                "expected_eng": 4,
                "smt2": (
                    "(set-logic QF_LRA)\n(declare-const r Real)\n"
                    "(assert (>= r 1.5))\n(assert (<= r 2.5))\n(check-sat)\n"
                ),
            },
            {
                "name": "qf_dt_int_unsat",
                "expected_rc": 20,
                "expected_eng": 3,
                "smt2": (
                    "(set-logic QF_DT)\n"
                    "(declare-datatype IntList ((nil) (cons (hd Int) (tl IntList))))\n"
                    "(declare-const xs IntList)\n"
                    "(assert (= xs (cons 1 xs)))\n"
                    "(check-sat)\n"
                ),
            },
            {
                "name": "qf_dt_int_sat",
                "expected_rc": 10,
                "expected_eng": 3,
                "smt2": (
                    "(set-logic QF_DT)\n"
                    "(declare-datatype IntList ((nil) (cons (hd Int) (tl IntList))))\n"
                    "(declare-const xs IntList)\n"
                    "(assert (= xs (cons 7 nil)))\n"
                    "(assert (= (hd xs) 7))\n"
                    "(assert ((_ is cons) xs))\n"
                    "(check-sat)\n"
                ),
            },
            {
                "name": "qf_ax_row1_unsat",
                "expected_rc": 20,
                "expected_eng": 3,
                "smt2": (
                    "(set-logic QF_AX)\n"
                    "(declare-sort I 0)\n(declare-sort E 0)\n"
                    "(declare-const a0 (Array I E))\n"
                    "(declare-const i0 I)\n(declare-const v0 E)\n"
                    "(assert (not (= (select (store a0 i0 v0) i0) v0)))\n"
                    "(check-sat)\n"
                ),
            },
            {
                "name": "qf_ax_row2_unsat",
                "expected_rc": 20,
                "expected_eng": 3,
                "smt2": (
                    "(set-logic QF_AX)\n"
                    "(declare-sort I 0)\n(declare-sort E 0)\n"
                    "(declare-const a0 (Array I E))\n"
                    "(declare-const i0 I)\n(declare-const v0 E)\n"
                    "(declare-const i1 I)\n(declare-const v1 E)\n"
                    "(assert (not (= i0 i1)))\n"
                    "(assert (not (= (select (store (store a0 i0 v0) i1 v1) i0) v0)))\n"
                    "(check-sat)\n"
                ),
            },
            {
                "name": "qf_ax_ext_unsat",
                "expected_rc": 20,
                "expected_eng": 3,
                "smt2": (
                    "(set-logic QF_AX)\n"
                    "(declare-sort I 0)\n(declare-sort E 0)\n"
                    "(declare-const a0 (Array I E))\n"
                    "(declare-const i0 I)\n"
                    "(assert (not (= a0 (store a0 i0 (select a0 i0)))))\n"
                    "(check-sat)\n"
                ),
            },
            {
                "name": "qf_ax_row2_sat",
                "expected_rc": 10,
                "expected_eng": 3,
                "smt2": (
                    "(set-logic QF_AX)\n"
                    "(declare-sort I 0)\n(declare-sort E 0)\n"
                    "(declare-const a0 (Array I E))\n"
                    "(declare-const i0 I)\n(declare-const v0 E)\n"
                    "(declare-const i1 I)\n(declare-const v1 E)\n"
                    "(assert (not (= i0 i1)))\n"
                    "(assert (= (select (store (store a0 i0 v0) i1 v1) i0) v0))\n"
                    "(check-sat)\n"
                ),
            },
            {
                "name": "quant_unsat",
                "expected_rc": 20,
                "expected_eng": 3,
                "smt2": (
                    "(set-logic UF)\n"
                    "(declare-sort U 0)\n"
                    "(declare-fun P (U) Bool)\n"
                    "(declare-fun step (U) U)\n"
                    "(declare-const a U)\n"
                    "(assert (forall ((x U)) (! (=> (P x) (P (step x))) :pattern ((P x)))))\n"
                    "(assert (P a))\n"
                    "(assert (not (P (step (step a)))))\n"
                    "(check-sat)\n"
                ),
            },
            {
                "name": "qf_alia_eq_unsat",
                "expected_rc": 20,
                "expected_eng": 3,
                "smt2": (
                    "(set-logic QF_ALIA)\n"
                    "(declare-const a (Array Int Int))\n"
                    "(assert (not (= (select (store a 0 1) 0) 1)))\n"
                    "(check-sat)\n"
                ),
            },
            {
                "name": "qf_auflia_arith_unsat",
                "expected_rc": 20,
                "expected_eng": 5,
                "smt2": (
                    "(set-logic QF_AUFLIA)\n"
                    "(declare-const a (Array Int Int))\n"
                    "(declare-const i Int)\n"
                    "(assert (<= 0 i))\n"
                    "(assert (= (select (store a i 1) i) 2))\n"
                    "(check-sat)\n"
                ),
            },
            {
                "name": "qf_s_str_unsup",
                "expected_rc": 0,
                "expected_eng": 0,
                "smt2": (
                    "(set-logic QF_S)\n"
                    "(declare-const s String)\n"
                    "(assert (= s \"a\"))\n"
                    "(check-sat)\n"
                ),
            },
            {
                "name": "inc_uf_multiquery_failclose",
                "expected_rc": 0,
                "expected_eng": 0,
                "smt2": (
                    "(set-logic QF_UF)\n"
                    "(declare-sort U 0)\n"
                    "(declare-const a U) (declare-const b U)\n"
                    "(declare-fun f (U) U)\n"
                    "(assert (= a b))\n"
                    "(push 1)\n"
                    "(assert (not (= (f a) (f b))))\n"
                    "(check-sat)\n"
                    "(pop 1)\n"
                    "(assert (= (f a) a))\n"
                    "(check-sat)\n"
                ),
            },
            {
                "name": "inc_lira_multiquery_failclose",
                "expected_rc": 0,
                "expected_eng": 0,
                "smt2": (
                    "(set-logic QF_LIA)\n"
                    "(declare-const x Int)\n"
                    "(assert (>= x 5))\n"
                    "(push 1)\n"
                    "(assert (<= x 3))\n"
                    "(check-sat)\n"
                    "(pop 1)\n"
                    "(assert (<= x 5))\n"
                    "(check-sat)\n"
                ),
            },
            {
                "name": "qf_uflra_arity3_so_se_parity",
                "expected_rc": 0,
                "expected_eng": 4,
                "smt2": (
                    "(set-logic QF_UFLRA)\n"
                    "(declare-fun f3 (Real Real Real) Real)\n"
                    "(declare-const x Real) (declare-const y Real) (declare-const z Real)\n"
                    "(assert (= x y))\n"
                    "(assert (not (= (f3 x y z) (f3 y x z))))\n"
                    "(check-sat)\n"
                ),
            },
        ]

        with tempfile.TemporaryDirectory() as td:
            tdir = pathlib.Path(td)
            bdir = tdir / "bundle_x64"
            wdir = tdir / "work"
            stg_sun.stage_sundance_arch_bundle(
                arch="x86_64", out_dir=bdir, tier="smoke", limit=2, jobs=8,
                skip_qbe=True, work_dir=wdir,
            )
            sun_bin = bdir / "bin/sundance_c"
            chk_bin = bdir / "bin/sundance_chk_c"

            # Link `SUNDANCE_SOLVER_BENCH_CLI_C` against the cached C0/C0++ objects in `wdir`.
            cc_bin = stg8.resolve_cc_for_arch("x86_64")
            base_link_cmd, _ = stg8.probe_static_linker(cc_bin, "x86_64", wdir)
            obj_dir = wdir / "sundance_objs_checkcore_x86_64"
            bench_cli_c = wdir / "bench_cli.c"
            bench_cli_c.write_text(rmb.SUNDANCE_SOLVER_BENCH_CLI_C, encoding="utf-8")
            bv_shim_c = wdir / "bv_scpr_shim.c"
            bv_shim_c.write_text(
                "#include <stdint.h>\n"
                "#include <string.h>\n"
                "extern uint64_t sundance_bv_solve_prob_fueled(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);\n"
                "static uint32_t rd32(const uint8_t *p, uint64_t o) {\n"
                "  return (uint32_t)p[o] | ((uint32_t)p[o+1]<<8) | ((uint32_t)p[o+2]<<16) | ((uint32_t)p[o+3]<<24);\n"
                "}\n"
                "static void wr32(uint8_t *p, uint64_t o, uint32_t v) {\n"
                "  p[o]=(uint8_t)v; p[o+1]=(uint8_t)(v>>8); p[o+2]=(uint8_t)(v>>16); p[o+3]=(uint8_t)(v>>24);\n"
                "}\n"
                "uint64_t sundance__drv__drv_solve_bv_prob_to_scpr(uint64_t prob_ptr, uint64_t prob_len_and_fuel,\n"
                "                                                   uint64_t scpr_out, uint64_t scpr_cap,\n"
                "                                                   uint64_t work_ptr, uint64_t work_cap) {\n"
                "  uint64_t plen = prob_len_and_fuel & 0xFFFFFFFFULL;\n"
                "  uint64_t pay_off = (32ULL + plen + 7ULL) & ~7ULL;\n"
                "  if (plen == 0ULL || pay_off >= scpr_cap) return 0ULL;\n"
                "  uint8_t *out = (uint8_t *)(uintptr_t)scpr_out;\n"
                "  memset(out, 0, (size_t)pay_off);\n"
                "  memcpy(out + 32, (const void *)(uintptr_t)prob_ptr, (size_t)plen);\n"
                "  uint8_t *pay = out + pay_off;\n"
                "  uint64_t pay_cap = scpr_cap - pay_off;\n"
                "  uint64_t rc = sundance_bv_solve_prob_fueled((uint64_t)(uintptr_t)(out + 32), prob_len_and_fuel,\n"
                "                                              (uint64_t)(uintptr_t)pay, pay_cap, work_ptr, work_cap);\n"
                "  if (rc != 10ULL && rc != 20ULL) return 0ULL;\n"
                "  uint64_t pay_len;\n"
                "  if (rc == 10ULL) { pay_len = rd32(pay, 12); }\n"
                "  else {\n"
                "    uint64_t so = 64ULL + (uint64_t)rd32(pay,8)*16ULL + (uint64_t)rd32(pay,12)*16ULL +\n"
                "      (uint64_t)rd32(pay,16)*16ULL + (((uint64_t)rd32(pay,20)*4ULL+7ULL)&~7ULL) + (uint64_t)rd32(pay,24)*8ULL;\n"
                "    pay_len = (((so + (uint64_t)rd32(pay,32)*4ULL + 7ULL)&~7ULL) + rd32(pay,44) + 7ULL) & ~7ULL;\n"
                "  }\n"
                "  if (pay_len == 0ULL || pay_len > pay_cap) return 0ULL;\n"
                "  wr32(out,0,0x52504353u); wr32(out,4,(uint32_t)rc); wr32(out,8,32u); wr32(out,12,(uint32_t)plen);\n"
                "  wr32(out,16,(uint32_t)pay_off); wr32(out,20,(uint32_t)pay_len);\n"
                "  wr32(out,24,(rc==20ULL)?rd32(pay,28):0u); wr32(out,28,(rc==20ULL)?2u:0u);\n"
                "  return rc;\n"
                "}\n",
                encoding="utf-8",
            )
            bench_cli_o = wdir / "bench_cli.o"
            bv_shim_o = wdir / "bv_shim.o"
            subprocess.run(
                [cc_bin, "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror",
                 "-Wno-unknown-warning-option", "-Wno-gcc-install-dir-libstdcxx",
                 "-Wno-unused-command-line-argument", "-DSUNDANCE_CHECKER_CHECKCORE=1",
                 "-c", str(bench_cli_c), "-o", str(bench_cli_o)],
                check=True,
            )
            subprocess.run(
                [cc_bin, "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror",
                 "-Wno-unknown-warning-option", "-Wno-gcc-install-dir-libstdcxx",
                 "-Wno-unused-command-line-argument",
                 "-c", str(bv_shim_c), "-o", str(bv_shim_o)],
                check=True,
            )
            sol_objs = [
                p for p in sorted(obj_dir.glob("*.o"))
                if not p.name.startswith("chk_") and p.name != "sol_cli.o"
            ]
            bench_bin = wdir / "sun_c0_bench"
            subprocess.run(
                [*base_link_cmd, str(bench_cli_o), str(bv_shim_o), *(str(p) for p in sol_objs), "-o", str(bench_bin)],
                check=True,
            )

            cases_dir = tdir / "cases"
            cases_dir.mkdir()
            for case in sentinels:
                name = str(case["name"])
                exp_rc = int(case["expected_rc"])  # type: ignore[arg-type]
                exp_cert_rc = int(case.get("expected_cert_rc", exp_rc))  # type: ignore[arg-type]
                exp_eng = int(case["expected_eng"])  # type: ignore[arg-type]
                smt_p = cases_dir / f"{name}.smt2"
                smt_p.write_text(str(case["smt2"]), encoding="utf-8")

                r_only = subprocess.run(
                    [str(sun_bin), "--mode", "solve-only", "--json-telem", str(smt_p)],
                    capture_output=True, text=True,
                )
                self.assertEqual(r_only.returncode, exp_rc, f"{name} solve-only: {r_only.stdout} {r_only.stderr}")
                j_only = json.loads(r_only.stdout)
                self.assertEqual(j_only["rc"], exp_rc, name)
                if exp_eng != 0:
                    self.assertEqual(j_only["engine_id"], exp_eng, name)

                prob_p = cases_dir / f"{name}.prob"
                cert_p = cases_dir / f"{name}.cert"
                mdl_p = cases_dir / f"{name}.mdl"
                r_emit = subprocess.run(
                    [
                        str(sun_bin), "--mode", "solve-emit", "--json-telem",
                        "--emit-prob", str(prob_p), "--emit-cert", str(cert_p),
                        "--emit-model", str(mdl_p), str(smt_p),
                    ],
                    capture_output=True, text=True,
                )
                self.assertEqual(r_emit.returncode, exp_rc, f"{name} solve-emit: {r_emit.stdout} {r_emit.stderr}")
                j_emit = json.loads(r_emit.stdout)
                self.assertEqual(j_emit["rc"], exp_rc, name)
                if exp_eng != 0:
                    self.assertEqual(j_emit["engine_id"], exp_eng, name)

                r_cert = subprocess.run(
                    [str(sun_bin), "--mode", "certified", "--json-telem", str(smt_p)],
                    capture_output=True, text=True,
                )
                self.assertEqual(r_cert.returncode, exp_cert_rc, f"{name} certified: {r_cert.stdout} {r_cert.stderr}")
                j_cert = json.loads(r_cert.stdout)
                self.assertEqual(j_cert["rc"], exp_cert_rc, name)
                if exp_eng != 0:
                    self.assertEqual(j_cert["engine_id"], exp_eng, name)

                if exp_rc == 20:
                    self.assertGreater(j_emit["cert_bytes"], 64, name)
                    want_chk = 1 if exp_cert_rc == 20 else 0
                    self.assertEqual(j_cert["check_rc"], want_chk, name)
                    if exp_cert_rc == 0:
                        self.assertEqual(j_cert["flags"], 4, name)  # SUND_FLAG_CERT_FAILCLOSE
                    r_chk = subprocess.run(
                        [str(chk_bin), "--json", "--exit-zero", str(prob_p), str(cert_p)],
                        capture_output=True, text=True, check=True,
                    )
                    self.assertEqual(json.loads(r_chk.stdout)["check_rc"], want_chk, name)
                elif exp_rc == 10:
                    self.assertGreater(j_emit["model_bytes"], 0, name)
                    self.assertEqual(j_cert["model_ok"], 1, name)

                r_bench = subprocess.run(
                    [str(bench_bin), str(smt_p), "1024", "16", "0", "-", "-"],
                    capture_output=True, text=True, check=True,
                )
                j_bench = json.loads(r_bench.stdout)
                self.assertEqual(j_bench["rc"], exp_cert_rc, f"{name} bench e2e")
                self.assertEqual(j_bench["rc_solve_only"], exp_rc, f"{name} bench solve-only")
                self.assertEqual(j_bench["rc_solve_emit"], exp_rc, f"{name} bench solve-emit")
                if exp_eng != 0:
                    self.assertEqual(j_bench["engine_id"], exp_eng, f"{name} bench engine_id")

            # Verify explicit `--query 1` (UNSAT) and `--query 2` (SAT) still solve multi-query scripts.
            for mq_name in ("inc_uf_multiquery_failclose", "inc_lira_multiquery_failclose"):
                smt_p = cases_dir / f"{mq_name}.smt2"
                for q_idx, q_exp in ((1, 20), (2, 10)):
                    for mode in ("solve-only", "solve-emit", "certified"):
                        rq = subprocess.run(
                            [str(sun_bin), "--mode", mode, "--query", str(q_idx),
                             "--json-telem", str(smt_p)],
                            capture_output=True, text=True,
                        )
                        self.assertEqual(
                            rq.returncode, q_exp,
                            f"{mq_name} --query {q_idx} {mode}: {rq.stdout} {rq.stderr}",
                        )

            # Verify P2-1: `sundance_cli.c` compiles cleanly with `-DSUNDANCE_CHECKER_CHECKCORE=1`
            # (used for `sundance_qbe` even under `--checker legacy`, no duplicate checker symbol).
            qbe_cli_o = wdir / "sol_qbe_cli_check.o"
            subprocess.run(
                [cc_bin, "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror",
                 "-Wno-unknown-warning-option", "-Wno-gcc-install-dir-libstdcxx",
                 "-Wno-unused-command-line-argument", "-DSUNDANCE_CHECKER_CHECKCORE=1",
                 "-c", str(wdir / "sundance_ext_checkcore/sundance_cli.c"), "-o", str(qbe_cli_o)],
                check=True,
            )
            nm_out = subprocess.run(["nm", str(qbe_cli_o)], capture_output=True, text=True, check=True)
            self.assertNotIn(" T cpc_check_sundance_core_bytes", nm_out.stdout)

    def test_portable_ref_solver_stub_and_closed_closure_dual_arch(self) -> None:
        from collections import deque

        run_sh = ROOT / "bench/sundance/run_devrez.sh"
        util_sh = ROOT / "scripts/perf/bench_util.sh"
        with tempfile.TemporaryDirectory(prefix="sun_ref_hermetic_") as td:
            tdir = pathlib.Path(td)

            # 1) Hermetic x86_64 dynamic ELF + custom .so + static cvc5 -> stub + ref/
            ext_x64 = tdir / "solvers/x86_64"
            libs_x64 = tdir / "solvers/ref_libs/x86_64"
            ext_x64.mkdir(parents=True)
            libs_x64.mkdir(parents=True)

            cc_x64 = shutil.which("gcc") or stg8.resolve_cc_for_arch("x86_64")
            (tdir / "lib.c").write_text("int dummy_ref_magic(void) { return 73; }\n", encoding="utf-8")
            (tdir / "dyn_z3.c").write_text(
                "#include <stdio.h>\n"
                "#include <stdlib.h>\n"
                "extern int dummy_ref_magic(void);\n"
                "int main(int argc, char **argv) {\n"
                "  const char *lp = getenv(\"LD_PRELOAD\");\n"
                "  const char *llp = getenv(\"LD_LIBRARY_PATH\");\n"
                "  printf(\"magic=%d ld_preload=%s ld_lib_path=%s arg1=%s\\n\",\n"
                "         dummy_ref_magic(), lp ? lp : \"NULL\", llp ? llp : \"NULL\",\n"
                "         argc > 1 ? argv[1] : \"NONE\");\n"
                "  return 0;\n"
                "}\n",
                encoding="utf-8",
            )
            (tdir / "stat_cvc5.c").write_text("#include <stdio.h>\nint main(void) { puts(\"sat\"); return 0; }\n", encoding="utf-8")
            subprocess.run([cc_x64, "-shared", "-fPIC", "-Wl,-soname,libdummy_ref.so", str(tdir / "lib.c"), "-o", str(libs_x64 / "libdummy_ref.so")], check=True)
            subprocess.run([cc_x64, str(tdir / "dyn_z3.c"), str(libs_x64 / "libdummy_ref.so"), "-o", str(ext_x64 / "z3")], check=True)
            subprocess.run([cc_x64, str(tdir / "dyn_z3.c"), str(libs_x64 / "libdummy_ref.so"), "-o", str(ext_x64 / "sundance_upstream")], check=True)
            base_x64, _ = stg8.probe_static_linker(stg8.resolve_cc_for_arch("x86_64"), "x86_64", tdir)
            subprocess.run([*base_x64, str(tdir / "stat_cvc5.c"), "-o", str(ext_x64 / "cvc5")], check=True)

            # Populate host x86_64 runtime closure into libs_x64 (starting from ld-linux + z3 deps).
            _, z3_deps = bu.inspect_elf_needed(ext_x64 / "z3")
            q = deque([bu.REF_LD_NAME["x86_64"], *z3_deps])
            seen: set[str] = set()
            while q:
                name = q.popleft()
                if name in seen:
                    continue
                seen.add(name)
                if (libs_x64 / name).is_file():
                    _, deps = bu.inspect_elf_needed(libs_x64 / name)
                    q.extend(deps)
                    continue
                for sdir in (pathlib.Path("/lib/x86_64-linux-gnu"), pathlib.Path("/usr/lib/x86_64-linux-gnu")):
                    cand = sdir / name
                    if cand.exists():
                        shutil.copy2(cand.resolve(), libs_x64 / name)
                        (libs_x64 / name).chmod(0o755)
                        _, deps = bu.inspect_elf_needed(libs_x64 / name)
                        q.extend(deps)
                        break
                self.assertTrue((libs_x64 / name).is_file(), f"Missing host lib {name}")

            b_x64 = tdir / "bundle_x64"
            bins_x64, extra_x64 = stg_sun.stage_external_solvers("x86_64", b_x64, ext_x64, work_dir=tdir / "w_x64")
            self.assertEqual(extra_x64, ["z3", "cvc5", "sundance_upstream"])
            self.assertIn("ref_elf", bins_x64["z3"])
            self.assertIn("ref_elf", bins_x64["sundance_upstream"])
            self.assertNotIn("ref_elf", bins_x64["cvc5"])
            self.assertEqual(bu.validate_static_bundle(b_x64, "x86_64"), [])
            self.assertTrue((b_x64 / "ref/bin/z3.elf").is_file())
            self.assertTrue((b_x64 / "ref/bin/sundance_upstream.elf").is_file())
            self.assertFalse((b_x64 / "ref/bin/cvc5.elf").exists())
            self.assertTrue((b_x64 / "ref/lib/libdummy_ref.so").is_file())

            for label, cmd in (
                ("bench_util.sh", ["bash", "-c", f'source "{util_sh}" && bench_verify_static_elf_dir x86_64 "{b_x64}/bin" && bench_verify_ref_dir x86_64 "{b_x64}/ref"']),
                ("run_devrez.sh", ["bash", str(run_sh), "--verify-bins-only", "x86_64", str(b_x64 / "bin")]),
            ):
                chk = subprocess.run(cmd, capture_output=True, text=True, check=True)
                self.assertIn("0 PT_INTERP", chk.stdout, label)
                self.assertIn("closed DT_NEEDED", chk.stdout, label)

            # Verify `execv` under `env -i` AND stripped hostile `LD_PRELOAD` / `LD_LIBRARY_PATH`.
            for env_map in ({}, {"LD_PRELOAD": "/nonexistent/preload.so", "LD_LIBRARY_PATH": "/nonexistent/lib"}):
                for sname in ("z3", "sundance_upstream"):
                    run_ext = subprocess.run([str(b_x64 / "bin" / sname), "probe.smt2"], env=env_map, capture_output=True, text=True, check=True)
                    self.assertEqual(run_ext.stdout.strip(), "magic=73 ld_preload=NULL ld_lib_path=NULL arg1=probe.smt2")

            # Fail-closed guard checks: missing .so, missing ref_libs, wrong arch.
            (b_x64 / "ref/lib/libdummy_ref.so").unlink()
            self.assertTrue(any("libdummy_ref.so" in e for e in bu.validate_static_bundle(b_x64, "x86_64")))
            bad_ref = subprocess.run(
                ["bash", "-c", f'source "{util_sh}" && bench_verify_ref_dir x86_64 "{b_x64}/ref"'],
                capture_output=True, text=True,
            )
            self.assertNotEqual(bad_ref.returncode, 0)
            with self.assertRaises(FileNotFoundError):
                stg_sun.stage_external_solvers("x86_64", tdir / "b_missing", ext_x64, ref_libs_dir=tdir / "no_libs")
            with self.assertRaises(RuntimeError):
                stg_sun.stage_external_solvers("aarch64", tdir / "b_mismatch", ext_x64, ref_libs_dir=libs_x64)

            # 2) Hermetic aarch64 dynamic ELF + static ELF -> static stub + ref/ verified for aarch64
            if not _has_aarch64_cc():
                return
            ext_arm = tdir / "solvers_arm"
            libs_arm = tdir / "libs_arm"
            ext_arm.mkdir()
            libs_arm.mkdir()
            cc_arm = stg8.resolve_cc_for_arch("aarch64")
            base_arm, _ = stg8.probe_static_linker(cc_arm, "aarch64", tdir)
            (tdir / "arm_lib.c").write_text("int arm_helper(void) { return 42; }\n", encoding="utf-8")
            (tdir / "arm_app.c").write_text("extern int arm_helper(void); void _start(void) { (void)arm_helper(); }\n", encoding="utf-8")
            (tdir / "arm_ld.c").write_text("void _start(void) {}\n", encoding="utf-8")
            subprocess.run([cc_arm, "-shared", "-nostdlib", "-Wno-unused-command-line-argument", "-Wl,-soname,libarm_dummy.so", str(tdir / "arm_lib.c"), "-o", str(libs_arm / "libarm_dummy.so")], check=True)
            subprocess.run([cc_arm, "-nostdlib", "-Wno-unused-command-line-argument", "-Wl,--dynamic-linker=/lib/ld-linux-aarch64.so.1", "-Wl,-e,_start", str(tdir / "arm_app.c"), str(libs_arm / "libarm_dummy.so"), "-o", str(ext_arm / "bitwuzla")], check=True)
            subprocess.run([cc_arm, "-nostdlib", "-Wno-unused-command-line-argument", "-Wl,--dynamic-linker=/lib/ld-linux-aarch64.so.1", "-Wl,-e,_start", str(tdir / "arm_app.c"), str(libs_arm / "libarm_dummy.so"), "-o", str(ext_arm / "sundance_upstream")], check=True)
            subprocess.run([cc_arm, "-shared", "-nostdlib", "-Wno-unused-command-line-argument", "-Wl,-soname,ld-linux-aarch64.so.1", str(tdir / "arm_ld.c"), "-o", str(libs_arm / "ld-linux-aarch64.so.1")], check=True)
            subprocess.run([*base_arm, "-Wno-unused-command-line-argument", str(tdir / "stat_cvc5.c"), "-o", str(ext_arm / "cvc5")], check=True)

            b_arm = tdir / "bundle_arm64"
            bins_arm, extra_arm = stg_sun.stage_external_solvers("aarch64", b_arm, ext_arm, ref_libs_dir=libs_arm, cc_bin=cc_arm, base_link_cmd=base_arm, work_dir=tdir / "w_arm")
            self.assertEqual(extra_arm, ["cvc5", "bitwuzla", "sundance_upstream"])
            self.assertIn("ref_elf", bins_arm["bitwuzla"])
            self.assertIn("ref_elf", bins_arm["sundance_upstream"])
            self.assertEqual(bu.validate_static_bundle(b_arm, "aarch64"), [])
            arm_chk = subprocess.run(["bash", str(run_sh), "--verify-bins-only", "aarch64", str(b_arm / "bin")], capture_output=True, text=True, check=True)
            self.assertIn("0 PT_INTERP", arm_chk.stdout)
            self.assertIn("closed DT_NEEDED", arm_chk.stdout)

    def test_cached_real_z3_bitwuzla_cvc5_dual_arch_staging(self) -> None:
        cache_home = pathlib.Path(os.environ.get("XDG_CACHE_HOME") or (pathlib.Path.home() / ".cache"))
        ref_root = cache_home / "lean-qbe/sundance_archive/ref_solvers"
        required = [
            ref_root / "x86_64/z3", ref_root / "x86_64/bitwuzla", ref_root / "x86_64/cvc5",
            ref_root / "aarch64/z3", ref_root / "aarch64/bitwuzla", ref_root / "aarch64/cvc5",
            ref_root / "ref_libs/x86_64/ld-linux-x86-64.so.2",
            ref_root / "ref_libs/aarch64/ld-linux-aarch64.so.1",
        ]
        if not all(p.is_file() for p in required):
            self.skipTest(f"Cached ref_solvers/ref_libs not populated under {ref_root}")
        has_upstream = (
            (ref_root / "x86_64/sundance_upstream").is_file()
            and (ref_root / "aarch64/sundance_upstream").is_file()
        )
        expected_extra = ["z3", "cvc5", "bitwuzla", "sundance_upstream"] if has_upstream else ["z3", "cvc5", "bitwuzla"]

        util_sh = ROOT / "scripts/perf/bench_util.sh"
        with tempfile.TemporaryDirectory(prefix="sun_ref_real_") as td:
            tdir = pathlib.Path(td)
            staged_bundles: dict[str, pathlib.Path] = {}
            arches = ("x86_64", "aarch64") if _has_aarch64_cc() else ("x86_64",)
            for arch in arches:
                bdir = tdir / f"bundle_{arch}"
                bins, extra = stg_sun.stage_external_solvers(arch, bdir, ref_root, work_dir=tdir / f"w_{arch}")
                self.assertEqual(extra, expected_extra)
                for s in expected_extra:
                    info = bu.inspect_elf_static(bdir / "bin" / s)
                    self.assertEqual(info["elf_arch"], arch)
                    self.assertFalse(info["has_pt_interp"])
                    self.assertFalse(info["has_pt_dynamic"])
                self.assertIn("ref_elf", bins["z3"])
                self.assertIn("ref_elf", bins["bitwuzla"])
                if has_upstream:
                    self.assertIn("ref_elf", bins["sundance_upstream"])
                self.assertNotIn("ref_elf", bins["cvc5"])
                self.assertEqual(bu.validate_static_bundle(bdir, arch), [])
                chk = subprocess.run(
                    ["bash", "-c", f'source "{util_sh}" && bench_verify_static_elf_dir "{arch}" "{bdir}/bin" && bench_verify_ref_dir "{arch}" "{bdir}/ref"'],
                    capture_output=True, text=True, check=True,
                )
                self.assertIn("0 PT_INTERP", chk.stdout)
                self.assertIn("closed DT_NEEDED", chk.stdout)
                staged_bundles[arch] = bdir

            # Live x86_64 execution under `env -i` on --version and real .smt2 SAT/UNSAT files.
            bx64 = staged_bundles["x86_64"]
            ver_probes = [("z3", "Z3 version"), ("bitwuzla", "0."), ("cvc5", "cvc5")]
            if has_upstream:
                ver_probes.append(("sundance_upstream", "sundance-smt 0.2.0"))
            for solver, needle in ver_probes:
                vr = subprocess.run([str(bx64 / "bin" / solver), "--version"], env={}, capture_output=True, text=True, check=True)
                self.assertIn(needle, vr.stdout)

            sat_smt = tdir / "sat.smt2"
            unsat_smt = tdir / "unsat.smt2"
            lia_sat = tdir / "lia_sat.smt2"
            lia_unsat = tdir / "lia_unsat.smt2"
            sat_smt.write_text("(set-logic QF_BV)\n(declare-const x (_ BitVec 8))\n(assert (= (bvadd x (_ bv3 8)) (_ bv10 8)))\n(check-sat)\n", encoding="utf-8")
            unsat_smt.write_text("(set-logic QF_BV)\n(declare-const x (_ BitVec 8))\n(declare-const y (_ BitVec 8))\n(assert (not (= (bvadd x y) (bvadd y x))))\n(check-sat)\n", encoding="utf-8")
            lia_sat.write_text("(set-logic QF_LIA)\n(declare-const x Int)\n(assert (> x 3))\n(check-sat)\n", encoding="utf-8")
            lia_unsat.write_text("(set-logic QF_LIA)\n(declare-const x Int)\n(assert (= (* 2 x) 1))\n(check-sat)\n", encoding="utf-8")
            for solver in ("z3", "bitwuzla", "cvc5"):
                rs = subprocess.run([str(bx64 / "bin" / solver), str(sat_smt)], env={}, capture_output=True, text=True, check=True)
                ru = subprocess.run([str(bx64 / "bin" / solver), str(unsat_smt)], env={}, capture_output=True, text=True, check=True)
                self.assertEqual(rs.stdout.strip(), "sat", solver)
                self.assertEqual(ru.stdout.strip(), "unsat", solver)
            if has_upstream:
                rs_lia = subprocess.run([str(bx64 / "bin/sundance_upstream"), str(lia_sat)], env={}, capture_output=True, text=True, check=True)
                ru_lia = subprocess.run([str(bx64 / "bin/sundance_upstream"), str(lia_unsat)], env={}, capture_output=True, text=True, check=True)
                self.assertEqual(rs_lia.stdout.strip(), "sat")
                self.assertEqual(ru_lia.stdout.strip(), "unsat")

            # End-to-end execution through `remote_sundance_runner` with external_smt2 lanes.
            compile_host_remote_runner(bx64 / "bin/remote_sundance_runner")
            inst_rows = (
                f"s1\tQF_BV\tsmt2\t{sat_smt}\tsha_s\tsat\t-\n"
                f"u1\tQF_BV\tsmt2\t{unsat_smt}\tsha_u\tunsat\t-\n"
            )
            if has_upstream:
                inst_rows += (
                    f"ls1\tQF_LIA\tsmt2\t{lia_sat}\tsha_ls\tsat\t-\n"
                    f"lu1\tQF_LIA\tsmt2\t{lia_unsat}\tsha_lu\tunsat\t-\n"
                )
            (bx64 / "instances.tsv").write_text(inst_rows, encoding="utf-8")
            lane_solvers = ["z3", "bitwuzla", "cvc5", "sundance_upstream"] if has_upstream else ["z3", "bitwuzla", "cvc5"]
            (bx64 / "lanes.tsv").write_text(
                stg_sun.format_lanes_tsv([
                    {"lane_id": s, "kind": "external_smt2", "solver_bin": f"bin/{s}", "checker_bin": "-", "alt_checker_bin": "-"}
                    for s in lane_solvers
                ]),
                encoding="utf-8",
            )
            out_jsonl = tdir / "ref_runner.jsonl"
            res = subprocess.run(
                [
                    str(bx64 / "bin/remote_sundance_runner"),
                    "--bundle-dir", str(bx64), "--instances", str(bx64 / "instances.tsv"),
                    "--lanes", str(bx64 / "lanes.tsv"), "--out", str(out_jsonl),
                    "--timeout", "5.0", "--no-pin",
                ],
                env={}, capture_output=True, text=True, check=True,
            )
            self.assertIn("integrity_failures=0", res.stderr)
            self.assertIn("err=0", res.stderr)
            rows = [json.loads(ln) for ln in out_jsonl.read_text(encoding="utf-8").splitlines() if ln.strip()]
            expected_n = 16 if has_upstream else 6
            self.assertEqual(len(rows), expected_n)
            for row in rows:
                if row["lane"] == "sundance_upstream" and row["theory"] == "QF_BV":
                    self.assertEqual(row["verdict"], "unknown")
                    self.assertEqual(row["error_tag"], "unsupported_theory")
                elif row["lane"] == "bitwuzla" and row["theory"] == "QF_LIA":
                    self.assertEqual(row["verdict"], "unknown")
                    self.assertEqual(row["error_tag"], "unsupported_theory")
                else:
                    self.assertIsNone(row["error_tag"])
                    self.assertEqual(row["verdict"], "sat" if row["instance_id"] in ("s1", "ls1") else "unsat")


    def test_sundance_src_lean_files_complete(self) -> None:
        """Guard against splitting a file in Sundance/Src without registering it in stage_sundance_static."""
        src_dir = ROOT / "LeanQbe/T/Examples/Sundance/Src"
        on_disk = sorted(
            str(p.relative_to(ROOT).as_posix()) for p in src_dir.glob("*.lean")
        )
        registered = set(stg_sun.SUNDANCE_SRC_LEAN_FILES)
        missing = [p for p in on_disk if p not in registered]
        self.assertEqual(missing, [], f"Unregistered Sundance/Src files: {missing}")


if __name__ == "__main__":
    unittest.main()
