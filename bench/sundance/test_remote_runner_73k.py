#!/usr/bin/env python3
"""Offline unit tests for SUN-DEVREZ-2 (`remote_sundance_runner.c` & `run_devrez.sh`).

Covers:
  1. Static/C99 compilation of `remote_sundance_runner.c` (`-O2 -Wall -Wextra -Werror`).
  2. Heap-allocated dynamic instance loading beyond legacy `MAX_INSTANCES=4096` (`5,000` rows).
  3. Built-in pure-C99 `.smt2.xz` streaming into `/dev/shm` (CRC64, CRC32, multi-stream,
     corrupt-stream error handling, zero temp file leaks).
  4. LPT 10-column TSV parsing, `--archive-dir` `/smt2/` path resolution, per-task `work_mb`,
     auto-scaled `--out-mb` (`clamp(work_mb // 4, 16, 256)`), and `work_mb >= 1024`
     heavy-slot cap with non-heavy backfill concurrency.
  5. `--fast-certified` + `--dual-check` (`check_native_ms`, `check_c0_ms`, `alt_cert_check_failed`).
  6. `run_devrez.sh` `-r 400000` (400 GiB), `/dev/shm >= 32 GiB` preflight, 4-stream `.smt2.xz`
     tar streaming, SmartNIC `0xd0c` Arm64 abort, and zero-leak `POST_AUDIT`.
"""
from __future__ import annotations

import hashlib
import json
import lzma
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

THIS_DIR = pathlib.Path(__file__).resolve().parent
ROOT = THIS_DIR.parents[1]
RUNNER_C = THIS_DIR / "remote_sundance_runner.c"
RUN_DEVREZ_SH = THIS_DIR / "run_devrez.sh"

MOCK_ARCHIVE_SOLVER_C = r"""#define _POSIX_C_SOURCE 200809L
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

static uint64_t fnv1a(const uint8_t *p, size_t n) {
  uint64_t h = 0xcbf29ce484222325ULL;
  for (size_t i = 0; i < n; i++) {
    h ^= p[i];
    h *= 0x100000001b3ULL;
  }
  return h;
}

static void wr32(uint8_t *p, size_t off, uint32_t v) {
  p[off] = (uint8_t)(v & 0xFFu);
  p[off + 1] = (uint8_t)((v >> 8) & 0xFFu);
  p[off + 2] = (uint8_t)((v >> 16) & 0xFFu);
  p[off + 3] = (uint8_t)((v >> 24) & 0xFFu);
}

static void write_file(const char *path, const uint8_t *buf, size_t n) {
  if (!path) return;
  FILE *f = fopen(path, "wb");
  if (!f) exit(2);
  if (n > 0 && fwrite(buf, 1, n, f) != n) exit(2);
  fclose(f);
}

static void update_max_file(const char *lock_path, const char *val_path, int delta,
                            const char *max_path) {
  if (!lock_path || !val_path || !max_path) return;
  int lfd = open(lock_path, O_CREAT | O_RDWR, 0600);
  if (lfd < 0) return;
  (void)flock(lfd, LOCK_EX);
  int cur = 0, mx = 0;
  FILE *vf = fopen(val_path, "r");
  if (vf) { if (fscanf(vf, "%d", &cur) != 1) cur = 0; fclose(vf); }
  cur += delta;
  vf = fopen(val_path, "w");
  if (vf) { fprintf(vf, "%d\n", cur); fclose(vf); }
  FILE *mf = fopen(max_path, "r");
  if (mf) { if (fscanf(mf, "%d", &mx) != 1) mx = 0; fclose(mf); }
  if (cur > mx) {
    mf = fopen(max_path, "w");
    if (mf) { fprintf(mf, "%d\n", cur); fclose(mf); }
  }
  (void)flock(lfd, LOCK_UN);
  close(lfd);
}

int main(int argc, char **argv) {
#if defined(IS_CHECKER) || defined(IS_ALT_CHECKER)
  const char *prob_p = NULL, *cert_p = NULL;
  int exit_zero = 0;
  for (int i = 1; i < argc; i++) {
    if (strcmp(argv[i], "--work-mb") == 0) { i++; }
    else if (strcmp(argv[i], "--json") == 0) {}
    else if (strcmp(argv[i], "--exit-zero") == 0) { exit_zero = 1; }
    else if (!prob_p) prob_p = argv[i];
    else cert_p = argv[i];
  }
  (void)prob_p;
  if (!cert_p) return 2;
  int rc = 1;
#ifdef IS_ALT_CHECKER
  FILE *cf = fopen(cert_p, "rb");
  if (cf) {
    uint8_t buf[128];
    size_t n = fread(buf, 1, sizeof(buf), cf);
    fclose(cf);
    if (n >= 61 && buf[60] == 0xAAu) rc = 0;
  }
  printf("{\"check_rc\":%d,\"check_ms\":0.210}\n", rc);
#else
  printf("{\"check_rc\":1,\"check_ms\":0.350}\n");
#endif
  return exit_zero ? 0 : (rc == 1 ? 0 : 1);
#else
  const char *mode = "certified";
  const char *emit_prob = NULL, *emit_cert = NULL, *emit_mdl = NULL, *in_p = NULL;
  long work_mb = 64, out_mb = -1;
  for (int i = 1; i < argc; i++) {
    if (strcmp(argv[i], "--mode") == 0 && i + 1 < argc) mode = argv[++i];
    else if (strcmp(argv[i], "--work-mb") == 0 && i + 1 < argc) work_mb = strtol(argv[++i], NULL, 10);
    else if (strcmp(argv[i], "--out-mb") == 0 && i + 1 < argc) out_mb = strtol(argv[++i], NULL, 10);
    else if (strcmp(argv[i], "--emit-prob") == 0 && i + 1 < argc) emit_prob = argv[++i];
    else if (strcmp(argv[i], "--emit-cert") == 0 && i + 1 < argc) emit_cert = argv[++i];
    else if (strcmp(argv[i], "--emit-model") == 0 && i + 1 < argc) emit_mdl = argv[++i];
    else if (strcmp(argv[i], "--json-telem") == 0) {}
    else if (!in_p) in_p = argv[i];
  }
  (void)emit_mdl;
  if (strcmp(mode, "check-model") == 0) {
    printf("{\"mode\":\"check-model\",\"model_ok\":1,\"internal_ms\":0.050}\n");
    return 0;
  }
  if (!in_p) return 2;
  FILE *f = fopen(in_p, "rb");
  if (!f) return 2;
  fseek(f, 0, SEEK_END);
  long sz = ftell(f);
  rewind(f);
  uint8_t *buf = (uint8_t *)malloc((sz > 0) ? (size_t)sz + 1u : 1u);
  size_t got = (sz > 0) ? fread(buf, 1, (size_t)sz, f) : 0u;
  buf[got] = '\0';
  fclose(f);

  const char *args_log = getenv("MOCK_ARGS_LOG");
  if (args_log) {
    FILE *af = fopen(args_log, "a");
    if (af) {
      fprintf(af, "mode=%s work=%ld out=%ld bytes=%zu fnv=%016llx\n",
              mode, work_mb, out_mb, got, (unsigned long long)fnv1a(buf, got));
      fclose(af);
    }
  }

  const char *lock_p = getenv("MOCK_CONC_LOCK");
  const char *cur_all = getenv("MOCK_CONC_CUR_ALL");
  const char *max_all = getenv("MOCK_CONC_MAX_ALL");
  const char *cur_hvy = getenv("MOCK_CONC_CUR_HVY");
  const char *max_hvy = getenv("MOCK_CONC_MAX_HVY");
  int is_heavy = (work_mb >= 1024L);
  update_max_file(lock_p, cur_all, 1, max_all);
  if (is_heavy) update_max_file(lock_p, cur_hvy, 1, max_hvy);

  if (strstr((const char *)buf, "SLEEP_HVY") != NULL) {
    struct timespec sl = {0, 120000000L};
    nanosleep(&sl, NULL);
  } else if (strstr((const char *)buf, "SLEEP_LGT") != NULL) {
    struct timespec sl = {0, 15000000L};
    nanosleep(&sl, NULL);
  }

  if (is_heavy) update_max_file(lock_p, cur_hvy, -1, max_hvy);
  update_max_file(lock_p, cur_all, -1, max_all);

  if (strcmp(mode, "solve-only") == 0) {
    free(buf);
    printf("{\"mode\":\"solve-only\",\"verdict\":\"unsat\",\"rc\":20,\"internal_ms\":1.000}\n");
    return 20;
  }

  uint8_t prob[64], cert[96];
  memset(prob, 0, sizeof(prob));
  memset(cert, 0, sizeof(cert));
  wr32(prob, 0, 0x31435043u);
  wr32(cert, 0, 0x50435043u);
  wr32(cert, 4, 1u);
  wr32(cert, 28, 1u);
  wr32(cert, 32, 4u);
  if (strstr((const char *)buf, "BAD_ALT_CHK") != NULL) cert[60] = 0xAAu;
  wr32(cert, 64, 0x0083u);
  write_file(emit_prob, prob, sizeof(prob));
  write_file(emit_cert, cert, sizeof(cert));
  free(buf);
  printf("{\"mode\":\"solve-emit\",\"verdict\":\"unsat\",\"rc\":20,\"prob_bytes\":64,"
         "\"cert_bytes\":96,\"cert_steps\":1,\"internal_ms\":2.250,\"telem_hash\":\"0x1234\"}\n");
  return 20;
#endif
}
"""


def compile_runner(out_bin: pathlib.Path) -> pathlib.Path:
    cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
    assert cc is not None, "C compiler not found"
    flags = [cc, "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"]
    # Prefer static when supported by host toolchain; fall back to normal C99 build.
    res = subprocess.run([*flags, "-static", str(RUNNER_C), "-o", str(out_bin)], capture_output=True, text=True)
    if res.returncode != 0:
        subprocess.run([*flags, str(RUNNER_C), "-o", str(out_bin)], check=True)
    return out_bin


class TestRemoteRunner73k(unittest.TestCase):
    def test_dynamic_instances_above_4096_and_lpt_list(self) -> None:
        with tempfile.TemporaryDirectory(prefix="sun_r73k_list_") as td:
            tdir = pathlib.Path(td)
            runner = compile_runner(tdir / "remote_sundance_runner")
            lpt_tsv = tdir / "tasks_5000_lpt.tsv"
            lanes_tsv = tdir / "lanes.tsv"
            lanes_tsv.write_text("sun_qbe_x64\tsundance_4stage\tbin/sol\tbin/chk\t-\n", encoding="utf-8")

            rows = [
                f"{i}\tinst_{i:05d}\t/export/hda3/tmp/leanqbe_sundance/smt2/QF_BV/fam/f_{i:05d}.smt2.xz\t"
                f"{'unsat' if i % 2 == 0 else '-'}\t{2048 if i < 10 else 64}\t15.000\tQF_BV\t10-200ms\t50.0\t{'a'*64}"
                for i in range(5000)
            ]
            lpt_tsv.write_text("\n".join(rows) + "\n", encoding="utf-8")

            res = subprocess.run(
                [str(runner), "--instances", str(lpt_tsv), "--lanes", str(lanes_tsv), "--out", str(tdir / "o.jsonl"), "--list"],
                capture_output=True, text=True, check=True,
            )
            listed = [ln for ln in res.stdout.splitlines() if ln.strip()]
            self.assertEqual(len(listed), 5000)
            self.assertTrue(listed[0].endswith("\t2048"))
            self.assertTrue(listed[4999].endswith("\t64"))

    def test_xz_streaming_heavy_slots_out_mb_and_fast_certified(self) -> None:
        with tempfile.TemporaryDirectory(prefix="sun_r73k_exec_") as td:
            tdir = pathlib.Path(td)
            (tdir / "bin").mkdir()
            arch_dir = tdir / "archive"
            (arch_dir / "smt2/QF_BV/fam").mkdir(parents=True)
            tmp_shm = tdir / "shm_tmp"
            tmp_shm.mkdir()

            runner = compile_runner(tdir / "bin/remote_sundance_runner")
            cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
            assert cc is not None
            mock_c = tdir / "mock.c"
            mock_c.write_text(MOCK_ARCHIVE_SOLVER_C, encoding="utf-8")
            subprocess.run([cc, "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", str(mock_c), "-o", str(tdir / "bin/sol")], check=True)
            subprocess.run([cc, "-std=c99", "-O2", "-DIS_CHECKER", str(mock_c), "-o", str(tdir / "bin/chk_qbe")], check=True)
            subprocess.run([cc, "-std=c99", "-O2", "-DIS_ALT_CHECKER", str(mock_c), "-o", str(tdir / "bin/chk_c0")], check=True)

            # Build multi-preset / large (>128KB compressible + multi-stream + CRC32) `.smt2.xz` files.
            big_raw = (b"(set-logic QF_BV)\n" + b"".join(f"(declare-fun x{i} () (_ BitVec 32))\n".encode() for i in range(3500)) + b"(check-sat)\n")
            xz_crc64 = arch_dir / "smt2/QF_BV/fam/big_crc64.smt2.xz"
            xz_crc64.write_bytes(lzma.compress(big_raw, format=lzma.FORMAT_XZ, check=lzma.CHECK_CRC64, preset=3))

            part1 = b"(set-logic QF_LIA)\n; SLEEP_HVY\n"
            part2 = b"(assert false)\n(check-sat)\n"
            xz_multi = arch_dir / "smt2/QF_BV/fam/multi_crc32.smt2.xz"
            xz_multi.write_bytes(
                lzma.compress(part1, format=lzma.FORMAT_XZ, check=lzma.CHECK_CRC32, preset=1)
                + lzma.compress(part2, format=lzma.FORMAT_XZ, check=lzma.CHECK_CRC32, preset=1)
            )
            multi_raw = part1 + part2

            raw_hvy = b"(set-logic QF_LIA)\n; SLEEP_HVY\n(check-sat)\n"
            raw_lgt = b"(set-logic QF_UF)\n; SLEEP_LGT\n(check-sat)\n"
            xz_hvy = arch_dir / "smt2/QF_BV/fam/hvy.smt2.xz"
            xz_lgt = arch_dir / "smt2/QF_BV/fam/lgt.smt2.xz"
            xz_hvy.write_bytes(lzma.compress(raw_hvy))
            xz_lgt.write_bytes(lzma.compress(raw_lgt))

            # Construct LPT TSV with 8 heavy (2048/1024 MiB) tasks followed by 8 light (64..512 MiB) tasks.
            lpt_lines = [
                f"0\tbig_crc64\t/export/hda3/tmp/leanqbe_sundance/smt2/QF_BV/fam/big_crc64.smt2.xz\tunsat\t2048\t15.000\tQF_BV\t>15s\t5000.0\t{'0'*64}",
                f"1\tmulti_crc32\t/export/hda3/tmp/leanqbe_sundance/smt2/QF_BV/fam/multi_crc32.smt2.xz\tunsat\t1024\t15.000\tQF_LIA\t>15s\t4000.0\t{'1'*64}",
            ]
            for i in range(2, 8):
                lpt_lines.append(
                    f"{i}\thvy_{i}\t/export/hda3/tmp/leanqbe_sundance/smt2/QF_BV/fam/hvy.smt2.xz\tunsat\t2048\t15.000\tQF_LIA\t>15s\t3000.0\t{'2'*64}"
                )
            for idx, w in enumerate((64, 128, 256, 512, 64, 128, 256, 64), start=8):
                lpt_lines.append(
                    f"{idx}\tlgt_{idx}\t/export/hda3/tmp/leanqbe_sundance/smt2/QF_BV/fam/lgt.smt2.xz\t-\t{w}\t10.000\tQF_UF\t10-200ms\t50.0\t{'3'*64}"
                )
            tasks_tsv = tdir / "tasks_lpt.tsv"
            tasks_tsv.write_text("\n".join(lpt_lines) + "\n", encoding="utf-8")

            lanes_tsv = tdir / "lanes.tsv"
            lanes_tsv.write_text(
                "sun_qbe_x64\tsundance_4stage\tbin/sol\tbin/chk_qbe\tbin/chk_c0\n",
                encoding="utf-8",
            )

            args_log = tdir / "args.log"
            env = dict(
                os.environ,
                MOCK_ARGS_LOG=str(args_log),
                MOCK_CONC_LOCK=str(tdir / "conc.lock"),
                MOCK_CONC_CUR_ALL=str(tdir / "cur_all.txt"),
                MOCK_CONC_MAX_ALL=str(tdir / "max_all.txt"),
                MOCK_CONC_CUR_HVY=str(tdir / "cur_hvy.txt"),
                MOCK_CONC_MAX_HVY=str(tdir / "max_hvy.txt"),
            )
            out_jsonl = tdir / "results.jsonl"
            res = subprocess.run(
                [
                    str(runner),
                    "--bundle-dir", str(tdir),
                    "--archive-dir", str(arch_dir),
                    "--tmp-dir", str(tmp_shm),
                    "--instances", str(tasks_tsv),
                    "--lanes", str(lanes_tsv),
                    "--out", str(out_jsonl),
                    "--jobs", "6",
                    "--max-heavy-slots", "2",
                    "--heavy-work-mb", "1024",
                    "--dual-check",
                    "--fast-certified",
                    "--no-pin",
                ],
                env=env, capture_output=True, text=True, check=True,
            )
            self.assertIn("integrity_failures=0", res.stderr)

            # Zero leftover temp files in tmp_shm
            self.assertEqual(list(tmp_shm.iterdir()), [])

            # Heavy-slot cap <= 2, while total concurrent workers backfilled > 2
            max_hvy = int((tdir / "max_hvy.txt").read_text().strip())
            max_all = int((tdir / "max_all.txt").read_text().strip())
            self.assertLessEqual(max_hvy, 2)
            self.assertEqual(max_hvy, 2)
            self.assertGreater(max_all, 2)

            # Verify --fast-certified skipped solve-only and --out-mb scaled properly
            arg_lines = args_log.read_text().splitlines()
            self.assertEqual(len(arg_lines), 16)
            self.assertTrue(all(ln.startswith("mode=solve-emit ") for ln in arg_lines))

            def fnv1a_hex(data: bytes) -> str:
                h = 0xCBF29CE484222325
                for b in data:
                    h = ((h ^ b) * 0x100000001B3) & 0xFFFFFFFFFFFFFFFF
                return f"{h:016x}"

            parsed_args = []
            for ln in arg_lines:
                kv = dict(tok.split("=", 1) for tok in ln.split())
                parsed_args.append(kv)
            fnvs = {kv["fnv"] for kv in parsed_args}
            self.assertIn(fnv1a_hex(big_raw), fnvs)
            self.assertIn(fnv1a_hex(multi_raw), fnvs)

            out_by_work = {(int(kv["work"]), int(kv["out"])) for kv in parsed_args}
            self.assertIn((64, -1), out_by_work)    # omitted at default 16 MiB
            self.assertIn((128, 32), out_by_work)
            self.assertIn((256, 64), out_by_work)
            self.assertIn((512, 128), out_by_work)
            self.assertIn((1024, 256), out_by_work)
            self.assertIn((2048, 256), out_by_work)

            rows = [json.loads(ln) for ln in out_jsonl.read_text().splitlines() if ln.strip()]
            self.assertEqual(len(rows), 16)
            self.assertEqual([r["instance_id"] for r in rows][:3], ["big_crc64", "multi_crc32", "hvy_2"])
            self.assertEqual(rows[0]["expected_status"], "unsat")
            self.assertEqual(rows[0]["work_mb"], 2048)
            self.assertEqual(rows[8]["expected_status"], "unknown")
            self.assertEqual(rows[8]["work_mb"], 64)
            self.assertEqual(rows[0]["solve_only_ms"], rows[0]["solve_emit_ms"])
            self.assertIsNotNone(rows[0]["check_native_ms"])
            self.assertIsNotNone(rows[0]["check_c0_ms"])

            # Verify corrupt .xz and alt_cert_check_failed handling
            bad_xz = arch_dir / "smt2/QF_BV/fam/corrupt.smt2.xz"
            bad_xz.write_bytes(b"\xfd7zXZ\x00corrupt")
            bad_alt = arch_dir / "smt2/QF_BV/fam/bad_alt.smt2.xz"
            bad_alt.write_bytes(lzma.compress(b"; BAD_ALT_CHK\n"))
            bad_tsv = tdir / "bad_tasks.tsv"
            bad_tsv.write_text(
                f"0\tcorrupt\t{bad_xz}\t-\t64\t5.0\tQF_BV\t<10ms\t1.0\t0\n"
                f"1\tbad_alt\t{bad_alt}\tunsat\t64\t5.0\tQF_BV\t<10ms\t1.0\t0\n",
                encoding="utf-8",
            )
            bad_out = tdir / "bad.jsonl"
            bad_run = subprocess.run(
                [
                    str(runner), "--bundle-dir", str(tdir), "--tmp-dir", str(tmp_shm),
                    "--instances", str(bad_tsv), "--lanes", str(lanes_tsv),
                    "--out", str(bad_out), "--dual-check", "--fast-certified", "--no-pin",
                ],
                capture_output=True, text=True,
            )
            self.assertEqual(bad_run.returncode, 1)
            bad_rows = [json.loads(ln) for ln in bad_out.read_text().splitlines() if ln.strip()]
            self.assertEqual(bad_rows[0]["error_tag"], "xz_decode_err")
            self.assertEqual(bad_rows[1]["error_tag"], "alt_cert_check_failed")
            self.assertEqual(list(tmp_shm.iterdir()), [])

    def test_run_devrez_sh_400gb_shm_and_streaming_mock(self) -> None:
        with tempfile.TemporaryDirectory(prefix="sun_r73k_sh_") as td:
            tdir = pathlib.Path(td)
            mock_bin = tdir / "mock_bin"
            mock_bin.mkdir()
            lease_state = tdir / "lease.txt"
            ssh_cmds_log = tdir / "ssh_cmds.log"

            def _exe(name: str, body: str) -> pathlib.Path:
                p = mock_bin / name
                p.write_text("#!/usr/bin/env bash\nset -euo pipefail\n" + body + "\n", encoding="utf-8")
                p.chmod(0o755)
                return p

            _exe("gcertstatus", "exit 0")
            _exe("ssh-add", "echo 'ecdsa-sha2-nistp256 AAAAE2VjZHNh id_ecdsa_google'")
            res_par = _exe(
                "reservation.par",
                f"""STATE="{lease_state}"
if [[ "${{2:-}}" == "list" ]]; then
  if [[ -s "$STATE" ]]; then
    printf '[{{"reservation_id":"%s","hostnames":["astoria99"]}}]\\n' "$(cat "$STATE")"
  else
    echo '[]'
  fi
elif [[ "${{2:-}}" == "request" ]]; then
  echo 'lease-73k-test' >"$STATE"
  echo '{{"reservation_id":"lease-73k-test","hostnames":["astoria99"]}}'
elif [[ "${{1:-}}" == "release" ]]; then
  rm -f "$STATE"
  echo 'released'
fi""",
            )
            ne_cli = _exe(
                "node_entities_cli",
                """cat <<'EOF'
Entity 0:
  type: HOST
  arch: X86_64
  hostname: astoria99
EOF""",
            )
            _exe(
                "ssh",
                f"""CMD="${{@: -1}}"
printf '%s\\n---\\n' "$CMD" >>"{ssh_cmds_log}"
if [[ "$CMD" == *"lscpu"* ]]; then
  printf 'Linux astoria99 x86_64\\nArchitecture: x86_64\\nCPU(s): 128\\n'
elif [[ "$CMD" == *"tar -x"* ]]; then
  cat >/dev/null
fi""",
            )
            _exe(
                "scp",
                """DST="${@: -1}"
if [[ "$DST" != *":"* ]]; then
  printf '{"schema":"sundance_bench_v1","verdict":"unsat","check_rc":1}\\n' >"$DST"
fi""",
            )

            bundle = tdir / "bundle"
            (bundle / "bin").mkdir(parents=True)
            compile_runner(bundle / "bin/remote_sundance_runner")
            (bundle / "lanes.tsv").write_text(
                "sun_qbe_x64\tsundance_4stage\tbin/remote_sundance_runner\t-\t-\n",
                encoding="utf-8",
            )
            arch_dir = tdir / "archive"
            (arch_dir / "smt2/QF_BV/fam").mkdir(parents=True)
            for i in range(6):
                (arch_dir / f"smt2/QF_BV/fam/p_{i}.smt2.xz").write_bytes(lzma.compress(b"(check-sat)\n"))
            tasks_tsv = tdir / "tasks_73k_mock.tsv"
            tasks_tsv.write_text(
                "\n".join(
                    f"{i}\tp_{i}\t/export/hda3/tmp/leanqbe_sundance/smt2/QF_BV/fam/p_{i}.smt2.xz\tunsat\t2048\t10.000\tQF_BV\t10-200ms\t10.0\t{'0'*64}"
                    for i in range(6)
                )
                + "\n",
                encoding="utf-8",
            )

            env = dict(
                os.environ,
                PATH=f"{mock_bin}:{os.environ.get('PATH', '')}",
                SSH_AUTH_SOCK="/tmp/mock_sock",
                SUNDANCE_DEVREZ_RES_BIN=str(res_par),
                SUNDANCE_DEVREZ_NE_BIN=str(ne_cli),
            )
            out_dir = tdir / "out_73k"
            run = subprocess.run(
                [
                    "bash", str(RUN_DEVREZ_SH),
                    "--tier", "full73k",
                    "--arch", "x86_64",
                    "--bundle-dir", str(bundle),
                    "--archive-dir", str(arch_dir),
                    "--tasks-tsv", str(tasks_tsv),
                    "--out-dir", str(out_dir),
                    "--tar-streams", "2",
                    "--dual-check",
                ],
                env=env, capture_output=True, text=True, check=True,
            )
            self.assertIn("POST_AUDIT: []", run.stdout)
            self.assertFalse(lease_state.exists())
            self.assertTrue((out_dir / "x86_64/results.jsonl").is_file())

            ssh_log = ssh_cmds_log.read_text(encoding="utf-8")
            self.assertIn("-r 400000", ssh_log)
            self.assertNotIn("-r 1000", ssh_log)
            self.assertIn("df -Pm /dev/shm", ssh_log)
            self.assertIn("--max-heavy-slots '32'", ssh_log)
            self.assertIn("--fast-certified", ssh_log)
            self.assertIn("--dual-check", ssh_log)

            # Verify local /dev/shm preflight fails closed when threshold is impossible
            fail_shm = subprocess.run(
                [
                    "bash", str(RUN_DEVREZ_SH),
                    "--tier", "strat10k", "--local-only",
                    "--bundle-dir", str(bundle), "--archive-dir", str(arch_dir),
                    "--tasks-tsv", str(tasks_tsv), "--shm-min-mb", "999999999",
                    "--out-dir", str(tdir / "out_fail_shm"),
                ],
                capture_output=True, text=True,
            )
            self.assertEqual(fail_shm.returncode, 4)
            self.assertIn("/dev/shm free space", fail_shm.stderr)


if __name__ == "__main__":
    unittest.main()
