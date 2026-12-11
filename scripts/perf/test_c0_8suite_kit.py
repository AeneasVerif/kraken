#!/usr/bin/env python3
"""Unit and integration tests for the W2-DEVREZ-8SUITE C0 benchmark kit.

Verifies `stage_c0_8suite_static.py`, `fi_suite_runner.c` (2-lane C0 mode),
`bench_util.py`, and `analyze_c0_8suite.py` (manifest generation, ELF static
verification, C runner CLI flags & ABBA interleaving, 64-bit checksum & Kissat
verdict parity, JSONL emission, and single/dual-arch Markdown+JSON summary analytics).
"""
from __future__ import annotations

import json
import math
import pathlib
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

PERF_DIR = pathlib.Path(__file__).resolve().parent
if str(PERF_DIR) not in sys.path:
    sys.path.insert(0, str(PERF_DIR))

import analyze_c0_8suite as ana  # noqa: E402
import bench_util as bu  # noqa: E402
import c0_8suite_profile as prof  # noqa: E402
import link_native  # noqa: E402
import stage_c0_8suite_static as stg  # noqa: E402


def make_elf64_bytes(e_machine: int, with_pt_interp: bool = False, with_pt_dynamic: bool = False) -> bytes:
    """Construct minimal 64-bit little-endian ELF bytes for header/phdr testing."""
    phdrs: list[bytes] = []
    pt_types = [1]  # PT_LOAD
    if with_pt_interp:
        pt_types.append(3)  # PT_INTERP
    if with_pt_dynamic:
        pt_types.append(2)  # PT_DYNAMIC
    for pt in pt_types:
        ph = bytearray(56)
        struct.pack_into("<I", ph, 0, pt)
        phdrs.append(bytes(ph))

    ehdr = bytearray(64)
    ehdr[0:4] = b"\x7fELF"
    ehdr[4] = 2
    ehdr[5] = 1
    ehdr[6] = 1
    struct.pack_into("<H", ehdr, 16, 2)
    struct.pack_into("<H", ehdr, 18, e_machine)
    struct.pack_into("<I", ehdr, 20, 1)
    struct.pack_into("<Q", ehdr, 32, 64)
    struct.pack_into("<H", ehdr, 52, 64)
    struct.pack_into("<H", ehdr, 54, 56)
    struct.pack_into("<H", ehdr, 56, len(phdrs))
    return bytes(ehdr) + b"".join(phdrs)


def compile_host_runner(out_bin: pathlib.Path) -> pathlib.Path:
    """Compile `fi_suite_runner.c` statically for the host ISA (zero -lm needed)."""
    src = PERF_DIR / "fi_suite_runner.c"
    cc = shutil.which("gcc") or shutil.which("clang")
    if not cc:
        raise unittest.SkipTest("No host gcc/clang found")
    cmd = [cc, "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", "-static", str(src), "-o", str(out_bin)]
    if "clang" in pathlib.Path(cc).name:
        cmd = [cc, "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", "-static", "-rtlib=libgcc", "-unwindlib=libgcc", str(src), "-o", str(out_bin)]
    subprocess.run(cmd, check=True, capture_output=True, text=True)
    return out_bin


class TestStageAndAnalyzeKit(unittest.TestCase):
    def test_manifest_workload_specs_all_8_suites(self) -> None:
        specs = stg.build_workload_specs(prof.SUITES_ALL)
        # 1 Collatz + 1 LRAT + 2 UF + 4 BigNum + 1 Arisca + 1 BV + 1 Cec + 18 Kissat = 29
        self.assertEqual(len(specs), 29)
        suites_seen = {s["suite"] for s in specs}
        self.assertEqual(suites_seen, set(prof.SUITES_ALL))
        tsv = stg.format_workloads_tsv(specs)
        data_lines = [ln for ln in tsv.splitlines() if ln and not ln.startswith("#")]
        self.assertEqual(len(data_lines), 29)
        for ln in data_lines:
            cols = ln.split("\t")
            self.assertEqual(len(cols), 6)
            self.assertTrue(cols[3].startswith("bin/"))
            self.assertTrue(cols[4].startswith("bin/"))

    def test_expand_build_suites_dependencies(self) -> None:
        self.assertEqual(stg.expand_build_suites(["Collatz"]), ["Collatz"])
        self.assertEqual(stg.expand_build_suites(["Bitblast"]), ["Bitblast", "Kissat"])
        self.assertEqual(stg.expand_build_suites(["Cec"]), ["Bitblast", "Cec", "Kissat"])

    def test_elf_static_inspection(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "bin"
            p.write_bytes(make_elf64_bytes(0x3E))
            info = stg.inspect_elf_static(p)
            self.assertEqual(info["elf_arch"], "x86_64")
            self.assertFalse(info["has_pt_interp"])
            self.assertFalse(info["has_pt_dynamic"])

            p_arm = pathlib.Path(td) / "arm_bin"
            p_arm.write_bytes(make_elf64_bytes(0xB7))
            info_arm = stg.inspect_elf_static(p_arm)
            self.assertEqual(info_arm["elf_arch"], "aarch64")

            p_dyn = pathlib.Path(td) / "dyn_bin"
            p_dyn.write_bytes(make_elf64_bytes(0x3E, with_pt_interp=True))
            p_dyn.chmod(0o755)
            with self.assertRaises(RuntimeError):
                stg.verify_static_binary(p_dyn, "x86_64")

    def test_bench_util_idle_cpu_and_cnfs(self) -> None:
        self.assertEqual(len(bu.KISSAT_CNFS_REL), 18)
        cid, pct = bu.pick_idle_cpu(0.01)
        self.assertGreaterEqual(cid, 0)
        self.assertGreaterEqual(pct, 0.0)
        self.assertGreaterEqual(len(bu.select_idle_cpus(1, sleep_s=0.01)), 1)

    def test_stage_dry_run_cli(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-B", str(PERF_DIR / "stage_c0_8suite_static.py"), "--arch", "both", "--dry-run"],
            capture_output=True, text=True, check=True,
        )
        doc = json.loads(proc.stdout)
        self.assertEqual(doc["arches"], ["x86_64", "aarch64"])
        self.assertEqual(len(doc["suites"]), 8)
        self.assertEqual(doc["workloads_count"], 29)

    def test_link_native_includes_transitive_private_imports(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            kir = root / ".lake/build/ir"
            (root / "LeanQbe").mkdir(parents=True)
            (kir / "LeanQbe").mkdir(parents=True)
            (root / "LeanQbe/Leaf.lean").write_text("module\n", encoding="utf-8")
            (root / "LeanQbe/MetaLeaf.lean").write_text("module\n", encoding="utf-8")
            (root / "LeanQbe/Hub.lean").write_text(
                "module\nimport LeanQbe.Leaf\nmeta import LeanQbe.MetaLeaf\n",
                encoding="utf-8",
            )
            (root / "LeanQbe/Root.lean").write_text(
                "module\npublic import LeanQbe.Hub\n",
                encoding="utf-8",
            )
            # Simulate Lean module-system setup.json omitting transitive private/meta imports.
            (kir / "LeanQbe/Root.setup.json").write_text(
                json.dumps({"name": "LeanQbe.Root", "importArts": {"LeanQbe.Hub": []}}),
                encoding="utf-8",
            )
            closure = link_native.resolve_module_closure(root, kir, "LeanQbe.Root", {})
            self.assertEqual(
                closure,
                ["LeanQbe.Leaf", "LeanQbe.MetaLeaf", "LeanQbe.Hub", "LeanQbe.Root"],
            )

    def test_c99_run_subproc_timeout_clamp_and_poll_error(self) -> None:
        cc = shutil.which("gcc") or shutil.which("clang")
        if not cc:
            raise unittest.SkipTest("No host gcc/clang found")

        with tempfile.TemporaryDirectory() as td:
            tdir = pathlib.Path(td)
            child_c = tdir / "child.c"
            child_bin = tdir / "child"
            child_c.write_text(
                r"""#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <string.h>
#include <time.h>

int main(int argc, char **argv) {
  if (argc > 1 && strcmp(argv[1], "ok") == 0) {
    printf("hello\n");
    return 0;
  }
  if (argc > 1 && strcmp(argv[1], "rc7") == 0) {
    return 7;
  }
  if (argc > 1 && strcmp(argv[1], "sleep") == 0) {
    struct timespec ts = {5, 0};
    nanosleep(&ts, NULL);
    return 0;
  }
  return 2;
}
""",
                encoding="utf-8",
            )
            subprocess.run(
                [cc, "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror",
                 str(child_c), "-o", str(child_bin)],
                check=True, capture_output=True, text=True,
            )

            harness_c = tdir / "harness.c"
            harness_bin = tdir / "harness"
            harness_c.write_text(
                r"""#define _GNU_SOURCE
#undef NDEBUG
#include <assert.h>
#include <errno.h>
#include <poll.h>
#include <stdio.h>
#include <string.h>
#include <sys/wait.h>

static int g_fail_poll = 0;
static int test_poll_wrapper(struct pollfd *fds, nfds_t nfds, int timeout) {
  if (g_fail_poll) {
    errno = EINVAL;
    return -1;
  }
  return poll(fds, nfds, timeout);
}

#define poll test_poll_wrapper
#define C99_RUNNER_KIT_FULL 1
#include "c99_runner_kit.h"
#undef poll

static void assert_no_children(void) {
  int st = 0;
  pid_t w = waitpid(-1, &st, WNOHANG);
  assert(w == -1 && errno == ECHILD);
}

int main(int argc, char **argv) {
  assert(argc == 2);
  const char *child = argv[1];
  char outbuf[1024];
  size_t outlen = 0;
  C99SubprocResult res;
  const char *err_tag = NULL;

  /* 1. Huge timeout (1e12 s) must clamp without float-to-int overflow UB */
  int rc = c99_run_subproc(-1, NULL, child, "ok", 1e12,
                           outbuf, sizeof(outbuf), &outlen, &res, &err_tag);
  assert(rc == 0);
  assert(err_tag == NULL);
  assert(res.timed_out == 0);
  assert(res.exit_code == 0);
  assert(strcmp(outbuf, "hello\n") == 0);
  assert_no_children();

  /* 2. Non-zero exit code */
  rc = c99_run_subproc(-1, NULL, child, "rc7", 5.0,
                       outbuf, sizeof(outbuf), &outlen, &res, &err_tag);
  assert(rc == 0);
  assert(res.exit_code == 7);
  assert_no_children();

  /* 3. NaN timeout must expire cleanly without UB or zombie */
  volatile double zero = 0.0;
  double nan_timeout = zero / zero;
  rc = c99_run_subproc(-1, NULL, child, "sleep", nan_timeout,
                       outbuf, sizeof(outbuf), &outlen, &res, &err_tag);
  assert(rc == 0);
  assert(res.timed_out == 1);
  assert(res.exit_code == 124);
  assert_no_children();

  /* 4. Short timeout kills and reaps child */
  rc = c99_run_subproc(-1, NULL, child, "sleep", 0.05,
                       outbuf, sizeof(outbuf), &outlen, &res, &err_tag);
  assert(rc == 0);
  assert(res.timed_out == 1);
  assert(res.exit_code == 124);
  assert_no_children();

  /* 5. poll() failure must kill/reap child, set POLL_ERR, and return -1 */
  g_fail_poll = 1;
  rc = c99_run_subproc(-1, NULL, child, "sleep", 5.0,
                       outbuf, sizeof(outbuf), &outlen, &res, &err_tag);
  g_fail_poll = 0;
  assert(rc == -1);
  assert(res.exit_code == -1);
  assert(err_tag != NULL && strcmp(err_tag, "POLL_ERR") == 0);
  assert_no_children();

  puts("C99_RUN_SUBPROC_TESTS_OK");
  return 0;
}
""",
                encoding="utf-8",
            )
            cmd = [
                cc, "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror",
                "-fsanitize=undefined", "-fsanitize-undefined-trap-on-error",
                "-I", str(PERF_DIR), str(harness_c), "-o", str(harness_bin),
            ]
            comp = subprocess.run(cmd, capture_output=True, text=True, check=False)
            if comp.returncode != 0:
                cmd_no_ubsan = [
                    cc, "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror",
                    "-I", str(PERF_DIR), str(harness_c), "-o", str(harness_bin),
                ]
                subprocess.run(cmd_no_ubsan, check=True, capture_output=True, text=True)
            run_res = subprocess.run(
                [str(harness_bin), str(child_bin)],
                check=True, capture_output=True, text=True,
            )
            self.assertIn("C99_RUN_SUBPROC_TESTS_OK", run_res.stdout)

    def test_analytics_math_and_dual_arch_report(self) -> None:
        # 6 samples per lane -> trim(0.2) drops 1 min and 1 max, averages middle 4
        xs = [100.0, 10.0, 12.0, 14.0, 16.0, 18.0]
        self.assertAlmostEqual(ana.trimmed_mean(xs, 0.2), (12.0 + 14.0 + 16.0 + 18.0) / 4.0, places=6)

        rows_x64: list[dict] = []
        rows_arm: list[dict] = []
        suite_ratios_x64 = {
            "Collatz": 1.0,
            "LRAT": 1.2,
            "UnionFind": 1.1,
            "BigNum": 0.9,
            "Arisca": 1.3,
            "Bitblast": 1.05,
            "Cec": 1.15,
            "Kissat": 1.0,
        }
        for s in ana.SUITE_ORDER:
            r_x = suite_ratios_x64[s]
            r_a = r_x * 1.1
            for r_idx in range(3):
                for s_idx, lane in enumerate(("clang", "leanqbe", "leanqbe", "clang")):
                    c_ms = 20.0 + s_idx * 0.1
                    q_ms = c_ms * r_x
                    rows_x64.append({
                        "arch": "x86_64", "suite": s, "workload": f"{s.lower()}_w1",
                        "kind": "kissat" if s == "Kissat" else "driver",
                        "lane": lane, "round": r_idx, "slot": s_idx, "rep": r_idx * 2 + (s_idx // 2),
                        "cpu": 0, "exit_code": 0, "timed_out": False,
                        "bench_rc": 20 if s == "Kissat" else 1, "has_bench_rc": True,
                        "verdict": "UNSAT" if s == "Kissat" else "OK",
                        "checksum": "UNSAT" if s == "Kissat" else "rc=1",
                        "wall_ms": c_ms if lane == "clang" else q_ms,
                        "internal_ms": (c_ms - 0.5) if lane == "clang" else (q_ms - 0.5),
                        "has_internal_ms": True, "parity_ok": True,
                    })
                    rows_arm.append({
                        **rows_x64[-1],
                        "arch": "aarch64",
                        "wall_ms": c_ms if lane == "clang" else (c_ms * r_a),
                    })

        with tempfile.TemporaryDirectory() as td:
            p_x64 = pathlib.Path(td) / "x64.jsonl"
            p_arm = pathlib.Path(td) / "arm64.jsonl"
            out_md = pathlib.Path(td) / "summary.md"
            out_json = pathlib.Path(td) / "summary.json"
            p_x64.write_text("\n".join(json.dumps(r) for r in rows_x64) + "\n", encoding="utf-8")
            p_arm.write_text("\n".join(json.dumps(r) for r in rows_arm) + "\n", encoding="utf-8")

            proc = subprocess.run(
                [
                    sys.executable, "-B", str(PERF_DIR / "analyze_c0_8suite.py"),
                    "--x86-64", str(p_x64), "--aarch64", str(p_arm),
                    "--format", "both", "--out-md", str(out_md), "--out-json", str(out_json),
                ],
                capture_output=True, text=True, check=True,
            )
            self.assertIn("Dual-Arch 8-Suite Summary", proc.stdout)
            doc = json.loads(out_json.read_text(encoding="utf-8"))
            self.assertTrue(doc["all_parity_ok"])
            expected_gm_x64 = math.exp(sum(math.log(v) for v in suite_ratios_x64.values()) / 8.0)
            self.assertAlmostEqual(
                doc["arches"]["x86_64"]["overall"]["geomean_8suite_median"],
                expected_gm_x64,
                places=4,
            )
            self.assertAlmostEqual(
                doc["arches"]["aarch64"]["overall"]["geomean_8suite_median"],
                expected_gm_x64 * 1.1,
                places=4,
            )


class TestCRunnerExecutionAndParity(unittest.TestCase):
    def test_c_runner_cli_abba_64bit_checksum_and_parity(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdir = pathlib.Path(td)
            runner = compile_host_runner(tdir / "fi_suite_runner")

            # Verify runner itself is a static ELF
            info = stg.inspect_elf_static(runner)
            self.assertFalse(info["has_pt_interp"])
            self.assertFalse(info["has_pt_dynamic"])

            # Verify --help and error handling on invalid flags
            h = subprocess.run([str(runner), "--help"], capture_output=True, text=True)
            self.assertEqual(h.returncode, 0)
            self.assertIn("--rounds", h.stdout + h.stderr)

            bad = subprocess.run([str(runner), "--unknown-flag"], capture_output=True, text=True)
            self.assertEqual(bad.returncode, 2)

            # Build mock C test binaries for driver (with 64-bit chk/rc) and kissat
            c_wrap = tdir / "bin" / "clang_mock"
            q_wrap = tdir / "bin" / "qbe_mock"
            c_wrap.parent.mkdir(parents=True, exist_ok=True)
            cc = shutil.which("gcc") or shutil.which("clang")
            assert cc is not None
            mock_c2 = tdir / "mock_lane.c"
            mock_c2.write_text(
                r"""#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc, char **argv) {
  const char *logp = getenv("MOCK_ORDER_LOG");
  if (logp) {
    FILE *lf = fopen(logp, "a");
    if (lf) { fprintf(lf, "%s:%s\n", LANE_NAME, argc > 1 ? argv[1] : ""); fclose(lf); }
  }
  if (argc > 1 && strcmp(argv[1], "driver_ok") == 0) {
    printf("rc=15255320560280316501 chk=0xd3b9e84500001235 ms=1.500\n");
    return 0;
  }
  if (argc > 1 && strcmp(argv[1], "kissat_ok") == 0) {
    printf("cnfs/php_4_3.cnf\t20\t2.500\t0\t0\t0\n");
    return 0;
  }
  if (argc > 1 && strcmp(argv[1], "driver_bad") == 0) {
    if (strcmp(LANE_NAME, "leanqbe") == 0) {
      printf("rc=99 chk=0x0000000000000063 ms=1.500\n");
    } else {
      printf("rc=1 chk=0x0000000000000001 ms=1.500\n");
    }
    return 0;
  }
  if (argc > 1 && strcmp(argv[1], "kissat_bad") == 0) {
    if (strcmp(LANE_NAME, "leanqbe") == 0) {
      printf("cnfs/php_4_3.cnf\t10\t2.500\t0\t0\t0\n");
    } else {
      printf("cnfs/php_4_3.cnf\t20\t2.500\t0\t0\t0\n");
    }
    return 0;
  }
  return 3;
}
""",
                encoding="utf-8",
            )
            subprocess.run([cc, "-O2", '-DLANE_NAME="clang"', str(mock_c2), "-o", str(c_wrap)], check=True)
            subprocess.run([cc, "-O2", '-DLANE_NAME="leanqbe"', str(mock_c2), "-o", str(q_wrap)], check=True)

            manifest_ok = tdir / "workloads.tsv"
            manifest_ok.write_text(
                "#suite\tworkload\tkind\tclang_bin\tleanqbe_bin\targs\n"
                "UnionFind\tuf_call\tdriver\tbin/clang_mock\tbin/qbe_mock\tdriver_ok\n"
                "Kissat\tkissat:php_4_3.cnf\tkissat\tbin/clang_mock\tbin/qbe_mock\tkissat_ok\n",
                encoding="utf-8",
            )

            # Check --list + --suites filter
            ls_p = subprocess.run(
                [str(runner), "--manifest", str(manifest_ok), "--suites", "uf", "--list"],
                capture_output=True, text=True, check=True,
            )
            self.assertEqual(len(ls_p.stdout.strip().splitlines()), 1)
            self.assertIn("uf_call", ls_p.stdout)

            # Run 2 rounds of ABBA
            order_log = tdir / "order.log"
            out_jsonl = tdir / "out.jsonl"
            env = dict(**{k: v for k, v in __import__("os").environ.items()})
            env["MOCK_ORDER_LOG"] = str(order_log)
            res = subprocess.run(
                [
                    str(runner),
                    "--manifest", str(manifest_ok),
                    "--out", str(out_jsonl),
                    "--rounds", "2",
                    "--reps", "1",
                    "--no-pin",
                ],
                env=env,
                capture_output=True, text=True, check=True,
            )
            self.assertIn("parity_failures=0", res.stderr)
            order_lines = order_log.read_text(encoding="utf-8").splitlines()
            expected_order = [
                "clang:driver_ok", "leanqbe:driver_ok", "leanqbe:driver_ok", "clang:driver_ok",
                "clang:driver_ok", "leanqbe:driver_ok", "leanqbe:driver_ok", "clang:driver_ok",
                "clang:kissat_ok", "leanqbe:kissat_ok", "leanqbe:kissat_ok", "clang:kissat_ok",
                "clang:kissat_ok", "leanqbe:kissat_ok", "leanqbe:kissat_ok", "clang:kissat_ok",
            ]
            self.assertEqual(order_lines, expected_order)

            rows = ana.load_jsonl_rows(out_jsonl)
            self.assertEqual(len(rows), 16)
            self.assertEqual(rows[0]["bench_rc"], 15255320560280316501)
            self.assertEqual(rows[0]["checksum"], "0xd3b9e84500001235")
            self.assertTrue(all(r["parity_ok"] for r in rows))

            # Feed runner JSONL into analyze_c0_8suite.py
            ana_p = subprocess.run(
                [sys.executable, "-B", str(PERF_DIR / "analyze_c0_8suite.py"), str(out_jsonl), "--format", "json"],
                capture_output=True, text=True, check=True,
            )
            ana_doc = json.loads(ana_p.stdout)
            self.assertTrue(ana_doc["all_parity_ok"])

            # Parity failure detection (driver checksum + kissat verdict mismatch + --no-fail-on-parity)
            manifest_bad = tdir / "workloads_bad.tsv"
            manifest_bad.write_text(
                "#suite\tworkload\tkind\tclang_bin\tleanqbe_bin\targs\n"
                "Collatz\tcollatz_bad\tdriver\tbin/clang_mock\tbin/qbe_mock\tdriver_bad\n"
                "Kissat\tkissat:bad.cnf\tkissat\tbin/clang_mock\tbin/qbe_mock\tkissat_bad\n",
                encoding="utf-8",
            )
            out_bad = tdir / "bad.jsonl"
            bad_run = subprocess.run(
                [str(runner), "--manifest", str(manifest_bad), "--out", str(out_bad), "--rounds", "1", "--no-pin"],
                capture_output=True, text=True,
            )
            self.assertEqual(bad_run.returncode, 1)
            self.assertIn("PARITY_FAIL", bad_run.stderr)

            no_fail = subprocess.run(
                [str(runner), "--manifest", str(manifest_bad), "--out", str(out_bad),
                 "--rounds", "1", "--order", "alt", "--no-pin", "--no-fail-on-parity"],
                capture_output=True, text=True,
            )
            self.assertEqual(no_fail.returncode, 0)

            ana_bad = subprocess.run(
                [sys.executable, "-B", str(PERF_DIR / "analyze_c0_8suite.py"), str(out_bad)],
                capture_output=True, text=True,
            )
            self.assertEqual(ana_bad.returncode, 1)
            ana_allow = subprocess.run(
                [sys.executable, "-B", str(PERF_DIR / "analyze_c0_8suite.py"), str(out_bad),
                 "--allow-parity-fail", "--format", "json"],
                capture_output=True, text=True, check=True,
            )
            self.assertFalse(json.loads(ana_allow.stdout)["all_parity_ok"])


if __name__ == "__main__":
    unittest.main()
