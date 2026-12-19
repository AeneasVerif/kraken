#!/usr/bin/env python3
"""Unit and integration tests for the W3-FI-ARM64-READY static benchmark kit.

Tests `stage_fi_8suite_static.py`, `fi_suite_runner.c`, and `fi_pack64_rt.c`:
  - 3-lane (`clang`, `leanqbe`, `fastinterp`) 8-suite workload manifest generation
  - Automatic `Instr.lean` `.p64` codec generation & Neoverse-V2 VM flag profiles
  - Dual-arch (`x86_64` / `aarch64`) static ELF verification (`PT_INTERP=False`, `0` NEEDED)
  - Static 3-lane C runner (`fi_suite_runner.c`): `ABCCBA` palindrome interleaving,
    `--lanes` filtering, 64-bit checksum + Kissat verdict parity, `internal_ms`/`init_ms`
    parsing, parity failure exit codes, and 3-lane JSONL Markdown/JSON summarization
  - Static Lean 4 C runtime shim (`fi_pack64_rt.c`): COW `ByteArray` slice ops,
    `Array` push/mk, 128-bit `LeanMPZ` (`2^64`) arithmetic, and Kissat SAT model checker.
"""
from __future__ import annotations

import json
import math
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

sys.dont_write_bytecode = True

PERF_DIR = pathlib.Path(__file__).resolve().parent
ROOT = PERF_DIR.parents[1]
if str(PERF_DIR) not in sys.path:
    sys.path.insert(0, str(PERF_DIR))

import c0_8suite_profile as prof  # noqa: E402
import stage_c0_8suite_static as stg_c0  # noqa: E402
import stage_fi_8suite_static as stg_fi  # noqa: E402
import test_c0_8suite_kit as t_c0  # noqa: E402


BANNED_JIT_RE = re.compile(
    r"PROT_EXEC|\bmmap\b|\bmprotect\b|MAP_JIT|__builtin___clear_cache|dlopen\b|memfd_create\b|VirtualAlloc\b|emit_x64|emit_arm64"
)

SHIM_HARNESS_C = r"""
#include <lean/lean.h>
#include <assert.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#undef assert
#define assert(cond) do { if (!(cond)) { fprintf(stderr, "ASSERT FAILED %s:%d: %s\n", __FILE__, __LINE__, #cond); abort(); } } while (0)
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

/* Externs required by fi_pack64_rt.c */
lean_object *lp_LeanQbe_LeanQbe_T_FastInterp_Frame_regsZeros = NULL;
lean_object *fi_p64_decode_prog(lean_object *blob) { lean_dec_ref(blob); return lean_box(0); }
lean_object *lp_LeanQbe_LeanQbe_T_FastInterp_runPackedSafe___redArg(
    lean_object *pp, size_t pc, lean_object *hi, lean_object *mem, lean_object *stk, uint16_t rc) {
  (void)pp; (void)pc; (void)stk; (void)rc;
  lean_dec_ref(hi);
  lean_object *p = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(p, 0, lean_box(0));
  lean_ctor_set(p, 1, mem);
  return p;
}

extern lean_object *lean_nat_big_add(lean_object *, lean_object *);
extern lean_object *lean_nat_big_mul(lean_object *, lean_object *);
extern lean_object *lean_nat_pow(b_lean_obj_arg, b_lean_obj_arg);
extern lean_object *lean_big_uint64_to_nat(uint64_t);

static int dummy_fn(void) { return 0; }

/* 128-bit LeanMPZ overflow must panic rather than wrap mod 2^128 */
static void panic_mpz_add(void) {
  lean_object *x = lean_nat_pow(lean_box(2), lean_box(127));
  lean_object *y = lean_nat_big_add(x, x);
  (void)y;
}
static void panic_mpz_mul(void) {
  lean_object *x = lean_nat_pow(lean_box(2), lean_box(64));
  lean_object *y = lean_nat_big_mul(x, x);
  (void)y;
}
static void panic_mpz_pow(void) {
  lean_object *y = lean_nat_pow(lean_box(2), lean_box(128));
  (void)y;
}

static void expect_abort_shim(void (*fn)(void)) {
  fflush(NULL);
  pid_t pid = fork();
  assert(pid >= 0);
  if (pid == 0) {
    fn();
    _exit(0);
  }
  int st = 0;
  assert(waitpid(pid, &st, 0) == pid);
  assert(WIFSIGNALED(st) && WTERMSIG(st) == SIGABRT);
}

int main(void) {
  fi_runtime_init_once();

  /* Frame.regsZeros size MUST equal proved Frame.regsZeros_size = 2048 */
  assert(lp_LeanQbe_LeanQbe_T_FastInterp_Frame_regsZeros != NULL);
  assert(lean_sarray_size(lp_LeanQbe_LeanQbe_T_FastInterp_Frame_regsZeros) == 2048u);

  /* LeanClosure persistence and cold decref traverse captured objects */
  lean_object *cap1 = lean_alloc_ctor(0, 0, 8);
  lean_object *cap2 = lean_alloc_ctor(0, 0, 8);
  lean_object *cl1 = lean_alloc_closure((void *)dummy_fn, 3, 2);
  lean_closure_set(cl1, 0, cap1);
  lean_closure_set(cl1, 1, cap2);
  lean_mark_persistent(cl1);
  assert(cl1->m_rc == 0 && cap1->m_rc == 0 && cap2->m_rc == 0);

  lean_object *cap3 = lean_alloc_ctor(0, 0, 8);
  lean_inc(cap3); /* rc = 2 */
  lean_object *cl2 = lean_alloc_closure((void *)dummy_fn, 2, 1);
  lean_closure_set(cl2, 0, cap3);
  lean_dec(cl2); /* must dec cap3 rc from 2 -> 1 */
  assert(cap3->m_rc == 1);
  lean_dec(cap3);

  /* lean_inc_ref_n must saturate unsigned rc without negative signed wrap */
  lean_object *big_rc = lean_alloc_ctor(0, 0, 8);
  lean_inc_ref_n(big_rc, (size_t)-5ULL);
  assert(big_rc->m_rc == 0);
  lean_free_object(big_rc);

  /* lean_byte_array_copy_slice clamps dest_off > dest_sz to append without zero-gap */
  lean_object *src = lean_alloc_sarray(1, 3, 3);
  memcpy(lean_sarray_cptr(src), "XYZ", 3);
  lean_object *dst = lean_alloc_sarray(1, 2, 2);
  memcpy(lean_sarray_cptr(dst), "AB", 2);
  lean_object *huge_off = lean_big_uint64_to_nat(UINT64_MAX);
  lean_object *out_ba = lean_byte_array_copy_slice(src, lean_box(0), dst, huge_off, lean_box(3), 1);
  assert(lean_sarray_size(out_ba) == 5u);
  assert(memcmp(lean_sarray_cptr(out_ba), "ABXYZ", 5) == 0);
  lean_dec_ref(huge_off);
  lean_dec_ref(src);
  lean_dec_ref(out_ba);

  /* verify_kissat_sat_model overflow & out-of-range DIMACS rejection */
  {
    lean_object *kmem = lean_alloc_sarray(1, 4096, 4096);
    memset(lean_sarray_cptr(kmem), 0, 4096);
    uint8_t *mp = lean_sarray_cptr(kmem);
    uint64_t bad_mv = (uint64_t)SIZE_MAX / 2ULL + 10ULL;
    write_u64_le(mp + 2304u, bad_mv);
    write_u64_le(mp + 2368u, 2400ULL);
    const char *cnf = "1 0\n";
    assert(verify_kissat_sat_model((const uint8_t *)cnf, strlen(cnf), 0u, 0u, kmem) == 0);

    write_u64_le(mp + 2304u, 2ULL);
    write_u64_le(mp + 2368u, 2400ULL);
    mp[2400] = 1; mp[2402] = 1;
    const char *ovf_cnf = "9999999999999999999999999 0\n";
    assert(verify_kissat_sat_model((const uint8_t *)ovf_cnf, strlen(ovf_cnf), 0u, 0u, kmem) == 0);
    lean_dec_ref(kmem);
  }

  /* 128-bit LeanMPZ arithmetic overflows panic via lean_internal_panic */
  expect_abort_shim(panic_mpz_add);
  expect_abort_shim(panic_mpz_mul);
  expect_abort_shim(panic_mpz_pow);

  puts("ALL_SHIM_P0_SOUNDNESS_TESTS_PASSED");
  return 0;
}
"""


def compile_host_fi_runner(out_bin: pathlib.Path) -> pathlib.Path:
    """Compile `fi_suite_runner.c` statically for the host ISA."""
    src = PERF_DIR / "fi_suite_runner.c"
    cc = shutil.which("gcc") or shutil.which("clang")
    if not cc:
        raise unittest.SkipTest("No host gcc/clang found")
    cmd = [cc, "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", "-static"]
    if "clang" in pathlib.Path(cc).name:
        cmd += ["-rtlib=libgcc", "-unwindlib=libgcc"]
    cmd += [str(src), "-lm", "-o", str(out_bin)]
    subprocess.run(cmd, check=True, capture_output=True, text=True)
    return out_bin


class TestStageFi8SuiteKit(unittest.TestCase):
    def test_3lane_workload_specs_and_compat_manifests(self) -> None:
        specs = stg_fi.build_3lane_workload_specs(prof.SUITES_ALL)
        self.assertEqual(len(specs), 29)
        self.assertEqual({s["suite"] for s in specs}, set(prof.SUITES_ALL))

        tsv3 = stg_fi.format_3lane_workloads_tsv(specs)
        rows3 = [ln for ln in tsv3.splitlines() if ln and not ln.startswith("#")]
        self.assertEqual(len(rows3), 29)
        for ln in rows3:
            cols = ln.split("\t")
            self.assertEqual(len(cols), 7)
            self.assertTrue(cols[3].startswith("bin/") and cols[3].endswith("_c"))
            self.assertTrue(cols[4].startswith("bin/") and cols[4].endswith("_qbe"))
            self.assertTrue(cols[5].startswith("bin/") and cols[5].endswith("_fi"))

        tsv2 = stg_fi.format_2lane_compat_tsv(specs, "clang_bin", "fastinterp_bin")
        rows2 = [ln for ln in tsv2.splitlines() if ln and not ln.startswith("#")]
        self.assertEqual(len(rows2), 29)
        self.assertEqual(len(rows2[0].split("\t")), 6)

    def test_instr_codec_generation_and_vm_flags(self) -> None:
        ctors = stg_fi.parse_instr_constructors(ROOT / "LeanQbe/T/FastInterp/Instr.lean")
        self.assertGreaterEqual(len(ctors), 70)
        enc_fn, dec_fn = stg_fi.render_instr_codec_lean(ctors)
        self.assertIn("def encodeInstr", enc_fn)
        self.assertIn("def decodeInstrTag", dec_fn)
        for idx, (cname, _) in enumerate(ctors):
            self.assertIn(f"| .{cname}", enc_fn)
            self.assertIn(f"| {idx} => some (.{cname}", dec_fn)

        self.assertEqual(stg_fi.VM_ENGINE_CHOICES, ("raw",))
        self.assertEqual(stg_fi.VM_IR_CHOICES, ("rb64",))
        emit_src = stg_fi.render_stage_emit_p64_lean(
            enc_fn, dec_fn, ["Collatz"], pathlib.Path("/tmp/bc"), pathlib.Path("/tmp/meta.json"),
        )
        self.assertIn("import LeanQbe.T.FastInterp.RB64", emit_src)
        self.assertIn("LeanQbe.T.FastInterp.QbeToRB64.compileModulePar", emit_src)
        self.assertIn("LeanQbe.T.FastInterp.RB64.slotAllocPar", emit_src)
        self.assertIn("LeanQbe.T.FastInterp.RB64.optProgPar", emit_src)
        self.assertNotIn("fusePar", emit_src)
        with self.assertRaises(ValueError):
            stg_fi.render_stage_emit_p64_lean(
                enc_fn, dec_fn, ["Collatz"], pathlib.Path("/tmp/bc"),
                pathlib.Path("/tmp/meta.json"), vm_ir="fi",
            )
        self.assertEqual(stg_fi.resolve_vm_opt_mode("x86_64", "raw"), "raw")
        self.assertEqual(stg_fi.resolve_vm_opt_mode("aarch64", "raw"), "raw")
        with self.assertRaises(ValueError):
            stg_fi.resolve_vm_opt_mode("x86_64", "threaded256")
        with self.assertRaises(ValueError):
            stg_fi.resolve_vm_flags("x86_64", "auto", vm_engine="v6")

        portable_a64 = ["-march=armv8.2-a+lse", "-mtune=neoverse-v2"]
        self.assertEqual(stg_fi.resolve_vm_flags("aarch64", "auto"), portable_a64)
        a64_raw = stg_fi.resolve_vm_flags("aarch64", "auto", "neoverse-v2")
        self.assertEqual(a64_raw, portable_a64)
        x64_raw = stg_fi.resolve_vm_flags("x86_64", "auto", "neoverse-v2")
        self.assertEqual(x64_raw, [])

    def test_arm64_target_flags_portable_and_override(self) -> None:
        portable_a64 = ["-march=armv8.2-a+lse", "-mtune=neoverse-v2"]
        for mcpu in ("portable", "armv8.2-a+lse", "neoverse-v2"):
            self.assertEqual(stg_fi.resolve_arm64_target_flags("aarch64", mcpu), portable_a64)
            self.assertEqual(stg_fi.resolve_arm64_target_flags("x86_64", mcpu), [])

        self.assertEqual(stg_fi.resolve_arm64_target_flags("aarch64", "neoverse-n1"), ["-mcpu=neoverse-n1"])
        self.assertEqual(stg_fi.resolve_vm_flags("aarch64", "auto", "neoverse-n1"), ["-mcpu=neoverse-n1"])
        self.assertEqual(stg_fi.resolve_vm_flags("aarch64", "o3", ""), [])
        self.assertEqual(
            stg_fi.resolve_vm_flags("aarch64", "fi6", "neoverse-v2"),
            [*portable_a64, *stg_fi.FI6_TAILDUP_FLAGS],
        )

    def test_elf_static_verification_dual_arch(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            p_x64 = pathlib.Path(td) / "x64_static"
            p_x64.write_bytes(t_c0.make_elf64_bytes(0x3E))
            info_x64 = stg_c0.inspect_elf_static(p_x64)
            self.assertEqual(info_x64["elf_arch"], "x86_64")
            self.assertFalse(info_x64["has_pt_interp"])
            self.assertFalse(info_x64["has_pt_dynamic"])

            p_a64 = pathlib.Path(td) / "a64_static"
            p_a64.write_bytes(t_c0.make_elf64_bytes(0xB7))
            info_a64 = stg_c0.inspect_elf_static(p_a64)
            self.assertEqual(info_a64["elf_arch"], "aarch64")
            self.assertFalse(info_a64["has_pt_interp"])
            self.assertFalse(info_a64["has_pt_dynamic"])

            p_dyn = pathlib.Path(td) / "a64_dyn"
            p_dyn.write_bytes(t_c0.make_elf64_bytes(0xB7, with_pt_dynamic=True))
            p_dyn.chmod(0o755)
            with self.assertRaises(RuntimeError):
                stg_c0.verify_static_binary(p_dyn, "aarch64")

    def test_stage_dry_run_cli(self) -> None:
        hlp = subprocess.run(
            [sys.executable, "-B", str(PERF_DIR / "stage_fi_8suite_static.py"), "--help"],
            capture_output=True, text=True, check=True,
        )
        self.assertIn("unmodified leanc C", hlp.stdout)

        proc = subprocess.run(
            [sys.executable, "-B", str(PERF_DIR / "stage_fi_8suite_static.py"),
             "--arch", "both", "--dry-run"],
            capture_output=True, text=True, check=True,
        )
        doc = json.loads(proc.stdout)
        self.assertTrue(doc["pure_bytecode_only"])
        self.assertEqual(doc["vm_engine"], "raw")
        self.assertTrue(doc["unmodified_leanc_c"])
        self.assertFalse(doc["opt_pack64_c_invoked"])
        self.assertEqual(doc["vm_opt_modes"], {"x86_64": "raw", "aarch64": "raw"})
        portable_a64 = ["-march=armv8.2-a+lse", "-mtune=neoverse-v2"]
        self.assertEqual(doc["vm_flags"], {"x86_64": [], "aarch64": portable_a64})
        self.assertEqual(doc["arches"], ["x86_64", "aarch64"])
        self.assertEqual(doc["workloads_count"], 29)
        self.assertEqual(len(doc["p64_stems"]), 9)

        for mcpu_arg, exp_a64 in [
            ("neoverse-v2", portable_a64),
            ("neoverse-n1", ["-mcpu=neoverse-n1"]),
        ]:
            ov = subprocess.run(
                [sys.executable, "-B", str(PERF_DIR / "stage_fi_8suite_static.py"),
                 "--arch", "both", "--arm64-mcpu", mcpu_arg, "--dry-run"],
                capture_output=True, text=True, check=True,
            )
            ov_doc = json.loads(ov.stdout)
            self.assertEqual(ov_doc["vm_flags"], {"x86_64": [], "aarch64": exp_a64})

        # Verify importing & running `stage_fi_8suite_static` in default `raw` mode never loads `opt_pack64_c`
        iso = subprocess.run(
            [
                sys.executable, "-B", "-c",
                (
                    f"import sys; sys.path.insert(0, {str(PERF_DIR)!r}); "
                    "import stage_fi_8suite_static as s; "
                    "assert 'opt_pack64_c' not in sys.modules; "
                    "rc = s.main(['--arch', 'both', '--dry-run']); "
                    "assert rc == 0 and 'opt_pack64_c' not in sys.modules"
                ),
            ],
            capture_output=True, text=True, check=True,
        )
        self.assertEqual(iso.returncode, 0)

    def test_compile_static_fi_runner_ldflags_order(self) -> None:
        runner_src = str(stg_c0.PERF_DIR / "fi_suite_runner.c")
        with tempfile.TemporaryDirectory() as td:
            out_bin = pathlib.Path(td) / "fi_suite_runner"
            for arch, cc_bin, base_cmd, override in [
                ("x86_64", "gcc", ["gcc", "-static"], None),
                ("aarch64", "aarch64-linux-gnu-gcc", ["aarch64-linux-gnu-gcc", "-static"], None),
                ("x86_64", "clang", ["clang", "-static"], "/opt/custom-cc"),
            ]:
                seen_cmds: list[list[str]] = []

                def fake_run(cmd: list[str], **_kwargs: object) -> subprocess.CompletedProcess[str]:
                    seen_cmds.append(list(cmd))
                    return subprocess.CompletedProcess(cmd, 0, "", "")

                with mock.patch.object(stg_c0.subprocess, "run", side_effect=fake_run), \
                     mock.patch.object(stg_c0, "verify_static_binary", return_value={"ok": True}):
                    stg_fi.compile_static_fi_runner(
                        arch, cc_bin, base_cmd, out_bin, runner_cc_override=override
                    )

                self.assertGreaterEqual(len(seen_cmds), 1)
                for cmd in seen_cmds:
                    self.assertIn("-static", cmd)
                    self.assertIn(runner_src, cmd)
                    self.assertIn("-lm", cmd)
                    self.assertGreater(cmd.index("-lm"), cmd.index(runner_src))
                    self.assertGreater(cmd.index("-lm"), cmd.index("-static"))

            cc = shutil.which("gcc") or shutil.which("clang")
            if cc:
                host_arch = stg_fi.ac.normalize_arch(os.uname().machine)
                libm_c = pathlib.Path(td) / "uses_libm.c"
                libm_bin = pathlib.Path(td) / "uses_libm"
                libm_c.write_text(
                    "#include <math.h>\n"
                    "#include <stdio.h>\n"
                    "int main(void) {\n"
                    "  volatile double x = 1.0;\n"
                    "  printf(\"%.3f\\n\", sin(x));\n"
                    "  return 0;\n"
                    "}\n",
                    encoding="utf-8",
                )
                base_cmd, _ = stg_c0.probe_static_linker(cc, host_arch, pathlib.Path(td))
                info = stg_c0.compile_static_c99_bin(
                    host_arch, cc, base_cmd, libm_c, libm_bin, extra_ldflags=["-lm"]
                )
                self.assertEqual(info["elf_arch"], host_arch)
                self.assertEqual(info["dynamic_deps"], [])


class TestFiSuiteRunnerAndShim(unittest.TestCase):
    def test_fi_suite_runner_3lane_abccba_parity_and_summary(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdir = pathlib.Path(td)
            runner = compile_host_fi_runner(tdir / "fi_suite_runner")

            info = stg_c0.inspect_elf_static(runner)
            self.assertFalse(info["has_pt_interp"])
            self.assertFalse(info["has_pt_dynamic"])

            h = subprocess.run([str(runner), "--help"], capture_output=True, text=True)
            self.assertEqual(h.returncode, 0)
            self.assertIn("--lanes", h.stdout + h.stderr)

            bad = subprocess.run([str(runner), "--bad-flag"], capture_output=True, text=True)
            self.assertEqual(bad.returncode, 2)

            cc = shutil.which("gcc") or shutil.which("clang")
            assert cc is not None
            bin_dir = tdir / "bin"
            bin_dir.mkdir(parents=True, exist_ok=True)
            mock_src = tdir / "mock3.c"
            mock_src.write_text(
                r"""#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc, char **argv) {
  const char *logp = getenv("MOCK3_LOG");
  if (logp) {
    FILE *f = fopen(logp, "a");
    if (f) { fprintf(f, "%s:%s\n", LANE_NAME, argc > 1 ? argv[1] : ""); fclose(f); }
  }
  double ms = BASE_MS;
  if (argc > 1 && strcmp(argv[1], "drv_ok") == 0) {
    printf("rc=15255320560280316501 chk=0xd3b9e84500001235 ms=%.3f init_ms=0.250\n", ms);
    return 0;
  }
  if (argc > 1 && strcmp(argv[1], "kis_ok") == 0) {
    printf("cnfs/php_4_3.cnf\t20\t%.3f\t0.125\n", ms);
    return 0;
  }
  if (argc > 1 && strcmp(argv[1], "fi_mismatch") == 0) {
    if (strcmp(LANE_NAME, "fastinterp") == 0) {
      printf("rc=42 chk=0x000000000000002a ms=9.000\n");
    } else {
      printf("rc=1 chk=0x0000000000000001 ms=1.000\n");
    }
    return 0;
  }
  return 3;
}
""",
                encoding="utf-8",
            )
            for lname, bname, bms in [
                ("clang", "mock_c", "2.0"),
                ("leanqbe", "mock_qbe", "2.4"),
                ("fastinterp", "mock_fi", "30.0"),
            ]:
                subprocess.run(
                    [cc, "-O2", f'-DLANE_NAME="{lname}"', f"-DBASE_MS={bms}",
                     str(mock_src), "-o", str(bin_dir / bname)],
                    check=True,
                )

            manifest = tdir / "workloads.tsv"
            manifest.write_text(
                "#suite\tworkload\tkind\tclang_bin\tleanqbe_bin\tfastinterp_bin\targs\n"
                "UnionFind\tuf_call\tdriver\tbin/mock_c\tbin/mock_qbe\tbin/mock_fi\tdrv_ok\n"
                "Kissat\tkissat:php_4_3.cnf\tkissat\tbin/mock_c\tbin/mock_qbe\tbin/mock_fi\tkis_ok\n",
                encoding="utf-8",
            )

            ls = subprocess.run(
                [str(runner), "--manifest", str(manifest), "--suites", "kissat", "--list"],
                capture_output=True, text=True, check=True,
            )
            self.assertEqual(len(ls.stdout.strip().splitlines()), 1)

            order_log = tdir / "order3.log"
            out_jsonl = tdir / "out3.jsonl"
            env = dict(os.environ)
            env["MOCK3_LOG"] = str(order_log)
            res = subprocess.run(
                [str(runner), "--manifest", str(manifest), "--out", str(out_jsonl),
                 "--rounds", "2", "--reps", "1", "--no-pin"],
                env=env, capture_output=True, text=True, check=True,
            )
            self.assertIn("parity_failures=0", res.stderr)
            self.assertIn("geomean_fi_vs_c=15.000x", res.stderr)

            got_order = order_log.read_text(encoding="utf-8").splitlines()
            abccba_uf = [f"{ln}:drv_ok" for ln in ("clang", "leanqbe", "fastinterp", "fastinterp", "leanqbe", "clang")]
            abccba_ks = [f"{ln}:kis_ok" for ln in ("clang", "leanqbe", "fastinterp", "fastinterp", "leanqbe", "clang")]
            self.assertEqual(got_order, abccba_uf * 2 + abccba_ks * 2)

            summary = stg_fi.summarize_3lane_jsonl(out_jsonl, metric="internal")
            self.assertTrue(summary["all_parity_ok"])
            self.assertAlmostEqual(summary["overall"]["geomean_8suite_qbe_vs_clang"], 1.2, places=4)
            self.assertAlmostEqual(summary["overall"]["geomean_8suite_fi_vs_clang"], 15.0, places=4)
            self.assertAlmostEqual(summary["overall"]["geomean_8suite_fi_vs_qbe"], 12.5, places=4)

            sum_cli = subprocess.run(
                [sys.executable, "-B", str(PERF_DIR / "stage_fi_8suite_static.py"),
                 "--summarize", str(out_jsonl)],
                capture_output=True, text=True, check=True,
            )
            self.assertIn("15.000x", sum_cli.stdout)

            # Verify 2-lane filter (--lanes clang,fastinterp -> ABBA)
            order_log.unlink()
            out_2l = tdir / "out2.jsonl"
            subprocess.run(
                [str(runner), "--manifest", str(manifest), "--lanes", "clang,fastinterp",
                 "--out", str(out_2l), "--rounds", "1", "--no-pin"],
                env=env, capture_output=True, text=True, check=True,
            )
            self.assertEqual(
                order_log.read_text(encoding="utf-8").splitlines()[:4],
                ["clang:drv_ok", "fastinterp:drv_ok", "fastinterp:drv_ok", "clang:drv_ok"],
            )

            # Verify parity mismatch detection on FastInterp lane
            bad_manifest = tdir / "bad.tsv"
            bad_manifest.write_text(
                "#suite\tworkload\tkind\tclang_bin\tleanqbe_bin\tfastinterp_bin\targs\n"
                "Collatz\tcollatz_bad\tdriver\tbin/mock_c\tbin/mock_qbe\tbin/mock_fi\tfi_mismatch\n",
                encoding="utf-8",
            )
            bad_jsonl = tdir / "bad.jsonl"
            bad_run = subprocess.run(
                [str(runner), "--manifest", str(bad_manifest), "--out", str(bad_jsonl),
                 "--rounds", "1", "--no-pin"],
                capture_output=True, text=True,
            )
            self.assertEqual(bad_run.returncode, 1)
            self.assertIn("PARITY_FAIL", bad_run.stderr)

    def test_fi_pack64_rt_lean_shim_static_compile_and_invariants(self) -> None:
        tc = stg_fi.find_lean_toolchain_dir(ROOT)
        clang23 = tc / "bin/clang"
        gcc = shutil.which("gcc")
        if not clang23.is_file() or not gcc:
            raise unittest.SkipTest("Missing Lean toolchain clang23 or host gcc")

        with tempfile.TemporaryDirectory() as td:
            tdir = pathlib.Path(td)
            rt_o = tdir / "rt.o"
            harness_c = tdir / "shim_test.c"
            harness_o = tdir / "shim_test.o"
            test_bin = tdir / "shim_test_bin"

            # Compile fi_pack64_rt.c renaming `main` to `fi_rt_driver_main` so unit test owns `main`
            subprocess.run(
                [
                    str(clang23), "--target=x86_64-linux-gnu",
                    "-isystem", str(tc / "include/clang"), "-I", str(tc / "include"),
                    "-std=gnu11", "-O2", "-DNDEBUG", "-DLEAN_EXPORTING",
                    "-Dmain=fi_rt_driver_main",
                    "-Wall", "-Wextra", "-Werror", "-Wno-unknown-warning-option",
                    "-Wno-gcc-install-dir-libstdcxx", "-Wno-unused-command-line-argument",
                    "-c", str(PERF_DIR / "fi_pack64_rt.c"), "-o", str(rt_o),
                ],
                check=True,
            )

            harness_c.write_text(
                r"""#include <lean/lean.h>
#include <assert.h>
#include <stdio.h>
#include <string.h>

lean_object *lp_LeanQbe_LeanQbe_T_FastInterp_Frame_regsZeros = NULL;
LEAN_EXPORT lean_object *fi_p64_decode_prog(lean_object *b) {
  lean_dec_ref(b);
  return lean_box(0);
}
LEAN_EXPORT lean_object *lp_LeanQbe_LeanQbe_T_FastInterp_runPackedSafe___redArg(
    lean_object *pp, size_t pc, lean_object *hi, lean_object *mem,
    lean_object *stk, uint16_t ret_count) {
  (void)pp; (void)pc; (void)stk; (void)ret_count;
  lean_dec_ref(hi);
  lean_object *r = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(r, 0, lean_box(0));
  lean_ctor_set(r, 1, mem);
  return r;
}

extern lean_object *lean_byte_array_copy_slice(
    b_lean_obj_arg, b_lean_obj_arg, lean_obj_arg, b_lean_obj_arg, b_lean_obj_arg, uint8_t);
extern lean_object *l_ByteArray_extract(b_lean_obj_arg, b_lean_obj_arg, b_lean_obj_arg);
extern lean_obj_res lean_nat_pow(b_lean_obj_arg, b_lean_obj_arg);
extern lean_obj_res l_Array_append___redArg(lean_obj_arg, b_lean_obj_arg);

int main(void) {
  /* 1. ByteArray COW + aliasing self-copy */
  lean_object *ba = lean_alloc_sarray(1, 4, 4);
  memcpy(lean_sarray_cptr(ba), "abcd", 4);
  lean_inc_ref(ba);
  lean_object *ba2 = lean_byte_array_copy_slice(ba, lean_box(0), ba, lean_box(4), lean_box(4), 0);
  lean_dec_ref(ba);
  if (lean_sarray_size(ba2) != 8 || memcmp(lean_sarray_cptr(ba2), "abcdabcd", 8) != 0) return 1;

  lean_object *ex = l_ByteArray_extract(ba2, lean_box(2), lean_box(6));
  if (lean_sarray_size(ex) != 4 || memcmp(lean_sarray_cptr(ex), "cdab", 4) != 0) return 2;
  lean_dec_ref(ex);
  /* Verify repeated in-bounds self-copy with exact=0 never compounds m_capacity exponentially */
  for (int it = 0; it < 40; it++) {
    lean_inc_ref(ba2);
    lean_object *next = lean_byte_array_copy_slice(ba2, lean_box(0), ba2, lean_box(4), lean_box(4), 0);
    lean_dec_ref(ba2);
    ba2 = next;
  }
  if (lean_sarray_size(ba2) != 8 || lean_sarray_capacity(ba2) != 8 ||
      memcmp(lean_sarray_cptr(ba2), "abcdabcd", 8) != 0) return 15;
  lean_dec_ref(ba2);

  /* 2. 128-bit LeanMPZ 2^64 arithmetic */
  lean_object *p64 = lean_nat_pow(lean_box(2), lean_box(64));
  if (lean_is_scalar(p64)) return 3;
  if (!lean_nat_lt(lean_box(1000000), p64)) return 4;
  lean_dec_ref(p64);

  /* 3. Array mk + push + append + COW */
  lean_object *arr = lean_mk_array(lean_box(2), lean_box(7));
  lean_inc_ref(arr);
  lean_object *arr2 = lean_array_push(arr, lean_box(9));
  if (lean_array_size(arr) != 2 || lean_array_size(arr2) != 3) return 5;
  lean_object *arr_b = lean_mk_array(lean_box(2), lean_box(11));
  lean_inc_ref(arr);
  lean_object *arr_app = l_Array_append___redArg(arr, arr_b);
  if (lean_array_size(arr) != 2 || lean_array_size(arr_app) != 4) return 16;
  if (lean_unbox(lean_array_get_core(arr_app, 0)) != 7 ||
      lean_unbox(lean_array_get_core(arr_app, 2)) != 11 ||
      lean_unbox(lean_array_get_core(arr_app, 3)) != 11) return 17;
  lean_object *arr_empty = lean_mk_array(lean_box(0), lean_box(0));
  lean_object *arr_app_e = l_Array_append___redArg(arr_app, arr_empty);
  if (arr_app_e != arr_app || lean_array_size(arr_app_e) != 4) return 18;
  lean_inc_ref(arr_b);
  lean_object *arr_self = l_Array_append___redArg(arr_b, arr_b);
  if (lean_array_size(arr_self) != 4 ||
      lean_unbox(lean_array_get_core(arr_self, 3)) != 11) return 19;
  lean_object *arr_grow = lean_alloc_array(1, 4);
  lean_array_set_core(arr_grow, 0, lean_box(42));
  lean_object *arr_in_place = l_Array_append___redArg(arr_grow, arr_empty);
  if (arr_in_place != arr_grow) return 20;
  arr_in_place = l_Array_append___redArg(arr_in_place, arr_b);
  if (arr_in_place != arr_grow || lean_array_size(arr_in_place) != 3 ||
      lean_unbox(lean_array_get_core(arr_in_place, 0)) != 42 ||
      lean_unbox(lean_array_get_core(arr_in_place, 2)) != 11) return 21;
  lean_dec_ref(arr);
  lean_dec_ref(arr2);
  lean_dec_ref(arr_b);
  lean_dec_ref(arr_app_e);
  lean_dec_ref(arr_self);
  lean_dec_ref(arr_in_place);
  lean_dec_ref(arr_empty);

  /* 4. Cold sarray COW (`lean_sarray_ensure_exclusive` -> `lean_copy_sarray_nonlinear`) */
  lean_object *sh = lean_alloc_sarray(1, 5, 8);
  memcpy(lean_sarray_cptr(sh), "hello", 5);
  if (sh->m_cs_sz != 0u) return 6;
  lean_inc_ref(sh);
  lean_object *uniq = lean_sarray_ensure_exclusive(sh);
  if (uniq == sh || !lean_is_exclusive(uniq) || !lean_is_exclusive(sh)) return 7;
  lean_sarray_cptr(uniq)[0] = 'H';
  if (memcmp(lean_sarray_cptr(sh), "hello", 5) != 0 ||
      memcmp(lean_sarray_cptr(uniq), "Hello", 5) != 0) return 8;
  lean_dec_ref(sh);
  lean_dec_ref(uniq);

  /* 5. Small-object freelist: 16B alignment, batch refill (>64), m_cs_sz, and all 3 free paths */
  static const unsigned bins[8] = { 8u, 16u, 24u, 32u, 40u, 48u, 56u, 64u };
  for (unsigned b = 0u; b < 8u; b++) {
    unsigned sz = bins[b];
    lean_object *objs[140];
    for (unsigned k = 0u; k < 140u; k++) {
      objs[k] = lean_alloc_small_object_core(sz);
      if (((uintptr_t)objs[k] & 15u) != 0u) return 10;
      if (objs[k]->m_cs_sz != sz) return 11;
      lean_set_st_header(objs[k], 0u, 0u);
    }
    for (unsigned k = 0u; k < 140u; k++) {
      if ((k % 3u) == 0u) {
        lean_free_object(objs[k]);
      } else if ((k % 3u) == 1u) {
        lean_dec_ref_cold(objs[k]);
      } else {
        lean_free_small_object(objs[k]);
      }
    }
    /* LIFO reuse of most recently freed cell with restored m_cs_sz */
    lean_object *reused = lean_alloc_small_object_core(sz);
    if (reused != objs[139] || reused->m_cs_sz != sz) return 12;
    lean_free_object(reused);
  }

  /* 6. Nested constructor tree freed via `lean_dec_ref_cold` + oversize (>64B) fallback */
  lean_object *leaf = lean_box_uint64(0xdeadbeefcafebabeULL);
  lean_object *pair = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(pair, 0, leaf);
  lean_object *big_nat = lean_nat_pow(lean_box(2), lean_box(100));
  if (lean_is_scalar(big_nat) || ((uintptr_t)big_nat & 15u) != 0u) return 13;
  lean_ctor_set(pair, 1, big_nat);
  lean_dec_ref(pair);

  lean_object *big_ctor = lean_alloc_ctor(0, 10, 0); /* 8 + 80 = 88B > 64B */
  for (unsigned i = 0u; i < 10u; i++) lean_ctor_set(big_ctor, i, lean_box(i));
  if (big_ctor->m_cs_sz != 88u) return 14;
  lean_dec_ref(big_ctor);
  return 0;
}
""",
                encoding="utf-8",
            )
            subprocess.run(
                [
                    str(clang23), "--target=x86_64-linux-gnu",
                    "-isystem", str(tc / "include/clang"), "-I", str(tc / "include"),
                    "-std=gnu11", "-O2", "-DNDEBUG", "-DLEAN_EXPORTING",
                    "-c", str(harness_c), "-o", str(harness_o),
                ],
                check=True,
            )
            subprocess.run([gcc, "-static", str(rt_o), str(harness_o), "-o", str(test_bin)], check=True)
            stg_c0.verify_static_binary(test_bin, "x86_64")
            subprocess.run([str(test_bin)], check=True)

    def test_fi_pack64_rt_jit_le_size_and_fastinterp_zero_jit(self) -> None:
        rt_c = PERF_DIR / "fi_pack64_rt.c"
        self.assertLessEqual(rt_c.stat().st_size, 102400, "fi_pack64_rt.c exceeds 100 KiB preflight limit")
        rt_text = rt_c.read_text(encoding="utf-8")
        self.assertIn("__ORDER_LITTLE_ENDIAN__", rt_text)
        targets = [rt_c, *sorted((ROOT / "LeanQbe" / "T" / "FastInterp").rglob("*.lean"))]
        hits: list[str] = []
        for path in targets:
            text = path.read_text(encoding="utf-8")
            for lineno, line in enumerate(text.splitlines(), 1):
                m = BANNED_JIT_RE.search(line)
                if m:
                    hits.append(f"{path.relative_to(ROOT)}:{lineno}: {m.group(0)}")
        self.assertEqual(hits, [], f"Forbidden JIT token(s) found: {hits}")

    def test_fi_pack64_rt_adversarial_c_execution(self) -> None:
        try:
            tc = stg_fi.find_lean_toolchain_dir(ROOT)
        except RuntimeError:
            self.skipTest("Lean toolchain directory not available")
        clang23 = tc / "bin" / "clang"
        gcc_bin = shutil.which("gcc")
        if not clang23.is_file() or not gcc_bin:
            self.skipTest("clang23 or gcc not available")

        rt_c = PERF_DIR / "fi_pack64_rt.c"
        # fi_pack64_rt.c defines main(), so rename it via #define main fi_rt_cli_main.
        with tempfile.TemporaryDirectory() as td:
            tdir = pathlib.Path(td)
            src_c = tdir / "shim_test.c"
            obj = tdir / "shim_test.o"
            exe = tdir / "shim_test"
            src_c.write_text(
                "#define main fi_rt_cli_main\n"
                + rt_c.read_text(encoding="utf-8")
                + "\n#undef main\n"
                + SHIM_HARNESS_C,
                encoding="utf-8",
            )
            subprocess.run(
                [
                    str(clang23), "--target=x86_64-linux-gnu",
                    "-isystem", str(tc / "include/clang"),
                    "-O2", "-DNDEBUG", "-DLEAN_EXPORTING",
                    "-fsanitize=signed-integer-overflow", "-fsanitize-undefined-trap-on-error",
                    "-I", str(tc / "include"), "-c", str(src_c), "-o", str(obj),
                ],
                check=True,
            )
            subprocess.run([gcc_bin, str(obj), "-o", str(exe)], check=True)
            res = subprocess.run([str(exe)], capture_output=True, text=True)
            self.assertEqual(
                res.returncode, 0,
                f"shim_test failed rc={res.returncode}\nstdout={res.stdout}\nstderr={res.stderr}",
            )
            self.assertIn("ALL_SHIM_P0_SOUNDNESS_TESTS_PASSED", res.stdout)


if __name__ == "__main__":
    unittest.main()
