#!/usr/bin/env python3
"""Unit and end-to-end integration tests for `tools/leanqbe_run/leanqbe_run.py`."""

from __future__ import annotations

import contextlib
import io
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import unittest

_THIS_DIR = Path(__file__).resolve().parent
if str(_THIS_DIR) not in sys.path:
    sys.path.insert(0, str(_THIS_DIR))

import leanqbe_run  # noqa: E402
from qbe_frontend import FrontendError, parse_qbe_file_to_tqbe_exprs  # noqa: E402

REPO_ROOT = leanqbe_run.default_repo_root()
CLI_PATH = _THIS_DIR / "leanqbe_run.py"

ELF_MAGIC = b"\x7fELF"
EM_X86_64 = 62
EM_AARCH64 = 183


def _lake_e2e_enabled() -> bool:
    """Return True unless Lake-backed E2E tests are explicitly disabled (zero-Lake runs)."""
    if os.environ.get("RUN_LEANQBE_RUN_E2E") == "0":
        return False
    if os.environ.get("CHECK_NO_LAKE_TESTS") == "1":
        return False
    return True


def _wasm_section(sec_id: int, payload: bytes) -> bytes:
    """Encode a WebAssembly section with single-byte LEB128 length (< 128 B)."""
    assert len(payload) < 128
    return bytes([sec_id, len(payload)]) + payload


def build_core_wasm_fixture(*, caller_first: bool = False) -> bytes:
    """Build a valid 2-function WebAssembly guest (`add` and `affine`) with 1..2 pages memory.

    When `caller_first=True`, function 0 calls function 1 so source-order `checkAcyclic` is
    false while topological `wasmOrderAcyclic` succeeds (`[1, 0]`).
    """
    type_sec = _wasm_section(1, bytes([1, 0x60, 2, 0x7F, 0x7F, 1, 0x7F]))
    func_sec = _wasm_section(3, bytes([2, 0, 0]))
    mem_sec = _wasm_section(5, bytes([1, 0x01, 1, 2]))
    if not caller_first:
        exp_sec = _wasm_section(
            7,
            bytes([3, 3])
            + b"add"
            + bytes([0x00, 0, 6])
            + b"affine"
            + bytes([0x00, 1, 6])
            + b"memory"
            + bytes([0x02, 0]),
        )
        # f0 = a + b; f1 = call 0(a, b) * 10
        f0 = bytes([0, 0x20, 0, 0x20, 1, 0x6A, 0x0B])
        f1 = bytes([0, 0x20, 0, 0x20, 1, 0x10, 0, 0x41, 10, 0x6C, 0x0B])
    else:
        exp_sec = _wasm_section(
            7,
            bytes([3, 6])
            + b"affine"
            + bytes([0x00, 0, 3])
            + b"add"
            + bytes([0x00, 1, 6])
            + b"memory"
            + bytes([0x02, 0]),
        )
        # f0 = call 1(a, b) * 10; f1 = a + b
        f0 = bytes([0, 0x20, 0, 0x20, 1, 0x10, 1, 0x41, 10, 0x6C, 0x0B])
        f1 = bytes([0, 0x20, 0, 0x20, 1, 0x6A, 0x0B])
    code_sec = _wasm_section(10, bytes([2, len(f0)]) + f0 + bytes([len(f1)]) + f1)
    return b"\x00asm\x01\x00\x00\x00" + type_sec + func_sec + mem_sec + exp_sec + code_sec


def build_normalized_wasm_fixture() -> bytes:
    """Build a `.wasm` binary with a mutable `i32` global (`global.set`) requiring `Normalize`."""
    # type 0: (i32) -> (i32)
    type_sec = _wasm_section(1, bytes([1, 0x60, 1, 0x7F, 1, 0x7F]))
    func_sec = _wasm_section(3, bytes([1, 0]))
    mem_sec = _wasm_section(5, bytes([1, 0x01, 1, 2]))
    # global 0: mut i32 = 5 (0x7F, mut=0x01, i32.const 5, end)
    glob_sec = _wasm_section(6, bytes([1, 0x7F, 0x01, 0x41, 5, 0x0B]))
    exp_sec = _wasm_section(7, bytes([1, 4]) + b"bump" + bytes([0x00, 0]))
    # body: local.get 0; global.get 0; i32.add; global.set 0; global.get 0; end
    f0 = bytes([0, 0x20, 0, 0x23, 0, 0x6A, 0x24, 0, 0x23, 0, 0x0B])
    code_sec = _wasm_section(10, bytes([1, len(f0)]) + f0)
    return (
        b"\x00asm\x01\x00\x00\x00"
        + type_sec
        + func_sec
        + mem_sec
        + glob_sec
        + exp_sec
        + code_sec
    )


def build_invalid_stack_wasm_fixture() -> bytes:
    """Build a syntactically decodable `.wasm` binary that fails `validateModule` (type error)."""
    # type 0: () -> (i32), body: i32.add (underflows empty stack!)
    type_sec = _wasm_section(1, bytes([1, 0x60, 0, 1, 0x7F]))
    func_sec = _wasm_section(3, bytes([1, 0]))
    exp_sec = _wasm_section(7, bytes([1, 3]) + b"bad" + bytes([0x00, 0]))
    f0 = bytes([0, 0x6A, 0x0B])
    code_sec = _wasm_section(10, bytes([1, len(f0)]) + f0)
    return b"\x00asm\x01\x00\x00\x00" + type_sec + func_sec + exp_sec + code_sec


def run_cli_inproc(argv: list[str]) -> tuple[int, str, str]:
    """Invoke `leanqbe_run.main(argv)` in-process capturing `(rc, stdout, stderr)`."""
    out_buf = io.StringIO()
    err_buf = io.StringIO()
    rc = 0
    with contextlib.redirect_stdout(out_buf), contextlib.redirect_stderr(err_buf):
        try:
            rc = leanqbe_run.main(argv)
        except SystemExit as exc:
            rc = int(exc.code) if isinstance(exc.code, int) else 0
    return rc, out_buf.getvalue(), err_buf.getvalue()


def run_cli_subproc(argv: list[str]) -> subprocess.CompletedProcess[str]:
    """Invoke `python3 -B tools/leanqbe_run/leanqbe_run.py ...` as an OS subprocess."""
    return subprocess.run(
        [sys.executable, "-B", str(CLI_PATH), *argv],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )


def assert_elf64_machine(test: unittest.TestCase, elf_bytes: bytes, expected_machine: int) -> None:
    """Verify valid 64-bit little-endian ELF relocatable header and `e_machine`."""
    test.assertGreaterEqual(len(elf_bytes), 64)
    test.assertEqual(elf_bytes[:4], ELF_MAGIC)
    test.assertEqual(elf_bytes[4], 2, "expected ELFCLASS64")
    test.assertEqual(elf_bytes[5], 1, "expected ELFDATA2LSB")
    e_type, e_machine = struct.unpack_from("<HH", elf_bytes, 16)
    test.assertEqual(e_type, 1, "expected ET_REL relocatable object")
    test.assertEqual(e_machine, expected_machine)


class TestCliHelpAndErrors(unittest.TestCase):
    """Test `--help` outputs and clean error diagnostics across all subcommands."""

    def test_top_and_subcommand_help(self) -> None:
        top = run_cli_subproc(["--help"])
        self.assertEqual(top.returncode, 0)
        for sub in ("examples", "compile", "wasm-check", "verify-claims", "run"):
            self.assertIn(sub, top.stdout)
            res = run_cli_subproc([sub, "--help"])
            self.assertEqual(res.returncode, 0, msg=f"{sub} --help failed: {res.stderr}")
            self.assertIn("usage:", res.stdout)

    def test_no_subcommand_returns_2(self) -> None:
        rc, out, _ = run_cli_inproc([])
        self.assertEqual(rc, 2)
        self.assertIn("usage: leanqbe_run.py", out)

    def test_invalid_root_and_flags(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            rc, _, err = run_cli_inproc(["--root", tmp, "examples"])
            self.assertEqual(rc, 2)
            self.assertIn("invalid repository root", err)

        rc, _, err = run_cli_inproc(["compile", "--arch", "riscv64", "tracer"])
        self.assertEqual(rc, 2)
        self.assertIn("unsupported --arch", err)

        rc, _, err = run_cli_inproc(["compile", "--format", "macho", "tracer"])
        self.assertEqual(rc, 2)
        self.assertIn("unsupported --format", err)

        rc, _, err = run_cli_inproc(["compile", "--arch", "x64", "--format", "elf", "tracer"])
        self.assertEqual(rc, 2)
        self.assertIn("specify -o", err)

        rc, _, err = run_cli_inproc(["compile"])
        self.assertEqual(rc, 2)
        self.assertIn("missing <input>", err)

        rc, _, err = run_cli_inproc(["compile", "/nonexistent/path/prog.qbe"])
        self.assertEqual(rc, 2)
        self.assertIn("input file not found", err)

        rc, _, err = run_cli_inproc(["compile", "LeanQbe"])
        self.assertEqual(rc, 2)
        self.assertIn("broad umbrella module", err)


class TestQbeFrontendUnit(unittest.TestCase):
    """Fast unit tests for stock QBE `.qbe`/`.ssa` and `tqbe` parsing & error handling."""

    def test_stock_qbe_with_phi_and_ops(self) -> None:
        qbe_src = """
        # Loop summing 1..n using QBE phi nodes
        export function l $sum_phi(l %n) {
        @entry
            jmp @loop
        @loop
            %i =l phi @entry %n, @body %i_next
            %acc =l phi @entry 0, @body %acc_next
            %cond =w cnel %i, 0
            jnz %cond, @body, @done
        @body
            %acc_next =l add %acc, %i
            %i_next =l sub %i, 1
            jmp @loop
        @done
            ret %acc
        }
        """
        exprs = parse_qbe_file_to_tqbe_exprs(qbe_src)
        self.assertEqual(len(exprs), 1)
        self.assertTrue(exprs[0].startswith("tqbe $sum_phi("))
        self.assertIn("@blk_loop", exprs[0])

    def test_tqbe_multi_fn_parsing(self) -> None:
        src = """
        $inc(%x:l) -> l {
          %y =l add %x, 1
          ret %y
        }
        tqbe $double_inc(%x:l) -> l {
          %a =l call $inc(%x)
          %b =l add %a, %a
          ret %b
        }
        """
        exprs = parse_qbe_file_to_tqbe_exprs(src)
        self.assertEqual(len(exprs), 2)
        self.assertIn("$inc", exprs[0])
        self.assertIn("$double_inc", exprs[1])

    def test_malformed_qbe_diagnostics(self) -> None:
        bad_cases = [
            ("", "empty"),
            ("export function l $f(l %x) {\n@start\n  %y =l bogus %x\n  ret %y\n}", "opcode"),
            ("export function l $f(l %x) {\n@start\n  ret %missing\n}", "unbound temporary"),
            ("export function l $f(l %x) {\n@start\n  jmp @nowhere\n}", "undefined block"),
            ("$unclosed(%x:l) -> l {\n  ret %x\n", "unbalanced"),
        ]
        for src, expected_substr in bad_cases:
            with self.subTest(expected=expected_substr):
                with self.assertRaises(FrontendError) as ctx:
                    parse_qbe_file_to_tqbe_exprs(src)
                self.assertIn(expected_substr, str(ctx.exception))


class TestExamplesSubcommand(unittest.TestCase):
    """Tests for `leanqbe_run.py examples` listing, dry-run bounds, errors, and live smoke."""

    def test_examples_list_and_json(self) -> None:
        rc, out, err = run_cli_inproc(["examples"])
        self.assertEqual(rc, 0, msg=err)
        expected = ("wordloop", "collatz_onefile", "regex_c0", "poly_denote", "native_cec")
        for name in expected:
            self.assertIn(name, out)
            self.assertIn("[READY]", out)

        rc_j, out_j, _ = run_cli_inproc(["examples", "--list", "--json"])
        self.assertEqual(rc_j, 0)
        payload = json.loads(out_j)
        names = [e["name"] for e in payload["examples"]]
        self.assertEqual(tuple(names), expected)
        self.assertTrue(all(e["ready"] for e in payload["examples"]))

    def test_examples_dry_run_and_unknown_error(self) -> None:
        rc, out, err = run_cli_inproc(["examples", "--dry-run", "--smoke"])
        self.assertEqual(rc, 0, msg=err)
        self.assertIn("timeout 900", out)
        self.assertIn("--wfail", out)
        self.assertIn("native_cec", out)

        rc_bad, _, err_bad = run_cli_inproc(["examples", "--smoke", "does_not_exist"])
        self.assertEqual(rc_bad, 2)
        self.assertIn("unknown example(s): does_not_exist", err_bad)

    @unittest.skipUnless(
        _lake_e2e_enabled(),
        "Skipping Lake-backed live smoke under zero-Lake mode (set RUN_LEANQBE_RUN_E2E=1)",
    )
    def test_examples_live_smoke_wordloop(self) -> None:
        pre_manifest = (REPO_ROOT / "examples" / "wordloop" / "lake-manifest.json").exists()
        rc, out, err = run_cli_inproc(["examples", "--smoke", "wordloop"])
        self.assertEqual(rc, 0, msg=err)
        self.assertIn("[PASS] wordloop", out)
        post_manifest = (REPO_ROOT / "examples" / "wordloop" / "lake-manifest.json").exists()
        self.assertEqual(pre_manifest, post_manifest)


class TestVerifyClaimsSubcommand(unittest.TestCase):
    """Tests for `leanqbe_run.py verify-claims` (<1s audit & 79-module summary)."""

    def test_verify_claims_human_and_json(self) -> None:
        exp_tiers = {
            t: len(list((REPO_ROOT / "LeanQbe" / "Claims" / t).glob("*.lean")))
            for t in ("Core", "X64", "Arm64")
        }
        exp_total = sum(exp_tiers.values())
        self.assertGreaterEqual(exp_total, 70)
        rc_j, out_j, err_j = run_cli_inproc(["verify-claims", "--json"])
        self.assertEqual(rc_j, 0, msg=err_j)
        data = json.loads(out_j)
        self.assertTrue(data["ok"])
        self.assertEqual(data["total_claims_modules"], exp_total)
        self.assertEqual(data["tier_counts"], exp_tiers)
        self.assertGreater(data["manifest_claims_total"], 100)
        self.assertLess(data["elapsed_sec"], 15.0)

        rc_h, out_h, err_h = run_cli_inproc(["verify-claims", "--filter", "WasmSfi"])
        self.assertEqual(rc_h, 0, msg=err_h)
        self.assertIn(
            f"{exp_total} Claims/ modules: Core={exp_tiers['Core']}, "
            f"X64={exp_tiers['X64']}, Arm64={exp_tiers['Arm64']}",
            out_h,
        )
        self.assertIn("LeanQbe/Claims/Core/WasmSfi.lean", out_h)
        self.assertIn("LeanQbe/Claims/X64/WasmSfi.lean", out_h)
        self.assertIn("LeanQbe/Claims/Arm64/WasmSfi.lean", out_h)


@unittest.skipUnless(
    _lake_e2e_enabled(),
    "Skipping Lake-backed compile E2E under zero-Lake mode (set RUN_LEANQBE_RUN_E2E=1)",
)
class TestCompileSubcommand(unittest.TestCase):
    """End-to-end tests for `leanqbe_run.py compile` across inputs, arches, and formats."""

    def test_compile_builtins_x64_and_arm64_asm_and_elf(self) -> None:
        rc_l, out_l, _ = run_cli_inproc(["compile", "--list-builtins"])
        self.assertEqual(rc_l, 0)
        self.assertIn("tracer", out_l.splitlines())

        rc_x, asm_x, err_x = run_cli_inproc(
            ["compile", "--arch", "x64", "--format", "asm", "tracer"]
        )
        self.assertEqual(rc_x, 0, msg=err_x)
        self.assertIn(".globl tracer", asm_x)
        self.assertIn("ret", asm_x)

        rc_a, asm_a, err_a = run_cli_inproc(
            ["compile", "--arch", "arm64", "--format", "asm", "tracer"]
        )
        self.assertEqual(rc_a, 0, msg=err_a)
        self.assertIn(".globl tracer", asm_a)
        self.assertIn("add x0, x0, x1", asm_a)

        with tempfile.TemporaryDirectory() as tmp:
            x64_o = Path(tmp) / "tracer_x64.o"
            arm_o = Path(tmp) / "tracer_arm64.o"
            rc1, _, e1 = run_cli_inproc(
                ["compile", "--arch", "x64", "--format", "elf", "-o", str(x64_o), "tracer"]
            )
            self.assertEqual(rc1, 0, msg=e1)
            assert_elf64_machine(self, x64_o.read_bytes(), EM_X86_64)

            rc2, _, e2 = run_cli_inproc(
                ["compile", "--arch", "arm64", "--format", "elf", "-o", str(arm_o), "tracer"]
            )
            self.assertEqual(rc2, 0, msg=e2)
            assert_elf64_machine(self, arm_o.read_bytes(), EM_AARCH64)

    def test_compile_qbe_c0_and_lean_module(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tdir = Path(tmp)

            # 1. Stock QBE `.qbe` with phi loop -> x64 asm & arm64 ELF64
            qbe_file = tdir / "sum_phi.qbe"
            qbe_file.write_text(
                "export function l $sum_phi(l %n) {\n"
                "@entry\n"
                "  jmp @loop\n"
                "@loop\n"
                "  %i =l phi @entry %n, @body %i1\n"
                "  %s =l phi @entry 0, @body %s1\n"
                "  %c =w cnel %i, 0\n"
                "  jnz %c, @body, @exit\n"
                "@body\n"
                "  %s1 =l add %s, %i\n"
                "  %i1 =l sub %i, 1\n"
                "  jmp @loop\n"
                "@exit\n"
                "  ret %s\n"
                "}\n",
                encoding="utf-8",
            )
            qbe_o = tdir / "sum_phi_arm64.o"
            rc_q1, asm_q1, eq1 = run_cli_inproc(
                ["compile", "--arch", "x64", "--format", "asm", str(qbe_file)]
            )
            self.assertEqual(rc_q1, 0, msg=eq1)
            self.assertIn(".globl sum_phi", asm_q1)

            rc_q2, _, eq2 = run_cli_inproc(
                ["compile", "--arch", "arm64", "--format", "elf", "-o", str(qbe_o), str(qbe_file)]
            )
            self.assertEqual(rc_q2, 0, msg=eq2)
            assert_elf64_machine(self, qbe_o.read_bytes(), EM_AARCH64)

            # 2. `.c0` with `#include` header -> x64 ELF64 & arm64 asm
            hdr_file = tdir / "defs.h"
            hdr_file.write_text("typedef struct { u64 lo; u64 hi; } Pair64;\n", encoding="utf-8")
            c0_file = tdir / "mix.c0"
            c0_file.write_text(
                '#include "defs.h"\n'
                "u64 sum_pair(u64 p, u64 scale) {\n"
                "  Pair64 *s = (Pair64 *)p;\n"
                "  return (s->lo + s->hi) * scale;\n"
                "}\n",
                encoding="utf-8",
            )
            c0_o = tdir / "mix_x64.o"
            rc_c1, _, ec1 = run_cli_inproc(
                ["compile", "--arch", "x64", "--format", "elf", "-o", str(c0_o), str(c0_file)]
            )
            self.assertEqual(rc_c1, 0, msg=ec1)
            assert_elf64_machine(self, c0_o.read_bytes(), EM_X86_64)

            rc_c2, asm_c2, ec2 = run_cli_inproc(
                ["compile", "--arch", "arm64", "--format", "asm", str(c0_file)]
            )
            self.assertEqual(rc_c2, 0, msg=ec2)
            self.assertIn(".globl sum_pair", asm_c2)

            # 3. Repository `.lean-module` (`UnionFindProg` & `:ifelse`)
            rc_m, asm_m, em = run_cli_inproc([
                "compile",
                "--arch",
                "x64",
                "--format",
                "asm",
                "LeanQbe.T.Examples.UnionFindProg",
            ])
            self.assertEqual(rc_m, 0, msg=em)
            self.assertIn(".globl find", asm_m)
            self.assertIn(".globl union", asm_m)

            # 4. Standalone external `.lean` file in tempdir -> x64 asm
            ext_lean = tdir / "StandaloneDemo.lean"
            ext_lean.write_text(
                "module\n"
                "import LeanQbe.T.Notation\n"
                "open LeanQbe.T LeanQbe.T.Notation\n"
                "def tripleFn : Fn := tqbe $triple_u64(%x:l) -> l {\n"
                "  %y =l mul %x, 3\n"
                "  ret %y\n"
                "}\n",
                encoding="utf-8",
            )
            rc_el, asm_el, eel = run_cli_inproc(
                ["compile", "--arch", "x64", "--format", "asm", str(ext_lean)]
            )
            self.assertEqual(rc_el, 0, msg=eel)
            self.assertIn(".globl triple_u64", asm_el)

            # 5. Malformed `.c0` produces clean exit code 1 error
            bad_c0 = tdir / "broken.c0"
            bad_c0.write_text("u64 broken(u64 x) { return x + ; }\n", encoding="utf-8")
            rc_bc, _, err_bc = run_cli_inproc(
                ["compile", "--arch", "x64", "--format", "asm", str(bad_c0)]
            )
            self.assertEqual(rc_bc, 1)
            self.assertIn("C0", err_bc)


@unittest.skipUnless(
    _lake_e2e_enabled(),
    "Skipping Lake-backed wasm-check/run E2E under zero-Lake mode (set RUN_LEANQBE_RUN_E2E=1)",
)
class TestWasmCheckAndRunSubcommands(unittest.TestCase):
    """End-to-end tests for `leanqbe_run.py wasm-check` and `leanqbe_run.py run`."""

    def test_wasm_check_core_topo_normalize_asm_and_errors(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tdir = Path(tmp)

            # Out-of-order caller-first Wasm module: exercises topological `wasmOrderAcyclic`!
            topo_wasm = tdir / "topo.wasm"
            topo_wasm.write_bytes(build_core_wasm_fixture(caller_first=True))
            arm_s = tdir / "topo_arm64.s"

            rc, out, err = run_cli_inproc([
                "wasm-check",
                str(topo_wasm),
                "--arch",
                "arm64",
                "--emit-asm",
                str(arm_s),
                "--json",
            ])
            self.assertEqual(rc, 0, msg=err)
            rep = json.loads(out)
            self.assertTrue(rep["ok"])
            self.assertEqual(rep["pipeline"], "core")
            self.assertTrue(rep["validate_ok"])
            self.assertTrue(rep["sfi_isolated"])
            self.assertFalse(rep["direct_acyclic"])
            self.assertTrue(rep["topo_acyclic"])
            self.assertTrue(arm_s.is_file())
            asm_txt = arm_s.read_text(encoding="utf-8")
            self.assertIn(".globl add", asm_txt)
            self.assertIn(".globl affine", asm_txt)

            # Normalized Wasm module (mutable global + global.set)
            norm_wasm = tdir / "norm.wasm"
            norm_wasm.write_bytes(build_normalized_wasm_fixture())
            rc_n, out_n, err_n = run_cli_inproc(["wasm-check", str(norm_wasm)])
            self.assertEqual(rc_n, 0, msg=err_n)
            self.assertIn("Pipeline:      normalize", out_n)
            self.assertIn("SFI Isolation: PASS", out_n)

            # Error cases: bad magic & invalid stack validation failure
            bad_magic = tdir / "not_wasm.wasm"
            bad_magic.write_bytes(b"NOT_WASM_HEADER!")
            rc_bm, _, err_bm = run_cli_inproc(["wasm-check", str(bad_magic)])
            self.assertEqual(rc_bm, 1)
            self.assertIn("bad magic bytes", err_bm)

            bad_val = tdir / "bad_stack.wasm"
            bad_val.write_bytes(build_invalid_stack_wasm_fixture())
            rc_bv, _, err_bv = run_cli_inproc(["wasm-check", str(bad_val)])
            self.assertEqual(rc_bv, 1)
            self.assertIn("wasm-check failed", err_bv)

    def test_run_subcommand_on_c0_and_wasm(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tdir = Path(tmp)
            c0_file = tdir / "gcd.c0"
            c0_file.write_text(
                "u64 gcd_u64(u64 a, u64 b) {\n"
                "  while (b != 0ULL) { u64 r = a % b; a = b; b = r; }\n"
                "  return a;\n"
                "}\n",
                encoding="utf-8",
            )
            rc_c, out_c, err_c = run_cli_inproc(["run", str(c0_file), "1071", "462"])
            self.assertEqual(rc_c, 0, msg=err_c)
            self.assertEqual(out_c.strip(), "21")

            wasm_file = tdir / "guest.wasm"
            wasm_file.write_bytes(build_core_wasm_fixture(caller_first=False))
            rc_w, out_w, err_w = run_cli_inproc(
                ["run", str(wasm_file), "--fn", "affine", "3", "4", "--json"]
            )
            self.assertEqual(rc_w, 0, msg=err_w)
            res_w = json.loads(out_w)
            self.assertEqual(res_w["wasm_status"], 0)
            self.assertEqual(res_w["results"], [70])


if __name__ == "__main__":
    unittest.main()
