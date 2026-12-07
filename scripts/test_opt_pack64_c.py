#!/usr/bin/env python3
"""Unit tests for scripts/opt_pack64_c.py."""

from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import opt_pack64_c as opc  # noqa: E402


def _make_synthetic_pack64_c(
    opcodes: list[int],
    *,
    with_shared_jp: bool = False,
    with_cse_reuse: bool = False,
) -> str:
    """Build a synthetic Lean-like `runPackedLoop___redArg` with an `if`-ladder."""
    header = [
        "/* synthetic Lean C */",
        "LEAN_EXPORT lean_object* lp_LeanQbe_LeanQbe_T_FastInterp_runPackedLoop___redArg("
        "lean_object* v_env, lean_object* v_w, size_t v_pc, lean_object* v_hi, "
        "lean_object* v_mem, lean_object* v_bank);",
        "LEAN_EXPORT lean_object* lp_LeanQbe_LeanQbe_T_FastInterp_runPackedLoop___redArg("
        "lean_object* v_env, lean_object* v_w, size_t v_pc, lean_object* v_hi, "
        "lean_object* v_mem, lean_object* v_bank){",
        "_start:",
        "{",
        "uint8_t v_op; uint8_t v_k0; uint8_t v_eq0; uint64_t v_val; uint16_t v_dst;",
        "v_op = lean_byte_array_uget(v_w, v_pc << 3);",
    ]

    # Build nested if-else ladder inside-out.
    inner = "goto _start;"
    for idx in range(len(opcodes) - 1, -1, -1):
        op = opcodes[idx]
        kvar = f"v_k{idx}"
        eqvar = f"v_eq{idx}"
        if with_cse_reuse and idx >= 2 and op == opcodes[-1]:
            prev_eq = f"v_eq{idx - 1}"
            arm = (
                f"uint8_t tmp = {eqvar} + {prev_eq};\n"
                f"v_pc = v_pc + (size_t)tmp;\n"
                f"goto _start;"
            )
        elif with_shared_jp and op < 5:
            arm = f"v_dst = {op}; v_val = {op + 10}ULL; goto v___jp_999_;"
        else:
            arm = f"v_pc = v_pc + {op + 1}; goto _start;"

        decl = "" if idx == 0 else f"uint8_t {kvar}; uint8_t {eqvar};\n"
        inner = (
            f"{decl}"
            f"{kvar} = {op};\n"
            f"{eqvar} = lean_uint8_dec_eq(v_op, {kvar});\n"
            f"if ({eqvar} == 0)\n"
            f"{{\n{inner}\n}}\n"
            f"else\n"
            f"{{\n{arm}\n}}"
        )

    tail = []
    if with_shared_jp:
        tail.append("v___jp_999_:\n{\nv_pc = v_pc + 1;\ngoto _start;\n}")
    tail.append("}\n}")
    tail.append(
        "LEAN_EXPORT lean_object* lp_LeanQbe_LeanQbe_T_FastInterp_runPackedLoop___redArg___boxed("
        "lean_object* a){ return a; }"
    )
    return "\n".join(header + [inner] + tail) + "\n"


class OptPack64CTests(unittest.TestCase):
    def test_transform_256_arms_with_macros_and_cse_reuse(self) -> None:
        opcodes = list(range(41)) + [255] + list(range(41, 127)) + [128, 129]
        src = _make_synthetic_pack64_c(opcodes, with_cse_reuse=True)
        out, stats = opc.transform_pack64_c(src)
        self.assertEqual(stats.func_name, "lp_LeanQbe_LeanQbe_T_FastInterp_runPackedLoop___redArg")
        self.assertEqual(stats.op_var, "v_op")
        self.assertEqual(stats.num_arms, 130)
        self.assertEqual(stats.table_size, 256)
        self.assertTrue(stats.has_cold_255)
        self.assertEqual(stats.inlined_jps, 0)
        self.assertIn(opc.OPT_MARKER_THREADED_256, out)
        self.assertIn("_p64_jt[256]", out)
        self.assertIn("_P64_DISPATCH();", out)
        self.assertNotIn("goto _start;", out)
        self.assertNotIn("v_op & 127U", out)
        self.assertNotIn("lean_uint8_dec_eq(v_op", out)
        for k in opcodes:
            self.assertIn(f"_P64_CASE({k})", out)
        # Re-materialized CSE constants for the last rung (idx=129 -> eqvar=1, prev_eq=0).
        self.assertIn("const uint8_t v_eq129 = 1;", out)
        self.assertIn("const uint8_t v_eq128 = 0;", out)

    def test_transform_switch256_mode(self) -> None:
        opcodes = list(range(41)) + [255] + list(range(41, 127)) + [128, 129]
        src = _make_synthetic_pack64_c(opcodes, with_cse_reuse=True)
        out, stats = opc.transform_pack64_c(src, mode="switch256")
        self.assertEqual(stats.num_arms, 130)
        self.assertEqual(stats.table_size, 256)
        self.assertTrue(stats.has_cold_255)
        self.assertIn(opc.OPT_MARKER_256, out)
        self.assertIn("switch ((uint8_t)(v_op)) {", out)
        for k in range(256):
            self.assertIn(f"case {k}:", out)

    def test_transform_128_mode_with_cold_255_and_cse_reuse(self) -> None:
        opcodes = list(range(41)) + [255] + list(range(41, 127))
        src = _make_synthetic_pack64_c(opcodes, with_cse_reuse=True)
        out, stats = opc.transform_pack64_c(src, mode="128")
        self.assertEqual(stats.func_name, "lp_LeanQbe_LeanQbe_T_FastInterp_runPackedLoop___redArg")
        self.assertEqual(stats.op_var, "v_op")
        self.assertEqual(stats.num_arms, 128)
        self.assertEqual(stats.table_size, 128)
        self.assertTrue(stats.has_cold_255)
        self.assertEqual(stats.inlined_jps, 0)
        self.assertIn(opc.OPT_MARKER_128, out)
        self.assertIn("switch ((uint8_t)(v_op & 127U)) {", out)
        self.assertNotIn("lean_uint8_dec_eq(v_op", out)
        for k in range(128):
            self.assertIn(f"case {k}:", out)
        # Re-materialized CSE constants for the last rung (idx=127 -> eqvar=1, prev_eq=0).
        self.assertIn("const uint8_t v_eq127 = 1;", out)
        self.assertIn("const uint8_t v_eq126 = 0;", out)

    def test_inlines_shared_tail_join_point(self) -> None:
        opcodes = list(range(70)) + [255]
        src = _make_synthetic_pack64_c(opcodes, with_shared_jp=True)
        out, stats = opc.transform_pack64_c(src, min_arms=64)
        self.assertEqual(stats.inlined_jps, 1)
        self.assertNotIn("goto v___jp_999_;", out)

    def test_rejects_missing_function(self) -> None:
        with self.assertRaisesRegex(ValueError, "could not find"):
            opc.transform_pack64_c("int main(void) { return 0; }\n")

    def test_rejects_too_few_arms(self) -> None:
        src = _make_synthetic_pack64_c(list(range(10)))
        with self.assertRaisesRegex(ValueError, "only 10 arms"):
            opc.transform_pack64_c(src, min_arms=64)

    def test_rejects_duplicate_opcode(self) -> None:
        src = _make_synthetic_pack64_c(list(range(65)) + [5])
        with self.assertRaisesRegex(ValueError, "duplicate opcode 5"):
            opc.transform_pack64_c(src, min_arms=64)

    def test_rejects_both_127_and_255_in_128_mode(self) -> None:
        src = _make_synthetic_pack64_c(list(range(128)) + [255])
        with self.assertRaisesRegex(ValueError, "both opcode 127 and cold escape 255"):
            opc.transform_pack64_c(src, min_arms=64, mode="128")

    def test_rejects_high_opcode_in_128_254_in_128_mode(self) -> None:
        src = _make_synthetic_pack64_c(list(range(65)) + [200])
        with self.assertRaisesRegex(ValueError, "out of 128-way range"):
            opc.transform_pack64_c(src, min_arms=64, mode="128")

    def test_rejects_out_of_u8_range_in_256_mode(self) -> None:
        src = _make_synthetic_pack64_c(list(range(65)) + [256])
        with self.assertRaisesRegex(ValueError, "out of 256-way uint8 range"):
            opc.transform_pack64_c(src, min_arms=64, mode="256")

    def test_rejects_already_transformed_by_default(self) -> None:
        src = _make_synthetic_pack64_c(list(range(64)) + [255])
        out, _ = opc.transform_pack64_c(src, min_arms=64)
        with self.assertRaisesRegex(ValueError, "already contains"):
            opc.transform_pack64_c(out, min_arms=64)
        out2, stats2 = opc.transform_pack64_c(out, min_arms=64, allow_already_transformed=True)
        self.assertEqual(out2, out)
        self.assertEqual(stats2.func_name, "already_transformed")

    def test_cli_output_and_in_place_atomic(self) -> None:
        src = _make_synthetic_pack64_c(list(range(64)) + [255])
        with tempfile.TemporaryDirectory() as td:
            in_p = Path(td) / "Pack64VM.c"
            out_p = Path(td) / "Pack64VM.opt.c"
            in_p.write_text(src, encoding="utf-8")
            self.assertEqual(opc.run_cli([str(in_p), "-o", str(out_p)]), 0)
            self.assertIn(opc.OPT_MARKER, out_p.read_text(encoding="utf-8"))
            self.assertEqual(opc.run_cli(["--check", str(in_p)]), 0)
            old_inode = in_p.stat().st_ino
            # Hard link simulating Lake cache file: --in-place must NOT mutate old inode!
            link_p = Path(td) / "cache_copy.c"
            link_p.hardlink_to(in_p)
            self.assertEqual(opc.run_cli(["--in-place", str(in_p)]), 0)
            self.assertNotEqual(in_p.stat().st_ino, old_inode)
            self.assertNotIn(opc.OPT_MARKER, link_p.read_text(encoding="utf-8"))
            self.assertIn(opc.OPT_MARKER, in_p.read_text(encoding="utf-8"))

    def test_live_pack64_c_if_present(self) -> None:
        root = Path(__file__).resolve().parent.parent
        c_path = root / ".lake/build/ir/LeanQbe/T/FastInterp/Pack64VM.c"
        if not c_path.is_file():
            self.skipTest("Pack64VM.c not built yet")
        out, stats = opc.transform_pack64_c(c_path.read_text(encoding="utf-8"))
        self.assertGreaterEqual(stats.num_arms, 128)
        self.assertEqual(stats.table_size, 256)
        self.assertTrue(stats.has_cold_255)
        self.assertIn("_p64_jt[256]", out)
        self.assertIn("_P64_DISPATCH();", out)


if __name__ == "__main__":
    unittest.main()
