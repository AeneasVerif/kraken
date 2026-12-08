#!/usr/bin/env python3
"""Fast unit tests for `tools/roundtrip_audit/{split_asm,score_roundtrip}.py`."""

from __future__ import annotations

import os
import sys
import unittest

THIS_DIR = os.path.dirname(os.path.abspath(__file__))
if THIS_DIR not in sys.path:
    sys.path.insert(0, THIS_DIR)

from audit import (  # noqa: E402
    SUITES_8,
    SUITES_NEW,
    SUITES_ORACLE1,
    SUITES_ORACLE2,
    _attribute_unparsed_mnemonics,
    classify_gap_reason,
    render_markdown_scoreboard,
    summarize_gap_census,
    summarize_mnemonic_coverage,
    summarize_oracle1_suites,
)
from score_roundtrip import classify_loss_blame, detect_arch  # noqa: E402
from split_asm import convert_nasm_line_to_att, split_asm_text  # noqa: E402


class SplitAndBlameTests(unittest.TestCase):
    def test_detect_arch(self) -> None:
        self.assertEqual(detect_arch("addq %rdi, %rax\nretq\n"), "x86_64")
        self.assertEqual(detect_arch("ldp x2, x3, [x1]\nadds x0, x2, x3\nret\n"), "aarch64")

    def test_nasm_to_att_conversions(self) -> None:
        self.assertEqual(
            convert_nasm_line_to_att("imul rax, [ rdx + 0x10 ], 0xa", False),
            "imulq $10, 16(%rdx), %rax",
        )
        self.assertEqual(
            convert_nasm_line_to_att("mulx rcx, r11, [ rsi + 0x10 ]", False),
            "mulxq 16(%rsi), %r11, %rcx",
        )
        self.assertEqual(
            convert_nasm_line_to_att("shrd rdx, rbp, 44", False),
            "shrdq $44, %rbp, %rdx",
        )
        self.assertEqual(
            convert_nasm_line_to_att("lea r12, [rdx + 4 * rdx]", False),
            "leaq (%rdx, %rdx, 4), %r12",
        )
        self.assertEqual(
            convert_nasm_line_to_att("bzhi r8, r11, rbx", False),
            "bzhi %rbx, %r11, %r8",
        )
        self.assertEqual(
            convert_nasm_line_to_att("bzhi r8, r11, rbx", True),
            "__LQBE_EXT_BZHI__ r8 r11 rbx",
        )
        self.assertEqual(
            convert_nasm_line_to_att("clc", True),
            "__LQBE_EXT_CLC__",
        )

    def test_split_multi_fn_att_and_arm64(self) -> None:
        att = (
            ".text\n"
            ".globl f1\n"
            "f1:\n"
            "  leaq (%rdi,%rsi), %rax\n"
            "  retq\n"
            ".size f1, .-f1\n"
            ".globl f2\n"
            "f2:\n"
            "  testq %rdi, %rdi\n"
            "  je .L0\n"
            "  incq %rdi\n"
            ".L0:\n"
            "  movq %rdi, %rax\n"
            "  retq\n"
            ".rodata\n"
            ".quad 1234\n"
        )
        fns = split_asm_text(att, arch="x86_64")
        self.assertEqual([f.name for f in fns], ["f1", "f2"])
        self.assertEqual(fns[0].insn_lines, 2)
        self.assertEqual(fns[1].insn_lines, 5)
        self.assertIn(".L0:", fns[1].raw_asm)

        arm = (
            ".text\n"
            ".globl g1\n"
            "g1:\n"
            "  adds x0, x0, x1 // comment\n"
            "  ret\n"
        )
        afns = split_asm_text(arm, arch="aarch64")
        self.assertEqual(len(afns), 1)
        self.assertEqual(afns[0].name, "g1")
        self.assertEqual(afns[0].insn_lines, 2)

    def test_blame_tagger(self) -> None:
        fake_cmp = {
            "before": {
                "arch": "x86_64",
                "static": {
                    "active_insns": 100,
                    "stack_mem_ops": 10,
                    "stack_alu_folded_ops": 4,
                    "push_pop_ops": 0,
                    "crypto_ops": {
                        "mulx": 10, "adcx": 8, "adox": 8, "adc_sbb": 1, "shrd_shld": 3,
                    },
                    "mnemonic_histogram": {"mulx": 10, "movabs": 0, "sub": 0},
                },
            },
            "after": {
                "arch": "x86_64",
                "static": {
                    "active_insns": 250,
                    "stack_mem_ops": 40,
                    "stack_alu_folded_ops": 0,
                    "push_pop_ops": 6,
                    "crypto_ops": {
                        "mulx": 0, "adcx": 6, "adox": 6, "adc_sbb": 4, "shrd_shld": 3,
                    },
                    "mnemonic_histogram": {"mul": 10, "movabs": 4, "sub": 1},
                },
            },
            "deltas": {
                "active_insns_delta": 150,
                "stack_mem_ops_delta": 30,
                "branches_delta": 0,
                "mov_reg_reg_delta": 50,
            },
            "mca_deltas": {},
        }
        tags = classify_loss_blame(fake_cmp, peak_live_regs=15)
        self.assertIn("L3-X1/X2-MulxExpansion", tags)
        self.assertIn("L3-X4-Shrd4Insn", tags)
        self.assertIn("L3-X6-MemFoldMissing", tags)
        self.assertIn("L2-Scratch13vs15", tags)


class AuditExpandTests(unittest.TestCase):
    @staticmethod
    def _mk_o1_row(
        arch: str,
        suite: str,
        fn: str,
        *,
        insns_b: int = 20,
        insns_a: int = 20,
        mnems: dict[str, int] | None = None,
        multi_ret: bool = False,
        sub64: bool = False,
    ) -> dict[str, object]:
        mhist = mnems or ({"mov": 5, "ret": 1} if arch == "x86_64" else {"mov": 4, "ret": 1})
        cpu = "znver5" if arch == "x86_64" else "neoverse-v2"
        cmp_obj = {
            "before": {
                "arch": arch,
                "text_bytes": insns_b * 4,
                "static": {"active_insns": insns_b, "stack_mem_ops": 0, "crypto_ops": {"mulx": 0, "adcx": 0, "adox": 0}, "mnemonic_histogram": mhist},
            },
            "after": {
                "arch": arch,
                "text_bytes": insns_a * 4,
                "static": {"active_insns": insns_a, "stack_mem_ops": 0, "crypto_ops": {"mulx": 0, "adcx": 0, "adox": 0}, "mnemonic_histogram": mhist},
            },
            "deltas": {
                "active_insns_delta": insns_a - insns_b,
                "active_insns_ratio": insns_a / max(1, insns_b),
                "text_bytes_delta": (insns_a - insns_b) * 4,
                "text_bytes_ratio": insns_a / max(1, insns_b),
                "stack_mem_ops_delta": 0,
            },
            "mca_deltas": {cpu: {"iter100_cycles_before": 100, "iter100_cycles_after": 100, "iter100_cycles_ratio": 1.0}},
        }
        return {
            "suite": suite,
            "fn": fn,
            "arch": arch,
            "raw_kraken_parsed": True,
            "lifted": True,
            "wf_ok": True,
            "no_hlt_ok": True,
            "elf_ok": True,
            "multi_ret_truncated": multi_ret,
            "has_sub64_ty": sub64,
            "error": "",
            "detail": {"blocks": 1, "peak_live_regs": 4, "stack_promoted": 0},
            "cmp_o2": cmp_obj,
            "cmp_o0": cmp_obj,
            "blame_o2": ["ZeroRegret"],
            "blame_o0": ["ZeroRegret"],
        }

    def test_suite_lists_and_gap_classifier(self) -> None:
        self.assertEqual(SUITES_NEW, ["Ed25519", "X25519", "P256Ecc", "Sha512", "Codecs", "Hare"])
        self.assertEqual(SUITES_ORACLE2, [*SUITES_8, *SUITES_NEW])
        self.assertIn("Codecs", SUITES_ORACLE1)
        self.assertEqual(classify_gap_reason(""), "ok")
        self.assertEqual(classify_gap_reason("lift: unsupported opcode: call"), "call_bl")
        self.assertEqual(classify_gap_reason("lift: unsupported opcode: bl"), "call_bl")
        self.assertEqual(classify_gap_reason("lift: unknown x86-64 branch target label 'hare_abort'"), "hare_abort")
        self.assertEqual(classify_gap_reason("lift: unknown AArch64 branch target label 'hare_abort'"), "hare_abort")
        self.assertEqual(classify_gap_reason("parse_depth_limit: Kraken.Parser.parse maxRecDepth"), "parse_depth_limit")

    def test_unparsed_attribution_expanded_constructs(self) -> None:
        x64_fns = split_asm_text(".text\nf:\n  ud2\n", arch="x86_64")
        self.assertIn("ud2", _attribute_unparsed_mnemonics(x64_fns[0]))
        arm_fns = split_asm_text(".text\ng:\n  cset w0, eq\n  ret\n", arch="aarch64")
        self.assertIn("alias:cset", _attribute_unparsed_mnemonics(arm_fns[0]))

    def test_suite_census_coverage_and_scoreboard_render(self) -> None:
        o1 = {
            "x86_64": [
                self._mk_o1_row("x86_64", "Litmus", "inc"),
                self._mk_o1_row("x86_64", "Ed25519", "fe_reduce5", mnems={"mulxq": 2, "adcq": 3, "ret": 1}, multi_ret=True),
                self._mk_o1_row("x86_64", "P256Ecc", "p256_mul", mnems={"mulxq": 10, "adcxq": 4, "adoxq": 4, "ret": 1}),
                self._mk_o1_row("x86_64", "Sha512", "sha512_compress_w", mnems={"bswap": 2, "rorx": 6, "ret": 1}),
                self._mk_o1_row("x86_64", "Codecs", "crc32c_bit_byte", mnems={"xorl": 3, "shrl": 1, "ret": 1}, sub64=True),
                self._mk_o1_row("x86_64", "Hare", "hare_count", mnems={"cmpq": 1, "ret": 1}),
            ],
            "aarch64": [
                self._mk_o1_row("aarch64", "Litmus", "inc"),
                self._mk_o1_row("aarch64", "Ed25519", "fe_reduce5", mnems={"umulh": 2, "adds": 2, "ret": 1}, multi_ret=True),
                self._mk_o1_row("aarch64", "P256Ecc", "p256_mul", mnems={"umulh": 8, "adcs": 4, "ret": 1}),
                self._mk_o1_row("aarch64", "Sha512", "sha512_compress_w", mnems={"rev": 2, "ror": 6, "ret": 1}),
                self._mk_o1_row("aarch64", "Codecs", "crc32c_bit_byte", mnems={"eor": 3, "lsr": 1, "ret": 1}, sub64=True),
                self._mk_o1_row("aarch64", "Hare", "hare_count", mnems={"cmp": 1, "ret": 1}),
            ],
        }
        census = {
            "x86_64": [
                {"suite": "Ed25519", "fn": "ed25519_scalarmult", "lifted": False, "error": "parse_depth_limit: Kraken.Parser.parse maxRecDepth"},
                {"suite": "Hare", "fn": "slice_get_at_len", "lifted": False, "error": "lift: unknown x86-64 branch target label 'hare_abort'"},
                {"suite": "HareRaw", "fn": "caller", "lifted": False, "error": "lift: unsupported opcode: call"},
            ],
            "aarch64": [
                {"suite": "Ed25519", "fn": "ed25519_scalarmult", "lifted": False, "error": "parse_depth_limit: Kraken.Parser.parse maxRecDepth"},
                {"suite": "Hare", "fn": "slice_get_at_len", "lifted": False, "error": "lift: unknown AArch64 branch target label 'hare_abort'"},
                {"suite": "HareRaw", "fn": "caller", "lifted": False, "error": "lift: unsupported opcode: bl"},
            ],
        }
        o2 = {
            "x86_64": {"rows": [dict(self._mk_o1_row("x86_64", "Codecs", "crc32c_bit_byte"), compiled=True)], "unparsed_reasons": {}, "unlifted_reasons": {}},
            "aarch64": {"rows": [dict(self._mk_o1_row("aarch64", "Codecs", "crc32c_bit_byte"), compiled=True)], "unparsed_reasons": {}, "unlifted_reasons": {}},
        }
        o3 = [{
            "fn": "fiat_p256_mul",
            "diff_10k_ok": True,
            "detail": {"peak_live_regs": 15, "stack_promoted": 8},
            "cmp_o2": {
                "before": {"text_bytes": 1000, "static": {"active_insns": 200, "stack_mem_ops": 10, "crypto_ops": {"mulx": 10, "adcx": 5, "adox": 5}}},
                "after": {"text_bytes": 1000, "static": {"active_insns": 200, "stack_mem_ops": 10, "crypto_ops": {"mulx": 10, "adcx": 5, "adox": 5}}},
                "deltas": {"active_insns_ratio": 1.0, "text_bytes_ratio": 1.0},
                "mca_deltas": {"znver5": {"iter100_cycles_before": 1000, "iter100_cycles_after": 1000, "iter100_cycles_ratio": 1.0}},
            },
            "cmp_o0": {
                "after": {"static": {"active_insns": 210, "stack_mem_ops": 12}},
                "deltas": {"active_insns_ratio": 1.05},
                "mca_deltas": {"znver5": {"iter100_cycles_before": 1000, "iter100_cycles_after": 1050, "iter100_cycles_ratio": 1.05}},
            },
            "blame_o2": ["ZeroRegret"],
        }]
        s1 = summarize_oracle1_suites(o1["x86_64"])
        self.assertEqual([x["suite"] for x in s1], ["Litmus", "Ed25519", "P256Ecc", "Sha512", "Codecs", "Hare"])
        self.assertTrue(all(x["pass_rate_pct"] == 100.0 for x in s1))
        g = summarize_gap_census(o1["x86_64"], census["x86_64"])
        by_s = {x["suite"]: x for x in g}
        self.assertEqual(by_s["Ed25519"]["parse_depth_limit"], 1)
        self.assertEqual(by_s["Hare"]["hare_abort"], 1)
        self.assertEqual(by_s["HareRaw"]["call_bl"], 1)
        cov = summarize_mnemonic_coverage(o1, o2)
        self.assertIn("bswap", cov["x86_64"]["o1_new_mnemonics_list"])
        self.assertIn("umulh", cov["aarch64"]["o1_new_mnemonics_list"])
        md = render_markdown_scoreboard({"oracle1": o1, "oracle2": o2, "oracle3": o3, "gap_census": census, "coverage": cov})
        self.assertIn("1.0 Per-Suite Oracle 1 Pass-Rate", md)
        self.assertIn("4. Expanded Corpora Gap Census & Instruction Coverage", md)
        self.assertIn("hare_abort", md)


if __name__ == "__main__":
    unittest.main()
