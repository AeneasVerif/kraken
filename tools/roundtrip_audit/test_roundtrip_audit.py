#!/usr/bin/env python3
"""Fast unit tests for `tools/roundtrip_audit/{split_asm,score_roundtrip}.py`."""

from __future__ import annotations

import os
import sys
import unittest

THIS_DIR = os.path.dirname(os.path.abspath(__file__))
if THIS_DIR not in sys.path:
    sys.path.insert(0, THIS_DIR)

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


if __name__ == "__main__":
    unittest.main()
