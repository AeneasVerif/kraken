#!/usr/bin/env python3
"""Unit tests for check_so_mnemonics.py."""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_so_mnemonics as csm


SAMPLE_X64_ASM = """\
.text
.globl bv_solve_bytes
fn_a:
movq $4294967296, %r10
lea 16(%rax), %rsi
.p2align 5,,12
.Lfn_a.0:
cmovne %rcx, %rdi
shlx %rcx, %rax, %rdx
call helper_fn
ret
bv_solve_bytes:
movzx %al, %eax
ret
.section .note.GNU-stack,"",@progbits
"""

SAMPLE_X64_OBJDUMP = """\
libkissat_qbe.so:	file format elf64-x86-64

Disassembly of section .text:

0000000000001980 <__do_init>:
    1980: 55                           	pushq	%rbp
    1981: c3                           	retq

0000000000001a20 <fn_a>:
    1a20: 49 ba 00 00 00 00 01 00 00 00	movabsq	$0x100000000, %r10
    1a2a: 48 8d 70 10                  	leaq	0x10(%rax), %rsi
    1a2e: 66 90                        	nop
0000000000001a30 <.Lfn_a.0>:
    1a30: 48 0f 45 f9                  	cmovneq	%rcx, %rdi
    1a34: c4 e2 f1 f7 d0               	shlxq	%rcx, %rax, %rdx
    1a39: e8 00 00 00 00               	callq	0x1a3e <helper_fn>
    1a3e: c3                           	retq
    1a3f: cc                           	int3

0000000000001a40 <bv_solve_bytes>:
    1a40: 0f b6 c0                     	movzbl	%al, %eax
    1a43: c3                           	retq

0000000000001a50 <leanqbe_alloc_work_buf>:
    1a50: 55                           	pushq	%rbp
"""


class CheckSoMnemonicsTest(unittest.TestCase):
    def test_x64_parity_ok_with_aliases_and_padding(self) -> None:
        n_fns, n_insns, n_pad = csm.check_mnemonic_parity("x64", SAMPLE_X64_ASM, SAMPLE_X64_OBJDUMP)
        self.assertEqual(n_fns, 2)
        self.assertEqual(n_insns, 8)
        self.assertEqual(n_pad, 2)

    def test_x64_rejects_width_mismatch(self) -> None:
        bad_obj = SAMPLE_X64_OBJDUMP.replace("movabsq", "movabsl")
        with self.assertRaisesRegex(ValueError, "mnemonic mismatch in 'fn_a'"):
            csm.check_mnemonic_parity("x64", SAMPLE_X64_ASM, bad_obj)

        bad_asm = SAMPLE_X64_ASM.replace("movzx %al, %eax", "addl %eax, %ebx")
        bad_obj2 = SAMPLE_X64_OBJDUMP.replace("movzbl\t%al, %eax", "addq\t%rax, %rbx")
        with self.assertRaisesRegex(ValueError, "mnemonic mismatch in 'bv_solve_bytes'"):
            csm.check_mnemonic_parity("x64", bad_asm, bad_obj2)

    def test_x64_rejects_instruction_count_mismatch(self) -> None:
        bad_obj = SAMPLE_X64_OBJDUMP.replace(
            "    1a40: 0f b6 c0                     \tmovzbl\t%al, %eax\n",
            "",
        )
        with self.assertRaisesRegex(ValueError, "instruction count mismatch in 'bv_solve_bytes'"):
            csm.check_mnemonic_parity("x64", SAMPLE_X64_ASM, bad_obj)

    def test_arm64_parity_with_aliases_and_literal_pool(self) -> None:
        asm = """\
.text
.globl bv_solve_bytes
.p2align 2
bv_solve_bytes:
orn x5, xzr, x2
subs xzr, x0, x5
b.cc .Lbv.1
.Lbv.1:
csinc w0, wzr, wzr, eq
ubfm x0, x1, #8, #15
ldr x17, =4780100766894805825
ret
.section .note.GNU-stack,"",@progbits
"""
        obj = """\
Disassembly of section .text:

0000000000000220 <$x>:
0000000000000220 <bv_solve_bytes>:
     220: aa2203e5     \tmvn\tx5, x2
     224: eb05001f     \tcmp\tx0, x5
     228: 54000043     \tb.lo\t0x230 <.Lbv.1>
000000000000022c <.Lbv.1>:
     22c: 1a9f17e0     \tcset\tw0, ne
     230: d3483c20     \tubfx\tx0, x1, #8, #8
     234: 58000091     \tldr\tx17, 0x248 <$d>
     238: d65f03c0     \tret
     23c: 00000000     \tudf\t#0x0

0000000000000240 <$d>:
     240: 31 58 45 52  \t.word\t0x52455831
"""
        n_fns, n_insns, n_pad = csm.check_mnemonic_parity("arm64", asm, obj)
        self.assertEqual(n_fns, 1)
        self.assertEqual(n_insns, 7)
        self.assertEqual(n_pad, 0)
        self.assertTrue(csm.mnemonics_match("arm64", "subs", "negs"))

    def test_arm64_rejects_udf_without_data_pool(self) -> None:
        asm = """\
.text
bv_solve_bytes:
ret
"""
        obj = """\
Disassembly of section .text:

0000000000000220 <bv_solve_bytes>:
     220: d65f03c0     \tret
     224: 00000000     \tudf\t#0x0
"""
        with self.assertRaisesRegex(ValueError, "instruction count mismatch in 'bv_solve_bytes'"):
            csm.check_mnemonic_parity("arm64", asm, obj)


if __name__ == "__main__":
    unittest.main()
