#!/usr/bin/env python3
"""Unit tests for CMP-1 static assembly census, layout audit, and 8-suite profiler.

Verifies `asm_census.py`, `dup_edge_blocks.py`, and `c0_8suite_profile.py` on real
x86-64 and AArch64 `llvm-objdump` / GNU `objdump` snippets and `.s` assembly.
"""
from __future__ import annotations

import contextlib
import io
import json
import pathlib
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

PERF_DIR = pathlib.Path(__file__).resolve().parent
if str(PERF_DIR) not in sys.path:
    sys.path.insert(0, str(PERF_DIR))

import asm_census as ac  # noqa: E402
import c0_8suite_profile as prof  # noqa: E402
import dup_edge_blocks as deb  # noqa: E402


REAL_X64_LLVM_OBJDUMP = """
/tmp/sample_x64.o:\tfile format elf64-x86-64

Disassembly of section .text:

0000000000000000 <demo_x64>:
       0: 41 56                        \tpushq\t%r14
       2: 53                           \tpushq\t%rbx
       3: 48 83 ec 18                  \tsubq\t$0x18, %rsp
       7: 48 89 3c 24                  \tmovq\t%rdi, (%rsp)
       b: 48 8d 47 01                  \tleaq\t0x1(%rdi), %rax
       f: 8d 0c 76                     \tleal\t(%rsi,%rsi,2), %ecx
      12: 39 f7                        \tcmpl\t%esi, %edi
      14: 0f 4f c1                     \tcmovgl\t%ecx, %eax
      17: 41 0f 94 c0                  \tsete\t%r8b
      1b: 48 8b 14 24                  \tmovq\t(%rsp), %rdx
      1f: 48 89 d7                     \tmovq\t%rdx, %rdi
      22: 0f b6 07                     \tmovzbl\t(%rdi), %eax
      25: 48 8d 15 00 00 00 00         \tleaq\t(%rip), %rdx
      2c: 66 0f 6f 05 00 00 00 00      \tmovdqa\t(%rip), %xmm0
      34: f2 0f 58 c1                  \taddsd\t%xmm1, %xmm0
      38: 48 11 d0                     \tadcq\t%rdx, %rax
      3b: 0f c8                        \tbswapl\t%eax
      3d: 31 c0                        \txorl\t%eax, %eax
      3f: 74 09                        \tje\t0x4a <demo_x64+0x4a>
      41: 66 66 66 2e 0f 1f 84 00 00 00 00 00  \tnopw\t%cs:(%rax,%rax)
      4d: eb 05                        \tjmp\t0x54 <demo_x64+0x54>
      4f: ff 24 c5 00 00 00 00         \tjmpq\t*(,%rax,8)
      56: e8 00 00 00 00               \tcallq\t0x5b <demo_x64+0x5b>
      5b: 48 83 c4 18                  \taddq\t$0x18, %rsp
      5f: 5b                           \tpopq\t%rbx
      60: 41 5e                        \tpopq\t%r14
      62: c3                           \tretq
"""

REAL_X64_GNU_WRAPPED_OBJDUMP = """
/tmp/gnu_x64.o:     file format elf64-x86-64


Disassembly of section .text:

0000000000000000 <gnu_wrap>:
   0:\t66 66 66 2e 0f 1f 84 \tdata16 data16 cs nopw 0x0(%rax,%rax,1)
   7:\t00 00 00 00 00
   c:\t48 89 7c 24 08       \tmov    %rdi,0x8(%rsp) # 1234 <sym>
  11:\t48 8d 44 24 08       \tlea    0x8(%rsp),%rax
  16:\t48 03 44 24 08       \tadd    0x8(%rsp),%rax
  1b:\tc3                   \tret
"""

REAL_A64_LLVM_OBJDUMP = """
/tmp/sample_a64.o:\tfile format elf64-littleaarch64

Disassembly of section .text:

0000000000000000 <demo_a64>:
       0: d10083ff     \tsub\tsp, sp, #0x20
       4: a9017bfd     \tstp\tx29, x30, [sp, #0x10]
       8: f90003e6     \tstr\tx6, [sp]
       c: f94003ee     \tldr\tx14, [sp]
      10: 580003f0     \tldr\tx16, 0x8c <demo_a64+0x8c>
      14: 8b1063f0     \tadd\tx16, sp, x16
      18: f9400201     \tldr\tx1, [x16]
      1c: 90000002     \tadrp\tx2, 0x0 <demo_a64>
      20: aa0603e0     \tmov\tx0, x6
      24: d2800023     \tmov\tx3, #0x1                // =1
      28: d2800004     \tmov\tx4, #0x0                // =0
      2c: 9b037c45     \tmadd\tx5, x2, x3, x30
      30: 53017c66     \tubfx\tw6, w3, #0x1, #0x1f
      34: 9a9f17e4     \tcset\tx4, eq
      38: 1a80d500     \tcsinc\tw0, w8, w0, le
      3c: fa401800     \tccmp\tx0, #0x0, #0x0, ne
      40: 8b010c03     \tadd\tx3, x0, x1, lsl #3
      44: f8617860     \tldr\tx0, [x3, x1, lsl #3]
      48: 3dc00000     \tldr\tq0, [x0]
      4c: 4ea11c00     \tmov\tv0.16b, v0.16b
      50: 1e612800     \tfadd\td0, d0, d1
      54: 29002809     \tstp\tw9, w10, [x0]
      58: a9401023     \tldp\tx3, x4, [x1]
      5c: 37000064     \ttbnz\tw4, #0x0, 0x68 <demo_a64+0x68>
      60: 14000003     \tb\t0x6c <demo_a64+0x6c>
      64: d503201f     \tnop
      68: d61f0000     \tbr\tx0
      6c: a9417bfd     \tldp\tx29, x30, [sp, #0x10]
      70: 910083ff     \tadd\tsp, sp, #0x20
      74: d65f03c0     \tret
      78: 15 7c 4a 7f  \t.word\t0x7f4a7c15
      7c: b9 79 37 9e  \t.word\t0x9e3779b9
"""

REAL_A64_LAYOUT_OBJDUMP = """
/tmp/layout_a64.o:\tfile format elf64-littleaarch64

Disassembly of section .text:

0000000000000000 <layout_test>:
       0: 7100807f     \tcmp\tw3, #0x20
       4: 540000c0     \tb.eq\t0x1c <layout_test+0x1c>
       8: d503201f     \tnop
       c: d503201f     \tnop
      10: 39400003     \tldrb\tw3, [x0]
      14: 54000140     \tb.eq\t0x3c <layout_test+0x3c>
      18: 17fffffe     \tb\t0x10 <layout_test+0x10>
      1c: aa0603e0     \tmov\tx0, x6
      20: 17fffffa     \tb\t0x8 <layout_test+0x8>
      24: 7100287f     \tcmp\tw3, #0xa
      28: 54000040     \tb.eq\t0x30 <layout_test+0x30>
      2c: 14000006     \tb\t0x44 <layout_test+0x44>
      30: d2800000     \tmov\tx0, #0x0
      34: d65f03c0     \tret
      38: 14000001     \tb\t0x3c <layout_test+0x3c>
      3c: d2800020     \tmov\tx0, #0x1
      40: d65f03c0     \tret
      44: 39400003     \tldrb\tw3, [x0]
      48: d65f03c0     \tret
"""


class TestAsmCensus(unittest.TestCase):
    def test_x64_llvm_objdump_metrics(self) -> None:
        rep = ac.parse_disassembly(REAL_X64_LLVM_OBJDUMP, arch="auto")
        self.assertEqual(rep.arch, "x86_64")
        self.assertIn("demo_x64", rep.functions)
        fc = rep.functions["demo_x64"]

        self.assertEqual(fc.text_bytes, 99)
        self.assertEqual(fc.nop_insns, 1)
        self.assertEqual(fc.nop_bytes, 12)
        self.assertEqual(fc.code_bytes, 87)
        self.assertEqual(fc.insns, 26)
        self.assertEqual(fc.push_pop, 4)
        self.assertEqual(fc.spills, 1)  # movq %rdi, (%rsp)
        self.assertEqual(fc.reloads, 1)  # movq (%rsp), %rdx (leaq not counted)
        self.assertEqual(fc.lea, 3)  # leaq + leal + leaq (%rip)
        self.assertEqual(fc.cmov, 1)
        self.assertEqual(fc.setcc, 1)
        self.assertEqual(fc.cond_ops, 2)
        self.assertEqual(fc.reg_mov, 1)  # movq %rdx, %rdi
        self.assertEqual(fc.ext_mov, 1)  # movzbl
        self.assertEqual(fc.lit_pool_loads, 2)  # leaq (%rip) + movdqa (%rip)
        self.assertEqual(fc.simd_vec, 1)  # movdqa %xmm0
        self.assertEqual(fc.fp_scalar, 1)  # addsd %xmm1, %xmm0
        self.assertEqual(fc.adc_sbb, 1)  # adcq
        self.assertEqual(fc.bit_ops, 1)  # bswapl
        self.assertEqual(fc.zero_idiom, 1)  # xorl %eax, %eax
        self.assertEqual(fc.cond_br, 1)  # je
        self.assertEqual(fc.uncond_br, 1)  # jmp 0x54
        self.assertEqual(fc.indirect_br, 1)  # jmpq *(...)
        self.assertEqual(fc.calls, 1)
        self.assertEqual(fc.rets, 1)

    def test_gnu_objdump_wrapped_continuation(self) -> None:
        rep = ac.parse_disassembly(REAL_X64_GNU_WRAPPED_OBJDUMP, arch="x86_64")
        fc = rep.functions["gnu_wrap"]
        # 12B nopw + 5B mov + 5B lea + 5B add + 1B ret = 28B
        self.assertEqual(fc.text_bytes, 28)
        self.assertEqual(fc.nop_insns, 1)
        self.assertEqual(fc.nop_bytes, 12)
        self.assertEqual(fc.insns, 4)
        self.assertEqual(fc.spills, 1)  # mov %rdi, 0x8(%rsp)
        self.assertEqual(fc.reloads, 1)  # add 0x8(%rsp), %rax (lea excluded)
        self.assertEqual(fc.lea, 1)
        self.assertEqual(fc.rets, 1)

    def test_aarch64_llvm_objdump_metrics(self) -> None:
        rep = ac.parse_disassembly(REAL_A64_LLVM_OBJDUMP, arch="auto")
        self.assertEqual(rep.arch, "aarch64")
        self.assertIn("demo_a64", rep.functions)
        fc = rep.functions["demo_a64"]

        # 30 active/nop insns (0x0..0x74 -> 30 * 4 = 120B) + 2 .word literal pool (8B) = 128B
        self.assertEqual(fc.text_bytes, 128)
        self.assertEqual(fc.lit_pool_words, 2)
        self.assertEqual(fc.lit_pool_bytes, 8)
        self.assertEqual(fc.nop_insns, 1)
        self.assertEqual(fc.nop_bytes, 4)
        self.assertEqual(fc.insns, 29)
        self.assertEqual(fc.spills, 2)  # stp x29, x30, [sp] + str x6, [sp]
        self.assertEqual(fc.reloads, 2)  # ldr x14, [sp] + ldp x29, x30, [sp]
        self.assertEqual(fc.callee_sp_ops, 2)  # x29/x30 stp & ldp at [sp]
        self.assertEqual(fc.non_callee_sp_ops, 2)  # str x6 + ldr x14
        self.assertEqual(fc.pc_lit_ldr, 1)  # ldr x16, 0x8c
        self.assertEqual(fc.adrp_adr, 1)  # adrp x2
        self.assertEqual(fc.lit_pool_loads, 2)
        self.assertEqual(fc.x16_insns, 3)  # ldr x16 + add x16 + ldr [x16]
        self.assertEqual(fc.add_x16, 1)  # add x16, sp, x16
        self.assertEqual(fc.reg_mov, 1)  # mov x0, x6
        self.assertEqual(fc.imm_mov, 2)  # mov x3, #0x1 + mov x4, #0x0
        self.assertEqual(fc.zero_idiom, 1)  # mov x4, #0x0
        self.assertEqual(fc.madd_msub, 1)
        self.assertEqual(fc.ubfx_sbfx, 1)
        self.assertEqual(fc.cinc_cset, 1)
        self.assertEqual(fc.csel_family, 1)
        self.assertEqual(fc.ccmp_ccmn, 1)
        self.assertEqual(fc.cond_ops, 3)
        self.assertEqual(fc.shifted_alu, 1)  # add x3, x0, x1, lsl #3
        self.assertEqual(fc.indexed_mem, 1)  # ldr x0, [x3, x1, lsl #3]
        self.assertEqual(fc.simd_vec, 2)  # ldr q0 + mov v0.16b
        self.assertEqual(fc.fp_scalar, 1)  # fadd d0
        self.assertEqual(fc.stp_count, 2)
        self.assertEqual(fc.ldp_count, 2)
        self.assertEqual(fc.str_mem_count, 1)
        self.assertEqual(fc.ldr_mem_count, 4)  # ldr x14, ldr x1, ldr [x3,x1], ldr q0 (pc_lit excluded!)
        self.assertEqual(fc.cond_br, 1)  # tbnz
        self.assertEqual(fc.uncond_br, 1)  # b
        self.assertEqual(fc.indirect_br, 1)  # br x0
        self.assertEqual(fc.rets, 1)
        self.assertAlmostEqual(fc.pair_slot_ratio, 8.0 / (8 + 5), places=4)

    def test_compare_and_cli_json_on_disasm_files(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            c_dump = pathlib.Path(td) / "clang.dump"
            q_dump = pathlib.Path(td) / "qbe.dump"
            out_json = pathlib.Path(td) / "out.json"
            c_dump.write_text(REAL_A64_LLVM_OBJDUMP, encoding="utf-8")
            q_dump.write_text(REAL_A64_LLVM_OBJDUMP, encoding="utf-8")
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = ac.main([
                    "--clang", str(c_dump),
                    "--leanqbe", str(q_dump),
                    "--out-json", str(out_json),
                    "--format", "md",
                ])
            self.assertEqual(rc, 0)
            self.assertIn("Clang -O3 vs LeanQbe", buf.getvalue())
            doc = json.loads(out_json.read_text(encoding="utf-8"))
            self.assertEqual(doc["arch"], "aarch64")
            self.assertEqual(doc["text_ratio"], 1.0)
            self.assertEqual(doc["common_fn_count"], 1)

    def test_dup_edge_blocks_detectors(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "layout.dump"
            p.write_text(REAL_A64_LAYOUT_OBJDUMP, encoding="utf-8")
            doc = deb.analyze_files([p], arch="aarch64")
            tot = doc["total"]
            self.assertEqual(tot["fallthrough_align_nops"], 2)  # nop, nop before 0x10 reached via fallthrough
            self.assertEqual(tot["fallthrough_align_nop_bytes"], 8)
            self.assertEqual(tot["loop_bottom_uncond_backedges"], 1)  # 0x14 b.eq 0x3c; 0x18 b 0x10
            self.assertEqual(tot["copy_trampolines"], 1)  # 0x1c mov x0, x6; b 0x8
            self.assertEqual(tot["missed_branch_inversions"], 1)  # 0x28 b.eq 0x30; 0x2c b 0x44; 0x30: ...
            self.assertEqual(tot["fallthrough_jumps"], 1)  # 0x38: b 0x3c
            self.assertGreaterEqual(tot["cold_inline_blocks"], 1)  # 0x30/0x3c ret const before 0x44

    def test_dup_edge_blocks_asm_s_input(self) -> None:
        asm = """.text
.globl f_asm
f_asm:
  cmpq %rdi, %rsi
  je .Lf_asm.tramp
  jmp .Lf_asm.body
.Lf_asm.tramp:
  jmp .Lf_asm.ret0
.Lf_asm.body:
  movq %rdi, %rax
  addq $1, %rax
  cmpq $0, %rax
  je .Lf_asm.d1
  jmp .Lf_asm.d2
.Lf_asm.d1:
  movq $7, %rax
  ret
.Lf_asm.d2:
  movq $7, %rax
  ret
.Lf_asm.ret0:
  movq $0, %rax
  ret
"""
        with tempfile.TemporaryDirectory() as td:
            sp = pathlib.Path(td) / "t.s"
            sp.write_text(asm, encoding="utf-8")
            doc = deb.analyze_files([sp], arch="x86_64")
            tot = doc["total"]
            self.assertEqual(tot["jump_trampolines"], 1)
            self.assertGreaterEqual(tot["jump_chains"], 1)
            self.assertEqual(tot["missed_branch_inversions"], 2)
            self.assertEqual(tot["dup_ret_epilogues"], 1)
            self.assertGreaterEqual(tot["dup_block_instances"], 1)

    def test_profile_helpers(self) -> None:
        self.assertEqual(prof.parse_suites("all"), prof.SUITES_ALL)
        self.assertEqual(prof.parse_suites("bv,cec,uf"), ["Bitblast", "Cec", "UnionFind"])
        self.assertEqual(prof.parse_arches("both"), ["x86_64", "aarch64"])
        self.assertAlmostEqual(prof.geomean([1.0, 4.0]), 2.0, places=6)


if __name__ == "__main__":
    unittest.main()
