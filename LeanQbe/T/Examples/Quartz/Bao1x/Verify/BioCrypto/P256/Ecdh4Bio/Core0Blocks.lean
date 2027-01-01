/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.StepBlockSound

/-!
# Core 0 Straight-Line `MiniOp4` Blocks & Kernel Decode Certs (`Ecdh4Bio.Core0Blocks`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

@[expose] public section

/-! ### `c0` `st1` blocks (45 SL, 47 ctrl) -/
def c0B_0000 : List (Nat × MiniOp4 × Nat) :=
  [(0x0000, .imm .lui .sp .x0 1, 4),
   (0x0004, .imm .addi .sp .sp (-544), 4)]
def c0B_000a : List (Nat × MiniOp4 × Nat) :=
  [(0x000a, .sw .a0 .sp 4, 2),
   (0x000c, .sw .x0 .sp 0, 2),
   (0x000e, .imm .addi .a0 .sp 288, 2)]
def c0B_0012 : List (Nat × MiniOp4 × Nat) := [(0x0012, .imm .addi .a0 .sp 384, 2)]
def c0B_0016 : List (Nat × MiniOp4 × Nat) := [(0x0016, .imm .addi .a0 .sp 416, 2)]
noncomputable def c0B_001a : List (Nat × MiniOp4 × Nat) :=
  [(0x001a, .imm .addi .a3 .x0 1, 2),
   (0x001c, .evSet .a3, 2),
   (0x001e, .imm .addi .a0 .sp 416, 2)]
noncomputable def c0B_0022 : List (Nat × MiniOp4 × Nat) :=
  [(0x0022, .imm .addi .a0 .sp 32, 2),
   (0x0024, .imm .addi .a1 .sp 384, 2),
   (0x0026, .imm .auipc .a2 .x0 1, 4),
   (0x002a, .imm .addi .a2 .a2 (-726), 4)]
noncomputable def c0B_0034 : List (Nat × MiniOp4 × Nat) :=
  [(0x0034, .imm .addi .a0 .sp 384, 2),
   (0x0036, .imm .addi .a1 .sp 32, 2)]
noncomputable def c0B_003c : List (Nat × MiniOp4 × Nat) :=
  [(0x003c, .imm .addi .a0 .sp 384, 2),
   (0x003e, .imm .addi .a1 .sp 384, 2),
   (0x0040, .imm .auipc .a2 .x0 1, 4),
   (0x0044, .imm .addi .a2 .a2 (-784), 4)]
def c0B_004a : List (Nat × MiniOp4 × Nat) :=
  [(0x004a, .imm .addi .a0 .sp 448, 2),
   (0x004c, .imm .addi .a1 .x0 8, 2)]
noncomputable def c0B_0052 : List (Nat × MiniOp4 × Nat) :=
  [(0x0052, .imm .addi .a0 .sp 448, 2),
   (0x0054, .imm .addi .a1 .sp 448, 2),
   (0x0056, .imm .addi .a2 .sp 384, 2)]
noncomputable def c0B_005a : List (Nat × MiniOp4 × Nat) :=
  [(0x005a, .imm .addi .a0 .sp 416, 2),
   (0x005c, .imm .addi .a1 .sp 384, 2)]
noncomputable def c0B_0060 : List (Nat × MiniOp4 × Nat) :=
  [(0x0060, .imm .addi .a0 .sp 384, 2),
   (0x0062, .imm .addi .a1 .sp 416, 2),
   (0x0064, .imm .addi .a2 .sp 448, 2)]
noncomputable def c0B_0068 : List (Nat × MiniOp4 × Nat) :=
  [(0x0068, .imm .addi .a0 .sp 448, 2),
   (0x006a, .imm .addi .a1 .sp 384, 2)]
noncomputable def c0B_0070 : List (Nat × MiniOp4 × Nat) := [(0x0070, .imm .addi .a3 .x0 4, 2)]
noncomputable def c0B_0074 : List (Nat × MiniOp4 × Nat) := [(0x0074, .imm .addi .a0 .sp 416, 2)]
noncomputable def c0B_0078 : List (Nat × MiniOp4 × Nat) :=
  [(0x0078, .imm .addi .a0 .sp 352, 2),
   (0x007a, .imm .addi .a1 .sp 32, 2),
   (0x007c, .imm .addi .a2 .sp 416, 2)]
noncomputable def c0B_0082 : List (Nat × MiniOp4 × Nat) :=
  [(0x0082, .imm .addi .a0 .sp 416, 2),
   (0x0084, .imm .addi .a1 .sp 352, 2)]
noncomputable def c0B_0088 : List (Nat × MiniOp4 × Nat) :=
  [(0x0088, .imm .addi .a0 .sp 320, 2),
   (0x008a, .imm .addi .a1 .sp 448, 2),
   (0x008c, .imm .addi .a2 .sp 416, 2)]
noncomputable def c0B_0090 : List (Nat × MiniOp4 × Nat) :=
  [(0x0090, .imm .addi .a0 .sp 416, 2),
   (0x0092, .imm .addi .a1 .sp 352, 2),
   (0x0094, .imm .addi .a2 .sp 320, 2)]
noncomputable def c0B_0098 : List (Nat × MiniOp4 × Nat) :=
  [(0x0098, .imm .addi .a0 .sp 416, 2),
   (0x009a, .imm .addi .a1 .sp 384, 2),
   (0x009c, .imm .addi .a2 .sp 416, 2)]
noncomputable def c0B_00a2 : List (Nat × MiniOp4 × Nat) := [(0x00a2, .imm .addi .a0 .sp 416, 2)]
noncomputable def c0B_00a6 : List (Nat × MiniOp4 × Nat) :=
  [(0x00a6, .imm .addi .a0 .sp 320, 2),
   (0x00a8, .imm .addi .a1 .sp 64, 2)]
noncomputable def c0B_00ae : List (Nat × MiniOp4 × Nat) :=
  [(0x00ae, .imm .addi .a0 .x0 2, 2),
   (0x00b0, .sw .a0 .sp 8, 2)]
noncomputable def c0B_00b2 : List (Nat × MiniOp4 × Nat) :=
  [(0x00b2, .imm .addi .a0 .sp 384, 2),
   (0x00b4, .imm .addi .a1 .sp 320, 2),
   (0x00b6, .imm .addi .a2 .sp 352, 2)]
noncomputable def c0B_00ba : List (Nat × MiniOp4 × Nat) :=
  [(0x00ba, .imm .addi .a0 .sp 384, 2),
   (0x00bc, .imm .addi .a1 .sp 384, 2)]
noncomputable def c0B_00c0 : List (Nat × MiniOp4 × Nat) := [(0x00c0, .imm .addi .a0 .sp 384, 2)]
noncomputable def c0B_00c4 : List (Nat × MiniOp4 × Nat) := [(0x00c4, .imm .addi .a0 .sp 352, 2)]
noncomputable def c0B_00c8 : List (Nat × MiniOp4 × Nat) :=
  [(0x00c8, .imm .addi .a0 .sp 448, 2),
   (0x00ca, .imm .addi .a1 .sp 384, 2)]
noncomputable def c0B_00d0 : List (Nat × MiniOp4 × Nat) := [(0x00d0, .imm .addi .a3 .x0 4, 2)]
noncomputable def c0B_00d4 : List (Nat × MiniOp4 × Nat) := [(0x00d4, .imm .addi .a0 .sp 448, 2)]
noncomputable def c0B_00d8 : List (Nat × MiniOp4 × Nat) :=
  [(0x00d8, .imm .addi .a0 .sp 384, 2),
   (0x00da, .imm .addi .a1 .sp 320, 2),
   (0x00dc, .imm .addi .a2 .sp 448, 2)]
noncomputable def c0B_00e2 : List (Nat × MiniOp4 × Nat) := [(0x00e2, .imm .addi .a3 .x0 8, 2)]
noncomputable def c0B_00e6 : List (Nat × MiniOp4 × Nat) := [(0x00e6, .imm .addi .a0 .sp 416, 2)]
noncomputable def c0B_00ea : List (Nat × MiniOp4 × Nat) :=
  [(0x00ea, .imm .addi .a0 .sp 448, 2),
   (0x00ec, .imm .addi .a1 .sp 384, 2),
   (0x00ee, .imm .addi .a2 .sp 416, 2)]
noncomputable def c0B_00f2 : List (Nat × MiniOp4 × Nat) := [(0x00f2, .imm .addi .a0 .sp 448, 2)]
def c0B_00f6 : List (Nat × MiniOp4 × Nat) := [(0x00f6, .imm .addi .a0 .sp 480, 2)]
noncomputable def c0B_00fa : List (Nat × MiniOp4 × Nat) :=
  [(0x00fa, .imm .addi .a0 .sp 320, 2),
   (0x00fc, .imm .addi .a1 .sp 480, 2),
   (0x00fe, .imm .addi .a2 .sp 416, 2)]
noncomputable def c0B_0102 : List (Nat × MiniOp4 × Nat) :=
  [(0x0102, .imm .addi .a0 .sp 320, 2),
   (0x0104, .imm .addi .a1 .sp 320, 2),
   (0x0106, .imm .addi .a2 .sp 384, 2)]
noncomputable def c0B_010a : List (Nat × MiniOp4 × Nat) :=
  [(0x010a, .imm .addi .a0 .sp 448, 2),
   (0x010c, .imm .addi .a1 .sp 416, 2),
   (0x010e, .imm .addi .a2 .sp 320, 2)]
def c0B_0112 : List (Nat × MiniOp4 × Nat) := [(0x0112, .imm .addi .a0 .sp 512, 2)]
noncomputable def c0B_0116 : List (Nat × MiniOp4 × Nat) :=
  [(0x0116, .imm .addi .a0 .sp 384, 2),
   (0x0118, .imm .addi .a1 .sp 512, 2),
   (0x011a, .imm .addi .a2 .sp 448, 2)]
noncomputable def c0B_0120 : List (Nat × MiniOp4 × Nat) := [(0x0120, .imm .addi .a0 .sp 384, 2)]
noncomputable def c0B_0124 : List (Nat × MiniOp4 × Nat) :=
  [(0x0124, .imm .addi .a0 .sp 416, 2),
   (0x0126, .imm .addi .a1 .sp 352, 2)]
noncomputable def c0B_012a : List (Nat × MiniOp4 × Nat) :=
  [(0x012a, .lw .a3 .sp 8, 2),
   (0x012c, .imm .addi .a3 .a3 1, 2),
   (0x012e, .imm .slli .a3 .a3 5, 2),
   (0x0130, .bin .add .a1 .sp .a3, 4),
   (0x0134, .imm .addi .a0 .sp 320, 2)]
noncomputable def c0B_013a : List (Nat × MiniOp4 × Nat) :=
  [(0x013a, .lw .a0 .sp 8, 2),
   (0x013c, .imm .addi .a0 .a0 1, 2),
   (0x013e, .sw .a0 .sp 8, 2),
   (0x0140, .imm .addi .a1 .x0 8, 2)]
/-! ### `c0` `st2` blocks (27 SL, 29 ctrl) -/
noncomputable def c0B_0148 : List (Nat × MiniOp4 × Nat) :=
  [(0x0148, .imm .addi .a0 .x0 7, 2),
   (0x014a, .sw .a0 .sp 8, 2)]
noncomputable def c0B_014c : List (Nat × MiniOp4 × Nat) := [(0x014c, .imm .addi .a3 .x0 4, 2)]
noncomputable def c0B_0150 : List (Nat × MiniOp4 × Nat) := [(0x0150, .imm .addi .a0 .sp 384, 2)]
noncomputable def c0B_0154 : List (Nat × MiniOp4 × Nat) :=
  [(0x0154, .lw .a3 .sp 8, 2),
   (0x0156, .imm .addi .a3 .a3 1, 2),
   (0x0158, .imm .slli .a3 .a3 5, 2),
   (0x015a, .bin .add .a0 .sp .a3, 4),
   (0x015e, .bin .add .a1 .x0 .a0, 2),
   (0x0160, .imm .addi .a2 .sp 384, 2)]
noncomputable def c0B_0166 : List (Nat × MiniOp4 × Nat) := [(0x0166, .imm .addi .a3 .x0 64, 4)]
noncomputable def c0B_016c : List (Nat × MiniOp4 × Nat) := [(0x016c, .imm .addi .a0 .sp 384, 2)]
noncomputable def c0B_0170 : List (Nat × MiniOp4 × Nat) := [(0x0170, .imm .addi .a0 .sp 416, 2)]
noncomputable def c0B_0174 : List (Nat × MiniOp4 × Nat) :=
  [(0x0174, .imm .addi .a0 .sp 416, 2),
   (0x0176, .imm .addi .a1 .sp 416, 2),
   (0x0178, .imm .addi .a2 .sp 384, 2)]
noncomputable def c0B_017e : List (Nat × MiniOp4 × Nat) := [(0x017e, .imm .addi .a0 .sp 416, 2)]
noncomputable def c0B_0184 : List (Nat × MiniOp4 × Nat) :=
  [(0x0184, .lw .a0 .sp 8, 2),
   (0x0186, .imm .addi .a0 .a0 (-1), 2),
   (0x0188, .sw .a0 .sp 8, 2)]
noncomputable def c0B_018e : List (Nat × MiniOp4 × Nat) :=
  [(0x018e, .lw .a3 .sp 316, 4),
   (0x0192, .imm .srai .a3 .a3 31, 2),
   (0x0194, .fifoPush 0 .a3, 2),
   (0x0196, .fifoPush 2 .a3, 2),
   (0x0198, .imm .addi .a0 .sp 32, 2),
   (0x019a, .imm .addi .a1 .sp 320, 2),
   (0x019c, .imm .addi .a2 .x0 8, 2)]
noncomputable def c0B_019e : List (Nat × MiniOp4 × Nat) :=
  [(0x019e, .lw .a4 .a0 0, 2),
   (0x01a0, .bin .and .a4 .a4 .a3, 2),
   (0x01a2, .sw .a4 .a1 0, 2),
   (0x01a4, .imm .addi .a0 .a0 4, 2),
   (0x01a6, .imm .addi .a1 .a1 4, 2),
   (0x01a8, .imm .addi .a2 .a2 (-1), 2)]
noncomputable def c0B_01ae : List (Nat × MiniOp4 × Nat) :=
  [(0x01ae, .imm .addi .a0 .x0 63, 4),
   (0x01b2, .sw .a0 .sp 8, 2)]
noncomputable def c0B_01b4 : List (Nat × MiniOp4 × Nat) :=
  [(0x01b4, .imm .addi .a0 .x0 4, 2),
   (0x01b6, .imm .addi .a1 .x0 1, 2)]
noncomputable def c0B_01bc : List (Nat × MiniOp4 × Nat) := [(0x01bc, .lw .a0 .sp 8, 2)]
noncomputable def c0B_01c0 : List (Nat × MiniOp4 × Nat) :=
  [(0x01c0, .imm .addi .a0 .a0 (-1), 2),
   (0x01c2, .sw .a0 .sp 8, 2)]
noncomputable def c0B_01c6 : List (Nat × MiniOp4 × Nat) :=
  [(0x01c6, .fifoPop .a3 1, 2),
   (0x01c8, .sw .a3 .sp 16, 2),
   (0x01ca, .imm .addi .a0 .sp 320, 2),
   (0x01cc, .imm .addi .a1 .sp 480, 2)]
noncomputable def c0B_01d0 : List (Nat × MiniOp4 × Nat) :=
  [(0x01d0, .imm .addi .a0 .sp 512, 2),
   (0x01d2, .imm .addi .a1 .sp 320, 2)]
noncomputable def c0B_01d8 : List (Nat × MiniOp4 × Nat) :=
  [(0x01d8, .imm .addi .a0 .x0 1, 2),
   (0x01da, .imm .addi .a1 .x0 0, 2)]
noncomputable def c0B_01de : List (Nat × MiniOp4 × Nat) :=
  [(0x01de, .lw .t0 .sp 16, 2),
   (0x01e0, .imm .xori .t0 .t0 (-1), 4),
   (0x01e4, .imm .addi .a0 .sp 320, 2),
   (0x01e6, .imm .addi .a1 .sp 480, 2)]
noncomputable def c0B_01ec : List (Nat × MiniOp4 × Nat) := [(0x01ec, .imm .addi .a3 .x0 4, 2)]
noncomputable def c0B_01f0 : List (Nat × MiniOp4 × Nat) := [(0x01f0, .imm .addi .a0 .sp 384, 2)]
noncomputable def c0B_01f4 : List (Nat × MiniOp4 × Nat) :=
  [(0x01f4, .imm .addi .a0 .sp 320, 2),
   (0x01f6, .imm .addi .a1 .sp 320, 2),
   (0x01f8, .imm .addi .a2 .sp 384, 2)]
noncomputable def c0B_01fe : List (Nat × MiniOp4 × Nat) := [(0x01fe, .imm .addi .a0 .sp 320, 2)]
def c0B_0202 : List (Nat × MiniOp4 × Nat) := [(0x0202, .fifoPop .a3 1, 2)]
noncomputable def c0B_0206 : List (Nat × MiniOp4 × Nat) :=
  [(0x0206, .lw .a1 .sp 4, 2),
   (0x0208, .bin .sub .a0 .a0 .a1, 2),
   (0x020a, .imm .slli .a0 .a0 2, 2),
   (0x020c, .imm .srli .a0 .a0 2, 2),
   (0x020e, .fifoPush 3 .a0, 2)]
def c0B_0212 : List (Nat × MiniOp4 × Nat) := [(0x0212, .nop, 2)]
/-! ### `c0` `dbl` blocks (26 SL, 25 ctrl) -/
def c0B_0214 : List (Nat × MiniOp4 × Nat) :=
  [(0x0214, .sw .ra .sp 20, 2),
   (0x0216, .sw .a0 .sp 24, 2)]
noncomputable def c0B_021a : List (Nat × MiniOp4 × Nat) :=
  [(0x021a, .lw .a0 .sp 8, 2),
   (0x021c, .imm .slli .a0 .a0 2, 2),
   (0x021e, .imm .addi .a0 .a0 (-1), 2)]
noncomputable def c0B_0224 : List (Nat × MiniOp4 × Nat) :=
  [(0x0224, .lw .a3 .sp 288, 4),
   (0x0228, .imm .slli .a3 .a3 1, 2)]
noncomputable def c0B_022c : List (Nat × MiniOp4 × Nat) :=
  [(0x022c, .imm .srli .a4 .a0 5, 4),
   (0x0230, .imm .andi .a5 .a0 31, 4),
   (0x0234, .imm .slli .a4 .a4 2, 2),
   (0x0236, .imm .addi .a2 .sp 288, 2),
   (0x0238, .bin .add .a4 .a4 .a2, 2),
   (0x023a, .lw .a3 .a4 0, 2),
   (0x023c, .bin .srl .a3 .a3 .a5, 4),
   (0x0240, .imm .addi .t0 .x0 27, 2)]
noncomputable def c0B_0246 : List (Nat × MiniOp4 × Nat) :=
  [(0x0246, .lw .t1 .a4 4, 4),
   (0x024a, .imm .addi .t0 .x0 32, 4),
   (0x024e, .bin .sub .t0 .t0 .a5, 4),
   (0x0252, .bin .sll .t1 .t1 .t0, 4),
   (0x0256, .bin .or .a3 .a3 .t1, 4)]
noncomputable def c0B_025a : List (Nat × MiniOp4 × Nat) :=
  [(0x025a, .imm .andi .a3 .a3 31, 2),
   (0x025c, .imm .srli .a4 .a3 4, 4),
   (0x0260, .bin .sub .a5 .x0 .a4, 4),
   (0x0264, .imm .addi .t0 .x0 31, 2),
   (0x0266, .bin .sub .t0 .t0 .a3, 4),
   (0x026a, .bin .xor .t0 .t0 .a3, 4),
   (0x026e, .bin .and .t0 .t0 .a5, 4),
   (0x0272, .bin .xor .a3 .a3 .t0, 4),
   (0x0276, .imm .addi .a3 .a3 1, 2)]
noncomputable def c0B_0278 : List (Nat × MiniOp4 × Nat) :=
  [(0x0278, .imm .srli .a3 .a3 1, 2),
   (0x027a, .imm .sltiu .t0 .a3 1, 4),
   (0x027e, .bin .sub .t0 .x0 .t0, 4),
   (0x0282, .sw .t0 .sp 12, 2),
   (0x0284, .fifoPush 0 .a3, 2),
   (0x0286, .fifoPush 0 .a4, 2),
   (0x0288, .fifoPush 0 .t0, 2),
   (0x028a, .sw .a3 .sp 16, 2),
   (0x028c, .imm .addi .a0 .sp 320, 2)]
noncomputable def c0B_0290 : List (Nat × MiniOp4 × Nat) :=
  [(0x0290, .imm .addi .a0 .sp 480, 2),
   (0x0292, .imm .addi .a1 .x0 8, 2)]
noncomputable def c0B_0298 : List (Nat × MiniOp4 × Nat) :=
  [(0x0298, .imm .addi .s0 .x0 1, 2),
   (0x029a, .imm .addi .s1 .sp 32, 2),
   (0x029c, .lw .gp .sp 16, 2)]
noncomputable def c0B_029e : List (Nat × MiniOp4 × Nat) :=
  [(0x029e, .bin .xor .a3 .s0 .gp, 4),
   (0x02a2, .imm .sltiu .a3 .a3 1, 4),
   (0x02a6, .bin .sub .t0 .x0 .a3, 4),
   (0x02aa, .imm .addi .a0 .sp 480, 2),
   (0x02ac, .bin .add .a1 .x0 .s1, 2)]
noncomputable def c0B_02b0 : List (Nat × MiniOp4 × Nat) :=
  [(0x02b0, .imm .addi .s1 .s1 32, 4),
   (0x02b4, .imm .addi .s0 .s0 1, 2),
   (0x02b6, .imm .addi .a3 .x0 9, 2)]
noncomputable def c0B_02be : List (Nat × MiniOp4 × Nat) := [(0x02be, .imm .addi .a0 .sp 320, 2)]
noncomputable def c0B_02c4 : List (Nat × MiniOp4 × Nat) := [(0x02c4, .imm .addi .a0 .sp 352, 2)]
noncomputable def c0B_02c8 : List (Nat × MiniOp4 × Nat) :=
  [(0x02c8, .imm .addi .a0 .sp 384, 2),
   (0x02ca, .imm .addi .a1 .sp 352, 2)]
noncomputable def c0B_02ce : List (Nat × MiniOp4 × Nat) := [(0x02ce, .imm .addi .a0 .sp 416, 2)]
noncomputable def c0B_02d2 : List (Nat × MiniOp4 × Nat) :=
  [(0x02d2, .imm .addi .a0 .sp 416, 2),
   (0x02d4, .imm .addi .a1 .sp 416, 2),
   (0x02d6, .imm .addi .a2 .sp 320, 2)]
noncomputable def c0B_02dc : List (Nat × MiniOp4 × Nat) :=
  [(0x02dc, .imm .addi .a0 .sp 448, 2),
   (0x02de, .imm .addi .a1 .sp 416, 2)]
noncomputable def c0B_02e2 : List (Nat × MiniOp4 × Nat) :=
  [(0x02e2, .imm .addi .a0 .sp 320, 2),
   (0x02e4, .imm .addi .a1 .sp 384, 2),
   (0x02e6, .imm .addi .a2 .sp 448, 2)]
noncomputable def c0B_02ea : List (Nat × MiniOp4 × Nat) := [(0x02ea, .imm .addi .a3 .x0 16, 2)]
noncomputable def c0B_02ee : List (Nat × MiniOp4 × Nat) := [(0x02ee, .imm .addi .a0 .sp 320, 2)]
noncomputable def c0B_02f2 : List (Nat × MiniOp4 × Nat) :=
  [(0x02f2, .imm .addi .a0 .sp 448, 2),
   (0x02f4, .imm .addi .a1 .sp 416, 2),
   (0x02f6, .imm .addi .a2 .sp 320, 2)]
noncomputable def c0B_02fa : List (Nat × MiniOp4 × Nat) :=
  [(0x02fa, .imm .addi .a0 .sp 384, 2),
   (0x02fc, .imm .addi .a1 .sp 352, 2),
   (0x02fe, .imm .addi .a2 .sp 448, 2)]
noncomputable def c0B_0304 : List (Nat × MiniOp4 × Nat) := [(0x0304, .imm .addi .a0 .sp 384, 2)]
noncomputable def c0B_030a : List (Nat × MiniOp4 × Nat) :=
  [(0x030a, .lw .a0 .sp 24, 2),
   (0x030c, .imm .addi .a0 .a0 (-1), 2),
   (0x030e, .sw .a0 .sp 24, 2)]
noncomputable def c0B_0312 : List (Nat × MiniOp4 × Nat) := [(0x0312, .lw .ra .sp 20, 2)]
def c0B_0316 : List (Nat × MiniOp4 × Nat) := [(0x0316, .nop, 2)]
/-! ### `c0` `madd` blocks (31 SL, 33 ctrl) -/
noncomputable def c0B_0318 : List (Nat × MiniOp4 × Nat) :=
  [(0x0318, .sw .ra .sp 20, 2),
   (0x031a, .imm .addi .a0 .sp 320, 2),
   (0x031c, .imm .addi .a1 .sp 512, 2)]
noncomputable def c0B_0320 : List (Nat × MiniOp4 × Nat) :=
  [(0x0320, .lw .a3 .sp 12, 2),
   (0x0322, .fifoPush 2 .a3, 2),
   (0x0324, .fifoPop .a4 1, 2),
   (0x0326, .sw .a4 .sp 16, 2),
   (0x0328, .fifoPush 0 .a4, 2),
   (0x032a, .imm .addi .a0 .sp 384, 2)]
noncomputable def c0B_032e : List (Nat × MiniOp4 × Nat) :=
  [(0x032e, .imm .addi .a0 .sp 416, 2),
   (0x0330, .imm .addi .a1 .sp 480, 2),
   (0x0332, .imm .addi .a2 .sp 384, 2)]
noncomputable def c0B_0338 : List (Nat × MiniOp4 × Nat) :=
  [(0x0338, .imm .addi .a0 .sp 416, 2),
   (0x033a, .imm .addi .a1 .sp 416, 2),
   (0x033c, .imm .addi .a2 .sp 320, 2)]
noncomputable def c0B_0340 : List (Nat × MiniOp4 × Nat) :=
  [(0x0340, .imm .addi .a0 .sp 448, 2),
   (0x0342, .imm .addi .a1 .sp 416, 2)]
noncomputable def c0B_0346 : List (Nat × MiniOp4 × Nat) := [(0x0346, .imm .addi .a3 .x0 4, 2)]
noncomputable def c0B_034a : List (Nat × MiniOp4 × Nat) := [(0x034a, .imm .addi .a0 .sp 384, 2)]
noncomputable def c0B_034e : List (Nat × MiniOp4 × Nat) := [(0x034e, .imm .addi .a0 .sp 448, 2)]
noncomputable def c0B_0352 : List (Nat × MiniOp4 × Nat) := [(0x0352, .imm .addi .a0 .sp 352, 2)]
noncomputable def c0B_0356 : List (Nat × MiniOp4 × Nat) :=
  [(0x0356, .imm .addi .a0 .sp 352, 2),
   (0x0358, .imm .addi .a1 .sp 352, 2),
   (0x035a, .imm .addi .a2 .sp 384, 2)]
noncomputable def c0B_035e : List (Nat × MiniOp4 × Nat) := [(0x035e, .imm .addi .a0 .sp 352, 2)]
noncomputable def c0B_0362 : List (Nat × MiniOp4 × Nat) :=
  [(0x0362, .imm .addi .a0 .sp 384, 2),
   (0x0364, .imm .addi .a1 .sp 448, 2)]
noncomputable def c0B_036a : List (Nat × MiniOp4 × Nat) := [(0x036a, .imm .addi .a0 .sp 320, 2)]
noncomputable def c0B_036e : List (Nat × MiniOp4 × Nat) := [(0x036e, .imm .addi .a0 .sp 384, 2)]
noncomputable def c0B_0372 : List (Nat × MiniOp4 × Nat) :=
  [(0x0372, .imm .addi .a0 .sp 352, 2),
   (0x0374, .imm .addi .a1 .sp 416, 2),
   (0x0376, .imm .addi .a2 .sp 384, 2)]
noncomputable def c0B_037a : List (Nat × MiniOp4 × Nat) := [(0x037a, .imm .addi .a3 .x0 4, 2)]
noncomputable def c0B_037e : List (Nat × MiniOp4 × Nat) := [(0x037e, .imm .addi .a0 .sp 416, 2)]
noncomputable def c0B_0382 : List (Nat × MiniOp4 × Nat) := [(0x0382, .imm .addi .a0 .sp 384, 2)]
noncomputable def c0B_0386 : List (Nat × MiniOp4 × Nat) :=
  [(0x0386, .imm .addi .a0 .sp 448, 2),
   (0x0388, .imm .addi .a1 .sp 416, 2)]
noncomputable def c0B_038c : List (Nat × MiniOp4 × Nat) :=
  [(0x038c, .imm .addi .a0 .sp 320, 2),
   (0x038e, .imm .addi .a1 .sp 384, 2),
   (0x0390, .imm .addi .a2 .sp 352, 2)]
noncomputable def c0B_0394 : List (Nat × MiniOp4 × Nat) :=
  [(0x0394, .imm .addi .a0 .sp 320, 2),
   (0x0396, .imm .addi .a1 .sp 320, 2),
   (0x0398, .imm .addi .a2 .sp 448, 2)]
noncomputable def c0B_039c : List (Nat × MiniOp4 × Nat) :=
  [(0x039c, .imm .addi .a0 .sp 448, 2),
   (0x039e, .imm .addi .a1 .sp 416, 2),
   (0x03a0, .imm .addi .a2 .sp 320, 2)]
noncomputable def c0B_03a4 : List (Nat × MiniOp4 × Nat) := [(0x03a4, .imm .addi .a0 .sp 384, 2)]
noncomputable def c0B_03a8 : List (Nat × MiniOp4 × Nat) := [(0x03a8, .imm .addi .a0 .sp 416, 2)]
noncomputable def c0B_03ac : List (Nat × MiniOp4 × Nat) := [(0x03ac, .imm .addi .a0 .sp 352, 2)]
noncomputable def c0B_03b0 : List (Nat × MiniOp4 × Nat) := [(0x03b0, .imm .addi .a0 .sp 416, 2)]
noncomputable def c0B_03b4 : List (Nat × MiniOp4 × Nat) :=
  [(0x03b4, .imm .addi .a0 .sp 384, 2),
   (0x03b6, .imm .addi .a1 .sp 384, 2),
   (0x03b8, .imm .addi .a2 .sp 448, 2)]
noncomputable def c0B_03bc : List (Nat × MiniOp4 × Nat) := [(0x03bc, .imm .addi .a0 .sp 384, 2)]
noncomputable def c0B_03c2 : List (Nat × MiniOp4 × Nat) :=
  [(0x03c2, .lw .a3 .sp 16, 2),
   (0x03c4, .lw .a4 .sp 12, 2),
   (0x03c6, .imm .xori .a5 .a4 (-1), 4),
   (0x03ca, .bin .and .t0 .a3 .a5, 4),
   (0x03ce, .imm .addi .a0 .sp 320, 2),
   (0x03d0, .imm .addi .a1 .sp 480, 2)]
noncomputable def c0B_03d4 : List (Nat × MiniOp4 × Nat) :=
  [(0x03d4, .lw .t0 .sp 12, 2),
   (0x03d6, .imm .addi .a0 .sp 320, 2),
   (0x03d8, .imm .addi .a1 .sp 512, 2)]
noncomputable def c0B_03dc : List (Nat × MiniOp4 × Nat) := [(0x03dc, .lw .ra .sp 20, 2)]

noncomputable def c0Chk_st10 : Bool :=
  (decodeSLBlock4 0 0x0000 2 == some c0B_0000) &&
  (decodeSLBlock4 0 0x000a 3 == some c0B_000a) &&
  (decodeSLBlock4 0 0x0012 1 == some c0B_0012) &&
  (decodeSLBlock4 0 0x0016 1 == some c0B_0016) &&
  (decodeSLBlock4 0 0x001a 3 == some c0B_001a) &&
  (decodeSLBlock4 0 0x0022 4 == some c0B_0022) &&
  (decodeSLBlock4 0 0x0034 2 == some c0B_0034) &&
  (decodeSLBlock4 0 0x003c 4 == some c0B_003c) &&
  (decodeSLBlock4 0 0x004a 2 == some c0B_004a) &&
  (decodeSLBlock4 0 0x0052 3 == some c0B_0052) &&
  (decodeSLBlock4 0 0x005a 2 == some c0B_005a) &&
  (decodeSLBlock4 0 0x0060 3 == some c0B_0060) &&
  (decodeSLBlock4 0 0x0068 2 == some c0B_0068) &&
  (decodeSLBlock4 0 0x0070 1 == some c0B_0070) &&
  (decodeSLBlock4 0 0x0074 1 == some c0B_0074) &&
  (decodeSLBlock4 0 0x0078 3 == some c0B_0078) &&
  (decodeSLBlock4 0 0x0082 2 == some c0B_0082) &&
  (decodeSLBlock4 0 0x0088 3 == some c0B_0088) &&
  (decodeSLBlock4 0 0x0090 3 == some c0B_0090) &&
  (decodeSLBlock4 0 0x0098 3 == some c0B_0098) &&
  (decodeSLBlock4 0 0x00a2 1 == some c0B_00a2) &&
  (decodeSLBlock4 0 0x00a6 2 == some c0B_00a6) &&
  (decodeSLBlock4 0 0x00ae 2 == some c0B_00ae) &&
  (decodeSLBlock4 0 0x00b2 3 == some c0B_00b2) &&
  (decodeSLBlock4 0 0x00ba 2 == some c0B_00ba)
theorem c0_cert_st10 : c0Chk_st10 = true := by decide +kernel

noncomputable def c0Chk_st11 : Bool :=
  (decodeSLBlock4 0 0x00c0 1 == some c0B_00c0) &&
  (decodeSLBlock4 0 0x00c4 1 == some c0B_00c4) &&
  (decodeSLBlock4 0 0x00c8 2 == some c0B_00c8) &&
  (decodeSLBlock4 0 0x00d0 1 == some c0B_00d0) &&
  (decodeSLBlock4 0 0x00d4 1 == some c0B_00d4) &&
  (decodeSLBlock4 0 0x00d8 3 == some c0B_00d8) &&
  (decodeSLBlock4 0 0x00e2 1 == some c0B_00e2) &&
  (decodeSLBlock4 0 0x00e6 1 == some c0B_00e6) &&
  (decodeSLBlock4 0 0x00ea 3 == some c0B_00ea) &&
  (decodeSLBlock4 0 0x00f2 1 == some c0B_00f2) &&
  (decodeSLBlock4 0 0x00f6 1 == some c0B_00f6) &&
  (decodeSLBlock4 0 0x00fa 3 == some c0B_00fa) &&
  (decodeSLBlock4 0 0x0102 3 == some c0B_0102) &&
  (decodeSLBlock4 0 0x010a 3 == some c0B_010a) &&
  (decodeSLBlock4 0 0x0112 1 == some c0B_0112) &&
  (decodeSLBlock4 0 0x0116 3 == some c0B_0116) &&
  (decodeSLBlock4 0 0x0120 1 == some c0B_0120) &&
  (decodeSLBlock4 0 0x0124 2 == some c0B_0124) &&
  (decodeSLBlock4 0 0x012a 5 == some c0B_012a) &&
  (decodeSLBlock4 0 0x013a 4 == some c0B_013a) &&
  checkReadClkAt 0 0x0008 .a0 2 &&
  checkJalAt 0 0x0010 .ra (1016) 2 &&
  checkJalAt 0 0x0014 .ra (1032) 2 &&
  checkJalAt 0 0x0018 .ra (1048) 2 &&
  checkJalAt 0 0x0020 .ra (980) 2
theorem c0_cert_st11 : c0Chk_st11 = true := by decide +kernel

noncomputable def c0Chk_st12 : Bool :=
  checkJalAt 0 0x002e .ra (2858) 4 &&
  checkJalAt 0 0x0032 .ra (1074) 2 &&
  checkJalAt 0 0x0038 .ra (2224) 4 &&
  checkJalAt 0 0x0048 .ra (1276) 2 &&
  checkJalAt 0 0x004e .ra (3286) 4 &&
  checkJalAt 0 0x0058 .ra (1260) 2 &&
  checkJalAt 0 0x005e .ra (1446) 2 &&
  checkJalAt 0 0x0066 .ra (1246) 2 &&
  checkJalAt 0 0x006c .ra (2172) 4 &&
  checkJalAt 0 0x0072 .ra (998) 2 &&
  checkJalAt 0 0x0076 .ra (954) 2 &&
  checkJalAt 0 0x007e .ra (2778) 4 &&
  checkJalAt 0 0x0086 .ra (1406) 2 &&
  checkJalAt 0 0x008e .ra (1206) 2 &&
  checkJalAt 0 0x0096 .ra (1198) 2 &&
  checkJalAt 0 0x009e .ra (2746) 4 &&
  checkJalAt 0 0x00a4 .ra (828) 2 &&
  checkJalAt 0 0x00aa .ra (982) 2 &&
  checkJalAt 0 0x00ac .ra (952) 2 &&
  checkJalAt 0 0x00b8 .ra (1164) 2 &&
  checkJalAt 0 0x00be .ra (1350) 2 &&
  checkJalAt 0 0x00c2 .ra (818) 2 &&
  checkJalAt 0 0x00c6 .ra (814) 2 &&
  checkJalAt 0 0x00cc .ra (2076) 4 &&
  checkJalAt 0 0x00d2 .ra (902) 2
theorem c0_cert_st12 : c0Chk_st12 = true := by decide +kernel

noncomputable def c0Chk_st13 : Bool :=
  checkJalAt 0 0x00d6 .ra (798) 2 &&
  checkJalAt 0 0x00de .ra (2682) 4 &&
  checkJalAt 0 0x00e4 .ra (884) 2 &&
  checkJalAt 0 0x00e8 .ra (860) 2 &&
  checkJalAt 0 0x00f0 .ra (1108) 2 &&
  checkJalAt 0 0x00f4 .ra (768) 2 &&
  checkJalAt 0 0x00f8 .ra (804) 2 &&
  checkJalAt 0 0x0100 .ra (1092) 2 &&
  checkJalAt 0 0x0108 .ra (1084) 2 &&
  checkJalAt 0 0x0110 .ra (1076) 2 &&
  checkJalAt 0 0x0114 .ra (776) 2 &&
  checkJalAt 0 0x011c .ra (2620) 4 &&
  checkJalAt 0 0x0122 .ra (702) 2 &&
  checkJalAt 0 0x0128 .ra (856) 2 &&
  checkJalAt 0 0x0136 .ra (842) 2 &&
  checkJalAt 0 0x0138 .ra (812) 2 &&
  checkBranchAt 0 0x0142 2 .a0 .a1 (-144) 4
theorem c0_cert_st13 : c0Chk_st13 = true := by decide +kernel

noncomputable def c0Chk_st20 : Bool :=
  (decodeSLBlock4 0 0x0148 2 == some c0B_0148) &&
  (decodeSLBlock4 0 0x014c 1 == some c0B_014c) &&
  (decodeSLBlock4 0 0x0150 1 == some c0B_0150) &&
  (decodeSLBlock4 0 0x0154 6 == some c0B_0154) &&
  (decodeSLBlock4 0 0x0166 1 == some c0B_0166) &&
  (decodeSLBlock4 0 0x016c 1 == some c0B_016c) &&
  (decodeSLBlock4 0 0x0170 1 == some c0B_0170) &&
  (decodeSLBlock4 0 0x0174 3 == some c0B_0174) &&
  (decodeSLBlock4 0 0x017e 1 == some c0B_017e) &&
  (decodeSLBlock4 0 0x0184 3 == some c0B_0184) &&
  (decodeSLBlock4 0 0x018e 7 == some c0B_018e) &&
  (decodeSLBlock4 0 0x019e 6 == some c0B_019e) &&
  (decodeSLBlock4 0 0x01ae 2 == some c0B_01ae) &&
  (decodeSLBlock4 0 0x01b4 2 == some c0B_01b4) &&
  (decodeSLBlock4 0 0x01bc 1 == some c0B_01bc) &&
  (decodeSLBlock4 0 0x01c0 2 == some c0B_01c0) &&
  (decodeSLBlock4 0 0x01c6 4 == some c0B_01c6) &&
  (decodeSLBlock4 0 0x01d0 2 == some c0B_01d0) &&
  (decodeSLBlock4 0 0x01d8 2 == some c0B_01d8) &&
  (decodeSLBlock4 0 0x01de 4 == some c0B_01de) &&
  (decodeSLBlock4 0 0x01ec 1 == some c0B_01ec) &&
  (decodeSLBlock4 0 0x01f0 1 == some c0B_01f0) &&
  (decodeSLBlock4 0 0x01f4 3 == some c0B_01f4) &&
  (decodeSLBlock4 0 0x01fe 1 == some c0B_01fe) &&
  (decodeSLBlock4 0 0x0202 1 == some c0B_0202)
theorem c0_cert_st20 : c0Chk_st20 = true := by decide +kernel

noncomputable def c0Chk_st21 : Bool :=
  (decodeSLBlock4 0 0x0206 5 == some c0B_0206) &&
  (decodeSLBlock4 0 0x0212 1 == some c0B_0212) &&
  checkJalAt 0 0x0146 .ra (798) 2 &&
  checkJalAt 0 0x014e .ra (778) 2 &&
  checkJalAt 0 0x0152 .ra (714) 2 &&
  checkJalAt 0 0x0162 .ra (2550) 4 &&
  checkJalAt 0 0x016a .ra (750) 2 &&
  checkJalAt 0 0x016e .ra (686) 2 &&
  checkJalAt 0 0x0172 .ra (682) 2 &&
  checkJalAt 0 0x017a .ra (2526) 4 &&
  checkJalAt 0 0x0180 .ra (608) 2 &&
  checkJalAt 0 0x0182 .ra (738) 2 &&
  checkBranchAt 0 0x018a 2 .x0 .a0 (-62) 4 &&
  checkBranchAt 0 0x01aa 1 .a2 .x0 (-12) 2 &&
  checkJalAt 0 0x01ac .ra (696) 2 &&
  checkJalAt 0 0x01b8 .ra (92) 2 &&
  checkJalAt 0 0x01ba .ra (350) 2 &&
  checkBranchAt 0 0x01be 0 .a0 .x0 (8) 2 &&
  checkJalAt 0 0x01c4 .x0 (-16) 2 &&
  checkJalAt 0 0x01ce .ra (690) 2 &&
  checkJalAt 0 0x01d4 .ra (684) 2 &&
  checkJalAt 0 0x01d6 .ra (654) 2 &&
  checkJalAt 0 0x01dc .ra (56) 2 &&
  checkJalAt 0 0x01e8 .ra (670) 2 &&
  checkJalAt 0 0x01ea .ra (634) 2
theorem c0_cert_st21 : c0Chk_st21 = true := by decide +kernel

noncomputable def c0Chk_st22 : Bool :=
  checkJalAt 0 0x01ee .ra (618) 2 &&
  checkJalAt 0 0x01f2 .ra (554) 2 &&
  checkJalAt 0 0x01fa .ra (2398) 4 &&
  checkJalAt 0 0x0200 .ra (500) 2 &&
  checkReadClkAt 0 0x0204 .a0 2 &&
  (coreHwAt 0 (0x0210 / 2) == 0x0000#16)
theorem c0_cert_st22 : c0Chk_st22 = true := by decide +kernel

noncomputable def c0Chk_dbl0 : Bool :=
  (decodeSLBlock4 0 0x0214 2 == some c0B_0214) &&
  (decodeSLBlock4 0 0x021a 3 == some c0B_021a) &&
  (decodeSLBlock4 0 0x0224 2 == some c0B_0224) &&
  (decodeSLBlock4 0 0x022c 8 == some c0B_022c) &&
  (decodeSLBlock4 0 0x0246 5 == some c0B_0246) &&
  (decodeSLBlock4 0 0x025a 9 == some c0B_025a) &&
  (decodeSLBlock4 0 0x0278 9 == some c0B_0278) &&
  (decodeSLBlock4 0 0x0290 2 == some c0B_0290) &&
  (decodeSLBlock4 0 0x0298 3 == some c0B_0298) &&
  (decodeSLBlock4 0 0x029e 5 == some c0B_029e) &&
  (decodeSLBlock4 0 0x02b0 3 == some c0B_02b0) &&
  (decodeSLBlock4 0 0x02be 1 == some c0B_02be) &&
  (decodeSLBlock4 0 0x02c4 1 == some c0B_02c4) &&
  (decodeSLBlock4 0 0x02c8 2 == some c0B_02c8) &&
  (decodeSLBlock4 0 0x02ce 1 == some c0B_02ce) &&
  (decodeSLBlock4 0 0x02d2 3 == some c0B_02d2) &&
  (decodeSLBlock4 0 0x02dc 2 == some c0B_02dc) &&
  (decodeSLBlock4 0 0x02e2 3 == some c0B_02e2) &&
  (decodeSLBlock4 0 0x02ea 1 == some c0B_02ea) &&
  (decodeSLBlock4 0 0x02ee 1 == some c0B_02ee) &&
  (decodeSLBlock4 0 0x02f2 3 == some c0B_02f2) &&
  (decodeSLBlock4 0 0x02fa 3 == some c0B_02fa) &&
  (decodeSLBlock4 0 0x0304 1 == some c0B_0304) &&
  (decodeSLBlock4 0 0x030a 3 == some c0B_030a) &&
  (decodeSLBlock4 0 0x0312 1 == some c0B_0312)
theorem c0_cert_dbl0 : c0Chk_dbl0 = true := by decide +kernel

noncomputable def c0Chk_dbl1 : Bool :=
  (decodeSLBlock4 0 0x0316 1 == some c0B_0316) &&
  checkBranchAt 0 0x0218 0 .a1 .x0 (166) 2 &&
  checkBranchAt 0 0x0220 3 .a0 .x0 (12) 4 &&
  checkJalAt 0 0x022a .x0 (48) 2 &&
  checkBranchAt 0 0x0242 3 .t0 .a5 (24) 4 &&
  checkJalAt 0 0x028e .ra (358) 2 &&
  checkJalAt 0 0x0294 .ra (2704) 4 &&
  checkJalAt 0 0x02ae .ra (472) 2 &&
  checkBranchAt 0 0x02b8 2 .s0 .a3 (-26) 4 &&
  checkJalAt 0 0x02bc .x0 (6) 2 &&
  checkJalAt 0 0x02c0 .ra (308) 2 &&
  checkJalAt 0 0x02c2 .ra (418) 2 &&
  checkJalAt 0 0x02c6 .ra (342) 2 &&
  checkJalAt 0 0x02cc .ra (1564) 2 &&
  checkJalAt 0 0x02d0 .ra (332) 2 &&
  checkJalAt 0 0x02d8 .ra (2176) 4 &&
  checkJalAt 0 0x02e0 .ra (804) 2 &&
  checkJalAt 0 0x02e8 .ra (604) 2 &&
  checkJalAt 0 0x02ec .ra (364) 2 &&
  checkJalAt 0 0x02f0 .ra (260) 2 &&
  checkJalAt 0 0x02f8 .ra (588) 2 &&
  checkJalAt 0 0x0300 .ra (2136) 4 &&
  checkJalAt 0 0x0306 .ra (218) 2 &&
  checkJalAt 0 0x0308 .ra (348) 2 &&
  checkBranchAt 0 0x0310 1 .a0 .x0 (-76) 2
theorem c0_cert_dbl1 : c0Chk_dbl1 = true := by decide +kernel

noncomputable def c0Chk_dbl2 : Bool :=
  checkRetAt 0 0x0314 2
theorem c0_cert_dbl2 : c0Chk_dbl2 = true := by decide +kernel

noncomputable def c0Chk_madd0 : Bool :=
  (decodeSLBlock4 0 0x0318 3 == some c0B_0318) &&
  (decodeSLBlock4 0 0x0320 6 == some c0B_0320) &&
  (decodeSLBlock4 0 0x032e 3 == some c0B_032e) &&
  (decodeSLBlock4 0 0x0338 3 == some c0B_0338) &&
  (decodeSLBlock4 0 0x0340 2 == some c0B_0340) &&
  (decodeSLBlock4 0 0x0346 1 == some c0B_0346) &&
  (decodeSLBlock4 0 0x034a 1 == some c0B_034a) &&
  (decodeSLBlock4 0 0x034e 1 == some c0B_034e) &&
  (decodeSLBlock4 0 0x0352 1 == some c0B_0352) &&
  (decodeSLBlock4 0 0x0356 3 == some c0B_0356) &&
  (decodeSLBlock4 0 0x035e 1 == some c0B_035e) &&
  (decodeSLBlock4 0 0x0362 2 == some c0B_0362) &&
  (decodeSLBlock4 0 0x036a 1 == some c0B_036a) &&
  (decodeSLBlock4 0 0x036e 1 == some c0B_036e) &&
  (decodeSLBlock4 0 0x0372 3 == some c0B_0372) &&
  (decodeSLBlock4 0 0x037a 1 == some c0B_037a) &&
  (decodeSLBlock4 0 0x037e 1 == some c0B_037e) &&
  (decodeSLBlock4 0 0x0382 1 == some c0B_0382) &&
  (decodeSLBlock4 0 0x0386 2 == some c0B_0386) &&
  (decodeSLBlock4 0 0x038c 3 == some c0B_038c) &&
  (decodeSLBlock4 0 0x0394 3 == some c0B_0394) &&
  (decodeSLBlock4 0 0x039c 3 == some c0B_039c) &&
  (decodeSLBlock4 0 0x03a4 1 == some c0B_03a4) &&
  (decodeSLBlock4 0 0x03a8 1 == some c0B_03a8) &&
  (decodeSLBlock4 0 0x03ac 1 == some c0B_03ac)
theorem c0_cert_madd0 : c0Chk_madd0 = true := by decide +kernel

noncomputable def c0Chk_madd1 : Bool :=
  (decodeSLBlock4 0 0x03b0 1 == some c0B_03b0) &&
  (decodeSLBlock4 0 0x03b4 3 == some c0B_03b4) &&
  (decodeSLBlock4 0 0x03bc 1 == some c0B_03bc) &&
  (decodeSLBlock4 0 0x03c2 6 == some c0B_03c2) &&
  (decodeSLBlock4 0 0x03d4 3 == some c0B_03d4) &&
  (decodeSLBlock4 0 0x03dc 1 == some c0B_03dc) &&
  checkJalAt 0 0x031e .ra (354) 2 &&
  checkJalAt 0 0x032c .ra (240) 2 &&
  checkJalAt 0 0x0334 .ra (2084) 4 &&
  checkJalAt 0 0x033e .ra (518) 2 &&
  checkJalAt 0 0x0344 .ra (704) 2 &&
  checkJalAt 0 0x0348 .ra (272) 2 &&
  checkJalAt 0 0x034c .ra (248) 2 &&
  checkJalAt 0 0x0350 .ra (164) 2 &&
  checkJalAt 0 0x0354 .ra (200) 2 &&
  checkJalAt 0 0x035c .ra (2044) 2 &&
  checkJalAt 0 0x0360 .ra (128) 2 &&
  checkJalAt 0 0x0366 .ra (1410) 2 &&
  checkJalAt 0 0x0368 .ra (252) 2 &&
  checkJalAt 0 0x036c .ra (136) 2 &&
  checkJalAt 0 0x0370 .ra (132) 2 &&
  checkJalAt 0 0x0378 .ra (2016) 2 &&
  checkJalAt 0 0x037c .ra (220) 2 &&
  checkJalAt 0 0x0380 .ra (196) 2 &&
  checkJalAt 0 0x0384 .ra (152) 2
theorem c0_cert_madd1 : c0Chk_madd1 = true := by decide +kernel

noncomputable def c0Chk_madd2 : Bool :=
  checkJalAt 0 0x038a .ra (634) 2 &&
  checkJalAt 0 0x0392 .ra (434) 2 &&
  checkJalAt 0 0x039a .ra (426) 2 &&
  checkJalAt 0 0x03a2 .ra (418) 2 &&
  checkJalAt 0 0x03a6 .ra (118) 2 &&
  checkJalAt 0 0x03aa .ra (114) 2 &&
  checkJalAt 0 0x03ae .ra (70) 2 &&
  checkJalAt 0 0x03b2 .ra (66) 2 &&
  checkJalAt 0 0x03ba .ra (1950) 2 &&
  checkJalAt 0 0x03be .ra (34) 2 &&
  checkJalAt 0 0x03c0 .ra (164) 2 &&
  checkJalAt 0 0x03d2 .ra (180) 2 &&
  checkJalAt 0 0x03da .ra (172) 2 &&
  checkRetAt 0 0x03de 2
theorem c0_cert_madd2 : c0Chk_madd2 = true := by decide +kernel


end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
