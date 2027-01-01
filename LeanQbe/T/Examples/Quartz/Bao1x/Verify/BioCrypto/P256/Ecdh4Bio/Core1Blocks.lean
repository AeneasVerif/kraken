/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.StepBlockSound

/-!
# Core 1 Straight-Line `MiniOp4` Blocks & Kernel Decode Certs (`Ecdh4Bio.Core1Blocks`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

@[expose] public section

/-! ### `c1` `st1` blocks (29 SL, 35 ctrl) -/
def c1B_0000 : List (Nat × MiniOp4 × Nat) :=
  [(0x0000, .imm .lui .sp .x0 1, 4),
   (0x0004, .imm .addi .sp .sp (-480), 2)]
noncomputable def c1B_0006 : List (Nat × MiniOp4 × Nat) :=
  [(0x0006, .sw .x0 .sp 0, 2),
   (0x0008, .imm .addi .a3 .x0 1, 2),
   (0x000a, .bin .add .x27 .x0 .a3, 2)]
def c1B_0012 : List (Nat × MiniOp4 × Nat) := [(0x0012, .imm .addi .a3 .x0 4, 2)]
def c1B_0016 : List (Nat × MiniOp4 × Nat) := [(0x0016, .imm .addi .a0 .sp 288, 2)]
noncomputable def c1B_001a : List (Nat × MiniOp4 × Nat) :=
  [(0x001a, .imm .addi .a0 .sp 32, 2),
   (0x001c, .imm .addi .a1 .sp 288, 2)]
noncomputable def c1B_0022 : List (Nat × MiniOp4 × Nat) := [(0x0022, .imm .addi .a3 .x0 4, 2)]
def c1B_002a : List (Nat × MiniOp4 × Nat) := [(0x002a, .imm .addi .a0 .sp 320, 2)]
def c1B_0032 : List (Nat × MiniOp4 × Nat) := [(0x0032, .imm .addi .a0 .sp 352, 2)]
noncomputable def c1B_0036 : List (Nat × MiniOp4 × Nat) :=
  [(0x0036, .imm .addi .a0 .sp 352, 2),
   (0x0038, .imm .addi .a1 .sp 352, 2)]
noncomputable def c1B_003c : List (Nat × MiniOp4 × Nat) :=
  [(0x003c, .imm .addi .a0 .sp 288, 2),
   (0x003e, .imm .addi .a1 .sp 352, 2),
   (0x0040, .imm .addi .a2 .sp 320, 2)]
noncomputable def c1B_0044 : List (Nat × MiniOp4 × Nat) :=
  [(0x0044, .imm .addi .a0 .sp 288, 2),
   (0x0046, .imm .addi .a1 .sp 64, 2)]
noncomputable def c1B_004c : List (Nat × MiniOp4 × Nat) :=
  [(0x004c, .imm .addi .a0 .x0 2, 2),
   (0x004e, .sw .a0 .sp 4, 2)]
noncomputable def c1B_0050 : List (Nat × MiniOp4 × Nat) :=
  [(0x0050, .imm .addi .a0 .sp 352, 2),
   (0x0052, .imm .addi .a1 .sp 288, 2),
   (0x0054, .imm .addi .a2 .sp 320, 2)]
noncomputable def c1B_0058 : List (Nat × MiniOp4 × Nat) :=
  [(0x0058, .imm .addi .a0 .sp 384, 2),
   (0x005a, .imm .addi .a1 .sp 352, 2)]
noncomputable def c1B_0060 : List (Nat × MiniOp4 × Nat) := [(0x0060, .imm .addi .a3 .x0 4, 2)]
def c1B_0068 : List (Nat × MiniOp4 × Nat) := [(0x0068, .imm .addi .a3 .x0 8, 2)]
noncomputable def c1B_006c : List (Nat × MiniOp4 × Nat) := [(0x006c, .imm .addi .a0 .sp 384, 2)]
noncomputable def c1B_0070 : List (Nat × MiniOp4 × Nat) := [(0x0070, .imm .addi .a0 .sp 352, 2)]
def c1B_0074 : List (Nat × MiniOp4 × Nat) := [(0x0074, .imm .addi .a3 .x0 16, 2)]
noncomputable def c1B_0078 : List (Nat × MiniOp4 × Nat) := [(0x0078, .imm .addi .a0 .sp 320, 2)]
noncomputable def c1B_0080 : List (Nat × MiniOp4 × Nat) := [(0x0080, .imm .addi .a0 .sp 352, 2)]
noncomputable def c1B_0084 : List (Nat × MiniOp4 × Nat) := [(0x0084, .imm .addi .a3 .x0 64, 4)]
noncomputable def c1B_008a : List (Nat × MiniOp4 × Nat) := [(0x008a, .imm .addi .a0 .sp 384, 2)]
noncomputable def c1B_008e : List (Nat × MiniOp4 × Nat) := [(0x008e, .imm .addi .a0 .sp 320, 2)]
noncomputable def c1B_0092 : List (Nat × MiniOp4 × Nat) :=
  [(0x0092, .imm .addi .a0 .sp 352, 2),
   (0x0094, .imm .addi .a1 .sp 352, 2),
   (0x0096, .imm .addi .a2 .sp 384, 2)]
noncomputable def c1B_009a : List (Nat × MiniOp4 × Nat) :=
  [(0x009a, .imm .addi .a0 .sp 288, 2),
   (0x009c, .imm .addi .a1 .sp 352, 2)]
noncomputable def c1B_00a0 : List (Nat × MiniOp4 × Nat) :=
  [(0x00a0, .lw .a3 .sp 4, 2),
   (0x00a2, .imm .addi .a3 .a3 1, 2),
   (0x00a4, .imm .slli .a3 .a3 5, 2),
   (0x00a6, .bin .add .a1 .sp .a3, 4),
   (0x00aa, .imm .addi .a0 .sp 288, 2)]
def c1B_00ae : List (Nat × MiniOp4 × Nat) := [(0x00ae, .imm .addi .a3 .x0 128, 4)]
noncomputable def c1B_00b6 : List (Nat × MiniOp4 × Nat) :=
  [(0x00b6, .lw .a0 .sp 4, 2),
   (0x00b8, .imm .addi .a0 .a0 1, 2),
   (0x00ba, .sw .a0 .sp 4, 2),
   (0x00bc, .imm .addi .a1 .x0 8, 2)]
/-! ### `c1` `st2` blocks (23 SL, 32 ctrl) -/
noncomputable def c1B_00c6 : List (Nat × MiniOp4 × Nat) :=
  [(0x00c6, .imm .addi .a0 .x0 7, 2),
   (0x00c8, .sw .a0 .sp 4, 2)]
noncomputable def c1B_00ca : List (Nat × MiniOp4 × Nat) := [(0x00ca, .imm .addi .a3 .x0 4, 2)]
noncomputable def c1B_00d2 : List (Nat × MiniOp4 × Nat) := [(0x00d2, .imm .addi .a3 .x0 8, 2)]
noncomputable def c1B_00d6 : List (Nat × MiniOp4 × Nat) := [(0x00d6, .imm .addi .a3 .x0 32, 4)]
noncomputable def c1B_00dc : List (Nat × MiniOp4 × Nat) := [(0x00dc, .imm .addi .a3 .x0 64, 4)]
noncomputable def c1B_00e2 : List (Nat × MiniOp4 × Nat) := [(0x00e2, .imm .addi .a0 .sp 352, 2)]
noncomputable def c1B_00e6 : List (Nat × MiniOp4 × Nat) := [(0x00e6, .imm .addi .a0 .sp 352, 2)]
noncomputable def c1B_00ea : List (Nat × MiniOp4 × Nat) :=
  [(0x00ea, .lw .a3 .sp 4, 2),
   (0x00ec, .imm .addi .a3 .a3 1, 2),
   (0x00ee, .imm .slli .a3 .a3 5, 2),
   (0x00f0, .bin .add .a0 .sp .a3, 4)]
noncomputable def c1B_00fa : List (Nat × MiniOp4 × Nat) := [(0x00fa, .imm .addi .a0 .sp 352, 2)]
noncomputable def c1B_00fe : List (Nat × MiniOp4 × Nat) :=
  [(0x00fe, .lw .a3 .sp 4, 2),
   (0x0100, .imm .addi .a3 .a3 1, 2),
   (0x0102, .imm .slli .a3 .a3 5, 2),
   (0x0104, .bin .add .a0 .sp .a3, 4),
   (0x0108, .imm .addi .a1 .sp 352, 2)]
noncomputable def c1B_010c : List (Nat × MiniOp4 × Nat) := [(0x010c, .imm .addi .a3 .x0 128, 4)]
noncomputable def c1B_0114 : List (Nat × MiniOp4 × Nat) :=
  [(0x0114, .lw .a0 .sp 4, 2),
   (0x0116, .imm .addi .a0 .a0 (-1), 2),
   (0x0118, .sw .a0 .sp 4, 2)]
noncomputable def c1B_011e : List (Nat × MiniOp4 × Nat) :=
  [(0x011e, .fifoPop .a3 0, 2),
   (0x0120, .imm .addi .a0 .sp 32, 2),
   (0x0122, .imm .addi .a1 .sp 288, 2),
   (0x0124, .imm .addi .a2 .x0 8, 2)]
noncomputable def c1B_0126 : List (Nat × MiniOp4 × Nat) :=
  [(0x0126, .lw .a4 .a0 0, 2),
   (0x0128, .bin .and .a4 .a4 .a3, 2),
   (0x012a, .sw .a4 .a1 0, 2),
   (0x012c, .imm .addi .a0 .a0 4, 2),
   (0x012e, .imm .addi .a1 .a1 4, 2),
   (0x0130, .imm .addi .a2 .a2 (-1), 2)]
noncomputable def c1B_0136 : List (Nat × MiniOp4 × Nat) :=
  [(0x0136, .imm .addi .a0 .x0 63, 4),
   (0x013a, .sw .a0 .sp 4, 2)]
noncomputable def c1B_013c : List (Nat × MiniOp4 × Nat) :=
  [(0x013c, .imm .addi .a0 .x0 4, 2),
   (0x013e, .imm .addi .a1 .x0 1, 2)]
noncomputable def c1B_0144 : List (Nat × MiniOp4 × Nat) := [(0x0144, .lw .a0 .sp 4, 2)]
noncomputable def c1B_0148 : List (Nat × MiniOp4 × Nat) :=
  [(0x0148, .imm .addi .a0 .a0 (-1), 2),
   (0x014a, .sw .a0 .sp 4, 2)]
noncomputable def c1B_014e : List (Nat × MiniOp4 × Nat) :=
  [(0x014e, .imm .addi .a0 .sp 384, 2),
   (0x0150, .bin .add .a1 .x0 .a0, 2)]
noncomputable def c1B_0154 : List (Nat × MiniOp4 × Nat) := [(0x0154, .imm .addi .a0 .sp 384, 2)]
noncomputable def c1B_015a : List (Nat × MiniOp4 × Nat) :=
  [(0x015a, .fifoPush 2 .a0, 2),
   (0x015c, .imm .addi .a0 .sp 448, 2),
   (0x015e, .imm .addi .a1 .sp 288, 2)]
noncomputable def c1B_0164 : List (Nat × MiniOp4 × Nat) :=
  [(0x0164, .imm .addi .a0 .x0 1, 2),
   (0x0166, .imm .addi .a1 .x0 0, 2)]
noncomputable def c1B_016e : List (Nat × MiniOp4 × Nat) := [(0x016e, .imm .addi .a3 .x0 4, 2)]
/-! ### `c1` `dbl` blocks (25 SL, 28 ctrl) -/
noncomputable def c1B_0178 : List (Nat × MiniOp4 × Nat) :=
  [(0x0178, .sw .ra .sp 16, 2),
   (0x017a, .sw .a0 .sp 20, 2)]
noncomputable def c1B_017e : List (Nat × MiniOp4 × Nat) :=
  [(0x017e, .fifoPop .gp 0, 2),
   (0x0180, .fifoPop .a4 0, 2),
   (0x0182, .fifoPop .a5 0, 2),
   (0x0184, .sw .gp .sp 12, 2),
   (0x0186, .sw .a4 .sp 24, 2),
   (0x0188, .sw .a5 .sp 8, 2),
   (0x018a, .imm .addi .a0 .sp 288, 2)]
noncomputable def c1B_018e : List (Nat × MiniOp4 × Nat) :=
  [(0x018e, .imm .addi .a0 .sp 320, 2),
   (0x0190, .imm .addi .a1 .x0 8, 2)]
noncomputable def c1B_0196 : List (Nat × MiniOp4 × Nat) :=
  [(0x0196, .imm .addi .s0 .x0 1, 2),
   (0x0198, .imm .addi .s1 .sp 32, 2),
   (0x019a, .lw .gp .sp 12, 2)]
noncomputable def c1B_019c : List (Nat × MiniOp4 × Nat) :=
  [(0x019c, .bin .xor .a3 .s0 .gp, 4),
   (0x01a0, .imm .sltiu .a3 .a3 1, 4),
   (0x01a4, .bin .sub .t0 .x0 .a3, 4),
   (0x01a8, .imm .addi .a0 .sp 320, 2),
   (0x01aa, .bin .add .a1 .x0 .s1, 2)]
noncomputable def c1B_01ae : List (Nat × MiniOp4 × Nat) :=
  [(0x01ae, .imm .addi .s1 .s1 32, 4),
   (0x01b2, .imm .addi .s0 .s0 1, 2),
   (0x01b4, .imm .addi .a3 .x0 9, 2)]
noncomputable def c1B_01ba : List (Nat × MiniOp4 × Nat) :=
  [(0x01ba, .imm .addi .a0 .sp 320, 2),
   (0x01bc, .bin .add .a1 .x0 .a0, 2),
   (0x01be, .lw .a2 .sp 24, 2)]
noncomputable def c1B_01c4 : List (Nat × MiniOp4 × Nat) := [(0x01c4, .imm .addi .a0 .sp 288, 2)]
noncomputable def c1B_01ca : List (Nat × MiniOp4 × Nat) :=
  [(0x01ca, .imm .addi .a0 .sp 352, 2),
   (0x01cc, .imm .addi .a1 .sp 288, 2)]
noncomputable def c1B_01d0 : List (Nat × MiniOp4 × Nat) := [(0x01d0, .imm .addi .a3 .x0 4, 2)]
noncomputable def c1B_01d4 : List (Nat × MiniOp4 × Nat) := [(0x01d4, .imm .addi .a0 .sp 352, 2)]
noncomputable def c1B_01d8 : List (Nat × MiniOp4 × Nat) := [(0x01d8, .imm .addi .a0 .sp 352, 2)]
noncomputable def c1B_01e0 : List (Nat × MiniOp4 × Nat) := [(0x01e0, .imm .addi .a3 .x0 16, 2)]
noncomputable def c1B_01e4 : List (Nat × MiniOp4 × Nat) := [(0x01e4, .imm .addi .a0 .sp 384, 2)]
noncomputable def c1B_01e8 : List (Nat × MiniOp4 × Nat) := [(0x01e8, .imm .addi .a3 .x0 32, 4)]
def c1B_01f2 : List (Nat × MiniOp4 × Nat) := [(0x01f2, .imm .addi .a0 .sp 416, 2)]
noncomputable def c1B_01f6 : List (Nat × MiniOp4 × Nat) :=
  [(0x01f6, .imm .addi .a0 .sp 416, 2),
   (0x01f8, .imm .addi .a1 .sp 416, 2)]
noncomputable def c1B_01fc : List (Nat × MiniOp4 × Nat) :=
  [(0x01fc, .imm .addi .a0 .sp 288, 2),
   (0x01fe, .imm .addi .a1 .sp 416, 2),
   (0x0200, .imm .addi .a2 .sp 384, 2)]
noncomputable def c1B_0204 : List (Nat × MiniOp4 × Nat) := [(0x0204, .imm .addi .a3 .x0 64, 4)]
noncomputable def c1B_020a : List (Nat × MiniOp4 × Nat) :=
  [(0x020a, .lw .a3 .sp 20, 2),
   (0x020c, .imm .addi .a3 .a3 (-1), 2),
   (0x020e, .sw .a3 .sp 20, 2)]
noncomputable def c1B_0212 : List (Nat × MiniOp4 × Nat) := [(0x0212, .imm .addi .a0 .sp 288, 2)]
noncomputable def c1B_0216 : List (Nat × MiniOp4 × Nat) := [(0x0216, .imm .addi .a3 .x0 128, 4)]
noncomputable def c1B_021e : List (Nat × MiniOp4 × Nat) := [(0x021e, .lw .a3 .sp 20, 2)]
noncomputable def c1B_0222 : List (Nat × MiniOp4 × Nat) := [(0x0222, .lw .ra .sp 16, 2)]
def c1B_0226 : List (Nat × MiniOp4 × Nat) := [(0x0226, .nop, 2)]
/-! ### `c1` `madd` blocks (21 SL, 25 ctrl) -/
noncomputable def c1B_0228 : List (Nat × MiniOp4 × Nat) :=
  [(0x0228, .sw .ra .sp 16, 2),
   (0x022a, .imm .addi .a0 .sp 288, 2),
   (0x022c, .imm .addi .a1 .sp 448, 2)]
noncomputable def c1B_0230 : List (Nat × MiniOp4 × Nat) :=
  [(0x0230, .fifoPop .a3 0, 2),
   (0x0232, .sw .a3 .sp 12, 2)]
noncomputable def c1B_0238 : List (Nat × MiniOp4 × Nat) := [(0x0238, .imm .addi .a3 .x0 4, 2)]
noncomputable def c1B_023c : List (Nat × MiniOp4 × Nat) := [(0x023c, .imm .addi .a0 .sp 320, 2)]
noncomputable def c1B_0244 : List (Nat × MiniOp4 × Nat) := [(0x0244, .imm .addi .a0 .sp 352, 2)]
noncomputable def c1B_0248 : List (Nat × MiniOp4 × Nat) :=
  [(0x0248, .imm .addi .a0 .sp 384, 2),
   (0x024a, .imm .addi .a1 .sp 352, 2),
   (0x024c, .imm .addi .a2 .sp 288, 2)]
noncomputable def c1B_0250 : List (Nat × MiniOp4 × Nat) :=
  [(0x0250, .imm .addi .a0 .sp 352, 2),
   (0x0252, .imm .addi .a1 .sp 384, 2)]
noncomputable def c1B_025c : List (Nat × MiniOp4 × Nat) := [(0x025c, .imm .addi .a3 .x0 4, 2)]
noncomputable def c1B_0260 : List (Nat × MiniOp4 × Nat) := [(0x0260, .imm .addi .a0 .sp 352, 2)]
noncomputable def c1B_0264 : List (Nat × MiniOp4 × Nat) := [(0x0264, .imm .addi .a0 .sp 384, 2)]
noncomputable def c1B_0268 : List (Nat × MiniOp4 × Nat) := [(0x0268, .imm .addi .a0 .sp 288, 2)]
noncomputable def c1B_0270 : List (Nat × MiniOp4 × Nat) := [(0x0270, .imm .addi .a0 .sp 416, 2)]
noncomputable def c1B_0274 : List (Nat × MiniOp4 × Nat) := [(0x0274, .imm .addi .a3 .x0 32, 4)]
noncomputable def c1B_027a : List (Nat × MiniOp4 × Nat) := [(0x027a, .imm .addi .a0 .sp 352, 2)]
noncomputable def c1B_027e : List (Nat × MiniOp4 × Nat) :=
  [(0x027e, .imm .addi .a0 .sp 416, 2),
   (0x0280, .imm .addi .a1 .sp 416, 2),
   (0x0282, .imm .addi .a2 .sp 352, 2)]
noncomputable def c1B_0286 : List (Nat × MiniOp4 × Nat) :=
  [(0x0286, .imm .addi .a0 .sp 288, 2),
   (0x0288, .imm .addi .a1 .sp 416, 2)]
noncomputable def c1B_028c : List (Nat × MiniOp4 × Nat) := [(0x028c, .imm .addi .a3 .x0 128, 4)]
noncomputable def c1B_0294 : List (Nat × MiniOp4 × Nat) :=
  [(0x0294, .lw .a3 .sp 12, 2),
   (0x0296, .lw .a4 .sp 8, 2),
   (0x0298, .imm .xori .a5 .a4 (-1), 4),
   (0x029c, .bin .and .t0 .a3 .a5, 4),
   (0x02a0, .imm .addi .a0 .sp 288, 2),
   (0x02a2, .imm .addi .a1 .sp 320, 2)]
noncomputable def c1B_02a6 : List (Nat × MiniOp4 × Nat) :=
  [(0x02a6, .lw .t0 .sp 8, 2),
   (0x02a8, .imm .addi .a0 .sp 288, 2),
   (0x02aa, .imm .addi .a1 .sp 448, 2)]
noncomputable def c1B_02ae : List (Nat × MiniOp4 × Nat) := [(0x02ae, .lw .ra .sp 16, 2)]
def c1B_02b2 : List (Nat × MiniOp4 × Nat) := [(0x02b2, .nop, 2)]
/-! ### `c1` `sg` blocks (15 SL, 12 ctrl) -/
noncomputable def c1B_02b4 : List (Nat × MiniOp4 × Nat) :=
  [(0x02b4, .sw .ra .sp 16, 2),
   (0x02b6, .imm .addi .a0 .sp 388, 2)]
noncomputable def c1B_02ba : List (Nat × MiniOp4 × Nat) :=
  [(0x02ba, .sw .x0 .sp 420, 4),
   (0x02be, .lw .a3 .sp 388, 4),
   (0x02c2, .fifoPush 2 .a3, 2),
   (0x02c4, .imm .addi .a0 .sp 352, 2),
   (0x02c6, .imm .addi .a3 .x0 (-1), 2),
   (0x02c8, .sw .a3 .a0 0, 2),
   (0x02ca, .sw .a3 .a0 4, 2),
   (0x02cc, .sw .a3 .a0 8, 2),
   (0x02ce, .sw .x0 .a0 12, 4)]
noncomputable def c1B_02d2 : List (Nat × MiniOp4 × Nat) :=
  [(0x02d2, .sw .x0 .a0 16, 4),
   (0x02d6, .sw .x0 .a0 20, 4),
   (0x02da, .imm .addi .a4 .x0 1, 2),
   (0x02dc, .sw .a4 .a0 24, 2),
   (0x02de, .sw .a3 .a0 28, 2),
   (0x02e0, .sw .x0 .a0 32, 4),
   (0x02e4, .imm .addi .a3 .x0 20, 2),
   (0x02e6, .sw .a3 .sp 4, 2)]
noncomputable def c1B_02e8 : List (Nat × MiniOp4 × Nat) :=
  [(0x02e8, .fifoPop .s0 3, 2),
   (0x02ea, .fifoPop .s1 3, 2),
   (0x02ec, .lw .t0 .sp 4, 2),
   (0x02ee, .imm .addi .t0 .t0 (-1), 2),
   (0x02f0, .sw .t0 .sp 4, 2)]
noncomputable def c1B_02f6 : List (Nat × MiniOp4 × Nat) :=
  [(0x02f6, .fifoPop .a3 3, 2),
   (0x02f8, .fifoPop .a4 3, 2),
   (0x02fa, .sw .s0 .sp 8, 2),
   (0x02fc, .sw .s1 .sp 12, 2),
   (0x02fe, .sw .a3 .sp 20, 2),
   (0x0300, .sw .a4 .sp 24, 2),
   (0x0302, .imm .addi .a1 .sp 352, 2),
   (0x0304, .imm .addi .a2 .sp 388, 2)]
noncomputable def c1B_030a : List (Nat × MiniOp4 × Nat) :=
  [(0x030a, .fifoPush 2 .a3, 2),
   (0x030c, .lw .s0 .sp 20, 2),
   (0x030e, .lw .s1 .sp 24, 2)]
noncomputable def c1B_0314 : List (Nat × MiniOp4 × Nat) :=
  [(0x0314, .fifoPush 2 .a3, 2),
   (0x0316, .lw .t0 .sp 4, 2),
   (0x0318, .imm .addi .t1 .t0 1, 4),
   (0x031c, .imm .addi .a4 .x0 2, 2)]
noncomputable def c1B_0322 : List (Nat × MiniOp4 × Nat) := [(0x0322, .imm .addi .t1 .x0 2, 2)]
noncomputable def c1B_0324 : List (Nat × MiniOp4 × Nat) := [(0x0324, .imm .addi .a4 .x0 8, 2)]
noncomputable def c1B_032a : List (Nat × MiniOp4 × Nat) := [(0x032a, .imm .addi .t1 .x0 8, 2)]
noncomputable def c1B_032c : List (Nat × MiniOp4 × Nat) :=
  [(0x032c, .sw .t1 .sp 28, 2),
   (0x032e, .lw .s0 .sp 8, 2),
   (0x0330, .lw .s1 .sp 12, 2),
   (0x0332, .imm .addi .a0 .sp 424, 2),
   (0x0334, .imm .addi .a1 .sp 352, 2),
   (0x0336, .imm .addi .a2 .sp 388, 2)]
noncomputable def c1B_033c : List (Nat × MiniOp4 × Nat) :=
  [(0x033c, .lw .t1 .sp 28, 2),
   (0x033e, .lw .s0 .sp 20, 2),
   (0x0340, .lw .s1 .sp 24, 2),
   (0x0342, .imm .addi .a0 .sp 388, 2),
   (0x0344, .imm .addi .a1 .sp 352, 2),
   (0x0346, .bin .add .a2 .x0 .a0, 2)]
noncomputable def c1B_034c : List (Nat × MiniOp4 × Nat) :=
  [(0x034c, .imm .addi .a0 .sp 424, 2),
   (0x034e, .imm .addi .a1 .sp 352, 2),
   (0x0350, .lw .a2 .sp 28, 2),
   (0x0352, .imm .addi .a2 .a2 1, 2)]
noncomputable def c1B_035a : List (Nat × MiniOp4 × Nat) :=
  [(0x035a, .imm .addi .t1 .x0 2, 2),
   (0x035c, .imm .addi .a0 .sp 424, 2),
   (0x035e, .imm .addi .a1 .sp 352, 2),
   (0x0360, .imm .addi .a2 .sp 388, 2)]
noncomputable def c1B_0366 : List (Nat × MiniOp4 × Nat) :=
  [(0x0366, .fifoPush 2 .a5, 2),
   (0x0368, .lw .ra .sp 16, 2)]

noncomputable def c1Chk_st10 : Bool :=
  (decodeSLBlock4 1 0x0000 2 == some c1B_0000) &&
  (decodeSLBlock4 1 0x0006 3 == some c1B_0006) &&
  (decodeSLBlock4 1 0x0012 1 == some c1B_0012) &&
  (decodeSLBlock4 1 0x0016 1 == some c1B_0016) &&
  (decodeSLBlock4 1 0x001a 2 == some c1B_001a) &&
  (decodeSLBlock4 1 0x0022 1 == some c1B_0022) &&
  (decodeSLBlock4 1 0x002a 1 == some c1B_002a) &&
  (decodeSLBlock4 1 0x0032 1 == some c1B_0032) &&
  (decodeSLBlock4 1 0x0036 2 == some c1B_0036) &&
  (decodeSLBlock4 1 0x003c 3 == some c1B_003c) &&
  (decodeSLBlock4 1 0x0044 2 == some c1B_0044) &&
  (decodeSLBlock4 1 0x004c 2 == some c1B_004c) &&
  (decodeSLBlock4 1 0x0050 3 == some c1B_0050) &&
  (decodeSLBlock4 1 0x0058 2 == some c1B_0058) &&
  (decodeSLBlock4 1 0x0060 1 == some c1B_0060) &&
  (decodeSLBlock4 1 0x0068 1 == some c1B_0068) &&
  (decodeSLBlock4 1 0x006c 1 == some c1B_006c) &&
  (decodeSLBlock4 1 0x0070 1 == some c1B_0070) &&
  (decodeSLBlock4 1 0x0074 1 == some c1B_0074) &&
  (decodeSLBlock4 1 0x0078 1 == some c1B_0078) &&
  (decodeSLBlock4 1 0x0080 1 == some c1B_0080) &&
  (decodeSLBlock4 1 0x0084 1 == some c1B_0084) &&
  (decodeSLBlock4 1 0x008a 1 == some c1B_008a) &&
  (decodeSLBlock4 1 0x008e 1 == some c1B_008e) &&
  (decodeSLBlock4 1 0x0092 3 == some c1B_0092)
theorem c1_cert_st10 : c1Chk_st10 = true := by decide +kernel

noncomputable def c1Chk_st11 : Bool :=
  (decodeSLBlock4 1 0x009a 2 == some c1B_009a) &&
  (decodeSLBlock4 1 0x00a0 5 == some c1B_00a0) &&
  (decodeSLBlock4 1 0x00ae 1 == some c1B_00ae) &&
  (decodeSLBlock4 1 0x00b6 4 == some c1B_00b6) &&
  checkEvWaitAt 1 0x000c .a3 2 &&
  checkJalAt 1 0x000e .ra (2958) 4 &&
  checkJalAt 1 0x0014 .ra (956) 2 &&
  checkJalAt 1 0x0018 .ra (932) 2 &&
  checkJalAt 1 0x001e .ra (1406) 2 &&
  checkJalAt 1 0x0020 .ra (996) 2 &&
  checkJalAt 1 0x0024 .ra (940) 2 &&
  checkJalAt 1 0x0026 .ra (2934) 4 &&
  checkJalAt 1 0x002c .ra (912) 2 &&
  checkJalAt 1 0x002e .ra (2926) 4 &&
  checkJalAt 1 0x0034 .ra (864) 2 &&
  checkJalAt 1 0x003a .ra (1466) 2 &&
  checkJalAt 1 0x0042 .ra (1178) 2 &&
  checkJalAt 1 0x0048 .ra (976) 2 &&
  checkJalAt 1 0x004a .ra (954) 2 &&
  checkJalAt 1 0x0056 .ra (1158) 2 &&
  checkJalAt 1 0x005c .ra (2256) 4 &&
  checkJalAt 1 0x0062 .ra (878) 2 &&
  checkJalAt 1 0x0064 .ra (2872) 4 &&
  checkJalAt 1 0x006a .ra (870) 2 &&
  checkJalAt 1 0x006e .ra (766) 2
theorem c1_cert_st11 : c1Chk_st11 = true := by decide +kernel

noncomputable def c1Chk_st12 : Bool :=
  checkJalAt 1 0x0072 .ra (762) 2 &&
  checkJalAt 1 0x0076 .ra (858) 2 &&
  checkJalAt 1 0x007a .ra (774) 2 &&
  checkJalAt 1 0x007c .ra (2848) 4 &&
  checkJalAt 1 0x0082 .ra (786) 2 &&
  checkJalAt 1 0x0088 .ra (840) 2 &&
  checkJalAt 1 0x008c .ra (796) 2 &&
  checkJalAt 1 0x0090 .ra (812) 2 &&
  checkJalAt 1 0x0098 .ra (1092) 2 &&
  checkJalAt 1 0x009e .ra (1366) 2 &&
  checkJalAt 1 0x00ac .ra (876) 2 &&
  checkJalAt 1 0x00b2 .ra (810) 2 &&
  checkJalAt 1 0x00b4 .ra (820) 2 &&
  checkBranchAt 1 0x00be 2 .a0 .a1 (-110) 4
theorem c1_cert_st12 : c1Chk_st12 = true := by decide +kernel

noncomputable def c1Chk_st20 : Bool :=
  (decodeSLBlock4 1 0x00c6 2 == some c1B_00c6) &&
  (decodeSLBlock4 1 0x00ca 1 == some c1B_00ca) &&
  (decodeSLBlock4 1 0x00d2 1 == some c1B_00d2) &&
  (decodeSLBlock4 1 0x00d6 1 == some c1B_00d6) &&
  (decodeSLBlock4 1 0x00dc 1 == some c1B_00dc) &&
  (decodeSLBlock4 1 0x00e2 1 == some c1B_00e2) &&
  (decodeSLBlock4 1 0x00e6 1 == some c1B_00e6) &&
  (decodeSLBlock4 1 0x00ea 4 == some c1B_00ea) &&
  (decodeSLBlock4 1 0x00fa 1 == some c1B_00fa) &&
  (decodeSLBlock4 1 0x00fe 5 == some c1B_00fe) &&
  (decodeSLBlock4 1 0x010c 1 == some c1B_010c) &&
  (decodeSLBlock4 1 0x0114 3 == some c1B_0114) &&
  (decodeSLBlock4 1 0x011e 4 == some c1B_011e) &&
  (decodeSLBlock4 1 0x0126 6 == some c1B_0126) &&
  (decodeSLBlock4 1 0x0136 2 == some c1B_0136) &&
  (decodeSLBlock4 1 0x013c 2 == some c1B_013c) &&
  (decodeSLBlock4 1 0x0144 1 == some c1B_0144) &&
  (decodeSLBlock4 1 0x0148 2 == some c1B_0148) &&
  (decodeSLBlock4 1 0x014e 2 == some c1B_014e) &&
  (decodeSLBlock4 1 0x0154 1 == some c1B_0154) &&
  (decodeSLBlock4 1 0x015a 3 == some c1B_015a) &&
  (decodeSLBlock4 1 0x0164 2 == some c1B_0164) &&
  (decodeSLBlock4 1 0x016e 1 == some c1B_016e) &&
  checkJalAt 1 0x00c2 .ra (498) 2 &&
  checkJalAt 1 0x00c4 .ra (832) 2
theorem c1_cert_st20 : c1Chk_st20 = true := by decide +kernel

noncomputable def c1Chk_st21 : Bool :=
  checkJalAt 1 0x00cc .ra (772) 2 &&
  checkJalAt 1 0x00ce .ra (2766) 4 &&
  checkJalAt 1 0x00d4 .ra (764) 2 &&
  checkJalAt 1 0x00da .ra (770) 2 &&
  checkJalAt 1 0x00e0 .ra (752) 2 &&
  checkJalAt 1 0x00e4 .ra (688) 2 &&
  checkJalAt 1 0x00e8 .ra (644) 2 &&
  checkJalAt 1 0x00f4 .ra (632) 2 &&
  checkJalAt 1 0x00f6 .ra (2726) 4 &&
  checkJalAt 1 0x00fc .ra (664) 2 &&
  checkJalAt 1 0x010a .ra (1170) 2 &&
  checkJalAt 1 0x0110 .ra (716) 2 &&
  checkJalAt 1 0x0112 .ra (726) 2 &&
  checkBranchAt 1 0x011a 2 .x0 .a0 (-80) 4 &&
  checkBranchAt 1 0x0132 1 .a2 .x0 (-12) 2 &&
  checkJalAt 1 0x0134 .ra (720) 2 &&
  checkJalAt 1 0x0140 .ra (56) 2 &&
  checkJalAt 1 0x0142 .ra (230) 2 &&
  checkBranchAt 1 0x0146 0 .a0 .x0 (8) 2 &&
  checkJalAt 1 0x014c .x0 (-16) 2 &&
  checkJalAt 1 0x0152 .ra (1098) 2 &&
  checkJalAt 1 0x0156 .ra (2930) 4 &&
  checkJalAt 1 0x0160 .ra (696) 2 &&
  checkJalAt 1 0x0162 .ra (674) 2 &&
  checkJalAt 1 0x0168 .ra (16) 2
theorem c1_cert_st21 : c1Chk_st21 = true := by decide +kernel

noncomputable def c1Chk_st22 : Bool :=
  checkJalAt 1 0x016a .ra (330) 2 &&
  checkJalAt 1 0x016c .ra (664) 2 &&
  checkJalAt 1 0x0170 .ra (608) 2 &&
  checkJalAt 1 0x0172 .ra (2602) 4 &&
  checkJalAt 1 0x0176 .x0 0 2
theorem c1_cert_st22 : c1Chk_st22 = true := by decide +kernel

noncomputable def c1Chk_dbl0 : Bool :=
  (decodeSLBlock4 1 0x0178 2 == some c1B_0178) &&
  (decodeSLBlock4 1 0x017e 7 == some c1B_017e) &&
  (decodeSLBlock4 1 0x018e 2 == some c1B_018e) &&
  (decodeSLBlock4 1 0x0196 3 == some c1B_0196) &&
  (decodeSLBlock4 1 0x019c 5 == some c1B_019c) &&
  (decodeSLBlock4 1 0x01ae 3 == some c1B_01ae) &&
  (decodeSLBlock4 1 0x01ba 3 == some c1B_01ba) &&
  (decodeSLBlock4 1 0x01c4 1 == some c1B_01c4) &&
  (decodeSLBlock4 1 0x01ca 2 == some c1B_01ca) &&
  (decodeSLBlock4 1 0x01d0 1 == some c1B_01d0) &&
  (decodeSLBlock4 1 0x01d4 1 == some c1B_01d4) &&
  (decodeSLBlock4 1 0x01d8 1 == some c1B_01d8) &&
  (decodeSLBlock4 1 0x01e0 1 == some c1B_01e0) &&
  (decodeSLBlock4 1 0x01e4 1 == some c1B_01e4) &&
  (decodeSLBlock4 1 0x01e8 1 == some c1B_01e8) &&
  (decodeSLBlock4 1 0x01f2 1 == some c1B_01f2) &&
  (decodeSLBlock4 1 0x01f6 2 == some c1B_01f6) &&
  (decodeSLBlock4 1 0x01fc 3 == some c1B_01fc) &&
  (decodeSLBlock4 1 0x0204 1 == some c1B_0204) &&
  (decodeSLBlock4 1 0x020a 3 == some c1B_020a) &&
  (decodeSLBlock4 1 0x0212 1 == some c1B_0212) &&
  (decodeSLBlock4 1 0x0216 1 == some c1B_0216) &&
  (decodeSLBlock4 1 0x021e 1 == some c1B_021e) &&
  (decodeSLBlock4 1 0x0222 1 == some c1B_0222) &&
  (decodeSLBlock4 1 0x0226 1 == some c1B_0226)
theorem c1_cert_dbl0 : c1Chk_dbl0 = true := by decide +kernel

noncomputable def c1Chk_dbl1 : Bool :=
  checkBranchAt 1 0x017c 0 .a1 .x0 (72) 2 &&
  checkJalAt 1 0x018c .ra (480) 2 &&
  checkJalAt 1 0x0192 .ra (2858) 4 &&
  checkJalAt 1 0x01ac .ra (626) 2 &&
  checkBranchAt 1 0x01b6 2 .s0 .a3 (-26) 4 &&
  checkJalAt 1 0x01c0 .ra (1256) 2 &&
  checkJalAt 1 0x01c2 .x0 (6) 2 &&
  checkJalAt 1 0x01c6 .ra (422) 2 &&
  checkJalAt 1 0x01c8 .ra (544) 2 &&
  checkJalAt 1 0x01ce .ra (1886) 2 &&
  checkJalAt 1 0x01d2 .ra (510) 2 &&
  checkJalAt 1 0x01d6 .ra (426) 2 &&
  checkJalAt 1 0x01da .ra (402) 2 &&
  checkJalAt 1 0x01dc .ra (2496) 4 &&
  checkJalAt 1 0x01e2 .ra (494) 2 &&
  checkJalAt 1 0x01e6 .ra (470) 2 &&
  checkJalAt 1 0x01ec .ra (496) 2 &&
  checkJalAt 1 0x01ee .ra (2478) 4 &&
  checkJalAt 1 0x01f4 .ra (416) 2 &&
  checkJalAt 1 0x01fa .ra (1018) 2 &&
  checkJalAt 1 0x0202 .ra (730) 2 &&
  checkJalAt 1 0x0208 .ra (456) 2 &&
  checkBranchAt 1 0x0210 0 .a3 .x0 (6) 2 &&
  checkJalAt 1 0x0214 .ra (364) 2 &&
  checkJalAt 1 0x021a .ra (450) 2
theorem c1_cert_dbl1 : c1Chk_dbl1 = true := by decide +kernel

noncomputable def c1Chk_dbl2 : Bool :=
  checkJalAt 1 0x021c .ra (460) 2 &&
  checkBranchAt 1 0x0220 1 .a3 .x0 (-86) 2 &&
  checkRetAt 1 0x0224 2
theorem c1_cert_dbl2 : c1Chk_dbl2 = true := by decide +kernel

noncomputable def c1Chk_madd0 : Bool :=
  (decodeSLBlock4 1 0x0228 3 == some c1B_0228) &&
  (decodeSLBlock4 1 0x0230 2 == some c1B_0230) &&
  (decodeSLBlock4 1 0x0238 1 == some c1B_0238) &&
  (decodeSLBlock4 1 0x023c 1 == some c1B_023c) &&
  (decodeSLBlock4 1 0x0244 1 == some c1B_0244) &&
  (decodeSLBlock4 1 0x0248 3 == some c1B_0248) &&
  (decodeSLBlock4 1 0x0250 2 == some c1B_0250) &&
  (decodeSLBlock4 1 0x025c 1 == some c1B_025c) &&
  (decodeSLBlock4 1 0x0260 1 == some c1B_0260) &&
  (decodeSLBlock4 1 0x0264 1 == some c1B_0264) &&
  (decodeSLBlock4 1 0x0268 1 == some c1B_0268) &&
  (decodeSLBlock4 1 0x0270 1 == some c1B_0270) &&
  (decodeSLBlock4 1 0x0274 1 == some c1B_0274) &&
  (decodeSLBlock4 1 0x027a 1 == some c1B_027a) &&
  (decodeSLBlock4 1 0x027e 3 == some c1B_027e) &&
  (decodeSLBlock4 1 0x0286 2 == some c1B_0286) &&
  (decodeSLBlock4 1 0x028c 1 == some c1B_028c) &&
  (decodeSLBlock4 1 0x0294 6 == some c1B_0294) &&
  (decodeSLBlock4 1 0x02a6 3 == some c1B_02a6) &&
  (decodeSLBlock4 1 0x02ae 1 == some c1B_02ae) &&
  (decodeSLBlock4 1 0x02b2 1 == some c1B_02b2) &&
  checkJalAt 1 0x022e .ra (490) 2 &&
  checkJalAt 1 0x0234 .ra (2408) 4 &&
  checkJalAt 1 0x023a .ra (406) 2 &&
  checkJalAt 1 0x023e .ra (302) 2
theorem c1_cert_madd0 : c1Chk_madd0 = true := by decide +kernel

noncomputable def c1Chk_madd1 : Bool :=
  checkJalAt 1 0x0240 .ra (2396) 4 &&
  checkJalAt 1 0x0246 .ra (334) 2 &&
  checkJalAt 1 0x024e .ra (654) 2 &&
  checkJalAt 1 0x0254 .ra (1752) 2 &&
  checkJalAt 1 0x0256 .ra (402) 2 &&
  checkJalAt 1 0x0258 .ra (2372) 4 &&
  checkJalAt 1 0x025e .ra (370) 2 &&
  checkJalAt 1 0x0262 .ra (266) 2 &&
  checkJalAt 1 0x0266 .ra (262) 2 &&
  checkJalAt 1 0x026a .ra (258) 2 &&
  checkJalAt 1 0x026c .ra (2352) 4 &&
  checkJalAt 1 0x0272 .ra (290) 2 &&
  checkJalAt 1 0x0278 .ra (344) 2 &&
  checkJalAt 1 0x027c .ra (300) 2 &&
  checkJalAt 1 0x0284 .ra (600) 2 &&
  checkJalAt 1 0x028a .ra (874) 2 &&
  checkJalAt 1 0x0290 .ra (332) 2 &&
  checkJalAt 1 0x0292 .ra (342) 2 &&
  checkJalAt 1 0x02a4 .ra (378) 2 &&
  checkJalAt 1 0x02ac .ra (370) 2 &&
  checkRetAt 1 0x02b0 2
theorem c1_cert_madd1 : c1Chk_madd1 = true := by decide +kernel

noncomputable def c1Chk_sg0 : Bool :=
  (decodeSLBlock4 1 0x02b4 2 == some c1B_02b4) &&
  (decodeSLBlock4 1 0x02ba 9 == some c1B_02ba) &&
  (decodeSLBlock4 1 0x02d2 8 == some c1B_02d2) &&
  (decodeSLBlock4 1 0x02e8 5 == some c1B_02e8) &&
  (decodeSLBlock4 1 0x02f6 8 == some c1B_02f6) &&
  (decodeSLBlock4 1 0x030a 3 == some c1B_030a) &&
  (decodeSLBlock4 1 0x0314 4 == some c1B_0314) &&
  (decodeSLBlock4 1 0x0322 1 == some c1B_0322) &&
  (decodeSLBlock4 1 0x0324 1 == some c1B_0324) &&
  (decodeSLBlock4 1 0x032a 1 == some c1B_032a) &&
  (decodeSLBlock4 1 0x032c 6 == some c1B_032c) &&
  (decodeSLBlock4 1 0x033c 6 == some c1B_033c) &&
  (decodeSLBlock4 1 0x034c 4 == some c1B_034c) &&
  (decodeSLBlock4 1 0x035a 4 == some c1B_035a) &&
  (decodeSLBlock4 1 0x0366 2 == some c1B_0366) &&
  checkJalAt 1 0x02b8 .ra (220) 2 &&
  checkBranchAt 1 0x02f2 0 .t0 .x0 (104) 4 &&
  checkJalAt 1 0x0306 .ra (2522) 4 &&
  checkJalAt 1 0x0310 .ra (2512) 4 &&
  checkBranchAt 1 0x031e 3 .t1 .a4 (6) 4 &&
  checkBranchAt 1 0x0326 3 .a4 .t1 (6) 4 &&
  checkJalAt 1 0x0338 .ra (2552) 4 &&
  checkJalAt 1 0x0348 .ra (2536) 4 &&
  checkJalAt 1 0x0354 .ra (2368) 4 &&
  checkJalAt 1 0x0358 .x0 (-112) 2
theorem c1_cert_sg0 : c1Chk_sg0 = true := by decide +kernel

noncomputable def c1Chk_sg1 : Bool :=
  checkJalAt 1 0x0362 .ra (2510) 4 &&
  checkRetAt 1 0x036a 2
theorem c1_cert_sg1 : c1Chk_sg1 = true := by decide +kernel


end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
