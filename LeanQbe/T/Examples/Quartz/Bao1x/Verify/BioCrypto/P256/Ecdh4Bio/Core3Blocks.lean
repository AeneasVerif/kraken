/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.StepBlockSound

/-!
# Core 3 Straight-Line `MiniOp4` Blocks & Kernel Decode Certs (`Ecdh4Bio.Core3Blocks`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

@[expose] public section

/-! ### `c3` `st1` blocks (30 SL, 32 ctrl) -/
def c3B_0000 : List (Nat × MiniOp4 × Nat) :=
  [(0x0000, .imm .lui .sp .x0 1, 4),
   (0x0004, .imm .addi .sp .sp (-416), 2)]
noncomputable def c3B_0006 : List (Nat × MiniOp4 × Nat) :=
  [(0x0006, .sw .x0 .sp 0, 2),
   (0x0008, .imm .addi .a3 .x0 1, 2),
   (0x000a, .bin .add .x27 .x0 .a3, 2)]
def c3B_000e : List (Nat × MiniOp4 × Nat) :=
  [(0x000e, .nop, 2),
   (0x0010, .imm .addi .a0 .sp 352, 2)]
noncomputable def c3B_0014 : List (Nat × MiniOp4 × Nat) :=
  [(0x0014, .imm .addi .a0 .sp 224, 2),
   (0x0016, .imm .addi .a1 .sp 352, 2),
   (0x0018, .imm .auipc .a2 .x0 1, 4),
   (0x001c, .imm .addi .a2 .a2 (-660), 4)]
noncomputable def c3B_0024 : List (Nat × MiniOp4 × Nat) :=
  [(0x0024, .imm .addi .a0 .sp 224, 2),
   (0x0026, .imm .addi .a1 .sp 224, 2),
   (0x0028, .bin .add .a2 .x0 .a1, 2)]
noncomputable def c3B_002c : List (Nat × MiniOp4 × Nat) := [(0x002c, .imm .addi .a0 .sp 224, 2)]
def c3B_0030 : List (Nat × MiniOp4 × Nat) := [(0x0030, .imm .addi .a3 .x0 4, 2)]
noncomputable def c3B_0036 : List (Nat × MiniOp4 × Nat) :=
  [(0x0036, .imm .addi .a0 .sp 352, 2),
   (0x0038, .imm .addi .a1 .sp 224, 2)]
noncomputable def c3B_003e : List (Nat × MiniOp4 × Nat) :=
  [(0x003e, .imm .addi .a0 .sp 384, 2),
   (0x0040, .imm .addi .a1 .sp 352, 2)]
noncomputable def c3B_0046 : List (Nat × MiniOp4 × Nat) := [(0x0046, .imm .addi .a0 .sp 352, 2)]
noncomputable def c3B_004a : List (Nat × MiniOp4 × Nat) := [(0x004a, .imm .addi .a0 .sp 384, 2)]
noncomputable def c3B_004e : List (Nat × MiniOp4 × Nat) := [(0x004e, .imm .addi .a3 .x0 4, 2)]
noncomputable def c3B_0054 : List (Nat × MiniOp4 × Nat) := [(0x0054, .sw .x0 .sp 4, 2)]
noncomputable def c3B_0056 : List (Nat × MiniOp4 × Nat) :=
  [(0x0056, .lw .a3 .sp 4, 2),
   (0x0058, .imm .addi .a3 .a3 1, 2),
   (0x005a, .imm .slli .a3 .a3 5, 2),
   (0x005c, .bin .add .a0 .sp .a3, 4)]
noncomputable def c3B_0062 : List (Nat × MiniOp4 × Nat) := [(0x0062, .imm .addi .a0 .sp 384, 2)]
noncomputable def c3B_0066 : List (Nat × MiniOp4 × Nat) :=
  [(0x0066, .lw .a3 .sp 4, 2),
   (0x0068, .imm .addi .a3 .a3 1, 2),
   (0x006a, .imm .slli .a3 .a3 5, 2),
   (0x006c, .bin .add .a2 .sp .a3, 4),
   (0x0070, .imm .addi .a0 .sp 224, 2),
   (0x0072, .imm .addi .a1 .sp 224, 2)]
noncomputable def c3B_0078 : List (Nat × MiniOp4 × Nat) := [(0x0078, .imm .addi .a3 .x0 4, 2)]
noncomputable def c3B_007c : List (Nat × MiniOp4 × Nat) := [(0x007c, .imm .addi .a0 .sp 352, 2)]
noncomputable def c3B_0080 : List (Nat × MiniOp4 × Nat) :=
  [(0x0080, .imm .addi .a0 .sp 320, 2),
   (0x0082, .imm .addi .a1 .sp 384, 2),
   (0x0084, .imm .addi .a2 .sp 352, 2)]
noncomputable def c3B_008a : List (Nat × MiniOp4 × Nat) := [(0x008a, .imm .addi .a0 .sp 320, 2)]
def c3B_008e : List (Nat × MiniOp4 × Nat) := [(0x008e, .imm .addi .a3 .x0 8, 2)]
noncomputable def c3B_0092 : List (Nat × MiniOp4 × Nat) := [(0x0092, .imm .addi .a0 .sp 352, 2)]
def c3B_0096 : List (Nat × MiniOp4 × Nat) := [(0x0096, .imm .addi .a3 .x0 16, 2)]
noncomputable def c3B_009a : List (Nat × MiniOp4 × Nat) := [(0x009a, .imm .addi .a0 .sp 384, 2)]
def c3B_009e : List (Nat × MiniOp4 × Nat) := [(0x009e, .imm .addi .a3 .x0 32, 4)]
noncomputable def c3B_00a4 : List (Nat × MiniOp4 × Nat) :=
  [(0x00a4, .imm .addi .a0 .sp 320, 2),
   (0x00a6, .imm .addi .a1 .sp 384, 2),
   (0x00a8, .imm .addi .a2 .sp 352, 2)]
noncomputable def c3B_00ae : List (Nat × MiniOp4 × Nat) :=
  [(0x00ae, .imm .addi .a0 .sp 352, 2),
   (0x00b0, .imm .addi .a1 .sp 320, 2),
   (0x00b2, .bin .add .a2 .x0 .a1, 2)]
noncomputable def c3B_00b6 : List (Nat × MiniOp4 × Nat) := [(0x00b6, .imm .addi .a0 .sp 320, 2)]
noncomputable def c3B_00ba : List (Nat × MiniOp4 × Nat) := [(0x00ba, .imm .addi .a0 .sp 352, 2)]
noncomputable def c3B_00c0 : List (Nat × MiniOp4 × Nat) :=
  [(0x00c0, .lw .a0 .sp 4, 2),
   (0x00c2, .imm .addi .a0 .a0 1, 2),
   (0x00c4, .sw .a0 .sp 4, 2),
   (0x00c6, .imm .addi .a1 .x0 6, 2)]
/-! ### `c3` `st2` blocks (30 SL, 32 ctrl) -/
noncomputable def c3B_00ce : List (Nat × MiniOp4 × Nat) :=
  [(0x00ce, .imm .addi .a0 .x0 5, 2),
   (0x00d0, .sw .a0 .sp 4, 2)]
noncomputable def c3B_00d2 : List (Nat × MiniOp4 × Nat) :=
  [(0x00d2, .imm .addi .a0 .sp 256, 2),
   (0x00d4, .imm .addi .a1 .sp 224, 2)]
noncomputable def c3B_00da : List (Nat × MiniOp4 × Nat) := [(0x00da, .imm .addi .a0 .sp 256, 2)]
noncomputable def c3B_00de : List (Nat × MiniOp4 × Nat) := [(0x00de, .imm .addi .a3 .x0 4, 2)]
noncomputable def c3B_00e2 : List (Nat × MiniOp4 × Nat) :=
  [(0x00e2, .imm .addi .a0 .sp 288, 2),
   (0x00e4, .imm .addi .a1 .sp 256, 2),
   (0x00e6, .imm .addi .a2 .sp 224, 2)]
noncomputable def c3B_00ec : List (Nat × MiniOp4 × Nat) := [(0x00ec, .imm .addi .a3 .x0 8, 2)]
noncomputable def c3B_00f0 : List (Nat × MiniOp4 × Nat) := [(0x00f0, .imm .addi .a3 .x0 32, 4)]
noncomputable def c3B_00f6 : List (Nat × MiniOp4 × Nat) := [(0x00f6, .imm .addi .a0 .sp 288, 2)]
def c3B_00fa : List (Nat × MiniOp4 × Nat) := [(0x00fa, .imm .addi .a3 .x0 64, 4)]
noncomputable def c3B_0100 : List (Nat × MiniOp4 × Nat) := [(0x0100, .lw .a3 .sp 4, 2)]
noncomputable def c3B_0106 : List (Nat × MiniOp4 × Nat) :=
  [(0x0106, .imm .addi .a3 .a3 1, 2),
   (0x0108, .imm .slli .a3 .a3 5, 2),
   (0x010a, .bin .add .a2 .sp .a3, 4),
   (0x010e, .imm .addi .a0 .sp 224, 2),
   (0x0110, .imm .addi .a1 .sp 224, 2)]
def c3B_0116 : List (Nat × MiniOp4 × Nat) := [(0x0116, .imm .addi .a3 .x0 128, 4)]
noncomputable def c3B_011e : List (Nat × MiniOp4 × Nat) :=
  [(0x011e, .lw .a0 .sp 4, 2),
   (0x0120, .imm .addi .a0 .a0 (-1), 2),
   (0x0122, .sw .a0 .sp 4, 2),
   (0x0124, .imm .addi .a1 .x0 (-1), 2)]
noncomputable def c3B_012a : List (Nat × MiniOp4 × Nat) :=
  [(0x012a, .fifoPop .a3 2, 2),
   (0x012c, .imm .auipc .a0 .x0 1, 4),
   (0x0130, .imm .addi .a0 .a0 (-968), 4),
   (0x0134, .imm .addi .a1 .sp 224, 2),
   (0x0136, .imm .addi .a2 .sp 256, 2),
   (0x0138, .imm .addi .t0 .x0 8, 2)]
noncomputable def c3B_013a : List (Nat × MiniOp4 × Nat) :=
  [(0x013a, .lw .a4 .a0 0, 2),
   (0x013c, .bin .and .a4 .a4 .a3, 2),
   (0x013e, .sw .a4 .a1 0, 2),
   (0x0140, .sw .a4 .a2 0, 2),
   (0x0142, .imm .addi .a0 .a0 4, 2),
   (0x0144, .imm .addi .a1 .a1 4, 2),
   (0x0146, .imm .addi .a2 .a2 4, 2),
   (0x0148, .imm .addi .t0 .t0 (-1), 2)]
noncomputable def c3B_0150 : List (Nat × MiniOp4 × Nat) :=
  [(0x0150, .imm .addi .a0 .x0 63, 4),
   (0x0154, .sw .a0 .sp 4, 2)]
noncomputable def c3B_0156 : List (Nat × MiniOp4 × Nat) := [(0x0156, .imm .addi .a0 .x0 4, 2)]
noncomputable def c3B_015c : List (Nat × MiniOp4 × Nat) := [(0x015c, .lw .a0 .sp 4, 2)]
noncomputable def c3B_0160 : List (Nat × MiniOp4 × Nat) :=
  [(0x0160, .imm .addi .a0 .a0 (-1), 2),
   (0x0162, .sw .a0 .sp 4, 2)]
noncomputable def c3B_0166 : List (Nat × MiniOp4 × Nat) :=
  [(0x0166, .fifoPop .a3 2, 2),
   (0x0168, .sw .a3 .sp 28, 2),
   (0x016a, .imm .addi .a0 .sp 96, 2),
   (0x016c, .bin .add .a1 .x0 .a0, 2)]
noncomputable def c3B_0170 : List (Nat × MiniOp4 × Nat) := [(0x0170, .imm .addi .a0 .sp 96, 2)]
noncomputable def c3B_0176 : List (Nat × MiniOp4 × Nat) :=
  [(0x0176, .lw .a3 .sp 28, 2),
   (0x0178, .bin .and .a0 .a0 .a3, 2),
   (0x017a, .lw .a3 .sp 24, 2),
   (0x017c, .imm .xori .a3 .a3 (-1), 4),
   (0x0180, .bin .and .a0 .a0 .a3, 2),
   (0x0182, .lw .a3 .sp 20, 2),
   (0x0184, .imm .xori .a3 .a3 (-1), 4),
   (0x0188, .bin .and .a0 .a0 .a3, 2),
   (0x018a, .sw .a0 .sp 28, 2)]
noncomputable def c3B_018c : List (Nat × MiniOp4 × Nat) :=
  [(0x018c, .fifoPush 1 .a0, 2),
   (0x018e, .imm .addi .a0 .sp 224, 2),
   (0x0190, .imm .addi .a1 .sp 128, 2)]
noncomputable def c3B_0194 : List (Nat × MiniOp4 × Nat) :=
  [(0x0194, .imm .addi .a0 .sp 32, 2),
   (0x0196, .imm .addi .a1 .sp 224, 2)]
noncomputable def c3B_019a : List (Nat × MiniOp4 × Nat) :=
  [(0x019a, .imm .addi .a0 .sp 64, 2),
   (0x019c, .imm .addi .a1 .sp 256, 2)]
noncomputable def c3B_01a2 : List (Nat × MiniOp4 × Nat) := [(0x01a2, .imm .addi .a0 .x0 1, 2)]
noncomputable def c3B_01a6 : List (Nat × MiniOp4 × Nat) :=
  [(0x01a6, .lw .t0 .sp 28, 2),
   (0x01a8, .imm .xori .t0 .t0 (-1), 4),
   (0x01ac, .imm .addi .a0 .sp 224, 2),
   (0x01ae, .imm .addi .a1 .sp 128, 2)]
noncomputable def c3B_01b4 : List (Nat × MiniOp4 × Nat) :=
  [(0x01b4, .imm .addi .a0 .sp 256, 2),
   (0x01b6, .imm .addi .a1 .sp 224, 2)]
noncomputable def c3B_01ba : List (Nat × MiniOp4 × Nat) := [(0x01ba, .imm .addi .a0 .sp 256, 2)]
noncomputable def c3B_01be : List (Nat × MiniOp4 × Nat) := [(0x01be, .imm .addi .a3 .x0 4, 2)]
/-! ### `c3` `aux` blocks (10 SL, 9 ctrl) -/
noncomputable def c3B_01c4 : List (Nat × MiniOp4 × Nat) :=
  [(0x01c4, .sw .ra .sp 12, 2),
   (0x01c6, .imm .addi .a0 .sp 352, 2),
   (0x01c8, .imm .addi .a1 .sp 224, 2)]
noncomputable def c3B_01cc : List (Nat × MiniOp4 × Nat) := [(0x01cc, .imm .addi .a0 .sp 352, 2)]
noncomputable def c3B_01d0 : List (Nat × MiniOp4 × Nat) := [(0x01d0, .imm .addi .a0 .sp 224, 2)]
noncomputable def c3B_01d4 : List (Nat × MiniOp4 × Nat) := [(0x01d4, .lw .ra .sp 12, 2)]
noncomputable def c3B_01d8 : List (Nat × MiniOp4 × Nat) :=
  [(0x01d8, .sw .ra .sp 16, 2),
   (0x01da, .imm .addi .a0 .sp 320, 2),
   (0x01dc, .imm .addi .a1 .sp 352, 2),
   (0x01de, .imm .addi .a2 .sp 256, 2)]
noncomputable def c3B_01e2 : List (Nat × MiniOp4 × Nat) :=
  [(0x01e2, .imm .addi .a0 .sp 352, 2),
   (0x01e4, .imm .addi .a1 .sp 352, 2),
   (0x01e6, .imm .addi .a2 .sp 256, 2)]
noncomputable def c3B_01ea : List (Nat × MiniOp4 × Nat) :=
  [(0x01ea, .imm .addi .a0 .sp 160, 2),
   (0x01ec, .imm .addi .a1 .sp 352, 2),
   (0x01ee, .bin .add .a2 .x0 .a1, 2)]
noncomputable def c3B_01f2 : List (Nat × MiniOp4 × Nat) :=
  [(0x01f2, .imm .addi .a0 .sp 352, 2),
   (0x01f4, .imm .addi .a1 .sp 352, 2),
   (0x01f6, .imm .addi .a2 .sp 160, 2)]
noncomputable def c3B_01fa : List (Nat × MiniOp4 × Nat) := [(0x01fa, .lw .ra .sp 16, 2)]
def c3B_01fe : List (Nat × MiniOp4 × Nat) := [(0x01fe, .nop, 2)]
/-! ### `c3` `dbl` blocks (26 SL, 30 ctrl) -/
noncomputable def c3B_0200 : List (Nat × MiniOp4 × Nat) :=
  [(0x0200, .sw .ra .sp 12, 2),
   (0x0202, .sw .a0 .sp 8, 2),
   (0x0204, .imm .addi .a0 .sp 352, 2)]
noncomputable def c3B_0208 : List (Nat × MiniOp4 × Nat) := [(0x0208, .imm .addi .a0 .sp 384, 2)]
noncomputable def c3B_020e : List (Nat × MiniOp4 × Nat) :=
  [(0x020e, .imm .addi .a0 .sp 320, 2),
   (0x0210, .imm .addi .a1 .sp 320, 2),
   (0x0212, .imm .addi .a2 .sp 352, 2)]
noncomputable def c3B_0218 : List (Nat × MiniOp4 × Nat) := [(0x0218, .imm .addi .a0 .sp 320, 2)]
noncomputable def c3B_021e : List (Nat × MiniOp4 × Nat) :=
  [(0x021e, .imm .addi .a0 .sp 224, 2),
   (0x0220, .imm .addi .a1 .sp 384, 2),
   (0x0222, .imm .addi .a2 .sp 224, 2)]
noncomputable def c3B_0228 : List (Nat × MiniOp4 × Nat) := [(0x0228, .imm .addi .a0 .sp 224, 2)]
noncomputable def c3B_022c : List (Nat × MiniOp4 × Nat) := [(0x022c, .imm .addi .a3 .x0 4, 2)]
noncomputable def c3B_0230 : List (Nat × MiniOp4 × Nat) := [(0x0230, .imm .addi .a0 .sp 352, 2)]
noncomputable def c3B_0234 : List (Nat × MiniOp4 × Nat) := [(0x0234, .imm .addi .a3 .x0 8, 2)]
noncomputable def c3B_0238 : List (Nat × MiniOp4 × Nat) :=
  [(0x0238, .imm .addi .a0 .sp 288, 2),
   (0x023a, .imm .addi .a1 .sp 352, 2)]
noncomputable def c3B_023e : List (Nat × MiniOp4 × Nat) := [(0x023e, .imm .addi .a0 .sp 256, 2)]
noncomputable def c3B_0242 : List (Nat × MiniOp4 × Nat) := [(0x0242, .imm .addi .a0 .sp 288, 2)]
noncomputable def c3B_0246 : List (Nat × MiniOp4 × Nat) := [(0x0246, .imm .addi .a3 .x0 16, 2)]
noncomputable def c3B_024a : List (Nat × MiniOp4 × Nat) := [(0x024a, .imm .addi .a0 .sp 352, 2)]
noncomputable def c3B_024e : List (Nat × MiniOp4 × Nat) :=
  [(0x024e, .lw .a3 .sp 8, 2),
   (0x0250, .imm .addi .a3 .a3 (-1), 2),
   (0x0252, .sw .a3 .sp 8, 2)]
noncomputable def c3B_0258 : List (Nat × MiniOp4 × Nat) := [(0x0258, .imm .addi .a3 .x0 32, 4)]
noncomputable def c3B_025e : List (Nat × MiniOp4 × Nat) :=
  [(0x025e, .imm .addi .a0 .sp 320, 2),
   (0x0260, .imm .addi .a1 .sp 320, 2),
   (0x0262, .imm .addi .a2 .sp 352, 2)]
noncomputable def c3B_026a : List (Nat × MiniOp4 × Nat) := [(0x026a, .imm .addi .a3 .x0 32, 4)]
noncomputable def c3B_0270 : List (Nat × MiniOp4 × Nat) := [(0x0270, .imm .addi .a3 .x0 64, 4)]
noncomputable def c3B_0276 : List (Nat × MiniOp4 × Nat) := [(0x0276, .imm .addi .a3 .x0 128, 4)]
noncomputable def c3B_027c : List (Nat × MiniOp4 × Nat) := [(0x027c, .lw .a3 .sp 8, 2)]
noncomputable def c3B_0280 : List (Nat × MiniOp4 × Nat) := [(0x0280, .imm .addi .a0 .sp 384, 2)]
noncomputable def c3B_0284 : List (Nat × MiniOp4 × Nat) := [(0x0284, .imm .addi .a0 .sp 320, 2)]
noncomputable def c3B_028a : List (Nat × MiniOp4 × Nat) := [(0x028a, .lw .a3 .sp 8, 2)]
noncomputable def c3B_028e : List (Nat × MiniOp4 × Nat) := [(0x028e, .lw .ra .sp 12, 2)]
def c3B_0292 : List (Nat × MiniOp4 × Nat) := [(0x0292, .nop, 2)]
/-! ### `c3` `madd` blocks (31 SL, 33 ctrl) -/
noncomputable def c3B_0294 : List (Nat × MiniOp4 × Nat) :=
  [(0x0294, .sw .ra .sp 12, 2),
   (0x0296, .imm .addi .a0 .sp 224, 2),
   (0x0298, .imm .addi .a1 .sp 32, 2)]
noncomputable def c3B_029c : List (Nat × MiniOp4 × Nat) :=
  [(0x029c, .imm .addi .a0 .sp 256, 2),
   (0x029e, .imm .addi .a1 .sp 64, 2)]
noncomputable def c3B_02a2 : List (Nat × MiniOp4 × Nat) :=
  [(0x02a2, .imm .addi .a0 .sp 352, 2),
   (0x02a4, .imm .addi .a1 .sp 224, 2)]
noncomputable def c3B_02a8 : List (Nat × MiniOp4 × Nat) := [(0x02a8, .imm .addi .a0 .sp 352, 2)]
noncomputable def c3B_02ae : List (Nat × MiniOp4 × Nat) :=
  [(0x02ae, .sw .a0 .sp 24, 2),
   (0x02b0, .fifoPop .a3 2, 2),
   (0x02b2, .sw .a3 .sp 20, 2),
   (0x02b4, .fifoPush 1 .a0, 2),
   (0x02b6, .imm .addi .a0 .sp 256, 2)]
noncomputable def c3B_02ba : List (Nat × MiniOp4 × Nat) :=
  [(0x02ba, .imm .addi .a0 .sp 288, 2),
   (0x02bc, .imm .addi .a1 .sp 224, 2),
   (0x02be, .imm .addi .a2 .sp 256, 2)]
noncomputable def c3B_02c4 : List (Nat × MiniOp4 × Nat) := [(0x02c4, .imm .addi .a0 .sp 288, 2)]
noncomputable def c3B_02c8 : List (Nat × MiniOp4 × Nat) := [(0x02c8, .imm .addi .a3 .x0 4, 2)]
noncomputable def c3B_02cc : List (Nat × MiniOp4 × Nat) := [(0x02cc, .imm .addi .a0 .sp 352, 2)]
noncomputable def c3B_02d0 : List (Nat × MiniOp4 × Nat) := [(0x02d0, .imm .addi .a3 .x0 8, 2)]
noncomputable def c3B_02d4 : List (Nat × MiniOp4 × Nat) :=
  [(0x02d4, .imm .addi .a0 .sp 96, 2),
   (0x02d6, .imm .addi .a1 .sp 352, 2),
   (0x02d8, .imm .addi .a2 .sp 224, 2)]
noncomputable def c3B_02de : List (Nat × MiniOp4 × Nat) := [(0x02de, .imm .addi .a0 .sp 96, 2)]
noncomputable def c3B_02e2 : List (Nat × MiniOp4 × Nat) := [(0x02e2, .imm .addi .a0 .sp 256, 2)]
noncomputable def c3B_02e8 : List (Nat × MiniOp4 × Nat) := [(0x02e8, .imm .addi .a0 .sp 352, 2)]
noncomputable def c3B_02ec : List (Nat × MiniOp4 × Nat) := [(0x02ec, .imm .addi .a0 .sp 384, 2)]
noncomputable def c3B_02f0 : List (Nat × MiniOp4 × Nat) :=
  [(0x02f0, .imm .addi .a0 .sp 320, 2),
   (0x02f2, .imm .addi .a1 .sp 352, 2),
   (0x02f4, .imm .addi .a2 .sp 384, 2)]
noncomputable def c3B_02fa : List (Nat × MiniOp4 × Nat) := [(0x02fa, .imm .addi .a0 .sp 320, 2)]
noncomputable def c3B_02fe : List (Nat × MiniOp4 × Nat) := [(0x02fe, .imm .addi .a3 .x0 4, 2)]
noncomputable def c3B_0302 : List (Nat × MiniOp4 × Nat) := [(0x0302, .imm .addi .a0 .sp 352, 2)]
noncomputable def c3B_0306 : List (Nat × MiniOp4 × Nat) := [(0x0306, .imm .addi .a0 .sp 384, 2)]
noncomputable def c3B_030a : List (Nat × MiniOp4 × Nat) := [(0x030a, .imm .addi .a3 .x0 8, 2)]
noncomputable def c3B_030e : List (Nat × MiniOp4 × Nat) :=
  [(0x030e, .imm .addi .a0 .sp 320, 2),
   (0x0310, .imm .addi .a1 .sp 352, 2),
   (0x0312, .imm .addi .a2 .sp 384, 2)]
noncomputable def c3B_0318 : List (Nat × MiniOp4 × Nat) := [(0x0318, .imm .addi .a0 .sp 320, 2)]
noncomputable def c3B_031c : List (Nat × MiniOp4 × Nat) := [(0x031c, .imm .addi .a3 .x0 32, 4)]
noncomputable def c3B_0322 : List (Nat × MiniOp4 × Nat) := [(0x0322, .imm .addi .a3 .x0 128, 4)]
noncomputable def c3B_032a : List (Nat × MiniOp4 × Nat) :=
  [(0x032a, .imm .addi .a0 .sp 96, 2),
   (0x032c, .imm .addi .a1 .sp 224, 2)]
noncomputable def c3B_0330 : List (Nat × MiniOp4 × Nat) :=
  [(0x0330, .lw .a3 .sp 24, 2),
   (0x0332, .lw .a4 .sp 20, 2),
   (0x0334, .imm .xori .a5 .a4 (-1), 4),
   (0x0338, .bin .and .t0 .a3 .a5, 4),
   (0x033c, .sw .t0 .sp 28, 2),
   (0x033e, .imm .addi .a0 .sp 224, 2),
   (0x0340, .imm .auipc .a1 .x0 1, 4),
   (0x0344, .imm .addi .a1 .a1 (-1500), 4)]
noncomputable def c3B_034a : List (Nat × MiniOp4 × Nat) :=
  [(0x034a, .lw .t0 .sp 28, 2),
   (0x034c, .imm .addi .a0 .sp 256, 2),
   (0x034e, .imm .auipc .a1 .x0 1, 4),
   (0x0352, .imm .addi .a1 .a1 (-1514), 4)]
noncomputable def c3B_0358 : List (Nat × MiniOp4 × Nat) :=
  [(0x0358, .lw .t0 .sp 20, 2),
   (0x035a, .imm .addi .a0 .sp 224, 2),
   (0x035c, .imm .addi .a1 .sp 32, 2)]
noncomputable def c3B_0360 : List (Nat × MiniOp4 × Nat) :=
  [(0x0360, .lw .t0 .sp 20, 2),
   (0x0362, .imm .addi .a0 .sp 256, 2),
   (0x0364, .imm .addi .a1 .sp 64, 2)]
noncomputable def c3B_0368 : List (Nat × MiniOp4 × Nat) := [(0x0368, .lw .ra .sp 12, 2)]

noncomputable def c3Chk_st10 : Bool :=
  (decodeSLBlock4 3 0x0000 2 == some c3B_0000) &&
  (decodeSLBlock4 3 0x0006 3 == some c3B_0006) &&
  (decodeSLBlock4 3 0x000e 2 == some c3B_000e) &&
  (decodeSLBlock4 3 0x0014 4 == some c3B_0014) &&
  (decodeSLBlock4 3 0x0024 3 == some c3B_0024) &&
  (decodeSLBlock4 3 0x002c 1 == some c3B_002c) &&
  (decodeSLBlock4 3 0x0030 1 == some c3B_0030) &&
  (decodeSLBlock4 3 0x0036 2 == some c3B_0036) &&
  (decodeSLBlock4 3 0x003e 2 == some c3B_003e) &&
  (decodeSLBlock4 3 0x0046 1 == some c3B_0046) &&
  (decodeSLBlock4 3 0x004a 1 == some c3B_004a) &&
  (decodeSLBlock4 3 0x004e 1 == some c3B_004e) &&
  (decodeSLBlock4 3 0x0054 1 == some c3B_0054) &&
  (decodeSLBlock4 3 0x0056 4 == some c3B_0056) &&
  (decodeSLBlock4 3 0x0062 1 == some c3B_0062) &&
  (decodeSLBlock4 3 0x0066 6 == some c3B_0066) &&
  (decodeSLBlock4 3 0x0078 1 == some c3B_0078) &&
  (decodeSLBlock4 3 0x007c 1 == some c3B_007c) &&
  (decodeSLBlock4 3 0x0080 3 == some c3B_0080) &&
  (decodeSLBlock4 3 0x008a 1 == some c3B_008a) &&
  (decodeSLBlock4 3 0x008e 1 == some c3B_008e) &&
  (decodeSLBlock4 3 0x0092 1 == some c3B_0092) &&
  (decodeSLBlock4 3 0x0096 1 == some c3B_0096) &&
  (decodeSLBlock4 3 0x009a 1 == some c3B_009a) &&
  (decodeSLBlock4 3 0x009e 1 == some c3B_009e)
theorem c3_cert_st10 : c3Chk_st10 = true := by decide +kernel

noncomputable def c3Chk_st11 : Bool :=
  (decodeSLBlock4 3 0x00a4 3 == some c3B_00a4) &&
  (decodeSLBlock4 3 0x00ae 3 == some c3B_00ae) &&
  (decodeSLBlock4 3 0x00b6 1 == some c3B_00b6) &&
  (decodeSLBlock4 3 0x00ba 1 == some c3B_00ba) &&
  (decodeSLBlock4 3 0x00c0 4 == some c3B_00c0) &&
  checkEvWaitAt 3 0x000c .a3 2 &&
  checkJalAt 3 0x0012 .ra (958) 2 &&
  checkJalAt 3 0x0020 .ra (2912) 4 &&
  checkJalAt 3 0x002a .ra (1242) 2 &&
  checkJalAt 3 0x002e .ra (890) 2 &&
  checkJalAt 3 0x0032 .ra (958) 2 &&
  checkJalAt 3 0x0034 .ra (1016) 2 &&
  checkJalAt 3 0x003a .ra (2262) 4 &&
  checkJalAt 3 0x0042 .ra (2254) 4 &&
  checkJalAt 3 0x0048 .ra (844) 2 &&
  checkJalAt 3 0x004c .ra (860) 2 &&
  checkJalAt 3 0x0050 .ra (928) 2 &&
  checkJalAt 3 0x0052 .ra (986) 2 &&
  checkJalAt 3 0x0060 .ra (880) 2 &&
  checkJalAt 3 0x0064 .ra (876) 2 &&
  checkJalAt 3 0x0074 .ra (2828) 4 &&
  checkJalAt 3 0x007a .ra (886) 2 &&
  checkJalAt 3 0x007e .ra (850) 2 &&
  checkJalAt 3 0x0086 .ra (2810) 4 &&
  checkJalAt 3 0x008c .ra (796) 2
theorem c3_cert_st11 : c3Chk_st11 = true := by decide +kernel

noncomputable def c3Chk_st12 : Bool :=
  checkJalAt 3 0x0090 .ra (864) 2 &&
  checkJalAt 3 0x0094 .ra (828) 2 &&
  checkJalAt 3 0x0098 .ra (856) 2 &&
  checkJalAt 3 0x009c .ra (820) 2 &&
  checkJalAt 3 0x00a2 .ra (846) 2 &&
  checkJalAt 3 0x00aa .ra (2774) 4 &&
  checkJalAt 3 0x00b4 .ra (1104) 2 &&
  checkJalAt 3 0x00b8 .ra (732) 2 &&
  checkJalAt 3 0x00bc .ra (748) 2 &&
  checkJalAt 3 0x00be .ra (878) 2 &&
  checkBranchAt 3 0x00c8 2 .a0 .a1 (-114) 4 &&
  checkJalAt 3 0x00cc .ra (248) 2
theorem c3_cert_st12 : c3Chk_st12 = true := by decide +kernel

noncomputable def c3Chk_st20 : Bool :=
  (decodeSLBlock4 3 0x00ce 2 == some c3B_00ce) &&
  (decodeSLBlock4 3 0x00d2 2 == some c3B_00d2) &&
  (decodeSLBlock4 3 0x00da 1 == some c3B_00da) &&
  (decodeSLBlock4 3 0x00de 1 == some c3B_00de) &&
  (decodeSLBlock4 3 0x00e2 3 == some c3B_00e2) &&
  (decodeSLBlock4 3 0x00ec 1 == some c3B_00ec) &&
  (decodeSLBlock4 3 0x00f0 1 == some c3B_00f0) &&
  (decodeSLBlock4 3 0x00f6 1 == some c3B_00f6) &&
  (decodeSLBlock4 3 0x00fa 1 == some c3B_00fa) &&
  (decodeSLBlock4 3 0x0100 1 == some c3B_0100) &&
  (decodeSLBlock4 3 0x0106 5 == some c3B_0106) &&
  (decodeSLBlock4 3 0x0116 1 == some c3B_0116) &&
  (decodeSLBlock4 3 0x011e 4 == some c3B_011e) &&
  (decodeSLBlock4 3 0x012a 6 == some c3B_012a) &&
  (decodeSLBlock4 3 0x013a 8 == some c3B_013a) &&
  (decodeSLBlock4 3 0x0150 2 == some c3B_0150) &&
  (decodeSLBlock4 3 0x0156 1 == some c3B_0156) &&
  (decodeSLBlock4 3 0x015c 1 == some c3B_015c) &&
  (decodeSLBlock4 3 0x0160 2 == some c3B_0160) &&
  (decodeSLBlock4 3 0x0166 4 == some c3B_0166) &&
  (decodeSLBlock4 3 0x0170 1 == some c3B_0170) &&
  (decodeSLBlock4 3 0x0176 9 == some c3B_0176) &&
  (decodeSLBlock4 3 0x018c 3 == some c3B_018c) &&
  (decodeSLBlock4 3 0x0194 2 == some c3B_0194) &&
  (decodeSLBlock4 3 0x019a 2 == some c3B_019a)
theorem c3_cert_st20 : c3Chk_st20 = true := by decide +kernel

noncomputable def c3Chk_st21 : Bool :=
  (decodeSLBlock4 3 0x01a2 1 == some c3B_01a2) &&
  (decodeSLBlock4 3 0x01a6 4 == some c3B_01a6) &&
  (decodeSLBlock4 3 0x01b4 2 == some c3B_01b4) &&
  (decodeSLBlock4 3 0x01ba 1 == some c3B_01ba) &&
  (decodeSLBlock4 3 0x01be 1 == some c3B_01be) &&
  checkJalAt 3 0x00d6 .ra (2106) 4 &&
  checkJalAt 3 0x00dc .ra (676) 2 &&
  checkJalAt 3 0x00e0 .ra (784) 2 &&
  checkJalAt 3 0x00e8 .ra (2712) 4 &&
  checkJalAt 3 0x00ee .ra (770) 2 &&
  checkJalAt 3 0x00f4 .ra (752) 2 &&
  checkJalAt 3 0x00f8 .ra (628) 2 &&
  checkJalAt 3 0x00fe .ra (754) 2 &&
  checkBranchAt 3 0x0102 2 .a3 .x0 (20) 4 &&
  checkJalAt 3 0x0112 .ra (2670) 4 &&
  checkJalAt 3 0x011a .ra (714) 2 &&
  checkJalAt 3 0x011c .ra (736) 2 &&
  checkBranchAt 3 0x0126 3 .a0 .a1 (-84) 4 &&
  checkBranchAt 3 0x014a 1 .t0 .x0 (-16) 4 &&
  checkJalAt 3 0x014e .ra (734) 2 &&
  checkJalAt 3 0x0158 .ra (168) 2 &&
  checkJalAt 3 0x015a .ra (314) 2 &&
  checkBranchAt 3 0x015e 0 .a0 .x0 (8) 2 &&
  checkJalAt 3 0x0164 .x0 (-14) 2 &&
  checkJalAt 3 0x016e .ra (1306) 2
theorem c3_cert_st21 : c3Chk_st21 = true := by decide +kernel

noncomputable def c3Chk_st22 : Bool :=
  checkJalAt 3 0x0172 .ra (3034) 4 &&
  checkJalAt 3 0x0192 .ra (686) 2 &&
  checkJalAt 3 0x0198 .ra (680) 2 &&
  checkJalAt 3 0x019e .ra (674) 2 &&
  checkJalAt 3 0x01a0 .ra (652) 2 &&
  checkJalAt 3 0x01a4 .ra (92) 2 &&
  checkJalAt 3 0x01b0 .ra (662) 2 &&
  checkJalAt 3 0x01b2 .ra (18) 2 &&
  checkJalAt 3 0x01b8 .ra (1880) 2 &&
  checkJalAt 3 0x01bc .ra (452) 2 &&
  checkJalAt 3 0x01c0 .ra (560) 2 &&
  checkJalAt 3 0x01c2 .x0 0 2
theorem c3_cert_st22 : c3Chk_st22 = true := by decide +kernel

noncomputable def c3Chk_aux : Bool :=
  (decodeSLBlock4 3 0x01c4 3 == some c3B_01c4) &&
  (decodeSLBlock4 3 0x01cc 1 == some c3B_01cc) &&
  (decodeSLBlock4 3 0x01d0 1 == some c3B_01d0) &&
  (decodeSLBlock4 3 0x01d4 1 == some c3B_01d4) &&
  (decodeSLBlock4 3 0x01d8 4 == some c3B_01d8) &&
  (decodeSLBlock4 3 0x01e2 3 == some c3B_01e2) &&
  (decodeSLBlock4 3 0x01ea 3 == some c3B_01ea) &&
  (decodeSLBlock4 3 0x01f2 3 == some c3B_01f2) &&
  (decodeSLBlock4 3 0x01fa 1 == some c3B_01fa) &&
  (decodeSLBlock4 3 0x01fe 1 == some c3B_01fe) &&
  checkJalAt 3 0x01ca .ra (1214) 2 &&
  checkJalAt 3 0x01ce .ra (414) 2 &&
  checkJalAt 3 0x01d2 .ra (490) 2 &&
  checkJalAt 3 0x01d6 .x0 (598) 2 &&
  checkJalAt 3 0x01e0 .ra (804) 2 &&
  checkJalAt 3 0x01e8 .ra (992) 2 &&
  checkJalAt 3 0x01f0 .ra (788) 2 &&
  checkJalAt 3 0x01f8 .ra (780) 2 &&
  checkRetAt 3 0x01fc 2
theorem c3_cert_aux : c3Chk_aux = true := by decide +kernel

noncomputable def c3Chk_dbl0 : Bool :=
  (decodeSLBlock4 3 0x0200 3 == some c3B_0200) &&
  (decodeSLBlock4 3 0x0208 1 == some c3B_0208) &&
  (decodeSLBlock4 3 0x020e 3 == some c3B_020e) &&
  (decodeSLBlock4 3 0x0218 1 == some c3B_0218) &&
  (decodeSLBlock4 3 0x021e 3 == some c3B_021e) &&
  (decodeSLBlock4 3 0x0228 1 == some c3B_0228) &&
  (decodeSLBlock4 3 0x022c 1 == some c3B_022c) &&
  (decodeSLBlock4 3 0x0230 1 == some c3B_0230) &&
  (decodeSLBlock4 3 0x0234 1 == some c3B_0234) &&
  (decodeSLBlock4 3 0x0238 2 == some c3B_0238) &&
  (decodeSLBlock4 3 0x023e 1 == some c3B_023e) &&
  (decodeSLBlock4 3 0x0242 1 == some c3B_0242) &&
  (decodeSLBlock4 3 0x0246 1 == some c3B_0246) &&
  (decodeSLBlock4 3 0x024a 1 == some c3B_024a) &&
  (decodeSLBlock4 3 0x024e 3 == some c3B_024e) &&
  (decodeSLBlock4 3 0x0258 1 == some c3B_0258) &&
  (decodeSLBlock4 3 0x025e 3 == some c3B_025e) &&
  (decodeSLBlock4 3 0x026a 1 == some c3B_026a) &&
  (decodeSLBlock4 3 0x0270 1 == some c3B_0270) &&
  (decodeSLBlock4 3 0x0276 1 == some c3B_0276) &&
  (decodeSLBlock4 3 0x027c 1 == some c3B_027c) &&
  (decodeSLBlock4 3 0x0280 1 == some c3B_0280) &&
  (decodeSLBlock4 3 0x0284 1 == some c3B_0284) &&
  (decodeSLBlock4 3 0x028a 1 == some c3B_028a) &&
  (decodeSLBlock4 3 0x028e 1 == some c3B_028e)
theorem c3_cert_dbl0 : c3Chk_dbl0 = true := by decide +kernel

noncomputable def c3Chk_dbl1 : Bool :=
  (decodeSLBlock4 3 0x0292 1 == some c3B_0292) &&
  checkJalAt 3 0x0206 .ra (458) 2 &&
  checkJalAt 3 0x020a .ra (434) 2 &&
  checkJalAt 3 0x020c .ra (-52) 2 &&
  checkJalAt 3 0x0214 .ra (2412) 4 &&
  checkJalAt 3 0x021a .ra (358) 2 &&
  checkJalAt 3 0x021c .ra (480) 2 &&
  checkJalAt 3 0x0224 .ra (2396) 4 &&
  checkJalAt 3 0x022a .ra (382) 2 &&
  checkJalAt 3 0x022e .ra (450) 2 &&
  checkJalAt 3 0x0232 .ra (414) 2 &&
  checkJalAt 3 0x0236 .ra (442) 2 &&
  checkJalAt 3 0x023c .ra (1748) 2 &&
  checkJalAt 3 0x0240 .ra (400) 2 &&
  checkJalAt 3 0x0244 .ra (356) 2 &&
  checkJalAt 3 0x0248 .ra (424) 2 &&
  checkJalAt 3 0x024c .ra (388) 2 &&
  checkBranchAt 3 0x0254 0 .a3 .x0 (22) 2 &&
  checkJalAt 3 0x0256 .ra (-126) 2 &&
  checkJalAt 3 0x025c .ra (392) 2 &&
  checkJalAt 3 0x0264 .ra (2332) 4 &&
  checkJalAt 3 0x0268 .x0 (8) 2 &&
  checkJalAt 3 0x026e .ra (374) 2 &&
  checkJalAt 3 0x0274 .ra (380) 2 &&
  checkJalAt 3 0x027a .ra (362) 2
theorem c3_cert_dbl1 : c3Chk_dbl1 = true := by decide +kernel

noncomputable def c3Chk_dbl2 : Bool :=
  checkBranchAt 3 0x027e 0 .a3 .x0 (10) 2 &&
  checkJalAt 3 0x0282 .ra (334) 2 &&
  checkJalAt 3 0x0286 .ra (250) 2 &&
  checkJalAt 3 0x0288 .ra (372) 2 &&
  checkBranchAt 3 0x028c 1 .a3 .x0 (-110) 2 &&
  checkRetAt 3 0x0290 2
theorem c3_cert_dbl2 : c3Chk_dbl2 = true := by decide +kernel

noncomputable def c3Chk_madd0 : Bool :=
  (decodeSLBlock4 3 0x0294 3 == some c3B_0294) &&
  (decodeSLBlock4 3 0x029c 2 == some c3B_029c) &&
  (decodeSLBlock4 3 0x02a2 2 == some c3B_02a2) &&
  (decodeSLBlock4 3 0x02a8 1 == some c3B_02a8) &&
  (decodeSLBlock4 3 0x02ae 5 == some c3B_02ae) &&
  (decodeSLBlock4 3 0x02ba 3 == some c3B_02ba) &&
  (decodeSLBlock4 3 0x02c4 1 == some c3B_02c4) &&
  (decodeSLBlock4 3 0x02c8 1 == some c3B_02c8) &&
  (decodeSLBlock4 3 0x02cc 1 == some c3B_02cc) &&
  (decodeSLBlock4 3 0x02d0 1 == some c3B_02d0) &&
  (decodeSLBlock4 3 0x02d4 3 == some c3B_02d4) &&
  (decodeSLBlock4 3 0x02de 1 == some c3B_02de) &&
  (decodeSLBlock4 3 0x02e2 1 == some c3B_02e2) &&
  (decodeSLBlock4 3 0x02e8 1 == some c3B_02e8) &&
  (decodeSLBlock4 3 0x02ec 1 == some c3B_02ec) &&
  (decodeSLBlock4 3 0x02f0 3 == some c3B_02f0) &&
  (decodeSLBlock4 3 0x02fa 1 == some c3B_02fa) &&
  (decodeSLBlock4 3 0x02fe 1 == some c3B_02fe) &&
  (decodeSLBlock4 3 0x0302 1 == some c3B_0302) &&
  (decodeSLBlock4 3 0x0306 1 == some c3B_0306) &&
  (decodeSLBlock4 3 0x030a 1 == some c3B_030a) &&
  (decodeSLBlock4 3 0x030e 3 == some c3B_030e) &&
  (decodeSLBlock4 3 0x0318 1 == some c3B_0318) &&
  (decodeSLBlock4 3 0x031c 1 == some c3B_031c) &&
  (decodeSLBlock4 3 0x0322 1 == some c3B_0322)
theorem c3_cert_madd0 : c3Chk_madd0 = true := by decide +kernel

noncomputable def c3Chk_madd1 : Bool :=
  (decodeSLBlock4 3 0x032a 2 == some c3B_032a) &&
  (decodeSLBlock4 3 0x0330 8 == some c3B_0330) &&
  (decodeSLBlock4 3 0x034a 4 == some c3B_034a) &&
  (decodeSLBlock4 3 0x0358 3 == some c3B_0358) &&
  (decodeSLBlock4 3 0x0360 3 == some c3B_0360) &&
  (decodeSLBlock4 3 0x0368 1 == some c3B_0368) &&
  checkJalAt 3 0x029a .ra (422) 2 &&
  checkJalAt 3 0x02a0 .ra (416) 2 &&
  checkJalAt 3 0x02a6 .ra (994) 2 &&
  checkJalAt 3 0x02aa .ra (2722) 4 &&
  checkJalAt 3 0x02b8 .ra (200) 2 &&
  checkJalAt 3 0x02c0 .ra (2240) 4 &&
  checkJalAt 3 0x02c6 .ra (226) 2 &&
  checkJalAt 3 0x02ca .ra (294) 2 &&
  checkJalAt 3 0x02ce .ra (258) 2 &&
  checkJalAt 3 0x02d2 .ra (286) 2 &&
  checkJalAt 3 0x02da .ra (2214) 4 &&
  checkJalAt 3 0x02e0 .ra (200) 2 &&
  checkJalAt 3 0x02e4 .ra (236) 2 &&
  checkJalAt 3 0x02e6 .ra (278) 2 &&
  checkJalAt 3 0x02ea .ra (230) 2 &&
  checkJalAt 3 0x02ee .ra (226) 2 &&
  checkJalAt 3 0x02f6 .ra (2186) 4 &&
  checkJalAt 3 0x02fc .ra (172) 2 &&
  checkJalAt 3 0x0300 .ra (240) 2
theorem c3_cert_madd1 : c3Chk_madd1 = true := by decide +kernel

noncomputable def c3Chk_madd2 : Bool :=
  checkJalAt 3 0x0304 .ra (204) 2 &&
  checkJalAt 3 0x0308 .ra (200) 2 &&
  checkJalAt 3 0x030c .ra (228) 2 &&
  checkJalAt 3 0x0314 .ra (2156) 4 &&
  checkJalAt 3 0x031a .ra (122) 2 &&
  checkJalAt 3 0x0320 .ra (208) 2 &&
  checkJalAt 3 0x0326 .ra (190) 2 &&
  checkJalAt 3 0x0328 .ra (212) 2 &&
  checkJalAt 3 0x032e .ra (274) 2 &&
  checkJalAt 3 0x0348 .ra (254) 2 &&
  checkJalAt 3 0x0356 .ra (240) 2 &&
  checkJalAt 3 0x035e .ra (232) 2 &&
  checkJalAt 3 0x0366 .ra (224) 2 &&
  checkRetAt 3 0x036a 2
theorem c3_cert_madd2 : c3Chk_madd2 = true := by decide +kernel


end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
