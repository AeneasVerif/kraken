/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash.Core3Step
meta import Lean.Elab.Command

/-!
# Pre-Certified Instruction Decode Table for `ghash_shoup22_dma_c3` (`BioCrypto.Ghash.Core3Decode`)

Single kernel-checked `decide +kernel` table certifying `fetchDecode Config.rv32imc ghashImg 0#32`
and `pc ∈ ghashValidPcs` for all `297` instructions of `ghash_shoup22_dma_c3` in 8 chunks of ≤ 40
entries, enabling fast shallow O(1) instruction lookup in `Core3Subr` and `Driver`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

@[expose] public section

local macro "m(" b:term "," o:term ")" : term =>
  `({ base := $b, offset := .int64 $o })

local macro "i(" n:term ")" : term =>
  `(.int64 $n)

noncomputable def ghashDecC0 : List (Nat × Nat × Operation) := [
  (0x0, 4, .LUI .x2 i(1)),
  (0x4, 4, .ADDI .x2 .x2 i((-2048))),
  (0x8, 4, .ADDI .x2 .x2 i((-1328))),
  (0xc, 2, .SW .x0 m(.x2, 40)),
  (0xe, 2, .SW .x0 m(.x2, 44)),
  (0x10, 4, .LUI .x13 i(327680)),
  (0x14, 2, .LW .x15 m(.x2, 44)),
  (0x16, 2, .LW .x14 m(.x13, 4)),
  (0x18, 4, .BNE .x14 .x15 i(12)),
  (0x1c, 2, .ADDI .x12 .x0 i(16)),
  (0x1e, 2, .ADDI .x12 .x12 i((-1))),
  (0x20, 2, .BNE .x12 .x0 i((-2))),
  (0x22, 2, .JAL .x0 i((-12))),
  (0x24, 2, .SW .x14 m(.x2, 16)),
  (0x26, 2, .ADD .x12 .x0 .x31),
  (0x28, 2, .SW .x12 m(.x2, 8)),
  (0x2a, 2, .SW .x0 m(.x2, 12)),
  (0x2c, 2, .LW .x11 m(.x13, 12)),
  (0x2e, 2, .BEQ .x11 .x0 i(42)),
  (0x30, 2, .ADDI .x11 .x11 i((-1))),
  (0x32, 2, .BEQ .x11 .x0 i(78)),
  (0x34, 2, .ADDI .x11 .x11 i((-1))),
  (0x36, 2, .BEQ .x11 .x0 i(138)),
  (0x38, 2, .ADDI .x11 .x11 i((-1))),
  (0x3a, 2, .BEQ .x11 .x0 i(132)),
  (0x3c, 2, .ADDI .x11 .x11 i((-1))),
  (0x3e, 2, .BEQ .x11 .x0 i(6)),
  (0x40, 2, .ADDI .x12 .x0 i(2)),
  (0x42, 2, .JAL .x0 i(52)),
  (0x44, 2, .ADDI .x8 .x0 i(0)),
  (0x46, 2, .ADDI .x9 .x0 i(0)),
  (0x48, 2, .ADDI .x10 .x0 i(0)),
  (0x4a, 2, .ADDI .x11 .x0 i(0)),
  (0x4c, 4, .ADDI .x12 .x13 i(48)),
  (0x50, 2, .SW .x8 m(.x12, 0)),
  (0x52, 2, .SW .x9 m(.x12, 4)),
  (0x54, 2, .SW .x10 m(.x12, 8)),
  (0x56, 2, .SW .x11 m(.x12, 12)),
  (0x58, 2, .ADD .x14 .x0 .x31),
  (0x5a, 2, .LW .x15 m(.x2, 8))
]

noncomputable def ghashDecC1 : List (Nat × Nat × Operation) := [
  (0x5c, 2, .SUB .x14 .x14 .x15),
  (0x5e, 2, .LW .x15 m(.x2, 12)),
  (0x60, 2, .LW .x12 m(.x2, 40)),
  (0x62, 2, .ADDI .x12 .x12 i(1)),
  (0x64, 2, .SW .x12 m(.x2, 40)),
  (0x66, 2, .SW .x14 m(.x13, 64)),
  (0x68, 2, .SW .x15 m(.x13, 68)),
  (0x6a, 2, .SW .x12 m(.x13, 72)),
  (0x6c, 2, .ADDI .x12 .x0 i(0)),
  (0x6e, 2, .JAL .x0 i(8)),
  (0x70, 2, .ADDI .x12 .x0 i(3)),
  (0x72, 2, .JAL .x0 i(4)),
  (0x74, 2, .ADDI .x12 .x0 i(4)),
  (0x76, 2, .SW .x12 m(.x13, 16)),
  (0x78, 2, .LW .x15 m(.x2, 16)),
  (0x7a, 2, .SW .x15 m(.x2, 44)),
  (0x7c, 2, .SW .x15 m(.x13, 8)),
  (0x7e, 2, .JAL .x0 i((-110))),
  (0x80, 2, .SW .x0 m(.x2, 0)),
  (0x82, 2, .ADD .x15 .x0 .x31),
  (0x84, 2, .SW .x15 m(.x2, 12)),
  (0x86, 2, .LW .x8 m(.x13, 32)),
  (0x88, 2, .LW .x9 m(.x13, 36)),
  (0x8a, 2, .LW .x10 m(.x13, 40)),
  (0x8c, 2, .LW .x11 m(.x13, 44)),
  (0x8e, 4, .LUI .x3 i(921600)),
  (0x92, 4, .ADDI .x12 .x0 i(1024)),
  (0x96, 4, .ADDI .x4 .x0 i(32)),
  (0x9a, 2, .JAL .x1 i(402)),
  (0x9c, 4, .ADDI .x12 .x12 i(1024)),
  (0xa0, 4, .SRLI .x14 .x12 12),
  (0xa4, 2, .BEQ .x14 .x0 i((-10))),
  (0xa6, 2, .ADDI .x12 .x2 i(48)),
  (0xa8, 2, .ADDI .x4 .x0 i(8)),
  (0xaa, 2, .JAL .x1 i(386)),
  (0xac, 2, .ADD .x15 .x0 .x31),
  (0xae, 2, .LW .x14 m(.x2, 12)),
  (0xb0, 2, .SUB .x15 .x15 .x14),
  (0xb2, 2, .SW .x15 m(.x2, 12)),
  (0xb4, 4, .LUI .x13 i(327680))
]

noncomputable def ghashDecC2 : List (Nat × Nat × Operation) := [
  (0xb8, 2, .LW .x12 m(.x2, 0)),
  (0xba, 2, .BEQ .x12 .x0 i((-118))),
  (0xbc, 2, .JAL .x0 i(62)),
  (0xbe, 2, .ADDI .x11 .x0 i(1)),
  (0xc0, 4, .ADDI .x12 .x13 i(16)),
  (0xc4, 2, .LW .x8 m(.x12, 4)),
  (0xc6, 2, .LW .x9 m(.x12, 8)),
  (0xc8, 2, .LW .x10 m(.x12, 12)),
  (0xca, 4, .ANDI .x14 .x8 i(3)),
  (0xce, 2, .BNE .x14 .x0 i((-94))),
  (0xd0, 4, .ADDI .x14 .x13 i(128)),
  (0xd4, 4, .BLTU .x8 .x14 i((-100))),
  (0xd8, 4, .LUI .x15 i(327711)),
  (0xdc, 4, .BGEU .x8 .x15 i((-108))),
  (0xe0, 2, .BEQ .x9 .x0 i((-108))),
  (0xe2, 4, .SRLI .x14 .x9 13),
  (0xe6, 2, .BNE .x14 .x0 i((-114))),
  (0xe8, 2, .SW .x9 m(.x2, 0)),
  (0xea, 2, .SLLI .x9 .x9 4),
  (0xec, 2, .ADD .x9 .x9 .x8),
  (0xee, 4, .BLTU .x15 .x9 i((-122))),
  (0xf2, 2, .SW .x8 m(.x2, 4)),
  (0xf4, 2, .BEQ .x11 .x0 i(6)),
  (0xf6, 2, .ANDI .x10 .x10 i(2)),
  (0xf8, 2, .BNE .x10 .x0 i((-118))),
  (0xfa, 2, .ADDI .x5 .x0 i(2)),
  (0xfc, 2, .SLLI .x5 .x5 10),
  (0xfe, 4, .ADDI .x4 .x5 i(1024)),
  (0x102, 2, .ADDI .x8 .x0 i(0)),
  (0x104, 2, .ADDI .x9 .x0 i(0)),
  (0x106, 2, .ADDI .x10 .x0 i(0)),
  (0x108, 2, .ADDI .x11 .x0 i(0)),
  (0x10a, 2, .LW .x14 m(.x13, 28)),
  (0x10c, 2, .ANDI .x14 .x14 i(1)),
  (0x10e, 2, .BNE .x14 .x0 i(14)),
  (0x110, 4, .ADDI .x12 .x13 i(48)),
  (0x114, 2, .LW .x8 m(.x12, 0)),
  (0x116, 2, .LW .x9 m(.x12, 4)),
  (0x118, 2, .LW .x10 m(.x12, 8)),
  (0x11a, 2, .LW .x11 m(.x12, 12))
]

noncomputable def ghashDecC3 : List (Nat × Nat × Operation) := [
  (0x11c, 2, .LW .x12 m(.x2, 4)),
  (0x11e, 2, .LW .x14 m(.x12, 0)),
  (0x120, 2, .LW .x13 m(.x12, 4)),
  (0x122, 2, .LW .x15 m(.x12, 8)),
  (0x124, 2, .XOR .x14 .x14 .x8),
  (0x126, 2, .XOR .x13 .x13 .x9),
  (0x128, 2, .XOR .x15 .x15 .x10),
  (0x12a, 2, .LW .x8 m(.x12, 12)),
  (0x12c, 2, .XOR .x8 .x8 .x11),
  (0x12e, 2, .ADDI .x12 .x12 i(16)),
  (0x130, 4, .SW .x12 m(.x2, 4)),
  (0x134, 4, .SLLI .x12 .x15 6),
  (0x138, 4, .SRLI .x11 .x13 26),
  (0x13c, 4, .OR .x3 .x12 .x11),
  (0x140, 4, .SLLI .x11 .x8 16),
  (0x144, 4, .SRLI .x7 .x8 6),
  (0x148, 4, .SLLI .x12 .x13 18),
  (0x14c, 2, .SRLI .x15 .x15 16),
  (0x14e, 2, .SRLI .x13 .x13 4),
  (0x150, 4, .OR .x6 .x15 .x11),
  (0x154, 4, .SRLI .x15 .x14 14),
  (0x158, 2, .OR .x15 .x15 .x12),
  (0x15a, 2, .SW .x13 m(.x2, 24)),
  (0x15c, 4, .SLLI .x12 .x14 4),
  (0x160, 4, .ANDI .x12 .x12 i(1008)),
  (0x164, 2, .ADD .x12 .x12 .x4),
  (0x166, 2, .SRLI .x14 .x14 2),
  (0x168, 2, .LW .x8 m(.x12, 0)),
  (0x16a, 2, .LW .x9 m(.x12, 4)),
  (0x16c, 2, .LW .x10 m(.x12, 8)),
  (0x16e, 2, .LW .x11 m(.x12, 12)),
  (0x170, 2, .JAL .x1 i(136)),
  (0x172, 2, .ADD .x14 .x0 .x15),
  (0x174, 2, .JAL .x1 i(36)),
  (0x176, 2, .LW .x14 m(.x2, 24)),
  (0x178, 2, .JAL .x1 i(32)),
  (0x17a, 2, .ADD .x14 .x0 .x3),
  (0x17c, 2, .JAL .x1 i(28)),
  (0x17e, 2, .ADD .x14 .x0 .x6),
  (0x180, 2, .JAL .x1 i(24))
]

noncomputable def ghashDecC4 : List (Nat × Nat × Operation) := [
  (0x182, 2, .ADD .x14 .x0 .x7),
  (0x184, 2, .JAL .x1 i(20)),
  (0x186, 2, .LW .x12 m(.x2, 0)),
  (0x188, 2, .ADDI .x12 .x12 i((-1))),
  (0x18a, 2, .SW .x12 m(.x2, 0)),
  (0x18c, 4, .BNE .x12 .x0 i((-112))),
  (0x190, 4, .LUI .x13 i(327680)),
  (0x194, 2, .JAL .x0 i((-328))),
  (0x196, 2, .ADDI .x0 .x0 i(0)),
  (0x198, 4, .SLLI .x15 .x8 10),
  (0x19c, 4, .SLLI .x13 .x9 10),
  (0x1a0, 2, .SRLI .x8 .x8 22),
  (0x1a2, 2, .OR .x8 .x8 .x13),
  (0x1a4, 4, .SLLI .x13 .x10 10),
  (0x1a8, 2, .SRLI .x9 .x9 22),
  (0x1aa, 2, .OR .x9 .x9 .x13),
  (0x1ac, 4, .SLLI .x13 .x11 10),
  (0x1b0, 2, .SRLI .x10 .x10 22),
  (0x1b2, 2, .OR .x10 .x10 .x13),
  (0x1b4, 2, .SRLI .x11 .x11 22),
  (0x1b6, 2, .XOR .x11 .x11 .x15),
  (0x1b8, 2, .SRLI .x15 .x15 1),
  (0x1ba, 2, .XOR .x11 .x11 .x15),
  (0x1bc, 2, .SRLI .x15 .x15 1),
  (0x1be, 2, .XOR .x11 .x11 .x15),
  (0x1c0, 2, .SRLI .x15 .x15 5),
  (0x1c2, 2, .XOR .x11 .x11 .x15),
  (0x1c4, 4, .ANDI .x12 .x14 i(240)),
  (0x1c8, 4, .ORI .x12 .x12 i(768)),
  (0x1cc, 4, .SRLI .x14 .x14 4),
  (0x1d0, 2, .LW .x13 m(.x12, 0)),
  (0x1d2, 2, .XOR .x8 .x8 .x13),
  (0x1d4, 2, .LW .x13 m(.x12, 4)),
  (0x1d6, 2, .XOR .x9 .x9 .x13),
  (0x1d8, 2, .LW .x13 m(.x12, 8)),
  (0x1da, 2, .XOR .x10 .x10 .x13),
  (0x1dc, 2, .LW .x13 m(.x12, 12)),
  (0x1de, 2, .XOR .x11 .x11 .x13),
  (0x1e0, 4, .ANDI .x12 .x14 i(1008)),
  (0x1e4, 2, .ADD .x12 .x12 .x4)
]

noncomputable def ghashDecC5 : List (Nat × Nat × Operation) := [
  (0x1e6, 2, .SRLI .x14 .x14 6),
  (0x1e8, 2, .LW .x13 m(.x12, 0)),
  (0x1ea, 2, .XOR .x8 .x8 .x13),
  (0x1ec, 2, .LW .x13 m(.x12, 4)),
  (0x1ee, 2, .XOR .x9 .x9 .x13),
  (0x1f0, 2, .LW .x13 m(.x12, 8)),
  (0x1f2, 2, .XOR .x10 .x10 .x13),
  (0x1f4, 2, .LW .x13 m(.x12, 12)),
  (0x1f6, 2, .XOR .x11 .x11 .x13),
  (0x1f8, 4, .ANDI .x12 .x14 i(1008)),
  (0x1fc, 2, .ADD .x12 .x12 .x5),
  (0x1fe, 2, .SRLI .x14 .x14 6),
  (0x200, 2, .LW .x13 m(.x12, 0)),
  (0x202, 2, .XOR .x8 .x8 .x13),
  (0x204, 2, .LW .x13 m(.x12, 4)),
  (0x206, 2, .XOR .x9 .x9 .x13),
  (0x208, 2, .LW .x13 m(.x12, 8)),
  (0x20a, 2, .XOR .x10 .x10 .x13),
  (0x20c, 2, .LW .x13 m(.x12, 12)),
  (0x20e, 2, .XOR .x11 .x11 .x13),
  (0x210, 4, .ANDI .x12 .x14 i(1008)),
  (0x214, 4, .ORI .x12 .x12 i(1024)),
  (0x218, 2, .LW .x13 m(.x12, 0)),
  (0x21a, 2, .XOR .x8 .x8 .x13),
  (0x21c, 2, .LW .x13 m(.x12, 4)),
  (0x21e, 2, .XOR .x9 .x9 .x13),
  (0x220, 2, .LW .x13 m(.x12, 8)),
  (0x222, 2, .XOR .x10 .x10 .x13),
  (0x224, 2, .LW .x13 m(.x12, 12)),
  (0x226, 2, .XOR .x11 .x11 .x13),
  (0x228, 2, .JALR .x0 .x1 i(0)),
  (0x22a, 2, .ADDI .x0 .x0 i(0)),
  (0x22c, 2, .ADDI .x14 .x0 i(0)),
  (0x22e, 2, .SW .x14 m(.x12, 0)),
  (0x230, 2, .SW .x14 m(.x12, 4)),
  (0x232, 2, .SW .x14 m(.x12, 8)),
  (0x234, 2, .SW .x14 m(.x12, 12)),
  (0x236, 2, .ADD .x13 .x0 .x4),
  (0x238, 4, .SLLI .x15 .x13 4),
  (0x23c, 2, .ADD .x15 .x15 .x12)
]

noncomputable def ghashDecC6 : List (Nat × Nat × Operation) := [
  (0x23e, 2, .SW .x8 m(.x15, 0)),
  (0x240, 2, .SW .x9 m(.x15, 4)),
  (0x242, 2, .SW .x10 m(.x15, 8)),
  (0x244, 2, .SW .x11 m(.x15, 12)),
  (0x246, 2, .ADD .x14 .x0 .x8),
  (0x248, 2, .ANDI .x14 .x14 i(1)),
  (0x24a, 4, .SUB .x14 .x0 .x14),
  (0x24e, 4, .AND .x14 .x14 .x3),
  (0x252, 2, .SRLI .x8 .x8 1),
  (0x254, 4, .SLLI .x15 .x9 31),
  (0x258, 2, .OR .x8 .x8 .x15),
  (0x25a, 2, .SRLI .x9 .x9 1),
  (0x25c, 4, .SLLI .x15 .x10 31),
  (0x260, 2, .OR .x9 .x9 .x15),
  (0x262, 2, .SRLI .x10 .x10 1),
  (0x264, 4, .SLLI .x15 .x11 31),
  (0x268, 2, .OR .x10 .x10 .x15),
  (0x26a, 2, .SRLI .x11 .x11 1),
  (0x26c, 2, .XOR .x11 .x11 .x14),
  (0x26e, 2, .SRLI .x13 .x13 1),
  (0x270, 2, .BNE .x13 .x0 i((-56))),
  (0x272, 2, .SW .x8 m(.x2, 24)),
  (0x274, 2, .SW .x9 m(.x2, 28)),
  (0x276, 2, .SW .x10 m(.x2, 32)),
  (0x278, 2, .SW .x11 m(.x2, 36)),
  (0x27a, 2, .ADDI .x5 .x0 i(2)),
  (0x27c, 4, .SLLI .x6 .x5 4),
  (0x280, 2, .ADD .x6 .x6 .x12),
  (0x282, 2, .ADD .x13 .x0 .x6),
  (0x284, 2, .LW .x8 m(.x13, 0)),
  (0x286, 2, .LW .x9 m(.x13, 4)),
  (0x288, 2, .LW .x10 m(.x13, 8)),
  (0x28a, 2, .LW .x11 m(.x13, 12)),
  (0x28c, 4, .ADDI .x15 .x12 i(16)),
  (0x290, 2, .ADDI .x13 .x13 i(16)),
  (0x292, 2, .LW .x14 m(.x15, 0)),
  (0x294, 2, .XOR .x14 .x14 .x8),
  (0x296, 2, .SW .x14 m(.x13, 0)),
  (0x298, 2, .LW .x14 m(.x15, 4)),
  (0x29a, 2, .XOR .x14 .x14 .x9)
]

noncomputable def ghashDecC7 : List (Nat × Nat × Operation) := [
  (0x29c, 2, .SW .x14 m(.x13, 4)),
  (0x29e, 2, .LW .x14 m(.x15, 8)),
  (0x2a0, 2, .XOR .x14 .x14 .x10),
  (0x2a2, 2, .SW .x14 m(.x13, 8)),
  (0x2a4, 2, .LW .x14 m(.x15, 12)),
  (0x2a6, 2, .XOR .x14 .x14 .x11),
  (0x2a8, 2, .SW .x14 m(.x13, 12)),
  (0x2aa, 2, .ADDI .x15 .x15 i(16)),
  (0x2ac, 2, .ADDI .x13 .x13 i(16)),
  (0x2ae, 4, .BLT .x15 .x6 i((-28))),
  (0x2b2, 2, .SLLI .x5 .x5 1),
  (0x2b4, 4, .BGE .x4 .x5 i((-56))),
  (0x2b8, 2, .LW .x8 m(.x2, 24)),
  (0x2ba, 2, .LW .x9 m(.x2, 28)),
  (0x2bc, 2, .LW .x10 m(.x2, 32)),
  (0x2be, 2, .LW .x11 m(.x2, 36)),
  (0x2c0, 2, .JALR .x0 .x1 i(0))
]

noncomputable def ghashDecChunk : Nat → List (Nat × Nat × Operation)
  | 0 => ghashDecC0
  | 1 => ghashDecC1
  | 2 => ghashDecC2
  | 3 => ghashDecC3
  | 4 => ghashDecC4
  | 5 => ghashDecC5
  | 6 => ghashDecC6
  | 7 => ghashDecC7
  | _ => []

noncomputable def ghashDecEntry (i : Nat) : Nat × Nat × Operation :=
  (ghashDecChunk (i / 40)).getD (i % 40) (0, 0, .ADDI .x0 .x0 i(0))

noncomputable def checkDecChunk (c : List (Nat × Nat × Operation)) : Bool :=
  c.all fun (pc, sz, op) =>
    decide (fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) = some (sz, ⟨op⟩)) &&
    decide (pc ∈ ghashValidPcs)

theorem ghashDecChunks_ok :
    [ghashDecC0, ghashDecC1, ghashDecC2, ghashDecC3,
     ghashDecC4, ghashDecC5, ghashDecC6, ghashDecC7].all checkDecChunk = true := by
  decide +kernel

private theorem ghashDecChunk_lens :
    ghashDecC0.length = 40 ∧ ghashDecC1.length = 40 ∧ ghashDecC2.length = 40 ∧
    ghashDecC3.length = 40 ∧ ghashDecC4.length = 40 ∧ ghashDecC5.length = 40 ∧
    ghashDecC6.length = 40 ∧ ghashDecC7.length = 17 := by
  decide +kernel

theorem ghashDec_at (i : Nat) (hi : i < 297) :
    let e := ghashDecEntry i
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat e.1) = some (e.2.1, ⟨e.2.2⟩) ∧
    e.1 ∈ ghashValidPcs := by
  have hall := List.all_eq_true.mp ghashDecChunks_ok
  have ⟨l0, l1, l2, l3, l4, l5, l6, l7⟩ := ghashDecChunk_lens
  have hchk : checkDecChunk (ghashDecChunk (i / 40)) = true ∧
      i % 40 < (ghashDecChunk (i / 40)).length := by
    have hq : i / 40 = 0 ∨ i / 40 = 1 ∨ i / 40 = 2 ∨ i / 40 = 3 ∨
        i / 40 = 4 ∨ i / 40 = 5 ∨ i / 40 = 6 ∨ i / 40 = 7 := by omega
    rcases hq with h | h | h | h | h | h | h | h <;> rw [h]
    · exact ⟨hall ghashDecC0 (by simp), (by
        rw [ghashDecChunk, l0]
        omega)⟩
    · exact ⟨hall ghashDecC1 (by simp), (by
        rw [ghashDecChunk, l1]
        omega)⟩
    · exact ⟨hall ghashDecC2 (by simp), (by
        rw [ghashDecChunk, l2]
        omega)⟩
    · exact ⟨hall ghashDecC3 (by simp), (by
        rw [ghashDecChunk, l3]
        omega)⟩
    · exact ⟨hall ghashDecC4 (by simp), (by
        rw [ghashDecChunk, l4]
        omega)⟩
    · exact ⟨hall ghashDecC5 (by simp), (by
        rw [ghashDecChunk, l5]
        omega)⟩
    · exact ⟨hall ghashDecC6 (by simp), (by
        rw [ghashDecChunk, l6]
        omega)⟩
    · exact ⟨hall ghashDecC7 (by simp), (by
        rw [ghashDecChunk, l7]
        omega)⟩
  have heq : ghashDecEntry i = (ghashDecChunk (i / 40))[i % 40]'hchk.2 := by
    simp [ghashDecEntry, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hchk.2]
  have hmem : ghashDecEntry i ∈ ghashDecChunk (i / 40) := by
    rw [heq]
    exact List.getElem_mem ..
  have hok := List.all_eq_true.mp hchk.1 _ hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact hok

/-- Fast O(1) lookup of exact `fetchDecode` at instruction index `i < 297`. -/
theorem ghashFd (i : Nat) (hi : i < 297) :
    let e := ghashDecEntry i
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat e.1) = some (e.2.1, ⟨e.2.2⟩) :=
  (ghashDec_at i hi).1

/-- Fast O(1) lookup of `pc ∈ ghashValidPcs` at instruction index `i < 297`. -/
theorem ghashValidPc (i : Nat) (hi : i < 297) :
    (ghashDecEntry i).1 ∈ ghashValidPcs :=
  (ghashDec_at i hi).2

/-- Exact `bioDecode` at the 4 `c.mv rd, x31` clock-read PCs (`0x26, 0x58, 0x82, 0xac`). -/
theorem ghashClkBioDecode_all :
    bioDecode (readU16LE ghashImg 0x26) (readU32LE ghashImg 0x26) =
      some ⟨⟨.ADD .x12 .x0 .x31⟩, 2, .x0, .x31, true, true, some .x12⟩ ∧
    bioDecode (readU16LE ghashImg 0x58) (readU32LE ghashImg 0x58) =
      some ⟨⟨.ADD .x14 .x0 .x31⟩, 2, .x0, .x31, true, true, some .x14⟩ ∧
    bioDecode (readU16LE ghashImg 0x82) (readU32LE ghashImg 0x82) =
      some ⟨⟨.ADD .x15 .x0 .x31⟩, 2, .x0, .x31, true, true, some .x15⟩ ∧
    bioDecode (readU16LE ghashImg 0xac) (readU32LE ghashImg 0xac) =
      some ⟨⟨.ADD .x15 .x0 .x31⟩, 2, .x0, .x31, true, true, some .x15⟩ := by
  have h16 : readU16LE ghashImg 0x26 = 0x867e#16 ∧ readU16LE ghashImg 0x58 = 0x877e#16 ∧
      readU16LE ghashImg 0x82 = 0x87fe#16 ∧ readU16LE ghashImg 0xac = 0x87fe#16 := by
    decide +kernel
  have hcmv : ∀ (lo : BitVec 16) (full : BitVec 32) (rd : Reg),
      lo.extractLsb' 0 2 ≠ 3#2 →
      bioDecode lo full = bioDecode lo 0#32 := fun lo full _ h => by
    unfold bioDecode
    simp [h]
  obtain ⟨e1, e2, e3, e4⟩ := h16
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1, hcmv _ _ .x12 (by decide)]
    rfl
  · rw [e2, hcmv _ _ .x14 (by decide)]
    rfl
  · rw [e3, hcmv _ _ .x15 (by decide)]
    rfl
  · rw [e4, hcmv _ _ .x15 (by decide)]
    rfl


/-! ## Concrete Per-PC Decode & Valid-PC Theorems (Zero `ghashDecEntry` in Types) -/

private meta def hexNat : Nat → String
  | 0 => "0"
  | n + 1 =>
    let rec go : Nat → String → String
      | 0, acc => acc
      | k + 1, acc =>
        let d := (k + 1) % 16
        let c := Char.ofNat (if d < 10 then '0'.toNat + d else 'a'.toNat + d - 10)
        go ((k + 1) / 16) (String.singleton c ++ acc)
    go (n + 1) ""

private meta def natOfExpr? (e : Lean.Expr) : Option Nat :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | .app (.app (.app (.const ``OfNat.ofNat _) _) (.lit (.natVal n))) _ => some n
  | _ => none

private meta partial def unpackChunkExpr (e : Lean.Expr) :
    Lean.MetaM (Array (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let e ← Lean.Meta.whnf e
  match e with
  | .app (.app (.app (.const ``List.cons _) _) h) t =>
    let h ← Lean.Meta.whnf h
    let rest ← unpackChunkExpr t
    match h with
    | .app (.app (.app (.app (.const ``Prod.mk _) _) _) pc) p2 =>
      let p2 ← Lean.Meta.whnf p2
      match p2 with
      | .app (.app (.app (.app (.const ``Prod.mk _) _) _) sz) op =>
        return #[(pc, sz, op)] ++ rest
      | _ => throwError "bad pair2 {p2}"
    | _ => throwError "bad pair1 {h}"
  | .app (.const ``List.nil _) _ => return #[]
  | _ => throwError "bad list {e}"

local elab "gen_ghash_decs" : command => do
  let ns := `LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash
  let chunks := #[`ghashDecC0, `ghashDecC1, `ghashDecC2, `ghashDecC3,
    `ghashDecC4, `ghashDecC5, `ghashDecC6, `ghashDecC7]
  let mut idx := 0
  for c in chunks do
    let items ← Lean.Elab.Command.liftTermElabM <| unpackChunkExpr (Lean.mkConst (ns ++ c))
    for (pcE, szE, opE) in items do
      let some pcNat := natOfExpr? pcE | throwError "non-literal pc {pcE}"
      let thmName := ns ++ Lean.Name.mkSimple s!"dec_0x{hexNat pcNat}"
      let iE := Lean.mkNatLit idx
      let (ty, pf) ← Lean.Elab.Command.liftTermElabM do
        let instr ← Lean.Meta.mkAppM ``Instr.mk #[opE]
        let pair ← Lean.Meta.mkAppM ``Prod.mk #[szE, instr]
        let rhs ← Lean.Meta.mkAppM ``Option.some #[pair]
        let pcI64 ← Lean.Meta.mkAppM ``Int64.ofNat #[pcE]
        let z32 ← Lean.Meta.mkAppM ``BitVec.ofNat #[Lean.mkNatLit 32, Lean.mkNatLit 0]
        let lhs ← Lean.Meta.mkAppM ``fetchDecode
          #[Lean.mkConst ``Config.rv32imc, Lean.mkConst (ns ++ `ghashImg), z32, pcI64]
        let eq ← Lean.Meta.mkEq lhs rhs
        let mem ← Lean.Meta.mkAppM ``Membership.mem #[Lean.mkConst (ns ++ `ghashValidPcs), pcE]
        let ty ← Lean.Meta.mkAppM ``And #[eq, mem]
        let ltProp ← Lean.Meta.mkAppM ``LT.lt #[iE, Lean.mkNatLit 297]
        let decInst ← Lean.Meta.synthInstance (← Lean.Meta.mkAppM ``Decidable #[ltProp])
        let hLt ← Lean.Meta.mkAppOptM ``of_decide_eq_true #[some ltProp, some decInst,
          some (← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.true))]
        pure (ty, Lean.mkApp2 (Lean.mkConst (ns ++ `ghashDec_at)) iE hLt)
      Lean.Elab.Command.liftCoreM <| Lean.addDecl <| .thmDecl {
        name := thmName
        levelParams := []
        type := ty
        value := pf
      }
      idx := idx + 1

gen_ghash_decs

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash
