/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash.Core3Step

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

noncomputable def ghashDecC0 : List (Nat × Nat × Operation) := [
  (0x0, 4, .LUI (.x2) (.int64 1)),
  (0x4, 4, .ADDI (.x2) (.x2) (.int64 (-2048))),
  (0x8, 4, .ADDI (.x2) (.x2) (.int64 (-1328))),
  (0xc, 2, .SW (.x0) { base := .x2, offset := .int64 40 }),
  (0xe, 2, .SW (.x0) { base := .x2, offset := .int64 44 }),
  (0x10, 4, .LUI (.x13) (.int64 327680)),
  (0x14, 2, .LW (.x15) { base := .x2, offset := .int64 44 }),
  (0x16, 2, .LW (.x14) { base := .x13, offset := .int64 4 }),
  (0x18, 4, .BNE (.x14) (.x15) (.int64 12)),
  (0x1c, 2, .ADDI (.x12) (.x0) (.int64 16)),
  (0x1e, 2, .ADDI (.x12) (.x12) (.int64 (-1))),
  (0x20, 2, .BNE (.x12) (.x0) (.int64 (-2))),
  (0x22, 2, .JAL (.x0) (.int64 (-12))),
  (0x24, 2, .SW (.x14) { base := .x2, offset := .int64 16 }),
  (0x26, 2, .ADD (.x12) (.x0) (.x31)),
  (0x28, 2, .SW (.x12) { base := .x2, offset := .int64 8 }),
  (0x2a, 2, .SW (.x0) { base := .x2, offset := .int64 12 }),
  (0x2c, 2, .LW (.x11) { base := .x13, offset := .int64 12 }),
  (0x2e, 2, .BEQ (.x11) (.x0) (.int64 42)),
  (0x30, 2, .ADDI (.x11) (.x11) (.int64 (-1))),
  (0x32, 2, .BEQ (.x11) (.x0) (.int64 78)),
  (0x34, 2, .ADDI (.x11) (.x11) (.int64 (-1))),
  (0x36, 2, .BEQ (.x11) (.x0) (.int64 138)),
  (0x38, 2, .ADDI (.x11) (.x11) (.int64 (-1))),
  (0x3a, 2, .BEQ (.x11) (.x0) (.int64 132)),
  (0x3c, 2, .ADDI (.x11) (.x11) (.int64 (-1))),
  (0x3e, 2, .BEQ (.x11) (.x0) (.int64 6)),
  (0x40, 2, .ADDI (.x12) (.x0) (.int64 2)),
  (0x42, 2, .JAL (.x0) (.int64 52)),
  (0x44, 2, .ADDI (.x8) (.x0) (.int64 0)),
  (0x46, 2, .ADDI (.x9) (.x0) (.int64 0)),
  (0x48, 2, .ADDI (.x10) (.x0) (.int64 0)),
  (0x4a, 2, .ADDI (.x11) (.x0) (.int64 0)),
  (0x4c, 4, .ADDI (.x12) (.x13) (.int64 48)),
  (0x50, 2, .SW (.x8) { base := .x12, offset := .int64 0 }),
  (0x52, 2, .SW (.x9) { base := .x12, offset := .int64 4 }),
  (0x54, 2, .SW (.x10) { base := .x12, offset := .int64 8 }),
  (0x56, 2, .SW (.x11) { base := .x12, offset := .int64 12 }),
  (0x58, 2, .ADD (.x14) (.x0) (.x31)),
  (0x5a, 2, .LW (.x15) { base := .x2, offset := .int64 8 })
]

noncomputable def ghashDecC1 : List (Nat × Nat × Operation) := [
  (0x5c, 2, .SUB (.x14) (.x14) (.x15)),
  (0x5e, 2, .LW (.x15) { base := .x2, offset := .int64 12 }),
  (0x60, 2, .LW (.x12) { base := .x2, offset := .int64 40 }),
  (0x62, 2, .ADDI (.x12) (.x12) (.int64 1)),
  (0x64, 2, .SW (.x12) { base := .x2, offset := .int64 40 }),
  (0x66, 2, .SW (.x14) { base := .x13, offset := .int64 64 }),
  (0x68, 2, .SW (.x15) { base := .x13, offset := .int64 68 }),
  (0x6a, 2, .SW (.x12) { base := .x13, offset := .int64 72 }),
  (0x6c, 2, .ADDI (.x12) (.x0) (.int64 0)),
  (0x6e, 2, .JAL (.x0) (.int64 8)),
  (0x70, 2, .ADDI (.x12) (.x0) (.int64 3)),
  (0x72, 2, .JAL (.x0) (.int64 4)),
  (0x74, 2, .ADDI (.x12) (.x0) (.int64 4)),
  (0x76, 2, .SW (.x12) { base := .x13, offset := .int64 16 }),
  (0x78, 2, .LW (.x15) { base := .x2, offset := .int64 16 }),
  (0x7a, 2, .SW (.x15) { base := .x2, offset := .int64 44 }),
  (0x7c, 2, .SW (.x15) { base := .x13, offset := .int64 8 }),
  (0x7e, 2, .JAL (.x0) (.int64 (-110))),
  (0x80, 2, .SW (.x0) { base := .x2, offset := .int64 0 }),
  (0x82, 2, .ADD (.x15) (.x0) (.x31)),
  (0x84, 2, .SW (.x15) { base := .x2, offset := .int64 12 }),
  (0x86, 2, .LW (.x8) { base := .x13, offset := .int64 32 }),
  (0x88, 2, .LW (.x9) { base := .x13, offset := .int64 36 }),
  (0x8a, 2, .LW (.x10) { base := .x13, offset := .int64 40 }),
  (0x8c, 2, .LW (.x11) { base := .x13, offset := .int64 44 }),
  (0x8e, 4, .LUI (.x3) (.int64 921600)),
  (0x92, 4, .ADDI (.x12) (.x0) (.int64 1024)),
  (0x96, 4, .ADDI (.x4) (.x0) (.int64 32)),
  (0x9a, 2, .JAL (.x1) (.int64 402)),
  (0x9c, 4, .ADDI (.x12) (.x12) (.int64 1024)),
  (0xa0, 4, .SRLI (.x14) (.x12) 12),
  (0xa4, 2, .BEQ (.x14) (.x0) (.int64 (-10))),
  (0xa6, 2, .ADDI (.x12) (.x2) (.int64 48)),
  (0xa8, 2, .ADDI (.x4) (.x0) (.int64 8)),
  (0xaa, 2, .JAL (.x1) (.int64 386)),
  (0xac, 2, .ADD (.x15) (.x0) (.x31)),
  (0xae, 2, .LW (.x14) { base := .x2, offset := .int64 12 }),
  (0xb0, 2, .SUB (.x15) (.x15) (.x14)),
  (0xb2, 2, .SW (.x15) { base := .x2, offset := .int64 12 }),
  (0xb4, 4, .LUI (.x13) (.int64 327680))
]

noncomputable def ghashDecC2 : List (Nat × Nat × Operation) := [
  (0xb8, 2, .LW (.x12) { base := .x2, offset := .int64 0 }),
  (0xba, 2, .BEQ (.x12) (.x0) (.int64 (-118))),
  (0xbc, 2, .JAL (.x0) (.int64 62)),
  (0xbe, 2, .ADDI (.x11) (.x0) (.int64 1)),
  (0xc0, 4, .ADDI (.x12) (.x13) (.int64 16)),
  (0xc4, 2, .LW (.x8) { base := .x12, offset := .int64 4 }),
  (0xc6, 2, .LW (.x9) { base := .x12, offset := .int64 8 }),
  (0xc8, 2, .LW (.x10) { base := .x12, offset := .int64 12 }),
  (0xca, 4, .ANDI (.x14) (.x8) (.int64 3)),
  (0xce, 2, .BNE (.x14) (.x0) (.int64 (-94))),
  (0xd0, 4, .ADDI (.x14) (.x13) (.int64 128)),
  (0xd4, 4, .BLTU (.x8) (.x14) (.int64 (-100))),
  (0xd8, 4, .LUI (.x15) (.int64 327711)),
  (0xdc, 4, .BGEU (.x8) (.x15) (.int64 (-108))),
  (0xe0, 2, .BEQ (.x9) (.x0) (.int64 (-108))),
  (0xe2, 4, .SRLI (.x14) (.x9) 13),
  (0xe6, 2, .BNE (.x14) (.x0) (.int64 (-114))),
  (0xe8, 2, .SW (.x9) { base := .x2, offset := .int64 0 }),
  (0xea, 2, .SLLI (.x9) (.x9) 4),
  (0xec, 2, .ADD (.x9) (.x9) (.x8)),
  (0xee, 4, .BLTU (.x15) (.x9) (.int64 (-122))),
  (0xf2, 2, .SW (.x8) { base := .x2, offset := .int64 4 }),
  (0xf4, 2, .BEQ (.x11) (.x0) (.int64 6)),
  (0xf6, 2, .ANDI (.x10) (.x10) (.int64 2)),
  (0xf8, 2, .BNE (.x10) (.x0) (.int64 (-118))),
  (0xfa, 2, .ADDI (.x5) (.x0) (.int64 2)),
  (0xfc, 2, .SLLI (.x5) (.x5) 10),
  (0xfe, 4, .ADDI (.x4) (.x5) (.int64 1024)),
  (0x102, 2, .ADDI (.x8) (.x0) (.int64 0)),
  (0x104, 2, .ADDI (.x9) (.x0) (.int64 0)),
  (0x106, 2, .ADDI (.x10) (.x0) (.int64 0)),
  (0x108, 2, .ADDI (.x11) (.x0) (.int64 0)),
  (0x10a, 2, .LW (.x14) { base := .x13, offset := .int64 28 }),
  (0x10c, 2, .ANDI (.x14) (.x14) (.int64 1)),
  (0x10e, 2, .BNE (.x14) (.x0) (.int64 14)),
  (0x110, 4, .ADDI (.x12) (.x13) (.int64 48)),
  (0x114, 2, .LW (.x8) { base := .x12, offset := .int64 0 }),
  (0x116, 2, .LW (.x9) { base := .x12, offset := .int64 4 }),
  (0x118, 2, .LW (.x10) { base := .x12, offset := .int64 8 }),
  (0x11a, 2, .LW (.x11) { base := .x12, offset := .int64 12 })
]

noncomputable def ghashDecC3 : List (Nat × Nat × Operation) := [
  (0x11c, 2, .LW (.x12) { base := .x2, offset := .int64 4 }),
  (0x11e, 2, .LW (.x14) { base := .x12, offset := .int64 0 }),
  (0x120, 2, .LW (.x13) { base := .x12, offset := .int64 4 }),
  (0x122, 2, .LW (.x15) { base := .x12, offset := .int64 8 }),
  (0x124, 2, .XOR (.x14) (.x14) (.x8)),
  (0x126, 2, .XOR (.x13) (.x13) (.x9)),
  (0x128, 2, .XOR (.x15) (.x15) (.x10)),
  (0x12a, 2, .LW (.x8) { base := .x12, offset := .int64 12 }),
  (0x12c, 2, .XOR (.x8) (.x8) (.x11)),
  (0x12e, 2, .ADDI (.x12) (.x12) (.int64 16)),
  (0x130, 4, .SW (.x12) { base := .x2, offset := .int64 4 }),
  (0x134, 4, .SLLI (.x12) (.x15) 6),
  (0x138, 4, .SRLI (.x11) (.x13) 26),
  (0x13c, 4, .OR (.x3) (.x12) (.x11)),
  (0x140, 4, .SLLI (.x11) (.x8) 16),
  (0x144, 4, .SRLI (.x7) (.x8) 6),
  (0x148, 4, .SLLI (.x12) (.x13) 18),
  (0x14c, 2, .SRLI (.x15) (.x15) 16),
  (0x14e, 2, .SRLI (.x13) (.x13) 4),
  (0x150, 4, .OR (.x6) (.x15) (.x11)),
  (0x154, 4, .SRLI (.x15) (.x14) 14),
  (0x158, 2, .OR (.x15) (.x15) (.x12)),
  (0x15a, 2, .SW (.x13) { base := .x2, offset := .int64 24 }),
  (0x15c, 4, .SLLI (.x12) (.x14) 4),
  (0x160, 4, .ANDI (.x12) (.x12) (.int64 1008)),
  (0x164, 2, .ADD (.x12) (.x12) (.x4)),
  (0x166, 2, .SRLI (.x14) (.x14) 2),
  (0x168, 2, .LW (.x8) { base := .x12, offset := .int64 0 }),
  (0x16a, 2, .LW (.x9) { base := .x12, offset := .int64 4 }),
  (0x16c, 2, .LW (.x10) { base := .x12, offset := .int64 8 }),
  (0x16e, 2, .LW (.x11) { base := .x12, offset := .int64 12 }),
  (0x170, 2, .JAL (.x1) (.int64 136)),
  (0x172, 2, .ADD (.x14) (.x0) (.x15)),
  (0x174, 2, .JAL (.x1) (.int64 36)),
  (0x176, 2, .LW (.x14) { base := .x2, offset := .int64 24 }),
  (0x178, 2, .JAL (.x1) (.int64 32)),
  (0x17a, 2, .ADD (.x14) (.x0) (.x3)),
  (0x17c, 2, .JAL (.x1) (.int64 28)),
  (0x17e, 2, .ADD (.x14) (.x0) (.x6)),
  (0x180, 2, .JAL (.x1) (.int64 24))
]

noncomputable def ghashDecC4 : List (Nat × Nat × Operation) := [
  (0x182, 2, .ADD (.x14) (.x0) (.x7)),
  (0x184, 2, .JAL (.x1) (.int64 20)),
  (0x186, 2, .LW (.x12) { base := .x2, offset := .int64 0 }),
  (0x188, 2, .ADDI (.x12) (.x12) (.int64 (-1))),
  (0x18a, 2, .SW (.x12) { base := .x2, offset := .int64 0 }),
  (0x18c, 4, .BNE (.x12) (.x0) (.int64 (-112))),
  (0x190, 4, .LUI (.x13) (.int64 327680)),
  (0x194, 2, .JAL (.x0) (.int64 (-328))),
  (0x196, 2, .ADDI (.x0) (.x0) (.int64 0)),
  (0x198, 4, .SLLI (.x15) (.x8) 10),
  (0x19c, 4, .SLLI (.x13) (.x9) 10),
  (0x1a0, 2, .SRLI (.x8) (.x8) 22),
  (0x1a2, 2, .OR (.x8) (.x8) (.x13)),
  (0x1a4, 4, .SLLI (.x13) (.x10) 10),
  (0x1a8, 2, .SRLI (.x9) (.x9) 22),
  (0x1aa, 2, .OR (.x9) (.x9) (.x13)),
  (0x1ac, 4, .SLLI (.x13) (.x11) 10),
  (0x1b0, 2, .SRLI (.x10) (.x10) 22),
  (0x1b2, 2, .OR (.x10) (.x10) (.x13)),
  (0x1b4, 2, .SRLI (.x11) (.x11) 22),
  (0x1b6, 2, .XOR (.x11) (.x11) (.x15)),
  (0x1b8, 2, .SRLI (.x15) (.x15) 1),
  (0x1ba, 2, .XOR (.x11) (.x11) (.x15)),
  (0x1bc, 2, .SRLI (.x15) (.x15) 1),
  (0x1be, 2, .XOR (.x11) (.x11) (.x15)),
  (0x1c0, 2, .SRLI (.x15) (.x15) 5),
  (0x1c2, 2, .XOR (.x11) (.x11) (.x15)),
  (0x1c4, 4, .ANDI (.x12) (.x14) (.int64 240)),
  (0x1c8, 4, .ORI (.x12) (.x12) (.int64 768)),
  (0x1cc, 4, .SRLI (.x14) (.x14) 4),
  (0x1d0, 2, .LW (.x13) { base := .x12, offset := .int64 0 }),
  (0x1d2, 2, .XOR (.x8) (.x8) (.x13)),
  (0x1d4, 2, .LW (.x13) { base := .x12, offset := .int64 4 }),
  (0x1d6, 2, .XOR (.x9) (.x9) (.x13)),
  (0x1d8, 2, .LW (.x13) { base := .x12, offset := .int64 8 }),
  (0x1da, 2, .XOR (.x10) (.x10) (.x13)),
  (0x1dc, 2, .LW (.x13) { base := .x12, offset := .int64 12 }),
  (0x1de, 2, .XOR (.x11) (.x11) (.x13)),
  (0x1e0, 4, .ANDI (.x12) (.x14) (.int64 1008)),
  (0x1e4, 2, .ADD (.x12) (.x12) (.x4))
]

noncomputable def ghashDecC5 : List (Nat × Nat × Operation) := [
  (0x1e6, 2, .SRLI (.x14) (.x14) 6),
  (0x1e8, 2, .LW (.x13) { base := .x12, offset := .int64 0 }),
  (0x1ea, 2, .XOR (.x8) (.x8) (.x13)),
  (0x1ec, 2, .LW (.x13) { base := .x12, offset := .int64 4 }),
  (0x1ee, 2, .XOR (.x9) (.x9) (.x13)),
  (0x1f0, 2, .LW (.x13) { base := .x12, offset := .int64 8 }),
  (0x1f2, 2, .XOR (.x10) (.x10) (.x13)),
  (0x1f4, 2, .LW (.x13) { base := .x12, offset := .int64 12 }),
  (0x1f6, 2, .XOR (.x11) (.x11) (.x13)),
  (0x1f8, 4, .ANDI (.x12) (.x14) (.int64 1008)),
  (0x1fc, 2, .ADD (.x12) (.x12) (.x5)),
  (0x1fe, 2, .SRLI (.x14) (.x14) 6),
  (0x200, 2, .LW (.x13) { base := .x12, offset := .int64 0 }),
  (0x202, 2, .XOR (.x8) (.x8) (.x13)),
  (0x204, 2, .LW (.x13) { base := .x12, offset := .int64 4 }),
  (0x206, 2, .XOR (.x9) (.x9) (.x13)),
  (0x208, 2, .LW (.x13) { base := .x12, offset := .int64 8 }),
  (0x20a, 2, .XOR (.x10) (.x10) (.x13)),
  (0x20c, 2, .LW (.x13) { base := .x12, offset := .int64 12 }),
  (0x20e, 2, .XOR (.x11) (.x11) (.x13)),
  (0x210, 4, .ANDI (.x12) (.x14) (.int64 1008)),
  (0x214, 4, .ORI (.x12) (.x12) (.int64 1024)),
  (0x218, 2, .LW (.x13) { base := .x12, offset := .int64 0 }),
  (0x21a, 2, .XOR (.x8) (.x8) (.x13)),
  (0x21c, 2, .LW (.x13) { base := .x12, offset := .int64 4 }),
  (0x21e, 2, .XOR (.x9) (.x9) (.x13)),
  (0x220, 2, .LW (.x13) { base := .x12, offset := .int64 8 }),
  (0x222, 2, .XOR (.x10) (.x10) (.x13)),
  (0x224, 2, .LW (.x13) { base := .x12, offset := .int64 12 }),
  (0x226, 2, .XOR (.x11) (.x11) (.x13)),
  (0x228, 2, .JALR (.x0) (.x1) (.int64 0)),
  (0x22a, 2, .ADDI (.x0) (.x0) (.int64 0)),
  (0x22c, 2, .ADDI (.x14) (.x0) (.int64 0)),
  (0x22e, 2, .SW (.x14) { base := .x12, offset := .int64 0 }),
  (0x230, 2, .SW (.x14) { base := .x12, offset := .int64 4 }),
  (0x232, 2, .SW (.x14) { base := .x12, offset := .int64 8 }),
  (0x234, 2, .SW (.x14) { base := .x12, offset := .int64 12 }),
  (0x236, 2, .ADD (.x13) (.x0) (.x4)),
  (0x238, 4, .SLLI (.x15) (.x13) 4),
  (0x23c, 2, .ADD (.x15) (.x15) (.x12))
]

noncomputable def ghashDecC6 : List (Nat × Nat × Operation) := [
  (0x23e, 2, .SW (.x8) { base := .x15, offset := .int64 0 }),
  (0x240, 2, .SW (.x9) { base := .x15, offset := .int64 4 }),
  (0x242, 2, .SW (.x10) { base := .x15, offset := .int64 8 }),
  (0x244, 2, .SW (.x11) { base := .x15, offset := .int64 12 }),
  (0x246, 2, .ADD (.x14) (.x0) (.x8)),
  (0x248, 2, .ANDI (.x14) (.x14) (.int64 1)),
  (0x24a, 4, .SUB (.x14) (.x0) (.x14)),
  (0x24e, 4, .AND (.x14) (.x14) (.x3)),
  (0x252, 2, .SRLI (.x8) (.x8) 1),
  (0x254, 4, .SLLI (.x15) (.x9) 31),
  (0x258, 2, .OR (.x8) (.x8) (.x15)),
  (0x25a, 2, .SRLI (.x9) (.x9) 1),
  (0x25c, 4, .SLLI (.x15) (.x10) 31),
  (0x260, 2, .OR (.x9) (.x9) (.x15)),
  (0x262, 2, .SRLI (.x10) (.x10) 1),
  (0x264, 4, .SLLI (.x15) (.x11) 31),
  (0x268, 2, .OR (.x10) (.x10) (.x15)),
  (0x26a, 2, .SRLI (.x11) (.x11) 1),
  (0x26c, 2, .XOR (.x11) (.x11) (.x14)),
  (0x26e, 2, .SRLI (.x13) (.x13) 1),
  (0x270, 2, .BNE (.x13) (.x0) (.int64 (-56))),
  (0x272, 2, .SW (.x8) { base := .x2, offset := .int64 24 }),
  (0x274, 2, .SW (.x9) { base := .x2, offset := .int64 28 }),
  (0x276, 2, .SW (.x10) { base := .x2, offset := .int64 32 }),
  (0x278, 2, .SW (.x11) { base := .x2, offset := .int64 36 }),
  (0x27a, 2, .ADDI (.x5) (.x0) (.int64 2)),
  (0x27c, 4, .SLLI (.x6) (.x5) 4),
  (0x280, 2, .ADD (.x6) (.x6) (.x12)),
  (0x282, 2, .ADD (.x13) (.x0) (.x6)),
  (0x284, 2, .LW (.x8) { base := .x13, offset := .int64 0 }),
  (0x286, 2, .LW (.x9) { base := .x13, offset := .int64 4 }),
  (0x288, 2, .LW (.x10) { base := .x13, offset := .int64 8 }),
  (0x28a, 2, .LW (.x11) { base := .x13, offset := .int64 12 }),
  (0x28c, 4, .ADDI (.x15) (.x12) (.int64 16)),
  (0x290, 2, .ADDI (.x13) (.x13) (.int64 16)),
  (0x292, 2, .LW (.x14) { base := .x15, offset := .int64 0 }),
  (0x294, 2, .XOR (.x14) (.x14) (.x8)),
  (0x296, 2, .SW (.x14) { base := .x13, offset := .int64 0 }),
  (0x298, 2, .LW (.x14) { base := .x15, offset := .int64 4 }),
  (0x29a, 2, .XOR (.x14) (.x14) (.x9))
]

noncomputable def ghashDecC7 : List (Nat × Nat × Operation) := [
  (0x29c, 2, .SW (.x14) { base := .x13, offset := .int64 4 }),
  (0x29e, 2, .LW (.x14) { base := .x15, offset := .int64 8 }),
  (0x2a0, 2, .XOR (.x14) (.x14) (.x10)),
  (0x2a2, 2, .SW (.x14) { base := .x13, offset := .int64 8 }),
  (0x2a4, 2, .LW (.x14) { base := .x15, offset := .int64 12 }),
  (0x2a6, 2, .XOR (.x14) (.x14) (.x11)),
  (0x2a8, 2, .SW (.x14) { base := .x13, offset := .int64 12 }),
  (0x2aa, 2, .ADDI (.x15) (.x15) (.int64 16)),
  (0x2ac, 2, .ADDI (.x13) (.x13) (.int64 16)),
  (0x2ae, 4, .BLT (.x15) (.x6) (.int64 (-28))),
  (0x2b2, 2, .SLLI (.x5) (.x5) 1),
  (0x2b4, 4, .BGE (.x4) (.x5) (.int64 (-56))),
  (0x2b8, 2, .LW (.x8) { base := .x2, offset := .int64 24 }),
  (0x2ba, 2, .LW (.x9) { base := .x2, offset := .int64 28 }),
  (0x2bc, 2, .LW (.x10) { base := .x2, offset := .int64 32 }),
  (0x2be, 2, .LW (.x11) { base := .x2, offset := .int64 36 }),
  (0x2c0, 2, .JALR (.x0) (.x1) (.int64 0))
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
  (ghashDecChunk (i / 40)).getD (i % 40) (0, 0, .ADDI .x0 .x0 (.int64 0))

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
    rcases hq with h | h | h | h | h | h | h | h
    · rw [h]; exact ⟨hall ghashDecC0 (by simp), by rw [ghashDecChunk, l0]; omega⟩
    · rw [h]; exact ⟨hall ghashDecC1 (by simp), by rw [ghashDecChunk, l1]; omega⟩
    · rw [h]; exact ⟨hall ghashDecC2 (by simp), by rw [ghashDecChunk, l2]; omega⟩
    · rw [h]; exact ⟨hall ghashDecC3 (by simp), by rw [ghashDecChunk, l3]; omega⟩
    · rw [h]; exact ⟨hall ghashDecC4 (by simp), by rw [ghashDecChunk, l4]; omega⟩
    · rw [h]; exact ⟨hall ghashDecC5 (by simp), by rw [ghashDecChunk, l5]; omega⟩
    · rw [h]; exact ⟨hall ghashDecC6 (by simp), by rw [ghashDecChunk, l6]; omega⟩
    · rw [h]; exact ⟨hall ghashDecC7 (by simp), by rw [ghashDecChunk, l7]; omega⟩
  have heq : ghashDecEntry i = (ghashDecChunk (i / 40))[i % 40]'hchk.2 := by
    simp [ghashDecEntry, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hchk.2]
  have hmem : ghashDecEntry i ∈ ghashDecChunk (i / 40) := by
    rw [heq]; exact List.getElem_mem ..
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
    unfold bioDecode; simp [h]
  obtain ⟨e1, e2, e3, e4⟩ := h16
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1, hcmv _ _ .x12 (by decide)]; rfl
  · rw [e2, hcmv _ _ .x14 (by decide)]; rfl
  · rw [e3, hcmv _ _ .x15 (by decide)]; rfl
  · rw [e4, hcmv _ _ .x15 (by decide)]; rfl


/-! ## Concrete Per-PC Decode & Valid-PC Theorems (Zero `ghashDecEntry` in Types) -/

theorem dec_0x0 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x0) =
      some (4, ⟨.LUI (.x2) (.int64 1)⟩) ∧
    0x0 ∈ ghashValidPcs :=
  ghashDec_at 0 (by decide)
theorem dec_0x4 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x4) =
      some (4, ⟨.ADDI (.x2) (.x2) (.int64 (-2048))⟩) ∧
    0x4 ∈ ghashValidPcs :=
  ghashDec_at 1 (by decide)
theorem dec_0x8 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x8) =
      some (4, ⟨.ADDI (.x2) (.x2) (.int64 (-1328))⟩) ∧
    0x8 ∈ ghashValidPcs :=
  ghashDec_at 2 (by decide)
theorem dec_0xc :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xc) =
      some (2, ⟨.SW (.x0) { base := .x2, offset := .int64 40 }⟩) ∧
    0xc ∈ ghashValidPcs :=
  ghashDec_at 3 (by decide)
theorem dec_0xe :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xe) =
      some (2, ⟨.SW (.x0) { base := .x2, offset := .int64 44 }⟩) ∧
    0xe ∈ ghashValidPcs :=
  ghashDec_at 4 (by decide)
theorem dec_0x10 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x10) =
      some (4, ⟨.LUI (.x13) (.int64 327680)⟩) ∧
    0x10 ∈ ghashValidPcs :=
  ghashDec_at 5 (by decide)
theorem dec_0x14 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x14) =
      some (2, ⟨.LW (.x15) { base := .x2, offset := .int64 44 }⟩) ∧
    0x14 ∈ ghashValidPcs :=
  ghashDec_at 6 (by decide)
theorem dec_0x16 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x16) =
      some (2, ⟨.LW (.x14) { base := .x13, offset := .int64 4 }⟩) ∧
    0x16 ∈ ghashValidPcs :=
  ghashDec_at 7 (by decide)
theorem dec_0x18 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x18) =
      some (4, ⟨.BNE (.x14) (.x15) (.int64 12)⟩) ∧
    0x18 ∈ ghashValidPcs :=
  ghashDec_at 8 (by decide)
theorem dec_0x1c :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1c) =
      some (2, ⟨.ADDI (.x12) (.x0) (.int64 16)⟩) ∧
    0x1c ∈ ghashValidPcs :=
  ghashDec_at 9 (by decide)
theorem dec_0x1e :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1e) =
      some (2, ⟨.ADDI (.x12) (.x12) (.int64 (-1))⟩) ∧
    0x1e ∈ ghashValidPcs :=
  ghashDec_at 10 (by decide)
theorem dec_0x20 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x20) =
      some (2, ⟨.BNE (.x12) (.x0) (.int64 (-2))⟩) ∧
    0x20 ∈ ghashValidPcs :=
  ghashDec_at 11 (by decide)
theorem dec_0x22 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x22) =
      some (2, ⟨.JAL (.x0) (.int64 (-12))⟩) ∧
    0x22 ∈ ghashValidPcs :=
  ghashDec_at 12 (by decide)
theorem dec_0x24 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x24) =
      some (2, ⟨.SW (.x14) { base := .x2, offset := .int64 16 }⟩) ∧
    0x24 ∈ ghashValidPcs :=
  ghashDec_at 13 (by decide)
theorem dec_0x26 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x26) =
      some (2, ⟨.ADD (.x12) (.x0) (.x31)⟩) ∧
    0x26 ∈ ghashValidPcs :=
  ghashDec_at 14 (by decide)
theorem dec_0x28 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x28) =
      some (2, ⟨.SW (.x12) { base := .x2, offset := .int64 8 }⟩) ∧
    0x28 ∈ ghashValidPcs :=
  ghashDec_at 15 (by decide)
theorem dec_0x2a :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x2a) =
      some (2, ⟨.SW (.x0) { base := .x2, offset := .int64 12 }⟩) ∧
    0x2a ∈ ghashValidPcs :=
  ghashDec_at 16 (by decide)
theorem dec_0x2c :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x2c) =
      some (2, ⟨.LW (.x11) { base := .x13, offset := .int64 12 }⟩) ∧
    0x2c ∈ ghashValidPcs :=
  ghashDec_at 17 (by decide)
theorem dec_0x2e :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x2e) =
      some (2, ⟨.BEQ (.x11) (.x0) (.int64 42)⟩) ∧
    0x2e ∈ ghashValidPcs :=
  ghashDec_at 18 (by decide)
theorem dec_0x30 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x30) =
      some (2, ⟨.ADDI (.x11) (.x11) (.int64 (-1))⟩) ∧
    0x30 ∈ ghashValidPcs :=
  ghashDec_at 19 (by decide)
theorem dec_0x32 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x32) =
      some (2, ⟨.BEQ (.x11) (.x0) (.int64 78)⟩) ∧
    0x32 ∈ ghashValidPcs :=
  ghashDec_at 20 (by decide)
theorem dec_0x34 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x34) =
      some (2, ⟨.ADDI (.x11) (.x11) (.int64 (-1))⟩) ∧
    0x34 ∈ ghashValidPcs :=
  ghashDec_at 21 (by decide)
theorem dec_0x36 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x36) =
      some (2, ⟨.BEQ (.x11) (.x0) (.int64 138)⟩) ∧
    0x36 ∈ ghashValidPcs :=
  ghashDec_at 22 (by decide)
theorem dec_0x38 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x38) =
      some (2, ⟨.ADDI (.x11) (.x11) (.int64 (-1))⟩) ∧
    0x38 ∈ ghashValidPcs :=
  ghashDec_at 23 (by decide)
theorem dec_0x3a :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x3a) =
      some (2, ⟨.BEQ (.x11) (.x0) (.int64 132)⟩) ∧
    0x3a ∈ ghashValidPcs :=
  ghashDec_at 24 (by decide)
theorem dec_0x3c :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x3c) =
      some (2, ⟨.ADDI (.x11) (.x11) (.int64 (-1))⟩) ∧
    0x3c ∈ ghashValidPcs :=
  ghashDec_at 25 (by decide)
theorem dec_0x3e :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x3e) =
      some (2, ⟨.BEQ (.x11) (.x0) (.int64 6)⟩) ∧
    0x3e ∈ ghashValidPcs :=
  ghashDec_at 26 (by decide)
theorem dec_0x40 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x40) =
      some (2, ⟨.ADDI (.x12) (.x0) (.int64 2)⟩) ∧
    0x40 ∈ ghashValidPcs :=
  ghashDec_at 27 (by decide)
theorem dec_0x42 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x42) =
      some (2, ⟨.JAL (.x0) (.int64 52)⟩) ∧
    0x42 ∈ ghashValidPcs :=
  ghashDec_at 28 (by decide)
theorem dec_0x44 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x44) =
      some (2, ⟨.ADDI (.x8) (.x0) (.int64 0)⟩) ∧
    0x44 ∈ ghashValidPcs :=
  ghashDec_at 29 (by decide)
theorem dec_0x46 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x46) =
      some (2, ⟨.ADDI (.x9) (.x0) (.int64 0)⟩) ∧
    0x46 ∈ ghashValidPcs :=
  ghashDec_at 30 (by decide)
theorem dec_0x48 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x48) =
      some (2, ⟨.ADDI (.x10) (.x0) (.int64 0)⟩) ∧
    0x48 ∈ ghashValidPcs :=
  ghashDec_at 31 (by decide)
theorem dec_0x4a :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x4a) =
      some (2, ⟨.ADDI (.x11) (.x0) (.int64 0)⟩) ∧
    0x4a ∈ ghashValidPcs :=
  ghashDec_at 32 (by decide)
theorem dec_0x4c :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x4c) =
      some (4, ⟨.ADDI (.x12) (.x13) (.int64 48)⟩) ∧
    0x4c ∈ ghashValidPcs :=
  ghashDec_at 33 (by decide)
theorem dec_0x50 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x50) =
      some (2, ⟨.SW (.x8) { base := .x12, offset := .int64 0 }⟩) ∧
    0x50 ∈ ghashValidPcs :=
  ghashDec_at 34 (by decide)
theorem dec_0x52 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x52) =
      some (2, ⟨.SW (.x9) { base := .x12, offset := .int64 4 }⟩) ∧
    0x52 ∈ ghashValidPcs :=
  ghashDec_at 35 (by decide)
theorem dec_0x54 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x54) =
      some (2, ⟨.SW (.x10) { base := .x12, offset := .int64 8 }⟩) ∧
    0x54 ∈ ghashValidPcs :=
  ghashDec_at 36 (by decide)
theorem dec_0x56 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x56) =
      some (2, ⟨.SW (.x11) { base := .x12, offset := .int64 12 }⟩) ∧
    0x56 ∈ ghashValidPcs :=
  ghashDec_at 37 (by decide)
theorem dec_0x58 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x58) =
      some (2, ⟨.ADD (.x14) (.x0) (.x31)⟩) ∧
    0x58 ∈ ghashValidPcs :=
  ghashDec_at 38 (by decide)
theorem dec_0x5a :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x5a) =
      some (2, ⟨.LW (.x15) { base := .x2, offset := .int64 8 }⟩) ∧
    0x5a ∈ ghashValidPcs :=
  ghashDec_at 39 (by decide)
theorem dec_0x5c :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x5c) =
      some (2, ⟨.SUB (.x14) (.x14) (.x15)⟩) ∧
    0x5c ∈ ghashValidPcs :=
  ghashDec_at 40 (by decide)
theorem dec_0x5e :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x5e) =
      some (2, ⟨.LW (.x15) { base := .x2, offset := .int64 12 }⟩) ∧
    0x5e ∈ ghashValidPcs :=
  ghashDec_at 41 (by decide)
theorem dec_0x60 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x60) =
      some (2, ⟨.LW (.x12) { base := .x2, offset := .int64 40 }⟩) ∧
    0x60 ∈ ghashValidPcs :=
  ghashDec_at 42 (by decide)
theorem dec_0x62 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x62) =
      some (2, ⟨.ADDI (.x12) (.x12) (.int64 1)⟩) ∧
    0x62 ∈ ghashValidPcs :=
  ghashDec_at 43 (by decide)
theorem dec_0x64 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x64) =
      some (2, ⟨.SW (.x12) { base := .x2, offset := .int64 40 }⟩) ∧
    0x64 ∈ ghashValidPcs :=
  ghashDec_at 44 (by decide)
theorem dec_0x66 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x66) =
      some (2, ⟨.SW (.x14) { base := .x13, offset := .int64 64 }⟩) ∧
    0x66 ∈ ghashValidPcs :=
  ghashDec_at 45 (by decide)
theorem dec_0x68 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x68) =
      some (2, ⟨.SW (.x15) { base := .x13, offset := .int64 68 }⟩) ∧
    0x68 ∈ ghashValidPcs :=
  ghashDec_at 46 (by decide)
theorem dec_0x6a :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x6a) =
      some (2, ⟨.SW (.x12) { base := .x13, offset := .int64 72 }⟩) ∧
    0x6a ∈ ghashValidPcs :=
  ghashDec_at 47 (by decide)
theorem dec_0x6c :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x6c) =
      some (2, ⟨.ADDI (.x12) (.x0) (.int64 0)⟩) ∧
    0x6c ∈ ghashValidPcs :=
  ghashDec_at 48 (by decide)
theorem dec_0x6e :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x6e) =
      some (2, ⟨.JAL (.x0) (.int64 8)⟩) ∧
    0x6e ∈ ghashValidPcs :=
  ghashDec_at 49 (by decide)
theorem dec_0x70 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x70) =
      some (2, ⟨.ADDI (.x12) (.x0) (.int64 3)⟩) ∧
    0x70 ∈ ghashValidPcs :=
  ghashDec_at 50 (by decide)
theorem dec_0x72 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x72) =
      some (2, ⟨.JAL (.x0) (.int64 4)⟩) ∧
    0x72 ∈ ghashValidPcs :=
  ghashDec_at 51 (by decide)
theorem dec_0x74 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x74) =
      some (2, ⟨.ADDI (.x12) (.x0) (.int64 4)⟩) ∧
    0x74 ∈ ghashValidPcs :=
  ghashDec_at 52 (by decide)
theorem dec_0x76 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x76) =
      some (2, ⟨.SW (.x12) { base := .x13, offset := .int64 16 }⟩) ∧
    0x76 ∈ ghashValidPcs :=
  ghashDec_at 53 (by decide)
theorem dec_0x78 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x78) =
      some (2, ⟨.LW (.x15) { base := .x2, offset := .int64 16 }⟩) ∧
    0x78 ∈ ghashValidPcs :=
  ghashDec_at 54 (by decide)
theorem dec_0x7a :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x7a) =
      some (2, ⟨.SW (.x15) { base := .x2, offset := .int64 44 }⟩) ∧
    0x7a ∈ ghashValidPcs :=
  ghashDec_at 55 (by decide)
theorem dec_0x7c :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x7c) =
      some (2, ⟨.SW (.x15) { base := .x13, offset := .int64 8 }⟩) ∧
    0x7c ∈ ghashValidPcs :=
  ghashDec_at 56 (by decide)
theorem dec_0x7e :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x7e) =
      some (2, ⟨.JAL (.x0) (.int64 (-110))⟩) ∧
    0x7e ∈ ghashValidPcs :=
  ghashDec_at 57 (by decide)
theorem dec_0x80 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x80) =
      some (2, ⟨.SW (.x0) { base := .x2, offset := .int64 0 }⟩) ∧
    0x80 ∈ ghashValidPcs :=
  ghashDec_at 58 (by decide)
theorem dec_0x82 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x82) =
      some (2, ⟨.ADD (.x15) (.x0) (.x31)⟩) ∧
    0x82 ∈ ghashValidPcs :=
  ghashDec_at 59 (by decide)
theorem dec_0x84 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x84) =
      some (2, ⟨.SW (.x15) { base := .x2, offset := .int64 12 }⟩) ∧
    0x84 ∈ ghashValidPcs :=
  ghashDec_at 60 (by decide)
theorem dec_0x86 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x86) =
      some (2, ⟨.LW (.x8) { base := .x13, offset := .int64 32 }⟩) ∧
    0x86 ∈ ghashValidPcs :=
  ghashDec_at 61 (by decide)
theorem dec_0x88 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x88) =
      some (2, ⟨.LW (.x9) { base := .x13, offset := .int64 36 }⟩) ∧
    0x88 ∈ ghashValidPcs :=
  ghashDec_at 62 (by decide)
theorem dec_0x8a :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x8a) =
      some (2, ⟨.LW (.x10) { base := .x13, offset := .int64 40 }⟩) ∧
    0x8a ∈ ghashValidPcs :=
  ghashDec_at 63 (by decide)
theorem dec_0x8c :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x8c) =
      some (2, ⟨.LW (.x11) { base := .x13, offset := .int64 44 }⟩) ∧
    0x8c ∈ ghashValidPcs :=
  ghashDec_at 64 (by decide)
theorem dec_0x8e :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x8e) =
      some (4, ⟨.LUI (.x3) (.int64 921600)⟩) ∧
    0x8e ∈ ghashValidPcs :=
  ghashDec_at 65 (by decide)
theorem dec_0x92 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x92) =
      some (4, ⟨.ADDI (.x12) (.x0) (.int64 1024)⟩) ∧
    0x92 ∈ ghashValidPcs :=
  ghashDec_at 66 (by decide)
theorem dec_0x96 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x96) =
      some (4, ⟨.ADDI (.x4) (.x0) (.int64 32)⟩) ∧
    0x96 ∈ ghashValidPcs :=
  ghashDec_at 67 (by decide)
theorem dec_0x9a :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x9a) =
      some (2, ⟨.JAL (.x1) (.int64 402)⟩) ∧
    0x9a ∈ ghashValidPcs :=
  ghashDec_at 68 (by decide)
theorem dec_0x9c :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x9c) =
      some (4, ⟨.ADDI (.x12) (.x12) (.int64 1024)⟩) ∧
    0x9c ∈ ghashValidPcs :=
  ghashDec_at 69 (by decide)
theorem dec_0xa0 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xa0) =
      some (4, ⟨.SRLI (.x14) (.x12) 12⟩) ∧
    0xa0 ∈ ghashValidPcs :=
  ghashDec_at 70 (by decide)
theorem dec_0xa4 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xa4) =
      some (2, ⟨.BEQ (.x14) (.x0) (.int64 (-10))⟩) ∧
    0xa4 ∈ ghashValidPcs :=
  ghashDec_at 71 (by decide)
theorem dec_0xa6 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xa6) =
      some (2, ⟨.ADDI (.x12) (.x2) (.int64 48)⟩) ∧
    0xa6 ∈ ghashValidPcs :=
  ghashDec_at 72 (by decide)
theorem dec_0xa8 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xa8) =
      some (2, ⟨.ADDI (.x4) (.x0) (.int64 8)⟩) ∧
    0xa8 ∈ ghashValidPcs :=
  ghashDec_at 73 (by decide)
theorem dec_0xaa :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xaa) =
      some (2, ⟨.JAL (.x1) (.int64 386)⟩) ∧
    0xaa ∈ ghashValidPcs :=
  ghashDec_at 74 (by decide)
theorem dec_0xac :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xac) =
      some (2, ⟨.ADD (.x15) (.x0) (.x31)⟩) ∧
    0xac ∈ ghashValidPcs :=
  ghashDec_at 75 (by decide)
theorem dec_0xae :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xae) =
      some (2, ⟨.LW (.x14) { base := .x2, offset := .int64 12 }⟩) ∧
    0xae ∈ ghashValidPcs :=
  ghashDec_at 76 (by decide)
theorem dec_0xb0 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xb0) =
      some (2, ⟨.SUB (.x15) (.x15) (.x14)⟩) ∧
    0xb0 ∈ ghashValidPcs :=
  ghashDec_at 77 (by decide)
theorem dec_0xb2 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xb2) =
      some (2, ⟨.SW (.x15) { base := .x2, offset := .int64 12 }⟩) ∧
    0xb2 ∈ ghashValidPcs :=
  ghashDec_at 78 (by decide)
theorem dec_0xb4 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xb4) =
      some (4, ⟨.LUI (.x13) (.int64 327680)⟩) ∧
    0xb4 ∈ ghashValidPcs :=
  ghashDec_at 79 (by decide)
theorem dec_0xb8 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xb8) =
      some (2, ⟨.LW (.x12) { base := .x2, offset := .int64 0 }⟩) ∧
    0xb8 ∈ ghashValidPcs :=
  ghashDec_at 80 (by decide)
theorem dec_0xba :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xba) =
      some (2, ⟨.BEQ (.x12) (.x0) (.int64 (-118))⟩) ∧
    0xba ∈ ghashValidPcs :=
  ghashDec_at 81 (by decide)
theorem dec_0xbc :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xbc) =
      some (2, ⟨.JAL (.x0) (.int64 62)⟩) ∧
    0xbc ∈ ghashValidPcs :=
  ghashDec_at 82 (by decide)
theorem dec_0xbe :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xbe) =
      some (2, ⟨.ADDI (.x11) (.x0) (.int64 1)⟩) ∧
    0xbe ∈ ghashValidPcs :=
  ghashDec_at 83 (by decide)
theorem dec_0xc0 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xc0) =
      some (4, ⟨.ADDI (.x12) (.x13) (.int64 16)⟩) ∧
    0xc0 ∈ ghashValidPcs :=
  ghashDec_at 84 (by decide)
theorem dec_0xc4 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xc4) =
      some (2, ⟨.LW (.x8) { base := .x12, offset := .int64 4 }⟩) ∧
    0xc4 ∈ ghashValidPcs :=
  ghashDec_at 85 (by decide)
theorem dec_0xc6 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xc6) =
      some (2, ⟨.LW (.x9) { base := .x12, offset := .int64 8 }⟩) ∧
    0xc6 ∈ ghashValidPcs :=
  ghashDec_at 86 (by decide)
theorem dec_0xc8 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xc8) =
      some (2, ⟨.LW (.x10) { base := .x12, offset := .int64 12 }⟩) ∧
    0xc8 ∈ ghashValidPcs :=
  ghashDec_at 87 (by decide)
theorem dec_0xca :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xca) =
      some (4, ⟨.ANDI (.x14) (.x8) (.int64 3)⟩) ∧
    0xca ∈ ghashValidPcs :=
  ghashDec_at 88 (by decide)
theorem dec_0xce :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xce) =
      some (2, ⟨.BNE (.x14) (.x0) (.int64 (-94))⟩) ∧
    0xce ∈ ghashValidPcs :=
  ghashDec_at 89 (by decide)
theorem dec_0xd0 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xd0) =
      some (4, ⟨.ADDI (.x14) (.x13) (.int64 128)⟩) ∧
    0xd0 ∈ ghashValidPcs :=
  ghashDec_at 90 (by decide)
theorem dec_0xd4 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xd4) =
      some (4, ⟨.BLTU (.x8) (.x14) (.int64 (-100))⟩) ∧
    0xd4 ∈ ghashValidPcs :=
  ghashDec_at 91 (by decide)
theorem dec_0xd8 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xd8) =
      some (4, ⟨.LUI (.x15) (.int64 327711)⟩) ∧
    0xd8 ∈ ghashValidPcs :=
  ghashDec_at 92 (by decide)
theorem dec_0xdc :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xdc) =
      some (4, ⟨.BGEU (.x8) (.x15) (.int64 (-108))⟩) ∧
    0xdc ∈ ghashValidPcs :=
  ghashDec_at 93 (by decide)
theorem dec_0xe0 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xe0) =
      some (2, ⟨.BEQ (.x9) (.x0) (.int64 (-108))⟩) ∧
    0xe0 ∈ ghashValidPcs :=
  ghashDec_at 94 (by decide)
theorem dec_0xe2 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xe2) =
      some (4, ⟨.SRLI (.x14) (.x9) 13⟩) ∧
    0xe2 ∈ ghashValidPcs :=
  ghashDec_at 95 (by decide)
theorem dec_0xe6 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xe6) =
      some (2, ⟨.BNE (.x14) (.x0) (.int64 (-114))⟩) ∧
    0xe6 ∈ ghashValidPcs :=
  ghashDec_at 96 (by decide)
theorem dec_0xe8 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xe8) =
      some (2, ⟨.SW (.x9) { base := .x2, offset := .int64 0 }⟩) ∧
    0xe8 ∈ ghashValidPcs :=
  ghashDec_at 97 (by decide)
theorem dec_0xea :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xea) =
      some (2, ⟨.SLLI (.x9) (.x9) 4⟩) ∧
    0xea ∈ ghashValidPcs :=
  ghashDec_at 98 (by decide)
theorem dec_0xec :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xec) =
      some (2, ⟨.ADD (.x9) (.x9) (.x8)⟩) ∧
    0xec ∈ ghashValidPcs :=
  ghashDec_at 99 (by decide)
theorem dec_0xee :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xee) =
      some (4, ⟨.BLTU (.x15) (.x9) (.int64 (-122))⟩) ∧
    0xee ∈ ghashValidPcs :=
  ghashDec_at 100 (by decide)
theorem dec_0xf2 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xf2) =
      some (2, ⟨.SW (.x8) { base := .x2, offset := .int64 4 }⟩) ∧
    0xf2 ∈ ghashValidPcs :=
  ghashDec_at 101 (by decide)
theorem dec_0xf4 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xf4) =
      some (2, ⟨.BEQ (.x11) (.x0) (.int64 6)⟩) ∧
    0xf4 ∈ ghashValidPcs :=
  ghashDec_at 102 (by decide)
theorem dec_0xf6 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xf6) =
      some (2, ⟨.ANDI (.x10) (.x10) (.int64 2)⟩) ∧
    0xf6 ∈ ghashValidPcs :=
  ghashDec_at 103 (by decide)
theorem dec_0xf8 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xf8) =
      some (2, ⟨.BNE (.x10) (.x0) (.int64 (-118))⟩) ∧
    0xf8 ∈ ghashValidPcs :=
  ghashDec_at 104 (by decide)
theorem dec_0xfa :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xfa) =
      some (2, ⟨.ADDI (.x5) (.x0) (.int64 2)⟩) ∧
    0xfa ∈ ghashValidPcs :=
  ghashDec_at 105 (by decide)
theorem dec_0xfc :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xfc) =
      some (2, ⟨.SLLI (.x5) (.x5) 10⟩) ∧
    0xfc ∈ ghashValidPcs :=
  ghashDec_at 106 (by decide)
theorem dec_0xfe :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0xfe) =
      some (4, ⟨.ADDI (.x4) (.x5) (.int64 1024)⟩) ∧
    0xfe ∈ ghashValidPcs :=
  ghashDec_at 107 (by decide)
theorem dec_0x102 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x102) =
      some (2, ⟨.ADDI (.x8) (.x0) (.int64 0)⟩) ∧
    0x102 ∈ ghashValidPcs :=
  ghashDec_at 108 (by decide)
theorem dec_0x104 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x104) =
      some (2, ⟨.ADDI (.x9) (.x0) (.int64 0)⟩) ∧
    0x104 ∈ ghashValidPcs :=
  ghashDec_at 109 (by decide)
theorem dec_0x106 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x106) =
      some (2, ⟨.ADDI (.x10) (.x0) (.int64 0)⟩) ∧
    0x106 ∈ ghashValidPcs :=
  ghashDec_at 110 (by decide)
theorem dec_0x108 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x108) =
      some (2, ⟨.ADDI (.x11) (.x0) (.int64 0)⟩) ∧
    0x108 ∈ ghashValidPcs :=
  ghashDec_at 111 (by decide)
theorem dec_0x10a :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x10a) =
      some (2, ⟨.LW (.x14) { base := .x13, offset := .int64 28 }⟩) ∧
    0x10a ∈ ghashValidPcs :=
  ghashDec_at 112 (by decide)
theorem dec_0x10c :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x10c) =
      some (2, ⟨.ANDI (.x14) (.x14) (.int64 1)⟩) ∧
    0x10c ∈ ghashValidPcs :=
  ghashDec_at 113 (by decide)
theorem dec_0x10e :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x10e) =
      some (2, ⟨.BNE (.x14) (.x0) (.int64 14)⟩) ∧
    0x10e ∈ ghashValidPcs :=
  ghashDec_at 114 (by decide)
theorem dec_0x110 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x110) =
      some (4, ⟨.ADDI (.x12) (.x13) (.int64 48)⟩) ∧
    0x110 ∈ ghashValidPcs :=
  ghashDec_at 115 (by decide)
theorem dec_0x114 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x114) =
      some (2, ⟨.LW (.x8) { base := .x12, offset := .int64 0 }⟩) ∧
    0x114 ∈ ghashValidPcs :=
  ghashDec_at 116 (by decide)
theorem dec_0x116 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x116) =
      some (2, ⟨.LW (.x9) { base := .x12, offset := .int64 4 }⟩) ∧
    0x116 ∈ ghashValidPcs :=
  ghashDec_at 117 (by decide)
theorem dec_0x118 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x118) =
      some (2, ⟨.LW (.x10) { base := .x12, offset := .int64 8 }⟩) ∧
    0x118 ∈ ghashValidPcs :=
  ghashDec_at 118 (by decide)
theorem dec_0x11a :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x11a) =
      some (2, ⟨.LW (.x11) { base := .x12, offset := .int64 12 }⟩) ∧
    0x11a ∈ ghashValidPcs :=
  ghashDec_at 119 (by decide)
theorem dec_0x11c :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x11c) =
      some (2, ⟨.LW (.x12) { base := .x2, offset := .int64 4 }⟩) ∧
    0x11c ∈ ghashValidPcs :=
  ghashDec_at 120 (by decide)
theorem dec_0x11e :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x11e) =
      some (2, ⟨.LW (.x14) { base := .x12, offset := .int64 0 }⟩) ∧
    0x11e ∈ ghashValidPcs :=
  ghashDec_at 121 (by decide)
theorem dec_0x120 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x120) =
      some (2, ⟨.LW (.x13) { base := .x12, offset := .int64 4 }⟩) ∧
    0x120 ∈ ghashValidPcs :=
  ghashDec_at 122 (by decide)
theorem dec_0x122 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x122) =
      some (2, ⟨.LW (.x15) { base := .x12, offset := .int64 8 }⟩) ∧
    0x122 ∈ ghashValidPcs :=
  ghashDec_at 123 (by decide)
theorem dec_0x124 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x124) =
      some (2, ⟨.XOR (.x14) (.x14) (.x8)⟩) ∧
    0x124 ∈ ghashValidPcs :=
  ghashDec_at 124 (by decide)
theorem dec_0x126 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x126) =
      some (2, ⟨.XOR (.x13) (.x13) (.x9)⟩) ∧
    0x126 ∈ ghashValidPcs :=
  ghashDec_at 125 (by decide)
theorem dec_0x128 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x128) =
      some (2, ⟨.XOR (.x15) (.x15) (.x10)⟩) ∧
    0x128 ∈ ghashValidPcs :=
  ghashDec_at 126 (by decide)
theorem dec_0x12a :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x12a) =
      some (2, ⟨.LW (.x8) { base := .x12, offset := .int64 12 }⟩) ∧
    0x12a ∈ ghashValidPcs :=
  ghashDec_at 127 (by decide)
theorem dec_0x12c :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x12c) =
      some (2, ⟨.XOR (.x8) (.x8) (.x11)⟩) ∧
    0x12c ∈ ghashValidPcs :=
  ghashDec_at 128 (by decide)
theorem dec_0x12e :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x12e) =
      some (2, ⟨.ADDI (.x12) (.x12) (.int64 16)⟩) ∧
    0x12e ∈ ghashValidPcs :=
  ghashDec_at 129 (by decide)
theorem dec_0x130 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x130) =
      some (4, ⟨.SW (.x12) { base := .x2, offset := .int64 4 }⟩) ∧
    0x130 ∈ ghashValidPcs :=
  ghashDec_at 130 (by decide)
theorem dec_0x134 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x134) =
      some (4, ⟨.SLLI (.x12) (.x15) 6⟩) ∧
    0x134 ∈ ghashValidPcs :=
  ghashDec_at 131 (by decide)
theorem dec_0x138 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x138) =
      some (4, ⟨.SRLI (.x11) (.x13) 26⟩) ∧
    0x138 ∈ ghashValidPcs :=
  ghashDec_at 132 (by decide)
theorem dec_0x13c :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x13c) =
      some (4, ⟨.OR (.x3) (.x12) (.x11)⟩) ∧
    0x13c ∈ ghashValidPcs :=
  ghashDec_at 133 (by decide)
theorem dec_0x140 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x140) =
      some (4, ⟨.SLLI (.x11) (.x8) 16⟩) ∧
    0x140 ∈ ghashValidPcs :=
  ghashDec_at 134 (by decide)
theorem dec_0x144 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x144) =
      some (4, ⟨.SRLI (.x7) (.x8) 6⟩) ∧
    0x144 ∈ ghashValidPcs :=
  ghashDec_at 135 (by decide)
theorem dec_0x148 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x148) =
      some (4, ⟨.SLLI (.x12) (.x13) 18⟩) ∧
    0x148 ∈ ghashValidPcs :=
  ghashDec_at 136 (by decide)
theorem dec_0x14c :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x14c) =
      some (2, ⟨.SRLI (.x15) (.x15) 16⟩) ∧
    0x14c ∈ ghashValidPcs :=
  ghashDec_at 137 (by decide)
theorem dec_0x14e :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x14e) =
      some (2, ⟨.SRLI (.x13) (.x13) 4⟩) ∧
    0x14e ∈ ghashValidPcs :=
  ghashDec_at 138 (by decide)
theorem dec_0x150 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x150) =
      some (4, ⟨.OR (.x6) (.x15) (.x11)⟩) ∧
    0x150 ∈ ghashValidPcs :=
  ghashDec_at 139 (by decide)
theorem dec_0x154 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x154) =
      some (4, ⟨.SRLI (.x15) (.x14) 14⟩) ∧
    0x154 ∈ ghashValidPcs :=
  ghashDec_at 140 (by decide)
theorem dec_0x158 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x158) =
      some (2, ⟨.OR (.x15) (.x15) (.x12)⟩) ∧
    0x158 ∈ ghashValidPcs :=
  ghashDec_at 141 (by decide)
theorem dec_0x15a :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x15a) =
      some (2, ⟨.SW (.x13) { base := .x2, offset := .int64 24 }⟩) ∧
    0x15a ∈ ghashValidPcs :=
  ghashDec_at 142 (by decide)
theorem dec_0x15c :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x15c) =
      some (4, ⟨.SLLI (.x12) (.x14) 4⟩) ∧
    0x15c ∈ ghashValidPcs :=
  ghashDec_at 143 (by decide)
theorem dec_0x160 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x160) =
      some (4, ⟨.ANDI (.x12) (.x12) (.int64 1008)⟩) ∧
    0x160 ∈ ghashValidPcs :=
  ghashDec_at 144 (by decide)
theorem dec_0x164 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x164) =
      some (2, ⟨.ADD (.x12) (.x12) (.x4)⟩) ∧
    0x164 ∈ ghashValidPcs :=
  ghashDec_at 145 (by decide)
theorem dec_0x166 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x166) =
      some (2, ⟨.SRLI (.x14) (.x14) 2⟩) ∧
    0x166 ∈ ghashValidPcs :=
  ghashDec_at 146 (by decide)
theorem dec_0x168 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x168) =
      some (2, ⟨.LW (.x8) { base := .x12, offset := .int64 0 }⟩) ∧
    0x168 ∈ ghashValidPcs :=
  ghashDec_at 147 (by decide)
theorem dec_0x16a :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x16a) =
      some (2, ⟨.LW (.x9) { base := .x12, offset := .int64 4 }⟩) ∧
    0x16a ∈ ghashValidPcs :=
  ghashDec_at 148 (by decide)
theorem dec_0x16c :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x16c) =
      some (2, ⟨.LW (.x10) { base := .x12, offset := .int64 8 }⟩) ∧
    0x16c ∈ ghashValidPcs :=
  ghashDec_at 149 (by decide)
theorem dec_0x16e :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x16e) =
      some (2, ⟨.LW (.x11) { base := .x12, offset := .int64 12 }⟩) ∧
    0x16e ∈ ghashValidPcs :=
  ghashDec_at 150 (by decide)
theorem dec_0x170 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x170) =
      some (2, ⟨.JAL (.x1) (.int64 136)⟩) ∧
    0x170 ∈ ghashValidPcs :=
  ghashDec_at 151 (by decide)
theorem dec_0x172 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x172) =
      some (2, ⟨.ADD (.x14) (.x0) (.x15)⟩) ∧
    0x172 ∈ ghashValidPcs :=
  ghashDec_at 152 (by decide)
theorem dec_0x174 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x174) =
      some (2, ⟨.JAL (.x1) (.int64 36)⟩) ∧
    0x174 ∈ ghashValidPcs :=
  ghashDec_at 153 (by decide)
theorem dec_0x176 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x176) =
      some (2, ⟨.LW (.x14) { base := .x2, offset := .int64 24 }⟩) ∧
    0x176 ∈ ghashValidPcs :=
  ghashDec_at 154 (by decide)
theorem dec_0x178 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x178) =
      some (2, ⟨.JAL (.x1) (.int64 32)⟩) ∧
    0x178 ∈ ghashValidPcs :=
  ghashDec_at 155 (by decide)
theorem dec_0x17a :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x17a) =
      some (2, ⟨.ADD (.x14) (.x0) (.x3)⟩) ∧
    0x17a ∈ ghashValidPcs :=
  ghashDec_at 156 (by decide)
theorem dec_0x17c :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x17c) =
      some (2, ⟨.JAL (.x1) (.int64 28)⟩) ∧
    0x17c ∈ ghashValidPcs :=
  ghashDec_at 157 (by decide)
theorem dec_0x17e :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x17e) =
      some (2, ⟨.ADD (.x14) (.x0) (.x6)⟩) ∧
    0x17e ∈ ghashValidPcs :=
  ghashDec_at 158 (by decide)
theorem dec_0x180 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x180) =
      some (2, ⟨.JAL (.x1) (.int64 24)⟩) ∧
    0x180 ∈ ghashValidPcs :=
  ghashDec_at 159 (by decide)
theorem dec_0x182 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x182) =
      some (2, ⟨.ADD (.x14) (.x0) (.x7)⟩) ∧
    0x182 ∈ ghashValidPcs :=
  ghashDec_at 160 (by decide)
theorem dec_0x184 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x184) =
      some (2, ⟨.JAL (.x1) (.int64 20)⟩) ∧
    0x184 ∈ ghashValidPcs :=
  ghashDec_at 161 (by decide)
theorem dec_0x186 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x186) =
      some (2, ⟨.LW (.x12) { base := .x2, offset := .int64 0 }⟩) ∧
    0x186 ∈ ghashValidPcs :=
  ghashDec_at 162 (by decide)
theorem dec_0x188 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x188) =
      some (2, ⟨.ADDI (.x12) (.x12) (.int64 (-1))⟩) ∧
    0x188 ∈ ghashValidPcs :=
  ghashDec_at 163 (by decide)
theorem dec_0x18a :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x18a) =
      some (2, ⟨.SW (.x12) { base := .x2, offset := .int64 0 }⟩) ∧
    0x18a ∈ ghashValidPcs :=
  ghashDec_at 164 (by decide)
theorem dec_0x18c :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x18c) =
      some (4, ⟨.BNE (.x12) (.x0) (.int64 (-112))⟩) ∧
    0x18c ∈ ghashValidPcs :=
  ghashDec_at 165 (by decide)
theorem dec_0x190 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x190) =
      some (4, ⟨.LUI (.x13) (.int64 327680)⟩) ∧
    0x190 ∈ ghashValidPcs :=
  ghashDec_at 166 (by decide)
theorem dec_0x194 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x194) =
      some (2, ⟨.JAL (.x0) (.int64 (-328))⟩) ∧
    0x194 ∈ ghashValidPcs :=
  ghashDec_at 167 (by decide)
theorem dec_0x196 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x196) =
      some (2, ⟨.ADDI (.x0) (.x0) (.int64 0)⟩) ∧
    0x196 ∈ ghashValidPcs :=
  ghashDec_at 168 (by decide)
theorem dec_0x198 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x198) =
      some (4, ⟨.SLLI (.x15) (.x8) 10⟩) ∧
    0x198 ∈ ghashValidPcs :=
  ghashDec_at 169 (by decide)
theorem dec_0x19c :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x19c) =
      some (4, ⟨.SLLI (.x13) (.x9) 10⟩) ∧
    0x19c ∈ ghashValidPcs :=
  ghashDec_at 170 (by decide)
theorem dec_0x1a0 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1a0) =
      some (2, ⟨.SRLI (.x8) (.x8) 22⟩) ∧
    0x1a0 ∈ ghashValidPcs :=
  ghashDec_at 171 (by decide)
theorem dec_0x1a2 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1a2) =
      some (2, ⟨.OR (.x8) (.x8) (.x13)⟩) ∧
    0x1a2 ∈ ghashValidPcs :=
  ghashDec_at 172 (by decide)
theorem dec_0x1a4 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1a4) =
      some (4, ⟨.SLLI (.x13) (.x10) 10⟩) ∧
    0x1a4 ∈ ghashValidPcs :=
  ghashDec_at 173 (by decide)
theorem dec_0x1a8 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1a8) =
      some (2, ⟨.SRLI (.x9) (.x9) 22⟩) ∧
    0x1a8 ∈ ghashValidPcs :=
  ghashDec_at 174 (by decide)
theorem dec_0x1aa :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1aa) =
      some (2, ⟨.OR (.x9) (.x9) (.x13)⟩) ∧
    0x1aa ∈ ghashValidPcs :=
  ghashDec_at 175 (by decide)
theorem dec_0x1ac :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1ac) =
      some (4, ⟨.SLLI (.x13) (.x11) 10⟩) ∧
    0x1ac ∈ ghashValidPcs :=
  ghashDec_at 176 (by decide)
theorem dec_0x1b0 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1b0) =
      some (2, ⟨.SRLI (.x10) (.x10) 22⟩) ∧
    0x1b0 ∈ ghashValidPcs :=
  ghashDec_at 177 (by decide)
theorem dec_0x1b2 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1b2) =
      some (2, ⟨.OR (.x10) (.x10) (.x13)⟩) ∧
    0x1b2 ∈ ghashValidPcs :=
  ghashDec_at 178 (by decide)
theorem dec_0x1b4 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1b4) =
      some (2, ⟨.SRLI (.x11) (.x11) 22⟩) ∧
    0x1b4 ∈ ghashValidPcs :=
  ghashDec_at 179 (by decide)
theorem dec_0x1b6 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1b6) =
      some (2, ⟨.XOR (.x11) (.x11) (.x15)⟩) ∧
    0x1b6 ∈ ghashValidPcs :=
  ghashDec_at 180 (by decide)
theorem dec_0x1b8 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1b8) =
      some (2, ⟨.SRLI (.x15) (.x15) 1⟩) ∧
    0x1b8 ∈ ghashValidPcs :=
  ghashDec_at 181 (by decide)
theorem dec_0x1ba :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1ba) =
      some (2, ⟨.XOR (.x11) (.x11) (.x15)⟩) ∧
    0x1ba ∈ ghashValidPcs :=
  ghashDec_at 182 (by decide)
theorem dec_0x1bc :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1bc) =
      some (2, ⟨.SRLI (.x15) (.x15) 1⟩) ∧
    0x1bc ∈ ghashValidPcs :=
  ghashDec_at 183 (by decide)
theorem dec_0x1be :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1be) =
      some (2, ⟨.XOR (.x11) (.x11) (.x15)⟩) ∧
    0x1be ∈ ghashValidPcs :=
  ghashDec_at 184 (by decide)
theorem dec_0x1c0 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1c0) =
      some (2, ⟨.SRLI (.x15) (.x15) 5⟩) ∧
    0x1c0 ∈ ghashValidPcs :=
  ghashDec_at 185 (by decide)
theorem dec_0x1c2 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1c2) =
      some (2, ⟨.XOR (.x11) (.x11) (.x15)⟩) ∧
    0x1c2 ∈ ghashValidPcs :=
  ghashDec_at 186 (by decide)
theorem dec_0x1c4 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1c4) =
      some (4, ⟨.ANDI (.x12) (.x14) (.int64 240)⟩) ∧
    0x1c4 ∈ ghashValidPcs :=
  ghashDec_at 187 (by decide)
theorem dec_0x1c8 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1c8) =
      some (4, ⟨.ORI (.x12) (.x12) (.int64 768)⟩) ∧
    0x1c8 ∈ ghashValidPcs :=
  ghashDec_at 188 (by decide)
theorem dec_0x1cc :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1cc) =
      some (4, ⟨.SRLI (.x14) (.x14) 4⟩) ∧
    0x1cc ∈ ghashValidPcs :=
  ghashDec_at 189 (by decide)
theorem dec_0x1d0 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1d0) =
      some (2, ⟨.LW (.x13) { base := .x12, offset := .int64 0 }⟩) ∧
    0x1d0 ∈ ghashValidPcs :=
  ghashDec_at 190 (by decide)
theorem dec_0x1d2 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1d2) =
      some (2, ⟨.XOR (.x8) (.x8) (.x13)⟩) ∧
    0x1d2 ∈ ghashValidPcs :=
  ghashDec_at 191 (by decide)
theorem dec_0x1d4 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1d4) =
      some (2, ⟨.LW (.x13) { base := .x12, offset := .int64 4 }⟩) ∧
    0x1d4 ∈ ghashValidPcs :=
  ghashDec_at 192 (by decide)
theorem dec_0x1d6 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1d6) =
      some (2, ⟨.XOR (.x9) (.x9) (.x13)⟩) ∧
    0x1d6 ∈ ghashValidPcs :=
  ghashDec_at 193 (by decide)
theorem dec_0x1d8 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1d8) =
      some (2, ⟨.LW (.x13) { base := .x12, offset := .int64 8 }⟩) ∧
    0x1d8 ∈ ghashValidPcs :=
  ghashDec_at 194 (by decide)
theorem dec_0x1da :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1da) =
      some (2, ⟨.XOR (.x10) (.x10) (.x13)⟩) ∧
    0x1da ∈ ghashValidPcs :=
  ghashDec_at 195 (by decide)
theorem dec_0x1dc :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1dc) =
      some (2, ⟨.LW (.x13) { base := .x12, offset := .int64 12 }⟩) ∧
    0x1dc ∈ ghashValidPcs :=
  ghashDec_at 196 (by decide)
theorem dec_0x1de :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1de) =
      some (2, ⟨.XOR (.x11) (.x11) (.x13)⟩) ∧
    0x1de ∈ ghashValidPcs :=
  ghashDec_at 197 (by decide)
theorem dec_0x1e0 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1e0) =
      some (4, ⟨.ANDI (.x12) (.x14) (.int64 1008)⟩) ∧
    0x1e0 ∈ ghashValidPcs :=
  ghashDec_at 198 (by decide)
theorem dec_0x1e4 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1e4) =
      some (2, ⟨.ADD (.x12) (.x12) (.x4)⟩) ∧
    0x1e4 ∈ ghashValidPcs :=
  ghashDec_at 199 (by decide)
theorem dec_0x1e6 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1e6) =
      some (2, ⟨.SRLI (.x14) (.x14) 6⟩) ∧
    0x1e6 ∈ ghashValidPcs :=
  ghashDec_at 200 (by decide)
theorem dec_0x1e8 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1e8) =
      some (2, ⟨.LW (.x13) { base := .x12, offset := .int64 0 }⟩) ∧
    0x1e8 ∈ ghashValidPcs :=
  ghashDec_at 201 (by decide)
theorem dec_0x1ea :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1ea) =
      some (2, ⟨.XOR (.x8) (.x8) (.x13)⟩) ∧
    0x1ea ∈ ghashValidPcs :=
  ghashDec_at 202 (by decide)
theorem dec_0x1ec :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1ec) =
      some (2, ⟨.LW (.x13) { base := .x12, offset := .int64 4 }⟩) ∧
    0x1ec ∈ ghashValidPcs :=
  ghashDec_at 203 (by decide)
theorem dec_0x1ee :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1ee) =
      some (2, ⟨.XOR (.x9) (.x9) (.x13)⟩) ∧
    0x1ee ∈ ghashValidPcs :=
  ghashDec_at 204 (by decide)
theorem dec_0x1f0 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1f0) =
      some (2, ⟨.LW (.x13) { base := .x12, offset := .int64 8 }⟩) ∧
    0x1f0 ∈ ghashValidPcs :=
  ghashDec_at 205 (by decide)
theorem dec_0x1f2 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1f2) =
      some (2, ⟨.XOR (.x10) (.x10) (.x13)⟩) ∧
    0x1f2 ∈ ghashValidPcs :=
  ghashDec_at 206 (by decide)
theorem dec_0x1f4 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1f4) =
      some (2, ⟨.LW (.x13) { base := .x12, offset := .int64 12 }⟩) ∧
    0x1f4 ∈ ghashValidPcs :=
  ghashDec_at 207 (by decide)
theorem dec_0x1f6 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1f6) =
      some (2, ⟨.XOR (.x11) (.x11) (.x13)⟩) ∧
    0x1f6 ∈ ghashValidPcs :=
  ghashDec_at 208 (by decide)
theorem dec_0x1f8 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1f8) =
      some (4, ⟨.ANDI (.x12) (.x14) (.int64 1008)⟩) ∧
    0x1f8 ∈ ghashValidPcs :=
  ghashDec_at 209 (by decide)
theorem dec_0x1fc :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1fc) =
      some (2, ⟨.ADD (.x12) (.x12) (.x5)⟩) ∧
    0x1fc ∈ ghashValidPcs :=
  ghashDec_at 210 (by decide)
theorem dec_0x1fe :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x1fe) =
      some (2, ⟨.SRLI (.x14) (.x14) 6⟩) ∧
    0x1fe ∈ ghashValidPcs :=
  ghashDec_at 211 (by decide)
theorem dec_0x200 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x200) =
      some (2, ⟨.LW (.x13) { base := .x12, offset := .int64 0 }⟩) ∧
    0x200 ∈ ghashValidPcs :=
  ghashDec_at 212 (by decide)
theorem dec_0x202 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x202) =
      some (2, ⟨.XOR (.x8) (.x8) (.x13)⟩) ∧
    0x202 ∈ ghashValidPcs :=
  ghashDec_at 213 (by decide)
theorem dec_0x204 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x204) =
      some (2, ⟨.LW (.x13) { base := .x12, offset := .int64 4 }⟩) ∧
    0x204 ∈ ghashValidPcs :=
  ghashDec_at 214 (by decide)
theorem dec_0x206 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x206) =
      some (2, ⟨.XOR (.x9) (.x9) (.x13)⟩) ∧
    0x206 ∈ ghashValidPcs :=
  ghashDec_at 215 (by decide)
theorem dec_0x208 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x208) =
      some (2, ⟨.LW (.x13) { base := .x12, offset := .int64 8 }⟩) ∧
    0x208 ∈ ghashValidPcs :=
  ghashDec_at 216 (by decide)
theorem dec_0x20a :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x20a) =
      some (2, ⟨.XOR (.x10) (.x10) (.x13)⟩) ∧
    0x20a ∈ ghashValidPcs :=
  ghashDec_at 217 (by decide)
theorem dec_0x20c :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x20c) =
      some (2, ⟨.LW (.x13) { base := .x12, offset := .int64 12 }⟩) ∧
    0x20c ∈ ghashValidPcs :=
  ghashDec_at 218 (by decide)
theorem dec_0x20e :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x20e) =
      some (2, ⟨.XOR (.x11) (.x11) (.x13)⟩) ∧
    0x20e ∈ ghashValidPcs :=
  ghashDec_at 219 (by decide)
theorem dec_0x210 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x210) =
      some (4, ⟨.ANDI (.x12) (.x14) (.int64 1008)⟩) ∧
    0x210 ∈ ghashValidPcs :=
  ghashDec_at 220 (by decide)
theorem dec_0x214 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x214) =
      some (4, ⟨.ORI (.x12) (.x12) (.int64 1024)⟩) ∧
    0x214 ∈ ghashValidPcs :=
  ghashDec_at 221 (by decide)
theorem dec_0x218 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x218) =
      some (2, ⟨.LW (.x13) { base := .x12, offset := .int64 0 }⟩) ∧
    0x218 ∈ ghashValidPcs :=
  ghashDec_at 222 (by decide)
theorem dec_0x21a :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x21a) =
      some (2, ⟨.XOR (.x8) (.x8) (.x13)⟩) ∧
    0x21a ∈ ghashValidPcs :=
  ghashDec_at 223 (by decide)
theorem dec_0x21c :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x21c) =
      some (2, ⟨.LW (.x13) { base := .x12, offset := .int64 4 }⟩) ∧
    0x21c ∈ ghashValidPcs :=
  ghashDec_at 224 (by decide)
theorem dec_0x21e :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x21e) =
      some (2, ⟨.XOR (.x9) (.x9) (.x13)⟩) ∧
    0x21e ∈ ghashValidPcs :=
  ghashDec_at 225 (by decide)
theorem dec_0x220 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x220) =
      some (2, ⟨.LW (.x13) { base := .x12, offset := .int64 8 }⟩) ∧
    0x220 ∈ ghashValidPcs :=
  ghashDec_at 226 (by decide)
theorem dec_0x222 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x222) =
      some (2, ⟨.XOR (.x10) (.x10) (.x13)⟩) ∧
    0x222 ∈ ghashValidPcs :=
  ghashDec_at 227 (by decide)
theorem dec_0x224 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x224) =
      some (2, ⟨.LW (.x13) { base := .x12, offset := .int64 12 }⟩) ∧
    0x224 ∈ ghashValidPcs :=
  ghashDec_at 228 (by decide)
theorem dec_0x226 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x226) =
      some (2, ⟨.XOR (.x11) (.x11) (.x13)⟩) ∧
    0x226 ∈ ghashValidPcs :=
  ghashDec_at 229 (by decide)
theorem dec_0x228 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x228) =
      some (2, ⟨.JALR (.x0) (.x1) (.int64 0)⟩) ∧
    0x228 ∈ ghashValidPcs :=
  ghashDec_at 230 (by decide)
theorem dec_0x22a :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x22a) =
      some (2, ⟨.ADDI (.x0) (.x0) (.int64 0)⟩) ∧
    0x22a ∈ ghashValidPcs :=
  ghashDec_at 231 (by decide)
theorem dec_0x22c :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x22c) =
      some (2, ⟨.ADDI (.x14) (.x0) (.int64 0)⟩) ∧
    0x22c ∈ ghashValidPcs :=
  ghashDec_at 232 (by decide)
theorem dec_0x22e :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x22e) =
      some (2, ⟨.SW (.x14) { base := .x12, offset := .int64 0 }⟩) ∧
    0x22e ∈ ghashValidPcs :=
  ghashDec_at 233 (by decide)
theorem dec_0x230 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x230) =
      some (2, ⟨.SW (.x14) { base := .x12, offset := .int64 4 }⟩) ∧
    0x230 ∈ ghashValidPcs :=
  ghashDec_at 234 (by decide)
theorem dec_0x232 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x232) =
      some (2, ⟨.SW (.x14) { base := .x12, offset := .int64 8 }⟩) ∧
    0x232 ∈ ghashValidPcs :=
  ghashDec_at 235 (by decide)
theorem dec_0x234 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x234) =
      some (2, ⟨.SW (.x14) { base := .x12, offset := .int64 12 }⟩) ∧
    0x234 ∈ ghashValidPcs :=
  ghashDec_at 236 (by decide)
theorem dec_0x236 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x236) =
      some (2, ⟨.ADD (.x13) (.x0) (.x4)⟩) ∧
    0x236 ∈ ghashValidPcs :=
  ghashDec_at 237 (by decide)
theorem dec_0x238 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x238) =
      some (4, ⟨.SLLI (.x15) (.x13) 4⟩) ∧
    0x238 ∈ ghashValidPcs :=
  ghashDec_at 238 (by decide)
theorem dec_0x23c :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x23c) =
      some (2, ⟨.ADD (.x15) (.x15) (.x12)⟩) ∧
    0x23c ∈ ghashValidPcs :=
  ghashDec_at 239 (by decide)
theorem dec_0x23e :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x23e) =
      some (2, ⟨.SW (.x8) { base := .x15, offset := .int64 0 }⟩) ∧
    0x23e ∈ ghashValidPcs :=
  ghashDec_at 240 (by decide)
theorem dec_0x240 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x240) =
      some (2, ⟨.SW (.x9) { base := .x15, offset := .int64 4 }⟩) ∧
    0x240 ∈ ghashValidPcs :=
  ghashDec_at 241 (by decide)
theorem dec_0x242 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x242) =
      some (2, ⟨.SW (.x10) { base := .x15, offset := .int64 8 }⟩) ∧
    0x242 ∈ ghashValidPcs :=
  ghashDec_at 242 (by decide)
theorem dec_0x244 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x244) =
      some (2, ⟨.SW (.x11) { base := .x15, offset := .int64 12 }⟩) ∧
    0x244 ∈ ghashValidPcs :=
  ghashDec_at 243 (by decide)
theorem dec_0x246 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x246) =
      some (2, ⟨.ADD (.x14) (.x0) (.x8)⟩) ∧
    0x246 ∈ ghashValidPcs :=
  ghashDec_at 244 (by decide)
theorem dec_0x248 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x248) =
      some (2, ⟨.ANDI (.x14) (.x14) (.int64 1)⟩) ∧
    0x248 ∈ ghashValidPcs :=
  ghashDec_at 245 (by decide)
theorem dec_0x24a :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x24a) =
      some (4, ⟨.SUB (.x14) (.x0) (.x14)⟩) ∧
    0x24a ∈ ghashValidPcs :=
  ghashDec_at 246 (by decide)
theorem dec_0x24e :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x24e) =
      some (4, ⟨.AND (.x14) (.x14) (.x3)⟩) ∧
    0x24e ∈ ghashValidPcs :=
  ghashDec_at 247 (by decide)
theorem dec_0x252 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x252) =
      some (2, ⟨.SRLI (.x8) (.x8) 1⟩) ∧
    0x252 ∈ ghashValidPcs :=
  ghashDec_at 248 (by decide)
theorem dec_0x254 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x254) =
      some (4, ⟨.SLLI (.x15) (.x9) 31⟩) ∧
    0x254 ∈ ghashValidPcs :=
  ghashDec_at 249 (by decide)
theorem dec_0x258 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x258) =
      some (2, ⟨.OR (.x8) (.x8) (.x15)⟩) ∧
    0x258 ∈ ghashValidPcs :=
  ghashDec_at 250 (by decide)
theorem dec_0x25a :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x25a) =
      some (2, ⟨.SRLI (.x9) (.x9) 1⟩) ∧
    0x25a ∈ ghashValidPcs :=
  ghashDec_at 251 (by decide)
theorem dec_0x25c :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x25c) =
      some (4, ⟨.SLLI (.x15) (.x10) 31⟩) ∧
    0x25c ∈ ghashValidPcs :=
  ghashDec_at 252 (by decide)
theorem dec_0x260 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x260) =
      some (2, ⟨.OR (.x9) (.x9) (.x15)⟩) ∧
    0x260 ∈ ghashValidPcs :=
  ghashDec_at 253 (by decide)
theorem dec_0x262 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x262) =
      some (2, ⟨.SRLI (.x10) (.x10) 1⟩) ∧
    0x262 ∈ ghashValidPcs :=
  ghashDec_at 254 (by decide)
theorem dec_0x264 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x264) =
      some (4, ⟨.SLLI (.x15) (.x11) 31⟩) ∧
    0x264 ∈ ghashValidPcs :=
  ghashDec_at 255 (by decide)
theorem dec_0x268 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x268) =
      some (2, ⟨.OR (.x10) (.x10) (.x15)⟩) ∧
    0x268 ∈ ghashValidPcs :=
  ghashDec_at 256 (by decide)
theorem dec_0x26a :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x26a) =
      some (2, ⟨.SRLI (.x11) (.x11) 1⟩) ∧
    0x26a ∈ ghashValidPcs :=
  ghashDec_at 257 (by decide)
theorem dec_0x26c :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x26c) =
      some (2, ⟨.XOR (.x11) (.x11) (.x14)⟩) ∧
    0x26c ∈ ghashValidPcs :=
  ghashDec_at 258 (by decide)
theorem dec_0x26e :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x26e) =
      some (2, ⟨.SRLI (.x13) (.x13) 1⟩) ∧
    0x26e ∈ ghashValidPcs :=
  ghashDec_at 259 (by decide)
theorem dec_0x270 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x270) =
      some (2, ⟨.BNE (.x13) (.x0) (.int64 (-56))⟩) ∧
    0x270 ∈ ghashValidPcs :=
  ghashDec_at 260 (by decide)
theorem dec_0x272 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x272) =
      some (2, ⟨.SW (.x8) { base := .x2, offset := .int64 24 }⟩) ∧
    0x272 ∈ ghashValidPcs :=
  ghashDec_at 261 (by decide)
theorem dec_0x274 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x274) =
      some (2, ⟨.SW (.x9) { base := .x2, offset := .int64 28 }⟩) ∧
    0x274 ∈ ghashValidPcs :=
  ghashDec_at 262 (by decide)
theorem dec_0x276 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x276) =
      some (2, ⟨.SW (.x10) { base := .x2, offset := .int64 32 }⟩) ∧
    0x276 ∈ ghashValidPcs :=
  ghashDec_at 263 (by decide)
theorem dec_0x278 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x278) =
      some (2, ⟨.SW (.x11) { base := .x2, offset := .int64 36 }⟩) ∧
    0x278 ∈ ghashValidPcs :=
  ghashDec_at 264 (by decide)
theorem dec_0x27a :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x27a) =
      some (2, ⟨.ADDI (.x5) (.x0) (.int64 2)⟩) ∧
    0x27a ∈ ghashValidPcs :=
  ghashDec_at 265 (by decide)
theorem dec_0x27c :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x27c) =
      some (4, ⟨.SLLI (.x6) (.x5) 4⟩) ∧
    0x27c ∈ ghashValidPcs :=
  ghashDec_at 266 (by decide)
theorem dec_0x280 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x280) =
      some (2, ⟨.ADD (.x6) (.x6) (.x12)⟩) ∧
    0x280 ∈ ghashValidPcs :=
  ghashDec_at 267 (by decide)
theorem dec_0x282 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x282) =
      some (2, ⟨.ADD (.x13) (.x0) (.x6)⟩) ∧
    0x282 ∈ ghashValidPcs :=
  ghashDec_at 268 (by decide)
theorem dec_0x284 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x284) =
      some (2, ⟨.LW (.x8) { base := .x13, offset := .int64 0 }⟩) ∧
    0x284 ∈ ghashValidPcs :=
  ghashDec_at 269 (by decide)
theorem dec_0x286 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x286) =
      some (2, ⟨.LW (.x9) { base := .x13, offset := .int64 4 }⟩) ∧
    0x286 ∈ ghashValidPcs :=
  ghashDec_at 270 (by decide)
theorem dec_0x288 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x288) =
      some (2, ⟨.LW (.x10) { base := .x13, offset := .int64 8 }⟩) ∧
    0x288 ∈ ghashValidPcs :=
  ghashDec_at 271 (by decide)
theorem dec_0x28a :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x28a) =
      some (2, ⟨.LW (.x11) { base := .x13, offset := .int64 12 }⟩) ∧
    0x28a ∈ ghashValidPcs :=
  ghashDec_at 272 (by decide)
theorem dec_0x28c :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x28c) =
      some (4, ⟨.ADDI (.x15) (.x12) (.int64 16)⟩) ∧
    0x28c ∈ ghashValidPcs :=
  ghashDec_at 273 (by decide)
theorem dec_0x290 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x290) =
      some (2, ⟨.ADDI (.x13) (.x13) (.int64 16)⟩) ∧
    0x290 ∈ ghashValidPcs :=
  ghashDec_at 274 (by decide)
theorem dec_0x292 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x292) =
      some (2, ⟨.LW (.x14) { base := .x15, offset := .int64 0 }⟩) ∧
    0x292 ∈ ghashValidPcs :=
  ghashDec_at 275 (by decide)
theorem dec_0x294 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x294) =
      some (2, ⟨.XOR (.x14) (.x14) (.x8)⟩) ∧
    0x294 ∈ ghashValidPcs :=
  ghashDec_at 276 (by decide)
theorem dec_0x296 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x296) =
      some (2, ⟨.SW (.x14) { base := .x13, offset := .int64 0 }⟩) ∧
    0x296 ∈ ghashValidPcs :=
  ghashDec_at 277 (by decide)
theorem dec_0x298 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x298) =
      some (2, ⟨.LW (.x14) { base := .x15, offset := .int64 4 }⟩) ∧
    0x298 ∈ ghashValidPcs :=
  ghashDec_at 278 (by decide)
theorem dec_0x29a :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x29a) =
      some (2, ⟨.XOR (.x14) (.x14) (.x9)⟩) ∧
    0x29a ∈ ghashValidPcs :=
  ghashDec_at 279 (by decide)
theorem dec_0x29c :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x29c) =
      some (2, ⟨.SW (.x14) { base := .x13, offset := .int64 4 }⟩) ∧
    0x29c ∈ ghashValidPcs :=
  ghashDec_at 280 (by decide)
theorem dec_0x29e :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x29e) =
      some (2, ⟨.LW (.x14) { base := .x15, offset := .int64 8 }⟩) ∧
    0x29e ∈ ghashValidPcs :=
  ghashDec_at 281 (by decide)
theorem dec_0x2a0 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x2a0) =
      some (2, ⟨.XOR (.x14) (.x14) (.x10)⟩) ∧
    0x2a0 ∈ ghashValidPcs :=
  ghashDec_at 282 (by decide)
theorem dec_0x2a2 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x2a2) =
      some (2, ⟨.SW (.x14) { base := .x13, offset := .int64 8 }⟩) ∧
    0x2a2 ∈ ghashValidPcs :=
  ghashDec_at 283 (by decide)
theorem dec_0x2a4 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x2a4) =
      some (2, ⟨.LW (.x14) { base := .x15, offset := .int64 12 }⟩) ∧
    0x2a4 ∈ ghashValidPcs :=
  ghashDec_at 284 (by decide)
theorem dec_0x2a6 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x2a6) =
      some (2, ⟨.XOR (.x14) (.x14) (.x11)⟩) ∧
    0x2a6 ∈ ghashValidPcs :=
  ghashDec_at 285 (by decide)
theorem dec_0x2a8 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x2a8) =
      some (2, ⟨.SW (.x14) { base := .x13, offset := .int64 12 }⟩) ∧
    0x2a8 ∈ ghashValidPcs :=
  ghashDec_at 286 (by decide)
theorem dec_0x2aa :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x2aa) =
      some (2, ⟨.ADDI (.x15) (.x15) (.int64 16)⟩) ∧
    0x2aa ∈ ghashValidPcs :=
  ghashDec_at 287 (by decide)
theorem dec_0x2ac :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x2ac) =
      some (2, ⟨.ADDI (.x13) (.x13) (.int64 16)⟩) ∧
    0x2ac ∈ ghashValidPcs :=
  ghashDec_at 288 (by decide)
theorem dec_0x2ae :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x2ae) =
      some (4, ⟨.BLT (.x15) (.x6) (.int64 (-28))⟩) ∧
    0x2ae ∈ ghashValidPcs :=
  ghashDec_at 289 (by decide)
theorem dec_0x2b2 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x2b2) =
      some (2, ⟨.SLLI (.x5) (.x5) 1⟩) ∧
    0x2b2 ∈ ghashValidPcs :=
  ghashDec_at 290 (by decide)
theorem dec_0x2b4 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x2b4) =
      some (4, ⟨.BGE (.x4) (.x5) (.int64 (-56))⟩) ∧
    0x2b4 ∈ ghashValidPcs :=
  ghashDec_at 291 (by decide)
theorem dec_0x2b8 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x2b8) =
      some (2, ⟨.LW (.x8) { base := .x2, offset := .int64 24 }⟩) ∧
    0x2b8 ∈ ghashValidPcs :=
  ghashDec_at 292 (by decide)
theorem dec_0x2ba :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x2ba) =
      some (2, ⟨.LW (.x9) { base := .x2, offset := .int64 28 }⟩) ∧
    0x2ba ∈ ghashValidPcs :=
  ghashDec_at 293 (by decide)
theorem dec_0x2bc :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x2bc) =
      some (2, ⟨.LW (.x10) { base := .x2, offset := .int64 32 }⟩) ∧
    0x2bc ∈ ghashValidPcs :=
  ghashDec_at 294 (by decide)
theorem dec_0x2be :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x2be) =
      some (2, ⟨.LW (.x11) { base := .x2, offset := .int64 36 }⟩) ∧
    0x2be ∈ ghashValidPcs :=
  ghashDec_at 295 (by decide)
theorem dec_0x2c0 :
    fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat 0x2c0) =
      some (2, ⟨.JALR (.x0) (.x1) (.int64 0)⟩) ∧
    0x2c0 ∈ ghashValidPcs :=
  ghashDec_at 296 (by decide)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash
