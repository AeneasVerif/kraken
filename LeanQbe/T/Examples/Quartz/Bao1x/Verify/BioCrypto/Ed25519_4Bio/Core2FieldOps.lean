/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.FieldMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.SharedFifoAddSub
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.StepEngine

/-!
# Core 2 Field Subroutines (`Ed25519_4Bio.Core2FieldOps`)

Instruction-by-instruction `CoreIoExec 2` proofs for Core 2's pure field subroutines:
1. `fe_dbl_exec` (`0x0008 -> ret`): single-pass pre-fold doubling (`pfDbl8`), allowing `a0 = a1` or
disjoint
2. `fe_add_exec` (`0x0054 -> ret`): 7×-unrolled pre-fold addition (`pfAdd8`), allowing `a0 ∈ {a1,
a2}` or disjoint
3. `fe_sub_exec` (`0x0108 -> ret`): 7×-unrolled pre-fold subtraction (`pfSub8`), allowing `a0 ∈ {a1,
a2}` or disjoint
4. `frz_mul19_prop_exec` (`0x01bc -> ret`): carry-propagate `t0 * 19` across `a0[0..7]`
(`freezePass1`)
5. `cswap32_exec` (`0x01d8 -> ret`): constant-time 8-word swap (`cswap8`)
6. `fe_freeze_exec` (`0x01fc -> ret`): canonical reduction `< p25519` (`feFreeze8`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length imemAgreeOutside imemAgreeOutside_writeWord
   readWords_eq_of_agreeOutside getSReg setSReg)

/-! ## 1. Pure Trace Definitions -/

@[expose] public section

noncomputable def c2FeDblTr : List (BitVec 32 × BioIoOp) :=
  let s0 := [0x20, 0x22, 0x24, 0x26, 0x28, 0x2a, 0x2c, 0x30]
  let s1 := [0x32, 0x34, 0x38, 0x3a, 0x3c, 0x40, 0x42]
  let tail := [0x44, 0x46, 0x48, 0x4a]
  purePcs (([0x08, 0x0a, 0x0c, 0x10, 0x14, 0x16, 0x18, 0x1a, 0x1c, 0x1e] ++
    s1 ++ tail ++ (List.replicate 3 (s0 ++ s1 ++ tail)).flatten ++
    [0x4c, 0x4e, 0x50, 0x52]).map (BitVec.ofNat 32))

noncomputable def c2FeAddTr : List (BitVec 32 × BioIoOp) :=
  let step (pc : Nat) := [pc, pc + 2, pc + 4, pc + 6, pc + 8, pc + 12, pc + 16, pc + 18]
  purePcs (([0x54, 0x56, 0x58, 0x5c, 0x60, 0x64, 0x66, 0x68, 0x6c, 0x6e, 0x70] ++
    step 0x74 ++ step 0x88 ++ step 0x9c ++ step 0xb0 ++ step 0xc4 ++ step 0xd8 ++ step 0xec ++
    [0x100, 0x102, 0x104, 0x106]).map (BitVec.ofNat 32))

noncomputable def c2FeSubTr : List (BitVec 32 × BioIoOp) :=
  let step (pc : Nat) := [pc, pc + 2, pc + 6, pc + 8, pc + 10, pc + 14, pc + 16, pc + 18]
  purePcs (([0x108, 0x10a, 0x10c, 0x110, 0x112, 0x114, 0x118, 0x11a, 0x11c, 0x120, 0x124, 0x128] ++
    step 0x12a ++ step 0x13e ++ step 0x152 ++ step 0x166 ++ step 0x17a ++ step 0x18e ++
      step 0x1a2 ++
    [0x1b6, 0x1b8, 0x1ba]).map (BitVec.ofNat 32))

noncomputable def c2FrzPropTr : List (BitVec 32 × BioIoOp) :=
  purePcs (([0x1bc, 0x1be, 0x1c2, 0x1c4] ++
    (List.replicate 8 [0x1c6, 0x1c8, 0x1ca, 0x1cc, 0x1d0, 0x1d2, 0x1d4]).flatten ++
    [0x1d6]).map (BitVec.ofNat 32))

noncomputable def c2Cswap32Tr : List (BitVec 32 × BioIoOp) :=
  purePcs (([0x1d8, 0x1da] ++
    (List.replicate 8 [0x1dc, 0x1de, 0x1e0, 0x1e4, 0x1e6, 0x1e8, 0x1ea, 0x1ec, 0x1ee, 0x1f0,
      0x1f2, 0x1f4]).flatten ++
    [0x1f8]).map (BitVec.ofNat 32))

noncomputable def c2FeFreezeTr : List (BitVec 32 × BioIoOp) :=
  purePcs (([0x1fc, 0x200, 0x202, 0x204, 0x208, 0x20a, 0x20c, 0x20e]).map (BitVec.ofNat 32)) ++
  c2FrzPropTr ++
  purePcs (([0x210, 0x212, 0x214, 0x216] ++
    (List.replicate 8 [0x218, 0x21c, 0x220, 0x224, 0x228, 0x22a, 0x22c, 0x22e]).flatten ++
    [0x232, 0x236, 0x238, 0x23a, 0x23e, 0x240]).map (BitVec.ofNat 32)) ++
  c2Cswap32Tr ++
  purePcs (([0x242, 0x244, 0x246, 0x24a]).map (BitVec.ofNat 32))

end

/-! ## 2. Decoded Block Definitions & Certificates -/

private noncomputable def c2DblInitOps : List (Nat × MiniOp4 × Nat) :=
  [(0x08, .lw .x15 .x11 28, 2), (0x0a, .imm .addi .x9 .x0 19, 2),
   (0x0c, .imm .srli .x5 .x15 30, 4), (0x10, .bin .mul .x5 .x5 .x9, 4),
   (0x14, .imm .slli .x15 .x15 2, 2), (0x16, .imm .srli .x15 .x15 1, 2),
   (0x18, .imm .addi .x10 .x10 (-4), 2), (0x1a, .imm .addi .x11 .x11 (-4), 2),
   (0x1c, .imm .addi .x8 .x0 4, 2)]

private noncomputable def c2DblS0Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x20, .lw .x13 .x11 0, 2), (0x22, .bin .add .x14 .x0 .x13, 2),
   (0x24, .imm .srli .x14 .x14 31, 2), (0x26, .imm .slli .x13 .x13 1, 2),
   (0x28, .bin .add .x13 .x13 .x5, 2), (0x2a, .sw .x13 .x10 0, 2),
   (0x2c, .bin .sltu .x5 .x13 .x5, 4), (0x30, .bin .add .x5 .x5 .x14, 2)]

private noncomputable def c2DblS1Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x32, .lw .x13 .x11 4, 2), (0x34, .imm .srli .x14 .x13 31, 4),
   (0x38, .imm .slli .x13 .x13 1, 2), (0x3a, .bin .add .x13 .x13 .x5, 2),
   (0x3c, .bin .sltu .x5 .x13 .x5, 4), (0x40, .sw .x13 .x10 4, 2),
   (0x42, .bin .add .x5 .x5 .x14, 2)]

private noncomputable def c2DblTailOps : List (Nat × MiniOp4 × Nat) :=
  [(0x44, .imm .addi .x10 .x10 8, 2), (0x46, .imm .addi .x11 .x11 8, 2),
   (0x48, .imm .addi .x8 .x8 (-1), 2)]

private noncomputable def c2DblEndOps : List (Nat × MiniOp4 × Nat) :=
  [(0x4c, .bin .add .x15 .x15 .x5, 2), (0x4e, .sw .x15 .x10 0, 2),
   (0x50, .imm .addi .x10 .x10 (-28), 2)]

private noncomputable def c2AddInitOps : List (Nat × MiniOp4 × Nat) :=
  [(0x54, .lw .x13 .x11 28, 2), (0x56, .lw .x14 .x12 28, 2),
   (0x58, .bin .add .x15 .x13 .x14, 4), (0x5c, .bin .sltu .x5 .x15 .x14, 4),
   (0x60, .imm .srli .x13 .x15 31, 4), (0x64, .imm .slli .x5 .x5 1, 2),
   (0x66, .imm .slli .x15 .x15 1, 2), (0x68, .bin .or .x5 .x5 .x13, 4),
   (0x6c, .imm .addi .x9 .x0 19, 2), (0x6e, .imm .srli .x15 .x15 1, 2),
   (0x70, .bin .mul .x5 .x5 .x9, 4)]

private noncomputable def c2AddStepOps (pc : Nat) (ofs : Int64) : List (Nat × MiniOp4 × Nat) :=
  [(pc, .lw .x13 .x11 ofs, 2), (pc + 2, .lw .x14 .x12 ofs, 2),
   (pc + 4, .bin .add .x14 .x14 .x5, 2), (pc + 6, .bin .add .x13 .x13 .x14, 2),
   (pc + 8, .bin .sltu .x5 .x14 .x5, 4), (pc + 12, .bin .sltu .x9 .x13 .x14, 4),
   (pc + 16, .sw .x13 .x10 ofs, 2), (pc + 18, .bin .add .x5 .x5 .x9, 2)]

private noncomputable def c2AddEndOps : List (Nat × MiniOp4 × Nat) :=
  [(0x100, .bin .add .x15 .x15 .x5, 2), (0x102, .sw .x15 .x10 28, 2), (0x104, .nop, 2)]

private noncomputable def c2SubInitOps : List (Nat × MiniOp4 × Nat) :=
  [(0x108, .lw .x13 .x11 28, 2), (0x10a, .lw .x14 .x12 28, 2),
   (0x10c, .bin .sltu .x8 .x13 .x14, 4), (0x110, .bin .sub .x13 .x13 .x14, 2),
   (0x112, .imm .slli .x8 .x8 1, 2), (0x114, .imm .srli .x9 .x13 31, 4),
   (0x118, .bin .sub .x8 .x8 .x9, 2), (0x11a, .imm .addi .x9 .x0 19, 2),
   (0x11c, .imm .addi .x8 .x8 1, 4), (0x120, .bin .mul .x8 .x8 .x9, 4),
   (0x124, .imm .lui .x15 .x0 524288, 4), (0x128, .bin .or .x15 .x15 .x13, 2)]

private noncomputable def c2SubStepOps (pc : Nat) (ofs : Int64) : List (Nat × MiniOp4 × Nat) :=
  [(pc, .lw .x13 .x11 ofs, 2), (pc + 2, .bin .sltu .x9 .x13 .x8, 4),
   (pc + 6, .bin .sub .x13 .x13 .x8, 2), (pc + 8, .lw .x14 .x12 ofs, 2),
   (pc + 10, .bin .sltu .x8 .x13 .x14, 4), (pc + 14, .bin .sub .x13 .x13 .x14, 2),
   (pc + 16, .sw .x13 .x10 ofs, 2), (pc + 18, .bin .add .x8 .x8 .x9, 2)]

private noncomputable def c2SubEndOps : List (Nat × MiniOp4 × Nat) :=
  [(0x1b6, .bin .sub .x15 .x15 .x8, 2), (0x1b8, .sw .x15 .x10 28, 2)]

private noncomputable def c2FrzPropInitOps : List (Nat × MiniOp4 × Nat) :=
  [(0x1bc, .imm .addi .x6 .x0 19, 2), (0x1be, .bin .mul .x5 .x5 .x6, 4),
   (0x1c2, .bin .add .x11 .x0 .x10, 2), (0x1c4, .imm .addi .x12 .x0 8, 2)]

private noncomputable def c2FrzPropStepOps : List (Nat × MiniOp4 × Nat) :=
  [(0x1c6, .lw .x13 .x11 0, 2), (0x1c8, .bin .add .x13 .x13 .x5, 2),
   (0x1ca, .sw .x13 .x11 0, 2), (0x1cc, .bin .sltu .x5 .x13 .x5, 4),
   (0x1d0, .imm .addi .x11 .x11 4, 2), (0x1d2, .imm .addi .x12 .x12 (-1), 2)]

private noncomputable def c2CswapStepOps : List (Nat × MiniOp4 × Nat) :=
  [(0x1dc, .lw .x13 .x10 0, 2), (0x1de, .lw .x14 .x11 0, 2),
   (0x1e0, .bin .xor .x15 .x13 .x14, 4), (0x1e4, .bin .and .x15 .x15 .x8, 2),
   (0x1e6, .bin .xor .x13 .x13 .x15, 2), (0x1e8, .bin .xor .x14 .x14 .x15, 2),
   (0x1ea, .sw .x13 .x10 0, 2), (0x1ec, .sw .x14 .x11 0, 2),
   (0x1ee, .imm .addi .x10 .x10 4, 2), (0x1f0, .imm .addi .x11 .x11 4, 2),
   (0x1f2, .imm .addi .x6 .x6 (-1), 2)]

private noncomputable def c2Frz1AOps : List (Nat × MiniOp4 × Nat) :=
  [(0x1fc, .imm .addi .x2 .x2 (-36), 4), (0x200, .sw .x1 .x2 32, 2)]

private noncomputable def c2Frz1BOps : List (Nat × MiniOp4 × Nat) :=
  [(0x202, .lw .x15 .x10 28, 2), (0x204, .imm .srli .x5 .x15 31, 4),
   (0x208, .imm .slli .x15 .x15 1, 2), (0x20a, .imm .srli .x15 .x15 1, 2),
   (0x20c, .sw .x15 .x10 28, 2)]

private noncomputable def c2Frz2InitOps : List (Nat × MiniOp4 × Nat) :=
  [(0x210, .imm .addi .x5 .x0 19, 2), (0x212, .bin .add .x3 .x0 .x10, 2),
   (0x214, .bin .add .x4 .x0 .x2, 2), (0x216, .imm .addi .x6 .x0 8, 2)]

private noncomputable def c2Frz2StepOps : List (Nat × MiniOp4 × Nat) :=
  [(0x218, .lw .x13 .x3 0, 4), (0x21c, .bin .add .x14 .x13 .x5, 4),
   (0x220, .bin .sltu .x5 .x14 .x5, 4), (0x224, .sw .x14 .x4 0, 4),
   (0x228, .imm .addi .x3 .x3 4, 2), (0x22a, .imm .addi .x4 .x4 4, 2),
   (0x22c, .imm .addi .x6 .x6 (-1), 2)]

private noncomputable def c2Frz3Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x232, .imm .srai .x8 .x14 31, 4), (0x236, .imm .slli .x14 .x14 1, 2),
   (0x238, .imm .srli .x14 .x14 1, 2), (0x23a, .sw .x14 .x4 (-4), 4),
   (0x23e, .bin .add .x11 .x0 .x2, 2)]

private noncomputable def c2Frz4Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x242, .imm .addi .x10 .x10 (-32), 2), (0x244, .lw .x1 .x2 32, 2),
   (0x246, .imm .addi .x2 .x2 36, 4)]

set_option maxRecDepth 2000 in
private theorem c2DblAddSub_dec :
    decodeSLBlock4 2 0x08 9 = some c2DblInitOps ∧
    checkJal4At 2 0x1e .x0 20 2 = true ∧
    decodeSLBlock4 2 0x20 8 = some c2DblS0Ops ∧
    decodeSLBlock4 2 0x32 7 = some c2DblS1Ops ∧
    decodeSLBlock4 2 0x44 3 = some c2DblTailOps ∧
    checkBranch4At 2 0x4a 1 .x8 .x0 (-42) 2 = true ∧
    decodeSLBlock4 2 0x4c 3 = some c2DblEndOps ∧
    checkJalr4At 2 0x52 .x1 = true ∧
    decodeSLBlock4 2 0x54 11 = some c2AddInitOps ∧
    decodeSLBlock4 2 0x74 8 = some (c2AddStepOps 0x74 0) ∧
    decodeSLBlock4 2 0x88 8 = some (c2AddStepOps 0x88 4) ∧
    decodeSLBlock4 2 0x9c 8 = some (c2AddStepOps 0x9c 8) ∧
    decodeSLBlock4 2 0xb0 8 = some (c2AddStepOps 0xb0 12) ∧
    decodeSLBlock4 2 0xc4 8 = some (c2AddStepOps 0xc4 16) ∧
    decodeSLBlock4 2 0xd8 8 = some (c2AddStepOps 0xd8 20) ∧
    decodeSLBlock4 2 0xec 8 = some (c2AddStepOps 0xec 24) ∧
    decodeSLBlock4 2 0x100 3 = some c2AddEndOps ∧
    checkJalr4At 2 0x106 .x1 = true ∧
    decodeSLBlock4 2 0x108 12 = some c2SubInitOps ∧
    decodeSLBlock4 2 0x12a 8 = some (c2SubStepOps 0x12a 0) ∧
    decodeSLBlock4 2 0x13e 8 = some (c2SubStepOps 0x13e 4) ∧
    decodeSLBlock4 2 0x152 8 = some (c2SubStepOps 0x152 8) ∧
    decodeSLBlock4 2 0x166 8 = some (c2SubStepOps 0x166 12) ∧
    decodeSLBlock4 2 0x17a 8 = some (c2SubStepOps 0x17a 16) ∧
    decodeSLBlock4 2 0x18e 8 = some (c2SubStepOps 0x18e 20) ∧
    decodeSLBlock4 2 0x1a2 8 = some (c2SubStepOps 0x1a2 24) ∧
    decodeSLBlock4 2 0x1b6 2 = some c2SubEndOps ∧
    checkJalr4At 2 0x1ba .x1 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 2000 in
private theorem c2Frz_dec :
    decodeSLBlock4 2 0x1bc 4 = some c2FrzPropInitOps ∧
    decodeSLBlock4 2 0x1c6 6 = some c2FrzPropStepOps ∧
    checkBranch4At 2 0x1d4 1 .x12 .x0 (-14) 2 = true ∧
    checkJalr4At 2 0x1d6 .x1 = true ∧
    decodeSLBlock4 2 0x1d8 2 = some [(0x1d8, .imm .addi .x6 .x0 8, 2), (0x1da, .nop, 2)] ∧
    decodeSLBlock4 2 0x1dc 11 = some c2CswapStepOps ∧
    checkBranch4At 2 0x1f4 1 .x6 .x0 (-24) 4 = true ∧
    checkJalr4At 2 0x1f8 .x1 = true ∧
    decodeSLBlock4 2 0x1fc 2 = some c2Frz1AOps ∧
    decodeSLBlock4 2 0x202 5 = some c2Frz1BOps ∧
    checkJal4At 2 0x20e .x1 (-82) 2 = true ∧
    decodeSLBlock4 2 0x210 4 = some c2Frz2InitOps ∧
    decodeSLBlock4 2 0x218 7 = some c2Frz2StepOps ∧
    checkBranch4At 2 0x22e 1 .x6 .x0 (-22) 4 = true ∧
    decodeSLBlock4 2 0x232 5 = some c2Frz3Ops ∧
    checkJal4At 2 0x240 .x1 (-104) 2 = true ∧
    decodeSLBlock4 2 0x242 3 = some c2Frz4Ops ∧
    checkJalr4At 2 0x24a .x1 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. Shared Small Arithmetic & Memory Helpers -/

private theorem pfAddStep_c2_eq (a b cin : BitVec 32) :
    let a4 := b + cin
    let a3 := a + a4
    let t0 : BitVec 32 := if a4.ult cin then 1#32 else 0#32
    let s1 : BitVec 32 := if a3.ult a4 then 1#32 else 0#32
    (a3, t0 + s1) = pfAddStepA a b cin ∧ pfAddStepA a b cin = pfAddStepB a b cin := by
  have h1 := bv32_add3_step a b cin
  have h2 := bv32_add3_step_comm b a cin
  have h3 := bv32_add3_step_comm a b cin
  have hs1 : a + (b + cin) = a + b + cin := by ac_rfl
  have hs2 : b + cin + a = a + b + cin := by ac_rfl
  have hs3 : a + cin + b = a + b + cin := by ac_rfl
  have hc : (if (a + (b + cin)).ult (b + cin) then (1#32 : BitVec 32) else 0#32) =
      (if (b + cin + a).ult a then 1#32 else 0#32) := by
    have ha := X25519_1Bio.bv32_add_carry_eq a (b + cin)
    have hb := X25519_1Bio.bv32_add_carry_eq (b + cin) a
    have hcomm : a + (b + cin) = b + cin + a := BitVec.add_comm a (b + cin)
    rw [hcomm] at ha ⊢
    cases h1' : (b + cin + a).ult (b + cin) <;> cases h2' : (b + cin + a).ult a <;>
      simp only [h1', h2', Bool.false_eq_true, ↓reduceIte] at ha hb ⊢ <;> omega
  constructor
  · unfold pfAddStepA; dsimp only at h1 h2 ⊢
    rw [hc, hs1]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.add_comm ((if (b + cin).ult cin then (1#32 : BitVec 32) else 0#32))]
    rw [hs2] at h2 ⊢; omega
  · unfold pfAddStepA pfAddStepB; dsimp only at h1 h3 ⊢
    rw [hs3]; congr 1; apply BitVec.eq_of_toNat_eq; rw [hs3] at h3; omega

/-- If `src` is either equal to `dst` or disjoint from `dst[0..32)`, writing to `dst[0..4*k)` leaves
`src[k]` unchanged (for `k < 8`). -/
private theorem idx_ne_prev {dst src : BitVec 32} {k j : Nat}
    (hdHi : dst.toNat + 32 ≤ 0x1000) (hdAl : dst.toNat % 4 = 0)
    (hsHi : src.toNat + 32 ≤ 0x1000) (hsAl : src.toNat % 4 = 0)
    (hAlias : dst = src ∨ dst.toNat + 32 ≤ src.toNat ∨ src.toNat + 32 ≤ dst.toNat)
    (hj : j < k) (hk : k < 8) :
    ((src + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 ==
      (dst + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) = false := by
  apply beq_false_of_ne
  rcases hAlias with rfl | hdisj
  · exact writeWord_idx_ne (by omega) hdAl (by omega) hdAl (by omega)
  · exact writeWord_idx_ne (by omega) hsAl (by omega) hdAl (by rcases hdisj with h | h <;> omega)

/-! ## 4. `fe_dbl` (`0x0008 -> ret`), `fe_add` (`0x0054 -> ret`), `fe_sub` (`0x0108 -> ret`) -/

public section

/-- **Core 2 `fe_dbl` (`0x0008 -> ret`):** writes `pfDbl8 xs` to `a0[0..7]` from `a1[0..7]`,
supporting `a0 = a1` (in-place) or disjoint `[a0, a0+32)` and `[a1, a1+32)`. Preserves `a0, sp, ra`.
-/
theorem c2_fe_dbl_exec (c0 : BioCoreState) (im0 : Imem) (xs : List (BitVec 32))
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0008#32)
    (hOLo : coreStackBase 2 ≤ c0.regs.X10.toNat) (hOHi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (hOAl : c0.regs.X10.toNat % 4 = 0)
    (hXHi : c0.regs.X11.toNat + 32 ≤ 0x1000) (hXAl : c0.regs.X11.toNat % 4 = 0)
    (hAlias : c0.regs.X10 = c0.regs.X11 ∨
      c0.regs.X10.toNat + 32 ≤ c0.regs.X11.toNat ∨ c0.regs.X11.toNat + 32 ≤ c0.regs.X10.toNat)
    (hX : readWords im0 c0.regs.X11 8 = xs) :
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec 2 c2FeDblTr (fun c im => c = c0 ∧ im = im0) (fun c im => c = cF ∧ im = imF) ∧
      readWords imF c0.regs.X10 8 = pfDbl8 xs ∧
      imemAgreeOutside im0 imF (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) ∧
      coreImemLoaded 2 imF ∧ cF.trapped = false ∧ cF.pendingWb = none ∧
      cF.pc = c0.regs.X1 &&& ~~~1#32 ∧ cF.regs.X1 = c0.regs.X1 ∧ cF.regs.X2 = c0.regs.X2 ∧
      cF.regs.X10 = c0.regs.X10 := by
  have hxl : xs.length = 8 := by rw [← hX, readWords_length]
  rcases xs with _ | ⟨x0,
    _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hxl
  rcases c0 with ⟨pc', ⟨ra, sp, r3', r4, r5, r6, r7, r8, r9, out0, src0, r12, r13, r14, r15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hOLo hOHi hOAl hXHi hXAl hAlias hX ⊢
  subst tr; subst pw; subst pc'
  have hrX : ∀ k (hk : k < 8), im0.readWord ((src0 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
      [x0, x1, x2, x3, x4, x5, x6, x7][k]'(by simp; omega) :=
    fun k hk => readWord_of_readWords hX hXHi hXAl k hk
  have hrX0 : im0.readWord ((src0 + 0#32).extractLsb' 2 10) = x0 := hrX 0 (by decide)
  have hrX1 : im0.readWord ((src0 + 4#32).extractLsb' 2 10) = x1 := hrX 1 (by decide)
  have hrX2 : im0.readWord ((src0 + 8#32).extractLsb' 2 10) = x2 := hrX 2 (by decide)
  have hrX3 : im0.readWord ((src0 + 12#32).extractLsb' 2 10) = x3 := hrX 3 (by decide)
  have hrX4 : im0.readWord ((src0 + 16#32).extractLsb' 2 10) = x4 := hrX 4 (by decide)
  have hrX5 : im0.readWord ((src0 + 20#32).extractLsb' 2 10) = x5 := hrX 5 (by decide)
  have hrX6 : im0.readWord ((src0 + 24#32).extractLsb' 2 10) = x6 := hrX 6 (by decide)
  have hrX7 : im0.readWord ((src0 + 28#32).extractLsb' 2 10) = x7 := hrX 7 (by decide)
  have h0_64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h4_64 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have h8_64 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  have h28_64 : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
  have hm4_64 : (-4 : Int64).toBitVec.setWidth 32 = 0xfffffffc#32 := by decide
  have hm1_64 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  have hm28_64 : (-28 : Int64).toBitVec.setWidth 32 = 0xffffffe4#32 := by decide
  have hInit := coreIoExec_of_slBlock4 2 9 0x08 c2DblInitOps
    ⟨0x08#32, ⟨ra, sp, r3', r4, r5, r6, r7, r8, r9, out0, src0, r12, r13, r14, r15⟩,
     gm, em, false, none⟩ im0 [] c2DblAddSub_dec.1 hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c2DblInitOps, Mini4Pre, execMini4, getSReg, BioRegs.get]
      rw [h28_64]; exact ⟨isLocalWordAddr_add (by omega) hXAl (by decide), trivial, trivial,
        trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c2DblInitOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hInit
  rcases hInit with ⟨heI, _, _, _, _⟩
  simp only [h28_64, hm4_64, hrX7, BitVec.zero_add,
    show (19 : Int64).toBitVec.setWidth 32 = 19#32 from by decide,
    show (4 : Int64).toBitVec.setWidth 32 = 4#32 from by decide,
    show (30 : Int64).toBitVec.toNat = 30 from rfl,
    show (2 : Int64).toBitVec.toNat = 2 from rfl,
    show (1 : Int64).toBitVec.toNat = 1 from rfl,
    show (0x08#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 =
      0x1e#32 from by decide] at heI
  let cin0 := x7.ushiftRight 30 * 19#32
  let hi7 := (x7 <<< 2).ushiftRight 1
  let cI : BioCoreState :=
    ⟨0x1e#32, ⟨ra, sp, r3', r4, cin0, r6, r7, 4#32, 19#32, out0 + 0xfffffffc#32,
      src0 + 0xfffffffc#32, r12, r13, r14, hi7⟩, gm, em, false, none⟩
  have hJ := coreIoExec_jal4_tgt 2 0x1e .x0 20 2 0x20#32 0x32#32 cI im0 c2DblAddSub_dec.2.1
    (by decide) (by decide) hload rfl rfl rfl
  dsimp only [setSReg] at hJ
  -- Step 0 (0x20, ofs=0) and Step 1 (0x32, ofs=4) helpers
  have hS0 : ∀ (c : BioCoreState) (im : Imem) (hld : coreImemLoaded 2 im) (ht : c.trapped = false)
      (hp : c.pendingWb = none) (hpc' : c.pc = 0x20#32)
      (hIn : isLocalWordAddr c.regs.X11) (hOut : isCoreStackAddr 2 c.regs.X10),
      let a := im.readWord (c.regs.X11.extractLsb' 2 10)
      let st := pfDblStep a c.regs.X5
      let im' := im.writeWord (c.regs.X10.extractLsb' 2 10) st.1
      ∃ c' : BioCoreState,
        CoreIoExec 2 (purePcs ([0x20, 0x22, 0x24, 0x26, 0x28, 0x2a, 0x2c,
          0x30].map (BitVec.ofNat 32)))
          (fun s m => s = c ∧ m = im) (fun s m => s = c' ∧ m = im') ∧
        coreImemLoaded 2 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = 0x32#32 ∧
        c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = c.regs.X2 ∧ c'.regs.X5 = st.2 ∧
        c'.regs.X8 = c.regs.X8 ∧ c'.regs.X10 = c.regs.X10 ∧ c'.regs.X11 = c.regs.X11 ∧
          c'.regs.X15 = c.regs.X15 := by
    intro c im hld ht hp hpc' hIn hOut
    rcases c with ⟨pcC, ⟨y1, y2, y3, y4, cin, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, gm',
      em', tr', pw'⟩
    dsimp only at ht hp hpc' hIn hOut ⊢; subst tr'; subst pw'; subst pcC
    have hB := coreIoExec_of_slBlock4 2 8 0x20 c2DblS0Ops
      ⟨0x20#32, ⟨y1, y2, y3, y4, cin, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, gm', em',
        false, none⟩
      im [] c2DblAddSub_dec.2.2.1 hld rfl rfl rfl (by
        dsimp only [SLBlock4Pre, c2DblS0Ops, Mini4Pre, execMini4, getSReg, setSReg, BioRegs.get,
          BioRegs.set]
        simp only [h0_64, BitVec.add_zero]
        exact ⟨hIn, trivial, trivial, trivial, trivial, hOut, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c2DblS0Ops, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at hB
    rcases hB with ⟨he, hld', _, _, _⟩
    simp only [h0_64, BitVec.add_zero, BitVec.zero_add,
      show (31 : Int64).toBitVec.toNat = 31 from rfl,
      show (1 : Int64).toBitVec.toNat = 1 from rfl,
      show (0x20#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 + 2#32 =
        0x32#32 from by decide] at he hld'
    exact ⟨_, he, hld', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hS1 : ∀ (c : BioCoreState) (im : Imem) (hld : coreImemLoaded 2 im) (ht : c.trapped = false)
      (hp : c.pendingWb = none) (hpc' : c.pc = 0x32#32)
      (hIn : isLocalWordAddr (c.regs.X11 + 4#32)) (hOut : isCoreStackAddr 2 (c.regs.X10 + 4#32)),
      let a := im.readWord ((c.regs.X11 + 4#32).extractLsb' 2 10)
      let st := pfDblStep a c.regs.X5
      let im' := im.writeWord ((c.regs.X10 + 4#32).extractLsb' 2 10) st.1
      ∃ c' : BioCoreState,
        CoreIoExec 2 (purePcs ([0x32, 0x34, 0x38, 0x3a, 0x3c, 0x40, 0x42].map (BitVec.ofNat 32)))
          (fun s m => s = c ∧ m = im) (fun s m => s = c' ∧ m = im') ∧
        coreImemLoaded 2 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = 0x44#32 ∧
        c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = c.regs.X2 ∧ c'.regs.X5 = st.2 ∧
        c'.regs.X8 = c.regs.X8 ∧ c'.regs.X10 = c.regs.X10 ∧ c'.regs.X11 = c.regs.X11 ∧
          c'.regs.X15 = c.regs.X15 := by
    intro c im hld ht hp hpc' hIn hOut
    rcases c with ⟨pcC, ⟨y1, y2, y3, y4, cin, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, gm',
      em', tr', pw'⟩
    dsimp only at ht hp hpc' hIn hOut ⊢; subst tr'; subst pw'; subst pcC
    have hB := coreIoExec_of_slBlock4 2 7 0x32 c2DblS1Ops
      ⟨0x32#32, ⟨y1, y2, y3, y4, cin, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, gm', em',
        false, none⟩
      im [] c2DblAddSub_dec.2.2.2.1 hld rfl rfl rfl (by
        dsimp only [SLBlock4Pre, c2DblS1Ops, Mini4Pre, execMini4, getSReg, setSReg, BioRegs.get,
          BioRegs.set]
        rw [h4_64]; exact ⟨hIn, trivial, trivial, trivial, trivial, hOut, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c2DblS1Ops, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at hB
    rcases hB with ⟨he, hld', _, _, _⟩
    simp only [h4_64, show (31 : Int64).toBitVec.toNat = 31 from rfl,
      show (1 : Int64).toBitVec.toNat = 1 from rfl,
      show (0x32#32 : BitVec 32) + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 =
        0x44#32 from by decide] at he hld'
    exact ⟨_, he, hld', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hTail : ∀ (c : BioCoreState) (im : Imem) (cnt : Nat) (h1 : 1 ≤ cnt) (h4 : cnt ≤ 4),
      coreImemLoaded 2 im → c.trapped = false → c.pendingWb = none → c.pc = 0x44#32 →
      c.regs.X8 = BitVec.ofNat 32 cnt →
      ∃ c' : BioCoreState,
        CoreIoExec 2 (purePcs ([0x44, 0x46, 0x48, 0x4a].map (BitVec.ofNat 32)))
          (fun s m => s = c ∧ m = im) (fun s m => s = c' ∧ m = im) ∧
        c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = (if cnt - 1 ≠ 0 then 0x20#32 else 0x4c#32) ∧
        c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = c.regs.X2 ∧ c'.regs.X5 = c.regs.X5 ∧
        c'.regs.X8 = BitVec.ofNat 32 (cnt - 1) ∧ c'.regs.X10 = c.regs.X10 + 8#32 ∧
        c'.regs.X11 = c.regs.X11 + 8#32 ∧ c'.regs.X15 = c.regs.X15 := by
    intro c im cnt h1 h4 hld ht hp hpc' hcnt
    have hT := coreIoExec_of_slBlock4 2 3 0x44 c2DblTailOps c im [] c2DblAddSub_dec.2.2.2.2.1
      hld ht hp hpc' (by dsimp only [SLBlock4Pre, c2DblTailOps, Mini4Pre, execMini4]; trivial)
    dsimp only [evalSLBlock4, c2DblTailOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at hT
    rcases hT with ⟨heT, _, _, _, _⟩
    have hcnt' : c.regs.X8 + 0xffffffff#32 = BitVec.ofNat 32 (cnt - 1) := by
      rw [hcnt]; exact bv32_ofNat_sub1 cnt h1 (by omega)
    simp only [hpc', h8_64, hm1_64, hcnt',
      show (0x44#32 : BitVec 32) + 2#32 + 2#32 + 2#32 = 0x4a#32 from by decide] at heT
    let c1 : BioCoreState := { c with pc := 0x4a#32, regs := { c.regs with
      X8 := BitVec.ofNat 32 (cnt - 1), X10 := c.regs.X10 + 8#32, X11 := c.regs.X11 + 8#32 } }
    have hBr := coreIoExec_branch4_tgt 2 0x4a 1 .x8 .x0 (-42) 2 0x20#32 0x4c#32 c1 im
      c2DblAddSub_dec.2.2.2.2.2.1 (by decide) (by decide) hld ht hp rfl
    have hcond : (BitVec.ofNat 32 (cnt - 1) != 0#32) = decide (cnt - 1 ≠ 0) := by
      have hcc : cnt = 1 ∨ cnt = 2 ∨ cnt = 3 ∨ cnt = 4 := by omega
      rcases hcc with rfl | rfl | rfl | rfl <;> decide
    have hpcE : (if (getSReg c1 .x8 != getSReg c1 .x0) = true then 0x20#32 else 0x4c#32) =
        (if cnt - 1 ≠ 0 then 0x20#32 else 0x4c#32) := by
      dsimp only [getSReg, BioRegs.get, c1]; simp only [hcond]
      by_cases hz : cnt - 1 ≠ 0 <;> simp [hz]
    exact ⟨_, heT.trans hBr, ht, hp, hpcE, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hAddC : ∀ (p : BitVec 32) (k : Nat), p + 0xfffffffc#32 + BitVec.ofNat 32 (k + 4) =
    p + BitVec.ofNat 32 k :=
    fun p k => by rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
      [BitVec.toNat_add]; omega
  have hNe : ∀ k j, j < k → k < 8 → ((src0 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 ==
      (out0 + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) = false :=
    fun k j hj hk => idx_ne_prev hOHi hOAl hXHi hXAl hAlias hj hk
  rcases hst0 : pfDblStep x0 cin0 with ⟨r0, k1⟩
  rcases hst1 : pfDblStep x1 k1 with ⟨r1, k2⟩
  rcases hst2 : pfDblStep x2 k2 with ⟨r2, k3⟩
  rcases hst3 : pfDblStep x3 k3 with ⟨r3, k4⟩
  rcases hst4 : pfDblStep x4 k4 with ⟨r4', k5⟩
  rcases hst5 : pfDblStep x5 k5 with ⟨r5', k6⟩
  rcases hst6 : pfDblStep x6 k6 with ⟨r6', k7⟩
  -- Limb 0 + Tail 0
  have ⟨c0', he0, hld1, hnt1, hnp1, hpc1, h1x1, h1x2, h1x5, h1x8, h1x10, h1x11, h1x15⟩ :=
    hS1 { cI with pc := 0x32#32 } im0 hload rfl rfl rfl
      (by dsimp only [cI]; rw [hAddC src0 0]; exact isLocalWordAddr_add (by omega) hXAl (by decide))
      (by
        dsimp only [cI]; rw [hAddC out0 0]; exact isCoreStackAddr_add hOLo (by omega) hOAl (by
          decide))
  simp only [cI, hAddC src0 0, hAddC out0 0, hrX0, hst0] at he0 hld1 h1x5 h1x10 h1x11
  have ⟨cT0, heT0, hntT0, hnpT0, hpcT0, ht0x1, ht0x2, ht0x5, ht0x8, ht0x10, ht0x11, ht0x15⟩ :=
    hTail c0' _ 4 (by omega) (by omega) hld1 hnt1 hnp1 hpc1 h1x8
  -- Pair 1 (limbs 1, 2) + Tail 1
  have hp1O : cT0.regs.X10 = out0 + 4#32 := by
    rw [ht0x10, h1x10, BitVec.add_assoc]; exact congrArg (out0 + ·) (by decide)
  have hp1S : cT0.regs.X11 = src0 + 4#32 := by
    rw [ht0x11, h1x11, BitVec.add_assoc]; exact congrArg (src0 + ·) (by decide)
  have ⟨c1', he1, hld2, hnt2, hnp2, hpc2, h2x1, h2x2, h2x5, h2x8, h2x10, h2x11, h2x15⟩ :=
    hS0 cT0 _ hld1 hntT0 hnpT0 (by simpa using hpcT0)
      (by rw [hp1S]; exact isLocalWordAddr_add (by omega) hXAl (by decide))
      (by rw [hp1O]; exact isCoreStackAddr_add hOLo (by omega) hOAl (by decide))
  have hr1 : (im0.writeWord ((out0 + 0#32).extractLsb' 2 10) r0).readWord ((src0 +
    4#32).extractLsb' 2 10) = x1 := by
    simp only [readWord_writeWord_ite, hNe 1 0 (by decide) (by decide), Bool.false_eq_true,
      ↓reduceIte]
    exact hrX1
  simp only [hp1O, hp1S, ht0x5, h1x5, hr1, hst1] at he1 hld2 h2x5 h2x10 h2x11
  have ⟨c2', he2, hld3, hnt3, hnp3, hpc3, h3x1, h3x2, h3x5, h3x8, h3x10, h3x11, h3x15⟩ :=
    hS1 c1' _ hld2 hnt2 hnp2 hpc2
      (by
        rw [h2x11, show src0 + 4#32 + 4#32 = src0 + 8#32 from by rw [BitVec.add_assoc]; rfl]
        exact isLocalWordAddr_add (by omega) hXAl (by decide))
      (by
        rw [h2x10, show out0 + 4#32 + 4#32 = out0 + 8#32 from by rw [BitVec.add_assoc]; rfl]
        exact isCoreStackAddr_add hOLo (by omega) hOAl (by decide))
  have hr2 : ((im0.writeWord ((out0 + 0#32).extractLsb' 2 10) r0).writeWord ((out0 +
    4#32).extractLsb' 2 10) r1).readWord
      ((src0 + 8#32).extractLsb' 2 10) = x2 := by
    simp only [readWord_writeWord_ite, hNe 2 1 (by decide) (by decide), hNe 2 0 (by decide) (by
      decide),
      Bool.false_eq_true, ↓reduceIte]; exact hrX2
  simp only [h2x10, h2x11, show src0 + 4#32 + 4#32 = src0 + 8#32 from by rw [BitVec.add_assoc]; rfl,
    show out0 + 4#32 + 4#32 =
      out0 + 8#32 from by rw [BitVec.add_assoc]; rfl, h2x5, hr2, hst2] at he2 hld3 h3x5 h3x10 h3x11
  have ⟨cT1, heT1, hntT1, hnpT1, hpcT1, ht1x1, ht1x2, ht1x5, ht1x8, ht1x10, ht1x11, ht1x15⟩ :=
    hTail c2' _ 3 (by omega) (by omega) hld3 hnt3 hnp3 hpc3 (h3x8.trans (h2x8.trans ht0x8))
  -- Pair 2 (limbs 3, 4) + Tail 2
  have hp2O : cT1.regs.X10 = out0 + 12#32 := by rw [ht1x10, h3x10, BitVec.add_assoc]; rfl
  have hp2S : cT1.regs.X11 = src0 + 12#32 := by rw [ht1x11, h3x11, BitVec.add_assoc]; rfl
  have ⟨c3', he3, hld4, hnt4, hnp4, hpc4, h4x1, h4x2, h4x5, h4x8, h4x10, h4x11, h4x15⟩ :=
    hS0 cT1 _ hld3 hntT1 hnpT1 (by simpa using hpcT1)
      (by rw [hp2S]; exact isLocalWordAddr_add (by omega) hXAl (by decide))
      (by rw [hp2O]; exact isCoreStackAddr_add hOLo (by omega) hOAl (by decide))
  have hr3 : (((im0.writeWord ((out0 + 0#32).extractLsb' 2 10) r0).writeWord ((out0 +
    4#32).extractLsb' 2 10) r1).writeWord
      ((out0 + 8#32).extractLsb' 2 10) r2).readWord ((src0 + 12#32).extractLsb' 2 10) = x3 := by
    simp only [readWord_writeWord_ite, hNe 3 2 (by decide) (by decide), hNe 3 1 (by decide) (by
      decide),
      hNe 3 0 (by decide) (by decide), Bool.false_eq_true, ↓reduceIte]; exact hrX3
  simp only [hp2O, hp2S, ht1x5, h3x5, hr3, hst3] at he3 hld4 h4x5 h4x10 h4x11
  have ⟨c4', he4, hld5, hnt5, hnp5, hpc5, h5x1, h5x2, h5x5, h5x8, h5x10, h5x11, h5x15⟩ :=
    hS1 c3' _ hld4 hnt4 hnp4 hpc4
      (by
        rw [h4x11, show src0 + 12#32 + 4#32 = src0 + 16#32 from by rw [BitVec.add_assoc]; rfl]
        exact isLocalWordAddr_add (by omega) hXAl (by decide))
      (by
        rw [h4x10, show out0 + 12#32 + 4#32 = out0 + 16#32 from by rw [BitVec.add_assoc]; rfl]
        exact isCoreStackAddr_add hOLo (by omega) hOAl (by decide))
  have hr4 : ((((im0.writeWord ((out0 + 0#32).extractLsb' 2 10) r0).writeWord ((out0 +
    4#32).extractLsb' 2 10) r1).writeWord
      ((out0 + 8#32).extractLsb' 2 10) r2).writeWord ((out0 + 12#32).extractLsb' 2 10) r3).readWord
      ((src0 + 16#32).extractLsb' 2 10) = x4 := by
    simp only [readWord_writeWord_ite, hNe 4 3 (by decide) (by decide), hNe 4 2 (by decide) (by
      decide),
      hNe 4 1 (by decide) (by decide), hNe 4 0 (by decide)
        (by decide), Bool.false_eq_true, ↓reduceIte]
    exact hrX4
  simp only [h4x10, h4x11,
    show src0 + 12#32 + 4#32 = src0 + 16#32 from by rw [BitVec.add_assoc]; rfl,
    show out0 + 12#32 + 4#32 =
      out0 + 16#32 from by rw [BitVec.add_assoc]; rfl, h4x5, hr4, hst4] at he4 hld5 h5x5 h5x10 h5x11
  have ⟨cT2, heT2, hntT2, hnpT2, hpcT2, ht2x1, ht2x2, ht2x5, ht2x8, ht2x10, ht2x11, ht2x15⟩ :=
    hTail c4' _ 2 (by omega) (by omega) hld5 hnt5 hnp5 hpc5 (h5x8.trans (h4x8.trans ht1x8))
  -- Pair 3 (limbs 5, 6) + Tail 3
  have hp3O : cT2.regs.X10 = out0 + 20#32 := by rw [ht2x10, h5x10, BitVec.add_assoc]; rfl
  have hp3S : cT2.regs.X11 = src0 + 20#32 := by rw [ht2x11, h5x11, BitVec.add_assoc]; rfl
  have ⟨c5', he5, hld6, hnt6, hnp6, hpc6, h6x1, h6x2, h6x5, h6x8, h6x10, h6x11, h6x15⟩ :=
    hS0 cT2 _ hld5 hntT2 hnpT2 (by simpa using hpcT2)
      (by rw [hp3S]; exact isLocalWordAddr_add (by omega) hXAl (by decide))
      (by rw [hp3O]; exact isCoreStackAddr_add hOLo (by omega) hOAl (by decide))
  have hr5 : (((((im0.writeWord ((out0 + 0#32).extractLsb' 2 10) r0).writeWord ((out0 +
    4#32).extractLsb' 2 10) r1).writeWord
      ((out0 + 8#32).extractLsb' 2 10) r2).writeWord ((out0 + 12#32).extractLsb' 2 10) r3).writeWord
      ((out0 + 16#32).extractLsb' 2 10) r4').readWord ((src0 + 20#32).extractLsb' 2 10) = x5 := by
    simp only [readWord_writeWord_ite, hNe 5 4 (by decide) (by decide), hNe 5 3 (by decide) (by
      decide),
      hNe 5 2 (by decide) (by decide), hNe 5 1 (by decide) (by decide), hNe 5 0 (by decide) (by
        decide),
      Bool.false_eq_true, ↓reduceIte]; exact hrX5
  simp only [hp3O, hp3S, ht2x5, h5x5, hr5, hst5] at he5 hld6 h6x5 h6x10 h6x11
  have ⟨c6', he6, hld7, hnt7, hnp7, hpc7, h7x1, h7x2, h7x5, h7x8, h7x10, _, h7x15⟩ :=
    hS1 c5' _ hld6 hnt6 hnp6 hpc6
      (by
        rw [h6x11, show src0 + 20#32 + 4#32 = src0 + 24#32 from by rw [BitVec.add_assoc]; rfl]
        exact isLocalWordAddr_add (by omega) hXAl (by decide))
      (by
        rw [h6x10, show out0 + 20#32 + 4#32 = out0 + 24#32 from by rw [BitVec.add_assoc]; rfl]
        exact isCoreStackAddr_add hOLo (by omega) hOAl (by decide))
  have hr6 : ((((((im0.writeWord ((out0 + 0#32).extractLsb' 2 10) r0).writeWord ((out0 +
    4#32).extractLsb' 2 10) r1).writeWord
      ((out0 + 8#32).extractLsb' 2 10) r2).writeWord ((out0 + 12#32).extractLsb' 2 10) r3).writeWord
      ((out0 + 16#32).extractLsb' 2 10) r4').writeWord ((out0 + 20#32).extractLsb' 2 10)
        r5').readWord
      ((src0 + 24#32).extractLsb' 2 10) = x6 := by
    simp only [readWord_writeWord_ite, hNe 6 5 (by decide) (by decide), hNe 6 4 (by decide) (by
      decide),
      hNe 6 3 (by decide) (by decide), hNe 6 2 (by decide) (by decide), hNe 6 1 (by decide) (by
        decide),
      hNe 6 0 (by decide) (by decide), Bool.false_eq_true, ↓reduceIte]; exact hrX6
  simp only [h6x10, h6x11,
    show src0 + 20#32 + 4#32 = src0 + 24#32 from by rw [BitVec.add_assoc]; rfl,
    show out0 + 20#32 + 4#32 =
      out0 + 24#32 from by rw [BitVec.add_assoc]; rfl, h6x5, hr6, hst6] at he6 hld7 h7x5 h7x10
  have ⟨cT3, heT3, hntT3, hnpT3, hpcT3, ht3x1, ht3x2, ht3x5, _, ht3x10, _, ht3x15⟩ :=
    hTail c6' _ 1 (by omega) (by omega) hld7 hnt7 hnp7 hpc7 (h7x8.trans (h6x8.trans ht2x8))
  -- End (0x4c..0x50) + ret (0x52)
  have hp4 : cT3.regs.X10 = out0 + 28#32 := by rw [ht3x10, h7x10, BitVec.add_assoc]; rfl
  have hx15eq : cT3.regs.X15 = hi7 := by
    rw [ht3x15, h7x15, h6x15, ht2x15, h5x15, h4x15, ht1x15, h3x15, h2x15, ht0x15, h1x15]
  have hx5eq : cT3.regs.X5 = k7 := by rw [ht3x5, h7x5]
  have hx1eq : cT3.regs.X1 = ra := by
    rw [ht3x1, h7x1, h6x1, ht2x1, h5x1, h4x1, ht1x1, h3x1, h2x1, ht0x1, h1x1]
  have hx2eq : cT3.regs.X2 = sp := by
    rw [ht3x2, h7x2, h6x2, ht2x2, h5x2, h4x2, ht1x2, h3x2, h2x2, ht0x2, h1x2]
  have hEnd := coreIoExec_of_slBlock4 2 3 0x4c c2DblEndOps cT3 _ [] c2DblAddSub_dec.2.2.2.2.2.2.1
    hld7 hntT3 hnpT3 (by simpa using hpcT3) (by
      dsimp only [SLBlock4Pre, c2DblEndOps, Mini4Pre, execMini4, getSReg, setSReg, BioRegs.get,
        BioRegs.set]
      rw [h0_64, BitVec.add_zero, hp4]
      exact ⟨trivial, isCoreStackAddr_add hOLo (by omega) hOAl (by decide), trivial, trivial⟩)
  dsimp only [evalSLBlock4, c2DblEndOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hEnd
  rcases hEnd with ⟨heE, hld8, _, _, _⟩
  have h28m28 : cT3.regs.X10 + 0xffffffe4#32 = out0 := by
    rw [hp4, BitVec.add_assoc, show (28#32 : BitVec 32) + 0xffffffe4#32 = 0#32 from by decide,
      BitVec.add_zero]
  have hsum7 : cT3.regs.X15 + cT3.regs.X5 = hi7 + k7 := by rw [hx15eq, hx5eq]
  have haddr7 : cT3.regs.X10 + 0#32 = out0 + 28#32 := by rw [BitVec.add_zero, hp4]
  simp only [h0_64, hm28_64, h28m28, hsum7, haddr7, show cT3.pc = 0x4c#32 by simpa using hpcT3,
    show (0x4c#32 : BitVec 32) + 2#32 + 2#32 + 2#32 = 0x52#32 from by decide] at heE hld8
  let imFin := writeWords8 im0 out0 r0 r1 r2 r3 r4' r5' r6' (hi7 + k7)
  let cPre : BioCoreState := { cT3 with pc := 0x52#32, regs :=
    { cT3.regs with X10 := out0, X15 := hi7 + k7 } }
  have hRet :=
    coreIoExec_jalr4 2 0x52 .x1 cPre imFin c2DblAddSub_dec.2.2.2.2.2.2.2.1 hld8 hntT3 hnpT3 rfl
  let cF : BioCoreState := { cPre with pc := cT3.regs.X1 &&& ~~~1#32 }
  have hFull : CoreIoExec 2 c2FeDblTr
      (fun c im => c = ⟨0x08#32,
        ⟨ra, sp, r3', r4, r5, r6, r7, r8, r9, out0, src0, r12, r13, r14, r15⟩,
        gm, em, false, none⟩ ∧ im = im0) (fun c im => c = cF ∧ im = imFin) :=
    ((((((((((((heI.trans hJ).trans he0).trans heT0).trans he1).trans he2).trans heT1).trans
      he3).trans he4).trans heT2).trans he5).trans he6).trans heT3).trans (heE.trans hRet)
  have hPfEq : [r0, r1, r2, r3, r4', r5', r6', hi7 + k7] = pfDbl8 [x0, x1, x2, x3, x4, x5, x6,
    x7] := by
    unfold pfDbl8; dsimp only [cin0, hi7] at hst0 ⊢
    rw [hst0, hst1, hst2, hst3, hst4, hst5, hst6]
  have ⟨hR8, hAg8⟩ := readWords_write8 im0 out0 hOHi hOAl r0 r1 r2 r3 r4' r5' r6' (hi7 + k7)
  exact ⟨cF, imFin, hFull, hPfEq ▸ hR8, hAg8, hld8, hntT3, hnpT3,
    by change cT3.regs.X1 &&& ~~~1#32 = _; rw [hx1eq], hx1eq, hx2eq, rfl⟩

/-- **Core 2 `fe_add` (`0x0054 -> ret`):** writes `pfAdd8 xs ys` to `a0[0..7]` from `a1[0..7]` and
`a2[0..7]`, supporting `a0 ∈ {a1, a2}` or disjoint. Preserves `a0, sp, ra`. -/
theorem c2_fe_add_exec (c0 : BioCoreState) (im0 : Imem) (xs ys : List (BitVec 32))
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0054#32)
    (hOLo : coreStackBase 2 ≤ c0.regs.X10.toNat) (hOHi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (hOAl : c0.regs.X10.toNat % 4 = 0)
    (hXHi : c0.regs.X11.toNat + 32 ≤ 0x1000) (hXAl : c0.regs.X11.toNat % 4 = 0)
    (hYHi : c0.regs.X12.toNat + 32 ≤ 0x1000) (hYAl : c0.regs.X12.toNat % 4 = 0)
    (hAlX : c0.regs.X10 = c0.regs.X11 ∨
      c0.regs.X10.toNat + 32 ≤ c0.regs.X11.toNat ∨ c0.regs.X11.toNat + 32 ≤ c0.regs.X10.toNat)
    (hAlY : c0.regs.X10 = c0.regs.X12 ∨
      c0.regs.X10.toNat + 32 ≤ c0.regs.X12.toNat ∨ c0.regs.X12.toNat + 32 ≤ c0.regs.X10.toNat)
    (hX : readWords im0 c0.regs.X11 8 = xs) (hY : readWords im0 c0.regs.X12 8 = ys) :
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec 2 c2FeAddTr (fun c im => c = c0 ∧ im = im0) (fun c im => c = cF ∧ im = imF) ∧
      readWords imF c0.regs.X10 8 = pfAdd8 xs ys ∧
      imemAgreeOutside im0 imF (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) ∧
      coreImemLoaded 2 imF ∧ cF.trapped = false ∧ cF.pendingWb = none ∧
      cF.pc = c0.regs.X1 &&& ~~~1#32 ∧ cF.regs.X1 = c0.regs.X1 ∧ cF.regs.X2 = c0.regs.X2 ∧
      cF.regs.X10 = c0.regs.X10 := by
  have hxl : xs.length = 8 := by rw [← hX, readWords_length]
  have hyl : ys.length = 8 := by rw [← hY, readWords_length]
  rcases xs with _ | ⟨x0,
    _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hxl
  rcases ys with _ | ⟨y0,
    _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | ⟨y6, _ | ⟨y7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hyl
  rcases c0 with ⟨pc', ⟨ra, sp, r3', r4, r5, r6, r7, r8, r9, out0, src1, src2, r13, r14, r15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hOLo hOHi hOAl hXHi hXAl hYHi hYAl hAlX hAlY hX hY ⊢
  subst tr; subst pw; subst pc'
  have hrX : ∀ k (hk : k < 8), im0.readWord ((src1 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
      [x0, x1, x2, x3, x4, x5, x6, x7][k]'(by simp; omega) :=
    fun k hk => readWord_of_readWords hX hXHi hXAl k hk
  have hrY : ∀ k (hk : k < 8), im0.readWord ((src2 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
      [y0, y1, y2, y3, y4, y5, y6, y7][k]'(by simp; omega) :=
    fun k hk => readWord_of_readWords hY hYHi hYAl k hk
  have hNeX : ∀ k j, j < k → k < 8 → ((src1 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 ==
      (out0 + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) = false :=
    fun k j hj hk => idx_ne_prev hOHi hOAl hXHi hXAl hAlX hj hk
  have hNeY : ∀ k j, j < k → k < 8 → ((src2 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 ==
      (out0 + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) = false :=
    fun k j hj hk => idx_ne_prev hOHi hOAl hYHi hYAl hAlY hj hk
  have h28_64 : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
  have hInit := coreIoExec_of_slBlock4 2 11 0x54 c2AddInitOps
    ⟨0x54#32, ⟨ra, sp, r3', r4, r5, r6, r7, r8, r9, out0, src1, src2, r13, r14, r15⟩,
     gm, em, false, none⟩ im0 [] c2DblAddSub_dec.2.2.2.2.2.2.2.2.1 hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c2AddInitOps, Mini4Pre, execMini4, getSReg, setSReg, BioRegs.get,
        BioRegs.set]
      rw [h28_64]
      exact ⟨isLocalWordAddr_add (by omega) hXAl (by decide),
        isLocalWordAddr_add (by omega) hYAl (by decide),
        trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c2AddInitOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hInit
  rcases hInit with ⟨heI, _, _, _, _⟩
  simp only [h28_64, hrX 7 (by decide), hrY 7 (by decide), List.getElem_cons_zero,
    List.getElem_cons_succ, BitVec.zero_add,
    show (19 : Int64).toBitVec.setWidth 32 = 19#32 from by decide,
    show (31 : Int64).toBitVec.toNat = 31 from rfl, show (1 : Int64).toBitVec.toNat = 1 from rfl,
    show (0x54#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 +
      2#32 + 4#32 = 0x74#32 from by decide] at heI
  let cin0 := ((if (x7 + y7).ult y7 then 1#32 else 0#32) <<< 1 ||| (x7 + y7).ushiftRight 31) * 19#32
  let hi7 := ((x7 + y7) <<< 1).ushiftRight 1
  let cI : BioCoreState :=
    ⟨0x74#32, ⟨ra, sp, r3', r4, cin0, r6, r7, r8, 19#32, out0, src1, src2,
      (x7 + y7).ushiftRight 31, y7, hi7⟩, gm, em, false, none⟩
  -- Reusable step lemma for any k = 0..6 (pc = 0x74 + 20*k, ofs = 4*k)
  have hStep : ∀ (pc : Nat) (ofs : Int64) (hdec : decodeSLBlock4 2 pc 8 =
    some (c2AddStepOps pc ofs))
      (c : BioCoreState) (im : Imem) (hld : coreImemLoaded 2 im) (ht : c.trapped = false)
      (hp : c.pendingWb = none) (hpc' : c.pc = BitVec.ofNat 32 pc)
      (hIn1 : isLocalWordAddr (c.regs.X11 + ofs.toBitVec.setWidth 32))
      (hIn2 : isLocalWordAddr (c.regs.X12 + ofs.toBitVec.setWidth 32))
      (hOut : isCoreStackAddr 2 (c.regs.X10 + ofs.toBitVec.setWidth 32)),
      let x := im.readWord ((c.regs.X11 + ofs.toBitVec.setWidth 32).extractLsb' 2 10)
      let y := im.readWord ((c.regs.X12 + ofs.toBitVec.setWidth 32).extractLsb' 2 10)
      let st := pfAddStepA x y c.regs.X5
      let im' := im.writeWord ((c.regs.X10 + ofs.toBitVec.setWidth 32).extractLsb' 2 10) st.1
      ∃ c' : BioCoreState,
        CoreIoExec 2 (purePcs ([0, 2, 4, 6, 8, 12, 16, 18].map fun d => BitVec.ofNat 32 (pc + d)))
          (fun s m => s = c ∧ m = im) (fun s m => s = c' ∧ m = im') ∧
        coreImemLoaded 2 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (pc + 20) ∧ c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = c.regs.X2 ∧
        c'.regs.X5 = st.2 ∧ c'.regs.X10 = c.regs.X10 ∧ c'.regs.X11 = c.regs.X11 ∧
        c'.regs.X12 = c.regs.X12 ∧ c'.regs.X15 = c.regs.X15 := by
    intro pc ofs hdec c im hld ht hp hpc' hIn1 hIn2 hOut
    rcases c with ⟨pcC, ⟨z1, z2, z3, z4, cin, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15⟩, gm',
      em', tr', pw'⟩
    dsimp only at ht hp hpc' hIn1 hIn2 hOut ⊢; subst tr'; subst pw'; subst pcC
    have hB := coreIoExec_of_slBlock4 2 8 pc (c2AddStepOps pc ofs)
      ⟨BitVec.ofNat 32 pc, ⟨z1, z2, z3, z4, cin, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15⟩, gm',
        em', false, none⟩
      im [] hdec hld rfl rfl rfl (by
        dsimp only [SLBlock4Pre, c2AddStepOps, Mini4Pre, execMini4, getSReg, setSReg, BioRegs.get,
          BioRegs.set]
        exact ⟨hIn1, hIn2, trivial, trivial, trivial, trivial, hOut, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c2AddStepOps, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at hB
    rcases hB with ⟨he, hld', _, _, _⟩
    let x := im.readWord ((z11 + ofs.toBitVec.setWidth 32).extractLsb' 2 10)
    let y := im.readWord ((z12 + ofs.toBitVec.setWidth 32).extractLsb' 2 10)
    have hst := (pfAddStep_c2_eq x y cin).1
    have h1 : x + (y + cin) = (pfAddStepA x y cin).1 := congrArg Prod.fst hst
    have h2 : (if (y + cin).ult cin then (1#32 : BitVec 32) else 0#32) +
        (if (x + (y + cin)).ult (y + cin) then 1#32 else 0#32) = (pfAddStepA x y cin).2 :=
      congrArg Prod.snd hst
    have hpc20 : BitVec.ofNat 32 pc + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 =
        BitVec.ofNat 32 (pc + 20) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    rw [h2, h1, hpc20] at he; rw [h1] at hld'
    exact ⟨_, he, hld', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h0_64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h4_64 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have h8_64 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  have h12_64 : (12 : Int64).toBitVec.setWidth 32 = 12#32 := by decide
  have h16_64 : (16 : Int64).toBitVec.setWidth 32 = 16#32 := by decide
  have h20_64 : (20 : Int64).toBitVec.setWidth 32 = 20#32 := by decide
  have h24_64 : (24 : Int64).toBitVec.setWidth 32 = 24#32 := by decide
  rcases hst0 : pfAddStepA x0 y0 cin0 with ⟨r0, k1⟩
  rcases hst1 : pfAddStepA x1 y1 k1 with ⟨r1, k2⟩
  rcases hst2 : pfAddStepA x2 y2 k2 with ⟨r2, k3⟩
  rcases hst3 : pfAddStepA x3 y3 k3 with ⟨r3, k4⟩
  rcases hst4 : pfAddStepA x4 y4 k4 with ⟨r4', k5⟩
  rcases hst5 : pfAddStepA x5 y5 k5 with ⟨r5', k6⟩
  rcases hst6 : pfAddStepA x6 y6 k6 with ⟨r6', k7⟩
  have ⟨c1, he0, hld1, hnt1, hnp1, hpc1, h1x1, h1x2, h1x5, h1x10, h1x11, h1x12, h1x15⟩ :=
    hStep 0x74 0 c2DblAddSub_dec.2.2.2.2.2.2.2.2.2.1 cI im0 hload rfl rfl rfl
      (by dsimp only [cI]; rw [h0_64]; exact isLocalWordAddr_add (by omega) hXAl (by decide))
      (by dsimp only [cI]; rw [h0_64]; exact isLocalWordAddr_add (by omega) hYAl (by decide))
      (by dsimp only [cI]; rw [h0_64]; exact isCoreStackAddr_add hOLo (by omega) hOAl (by decide))
  simp only [cI, h0_64, hrX 0 (by decide), hrY 0 (by decide), List.getElem_cons_zero,
    hst0] at he0 hld1 h1x5 h1x10 h1x11 h1x12
  have ⟨c2, he1, hld2, hnt2, hnp2, hpc2, h2x1, h2x2, h2x5, h2x10, h2x11, h2x12, h2x15⟩ :=
    hStep 0x88 4 c2DblAddSub_dec.2.2.2.2.2.2.2.2.2.2.1 c1 _ hld1 hnt1 hnp1 hpc1
      (by rw [h1x11, h4_64]; exact isLocalWordAddr_add (by omega) hXAl (by decide))
      (by rw [h1x12, h4_64]; exact isLocalWordAddr_add (by omega) hYAl (by decide))
      (by rw [h1x10, h4_64]; exact isCoreStackAddr_add hOLo (by omega) hOAl (by decide))
  simp only [h1x10, h1x11, h1x12, h1x5, h4_64, readWord_writeWord_ite,
    hNeX 1 0 (by decide) (by decide), hNeY 1 0 (by decide) (by decide),
    Bool.false_eq_true, ↓reduceIte, hrX 1 (by decide), hrY 1 (by decide),
    List.getElem_cons_zero, List.getElem_cons_succ, hst1] at he1 hld2 h2x5 h2x10 h2x11 h2x12
  have ⟨c3, he2, hld3, hnt3, hnp3, hpc3, h3x1, h3x2, h3x5, h3x10, h3x11, h3x12, h3x15⟩ :=
    hStep 0x9c 8 c2DblAddSub_dec.2.2.2.2.2.2.2.2.2.2.2.1 c2 _ hld2 hnt2 hnp2 hpc2
      (by rw [h2x11, h8_64]; exact isLocalWordAddr_add (by omega) hXAl (by decide))
      (by rw [h2x12, h8_64]; exact isLocalWordAddr_add (by omega) hYAl (by decide))
      (by rw [h2x10, h8_64]; exact isCoreStackAddr_add hOLo (by omega) hOAl (by decide))
  simp only [h2x10, h2x11, h2x12, h2x5, h8_64, readWord_writeWord_ite,
    hNeX 2 1 (by decide) (by decide), hNeX 2 0 (by decide) (by decide),
    hNeY 2 1 (by decide) (by decide), hNeY 2 0 (by decide) (by decide),
    Bool.false_eq_true, ↓reduceIte, hrX 2 (by decide), hrY 2 (by decide),
    List.getElem_cons_zero, List.getElem_cons_succ, hst2] at he2 hld3 h3x5 h3x10 h3x11 h3x12
  have ⟨c4, he3, hld4, hnt4, hnp4, hpc4, h4x1, h4x2, h4x5, h4x10, h4x11, h4x12, h4x15⟩ :=
    hStep 0xb0 12 c2DblAddSub_dec.2.2.2.2.2.2.2.2.2.2.2.2.1 c3 _ hld3 hnt3 hnp3 hpc3
      (by rw [h3x11, h12_64]; exact isLocalWordAddr_add (by omega) hXAl (by decide))
      (by rw [h3x12, h12_64]; exact isLocalWordAddr_add (by omega) hYAl (by decide))
      (by rw [h3x10, h12_64]; exact isCoreStackAddr_add hOLo (by omega) hOAl (by decide))
  simp only [h3x10, h3x11, h3x12, h3x5, h12_64, readWord_writeWord_ite,
    hNeX 3 2 (by decide) (by decide), hNeX 3 1 (by decide) (by decide), hNeX 3 0 (by decide) (by
      decide),
    hNeY 3 2 (by decide) (by decide), hNeY 3 1 (by decide) (by decide), hNeY 3 0 (by decide) (by
      decide),
    Bool.false_eq_true, ↓reduceIte, hrX 3 (by decide), hrY 3 (by decide),
    List.getElem_cons_zero, List.getElem_cons_succ, hst3] at he3 hld4 h4x5 h4x10 h4x11 h4x12
  have ⟨c5, he4, hld5, hnt5, hnp5, hpc5, h5x1, h5x2, h5x5, h5x10, h5x11, h5x12, h5x15⟩ :=
    hStep 0xc4 16 c2DblAddSub_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c4 _ hld4 hnt4 hnp4 hpc4
      (by rw [h4x11, h16_64]; exact isLocalWordAddr_add (by omega) hXAl (by decide))
      (by rw [h4x12, h16_64]; exact isLocalWordAddr_add (by omega) hYAl (by decide))
      (by rw [h4x10, h16_64]; exact isCoreStackAddr_add hOLo (by omega) hOAl (by decide))
  simp only [h4x10, h4x11, h4x12, h4x5, h16_64, readWord_writeWord_ite,
    hNeX 4 3 (by decide) (by decide), hNeX 4 2 (by decide) (by decide), hNeX 4 1 (by decide) (by
      decide), hNeX 4 0 (by decide) (by decide),
    hNeY 4 3 (by decide) (by decide), hNeY 4 2 (by decide) (by decide), hNeY 4 1 (by decide) (by
      decide), hNeY 4 0 (by decide) (by decide),
    Bool.false_eq_true, ↓reduceIte, hrX 4 (by decide), hrY 4 (by decide),
    List.getElem_cons_zero, List.getElem_cons_succ, hst4] at he4 hld5 h5x5 h5x10 h5x11 h5x12
  have ⟨c6, he5, hld6, hnt6, hnp6, hpc6, h6x1, h6x2, h6x5, h6x10, h6x11, h6x12, h6x15⟩ :=
    hStep 0xd8 20 c2DblAddSub_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c5 _ hld5 hnt5 hnp5 hpc5
      (by rw [h5x11, h20_64]; exact isLocalWordAddr_add (by omega) hXAl (by decide))
      (by rw [h5x12, h20_64]; exact isLocalWordAddr_add (by omega) hYAl (by decide))
      (by rw [h5x10, h20_64]; exact isCoreStackAddr_add hOLo (by omega) hOAl (by decide))
  simp only [h5x10, h5x11, h5x12, h5x5, h20_64, readWord_writeWord_ite,
    hNeX 5 4 (by decide) (by decide), hNeX 5 3 (by decide) (by decide), hNeX 5 2 (by decide) (by
      decide),
    hNeX 5 1 (by decide) (by decide), hNeX 5 0 (by decide) (by decide),
    hNeY 5 4 (by decide) (by decide), hNeY 5 3 (by decide) (by decide), hNeY 5 2 (by decide) (by
      decide),
    hNeY 5 1 (by decide) (by decide), hNeY 5 0 (by decide) (by decide),
    Bool.false_eq_true, ↓reduceIte, hrX 5 (by decide), hrY 5 (by decide),
    List.getElem_cons_zero, List.getElem_cons_succ, hst5] at he5 hld6 h6x5 h6x10 h6x11 h6x12
  have ⟨c7, he6, hld7, hnt7, hnp7, hpc7, h7x1, h7x2, h7x5, h7x10, _, _, h7x15⟩ :=
    hStep 0xec 24 c2DblAddSub_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c6 _ hld6 hnt6 hnp6 hpc6
      (by rw [h6x11, h24_64]; exact isLocalWordAddr_add (by omega) hXAl (by decide))
      (by rw [h6x12, h24_64]; exact isLocalWordAddr_add (by omega) hYAl (by decide))
      (by rw [h6x10, h24_64]; exact isCoreStackAddr_add hOLo (by omega) hOAl (by decide))
  simp only [h6x10, h6x11, h6x12, h6x5, h24_64, readWord_writeWord_ite,
    hNeX 6 5 (by decide) (by decide), hNeX 6 4 (by decide) (by decide), hNeX 6 3 (by decide) (by
      decide),
    hNeX 6 2 (by decide) (by decide), hNeX 6 1 (by decide) (by decide), hNeX 6 0 (by decide) (by
      decide),
    hNeY 6 5 (by decide) (by decide), hNeY 6 4 (by decide) (by decide), hNeY 6 3 (by decide) (by
      decide),
    hNeY 6 2 (by decide) (by decide), hNeY 6 1 (by decide) (by decide), hNeY 6 0 (by decide) (by
      decide),
    Bool.false_eq_true, ↓reduceIte, hrX 6 (by decide), hrY 6 (by decide),
    List.getElem_cons_zero, List.getElem_cons_succ, hst6] at he6 hld7 h7x5 h7x10
  -- End (0x100..0x104) + ret (0x106)
  have hx15eq : c7.regs.X15 = hi7 := by rw [h7x15, h6x15, h5x15, h4x15, h3x15, h2x15, h1x15]
  have hx1eq : c7.regs.X1 = ra := by rw [h7x1, h6x1, h5x1, h4x1, h3x1, h2x1, h1x1]
  have hx2eq : c7.regs.X2 = sp := by rw [h7x2, h6x2, h5x2, h4x2, h3x2, h2x2, h1x2]
  have hEnd := coreIoExec_of_slBlock4 2 3 0x100 c2AddEndOps c7 _ []
    c2DblAddSub_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld7 hnt7 hnp7 hpc7 (by
      dsimp only [SLBlock4Pre, c2AddEndOps, Mini4Pre, execMini4, getSReg, setSReg, BioRegs.get,
        BioRegs.set]
      rw [h28_64, h7x10]; exact ⟨trivial, isCoreStackAddr_add hOLo (by omega) hOAl (by decide),
        trivial, trivial⟩)
  dsimp only [evalSLBlock4, c2AddEndOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hEnd
  rcases hEnd with ⟨heE, hld8, _, _, _⟩
  have hsum7 : c7.regs.X15 + c7.regs.X5 = hi7 + k7 := by rw [hx15eq, h7x5]
  have haddr7 : c7.regs.X10 + 28#32 = out0 + 28#32 := by rw [h7x10]
  simp only [h28_64, hsum7, haddr7, hpc7,
    show BitVec.ofNat 32 (0xec + 20) + 2#32 + 2#32 + 2#32 = 0x106#32 from by decide] at heE hld8
  let imFin := writeWords8 im0 out0 r0 r1 r2 r3 r4' r5' r6' (hi7 + k7)
  let cPre : BioCoreState := { c7 with pc := 0x106#32, regs := { c7.regs with X15 := hi7 + k7 } }
  have hRet := coreIoExec_jalr4 2 0x106 .x1 cPre imFin
    c2DblAddSub_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld8 hnt7 hnp7 rfl
  let cF : BioCoreState := { cPre with pc := c7.regs.X1 &&& ~~~1#32 }
  have hFull : CoreIoExec 2 c2FeAddTr
      (fun c im => c = ⟨0x54#32,
        ⟨ra, sp, r3', r4, r5, r6, r7, r8, r9, out0, src1, src2, r13, r14, r15⟩,
        gm, em, false, none⟩ ∧ im = im0) (fun c im => c = cF ∧ im = imFin) :=
    (((((((heI.trans he0).trans he1).trans he2).trans he3).trans he4).trans he5).trans he6).trans
      (heE.trans hRet)
  have hPfEq : [r0, r1, r2, r3, r4', r5', r6', hi7 + k7] =
      pfAdd8 [x0, x1, x2, x3, x4, x5, x6, x7] [y0, y1, y2, y3, y4, y5, y6, y7] := by
    unfold pfAdd8; dsimp only [cin0, hi7] at hst0 ⊢
    rw [hst0, ← (pfAddStep_c2_eq _ _ _).2, hst1, hst2, ← (pfAddStep_c2_eq _ _ _).2, hst3,
      hst4, ← (pfAddStep_c2_eq _ _ _).2, hst5, hst6]
  have ⟨hR8, hAg8⟩ := readWords_write8 im0 out0 hOHi hOAl r0 r1 r2 r3 r4' r5' r6' (hi7 + k7)
  exact ⟨cF, imFin, hFull, hPfEq ▸ hR8, hAg8, hld8, hnt7, hnp7,
    by change c7.regs.X1 &&& ~~~1#32 = _; rw [hx1eq], hx1eq, hx2eq, h7x10⟩

/-- **Core 2 `fe_sub` (`0x0108 -> ret`):** writes `pfSub8 xs ys` to `a0[0..7]` from `a1[0..7]` and
`a2[0..7]`, supporting `a0 ∈ {a1, a2}` or disjoint. Preserves `a0, sp, ra`. -/
theorem c2_fe_sub_exec (c0 : BioCoreState) (im0 : Imem) (xs ys : List (BitVec 32))
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0108#32)
    (hOLo : coreStackBase 2 ≤ c0.regs.X10.toNat) (hOHi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (hOAl : c0.regs.X10.toNat % 4 = 0)
    (hXHi : c0.regs.X11.toNat + 32 ≤ 0x1000) (hXAl : c0.regs.X11.toNat % 4 = 0)
    (hYHi : c0.regs.X12.toNat + 32 ≤ 0x1000) (hYAl : c0.regs.X12.toNat % 4 = 0)
    (hAlX : c0.regs.X10 = c0.regs.X11 ∨
      c0.regs.X10.toNat + 32 ≤ c0.regs.X11.toNat ∨ c0.regs.X11.toNat + 32 ≤ c0.regs.X10.toNat)
    (hAlY : c0.regs.X10 = c0.regs.X12 ∨
      c0.regs.X10.toNat + 32 ≤ c0.regs.X12.toNat ∨ c0.regs.X12.toNat + 32 ≤ c0.regs.X10.toNat)
    (hX : readWords im0 c0.regs.X11 8 = xs) (hY : readWords im0 c0.regs.X12 8 = ys) :
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec 2 c2FeSubTr (fun c im => c = c0 ∧ im = im0) (fun c im => c = cF ∧ im = imF) ∧
      readWords imF c0.regs.X10 8 = pfSub8 xs ys ∧
      imemAgreeOutside im0 imF (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) ∧
      coreImemLoaded 2 imF ∧ cF.trapped = false ∧ cF.pendingWb = none ∧
      cF.pc = c0.regs.X1 &&& ~~~1#32 ∧ cF.regs.X1 = c0.regs.X1 ∧ cF.regs.X2 = c0.regs.X2 ∧
      cF.regs.X10 = c0.regs.X10 := by
  have hxl : xs.length = 8 := by rw [← hX, readWords_length]
  have hyl : ys.length = 8 := by rw [← hY, readWords_length]
  rcases xs with _ | ⟨x0,
    _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hxl
  rcases ys with _ | ⟨y0,
    _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | ⟨y6, _ | ⟨y7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hyl
  rcases c0 with ⟨pc', ⟨ra, sp, r3', r4, r5, r6, r7, r8, r9, out0, src1, src2, r13, r14, r15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hOLo hOHi hOAl hXHi hXAl hYHi hYAl hAlX hAlY hX hY ⊢
  subst tr; subst pw; subst pc'
  have hrX : ∀ k (hk : k < 8), im0.readWord ((src1 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
      [x0, x1, x2, x3, x4, x5, x6, x7][k]'(by simp; omega) :=
    fun k hk => readWord_of_readWords hX hXHi hXAl k hk
  have hrY : ∀ k (hk : k < 8), im0.readWord ((src2 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
      [y0, y1, y2, y3, y4, y5, y6, y7][k]'(by simp; omega) :=
    fun k hk => readWord_of_readWords hY hYHi hYAl k hk
  have hNeX : ∀ k j, j < k → k < 8 → ((src1 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 ==
      (out0 + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) = false :=
    fun k j hj hk => idx_ne_prev hOHi hOAl hXHi hXAl hAlX hj hk
  have hNeY : ∀ k j, j < k → k < 8 → ((src2 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 ==
      (out0 + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) = false :=
    fun k j hj hk => idx_ne_prev hOHi hOAl hYHi hYAl hAlY hj hk
  have h28_64 : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
  have hInit := coreIoExec_of_slBlock4 2 12 0x108 c2SubInitOps
    ⟨0x108#32, ⟨ra, sp, r3', r4, r5, r6, r7, r8, r9, out0, src1, src2, r13, r14, r15⟩,
     gm, em, false, none⟩ im0 [] c2DblAddSub_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c2SubInitOps, Mini4Pre, execMini4, getSReg, setSReg, BioRegs.get,
        BioRegs.set]
      rw [h28_64]
      exact ⟨isLocalWordAddr_add (by omega) hXAl (by decide),
        isLocalWordAddr_add (by omega) hYAl (by decide),
        trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
          trivial⟩)
  dsimp only [evalSLBlock4, c2SubInitOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hInit
  rcases hInit with ⟨heI, _, _, _, _⟩
  simp only [h28_64, hrX 7 (by decide), hrY 7 (by decide), List.getElem_cons_zero,
    List.getElem_cons_succ, BitVec.zero_add,
    show (19 : Int64).toBitVec.setWidth 32 = 19#32 from by decide,
    show (1 : Int64).toBitVec.setWidth 32 = 1#32 from by decide,
    show (31 : Int64).toBitVec.toNat = 31 from rfl, show (1 : Int64).toBitVec.toNat = 1 from rfl,
    show (524288 : Int64).toBitVec.setWidth 32 <<< 12 = 0x80000000#32 from by decide,
    show (0x108#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 +
      4#32 + 4#32 + 2#32 = 0x12a#32 from by decide] at heI
  let bor0 := ((if x7.ult y7 then 1#32 else 0#32) <<< 1 - (x7 - y7).ushiftRight 31 + 1#32) * 19#32
  let hi7 := 0x80000000#32 ||| (x7 - y7)
  let cI : BioCoreState :=
    ⟨0x12a#32, ⟨ra, sp, r3', r4, r5, r6, r7, bor0, 19#32, out0, src1, src2, x7 - y7, y7, hi7⟩,
     gm, em, false, none⟩
  have hStep : ∀ (pc : Nat) (ofs : Int64) (hdec : decodeSLBlock4 2 pc 8 =
    some (c2SubStepOps pc ofs))
      (c : BioCoreState) (im : Imem) (hld : coreImemLoaded 2 im) (ht : c.trapped = false)
      (hp : c.pendingWb = none) (hpc' : c.pc = BitVec.ofNat 32 pc)
      (hIn1 : isLocalWordAddr (c.regs.X11 + ofs.toBitVec.setWidth 32))
      (hIn2 : isLocalWordAddr (c.regs.X12 + ofs.toBitVec.setWidth 32))
      (hOut : isCoreStackAddr 2 (c.regs.X10 + ofs.toBitVec.setWidth 32)),
      let x := im.readWord ((c.regs.X11 + ofs.toBitVec.setWidth 32).extractLsb' 2 10)
      let y := im.readWord ((c.regs.X12 + ofs.toBitVec.setWidth 32).extractLsb' 2 10)
      let st := pfSubStep x y c.regs.X8
      let im' := im.writeWord ((c.regs.X10 + ofs.toBitVec.setWidth 32).extractLsb' 2 10) st.1
      ∃ c' : BioCoreState,
        CoreIoExec 2 (purePcs ([0, 2, 6, 8, 10, 14, 16, 18].map fun d => BitVec.ofNat 32 (pc + d)))
          (fun s m => s = c ∧ m = im) (fun s m => s = c' ∧ m = im') ∧
        coreImemLoaded 2 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = BitVec.ofNat 32 (pc + 20) ∧ c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = c.regs.X2 ∧
        c'.regs.X8 = st.2 ∧ c'.regs.X10 = c.regs.X10 ∧ c'.regs.X11 = c.regs.X11 ∧
        c'.regs.X12 = c.regs.X12 ∧ c'.regs.X15 = c.regs.X15 := by
    intro pc ofs hdec c im hld ht hp hpc' hIn1 hIn2 hOut
    rcases c with ⟨pcC, ⟨z1, z2, z3, z4, z5, z6, z7, bor, z9, z10, z11, z12, z13, z14, z15⟩, gm',
      em', tr', pw'⟩
    dsimp only at ht hp hpc' hIn1 hIn2 hOut ⊢; subst tr'; subst pw'; subst pcC
    have hB := coreIoExec_of_slBlock4 2 8 pc (c2SubStepOps pc ofs)
      ⟨BitVec.ofNat 32 pc, ⟨z1, z2, z3, z4, z5, z6, z7, bor, z9, z10, z11, z12, z13, z14, z15⟩, gm',
        em', false, none⟩
      im [] hdec hld rfl rfl rfl (by
        dsimp only [SLBlock4Pre, c2SubStepOps, Mini4Pre, execMini4, getSReg, setSReg, BioRegs.get,
          BioRegs.set]
        exact ⟨hIn1, trivial, trivial, hIn2, trivial, trivial, hOut, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c2SubStepOps, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at hB
    rcases hB with ⟨he, hld', _, _, _⟩
    have hpc20 : BitVec.ofNat 32 pc + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 =
        BitVec.ofNat 32 (pc + 20) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    rw [hpc20] at he
    exact ⟨_, he, hld', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h0_64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h4_64 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have h8_64 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  have h12_64 : (12 : Int64).toBitVec.setWidth 32 = 12#32 := by decide
  have h16_64 : (16 : Int64).toBitVec.setWidth 32 = 16#32 := by decide
  have h20_64 : (20 : Int64).toBitVec.setWidth 32 = 20#32 := by decide
  have h24_64 : (24 : Int64).toBitVec.setWidth 32 = 24#32 := by decide
  rcases hst0 : pfSubStep x0 y0 bor0 with ⟨r0, b1⟩
  rcases hst1 : pfSubStep x1 y1 b1 with ⟨r1, b2⟩
  rcases hst2 : pfSubStep x2 y2 b2 with ⟨r2, b3⟩
  rcases hst3 : pfSubStep x3 y3 b3 with ⟨r3, b4⟩
  rcases hst4 : pfSubStep x4 y4 b4 with ⟨r4', b5⟩
  rcases hst5 : pfSubStep x5 y5 b5 with ⟨r5', b6⟩
  rcases hst6 : pfSubStep x6 y6 b6 with ⟨r6', b7⟩
  have ⟨c1, he0, hld1, hnt1, hnp1, hpc1, h1x1, h1x2, h1x8, h1x10, h1x11, h1x12, h1x15⟩ :=
    hStep 0x12a 0 c2DblAddSub_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 cI im0 hload rfl rfl rfl
      (by dsimp only [cI]; rw [h0_64]; exact isLocalWordAddr_add (by omega) hXAl (by decide))
      (by dsimp only [cI]; rw [h0_64]; exact isLocalWordAddr_add (by omega) hYAl (by decide))
      (by dsimp only [cI]; rw [h0_64]; exact isCoreStackAddr_add hOLo (by omega) hOAl (by decide))
  simp only [cI, h0_64, hrX 0 (by decide), hrY 0 (by decide), List.getElem_cons_zero,
    hst0] at he0 hld1 h1x8 h1x10 h1x11 h1x12
  have ⟨c2, he1, hld2, hnt2, hnp2, hpc2, h2x1, h2x2, h2x8, h2x10, h2x11, h2x12, h2x15⟩ :=
    hStep 0x13e 4 c2DblAddSub_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c1 _ hld1 hnt1 hnp1 hpc1
      (by rw [h1x11, h4_64]; exact isLocalWordAddr_add (by omega) hXAl (by decide))
      (by rw [h1x12, h4_64]; exact isLocalWordAddr_add (by omega) hYAl (by decide))
      (by rw [h1x10, h4_64]; exact isCoreStackAddr_add hOLo (by omega) hOAl (by decide))
  simp only [h1x10, h1x11, h1x12, h1x8, h4_64, readWord_writeWord_ite,
    hNeX 1 0 (by decide) (by decide), hNeY 1 0 (by decide) (by decide),
    Bool.false_eq_true, ↓reduceIte, hrX 1 (by decide), hrY 1 (by decide),
    List.getElem_cons_zero, List.getElem_cons_succ, hst1] at he1 hld2 h2x8 h2x10 h2x11 h2x12
  have ⟨c3, he2, hld3, hnt3, hnp3, hpc3, h3x1, h3x2, h3x8, h3x10, h3x11, h3x12, h3x15⟩ :=
    hStep 0x152 8 c2DblAddSub_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c2 _ hld2 hnt2 hnp2
      hpc2
      (by rw [h2x11, h8_64]; exact isLocalWordAddr_add (by omega) hXAl (by decide))
      (by rw [h2x12, h8_64]; exact isLocalWordAddr_add (by omega) hYAl (by decide))
      (by rw [h2x10, h8_64]; exact isCoreStackAddr_add hOLo (by omega) hOAl (by decide))
  simp only [h2x10, h2x11, h2x12, h2x8, h8_64, readWord_writeWord_ite,
    hNeX 2 1 (by decide) (by decide), hNeX 2 0 (by decide) (by decide),
    hNeY 2 1 (by decide) (by decide), hNeY 2 0 (by decide) (by decide),
    Bool.false_eq_true, ↓reduceIte, hrX 2 (by decide), hrY 2 (by decide),
    List.getElem_cons_zero, List.getElem_cons_succ, hst2] at he2 hld3 h3x8 h3x10 h3x11 h3x12
  have ⟨c4, he3, hld4, hnt4, hnp4, hpc4, h4x1, h4x2, h4x8, h4x10, h4x11, h4x12, h4x15⟩ :=
    hStep 0x166 12 c2DblAddSub_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c3 _ hld3 hnt3 hnp3
      hpc3
      (by rw [h3x11, h12_64]; exact isLocalWordAddr_add (by omega) hXAl (by decide))
      (by rw [h3x12, h12_64]; exact isLocalWordAddr_add (by omega) hYAl (by decide))
      (by rw [h3x10, h12_64]; exact isCoreStackAddr_add hOLo (by omega) hOAl (by decide))
  simp only [h3x10, h3x11, h3x12, h3x8, h12_64, readWord_writeWord_ite,
    hNeX 3 2 (by decide) (by decide), hNeX 3 1 (by decide) (by decide), hNeX 3 0 (by decide) (by
      decide),
    hNeY 3 2 (by decide) (by decide), hNeY 3 1 (by decide) (by decide), hNeY 3 0 (by decide) (by
      decide),
    Bool.false_eq_true, ↓reduceIte, hrX 3 (by decide), hrY 3 (by decide),
    List.getElem_cons_zero, List.getElem_cons_succ, hst3] at he3 hld4 h4x8 h4x10 h4x11 h4x12
  have ⟨c5, he4, hld5, hnt5, hnp5, hpc5, h5x1, h5x2, h5x8, h5x10, h5x11, h5x12, h5x15⟩ :=
    hStep 0x17a 16 c2DblAddSub_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c4 _ hld4 hnt4
      hnp4 hpc4
      (by rw [h4x11, h16_64]; exact isLocalWordAddr_add (by omega) hXAl (by decide))
      (by rw [h4x12, h16_64]; exact isLocalWordAddr_add (by omega) hYAl (by decide))
      (by rw [h4x10, h16_64]; exact isCoreStackAddr_add hOLo (by omega) hOAl (by decide))
  simp only [h4x10, h4x11, h4x12, h4x8, h16_64, readWord_writeWord_ite,
    hNeX 4 3 (by decide) (by decide), hNeX 4 2 (by decide) (by decide), hNeX 4 1 (by decide) (by
      decide), hNeX 4 0 (by decide) (by decide),
    hNeY 4 3 (by decide) (by decide), hNeY 4 2 (by decide) (by decide), hNeY 4 1 (by decide) (by
      decide), hNeY 4 0 (by decide) (by decide),
    Bool.false_eq_true, ↓reduceIte, hrX 4 (by decide), hrY 4 (by decide),
    List.getElem_cons_zero, List.getElem_cons_succ, hst4] at he4 hld5 h5x8 h5x10 h5x11 h5x12
  have ⟨c6, he5, hld6, hnt6, hnp6, hpc6, h6x1, h6x2, h6x8, h6x10, h6x11, h6x12, h6x15⟩ :=
    hStep 0x18e 20 c2DblAddSub_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c5 _ hld5 hnt5
      hnp5 hpc5
      (by rw [h5x11, h20_64]; exact isLocalWordAddr_add (by omega) hXAl (by decide))
      (by rw [h5x12, h20_64]; exact isLocalWordAddr_add (by omega) hYAl (by decide))
      (by rw [h5x10, h20_64]; exact isCoreStackAddr_add hOLo (by omega) hOAl (by decide))
  simp only [h5x10, h5x11, h5x12, h5x8, h20_64, readWord_writeWord_ite,
    hNeX 5 4 (by decide) (by decide), hNeX 5 3 (by decide) (by decide), hNeX 5 2 (by decide) (by
      decide),
    hNeX 5 1 (by decide) (by decide), hNeX 5 0 (by decide) (by decide),
    hNeY 5 4 (by decide) (by decide), hNeY 5 3 (by decide) (by decide), hNeY 5 2 (by decide) (by
      decide),
    hNeY 5 1 (by decide) (by decide), hNeY 5 0 (by decide) (by decide),
    Bool.false_eq_true, ↓reduceIte, hrX 5 (by decide), hrY 5 (by decide),
    List.getElem_cons_zero, List.getElem_cons_succ, hst5] at he5 hld6 h6x8 h6x10 h6x11 h6x12
  have ⟨c7, he6, hld7, hnt7, hnp7, hpc7, h7x1, h7x2, h7x8, h7x10, _, _, h7x15⟩ :=
    hStep 0x1a2 24 c2DblAddSub_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c6 _ hld6
      hnt6 hnp6 hpc6
      (by rw [h6x11, h24_64]; exact isLocalWordAddr_add (by omega) hXAl (by decide))
      (by rw [h6x12, h24_64]; exact isLocalWordAddr_add (by omega) hYAl (by decide))
      (by rw [h6x10, h24_64]; exact isCoreStackAddr_add hOLo (by omega) hOAl (by decide))
  simp only [h6x10, h6x11, h6x12, h6x8, h24_64, readWord_writeWord_ite,
    hNeX 6 5 (by decide) (by decide), hNeX 6 4 (by decide) (by decide), hNeX 6 3 (by decide) (by
      decide),
    hNeX 6 2 (by decide) (by decide), hNeX 6 1 (by decide) (by decide), hNeX 6 0 (by decide) (by
      decide),
    hNeY 6 5 (by decide) (by decide), hNeY 6 4 (by decide) (by decide), hNeY 6 3 (by decide) (by
      decide),
    hNeY 6 2 (by decide) (by decide), hNeY 6 1 (by decide) (by decide), hNeY 6 0 (by decide) (by
      decide),
    Bool.false_eq_true, ↓reduceIte, hrX 6 (by decide), hrY 6 (by decide),
    List.getElem_cons_zero, List.getElem_cons_succ, hst6] at he6 hld7 h7x8 h7x10
  -- End (0x1b6..0x1b8) + ret (0x1ba)
  have hx15eq : c7.regs.X15 = hi7 := by rw [h7x15, h6x15, h5x15, h4x15, h3x15, h2x15, h1x15]
  have hx1eq : c7.regs.X1 = ra := by rw [h7x1, h6x1, h5x1, h4x1, h3x1, h2x1, h1x1]
  have hx2eq : c7.regs.X2 = sp := by rw [h7x2, h6x2, h5x2, h4x2, h3x2, h2x2, h1x2]
  have hEnd := coreIoExec_of_slBlock4 2 2 0x1b6 c2SubEndOps c7 _ []
    c2DblAddSub_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld7 hnt7 hnp7 hpc7 (by
      dsimp only [SLBlock4Pre, c2SubEndOps, Mini4Pre, execMini4, getSReg, setSReg, BioRegs.get,
        BioRegs.set]
      rw [h28_64, h7x10]; exact ⟨trivial, isCoreStackAddr_add hOLo (by omega) hOAl (by decide),
        trivial⟩)
  dsimp only [evalSLBlock4, c2SubEndOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hEnd
  rcases hEnd with ⟨heE, hld8, _, _, _⟩
  have hdiff7 : c7.regs.X15 - c7.regs.X8 = hi7 - b7 := by rw [hx15eq, h7x8]
  have haddr7 : c7.regs.X10 + 28#32 = out0 + 28#32 := by rw [h7x10]
  simp only [h28_64, hdiff7, haddr7, hpc7,
    show BitVec.ofNat 32 (0x1a2 + 20) + 2#32 + 2#32 = 0x1ba#32 from by decide] at heE hld8
  let imFin := writeWords8 im0 out0 r0 r1 r2 r3 r4' r5' r6' (hi7 - b7)
  let cPre : BioCoreState := { c7 with pc := 0x1ba#32, regs := { c7.regs with X15 := hi7 - b7 } }
  have hRet := coreIoExec_jalr4 2 0x1ba .x1 cPre imFin
    c2DblAddSub_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hld8 hnt7 hnp7 rfl
  let cF : BioCoreState := { cPre with pc := c7.regs.X1 &&& ~~~1#32 }
  have hFull : CoreIoExec 2 c2FeSubTr
      (fun c im => c = ⟨0x108#32,
        ⟨ra, sp, r3', r4, r5, r6, r7, r8, r9, out0, src1, src2, r13, r14, r15⟩,
        gm, em, false, none⟩ ∧ im = im0) (fun c im => c = cF ∧ im = imFin) :=
    (((((((heI.trans he0).trans he1).trans he2).trans he3).trans he4).trans he5).trans he6).trans
      (heE.trans hRet)
  have hPfEq : [r0, r1, r2, r3, r4', r5', r6', hi7 - b7] =
      pfSub8 [x0, x1, x2, x3, x4, x5, x6, x7] [y0, y1, y2, y3, y4, y5, y6, y7] := by
    unfold pfSub8; dsimp only [bor0, hi7] at hst0 ⊢
    rw [hst0, hst1, hst2, hst3, hst4, hst5, hst6]
  have ⟨hR8, hAg8⟩ := readWords_write8 im0 out0 hOHi hOAl r0 r1 r2 r3 r4' r5' r6' (hi7 - b7)
  exact ⟨cF, imFin, hFull, hPfEq ▸ hR8, hAg8, hld8, hnt7, hnp7,
    by change c7.regs.X1 &&& ~~~1#32 = _; rw [hx1eq], hx1eq, hx2eq, h7x10⟩

end

/-! ## 5. `.Lfrz_mul19_prop`, `cswap32`, and `fe_freeze` -/

private theorem frzPropLoop_exec (p0 : BitVec 32)
    (hLo : coreStackBase 2 ≤ p0.toNat) (hHi : p0.toNat + 32 ≤ 0x1000) (hAl : p0.toNat % 4 = 0)
    (k : Nat) (hk1 : 1 ≤ k) (hk8 : k ≤ 8) (c0 : BioCoreState) (im0 : Imem) (xs : List (BitVec 32))
    (cin : BitVec 32) (hxl : xs.length = k) (hload : coreImemLoaded 2 im0)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hpc : c0.pc = 0x1c6#32)
    (h5 : c0.regs.X5 = cin) (h11 : c0.regs.X11 = p0 + BitVec.ofNat 32 (4 * (8 - k)))
    (h12 : c0.regs.X12 = BitVec.ofNat 32 k)
    (hX : readWords im0 (p0 + BitVec.ofNat 32 (4 * (8 - k))) k = xs) :
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec 2 (purePcs ((List.replicate k [0x1c6, 0x1c8, 0x1ca, 0x1cc, 0x1d0, 0x1d2,
        0x1d4]).flatten.map
          (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = cF ∧ im = imF) ∧
      readWords imF (p0 + BitVec.ofNat 32 (4 * (8 - k))) k = (freezePass1 xs cin).1 ∧
      imemAgreeOutside im0 imF (p0.toNat / 4 + (8 - k)) (p0.toNat / 4 + 8) ∧
      coreImemLoaded 2 imF ∧ cF.trapped = false ∧ cF.pendingWb = none ∧ cF.pc = 0x1d6#32 ∧
      cF.regs.X1 = c0.regs.X1 ∧ cF.regs.X2 = c0.regs.X2 ∧ cF.regs.X10 = c0.regs.X10 := by
  induction k generalizing c0 im0 xs cin with
  | zero => omega
  | succ m ih =>
    rcases xs with _ | ⟨x, rest⟩; · simp at hxl
    have hx : im0.readWord ((p0 + BitVec.ofNat 32 (4 * (8 - (m + 1)))).extractLsb' 2 10) = x := by
      simp only [readWords, List.cons.injEq] at hX; exact hX.1
    have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
    have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
    have hadd : p0 + BitVec.ofNat 32 (4 * (8 - (m + 1))) + 4#32 =
      p0 + BitVec.ofNat 32 (4 * (8 - m)) := by
      rw [BitVec.add_assoc]
      exact congrArg (p0 + ·) (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega)
    have hS := coreIoExec_of_slBlock4 2 6 0x1c6 c2FrzPropStepOps c0 im0 [] c2Frz_dec.2.1
      hload hnt hnp hpc (by
        dsimp only [SLBlock4Pre, c2FrzPropStepOps, Mini4Pre, execMini4, getSReg, setSReg,
          BioRegs.get, BioRegs.set]
        simp only [h0, BitVec.add_zero, h11]
        exact ⟨isLocalWordAddr_add (by omega) hAl (by omega), trivial,
          isCoreStackAddr_add hLo (by omega) hAl (by omega), trivial, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c2FrzPropStepOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at hS
    rcases hS with ⟨heS, hld1, _, _, _⟩
    have hcnt' : c0.regs.X12 + 0xffffffff#32 = BitVec.ofNat 32 m := by
      rw [h12]; exact bv32_ofNat_sub1 (m + 1) (by omega) (by omega)
    let s := x + cin
    let cout : BitVec 32 := if s.ult cin then 1#32 else 0#32
    have hrx : im0.readWord ((c0.regs.X11 + 0#32).extractLsb' 2 10) = x := by
      rw [BitVec.add_zero, h11, hx]
    have hs1 : x + c0.regs.X5 = s := by rw [h5]
    have hcout : (if s.ult c0.regs.X5 then (1#32 : BitVec 32) else 0#32) = cout := by rw [h5]
    have hp11 : c0.regs.X11 + 0#32 = p0 + BitVec.ofNat 32 (4 * (8 - (m + 1))) := by
      rw [BitVec.add_zero, h11]
    have hp11' : c0.regs.X11 + 4#32 = p0 + BitVec.ofNat 32 (4 * (8 - m)) := by rw [h11, hadd]
    simp only [h0, h4, hm1, hcnt', hpc,
      show (0x1c6#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 =
        0x1d4#32 from by decide] at heS hld1
    rw [hrx, hs1] at heS hld1; rw [hcout] at heS; rw [hp11] at heS hld1; rw [hp11'] at heS
    let im1 := im0.writeWord ((p0 + BitVec.ofNat 32 (4 * (8 - (m + 1)))).extractLsb' 2 10) s
    let c1 : BioCoreState := { c0 with pc := 0x1d4#32, regs := { c0.regs with
      X5 := cout, X11 := p0 + BitVec.ofNat 32 (4 * (8 - m)), X12 := BitVec.ofNat 32 m, X13 := s } }
    have hBr := coreIoExec_branch4_tgt 2 0x1d4 1 .x12 .x0 (-14) 2 0x1c6#32 0x1d6#32 c1 im1
      c2Frz_dec.2.2.1 (by decide) (by decide) hld1 hnt hnp rfl
    have hcond : (BitVec.ofNat 32 m != 0#32) = decide (m ≠ 0) := by
      have hcc : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
      rcases hcc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [getSReg, BioRegs.get, c1, hcond] at hBr
    have hag01 : imemAgreeOutside im0 im1 (p0.toNat / 4 + (8 - (m + 1))) (p0.toNat / 4 +
      (8 - (m + 1)) + 1) := by
      have hi := bv32_idx_add_k p0 (8 - (m + 1)) (by omega) hAl
      exact imemAgreeOutside_writeWord (by omega) (by omega) _
    cases m with
    | zero =>
      have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hxl)
      subst hnil
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hBr
      refine ⟨{ c1 with pc := 0x1d6#32 }, im1, heS.trans hBr, ?_, hag01, hld1, hnt, hnp, rfl, rfl,
        rfl, rfl⟩
      simp only [readWords, im1, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte, freezePass1,
        s]
    | succ m' =>
      rw [show (decide (m' + 1 ≠ 0)) = true from by simp] at hBr; simp only [↓reduceIte] at hBr
      have hRest : readWords im1 (p0 + BitVec.ofNat 32 (4 * (8 - (m' + 1)))) (m' + 1) = rest := by
        rw [readWords_eq_of_agreeOutside hag01 (by rw [bv32_add_k_toNat _ _ (by omega)]; omega)
          (by rw [bv32_add_k_toNat _ _ (by omega)]; omega)
          (.inr (by rw [bv32_add_k_toNat _ _ (by omega)]; omega))]
        simp only [readWords, hadd, List.cons.injEq] at hX; exact hX.2
      have ⟨cF, imF, heR, hrR, hag1F, hldF, hntF, hnpF, hpcF, hfx1, hfx2, hfx10⟩ :=
        ih (by omega) (by omega) { c1 with pc := 0x1c6#32 } im1 rest cout (by simpa using hxl)
          hld1 hnt hnp rfl rfl rfl rfl hRest
      have htr : (purePcs ([0x1c6, 0x1c8, 0x1ca, 0x1cc, 0x1d0, 0x1d2].map (BitVec.ofNat 32)) ++
          [(0x1d4#32, BioIoOp.pure)]) ++
          purePcs ((List.replicate (m' + 1) [0x1c6, 0x1c8, 0x1ca, 0x1cc, 0x1d0, 0x1d2,
            0x1d4]).flatten.map
            (BitVec.ofNat 32)) =
          purePcs ((List.replicate (m' + 2) [0x1c6, 0x1c8, 0x1ca, 0x1cc, 0x1d0, 0x1d2,
            0x1d4]).flatten.map
            (BitVec.ofNat 32)) := by
        simp only [List.replicate_succ, List.flatten_cons, purePcs, List.map_cons,
          List.map_nil, List.cons_append, List.nil_append]
      refine ⟨cF, imF, htr ▸ (heS.trans hBr).trans heR, ?_,
        (imemAgreeOutside_mono hag01 (Nat.le_refl _) (by omega)).trans
          (imemAgreeOutside_mono hag1F (by omega) (Nat.le_refl _)),
        hldF, hntF, hnpF, hpcF, hfx1, hfx2, hfx10⟩
      conv => lhs; unfold readWords
      rw [hadd, hrR]
      rw [hag1F _ (.inl (by rw [bv32_idx_add_k p0 (8 - (m' + 2)) (by omega) hAl]; omega))]
      simp only [im1, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte, freezePass1, s, cout]

private theorem cswapLoop_exec (p0 q0 mask : BitVec 32)
    (hpLo : coreStackBase 2 ≤ p0.toNat) (hpHi : p0.toNat + 32 ≤ 0x1000) (hpAl : p0.toNat % 4 = 0)
    (hqLo : coreStackBase 2 ≤ q0.toNat) (hqHi : q0.toNat + 32 ≤ 0x1000) (hqAl : q0.toNat % 4 = 0)
    (hDisj : p0.toNat + 32 ≤ q0.toNat ∨ q0.toNat + 32 ≤ p0.toNat)
    (k : Nat) (hk1 : 1 ≤ k) (hk8 : k ≤ 8) (c0 : BioCoreState) (im0 : Imem)
    (xs ys : List (BitVec 32)) (hxl : xs.length = k) (hyl : ys.length = k)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x1dc#32) (h6 : c0.regs.X6 = BitVec.ofNat 32 k) (h8 : c0.regs.X8 = mask)
    (h10 : c0.regs.X10 = p0 + BitVec.ofNat 32 (4 * (8 - k)))
    (h11 : c0.regs.X11 = q0 + BitVec.ofNat 32 (4 * (8 - k)))
    (hX : readWords im0 (p0 + BitVec.ofNat 32 (4 * (8 - k))) k = xs)
    (hY : readWords im0 (q0 + BitVec.ofNat 32 (4 * (8 - k))) k = ys) :
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec 2 (purePcs ((List.replicate k [0x1dc, 0x1de, 0x1e0, 0x1e4, 0x1e6, 0x1e8, 0x1ea,
          0x1ec, 0x1ee, 0x1f0, 0x1f2, 0x1f4]).flatten.map (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = cF ∧ im = imF) ∧
      readWords imF (p0 + BitVec.ofNat 32 (4 * (8 - k))) k = cswap8 mask xs ys ∧
      readWords imF (q0 + BitVec.ofNat 32 (4 * (8 - k))) k = cswap8 mask ys xs ∧
      (∀ w : BitVec 10,
        (w.toNat < p0.toNat / 4 + (8 - k) ∨ p0.toNat / 4 + 8 ≤ w.toNat) →
        (w.toNat < q0.toNat / 4 + (8 - k) ∨ q0.toNat / 4 + 8 ≤ w.toNat) →
        imF.readWord w = im0.readWord w) ∧
      coreImemLoaded 2 imF ∧ cF.trapped = false ∧ cF.pendingWb = none ∧ cF.pc = 0x1f8#32 ∧
      cF.regs.X1 = c0.regs.X1 ∧ cF.regs.X2 = c0.regs.X2 ∧
      cF.regs.X10 = p0 + 32#32 ∧ cF.regs.X11 = q0 + 32#32 := by
  induction k generalizing c0 im0 xs ys with
  | zero => omega
  | succ m ih =>
    rcases xs with _ | ⟨x, xrest⟩; · simp at hxl
    rcases ys with _ | ⟨y, yrest⟩; · simp at hyl
    have hx : im0.readWord ((p0 + BitVec.ofNat 32 (4 * (8 - (m + 1)))).extractLsb' 2 10) = x := by
      simp only [readWords, List.cons.injEq] at hX; exact hX.1
    have hy : im0.readWord ((q0 + BitVec.ofNat 32 (4 * (8 - (m + 1)))).extractLsb' 2 10) = y := by
      simp only [readWords, List.cons.injEq] at hY; exact hY.1
    have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
    have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
    have haddP : p0 + BitVec.ofNat 32 (4 * (8 - (m + 1))) + 4#32 =
      p0 + BitVec.ofNat 32 (4 * (8 - m)) := by
      rw [BitVec.add_assoc]
      exact congrArg (p0 + ·) (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega)
    have haddQ : q0 + BitVec.ofNat 32 (4 * (8 - (m + 1))) + 4#32 =
      q0 + BitVec.ofNat 32 (4 * (8 - m)) := by
      rw [BitVec.add_assoc]
      exact congrArg (q0 + ·) (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega)
    have hS := coreIoExec_of_slBlock4 2 11 0x1dc c2CswapStepOps c0 im0 [] c2Frz_dec.2.2.2.2.2.1
      hload hnt hnp hpc (by
        dsimp only [SLBlock4Pre, c2CswapStepOps, Mini4Pre, execMini4, getSReg, setSReg, BioRegs.get,
          BioRegs.set]
        simp only [h0, BitVec.add_zero, h10, h11]
        exact ⟨isLocalWordAddr_add (by omega) hpAl (by omega),
          isLocalWordAddr_add (by omega) hqAl (by omega),
          trivial, trivial, trivial, trivial, isCoreStackAddr_add hpLo (by omega) hpAl (by omega),
          isCoreStackAddr_add hqLo (by omega) hqAl (by omega), trivial, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c2CswapStepOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at hS
    rcases hS with ⟨heS, hld1, _, _, _⟩
    have hcnt' : c0.regs.X6 + 0xffffffff#32 = BitVec.ofNat 32 m := by
      rw [h6]; exact bv32_ofNat_sub1 (m + 1) (by omega) (by omega)
    let t := (x ^^^ y) &&& mask
    let x' := x ^^^ t
    let y' := y ^^^ t
    have hrx : im0.readWord ((c0.regs.X10 + 0#32).extractLsb' 2 10) = x := by
      rw [BitVec.add_zero, h10, hx]
    have hry : im0.readWord ((c0.regs.X11 + 0#32).extractLsb' 2 10) = y := by
      rw [BitVec.add_zero, h11, hy]
    have hp0 : c0.regs.X10 + 0#32 = p0 + BitVec.ofNat 32 (4 * (8 - (m + 1))) := by
      rw [BitVec.add_zero, h10]
    have hq0 : c0.regs.X11 + 0#32 = q0 + BitVec.ofNat 32 (4 * (8 - (m + 1))) := by
      rw [BitVec.add_zero, h11]
    have hp4 : c0.regs.X10 + 4#32 = p0 + BitVec.ofNat 32 (4 * (8 - m)) := by rw [h10, haddP]
    have hq4 : c0.regs.X11 + 4#32 = q0 + BitVec.ofNat 32 (4 * (8 - m)) := by rw [h11, haddQ]
    have ht : (x ^^^ y) &&& c0.regs.X8 = t := by rw [h8]
    simp only [h0, h4, hm1, hcnt', hpc,
      show (0x1dc#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 +
        2#32 + 2#32 = 0x1f4#32 from by decide] at heS hld1
    rw [hrx, hry, ht, hp0, hq0] at heS hld1; rw [hp4, hq4] at heS
    let im1 :=
      (im0.writeWord ((p0 + BitVec.ofNat 32 (4 * (8 - (m + 1)))).extractLsb' 2 10) x').writeWord
      ((q0 + BitVec.ofNat 32 (4 * (8 - (m + 1)))).extractLsb' 2 10) y'
    let c1 : BioCoreState := { c0 with pc := 0x1f4#32, regs := { c0.regs with
      X6 := BitVec.ofNat 32 m, X10 := p0 + BitVec.ofNat 32 (4 * (8 - m)),
      X11 := q0 + BitVec.ofNat 32 (4 * (8 - m)), X13 := x', X14 := y', X15 := t } }
    have hBr := coreIoExec_branch4_tgt 2 0x1f4 1 .x6 .x0 (-24) 4 0x1dc#32 0x1f8#32 c1 im1
      c2Frz_dec.2.2.2.2.2.2.1 (by decide) (by decide) hld1 hnt hnp rfl
    have hcond : (BitVec.ofNat 32 m != 0#32) = decide (m ≠ 0) := by
      have hcc : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
      rcases hcc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [getSReg, BioRegs.get, c1, hcond] at hBr
    have hnePQ : ∀ i j, i < 8 → j < 8 →
        (p0 + BitVec.ofNat 32 (4 * i)).extractLsb' 2 10 ≠
          (q0 + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10 :=
      fun i j hi hj => writeWord_idx_ne (by omega) hpAl (by omega) hqAl (by
        rcases hDisj with h | h <;> omega)
    have hag01 : ∀ w : BitVec 10,
        w.toNat ≠ p0.toNat / 4 + (8 - (m + 1)) → w.toNat ≠ q0.toNat / 4 + (8 - (m + 1)) →
        im1.readWord w = im0.readWord w := fun w hwp hwq => by
      have hnp' : w ≠ (p0 + BitVec.ofNat 32 (4 * (8 - (m + 1)))).extractLsb' 2 10 := fun h => by
        have ht :=
          congrArg BitVec.toNat h; rw [bv32_idx_add_k p0 (8 - (m + 1)) (by omega) hpAl] at ht; omega
      have hnq' : w ≠ (q0 + BitVec.ofNat 32 (4 * (8 - (m + 1)))).extractLsb' 2 10 := fun h => by
        have ht :=
          congrArg BitVec.toNat h; rw [bv32_idx_add_k q0 (8 - (m + 1)) (by omega) hqAl] at ht; omega
      simp only [im1, readWord_writeWord_ite, beq_false_of_ne hnq', beq_false_of_ne hnp',
        Bool.false_eq_true, ↓reduceIte]
    have hx'Eq : x' = x ^^^ ((y ^^^ x) &&& mask) := by simp only [x', t, BitVec.xor_comm x y]
    have hy'Eq : y' = y ^^^ ((x ^^^ y) &&& mask) := rfl
    cases m with
    | zero =>
      have hnx : xrest = [] := List.eq_nil_of_length_eq_zero (by simpa using hxl)
      have hny : yrest = [] := List.eq_nil_of_length_eq_zero (by simpa using hyl)
      subst hnx; subst hny
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hBr
      refine ⟨{ c1 with pc := 0x1f8#32 }, im1, heS.trans hBr, ?_, ?_, fun w hwp hwq => hag01 w (by
        omega) (by omega),
        hld1, hnt, hnp, rfl, rfl, rfl, rfl, rfl⟩
      · simp only [readWords, im1, readWord_writeWord_ite,
          beq_false_of_ne (hnePQ 7 7 (by decide) (by decide)), beq_self_eq_true,
          Bool.false_eq_true, ↓reduceIte, cswap8, List.zipWith, hx'Eq]
      · simp only [readWords, im1, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte, cswap8,
          List.zipWith, hy'Eq]
    | succ m' =>
      rw [show (decide (m' + 1 ≠ 0)) = true from by simp] at hBr; simp only [↓reduceIte] at hBr
      have hRestX : readWords im1 (p0 + BitVec.ofNat 32 (4 * (8 - (m' + 1)))) (m' + 1) = xrest := by
        have hEq : ∀ j, j < m' + 1 →
            im1.readWord ((p0 + BitVec.ofNat 32 (4 * (8 - (m' + 1) + j))).extractLsb' 2 10) =
            im0.readWord ((p0 + BitVec.ofNat 32 (4 * (8 - (m' + 1) + j))).extractLsb' 2 10) :=
              fun j hj =>
          hag01 _ (by rw [bv32_idx_add_k p0 _ (by omega) hpAl]; omega)
            (by rw [bv32_idx_add_k p0 _ (by omega) hpAl]; rcases hDisj with h | h <;> omega)
        have hL : ∀ n (hn : n ≤ m' + 1),
            readWords im1 (p0 + BitVec.ofNat 32 (4 * (8 - n))) n =
            readWords im0 (p0 + BitVec.ofNat 32 (4 * (8 - n))) n := by
          intro n hn; induction n with
          | zero => rfl
          | succ r ihr =>
            unfold readWords
            have ha : p0 + BitVec.ofNat 32 (4 * (8 - (r + 1))) + 4#32 =
              p0 + BitVec.ofNat 32 (4 * (8 - r)) := by
              rw [BitVec.add_assoc]; exact congrArg (p0 + ·) (by
                apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega)
            have hidx := hEq (m' + 1 - (r + 1)) (by omega)
            rw [show 8 - (m' + 1) + (m' + 1 - (r + 1)) = 8 - (r + 1) by omega] at hidx
            rw [hidx, ha, ihr (by omega)]
        rw [hL (m' + 1) (Nat.le_refl _)]; simp only [readWords, haddP, List.cons.injEq] at hX
        exact hX.2
      have hRestY : readWords im1 (q0 + BitVec.ofNat 32 (4 * (8 - (m' + 1)))) (m' + 1) = yrest := by
        have hEq : ∀ j, j < m' + 1 →
            im1.readWord ((q0 + BitVec.ofNat 32 (4 * (8 - (m' + 1) + j))).extractLsb' 2 10) =
            im0.readWord ((q0 + BitVec.ofNat 32 (4 * (8 - (m' + 1) + j))).extractLsb' 2 10) :=
              fun j hj =>
          hag01 _ (by rw [bv32_idx_add_k q0 _ (by omega) hqAl]; rcases hDisj with h | h <;> omega)
            (by rw [bv32_idx_add_k q0 _ (by omega) hqAl]; omega)
        have hL : ∀ n (hn : n ≤ m' + 1),
            readWords im1 (q0 + BitVec.ofNat 32 (4 * (8 - n))) n =
            readWords im0 (q0 + BitVec.ofNat 32 (4 * (8 - n))) n := by
          intro n hn; induction n with
          | zero => rfl
          | succ r ihr =>
            unfold readWords
            have ha : q0 + BitVec.ofNat 32 (4 * (8 - (r + 1))) + 4#32 =
              q0 + BitVec.ofNat 32 (4 * (8 - r)) := by
              rw [BitVec.add_assoc]; exact congrArg (q0 + ·) (by
                apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega)
            have hidx := hEq (m' + 1 - (r + 1)) (by omega)
            rw [show 8 - (m' + 1) + (m' + 1 - (r + 1)) = 8 - (r + 1) by omega] at hidx
            rw [hidx, ha, ihr (by omega)]
        rw [hL (m' + 1) (Nat.le_refl _)]; simp only [readWords, haddQ, List.cons.injEq] at hY
        exact hY.2
      have ⟨cF, imF, heR, hrP, hrQ, hag1F, hldF, hntF, hnpF, hpcF, hfx1, hfx2, hfx10, hfx11⟩ :=
        ih (by omega) (by omega) { c1 with pc := 0x1dc#32 } im1 xrest yrest
          (by simpa using hxl) (by simpa using hyl) hld1 hnt hnp rfl rfl h8 rfl rfl hRestX hRestY
      have htr : (purePcs ([0x1dc, 0x1de, 0x1e0, 0x1e4, 0x1e6, 0x1e8, 0x1ea, 0x1ec, 0x1ee, 0x1f0,
        0x1f2].map (BitVec.ofNat 32)) ++
          [(0x1f4#32, BioIoOp.pure)]) ++
          purePcs ((List.replicate (m' + 1) [0x1dc, 0x1de, 0x1e0, 0x1e4, 0x1e6, 0x1e8, 0x1ea, 0x1ec,
            0x1ee, 0x1f0, 0x1f2, 0x1f4]).flatten.map (BitVec.ofNat 32)) =
          purePcs ((List.replicate (m' + 2) [0x1dc, 0x1de, 0x1e0, 0x1e4, 0x1e6, 0x1e8, 0x1ea, 0x1ec,
            0x1ee, 0x1f0, 0x1f2, 0x1f4]).flatten.map (BitVec.ofNat 32)) := by
        simp only [List.replicate_succ, List.flatten_cons, purePcs, List.map_cons,
          List.map_nil, List.cons_append, List.nil_append]
      refine ⟨cF, imF, htr ▸ (heS.trans hBr).trans heR, ?_, ?_,
        fun w hwp hwq =>
          (hag1F w (hwp.elim (fun h => .inl (by omega)) (fun h => .inr (by omega)))
            (hwq.elim (fun h => .inl (by omega)) (fun h => .inr (by omega)))).trans
            (hag01 w (by omega) (by omega)),
        hldF, hntF, hnpF, hpcF, hfx1, hfx2, hfx10, hfx11⟩
      · conv => lhs; unfold readWords
        rw [haddP, hrP, hag1F _ (.inl (by rw [bv32_idx_add_k p0 _ (by omega) hpAl]; omega))
          (by
            rw [bv32_idx_add_k p0 _ (by omega) hpAl]
            rcases hDisj with h | h
            · exact .inl (by omega)
            · exact .inr (by omega))]
        simp only [im1, readWord_writeWord_ite,
          beq_false_of_ne (hnePQ (8 - (m' + 2)) (8 - (m' + 2)) (by omega) (by omega)),
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, cswap8, List.zipWith, hx'Eq]
      · conv => lhs; unfold readWords
        rw [haddQ, hrQ, hag1F _
          (by
            rw [bv32_idx_add_k q0 _ (by omega) hqAl]
            rcases hDisj with h | h
            · exact .inr (by omega)
            · exact .inl (by omega))
          (.inl (by rw [bv32_idx_add_k q0 _ (by omega) hqAl]; omega))]
        simp only [im1, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte, cswap8, List.zipWith,
          hy'Eq]

private theorem frz2Loop_exec (p0 sp0 : BitVec 32)
    (hpHi : p0.toNat + 32 ≤ 0x1000) (hpAl : p0.toNat % 4 = 0)
    (hsLo : coreStackBase 2 ≤ sp0.toNat) (hsHi : sp0.toNat + 32 ≤ 0x1000) (hsAl : sp0.toNat % 4 = 0)
    (hDisj : p0.toNat + 32 ≤ sp0.toNat ∨ sp0.toNat + 32 ≤ p0.toNat)
    (k : Nat) (hk1 : 1 ≤ k) (hk8 : k ≤ 8) (c0 : BioCoreState) (im0 : Imem)
    (xs : List (BitVec 32)) (cin : BitVec 32) (hxl : xs.length = k)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x218#32) (h3 : c0.regs.X3 = p0 + BitVec.ofNat 32 (4 * (8 - k)))
    (h4 : c0.regs.X4 = sp0 + BitVec.ofNat 32 (4 * (8 - k)))
    (h5 : c0.regs.X5 = cin) (h6 : c0.regs.X6 = BitVec.ofNat 32 k)
    (hX : readWords im0 (p0 + BitVec.ofNat 32 (4 * (8 - k))) k = xs) :
    let out := (freezePass1 xs cin).1
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec 2 (purePcs ((List.replicate k [0x218, 0x21c, 0x220, 0x224, 0x228, 0x22a, 0x22c,
        0x22e]).flatten.map
          (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = cF ∧ im = imF) ∧
      readWords imF (sp0 + BitVec.ofNat 32 (4 * (8 - k))) k = out ∧
      imemAgreeOutside im0 imF (sp0.toNat / 4 + (8 - k)) (sp0.toNat / 4 + 8) ∧
      coreImemLoaded 2 imF ∧ cF.trapped = false ∧ cF.pendingWb = none ∧ cF.pc = 0x232#32 ∧
      cF.regs.X1 = c0.regs.X1 ∧ cF.regs.X2 = c0.regs.X2 ∧ cF.regs.X4 = sp0 + 32#32 ∧
      cF.regs.X10 = c0.regs.X10 ∧ cF.regs.X14 = out.getLastD 0#32 := by
  induction k generalizing c0 im0 xs cin with
  | zero => omega
  | succ m ih =>
    rcases xs with _ | ⟨x, rest⟩; · simp at hxl
    have hx : im0.readWord ((p0 + BitVec.ofNat 32 (4 * (8 - (m + 1)))).extractLsb' 2 10) = x := by
      simp only [readWords, List.cons.injEq] at hX; exact hX.1
    have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have h4c : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
    have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
    have haddP : p0 + BitVec.ofNat 32 (4 * (8 - (m + 1))) + 4#32 =
      p0 + BitVec.ofNat 32 (4 * (8 - m)) := by
      rw [BitVec.add_assoc]
      exact congrArg (p0 + ·) (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega)
    have haddS : sp0 + BitVec.ofNat 32 (4 * (8 - (m + 1))) + 4#32 =
      sp0 + BitVec.ofNat 32 (4 * (8 - m)) := by
      rw [BitVec.add_assoc]
      exact congrArg (sp0 + ·) (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega)
    have hS :=
      coreIoExec_of_slBlock4 2 7 0x218 c2Frz2StepOps c0 im0 [] c2Frz_dec.2.2.2.2.2.2.2.2.2.2.2.2.1
      hload hnt hnp hpc (by
        dsimp only [SLBlock4Pre, c2Frz2StepOps, Mini4Pre, execMini4, getSReg, setSReg, BioRegs.get,
          BioRegs.set]
        simp only [h0, BitVec.add_zero, h3, h4]
        exact ⟨isLocalWordAddr_add (by omega) hpAl (by omega), trivial, trivial,
          isCoreStackAddr_add hsLo (by omega) hsAl (by omega), trivial, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c2Frz2StepOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at hS
    rcases hS with ⟨heS, hld1, _, _, _⟩
    have hcnt' : c0.regs.X6 + 0xffffffff#32 = BitVec.ofNat 32 m := by
      rw [h6]; exact bv32_ofNat_sub1 (m + 1) (by omega) (by omega)
    let s := x + cin
    let cout : BitVec 32 := if s.ult cin then 1#32 else 0#32
    have hrx : im0.readWord ((c0.regs.X3 + 0#32).extractLsb' 2 10) = x := by
      rw [BitVec.add_zero, h3, hx]
    have hs1 : x + c0.regs.X5 = s := by rw [h5]
    have hcout : (if s.ult c0.regs.X5 then (1#32 : BitVec 32) else 0#32) = cout := by rw [h5]
    have hp4 : c0.regs.X4 + 0#32 = sp0 + BitVec.ofNat 32 (4 * (8 - (m + 1))) := by
      rw [BitVec.add_zero, h4]
    have hp3' : c0.regs.X3 + 4#32 = p0 + BitVec.ofNat 32 (4 * (8 - m)) := by rw [h3, haddP]
    have hp4' : c0.regs.X4 + 4#32 = sp0 + BitVec.ofNat 32 (4 * (8 - m)) := by rw [h4, haddS]
    simp only [h0, h4c, hm1, hcnt', hpc,
      show (0x218#32 : BitVec 32) + 4#32 + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 2#32 =
        0x22e#32 from by decide] at heS hld1
    rw [hrx, hs1, hp4] at heS hld1; rw [hcout, hp3', hp4'] at heS
    let im1 := im0.writeWord ((sp0 + BitVec.ofNat 32 (4 * (8 - (m + 1)))).extractLsb' 2 10) s
    let c1 : BioCoreState := { c0 with pc := 0x22e#32, regs := { c0.regs with
      X3 := p0 + BitVec.ofNat 32 (4 * (8 - m)), X4 := sp0 + BitVec.ofNat 32 (4 * (8 - m)),
      X5 := cout, X6 := BitVec.ofNat 32 m, X13 := x, X14 := s } }
    have hBr := coreIoExec_branch4_tgt 2 0x22e 1 .x6 .x0 (-22) 4 0x218#32 0x232#32 c1 im1
      c2Frz_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld1 hnt hnp rfl
    have hcond : (BitVec.ofNat 32 m != 0#32) = decide (m ≠ 0) := by
      have hcc : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
      rcases hcc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [getSReg, BioRegs.get, c1, hcond] at hBr
    have hag01 : imemAgreeOutside im0 im1 (sp0.toNat / 4 + (8 - (m + 1))) (sp0.toNat / 4 +
      (8 - (m + 1)) + 1) := by
      have hi := bv32_idx_add_k sp0 (8 - (m + 1)) (by omega) hsAl
      exact imemAgreeOutside_writeWord (by omega) (by omega) _
    cases m with
    | zero =>
      have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hxl)
      subst hnil
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hBr
      refine ⟨{ c1 with pc := 0x232#32 }, im1, heS.trans hBr, ?_, hag01, hld1, hnt, hnp, rfl, rfl,
        rfl, rfl, rfl,
        by simp [c1, freezePass1, List.getLastD, s]⟩
      simp only [readWords, im1, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte, freezePass1,
        s]
    | succ m' =>
      rw [show (decide (m' + 1 ≠ 0)) = true from by simp] at hBr; simp only [↓reduceIte] at hBr
      have hRest : readWords im1 (p0 + BitVec.ofNat 32 (4 * (8 - (m' + 1)))) (m' + 1) = rest := by
        rw [readWords_eq_of_agreeOutside hag01 (by rw [bv32_add_k_toNat _ _ (by omega)]; omega)
          (by rw [bv32_add_k_toNat _ _ (by omega)]; omega)
          (by rcases hDisj with h | h; exact .inl (by rw [bv32_add_k_toNat _ _ (by omega)]; omega)
              exact .inr (by rw [bv32_add_k_toNat _ _ (by omega)]; omega))]
        simp only [readWords, haddP, List.cons.injEq] at hX; exact hX.2
      have ⟨cF, imF, heR, hrR, hag1F, hldF, hntF, hnpF, hpcF, hfx1, hfx2, hfx4, hfx10, hfx14⟩ :=
        ih (by omega) (by omega) { c1 with pc := 0x218#32 } im1 rest cout (by simpa using hxl)
          hld1 hnt hnp rfl rfl rfl rfl rfl hRest
      have htr : (purePcs ([0x218, 0x21c, 0x220, 0x224, 0x228, 0x22a,
        0x22c].map (BitVec.ofNat 32)) ++
          [(0x22e#32, BioIoOp.pure)]) ++
          purePcs ((List.replicate (m' + 1) [0x218, 0x21c, 0x220, 0x224, 0x228, 0x22a, 0x22c,
            0x22e]).flatten.map
            (BitVec.ofNat 32)) =
          purePcs ((List.replicate (m' + 2) [0x218, 0x21c, 0x220, 0x224, 0x228, 0x22a, 0x22c,
            0x22e]).flatten.map
            (BitVec.ofNat 32)) := by
        simp only [List.replicate_succ, List.flatten_cons, purePcs, List.map_cons,
          List.map_nil, List.cons_append, List.nil_append]
      have hneRest : (freezePass1 rest cout).1 ≠ [] := by
        rcases rest with _ | ⟨r0, rr⟩; · simp at hxl
        simp [freezePass1]
      refine ⟨cF, imF, htr ▸ (heS.trans hBr).trans heR, ?_,
        (imemAgreeOutside_mono hag01 (Nat.le_refl _) (by omega)).trans
          (imemAgreeOutside_mono hag1F (by omega) (Nat.le_refl _)),
        hldF, hntF, hnpF, hpcF, hfx1, hfx2, hfx4, hfx10, ?_⟩
      · conv => lhs; unfold readWords
        rw [haddS, hrR, hag1F _ (.inl (by rw [bv32_idx_add_k sp0 _ (by omega) hsAl]; omega))]
        simp only [im1, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte, freezePass1, s, cout]
      · rw [hfx14]
        change (freezePass1 rest cout).1.getLastD 0#32 =
          (s :: (freezePass1 rest cout).1).getLastD 0#32
        cases hfp : (freezePass1 rest cout).1 with
        | nil => exact absurd hfp hneRest
        | cons _ _ => rfl

public section

/-- **Core 2 `.Lfrz_mul19_prop` (`0x01bc -> ret`):** adds `t0 * 19` with carry propagation
in-place to `a0[0..7]`. Preserves `a0, sp, ra`. -/
theorem c2_frz_mul19_prop_exec (c0 : BioCoreState) (im0 : Imem) (xs : List (BitVec 32))
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x01bc#32)
    (hLo : coreStackBase 2 ≤ c0.regs.X10.toNat) (hHi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (hAl : c0.regs.X10.toNat % 4 = 0) (hX : readWords im0 c0.regs.X10 8 = xs) :
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec 2 c2FrzPropTr (fun c im => c = c0 ∧ im = im0) (fun c im => c = cF ∧ im = imF) ∧
      readWords imF c0.regs.X10 8 = (freezePass1 xs (c0.regs.X5 * 19#32)).1 ∧
      imemAgreeOutside im0 imF (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) ∧
      coreImemLoaded 2 imF ∧ cF.trapped = false ∧ cF.pendingWb = none ∧
      cF.pc = c0.regs.X1 &&& ~~~1#32 ∧ cF.regs.X1 = c0.regs.X1 ∧ cF.regs.X2 = c0.regs.X2 ∧
      cF.regs.X10 = c0.regs.X10 := by
  have hI := coreIoExec_of_slBlock4 2 4 0x1bc c2FrzPropInitOps c0 im0 [] c2Frz_dec.1
    hload hnt hnp hpc (by dsimp only [SLBlock4Pre, c2FrzPropInitOps, Mini4Pre, execMini4]; trivial)
  dsimp only [evalSLBlock4, c2FrzPropInitOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hI
  rcases hI with ⟨heI, _, _, _, _⟩
  simp only [hpc, BitVec.zero_add,
    show (19 : Int64).toBitVec.setWidth 32 = 19#32 from by decide,
    show (8 : Int64).toBitVec.setWidth 32 = 8#32 from by decide,
    show (0x1bc#32 : BitVec 32) + 2#32 + 4#32 + 2#32 + 2#32 = 0x1c6#32 from by decide] at heI
  let cI : BioCoreState := { c0 with pc := 0x1c6#32, regs := { c0.regs with
    X5 := c0.regs.X5 * 19#32, X6 := 19#32, X11 := c0.regs.X10, X12 := 8#32 } }
  have ⟨cL, imF, heL, hrL, hagL, hldF, hntF, hnpF, hpcL, hlx1, hlx2, hlx10⟩ :=
    frzPropLoop_exec c0.regs.X10 hLo hHi hAl 8 (by decide) (by decide)
      cI im0 xs (c0.regs.X5 * 19#32)
      (by rw [← hX, readWords_length]) hload hnt hnp rfl rfl (by simp [cI]) rfl (by simpa using hX)
  have hR := coreIoExec_jalr4 2 0x1d6 .x1 cL imF c2Frz_dec.2.2.2.1 hldF hntF hnpF hpcL
  exact ⟨_, imF, (heI.trans heL).trans hR, by simpa using hrL, by simpa using hagL, hldF, hntF,
    hnpF,
    by change cL.regs.X1 &&& ~~~1#32 = _; rw [hlx1], hlx1, hlx2, hlx10⟩

/-- **Core 2 `cswap32` (`0x01d8 -> ret`):** constant-time swap of disjoint `a0[0..7]` and `a1[0..7]`
with mask `s0 (X8)`, advancing `a0 += 32`, `a1 += 32`, preserving `sp, ra`. -/
theorem c2_cswap32_exec (c0 : BioCoreState) (im0 : Imem) (xs ys : List (BitVec 32))
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x01d8#32)
    (hpLo : coreStackBase 2 ≤ c0.regs.X10.toNat) (hpHi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (hpAl : c0.regs.X10.toNat % 4 = 0)
    (hqLo : coreStackBase 2 ≤ c0.regs.X11.toNat) (hqHi : c0.regs.X11.toNat + 32 ≤ 0x1000)
    (hqAl : c0.regs.X11.toNat % 4 = 0)
    (hDisj : c0.regs.X10.toNat + 32 ≤ c0.regs.X11.toNat ∨
      c0.regs.X11.toNat + 32 ≤ c0.regs.X10.toNat)
    (hX : readWords im0 c0.regs.X10 8 = xs) (hY : readWords im0 c0.regs.X11 8 = ys) :
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec 2 c2Cswap32Tr (fun c im => c = c0 ∧ im = im0) (fun c im => c = cF ∧ im = imF) ∧
      readWords imF c0.regs.X10 8 = cswap8 c0.regs.X8 xs ys ∧
      readWords imF c0.regs.X11 8 = cswap8 c0.regs.X8 ys xs ∧
      (∀ w : BitVec 10,
        (w.toNat < c0.regs.X10.toNat / 4 ∨ c0.regs.X10.toNat / 4 + 8 ≤ w.toNat) →
        (w.toNat < c0.regs.X11.toNat / 4 ∨ c0.regs.X11.toNat / 4 + 8 ≤ w.toNat) →
        imF.readWord w = im0.readWord w) ∧
      coreImemLoaded 2 imF ∧ cF.trapped = false ∧ cF.pendingWb = none ∧
      cF.pc = c0.regs.X1 &&& ~~~1#32 ∧ cF.regs.X1 = c0.regs.X1 ∧ cF.regs.X2 = c0.regs.X2 ∧
      cF.regs.X10 = c0.regs.X10 + 32#32 ∧ cF.regs.X11 = c0.regs.X11 + 32#32 := by
  have hI := coreIoExec_of_slBlock4 2 2 0x1d8 [(0x1d8, .imm .addi .x6 .x0 8, 2), (0x1da, .nop, 2)]
    c0 im0 [] c2Frz_dec.2.2.2.2.1 hload hnt hnp hpc (by
      dsimp only [SLBlock4Pre, Mini4Pre, execMini4]; trivial)
  dsimp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg, BioRegs.get, BioRegs.set] at hI
  rcases hI with ⟨heI, _, _, _, _⟩
  simp only [hpc, BitVec.zero_add, show (8 : Int64).toBitVec.setWidth 32 = 8#32 from by decide,
    show (0x1d8#32 : BitVec 32) + 2#32 + 2#32 = 0x1dc#32 from by decide] at heI
  let cI : BioCoreState := { c0 with pc := 0x1dc#32, regs := { c0.regs with X6 := 8#32 } }
  have ⟨cL, imF, heL, hrP, hrQ, hag, hldF, hntF, hnpF, hpcL, hlx1, hlx2, hlx10, hlx11⟩ :=
    cswapLoop_exec c0.regs.X10 c0.regs.X11 c0.regs.X8 hpLo hpHi hpAl hqLo hqHi hqAl hDisj 8
      (by decide) (by decide) cI im0 xs ys (by rw [← hX, readWords_length]) (by
        rw [← hY, readWords_length])
      hload hnt hnp rfl rfl rfl (by simp [cI]) (by simp [cI]) (by simpa using hX) (by
        simpa using hY)
  have hR := coreIoExec_jalr4 2 0x1f8 .x1 cL imF c2Frz_dec.2.2.2.2.2.2.2.1 hldF hntF hnpF hpcL
  exact ⟨_, imF, (heI.trans heL).trans hR, by simpa using hrP, by simpa using hrQ,
    fun w hp hq => hag w (by simpa using hp) (by simpa using hq),
    hldF, hntF, hnpF, by change cL.regs.X1 &&& ~~~1#32 = _; rw [hlx1], hlx1, hlx2, hlx10, hlx11⟩

private theorem freezePass1_append_one (l : List (BitVec 32)) (z cin : BitVec 32) :
    (freezePass1 (l ++ [z]) cin).1 = (freezePass1 l cin).1 ++ [z + (freezePass1 l cin).2] := by
  induction l generalizing cin with
  | nil => simp [freezePass1]
  | cons a t ih => simp [freezePass1, ih]

private theorem pre_c2Frz1A (c0 : BioCoreState) (im0 : Imem) (k : Int64) (sp1 : BitVec 32)
    (hsp1 : c0.regs.X2 + k.toBitVec.setWidth 32 = sp1) (hs : isCoreStackAddr 2 (sp1 + 32#32)) :
    SLBlock4Pre 2 [(0x1fc, .imm .addi .x2 .x2 k, 4), (0x200, .sw .x1 .x2 32, 2)] c0 im0 [] := by
  have h32 : (32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
  simp only [SLBlock4Pre, Mini4Pre, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, hsp1, h32]
  exact ⟨trivial, hs, trivial⟩

private theorem eval_c2Frz1A (c0 : BioCoreState) (im0 : Imem) (hpc : c0.pc = 0x1fc#32)
    (k : Int64) (sp1 : BitVec 32) (hsp1 : c0.regs.X2 + k.toBitVec.setWidth 32 = sp1) :
    evalSLBlock4 [(0x1fc, .imm .addi .x2 .x2 k, 4), (0x200, .sw .x1 .x2 32, 2)] c0 im0 [] =
      ({ c0 with pc := 0x202#32, regs := { c0.regs with X2 := sp1 } },
       im0.writeWord ((sp1 + 32#32).extractLsb' 2 10) c0.regs.X1,
       [], [(0x1fc#32, BioIoOp.pure), (0x200#32, .pure)]) := by
  have h32 : (32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
  have hpc2 : (0x1fc#32 : BitVec 32) + 4#32 + 2#32 = 0x202#32 := by decide
  simp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg, BioRegs.get, BioRegs.set,
    hsp1, h32, hpc, hpc2]

private theorem pre_c2Frz3 (c3 : BioCoreState) (im3 : Imem) (k : Int64) (addr : BitVec 32)
    (haddr : c3.regs.X4 + k.toBitVec.setWidth 32 = addr) (hs : isCoreStackAddr 2 addr) :
    SLBlock4Pre 2 [(0x232, .imm .srai .x8 .x14 31, 4), (0x236, .imm .slli .x14 .x14 1, 2),
      (0x238, .imm .srli .x14 .x14 1, 2), (0x23a, .sw .x14 .x4 k, 4),
      (0x23e, .bin .add .x11 .x0 .x2, 2)] c3 im3 [] := by
  simp only [SLBlock4Pre, Mini4Pre, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, haddr]
  exact ⟨trivial, trivial, trivial, hs, trivial, trivial⟩

private theorem eval_c2Frz3 (c3 : BioCoreState) (im3 : Imem) (hpc : c3.pc = 0x232#32)
    (k : Int64) (last addr : BitVec 32)
    (hx14 : c3.regs.X14 = last) (haddr : c3.regs.X4 + k.toBitVec.setWidth 32 = addr) :
    evalSLBlock4 [(0x232, .imm .srai .x8 .x14 31, 4), (0x236, .imm .slli .x14 .x14 1, 2),
        (0x238, .imm .srli .x14 .x14 1, 2), (0x23a, .sw .x14 .x4 k, 4),
        (0x23e, .bin .add .x11 .x0 .x2, 2)] c3 im3 [] =
      ({ c3 with pc := 0x240#32, regs := { c3.regs with
          X8 := last.sshiftRight 31, X11 := c3.regs.X2,
          X14 := (last <<< 1).ushiftRight 1 } },
       im3.writeWord (addr.extractLsb' 2 10) ((last <<< 1).ushiftRight 1),
       [], [(0x232#32, BioIoOp.pure), (0x236#32, .pure), (0x238#32, .pure),
         (0x23a#32, .pure), (0x23e#32, .pure)]) := by
  have hpc2 : (0x232#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 = 0x240#32 := by decide
  simp only [evalSLBlock4, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg, BioRegs.get,
    BioRegs.set, hx14, haddr, hpc, hpc2, BitVec.zero_add,
    show (31 : Int64).toBitVec.toNat = 31 from rfl, show (1 : Int64).toBitVec.toNat = 1 from rfl]

private theorem pre_c2Frz4 (c5 : BioCoreState) (im5 : Imem) (k : Int64)
    (hl : isLocalWordAddr (c5.regs.X2 + 32#32)) :
    SLBlock4Pre 2 [(0x242, .imm .addi .x10 .x10 k, 2), (0x244, .lw .x1 .x2 32, 2),
      (0x246, .imm .addi .x2 .x2 36, 4)] c5 im5 [] := by
  have h32 : (32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
  simp only [SLBlock4Pre, Mini4Pre, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, h32]
  exact ⟨trivial, hl, trivial, trivial⟩

private theorem eval_c2Frz4 (c5 : BioCoreState) (im5 : Imem) (hpc : c5.pc = 0x242#32)
    (k : Int64) (ra0 sp0 a0 : BitVec 32)
    (hra : im5.readWord ((c5.regs.X2 + 32#32).extractLsb' 2 10) = ra0)
    (hsp : c5.regs.X2 + 36#32 = sp0)
    (ha0 : c5.regs.X10 + k.toBitVec.setWidth 32 = a0) :
    evalSLBlock4 [(0x242, .imm .addi .x10 .x10 k, 2), (0x244, .lw .x1 .x2 32, 2),
        (0x246, .imm .addi .x2 .x2 36, 4)] c5 im5 [] =
      ({ c5 with pc := 0x24a#32, regs := { c5.regs with X1 := ra0, X2 := sp0, X10 := a0 } },
       im5, [], [(0x242#32, BioIoOp.pure), (0x244#32, .pure), (0x246#32, .pure)]) := by
  have h32 : (32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
  have h36 : (36 : Int64).toBitVec.setWidth 32 = 36#32 := by decide
  have hpc2 : (0x242#32 : BitVec 32) + 2#32 + 2#32 + 4#32 = 0x24a#32 := by decide
  simp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg, BioRegs.get, BioRegs.set,
    hra, hsp, ha0, h32, h36, hpc, hpc2]

private theorem c2_fe_freeze_part1 (c0 : BioCoreState) (im0 : Imem)
    (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 32)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x01fc#32)
    (hspLo : coreStackBase 2 + 36 ≤ c0.regs.X2.toNat) (hspHi : c0.regs.X2.toNat ≤ 0x1000)
    (hspAl : c0.regs.X2.toNat % 4 = 0)
    (haLo : coreStackBase 2 ≤ c0.regs.X10.toNat) (haHi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (haAl : c0.regs.X10.toNat % 4 = 0)
    (hDisj : c0.regs.X10.toNat + 32 ≤ c0.regs.X2.toNat - 36 ∨ c0.regs.X2.toNat ≤ c0.regs.X10.toNat)
    (hX : readWords im0 c0.regs.X10 8 = [x0, x1, x2, x3, x4, x5, x6, x7]) :
    ∃ (c2 : BioCoreState) (im2 : Imem),
      CoreIoExec 2 (purePcs ([0x1fc, 0x200, 0x202, 0x204, 0x208, 0x20a, 0x20c,
        0x20e].map (BitVec.ofNat 32)) ++
        c2FrzPropTr) (fun c im => c = c0 ∧ im = im0) (fun c im => c = c2 ∧ im = im2) ∧
      readWords im2 c0.regs.X10 8 =
        (freezePass1 [x0, x1, x2, x3, x4, x5, x6] (x7.ushiftRight 31 * 19#32)).1 ++
          [(x7 <<< 1).ushiftRight 1 + (freezePass1 [x0, x1, x2, x3, x4, x5,
            x6] (x7.ushiftRight 31 * 19#32)).2] ∧
      im2.readWord ((c0.regs.X2 + 0xffffffdc#32 + 32#32).extractLsb' 2 10) = c0.regs.X1 ∧
      (∀ w : BitVec 10,
        (w.toNat < c0.regs.X10.toNat / 4 ∨ c0.regs.X10.toNat / 4 + 8 ≤ w.toNat) →
        w.toNat ≠ c0.regs.X2.toNat / 4 - 1 → im2.readWord w = im0.readWord w) ∧
      coreImemLoaded 2 im2 ∧ c2.trapped = false ∧ c2.pendingWb = none ∧
      c2.pc = 0x210#32 ∧ c2.regs.X2 = c0.regs.X2 + 0xffffffdc#32 ∧ c2.regs.X10 = c0.regs.X10 := by
  have hm36 : (-36 : Int64).toBitVec.setWidth 32 = 0xffffffdc#32 := by decide
  have hspSub : (c0.regs.X2 + 0xffffffdc#32).toNat = c0.regs.X2.toNat - 36 := by
    have hm : (0xffffffdc#32 : BitVec 32).toNat = 2 ^ 32 - 36 := by decide
    rw [BitVec.toNat_add, hm]; omega
  obtain ⟨sp1, hsp1⟩ : ∃ sp1 : BitVec 32, sp1 = c0.regs.X2 + 0xffffffdc#32 := ⟨_, rfl⟩
  have hsp1Nat : sp1.toNat = c0.regs.X2.toNat - 36 := hsp1 ▸ hspSub
  have hsp1Al : sp1.toNat % 4 = 0 := by omega
  have hr7 : im0.readWord ((c0.regs.X10 + 28#32).extractLsb' 2 10) = x7 :=
    readWord_of_readWords hX haHi haAl 7 (by decide)
  have h28 : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
  have h1a := coreIoExec_of_slBlock4 2 2 0x1fc c2Frz1AOps c0 im0 [] c2Frz_dec.2.2.2.2.2.2.2.2.1
    hload hnt hnp hpc (pre_c2Frz1A c0 im0 (-36) sp1 (by rw [hm36, ← hsp1])
      (isCoreStackAddr_add (p := sp1) (k := 32) (by omega) (by omega) hsp1Al (by decide)))
  let im0a := im0.writeWord ((sp1 + 32#32).extractLsb' 2 10) c0.regs.X1
  let c0a : BioCoreState := { c0 with pc := 0x202#32, regs := { c0.regs with X2 := sp1 } }
  have heq1a : evalSLBlock4 c2Frz1AOps c0 im0 [] =
      (c0a, im0a, [], [(0x1fc#32, BioIoOp.pure), (0x200#32, .pure)]) :=
    eval_c2Frz1A c0 im0 hpc (-36) sp1 (by rw [hm36, ← hsp1])
  rw [heq1a] at h1a
  dsimp only at h1a
  have he1a := h1a.1
  have hld1a := h1a.2.1
  have h1b := coreIoExec_of_slBlock4 2 5 0x202 c2Frz1BOps c0a im0a [] c2Frz_dec.2.2.2.2.2.2.2.2.2.1
    hld1a hnt hnp rfl (by
      dsimp only [SLBlock4Pre, c2Frz1BOps, Mini4Pre, execMini4, getSReg, setSReg, BioRegs.get,
        BioRegs.set, c0a]
      rw [h28]
      exact ⟨isLocalWordAddr_add (k := 28) (by omega) haAl (by decide), trivial, trivial, trivial,
        isCoreStackAddr_add (k := 28) haLo (by omega) haAl (by decide), trivial⟩)
  have he1b := h1b.1
  have hld1 := h1b.2.1
  dsimp only [evalSLBlock4, c2Frz1BOps, execMini4, evalImmOp4, getSReg, setSReg, BioRegs.get,
    BioRegs.set, c0a] at he1b hld1
  have hneSpA7 : (c0.regs.X10 + 28#32).extractLsb' 2 10 ≠ (sp1 + 32#32).extractLsb' 2 10 :=
    writeWord_idx_ne (i := 7) (j := 8) (by omega) haAl (by omega) hsp1Al
      (by rcases hDisj with h | h <;> omega)
  have hr7' : im0a.readWord ((c0.regs.X10 + 28#32).extractLsb' 2 10) = x7 := by
    simp only [im0a, readWord_writeWord_ite, beq_false_of_ne hneSpA7, Bool.false_eq_true,
      ↓reduceIte, hr7]
  simp only [h28, hr7', show (31 : Int64).toBitVec.toNat = 31 from rfl,
    show (1 : Int64).toBitVec.toNat = 1 from rfl,
    show (0x202#32 : BitVec 32) + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 =
      0x20e#32 from by decide] at he1b hld1
  have he1 := he1a.trans he1b
  let hi7 := (x7 <<< 1).ushiftRight 1
  let im1 := im0a.writeWord ((c0.regs.X10 + 28#32).extractLsb' 2 10) hi7
  let c1 : BioCoreState := { c0 with pc := 0x20e#32, regs := { c0.regs with
    X2 := sp1, X5 := x7.ushiftRight 31, X15 := hi7 } }
  have hJ1 := coreIoExec_jal4_tgt 2 0x20e .x1 (-82) 2 0x210#32 0x1bc#32 c1 im1
    c2Frz_dec.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld1 hnt hnp rfl
  let c1b : BioCoreState := { setSReg c1 .x1 0x210#32 with pc := 0x1bc#32 }
  have hX1 : readWords im1 c0.regs.X10 8 = [x0, x1, x2, x3, x4, x5, x6, hi7] := by
    have hR : ∀ k (hk : k <
      7), im1.readWord ((c0.regs.X10 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
        [x0, x1, x2, x3, x4, x5, x6, x7][k]'(by simp; omega) := fun k hk => by
      have hn1 := writeWord_idx_ne (p := c0.regs.X10) (q := c0.regs.X10) (i := k) (j := 7) (by
        omega) haAl (by omega) haAl (by omega)
      have hn2 := writeWord_idx_ne (p := c0.regs.X10) (q := sp1) (i := k) (j :=
        8) (by omega) haAl (by omega) hsp1Al (by rcases hDisj with h | h <;> omega)
      simp only [im1, im0a, readWord_writeWord_ite, beq_false_of_ne hn1, beq_false_of_ne hn2,
        Bool.false_eq_true, ↓reduceIte]
      exact readWord_of_readWords hX haHi haAl k (by omega)
    have hLoop : ∀ n (hn : n ≤ 8),
        readWords im1 (c0.regs.X10 + BitVec.ofNat 32 (4 * (8 - n))) n =
        [x0, x1, x2, x3, x4, x5, x6, hi7].drop (8 - n) := by
      intro n hn; induction n with
      | zero => rfl
      | succ m ih =>
        unfold readWords
        have ha : c0.regs.X10 + BitVec.ofNat 32 (4 * (8 - (m + 1))) + 4#32 =
          c0.regs.X10 + BitVec.ofNat 32 (4 * (8 - m)) := by
          rw [BitVec.add_assoc]; exact congrArg (c0.regs.X10 + ·) (by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega)
        rw [ha, ih (by omega)]
        cases m with
        | zero => simp [im1, readWord_writeWord_ite]
        | succ m' =>
          rw [hR (8 - (m' + 2)) (by omega)]
          have hcc : m' = 0 ∨ m' = 1 ∨ m' = 2 ∨ m' = 3 ∨ m' = 4 ∨ m' = 5 ∨ m' = 6 := by omega
          rcases hcc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have h8 := hLoop 8 (Nat.le_refl _)
    have hz : c0.regs.X10 + BitVec.ofNat 32 (4 * (8 - 8)) = c0.regs.X10 := by simp
    rw [hz] at h8; exact h8
  obtain ⟨c2, im2, heP1, hrP1, hag12, hld2, hnt2, hnp2, hpc2, _, h2x2, h2x10⟩ :=
    c2_frz_mul19_prop_exec c1b im1 [x0, x1, x2, x3, x4, x5, x6,
      hi7] hld1 hnt hnp rfl haLo haHi haAl hX1
  dsimp only [c1b, setSReg, BioRegs.set, c1] at hrP1 hag12 hpc2 h2x2 h2x10
  have hp1Eq : (freezePass1 [x0, x1, x2, x3, x4, x5, x6, hi7] (x7.ushiftRight 31 * 19#32)).1 =
      (freezePass1 [x0, x1, x2, x3, x4, x5, x6] (x7.ushiftRight 31 * 19#32)).1 ++
        [hi7 + (freezePass1 [x0, x1, x2, x3, x4, x5, x6] (x7.ushiftRight 31 * 19#32)).2] :=
    freezePass1_append_one [x0, x1, x2, x3, x4, x5, x6] hi7 (x7.ushiftRight 31 * 19#32)
  have htr : ((([(0x1fc#32, BioIoOp.pure), (0x200#32, .pure)] ++
      [(0x202#32, .pure), (0x204#32, .pure), (0x208#32, .pure), (0x20a#32, .pure),
        (0x20c#32, .pure)]) ++
      [(0x20e#32, .pure)]) ++ c2FrzPropTr) =
      purePcs ([0x1fc, 0x200, 0x202, 0x204, 0x208, 0x20a, 0x20c, 0x20e].map (BitVec.ofNat 32)) ++
        c2FrzPropTr := by
    generalize c2FrzPropTr = t; rfl
  refine ⟨c2, im2, htr ▸ (he1.trans hJ1).trans heP1, hp1Eq ▸ hrP1, ?_, ?_, hld2, hnt2, hnp2,
    by rw [hpc2]; decide, h2x2.trans hsp1, h2x10⟩
  · have hi : ((sp1 + 32#32).extractLsb' 2 10).toNat = sp1.toNat / 4 + 8 :=
      bv32_idx_add_k sp1 8 (by omega) hsp1Al
    rw [← hsp1, hag12 _ (hDisj.elim (fun h => .inr (by omega)) (fun h => .inl (by omega)))]
    simp only [im1, im0a, readWord_writeWord_ite, beq_false_of_ne (Ne.symm hneSpA7),
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  · intro w hwa hws
    rw [hag12 w hwa]
    have hnA : w ≠ (c0.regs.X10 + 28#32).extractLsb' 2 10 := fun h => by
      have ht := congrArg BitVec.toNat h
      rw [bv32_idx_add_k c0.regs.X10 7 (by omega) haAl] at ht; omega
    have hnS : w ≠ (sp1 + 32#32).extractLsb' 2 10 := fun h => by
      have ht := congrArg BitVec.toNat h
      rw [bv32_idx_add_k sp1 8 (by omega) hsp1Al] at ht; omega
    simp only [im1, im0a, readWord_writeWord_ite, beq_false_of_ne hnA, beq_false_of_ne hnS,
      Bool.false_eq_true, ↓reduceIte]

private theorem c2_fe_freeze_part2 (c2 : BioCoreState) (im2 : Imem)
    (p1 : List (BitVec 32)) (ra0 sp0 : BitVec 32)
    (hp1Len : p1.length = 8)
    (hload : coreImemLoaded 2 im2) (hnt : c2.trapped = false) (hnp : c2.pendingWb = none)
    (hpc : c2.pc = 0x210#32)
    (hspLo : coreStackBase 2 + 36 ≤ sp0.toNat) (hspHi : sp0.toNat ≤ 0x1000) (hspAl : sp0.toNat % 4 =
      0)
    (h2sp : c2.regs.X2 = sp0 + 0xffffffdc#32)
    (haLo : coreStackBase 2 ≤ c2.regs.X10.toNat) (haHi : c2.regs.X10.toNat + 32 ≤ 0x1000)
    (haAl : c2.regs.X10.toNat % 4 = 0)
    (hDisj : c2.regs.X10.toNat + 32 ≤ sp0.toNat - 36 ∨ sp0.toNat ≤ c2.regs.X10.toNat)
    (hrP1 : readWords im2 c2.regs.X10 8 = p1)
    (hra2 : im2.readWord ((c2.regs.X2 + 32#32).extractLsb' 2 10) = ra0) :
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec 2
        (purePcs (([0x210, 0x212, 0x214, 0x216] ++
          (List.replicate 8 [0x218, 0x21c, 0x220, 0x224, 0x228, 0x22a, 0x22c, 0x22e]).flatten ++
          [0x232, 0x236, 0x238, 0x23a, 0x23e, 0x240]).map (BitVec.ofNat 32)) ++
         c2Cswap32Tr ++ purePcs ([0x242, 0x244, 0x246, 0x24a].map (BitVec.ofNat 32)))
        (fun c im => c = c2 ∧ im = im2) (fun c im => c = cF ∧ im = imF) ∧
      readWords imF c2.regs.X10 8 =
        cswap8 (((freezePass1 p1 19#32).1.getD 7 0#32).sshiftRight 31) p1
          ((freezePass1 p1 19#32).1.take 7 ++
            [(((freezePass1 p1 19#32).1.getD 7 0#32) <<< 1).ushiftRight 1]) ∧
      (∀ w : BitVec 10,
        (w.toNat < c2.regs.X10.toNat / 4 ∨ c2.regs.X10.toNat / 4 + 8 ≤ w.toNat) →
        (w.toNat < sp0.toNat / 4 - 9 ∨ sp0.toNat / 4 - 1 ≤ w.toNat) →
        imF.readWord w = im2.readWord w) ∧
      coreImemLoaded 2 imF ∧ cF.trapped = false ∧ cF.pendingWb = none ∧
      cF.pc = ra0 &&& ~~~1#32 ∧ cF.regs.X1 = ra0 ∧ cF.regs.X2 = sp0 ∧
      cF.regs.X10 = c2.regs.X10 := by
  obtain ⟨sp1, hsp1⟩ : ∃ sp1 : BitVec 32, sp1 = sp0 + 0xffffffdc#32 := ⟨_, rfl⟩
  have hsp1Nat : sp1.toNat = sp0.toNat - 36 := by
    rw [hsp1]
    have hm : (0xffffffdc#32 : BitVec 32).toNat = 2 ^ 32 - 36 := by decide
    rw [BitVec.toNat_add, hm]; omega
  have hsp1Al : sp1.toNat % 4 = 0 := by omega
  have hsp1_36 : sp1 + 36#32 = sp0 := by
    rw [hsp1, BitVec.add_assoc, show (0xffffffdc#32 : BitVec 32) + 36#32 = 0#32 from by decide,
      BitVec.add_zero]
  have h2sp' : c2.regs.X2 = sp1 := h2sp.trans hsp1.symm
  have hm32 : (-32 : Int64).toBitVec.setWidth 32 = 0xffffffe0#32 := by decide
  have hm4 : (-4 : Int64).toBitVec.setWidth 32 = 0xfffffffc#32 := by decide
  have h2I := coreIoExec_of_slBlock4 2 4 0x210 c2Frz2InitOps c2 im2 []
    c2Frz_dec.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt hnp hpc (by
      dsimp only [SLBlock4Pre, c2Frz2InitOps, Mini4Pre, execMini4]; trivial)
  have he2I := h2I.1
  dsimp only [evalSLBlock4, c2Frz2InitOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at he2I
  simp only [hpc, BitVec.zero_add,
    show (19 : Int64).toBitVec.setWidth 32 = 19#32 from by decide,
    show (8 : Int64).toBitVec.setWidth 32 = 8#32 from by decide,
    show (0x210#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0x218#32 from by decide] at he2I
  let c2b : BioCoreState := { c2 with pc := 0x218#32, regs := { c2.regs with
    X3 := c2.regs.X10, X4 := c2.regs.X2, X5 := 19#32, X6 := 8#32 } }
  obtain ⟨c3, im3, he2L, hrP2raw, hag23, hld3, hnt3, hnp3, hpc3, _, h3x2, h3x4, h3x10, h3x14⟩ :=
    frz2Loop_exec c2.regs.X10 sp1 haHi haAl (by omega) (by omega) hsp1Al
      (by rcases hDisj with h | h <;> omega) 8 (by decide) (by decide) c2b im2 p1 19#32 hp1Len
      hload hnt hnp rfl (by simp [c2b]) (by simp [c2b, h2sp']) rfl rfl (by simpa using hrP1)
  dsimp only [c2b] at h3x2 h3x10
  simp only [show (8 - 8 : Nat) = 0 from rfl, Nat.mul_zero, BitVec.add_zero] at hrP2raw hag23
  have hx4m4 : c3.regs.X4 + 0xfffffffc#32 = sp1 + 28#32 := by rw [h3x4, BitVec.add_assoc]; rfl
  have h3 := coreIoExec_of_slBlock4 2 5 0x232 c2Frz3Ops c3 im3 []
    c2Frz_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld3 hnt3 hnp3 hpc3
    (pre_c2Frz3 c3 im3 (-4) (sp1 + 28#32) (by rw [hm4]; exact hx4m4)
      (isCoreStackAddr_add (k := 28) (by omega) (by omega) hsp1Al (by decide)))
  let p2raw := (freezePass1 p1 19#32).1
  have hp2rawLen : p2raw.length = 8 := by dsimp only [p2raw]; rw [← hrP2raw, readWords_length]
  have ⟨z0, z1, z2, z3, z4, z5, z6, z7, hp2c⟩ :
      ∃ z0 z1 z2 z3 z4 z5 z6 z7, p2raw = [z0, z1, z2, z3, z4, z5, z6, z7] := by
    generalize p2raw = l at hp2rawLen
    match l, hp2rawLen with
    | [z0, z1, z2, z3, z4, z5, z6, z7], _ => exact ⟨z0, z1, z2, z3, z4, z5, z6, z7, rfl⟩
  have hlastEq : p2raw.getLastD 0#32 = p2raw.getD 7 0#32 := by rw [hp2c]; rfl
  let last := p2raw.getD 7 0#32
  have hx14Last : c3.regs.X14 = last := h3x14.trans hlastEq
  have hx2sp1 : c3.regs.X2 = sp1 := h3x2.trans h2sp'
  let im4 := im3.writeWord ((sp1 + 28#32).extractLsb' 2 10) ((last <<< 1).ushiftRight 1)
  let c4 : BioCoreState := { c3 with pc := 0x240#32, regs := { c3.regs with
    X8 := last.sshiftRight 31, X11 := c3.regs.X2, X14 := (last <<< 1).ushiftRight 1 } }
  have heq3 : evalSLBlock4 c2Frz3Ops c3 im3 [] =
      (c4, im4, [], [(0x232#32, BioIoOp.pure), (0x236#32, .pure), (0x238#32, .pure),
        (0x23a#32, .pure), (0x23e#32, .pure)]) :=
    eval_c2Frz3 c3 im3 hpc3 (-4) last (sp1 + 28#32) hx14Last (by rw [hm4]; exact hx4m4)
  rw [heq3] at h3
  dsimp only at h3
  have he3 := h3.1
  have hld4 := h3.2.1
  have hJ2 := coreIoExec_jal4_tgt 2 0x240 .x1 (-104) 2 0x242#32 0x1d8#32 c4 im4
    c2Frz_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld4 hnt3 hnp3 rfl
  let c4b : BioCoreState := { setSReg c4 .x1 0x242#32 with pc := 0x1d8#32 }
  have hag34 : imemAgreeOutside im3 im4 (sp1.toNat / 4 + 7) (sp1.toNat / 4 + 8) := by
    have hi := bv32_idx_add_k sp1 7 (by omega) hsp1Al
    change ((sp1 + 28#32).extractLsb' 2 10).toNat = sp1.toNat / 4 + 7 at hi
    exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have hP1_4 : readWords im4 c2.regs.X10 8 = p1 := by
    rw [readWords_eq_of_agreeOutside hag34 haHi haAl
          (hDisj.elim (fun h => .inl (by omega)) (fun h => .inr (by omega))),
      readWords_eq_of_agreeOutside hag23 haHi haAl
          (hDisj.elim (fun h => .inl (by omega)) (fun h => .inr (by omega)))]
    exact hrP1
  let p2 := p2raw.take 7 ++ [(last <<< 1).ushiftRight 1]
  have hP2_4 : readWords im4 sp1 8 = p2 := by
    have hLoop : ∀ n (hn : n ≤ 8),
        readWords im4 (sp1 + BitVec.ofNat 32 (4 * (8 - n))) n = p2.drop (8 - n) := by
      intro n hn; induction n with
      | zero => simp [readWords, p2, hp2rawLen]
      | succ m ih =>
        unfold readWords
        have ha : sp1 + BitVec.ofNat 32 (4 * (8 - (m + 1))) + 4#32 =
          sp1 + BitVec.ofNat 32 (4 * (8 - m)) := by
          rw [BitVec.add_assoc]
          exact congrArg (sp1 + ·) (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega)
        rw [ha, ih (by omega)]
        cases m with
        | zero =>
          simp only [im4, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte, p2, hp2c]
          rfl
        | succ m' =>
          have hn7 := writeWord_idx_ne (p := sp1) (q := sp1) (i := 8 - (m' + 2)) (j := 7) (by
            omega) hsp1Al (by omega) hsp1Al (by omega)
          simp only [im4, readWord_writeWord_ite, beq_false_of_ne hn7, Bool.false_eq_true,
            ↓reduceIte]
          rw [readWord_of_readWords hrP2raw (by omega) hsp1Al (8 - (m' + 2)) (by omega)]
          change p2raw[8 - (m' + 2)] :: _ = _
          simp only [p2, hp2c]
          have hcc : m' = 0 ∨ m' = 1 ∨ m' = 2 ∨ m' = 3 ∨ m' = 4 ∨ m' = 5 ∨ m' = 6 := by omega
          rcases hcc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have h8 := hLoop 8 (Nat.le_refl _)
    have hz : sp1 + BitVec.ofNat 32 (4 * (8 - 8)) = sp1 := by simp
    rw [hz] at h8; exact h8
  have hx10eq : c4b.regs.X10 = c2.regs.X10 := h3x10
  have hx11eq : c4b.regs.X11 = sp1 := hx2sp1
  obtain ⟨c5, im5, heSw, hrSw, _, hag45, hld5, hnt5, hnp5, hpc5, _, h5x2, h5x10, _⟩ :=
    c2_cswap32_exec c4b im4 p1 p2 hld4 hnt3 hnp3 rfl (by rw [hx10eq]; exact haLo) (by
      rw [hx10eq]; exact haHi)
      (by rw [hx10eq]; exact haAl) (by rw [hx11eq]; omega) (by rw [hx11eq]; omega) (by
        rw [hx11eq]; exact hsp1Al)
      (by rw [hx10eq, hx11eq]; rcases hDisj with h | h <;> omega) (by rw [hx10eq]; exact hP1_4) (by
        rw [hx11eq]; exact hP2_4)
  dsimp only [c4b, setSReg, BioRegs.set, c4] at hrSw hag45 hpc5 h5x2 h5x10
  have hpc242 : c5.pc = 0x242#32 := by rw [hpc5]; decide
  have h5x2sp1 : c5.regs.X2 = sp1 := h5x2.trans hx2sp1
  have h5x10a : c5.regs.X10 = c2.regs.X10 + 32#32 := by rw [h5x10, h3x10]
  have h4b := coreIoExec_of_slBlock4 2 3 0x242 c2Frz4Ops c5 im5 []
    c2Frz_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld5 hnt5 hnp5 hpc242
    (pre_c2Frz4 c5 im5 (-32) (by
      rw [h5x2sp1]; exact isLocalWordAddr_add (k := 32) (by omega) hsp1Al (by decide)))
  have hra5 : im5.readWord ((c5.regs.X2 + 32#32).extractLsb' 2 10) = ra0 := by
    rw [h5x2sp1]
    have hi : ((sp1 + 32#32).extractLsb' 2 10).toNat = sp1.toNat / 4 + 8 := bv32_idx_add_k sp1 8 (by
      omega) hsp1Al
    rw [hag45 _ (by
      rw [h3x10]; exact hDisj.elim (fun h => .inr (by omega)) (fun h => .inl (by omega)))
      (by rw [hx2sp1]; exact .inr (by omega)),
      hag34 _ (.inr (by omega)), hag23 _ (.inr (by omega)), ← h2sp']
    exact hra2
  have ha0back : c5.regs.X10 + 0xffffffe0#32 = c2.regs.X10 := by
    rw [h5x10a, BitVec.add_assoc, show (32#32 : BitVec 32) + 0xffffffe0#32 = 0#32 from by decide,
      BitVec.add_zero]
  have hspback : c5.regs.X2 + 36#32 = sp0 := by rw [h5x2sp1, hsp1_36]
  let cPre : BioCoreState := { c5 with pc := 0x24a#32, regs := { c5.regs with
    X1 := ra0, X2 := sp0, X10 := c2.regs.X10 } }
  have heq4b : evalSLBlock4 c2Frz4Ops c5 im5 [] =
      (cPre, im5, [], [(0x242#32, BioIoOp.pure), (0x244#32, .pure), (0x246#32, .pure)]) :=
    eval_c2Frz4 c5 im5 hpc242 (-32) ra0 sp0 c2.regs.X10 hra5 hspback (by rw [hm32]; exact ha0back)
  rw [heq4b] at h4b
  dsimp only at h4b
  have he4b := h4b.1
  have hRet := coreIoExec_jalr4 2 0x24a .x1 cPre im5 c2Frz_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    hld5 hnt5 hnp5 rfl
  dsimp only [getSReg, BioRegs.get, cPre] at hRet
  have hFull := ((((he2I.trans he2L).trans (he3.trans hJ2)).trans heSw).trans he4b).trans hRet
  have htr : (((([(0x210#32, BioIoOp.pure), (0x212#32, .pure), (0x214#32, .pure), (0x216#32,
    .pure)] ++
      purePcs ((List.replicate 8 [0x218, 0x21c, 0x220, 0x224, 0x228, 0x22a, 0x22c,
        0x22e]).flatten.map (BitVec.ofNat 32))) ++
      ([(0x232#32, .pure), (0x236#32, .pure), (0x238#32, .pure), (0x23a#32, .pure),
        (0x23e#32, .pure)] ++ [(0x240#32, .pure)])) ++
      c2Cswap32Tr) ++ [(0x242#32, .pure), (0x244#32, .pure), (0x246#32, .pure)]) ++
        [(0x24a#32, .pure)] =
      purePcs (([0x210, 0x212, 0x214, 0x216] ++
        (List.replicate 8 [0x218, 0x21c, 0x220, 0x224, 0x228, 0x22a, 0x22c, 0x22e]).flatten ++
        [0x232, 0x236, 0x238, 0x23a, 0x23e, 0x240]).map (BitVec.ofNat 32)) ++
       c2Cswap32Tr ++ purePcs ([0x242, 0x244, 0x246, 0x24a].map (BitVec.ofNat 32)) := by
    generalize c2Cswap32Tr = t2
    generalize (List.replicate 8 [0x218, 0x21c, 0x220, 0x224, 0x228, 0x22a, 0x22c, 0x22e]).flatten =
      r8
    simp only [purePcs, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append]
  refine ⟨{ cPre with pc := ra0 &&& ~~~1#32 }, im5, htr ▸ hFull, by rw [← hx10eq]; exact hrSw,
    fun w hwa hwsp => ?_, hld5, hnt5, hnp5, rfl, rfl, rfl, rfl⟩
  rw [hag45 w (by rw [h3x10]; exact hwa)
      (by rw [hx2sp1]; exact hwsp.elim (fun h => .inl (by omega)) (fun h => .inr (by omega))),
    hag34 w (hwsp.elim (fun h => .inl (by omega)) (fun h => .inr (by omega))),
    hag23 w (hwsp.elim (fun h => .inl (by omega)) (fun h => .inr (by omega)))]

private theorem feFreeze8_eq_cswap (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 32) :
    let fp1 := freezePass1 [x0, x1, x2, x3, x4, x5, x6] (x7.ushiftRight 31 * 19#32)
    let p1 := fp1.1 ++ [(x7 <<< 1).ushiftRight 1 + fp1.2]
    let p2raw := (freezePass1 p1 19#32).1
    let last := p2raw.getD 7 0#32
    cswap8 (last.sshiftRight 31) p1 (p2raw.take 7 ++ [(last <<< 1).ushiftRight 1]) =
      feFreeze8 [x0, x1, x2, x3, x4, x5, x6, x7] := by
  dsimp only [feFreeze8, cswap8]

/-- **Core 2 `fe_freeze` (`0x01fc -> ret`):** canonical in-place reduction `a0[0..7] -> feFreeze8
xs`
using 36 bytes of stack `[sp-36 .. sp)` (disjoint from `a0[0..32)`). Preserves `a0, sp, ra`. -/
theorem c2_fe_freeze_exec (c0 : BioCoreState) (im0 : Imem) (xs : List (BitVec 32))
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x01fc#32)
    (hspLo : coreStackBase 2 + 36 ≤ c0.regs.X2.toNat) (hspHi : c0.regs.X2.toNat ≤ 0x1000)
    (hspAl : c0.regs.X2.toNat % 4 = 0)
    (haLo : coreStackBase 2 ≤ c0.regs.X10.toNat) (haHi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (haAl : c0.regs.X10.toNat % 4 = 0)
    (hDisj : c0.regs.X10.toNat + 32 ≤ c0.regs.X2.toNat - 36 ∨ c0.regs.X2.toNat ≤ c0.regs.X10.toNat)
    (hX : readWords im0 c0.regs.X10 8 = xs) :
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec 2 c2FeFreezeTr (fun c im => c = c0 ∧ im = im0) (fun c im => c = cF ∧ im = imF) ∧
      readWords imF c0.regs.X10 8 = feFreeze8 xs ∧
      (∀ w : BitVec 10,
        (w.toNat < c0.regs.X10.toNat / 4 ∨ c0.regs.X10.toNat / 4 + 8 ≤ w.toNat) →
        (w.toNat < c0.regs.X2.toNat / 4 - 9 ∨ c0.regs.X2.toNat / 4 ≤ w.toNat) →
        imF.readWord w = im0.readWord w) ∧
      coreImemLoaded 2 imF ∧ cF.trapped = false ∧ cF.pendingWb = none ∧
      cF.pc = c0.regs.X1 &&& ~~~1#32 ∧ cF.regs.X1 = c0.regs.X1 ∧ cF.regs.X2 = c0.regs.X2 ∧
      cF.regs.X10 = c0.regs.X10 := by
  have hxl : xs.length = 8 := by rw [← hX, readWords_length]
  rcases xs with _ | ⟨x0,
    _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hxl
  obtain ⟨c2, im2, he1, hr1, hra2, hag1, hld2, hnt2, hnp2, hpc2, h2sp, h2a0⟩ :=
    c2_fe_freeze_part1 c0 im0 x0 x1 x2 x3 x4 x5 x6 x7 hload hnt hnp hpc hspLo hspHi hspAl
      haLo haHi haAl hDisj hX
  let fp1 := freezePass1 [x0, x1, x2, x3, x4, x5, x6] (x7.ushiftRight 31 * 19#32)
  let p1 := fp1.1 ++ [(x7 <<< 1).ushiftRight 1 + fp1.2]
  have hp1Len : p1.length = 8 := by dsimp only [p1, fp1]; rw [← hr1, readWords_length]
  obtain ⟨cF, imF, he2, hrF, hag2, hldF, hntF, hnpF, hpcF, hfx1, hfx2, hfx10⟩ :=
    c2_fe_freeze_part2 c2 im2 p1 c0.regs.X1 c0.regs.X2 hp1Len hld2 hnt2 hnp2 hpc2
      hspLo hspHi hspAl h2sp (by rw [h2a0]; exact haLo) (by rw [h2a0]; exact haHi)
      (by rw [h2a0]; exact haAl) (by rw [h2a0]; exact hDisj)
      (by rw [h2a0]; exact hr1) (by rw [h2sp]; exact hra2)
  have htr : (purePcs ([0x1fc, 0x200, 0x202, 0x204, 0x208, 0x20a, 0x20c,
    0x20e].map (BitVec.ofNat 32)) ++
      c2FrzPropTr) ++
      (purePcs (([0x210, 0x212, 0x214, 0x216] ++
        (List.replicate 8 [0x218, 0x21c, 0x220, 0x224, 0x228, 0x22a, 0x22c, 0x22e]).flatten ++
        [0x232, 0x236, 0x238, 0x23a, 0x23e, 0x240]).map (BitVec.ofNat 32)) ++
       c2Cswap32Tr ++ purePcs ([0x242, 0x244, 0x246, 0x24a].map (BitVec.ofNat 32))) =
         c2FeFreezeTr := by
    unfold c2FeFreezeTr
    simp only [List.append_assoc]
  refine ⟨cF, imF, htr ▸ he1.trans he2,
    (h2a0 ▸ hrF).trans (feFreeze8_eq_cswap x0 x1 x2 x3 x4 x5 x6 x7), fun w hwa hwsp => ?_,
    hldF, hntF, hnpF, hpcF, hfx1, hfx2, hfx10.trans h2a0⟩
  rw [hag2 w (h2a0 ▸ hwa) (hwsp.elim (fun h => .inl (by omega)) (fun h => .inr (by omega))),
    hag1 w hwa (hwsp.elim (fun h => by omega) (fun h => by omega))]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio
