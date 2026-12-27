/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.Core2Madd
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.StepEngine

/-!
# Core 2 Phases 4 & 5 (`Ed25519_4Bio.Core2Phase45`)

Instruction-by-instruction `CoreIoExec 2` proofs for Core 2's:
- Phase 4 setup (`0x0d74 -> 0x0db2`): fold `Z -> Z_folded -> FIFO3`, `evSet 8`, push
  `const_inv2_590 -> FIFO1`, initialize SafeGCD `(m = -1, f0 = -19, g0 = Z_folded[0], iter = 20)`.
- Phase 4 SafeGCD loop (`0x0db2 -> 0x0db2`, 19 full 15+15 SWAR rounds).
- Phase 4 final round (`rem = 0`, 10+10 SWAR) + Phase 5 (`0x0db2 -> 0x0e94`):
  freeze `d`, `z_inv = ±d -> C0/C1`, freeze `x, y`, pack `encode(R) -> FIFO2`, clock read +
  cycle count `-> FIFO3`, `evSet 4`, park at `.Lc2_done` (`0x0e94`, `CoreEndState 2`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length imemAgreeOutside imemAgreeOutside_writeWord
   readWords_eq_of_agreeOutside p25519Words getSReg setSReg)

@[expose] public section

/-- Single-pass top-bit fold of `Z` (`0xd74..0xd98`) producing `Z_folded` (`< 2^255`). -/
def c2FoldZ45 (zVals : List (BitVec 32)) : List (BitVec 32) :=
  match zVals with
  | [z0, z1, z2, z3, z4, z5, z6, z7] =>
    let cin := z7.sshiftRight 31 &&& 19#32
    let z7' := (z7 <<< 1).ushiftRight 1
    (freezePass1 [z0, z1, z2, z3, z4, z5, z6, z7'] cin).1
  | _ => []

/-- One SWAR 30-step (`is10 = false`) or 20-step (`is10 = true`) combined matrix step on Core 2. -/
def c2SwarMat45 (is10 : Bool) (m f0 g0 : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let k := if is10 then 10 else 15
  let h1 := divstepsSwarHalf k m f0 g0
  let h2 := divstepsSwarHalf k h1.m h1.f0 h1.g0
  let u := h2.u * h1.u + h2.v * h1.q
  let v := h2.u * h1.v + h2.v * h1.r
  let q := h2.q * h1.u + h2.r * h1.q
  let r := h2.q * h1.v + h2.r * h1.r
  (h2.m, h2.f0, h2.g0, u, v, q, r)

/-- Clean Core 2 Phase 4 SafeGCD loop invariant at `pc = 0xdb2#32` (`sp = 0x0f38#32`). -/
def C2SgState (m f0 g0 : BitVec 32) (iter : Nat) (c : BioCoreState) (im : Imem) : Prop :=
  coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
  c.pc = 0xdb2#32 ∧ c.regs.X2 = 0x0f38#32 ∧
  c.regs.X10 = m ∧ c.regs.X11 = f0 ∧ c.regs.X12 = g0 ∧
  im.readWord ((0x0f38#32 + 180#32).extractLsb' 2 10) = BitVec.ofNat 32 iter

end

/-! ## 1. Decoded Blocks & Certificates for Phases 4 & 5 -/

private noncomputable def c2FoldPreOps : List (Nat × MiniOp4 × Nat) :=
  [(0xd74, .lw .x15 .x2 28, 2), (0xd76, .imm .srai .x5 .x15 31, 4),
   (0xd7a, .imm .andi .x5 .x5 19, 4), (0xd7e, .imm .slli .x15 .x15 1, 2),
   (0xd80, .imm .srli .x15 .x15 1, 2), (0xd82, .sw .x15 .x2 28, 2),
   (0xd84, .bin .add .x10 .x0 .x2, 2), (0xd86, .imm .addi .x15 .x0 8, 2)]

private noncomputable def c2FoldStepOps : List (Nat × MiniOp4 × Nat) :=
  [(0xd88, .lw .x14 .x10 0, 2), (0xd8a, .bin .add .x14 .x14 .x5, 2),
   (0xd8c, .bin .sltu .x5 .x14 .x5, 4), (0xd90, .sw .x14 .x10 0, 2),
   (0xd92, .fifoPush 3 .x14, 2), (0xd94, .imm .addi .x10 .x10 4, 2),
   (0xd96, .imm .addi .x15 .x15 (-1), 2)]

private noncomputable def c2P4PostFoldOps : List (Nat × MiniOp4 × Nat) :=
  [(0xd9a, .imm .addi .x10 .x0 8, 2), (0xd9c, .evSet .x10, 2),
   (0xd9e, .imm .lui .x10 .x0 1, 4), (0xda2, .imm .addi .x10 .x10 (-316), 4)]

private noncomputable def c2P4InitSgOps : List (Nat × MiniOp4 × Nat) :=
  [(0xda8, .imm .addi .x10 .x0 (-1), 2), (0xdaa, .imm .addi .x11 .x0 (-19), 2),
   (0xdac, .lw .x12 .x2 0, 2), (0xdae, .imm .addi .x14 .x0 20, 2),
   (0xdb0, .sw .x14 .x2 180, 2)]

private noncomputable def c2SgHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0xdb2, .lw .x14 .x2 180, 2), (0xdb4, .imm .addi .x14 .x14 (-1), 2),
   (0xdb6, .sw .x14 .x2 180, 2), (0xdb8, .bin .add .x7 .x0 .x14, 2)]

private noncomputable def c2SgMidOps : List (Nat × MiniOp4 × Nat) :=
  [(0xdbc, .imm .addi .x26 .x13 0, 4), (0xdc0, .bin .add .x27 .x0 .x8, 2),
   (0xdc2, .bin .add .x5 .x0 .x15, 2), (0xdc4, .bin .add .x6 .x0 .x9, 2)]

private noncomputable def c2SgMulPushOps : List (Nat × MiniOp4 × Nat) :=
  [(0xdc8, .bin .mul .x14 .x13 .x26, 4), (0xdcc, .bin .mul .x3 .x8 .x5, 4),
   (0xdd0, .bin .add .x14 .x14 .x3, 4), (0xdd4, .bin .mul .x3 .x13 .x27, 4),
   (0xdd8, .bin .mul .x11 .x8 .x6, 4), (0xddc, .bin .add .x3 .x3 .x11, 4),
   (0xde0, .bin .mul .x11 .x15 .x27, 4), (0xde4, .bin .mul .x6 .x9 .x6, 4),
   (0xde8, .bin .add .x6 .x6 .x11, 4), (0xdec, .bin .mul .x11 .x15 .x26, 4),
   (0xdf0, .bin .mul .x5 .x9 .x5, 4), (0xdf4, .bin .add .x5 .x5 .x11, 2),
   (0xdf6, .fifoPush 3 .x14, 2), (0xdf8, .fifoPush 3 .x3, 2),
   (0xdfa, .imm .addi .x13 .x0 16, 2), (0xdfc, .bin .add .x27 .x0 .x13, 2)]

private noncomputable def c2SgClrOps : List (Nat × MiniOp4 × Nat) :=
  [(0xe00, .evClr .x13, 2)]

private noncomputable def c2SgContOps : List (Nat × MiniOp4 × Nat) :=
  [(0xe06, .fifoPush 3 .x5, 2), (0xe08, .fifoPush 3 .x6, 2),
   (0xe0a, .fifoPush 1 .x5, 2), (0xe0c, .fifoPush 1 .x6, 2),
   (0xe0e, .fifoPush 0 .x14, 2), (0xe10, .fifoPush 0 .x3, 2),
   (0xe12, .fifoPop .x11 2, 2), (0xe14, .fifoPop .x12 2, 2)]

private noncomputable def c2SgDonePreOps : List (Nat × MiniOp4 × Nat) :=
  [(0xe18, .nop, 2), (0xe1a, .fifoPush 0 .x14, 2), (0xe1c, .fifoPush 0 .x3, 2),
   (0xe1e, .imm .addi .x10 .x0 8, 2)]

private noncomputable def c2P5PopSignOps : List (Nat × MiniOp4 × Nat) :=
  [(0xe22, .fifoPop .x14 3, 2), (0xe24, .sw .x14 .x2 192, 2),
   (0xe26, .bin .add .x10 .x0 .x2, 2)]

private noncomputable def c2P5BuildPOps : List (Nat × MiniOp4 × Nat) :=
  [(0xe2e, .imm .addi .x13 .x0 (-19), 2), (0xe30, .sw .x13 .x2 32, 2),
   (0xe32, .imm .addi .x13 .x0 (-1), 2), (0xe34, .sw .x13 .x2 36, 2),
   (0xe36, .sw .x13 .x2 40, 2), (0xe38, .sw .x13 .x2 44, 2),
   (0xe3a, .sw .x13 .x2 48, 2), (0xe3c, .sw .x13 .x2 52, 2),
   (0xe3e, .sw .x13 .x2 56, 2), (0xe40, .imm .srli .x13 .x13 1, 2),
   (0xe42, .sw .x13 .x2 60, 2), (0xe44, .imm .addi .x10 .x2 32, 2),
   (0xe46, .bin .add .x11 .x0 .x10, 2), (0xe48, .bin .add .x12 .x0 .x2, 2)]

private noncomputable def c2P5SwapPreOps : List (Nat × MiniOp4 × Nat) :=
  [(0xe4e, .lw .x8 .x2 192, 2), (0xe50, .imm .srai .x8 .x8 31, 2),
   (0xe52, .bin .add .x10 .x0 .x2, 2), (0xe54, .imm .addi .x11 .x2 32, 2)]

private noncomputable def c2P5Push0Ops : List (Nat × MiniOp4 × Nat) :=
  [(0xe5a, .imm .addi .x10 .x2 0, 4)]

private noncomputable def c2P5Push1Ops : List (Nat × MiniOp4 × Nat) :=
  [(0xe60, .imm .addi .x10 .x2 0, 4)]

private noncomputable def c2P5PopXOps : List (Nat × MiniOp4 × Nat) :=
  [(0xe66, .bin .add .x10 .x0 .x2, 2)]

private noncomputable def c2P5PopYOps : List (Nat × MiniOp4 × Nat) :=
  [(0xe6e, .imm .addi .x10 .x2 32, 2)]

private noncomputable def c2P5PackOps : List (Nat × MiniOp4 × Nat) :=
  [(0xe76, .lw .x13 .x2 0, 2), (0xe78, .imm .slli .x13 .x13 31, 2),
   (0xe7a, .lw .x14 .x2 60, 2), (0xe7c, .bin .or .x14 .x14 .x13, 2),
   (0xe7e, .sw .x14 .x2 60, 2), (0xe80, .imm .addi .x10 .x2 32, 2)]

private noncomputable def c2P5ClkCalcOps : List (Nat × MiniOp4 × Nat) :=
  [(0xe86, .lw .x14 .x2 196, 2), (0xe88, .bin .sub .x13 .x13 .x14, 2),
   (0xe8a, .imm .slli .x13 .x13 2, 2), (0xe8c, .imm .srli .x13 .x13 2, 2)]

private noncomputable def c2P5PushClkOps : List (Nat × MiniOp4 × Nat) :=
  [(0xe8e, .fifoPush 3 .x13, 2)]

private noncomputable def c2P5EvDoneOps : List (Nat × MiniOp4 × Nat) :=
  [(0xe90, .imm .addi .x10 .x0 4, 2), (0xe92, .evSet .x10, 2)]

set_option maxRecDepth 4000 in
private theorem c2P4_dec :
    decodeSLBlock4 2 0xd74 8 = some c2FoldPreOps ∧
    decodeSLBlock4 2 0xd88 7 = some c2FoldStepOps ∧
    checkBranch4At 2 0xd98 1 .x15 .x0 (-16) 2 = true ∧
    decodeSLBlock4 2 0xd9a 4 = some c2P4PostFoldOps ∧
    checkJal4At 2 0xda6 .x1 (-558) 2 = true ∧
    decodeSLBlock4 2 0xda8 5 = some c2P4InitSgOps ∧
    decodeSLBlock4 2 0xdb2 4 = some c2SgHeadOps ∧
    checkJal4At 2 0xdba .x1 (-1706) 2 = true ∧
    decodeSLBlock4 2 0xdbc 4 = some c2SgMidOps ∧
    checkJal4At 2 0xdc6 .x1 (-1718) 2 = true ∧
    decodeSLBlock4 2 0xdc8 16 = some c2SgMulPushOps ∧
    checkEvWait4At 2 0xdfe .x11 2 = true ∧
    decodeSLBlock4 2 0xe00 1 = some c2SgClrOps ∧
    checkBranch4At 2 0xe02 0 .x7 .x0 22 4 = true ∧
    decodeSLBlock4 2 0xe06 8 = some c2SgContOps ∧
    checkJal4At 2 0xe16 .x0 (-100) 2 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 4000 in
private theorem c2P5_dec :
    decodeSLBlock4 2 0xe18 4 = some c2SgDonePreOps ∧
    checkJal4At 2 0xe20 .x1 (-816) 2 = true ∧
    decodeSLBlock4 2 0xe22 3 = some c2P5PopSignOps ∧
    checkJal4At 2 0xe28 .x1 (-872) 2 = true ∧
    checkJal4At 2 0xe2a .x1 (-3118) 4 = true ∧
    decodeSLBlock4 2 0xe2e 14 = some c2P5BuildPOps ∧
    checkJal4At 2 0xe4a .x1 (-3394) 4 = true ∧
    decodeSLBlock4 2 0xe4e 4 = some c2P5SwapPreOps ∧
    checkJal4At 2 0xe56 .x1 (-3198) 4 = true ∧
    decodeSLBlock4 2 0xe5a 1 = some c2P5Push0Ops ∧
    checkJal4At 2 0xe5e .x1 (-758) 2 = true ∧
    decodeSLBlock4 2 0xe60 1 = some c2P5Push1Ops ∧
    checkJal4At 2 0xe64 .x1 (-748) 2 = true ∧
    decodeSLBlock4 2 0xe66 1 = some c2P5PopXOps ∧
    checkJal4At 2 0xe68 .x1 (-936) 2 = true ∧
    checkJal4At 2 0xe6a .x1 (-3182) 4 = true ∧
    decodeSLBlock4 2 0xe6e 1 = some c2P5PopYOps ∧
    checkJal4At 2 0xe70 .x1 (-916) 2 = true ∧
    checkJal4At 2 0xe72 .x1 (-3190) 4 = true ∧
    decodeSLBlock4 2 0xe76 6 = some c2P5PackOps ∧
    checkJal4At 2 0xe82 .x1 (-762) 2 = true ∧
    checkReadClk4At 2 0xe84 .x13 2 = true ∧
    decodeSLBlock4 2 0xe86 4 = some c2P5ClkCalcOps ∧
    decodeSLBlock4 2 0xe8e 1 = some c2P5PushClkOps ∧
    decodeSLBlock4 2 0xe90 2 = some c2P5EvDoneOps ∧
    checkJal4At 2 0xe94 .x0 0 2 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. Phase 4 Setup & SafeGCD 19-Round Loop -/

private theorem bv32_sub1_p45 (k : Nat) (hk1 : 1 ≤ k) (hk : k < 2 ^ 32) :
    BitVec.ofNat 32 k + 0xffffffff#32 = BitVec.ofNat 32 (k - 1) := by
  have hm : (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hm, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem eval_c2P4InitSg (c5 : BioCoreState) (im2 : Imem) (hpc : c5.pc = 0xda8#32)
    (hsp : c5.regs.X2 = 0x0f38#32) (k1 k19 : Int64) (v1 v19 zf0 : BitVec 32)
    (hv1 : 0#32 + k1.toBitVec.setWidth 32 = v1)
    (hv19 : 0#32 + k19.toBitVec.setWidth 32 = v19)
    (hzf0 : im2.readWord ((0x0f38#32).extractLsb' 2 10) = zf0) :
    evalSLBlock4 [(0xda8, .imm .addi .x10 .x0 k1, 2), (0xdaa, .imm .addi .x11 .x0 k19, 2),
        (0xdac, .lw .x12 .x2 0, 2), (0xdae, .imm .addi .x14 .x0 20, 2),
        (0xdb0, .sw .x14 .x2 180, 2)] c5 im2 [] =
      ({ c5 with pc := 0xdb2#32, regs := { c5.regs with
          X10 := v1, X11 := v19, X12 := zf0, X14 := 20#32 } },
       im2.writeWord ((0x0f38#32 + 180#32).extractLsb' 2 10) 20#32,
       [], [(0xda8#32, BioIoOp.pure), (0xdaa#32, .pure), (0xdac#32, .pure),
         (0xdae#32, .pure), (0xdb0#32, .pure)]) := by
  have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h20 : (20 : Int64).toBitVec.setWidth 32 = 20#32 := by decide
  have h180 : (180 : Int64).toBitVec.setWidth 32 = 180#32 := by decide
  have hpc2 : (0xda8#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0xdb2#32 := by decide
  simp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg, BioRegs.get, BioRegs.set,
    hpc, hsp, hv1, hv19, h0, h20, h180, BitVec.zero_add, BitVec.add_zero, hzf0, hpc2]

private theorem pre_c2P4InitSg (c5 : BioCoreState) (im2 : Imem) (hsp : c5.regs.X2 = 0x0f38#32)
    (k1 k19 : Int64) (v1 v19 : BitVec 32)
    (hv1 : 0#32 + k1.toBitVec.setWidth 32 = v1)
    (hv19 : 0#32 + k19.toBitVec.setWidth 32 = v19) :
    SLBlock4Pre 2 [(0xda8, .imm .addi .x10 .x0 k1, 2), (0xdaa, .imm .addi .x11 .x0 k19, 2),
      (0xdac, .lw .x12 .x2 0, 2), (0xdae, .imm .addi .x14 .x0 20, 2),
      (0xdb0, .sw .x14 .x2 180, 2)] c5 im2 [] := by
  simp only [SLBlock4Pre, Mini4Pre, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, hsp, hv1, hv19, isLocalWordAddr, isCoreStackAddr, coreStackBase]
  exact ⟨trivial, trivial, by decide, trivial, by decide, trivial⟩

private theorem eval_c2SgHead (c0 : BioCoreState) (im0 : Imem) (hpc : c0.pc = 0xdb2#32)
    (hsp : c0.regs.X2 = 0x0f38#32) (k : Int64) (vOld vNew : BitVec 32)
    (hread : im0.readWord ((0x0f38#32 + 180#32).extractLsb' 2 10) = vOld)
    (hsub : vOld + k.toBitVec.setWidth 32 = vNew) :
    evalSLBlock4 [(0xdb2, .lw .x14 .x2 180, 2), (0xdb4, .imm .addi .x14 .x14 k, 2),
        (0xdb6, .sw .x14 .x2 180, 2), (0xdb8, .bin .add .x7 .x0 .x14, 2)] c0 im0 [] =
      ({ c0 with pc := 0xdba#32, regs := { c0.regs with X7 := vNew, X14 := vNew } },
       im0.writeWord ((0x0f38#32 + 180#32).extractLsb' 2 10) vNew,
       [], [(0xdb2#32, BioIoOp.pure), (0xdb4#32, .pure), (0xdb6#32, .pure), (0xdb8#32, .pure)]) :=
         by
  have h180 : (180 : Int64).toBitVec.setWidth 32 = 180#32 := by decide
  have hpc2 : (0xdb2#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0xdba#32 := by decide
  simp only [evalSLBlock4, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg, BioRegs.get,
    BioRegs.set, hpc, hsp, h180, hread, hsub, BitVec.zero_add, hpc2]

private theorem pre_c2SgHead (c0 : BioCoreState) (im0 : Imem) (hsp : c0.regs.X2 = 0x0f38#32)
    (k : Int64) (vOld vNew : BitVec 32)
    (hread : im0.readWord ((0x0f38#32 + 180#32).extractLsb' 2 10) = vOld)
    (hsub : vOld + k.toBitVec.setWidth 32 = vNew) :
    SLBlock4Pre 2 [(0xdb2, .lw .x14 .x2 180, 2), (0xdb4, .imm .addi .x14 .x14 k, 2),
      (0xdb6, .sw .x14 .x2 180, 2), (0xdb8, .bin .add .x7 .x0 .x14, 2)] c0 im0 [] := by
  have h180 : (180 : Int64).toBitVec.setWidth 32 = 180#32 := by decide
  simp only [SLBlock4Pre, Mini4Pre, execMini4, evalImmOp4, getSReg, setSReg, BioRegs.get,
    BioRegs.set, hsp, h180, hread, hsub, isLocalWordAddr, isCoreStackAddr, coreStackBase]
  exact ⟨by decide, trivial, by decide, trivial, trivial⟩

private theorem pre_c2P5BuildP (c5 : BioCoreState) (im3 : Imem) (hsp : c5.regs.X2 = 0x0f38#32)
    (k19 k1 : Int64) (v19 v1 : BitVec 32)
    (hv19 : 0#32 + k19.toBitVec.setWidth 32 = v19)
    (hv1 : 0#32 + k1.toBitVec.setWidth 32 = v1) :
    SLBlock4Pre 2
      [(0xe2e, .imm .addi .x13 .x0 k19, 2), (0xe30, .sw .x13 .x2 32, 2),
       (0xe32, .imm .addi .x13 .x0 k1, 2), (0xe34, .sw .x13 .x2 36, 2),
       (0xe36, .sw .x13 .x2 40, 2), (0xe38, .sw .x13 .x2 44, 2),
       (0xe3a, .sw .x13 .x2 48, 2), (0xe3c, .sw .x13 .x2 52, 2),
       (0xe3e, .sw .x13 .x2 56, 2), (0xe40, .imm .srli .x13 .x13 1, 2),
       (0xe42, .sw .x13 .x2 60, 2), (0xe44, .imm .addi .x10 .x2 32, 2),
       (0xe46, .bin .add .x11 .x0 .x10, 2), (0xe48, .bin .add .x12 .x0 .x2, 2)] c5 im3 [] := by
  simp only [SLBlock4Pre, Mini4Pre, execMini4, evalImmOp4, getSReg, setSReg, BioRegs.get,
    BioRegs.set, hsp, hv19, hv1, isCoreStackAddr, coreStackBase]
  exact ⟨trivial, by decide, trivial, by decide, by decide, by decide, by decide,
    by decide, by decide, trivial, by decide, trivial, trivial, trivial, trivial⟩

private theorem eval_c2P5BuildP (c5 : BioCoreState) (im3 : Imem) (hpc : c5.pc = 0xe2e#32)
    (hsp : c5.regs.X2 = 0x0f38#32) (k19 k1 : Int64) (v19 v1 vhi : BitVec 32)
    (hv19 : 0#32 + k19.toBitVec.setWidth 32 = v19)
    (hv1 : 0#32 + k1.toBitVec.setWidth 32 = v1)
    (hvhi : v1.ushiftRight 1 = vhi) :
    let im4 :=
      (((((((im3.writeWord ((0x0f38#32 + 32#32).extractLsb' 2 10) v19)
        |>.writeWord ((0x0f38#32 + 36#32).extractLsb' 2 10) v1)
        |>.writeWord ((0x0f38#32 + 40#32).extractLsb' 2 10) v1)
        |>.writeWord ((0x0f38#32 + 44#32).extractLsb' 2 10) v1)
        |>.writeWord ((0x0f38#32 + 48#32).extractLsb' 2 10) v1)
        |>.writeWord ((0x0f38#32 + 52#32).extractLsb' 2 10) v1)
        |>.writeWord ((0x0f38#32 + 56#32).extractLsb' 2 10) v1)
        |>.writeWord ((0x0f38#32 + 60#32).extractLsb' 2 10) vhi
    evalSLBlock4
      [(0xe2e, .imm .addi .x13 .x0 k19, 2), (0xe30, .sw .x13 .x2 32, 2),
       (0xe32, .imm .addi .x13 .x0 k1, 2), (0xe34, .sw .x13 .x2 36, 2),
       (0xe36, .sw .x13 .x2 40, 2), (0xe38, .sw .x13 .x2 44, 2),
       (0xe3a, .sw .x13 .x2 48, 2), (0xe3c, .sw .x13 .x2 52, 2),
       (0xe3e, .sw .x13 .x2 56, 2), (0xe40, .imm .srli .x13 .x13 1, 2),
       (0xe42, .sw .x13 .x2 60, 2), (0xe44, .imm .addi .x10 .x2 32, 2),
       (0xe46, .bin .add .x11 .x0 .x10, 2), (0xe48, .bin .add .x12 .x0 .x2, 2)] c5 im3 [] =
      ({ c5 with pc := 0xe4a#32, regs := { c5.regs with
          X10 := 0x0f38#32 + 32#32, X11 := 0x0f38#32 + 32#32,
          X12 := 0x0f38#32, X13 := vhi } },
       im4, [], purePcs ([0xe2e, 0xe30, 0xe32, 0xe34, 0xe36, 0xe38, 0xe3a, 0xe3c, 0xe3e, 0xe40,
         0xe42, 0xe44, 0xe46, 0xe48].map (BitVec.ofNat 32))) := by
  have h32 : (32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
  have h36 : (36 : Int64).toBitVec.setWidth 32 = 36#32 := by decide
  have h40 : (40 : Int64).toBitVec.setWidth 32 = 40#32 := by decide
  have h44 : (44 : Int64).toBitVec.setWidth 32 = 44#32 := by decide
  have h48 : (48 : Int64).toBitVec.setWidth 32 = 48#32 := by decide
  have h52 : (52 : Int64).toBitVec.setWidth 32 = 52#32 := by decide
  have h56 : (56 : Int64).toBitVec.setWidth 32 = 56#32 := by decide
  have h60 : (60 : Int64).toBitVec.setWidth 32 = 60#32 := by decide
  have hpc2 : (0xe2e#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 +
      2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0xe4a#32 := by decide
  simp only [evalSLBlock4, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg, BioRegs.get,
    BioRegs.set, hpc, hsp, hv19, hv1, show (1 : Int64).toBitVec.toNat = 1 from rfl, hvhi,
    BitVec.zero_add, h32, h36, h40, h44, h48, h52, h56, h60, hpc2, purePcs,
    List.map_cons, List.map_nil]

private theorem eval_c2SgMid (c : BioCoreState) (im : Imem) (hpc : c.pc = 0xdbc#32)
    (u1 v1 q1 r1 : BitVec 32)
    (h13 : c.regs.X13 = u1) (h8 : c.regs.X8 = v1) (h15 : c.regs.X15 = q1) (h9 : c.regs.X9 = r1) :
    evalSLBlock4 c2SgMidOps c im [] =
      ({ c with
          pc := 0xdc6#32, regs := { c.regs with X5 := q1, X6 := r1 },
          gpioMask := u1, eventMask := v1 },
       im, [], purePcs ([0xdbc, 0xdc0, 0xdc2, 0xdc4].map (BitVec.ofNat 32))) := by
  have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  simp only [evalSLBlock4, c2SgMidOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, hpc, h0, BitVec.zero_add, BitVec.add_zero, h13, h8, h15, h9,
    purePcs, List.map_cons, List.map_nil]
  rfl

private theorem eval_c2SgMulPush (c : BioCoreState) (im : Imem) (hpc : c.pc = 0xdc8#32)
    (u1 v1 q1 r1 u2 v2 q2 r2 u v q r : BitVec 32)
    (hgm : c.gpioMask = u1) (hem : c.eventMask = v1)
    (h5 : c.regs.X5 = q1) (h6 : c.regs.X6 = r1)
    (h13 : c.regs.X13 = u2) (h8 : c.regs.X8 = v2) (h15 : c.regs.X15 = q2) (h9 : c.regs.X9 = r2)
    (hu : u2 * u1 + v2 * q1 = u) (hv : u2 * v1 + v2 * r1 = v)
    (hq : r2 * q1 + q2 * u1 = q) (hr : r2 * r1 + q2 * v1 = r) :
    evalSLBlock4 c2SgMulPushOps c im [] =
      ({ c with
          pc := 0xdfe#32
          regs := { c.regs with
            X3 := v, X5 := q, X6 := r, X11 := q2 * u1, X13 := 16#32, X14 := u }
          eventMask := 16#32 },
       im, [],
       purePcs ([0xdc8, 0xdcc, 0xdd0, 0xdd4, 0xdd8, 0xddc, 0xde0, 0xde4, 0xde8, 0xdec,
         0xdf0, 0xdf4].map (BitVec.ofNat 32)) ++
       [(0xdf6#32, .fifoPush 3 u), (0xdf8#32, .fifoPush 3 v),
        (0xdfa#32, .pure), (0xdfc#32, .pure)]) := by
  have h16 : (16 : Int64).toBitVec.setWidth 32 = 16#32 := by decide
  simp only [evalSLBlock4, c2SgMulPushOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, hpc, hgm, hem, h5, h6, h13, h8, h15, h9, hu, hv, hq, hr, h16,
    BitVec.zero_add, purePcs, List.map_cons, List.map_nil, List.cons_append]
  rfl

private theorem eval_c2SgClr (c : BioCoreState) (im : Imem) (hpc : c.pc = 0xe00#32)
    (h13 : c.regs.X13 = 16#32) :
    evalSLBlock4 c2SgClrOps c im [] =
      ({ c with pc := 0xe02#32 }, im, [], [(0xe00#32, BioIoOp.evClr 16#24)]) := by
  simp only [evalSLBlock4, c2SgClrOps, execMini4, getSReg, BioRegs.get, hpc, h13,
    show (16#32 : BitVec 32).extractLsb' 0 24 = 16#24 from by decide,
    show (0xe00#32 : BitVec 32) + 2#32 = 0xe02#32 from by decide]

private theorem c2_sg_after_wait (c7 : BioCoreState) (im1 : Imem) (rem : Nat)
    (m' u v q r evV : BitVec 32)
    (hld1 : coreImemLoaded 2 im1) (hnt6 : c7.trapped = false) (hnp6 : c7.pendingWb = none)
    (h13 : c7.regs.X13 = 16#32) (hsp : c7.regs.X2 = 0x0f38#32)
    (h7 : c7.regs.X7 = BitVec.ofNat 32 rem) (hremEq : (BitVec.ofNat 32 rem == 0#32) =
      decide (rem = 0))
    (h10 : c7.regs.X10 = m') (h14 : c7.regs.X14 = u) (h3 : c7.regs.X3 = v)
    (h5 : c7.regs.X5 = q) (h6 : c7.regs.X6 = r)
    (hit : im1.readWord ((0x0f38#32 + 180#32).extractLsb' 2 10) = BitVec.ofNat 32 rem) :
    CoreIoExec 2 [(0xe00#32, .evClr 16#24), (0xe02#32, .pure)]
      (fun c im => c = { setSReg c7 .x11 evV with pc := 0xe00#32 } ∧ im = im1)
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = (if rem = 0 then 0xe18#32 else 0xe06#32) ∧ c.regs.X2 = 0x0f38#32 ∧
        c.regs.X10 = m' ∧ c.regs.X14 = u ∧ c.regs.X3 = v ∧ c.regs.X5 = q ∧ c.regs.X6 = r ∧
        im.readWord ((0x0f38#32 + 180#32).extractLsb' 2 10) = BitVec.ofNat 32 rem) := by
  let c8 : BioCoreState := { setSReg c7 .x11 evV with pc := 0xe00#32 }
  have hClr := coreIoExec_of_slBlock4 2 1 0xe00 c2SgClrOps c8 im1 []
    c2P4_dec.2.2.2.2.2.2.2.2.2.2.2.2.1 hld1 hnt6 hnp6 rfl
    (by simp only [SLBlock4Pre, c2SgClrOps, Mini4Pre]; exact ⟨trivial, trivial⟩)
  rw [eval_c2SgClr c8 im1 rfl h13] at hClr
  rcases hClr with ⟨heClr, -⟩
  let c9 : BioCoreState := { c8 with pc := 0xe02#32 }
  have hBr := coreIoExec_branch4_tgt 2 0xe02 0 .x7 .x0 22 4 0xe18#32 0xe06#32 c9 im1
    c2P4_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld1 hnt6 hnp6 rfl
  exact (heClr.trans hBr).conseq (fun _ _ h => h) (fun c im ⟨hc, him⟩ => by
    subst hc; subst him
    refine ⟨hld1, hnt6, hnp6, ?_, hsp, h10, h14, h3, h5, h6, hit⟩
    have h0eq : getSReg c9 .x0 = 0#32 := rfl
    have h7eq : getSReg c9 .x7 = BitVec.ofNat 32 rem := h7
    change (if (getSReg c9 .x7 == getSReg c9 .x0) = true then 0xe18#32 else 0xe06#32) = _
    rw [h7eq, h0eq, hremEq]
    by_cases hz : rem = 0
    · rw [ite_eq_left hz, decide_eq_true hz, ite_eq_left rfl]
    · rw [ite_eq_right hz, decide_eq_false hz, ite_eq_right (by decide)])

private theorem c2_fold_loop_exec (k : Nat) (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    (c0 : BioCoreState) (im0 : Imem) (xs : List (BitVec 32)) (cin : BitVec 32)
    (hxl : xs.length = k)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0xd88#32) (h5 : c0.regs.X5 = cin)
    (h10 : c0.regs.X10 = 0x0f38#32 + BitVec.ofNat 32 (4 * (8 - k)))
    (h15 : c0.regs.X15 = BitVec.ofNat 32 k)
    (hX : readWords im0 (0x0f38#32 + BitVec.ofNat 32 (4 * (8 - k))) k = xs) :
    let out := (freezePass1 xs cin).1
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec 2
        ((out.map fun v => [(0xd88#32, .pure), (0xd8a#32, .pure), (0xd8c#32, .pure),
          (0xd90#32, .pure), (0xd92#32, .fifoPush 3 v), (0xd94#32, .pure),
          (0xd96#32, .pure), (0xd98#32, .pure)]).flatten)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = cF ∧ im = imF) ∧
      readWords imF (0x0f38#32 + BitVec.ofNat 32 (4 * (8 - k))) k = out ∧
      imemAgreeOutside im0 imF (0x0f38 / 4 + (8 - k)) (0x0f38 / 4 + 8) ∧
      coreImemLoaded 2 imF ∧ cF.trapped = false ∧ cF.pendingWb = none ∧
      cF.pc = 0xd9a#32 ∧ cF.regs.X2 = c0.regs.X2 := by
  induction k generalizing c0 im0 xs cin with
  | zero => omega
  | succ m ih =>
    rcases xs with _ | ⟨x, rest⟩; · simp at hxl
    have hx : im0.readWord ((0x0f38#32 + BitVec.ofNat 32 (4 * (8 - (m + 1)))).extractLsb' 2 10) =
      x := by
      simp only [readWords, List.cons.injEq] at hX; exact hX.1
    have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
    have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
    have hA10 : (0x0f38#32 + BitVec.ofNat 32 (4 * (8 - (m + 1)))).toNat =
        0x0f38 + 4 * (8 - (m + 1)) := by simp [BitVec.toNat_add]; omega
    have hadd10 : 0x0f38#32 + BitVec.ofNat 32 (4 * (8 - (m + 1))) + 4#32 =
        0x0f38#32 + BitVec.ofNat 32 (4 * (8 - m)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    have hS := coreIoExec_of_slBlock4 2 7 0xd88 c2FoldStepOps c0 im0 [] c2P4_dec.2.1
      hload hnt hnp hpc (by
        dsimp only [SLBlock4Pre, c2FoldStepOps, Mini4Pre, execMini4, getSReg, setSReg,
          BioRegs.get, BioRegs.set]
        rw [h0, BitVec.add_zero, h10]
        exact ⟨⟨by rw [hA10]; omega, by rw [hA10]; omega⟩, trivial, trivial,
          ⟨by have hsb : coreStackBase 2 ≤ 0x0f38 := (by decide); rw [hA10]; omega,
            by rw [hA10]; omega, by rw [hA10]; omega⟩,
          trivial, trivial, trivial, trivial⟩)
    have heS := hS.1
    have hld1 := hS.2.1
    dsimp only [evalSLBlock4, c2FoldStepOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at heS hld1
    let s := x + cin
    let cout : BitVec 32 := if s.ult cin then 1#32 else 0#32
    have hcnt' : c0.regs.X15 + 0xffffffff#32 = BitVec.ofNat 32 m := by
      rw [h15]; exact bv32_sub1_p45 (m + 1) (by omega) (by omega)
    simp only [h0, h4, hm1, hpc, h5, h10, hcnt', BitVec.add_zero, hx, hadd10,
      show (0xd88#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0xd98#32
        from by decide] at heS hld1
    let im1 := im0.writeWord ((0x0f38#32 + BitVec.ofNat 32 (4 * (8 - (m + 1)))).extractLsb' 2 10) s
    let c1 : BioCoreState := { c0 with pc := 0xd98#32, regs := { c0.regs with
      X5 := cout, X10 := 0x0f38#32 + BitVec.ofNat 32 (4 * (8 - m)),
      X14 := s, X15 := BitVec.ofNat 32 m } }
    have hBr := coreIoExec_branch4_tgt 2 0xd98 1 .x15 .x0 (-16) 2 0xd88#32 0xd9a#32 c1 im1
      c2P4_dec.2.2.1 (by decide) (by decide) hld1 hnt hnp rfl
    have hcond : (BitVec.ofNat 32 m != 0#32) = decide (m ≠ 0) := by
      have hcc : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
      rcases hcc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [getSReg, BioRegs.get, c1, hcond] at hBr
    have hIdx : ((0x0f38#32 + BitVec.ofNat 32 (4 * (8 - (m + 1)))).extractLsb' 2 10).toNat =
        0x0f38 / 4 + (8 - (m + 1)) := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hA10]; omega
    have hag01 : imemAgreeOutside im0 im1 (0x0f38 / 4 + (8 - (m + 1)))
        (0x0f38 / 4 + (8 - (m + 1)) + 1) :=
      imemAgreeOutside_writeWord (by omega) (by omega) _
    cases m with
    | zero =>
      have hn : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hxl)
      subst hn
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hBr
      refine ⟨{ c1 with pc := 0xd9a#32 }, im1,
        coreIoExec_cast2 (by simp [freezePass1]) (heS.trans hBr),
        ?_, hag01, hld1, hnt, hnp, rfl, rfl⟩
      simp only [readWords, im1, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte, freezePass1,
        s]
    | succ m' =>
      rw [show decide (m' + 1 ≠ 0) = true from by simp] at hBr
      simp only [↓reduceIte] at hBr
      have hRest : readWords im1 (0x0f38#32 + BitVec.ofNat 32 (4 * (8 - (m' + 1)))) (m' + 1) =
        rest := by
        have hA' : (0x0f38#32 + BitVec.ofNat 32 (4 * (8 - (m' + 1)))).toNat =
            0x0f38 + 4 * (8 - (m' + 1)) := by simp [BitVec.toNat_add]; omega
        rw [readWords_eq_of_agreeOutside hag01 (by omega) (by omega) (.inr (by omega))]
        simp only [readWords, hadd10, List.cons.injEq] at hX; exact hX.2
      obtain ⟨cF, imF, heR, hrR, hag1F, hldF, hntF, hnpF, hpcF, hfx2⟩ :=
        ih (by omega) (by omega) { c1 with pc := 0xd88#32 } im1 rest cout (by simpa using hxl)
          hld1 hnt hnp rfl rfl rfl rfl hRest
      refine ⟨cF, imF,
        coreIoExec_cast2 (by
          simp only [freezePass1, s, cout, List.map_cons, List.flatten_cons,
            List.cons_append, List.nil_append]) ((heS.trans hBr).trans heR),
        ?_,
        (imemAgreeOutside_mono hag01 (Nat.le_refl _) (by omega)).trans
          (imemAgreeOutside_mono hag1F (by omega) (Nat.le_refl _)),
        hldF, hntF, hnpF, hpcF, hfx2⟩
      conv => lhs; unfold readWords
      rw [hadd10, hrR, hag1F _ (.inl (by omega))]
      simp only [im1, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte, freezePass1, s, cout]

public section

/-- **Core 2 Phase 4 Setup (`0xd74 -> 0xdb2`):** folds `Z -> Z_folded` (`< 2^255`), streams to
FIFO3, signals `ev3`, pushes `const_inv2_590 -> FIFO1`, sets `(m = -1, f0 = -19, g0 = Z_folded[0],
iter = 20)`. -/
theorem c2_phase4_init_exec (zVals : List (BitVec 32)) (hzl : zVals.length = 8) :
    let zf := c2FoldZ45 zVals
    CoreIoExec 2
      (purePcs ([0xd74, 0xd76, 0xd7a, 0xd7e, 0xd80, 0xd82, 0xd84, 0xd86].map (BitVec.ofNat 32)) ++
       (zf.map fun v => [(0xd88#32, .pure), (0xd8a#32, .pure), (0xd8c#32, .pure),
         (0xd90#32, .pure), (0xd92#32, .fifoPush 3 v), (0xd94#32, .pure),
         (0xd96#32, .pure), (0xd98#32, .pure)]).flatten ++
       [(0xd9a#32, .pure), (0xd9c#32, .evSet 8#24), (0xd9e#32, .pure),
        (0xda2#32, .pure), (0xda6#32, .pure)] ++ c2PushFifoTr 1 c2ConstInv2Words ++
       purePcs ([0xda8, 0xdaa, 0xdac, 0xdae, 0xdb0].map (BitVec.ofNat 32)))
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0xd74#32 ∧ c.regs.X2 = 0x0f38#32 ∧ readWords im 0x0f38#32 8 = zVals)
      (C2SgState 0xffffffff#32 0xffffffed#32 (zf.getD 0 0#32) 20) := by
  rcases zVals with _ | ⟨z0,
    _ | ⟨z1, _ | ⟨z2, _ | ⟨z3, _ | ⟨z4, _ | ⟨z5, _ | ⟨z6, _ | ⟨z7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hzl
  refine coreIoExec_bind2 fun c0 im0 ⟨hload, hnt, hnp, hpc, hsp, hrZ⟩ => ?_
  have hr7 : im0.readWord ((0x0f38#32 + 28#32).extractLsb' 2 10) = z7 := by
    simp only [readWords, List.cons.injEq] at hrZ
    simpa [BitVec.add_assoc] using hrZ.2.2.2.2.2.2.2.1
  have hPre := coreIoExec_of_slBlock4 2 8 0xd74 c2FoldPreOps c0 im0 [] c2P4_dec.1
    hload hnt hnp hpc (by
      simp only [SLBlock4Pre, c2FoldPreOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, hsp, isLocalWordAddr, isCoreStackAddr, coreStackBase]
      exact ⟨by decide, trivial, trivial, trivial, trivial, by decide, trivial, trivial, trivial⟩)
  have hePre := hPre.1
  have hld1 := hPre.2.1
  dsimp only [evalSLBlock4, c2FoldPreOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hePre hld1
  let cin := z7.sshiftRight 31 &&& 19#32
  let z7' := (z7 <<< 1).ushiftRight 1
  simp only [hpc, hsp, BitVec.zero_add,
    show (28 : Int64).toBitVec.setWidth 32 = 28#32 from by decide,
    show (19 : Int64).toBitVec.setWidth 32 = 19#32 from by decide,
    show (8 : Int64).toBitVec.setWidth 32 = 8#32 from by decide,
    show (31 : Int64).toBitVec.toNat = 31 from rfl, show (1 : Int64).toBitVec.toNat = 1 from rfl,
    hr7, show (0xd74#32 : BitVec 32) + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 =
      0xd88#32
      from by decide] at hePre hld1
  let im1 := im0.writeWord ((0x0f38#32 + 28#32).extractLsb' 2 10) z7'
  let c1 : BioCoreState := { c0 with pc := 0xd88#32, regs := { c0.regs with
    X2 := 0x0f38#32, X5 := cin, X10 := 0x0f38#32, X15 := 8#32 } }
  have hrZ1 : readWords im1 0x0f38#32 8 = [z0, z1, z2, z3, z4, z5, z6, z7'] := by
    have hag : imemAgreeOutside im0 im1 (0x0f38 / 4 + 7) (0x0f38 / 4 + 8) :=
      imemAgreeOutside_writeWord (by decide) (by decide) _
    have h7 : readWords im1 0x0f38#32 7 = [z0, z1, z2, z3, z4, z5, z6] := by
      rw [readWords_eq_of_agreeOutside hag (by decide) (by decide) (.inl (by decide))]
      simp only [readWords, List.cons.injEq, and_true] at hrZ ⊢
      exact ⟨hrZ.1, hrZ.2.1, hrZ.2.2.1, hrZ.2.2.2.1, hrZ.2.2.2.2.1, hrZ.2.2.2.2.2.1,
        hrZ.2.2.2.2.2.2.1⟩
    have hSplit : readWords im1 0x0f38#32 8 = readWords im1 0x0f38#32 7 ++
        [im1.readWord ((0x0f38#32 + 28#32).extractLsb' 2 10)] := by
      simp [readWords]
    rw [hSplit, h7]; simp only [im1, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte]; rfl
  obtain ⟨c2, im2, heF, hrZf, _, hld2, hnt2, hnp2, hpc2, h2x2⟩ :=
    c2_fold_loop_exec 8 (by decide) (by decide) c1 im1 [z0, z1, z2, z3, z4, z5, z6, z7'] cin rfl
      hld1 hnt hnp rfl rfl (by simp [c1]) rfl (by simpa using hrZ1)
  simp only [show (8 - 8 : Nat) = 0 from rfl, Nat.mul_zero, BitVec.add_zero] at hrZf
  have h2sp : c2.regs.X2 = 0x0f38#32 := h2x2
  have hPost := coreIoExec_of_slBlock4 2 4 0xd9a c2P4PostFoldOps c2 im2 [] c2P4_dec.2.2.2.1
    hld2 hnt2 hnp2 hpc2 (by dsimp only [SLBlock4Pre, c2P4PostFoldOps, Mini4Pre, execMini4]; trivial)
  have hePost := hPost.1
  dsimp only [evalSLBlock4, c2P4PostFoldOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hePost
  simp only [hpc2, BitVec.zero_add,
    show (8 : Int64).toBitVec.setWidth 32 = 8#32 from by decide,
    show (8#32 : BitVec 32).extractLsb' 0 24 = 8#24 from by decide,
    show (1 : Int64).toBitVec.setWidth 32 <<< 12 + (-316 : Int64).toBitVec.setWidth 32 =
      0x0ec4#32 from by decide,
    show (0xd9a#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 4#32 = 0xda6#32 from by decide] at hePost
  let c3 : BioCoreState := { c2 with pc := 0xda6#32, regs := { c2.regs with X10 := 0x0ec4#32 } }
  have hJ := coreIoExec_jal4_tgt 2 0xda6 .x1 (-558) 2 0xda8#32 0xb78#32 c3 im2
    c2P4_dec.2.2.2.2.1 (by decide) (by decide) hld2 hnt2 hnp2 rfl
  let c4 : BioCoreState := { setSReg c3 .x1 0xda8#32 with pc := 0xb78#32 }
  have hInv2 : readWords im2 0x0ec4#32 8 = c2ConstInv2Words := by
    simpa [coreRodataBase, coreRodataWord, coreHwLen, coreTextBytes, c2ConstInv2Words,
      imgOfCore] using
      readWords_rodata 2 hld2 8 8 (by decide)
  obtain ⟨c5, heP1, hnt5, hnp5, hpc5, _, h5x2, _⟩ :=
    c2_push_fifo_exec 1 c4 im2 c2ConstInv2Words hld2 hnt2 hnp2 rfl
      (by dsimp only [c4, setSReg, BioRegs.set, c3]; decide)
      (by dsimp only [c4, setSReg, BioRegs.set, c3]; decide)
      (by dsimp only [c4, setSReg, BioRegs.set, c3]; exact hInv2)
  dsimp only [c4, setSReg, BioRegs.set, c3] at hpc5 h5x2
  have h5pc : c5.pc = 0xda8#32 := by rw [hpc5]; decide
  have h5sp : c5.regs.X2 = 0x0f38#32 := h5x2.trans h2sp
  obtain ⟨v1, hv1eq⟩ : ∃ v : BitVec 32, v = 0xffffffff#32 := ⟨_, rfl⟩
  obtain ⟨v19, hv19eq⟩ : ∃ v : BitVec 32, v = 0xffffffed#32 := ⟨_, rfl⟩
  have hv1 : 0#32 + (-1 : Int64).toBitVec.setWidth 32 = v1 := by rw [hv1eq]; decide
  have hv19 : 0#32 + (-19 : Int64).toBitVec.setWidth 32 = v19 := by rw [hv19eq]; decide
  have hzf0 : im2.readWord ((0x0f38#32).extractLsb' 2 10) = (c2FoldZ45 [z0, z1, z2, z3, z4, z5, z6,
    z7]).getD 0 0#32 := by
    simp only [c2FoldZ45]
    change im2.readWord ((0x0f38#32).extractLsb' 2 10) = (freezePass1 [z0, z1, z2, z3, z4, z5, z6,
      z7'] cin).1.getD 0 0#32
    rw [← hrZf]; rfl
  have hSgI := coreIoExec_of_slBlock4 2 5 0xda8 c2P4InitSgOps c5 im2 [] c2P4_dec.2.2.2.2.2.1
    hld2 hnt5 hnp5 h5pc (pre_c2P4InitSg c5 im2 h5sp (-1) (-19) v1 v19 hv1 hv19)
  let im3 := im2.writeWord ((0x0f38#32 + 180#32).extractLsb' 2 10) 20#32
  have heqSgI : evalSLBlock4 c2P4InitSgOps c5 im2 [] =
      ({ c5 with pc := 0xdb2#32, regs := { c5.regs with
          X10 := v1, X11 := v19, X12 := (c2FoldZ45 [z0, z1, z2, z3, z4, z5, z6, z7]).getD 0 0#32,
          X14 := 20#32 } },
       im3, [], [(0xda8#32, BioIoOp.pure), (0xdaa#32, .pure), (0xdac#32, .pure),
         (0xdae#32, .pure), (0xdb0#32, .pure)]) :=
    eval_c2P4InitSg c5 im2 h5pc h5sp (-1) (-19) v1 v19 _ hv1 hv19 hzf0
  rw [heqSgI] at hSgI
  dsimp only at hSgI
  have heSgI := hSgI.1
  have hld3 := hSgI.2.1
  have hFull := (((hePre.trans heF).trans (hePost.trans hJ)).trans heP1).trans heSgI
  exact (coreIoExec_cast2 (by
    generalize c2PushFifoTr 1 c2ConstInv2Words = p1
    simp only [c2FoldZ45, cin, z7', purePcs, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append]) hFull).conseq (fun _ _ h => h) (fun c im ⟨hc, him⟩ => by
    subst hc; subst him
    refine ⟨hld3, hnt5, hnp5, rfl, h5sp, hv1eq, hv19eq, rfl, ?_⟩
    simp only [im3, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte])

/-- Shared SafeGCD half-round body (`0xdb2 -> 0xe06` if `rem ≠ 0`, `0xe18` if `rem = 0`). -/
private theorem c2_sg_core_exec (rem : Nat) (hrem : rem ≤ 19) (m f0 g0 : BitVec 32) :
    let is10 := decide (rem = 0)
    let res := c2SwarMat45 is10 m f0 g0
    let m' := res.1
    let u := res.2.2.2.1
    let v := res.2.2.2.2.1
    let q := res.2.2.2.2.2.1
    let r := res.2.2.2.2.2.2
    CoreIoExec 2
      (purePcs ([0xdb2, 0xdb4, 0xdb6, 0xdb8, 0xdba].map (BitVec.ofNat 32)) ++
       c2DivstepsHalfTr is10 ++
       purePcs ([0xdbc, 0xdc0, 0xdc2, 0xdc4, 0xdc6].map (BitVec.ofNat 32)) ++
       c2DivstepsHalfTr is10 ++
       purePcs ([0xdc8, 0xdcc, 0xdd0, 0xdd4, 0xdd8, 0xddc, 0xde0, 0xde4, 0xde8, 0xdec,
         0xdf0, 0xdf4].map (BitVec.ofNat 32)) ++
       [(0xdf6#32, .fifoPush 3 u), (0xdf8#32, .fifoPush 3 v),
        (0xdfa#32, .pure), (0xdfc#32, .pure), (0xdfe#32, .evWait 16#32),
        (0xe00#32, .evClr 16#24), (0xe02#32, .pure)])
      (C2SgState m f0 g0 (rem + 1))
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = (if rem = 0 then 0xe18#32 else 0xe06#32) ∧ c.regs.X2 = 0x0f38#32 ∧
        c.regs.X10 = m' ∧ c.regs.X14 = u ∧ c.regs.X3 = v ∧ c.regs.X5 = q ∧ c.regs.X6 = r ∧
        im.readWord ((0x0f38#32 + 180#32).extractLsb' 2 10) = BitVec.ofNat 32 rem) := by
  dsimp only
  obtain ⟨res0, hres0⟩ : ∃ x, x = c2SwarMat45 (decide (rem = 0)) m f0 g0 := ⟨_, rfl⟩
  rw [← hres0]
  let is10 := decide (rem = 0)
  let m' := res0.1
  let u := res0.2.2.2.1
  let v := res0.2.2.2.2.1
  let q := res0.2.2.2.2.2.1
  let r := res0.2.2.2.2.2.2
  refine coreIoExec_bind2 fun c0 im0 ⟨hload, hnt, hnp, hpc, hsp, hm, hf, hg, hit⟩ => ?_
  have hsub : BitVec.ofNat 32 (rem + 1) + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 rem :=
    by
    rw [show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from by decide]
    exact bv32_sub1_p45 (rem + 1) (by omega) (by omega)
  have hHd := coreIoExec_of_slBlock4 2 4 0xdb2 c2SgHeadOps c0 im0 [] c2P4_dec.2.2.2.2.2.2.1
    hload hnt hnp hpc (pre_c2SgHead c0 im0 hsp (-1) (BitVec.ofNat 32 (rem + 1))
      (BitVec.ofNat 32 rem) hit hsub)
  let im1 := im0.writeWord ((0x0f38#32 + 180#32).extractLsb' 2 10) (BitVec.ofNat 32 rem)
  let c1 : BioCoreState := { c0 with pc := 0xdba#32, regs := { c0.regs with
    X7 := BitVec.ofNat 32 rem, X14 := BitVec.ofNat 32 rem } }
  have heqHd : evalSLBlock4 c2SgHeadOps c0 im0 [] =
      (c1, im1, [], [(0xdb2#32, BioIoOp.pure), (0xdb4#32, .pure), (0xdb6#32, .pure),
        (0xdb8#32, .pure)]) :=
    eval_c2SgHead c0 im0 hpc hsp (-1) (BitVec.ofNat 32 (rem + 1)) (BitVec.ofNat 32 rem) hit hsub
  rw [heqHd] at hHd
  dsimp only at hHd
  have heHd := hHd.1
  have hld1 := hHd.2.1
  have hJ1 := coreIoExec_jal4_tgt 2 0xdba .x1 (-1706) 2 0xdbc#32 0x710#32 c1 im1
    c2P4_dec.2.2.2.2.2.2.2.1 (by decide) (by decide) hld1 hnt hnp rfl
  let c2 : BioCoreState := { setSReg c1 .x1 0xdbc#32 with pc := 0x710#32 }
  have hremEq : (BitVec.ofNat 32 rem == 0#32) = is10 := by
    dsimp only [is10]
    by_cases hz : rem = 0
    · subst hz; decide
    · simp only [hz, decide_false]; apply beq_false_of_ne; intro h
      have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
  obtain ⟨c3, heD1, hnt3, hnp3, hpc3, _, h3x2, _, _, h3x7, _, _, h3m, h3f, h3g, h3u, h3v, h3q,
    h3r⟩ :=
    c2_divsteps_swar_half_exec c2 im1 is10 hld1 hnt hnp rfl (by simpa [c2, setSReg, BioRegs.set,
      c1] using hremEq)
  dsimp only [c2, setSReg, BioRegs.set, c1] at hpc3 h3x2 h3x7 h3m h3f h3g h3u h3v h3q h3r
  rw [hm, hf, hg] at h3m h3f h3g h3u h3v h3q h3r
  obtain ⟨h1, hh1⟩ : ∃ x, x = divstepsSwarHalf (if is10 then 10 else 15) m f0 g0 := ⟨_, rfl⟩
  rw [← hh1] at h3m h3f h3g h3u h3v h3q h3r
  have h3pc : c3.pc = 0xdbc#32 := by rw [hpc3]; decide
  have h3sp : c3.regs.X2 = 0x0f38#32 := h3x2.trans hsp
  have hMid := coreIoExec_of_slBlock4 2 4 0xdbc c2SgMidOps c3 im1 []
    c2P4_dec.2.2.2.2.2.2.2.2.1 hld1 hnt3 hnp3 h3pc
    (by dsimp only [SLBlock4Pre, c2SgMidOps, Mini4Pre, execMini4]; trivial)
  rw [eval_c2SgMid c3 im1 h3pc h1.u h1.v h1.q h1.r h3u h3v h3q h3r] at hMid
  dsimp only at hMid
  have heMid := hMid.1
  let c4 : BioCoreState := { c3 with
    pc := 0xdc6#32, regs := { c3.regs with X5 := h1.q, X6 := h1.r },
    gpioMask := h1.u, eventMask := h1.v }
  have hJ2 := coreIoExec_jal4_tgt 2 0xdc6 .x1 (-1718) 2 0xdc8#32 0x710#32 c4 im1
    c2P4_dec.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld1 hnt3 hnp3 rfl
  let c5 : BioCoreState := { setSReg c4 .x1 0xdc8#32 with pc := 0x710#32 }
  obtain ⟨c6, heD2, hnt6, hnp6, hpc6, _, h6x2, h6x5, h6x6, h6x7, h6gm, h6em,
    h6m, h6f, h6g, h6u, h6v, h6q, h6r⟩ :=
    c2_divsteps_swar_half_exec c5 im1 is10 hld1 hnt3 hnp3 rfl
      (by simpa [c5, setSReg, BioRegs.set, c4, h3x7] using hremEq)
  dsimp only [c5, setSReg, BioRegs.set,
    c4] at hpc6 h6x2 h6x5 h6x6 h6x7 h6gm h6em h6m h6f h6g h6u h6v h6q h6r
  rw [h3m, h3f, h3g] at h6m h6f h6g h6u h6v h6q h6r
  obtain ⟨h2, hh2⟩ : ∃ x, x = divstepsSwarHalf (if is10 then 10 else 15) h1.m h1.f0 h1.g0 :=
    ⟨_, rfl⟩
  rw [← hh2] at h6m h6f h6g h6u h6v h6q h6r
  have hResEq : res0 = (h2.m, h2.f0, h2.g0, h2.u * h1.u + h2.v * h1.q, h2.u * h1.v + h2.v * h1.r,
      h2.q * h1.u + h2.r * h1.q, h2.q * h1.v + h2.r * h1.r) := by
    rw [hres0]; dsimp only [c2SwarMat45]; rw [← hh1, ← hh2]
  have hm'Eq : h2.m = m' := by dsimp only [m']; rw [hResEq]
  have huEq : h2.u * h1.u + h2.v * h1.q = u := by dsimp only [u]; rw [hResEq]
  have hvEq : h2.u * h1.v + h2.v * h1.r = v := by dsimp only [v]; rw [hResEq]
  have hqEq : h2.r * h1.q + h2.q * h1.u = q := by dsimp only [q]; rw [hResEq, BitVec.add_comm]
  have hrEq : h2.r * h1.r + h2.q * h1.v = r := by dsimp only [r]; rw [hResEq, BitVec.add_comm]
  have h6pc : c6.pc = 0xdc8#32 := by rw [hpc6]; decide
  have h6sp : c6.regs.X2 = 0x0f38#32 := h6x2.trans h3sp
  have hMP := coreIoExec_of_slBlock4 2 16 0xdc8 c2SgMulPushOps c6 im1 []
    c2P4_dec.2.2.2.2.2.2.2.2.2.2.1 hld1 hnt6 hnp6 h6pc
    (by dsimp only [SLBlock4Pre, c2SgMulPushOps, Mini4Pre, execMini4]; trivial)
  rw [eval_c2SgMulPush c6 im1 h6pc h1.u h1.v h1.q h1.r h2.u h2.v h2.q h2.r u v q r
    h6gm h6em h6x5 h6x6 h6u h6v h6q h6r huEq hvEq hqEq hrEq] at hMP
  dsimp only at hMP
  have heMP := hMP.1
  let c7 : BioCoreState := { c6 with
    pc := 0xdfe#32
    regs := { c6.regs with
      X3 := v, X5 := q, X6 := r
      X11 := h2.q * h1.u
      X13 := 16#32, X14 := u }
    eventMask := 16#32 }
  have hEvW := coreIoExec_evWait4 2 0xdfe .x11 2 0xe00#32 c7 im1
    c2P4_dec.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
    (show (16#32 : BitVec 32) ≠ 0#32 from by decide) hld1 hnt6 hnp6 rfl
  have hit1 : im1.readWord ((0x0f38#32 + 180#32).extractLsb' 2 10) = BitVec.ofNat 32 rem := by
    simp only [im1, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte]
  have hAfterW : ∀ evV : BitVec 32,
      CoreIoExec 2 [(0xe00#32, .evClr 16#24), (0xe02#32, .pure)]
        (fun c im => c = { setSReg c7 .x11 evV with pc := 0xe00#32 } ∧ im = im1)
        (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = (if rem = 0 then 0xe18#32 else 0xe06#32) ∧ c.regs.X2 = 0x0f38#32 ∧
          c.regs.X10 = m' ∧ c.regs.X14 = u ∧ c.regs.X3 = v ∧ c.regs.X5 = q ∧ c.regs.X6 = r ∧
          im.readWord ((0x0f38#32 + 180#32).extractLsb' 2 10) = BitVec.ofNat 32 rem) := fun evV =>
    c2_sg_after_wait c7 im1 rem m' u v q r evV hld1 hnt6 hnp6 rfl h6sp (h6x7.trans h3x7) hremEq
      (h6m.trans hm'Eq) rfl rfl rfl rfl hit1
  have hEvW' : CoreIoExec 2 [(0xdfe#32, .evWait 16#32)] (fun c im => c = c7 ∧ im = im1)
      (fun c im => ∃ v, c = { setSReg c7 .x11 v with pc := 0xe00#32 } ∧ im = im1) :=
    hEvW.conseq (fun _ _ h => h) (fun _ _ ⟨⟨v, hc⟩, him⟩ => ⟨v, hc, him⟩)
  have hFull := (((((heHd.trans hJ1).trans heD1).trans (heMid.trans hJ2)).trans heD2).trans
    (heMP.trans hEvW')).trans (coreIoExec_exists_left hAfterW)
  exact coreIoExec_cast2 (by
    dsimp only [is10, u, v]
    generalize c2DivstepsHalfTr (decide (rem = 0)) = dh
    simp only [purePcs, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append]) hFull

/-- One full SafeGCD round (`rem ≥ 1`, `0xdb2 -> 0xdb2`) on Core 2. -/
theorem c2_sg_round_exec (rem : Nat) (hrem1 : 1 ≤ rem) (hrem19 : rem ≤ 19)
    (m f0 g0 f0Next g0Next : BitVec 32) :
    let res := c2SwarMat45 false m f0 g0
    let m' := res.1
    let u := res.2.2.2.1
    let v := res.2.2.2.2.1
    let q := res.2.2.2.2.2.1
    let r := res.2.2.2.2.2.2
    CoreIoExec 2
      (purePcs ([0xdb2, 0xdb4, 0xdb6, 0xdb8, 0xdba].map (BitVec.ofNat 32)) ++
       c2DivstepsHalfTr false ++
       purePcs ([0xdbc, 0xdc0, 0xdc2, 0xdc4, 0xdc6].map (BitVec.ofNat 32)) ++
       c2DivstepsHalfTr false ++
       purePcs ([0xdc8, 0xdcc, 0xdd0, 0xdd4, 0xdd8, 0xddc, 0xde0, 0xde4, 0xde8, 0xdec,
         0xdf0, 0xdf4].map (BitVec.ofNat 32)) ++
       [(0xdf6#32, .fifoPush 3 u), (0xdf8#32, .fifoPush 3 v),
        (0xdfa#32, .pure), (0xdfc#32, .pure), (0xdfe#32, .evWait 16#32),
        (0xe00#32, .evClr 16#24), (0xe02#32, .pure),
        (0xe06#32, .fifoPush 3 q), (0xe08#32, .fifoPush 3 r),
        (0xe0a#32, .fifoPush 1 q), (0xe0c#32, .fifoPush 1 r),
        (0xe0e#32, .fifoPush 0 u), (0xe10#32, .fifoPush 0 v),
        (0xe12#32, .fifoPop 2 f0Next), (0xe14#32, .fifoPop 2 g0Next), (0xe16#32, .pure)])
      (C2SgState m f0 g0 (rem + 1))
      (C2SgState m' f0Next g0Next rem) := by
  dsimp only
  obtain ⟨res, hres⟩ : ∃ x, x = c2SwarMat45 false m f0 g0 := ⟨_, rfl⟩
  rw [← hres]
  have hCore := c2_sg_core_exec rem hrem19 m f0 g0
  dsimp only at hCore
  rw [show decide (rem = 0) = false from decide_eq_false (by omega), ite_eq_right (by omega),
    ← hres] at hCore
  have hCont : CoreIoExec 2
      [(0xe06#32, .fifoPush 3 res.2.2.2.2.2.1),
       (0xe08#32, .fifoPush 3 res.2.2.2.2.2.2),
       (0xe0a#32, .fifoPush 1 res.2.2.2.2.2.1),
       (0xe0c#32, .fifoPush 1 res.2.2.2.2.2.2),
       (0xe0e#32, .fifoPush 0 res.2.2.2.1),
       (0xe10#32, .fifoPush 0 res.2.2.2.2.1),
       (0xe12#32, .fifoPop 2 f0Next), (0xe14#32, .fifoPop 2 g0Next), (0xe16#32, .pure)]
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0xe06#32 ∧ c.regs.X2 = 0x0f38#32 ∧
        c.regs.X10 = res.1 ∧ c.regs.X14 = res.2.2.2.1 ∧ c.regs.X3 = res.2.2.2.2.1 ∧
        c.regs.X5 = res.2.2.2.2.2.1 ∧ c.regs.X6 = res.2.2.2.2.2.2 ∧
        im.readWord ((0x0f38#32 + 180#32).extractLsb' 2 10) = BitVec.ofNat 32 rem)
      (C2SgState res.1 f0Next g0Next rem) := by
    refine coreIoExec_bind2 fun c0 im0 ⟨hload, hnt, hnp, hpc, hsp, hm', hu, hv, hq, hr, hit⟩ => ?_
    have h1 := coreIoExec_of_slBlock4 2 8 0xe06 c2SgContOps c0 im0 [f0Next, g0Next]
      c2P4_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt hnp hpc (by
        simp only [SLBlock4Pre, c2SgContOps, Mini4Pre, execMini4, List.tail_cons]
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial,
          List.cons_ne_nil _ _, List.cons_ne_nil _ _, trivial⟩)
    have he1 := h1.1
    dsimp only [evalSLBlock4, c2SgContOps, execMini4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, List.headD_cons, List.tail_cons] at he1
    simp only [hpc, hu, hv, hq, hr,
      show (0xe06#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0xe16#32
        from by decide] at he1
    let c1 : BioCoreState := { c0 with pc := 0xe16#32, regs := { c0.regs with
      X3 := res.2.2.2.2.1, X5 := res.2.2.2.2.2.1, X6 := res.2.2.2.2.2.2,
      X11 := f0Next, X12 := g0Next, X14 := res.2.2.2.1 } }
    have hJ := coreIoExec_jal4_tgt 2 0xe16 .x0 (-100) 2 0xe18#32 0xdb2#32 c1 im0
      c2P4_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide) (by decide) hload hnt hnp rfl
    exact (he1.trans hJ).conseq (fun _ _ h => h) (fun c im ⟨hc, him⟩ => by
      subst hc; subst him; exact ⟨hload, hnt, hnp, rfl, hsp, hm', rfl, rfl, hit⟩)
  exact coreIoExec_cast2 (by
    generalize c2DivstepsHalfTr false = dh
    simp only [List.append_assoc, List.cons_append, List.nil_append]) (hCore.trans hCont)


private theorem c2_phase5_body_exec (fSign : BitVec 32)
    (dFinal xRaw yRaw : List (BitVec 32))
    (hd : dFinal.length = 8) (hx : xRaw.length = 8) (hy : yRaw.length = 8) :
    let dFrz := feFreeze8 dFinal
    let pSubD := pfSub8 p25519Words dFrz
    let zInv := cswap8 (fSign.sshiftRight 31) dFrz pSubD
    let xFrz := feFreeze8 xRaw
    let yFrz := feFreeze8 yRaw
    let encR := yFrz.take 7 ++ [yFrz.getD 7 0#32 ||| (xFrz.getD 0 0#32 <<< 31)]
    CoreIoExec 2
      ([(0xe22#32, .fifoPop 3 fSign), (0xe24#32, .pure), (0xe26#32, .pure), (0xe28#32, .pure)] ++
       c2PopX18Tr dFinal ++ [(0xe2a#32, .pure)] ++ c2FeFreezeTr ++
       purePcs ([0xe2e, 0xe30, 0xe32, 0xe34, 0xe36, 0xe38, 0xe3a, 0xe3c, 0xe3e, 0xe40, 0xe42,
         0xe44, 0xe46, 0xe48, 0xe4a].map (BitVec.ofNat 32)) ++ c2FeSubTr ++
       purePcs ([0xe4e, 0xe50, 0xe52, 0xe54, 0xe56].map (BitVec.ofNat 32)) ++ c2Cswap32Tr ++
       purePcs ([0xe5a, 0xe5e].map (BitVec.ofNat 32)) ++ c2PushFifoTr 0 zInv ++
       purePcs ([0xe60, 0xe64].map (BitVec.ofNat 32)) ++ c2PushFifoTr 1 zInv ++
       purePcs ([0xe66, 0xe68].map (BitVec.ofNat 32)) ++ c2PopX18Tr xRaw ++
       [(0xe6a#32, .pure)] ++ c2FeFreezeTr ++
       purePcs ([0xe6e, 0xe70].map (BitVec.ofNat 32)) ++ c2PopX19Tr yRaw ++
       [(0xe72#32, .pure)] ++ c2FeFreezeTr ++
       purePcs ([0xe76, 0xe78, 0xe7a, 0xe7c, 0xe7e, 0xe80, 0xe82].map (BitVec.ofNat 32)) ++
       c2PushFifoTr 2 encR)
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0xe22#32 ∧ c.regs.X2 = 0x0f38#32)
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0xe84#32 ∧ c.regs.X2 = 0x0f38#32) := by
  intro dFrz pSubD zInv xFrz yFrz encR
  refine coreIoExec_bind2 fun c0 im0 ⟨hload, hnt, hnp, hpc, hsp⟩ => ?_
  have h1 := coreIoExec_of_slBlock4 2 3 0xe22 c2P5PopSignOps c0 im0 [fSign] c2P5_dec.2.2.1
    hload hnt hnp hpc (by
      simp only [SLBlock4Pre, c2P5PopSignOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, hsp, isCoreStackAddr, coreStackBase]
      exact ⟨List.cons_ne_nil _ _, by decide, trivial, trivial⟩)
  have he1 := h1.1
  have hld1 := h1.2.1
  dsimp only [evalSLBlock4, c2P5PopSignOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, List.headD_cons, List.tail_cons] at he1 hld1
  simp only [hpc, hsp, BitVec.zero_add,
    show (192 : Int64).toBitVec.setWidth 32 = 192#32 from by decide,
    show (0xe22#32 : BitVec 32) + 2#32 + 2#32 + 2#32 = 0xe28#32 from by decide] at he1 hld1
  let im1 := im0.writeWord ((0x0f38#32 + 192#32).extractLsb' 2 10) fSign
  let c1 : BioCoreState := { c0 with pc := 0xe28#32, regs := { c0.regs with
    X2 := 0x0f38#32, X10 := 0x0f38#32, X14 := fSign } }
  have hJD := coreIoExec_jal4_tgt 2 0xe28 .x1 (-872) 2 0xe2a#32 0xac0#32 c1 im1
    c2P5_dec.2.2.2.1 (by decide) (by decide) hld1 hnt hnp rfl
  let c2 : BioCoreState := { setSReg c1 .x1 0xe2a#32 with pc := 0xac0#32 }
  obtain ⟨c3, im2, hePopD, hrD, hag12, hld2, hnt3, hnp3, hpc3, _, h3x2, h3x10⟩ :=
    c2_pop_x18_exec c2 im1 dFinal hd hld1 hnt hnp rfl
      (by dsimp only [c2, setSReg, BioRegs.set, c1]; decide)
      (by dsimp only [c2, setSReg, BioRegs.set, c1]; decide)
      (by dsimp only [c2, setSReg, BioRegs.set, c1]; decide)
  dsimp only [c2, setSReg, BioRegs.set, c1] at hrD hag12 hpc3 h3x2 h3x10
  have h3pc : c3.pc = 0xe2a#32 := by rw [hpc3]; decide
  have h3sp : c3.regs.X2 = 0x0f38#32 := h3x2
  have hJFD := coreIoExec_jal4_tgt 2 0xe2a .x1 (-3118) 4 0xe2e#32 0x01fc#32 c3 im2
    c2P5_dec.2.2.2.2.1 (by decide) (by decide) hld2 hnt3 hnp3 h3pc
  let c4 : BioCoreState := { setSReg c3 .x1 0xe2e#32 with pc := 0x01fc#32 }
  obtain ⟨c5, im3, heFrzD, hrDF, hag23, hld3, hnt5, hnp5, hpc5, _, h5x2, _⟩ :=
    c2_fe_freeze_exec c4 im2 dFinal hld2 hnt3 hnp3 rfl
      (by dsimp only [c4, setSReg, BioRegs.set]; rw [h3sp]; decide)
      (by dsimp only [c4, setSReg, BioRegs.set]; rw [h3sp]; decide)
      (by dsimp only [c4, setSReg, BioRegs.set]; rw [h3sp]; decide)
      (by dsimp only [c4, setSReg, BioRegs.set]; rw [h3x10]; decide)
      (by dsimp only [c4, setSReg, BioRegs.set]; rw [h3x10]; decide)
      (by dsimp only [c4, setSReg, BioRegs.set]; rw [h3x10]; decide)
      (by dsimp only [c4, setSReg, BioRegs.set]; rw [h3x10, h3sp]; exact .inr (by decide))
      (by dsimp only [c4, setSReg, BioRegs.set]; rw [h3x10]; exact hrD)
  dsimp only [c4, setSReg, BioRegs.set] at hrDF hag23 hpc5 h5x2
  rw [h3x10] at hrDF hag23
  have h5pc : c5.pc = 0xe2e#32 := by rw [hpc5]; decide
  have h5sp : c5.regs.X2 = 0x0f38#32 := h5x2.trans h3sp
  obtain ⟨v19, hv19eq⟩ : ∃ v : BitVec 32, v = 0xffffffed#32 := ⟨_, rfl⟩
  obtain ⟨v1, hv1eq⟩ : ∃ v : BitVec 32, v = 0xffffffff#32 := ⟨_, rfl⟩
  obtain ⟨vhi, hvhieq⟩ : ∃ v : BitVec 32, v = 0x7fffffff#32 := ⟨_, rfl⟩
  have hv19 : 0#32 + (-19 : Int64).toBitVec.setWidth 32 = v19 := by rw [hv19eq]; decide
  have hv1 : 0#32 + (-1 : Int64).toBitVec.setWidth 32 = v1 := by rw [hv1eq]; decide
  have hvhi : v1.ushiftRight 1 = vhi := by rw [hv1eq, hvhieq]; decide
  have hBP := coreIoExec_of_slBlock4 2 14 0xe2e c2P5BuildPOps c5 im3 [] c2P5_dec.2.2.2.2.2.1
    hld3 hnt5 hnp5 h5pc (pre_c2P5BuildP c5 im3 h5sp (-19) (-1) v19 v1 hv19 hv1)
  let im4 :=
    (((((((im3.writeWord ((0x0f38#32 + 32#32).extractLsb' 2 10) v19)
      |>.writeWord ((0x0f38#32 + 36#32).extractLsb' 2 10) v1)
      |>.writeWord ((0x0f38#32 + 40#32).extractLsb' 2 10) v1)
      |>.writeWord ((0x0f38#32 + 44#32).extractLsb' 2 10) v1)
      |>.writeWord ((0x0f38#32 + 48#32).extractLsb' 2 10) v1)
      |>.writeWord ((0x0f38#32 + 52#32).extractLsb' 2 10) v1)
      |>.writeWord ((0x0f38#32 + 56#32).extractLsb' 2 10) v1)
      |>.writeWord ((0x0f38#32 + 60#32).extractLsb' 2 10) vhi
  let c6 : BioCoreState := { c5 with pc := 0xe4a#32, regs := { c5.regs with
    X10 := 0x0f38#32 + 32#32, X11 := 0x0f38#32 + 32#32, X12 := 0x0f38#32, X13 := vhi } }
  have heqBP : evalSLBlock4 c2P5BuildPOps c5 im3 [] =
      (c6, im4, [], purePcs ([0xe2e, 0xe30, 0xe32, 0xe34, 0xe36, 0xe38, 0xe3a, 0xe3c, 0xe3e,
        0xe40, 0xe42, 0xe44, 0xe46, 0xe48].map (BitVec.ofNat 32))) :=
    eval_c2P5BuildP c5 im3 h5pc h5sp (-19) (-1) v19 v1 vhi hv19 hv1 hvhi
  rw [heqBP] at hBP
  dsimp only at hBP
  have heBP := hBP.1
  have hld4 := hBP.2.1
  have hrP4 : readWords im4 (0x0f38#32 + 32#32) 8 = p25519Words := by
    have hWr : ∀ (m : Imem) (a b : BitVec 10) (v : BitVec 32), a ≠ b →
        (m.writeWord b v).readWord a = m.readWord a := fun m a b v h => by
      simp [readWord_writeWord_ite, beq_false_of_ne h]
    have hWrEq : ∀ (m : Imem) (a : BitVec 10) (v : BitVec 32),
        (m.writeWord a v).readWord a = v := fun m a v => by
      simp [readWord_writeWord_ite]
    have hWrAt : ∀ (m : Imem) (a b : BitVec 10) (v : BitVec 32), a = b →
        (m.writeWord b v).readWord a = v := fun m a b v h => h ▸ hWrEq m a v
    have h0 : im4.readWord ((0x0f38#32 + 32#32).extractLsb' 2 10) = v19 := by
      dsimp only [im4]
      repeat (rw [hWr _ _ _ _ (by decide)])
      exact hWrEq _ _ _
    have h1 : im4.readWord ((0x0f38#32 + 32#32 + 4#32).extractLsb' 2 10) = v1 := by
      dsimp only [im4]
      rw [hWr _ _ _ _ (by decide), hWr _ _ _ _ (by decide), hWr _ _ _ _ (by decide),
        hWr _ _ _ _ (by decide), hWr _ _ _ _ (by decide), hWr _ _ _ _ (by decide)]
      exact hWrAt _ _ _ _ (by decide)
    have h2 : im4.readWord ((0x0f38#32 + 32#32 + 4#32 + 4#32).extractLsb' 2 10) = v1 := by
      dsimp only [im4]
      rw [hWr _ _ _ _ (by decide), hWr _ _ _ _ (by decide), hWr _ _ _ _ (by decide),
        hWr _ _ _ _ (by decide), hWr _ _ _ _ (by decide)]
      exact hWrAt _ _ _ _ (by decide)
    have h3 : im4.readWord ((0x0f38#32 + 32#32 + 4#32 + 4#32 + 4#32).extractLsb' 2 10) = v1 := by
      dsimp only [im4]
      rw [hWr _ _ _ _ (by decide), hWr _ _ _ _ (by decide), hWr _ _ _ _ (by decide),
        hWr _ _ _ _ (by decide)]
      exact hWrAt _ _ _ _ (by decide)
    have h4 : im4.readWord ((0x0f38#32 + 32#32 + 4#32 + 4#32 + 4#32 + 4#32).extractLsb' 2 10) =
      v1 := by
      dsimp only [im4]
      rw [hWr _ _ _ _ (by decide), hWr _ _ _ _ (by decide), hWr _ _ _ _ (by decide)]
      exact hWrAt _ _ _ _ (by decide)
    have h5 : im4.readWord ((0x0f38#32 + 32#32 + 4#32 + 4#32 + 4#32 + 4#32 +
      4#32).extractLsb' 2 10) = v1 := by
      dsimp only [im4]
      rw [hWr _ _ _ _ (by decide), hWr _ _ _ _ (by decide)]
      exact hWrAt _ _ _ _ (by decide)
    have h6 : im4.readWord ((0x0f38#32 + 32#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 +
      4#32).extractLsb' 2 10) = v1 := by
      dsimp only [im4]
      rw [hWr _ _ _ _ (by decide)]
      exact hWrAt _ _ _ _ (by decide)
    have h7 : im4.readWord ((0x0f38#32 + 32#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 +
      4#32).extractLsb' 2 10) = vhi := by
      dsimp only [im4]
      exact hWrAt _ _ _ _ (by decide)
    simp only [readWords, p25519Words]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, hv19eq, hv1eq, hvhieq]
  have hrD4 : readWords im4 0x0f38#32 8 = dFrz := by
    have hag34 : imemAgreeOutside im3 im4 (0x0f38 / 4 + 8) (0x0f38 / 4 + 16) :=
      (((((((imemAgreeOutside_writeWord (by decide) (by decide) _).trans
        (imemAgreeOutside_writeWord (by decide) (by decide) _)).trans
        (imemAgreeOutside_writeWord (by decide) (by decide) _)).trans
        (imemAgreeOutside_writeWord (by decide) (by decide) _)).trans
        (imemAgreeOutside_writeWord (by decide) (by decide) _)).trans
        (imemAgreeOutside_writeWord (by decide) (by decide) _)).trans
        (imemAgreeOutside_writeWord (by decide) (by decide) _)).trans
        (imemAgreeOutside_writeWord (by decide) (by decide) _)
    rw [readWords_eq_of_agreeOutside hag34 (by decide) (by decide) (.inl (by decide))]; exact hrDF
  have hJSub := coreIoExec_jal4_tgt 2 0xe4a .x1 (-3394) 4 0xe4e#32 0x0108#32 c6 im4
    c2P5_dec.2.2.2.2.2.2.1 (by decide) (by decide) hld4 hnt5 hnp5 rfl
  let c7 : BioCoreState := { setSReg c6 .x1 0xe4e#32 with pc := 0x0108#32 }
  obtain ⟨c8, im5, heSub, hrPD, hag45, hld5, hnt8, hnp8, hpc8, _, h8x2, _⟩ :=
    c2_fe_sub_exec c7 im4 p25519Words dFrz hld4 hnt5 hnp5 rfl
      (by dsimp only [c7, setSReg, BioRegs.set, c6]; decide)
      (by dsimp only [c7, setSReg, BioRegs.set, c6]; decide)
      (by dsimp only [c7, setSReg, BioRegs.set, c6]; decide)
      (by dsimp only [c7, setSReg, BioRegs.set, c6]; decide)
      (by dsimp only [c7, setSReg, BioRegs.set, c6]; decide)
      (by dsimp only [c7, setSReg, BioRegs.set, c6]; decide)
      (by dsimp only [c7, setSReg, BioRegs.set, c6]; decide)
      (.inl rfl) (.inr (.inr (by dsimp only [c7, setSReg, BioRegs.set, c6]; decide)))
      (by dsimp only [c7, setSReg, BioRegs.set, c6]; exact hrP4)
      (by dsimp only [c7, setSReg, BioRegs.set, c6]; exact hrD4)
  dsimp only [c7, setSReg, BioRegs.set, c6] at hrPD hag45 hpc8 h8x2
  have h8pc : c8.pc = 0xe4e#32 := by rw [hpc8]; decide
  have h8sp : c8.regs.X2 = 0x0f38#32 := h8x2.trans h5sp
  have hfs5 : im5.readWord ((0x0f38#32 + 192#32).extractLsb' 2 10) = fSign := by
    rw [hag45 _ (.inr (by decide))]
    have h34 : im4.readWord ((0x0f38#32 + 192#32).extractLsb' 2 10) =
        im3.readWord ((0x0f38#32 + 192#32).extractLsb' 2 10) := by
      have hWr : ∀ (m : Imem) (a b : BitVec 10) (v : BitVec 32), a ≠ b →
          (m.writeWord b v).readWord a = m.readWord a := fun m a b v h => by
        simp [readWord_writeWord_ite, beq_false_of_ne h]
      dsimp only [im4]
      repeat (rw [hWr _ _ _ _ (by decide)])
    rw [h34, hag23 _ (.inr (by decide)) (by rw [h3sp]; exact .inr (by decide)),
      hag12 _ (.inr (by decide))]
    simp only [im1, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte]
  have hSwP := coreIoExec_of_slBlock4 2 4 0xe4e c2P5SwapPreOps c8 im5 [] c2P5_dec.2.2.2.2.2.2.2.1
    hld5 hnt8 hnp8 h8pc (by
      simp only [SLBlock4Pre, c2P5SwapPreOps, Mini4Pre, getSReg, BioRegs.get, h8sp,
        isLocalWordAddr]
      exact ⟨by decide, trivial, trivial, trivial, trivial⟩)
  have heSwP := hSwP.1
  dsimp only [evalSLBlock4, c2P5SwapPreOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at heSwP
  simp only [h8pc, h8sp, hfs5, BitVec.zero_add,
    show (192 : Int64).toBitVec.setWidth 32 = 192#32 from by decide,
    show (32 : Int64).toBitVec.setWidth 32 = 32#32 from by decide,
    show (31 : Int64).toBitVec.toNat = 31 from rfl,
    show (0xe4e#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0xe56#32 from by decide] at heSwP
  let c9 : BioCoreState := { c8 with pc := 0xe56#32, regs := { c8.regs with
    X2 := 0x0f38#32, X8 := fSign.sshiftRight 31, X10 := 0x0f38#32, X11 := 0x0f38#32 + 32#32 } }
  have hJSw := coreIoExec_jal4_tgt 2 0xe56 .x1 (-3198) 4 0xe5a#32 0x01d8#32 c9 im5
    c2P5_dec.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld5 hnt8 hnp8 rfl
  let c10 : BioCoreState := { setSReg c9 .x1 0xe5a#32 with pc := 0x01d8#32 }
  have hrD5 : readWords im5 0x0f38#32 8 = dFrz := by
    rw [readWords_eq_of_agreeOutside hag45 (by decide) (by decide) (.inl (by decide))]; exact hrD4
  obtain ⟨c11, im6, heSw, hrZi, _, _, hld6, hnt11, hnp11, hpc11, _, h11x2, _, _⟩ :=
    c2_cswap32_exec c10 im5 dFrz pSubD hld5 hnt8 hnp8 rfl
      (by dsimp only [c10, setSReg, BioRegs.set, c9]; decide)
      (by dsimp only [c10, setSReg, BioRegs.set, c9]; decide)
      (by dsimp only [c10, setSReg, BioRegs.set, c9]; decide)
      (by dsimp only [c10, setSReg, BioRegs.set, c9]; decide)
      (by dsimp only [c10, setSReg, BioRegs.set, c9]; decide)
      (by dsimp only [c10, setSReg, BioRegs.set, c9]; decide)
      (.inl (by dsimp only [c10, setSReg, BioRegs.set, c9]; decide))
      (by dsimp only [c10, setSReg, BioRegs.set, c9]; exact hrD5)
      (by dsimp only [c10, setSReg, BioRegs.set, c9]; exact hrPD)
  dsimp only [c10, setSReg, BioRegs.set, c9] at hrZi hpc11 h11x2
  have h11pc : c11.pc = 0xe5a#32 := by rw [hpc11]; decide
  have h11sp : c11.regs.X2 = 0x0f38#32 := h11x2
  -- Push z_inv -> FIFO0 and FIFO1
  have hP0 := coreIoExec_of_slBlock4 2 1 0xe5a c2P5Push0Ops c11 im6 [] c2P5_dec.2.2.2.2.2.2.2.2.2.1
    hld6 hnt11 hnp11 h11pc (by dsimp only [SLBlock4Pre, c2P5Push0Ops, Mini4Pre, execMini4]; trivial)
  have heP0 := hP0.1
  dsimp only [evalSLBlock4, c2P5Push0Ops, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at heP0
  simp only [h11pc, h11sp, BitVec.add_zero,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from by decide,
    show (0xe5a#32 : BitVec 32) + 4#32 = 0xe5e#32 from by decide] at heP0
  let c12 : BioCoreState := { c11 with pc := 0xe5e#32, regs := { c11.regs with
    X2 := 0x0f38#32, X10 := 0x0f38#32 } }
  have hJP0 := coreIoExec_jal4_tgt 2 0xe5e .x1 (-758) 2 0xe60#32 0xb68#32 c12 im6
    c2P5_dec.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld6 hnt11 hnp11 rfl
  obtain ⟨c13, hePF0, hnt13, hnp13, hpc13, _, h13x2, _⟩ :=
    c2_push_fifo_exec 0 { setSReg c12 .x1 0xe60#32 with pc := 0xb68#32 } im6 zInv
      hld6 hnt11 hnp11 rfl
      (by dsimp only [setSReg, BioRegs.set, c12]; decide)
      (by dsimp only [setSReg, BioRegs.set, c12]; decide)
      (by simpa [setSReg, BioRegs.set, c12] using hrZi)
  dsimp only [setSReg, BioRegs.set, c12] at hpc13 h13x2
  have h13pc : c13.pc = 0xe60#32 := by rw [hpc13]; decide
  have h13sp : c13.regs.X2 = 0x0f38#32 := h13x2
  have hP1 := coreIoExec_of_slBlock4 2 1 0xe60 c2P5Push1Ops c13 im6 []
    c2P5_dec.2.2.2.2.2.2.2.2.2.2.2.1 hld6 hnt13 hnp13 h13pc
    (by dsimp only [SLBlock4Pre, c2P5Push1Ops, Mini4Pre, execMini4]; trivial)
  have heP1 := hP1.1
  dsimp only [evalSLBlock4, c2P5Push1Ops, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at heP1
  simp only [h13pc, h13sp, BitVec.add_zero,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from by decide,
    show (0xe60#32 : BitVec 32) + 4#32 = 0xe64#32 from by decide] at heP1
  let c14 : BioCoreState := { c13 with pc := 0xe64#32, regs := { c13.regs with
    X2 := 0x0f38#32, X10 := 0x0f38#32 } }
  have hJP1 := coreIoExec_jal4_tgt 2 0xe64 .x1 (-748) 2 0xe66#32 0xb78#32 c14 im6
    c2P5_dec.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld6 hnt13 hnp13 rfl
  obtain ⟨c15, hePF1, hnt15, hnp15, hpc15, _, h15x2, _⟩ :=
    c2_push_fifo_exec 1 { setSReg c14 .x1 0xe66#32 with pc := 0xb78#32 } im6 zInv
      hld6 hnt13 hnp13 rfl
      (by dsimp only [setSReg, BioRegs.set, c14]; decide)
      (by dsimp only [setSReg, BioRegs.set, c14]; decide)
      (by simpa [setSReg, BioRegs.set, c14] using hrZi)
  dsimp only [setSReg, BioRegs.set, c14] at hpc15 h15x2
  have h15pc : c15.pc = 0xe66#32 := by rw [hpc15]; decide
  have h15sp : c15.regs.X2 = 0x0f38#32 := h15x2
  -- Pop & freeze x, pop & freeze y, pack encode(R), push -> FIFO2
  have hPX := coreIoExec_of_slBlock4 2 1 0xe66 c2P5PopXOps c15 im6 []
    c2P5_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld6 hnt15 hnp15 h15pc
    (by dsimp only [SLBlock4Pre, c2P5PopXOps, Mini4Pre, execMini4]; trivial)
  have hePX := hPX.1
  dsimp only [evalSLBlock4, c2P5PopXOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hePX
  simp only [h15pc, h15sp, BitVec.zero_add,
    show (0xe66#32 : BitVec 32) + 2#32 = 0xe68#32 from by decide] at hePX
  let c16 : BioCoreState := { c15 with pc := 0xe68#32, regs := { c15.regs with
    X2 := 0x0f38#32, X10 := 0x0f38#32 } }
  have hJPX := coreIoExec_jal4_tgt 2 0xe68 .x1 (-936) 2 0xe6a#32 0xac0#32 c16 im6
    c2P5_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld6 hnt15 hnp15 rfl
  obtain ⟨c17, im7, hePopX, hrX, _, hld7, hnt17, hnp17, hpc17, _, h17x2, h17x10⟩ :=
    c2_pop_x18_exec { setSReg c16 .x1 0xe6a#32 with pc := 0xac0#32 } im6 xRaw hx
      hld6 hnt15 hnp15 rfl
      (by dsimp only [setSReg, BioRegs.set, c16]; decide)
      (by dsimp only [setSReg, BioRegs.set, c16]; decide)
      (by dsimp only [setSReg, BioRegs.set, c16]; decide)
  dsimp only [setSReg, BioRegs.set, c16] at hrX hpc17 h17x2 h17x10
  have h17pc : c17.pc = 0xe6a#32 := by rw [hpc17]; decide
  have h17sp : c17.regs.X2 = 0x0f38#32 := h17x2
  have hJFX := coreIoExec_jal4_tgt 2 0xe6a .x1 (-3182) 4 0xe6e#32 0x01fc#32 c17 im7
    c2P5_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld7 hnt17 hnp17 h17pc
  obtain ⟨c18, im8, heFrzX, hrXF, _, hld8, hnt18, hnp18, hpc18, _, h18x2, _⟩ :=
    c2_fe_freeze_exec { setSReg c17 .x1 0xe6e#32 with pc :=
      0x01fc#32 } im7 xRaw hld7 hnt17 hnp17 rfl
      (by dsimp only [setSReg, BioRegs.set]; rw [h17sp]; decide)
      (by dsimp only [setSReg, BioRegs.set]; rw [h17sp]; decide)
      (by dsimp only [setSReg, BioRegs.set]; rw [h17sp]; decide)
      (by dsimp only [setSReg, BioRegs.set]; rw [h17x10]; decide)
      (by dsimp only [setSReg, BioRegs.set]; rw [h17x10]; decide)
      (by dsimp only [setSReg, BioRegs.set]; rw [h17x10]; decide)
      (by dsimp only [setSReg, BioRegs.set]; rw [h17x10, h17sp]; exact .inr (by decide))
      (by dsimp only [setSReg, BioRegs.set]; rw [h17x10]; exact hrX)
  dsimp only [setSReg, BioRegs.set] at hrXF hpc18 h18x2
  rw [h17x10] at hrXF
  have h18pc : c18.pc = 0xe6e#32 := by rw [hpc18]; decide
  have h18sp : c18.regs.X2 = 0x0f38#32 := h18x2.trans h17sp
  have hPY := coreIoExec_of_slBlock4 2 1 0xe6e c2P5PopYOps c18 im8 []
    c2P5_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld8 hnt18 hnp18 h18pc
    (by dsimp only [SLBlock4Pre, c2P5PopYOps, Mini4Pre, execMini4]; trivial)
  have hePY := hPY.1
  dsimp only [evalSLBlock4, c2P5PopYOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hePY
  simp only [h18pc, h18sp, show (32 : Int64).toBitVec.setWidth 32 = 32#32 from by decide,
    show (0xe6e#32 : BitVec 32) + 2#32 = 0xe70#32 from by decide] at hePY
  let c19 : BioCoreState := { c18 with pc := 0xe70#32, regs := { c18.regs with
    X2 := 0x0f38#32, X10 := 0x0f38#32 + 32#32 } }
  have hJPY := coreIoExec_jal4_tgt 2 0xe70 .x1 (-916) 2 0xe72#32 0xadc#32 c19 im8
    c2P5_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld8 hnt18 hnp18 rfl
  obtain ⟨c20, im9, hePopY, hrY, hag89, hld9, hnt20, hnp20, hpc20, _, h20x2, h20x10⟩ :=
    c2_pop_x19_exec { setSReg c19 .x1 0xe72#32 with pc := 0xadc#32 } im8 yRaw hy
      hld8 hnt18 hnp18 rfl
      (by dsimp only [setSReg, BioRegs.set, c19]; decide)
      (by dsimp only [setSReg, BioRegs.set, c19]; decide)
      (by dsimp only [setSReg, BioRegs.set, c19]; decide)
  dsimp only [setSReg, BioRegs.set, c19] at hrY hag89 hpc20 h20x2 h20x10
  have h20pc : c20.pc = 0xe72#32 := by rw [hpc20]; decide
  have h20sp : c20.regs.X2 = 0x0f38#32 := h20x2
  have hJFY := coreIoExec_jal4_tgt 2 0xe72 .x1 (-3190) 4 0xe76#32 0x01fc#32 c20 im9
    c2P5_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld9 hnt20 hnp20 h20pc
  obtain ⟨c21, im10, heFrzY, hrYF, hag9a, hld10, hnt21, hnp21, hpc21, _, h21x2, _⟩ :=
    c2_fe_freeze_exec { setSReg c20 .x1 0xe76#32 with pc :=
      0x01fc#32 } im9 yRaw hld9 hnt20 hnp20 rfl
      (by dsimp only [setSReg, BioRegs.set]; rw [h20sp]; decide)
      (by dsimp only [setSReg, BioRegs.set]; rw [h20sp]; decide)
      (by dsimp only [setSReg, BioRegs.set]; rw [h20sp]; decide)
      (by dsimp only [setSReg, BioRegs.set]; rw [h20x10]; decide)
      (by dsimp only [setSReg, BioRegs.set]; rw [h20x10]; decide)
      (by dsimp only [setSReg, BioRegs.set]; rw [h20x10]; decide)
      (by dsimp only [setSReg, BioRegs.set]; rw [h20x10, h20sp]; exact .inr (by decide))
      (by dsimp only [setSReg, BioRegs.set]; rw [h20x10]; exact hrY)
  dsimp only [setSReg, BioRegs.set] at hrYF hag9a hpc21 h21x2
  rw [h20x10] at hrYF hag9a
  have h21pc : c21.pc = 0xe76#32 := by rw [hpc21]; decide
  have h21sp : c21.regs.X2 = 0x0f38#32 := h21x2.trans h20sp
  have hx0_10 : im10.readWord ((0x0f38#32).extractLsb' 2 10) = xFrz.getD 0 0#32 := by
    dsimp only [xFrz]
    rw [hag9a _ (.inl (by decide)) (by rw [h20sp]; exact .inr (by decide)),
      hag89 _ (.inl (by decide)), ← hrXF]; rfl
  have hy7_10 : im10.readWord ((0x0f38#32 + 60#32).extractLsb' 2 10) = yFrz.getD 7 0#32 := by
    dsimp only [yFrz]
    rw [← hrYF]; simp [readWords]
  have hPk := coreIoExec_of_slBlock4 2 6 0xe76 c2P5PackOps c21 im10 []
    c2P5_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld10 hnt21 hnp21 h21pc (by
      simp only [SLBlock4Pre, c2P5PackOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, h21sp, isLocalWordAddr, isCoreStackAddr, coreStackBase]
      exact ⟨by decide, trivial, by decide, trivial, by decide, trivial, trivial⟩)
  have hePk := hPk.1
  have hld11 := hPk.2.1
  dsimp only [evalSLBlock4, c2P5PackOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hePk hld11
  simp only [h21pc, h21sp, BitVec.add_zero, hx0_10, hy7_10,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from by decide,
    show (60 : Int64).toBitVec.setWidth 32 = 60#32 from by decide,
    show (32 : Int64).toBitVec.setWidth 32 = 32#32 from by decide,
    show (31 : Int64).toBitVec.toNat = 31 from rfl,
    show (0xe76#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 =
      0xe82#32 from by decide] at hePk hld11
  let im11 := im10.writeWord ((0x0f38#32 + 60#32).extractLsb' 2 10)
    (yFrz.getD 7 0#32 ||| (xFrz.getD 0 0#32 <<< 31))
  let c22 : BioCoreState := { c21 with pc := 0xe82#32, regs := { c21.regs with
    X2 := 0x0f38#32, X10 := 0x0f38#32 + 32#32, X13 := xFrz.getD 0 0#32 <<< 31,
    X14 := yFrz.getD 7 0#32 ||| (xFrz.getD 0 0#32 <<< 31) } }
  have hEnc11 : readWords im11 (0x0f38#32 + 32#32) 8 = encR := by
    have hag : imemAgreeOutside im10 im11 (0x0f38 / 4 + 15) (0x0f38 / 4 + 16) :=
      imemAgreeOutside_writeWord (by decide) (by decide) _
    have h7 : readWords im11 (0x0f38#32 + 32#32) 7 = yFrz.take 7 := by
      dsimp only [yFrz]
      rw [readWords_eq_of_agreeOutside hag (by decide) (by decide) (.inl (by decide)), ← hrYF]
      simp [readWords]
    have hSplit : readWords im11 (0x0f38#32 + 32#32) 8 = readWords im11 (0x0f38#32 + 32#32) 7 ++
        [im11.readWord ((0x0f38#32 + 60#32).extractLsb' 2 10)] := by
      simp [readWords]
    rw [hSplit, h7]; simp only [im11, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte]; rfl
  have hJP2 := coreIoExec_jal4_tgt 2 0xe82 .x1 (-762) 2 0xe84#32 0xb88#32 c22 im11
    c2P5_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld11 hnt21 hnp21 rfl
  obtain ⟨c23, hePEnc, hnt23, hnp23, hpc23, _, h23x2, _⟩ :=
    c2_push_fifo_exec 2 { setSReg c22 .x1 0xe84#32 with pc := 0xb88#32 } im11 encR
      hld11 hnt21 hnp21 rfl
      (by dsimp only [setSReg, BioRegs.set, c22]; decide)
      (by dsimp only [setSReg, BioRegs.set, c22]; decide)
      (by simpa [setSReg, BioRegs.set, c22] using hEnc11)
  dsimp only [setSReg, BioRegs.set, c22] at hpc23 h23x2
  have hFull := ((((((((((he1.trans hJD).trans hePopD).trans (hJFD.trans heFrzD)).trans
    ((heBP.trans hJSub).trans heSub)).trans ((heSwP.trans hJSw).trans heSw)).trans
    ((heP0.trans hJP0).trans hePF0)).trans ((heP1.trans hJP1).trans hePF1)).trans
    (((hePX.trans hJPX).trans hePopX).trans (hJFX.trans heFrzX))).trans
    (((hePY.trans hJPY).trans hePopY).trans (hJFY.trans heFrzY))).trans
    ((hePk.trans hJP2).trans hePEnc))
  exact (coreIoExec_cast2 (by
    generalize c2PopX18Tr dFinal = t1; generalize c2FeFreezeTr = t2; generalize c2FeSubTr = t3
    generalize c2Cswap32Tr = t4; generalize c2PushFifoTr 0 zInv = t5
    generalize c2PushFifoTr 1 zInv = t6; generalize c2PopX18Tr xRaw = t7
    generalize c2PopX19Tr yRaw = t8; generalize c2PushFifoTr 2 encR = t9
    simp only [purePcs, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append]) hFull).conseq (fun _ _ h => h) (fun c im ⟨hc, him⟩ => by
    subst hc; subst him; exact ⟨hld11, hnt23, hnp23, by rw [hpc23]; decide, h23x2⟩)

/-- **Core 2 Phase 4 Final Round (`rem = 0`, 10+10) + Phase 5 (`0xdb2 -> 0xe94`):**
freezes `d`, computes `z_inv = ±d -> C0/C1`, freezes `x` and `y`, packs `encode(R) -> FIFO2`,
reads clock, pushes cycle count (`fifoPushAny 3`), signals `ev2`, parks at `.Lc2_done` (`0xe94`). -/
theorem c2_sg_last_and_phase5_exec (m f0 g0 fSign : BitVec 32)
    (dFinal xRaw yRaw : List (BitVec 32))
    (hd : dFinal.length = 8) (hx : xRaw.length = 8) (hy : yRaw.length = 8) :
    let res := c2SwarMat45 true m f0 g0
    let u := res.2.2.2.1
    let v := res.2.2.2.2.1
    let dFrz := feFreeze8 dFinal
    let pSubD := pfSub8 p25519Words dFrz
    let zInv := cswap8 (fSign.sshiftRight 31) dFrz pSubD
    let xFrz := feFreeze8 xRaw
    let yFrz := feFreeze8 yRaw
    let encR := yFrz.take 7 ++ [yFrz.getD 7 0#32 ||| (xFrz.getD 0 0#32 <<< 31)]
    CoreIoExec 2
      (purePcs ([0xdb2, 0xdb4, 0xdb6, 0xdb8, 0xdba].map (BitVec.ofNat 32)) ++
       c2DivstepsHalfTr true ++
       purePcs ([0xdbc, 0xdc0, 0xdc2, 0xdc4, 0xdc6].map (BitVec.ofNat 32)) ++
       c2DivstepsHalfTr true ++
       purePcs ([0xdc8, 0xdcc, 0xdd0, 0xdd4, 0xdd8, 0xddc, 0xde0, 0xde4, 0xde8, 0xdec,
         0xdf0, 0xdf4].map (BitVec.ofNat 32)) ++
       [(0xdf6#32, .fifoPush 3 u), (0xdf8#32, .fifoPush 3 v),
        (0xdfa#32, .pure), (0xdfc#32, .pure), (0xdfe#32, .evWait 16#32),
        (0xe00#32, .evClr 16#24), (0xe02#32, .pure),
        (0xe18#32, .pure), (0xe1a#32, .fifoPush 0 u), (0xe1c#32, .fifoPush 0 v),
        (0xe1e#32, .pure), (0xe20#32, .pure)] ++ c2WaitEvTr 8#32 ++
       [(0xe22#32, .fifoPop 3 fSign), (0xe24#32, .pure), (0xe26#32, .pure), (0xe28#32, .pure)] ++
       c2PopX18Tr dFinal ++ [(0xe2a#32, .pure)] ++ c2FeFreezeTr ++
       purePcs ([0xe2e, 0xe30, 0xe32, 0xe34, 0xe36, 0xe38, 0xe3a, 0xe3c, 0xe3e, 0xe40, 0xe42,
         0xe44, 0xe46, 0xe48, 0xe4a].map (BitVec.ofNat 32)) ++ c2FeSubTr ++
       purePcs ([0xe4e, 0xe50, 0xe52, 0xe54, 0xe56].map (BitVec.ofNat 32)) ++ c2Cswap32Tr ++
       purePcs ([0xe5a, 0xe5e].map (BitVec.ofNat 32)) ++ c2PushFifoTr 0 zInv ++
       purePcs ([0xe60, 0xe64].map (BitVec.ofNat 32)) ++ c2PushFifoTr 1 zInv ++
       purePcs ([0xe66, 0xe68].map (BitVec.ofNat 32)) ++ c2PopX18Tr xRaw ++
       [(0xe6a#32, .pure)] ++ c2FeFreezeTr ++
       purePcs ([0xe6e, 0xe70].map (BitVec.ofNat 32)) ++ c2PopX19Tr yRaw ++
       [(0xe72#32, .pure)] ++ c2FeFreezeTr ++
       purePcs ([0xe76, 0xe78, 0xe7a, 0xe7c, 0xe7e, 0xe80, 0xe82].map (BitVec.ofNat 32)) ++
       c2PushFifoTr 2 encR ++
       [(0xe84#32, .readClk), (0xe86#32, .pure), (0xe88#32, .pure), (0xe8a#32, .pure),
        (0xe8c#32, .pure), (0xe8e#32, .fifoPushAny 3), (0xe90#32, .pure), (0xe92#32, .evSet 4#24)])
      (C2SgState m f0 g0 1)
      (fun c im => CoreEndState 2 c im ∧ c.pc = 0x0e94#32 ∧ coreImemLoaded 2 im) := by
  dsimp only
  obtain ⟨res0, hres0⟩ : ∃ x, x = c2SwarMat45 true m f0 g0 := ⟨_, rfl⟩
  rw [← hres0]
  let u := res0.2.2.2.1
  let v := res0.2.2.2.2.1
  let dFrz := feFreeze8 dFinal
  let pSubD := pfSub8 p25519Words dFrz
  let zInv := cswap8 (fSign.sshiftRight 31) dFrz pSubD
  let xFrz := feFreeze8 xRaw
  let yFrz := feFreeze8 yRaw
  let encR := yFrz.take 7 ++ [yFrz.getD 7 0#32 ||| (xFrz.getD 0 0#32 <<< 31)]
  have hCore := c2_sg_core_exec 0 (by decide) m f0 g0
  dsimp only at hCore
  rw [show decide (0 = 0) = true from rfl, ite_eq_left rfl, ← hres0] at hCore
  have hDoneW : CoreIoExec 2
      ([(0xe18#32, .pure), (0xe1a#32, .fifoPush 0 u), (0xe1c#32, .fifoPush 0 v),
        (0xe1e#32, .pure), (0xe20#32, .pure)] ++ c2WaitEvTr 8#32)
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0xe18#32 ∧ c.regs.X2 = 0x0f38#32 ∧ c.regs.X14 = u ∧ c.regs.X3 = v)
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0xe22#32 ∧ c.regs.X2 = 0x0f38#32) := by
    refine coreIoExec_bind2 fun c0 im0 ⟨hload, hnt, hnp, hpc, hsp, hu, hv⟩ => ?_
    have h1 := coreIoExec_of_slBlock4 2 4 0xe18 c2SgDonePreOps c0 im0 [] c2P5_dec.1
      hload hnt hnp hpc (by dsimp only [SLBlock4Pre, c2SgDonePreOps, Mini4Pre, execMini4]; trivial)
    have he1 := h1.1
    dsimp only [evalSLBlock4, c2SgDonePreOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at he1
    simp only [hpc, hu, hv, BitVec.zero_add,
      show (8 : Int64).toBitVec.setWidth 32 = 8#32 from by decide,
      show (0xe18#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0xe20#32 from by decide] at he1
    let c1 : BioCoreState := { c0 with pc := 0xe20#32, regs := { c0.regs with
      X3 := v, X10 := 8#32, X14 := u } }
    have hJ := coreIoExec_jal4_tgt 2 0xe20 .x1 (-816) 2 0xe22#32 0xaf0#32 c1 im0
      c2P5_dec.2.1 (by decide) (by decide) hload hnt hnp rfl
    let c2 : BioCoreState := { setSReg c1 .x1 0xe22#32 with pc := 0xaf0#32 }
    have hW := c2_wait_ev_exec c2 im0 hload hnt hnp rfl
      (by dsimp only [c2, setSReg, BioRegs.set, c1]; decide)
    exact ((he1.trans hJ).trans hW).conseq (fun _ _ h => h) (fun c im ⟨_, hc, him⟩ => by
      subst hc; subst him
      exact ⟨hload, hnt, hnp, by dsimp only [c2, setSReg, BioRegs.set, c1]; decide, hsp⟩)
  have hP5Body := c2_phase5_body_exec fSign dFinal xRaw yRaw hd hx hy
  have hClkEnd : CoreIoExec 2
      [(0xe84#32, .readClk), (0xe86#32, .pure), (0xe88#32, .pure), (0xe8a#32, .pure),
       (0xe8c#32, .pure), (0xe8e#32, .fifoPushAny 3), (0xe90#32, .pure), (0xe92#32, .evSet 4#24)]
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0xe84#32 ∧ c.regs.X2 = 0x0f38#32)
      (fun c im => CoreEndState 2 c im ∧ c.pc = 0x0e94#32 ∧ coreImemLoaded 2 im) := by
    have hRd : CoreIoExec 2 [(0xe84#32, .readClk)]
        (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = 0xe84#32 ∧ c.regs.X2 = 0x0f38#32)
        (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = 0xe86#32 ∧ c.regs.X2 = 0x0f38#32) := by
      refine coreIoExec_bind2 fun c0 im0 ⟨hload, hnt, hnp, hpc, hsp⟩ => ?_
      exact (coreIoExec_readClk4 2 0xe84 .x13 2 0xe86#32 c0 im0
        c2P5_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) hload hnt hnp hpc).conseq
        (fun _ _ h => h) (fun c im ⟨⟨_, hc⟩, him⟩ => by
          subst hc; subst him; exact ⟨hload, hnt, hnp, rfl, hsp⟩)
    have hTail : CoreIoExec 2
        [(0xe86#32, .pure), (0xe88#32, .pure), (0xe8a#32, .pure), (0xe8c#32, .pure),
         (0xe8e#32, .fifoPushAny 3), (0xe90#32, .pure), (0xe92#32, .evSet 4#24)]
        (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = 0xe86#32 ∧ c.regs.X2 = 0x0f38#32)
        (fun c im => CoreEndState 2 c im ∧ c.pc = 0x0e94#32 ∧ coreImemLoaded 2 im) := by
      refine coreIoExec_bind2 fun c0 im0 ⟨hload, hnt, hnp, hpc, hsp⟩ => ?_
      have h1 := coreIoExec_of_slBlock4 2 4 0xe86 c2P5ClkCalcOps c0 im0 []
        c2P5_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt hnp hpc (by
          simp only [SLBlock4Pre, c2P5ClkCalcOps, Mini4Pre, getSReg, BioRegs.get, hsp,
            isLocalWordAddr]
          exact ⟨by decide, trivial, trivial, trivial, trivial⟩)
      have he1 := h1.1
      dsimp only [evalSLBlock4, c2P5ClkCalcOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set] at he1
      simp only [hpc, show (0xe86#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 =
        0xe8e#32 from by decide] at he1
      let c1 : BioCoreState := { c0 with pc := 0xe8e#32, regs := { c0.regs with
        X13 := ((c0.regs.X13 -
          im0.readWord ((c0.regs.X2 + (196 : Int64).toBitVec.setWidth 32).extractLsb' 2 10)) <<<
          (2 : Int64).toBitVec.toNat).ushiftRight (2 : Int64).toBitVec.toNat
        X14 := im0.readWord ((c0.regs.X2 + (196 : Int64).toBitVec.setWidth 32).extractLsb' 2 10) } }
      have h2 := coreIoExec_of_slBlock4 2 1 0xe8e c2P5PushClkOps c1 im0 []
        c2P5_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt hnp rfl
        (by dsimp only [SLBlock4Pre, c2P5PushClkOps, Mini4Pre, execMini4]; trivial)
      have he2 := h2.1
      dsimp only [evalSLBlock4, c2P5PushClkOps, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c1] at he2
      simp only [show (0xe8e#32 : BitVec 32) + 2#32 = 0xe90#32 from by decide] at he2
      have he2Any := coreIoExec_fifoPush_to_any he2
      let c2 : BioCoreState := { c1 with pc := 0xe90#32 }
      have h3 := coreIoExec_of_slBlock4 2 2 0xe90 c2P5EvDoneOps c2 im0 []
        c2P5_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt hnp rfl
        (by dsimp only [SLBlock4Pre, c2P5EvDoneOps, Mini4Pre, execMini4]; trivial)
      have he3 := h3.1
      dsimp only [evalSLBlock4, c2P5EvDoneOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c2] at he3
      simp only [BitVec.zero_add, show (4 : Int64).toBitVec.setWidth 32 = 4#32 from by decide,
        show (4#32 : BitVec 32).extractLsb' 0 24 = 4#24 from by decide,
        show (0xe90#32 : BitVec 32) + 2#32 + 2#32 = 0xe94#32 from by decide] at he3
      exact ((he1.trans he2Any).trans he3).conseq (fun _ _ h => h) (fun c im ⟨hc, him⟩ => by
        subst hc; subst him
        exact ⟨coreEndState_selfLoop 2 (by decide) 0xe94 2 _ im
          c2P5_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hload hnt hnp rfl, rfl, hload⟩)
    exact hRd.trans hTail
  have hCore' : CoreIoExec 2 _ (C2SgState m f0 g0 1)
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0xe18#32 ∧ c.regs.X2 = 0x0f38#32 ∧ c.regs.X14 = u ∧ c.regs.X3 = v) :=
    hCore.conseq (fun _ _ h => h) (fun _ _ h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩)
  exact coreIoExec_cast2 (by
    dsimp only [u, v, zInv, encR, pSubD, dFrz, xFrz, yFrz]
    generalize c2DivstepsHalfTr true = dh
    generalize c2WaitEvTr 8#32 = w8
    generalize c2PopX18Tr dFinal = t1; generalize c2FeFreezeTr = t2; generalize c2FeSubTr = t3
    generalize c2Cswap32Tr = t4
    generalize c2PushFifoTr 0 (cswap8 (fSign.sshiftRight 31) (feFreeze8 dFinal)
      (pfSub8 p25519Words (feFreeze8 dFinal))) = t5
    generalize c2PushFifoTr 1 (cswap8 (fSign.sshiftRight 31) (feFreeze8 dFinal)
      (pfSub8 p25519Words (feFreeze8 dFinal))) = t6
    generalize c2PopX18Tr xRaw = t7; generalize c2PopX19Tr yRaw = t8
    generalize c2PushFifoTr 2 ((feFreeze8 yRaw).take 7 ++
      [(feFreeze8 yRaw).getD 7 0#32 ||| ((feFreeze8 xRaw).getD 0 0#32 <<< 31)]) = t9
    simp only [List.append_assoc, List.cons_append, List.nil_append])
    (((hCore'.trans hDoneW).trans hP5Body).trans hClkEnd)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio
