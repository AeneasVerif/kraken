/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.Core2Ct
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.Core2Phase45
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.StepEngine

/-!
# Full Core 2 Instruction-by-Instruction Driver (`Ed25519_4Bio.Core2Driver`)

End-to-end zero-Kraken-TCB `CoreIoExec 2` specification for `ed25519_4core_c2` from reset
(`pc = 0x0000`) to `.Lc2_done` (`pc = 0x0e94`, `CoreEndState 2`), re-exporting all witness,
IO-trace, non-`c2_madd` PC-uniformity, and RTL-cycle-balanced CT theorems from `Core2Ct`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length imemAgreeOutside imemAgreeOutside_writeWord
   readWords_eq_of_agreeOutside p25519Words getSReg setSReg)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency (limbs32Val)

/-! ## 3. Core 2 `main` Decoded Blocks, Certificates & Phases 1–3 -/

private noncomputable def c2StartOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0, .imm .lui .x2 .x0 1, 4)]

private noncomputable def c2MainProOps : List (Nat × MiniOp4 × Nat) :=
  [(0xc84, .imm .addi .x2 .x2 (-200), 4)]

private noncomputable def c2MainPopROps : List (Nat × MiniOp4 × Nat) :=
  [(0xc8a, .sw .x13 .x2 196, 2), (0xc8c, .imm .addi .x10 .x2 144, 2)]

private noncomputable def c2OddInitOps : List (Nat × MiniOp4 × Nat) :=
  [(0xc90, .lw .x13 .x2 144, 2), (0xc92, .imm .andi .x13 .x13 1, 2),
   (0xc94, .imm .addi .x8 .x13 (-1), 4), (0xc98, .imm .lui .x11 .x0 1, 4),
   (0xc9c, .imm .addi .x11 .x11 (-348), 4), (0xca0, .imm .addi .x10 .x2 144, 2),
   (0xca2, .imm .addi .x5 .x0 0, 2), (0xca4, .imm .addi .x12 .x0 8, 2)]

private noncomputable def c2OddStepOps : List (Nat × MiniOp4 × Nat) :=
  [(0xca6, .lw .x13 .x10 0, 2), (0xca8, .lw .x14 .x11 0, 2),
   (0xcaa, .bin .and .x14 .x14 .x8, 2), (0xcac, .bin .add .x15 .x13 .x14, 4),
   (0xcb0, .bin .sltu .x9 .x15 .x14, 4), (0xcb4, .bin .add .x15 .x15 .x5, 2),
   (0xcb6, .bin .sltu .x7 .x15 .x5, 4), (0xcba, .bin .add .x5 .x9 .x7, 4),
   (0xcbe, .sw .x15 .x10 0, 2), (0xcc0, .imm .addi .x10 .x10 4, 2),
   (0xcc2, .imm .addi .x11 .x11 4, 2), (0xcc4, .imm .addi .x12 .x12 (-1), 2)]

private noncomputable def c2ShrInitOps : List (Nat × MiniOp4 × Nat) :=
  [(0xcc8, .imm .addi .x10 .x2 144, 2), (0xcca, .imm .addi .x12 .x0 7, 2)]

private noncomputable def c2ShrStepOps : List (Nat × MiniOp4 × Nat) :=
  [(0xccc, .lw .x13 .x10 0, 2), (0xcce, .lw .x14 .x10 4, 2),
   (0xcd0, .imm .srli .x13 .x13 1, 2), (0xcd2, .imm .slli .x14 .x14 31, 2),
   (0xcd4, .bin .or .x13 .x13 .x14, 2), (0xcd6, .sw .x13 .x10 0, 2),
   (0xcd8, .imm .addi .x10 .x10 4, 2), (0xcda, .imm .addi .x12 .x12 (-1), 2)]

private noncomputable def c2ShrEndOps : List (Nat × MiniOp4 × Nat) :=
  [(0xcde, .lw .x13 .x2 172, 2), (0xce0, .imm .srli .x13 .x13 1, 2),
   (0xce2, .imm .slli .x5 .x5 31, 2), (0xce4, .bin .or .x13 .x13 .x5, 4),
   (0xce8, .sw .x13 .x2 172, 2), (0xcea, .imm .addi .x13 .x0 128, 4),
   (0xcee, .sw .x13 .x2 176, 2), (0xcf0, .imm .addi .x10 .x0 21, 2),
   (0xcf2, .imm .addi .x11 .x0 1, 2)]

private noncomputable def c2Z4InitOps : List (Nat × MiniOp4 × Nat) :=
  [(0xcf6, .fifoPush 0 .x10, 2), (0xcf8, .fifoPush 1 .x10, 2),
   (0xcfa, .imm .addi .x13 .x0 192, 4), (0xcfe, .evSet .x13, 2),
   (0xd00, .bin .add .x10 .x0 .x2, 2), (0xd02, .imm .addi .x11 .x0 8, 2)]

private noncomputable def c2Z4StepOps : List (Nat × MiniOp4 × Nat) :=
  [(0xd04, .sw .x0 .x10 0, 4), (0xd08, .imm .addi .x10 .x10 4, 2),
   (0xd0a, .imm .addi .x11 .x11 (-1), 2)]

private noncomputable def c2Z4EndOps : List (Nat × MiniOp4 × Nat) :=
  [(0xd0e, .imm .addi .x13 .x0 4, 2), (0xd10, .sw .x13 .x2 0, 2),
   (0xd12, .imm .addi .x10 .x0 21, 2), (0xd14, .imm .addi .x11 .x0 0, 2)]

private noncomputable def c2InitW4Ops : List (Nat × MiniOp4 × Nat) :=
  [(0xd18, .bin .add .x9 .x0 .x10, 2), (0xd1a, .imm .addi .x10 .x0 4, 2)]

private noncomputable def c2InitBcOps : List (Nat × MiniOp4 × Nat) :=
  [(0xd1e, .bin .add .x10 .x0 .x9, 2)]

private noncomputable def c2InitMaddOps : List (Nat × MiniOp4 × Nat) :=
  [(0xd22, .imm .addi .x11 .x0 20, 2), (0xd24, .imm .addi .x12 .x0 1, 2)]

private noncomputable def c2InitIterOps : List (Nat × MiniOp4 × Nat) :=
  [(0xd28, .imm .addi .x10 .x0 20, 2), (0xd2a, .sw .x10 .x2 180, 2)]

private noncomputable def c2LpSqrOps : List (Nat × MiniOp4 × Nat) :=
  [(0xd2c, .imm .addi .x10 .x2 32, 2), (0xd2e, .bin .add .x11 .x0 .x2, 2)]

private noncomputable def c2LpDblOps : List (Nat × MiniOp4 × Nat) :=
  [(0xd34, .imm .addi .x10 .x2 32, 2), (0xd36, .imm .addi .x11 .x2 32, 2)]

private noncomputable def c2LpW8Ops : List (Nat × MiniOp4 × Nat) :=
  [(0xd3c, .imm .addi .x10 .x0 8, 2)]

private noncomputable def c2LpSubOps : List (Nat × MiniOp4 × Nat) :=
  [(0xd40, .imm .addi .x10 .x2 32, 2), (0xd42, .imm .addi .x12 .x2 68, 2)]

private noncomputable def c2LpMulOps : List (Nat × MiniOp4 × Nat) :=
  [(0xd46, .bin .add .x10 .x0 .x2, 2), (0xd48, .imm .addi .x11 .x2 32, 2),
   (0xd4a, .imm .addi .x12 .x2 68, 2)]

private noncomputable def c2LpW16Ops : List (Nat × MiniOp4 × Nat) :=
  [(0xd50, .imm .addi .x10 .x0 16, 2)]

private noncomputable def c2LpBcHiOps : List (Nat × MiniOp4 × Nat) :=
  [(0xd54, .lw .x10 .x2 188, 2)]

private noncomputable def c2LpMdHiOps : List (Nat × MiniOp4 × Nat) :=
  [(0xd58, .lw .x11 .x2 180, 2), (0xd5a, .imm .addi .x12 .x0 0, 2)]

private noncomputable def c2LpBcLoOps : List (Nat × MiniOp4 × Nat) :=
  [(0xd5e, .lw .x10 .x2 188, 2)]

private noncomputable def c2LpMdLoOps : List (Nat × MiniOp4 × Nat) :=
  [(0xd62, .lw .x11 .x2 180, 2), (0xd64, .imm .addi .x11 .x11 (-1), 2),
   (0xd66, .imm .addi .x12 .x0 1, 2)]

private noncomputable def c2LpDecOps : List (Nat × MiniOp4 × Nat) :=
  [(0xd6a, .lw .x5 .x2 180, 2), (0xd6c, .imm .addi .x5 .x5 (-1), 2),
   (0xd6e, .sw .x5 .x2 180, 2)]

set_option maxRecDepth 4000 in
private theorem c2MainP1_dec :
    decodeSLBlock4 2 0x0 1 = some c2StartOps ∧
    checkJal4At 2 0x4 .x0 3200 4 = true ∧
    decodeSLBlock4 2 0xc84 1 = some c2MainProOps ∧
    checkReadClk4At 2 0xc88 .x13 2 = true ∧
    decodeSLBlock4 2 0xc8a 2 = some c2MainPopROps ∧
    checkJal4At 2 0xc8e .x1 (-462) 2 = true ∧
    decodeSLBlock4 2 0xc90 8 = some c2OddInitOps ∧
    decodeSLBlock4 2 0xca6 12 = some c2OddStepOps ∧
    checkBranch4At 2 0xcc6 1 .x12 .x0 (-32) 2 = true ∧
    decodeSLBlock4 2 0xcc8 2 = some c2ShrInitOps ∧
    decodeSLBlock4 2 0xccc 8 = some c2ShrStepOps ∧
    checkBranch4At 2 0xcdc 1 .x12 .x0 (-16) 2 = true ∧
    decodeSLBlock4 2 0xcde 9 = some c2ShrEndOps ∧
    checkJal4At 2 0xcf4 .x1 (-332) 2 = true ∧
    decodeSLBlock4 2 0xcf6 6 = some c2Z4InitOps ∧
    decodeSLBlock4 2 0xd04 3 = some c2Z4StepOps ∧
    checkBranch4At 2 0xd0c 1 .x11 .x0 (-8) 2 = true ∧
    decodeSLBlock4 2 0xd0e 4 = some c2Z4EndOps ∧
    checkJal4At 2 0xd16 .x1 (-366) 2 = true ∧
    decodeSLBlock4 2 0xd18 2 = some c2InitW4Ops ∧
    checkJal4At 2 0xd1c .x1 (-556) 2 = true ∧
    decodeSLBlock4 2 0xd1e 1 = some c2InitBcOps ∧
    checkJal4At 2 0xd20 .x1 374 2 = true ∧
    decodeSLBlock4 2 0xd22 2 = some c2InitMaddOps ∧
    checkJal4At 2 0xd26 .x1 (-306) 2 = true ∧
    decodeSLBlock4 2 0xd28 2 = some c2InitIterOps :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 4000 in
private theorem c2MainLoop_dec :
    decodeSLBlock4 2 0xd2c 2 = some c2LpSqrOps ∧
    checkJal4At 2 0xd30 .x1 (-2786) 4 = true ∧
    decodeSLBlock4 2 0xd34 2 = some c2LpDblOps ∧
    checkJal4At 2 0xd38 .x1 (-3376) 4 = true ∧
    decodeSLBlock4 2 0xd3c 1 = some c2LpW8Ops ∧
    checkJal4At 2 0xd3e .x1 (-590) 2 = true ∧
    decodeSLBlock4 2 0xd40 2 = some c2LpSubOps ∧
    checkJal4At 2 0xd44 .x1 (-588) 2 = true ∧
    decodeSLBlock4 2 0xd46 3 = some c2LpMulOps ∧
    checkJal4At 2 0xd4c .x1 (-2812) 4 = true ∧
    decodeSLBlock4 2 0xd50 1 = some c2LpW16Ops ∧
    checkJal4At 2 0xd52 .x1 (-610) 2 = true ∧
    decodeSLBlock4 2 0xd54 1 = some c2LpBcHiOps ∧
    checkJal4At 2 0xd56 .x1 320 2 = true ∧
    decodeSLBlock4 2 0xd58 2 = some c2LpMdHiOps ∧
    checkJal4At 2 0xd5c .x1 (-360) 2 = true ∧
    decodeSLBlock4 2 0xd5e 1 = some c2LpBcLoOps ∧
    checkJal4At 2 0xd60 .x1 310 2 = true ∧
    decodeSLBlock4 2 0xd62 3 = some c2LpMdLoOps ∧
    checkJal4At 2 0xd68 .x1 (-372) 2 = true ∧
    decodeSLBlock4 2 0xd6a 3 = some c2LpDecOps ∧
    checkBranch4At 2 0xd70 3 .x5 .x0 (-68) 4 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl⟩

private def C2CombState (pc : BitVec 32) (zVals bs : List (BitVec 32))
    (iter : Option Nat) (nextCmd : Option (BitVec 32))
    (c : BioCoreState) (im : Imem) : Prop :=
  coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
  c.pc = pc ∧ c.regs.X2 = 0x0f38#32 ∧
  readWords im 0x0f38#32 8 = zVals ∧
  readWords im (0x0f38#32 + 144#32) 9 = bs ∧
  (match iter with
   | none => True
   | some j => im.readWord ((0x0f38#32 + 180#32).extractLsb' 2 10) = BitVec.ofNat 32 j) ∧
  (match nextCmd with
   | none => True
   | some cmd => im.readWord ((0x0f38#32 + 188#32).extractLsb' 2 10) = cmd)

private theorem bv32_sub1_c2 (k : Nat) (hk1 : 1 ≤ k) (hk : k < 2 ^ 32) :
    BitVec.ofNat 32 k + 0xffffffff#32 = BitVec.ofNat 32 (k - 1) := by
  have hm : (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hm, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem c2_odd_add_loop_exec (mask : BitVec 32) (k : Nat) (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    (c0 : BioCoreState) (im0 : Imem) (rs ls : List (BitVec 32)) (cin : BitVec 32)
    (hrl : rs.length = k) (hll : ls.length = k)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0xca6#32) (h5 : c0.regs.X5 = cin) (h8 : c0.regs.X8 = mask)
    (h10 : c0.regs.X10 = (0x0f38#32 + 144#32) + BitVec.ofNat 32 (4 * (8 - k)))
    (h11 : c0.regs.X11 = 0x0ea4#32 + BitVec.ofNat 32 (4 * (8 - k)))
    (h12 : c0.regs.X12 = BitVec.ofNat 32 k)
    (hR : readWords im0 ((0x0f38#32 + 144#32) + BitVec.ofNat 32 (4 * (8 - k))) k = rs)
    (hL : readWords im0 (0x0ea4#32 + BitVec.ofNat 32 (4 * (8 - k))) k = ls) :
    let res := c2OddAddLoop mask rs ls cin
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec 2
        (purePcs ((List.replicate k [0xca6, 0xca8, 0xcaa, 0xcac, 0xcb0, 0xcb4, 0xcb6, 0xcba,
          0xcbe, 0xcc0, 0xcc2, 0xcc4, 0xcc6]).flatten.map (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = cF ∧ im = imF) ∧
      readWords imF ((0x0f38#32 + 144#32) + BitVec.ofNat 32 (4 * (8 - k))) k = res.1 ∧
      imemAgreeOutside im0 imF ((0x0f38 + 144) / 4 + (8 - k)) ((0x0f38 + 144) / 4 + 8) ∧
      coreImemLoaded 2 imF ∧ cF.trapped = false ∧ cF.pendingWb = none ∧
      cF.pc = 0xcc8#32 ∧ cF.regs.X2 = c0.regs.X2 ∧ cF.regs.X5 = res.2 := by
  induction k generalizing c0 im0 rs ls cin with
  | zero => omega
  | succ m ih =>
    rcases rs with _ | ⟨r, rrest⟩; · simp at hrl
    rcases ls with _ | ⟨l, lrest⟩; · simp at hll
    have hr : im0.readWord (((0x0f38#32 + 144#32) +
      BitVec.ofNat 32 (4 * (8 - (m + 1)))).extractLsb' 2 10) = r := by
      simp only [readWords, List.cons.injEq] at hR; exact hR.1
    have hl : im0.readWord ((0x0ea4#32 + BitVec.ofNat 32 (4 * (8 - (m + 1)))).extractLsb' 2 10) =
      l := by
      simp only [readWords, List.cons.injEq] at hL; exact hL.1
    have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
    have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
    have hA10 : ((0x0f38#32 + 144#32) + BitVec.ofNat 32 (4 * (8 - (m + 1)))).toNat =
        0x0f38 + 144 + 4 * (8 - (m + 1)) := by simp [BitVec.toNat_add]; omega
    have hA11 : (0x0ea4#32 + BitVec.ofNat 32 (4 * (8 - (m + 1)))).toNat =
        0x0ea4 + 4 * (8 - (m + 1)) := by simp [BitVec.toNat_add]; omega
    have hadd10 : (0x0f38#32 + 144#32) + BitVec.ofNat 32 (4 * (8 - (m + 1))) + 4#32 =
        (0x0f38#32 + 144#32) + BitVec.ofNat 32 (4 * (8 - m)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    have hadd11 : 0x0ea4#32 + BitVec.ofNat 32 (4 * (8 - (m + 1))) + 4#32 =
        0x0ea4#32 + BitVec.ofNat 32 (4 * (8 - m)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    have hS := coreIoExec_of_slBlock4 2 12 0xca6 c2OddStepOps c0 im0 []
      c2MainP1_dec.2.2.2.2.2.2.2.1 hload hnt hnp hpc (by
        dsimp only [SLBlock4Pre, c2OddStepOps, Mini4Pre, execMini4, getSReg, setSReg,
          BioRegs.get, BioRegs.set]
        simp only [h0, BitVec.add_zero, h10, h11]
        have hsb : coreStackBase 2 ≤ 0x0f38 := by decide
        exact ⟨⟨by rw [hA10]; omega, by rw [hA10]; omega⟩,
          ⟨by rw [hA11]; omega, by rw [hA11]; omega⟩, trivial, trivial, trivial, trivial,
          trivial, trivial, ⟨by rw [hA10]; omega, by rw [hA10]; omega, by rw [hA10]; omega⟩,
          trivial, trivial, trivial, trivial⟩)
    have heS := hS.1
    have hld1 := hS.2.1
    dsimp only [evalSLBlock4, c2OddStepOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at heS hld1
    let lm := l &&& mask
    let s1 := r + lm
    let c1v : BitVec 32 := if s1.ult lm then 1#32 else 0#32
    let s2 := s1 + cin
    let c2v : BitVec 32 := if s2.ult cin then 1#32 else 0#32
    have hcnt' : c0.regs.X12 + 0xffffffff#32 = BitVec.ofNat 32 m := by
      rw [h12]; exact bv32_sub1_c2 (m + 1) (by omega) (by omega)
    simp only [h0, h4, hm1, hpc, h5, h8, h10, h11, hcnt', BitVec.add_zero, hr, hl, hadd10, hadd11,
      show (0xca6#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 4#32 + 4#32 + 2#32 +
        2#32 + 2#32 + 2#32 = 0xcc6#32 from by decide] at heS hld1
    let im1 := im0.writeWord
      (((0x0f38#32 + 144#32) + BitVec.ofNat 32 (4 * (8 - (m + 1)))).extractLsb' 2 10) s2
    let c1 : BioCoreState := { c0 with pc := 0xcc6#32, regs := { c0.regs with
      X5 := c1v + c2v, X7 := c2v, X8 := mask, X9 := c1v,
      X10 := (0x0f38#32 + 144#32) + BitVec.ofNat 32 (4 * (8 - m)),
      X11 := 0x0ea4#32 + BitVec.ofNat 32 (4 * (8 - m)),
      X12 := BitVec.ofNat 32 m, X13 := r, X14 := lm, X15 := s2 } }
    have hBr := coreIoExec_branch4_tgt 2 0xcc6 1 .x12 .x0 (-32) 2 0xca6#32 0xcc8#32 c1 im1
      c2MainP1_dec.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld1 hnt hnp rfl
    have hcond : (BitVec.ofNat 32 m != 0#32) = decide (m ≠ 0) := by
      have hcc : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
      rcases hcc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [getSReg, BioRegs.get, c1, hcond] at hBr
    have hIdx : (((0x0f38#32 + 144#32) +
      BitVec.ofNat 32 (4 * (8 - (m + 1)))).extractLsb' 2 10).toNat =
        (0x0f38 + 144) / 4 + (8 - (m + 1)) := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hA10]; omega
    have hag01 : imemAgreeOutside im0 im1 ((0x0f38 + 144) / 4 + (8 - (m + 1)))
        ((0x0f38 + 144) / 4 + (8 - (m + 1)) + 1) :=
      imemAgreeOutside_writeWord (by omega) (by omega) _
    cases m with
    | zero =>
      have hn1 : rrest = [] := List.eq_nil_of_length_eq_zero (by simpa using hrl)
      have hn2 : lrest = [] := List.eq_nil_of_length_eq_zero (by simpa using hll)
      subst hn1; subst hn2
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hBr
      refine ⟨{ c1 with pc := 0xcc8#32 }, im1, coreIoExec_cast2 rfl (heS.trans hBr), ?_, hag01,
        hld1, hnt, hnp, rfl, rfl, rfl⟩
      simp only [readWords, im1, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte, c2OddAddLoop,
        s2, s1, lm]
    | succ m' =>
      rw [show decide (m' + 1 ≠ 0) = true from by simp] at hBr
      simp only [↓reduceIte] at hBr
      have hRestR : readWords im1 ((0x0f38#32 + 144#32) + BitVec.ofNat 32 (4 * (8 - (m' + 1))))
          (m' + 1) = rrest := by
        have hA' : ((0x0f38#32 + 144#32) + BitVec.ofNat 32 (4 * (8 - (m' + 1)))).toNat =
            0x0f38 + 144 + 4 * (8 - (m' + 1)) := by simp [BitVec.toNat_add]; omega
        rw [readWords_eq_of_agreeOutside hag01 (by omega) (by omega) (.inr (by omega))]
        simp only [readWords, hadd10, List.cons.injEq] at hR; exact hR.2
      have hRestL : readWords im1 (0x0ea4#32 + BitVec.ofNat 32 (4 * (8 - (m' + 1))))
          (m' + 1) = lrest := by
        have hA' : (0x0ea4#32 + BitVec.ofNat 32 (4 * (8 - (m' + 1)))).toNat =
            0x0ea4 + 4 * (8 - (m' + 1)) := by simp [BitVec.toNat_add]; omega
        rw [readWords_eq_of_agreeOutside hag01 (by omega) (by omega) (.inl (by omega))]
        simp only [readWords, hadd11, List.cons.injEq] at hL; exact hL.2
      obtain ⟨cF, imF, heR, hrR, hag1F, hldF, hntF, hnpF, hpcF, hfx2, hfx5⟩ :=
        ih (by omega) (by omega) { c1 with pc := 0xca6#32 } im1 rrest lrest (c1v + c2v)
          (by simpa using hrl) (by simpa using hll)
            hld1 hnt hnp rfl rfl rfl rfl rfl rfl hRestR hRestL
      have htr : (purePcs ([0xca6, 0xca8, 0xcaa, 0xcac, 0xcb0, 0xcb4, 0xcb6, 0xcba,
          0xcbe, 0xcc0, 0xcc2, 0xcc4].map (BitVec.ofNat 32)) ++ [(0xcc6#32, BioIoOp.pure)]) ++
          purePcs ((List.replicate (m' + 1) [0xca6, 0xca8, 0xcaa, 0xcac, 0xcb0, 0xcb4, 0xcb6, 0xcba,
            0xcbe, 0xcc0, 0xcc2, 0xcc4, 0xcc6]).flatten.map (BitVec.ofNat 32)) =
          purePcs ((List.replicate (m' + 2) [0xca6, 0xca8, 0xcaa, 0xcac, 0xcb0, 0xcb4, 0xcb6, 0xcba,
            0xcbe, 0xcc0, 0xcc2, 0xcc4, 0xcc6]).flatten.map (BitVec.ofNat 32)) := by
        simp only [List.replicate_succ, List.flatten_cons, purePcs, List.map_cons,
          List.map_nil, List.cons_append, List.nil_append]
      refine ⟨cF, imF, coreIoExec_cast2 htr ((heS.trans hBr).trans heR), ?_,
        (imemAgreeOutside_mono hag01 (Nat.le_refl _) (by omega)).trans
          (imemAgreeOutside_mono hag1F (by omega) (Nat.le_refl _)),
        hldF, hntF, hnpF, hpcF, hfx2, hfx5⟩
      conv => lhs; unfold readWords
      rw [hadd10, hrR, hag1F _ (.inl (by omega))]
      simp only [im1, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte, c2OddAddLoop,
        s2, s1, lm, c1v, c2v]

private theorem pre_c2ShrStep (c0 : BioCoreState) (im0 : Imem) (km1 : Int64)
    (hl0 : isLocalWordAddr c0.regs.X10) (hl4 : isLocalWordAddr (c0.regs.X10 + 4#32))
    (hs0 : isCoreStackAddr 2 c0.regs.X10) :
    SLBlock4Pre 2
      [(0xccc, .lw .x13 .x10 0, 2), (0xcce, .lw .x14 .x10 4, 2),
       (0xcd0, .imm .srli .x13 .x13 1, 2), (0xcd2, .imm .slli .x14 .x14 31, 2),
       (0xcd4, .bin .or .x13 .x13 .x14, 2), (0xcd6, .sw .x13 .x10 0, 2),
       (0xcd8, .imm .addi .x10 .x10 4, 2), (0xcda, .imm .addi .x12 .x12 km1, 2)] c0 im0 [] := by
  have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  simp only [SLBlock4Pre, Mini4Pre, execMini4, getSReg, setSReg, BioRegs.get, BioRegs.set,
    h0, h4, BitVec.add_zero]
  exact ⟨hl0, hl4, trivial, trivial, trivial, hs0, trivial, trivial, trivial⟩

private theorem eval_c2ShrStep (c0 : BioCoreState) (im0 : Imem) (hpc : c0.pc = 0xccc#32)
    (km1 : Int64) (p0 p' cnt' k0 k1 : BitVec 32)
    (hp0 : c0.regs.X10 = p0) (hr0 : im0.readWord (p0.extractLsb' 2 10) = k0)
    (hr1 : im0.readWord (p'.extractLsb' 2 10) = k1)
    (hp' : p0 + 4#32 = p') (hcnt' : c0.regs.X12 + km1.toBitVec.setWidth 32 = cnt') :
    let w := (k0.ushiftRight 1) ||| (k1 <<< 31)
    evalSLBlock4
      [(0xccc, .lw .x13 .x10 0, 2), (0xcce, .lw .x14 .x10 4, 2),
       (0xcd0, .imm .srli .x13 .x13 1, 2), (0xcd2, .imm .slli .x14 .x14 31, 2),
       (0xcd4, .bin .or .x13 .x13 .x14, 2), (0xcd6, .sw .x13 .x10 0, 2),
       (0xcd8, .imm .addi .x10 .x10 4, 2), (0xcda, .imm .addi .x12 .x12 km1, 2)] c0 im0 [] =
      ({ c0 with pc := 0xcdc#32, regs := { c0.regs with
          X10 := p', X12 := cnt', X13 := w, X14 := k1 <<< 31 } },
       im0.writeWord (p0.extractLsb' 2 10) w, [],
       purePcs ([0xccc, 0xcce, 0xcd0, 0xcd2, 0xcd4, 0xcd6, 0xcd8, 0xcda].map (BitVec.ofNat 32))) :=
         by
  have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  simp only [evalSLBlock4, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg, BioRegs.get,
    BioRegs.set, hpc, h0, h4, BitVec.add_zero, hp0, hr0, hp', hr1, hcnt',
    show (1 : Int64).toBitVec.toNat = 1 from rfl, show (31 : Int64).toBitVec.toNat = 31 from rfl,
    purePcs, List.map_cons, List.map_nil]
  rfl

private theorem c2_shr_loop_exec (k : Nat) (hk1 : 1 ≤ k) (hk7 : k ≤ 7)
    (c0 : BioCoreState) (im0 : Imem) (ks : List (BitVec 32)) (hkl : ks.length = k + 1)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0xccc#32)
    (h10 : c0.regs.X10 = (0x0f38#32 + 144#32) + BitVec.ofNat 32 (4 * (7 - k)))
    (h12 : c0.regs.X12 = BitVec.ofNat 32 k)
    (hK : readWords im0 ((0x0f38#32 + 144#32) + BitVec.ofNat 32 (4 * (7 - k))) (k + 1) = ks) :
    let shrList : List (BitVec 32) → List (BitVec 32) := fun l =>
      List.zipWith (fun (a b : BitVec 32) => (a.ushiftRight 1) ||| (b <<< 31)) l
        (match l with | [] => [] | _ :: t => t)
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec 2
        (purePcs ((List.replicate k [0xccc, 0xcce, 0xcd0, 0xcd2, 0xcd4, 0xcd6, 0xcd8,
          0xcda, 0xcdc]).flatten.map (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = cF ∧ im = imF) ∧
      readWords imF ((0x0f38#32 + 144#32) + BitVec.ofNat 32 (4 * (7 - k))) k = shrList ks ∧
      imemAgreeOutside im0 imF ((0x0f38 + 144) / 4 + (7 - k)) ((0x0f38 + 144) / 4 + 7) ∧
      coreImemLoaded 2 imF ∧ cF.trapped = false ∧ cF.pendingWb = none ∧
      cF.pc = 0xcde#32 ∧ cF.regs.X2 = c0.regs.X2 ∧ cF.regs.X5 = c0.regs.X5 := by
  induction k generalizing c0 im0 ks with
  | zero => omega
  | succ m ih =>
    rcases ks with _ | ⟨k0, _ | ⟨k1, rest⟩⟩
    · simp at hkl
    · simp at hkl
    have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
    have hA10 : ((0x0f38#32 + 144#32) + BitVec.ofNat 32 (4 * (7 - (m + 1)))).toNat =
        0x0f38 + 144 + 4 * (7 - (m + 1)) := by simp [BitVec.toNat_add]; omega
    have hadd10 : (0x0f38#32 + 144#32) + BitVec.ofNat 32 (4 * (7 - (m + 1))) + 4#32 =
        (0x0f38#32 + 144#32) + BitVec.ofNat 32 (4 * (7 - m)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    have hr0 : im0.readWord (((0x0f38#32 + 144#32) +
      BitVec.ofNat 32 (4 * (7 - (m + 1)))).extractLsb' 2 10) = k0 := by
      simp only [readWords, List.cons.injEq] at hK; exact hK.1
    have hr1 : im0.readWord (((0x0f38#32 + 144#32) + BitVec.ofNat 32 (4 * (7 - (m + 1))) +
      4#32).extractLsb' 2 10) = k1 := by
      simp only [readWords, List.cons.injEq] at hK; exact hK.2.1
    have hA4 : ((0x0f38#32 + 144#32) + BitVec.ofNat 32 (4 * (7 - (m + 1))) + 4#32).toNat =
        0x0f38 + 144 + 4 * (7 - (m + 1)) + 4 := by simp [BitVec.toNat_add]; omega
    have hsb : coreStackBase 2 ≤ 0x0f38 := by decide
    have hS := coreIoExec_of_slBlock4 2 8 0xccc c2ShrStepOps c0 im0 []
      c2MainP1_dec.2.2.2.2.2.2.2.2.2.2.1 hload hnt hnp hpc
      (pre_c2ShrStep c0 im0 (-1)
        (by rw [h10]; exact ⟨by rw [hA10]; omega, by rw [hA10]; omega⟩)
        (by rw [h10]; exact ⟨by rw [hA4]; omega, by rw [hA4]; omega⟩)
        (by rw [h10]; exact ⟨by rw [hA10]; omega, by rw [hA10]; omega, by rw [hA10]; omega⟩))
    have hcnt' : c0.regs.X12 + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 m := by
      rw [h12, hm1]; exact bv32_sub1_c2 (m + 1) (by omega) (by omega)
    let w := (k0.ushiftRight 1) ||| (k1 <<< 31)
    let im1 := im0.writeWord
      (((0x0f38#32 + 144#32) + BitVec.ofNat 32 (4 * (7 - (m + 1)))).extractLsb' 2 10) w
    let c1 : BioCoreState := { c0 with pc := 0xcdc#32, regs := { c0.regs with
      X10 := (0x0f38#32 + 144#32) + BitVec.ofNat 32 (4 * (7 - m)),
      X12 := BitVec.ofNat 32 m, X13 := w, X14 := k1 <<< 31 } }
    have heqS :=
      eval_c2ShrStep c0 im0 hpc (-1) _ _ _ k0 k1 h10 hr0 (by rw [← hadd10]; exact hr1) hadd10 hcnt'
    change evalSLBlock4 c2ShrStepOps c0 im0 [] = _ at heqS
    rw [heqS] at hS
    rcases hS with ⟨heS, hld1, -⟩
    have hBr := coreIoExec_branch4_tgt 2 0xcdc 1 .x12 .x0 (-16) 2 0xccc#32 0xcde#32 c1 im1
      c2MainP1_dec.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld1 hnt hnp rfl
    have hcond : (BitVec.ofNat 32 m != 0#32) = decide (m ≠ 0) := by
      have hcc : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hcc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [getSReg, BioRegs.get, c1, hcond] at hBr
    have hIdx : (((0x0f38#32 + 144#32) +
      BitVec.ofNat 32 (4 * (7 - (m + 1)))).extractLsb' 2 10).toNat =
        (0x0f38 + 144) / 4 + (7 - (m + 1)) := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hA10]; omega
    have hag01 : imemAgreeOutside im0 im1 ((0x0f38 + 144) / 4 + (7 - (m + 1)))
        ((0x0f38 + 144) / 4 + (7 - (m + 1)) + 1) :=
      imemAgreeOutside_writeWord (by omega) (by omega) _
    cases m with
    | zero =>
      have hn : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hkl)
      subst hn
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hBr
      refine ⟨{ c1 with pc := 0xcde#32 }, im1, coreIoExec_cast2 rfl (heS.trans hBr), ?_, hag01,
        hld1, hnt, hnp, rfl, rfl, rfl⟩
      simp only [readWords, im1, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte,
        List.zipWith_cons_cons, List.zipWith_nil_right, w]
    | succ m' =>
      rw [show decide (m' + 1 ≠ 0) = true from by simp] at hBr
      simp only [↓reduceIte] at hBr
      have hRestK : readWords im1 ((0x0f38#32 + 144#32) + BitVec.ofNat 32 (4 * (7 - (m' + 1))))
          (m' + 2) = k1 :: rest := by
        have hA' : ((0x0f38#32 + 144#32) + BitVec.ofNat 32 (4 * (7 - (m' + 1)))).toNat =
            0x0f38 + 144 + 4 * (7 - (m' + 1)) := by simp [BitVec.toNat_add]; omega
        rw [readWords_eq_of_agreeOutside hag01 (by omega) (by omega) (.inr (by omega))]
        conv at hK => lhs; unfold readWords
        simp only [hadd10, List.cons.injEq] at hK; exact hK.2
      obtain ⟨cF, imF, heR, hrR, hag1F, hldF, hntF, hnpF, hpcF, hfx2, hfx5⟩ :=
        ih (by omega) (by omega) { c1 with pc := 0xccc#32 } im1 (k1 :: rest)
          (by simpa using hkl) hld1 hnt hnp rfl rfl rfl hRestK
      have htr : (purePcs ([0xccc, 0xcce, 0xcd0, 0xcd2, 0xcd4, 0xcd6, 0xcd8,
        0xcda].map (BitVec.ofNat 32)) ++
          [(0xcdc#32, BioIoOp.pure)]) ++
          purePcs ((List.replicate (m' + 1) [0xccc, 0xcce, 0xcd0, 0xcd2, 0xcd4, 0xcd6, 0xcd8,
            0xcda, 0xcdc]).flatten.map (BitVec.ofNat 32)) =
          purePcs ((List.replicate (m' + 2) [0xccc, 0xcce, 0xcd0, 0xcd2, 0xcd4, 0xcd6, 0xcd8,
            0xcda, 0xcdc]).flatten.map (BitVec.ofNat 32)) := by
        simp only [List.replicate_succ, List.flatten_cons, purePcs, List.map_cons,
          List.map_nil, List.cons_append, List.nil_append]
      refine ⟨cF, imF, coreIoExec_cast2 htr ((heS.trans hBr).trans heR), ?_,
        (imemAgreeOutside_mono hag01 (Nat.le_refl _) (by omega)).trans
          (imemAgreeOutside_mono hag1F (by omega) (Nat.le_refl _)),
        hldF, hntF, hnpF, hpcF, hfx2, hfx5⟩
      conv => lhs; unfold readWords
      rw [hadd10, hrR, hag1F _ (.inl (by omega))]
      simp only [im1, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte,
        List.zipWith_cons_cons, w]

private theorem c2_z4_loop_exec (k : Nat) (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0xd04#32)
    (h10 : c0.regs.X10 = 0x0f38#32 + BitVec.ofNat 32 (4 * (8 - k)))
    (h11 : c0.regs.X11 = BitVec.ofNat 32 k) :
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec 2 (purePcs ((List.replicate k [0xd04, 0xd08, 0xd0a,
        0xd0c]).flatten.map (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = cF ∧ im = imF) ∧
      readWords imF (0x0f38#32 + BitVec.ofNat 32 (4 * (8 - k))) k = List.replicate k 0#32 ∧
      imemAgreeOutside im0 imF (0x0f38 / 4 + (8 - k)) (0x0f38 / 4 + 8) ∧
      coreImemLoaded 2 imF ∧ cF.trapped = false ∧ cF.pendingWb = none ∧
      cF.pc = 0xd0e#32 ∧ cF.regs.X2 = c0.regs.X2 := by
  induction k generalizing c0 im0 with
  | zero => omega
  | succ m ih =>
    have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
    have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
    have hA10 : (0x0f38#32 + BitVec.ofNat 32 (4 * (8 - (m + 1)))).toNat =
        0x0f38 + 4 * (8 - (m + 1)) := by simp [BitVec.toNat_add]; omega
    have hadd10 : 0x0f38#32 + BitVec.ofNat 32 (4 * (8 - (m + 1))) + 4#32 =
        0x0f38#32 + BitVec.ofNat 32 (4 * (8 - m)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    have hS := coreIoExec_of_slBlock4 2 3 0xd04 c2Z4StepOps c0 im0 []
      c2MainP1_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt hnp hpc (by
        dsimp only [SLBlock4Pre, c2Z4StepOps, Mini4Pre, execMini4, getSReg, setSReg,
          BioRegs.get, BioRegs.set]
        rw [h0, BitVec.add_zero, h10]
        have hsb : coreStackBase 2 ≤ 0x0f38 := by decide
        exact ⟨⟨by rw [hA10]; omega, by rw [hA10]; omega, by rw [hA10]; omega⟩, trivial, trivial,
          trivial⟩)
    have heS := hS.1
    have hld1 := hS.2.1
    dsimp only [evalSLBlock4, c2Z4StepOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at heS hld1
    have hcnt' : c0.regs.X11 + 0xffffffff#32 = BitVec.ofNat 32 m := by
      rw [h11]; exact bv32_sub1_c2 (m + 1) (by omega) (by omega)
    simp only [h0, h4, hm1, hpc, h10, hcnt', BitVec.add_zero, hadd10,
      show (0xd04#32 : BitVec 32) + 4#32 + 2#32 + 2#32 = 0xd0c#32 from by decide] at heS hld1
    let im1 :=
      im0.writeWord ((0x0f38#32 + BitVec.ofNat 32 (4 * (8 - (m + 1)))).extractLsb' 2 10) 0#32
    let c1 : BioCoreState := { c0 with pc := 0xd0c#32, regs := { c0.regs with
      X10 := 0x0f38#32 + BitVec.ofNat 32 (4 * (8 - m)), X11 := BitVec.ofNat 32 m } }
    have hBr := coreIoExec_branch4_tgt 2 0xd0c 1 .x11 .x0 (-8) 2 0xd04#32 0xd0e#32 c1 im1
      c2MainP1_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld1 hnt hnp rfl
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
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hBr
      refine ⟨{ c1 with pc := 0xd0e#32 }, im1, heS.trans hBr, ?_, hag01, hld1, hnt, hnp, rfl, rfl⟩
      simp only [readWords, im1, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte,
        List.replicate]
    | succ m' =>
      rw [show decide (m' + 1 ≠ 0) = true from by simp] at hBr
      simp only [↓reduceIte] at hBr
      obtain ⟨cF, imF, heR, hrR, hag1F, hldF, hntF, hnpF, hpcF, hfx2⟩ :=
        ih (by omega) (by omega) { c1 with pc := 0xd04#32 } im1 hld1 hnt hnp rfl rfl rfl
      have htr : (purePcs ([0xd04, 0xd08, 0xd0a].map (BitVec.ofNat 32)) ++
        [(0xd0c#32, BioIoOp.pure)]) ++
          purePcs ((List.replicate (m' + 1) [0xd04, 0xd08, 0xd0a,
            0xd0c]).flatten.map (BitVec.ofNat 32)) =
          purePcs ((List.replicate (m' + 2) [0xd04, 0xd08, 0xd0a,
            0xd0c]).flatten.map (BitVec.ofNat 32)) := by
        simp only [List.replicate_succ, List.flatten_cons, purePcs, List.map_cons,
          List.map_nil, List.cons_append, List.nil_append]
      refine ⟨cF, imF, htr ▸ (heS.trans hBr).trans heR, ?_,
        (imemAgreeOutside_mono hag01 (Nat.le_refl _) (by omega)).trans
          (imemAgreeOutside_mono hag1F (by omega) (Nat.le_refl _)),
        hldF, hntF, hnpF, hpcF, hfx2⟩
      conv => lhs; unfold readWords
      rw [hadd10, hrR, hag1F _ (.inl (by omega))]
      simp only [im1, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte, List.replicate]

private theorem eval_c2OddInit (c3 : BioCoreState) (im2 : Imem) (hpc : c3.pc = 0xc90#32)
    (hsp : c3.regs.X2 = 0x0f38#32) (km1 km348 : Int64) (r0 mask : BitVec 32)
    (hr0 : im2.readWord ((0x0f38#32 + 144#32).extractLsb' 2 10) = r0)
    (hmask : (r0 &&& 1#32) + km1.toBitVec.setWidth 32 = mask)
    (h11 : 1#32 <<< 12 + km348.toBitVec.setWidth 32 = 0x0ea4#32) :
    evalSLBlock4
      [(0xc90, .lw .x13 .x2 144, 2), (0xc92, .imm .andi .x13 .x13 1, 2),
       (0xc94, .imm .addi .x8 .x13 km1, 4), (0xc98, .imm .lui .x11 .x0 1, 4),
       (0xc9c, .imm .addi .x11 .x11 km348, 4), (0xca0, .imm .addi .x10 .x2 144, 2),
       (0xca2, .imm .addi .x5 .x0 0, 2), (0xca4, .imm .addi .x12 .x0 8, 2)] c3 im2 [] =
      ({ c3 with pc := 0xca6#32, regs := { c3.regs with
          X2 := 0x0f38#32, X5 := 0#32, X8 := mask, X10 := 0x0f38#32 + 144#32,
          X11 := 0x0ea4#32, X12 := 8#32, X13 := r0 &&& 1#32 } },
       im2, [], purePcs ([0xc90, 0xc92, 0xc94, 0xc98, 0xc9c, 0xca0, 0xca2,
         0xca4].map (BitVec.ofNat 32))) := by
  have h144 : (144 : Int64).toBitVec.setWidth 32 = 144#32 := by decide
  have h1 : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
  have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h8 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  simp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg, BioRegs.get, BioRegs.set,
    hpc, hsp, hr0, h144, h1, h0, h8, BitVec.zero_add, hmask, h11, purePcs, List.map_cons,
    List.map_nil]
  rfl

private theorem c2CmdOfWords_eq (bs : List (BitVec 32)) (h : Fin 2) (j : Nat)
    (hlt : (combDecodeCmd 6 (combExtractBits 6 22 (limbs32Val bs) h.val j)).2 < 32) :
    c2CmdOfWords bs h j =
      (if c2CmdNeg bs h j then 0x80000000#32 else 0#32) |||
        BitVec.ofNat 32 (32 * (32 * h.val + (⟨_, hlt⟩ : Fin 32).val)) := rfl

private theorem c2_phase1_partB1_exec (bs : List (BitVec 32)) (hbs : bs.length = 9) :
    let cmdHi21 := c2CmdOfWords bs 1 21
    let cmdLo21 := c2CmdOfWords bs 0 21
    let z4 : List (BitVec 32) := [4#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32]
    CoreIoExec 2
      ([(0xcf4#32, .pure)] ++ c2GetCmdTr true ++
       [(0xcf6#32, .fifoPush 0 cmdHi21), (0xcf8#32, .fifoPush 1 cmdHi21),
        (0xcfa#32, .pure), (0xcfe#32, .evSet 192#24)] ++
       purePcs (([0xd00, 0xd02] ++ (List.replicate 8 [0xd04, 0xd08, 0xd0a, 0xd0c]).flatten ++
         [0xd0e, 0xd10, 0xd12, 0xd14, 0xd16]).map (BitVec.ofNat 32)) ++
       c2GetCmdTr false ++
       purePcs ([0xd18, 0xd1a, 0xd1c].map (BitVec.ofNat 32)) ++ c2WaitEvTr 4#32)
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0xcf4#32 ∧ c.regs.X2 = 0x0f38#32 ∧ c.regs.X10 = 21#32 ∧ c.regs.X11 = 1#32 ∧
        readWords im (0x0f38#32 + 144#32) 9 = bs)
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0xd1e#32 ∧ c.regs.X2 = 0x0f38#32 ∧ c.regs.X9 = cmdLo21 ∧
        readWords im 0x0f38#32 8 = z4 ∧ readWords im (0x0f38#32 + 144#32) 9 = bs) := by
  intro cmdHi21 cmdLo21 z4
  refine coreIoExec_bind2 fun c0 im0 ⟨hload, hnt, hnp, hpc, hsp, h10, h11, hrB⟩ => ?_
  have hJ1 := coreIoExec_jal4_tgt 2 0xcf4 .x1 (-332) 2 0xcf6#32 0xba8#32 c0 im0
    c2MainP1_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hload hnt hnp hpc
  let c1 : BioCoreState := { setSReg c0 .x1 0xcf6#32 with pc := 0xba8#32 }
  obtain ⟨c2, heCmd1, hnt2, hnp2, hpc2, _, h2x2, h2x10⟩ :=
    c2_get_cmd_exec c1 im0 bs hbs 1 21 (by decide) hload hnt hnp rfl
      (by simp [c1, setSReg, BioRegs.set, h10]) (by simp [c1, setSReg, BioRegs.set, h11])
      (by dsimp only [c1, setSReg, BioRegs.set]; rw [hsp]; decide)
      (by dsimp only [c1, setSReg, BioRegs.set]; rw [hsp]; decide)
      (by dsimp only [c1, setSReg, BioRegs.set]; rw [hsp]; exact hrB)
  dsimp only [c1, setSReg, BioRegs.set] at hpc2 h2x2
  have h2pc : c2.pc = 0xcf6#32 := by rw [hpc2]; decide
  have h2sp : c2.regs.X2 = 0x0f38#32 := h2x2.trans hsp
  have hZ4I := coreIoExec_of_slBlock4 2 6 0xcf6 c2Z4InitOps c2 im0 []
    c2MainP1_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt2 hnp2 h2pc
    (by dsimp only [SLBlock4Pre, c2Z4InitOps, Mini4Pre, execMini4]; trivial)
  have heZ4I := hZ4I.1
  dsimp only [evalSLBlock4, c2Z4InitOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at heZ4I
  have h2x10' : c2.regs.X10 = cmdHi21 := h2x10
  simp only [h2pc, h2sp, h2x10', BitVec.zero_add,
    show (192 : Int64).toBitVec.setWidth 32 = 192#32 from by decide,
    show (192#32 : BitVec 32).extractLsb' 0 24 = 192#24 from by decide,
    show (8 : Int64).toBitVec.setWidth 32 = 8#32 from by decide,
    show (0xcf6#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 = 0xd04#32
      from by decide] at heZ4I
  let c3 : BioCoreState := { c2 with pc := 0xd04#32, regs := { c2.regs with
    X2 := 0x0f38#32, X10 := 0x0f38#32, X11 := 8#32, X13 := 192#32 } }
  obtain ⟨c4, im1, heZ4L, hrZ0, hag01, hld1, hnt4, hnp4, hpc4, h4x2⟩ :=
    c2_z4_loop_exec 8 (by decide) (by decide) c3 im0 hload hnt2 hnp2 rfl (by simp [c3]) rfl
  simp only [show (8 - 8 : Nat) = 0 from rfl, Nat.mul_zero, BitVec.add_zero] at hrZ0 hag01
  have h4sp : c4.regs.X2 = 0x0f38#32 := h4x2
  have hZ4E := coreIoExec_of_slBlock4 2 4 0xd0e c2Z4EndOps c4 im1 []
    c2MainP1_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld1 hnt4 hnp4 hpc4 (by
      dsimp only [SLBlock4Pre, c2Z4EndOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]
      rw [h4sp]
      simp only [isCoreStackAddr, coreStackBase]
      exact ⟨trivial, by decide, trivial, trivial, trivial⟩)
  have heZ4E := hZ4E.1
  have hld2 := hZ4E.2.1
  dsimp only [evalSLBlock4, c2Z4EndOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at heZ4E hld2
  simp only [hpc4, h4sp, BitVec.zero_add, BitVec.add_zero,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from by decide,
    show (4 : Int64).toBitVec.setWidth 32 = 4#32 from by decide,
    show (21 : Int64).toBitVec.setWidth 32 = 21#32 from by decide,
    show (0xd0e#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0xd16#32 from by decide] at heZ4E hld2
  let im2 := im1.writeWord ((0x0f38#32).extractLsb' 2 10) 4#32
  let c5 : BioCoreState := { c4 with pc := 0xd16#32, regs := { c4.regs with
    X2 := 0x0f38#32, X10 := 21#32, X11 := 0#32, X13 := 4#32 } }
  have hrZ4 : readWords im2 0x0f38#32 8 = z4 := by
    have hag12 : imemAgreeOutside im1 im2 (0x0f38 / 4) (0x0f38 / 4 + 1) :=
      imemAgreeOutside_writeWord (by decide) (by decide) _
    have h7 : readWords im2 (0x0f38#32 + 4#32) 7 = List.replicate 7 0#32 := by
      rw [readWords_eq_of_agreeOutside hag12 (by decide) (by decide) (.inr (by decide))]
      have h8 := hrZ0
      simp only [readWords, List.replicate, List.cons.injEq] at h8 ⊢
      exact h8.2
    simp only [readWords, im2, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte]
    have h7' : readWords im2 (0x0f38#32 + 4#32) 7 = [0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32] :=
      h7
    simp only [readWords] at h7'
    exact congrArg (4#32 :: ·) h7'
  have hrB2 : readWords im2 (0x0f38#32 + 144#32) 9 = bs := by
    have hag12 : imemAgreeOutside im1 im2 (0x0f38 / 4) (0x0f38 / 4 + 1) :=
      imemAgreeOutside_writeWord (by decide) (by decide) _
    rw [readWords_eq_of_agreeOutside hag12 (by decide) (by decide) (.inr (by decide)),
      readWords_eq_of_agreeOutside hag01 (by decide) (by decide) (.inr (by decide))]
    exact hrB
  have hJ2 := coreIoExec_jal4_tgt 2 0xd16 .x1 (-366) 2 0xd18#32 0xba8#32 c5 im2
    c2MainP1_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld2 hnt4 hnp4 rfl
  let c6 : BioCoreState := { setSReg c5 .x1 0xd18#32 with pc := 0xba8#32 }
  obtain ⟨c7, heCmd2, hnt7, hnp7, hpc7, _, h7x2, h7x10⟩ :=
    c2_get_cmd_exec c6 im2 bs hbs 0 21 (by decide) hld2 hnt4 hnp4 rfl
      (by simp [c6, setSReg, BioRegs.set, c5]) (by simp [c6, setSReg, BioRegs.set, c5])
      (by dsimp only [c6, setSReg, BioRegs.set, c5]; decide)
      (by dsimp only [c6, setSReg, BioRegs.set, c5]; decide)
      (by dsimp only [c6, setSReg, BioRegs.set, c5]; exact hrB2)
  dsimp only [c6, setSReg, BioRegs.set, c5] at hpc7 h7x2
  have h7pc : c7.pc = 0xd18#32 := by rw [hpc7]; decide
  have h7sp : c7.regs.X2 = 0x0f38#32 := h7x2
  have hW4Pre := coreIoExec_of_slBlock4 2 2 0xd18 c2InitW4Ops c7 im2 []
    c2MainP1_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hld2 hnt7 hnp7 h7pc
    (by dsimp only [SLBlock4Pre, c2InitW4Ops, Mini4Pre, execMini4]; trivial)
  have heW4Pre := hW4Pre.1
  dsimp only [evalSLBlock4, c2InitW4Ops, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at heW4Pre
  have h7x10' : c7.regs.X10 = cmdLo21 := h7x10
  simp only [h7pc, h7x10', BitVec.zero_add,
    show (4 : Int64).toBitVec.setWidth 32 = 4#32 from by decide,
    show (0xd18#32 : BitVec 32) + 2#32 + 2#32 = 0xd1c#32 from by decide] at heW4Pre
  let c8 : BioCoreState := { c7 with pc := 0xd1c#32, regs := { c7.regs with
    X9 := cmdLo21, X10 := 4#32 } }
  have hJW4 := coreIoExec_jal4_tgt 2 0xd1c .x1 (-556) 2 0xd1e#32 0xaf0#32 c8 im2
    c2MainP1_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
    hld2 hnt7 hnp7 rfl
  let c9 : BioCoreState := { setSReg c8 .x1 0xd1e#32 with pc := 0xaf0#32 }
  have hW4 := c2_wait_ev_exec c9 im2 hld2 hnt7 hnp7 rfl
    (by dsimp only [c9, setSReg, BioRegs.set, c8]; decide)
  have hFull := ((((((hJ1.trans heCmd1).trans heZ4I).trans heZ4L).trans heZ4E).trans
    (hJ2.trans heCmd2)).trans (heW4Pre.trans hJW4)).trans hW4
  exact (coreIoExec_cast2 (by
    dsimp only [c9, setSReg, BioRegs.set, c8]
    rw [show decide ((1 : Fin 2).val = 1) = true from rfl,
      show decide ((0 : Fin 2).val = 1) = false from rfl]
    generalize c2GetCmdTr true = t1
    generalize c2GetCmdTr false = t2
    generalize c2WaitEvTr 4#32 = t3
    generalize (List.replicate 8 [0xd04, 0xd08, 0xd0a, 0xd0c]).flatten = r8
    simp only [purePcs, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append]) hFull).conseq
    (fun _ _ h => h) (fun c im ⟨v, hc, him⟩ => by
      subst hc; subst him
      exact ⟨hld2, hnt7, hnp7, by dsimp only [c9, setSReg, BioRegs.set, c8]; decide,
        h7sp, rfl, hrZ4, hrB2⟩)

private theorem c2_phase1_init_exec (w : Core2Witness)
    (hr : w.rWords.length = 8) (hc : w.initLoC.length = 8) :
    let res := c2Phase1InitTr w
    let bs := c2BuildCombWords w.rWords
    CoreIoExec 2 res.1
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧ c.pc = 0#32)
      (C2CombState 0xd2c#32 res.2 bs (some 20) (some (c2CmdOfWords bs 1 20))) := by
  intro res bs
  -- Part A: _start -> pop rWords -> odd-adjust -> shr -> b[0..8] at 144(sp) -> pc = 0xcf4
  have hPartA : CoreIoExec 2
      ([(0x0#32, .pure), (0x4#32, .pure), (0xc84#32, .pure), (0xc88#32, .readClk),
        (0xc8a#32, .pure), (0xc8c#32, .pure), (0xc8e#32, .pure)] ++
       c2PopX18Tr w.rWords ++
       purePcs (([0xc90, 0xc92, 0xc94, 0xc98, 0xc9c, 0xca0, 0xca2, 0xca4] ++
         (List.replicate 8 [0xca6, 0xca8, 0xcaa, 0xcac, 0xcb0, 0xcb4, 0xcb6, 0xcba,
           0xcbe, 0xcc0, 0xcc2, 0xcc4, 0xcc6]).flatten ++
         [0xcc8, 0xcca] ++
         (List.replicate 7 [0xccc, 0xcce, 0xcd0, 0xcd2, 0xcd4, 0xcd6, 0xcd8, 0xcda,
           0xcdc]).flatten ++
         [0xcde, 0xce0, 0xce2, 0xce4, 0xce8, 0xcea, 0xcee, 0xcf0, 0xcf2]).map (BitVec.ofNat 32)))
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧ c.pc = 0#32)
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0xcf4#32 ∧ c.regs.X2 = 0x0f38#32 ∧ c.regs.X10 = 21#32 ∧ c.regs.X11 = 1#32 ∧
        readWords im (0x0f38#32 + 144#32) 9 = bs) := by
    have hClk : CoreIoExec 2 [(0x0#32, .pure), (0x4#32, .pure), (0xc84#32, .pure),
      (0xc88#32, .readClk)]
        (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧ c.pc = 0#32)
        (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = 0xc8a#32 ∧ c.regs.X2 = 0x0f38#32) := by
      refine coreIoExec_bind2 fun c0 im0 ⟨hload, hnt, hnp, hpc⟩ => ?_
      have h0 := coreIoExec_of_slBlock4 2 1 0x0 c2StartOps c0 im0 [] c2MainP1_dec.1
        hload hnt hnp hpc (by dsimp only [SLBlock4Pre, c2StartOps, Mini4Pre, execMini4]; trivial)
      have he0 := h0.1
      dsimp only [evalSLBlock4, c2StartOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set] at he0
      simp only [hpc, show (0#32 : BitVec 32) + 4#32 = 0x4#32 from by decide,
        show (1 : Int64).toBitVec.setWidth 32 <<< 12 = 0x1000#32 from by decide] at he0
      let c1 : BioCoreState := { c0 with pc := 0x4#32, regs := { c0.regs with X2 := 0x1000#32 } }
      have hJ := coreIoExec_jal4_tgt 2 0x4 .x0 3200 4 0x8#32 0xc84#32 c1 im0
        c2MainP1_dec.2.1 (by decide) (by decide) hload hnt hnp rfl
      dsimp only [setSReg] at hJ
      have hP := coreIoExec_of_slBlock4 2 1 0xc84 c2MainProOps { c1 with pc := 0xc84#32 } im0 []
        c2MainP1_dec.2.2.1 hload hnt hnp rfl
        (by dsimp only [SLBlock4Pre, c2MainProOps, Mini4Pre, execMini4]; trivial)
      have heP := hP.1
      dsimp only [evalSLBlock4, c2MainProOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c1] at heP
      simp only [show (0x1000#32 : BitVec 32) + (-200 : Int64).toBitVec.setWidth 32 =
        0x0f38#32 from by decide,
        show (0xc84#32 : BitVec 32) + 4#32 = 0xc88#32 from by decide] at heP
      let c2 : BioCoreState := { c1 with pc := 0xc88#32, regs := { c1.regs with X2 := 0x0f38#32 } }
      have hRd := coreIoExec_readClk4 2 0xc88 .x13 2 0xc8a#32 c2 im0 c2MainP1_dec.2.2.2.1
        (by decide) hload hnt hnp rfl
      exact (((he0.trans hJ).trans heP).trans hRd).conseq (fun _ _ h => h)
        (fun c im ⟨⟨_, hc⟩, him⟩ => by subst hc; subst him; exact ⟨hload, hnt, hnp, rfl, rfl⟩)
    have hRest : CoreIoExec 2
        ([(0xc8a#32, .pure), (0xc8c#32, .pure), (0xc8e#32, .pure)] ++ c2PopX18Tr w.rWords ++
         purePcs (([0xc90, 0xc92, 0xc94, 0xc98, 0xc9c, 0xca0, 0xca2, 0xca4] ++
           (List.replicate 8 [0xca6, 0xca8, 0xcaa, 0xcac, 0xcb0, 0xcb4, 0xcb6, 0xcba,
             0xcbe, 0xcc0, 0xcc2, 0xcc4, 0xcc6]).flatten ++
           [0xcc8, 0xcca] ++
           (List.replicate 7 [0xccc, 0xcce, 0xcd0, 0xcd2, 0xcd4, 0xcd6, 0xcd8, 0xcda,
             0xcdc]).flatten ++
           [0xcde, 0xce0, 0xce2, 0xce4, 0xce8, 0xcea, 0xcee, 0xcf0, 0xcf2]).map (BitVec.ofNat 32)))
        (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = 0xc8a#32 ∧ c.regs.X2 = 0x0f38#32)
        (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = 0xcf4#32 ∧ c.regs.X2 = 0x0f38#32 ∧ c.regs.X10 = 21#32 ∧ c.regs.X11 = 1#32 ∧
          readWords im (0x0f38#32 + 144#32) 9 = bs) := by
      refine coreIoExec_bind2 fun c0 im0 ⟨hload, hnt, hnp, hpc, hsp⟩ => ?_
      have h1 := coreIoExec_of_slBlock4 2 2 0xc8a c2MainPopROps c0 im0 [] c2MainP1_dec.2.2.2.2.1
        hload hnt hnp hpc (by
          simp only [SLBlock4Pre, c2MainPopROps, Mini4Pre, getSReg, BioRegs.get, hsp,
            isCoreStackAddr, coreStackBase]
          exact ⟨by decide, trivial, trivial⟩)
      have he1 := h1.1
      have hld1 := h1.2.1
      dsimp only [evalSLBlock4, c2MainPopROps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set] at he1 hld1
      simp only [hpc, hsp, show (196 : Int64).toBitVec.setWidth 32 = 196#32 from by decide,
        show (144 : Int64).toBitVec.setWidth 32 = 144#32 from by decide,
        show (0xc8a#32 : BitVec 32) + 2#32 + 2#32 = 0xc8e#32 from by decide] at he1 hld1
      let im1 := im0.writeWord ((0x0f38#32 + 196#32).extractLsb' 2 10) c0.regs.X13
      let c1 : BioCoreState := { c0 with pc := 0xc8e#32, regs := { c0.regs with
        X2 := 0x0f38#32, X10 := 0x0f38#32 + 144#32 } }
      have hJP := coreIoExec_jal4_tgt 2 0xc8e .x1 (-462) 2 0xc90#32 0xac0#32 c1 im1
        c2MainP1_dec.2.2.2.2.2.1 (by decide) (by decide) hld1 hnt hnp rfl
      let c2 : BioCoreState := { setSReg c1 .x1 0xc90#32 with pc := 0xac0#32 }
      obtain ⟨c3, im2, heP, hrR, _, hld2, hnt3, hnp3, hpc3, _, h3x2, _⟩ :=
        c2_pop_x18_exec c2 im1 w.rWords hr hld1 hnt hnp rfl
          (by dsimp only [c2, setSReg, BioRegs.set, c1]; decide)
          (by dsimp only [c2, setSReg, BioRegs.set, c1]; decide)
          (by dsimp only [c2, setSReg, BioRegs.set, c1]; decide)
      dsimp only [c2, setSReg, BioRegs.set, c1] at hrR hpc3 h3x2
      have h3pc : c3.pc = 0xc90#32 := by rw [hpc3]; decide
      have h3sp : c3.regs.X2 = 0x0f38#32 := h3x2
      have hOI := coreIoExec_of_slBlock4 2 8 0xc90 c2OddInitOps c3 im2 []
        c2MainP1_dec.2.2.2.2.2.2.1 hld2 hnt3 hnp3 h3pc (by
          dsimp only [SLBlock4Pre, c2OddInitOps, Mini4Pre, execMini4, getSReg, setSReg,
            BioRegs.get, BioRegs.set]
          rw [h3sp]; simp only [isLocalWordAddr]
          exact ⟨by decide, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
      have hr0 : im2.readWord ((0x0f38#32 + 144#32).extractLsb' 2 10) = w.rWords.getD 0 0#32 := by
        cases hrc : w.rWords with
        | nil => rw [hrc] at hr; simp at hr
        | cons a _ => rw [hrc] at hrR; simp only [readWords, List.cons.injEq] at hrR; exact hrR.1
      obtain ⟨mask, hmaskEq⟩ : ∃ v : BitVec 32, v = (w.rWords.getD 0 0#32 &&&
        1#32) + 0xffffffff#32 := ⟨_, rfl⟩
      have hmask : (w.rWords.getD 0 0#32 &&& 1#32) + (-1 : Int64).toBitVec.setWidth 32 = mask := by
        rw [hmaskEq, show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from by decide]
      have h11ea4 : 1#32 <<< 12 + (-348 : Int64).toBitVec.setWidth 32 = 0x0ea4#32 := by decide
      have heqOI :=
        eval_c2OddInit c3 im2 h3pc h3sp (-1) (-348) (w.rWords.getD 0 0#32) mask hr0 hmask h11ea4
      change evalSLBlock4 c2OddInitOps c3 im2 [] = _ at heqOI
      rw [heqOI] at hOI
      rcases hOI with ⟨heOI, -⟩
      let c4 : BioCoreState := { c3 with pc := 0xca6#32, regs := { c3.regs with
        X2 := 0x0f38#32, X5 := 0#32, X8 := mask, X10 := 0x0f38#32 + 144#32,
        X11 := 0x0ea4#32, X12 := 8#32, X13 := w.rWords.getD 0 0#32 &&& 1#32 } }
      have hConstL : readWords im2 0x0ea4#32 8 = c2ConstLWords := by
        simpa [coreRodataBase, coreRodataWord, coreHwLen, coreTextBytes, c2ConstLWords,
          imgOfCore] using
          readWords_rodata 2 hld2 0 8 (by decide)
      obtain ⟨c5, im3, heOdd, hrK, _, hld3, hnt5, hnp5, hpc5, h5x2, h5x5⟩ :=
        c2_odd_add_loop_exec mask 8 (by decide) (by decide) c4 im2 w.rWords c2ConstLWords 0#32
          hr c2ConstLWords_len hld2 hnt3 hnp3 rfl rfl rfl (by simp [c4]) (by simp [c4]) rfl
          (by simpa using hrR) (by simpa using hConstL)
      simp only [show (8 - 8 : Nat) = 0 from rfl, Nat.mul_zero, BitVec.add_zero] at hrK
      have h5sp : c5.regs.X2 = 0x0f38#32 := h5x2
      have hSI := coreIoExec_of_slBlock4 2 2 0xcc8 c2ShrInitOps c5 im3 []
        c2MainP1_dec.2.2.2.2.2.2.2.2.2.1 hld3 hnt5 hnp5 hpc5
        (by dsimp only [SLBlock4Pre, c2ShrInitOps, Mini4Pre, execMini4]; trivial)
      have heSI := hSI.1
      dsimp only [evalSLBlock4, c2ShrInitOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set] at heSI
      simp only [hpc5, h5sp, BitVec.zero_add,
        show (144 : Int64).toBitVec.setWidth 32 = 144#32 from by decide,
        show (7 : Int64).toBitVec.setWidth 32 = 7#32 from by decide,
        show (0xcc8#32 : BitVec 32) + 2#32 + 2#32 = 0xccc#32 from by decide] at heSI
      let c6 : BioCoreState := { c5 with pc := 0xccc#32, regs := { c5.regs with
        X2 := 0x0f38#32, X10 := 0x0f38#32 + 144#32, X12 := 7#32 } }
      have hkLen : (c2OddAddLoop mask w.rWords c2ConstLWords 0#32).1.length = 8 := by
        rw [← hrK, readWords_length]
      obtain ⟨c7, im4, heShr, hrShr, hag34, hld4, hnt7, hnp7, hpc7, h7x2, h7x5⟩ :=
        c2_shr_loop_exec 7 (by decide) (by decide) c6 im3
          (c2OddAddLoop mask w.rWords c2ConstLWords 0#32).1 hkLen hld3 hnt5 hnp5 rfl
          (by simp [c6]) rfl (by simpa using hrK)
      simp only [show (7 - 7 : Nat) = 0 from rfl, Nat.mul_zero, BitVec.add_zero] at hrShr hag34
      have h7sp : c7.regs.X2 = 0x0f38#32 := h7x2
      have h7c : c7.regs.X5 = (c2OddAddLoop mask w.rWords c2ConstLWords 0#32).2 := h7x5.trans h5x5
      have hSE := coreIoExec_of_slBlock4 2 9 0xcde c2ShrEndOps c7 im4 []
        c2MainP1_dec.2.2.2.2.2.2.2.2.2.2.2.2.1 hld4 hnt7 hnp7 hpc7 (by
          dsimp only [SLBlock4Pre, c2ShrEndOps, Mini4Pre, execMini4, getSReg, setSReg,
            BioRegs.get, BioRegs.set]
          rw [h7sp]
          simp only [isLocalWordAddr, isCoreStackAddr, coreStackBase]
          exact ⟨by decide, trivial, trivial, trivial, by decide, trivial, by decide,
            trivial, trivial, trivial⟩)
      have heSE := hSE.1
      have hld5 := hSE.2.1
      dsimp only [evalSLBlock4, c2ShrEndOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set] at heSE hld5
      generalize hkw : c2OddAddLoop mask w.rWords c2ConstLWords 0#32 = kwPair at hrK hkLen hrShr h7c
      rcases kwPair with ⟨kw, cr⟩
      dsimp only at hrK hkLen hrShr h7c
      rcases kw with _ | ⟨k0,
        _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | ⟨k4, _ | ⟨k5, _ | ⟨k6, _ | ⟨k7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        try cases hkLen
      have hk7 : im4.readWord ((0x0f38#32 + 172#32).extractLsb' 2 10) = k7 := by
        rw [hag34 _ (.inr (by decide))]
        simp only [readWords, List.cons.injEq] at hrK
        simpa [BitVec.add_assoc] using hrK.2.2.2.2.2.2.2.1
      simp only [hpc7, h7sp, h7c, BitVec.zero_add,
        show (172 : Int64).toBitVec.setWidth 32 = 172#32 from by decide,
        show (176 : Int64).toBitVec.setWidth 32 = 176#32 from by decide,
        show (128 : Int64).toBitVec.setWidth 32 = 128#32 from by decide,
        show (21 : Int64).toBitVec.setWidth 32 = 21#32 from by decide,
        show (1 : Int64).toBitVec.setWidth 32 = 1#32 from by decide,
        show (1 : Int64).toBitVec.toNat = 1 from rfl, show (31 : Int64).toBitVec.toNat =
          31 from rfl,
        hk7, show (0xcde#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 4#32 + 2#32 + 4#32 + 2#32 + 2#32 +
          2#32 = 0xcf4#32
          from by decide] at heSE hld5
      let im5 := (im4.writeWord ((0x0f38#32 + 172#32).extractLsb' 2 10) ((k7.ushiftRight 1) |||
        (cr <<< 31))).writeWord
        ((0x0f38#32 + 176#32).extractLsb' 2 10) 128#32
      have hag45 : imemAgreeOutside im4 im5 ((0x0f38 + 144) / 4 + 7) ((0x0f38 + 144) / 4 + 9) :=
        (imemAgreeOutside_writeWord (by decide) (by decide) _).trans
          (imemAgreeOutside_writeWord (by decide) (by decide) _)
      have hB5 : readWords im5 (0x0f38#32 + 144#32) 9 = bs := by
        have h7r : readWords im5 (0x0f38#32 + 144#32) 7 =
            [(k0.ushiftRight 1) ||| (k1 <<< 31), (k1.ushiftRight 1) ||| (k2 <<< 31),
             (k2.ushiftRight 1) ||| (k3 <<< 31), (k3.ushiftRight 1) ||| (k4 <<< 31),
             (k4.ushiftRight 1) ||| (k5 <<< 31), (k5.ushiftRight 1) ||| (k6 <<< 31),
             (k6.ushiftRight 1) ||| (k7 <<< 31)] := by
          rw [readWords_eq_of_agreeOutside hag45 (by decide) (by decide) (.inl (by decide))]
          simpa using hrShr
        have h2r : readWords im5 (0x0f38#32 + 172#32) 2 = [(k7.ushiftRight 1) ||| (cr <<< 31),
          128#32] := by
          simp only [readWords, im5, readWord_writeWord_ite,
            show ((0x0f38#32 + 172#32).extractLsb' 2 10 == (0x0f38#32 + 176#32).extractLsb' 2 10) =
              false from by decide,
            show ((0x0f38#32 + 172#32 + 4#32).extractLsb' 2 10 == (0x0f38#32 +
              176#32).extractLsb' 2 10) = true from by decide,
            beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        have hSplit : readWords im5 (0x0f38#32 + 144#32) 9 =
            readWords im5 (0x0f38#32 + 144#32) 7 ++ readWords im5 (0x0f38#32 + 172#32) 2 := by
          simp only [readWords, BitVec.add_assoc, List.cons_append, List.nil_append]
          rfl
        rw [hSplit, h7r, h2r]
        dsimp only [bs, c2BuildCombWords]
        change _ = (match (c2OddAddLoop ((w.rWords.getD 0 0#32 &&&
          1#32) + 0xffffffff#32) w.rWords c2ConstLWords 0#32).1 with | _ => _)
        rw [← hmaskEq, hkw]; rfl
      have hFull :=
        ((((((he1.trans hJP).trans heP).trans heOI).trans heOdd).trans heSI).trans heShr).trans heSE
      exact (coreIoExec_cast2 (by
        generalize c2PopX18Tr w.rWords = p
        generalize (List.replicate 8 [0xca6, 0xca8, 0xcaa, 0xcac, 0xcb0, 0xcb4, 0xcb6, 0xcba,
          0xcbe, 0xcc0, 0xcc2, 0xcc4, 0xcc6]).flatten = r8
        generalize (List.replicate 7 [0xccc, 0xcce, 0xcd0, 0xcd2, 0xcd4, 0xcd6, 0xcd8, 0xcda,
          0xcdc]).flatten = r7
        simp only [purePcs, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.cons_append, List.nil_append]) hFull).conseq (fun _ _ h => h) (fun c im ⟨hc,
            him⟩ => by
        subst hc; subst him; exact ⟨hld5, hnt7, hnp7, rfl, rfl, rfl, rfl, hB5⟩)
    exact coreIoExec_cast2 (by
      generalize c2PopX18Tr w.rWords = p
      generalize (List.replicate 8 [0xca6, 0xca8, 0xcaa, 0xcac, 0xcb0, 0xcb4, 0xcb6, 0xcba,
        0xcbe, 0xcc0, 0xcc2, 0xcc4, 0xcc6]).flatten = r8
      generalize (List.replicate 7 [0xccc, 0xcce, 0xcd0, 0xcd2, 0xcd4, 0xcd6, 0xcd8, 0xcda,
        0xcdc]).flatten = r7
      simp only [purePcs, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.cons_append, List.nil_append]) (hClk.trans hRest)
  have hbs : bs.length = 9 := by
    dsimp only [bs, c2BuildCombWords]
    have hL : ∀ (m : BitVec 32) (a b : List (BitVec 32)) (cin : BitVec 32),
        a.length = b.length → (c2OddAddLoop m a b cin).1.length = a.length := by
      intro m a; induction a with
      | nil => intro b _ _; cases b <;> rfl
      | cons _ t ih =>
        intro b cin hl; cases b with
        | nil => simp at hl
        | cons _ tb => simp [c2OddAddLoop, ih tb _ (by simpa using hl)]
    have hl := hL ((w.rWords.getD 0 0#32 &&& 1#32) + 0xffffffff#32) w.rWords c2ConstLWords 0#32
      (by rw [hr, c2ConstLWords_len])
    rw [hr] at hl
    generalize c2OddAddLoop _ w.rWords c2ConstLWords 0#32 = p at hl
    rcases p with ⟨kw, _⟩; dsimp only at hl ⊢
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := c2ListEq8 hl; rfl
  -- Part B: cmd_hi_21 -> push -> Z=4 -> cmd_lo_21 -> wait ev2 -> bcast -> c2_madd -> iter=20
  let cmdHi21 := c2CmdOfWords bs 1 21
  let cmdLo21 := c2CmdOfWords bs 0 21
  let negLo21 := c2CmdNeg bs 0 21
  let z4 : List (BitVec 32) := [4#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32]
  have hPartB1 := c2_phase1_partB1_exec bs hbs
  dsimp only at hPartB1
  have hPartB2 : CoreIoExec 2
      (purePcs ([0xd1e, 0xd20].map (BitVec.ofNat 32)) ++ c2BcastCmdTr cmdLo21 ++
       purePcs ([0xd22, 0xd24, 0xd26].map (BitVec.ofNat 32)) ++
       c2MaddTr negLo21 false true true z4 w.initLoC ++
       purePcs ([0xd28, 0xd2a].map (BitVec.ofNat 32)))
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0xd1e#32 ∧ c.regs.X2 = 0x0f38#32 ∧ c.regs.X9 = cmdLo21 ∧
        readWords im 0x0f38#32 8 = z4 ∧ readWords im (0x0f38#32 + 144#32) 9 = bs)
      (C2CombState 0xd2c#32 res.2 bs (some 20) (some (c2CmdOfWords bs 1 20))) := by
    have hBc : CoreIoExec 2
        (purePcs ([0xd1e, 0xd20].map (BitVec.ofNat 32)) ++ c2BcastCmdTr cmdLo21 ++
         purePcs ([0xd22, 0xd24, 0xd26].map (BitVec.ofNat 32)))
        (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = 0xd1e#32 ∧ c.regs.X2 = 0x0f38#32 ∧ c.regs.X9 = cmdLo21 ∧
          readWords im 0x0f38#32 8 = z4 ∧ readWords im (0x0f38#32 + 144#32) 9 = bs)
        (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = 0xbf4#32 ∧ c.regs.X1 = 0xd28#32 ∧ c.regs.X2 = 0x0f38#32 ∧
          c.regs.X10 = cmdLo21 ∧ c.regs.X11 = 20#32 ∧ c.regs.X12 = 1#32 ∧
          readWords im 0x0f38#32 8 = z4 ∧ readWords im (0x0f38#32 + 144#32) 9 = bs) := by
      refine coreIoExec_bind2 fun c0 im0 ⟨hload, hnt, hnp, hpc, hsp, h9, hrZ, hrB⟩ => ?_
      have h1 := coreIoExec_of_slBlock4 2 1 0xd1e c2InitBcOps c0 im0 []
        c2MainP1_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt hnp hpc
        (by dsimp only [SLBlock4Pre, c2InitBcOps, Mini4Pre, execMini4]; trivial)
      have he1 := h1.1
      dsimp only [evalSLBlock4, c2InitBcOps, execMini4, evalBinOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set] at he1
      simp only [hpc, h9, BitVec.zero_add,
        show (0xd1e#32 : BitVec 32) + 2#32 = 0xd20#32 from by decide] at he1
      let c1 : BioCoreState := { c0 with pc := 0xd20#32, regs := { c0.regs with
        X9 := cmdLo21, X10 := cmdLo21 } }
      have hJ1 := coreIoExec_jal4_tgt 2 0xd20 .x1 374 2 0xd22#32 0xe96#32 c1 im0
        c2MainP1_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
        hload hnt hnp rfl
      let c2 : BioCoreState := { setSReg c1 .x1 0xd22#32 with pc := 0xe96#32 }
      obtain ⟨c3, heB, hnt3, hnp3, hpc3, _, h3x2, h3x10⟩ :=
        c2_bcast_cmd_exec c2 im0 hload hnt hnp rfl
      dsimp only [c2, setSReg, BioRegs.set, c1] at hpc3 h3x2 h3x10
      have h3pc : c3.pc = 0xd22#32 := by rw [hpc3]; decide
      have h3sp : c3.regs.X2 = 0x0f38#32 := h3x2.trans hsp
      have h2 := coreIoExec_of_slBlock4 2 2 0xd22 c2InitMaddOps c3 im0 []
        c2MainP1_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt3 hnp3 h3pc
        (by dsimp only [SLBlock4Pre, c2InitMaddOps, Mini4Pre, execMini4]; trivial)
      have he2 := h2.1
      dsimp only [evalSLBlock4, c2InitMaddOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set] at he2
      simp only [h3pc, BitVec.zero_add,
        show (20 : Int64).toBitVec.setWidth 32 = 20#32 from by decide,
        show (1 : Int64).toBitVec.setWidth 32 = 1#32 from by decide,
        show (0xd22#32 : BitVec 32) + 2#32 + 2#32 = 0xd26#32 from by decide] at he2
      let c4 : BioCoreState :=
        { c3 with pc := 0xd26#32, regs := { c3.regs with X11 := 20#32, X12 := 1#32 } }
      have hJ2 := coreIoExec_jal4_tgt 2 0xd26 .x1 (-306) 2 0xd28#32 0xbf4#32 c4 im0
        c2MainP1_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
        hload hnt3 hnp3 rfl
      exact (coreIoExec_cast2 (by
        dsimp only [c2, setSReg, BioRegs.set, c1]
        generalize c2BcastCmdTr cmdLo21 = b
        simp only [purePcs, List.map_cons, List.map_nil, List.cons_append, List.nil_append])
        (((he1.trans hJ1).trans heB).trans (he2.trans hJ2))).conseq
        (fun _ _ h => h) (fun c im ⟨hc, him⟩ => by
          subst hc; subst him
          exact ⟨hload, hnt3, hnp3, rfl, rfl, h3sp, h3x10, rfl, rfl, hrZ, hrB⟩)
    let decLo21 := combDecodeCmd 6 (combExtractBits 6 22 (limbs32Val bs) 0 21)
    have hidxLt : decLo21.2 < 32 := by
      dsimp only [decLo21, combDecodeCmd]; split <;> omega
    have hRes2 : reduce512_8 (win4Mul16
        (if negLo21 then pfAdd8 (pfDbl8 z4) w.initLoC else pfSub8 (pfDbl8 z4) w.initLoC)
        (if negLo21 then pfSub8 (pfDbl8 z4) w.initLoC else pfAdd8 (pfDbl8 z4) w.initLoC)) = res.2 :=
          rfl
    have hMd : CoreIoExec 2 (c2MaddTr negLo21 false true true z4 w.initLoC)
        (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = 0xbf4#32 ∧ c.regs.X1 = 0xd28#32 ∧ c.regs.X2 = 0x0f38#32 ∧
          c.regs.X10 = cmdLo21 ∧ c.regs.X11 = 20#32 ∧ c.regs.X12 = 1#32 ∧
          readWords im 0x0f38#32 8 = z4 ∧ readWords im (0x0f38#32 + 144#32) 9 = bs)
        (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = 0xd28#32 ∧ c.regs.X2 = 0x0f38#32 ∧
          readWords im 0x0f38#32 8 = res.2 ∧ readWords im (0x0f38#32 + 144#32) 9 = bs ∧
          im.readWord ((0x0f38#32 + 188#32).extractLsb' 2 10) = c2CmdOfWords bs 1 20) := by
      refine coreIoExec_bind2 fun c0 im0 h => ?_
      have hM := c2_madd_exec 0 ⟨decLo21.2, hidxLt⟩ negLo21 (some (20, 1))
        (fun p hp => by cases hp; decide) z4 w.initLoC bs hc hbs 0xd28#32
        (im0.readWord ((0x0f38#32 + 180#32).extractLsb' 2 10))
      exact hM.conseq (fun c im ⟨hc, him⟩ => by
          subst hc; subst him
          exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
            h.2.2.2.2.2.2.1.trans (c2CmdOfWords_eq bs 0 21 hidxLt),
            h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
            h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2, rfl⟩)
        (fun c im hq => ⟨hq.1, hq.2.1, hq.2.2.1, by rw [hq.2.2.2.1]; decide,
          hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.1.trans hRes2, hq.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2⟩)
    have hIt : CoreIoExec 2 (purePcs ([0xd28, 0xd2a].map (BitVec.ofNat 32)))
        (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = 0xd28#32 ∧ c.regs.X2 = 0x0f38#32 ∧
          readWords im 0x0f38#32 8 = res.2 ∧ readWords im (0x0f38#32 + 144#32) 9 = bs ∧
          im.readWord ((0x0f38#32 + 188#32).extractLsb' 2 10) = c2CmdOfWords bs 1 20)
        (C2CombState 0xd2c#32 res.2 bs (some 20) (some (c2CmdOfWords bs 1 20))) := by
      refine coreIoExec_bind2 fun c0 im0 ⟨hload, hnt, hnp, hpc, hsp, hrZ, hrB, hnc⟩ => ?_
      have h1 := coreIoExec_of_slBlock4 2 2 0xd28 c2InitIterOps c0 im0 []
        c2MainP1_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hload hnt hnp hpc (by
          dsimp only [SLBlock4Pre, c2InitIterOps, Mini4Pre, execMini4, getSReg, setSReg,
            BioRegs.get, BioRegs.set]
          rw [hsp]
          simp only [isCoreStackAddr, coreStackBase]
          exact ⟨trivial, by decide, trivial⟩)
      have he1 := h1.1
      have hld1 := h1.2.1
      dsimp only [evalSLBlock4, c2InitIterOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set] at he1 hld1
      simp only [hpc, hsp, BitVec.zero_add,
        show (20 : Int64).toBitVec.setWidth 32 = 20#32 from by decide,
        show (180 : Int64).toBitVec.setWidth 32 = 180#32 from by decide,
        show (0xd28#32 : BitVec 32) + 2#32 + 2#32 = 0xd2c#32 from by decide] at he1 hld1
      let im1 := im0.writeWord ((0x0f38#32 + 180#32).extractLsb' 2 10) 20#32
      have hag : imemAgreeOutside im0 im1 (0x0f38 / 4 + 45) (0x0f38 / 4 + 46) :=
        imemAgreeOutside_writeWord (by decide) (by decide) _
      exact he1.conseq (fun _ _ h => h) (fun c im ⟨hc, him⟩ => by
        subst hc; subst him
        refine ⟨hld1, hnt, hnp, rfl, rfl, ?_, ?_, ?_, ?_⟩
        · rw [readWords_eq_of_agreeOutside hag (by decide) (by decide) (.inl (by decide))]
          exact hrZ
        · rw [readWords_eq_of_agreeOutside hag (by decide) (by decide) (.inl (by decide))]
          exact hrB
        · simp only [readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte]
        · rw [hag _ (.inr (by decide))]; exact hnc)
    exact coreIoExec_cast2 (by
      generalize c2BcastCmdTr cmdLo21 = b
      generalize c2MaddTr negLo21 false true true z4 w.initLoC = m
      simp only [List.append_assoc]) ((hBc.trans hMd).trans hIt)
  exact coreIoExec_cast2 (by
    have hRes1 : res.1 =
      [(0x0#32, BioIoOp.pure), (0x4#32, .pure), (0xc84#32, .pure), (0xc88#32, .readClk),
       (0xc8a#32, .pure), (0xc8c#32, .pure), (0xc8e#32, .pure)] ++
      c2PopX18Tr w.rWords ++
      purePcs (([0xc90, 0xc92, 0xc94, 0xc98, 0xc9c, 0xca0, 0xca2, 0xca4] ++
        (List.replicate 8 [0xca6, 0xca8, 0xcaa, 0xcac, 0xcb0, 0xcb4, 0xcb6, 0xcba,
          0xcbe, 0xcc0, 0xcc2, 0xcc4, 0xcc6]).flatten ++
        [0xcc8, 0xcca] ++
        (List.replicate 7 [0xccc, 0xcce, 0xcd0, 0xcd2, 0xcd4, 0xcd6, 0xcd8, 0xcda,
          0xcdc]).flatten ++
        [0xcde, 0xce0, 0xce2, 0xce4, 0xce8, 0xcea, 0xcee, 0xcf0, 0xcf2, 0xcf4]).map
        (BitVec.ofNat 32)) ++
      c2GetCmdTr true ++
      [(0xcf6#32, BioIoOp.fifoPush 0 cmdHi21), (0xcf8#32, .fifoPush 1 cmdHi21),
       (0xcfa#32, .pure), (0xcfe#32, .evSet 192#24)] ++
      purePcs (([0xd00, 0xd02] ++ (List.replicate 8 [0xd04, 0xd08, 0xd0a, 0xd0c]).flatten ++
        [0xd0e, 0xd10, 0xd12, 0xd14, 0xd16]).map (BitVec.ofNat 32)) ++
      c2GetCmdTr false ++
      purePcs ([0xd18, 0xd1a, 0xd1c].map (BitVec.ofNat 32)) ++ c2WaitEvTr 4#32 ++
      purePcs ([0xd1e, 0xd20].map (BitVec.ofNat 32)) ++ c2BcastCmdTr cmdLo21 ++
      purePcs ([0xd22, 0xd24, 0xd26].map (BitVec.ofNat 32)) ++
      c2MaddTr negLo21 false true true z4 w.initLoC ++
      purePcs ([0xd28, 0xd2a].map (BitVec.ofNat 32)) := rfl
    rw [hRes1]
    generalize c2PopX18Tr w.rWords = p1
    generalize c2GetCmdTr true = g1; generalize c2GetCmdTr false = g0
    generalize c2WaitEvTr 4#32 = w4
    generalize c2BcastCmdTr cmdLo21 = b0
    generalize c2MaddTr negLo21 false true true z4 w.initLoC = m0
    generalize (List.replicate 8 [0xca6, 0xca8, 0xcaa, 0xcac, 0xcb0, 0xcb4, 0xcb6, 0xcba,
      0xcbe, 0xcc0, 0xcc2, 0xcc4, 0xcc6]).flatten = r8
    generalize (List.replicate 7 [0xccc, 0xcce, 0xcd0, 0xcd2, 0xcd4, 0xcd6, 0xcd8, 0xcda,
      0xcdc]).flatten = r7
    generalize (List.replicate 8 [0xd04, 0xd08, 0xd0a, 0xd0c]).flatten = z8
    simp only [cmdHi21, purePcs, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append]) ((hPartA.trans hPartB1).trans hPartB2)

private theorem pre_c2LpDec (c0 : BioCoreState) (im0 : Imem) (hsp : c0.regs.X2 = 0x0f38#32)
    (k : Int64) :
    SLBlock4Pre 2 [(0xd6a, .lw .x5 .x2 180, 2), (0xd6c, .imm .addi .x5 .x5 k, 2),
      (0xd6e, .sw .x5 .x2 180, 2)] c0 im0 [] := by
  simp only [SLBlock4Pre, Mini4Pre, execMini4, getSReg, setSReg, BioRegs.get, BioRegs.set, hsp,
    isLocalWordAddr, isCoreStackAddr, coreStackBase]
  exact ⟨by decide, trivial, by decide, trivial⟩

private theorem eval_c2LpDec (c0 : BioCoreState) (im0 : Imem) (hpc : c0.pc = 0xd6a#32)
    (hsp : c0.regs.X2 = 0x0f38#32) (k : Int64) (vOld vNew : BitVec 32)
    (hread : im0.readWord ((0x0f38#32 + 180#32).extractLsb' 2 10) = vOld)
    (hsub : vOld + k.toBitVec.setWidth 32 = vNew) :
    evalSLBlock4 [(0xd6a, .lw .x5 .x2 180, 2), (0xd6c, .imm .addi .x5 .x5 k, 2),
        (0xd6e, .sw .x5 .x2 180, 2)] c0 im0 [] =
      ({ c0 with pc := 0xd70#32, regs := { c0.regs with X5 := vNew } },
       im0.writeWord ((0x0f38#32 + 180#32).extractLsb' 2 10) vNew,
       [], [(0xd6a#32, BioIoOp.pure), (0xd6c#32, .pure), (0xd6e#32, .pure)]) := by
  have h180 : (180 : Int64).toBitVec.setWidth 32 = 180#32 := by decide
  have hpc2 : (0xd6a#32 : BitVec 32) + 2#32 + 2#32 + 2#32 = 0xd70#32 := by decide
  simp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg, BioRegs.get, BioRegs.set,
    hpc, hsp, h180, hread, hsub, hpc2]

private theorem c2MaddTr_noNext (neg isHi b1 b2 : Bool) (z c : List (BitVec 32)) :
    c2MaddTr neg isHi false b1 z c = c2MaddTr neg isHi false b2 z c := by
  unfold c2MaddTr
  generalize c2FeDblTr = fd
  generalize feMulTr 2 = fm
  generalize c2FeAddTr = fa
  generalize c2FeSubTr = fs
  generalize c2WaitEvTr 8#32 = w8
  generalize c2WaitEvTr 16#32 = w16
  generalize c2WaitEvTr 32#32 = w32
  simp only [Bool.false_eq_true, ↓reduceIte]

private theorem c2_comb_round_reassoc {α : Type}
    (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 : List α) :
    (((a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6) ++ (a7 ++ a8 ++ a9 ++ a10 ++ a11 ++ a12)) ++
      (a13 ++ a14 ++ a15 ++ a16)) ++ (a17 ++ a18 ++ a19 ++ a20 ++ a21) =
    a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7 ++ a8 ++ a9 ++ a10 ++ a11 ++ a12 ++
      a13 ++ a14 ++ a15 ++ a16 ++ a17 ++ a18 ++ a19 ++ a20 ++ a21 := by
  simp only [List.append_assoc]

private theorem c2_comb_round_dbl1 (bs zVals : List (BitVec 32)) (j : Nat) :
    let cDbl := pfDbl8 (reduce512_8 (win4Mul16 zVals zVals))
    let cmdHi := c2CmdOfWords bs 1 j
    CoreIoExec 2
      (purePcs ([0xd2c, 0xd2e, 0xd30].map (BitVec.ofNat 32)) ++ feSqrTr 2 ++
       purePcs ([0xd34, 0xd36, 0xd38].map (BitVec.ofNat 32)) ++ c2FeDblTr ++
       purePcs ([0xd3c, 0xd3e].map (BitVec.ofNat 32)) ++ c2WaitEvTr 8#32)
      (C2CombState 0xd2c#32 zVals bs (some j) (some cmdHi))
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0xd40#32 ∧ c.regs.X2 = 0x0f38#32 ∧ readWords im (0x0f38#32 + 32#32) 8 = cDbl ∧
        readWords im (0x0f38#32 + 144#32) 9 = bs ∧
        im.readWord ((0x0f38#32 + 180#32).extractLsb' 2 10) = BitVec.ofNat 32 j ∧
        im.readWord ((0x0f38#32 + 188#32).extractLsb' 2 10) = cmdHi) := by
  intro cDbl cmdHi
  obtain ⟨z2, hz2⟩ : ∃ x, x = reduce512_8 (win4Mul16 zVals zVals) := ⟨_, rfl⟩
  have hcDbl : cDbl = pfDbl8 z2 := by rw [hz2]
  have hPre : CoreIoExec 2
      (purePcs ([0xd2c, 0xd2e, 0xd30].map (BitVec.ofNat 32)) ++ feSqrTr 2 ++
       purePcs ([0xd34, 0xd36, 0xd38].map (BitVec.ofNat 32)) ++ c2FeDblTr)
      (C2CombState 0xd2c#32 zVals bs (some j) (some cmdHi))
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0xd3c#32 ∧ c.regs.X2 = 0x0f38#32 ∧ readWords im (0x0f38#32 + 32#32) 8 = cDbl ∧
        readWords im (0x0f38#32 + 144#32) 9 = bs ∧
        im.readWord ((0x0f38#32 + 180#32).extractLsb' 2 10) = BitVec.ofNat 32 j ∧
        im.readWord ((0x0f38#32 + 188#32).extractLsb' 2 10) = cmdHi) := by
    refine coreIoExec_bind2 fun c0 im0 ⟨hload, hnt, hnp, hpc, hsp, hrZ, hrB, hit, hnc⟩ => ?_
    have h1 := coreIoExec_of_slBlock4 2 2 0xd2c c2LpSqrOps c0 im0 [] c2MainLoop_dec.1
      hload hnt hnp hpc (by dsimp only [SLBlock4Pre, c2LpSqrOps, Mini4Pre, execMini4]; trivial)
    have he1 := h1.1
    dsimp only [evalSLBlock4, c2LpSqrOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at he1
    simp only [hpc, hsp, BitVec.zero_add,
      show (32 : Int64).toBitVec.setWidth 32 = 32#32 from by decide,
      show (0xd2c#32 : BitVec 32) + 2#32 + 2#32 = 0xd30#32 from by decide] at he1
    let c1 : BioCoreState := { c0 with pc := 0xd30#32, regs := { c0.regs with
      X2 := 0x0f38#32, X10 := 0x0f38#32 + 32#32, X11 := 0x0f38#32 } }
    have hJ1 := coreIoExec_jal4_tgt 2 0xd30 .x1 (-2786) 4 0xd34#32 0x024e#32 c1 im0
      c2MainLoop_dec.2.1 (by decide) (by decide) hload hnt hnp rfl
    obtain ⟨c2, im1, heSqr, hrZ2, hAg01, hld1, hnt2, hnp2, hpc2, _, h2x2, _⟩ :=
      fe_sqr_exec_all 2 { setSReg c1 .x1 0xd34#32 with pc := 0x024e#32 } im0 zVals hload hnt hnp
        (by dsimp only [setSReg, BioRegs.set, c1]; decide)
        (by dsimp only [setSReg, BioRegs.set, c1]; decide)
        (by dsimp only [setSReg, BioRegs.set, c1]; decide)
        (by dsimp only [setSReg, BioRegs.set, c1]; decide)
        (by dsimp only [setSReg, BioRegs.set, c1]; decide)
        (by dsimp only [setSReg, BioRegs.set, c1]; decide)
        (by dsimp only [setSReg, BioRegs.set, c1]; decide)
        (by dsimp only [setSReg, BioRegs.set, c1]; exact .inl (by decide))
        (by dsimp only [setSReg, BioRegs.set, c1]; decide)
        (by dsimp only [setSReg, BioRegs.set, c1]; decide)
        (by dsimp only [setSReg, BioRegs.set, c1]; decide)
        (by dsimp only [setSReg, BioRegs.set, c1]; exact .inl (by decide))
        (by dsimp only [setSReg, BioRegs.set, c1]; exact hrZ)
    dsimp only [setSReg, BioRegs.set, c1] at hrZ2 hAg01 hpc2 h2x2
    have h2pc : c2.pc = 0xd34#32 := by rw [hpc2]; decide
    have h2sp : c2.regs.X2 = 0x0f38#32 := h2x2
    have h2 := coreIoExec_of_slBlock4 2 2 0xd34 c2LpDblOps c2 im1 [] c2MainLoop_dec.2.2.1
      hld1 hnt2 hnp2 h2pc (by dsimp only [SLBlock4Pre, c2LpDblOps, Mini4Pre, execMini4]; trivial)
    have he2 := h2.1
    dsimp only [evalSLBlock4, c2LpDblOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at he2
    simp only [h2pc, h2sp, show (32 : Int64).toBitVec.setWidth 32 = 32#32 from by decide,
      show (0xd34#32 : BitVec 32) + 2#32 + 2#32 = 0xd38#32 from by decide] at he2
    let c3 : BioCoreState := { c2 with pc := 0xd38#32, regs := { c2.regs with
      X2 := 0x0f38#32, X10 := 0x0f38#32 + 32#32, X11 := 0x0f38#32 + 32#32 } }
    have hJ2 := coreIoExec_jal4_tgt 2 0xd38 .x1 (-3376) 4 0xd3c#32 0x0008#32 c3 im1
      c2MainLoop_dec.2.2.2.1 (by decide) (by decide) hld1 hnt2 hnp2 rfl
    obtain ⟨c4, im2, heDbl, hrC, hag12, hld2, hnt4, hnp4, hpc4, _, h4x2, _⟩ :=
      c2_fe_dbl_exec { setSReg c3 .x1 0xd3c#32 with pc := 0x0008#32 } im1 z2 hld1 hnt2 hnp2 rfl
        (by dsimp only [setSReg, BioRegs.set, c3]; decide)
        (by dsimp only [setSReg, BioRegs.set, c3]; decide)
        (by dsimp only [setSReg, BioRegs.set, c3]; decide)
        (by dsimp only [setSReg, BioRegs.set, c3]; decide)
        (by dsimp only [setSReg, BioRegs.set, c3]; decide)
        (.inl rfl)
        (by dsimp only [setSReg, BioRegs.set, c3]; rw [hz2]; exact hrZ2)
    dsimp only [setSReg, BioRegs.set, c3] at hrC hag12 hpc4 h4x2
    exact (coreIoExec_cast2 (by
      generalize feSqrTr 2 = t1; generalize c2FeDblTr = t2
      simp only [purePcs, List.map_cons, List.map_nil, List.append_assoc,
        List.cons_append, List.nil_append])
      (((he1.trans hJ1).trans heSqr).trans ((he2.trans hJ2).trans heDbl))).conseq
      (fun _ _ h => h) (fun c im ⟨hc, him⟩ => by
        subst hc; subst him
        refine ⟨hld2, hnt4, hnp4, by rw [hpc4]; decide, h4x2, hrC.trans hcDbl.symm, ?_, ?_, ?_⟩
        · have hAg : imemAgreeOutside im0 im (0x0f38 / 4 - 16) (0x0f38 / 4 + 16) := fun w hw => by
            rw [hag12 w (hw.elim (fun h => .inl (by
                    rw [show (0x0f38#32 + 32#32 : BitVec 32).toNat = 0x0f38 + 32 from by decide]
                    omega))
                  (fun h => .inr (by
                    rw [show (0x0f38#32 + 32#32 : BitVec 32).toNat = 0x0f38 + 32 from by decide]
                    omega))),
              hAg01 w (hw.elim (fun h =>
                .inl (by rw [show (0x0f38#32 : BitVec 32).toNat = 0x0f38 from rfl]; omega))
                  (fun h =>
                    .inr (by rw [show (0x0f38#32 : BitVec 32).toNat = 0x0f38 from rfl]; omega)))
                (hw.elim (fun h => .inl (by
                    rw [show (0x0f38#32 + 32#32 : BitVec 32).toNat = 0x0f38 + 32 from by decide]
                    omega))
                  (fun h => .inr (by
                    rw [show (0x0f38#32 + 32#32 : BitVec 32).toNat = 0x0f38 + 32 from by decide]
                    omega)))]
          rw [readWords_eq_of_agreeOutside hAg (by decide) (by decide) (.inr (by decide))]
          exact hrB
        · rw [hag12 _ (.inr (by decide)),
            hAg01 _ (.inr (by decide)) (.inr (by
              rw [show (0x0f38#32 + 32#32 : BitVec 32).toNat = 0x0f38 + 32 from by decide]
              decide))]
          exact hit
        · rw [hag12 _ (.inr (by decide)),
            hAg01 _ (.inr (by decide)) (.inr (by
              rw [show (0x0f38#32 + 32#32 : BitVec 32).toNat = 0x0f38 + 32 from by decide]
              decide))]
          exact hnc)
  have hW8 := c2_wait_call_exec 0xd3c 0xd3e (-590) 2 8#32 c2LpW8Ops c2MainLoop_dec.2.2.2.2.1 rfl
    (by decide) (by decide) c2MainLoop_dec.2.2.2.2.2.1 (by decide) (by decide) (by decide)
      (by decide)
    (Inv := fun c im => c.regs.X2 = 0x0f38#32 ∧ readWords im (0x0f38#32 + 32#32) 8 = cDbl ∧
      readWords im (0x0f38#32 + 144#32) 9 = bs ∧
      im.readWord ((0x0f38#32 + 180#32).extractLsb' 2 10) = BitVec.ofNat 32 j ∧
      im.readWord ((0x0f38#32 + 188#32).extractLsb' 2 10) = cmdHi) (fun _ _ _ h => h)
  exact coreIoExec_cast2 (by
    generalize feSqrTr 2 = t1; generalize c2FeDblTr = t2; generalize c2WaitEvTr 8#32 = t3
    simp only [purePcs, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append]) (hPre.trans hW8)

private theorem c2_comb_round_dbl2 (bs cDbl gNeg : List (BitVec 32)) (hgLen : gNeg.length = 8)
    (j : Nat) :
    let zDbl := reduce512_8 (win4Mul16 (pfSub8 cDbl gNeg) gNeg)
    let cmdHi := c2CmdOfWords bs 1 j
    CoreIoExec 2
      (purePcs ([0xd40, 0xd42, 0xd44].map (BitVec.ofNat 32)) ++
       c2SubPopX18PushX16Tr cDbl gNeg ++
       purePcs ([0xd46, 0xd48, 0xd4a, 0xd4c].map (BitVec.ofNat 32)) ++ feMulTr 2 ++
       purePcs ([0xd50, 0xd52].map (BitVec.ofNat 32)) ++ c2WaitEvTr 16#32)
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0xd40#32 ∧ c.regs.X2 = 0x0f38#32 ∧ readWords im (0x0f38#32 + 32#32) 8 = cDbl ∧
        readWords im (0x0f38#32 + 144#32) 9 = bs ∧
        im.readWord ((0x0f38#32 + 180#32).extractLsb' 2 10) = BitVec.ofNat 32 j ∧
        im.readWord ((0x0f38#32 + 188#32).extractLsb' 2 10) = cmdHi)
      (C2CombState 0xd54#32 zDbl bs (some j) (some cmdHi)) := by
  intro zDbl cmdHi
  let fDbl := pfSub8 cDbl gNeg
  have hSubMul : CoreIoExec 2
      (purePcs ([0xd40, 0xd42, 0xd44].map (BitVec.ofNat 32)) ++
       c2SubPopX18PushX16Tr cDbl gNeg ++
       purePcs ([0xd46, 0xd48, 0xd4a, 0xd4c].map (BitVec.ofNat 32)) ++ feMulTr 2)
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0xd40#32 ∧ c.regs.X2 = 0x0f38#32 ∧ readWords im (0x0f38#32 + 32#32) 8 = cDbl ∧
        readWords im (0x0f38#32 + 144#32) 9 = bs ∧
        im.readWord ((0x0f38#32 + 180#32).extractLsb' 2 10) = BitVec.ofNat 32 j ∧
        im.readWord ((0x0f38#32 + 188#32).extractLsb' 2 10) = cmdHi)
      (C2CombState 0xd50#32 zDbl bs (some j) (some cmdHi)) := by
    refine coreIoExec_bind2 fun c0 im0 ⟨hload, hnt, hnp, hpc, hsp, hrC, hrB, hit, hnc⟩ => ?_
    have h1 := coreIoExec_of_slBlock4 2 2 0xd40 c2LpSubOps c0 im0 [] c2MainLoop_dec.2.2.2.2.2.2.1
      hload hnt hnp hpc (by dsimp only [SLBlock4Pre, c2LpSubOps, Mini4Pre, execMini4]; trivial)
    have he1 := h1.1
    dsimp only [evalSLBlock4, c2LpSubOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at he1
    simp only [hpc, hsp, show (32 : Int64).toBitVec.setWidth 32 = 32#32 from by decide,
      show (68 : Int64).toBitVec.setWidth 32 = 68#32 from by decide,
      show (0xd40#32 : BitVec 32) + 2#32 + 2#32 = 0xd44#32 from by decide] at he1
    let c1 : BioCoreState := { c0 with pc := 0xd44#32, regs := { c0.regs with
      X2 := 0x0f38#32, X10 := 0x0f38#32 + 32#32, X12 := 0x0f38#32 + 68#32 } }
    have hJ1 := coreIoExec_jal4_tgt 2 0xd44 .x1 (-588) 2 0xd46#32 0xaf8#32 c1 im0
      c2MainLoop_dec.2.2.2.2.2.2.2.1 (by decide) (by decide) hload hnt hnp rfl
    obtain ⟨c2, im1, heSub, hrF, hrG, hAg01, hld1, hnt2, hnp2, hpc2, _, h2x2, _⟩ :=
      c2_sub_pop_x18_push_x16_exec { setSReg c1 .x1 0xd46#32 with pc := 0xaf8#32 } im0 cDbl gNeg
        hgLen hload hnt hnp rfl
        (by dsimp only [setSReg, BioRegs.set, c1]; decide)
        (by dsimp only [setSReg, BioRegs.set, c1]; decide)
        (by dsimp only [setSReg, BioRegs.set, c1]; decide)
        (by dsimp only [setSReg, BioRegs.set, c1]; decide)
        (by dsimp only [setSReg, BioRegs.set, c1]; decide)
        (by dsimp only [setSReg, BioRegs.set, c1]; decide)
        (.inl (by dsimp only [setSReg, BioRegs.set, c1]; decide))
        (by dsimp only [setSReg, BioRegs.set, c1]; exact hrC)
    dsimp only [setSReg, BioRegs.set, c1] at hrF hrG hAg01 hpc2 h2x2
    have h2pc : c2.pc = 0xd46#32 := by rw [hpc2]; decide
    have h2sp : c2.regs.X2 = 0x0f38#32 := h2x2
    have h2 :=
      coreIoExec_of_slBlock4 2 3 0xd46 c2LpMulOps c2 im1 [] c2MainLoop_dec.2.2.2.2.2.2.2.2.1
      hld1 hnt2 hnp2 h2pc (by dsimp only [SLBlock4Pre, c2LpMulOps, Mini4Pre, execMini4]; trivial)
    have he2 := h2.1
    dsimp only [evalSLBlock4, c2LpMulOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at he2
    simp only [h2pc, h2sp, BitVec.zero_add,
      show (32 : Int64).toBitVec.setWidth 32 = 32#32 from by decide,
      show (68 : Int64).toBitVec.setWidth 32 = 68#32 from by decide,
      show (0xd46#32 : BitVec 32) + 2#32 + 2#32 + 2#32 = 0xd4c#32 from by decide] at he2
    let c3 : BioCoreState := { c2 with pc := 0xd4c#32, regs := { c2.regs with
      X2 := 0x0f38#32, X10 := 0x0f38#32, X11 := 0x0f38#32 + 32#32, X12 := 0x0f38#32 + 68#32 } }
    have hJ2 := coreIoExec_jal4_tgt 2 0xd4c .x1 (-2812) 4 0xd50#32 0x0250#32 c3 im1
      c2MainLoop_dec.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hld1 hnt2 hnp2 rfl
    obtain ⟨c4, im2, heMul, hrZd, hAg12, hld2, hnt4, hnp4, hpc4, _, h4x2, _⟩ :=
      fe_mul_exec_all 2 { setSReg c3 .x1 0xd50#32 with pc := 0x0250#32 } im1 fDbl gNeg
        hld1 hnt2 hnp2
        (by dsimp only [setSReg, BioRegs.set, c3]; decide)
        (by dsimp only [setSReg, BioRegs.set, c3]; decide)
        (by dsimp only [setSReg, BioRegs.set, c3]; decide)
        (by dsimp only [setSReg, BioRegs.set, c3]; decide)
        (by dsimp only [setSReg, BioRegs.set, c3]; decide)
        (by dsimp only [setSReg, BioRegs.set, c3]; decide)
        (by dsimp only [setSReg, BioRegs.set, c3]; decide)
        (by dsimp only [setSReg, BioRegs.set, c3]; exact .inl (by decide))
        (by dsimp only [setSReg, BioRegs.set, c3]; decide)
        (by dsimp only [setSReg, BioRegs.set, c3]; decide)
        (by dsimp only [setSReg, BioRegs.set, c3]; decide)
        (by dsimp only [setSReg, BioRegs.set, c3]; exact .inl (by decide))
        (by dsimp only [setSReg, BioRegs.set, c3]; decide)
        (by dsimp only [setSReg, BioRegs.set, c3]; decide)
        (by dsimp only [setSReg, BioRegs.set, c3]; exact .inl (by decide))
        (by dsimp only [setSReg, BioRegs.set, c3]; exact hrF)
        (by dsimp only [setSReg, BioRegs.set, c3]; exact hrG)
    dsimp only [setSReg, BioRegs.set, c3] at hrZd hAg12 hpc4 h4x2
    exact (coreIoExec_cast2 (by
      generalize c2SubPopX18PushX16Tr cDbl gNeg = t1; generalize feMulTr 2 = t2
      simp only [purePcs, List.map_cons, List.map_nil, List.append_assoc,
        List.cons_append, List.nil_append])
      (((he1.trans hJ1).trans heSub).trans ((he2.trans hJ2).trans heMul))).conseq
      (fun _ _ h => h) (fun c im ⟨hc, him⟩ => by
        subst hc; subst him
        refine ⟨hld2, hnt4, hnp4, by rw [hpc4]; decide, h4x2, hrZd, ?_, ?_, ?_⟩
        · have hAg : imemAgreeOutside im0 im (0x0f38 / 4 - 16) (0x0f38 / 4 + 25) := fun w hw => by
            rw [hAg12 w (hw.elim (fun h => .inl (by simp only [BitVec.toNat_ofNat]; omega))
                  (fun h => .inr (by simp only [BitVec.toNat_ofNat]; omega)))
                (hw.elim (fun h => .inl (by simp only [BitVec.toNat_ofNat]; omega))
                  (fun h => .inr (by simp only [BitVec.toNat_ofNat]; omega))),
              hAg01 w (hw.elim (fun h => .inl (by
                  rw [show (0x0f38#32 + 32#32 : BitVec 32).toNat = 0x0f38 + 32 from by decide]
                  omega))
                  (fun h => .inr (by
                    rw [show (0x0f38#32 + 32#32 : BitVec 32).toNat = 0x0f38 + 32 from by decide]
                    omega)))
                (hw.elim (fun h => .inl (by
                    rw [show (0x0f38#32 + 68#32 : BitVec 32).toNat = 0x0f38 + 68 from by decide]
                    omega))
                  (fun h => .inr (by
                    rw [show (0x0f38#32 + 68#32 : BitVec 32).toNat = 0x0f38 + 68 from by decide]
                    omega)))]
          rw [readWords_eq_of_agreeOutside hAg (by decide) (by decide) (.inr (by decide))]
          exact hrB
        · rw [hAg12 _ (.inr (by decide)) (.inr (by decide)),
            hAg01 _ (.inr (by decide)) (.inr (by decide))]; exact hit
        · rw [hAg12 _ (.inr (by decide)) (.inr (by decide)),
            hAg01 _ (.inr (by decide)) (.inr (by decide))]; exact hnc)
  have hW16 := c2_wait_call_exec 0xd50 0xd52 (-610) 2 16#32 c2LpW16Ops
    c2MainLoop_dec.2.2.2.2.2.2.2.2.2.2.1 rfl (by decide) (by decide)
    c2MainLoop_dec.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) (by decide)
    (Inv := fun c im => c.regs.X2 = 0x0f38#32 ∧ readWords im 0x0f38#32 8 = zDbl ∧
      readWords im (0x0f38#32 + 144#32) 9 = bs ∧
      im.readWord ((0x0f38#32 + 180#32).extractLsb' 2 10) = BitVec.ofNat 32 j ∧
      im.readWord ((0x0f38#32 + 188#32).extractLsb' 2 10) = cmdHi) (fun _ _ _ h => h)
  exact coreIoExec_cast2 (by
    generalize c2SubPopX18PushX16Tr cDbl gNeg = sp
    generalize feMulTr 2 = fm
    generalize c2WaitEvTr 16#32 = w16
    simp only [purePcs, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append]) (hSubMul.trans hW16)

private theorem c2_comb_round_maddHi (bs zDbl hiC : List (BitVec 32)) (hbs : bs.length = 9)
    (hhiLen : hiC.length = 8) (j : Nat) (hj : j ≤ 20) :
    let cmdHi := c2CmdOfWords bs 1 j
    let negHi := c2CmdNeg bs 1 j
    let dHi := pfDbl8 zDbl
    let zHi := reduce512_8 (win4Mul16 (if negHi then pfAdd8 dHi hiC else pfSub8 dHi hiC)
      (if negHi then pfSub8 dHi hiC else pfAdd8 dHi hiC))
    let cmdLo := c2CmdOfWords bs 0 j
    CoreIoExec 2
      (purePcs ([0xd54, 0xd56].map (BitVec.ofNat 32)) ++ c2BcastCmdTr cmdHi ++
       purePcs ([0xd58, 0xd5a, 0xd5c].map (BitVec.ofNat 32)) ++
       c2MaddTr negHi true true false zDbl hiC)
      (C2CombState 0xd54#32 zDbl bs (some j) (some cmdHi))
      (C2CombState 0xd5e#32 zHi bs (some j) (some cmdLo)) := by
  intro cmdHi negHi dHi zHi cmdLo
  let decHi := combDecodeCmd 6 (combExtractBits 6 22 (limbs32Val bs) 1 j)
  have hPre : CoreIoExec 2
      (purePcs ([0xd54, 0xd56].map (BitVec.ofNat 32)) ++ c2BcastCmdTr cmdHi ++
       purePcs ([0xd58, 0xd5a, 0xd5c].map (BitVec.ofNat 32)))
      (C2CombState 0xd54#32 zDbl bs (some j) (some cmdHi))
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0xbf4#32 ∧ c.regs.X1 = 0xd5e#32 ∧ c.regs.X2 = 0x0f38#32 ∧
        c.regs.X10 = cmdHi ∧ c.regs.X11 = BitVec.ofNat 32 j ∧ c.regs.X12 = 0#32 ∧
        readWords im 0x0f38#32 8 = zDbl ∧ readWords im (0x0f38#32 + 144#32) 9 = bs ∧
        im.readWord ((0x0f38#32 + 180#32).extractLsb' 2 10) = BitVec.ofNat 32 j) := by
    refine coreIoExec_bind2 fun c0 im0 ⟨hload, hnt, hnp, hpc, hsp, hrZ, hrB, hit, hnc⟩ => ?_
    have h1 := coreIoExec_of_slBlock4 2 1 0xd54 c2LpBcHiOps c0 im0 []
      c2MainLoop_dec.2.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt hnp hpc (by
        simp only [SLBlock4Pre, c2LpBcHiOps, Mini4Pre, getSReg, BioRegs.get, hsp,
          isLocalWordAddr]; exact ⟨by decide, trivial⟩)
    have he1 := h1.1
    dsimp only [evalSLBlock4, c2LpBcHiOps, execMini4, getSReg, setSReg, BioRegs.get,
      BioRegs.set] at he1
    simp only [hpc, hsp, show (188 : Int64).toBitVec.setWidth 32 = 188#32 from by decide, hnc,
      show (0xd54#32 : BitVec 32) + 2#32 = 0xd56#32 from by decide] at he1
    let c1 : BioCoreState := { c0 with pc := 0xd56#32, regs := { c0.regs with
      X2 := 0x0f38#32, X10 := cmdHi } }
    have hJ1 := coreIoExec_jal4_tgt 2 0xd56 .x1 320 2 0xd58#32 0xe96#32 c1 im0
      c2MainLoop_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hload hnt hnp rfl
    obtain ⟨c2, heBc, hnt2, hnp2, hpc2, _, h2x2, h2x10⟩ :=
      c2_bcast_cmd_exec { setSReg c1 .x1 0xd58#32 with pc := 0xe96#32 } im0 hload hnt hnp rfl
    dsimp only [setSReg, BioRegs.set, c1] at hpc2 h2x2 h2x10
    have h2pc : c2.pc = 0xd58#32 := by rw [hpc2]; decide
    have h2sp : c2.regs.X2 = 0x0f38#32 := h2x2
    have h2 := coreIoExec_of_slBlock4 2 2 0xd58 c2LpMdHiOps c2 im0 []
      c2MainLoop_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt2 hnp2 h2pc (by
        simp only [SLBlock4Pre, c2LpMdHiOps, Mini4Pre, getSReg, BioRegs.get, h2sp,
          isLocalWordAddr]; exact ⟨by decide, trivial, trivial⟩)
    have he2 := h2.1
    dsimp only [evalSLBlock4, c2LpMdHiOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at he2
    simp only [h2pc, h2sp, BitVec.zero_add,
      show (180 : Int64).toBitVec.setWidth 32 = 180#32 from by decide,
      show (0 : Int64).toBitVec.setWidth 32 = 0#32 from by decide, hit,
      show (0xd58#32 : BitVec 32) + 2#32 + 2#32 = 0xd5c#32 from by decide] at he2
    let c3 : BioCoreState := { c2 with pc := 0xd5c#32, regs := { c2.regs with
      X2 := 0x0f38#32, X11 := BitVec.ofNat 32 j, X12 := 0#32 } }
    have hJ2 := coreIoExec_jal4_tgt 2 0xd5c .x1 (-360) 2 0xd5e#32 0xbf4#32 c3 im0
      c2MainLoop_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hload hnt2 hnp2 rfl
    exact (coreIoExec_cast2 (by
      dsimp only [setSReg, BioRegs.set, c1]
      generalize c2BcastCmdTr cmdHi = b
      simp only [purePcs, List.map_cons, List.map_nil, List.cons_append, List.nil_append])
      (((he1.trans hJ1).trans heBc).trans (he2.trans hJ2))).conseq
      (fun _ _ h => h) (fun c im ⟨hc, him⟩ => by
        subst hc; subst him
        exact ⟨hload, hnt2, hnp2, rfl, rfl, rfl, h2x10, rfl, rfl, hrZ, hrB, hit⟩)
  have hidxLt : decHi.2 < 32 := by dsimp only [decHi, combDecodeCmd]; split <;> omega
  have hM := c2_madd_exec 1 ⟨decHi.2, hidxLt⟩ negHi (some (j, 0))
    (fun p hp => by cases hp; omega) zDbl hiC bs hhiLen hbs 0xd5e#32 (BitVec.ofNat 32 j)
  have hM' : CoreIoExec 2 (c2MaddTr negHi true true false zDbl hiC)
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0xbf4#32 ∧ c.regs.X1 = 0xd5e#32 ∧ c.regs.X2 = 0x0f38#32 ∧
        c.regs.X10 = cmdHi ∧ c.regs.X11 = BitVec.ofNat 32 j ∧ c.regs.X12 = 0#32 ∧
        readWords im 0x0f38#32 8 = zDbl ∧ readWords im (0x0f38#32 + 144#32) 9 = bs ∧
        im.readWord ((0x0f38#32 + 180#32).extractLsb' 2 10) = BitVec.ofNat 32 j)
      (C2CombState 0xd5e#32 zHi bs (some j) (some cmdLo)) :=
    hM.conseq
      (fun c im h =>
        ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
         h.2.2.2.2.2.2.1.trans (c2CmdOfWords_eq bs 1 j hidxLt),
         h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
         h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩)
      (fun c im h =>
        ⟨h.1, h.2.1, h.2.2.1, by rw [h.2.2.2.1]; decide, h.2.2.2.2.2.1,
         h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩)
  exact hPre.trans hM'

private theorem c2NextJ_zero (j : Nat) (hz : j = 0) :
    (if j = 0 then (0xffffffff#32 : BitVec 32) else BitVec.ofNat 32 (j - 1)) = 0xffffffff#32 := by
  rw [ite_eq_left hz]

private theorem c2NextJ_ne (j : Nat) (hz : j ≠ 0) :
    (if j = 0 then (0xffffffff#32 : BitVec 32) else BitVec.ofNat 32 (j - 1)) =
      BitVec.ofNat 32 (j - 1) := by
  rw [ite_eq_right hz]

private theorem pre_c2LpMdLo (c0 : BioCoreState) (im0 : Imem) (hsp : c0.regs.X2 = 0x0f38#32)
    (k : Int64) :
    SLBlock4Pre 2 [(0xd62, .lw .x11 .x2 180, 2), (0xd64, .imm .addi .x11 .x11 k, 2),
      (0xd66, .imm .addi .x12 .x0 1, 2)] c0 im0 [] := by
  simp only [SLBlock4Pre, Mini4Pre, getSReg, BioRegs.get, hsp, isLocalWordAddr]
  exact ⟨by decide, trivial, trivial, trivial⟩

private theorem eval_c2LpMdLo (c0 : BioCoreState) (im0 : Imem) (hpc : c0.pc = 0xd62#32)
    (hsp : c0.regs.X2 = 0x0f38#32) (k : Int64) (vOld vNew : BitVec 32)
    (hread : im0.readWord ((0x0f38#32 + 180#32).extractLsb' 2 10) = vOld)
    (hsub : vOld + k.toBitVec.setWidth 32 = vNew) :
    evalSLBlock4 [(0xd62, .lw .x11 .x2 180, 2), (0xd64, .imm .addi .x11 .x11 k, 2),
        (0xd66, .imm .addi .x12 .x0 1, 2)] c0 im0 [] =
      ({ c0 with pc := 0xd68#32, regs := { c0.regs with X11 := vNew, X12 := 1#32 } },
       im0, [], [(0xd62#32, BioIoOp.pure), (0xd64#32, .pure), (0xd66#32, .pure)]) := by
  have h180 : (180 : Int64).toBitVec.setWidth 32 = 180#32 := by decide
  have h1 : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
  have hpc2 : (0xd62#32 : BitVec 32) + 2#32 + 2#32 + 2#32 = 0xd68#32 := by decide
  simp only [evalSLBlock4, execMini4, evalImmOp4, getSReg, setSReg, BioRegs.get, BioRegs.set,
    hpc, hsp, h180, h1, hread, hsub, hpc2, BitVec.zero_add]

private theorem c2_comb_round_maddLo (bs zHi loC : List (BitVec 32)) (hbs : bs.length = 9)
    (hloLen : loC.length = 8) (j : Nat) (hj : j ≤ 20) :
    let cmdLo := c2CmdOfWords bs 0 j
    let negLo := c2CmdNeg bs 0 j
    let dLo := pfDbl8 zHi
    let zLo := reduce512_8 (win4Mul16 (if negLo then pfAdd8 dLo loC else pfSub8 dLo loC)
      (if negLo then pfSub8 dLo loC else pfAdd8 dLo loC))
    CoreIoExec 2
      (purePcs ([0xd5e, 0xd60].map (BitVec.ofNat 32)) ++ c2BcastCmdTr cmdLo ++
       purePcs ([0xd62, 0xd64, 0xd66, 0xd68].map (BitVec.ofNat 32)) ++
       c2MaddTr negLo false (j ≠ 0) true zHi loC ++
       purePcs ([0xd6a, 0xd6c, 0xd6e, 0xd70].map (BitVec.ofNat 32)))
      (C2CombState 0xd5e#32 zHi bs (some j) (some cmdLo))
      (if j = 0 then
        (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = 0xd74#32 ∧ c.regs.X2 = 0x0f38#32 ∧ readWords im 0x0f38#32 8 = zLo)
       else
        C2CombState 0xd2c#32 zLo bs (some (j - 1)) (some (c2CmdOfWords bs 1 (j - 1)))) := by
  intro cmdLo negLo dLo zLo
  let decLo := combDecodeCmd 6 (combExtractBits 6 22 (limbs32Val bs) 0 j)
  let nextJ : BitVec 32 := if j = 0 then 0xffffffff#32 else BitVec.ofNat 32 (j - 1)
  let nextCond (im : Imem) : Prop :=
    if j = 0 then True
    else im.readWord ((0x0f38#32 + 188#32).extractLsb' 2 10) = c2CmdOfWords bs 1 (j - 1)
  have hPre : CoreIoExec 2
      (purePcs ([0xd5e, 0xd60].map (BitVec.ofNat 32)) ++ c2BcastCmdTr cmdLo ++
       purePcs ([0xd62, 0xd64, 0xd66, 0xd68].map (BitVec.ofNat 32)))
      (C2CombState 0xd5e#32 zHi bs (some j) (some cmdLo))
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0xbf4#32 ∧ c.regs.X1 = 0xd6a#32 ∧ c.regs.X2 = 0x0f38#32 ∧
        c.regs.X10 = cmdLo ∧ c.regs.X11 = nextJ ∧
        c.regs.X12 = 1#32 ∧ readWords im 0x0f38#32 8 = zHi ∧
        readWords im (0x0f38#32 + 144#32) 9 = bs ∧
        im.readWord ((0x0f38#32 + 180#32).extractLsb' 2 10) = BitVec.ofNat 32 j) := by
    refine coreIoExec_bind2 fun c0 im0 ⟨hload, hnt, hnp, hpc, hsp, hrZ, hrB, hit, hnc⟩ => ?_
    have h1 := coreIoExec_of_slBlock4 2 1 0xd5e c2LpBcLoOps c0 im0 []
      c2MainLoop_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt hnp hpc (by
        simp only [SLBlock4Pre, c2LpBcLoOps, Mini4Pre, getSReg, BioRegs.get, hsp,
          isLocalWordAddr]; exact ⟨by decide, trivial⟩)
    have he1 := h1.1
    dsimp only [evalSLBlock4, c2LpBcLoOps, execMini4, getSReg, setSReg, BioRegs.get,
      BioRegs.set] at he1
    simp only [hpc, hsp, show (188 : Int64).toBitVec.setWidth 32 = 188#32 from by decide, hnc,
      show (0xd5e#32 : BitVec 32) + 2#32 = 0xd60#32 from by decide] at he1
    let c1 : BioCoreState := { c0 with pc := 0xd60#32, regs := { c0.regs with
      X2 := 0x0f38#32, X10 := cmdLo } }
    have hJ1 := coreIoExec_jal4_tgt 2 0xd60 .x1 310 2 0xd62#32 0xe96#32 c1 im0
      c2MainLoop_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hload hnt hnp rfl
    obtain ⟨c2, heBc, hnt2, hnp2, hpc2, _, h2x2, h2x10⟩ :=
      c2_bcast_cmd_exec { setSReg c1 .x1 0xd62#32 with pc := 0xe96#32 } im0 hload hnt hnp rfl
    dsimp only [setSReg, BioRegs.set, c1] at hpc2 h2x2 h2x10
    have h2pc : c2.pc = 0xd62#32 := by rw [hpc2]; decide
    have h2sp : c2.regs.X2 = 0x0f38#32 := h2x2
    have h2 := coreIoExec_of_slBlock4 2 3 0xd62 c2LpMdLoOps c2 im0 []
      c2MainLoop_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt2 hnp2 h2pc
      (pre_c2LpMdLo c2 im0 h2sp (-1))
    obtain ⟨jm1W, hjm1W⟩ : ∃ v : BitVec 32, v = nextJ := ⟨_, rfl⟩
    have hjm1 : BitVec.ofNat 32 j + (-1 : Int64).toBitVec.setWidth 32 = jm1W := by
      rw [hjm1W, show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from by decide]
      dsimp only [nextJ]
      by_cases hz : j = 0
      · rw [hz, c2NextJ_zero 0 rfl, BitVec.zero_add]
      · rw [c2NextJ_ne j hz]; exact bv32_sub1_c2 j (by omega) (by omega)
    let c3 : BioCoreState := { c2 with pc := 0xd68#32, regs := { c2.regs with
      X11 := jm1W, X12 := 1#32 } }
    have heq2 : evalSLBlock4 c2LpMdLoOps c2 im0 [] =
        (c3, im0, [], [(0xd62#32, BioIoOp.pure), (0xd64#32, .pure), (0xd66#32, .pure)]) :=
      eval_c2LpMdLo c2 im0 h2pc h2sp (-1) (BitVec.ofNat 32 j) jm1W hit hjm1
    rw [heq2] at h2
    dsimp only at h2
    have he2 := h2.1
    have hJ2 := coreIoExec_jal4_tgt 2 0xd68 .x1 (-372) 2 0xd6a#32 0xbf4#32 c3 im0
      c2MainLoop_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
        hload hnt2 hnp2 rfl
    exact (coreIoExec_cast2 (by
      dsimp only [setSReg, BioRegs.set, c1]
      generalize c2BcastCmdTr cmdLo = b
      simp only [purePcs, List.map_cons, List.map_nil, List.cons_append, List.nil_append])
      (((he1.trans hJ1).trans heBc).trans (he2.trans hJ2))).conseq
      (fun _ _ h => h) (fun c im ⟨hc, him⟩ => by
        subst hc; subst him
        exact ⟨hload, hnt2, hnp2, rfl, rfl, h2sp, h2x10, hjm1W, rfl, hrZ, hrB, hit⟩)
  have hidxLt : decLo.2 < 32 := by dsimp only [decLo, combDecodeCmd]; split <;> omega
  have hDec : CoreIoExec 2 (purePcs ([0xd6a, 0xd6c, 0xd6e, 0xd70].map (BitVec.ofNat 32)))
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0xd6a#32 ∧ c.regs.X2 = 0x0f38#32 ∧ readWords im 0x0f38#32 8 = zLo ∧
        readWords im (0x0f38#32 + 144#32) 9 = bs ∧
        im.readWord ((0x0f38#32 + 180#32).extractLsb' 2 10) = BitVec.ofNat 32 j ∧
        nextCond im)
      (if j = 0 then
        (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = 0xd74#32 ∧ c.regs.X2 = 0x0f38#32 ∧ readWords im 0x0f38#32 8 = zLo)
       else
        C2CombState 0xd2c#32 zLo bs (some (j - 1)) (some (c2CmdOfWords bs 1 (j - 1)))) := by
    refine coreIoExec_bind2 fun c0 im0 ⟨hload, hnt, hnp, hpc, hsp, hrZ, hrB, hit, hnc⟩ => ?_
    obtain ⟨jNext, hjNext⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 j + 0xffffffff#32 := ⟨_, rfl⟩
    have hsub : BitVec.ofNat 32 j + (-1 : Int64).toBitVec.setWidth 32 = jNext := by
      rw [hjNext, show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from by decide]
    have h1 := coreIoExec_of_slBlock4 2 3 0xd6a c2LpDecOps c0 im0 []
      c2MainLoop_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hload hnt hnp hpc
      (pre_c2LpDec c0 im0 hsp (-1))
    let im1 := im0.writeWord ((0x0f38#32 + 180#32).extractLsb' 2 10) jNext
    let c1 : BioCoreState := { c0 with pc := 0xd70#32, regs := { c0.regs with X5 := jNext } }
    have heq1 : evalSLBlock4 c2LpDecOps c0 im0 [] =
        (c1, im1, [], [(0xd6a#32, BioIoOp.pure), (0xd6c#32, .pure), (0xd6e#32, .pure)]) :=
      eval_c2LpDec c0 im0 hpc hsp (-1) (BitVec.ofNat 32 j) jNext hit hsub
    rw [heq1] at h1
    dsimp only at h1
    have he1 := h1.1
    have hld1 := h1.2.1
    have hBr := coreIoExec_branch4_tgt 2 0xd70 3 .x5 .x0 (-68) 4 0xd2c#32 0xd74#32 c1 im1
      c2MainLoop_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide) (by decide)
      hld1 hnt hnp rfl
    have hag : imemAgreeOutside im0 im1 (0x0f38 / 4 + 45) (0x0f38 / 4 + 46) :=
      imemAgreeOutside_writeWord (by decide) (by decide) _
    have hrZ1 : readWords im1 0x0f38#32 8 = zLo := by
      rw [readWords_eq_of_agreeOutside hag (by decide) (by decide) (.inl (by decide))]; exact hrZ
    have hrB1 : readWords im1 (0x0f38#32 + 144#32) 9 = bs := by
      rw [readWords_eq_of_agreeOutside hag (by decide) (by decide) (.inl (by decide))]; exact hrB
    exact (he1.trans hBr).conseq (fun _ _ h => h) (fun c im ⟨hc, him⟩ => by
      subst hc; subst him
      by_cases hz : j = 0
      · subst hz
        have hlt0 : (!jNext.slt 0#32) = false := by rw [hjNext]; decide
        simp only [↓reduceIte, getSReg, BioRegs.get, c1, hlt0, Bool.false_eq_true]
        exact ⟨hld1, hnt, hnp, trivial, hsp, hrZ1⟩
      · have hjEq : jNext = BitVec.ofNat 32 (j - 1) :=
          hjNext.trans (bv32_sub1_c2 j (by omega) (by omega))
        have hge : (!jNext.slt 0#32) = true := by
          rw [hjEq]
          have htoInt : (BitVec.ofNat 32 (j - 1)).toInt = (j - 1 : Nat) := by
            rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat]; omega
          simp only [BitVec.slt, BitVec.toInt_zero, htoInt, Bool.not_eq_true']
          exact decide_eq_false (by omega)
        simp only [hz, ↓reduceIte, getSReg, BioRegs.get, c1, hge]
        refine ⟨hld1, hnt, hnp, rfl, hsp, hrZ1, hrB1, ?_, ?_⟩
        · simp only [im1, readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte, hjEq]
        · simp only [nextCond, hz, ↓reduceIte] at hnc
          rw [hag _ (.inr (by decide))]; exact hnc)
  have hM' : CoreIoExec 2 (c2MaddTr negLo false (j ≠ 0) true zHi loC)
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0xbf4#32 ∧ c.regs.X1 = 0xd6a#32 ∧ c.regs.X2 = 0x0f38#32 ∧
        c.regs.X10 = cmdLo ∧ c.regs.X11 = nextJ ∧
        c.regs.X12 = 1#32 ∧ readWords im 0x0f38#32 8 = zHi ∧
        readWords im (0x0f38#32 + 144#32) 9 = bs ∧
        im.readWord ((0x0f38#32 + 180#32).extractLsb' 2 10) = BitVec.ofNat 32 j)
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0xd6a#32 ∧ c.regs.X2 = 0x0f38#32 ∧ readWords im 0x0f38#32 8 = zLo ∧
        readWords im (0x0f38#32 + 144#32) 9 = bs ∧
        im.readWord ((0x0f38#32 + 180#32).extractLsb' 2 10) = BitVec.ofNat 32 j ∧
        nextCond im) := by
    by_cases hz : j = 0
    · have hM := c2_madd_exec 0 ⟨decLo.2, hidxLt⟩ negLo none (by intro _ hp; cases hp)
        zHi loC bs hloLen hbs 0xd6a#32 (BitVec.ofNat 32 j)
      have htr : c2MaddTr negLo (decide ((0 : Fin 2).val = 1)) (none : Option (Nat × Fin 2)).isSome
          false zHi loC =
          c2MaddTr negLo false (decide (j ≠ 0)) true zHi loC := by
        rw [show decide ((0 : Fin 2).val = 1) = false from rfl, Option.isSome_none,
          show decide (j ≠ 0) = false from decide_eq_false (by omega)]
        exact c2MaddTr_noNext negLo false false true zHi loC
      exact (coreIoExec_cast2 htr hM).conseq
        (fun c im h =>
          ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
           h.2.2.2.2.2.2.1.trans (c2CmdOfWords_eq bs 0 j hidxLt),
           h.2.2.2.2.2.2.2.1.trans (c2NextJ_zero j hz),
           h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
           h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩)
        (fun c im h =>
          ⟨h.1, h.2.1, h.2.2.1, by rw [h.2.2.2.1]; decide, h.2.2.2.2.2.1,
           h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
           by dsimp only [nextCond]; rw [ite_eq_left hz]; trivial⟩)
    · have hM := c2_madd_exec 0 ⟨decLo.2, hidxLt⟩ negLo (some (j - 1, 1))
        (by intro p hp; cases hp; omega) zHi loC bs hloLen hbs 0xd6a#32 (BitVec.ofNat 32 j)
      have htr : c2MaddTr negLo (decide ((0 : Fin 2).val = 1)) (some (j - 1, (1 : Fin 2))).isSome
          (decide ((1 : Fin 2).val = 1)) zHi loC =
          c2MaddTr negLo false (decide (j ≠ 0)) true zHi loC := by
        rw [show decide ((0 : Fin 2).val = 1) = false from rfl, Option.isSome_some,
          show decide ((1 : Fin 2).val = 1) = true from rfl,
          show decide (j ≠ 0) = true from decide_eq_true hz]
      exact (coreIoExec_cast2 htr hM).conseq
        (fun c im h =>
          ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
           h.2.2.2.2.2.2.1.trans (c2CmdOfWords_eq bs 0 j hidxLt),
           h.2.2.2.2.2.2.2.1.trans (c2NextJ_ne j hz),
           h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
           h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩)
        (fun c im h =>
          ⟨h.1, h.2.1, h.2.2.1, by rw [h.2.2.2.1]; decide, h.2.2.2.2.2.1,
           h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
           by dsimp only [nextCond]; rw [ite_eq_right hz]; exact h.2.2.2.2.2.2.2.2.2⟩)
  exact coreIoExec_cast2 (by
    generalize c2BcastCmdTr cmdLo = b
    generalize c2MaddTr negLo false (j ≠ 0) true zHi loC = m
    simp only [List.append_assoc]) ((hPre.trans hM').trans hDec)

private theorem c2_comb_round_exec (bs zVals : List (BitVec 32)) (hbs : bs.length = 9)
    (j : Nat) (hj : j ≤ 20) (cr : Core2CombRound) (hcr : cr.Valid) :
    let res := c2CombRoundStep bs j zVals cr
    CoreIoExec 2 res.1
      (C2CombState 0xd2c#32 zVals bs (some j) (some (c2CmdOfWords bs 1 j)))
      (if j = 0 then
        (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = 0xd74#32 ∧ c.regs.X2 = 0x0f38#32 ∧ readWords im 0x0f38#32 8 = res.2)
       else
        C2CombState 0xd2c#32 res.2 bs (some (j - 1)) (some (c2CmdOfWords bs 1 (j - 1)))) := by
  rcases hcr with ⟨hgLen, hhiLen, hloLen⟩
  have h1 := c2_comb_round_dbl1 bs zVals j
  have h2 := c2_comb_round_dbl2 bs (pfDbl8 (reduce512_8 (win4Mul16 zVals zVals))) cr.dblGneg hgLen j
  let zDbl := reduce512_8
    (win4Mul16 (pfSub8 (pfDbl8 (reduce512_8 (win4Mul16 zVals zVals))) cr.dblGneg) cr.dblGneg)
  have h3 := c2_comb_round_maddHi bs zDbl cr.hiC hbs hhiLen j hj
  let dHi := pfDbl8 zDbl
  let negHi := c2CmdNeg bs 1 j
  let zHi := reduce512_8 (win4Mul16 (if negHi then pfAdd8 dHi cr.hiC else pfSub8 dHi cr.hiC)
    (if negHi then pfSub8 dHi cr.hiC else pfAdd8 dHi cr.hiC))
  have h4 := c2_comb_round_maddLo bs zHi cr.loC hbs hloLen j hj
  exact coreIoExec_cast2
    (c2_comb_round_reassoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (((h1.trans h2).trans h3).trans h4)

private theorem c2_comb_loop_exec (bs zVals : List (BitVec 32)) (hbs : bs.length = 9)
    (rs : List Core2CombRound) (h1 : 1 ≤ rs.length) (h21 : rs.length ≤ 21)
    (hVal : ∀ r ∈ rs, r.Valid) :
    let res := c2CombLoopTrace bs zVals rs
    CoreIoExec 2 res.1
      (C2CombState 0xd2c#32 zVals bs (some (rs.length - 1))
        (some (c2CmdOfWords bs 1 (rs.length - 1))))
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0xd74#32 ∧ c.regs.X2 = 0x0f38#32 ∧ readWords im 0x0f38#32 8 = res.2) := by
  induction rs generalizing zVals with
  | nil => simp at h1
  | cons cr rest ih =>
    have hstep := c2_comb_round_exec bs zVals hbs rest.length (by simp at h21; omega) cr
      (hVal cr List.mem_cons_self)
    cases rest with
    | nil =>
      exact coreIoExec_cast2 (by
        dsimp only [c2CombLoopTrace]
        exact (List.append_nil _).symm) hstep
    | cons cr2 rest2 =>
      have hne : (cr2 :: rest2).length ≠ 0 := by simp
      simp only [hne, ↓reduceIte] at hstep
      have hRest := ih (c2CombRoundStep bs (cr2 :: rest2).length zVals cr).2 (by simp)
        (by simp at h21 ⊢; omega) (fun r hr => hVal r (List.mem_cons_of_mem _ hr))
      exact coreIoExec_cast2 rfl (hstep.trans hRest)

private theorem c2SwarRoundMat_eq : c2SwarRoundMat = c2SwarMat45 := rfl
private theorem c2FoldZ_eq : c2FoldZ = c2FoldZ45 := rfl

private theorem c2_sg_loop_exec (m f0 g0 : BitVec 32)
    (rs : List (BitVec 32 × BitVec 32)) (h19 : rs.length ≤ 19) :
    let res := c2SgLoopTrace m f0 g0 rs
    CoreIoExec 2 res.1
      (C2SgState m f0 g0 (rs.length + 1))
      (C2SgState res.2.1 res.2.2.1 res.2.2.2 1) := by
  induction rs generalizing m f0 g0 with
  | nil => exact CoreIoExec.nil fun _ _ h => h
  | cons p rest ih =>
    rcases p with ⟨fn, gn⟩
    dsimp only [c2SgLoopTrace, c2SgRoundTr]
    rw [c2SwarRoundMat_eq]
    obtain ⟨mat, hmat⟩ : ∃ x, x = c2SwarMat45 false m f0 g0 := ⟨_, rfl⟩
    rw [← hmat]
    have h1 := c2_sg_round_exec (rest.length + 1) (by omega) (by simpa using h19) m f0 g0 fn gn
    dsimp only at h1; rw [← hmat] at h1
    have hRest := ih mat.1 fn gn (by simp at h19; omega)
    exact coreIoExec_cast2 rfl (h1.trans hRest)

public section

/-- **End-to-End Core 2 Instruction-by-Instruction Driver (`core2_full_exec`):**
From reset (`pc = 0#32`) with loaded `ed25519_4core_c2` IMEM, Core 2 executes the exact IO trace
`core2FullTr w` (pushing `encode(R)` to `FIFO2` and cycle count to `FIFO3`) and parks cleanly at
`.Lc2_done` (`0x0e94#32`, `CoreEndState 2`). Zero Kraken types in the theorem signature. -/
theorem core2_full_exec (w : Core2Witness) (hw : w.Valid) :
    CoreIoExec 2 (core2FullTr w)
      (fun c im => coreImemLoaded 2 im ∧ c.trapped = false ∧ c.pendingWb = none ∧ c.pc = 0#32)
      (fun c im => CoreEndState 2 c im ∧ c.pc = 0x0e94#32 ∧ coreImemLoaded 2 im) := by
  rcases hw with ⟨hr, hc, hcr, hcrV, hsg, hd, hx, hy⟩
  let bs := c2BuildCombWords w.rWords
  have hbs : bs.length = 9 := by
    dsimp only [bs, c2BuildCombWords]
    have hL : ∀ (m : BitVec 32) (a b : List (BitVec 32)) (cin : BitVec 32),
        a.length = b.length → (c2OddAddLoop m a b cin).1.length = a.length := by
      intro m a; induction a with
      | nil => intro b _ _; cases b <;> rfl
      | cons _ t ih =>
        intro b cin hl; cases b with
        | nil => simp at hl
        | cons _ tb => simp [c2OddAddLoop, ih tb _ (by simpa using hl)]
    have hl := hL ((w.rWords.getD 0 0#32 &&& 1#32) + 0xffffffff#32) w.rWords c2ConstLWords 0#32
      (by rw [hr, c2ConstLWords_len])
    rw [hr] at hl
    generalize c2OddAddLoop _ w.rWords c2ConstLWords 0#32 = p at hl
    rcases p with ⟨kw, _⟩; dsimp only at hl ⊢
    match kw, hl with | [_, _, _, _, _, _, _, _], _ => rfl
  have hP1 := c2_phase1_init_exec w hr hc
  have hLoop := c2_comb_loop_exec bs (c2Phase1InitTr w).2 hbs w.combRounds
    (by omega) (by omega) hcrV
  rw [hcr] at hLoop
  have hzEndLen : (c2CombLoopTrace bs (c2Phase1InitTr w).2 w.combRounds).2.length = 8 := by
    have hL : ∀ (z : List (BitVec 32)) (rs : List Core2CombRound),
        z.length = 8 → (∀ r ∈ rs, r.Valid) → (c2CombLoopTrace bs z rs).2.length = 8 := by
      intro z rs; induction rs generalizing z with
      | nil => intro hz _; exact hz
      | cons r t ih =>
        intro hz hv
        rcases hv r List.mem_cons_self with ⟨hg, hhi, hlo⟩
        have hzD : (reduce512_8 (win4Mul16 (pfSub8 (pfDbl8 (reduce512_8 (win4Mul16 z z))) r.dblGneg)
            r.dblGneg)).length = 8 :=
          c2Reduce512_len (c2Win4Mul16_len (c2PfSub8_len (c2PfDbl8_len (c2Reduce512_len
            (c2Win4Mul16_len hz hz))) hg) hg)
        have hzH : (let zD := reduce512_8 (win4Mul16 (pfSub8 (pfDbl8 (reduce512_8 (win4Mul16 z z)))
            r.dblGneg) r.dblGneg)
            let neg := c2CmdNeg bs 1 t.length; let d := pfDbl8 zD
            reduce512_8 (win4Mul16 (if neg then pfAdd8 d r.hiC else pfSub8 d r.hiC)
              (if neg then pfSub8 d r.hiC else pfAdd8 d r.hiC))).length = 8 := by
          dsimp only; have hd' := c2PfDbl8_len hzD
          split <;> exact c2Reduce512_len (c2Win4Mul16_len
            (by first | exact c2PfAdd8_len hd' hhi | exact c2PfSub8_len hd' hhi)
            (by first | exact c2PfAdd8_len hd' hhi | exact c2PfSub8_len hd' hhi))
        have hzL : (c2CombRoundStep bs t.length z r).2.length = 8 := by
          dsimp only [c2CombRoundStep]; have hd' := c2PfDbl8_len hzH
          split <;> exact c2Reduce512_len (c2Win4Mul16_len
            (by first | exact c2PfAdd8_len hd' hlo | exact c2PfSub8_len hd' hlo)
            (by first | exact c2PfAdd8_len hd' hlo | exact c2PfSub8_len hd' hlo))
        exact ih _ hzL (fun x hx => hv x (List.mem_cons_of_mem _ hx))
    have hz21 : (c2Phase1InitTr w).2.length = 8 := by
      dsimp only [c2Phase1InitTr]
      have hd' := c2PfDbl8_len (a := [4#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32]) (by decide)
      split <;> exact c2Reduce512_len (c2Win4Mul16_len
        (by first | exact c2PfAdd8_len hd' hc | exact c2PfSub8_len hd' hc)
        (by first | exact c2PfAdd8_len hd' hc | exact c2PfSub8_len hd' hc))
    exact hL _ _ hz21 hcrV
  have hP4 := c2_phase4_init_exec (c2CombLoopTrace bs (c2Phase1InitTr w).2 w.combRounds).2 hzEndLen
  have hSg := c2_sg_loop_exec 0xffffffff#32 0xffffffed#32
    ((c2FoldZ45 (c2CombLoopTrace bs (c2Phase1InitTr w).2 w.combRounds).2).getD 0 0#32) w.sgF0G0
    (by omega)
  rw [hsg] at hSg
  let sgRes := c2SgLoopTrace 0xffffffff#32 0xffffffed#32
    ((c2FoldZ45 (c2CombLoopTrace bs (c2Phase1InitTr w).2 w.combRounds).2).getD 0 0#32) w.sgF0G0
  have hP5 := c2_sg_last_and_phase5_exec sgRes.2.1 sgRes.2.2.1 sgRes.2.2.2 w.fSign
    w.dFinal w.xRaw w.yRaw hd hx hy
  have hAll := (((hP1.trans hLoop).trans hP4).trans hSg).trans hP5
  exact coreIoExec_cast2 (by
    have hP4eq : ∀ z,
        purePcs ([0xd74, 0xd76, 0xd7a, 0xd7e, 0xd80, 0xd82, 0xd84, 0xd86].map (BitVec.ofNat 32)) ++
        ((c2FoldZ45 z).map fun v =>
          [(0xd88#32, BioIoOp.pure), (0xd8a#32, .pure), (0xd8c#32, .pure), (0xd90#32, .pure),
           (0xd92#32, .fifoPush 3 v), (0xd94#32, .pure), (0xd96#32, .pure),
           (0xd98#32, .pure)]).flatten ++
        [(0xd9a#32, BioIoOp.pure), (0xd9c#32, .evSet 8#24), (0xd9e#32, .pure),
         (0xda2#32, .pure), (0xda6#32, .pure)] ++
        c2PushFifoTr 1 c2ConstInv2Words ++
        purePcs ([0xda8, 0xdaa, 0xdac, 0xdae, 0xdb0].map (BitVec.ofNat 32)) =
        c2Phase4InitTr z := fun _ => rfl
    have hP5eq : ∀ m f0 g0 fs d x y,
        (let res := c2SwarMat45 true m f0 g0
         let u := res.2.2.2.1; let v := res.2.2.2.2.1
         let dFrz := feFreeze8 d; let pSubD := pfSub8 p25519Words dFrz
         let zInv := cswap8 (fs.sshiftRight 31) dFrz pSubD
         let xFrz := feFreeze8 x; let yFrz := feFreeze8 y
         let encR := yFrz.take 7 ++ [yFrz.getD 7 0#32 ||| (xFrz.getD 0 0#32 <<< 31)]
         purePcs ([0xdb2, 0xdb4, 0xdb6, 0xdb8, 0xdba].map (BitVec.ofNat 32)) ++
         c2DivstepsHalfTr true ++
         purePcs ([0xdbc, 0xdc0, 0xdc2, 0xdc4, 0xdc6].map (BitVec.ofNat 32)) ++
         c2DivstepsHalfTr true ++
         purePcs ([0xdc8, 0xdcc, 0xdd0, 0xdd4, 0xdd8, 0xddc, 0xde0, 0xde4, 0xde8, 0xdec,
           0xdf0, 0xdf4].map (BitVec.ofNat 32)) ++
         [(0xdf6#32, BioIoOp.fifoPush 3 u), (0xdf8#32, .fifoPush 3 v),
          (0xdfa#32, .pure), (0xdfc#32, .pure), (0xdfe#32, .evWait 16#32),
          (0xe00#32, .evClr 16#24), (0xe02#32, .pure),
          (0xe18#32, .pure), (0xe1a#32, .fifoPush 0 u), (0xe1c#32, .fifoPush 0 v),
          (0xe1e#32, .pure), (0xe20#32, .pure)] ++ c2WaitEvTr 8#32 ++
         [(0xe22#32, BioIoOp.fifoPop 3 fs), (0xe24#32, .pure), (0xe26#32, .pure),
           (0xe28#32, .pure)] ++
         c2PopX18Tr d ++ [(0xe2a#32, BioIoOp.pure)] ++ c2FeFreezeTr ++
         purePcs ([0xe2e, 0xe30, 0xe32, 0xe34, 0xe36, 0xe38, 0xe3a, 0xe3c, 0xe3e, 0xe40, 0xe42,
           0xe44, 0xe46, 0xe48, 0xe4a].map (BitVec.ofNat 32)) ++ c2FeSubTr ++
         purePcs ([0xe4e, 0xe50, 0xe52, 0xe54, 0xe56].map (BitVec.ofNat 32)) ++ c2Cswap32Tr ++
         purePcs ([0xe5a, 0xe5e].map (BitVec.ofNat 32)) ++ c2PushFifoTr 0 zInv ++
         purePcs ([0xe60, 0xe64].map (BitVec.ofNat 32)) ++ c2PushFifoTr 1 zInv ++
         purePcs ([0xe66, 0xe68].map (BitVec.ofNat 32)) ++ c2PopX18Tr x ++
         [(0xe6a#32, BioIoOp.pure)] ++ c2FeFreezeTr ++
         purePcs ([0xe6e, 0xe70].map (BitVec.ofNat 32)) ++ c2PopX19Tr y ++
         [(0xe72#32, .pure)] ++ c2FeFreezeTr ++
         purePcs ([0xe76, 0xe78, 0xe7a, 0xe7c, 0xe7e, 0xe80, 0xe82].map (BitVec.ofNat 32)) ++
         c2PushFifoTr 2 encR ++
         [(0xe84#32, .readClk), (0xe86#32, .pure), (0xe88#32, .pure), (0xe8a#32, .pure),
          (0xe8c#32, .pure), (0xe8e#32, .fifoPushAny 3), (0xe90#32, .pure), (0xe92#32,
            .evSet 4#24)]) =
        (c2SgLastAndPhase5Tr m f0 g0 fs d x y).1 := by
      intro m f0 g0 fs d x y
      unfold c2SgLastAndPhase5Tr
      rw [c2SwarRoundMat_eq]
    dsimp only [core2FullTr, bs, sgRes]
    obtain ⟨m0, hm0⟩ : ∃ x : BitVec 32, x = 0xffffffff#32 := ⟨_, rfl⟩
    obtain ⟨f0, hf0⟩ : ∃ x : BitVec 32, x = 0xffffffed#32 := ⟨_, rfl⟩
    rw [← hm0, ← hf0, hP4eq, hP5eq, ← c2FoldZ_eq]) hAll

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio
