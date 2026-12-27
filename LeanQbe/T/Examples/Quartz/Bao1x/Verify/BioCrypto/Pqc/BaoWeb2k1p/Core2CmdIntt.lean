/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2InttLayer
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 4. Single GS Block & Single GS Layer (`0x244` & `0x23c`) -/

private theorem c2_intt_one_block {rfM : RegFile 32} {stB : Fin 392 → BitVec 32}
    {csrs : CsrFile 32} {L blk : Nat} (hL : L < 6) (hblk : blk < 64 / 2 ^ L)
    (m2 : rfM.get .x2 = 0x09e0#32) (m3 : rfM.get .x3 = 3329#32)
    (m8 : rfM.get .x8 =
      BitVec.ofNat 32 (packSwar16 (inttBiasMult L * mlkemQ) (inttBiasMult L * mlkemQ)))
    (m9 : rfM.get .x9 = BitVec.ofNat 32 mlkemQInv32) (m26 : rfM.get .x26 = 0xFFFF#32)
    (m5 : rfM.get .x5 = BitVec.ofNat 32 (4 * 2 ^ L))
    (m6 : rfM.get .x6 = 0x09e0#32 + BitVec.ofNat 32 (4 * 264))
    (m4 : rfM.get .x4 = 0x0758#32 + BitVec.ofNat 32 (2 * (52 + (2 * (64 / 2 ^ L) - 1 - blk))))
    (m10 : rfM.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + blk * (2 * 2 ^ L)))) :
    let lenW := 2 ^ L
    let step := 64 / lenW
    let bias := BitVec.ofNat 32 (packSwar16 (inttBiasMult L * mlkemQ) (inttBiasMult L * mlkemQ))
    let zu := BitVec.ofNat 32 ((core2ZetaU16 (2 * step - 1 - blk) * mlkemQInv32) % 2 ^ 32)
    let stB' := swarInttBlockUpdate lenW blk bias zu stB
    ∃ rm6,
      C2Reach ⟨⟨rfM, mkCore2Mem stB, csrs⟩, Int64.ofNat 0x244⟩
        ⟨⟨rm6, mkCore2Mem stB', csrs⟩, Int64.ofNat (if blk + 1 = step then 0x294 else 0x244)⟩
        (c2InttStartIterLeak L blk) ∧
      rm6.get .x2 = 0x09e0#32 ∧ rm6.get .x3 = 3329#32 ∧ rm6.get .x8 = bias ∧
      rm6.get .x9 = BitVec.ofNat 32 mlkemQInv32 ∧ rm6.get .x26 = 0xFFFF#32 ∧
      rm6.get .x5 = BitVec.ofNat 32 (4 * lenW) ∧
      rm6.get .x6 = 0x09e0#32 + BitVec.ofNat 32 (4 * 264) ∧
      rm6.get .x4 = 0x0758#32 + BitVec.ofNat 32 (2 * (52 + (2 * step - 1 - (blk + 1)))) ∧
      rm6.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + (blk + 1) * (2 * lenW))) := by
  let lenW := 2 ^ L
  let step := 64 / lenW
  let bias := BitVec.ofNat 32 (packSwar16 (inttBiasMult L * mlkemQ) (inttBiasMult L * mlkemQ))
  obtain ⟨hSL1, hSL2, _, h2sLt, _, _, _, _, _, _, _, _⟩ := intt_layer_arith L hL
  let zk := 2 * step - 1 - blk
  have hzkLt : zk < 128 := by dsimp only [zk, step, lenW] at *; omega
  have hzIdx : 52 + zk < 180 := by omega
  have hZ16 : (c2RodataGet16 ⟨52 + zk, hzIdx⟩).zeroExtend 32 =
      BitVec.ofNat 32 (core2ZetaU16 zk) := by
    have h1 := c2RodataGet16_zeta ⟨zk, hzkLt⟩
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, h1, BitVec.toNat_ofNat]
  have b0 := c2_step_lhu_rodata (regs := rfM) (st := stB) (csrs := csrs) (h := ⟨52 + zk, hzIdx⟩)
    (by decide) (c2_fd 0x244 4 ⟨.LHU .x27 { base := .x4, offset := .int64 0 }⟩ (by decide))
    (by rw [m4]; simp [zk, step, lenW])
  rw [hZ16] at b0
  let rm1 := rfM.set .x27 (BitVec.ofNat 32 (core2ZetaU16 zk))
  let zu := BitVec.ofNat 32 ((core2ZetaU16 zk * mlkemQInv32) % 2 ^ 32)
  have hzuMul : BitVec.ofNat 32 (core2ZetaU16 zk) * BitVec.ofNat 32 mlkemQInv32 = zu := by
    rw [← BitVec.ofNat_mul]; dsimp only [zu]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod]
  have b1 := c2_step_alu3 (d := ⟨rm1, mkCore2Mem stB, csrs⟩) (rd := .x27) (v := zu) (by decide)
    (c2_fd 0x248 4 ⟨.MUL .x27 .x27 .x9⟩ (by decide))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x27, .x9, rfl, by
      rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide), m9,
        hzuMul]⟩)))))))))
  let rm2 := rm1.set .x27 zu
  let p11 := 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + blk * (2 * lenW) + lenW))
  have hAddP11 : (0x09e0#32 + BitVec.ofNat 32 (4 * (136 + blk * (2 * lenW)))) +
      BitVec.ofNat 32 (4 * lenW) = p11 := by
    dsimp only [p11]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have b2 := c2_step_alu3 (d := ⟨rm2, mkCore2Mem stB, csrs⟩) (rd := .x11) (v := p11) (by decide)
    (c2_fd 0x24c 4 ⟨.ADD .x11 .x10 .x5⟩ (by decide))
    (Or.inl ⟨.x10, .x5, rfl, by
      dsimp only [rm2, rm1]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), m10,
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), m5]
      exact hAddP11.symm⟩)
  let rm3 := rm2.set .x11 p11
  let n4 := 0x0758#32 + BitVec.ofNat 32 (2 * (52 + (2 * step - 1 - (blk + 1))))
  have hSub4 : (0x0758#32 + BitVec.ofNat 32 (2 * (52 + zk))) +
      (-2 : Int64).toBitVec.setWidth 32 = n4 := by
    have hge : 1 ≤ 2 * step - 1 - blk := by dsimp only [step, lenW]; omega
    have hm2 : (-2 : Int64).toBitVec.setWidth 32 = -(2#32) := by decide
    have h2eq : BitVec.ofNat 32 (2 * (52 + zk)) =
        BitVec.ofNat 32 (2 * (52 + (2 * step - 1 - (blk + 1)))) + 2#32 := by
      dsimp only [zk]
      rw [← BitVec.ofNat_add]
      congr 1
      omega
    rw [hm2, h2eq, BitVec.add_assoc, BitVec.add_assoc]
    simp [n4]
  have b3 := c2_step_imm (d := ⟨rm3, mkCore2Mem stB, csrs⟩) (rd := .x4) (v := n4) (by decide)
    (c2_fd 0x250 2 ⟨.ADDI .x4 .x4 (.int64 (-2))⟩ (by decide))
    (Or.inl ⟨.x4, -2, rfl, by
      dsimp only [rm3, rm2, rm1]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), m4]
      exact hSub4.symm⟩)
  let rm4 := rm3.set .x4 n4
  have b4 := c2_step_alu3 (d := ⟨rm4, mkCore2Mem stB, csrs⟩) (rd := .x7) (v := p11) (by decide)
    (c2_fd 0x252 2 ⟨.ADD .x7 .x0 .x11⟩ (by decide))
    (Or.inl ⟨.x0, .x11, rfl, by
      rw [RegFile.get_x0, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
        BitVec.zero_add]⟩)
  let rm5 := rm4.set .x7 p11
  have hBlkFit : blk * (2 * lenW) + 2 * lenW ≤ 128 := by
    have h1 : (blk + 1) * (2 * lenW) ≤ step * (2 * lenW) := Nat.mul_le_mul_right _ hblk
    rw [hSL1, Nat.add_mul, Nat.one_mul] at h1; exact h1
  have hRm5P : ∀ r : Reg, r ≠ .x4 → r ≠ .x7 → r ≠ .x11 → r ≠ .x27 → rm5.get r = rfM.get r := by
    intro r h4r h7r h11r h27r
    dsimp only [rm5, rm4, rm3, rm2, rm1]
    rw [RegFile.get_set_of_ne _ h7r.symm, RegFile.get_set_of_ne _ h4r.symm,
      RegFile.get_set_of_ne _ h11r.symm, RegFile.get_set_of_ne _ h27r.symm,
      RegFile.get_set_of_ne _ h27r.symm]
  obtain ⟨rfJ, hJReach, hJ11, hJPres⟩ := c2_intt_j_loop (regs := rm5) (st := stB) (csrs := csrs)
    (lenW := lenW) (blk := blk) (bias := bias) (zu := zu) hSL2 hBlkFit
    ((hRm5P .x3 (by decide) (by decide) (by decide) (by decide)).trans m3)
    ((hRm5P .x8 (by decide) (by decide) (by decide) (by decide)).trans m8)
    ((hRm5P .x26 (by decide) (by decide) (by decide) (by decide)).trans m26)
    (by
      dsimp only [rm5, rm4, rm3]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)])
    ((hRm5P .x10 (by decide) (by decide) (by decide) (by decide)).trans m10)
    (by
      dsimp only [rm5, rm4]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide)])
    (RegFile.get_set_same _ (by decide) _)
  let stB' := swarInttBlockUpdate lenW blk bias zu stB
  let n10M := 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + (blk + 1) * (2 * lenW)))
  have hn10Eq : 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + blk * (2 * lenW) + 2 * lenW)) = n10M := by
    dsimp only [n10M]; congr 2; rw [Nat.add_mul, Nat.one_mul]; omega
  have b5 := c2_step_imm (d := ⟨rfJ, mkCore2Mem stB', csrs⟩) (rd := .x10) (v := n10M) (by decide)
    (c2_fd 0x28c 4 ⟨.ADDI .x10 .x11 (.int64 0)⟩ (by decide))
    (Or.inl ⟨.x11, 0, rfl, by rw [hJ11, hn10Eq]; simp⟩)
  let rm6 := rfJ.set .x10 n10M
  have hRm6_6 : rm6.get .x6 = 0x09e0#32 + BitVec.ofNat 32 (4 * 264) := by
    rw [RegFile.get_set_of_ne _ (by decide),
      hJPres .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hRm5P .x6 (by decide) (by decide) (by decide) (by decide), m6]
  have hbneM : (rm6.get .x10 != rm6.get .x6) = decide (blk + 1 ≠ step) := by
    rw [RegFile.get_set_same _ (by decide), hRm6_6]; dsimp only [n10M]
    by_cases he : blk + 1 = step
    · rw [he, hSL1]; simp
    · have hlt : (blk + 1) * (2 * lenW) < 128 := by
        have hlt1 : blk + 1 < step := by dsimp only [step, lenW] at hblk he ⊢; omega
        calc (blk + 1) * (2 * lenW) < step * (2 * lenW) :=
                Nat.mul_lt_mul_of_pos_right hlt1 (by dsimp only [lenW]; omega)
          _ = 128 := hSL1
      have hne : 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + (blk + 1) * (2 * lenW))) ≠
          0x09e0#32 + BitVec.ofNat 32 (4 * 264) := by
        intro h; have h1 := congrArg BitVec.toNat h
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
      simp only [hne, he, bne_iff_ne, ne_eq, not_false_eq_true, decide_true]
  have b6 := c2_step_branch (d := ⟨rm6, mkCore2Mem stB', csrs⟩) (tgt := 0x244)
    (taken := decide (blk + 1 ≠ step)) (by decide) (by decide) (by decide)
    (c2_fd 0x290 4 ⟨.BNE .x10 .x6 (.int64 (-76))⟩ (by decide))
    (Or.inr (Or.inl ⟨.x10, .x6, rfl, hbneM⟩)) (by decide)
  have hPcIf : (if decide (blk + 1 ≠ step) = true then 0x244 else 0x290 + 4) =
      if blk + 1 = step then 0x294 else 0x244 := by by_cases h : blk + 1 = step <;> simp [h]
  rw [hPcIf] at b6
  have hKeep : ∀ r : Reg, r ≠ .x4 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
      r ≠ .x14 → r ≠ .x15 → r ≠ .x27 → rm6.get r = rfM.get r := by
    intro r h4r h7r h10r h11r h12r h13r h14r h15r h27r
    rw [RegFile.get_set_of_ne _ h10r.symm, hJPres r h10r h11r h12r h13r h14r h15r,
      hRm5P r h4r h7r h11r h27r]
  refine ⟨rm6, ?_,
    (hKeep .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans m2,
    (hKeep .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans m3,
    (hKeep .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans m8,
    (hKeep .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans m9,
    (hKeep .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans m26,
    (hKeep .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans m5,
    hRm6_6,
    by
      rw [RegFile.get_set_of_ne _ (by decide),
        hJPres .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      dsimp only [rm5]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)],
    RegFile.get_set_same _ (by decide) _⟩
  have hAll := ((((((b0.trans b1).trans b2).trans b3).trans b4).trans hJReach).trans b5).trans b6
  have hCast : ∀ {s1 s2 l1 l2}, C2Reach s1 s2 l1 → l1 = l2 → C2Reach s1 s2 l2 := fun h e => e ▸ h
  exact hCast hAll (by
    simp only [c2InttStartIterLeak, zk, step, lenW, List.append_assoc, List.cons_append,
      List.nil_append])

private theorem c2_intt_one_layer {rf : RegFile 32} {stL : Fin 392 → BitVec 32}
    {csrs : CsrFile 32} {L : Nat} (hL : L < 6)
    (h2 : rf.get .x2 = 0x09e0#32) (h3 : rf.get .x3 = 3329#32)
    (h8 : rf.get .x8 =
      BitVec.ofNat 32 (packSwar16 (inttBiasMult L * mlkemQ) (inttBiasMult L * mlkemQ)))
    (h9 : rf.get .x9 = BitVec.ofNat 32 mlkemQInv32) (h26 : rf.get .x26 = 0xFFFF#32)
    (h5 : rf.get .x5 = BitVec.ofNat 32 (4 * 2 ^ L))
    (h4 : rf.get .x4 = 0x0758#32 + BitVec.ofNat 32 (2 * (52 + (2 * (64 / 2 ^ L) - 1))))
    (hst4 : stL ⟨4, by decide⟩ = 0x0758#32) :
    ∃ rf',
      C2Reach ⟨⟨rf, mkCore2Mem stL, csrs⟩, Int64.ofNat 0x23c⟩
        ⟨⟨rf', mkCore2Mem (swarInttLayerUpdate L stL), csrs⟩,
          Int64.ofNat (if L + 1 = 6 then 0x2f8 else 0x23c)⟩
        (c2InttLayerLeak L) ∧
      rf'.get .x2 = 0x09e0#32 ∧ rf'.get .x3 = 3329#32 ∧
      rf'.get .x8 = BitVec.ofNat 32
        (packSwar16 (inttBiasMult (L + 1) * mlkemQ) (inttBiasMult (L + 1) * mlkemQ)) ∧
      rf'.get .x9 = BitVec.ofNat 32 mlkemQInv32 ∧ rf'.get .x26 = 0xFFFF#32 ∧
      rf'.get .x5 = BitVec.ofNat 32 (4 * 2 ^ (L + 1)) ∧
      rf'.get .x4 = 0x0758#32 + BitVec.ofNat 32 (2 * (52 + (2 * (64 / 2 ^ (L + 1)) - 1))) := by
  let lenW := 2 ^ L
  let step := 64 / lenW
  let bias := BitVec.ofNat 32 (packSwar16 (inttBiasMult L * mlkemQ) (inttBiasMult L * mlkemQ))
  obtain ⟨hSL1, _, hstepPos, _, hBShl, hBne32, hPc32, h5Shl, hBge, hPcEnd, hBNext, h4Next⟩ :=
    intt_layer_arith L hL
  have l0 := c2_step_imm (d := ⟨rf, mkCore2Mem stL, csrs⟩) (rd := .x10)
    (v := 0x09e0#32 + BitVec.ofNat 32 (4 * 136)) (by decide)
    (c2_fd 0x23c 4 ⟨.ADDI .x10 .x2 (.int64 544)⟩ (by decide))
    (Or.inl ⟨.x2, 544, rfl, by rw [h2]; decide⟩)
  let rf1 := rf.set .x10 (0x09e0#32 + BitVec.ofNat 32 (4 * 136))
  have l1 := c2_step_imm (d := ⟨rf1, mkCore2Mem stL, csrs⟩) (rd := .x6)
    (v := 0x09e0#32 + BitVec.ofNat 32 (4 * 264)) (by decide)
    (c2_fd 0x240 4 ⟨.ADDI .x6 .x10 (.int64 512)⟩ (by decide))
    (Or.inl ⟨.x10, 512, rfl, by rw [RegFile.get_set_same _ (by decide)]; decide⟩)
  let rf2 := rf1.set .x6 (0x09e0#32 + BitVec.ofNat 32 (4 * 264))
  let blkSt : Nat → Fin 392 → BitVec 32 := fun m =>
    (List.range m).foldl (fun acc blk =>
      swarInttBlockUpdate lenW blk bias
        (BitVec.ofNat 32 ((core2ZetaU16 (2 * step - 1 - blk) * mlkemQInv32) % 2 ^ 32)) acc) stL
  let InvM : Nat → MachineState 32 → Prop := fun blk sM =>
    ∃ rfM, sM = ⟨⟨rfM, mkCore2Mem (blkSt blk), csrs⟩,
        Int64.ofNat (if blk = step then 0x294 else 0x244)⟩ ∧
      rfM.get .x2 = 0x09e0#32 ∧ rfM.get .x3 = 3329#32 ∧ rfM.get .x8 = bias ∧
      rfM.get .x9 = BitVec.ofNat 32 mlkemQInv32 ∧ rfM.get .x26 = 0xFFFF#32 ∧
      rfM.get .x5 = BitVec.ofNat 32 (4 * lenW) ∧
      rfM.get .x6 = 0x09e0#32 + BitVec.ofNat 32 (4 * 264) ∧
      rfM.get .x4 = 0x0758#32 + BitVec.ofNat 32 (2 * (52 + (2 * step - 1 - blk))) ∧
      rfM.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + blk * (2 * lenW)))
  have hInitM : InvM 0 ⟨⟨rf2, mkCore2Mem (blkSt 0), csrs⟩, Int64.ofNat 0x244⟩ :=
    ⟨rf2, by simp [show (0 : Nat) ≠ step by dsimp only [step, lenW]; omega, blkSt],
      by dsimp only [rf2, rf1]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), h2],
      by dsimp only [rf2, rf1]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), h3],
      by dsimp only [rf2, rf1]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), h8],
      by dsimp only [rf2, rf1]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), h9],
      by dsimp only [rf2, rf1]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), h26],
      by dsimp only [rf2, rf1]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), h5],
      RegFile.get_set_same _ (by decide) _,
      by dsimp only [rf2, rf1]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), h4]; simp [step, lenW],
      by dsimp only [rf2, rf1]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_same _ (by decide)]; simp⟩
  obtain ⟨sM, hInvM, hLoopM⟩ := c2Reach_loop (n := step) (Inv := InvM)
    (Δf := c2InttStartIterLeak L) hInitM fun blk hblk sM hsM => by
      rcases hsM with ⟨rfM, rfl, m2, m3, m8, m9, m26, m5, m6, m4, m10⟩
      simp only [show blk ≠ step by omega, ↓reduceIte]
      obtain ⟨rm6, hR, r2, r3, r8, r9, r26, r5, r6, r4, r10⟩ :=
        c2_intt_one_block hL hblk m2 m3 m8 m9 m26 m5 m6 m4 m10 (stB := blkSt blk) (csrs := csrs)
      have hStep : swarInttBlockUpdate lenW blk bias
          (BitVec.ofNat 32 ((core2ZetaU16 (2 * step - 1 - blk) * mlkemQInv32) % 2 ^ 32))
          (blkSt blk) = blkSt (blk + 1) := by
        dsimp only [blkSt]; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hStep] at hR
      exact ⟨_, ⟨rm6, rfl, r2, r3, r8, r9, r26, r5, r6, r4, r10⟩, hR⟩
  rcases hInvM with ⟨rfM, rfl, m2, m3, m8, m9, m26, m5, _, m4, _⟩
  simp only [↓reduceIte] at hLoopM
  let stRaw := blkSt step
  have hstRaw4 : stRaw ⟨4, by decide⟩ = 0x0758#32 := by
    have hAux : ∀ m ≤ step, blkSt m ⟨4, by decide⟩ = stL ⟨4, by decide⟩ := by
      intro m hm; induction m with
      | zero => rfl
      | succ r ihr =>
        dsimp only [blkSt]
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        unfold swarInttBlockUpdate
        rw [dite_eq_right (by dsimp only; omega), dite_eq_right (by dsimp only; omega)]
        exact ihr (by omega)
    exact (hAux step (Nat.le_refl _)).trans hst4
  let bias2 := BitVec.ofNat 32
    (packSwar16 (2 * inttBiasMult L * mlkemQ) (2 * inttBiasMult L * mlkemQ))
  have e0 := c2_step_imm (d := ⟨rfM, mkCore2Mem stRaw, csrs⟩) (rd := .x8) (v := bias2) (by decide)
    (c2_fd 0x294 4 ⟨.SLLI .x8 .x8 1⟩ (by decide))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x8, 1, rfl, by decide, by
      rw [m8]; exact hBShl.symm⟩))))))
  let re1 := rfM.set .x8 bias2
  have e1 := c2_step_imm (d := ⟨re1, mkCore2Mem stRaw, csrs⟩) (rd := .x12) (v := 32#32) (by decide)
    (c2_fd 0x298 4 ⟨.ADDI .x12 .x0 (.int64 32)⟩ (by decide))
    (Or.inl ⟨.x0, 32, rfl, by rw [RegFile.get_x0]; decide⟩)
  let re2 := re1.set .x12 32#32
  have hbne32 : (re2.get .x5 != re2.get .x12) = decide (L ≠ 3) := by
    dsimp only [re2, re1]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_same _ (by decide), m5]
    exact hBne32
  have e2 := c2_step_branch (d := ⟨re2, mkCore2Mem stRaw, csrs⟩) (tgt := 0x2ec)
    (taken := decide (L ≠ 3)) (by decide) (by decide) (by decide)
    (c2_fd 0x29c 4 ⟨.BNE .x5 .x12 (.int64 80)⟩ (by decide))
    (Or.inr (Or.inl ⟨.x5, .x12, rfl, hbne32⟩)) (by decide)
  rw [hPc32] at e2
  -- Mid-reduction branch (`L = 3`: execute `.Lintt_mid8`; `L ≠ 3`: skip directly to `0x2ec`)
  have hMidBranch : ∃ rMid,
      C2Reach ⟨⟨re2, mkCore2Mem stRaw, csrs⟩, Int64.ofNat (if L = 3 then 0x2a0 else 0x2ec)⟩
        ⟨⟨rMid, mkCore2Mem (swarInttLayerUpdate L stL), csrs⟩, Int64.ofNat 0x2ec⟩
        (if L = 3 then c2InttMid8Leak else []) ∧
      rMid.get .x2 = 0x09e0#32 ∧ rMid.get .x3 = 3329#32 ∧
      rMid.get .x8 = BitVec.ofNat 32
        (packSwar16 (inttBiasMult (L + 1) * mlkemQ) (inttBiasMult (L + 1) * mlkemQ)) ∧
      rMid.get .x9 = BitVec.ofNat 32 mlkemQInv32 ∧ rMid.get .x26 = 0xFFFF#32 ∧
      rMid.get .x5 = BitVec.ofNat 32 (4 * lenW) ∧
      rMid.get .x4 = 0x0758#32 + BitVec.ofNat 32 (2 * (52 + (2 * (64 / 2 ^ (L + 1)) - 1))) := by
    have hre2P : ∀ r : Reg, r ≠ .x8 → r ≠ .x12 → re2.get r = rfM.get r := fun r h8r h12r => by
      dsimp only [re2, re1]; rw [RegFile.get_set_of_ne _ h12r.symm,
        RegFile.get_set_of_ne _ h8r.symm]
    by_cases h3L : L = 3
    · simp only [h3L, ↓reduceIte]
      have hUpd3 : swarInttLayerUpdate 3 stL = swarInttMid8Stack stRaw := by
        dsimp only [swarInttLayerUpdate, stRaw, blkSt, lenW, step, bias]; simp [h3L]
      rw [hUpd3]
      obtain ⟨rMid, hMidR, hMid8, hMidP⟩ := c2_intt_mid8_spec (regs := re2) (st := stRaw)
        (csrs := csrs)
        ((hre2P .x2 (by decide) (by decide)).trans m2)
        ((hre2P .x3 (by decide) (by decide)).trans m3)
        ((hre2P .x26 (by decide) (by decide)).trans m26)
        hstRaw4
      refine ⟨rMid, hMidR,
        (hMidP .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans ((hre2P .x2 (by decide) (by decide)).trans m2),
        (hMidP .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans ((hre2P .x3 (by decide) (by decide)).trans m3),
        hMid8,
        (hMidP .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans ((hre2P .x9 (by decide) (by decide)).trans m9),
        (hMidP .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans ((hre2P .x26 (by decide) (by decide)).trans m26),
        (hMidP .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans ((hre2P .x5 (by decide) (by decide)).trans m5),
        by
          rw [hMidP .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide), hre2P .x4 (by decide) (by decide), m4]
          subst h3L; simp [step, lenW]⟩
    · simp only [h3L, ↓reduceIte]
      have hUpdN : swarInttLayerUpdate L stL = stRaw := by
        dsimp only [swarInttLayerUpdate, stRaw, blkSt, lenW, step, bias]; simp [h3L]
      rw [hUpdN]
      refine ⟨re2, C2Reach.refl _,
        (hre2P .x2 (by decide) (by decide)).trans m2,
        (hre2P .x3 (by decide) (by decide)).trans m3,
        by dsimp only [re2, re1]; rw [RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_same _ (by decide)]; dsimp only [bias2]; rw [hBNext h3L],
        (hre2P .x9 (by decide) (by decide)).trans m9,
        (hre2P .x26 (by decide) (by decide)).trans m26,
        (hre2P .x5 (by decide) (by decide)).trans m5,
        by rw [hre2P .x4 (by decide) (by decide), m4, h4Next]⟩
  obtain ⟨rMid, hMidR, hm2, hm3, hm8, hm9, hm26, hm5, hm4⟩ := hMidBranch
  have t0 := c2_step_imm (d := ⟨rMid, mkCore2Mem (swarInttLayerUpdate L stL), csrs⟩) (rd := .x5)
    (v := BitVec.ofNat 32 (4 * 2 ^ (L + 1))) (by decide)
    (c2_fd 0x2ec 4 ⟨.SLLI .x5 .x5 1⟩ (by decide))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x5, 1, rfl, by decide, by
      rw [hm5]; exact h5Shl.symm⟩))))))
  let rt1 := rMid.set .x5 (BitVec.ofNat 32 (4 * 2 ^ (L + 1)))
  have t1 := c2_step_imm (d := ⟨rt1, mkCore2Mem (swarInttLayerUpdate L stL), csrs⟩) (rd := .x12)
    (v := 128#32) (by decide) (c2_fd 0x2f0 4 ⟨.ADDI .x12 .x0 (.int64 128)⟩ (by decide))
    (Or.inl ⟨.x0, 128, rfl, by rw [RegFile.get_x0]; decide⟩)
  let rt2 := rt1.set .x12 128#32
  have hbge : (!(rt2.get .x12).slt (rt2.get .x5)) = decide (L + 1 < 6) := by
    dsimp only [rt2, rt1]
    rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_same _ (by decide)]
    exact hBge
  have t2 := c2_step_branch (d := ⟨rt2, mkCore2Mem (swarInttLayerUpdate L stL), csrs⟩)
    (tgt := 0x23c) (taken := decide (L + 1 < 6)) (by decide) (by decide) (by decide)
    (c2_fd 0x2f4 4 ⟨.BGE .x12 .x5 (.int64 (-184))⟩ (by decide))
    (Or.inr (Or.inr (Or.inr ⟨.x12, .x5, rfl, hbge⟩))) (by decide)
  rw [hPcEnd] at t2
  refine ⟨rt2, ?_,
    by dsimp only [rt2, rt1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hm2],
    by dsimp only [rt2, rt1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hm3],
    by dsimp only [rt2, rt1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hm8],
    by dsimp only [rt2, rt1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hm9],
    by dsimp only [rt2, rt1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hm26],
    by dsimp only [rt2, rt1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide)],
    by dsimp only [rt2, rt1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hm4]⟩
  have hAll := (((((((l0.trans l1).trans hLoopM).trans e0).trans e1).trans e2).trans hMidR).trans
    t0).trans (t1.trans t2)
  have hCast : ∀ {s1 s2 l1 l2}, C2Reach s1 s2 l1 → l1 = l2 → C2Reach s1 s2 l2 := fun h e => e ▸ h
  exact hCast hAll (by
    simp only [c2InttLayerLeak, step, lenW, List.append_assoc, List.cons_append, List.nil_append])

/-! ## 6. Full `.Lcmd_intt` (`0x224 → 0x070`) `C2Reach` + Exact `invNtt` Spec -/

/-- **Full `.Lcmd_intt` (`0x224 → 0x070`) `C2Reach` + Functional Correctness + CT Spec:**
Given canonical `< 3329` coefficients in `POLY0` (`st[136..263]`), `.Lcmd_intt` executes with
exact secret-independent leakage `c2CmdInttLeak` (`C2LeakSafe`), preserves `x2 = 0x09e0`,
`x3 = 3329`, and every stack slot outside `POLY0` (including `POLY1` and all header slots),
produces canonical `< 3329` output in `POLY0`, and satisfies exact equality
`c2Poly (swarCmdInttStack st) false = polyScaleMod 1976 (invNtt (c2Poly st false))`! -/
theorem c2_cmd_intt_spec {regs : RegFile 32} {st : Fin 392 → BitVec 32} {csrs : CsrFile 32}
    (hx2 : regs.get .x2 = 0x09e0#32) (hx3 : regs.get .x3 = 3329#32)
    (hst4 : st ⟨4, by decide⟩ = 0x0758#32)
    (hIn : ∀ (i : Nat) (hi : i < 128),
      swarLo16 (st ⟨136 + i, by omega⟩).toNat < mlkemQ ∧
      swarHi16 (st ⟨136 + i, by omega⟩).toNat < mlkemQ) :
    let st' := swarCmdInttStack st
    ∃ regs',
      C2Reach ⟨⟨regs, mkCore2Mem st, csrs⟩, Int64.ofNat 0x224⟩
        ⟨⟨regs', mkCore2Mem st', csrs⟩, Int64.ofNat 0x070⟩ c2CmdInttLeak ∧
      regs'.get .x2 = 0x09e0#32 ∧ regs'.get .x3 = 3329#32 ∧
      (∀ i : Fin 392, ¬ (136 ≤ i.val ∧ i.val < 264) → st' i = st i) ∧
      (∀ (i : Nat) (hi : i < 128),
        swarLo16 (st' ⟨136 + i, by omega⟩).toNat < mlkemQ ∧
        swarHi16 (st' ⟨136 + i, by omega⟩).toNat < mlkemQ) ∧
      c2Poly st' false = polyScaleMod 1976 (invNtt (c2Poly st false)) := by
  -- Prologue `0x224..0x23a` → `0x23c`
  have p0 := c2_step_lw_stack (regs := regs) (st := st) (csrs := csrs) (idx := ⟨4, by decide⟩)
    (by decide) (c2_fd 0x224 4 ⟨.LW .x11 { base := .x2, offset := .int64 16 }⟩ (by decide))
    (by rw [hx2]; decide)
  rw [hst4] at p0
  let r1 := regs.set .x11 0x0758#32
  have hro0 : core2RodataWords.getD 0 0#32 = BitVec.ofNat 32 mlkemQInv32 := by decide
  have p1 := c2_step_lw_rodata (regs := r1) (st := st) (csrs := csrs) (idx := ⟨0, by decide⟩)
    (by decide) (c2_fd 0x228 2 ⟨.LW .x9 { base := .x11, offset := .int64 0 }⟩ (by decide))
    (by rw [RegFile.get_set_same _ (by decide)]; decide)
  rw [hro0] at p1
  let r2 := r1.set .x9 (BitVec.ofNat 32 mlkemQInv32)
  have p2 := c2_step_imm (d := ⟨r2, mkCore2Mem st, csrs⟩) (rd := .x5) (v := 4#32) (by decide)
    (c2_fd 0x22a 2 ⟨.ADDI .x5 .x0 (.int64 4)⟩ (by decide))
    (Or.inl ⟨.x0, 4, rfl, by rw [RegFile.get_x0]; decide⟩)
  let r3 := r2.set .x5 4#32
  have p3 := c2_step_imm (d := ⟨r3, mkCore2Mem st, csrs⟩) (rd := .x26) (v := 0x10000#32) (by decide)
    (c2_fd 0x22c 2 ⟨.LUI .x26 (.int64 16)⟩ (by decide)) (Or.inr (Or.inl ⟨16, rfl, by decide⟩))
  let r4 := r3.set .x26 0x10000#32
  have p4 := c2_step_imm (d := ⟨r4, mkCore2Mem st, csrs⟩) (rd := .x26) (v := 0xFFFF#32) (by decide)
    (c2_fd 0x22e 2 ⟨.ADDI .x26 .x26 (.int64 (-1))⟩ (by decide))
    (Or.inl ⟨.x26, -1, rfl, by rw [RegFile.get_set_same _ (by decide)]; decide⟩)
  let r5 := r4.set .x26 0xFFFF#32
  have p5 := c2_step_imm (d := ⟨r5, mkCore2Mem st, csrs⟩) (rd := .x4)
    (v := 0x0758#32 + BitVec.ofNat 32 (2 * (52 + 127))) (by decide)
    (c2_fd 0x230 4 ⟨.ADDI .x4 .x11 (.int64 358)⟩ (by decide))
    (Or.inl ⟨.x11, 358, rfl, by
      dsimp only [r5, r4, r3, r2]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide)]
      decide⟩)
  let r6 := r5.set .x4 (0x0758#32 + BitVec.ofNat 32 (2 * (52 + 127)))
  have hr6_3 : r6.get .x3 = 3329#32 := by
    dsimp only [r6, r5, r4, r3, r2, r1]
    repeat rw [RegFile.get_set_of_ne _ (by decide)]
    exact hx3
  have p6 := c2_step_imm (d := ⟨r6, mkCore2Mem st, csrs⟩) (rd := .x8) (v := 3329#32 <<< 16)
    (by decide) (c2_fd 0x234 4 ⟨.SLLI .x8 .x3 16⟩ (by decide))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x3, 16, rfl, by decide, by rw [hr6_3]⟩))))))
  let r7 := r6.set .x8 (3329#32 <<< 16)
  have hBias0 : (3329#32 <<< 16) ||| 3329#32 =
      BitVec.ofNat 32 (packSwar16 (inttBiasMult 0 * mlkemQ) (inttBiasMult 0 * mlkemQ)) := by
    decide
  have p7 := c2_step_alu3 (d := ⟨r7, mkCore2Mem st, csrs⟩) (rd := .x8)
    (v := BitVec.ofNat 32 (packSwar16 (inttBiasMult 0 * mlkemQ) (inttBiasMult 0 * mlkemQ)))
    (by decide) (c2_fd 0x238 4 ⟨.OR .x8 .x8 .x3⟩ (by decide))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x8, .x3, rfl, by
      rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide), hr6_3,
        hBias0]⟩)))))
  let r8 := r7.set .x8
    (BitVec.ofNat 32 (packSwar16 (inttBiasMult 0 * mlkemQ) (inttBiasMult 0 * mlkemQ)))
  -- Outer 6-layer loop `L = 0..5`
  let layerSt : Nat → Fin 392 → BitVec 32 := fun L =>
    (List.range L).foldl (fun acc l => swarInttLayerUpdate l acc) st
  have hLayerOut : ∀ L ≤ 6, ∀ i : Fin 392, ¬ (136 ≤ i.val ∧ i.val < 264) → layerSt L i = st i := by
    intro L hL; induction L with
    | zero => intro _ _; rfl
    | succ l ih =>
      intro i hi
      dsimp only [layerSt]
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [swarInttLayerUpdate_out l (by omega) _ i hi]
      exact ih (by omega) i hi
  let InvL : Nat → MachineState 32 → Prop := fun L s =>
    ∃ rf, s = ⟨⟨rf, mkCore2Mem (layerSt L), csrs⟩,
        Int64.ofNat (if L = 6 then 0x2f8 else 0x23c)⟩ ∧
      rf.get .x2 = 0x09e0#32 ∧ rf.get .x3 = 3329#32 ∧
      rf.get .x8 = BitVec.ofNat 32
        (packSwar16 (inttBiasMult L * mlkemQ) (inttBiasMult L * mlkemQ)) ∧
      rf.get .x9 = BitVec.ofNat 32 mlkemQInv32 ∧ rf.get .x26 = 0xFFFF#32 ∧
      rf.get .x5 = BitVec.ofNat 32 (4 * 2 ^ L) ∧
      rf.get .x4 = 0x0758#32 + BitVec.ofNat 32 (2 * (52 + (2 * (64 / 2 ^ L) - 1)))
  have hInitL : InvL 0 ⟨⟨r8, mkCore2Mem (layerSt 0), csrs⟩, Int64.ofNat 0x23c⟩ :=
    ⟨r8, rfl,
      by dsimp only [r8, r7, r6, r5, r4, r3, r2, r1]
         repeat rw [RegFile.get_set_of_ne _ (by decide)]
         exact hx2,
      by dsimp only [r8, r7]; repeat rw [RegFile.get_set_of_ne _ (by decide)]
         exact hr6_3,
      RegFile.get_set_same _ (by decide) _,
      by dsimp only [r8, r7, r6, r5, r4, r3]; repeat rw [RegFile.get_set_of_ne _ (by decide)]
         exact RegFile.get_set_same _ (by decide) _,
      by dsimp only [r8, r7, r6]; repeat rw [RegFile.get_set_of_ne _ (by decide)]
         exact RegFile.get_set_same _ (by decide) _,
      by dsimp only [r8, r7, r6, r5, r4]; repeat rw [RegFile.get_set_of_ne _ (by decide)]
         exact RegFile.get_set_same _ (by decide) _,
      by dsimp only [r8, r7]; repeat rw [RegFile.get_set_of_ne _ (by decide)]
         exact RegFile.get_set_same _ (by decide) _⟩
  obtain ⟨sL, hInvL, hLoopL⟩ := c2Reach_loop (n := 6) (Inv := InvL) (Δf := c2InttLayerLeak)
    hInitL fun L hL s hs => by
      rcases hs with ⟨rf, rfl, l2, l3, l8, l9, l26, l5, l4⟩
      simp only [show L ≠ 6 by omega, ↓reduceIte]
      have hst4L : layerSt L ⟨4, by decide⟩ = 0x0758#32 :=
        (hLayerOut L (by omega) ⟨4, by decide⟩ (by dsimp only; omega)).trans hst4
      obtain ⟨rf', hR, n2, n3, n8, n9, n26, n5, n4⟩ :=
        c2_intt_one_layer hL l2 l3 l8 l9 l26 l5 l4 hst4L (csrs := csrs)
      have hEq : swarInttLayerUpdate L (layerSt L) = layerSt (L + 1) := by
        dsimp only [layerSt]; rw [List.range_succ, List.foldl_append, List.foldl_cons,
          List.foldl_nil]
      rw [hEq] at hR
      exact ⟨_, ⟨rf', rfl, n2, n3, n8, n9, n26, n5, n4⟩, hR⟩
  rcases hInvL with ⟨rfL, rfl, hL2, hL3, _, _, hL26, _, _⟩
  simp only [↓reduceIte] at hLoopL
  -- Algebraic induction across the 6 layers
  have hAlg : ∀ L ≤ 6,
      (∀ (i : Nat) (hi : i < 128),
        swarLo16 (layerSt L ⟨136 + i, by omega⟩).toNat ≤ inttWordBound L i ∧
        swarHi16 (layerSt L ⟨136 + i, by omega⟩).toNat ≤ inttWordBound L i) ∧
      PolyModEq (c2Poly (layerSt L) false) (invNttPrefix L (c2Poly st false)) := by
    intro L hL; induction L with
    | zero =>
      refine ⟨fun i hi => by
        have h := hIn i hi; have hq : mlkemQ = 3329 := rfl
        change swarLo16 (st ⟨136 + i, by omega⟩).toNat ≤ 3328 ∧
          swarHi16 (st ⟨136 + i, by omega⟩).toNat ≤ 3328
        exact ⟨by omega, by omega⟩,
        fun idx hidx => by
          dsimp only [invNttPrefix, layerSt]
          simp only [List.range_zero, List.foldl_nil, List.getD_eq_getElem?_getD, List.getElem?_map]
          cases (c2Poly st false)[idx]? <;> simp⟩
    | succ l ih =>
      obtain ⟨hBndL, hModL⟩ := ih (by omega)
      have hEq : layerSt (l + 1) = swarInttLayerUpdate l (layerSt l) := by
        dsimp only [layerSt]; rw [List.range_succ, List.foldl_append, List.foldl_cons,
          List.foldl_nil]
      have hSnd := swarInttLayerUpdate_sound l (by omega) (layerSt l) hBndL
      have hCongr : invNttLayer (c2Poly (layerSt l) false) (64 / 2 ^ l) (2 ^ (l + 1)) =
          invNttLayer (invNttPrefix l (c2Poly st false)) (64 / 2 ^ l) (2 ^ (l + 1)) :=
        invNttLayer_congr_mod (64 / 2 ^ l) (2 ^ (l + 1)) hModL
          ((show ∀ k : Fin 6, 0 < 2 ^ (k.val + 1) by decide) ⟨l, by omega⟩)
          ((show ∀ k : Fin 6, 64 / 2 ^ k.val * (2 * 2 ^ (k.val + 1)) =
            mlkemN by decide) ⟨l, by omega⟩)
      rw [hEq]
      refine ⟨hSnd.1, fun idx hidx => ?_⟩
      rw [hSnd.2 idx hidx, hCongr]; rfl
  obtain ⟨hBnd6, hMod6⟩ := hAlg 6 (Nat.le_refl _)
  have hst4_6 : layerSt 6 ⟨4, by decide⟩ = 0x0758#32 :=
    (hLayerOut 6 (Nat.le_refl _) ⟨4, by decide⟩ (by dsimp only; omega)).trans hst4
  -- Chain `.Lintt_p3` (`0x2f8 → 0x070`)
  obtain ⟨rfF, hP3R, hF2, hF3, hP3Out, hP3Canon, hP3Poly⟩ :=
    c2_intt_p3_spec (regs := rfL) (st := layerSt 6) (csrs := csrs)
      hL2 hL3 hL26 hst4_6 (fun i hi => by
        have h := hBnd6 i hi; dsimp only [inttWordBound] at h; exact h)
  have hStEq : swarCmdInttStack st = swarInttP3Stack (layerSt 6) := rfl
  refine ⟨rfF, ?_, hF2, hF3,
    fun i hi => by rw [hStEq, hP3Out i hi, hLayerOut 6 (Nat.le_refl _) i hi],
    by rw [hStEq]; exact hP3Canon, ?_⟩
  · have hAll := (((((((((p0.trans p1).trans p2).trans p3).trans p4).trans p5).trans p6).trans
      p7).trans hLoopL).trans hP3R)
    have hCast : ∀ {s1 s2 l1 l2}, C2Reach s1 s2 l1 → l1 = l2 → C2Reach s1 s2 l2 := fun h e => e ▸ h
    rw [hStEq]
    exact hCast hAll (by
      simp only [c2CmdInttLeak, List.cons_append, List.nil_append,
        show (0x09e0#32 + BitVec.ofNat 32 (4 * (⟨4,
          by decide⟩ : Fin 392).val)) = 0x09f0#32 by decide,
        show (0x0758#32 + BitVec.ofNat 32 (4 * (⟨0,
          by decide⟩ : Fin 90).val)) = 0x0758#32 by decide])
  · rw [hStEq, hP3Poly]
    have hCongr7 : invNttLayer (c2Poly (layerSt 6) false) 1 128 =
        invNttLayer (invNttPrefix 6 (c2Poly st false)) 1 128 :=
      invNttLayer_congr_mod 1 128 hMod6 (by decide) (by decide)
    rw [hCongr7, invNtt_eq_prefix7]
    change polyScaleMod 1888 (invNttPrefix 7 (c2Poly st false)) =
      polyScaleMod 1976 ((invNttPrefix 7 (c2Poly st false)).map (fun c =>
        (c * mlkemInv128) % mlkemQ))
    unfold polyScaleMod
    rw [List.map_map]
    apply List.map_congr_left
    intro x _
    dsimp only [Function.comp_def]
    rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod x, Nat.mul_mod x]
    have hconst : (mlkemInv128 * 1976) % mlkemQ = 1888 % mlkemQ := by decide
    rw [hconst]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
