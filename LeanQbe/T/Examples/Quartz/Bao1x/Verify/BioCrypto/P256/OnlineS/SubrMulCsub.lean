/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS.StepKit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS.Math
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# `CtReach` Subroutine Specs: `p1_4x`, `p2_4x`, `mul_8x8_mac`, `csub_N_9` (`OnlineS.SubrMulCsub`)

Proves exact `Kraken.RISCV.CT.byteStepCT` (`CtProfile.bao1x`) functional correctness and
secret-independent leakage traces for the first 4 subroutines of `p256_1core_online_s`:
1. `p1_4x` (`0x0008..0x0204`): 4-limb sliding-window multiply-add (`w + a[0..3] * b[0..3]`).
2. `p2_4x` (`0x0204..0x0440`): 4-limb sliding-window multiply-accumulate
   (`w + t[0..3] + a[0..3] * b[0..3]`).
3. `mul_8x8_mac` (`0x0440..0x04e0`): 8×8 multiply / multiply-accumulate (`T = mode*z + a*b`).
4. `csub_N_9` (`0x04e0..0x0644`): straight-line constant-time 9-limb conditional subtraction of
   `n256` (`csubN`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Reusable `WordSpec` Builders & Stack-Address Arithmetic Helpers -/

noncomputable def wmac0WordSpecs (ai wDst cOut : Reg) : List WordSpec :=
  [ .w32 ⟨.MUL .x13 ai .x27⟩
  , .w32 ⟨.MULHU .x14 ai .x27⟩
  , .w32 ⟨.ADD wDst wDst .x13⟩
  , .w32 ⟨.SLTU .x15 wDst .x13⟩
  , .w32 ⟨.ADD cOut .x14 .x15⟩ ]

noncomputable def wmacWordSpecs (ai wDst cIn cOut : Reg) : List WordSpec :=
  [ .w32 ⟨.MUL .x13 ai .x27⟩
  , .w32 ⟨.MULHU .x14 ai .x27⟩
  , .w32 ⟨.ADD wDst wDst .x13⟩
  , .w32 ⟨.SLTU .x15 wDst .x13⟩
  , .w32 ⟨.ADD wDst wDst cIn⟩
  , .w32 ⟨.SLTU .x13 wDst cIn⟩
  , .w32 ⟨.ADD cOut .x14 .x15⟩
  , .w32 ⟨.ADD cOut cOut .x13⟩ ]

noncomputable def p1StepWordSpecs (j : Nat) (w0 w1 w2 w3 : Reg) : List WordSpec :=
  [ .w32 ⟨.LW .x27 { base := .x12, offset := .int64 (Int64.ofNat (4 * j)) }⟩ ] ++
  wmac0WordSpecs .x8 w0 .x11 ++
  [ .w32 ⟨.SW w0 { base := .x10, offset := .int64 (Int64.ofNat (4 * j)) }⟩ ] ++
  wmacWordSpecs .x9 w1 .x11 .x11 ++
  wmacWordSpecs .x3 w2 .x11 .x11 ++
  wmacWordSpecs .x4 w3 .x11 w0

noncomputable def p2StepWordSpecs (j : Nat) (w0 w1 w2 w3 : Reg) : List WordSpec :=
  [ .w32 ⟨.LW .x27 { base := .x12, offset := .int64 (Int64.ofNat (4 * j)) }⟩
  , .w32 ⟨.LW .x11 { base := .x10, offset := .int64 (Int64.ofNat (4 * j)) }⟩ ] ++
  wmacWordSpecs .x8 w0 .x11 .x11 ++
  [ .w32 ⟨.SW w0 { base := .x10, offset := .int64 (Int64.ofNat (4 * j)) }⟩ ] ++
  wmacWordSpecs .x9 w1 .x11 .x11 ++
  wmacWordSpecs .x3 w2 .x11 .x11 ++
  wmacWordSpecs .x4 w3 .x11 w0

noncomputable def p1_4x_specs : List WordSpec :=
  p1StepWordSpecs 0 .x5 .x6 .x7 .x26 ++
  p1StepWordSpecs 1 .x6 .x7 .x26 .x5 ++
  p1StepWordSpecs 2 .x7 .x26 .x5 .x6 ++
  p1StepWordSpecs 3 .x26 .x5 .x6 .x7 ++
  [ .w32 ⟨.ADDI .x10 .x10 (.int64 16)⟩
  , .w32 ⟨.ADDI .x12 .x12 (.int64 16)⟩
  , .w32 ⟨.JALR .x0 .x1 (.int64 0)⟩ ]

noncomputable def p2_4x_specs : List WordSpec :=
  p2StepWordSpecs 0 .x5 .x6 .x7 .x26 ++
  p2StepWordSpecs 1 .x6 .x7 .x26 .x5 ++
  p2StepWordSpecs 2 .x7 .x26 .x5 .x6 ++
  p2StepWordSpecs 3 .x26 .x5 .x6 .x7 ++
  [ .w32 ⟨.ADDI .x10 .x10 (.int64 16)⟩
  , .w32 ⟨.ADDI .x12 .x12 (.int64 16)⟩
  , .w32 ⟨.JALR .x0 .x1 (.int64 0)⟩ ]

theorem p1_4x_words_ok : checkWordSpecs 2 p1_4x_specs = true := by decide +kernel
theorem p2_4x_words_ok : checkWordSpecs 129 p2_4x_specs = true := by decide +kernel

theorem stackAddr_add (idx j : Nat) (_h : idx + j < 76) :
    (0x0ed0#32 + BitVec.ofNat 32 (4 * idx)) + (Int64.ofNat (4 * j)).toBitVec.setWidth 32 =
      0x0ed0#32 + BitVec.ofNat 32 (4 * (idx + j)) := by
  have h1 : (Int64.ofNat (4 * j)).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * j) := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 64 (4 * j)).toNat % 2 ^ 32 = _
    simp only [BitVec.toNat_ofNat]
    omega
  rw [h1, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]

theorem stackAddr_add_imm (idx off : Nat) (_h : off < 2 ^ 32) :
    (0x0ed0#32 + BitVec.ofNat 32 (4 * idx)) + (Int64.ofNat off).toBitVec.setWidth 32 =
      0x0ed0#32 + BitVec.ofNat 32 (4 * idx + off) := by
  have h1 : (Int64.ofNat off).toBitVec.setWidth 32 = BitVec.ofNat 32 off := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 64 off).toNat % 2 ^ 32 = _
    simp only [BitVec.toNat_ofNat]
    omega
  rw [h1, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem rodataAddr_add (idx j : Nat) (_h : idx + j < 8) :
    (0x0d90#32 + BitVec.ofNat 32 (4 * idx)) + (Int64.ofNat (4 * j)).toBitVec.setWidth 32 =
      0x0d90#32 + BitVec.ofNat 32 (4 * (idx + j)) := by
  have h1 : (Int64.ofNat (4 * j)).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * j) := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 64 (4 * j)).toNat % 2 ^ 32 = _
    simp only [BitVec.toNat_ofNat]
    omega
  rw [h1, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]

theorem checkWordSpecs_append_left {sw : Nat} {a b : List WordSpec}
    (h : checkWordSpecs sw (a ++ b) = true) : checkWordSpecs sw a = true := by
  unfold checkWordSpecs at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_append] at h ⊢
  refine ⟨?_, by omega⟩
  rw [List.all_eq_true]
  intro x hx
  have hlen : (List.zipWith checkWordSpec (onlineSImemWords.drop sw) a).length = a.length := by
    rw [List.length_zipWith, List.length_drop]; omega
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have hmem : (List.zipWith checkWordSpec (onlineSImemWords.drop sw) (a ++ b))[i]'(by
      rw [List.length_zipWith, List.length_drop, List.length_append]; omega) ∈
      List.zipWith checkWordSpec (onlineSImemWords.drop sw) (a ++ b) := List.getElem_mem ..
  have ht := List.all_eq_true.mp h.1 _ hmem
  simpa [List.getElem_zipWith, List.getElem_append_left (by omega : i < a.length)] using ht

theorem checkWordSpecs_append_right {sw : Nat} {a b : List WordSpec}
    (h : checkWordSpecs sw (a ++ b) = true) : checkWordSpecs (sw + a.length) b = true := by
  unfold checkWordSpecs at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_append] at h ⊢
  refine ⟨?_, by omega⟩
  rw [List.all_eq_true]
  intro x hx
  have hlen : (List.zipWith checkWordSpec (onlineSImemWords.drop (sw + a.length)) b).length =
      b.length := by
    rw [List.length_zipWith, List.length_drop]; omega
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have hmem : (List.zipWith checkWordSpec (onlineSImemWords.drop sw) (a ++ b))[a.length + i]'(by
      rw [List.length_zipWith, List.length_drop, List.length_append]; omega) ∈
      List.zipWith checkWordSpec (onlineSImemWords.drop sw) (a ++ b) := List.getElem_mem ..
  have ht := List.all_eq_true.mp h.1 _ hmem
  simpa [List.getElem_zipWith, List.getElem_drop, List.getElem_append_right (Nat.le_add_right _ _),
    Nat.add_assoc] using ht

theorem checkWordSpecs_append_right_eq {sw sw' : Nat} {a b : List WordSpec}
    (h : checkWordSpecs sw (a ++ b) = true) (heq : sw' = sw + a.length) :
    checkWordSpecs sw' b = true :=
  heq ▸ checkWordSpecs_append_right h
theorem wmac0_table_of_wordSpecs {sw : Nat} {ai wDst cOut : Reg}
    (h : checkWordSpecs sw (wmac0WordSpecs ai wDst cOut) = true)
    (hlo : 2 ≤ sw) (hhi : sw + 5 ≤ 853) :
    checkDecodedTable onlineSComputeImg 0x0008#32 (wmac0Entries (4 * sw) ai wDst cOut) = true := by
  refine checkDecodedTable_of_forall fun e he => ?_
  simp only [wmac0Entries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact fetchDecode_compute_of_w32 h (i := 0) (by simp [wmac0WordSpecs]) rfl (by omega) (by omega)
  · simpa [Nat.mul_add] using
      fetchDecode_compute_of_w32 h (i := 1) (by simp [wmac0WordSpecs]) rfl (by omega) (by omega)
  · simpa [Nat.mul_add] using
      fetchDecode_compute_of_w32 h (i := 2) (by simp [wmac0WordSpecs]) rfl (by omega) (by omega)
  · simpa [Nat.mul_add] using
      fetchDecode_compute_of_w32 h (i := 3) (by simp [wmac0WordSpecs]) rfl (by omega) (by omega)
  · simpa [Nat.mul_add] using
      fetchDecode_compute_of_w32 h (i := 4) (by simp [wmac0WordSpecs]) rfl (by omega) (by omega)

/-- Convert a `checkWordSpecs` proof for `wmacWordSpecs` directly into `checkDecodedTable`. -/
theorem wmac_table_of_wordSpecs {sw : Nat} {ai wDst cIn cOut : Reg}
    (h : checkWordSpecs sw (wmacWordSpecs ai wDst cIn cOut) = true)
    (hlo : 2 ≤ sw) (hhi : sw + 8 ≤ 853) :
    checkDecodedTable onlineSComputeImg 0x0008#32
      (wmacEntries (4 * sw) ai wDst cIn cOut) = true := by
  refine checkDecodedTable_of_forall fun e he => ?_
  simp only [wmacEntries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fetchDecode_compute_of_w32 h (i := 0) (by simp [wmacWordSpecs]) rfl (by omega) (by omega)
  · simpa [Nat.mul_add] using
      fetchDecode_compute_of_w32 h (i := 1) (by simp [wmacWordSpecs]) rfl (by omega) (by omega)
  · simpa [Nat.mul_add] using
      fetchDecode_compute_of_w32 h (i := 2) (by simp [wmacWordSpecs]) rfl (by omega) (by omega)
  · simpa [Nat.mul_add] using
      fetchDecode_compute_of_w32 h (i := 3) (by simp [wmacWordSpecs]) rfl (by omega) (by omega)
  · simpa [Nat.mul_add] using
      fetchDecode_compute_of_w32 h (i := 4) (by simp [wmacWordSpecs]) rfl (by omega) (by omega)
  · simpa [Nat.mul_add] using
      fetchDecode_compute_of_w32 h (i := 5) (by simp [wmacWordSpecs]) rfl (by omega) (by omega)
  · simpa [Nat.mul_add] using
      fetchDecode_compute_of_w32 h (i := 6) (by simp [wmacWordSpecs]) rfl (by omega) (by omega)
  · simpa [Nat.mul_add] using
      fetchDecode_compute_of_w32 h (i := 7) (by simp [wmacWordSpecs]) rfl (by omega) (by omega)

/-- Opaque-register wrapper for `WMAC0_R`: avoids expanding nested `RegFile.set` trees. -/
theorem ct_wmac0_ex {sw : Nat} {ai wDst cOut : Reg}
    {regs : RegFile 32} {mem : Mem 32} {csrs : CsrFile 32}
    (hlo : 2 ≤ sw) (hhi : sw + 5 ≤ 853)
    (hSpecs : checkWordSpecs sw (wmac0WordSpecs ai wDst cOut) = true)
    (hNe : ai ≠ .x13 ∧ ai ≠ .x14 ∧ wDst ≠ .x0 ∧ wDst ≠ .x13 ∧ wDst ≠ .x14 ∧
      cOut ≠ .x0 ∧ cOut ≠ wDst ∧ wDst ≠ .x15) :
    ∃ (regs' : RegFile 32) (w' cout : BitVec 32),
      CtReach onlineSComputeImg 0x0008#32
        ⟨⟨regs, mem, csrs⟩, Int64.ofNat (4 * sw)⟩
        ⟨⟨regs', mem, csrs⟩, Int64.ofNat (4 * (sw + 5))⟩
        (wmac0Leak (4 * sw)) ∧
      (∀ r : Reg, r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ wDst → r ≠ cOut →
        regs'.get r = regs.get r) ∧
      regs'.get wDst = w' ∧ regs'.get cOut = cout ∧
      w'.toNat + 2 ^ 32 * cout.toNat =
        (regs.get wDst).toNat + (regs.get ai).toNat * (regs.get .x27).toNat := by
  have hTab := wmac0_table_of_wordSpecs hSpecs hlo hhi
  have ⟨hCt, hMath⟩ := ct_wmac0_r (d := ⟨regs, mem, csrs⟩) (pc := 4 * sw) (by omega) hTab hNe
  rcases hNe with ⟨_, _, hw0, _, _, hc0, hcw, hw15⟩
  refine ⟨_, _, _, by simpa [Nat.mul_add] using hCt, fun r h13 h14 h15 hw hc => ?_, ?_, ?_, hMath⟩
  · rw [RegFile.get_set_of_ne _ hc.symm, RegFile.get_set_of_ne _ h15.symm,
      RegFile.get_set_of_ne _ hw.symm, RegFile.get_set_of_ne _ h14.symm,
      RegFile.get_set_of_ne _ h13.symm]
  · rw [RegFile.get_set_of_ne _ hcw, RegFile.get_set_of_ne _ hw15.symm,
      RegFile.get_set_same _ hw0]
  · rw [RegFile.get_set_same _ hc0]

/-- Opaque-register wrapper for `WMAC_R`: avoids expanding nested `RegFile.set` trees. -/
theorem ct_wmac_ex {sw : Nat} {ai wDst cIn cOut : Reg}
    {regs : RegFile 32} {mem : Mem 32} {csrs : CsrFile 32}
    (hlo : 2 ≤ sw) (hhi : sw + 8 ≤ 853)
    (hSpecs : checkWordSpecs sw (wmacWordSpecs ai wDst cIn cOut) = true)
    (hNe : ai ≠ .x13 ∧ ai ≠ .x14 ∧ wDst ≠ .x0 ∧ wDst ≠ .x13 ∧ wDst ≠ .x14 ∧ wDst ≠ .x15 ∧
      cIn ≠ .x13 ∧ cIn ≠ .x14 ∧ cIn ≠ .x15 ∧ cIn ≠ wDst ∧
      cOut ≠ .x0 ∧ cOut ≠ .x13 ∧ cOut ≠ wDst) :
    ∃ (regs' : RegFile 32) (w' cout : BitVec 32),
      CtReach onlineSComputeImg 0x0008#32
        ⟨⟨regs, mem, csrs⟩, Int64.ofNat (4 * sw)⟩
        ⟨⟨regs', mem, csrs⟩, Int64.ofNat (4 * (sw + 8))⟩
        (wmacLeak (4 * sw)) ∧
      (∀ r : Reg, r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ wDst → r ≠ cOut →
        regs'.get r = regs.get r) ∧
      regs'.get wDst = w' ∧ regs'.get cOut = cout ∧
      w'.toNat + 2 ^ 32 * cout.toNat =
        (regs.get wDst).toNat + (regs.get ai).toNat * (regs.get .x27).toNat +
        (regs.get cIn).toNat := by
  have hTab := wmac_table_of_wordSpecs hSpecs hlo hhi
  have ⟨hCt, hMath⟩ := ct_wmac_r (d := ⟨regs, mem, csrs⟩) (pc := 4 * sw) (by omega) hTab hNe
  rcases hNe with ⟨_, _, hw0, hw13, _, _, _, _, _, _, hc0, _, hcw⟩
  refine ⟨_, _, _, by simpa [Nat.mul_add] using hCt, fun r h13 h14 h15 hw hc => ?_, ?_, ?_, hMath⟩
  · rw [RegFile.get_set_of_ne _ hc.symm, RegFile.get_set_of_ne _ h13.symm,
      RegFile.get_set_of_ne _ hw.symm, RegFile.get_set_of_ne _ h15.symm,
      RegFile.get_set_of_ne _ hw.symm, RegFile.get_set_of_ne _ h14.symm,
      RegFile.get_set_of_ne _ h13.symm]
  · rw [RegFile.get_set_of_ne _ hcw, RegFile.get_set_of_ne _ hw13.symm,
      RegFile.get_set_same _ hw0]
  · rw [RegFile.get_set_same _ hc0]

/-! ## 2. Compositional `P1_STEP` & `p1_4x` (`0x0008..0x0204`) Specification -/

/-- Exact public leak trace of one `P1_STEP` at word `sw` reading `bIdx+j` and writing `oIdx+j`. -/
noncomputable def p1StepLeak (sw oIdx bIdx j : Nat) : LeakTrace 32 :=
  [ .fetch (BitVec.ofNat 32 (4 * sw)) 4
  , .load (0x0ed0#32 + BitVec.ofNat 32 (4 * (bIdx + j))) .W32 ] ++
  wmac0Leak (4 * (sw + 1)) ++
  [ .fetch (BitVec.ofNat 32 (4 * (sw + 6))) 4
  , .store (0x0ed0#32 + BitVec.ofNat 32 (4 * (oIdx + j))) .W32 ] ++
  wmacLeak (4 * (sw + 7)) ++
  wmacLeak (4 * (sw + 15)) ++
  wmacLeak (4 * (sw + 23))

/-- Exact public leak trace of `p1_4x` (`0x0008..0x0204`). -/
noncomputable def p1_4x_leak (oIdx bIdx : Nat) (ra : BitVec 32) : LeakTrace 32 :=
  p1StepLeak 2 oIdx bIdx 0 ++
  p1StepLeak 33 oIdx bIdx 1 ++
  p1StepLeak 64 oIdx bIdx 2 ++
  p1StepLeak 95 oIdx bIdx 3 ++
  [ .fetch (BitVec.ofNat 32 504) 4, .fetch (BitVec.ofNat 32 508) 4
  , .fetch (BitVec.ofNat 32 512) 4, .jalr ra ]

/-- Generic 31-instruction `P1_STEP` `CtReach` lemma (reused in `p1_4x` ×4 and `barrett` `j=4`). -/
theorem ct_p1_step {sw j oIdx bIdx : Nat} {w0 w1 w2 w3 : Reg}
    {regs : RegFile 32} {st : Fin 76 → BitVec 32} {csrs : CsrFile 32}
    (hlo : 2 ≤ sw) (hhi : sw + 31 ≤ 853)
    (ho : oIdx + j < 76) (hb : bIdx + j < 76)
    (hW : w0 ∈ ([.x5, .x6, .x7, .x26] : List Reg) ∧ w1 ∈ ([.x5, .x6, .x7, .x26] : List Reg) ∧
      w2 ∈ ([.x5, .x6, .x7, .x26] : List Reg) ∧ w3 ∈ ([.x5, .x6, .x7, .x26] : List Reg) ∧
      w0 ≠ w1 ∧ w0 ≠ w2 ∧ w0 ≠ w3 ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3)
    (hSpecs : checkWordSpecs sw (p1StepWordSpecs j w0 w1 w2 w3) = true)
    (ha0 : regs.get .x10 = 0x0ed0#32 + BitVec.ofNat 32 (4 * oIdx))
    (ha2 : regs.get .x12 = 0x0ed0#32 + BitVec.ofNat 32 (4 * bIdx)) :
    ∃ (regs' : RegFile 32) (o w1' w2' w3' w4' : BitVec 32),
      CtReach onlineSComputeImg 0x0008#32
        ⟨⟨regs, mkOnlineSMem st, csrs⟩, Int64.ofNat (4 * sw)⟩
        ⟨⟨regs', mkOnlineSMem (stackSet st ⟨oIdx + j, ho⟩ o), csrs⟩,
          Int64.ofNat (4 * (sw + 31))⟩
        (p1StepLeak sw oIdx bIdx j) ∧
      (∀ r : Reg, r ∈ ([.x1, .x2, .x3, .x4, .x8, .x9, .x10, .x12] : List Reg) →
        regs'.get r = regs.get r) ∧
      regs'.get w1 = w1' ∧ regs'.get w2 = w2' ∧ regs'.get w3 = w3' ∧ regs'.get w0 = w4' ∧
      o.toNat + 2 ^ 32 * evalWords32 [w1', w2', w3', w4'] =
        evalWords32 [regs.get w0, regs.get w1, regs.get w2, regs.get w3] +
        evalWords32 [regs.get .x8, regs.get .x9, regs.get .x3, regs.get .x4] *
          (st ⟨bIdx + j, hb⟩).toNat := by
  rcases hW with ⟨hw0, hw1, hw2, hw3, h01, h02, h03, h12, h13, h23⟩
  have hNotFix : ∀ w : Reg, w ∈ ([.x5, .x6, .x7, .x26] : List Reg) →
      w ≠ .x0 ∧ w ≠ .x1 ∧ w ≠ .x2 ∧ w ≠ .x3 ∧ w ≠ .x4 ∧ w ≠ .x8 ∧ w ≠ .x9 ∧
      w ≠ .x10 ∧ w ≠ .x11 ∧ w ≠ .x12 ∧ w ≠ .x13 ∧ w ≠ .x14 ∧ w ≠ .x15 ∧ w ≠ .x27 := fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> decide
  have f0 := hNotFix w0 hw0; have f1 := hNotFix w1 hw1
  have f2 := hNotFix w2 hw2; have f3 := hNotFix w3 hw3
  -- Split `p1StepWordSpecs` into its 6 blocks
  unfold p1StepWordSpecs at hSpecs
  simp only [List.append_assoc] at hSpecs
  have hLw : fetchDecode Config.rv32imc onlineSComputeImg 0x0008#32 (Int64.ofNat (4 * sw)) =
      some (4, ⟨.LW .x27 { base := .x12, offset := .int64 (Int64.ofNat (4 * j)) }⟩) := by
    simpa using fetchDecode_compute_of_w32 (checkWordSpecs_append_left hSpecs) (i := 0)
      (by simp) rfl (by omega) (by omega)
  have hRest1 := checkWordSpecs_append_right_eq hSpecs (sw' := sw + 1) rfl
  have hRest2 := checkWordSpecs_append_right_eq hRest1 (sw' := sw + 6) (by simp [wmac0WordSpecs])
  have hSw : fetchDecode Config.rv32imc onlineSComputeImg 0x0008#32 (Int64.ofNat (4 * (sw + 6))) =
      some (4, ⟨.SW w0 { base := .x10, offset := .int64 (Int64.ofNat (4 * j)) }⟩) := by
    simpa using fetchDecode_compute_of_w32 (checkWordSpecs_append_left hRest2) (i := 0)
      (by simp) rfl (by omega) (by omega)
  have hRest3 := checkWordSpecs_append_right_eq hRest2 (sw' := sw + 7) (by simp)
  have hRest4 := checkWordSpecs_append_right_eq hRest3 (sw' := sw + 15) (by simp [wmacWordSpecs])
  have hRest5 := checkWordSpecs_append_right_eq hRest4 (sw' := sw + 23) (by simp [wmacWordSpecs])
  -- Step 0: LW x27, 4*j(a2)
  have sLw := ct_step_lw_stack (regs := regs) (st := st) (csrs := csrs) (idx := ⟨bIdx + j, hb⟩)
    (by omega) hLw (by rw [ha2]; exact stackAddr_add bIdx j hb)
  let r1 := regs.set .x27 (st ⟨bIdx + j, hb⟩)
  -- Step 1: WMAC0_R s0, w0, a1
  obtain ⟨r2, o, c1, sW0, hf2, gr2_w0, gr2_c1, hm0⟩ := ct_wmac0_ex (sw := sw + 1)
    (regs := r1) (mem := mkOnlineSMem st) (csrs := csrs) (by omega) (by omega)
    (checkWordSpecs_append_left hRest1)
    ⟨by decide, by decide, f0.1, f0.2.2.2.2.2.2.2.2.2.2.1, f0.2.2.2.2.2.2.2.2.2.2.2.1,
      by decide, f0.2.2.2.2.2.2.2.2.1.symm, f0.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  -- Step 2: SW w0, 4*j(a0)
  have hr2_a0 : r2.get .x10 = 0x0ed0#32 + BitVec.ofNat 32 (4 * oIdx) := by
    rw [hf2 .x10 (by decide) (by decide) (by decide) f0.2.2.2.2.2.2.2.1.symm (by decide)]
    rw [RegFile.get_set_of_ne _ (by decide), ha0]
  have sSw := ct_step_sw_stack (regs := r2) (st := st) (csrs := csrs) (idx := ⟨oIdx + j, ho⟩)
    (by omega) hSw (by rw [hr2_a0]; exact stackAddr_add oIdx j ho)
  rw [gr2_w0] at sSw
  let st' := stackSet st ⟨oIdx + j, ho⟩ o
  -- Step 3: WMAC_R s1, w1, a1, a1
  obtain ⟨r3, w1', c2, sW1, hf3, gr3_w1, gr3_c2, hm1⟩ := ct_wmac_ex (sw := sw + 7)
    (regs := r2) (mem := mkOnlineSMem st') (csrs := csrs) (by omega) (by omega)
    (checkWordSpecs_append_left hRest3)
    ⟨by decide, by decide, f1.1, f1.2.2.2.2.2.2.2.2.2.2.1, f1.2.2.2.2.2.2.2.2.2.2.2.1,
      f1.2.2.2.2.2.2.2.2.2.2.2.2.1, by decide, by decide, by decide, f1.2.2.2.2.2.2.2.2.1.symm,
      by decide, by decide, f1.2.2.2.2.2.2.2.2.1.symm⟩
  -- Step 4: WMAC_R gp, w2, a1, a1
  obtain ⟨r4, w2', c3, sW2, hf4, gr4_w2, gr4_c3, hm2⟩ := ct_wmac_ex (sw := sw + 15)
    (regs := r3) (mem := mkOnlineSMem st') (csrs := csrs) (by omega) (by omega)
    (checkWordSpecs_append_left hRest4)
    ⟨by decide, by decide, f2.1, f2.2.2.2.2.2.2.2.2.2.2.1, f2.2.2.2.2.2.2.2.2.2.2.2.1,
      f2.2.2.2.2.2.2.2.2.2.2.2.2.1, by decide, by decide, by decide, f2.2.2.2.2.2.2.2.2.1.symm,
      by decide, by decide, f2.2.2.2.2.2.2.2.2.1.symm⟩
  -- Step 5: WMAC_R tp, w3, a1, w0
  obtain ⟨r5, w3', w4', sW3, hf5, gr5_w3, gr5_w0, hm3⟩ := ct_wmac_ex (sw := sw + 23)
    (regs := r4) (mem := mkOnlineSMem st') (csrs := csrs) (by omega) (by omega) hRest5
    ⟨by decide, by decide, f3.1, f3.2.2.2.2.2.2.2.2.2.2.1, f3.2.2.2.2.2.2.2.2.2.2.2.1,
      f3.2.2.2.2.2.2.2.2.2.2.2.2.1, by decide, by decide, by decide, f3.2.2.2.2.2.2.2.2.1.symm,
      f0.1, f0.2.2.2.2.2.2.2.2.2.2.1, h03⟩
  have hFix : ∀ r : Reg, r ∈ ([.x1, .x2, .x3, .x4, .x8, .x9, .x10, .x12] : List Reg) →
      r1.get r = regs.get r ∧ r2.get r = regs.get r ∧ r3.get r = regs.get r ∧
      r4.get r = regs.get r ∧ r5.get r = regs.get r := fun r hr => by
    have hne : r ≠ .x11 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x27 ∧
        r ≠ w0 ∧ r ≠ w1 ∧ r ≠ w2 ∧ r ≠ w3 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
      all_goals first
        | exact f0.2.1.symm | exact f0.2.2.1.symm | exact f0.2.2.2.1.symm | exact f0.2.2.2.2.1.symm
        | exact f0.2.2.2.2.2.1.symm | exact f0.2.2.2.2.2.2.1.symm | exact f0.2.2.2.2.2.2.2.1.symm
        | exact f0.2.2.2.2.2.2.2.2.2.1.symm
        | exact f1.2.1.symm | exact f1.2.2.1.symm | exact f1.2.2.2.1.symm | exact f1.2.2.2.2.1.symm
        | exact f1.2.2.2.2.2.1.symm | exact f1.2.2.2.2.2.2.1.symm | exact f1.2.2.2.2.2.2.2.1.symm
        | exact f1.2.2.2.2.2.2.2.2.2.1.symm
        | exact f2.2.1.symm | exact f2.2.2.1.symm | exact f2.2.2.2.1.symm | exact f2.2.2.2.2.1.symm
        | exact f2.2.2.2.2.2.1.symm | exact f2.2.2.2.2.2.2.1.symm | exact f2.2.2.2.2.2.2.2.1.symm
        | exact f2.2.2.2.2.2.2.2.2.2.1.symm
        | exact f3.2.1.symm | exact f3.2.2.1.symm | exact f3.2.2.2.1.symm | exact f3.2.2.2.2.1.symm
        | exact f3.2.2.2.2.2.1.symm | exact f3.2.2.2.2.2.2.1.symm | exact f3.2.2.2.2.2.2.2.1.symm
        | exact f3.2.2.2.2.2.2.2.2.2.1.symm
    have e1 : r1.get r = regs.get r := RegFile.get_set_of_ne regs hne.2.2.2.2.1.symm _
    have e2 : r2.get r = regs.get r :=
      (hf2 r hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.2.1 hne.1).trans e1
    have e3 : r3.get r = regs.get r :=
      (hf3 r hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.2.2.1 hne.1).trans e2
    have e4 : r4.get r = regs.get r :=
      (hf4 r hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.2.2.2.1 hne.1).trans e3
    have e5 : r5.get r = regs.get r :=
      (hf5 r hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.2.2.2.2 hne.2.2.2.2.2.1).trans e4
    exact ⟨e1, e2, e3, e4, e5⟩
  have hx1 : r1.get .x27 = st ⟨bIdx + j, hb⟩ := RegFile.get_set_same regs (by decide) _
  have hx2 : r2.get .x27 = st ⟨bIdx + j, hb⟩ :=
    (hf2 .x27 (by decide) (by decide) (by decide)
      f0.2.2.2.2.2.2.2.2.2.2.2.2.2.symm (by decide)).trans hx1
  have hx3 : r3.get .x27 = st ⟨bIdx + j, hb⟩ :=
    (hf3 .x27 (by decide) (by decide) (by decide)
      f1.2.2.2.2.2.2.2.2.2.2.2.2.2.symm (by decide)).trans hx2
  have hx4 : r4.get .x27 = st ⟨bIdx + j, hb⟩ :=
    (hf4 .x27 (by decide) (by decide) (by decide)
      f2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm (by decide)).trans hx3
  have hw0_1 : r1.get w0 = regs.get w0 :=
    RegFile.get_set_of_ne regs f0.2.2.2.2.2.2.2.2.2.2.2.2.2.symm _
  have hw1_2 : r2.get w1 = regs.get w1 :=
    (hf2 w1 f1.2.2.2.2.2.2.2.2.2.2.1 f1.2.2.2.2.2.2.2.2.2.2.2.1 f1.2.2.2.2.2.2.2.2.2.2.2.2.1
      h01.symm f1.2.2.2.2.2.2.2.2.1).trans
      (RegFile.get_set_of_ne regs f1.2.2.2.2.2.2.2.2.2.2.2.2.2.symm _)
  have hw2_3 : r3.get w2 = regs.get w2 :=
    (hf3 w2 f2.2.2.2.2.2.2.2.2.2.2.1 f2.2.2.2.2.2.2.2.2.2.2.2.1 f2.2.2.2.2.2.2.2.2.2.2.2.2.1
      h12.symm f2.2.2.2.2.2.2.2.2.1).trans
    ((hf2 w2 f2.2.2.2.2.2.2.2.2.2.2.1 f2.2.2.2.2.2.2.2.2.2.2.2.1 f2.2.2.2.2.2.2.2.2.2.2.2.2.1
      h02.symm f2.2.2.2.2.2.2.2.2.1).trans
      (RegFile.get_set_of_ne regs f2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm _))
  have hw3_4 : r4.get w3 = regs.get w3 :=
    (hf4 w3 f3.2.2.2.2.2.2.2.2.2.2.1 f3.2.2.2.2.2.2.2.2.2.2.2.1 f3.2.2.2.2.2.2.2.2.2.2.2.2.1
      h23.symm f3.2.2.2.2.2.2.2.2.1).trans
    ((hf3 w3 f3.2.2.2.2.2.2.2.2.2.2.1 f3.2.2.2.2.2.2.2.2.2.2.2.1 f3.2.2.2.2.2.2.2.2.2.2.2.2.1
      h13.symm f3.2.2.2.2.2.2.2.2.1).trans
    ((hf2 w3 f3.2.2.2.2.2.2.2.2.2.2.1 f3.2.2.2.2.2.2.2.2.2.2.2.1 f3.2.2.2.2.2.2.2.2.2.2.2.2.1
      h03.symm f3.2.2.2.2.2.2.2.2.1).trans
      (RegFile.get_set_of_ne regs f3.2.2.2.2.2.2.2.2.2.2.2.2.2.symm _)))
  have gr5_w1 : r5.get w1 = w1' :=
    (hf5 w1 f1.2.2.2.2.2.2.2.2.2.2.1 f1.2.2.2.2.2.2.2.2.2.2.2.1 f1.2.2.2.2.2.2.2.2.2.2.2.2.1
      h13 h01.symm).trans
    ((hf4 w1 f1.2.2.2.2.2.2.2.2.2.2.1 f1.2.2.2.2.2.2.2.2.2.2.2.1 f1.2.2.2.2.2.2.2.2.2.2.2.2.1
      h12 f1.2.2.2.2.2.2.2.2.1).trans gr3_w1)
  have gr5_w2 : r5.get w2 = w2' :=
    (hf5 w2 f2.2.2.2.2.2.2.2.2.2.2.1 f2.2.2.2.2.2.2.2.2.2.2.2.1 f2.2.2.2.2.2.2.2.2.2.2.2.2.1
      h23 h02.symm).trans gr4_w2
  refine ⟨r5, o, w1', w2', w3', w4', ?_, fun r hr => (hFix r hr).2.2.2.2,
    gr5_w1, gr5_w2, gr5_w3, gr5_w0, ?_⟩
  · rw [show 4 * sw + 4 = 4 * (sw + 1) by omega] at sLw
    rw [show sw + 1 + 5 = sw + 6 by omega] at sW0
    rw [show 4 * (sw + 6) + 4 = 4 * (sw + 7) by omega] at sSw
    rw [show sw + 7 + 8 = sw + 15 by omega] at sW1
    rw [show sw + 15 + 8 = sw + 23 by omega] at sW2
    rw [show sw + 23 + 8 = sw + 31 by omega] at sW3
    simpa [p1StepLeak, List.append_assoc] using
      ((((sLw.trans sW0).trans sSw).trans sW1).trans sW2).trans sW3
  · rw [hw0_1, (hFix .x8 (by simp)).1, hx1] at hm0
    rw [hw1_2, (hFix .x9 (by simp)).2.1, hx2, gr2_c1] at hm1
    rw [hw2_3, (hFix .x3 (by simp)).2.2.1, hx3, gr3_c2] at hm2
    rw [hw3_4, (hFix .x4 (by simp)).2.2.2.1, hx4, gr4_c3] at hm3
    exact p1_step_alg hm0 hm1 hm2 hm3

/-- **Headline (`p1_4x` Specification, `0x0008..0x0204`):**
Computes 4 words of `w + a[0..3] * b[0..3]`, storing the low 4 words at `oIdx..oIdx+3`, leaving
upper 4 words in `(t0, t1, t2, x26)`, advancing `a0 += 16`, `a2 += 16`, and returning to `ra`. -/
theorem p1_4x_spec {oIdx bIdx : Nat} {ra : BitVec 32}
    {regs : RegFile 32} {st : Fin 76 → BitVec 32} {csrs : CsrFile 32}
    (ho : oIdx + 4 ≤ 76) (hb : bIdx + 4 ≤ 76)
    (hdisj : oIdx + 4 ≤ bIdx ∨ bIdx + 4 ≤ oIdx)
    (hra : regs.get .x1 = ra) (hraEven : ra.toNat % 2 = 0)
    (ha0 : regs.get .x10 = 0x0ed0#32 + BitVec.ofNat 32 (4 * oIdx))
    (ha2 : regs.get .x12 = 0x0ed0#32 + BitVec.ofNat 32 (4 * bIdx)) :
    ∃ (regs' : RegFile 32) (st' : Fin 76 → BitVec 32),
      CtReach onlineSComputeImg 0x0008#32
        ⟨⟨regs, mkOnlineSMem st, csrs⟩, Int64.ofNat 0x0008⟩
        ⟨⟨regs', mkOnlineSMem st', csrs⟩, Int64.ofBitVec (ra.zeroExtend 64)⟩
        (p1_4x_leak oIdx bIdx ra) ∧
      (∀ r : Reg, r ∈ ([.x1, .x2, .x3, .x4, .x8, .x9] : List Reg) → regs'.get r = regs.get r) ∧
      regs'.get .x10 = 0x0ed0#32 + BitVec.ofNat 32 (4 * (oIdx + 4)) ∧
      regs'.get .x12 = 0x0ed0#32 + BitVec.ofNat 32 (4 * (bIdx + 4)) ∧
      (∀ i : Fin 76, ¬(oIdx ≤ i.val ∧ i.val < oIdx + 4) → st' i = st i) ∧
      evalWords32 (stackSlice st' oIdx 4 ho) +
          2 ^ 128 * evalWords32 [regs'.get .x5, regs'.get .x6, regs'.get .x7, regs'.get .x26] =
        evalWords32 [regs.get .x5, regs.get .x6, regs.get .x7, regs.get .x26] +
        evalWords32 [regs.get .x8, regs.get .x9, regs.get .x3, regs.get .x4] *
          evalWords32 (stackSlice st bIdx 4 hb) := by
  have hS := p1_4x_words_ok
  unfold p1_4x_specs at hS
  simp only [List.append_assoc] at hS
  have hs0 := checkWordSpecs_append_left hS
  have hr1 := checkWordSpecs_append_right_eq hS (sw' := 33)
    (by simp [p1StepWordSpecs, wmac0WordSpecs, wmacWordSpecs])
  have hs1 := checkWordSpecs_append_left hr1
  have hr2 := checkWordSpecs_append_right_eq hr1 (sw' := 64)
    (by simp [p1StepWordSpecs, wmac0WordSpecs, wmacWordSpecs])
  have hs2 := checkWordSpecs_append_left hr2
  have hr3 := checkWordSpecs_append_right_eq hr2 (sw' := 95)
    (by simp [p1StepWordSpecs, wmac0WordSpecs, wmacWordSpecs])
  have hs3 := checkWordSpecs_append_left hr3
  have hTail' := checkWordSpecs_append_right_eq hr3 (sw' := 126)
    (by simp [p1StepWordSpecs, wmac0WordSpecs, wmacWordSpecs])
  -- Execute the 4 rotating P1_STEPs
  obtain ⟨r1, o0, w1_1, w2_1, w3_1, w4_1, c0, hf0, g1_6, g1_7, g1_26, g1_5, hm0⟩ :=
    ct_p1_step (sw := 2) (j := 0) (oIdx := oIdx) (bIdx := bIdx)
      (w0 := .x5) (w1 := .x6) (w2 := .x7) (w3 := .x26) (regs := regs) (st := st) (csrs := csrs)
      (by omega) (by omega) (by omega) (by omega) (by simp) hs0 ha0 ha2
  let st1 := stackSet st ⟨oIdx + 0, by omega⟩ o0
  obtain ⟨r2, o1, w1_2, w2_2, w3_2, w4_2, c1, hf1, g2_7, g2_26, g2_5, g2_6, hm1⟩ :=
    ct_p1_step (sw := 33) (j := 1) (oIdx := oIdx) (bIdx := bIdx)
      (w0 := .x6) (w1 := .x7) (w2 := .x26) (w3 := .x5) (regs := r1) (st := st1) (csrs := csrs)
      (by omega) (by omega) (by omega) (by omega) (by simp) hs1
      (by rw [hf0 .x10 (by simp), ha0]) (by rw [hf0 .x12 (by simp), ha2])
  let st2 := stackSet st1 ⟨oIdx + 1, by omega⟩ o1
  obtain ⟨r3, o2, w1_3, w2_3, w3_3, w4_3, c2, hf2, g3_26, g3_5, g3_6, g3_7, hm2⟩ :=
    ct_p1_step (sw := 64) (j := 2) (oIdx := oIdx) (bIdx := bIdx)
      (w0 := .x7) (w1 := .x26) (w2 := .x5) (w3 := .x6) (regs := r2) (st := st2) (csrs := csrs)
      (by omega) (by omega) (by omega) (by omega) (by simp) hs2
      (by rw [hf1 .x10 (by simp), hf0 .x10 (by simp), ha0])
      (by rw [hf1 .x12 (by simp), hf0 .x12 (by simp), ha2])
  let st3 := stackSet st2 ⟨oIdx + 2, by omega⟩ o2
  obtain ⟨r4, o3, w1_4, w2_4, w3_4, w4_4, c3, hf3, g4_5, g4_6, g4_7, g4_26, hm3⟩ :=
    ct_p1_step (sw := 95) (j := 3) (oIdx := oIdx) (bIdx := bIdx)
      (w0 := .x26) (w1 := .x5) (w2 := .x6) (w3 := .x7) (regs := r3) (st := st3) (csrs := csrs)
      (by omega) (by omega) (by omega) (by omega) (by simp) hs3
      (by rw [hf2 .x10 (by simp), hf1 .x10 (by simp), hf0 .x10 (by simp), ha0])
      (by rw [hf2 .x12 (by simp), hf1 .x12 (by simp), hf0 .x12 (by simp), ha2])
  let st4 := stackSet st3 ⟨oIdx + 3, by omega⟩ o3
  -- Tail: addi a0, a0, 16; addi a2, a2, 16; ret
  have hAdd0 := fetchDecode_compute_of_w32 hTail' (i := 0) (by decide) rfl (by omega) (by omega)
  have hAdd2 := fetchDecode_compute_of_w32 hTail' (i := 1) (by decide) rfl (by omega) (by omega)
  have hRet := fetchDecode_compute_of_w32 hTail' (i := 2) (by decide) rfl (by omega) (by omega)
  have hr4_a0 : r4.get .x10 = 0x0ed0#32 + BitVec.ofNat 32 (4 * oIdx) := by
    rw [hf3 .x10 (by simp), hf2 .x10 (by simp), hf1 .x10 (by simp), hf0 .x10 (by simp), ha0]
  have hr4_a2 : r4.get .x12 = 0x0ed0#32 + BitVec.ofNat 32 (4 * bIdx) := by
    rw [hf3 .x12 (by simp), hf2 .x12 (by simp), hf1 .x12 (by simp), hf0 .x12 (by simp), ha2]
  have hr4_ra : r4.get .x1 = ra := by
    rw [hf3 .x1 (by simp), hf2 .x1 (by simp), hf1 .x1 (by simp), hf0 .x1 (by simp), hra]
  let a0' := 0x0ed0#32 + BitVec.ofNat 32 (4 * (oIdx + 4))
  let a2' := 0x0ed0#32 + BitVec.ofNat 32 (4 * (bIdx + 4))
  have sAdd0 := ct_step_imm (d := ⟨r4, mkOnlineSMem st4, csrs⟩) (v := a0') (by omega) hAdd0
    (Or.inl ⟨.x10, 16, rfl, by
      rw [hr4_a0]
      have h1 := stackAddr_add_imm oIdx 16 (by omega)
      simpa [a0', Nat.mul_add] using h1.symm⟩)
  let r5 := r4.set .x10 a0'
  have sAdd2 := ct_step_imm (d := ⟨r5, mkOnlineSMem st4, csrs⟩) (v := a2') (by omega) hAdd2
    (Or.inl ⟨.x12, 16, rfl, by
      dsimp only [r5]
      rw [RegFile.get_set_of_ne _ (by decide : Reg.x10 ≠ .x12), hr4_a2]
      have h1 := stackAddr_add_imm bIdx 16 (by omega)
      simpa [a2', Nat.mul_add] using h1.symm⟩)
  let r6 := r5.set .x12 a2'
  have sRet := ct_step_ret (d := ⟨r6, mkOnlineSMem st4, csrs⟩) (ra := ra) (by omega) hraEven hRet
    (by
      dsimp only [r6, r5]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hr4_ra])
  refine ⟨r6, st4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [p1_4x_leak, List.append_assoc, st1, st2, st3, st4, r5, r6] using
      (((((c0.trans c1).trans c2).trans c3).trans sAdd0).trans sAdd2).trans sRet
  · intro r hr
    have hrNe : r ≠ .x10 ∧ r ≠ .x12 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hr8 : r ∈ ([.x1, .x2, .x3, .x4, .x8, .x9, .x10, .x12] : List Reg) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      grind
    dsimp only [r6, r5]
    rw [RegFile.get_set_of_ne _ hrNe.2.symm, RegFile.get_set_of_ne _ hrNe.1.symm,
      hf3 r hr8, hf2 r hr8, hf1 r hr8, hf0 r hr8]
  · simp [r6, r5, RegFile.get_set_same, RegFile.get_set_of_ne, a0']
  · simp [r6, RegFile.get_set_same, a2']
  · intro i hi
    simp only [st4, st3, st2, st1]
    repeat (rw [stackSet_ne _ (by simp only [ne_eq, Fin.ext_iff]; omega)])
  · -- Stitch the 4 algebraic equations via `p1_4x_alg`
    have hO : stackSlice st4 oIdx 4 ho = [o0, o1, o2, o3] := by
      apply List.ext_getElem (by simp [stackSlice_length])
      intro k hk _
      rw [stackSlice_length] at hk
      rw [stackSlice_getElem _ _ _ _ hk]
      have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;>
        simp [st4, st3, st2, st1, stackSet, Fin.ext_iff] <;> omega
    have hB : stackSlice st bIdx 4 hb =
        [st ⟨bIdx + 0, by omega⟩, st ⟨bIdx + 1, by omega⟩,
         st ⟨bIdx + 2, by omega⟩, st ⟨bIdx + 3, by omega⟩] := by
      apply List.ext_getElem (by simp [stackSlice_length])
      intro k hk _
      rw [stackSlice_length] at hk
      rw [stackSlice_getElem _ _ _ _ hk]
      have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;> rfl
    have hst1b : st1 ⟨bIdx + 1, by omega⟩ = st ⟨bIdx + 1, by omega⟩ :=
      stackSet_ne st (by simp only [ne_eq, Fin.ext_iff]; omega) o0
    have hst2b : st2 ⟨bIdx + 2, by omega⟩ = st ⟨bIdx + 2, by omega⟩ := by
      simp only [st2, st1]
      repeat (rw [stackSet_ne _ (by simp only [ne_eq, Fin.ext_iff]; omega)])
    have hst3b : st3 ⟨bIdx + 3, by omega⟩ = st ⟨bIdx + 3, by omega⟩ := by
      simp only [st3, st2, st1]
      repeat (rw [stackSet_ne _ (by simp only [ne_eq, Fin.ext_iff]; omega)])
    have hFixA : ∀ r : Reg, r ∈ ([.x8, .x9, .x3, .x4] : List Reg) →
        r1.get r = regs.get r ∧ r2.get r = regs.get r ∧ r3.get r = regs.get r := fun r hr => by
      have hr8 : r ∈ ([.x1, .x2, .x3, .x4, .x8, .x9, .x10, .x12] : List Reg) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; grind
      exact ⟨hf0 r hr8, (hf1 r hr8).trans (hf0 r hr8),
        (hf2 r hr8).trans ((hf1 r hr8).trans (hf0 r hr8))⟩
    have hr6w : r6.get .x5 = w1_4 ∧ r6.get .x6 = w2_4 ∧ r6.get .x7 = w3_4 ∧ r6.get .x26 = w4_4 := by
      dsimp only [r6, r5]
      exact
        ⟨by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), g4_5],
         by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), g4_6],
         by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), g4_7],
         by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), g4_26]⟩
    rw [hO, hB, hr6w.1, hr6w.2.1, hr6w.2.2.1, hr6w.2.2.2]
    exact p1_4x_alg hm0
      (by simpa [g1_6, g1_7, g1_26, g1_5, hst1b,
        (hFixA .x8 (by simp)).1, (hFixA .x9 (by simp)).1,
        (hFixA .x3 (by simp)).1, (hFixA .x4 (by simp)).1] using hm1)
      (by simpa [g2_7, g2_26, g2_5, g2_6, hst2b,
        (hFixA .x8 (by simp)).2.1, (hFixA .x9 (by simp)).2.1,
        (hFixA .x3 (by simp)).2.1, (hFixA .x4 (by simp)).2.1] using hm2)
      (by simpa [g3_26, g3_5, g3_6, g3_7, hst3b,
        (hFixA .x8 (by simp)).2.2, (hFixA .x9 (by simp)).2.2,
        (hFixA .x3 (by simp)).2.2, (hFixA .x4 (by simp)).2.2] using hm3)

/-! ## 3. Compositional `P2_STEP` & `p2_4x` (`0x0204..0x0440`) Specification -/

/-- Exact public leak trace of one `P2_STEP` at word `sw` reading `bIdx+j`, `oIdx+j` and storing
`oIdx+j`. -/
noncomputable def p2StepLeak (sw oIdx bIdx j : Nat) : LeakTrace 32 :=
  [ .fetch (BitVec.ofNat 32 (4 * sw)) 4
  , .load (0x0ed0#32 + BitVec.ofNat 32 (4 * (bIdx + j))) .W32
  , .fetch (BitVec.ofNat 32 (4 * (sw + 1))) 4
  , .load (0x0ed0#32 + BitVec.ofNat 32 (4 * (oIdx + j))) .W32 ] ++
  wmacLeak (4 * (sw + 2)) ++
  [ .fetch (BitVec.ofNat 32 (4 * (sw + 10))) 4
  , .store (0x0ed0#32 + BitVec.ofNat 32 (4 * (oIdx + j))) .W32 ] ++
  wmacLeak (4 * (sw + 11)) ++
  wmacLeak (4 * (sw + 19)) ++
  wmacLeak (4 * (sw + 27))

/-- Exact public leak trace of `p2_4x` (`0x0204..0x0440`). -/
noncomputable def p2_4x_leak (oIdx bIdx : Nat) (ra : BitVec 32) : LeakTrace 32 :=
  p2StepLeak 129 oIdx bIdx 0 ++
  p2StepLeak 164 oIdx bIdx 1 ++
  p2StepLeak 199 oIdx bIdx 2 ++
  p2StepLeak 234 oIdx bIdx 3 ++
  [ .fetch (BitVec.ofNat 32 1076) 4, .fetch (BitVec.ofNat 32 1080) 4
  , .fetch (BitVec.ofNat 32 1084) 4, .jalr ra ]

/-- Generic 35-instruction `P2_STEP` `CtReach` lemma (reused 4× in `p2_4x`). -/
theorem ct_p2_step {sw j oIdx bIdx : Nat} {w0 w1 w2 w3 : Reg}
    {regs : RegFile 32} {st : Fin 76 → BitVec 32} {csrs : CsrFile 32}
    (hlo : 2 ≤ sw) (hhi : sw + 35 ≤ 853)
    (ho : oIdx + j < 76) (hb : bIdx + j < 76)
    (hW : w0 ∈ ([.x5, .x6, .x7, .x26] : List Reg) ∧ w1 ∈ ([.x5, .x6, .x7, .x26] : List Reg) ∧
      w2 ∈ ([.x5, .x6, .x7, .x26] : List Reg) ∧ w3 ∈ ([.x5, .x6, .x7, .x26] : List Reg) ∧
      w0 ≠ w1 ∧ w0 ≠ w2 ∧ w0 ≠ w3 ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3)
    (hSpecs : checkWordSpecs sw (p2StepWordSpecs j w0 w1 w2 w3) = true)
    (ha0 : regs.get .x10 = 0x0ed0#32 + BitVec.ofNat 32 (4 * oIdx))
    (ha2 : regs.get .x12 = 0x0ed0#32 + BitVec.ofNat 32 (4 * bIdx)) :
    ∃ (regs' : RegFile 32) (o w1' w2' w3' w4' : BitVec 32),
      CtReach onlineSComputeImg 0x0008#32
        ⟨⟨regs, mkOnlineSMem st, csrs⟩, Int64.ofNat (4 * sw)⟩
        ⟨⟨regs', mkOnlineSMem (stackSet st ⟨oIdx + j, ho⟩ o), csrs⟩,
          Int64.ofNat (4 * (sw + 35))⟩
        (p2StepLeak sw oIdx bIdx j) ∧
      (∀ r : Reg, r ∈ ([.x1, .x2, .x3, .x4, .x8, .x9, .x10, .x12] : List Reg) →
        regs'.get r = regs.get r) ∧
      regs'.get w1 = w1' ∧ regs'.get w2 = w2' ∧ regs'.get w3 = w3' ∧ regs'.get w0 = w4' ∧
      o.toNat + 2 ^ 32 * evalWords32 [w1', w2', w3', w4'] =
        evalWords32 [regs.get w0, regs.get w1, regs.get w2, regs.get w3] +
        (st ⟨oIdx + j, ho⟩).toNat +
        evalWords32 [regs.get .x8, regs.get .x9, regs.get .x3, regs.get .x4] *
          (st ⟨bIdx + j, hb⟩).toNat := by
  rcases hW with ⟨hw0, hw1, hw2, hw3, h01, h02, h03, h12, h13, h23⟩
  have hNotFix : ∀ w : Reg, w ∈ ([.x5, .x6, .x7, .x26] : List Reg) →
      w ≠ .x0 ∧ w ≠ .x1 ∧ w ≠ .x2 ∧ w ≠ .x3 ∧ w ≠ .x4 ∧ w ≠ .x8 ∧ w ≠ .x9 ∧
      w ≠ .x10 ∧ w ≠ .x11 ∧ w ≠ .x12 ∧ w ≠ .x13 ∧ w ≠ .x14 ∧ w ≠ .x15 ∧ w ≠ .x27 := fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> decide
  have f0 := hNotFix w0 hw0; have f1 := hNotFix w1 hw1
  have f2 := hNotFix w2 hw2; have f3 := hNotFix w3 hw3
  unfold p2StepWordSpecs at hSpecs
  simp only [List.append_assoc] at hSpecs
  have hLwB : fetchDecode Config.rv32imc onlineSComputeImg 0x0008#32 (Int64.ofNat (4 * sw)) =
      some (4, ⟨.LW .x27 { base := .x12, offset := .int64 (Int64.ofNat (4 * j)) }⟩) := by
    simpa using fetchDecode_compute_of_w32 (checkWordSpecs_append_left hSpecs) (i := 0)
      (by simp) rfl (by omega) (by omega)
  have hLwT : fetchDecode Config.rv32imc onlineSComputeImg 0x0008#32 (Int64.ofNat (4 * (sw + 1))) =
      some (4, ⟨.LW .x11 { base := .x10, offset := .int64 (Int64.ofNat (4 * j)) }⟩) := by
    simpa using fetchDecode_compute_of_w32 (checkWordSpecs_append_left hSpecs) (i := 1)
      (by simp) rfl (by omega) (by omega)
  have hRest1 := checkWordSpecs_append_right_eq hSpecs (sw' := sw + 2) rfl
  have hRest2 := checkWordSpecs_append_right_eq hRest1 (sw' := sw + 10) (by simp [wmacWordSpecs])
  have hSw : fetchDecode Config.rv32imc onlineSComputeImg 0x0008#32 (Int64.ofNat (4 * (sw + 10))) =
      some (4, ⟨.SW w0 { base := .x10, offset := .int64 (Int64.ofNat (4 * j)) }⟩) := by
    simpa using fetchDecode_compute_of_w32 (checkWordSpecs_append_left hRest2) (i := 0)
      (by simp) rfl (by omega) (by omega)
  have hRest3 := checkWordSpecs_append_right_eq hRest2 (sw' := sw + 11) (by simp)
  have hRest4 := checkWordSpecs_append_right_eq hRest3 (sw' := sw + 19) (by simp [wmacWordSpecs])
  have hRest5 := checkWordSpecs_append_right_eq hRest4 (sw' := sw + 27) (by simp [wmacWordSpecs])
  have sLwB := ct_step_lw_stack (regs := regs) (st := st) (csrs := csrs) (idx := ⟨bIdx + j, hb⟩)
    (by omega) hLwB (by rw [ha2]; exact stackAddr_add bIdx j hb)
  let r0b := regs.set .x27 (st ⟨bIdx + j, hb⟩)
  have sLwT := ct_step_lw_stack (regs := r0b) (st := st) (csrs := csrs) (idx := ⟨oIdx + j, ho⟩)
    (by omega) hLwT
    (by rw [RegFile.get_set_of_ne regs (by decide), ha0]; exact stackAddr_add oIdx j ho)
  let r1 := r0b.set .x11 (st ⟨oIdx + j, ho⟩)
  obtain ⟨r2, o, c1, sW0, hf2, gr2_w0, gr2_c1, hm0⟩ := ct_wmac_ex (sw := sw + 2)
    (regs := r1) (mem := mkOnlineSMem st) (csrs := csrs) (by omega) (by omega)
    (checkWordSpecs_append_left hRest1)
    ⟨by decide, by decide, f0.1, f0.2.2.2.2.2.2.2.2.2.2.1, f0.2.2.2.2.2.2.2.2.2.2.2.1,
      f0.2.2.2.2.2.2.2.2.2.2.2.2.1, by decide, by decide, by decide, f0.2.2.2.2.2.2.2.2.1.symm,
      by decide, by decide, f0.2.2.2.2.2.2.2.2.1.symm⟩
  have hr2_a0 : r2.get .x10 = 0x0ed0#32 + BitVec.ofNat 32 (4 * oIdx) := by
    rw [hf2 .x10 (by decide) (by decide) (by decide) f0.2.2.2.2.2.2.2.1.symm (by decide),
      RegFile.get_set_of_ne r0b (by decide), RegFile.get_set_of_ne regs (by decide), ha0]
  have sSw := ct_step_sw_stack (regs := r2) (st := st) (csrs := csrs) (idx := ⟨oIdx + j, ho⟩)
    (by omega) hSw (by rw [hr2_a0]; exact stackAddr_add oIdx j ho)
  rw [gr2_w0] at sSw
  let st' := stackSet st ⟨oIdx + j, ho⟩ o
  obtain ⟨r3, w1', c2, sW1, hf3, gr3_w1, gr3_c2, hm1⟩ := ct_wmac_ex (sw := sw + 11)
    (regs := r2) (mem := mkOnlineSMem st') (csrs := csrs) (by omega) (by omega)
    (checkWordSpecs_append_left hRest3)
    ⟨by decide, by decide, f1.1, f1.2.2.2.2.2.2.2.2.2.2.1, f1.2.2.2.2.2.2.2.2.2.2.2.1,
      f1.2.2.2.2.2.2.2.2.2.2.2.2.1, by decide, by decide, by decide, f1.2.2.2.2.2.2.2.2.1.symm,
      by decide, by decide, f1.2.2.2.2.2.2.2.2.1.symm⟩
  obtain ⟨r4, w2', c3, sW2, hf4, gr4_w2, gr4_c3, hm2⟩ := ct_wmac_ex (sw := sw + 19)
    (regs := r3) (mem := mkOnlineSMem st') (csrs := csrs) (by omega) (by omega)
    (checkWordSpecs_append_left hRest4)
    ⟨by decide, by decide, f2.1, f2.2.2.2.2.2.2.2.2.2.2.1, f2.2.2.2.2.2.2.2.2.2.2.2.1,
      f2.2.2.2.2.2.2.2.2.2.2.2.2.1, by decide, by decide, by decide, f2.2.2.2.2.2.2.2.2.1.symm,
      by decide, by decide, f2.2.2.2.2.2.2.2.2.1.symm⟩
  obtain ⟨r5, w3', w4', sW3, hf5, gr5_w3, gr5_w0, hm3⟩ := ct_wmac_ex (sw := sw + 27)
    (regs := r4) (mem := mkOnlineSMem st') (csrs := csrs) (by omega) (by omega) hRest5
    ⟨by decide, by decide, f3.1, f3.2.2.2.2.2.2.2.2.2.2.1, f3.2.2.2.2.2.2.2.2.2.2.2.1,
      f3.2.2.2.2.2.2.2.2.2.2.2.2.1, by decide, by decide, by decide, f3.2.2.2.2.2.2.2.2.1.symm,
      f0.1, f0.2.2.2.2.2.2.2.2.2.2.1, h03⟩
  have hFix : ∀ r : Reg, r ∈ ([.x1, .x2, .x3, .x4, .x8, .x9, .x10, .x12] : List Reg) →
      r1.get r = regs.get r ∧ r2.get r = regs.get r ∧ r3.get r = regs.get r ∧
      r4.get r = regs.get r ∧ r5.get r = regs.get r := fun r hr => by
    have hne : r ≠ .x11 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x27 ∧
        r ≠ w0 ∧ r ≠ w1 ∧ r ≠ w2 ∧ r ≠ w3 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
      all_goals first
        | exact f0.2.1.symm | exact f0.2.2.1.symm | exact f0.2.2.2.1.symm | exact f0.2.2.2.2.1.symm
        | exact f0.2.2.2.2.2.1.symm | exact f0.2.2.2.2.2.2.1.symm | exact f0.2.2.2.2.2.2.2.1.symm
        | exact f0.2.2.2.2.2.2.2.2.2.1.symm
        | exact f1.2.1.symm | exact f1.2.2.1.symm | exact f1.2.2.2.1.symm | exact f1.2.2.2.2.1.symm
        | exact f1.2.2.2.2.2.1.symm | exact f1.2.2.2.2.2.2.1.symm | exact f1.2.2.2.2.2.2.2.1.symm
        | exact f1.2.2.2.2.2.2.2.2.2.1.symm
        | exact f2.2.1.symm | exact f2.2.2.1.symm | exact f2.2.2.2.1.symm | exact f2.2.2.2.2.1.symm
        | exact f2.2.2.2.2.2.1.symm | exact f2.2.2.2.2.2.2.1.symm | exact f2.2.2.2.2.2.2.2.1.symm
        | exact f2.2.2.2.2.2.2.2.2.2.1.symm
        | exact f3.2.1.symm | exact f3.2.2.1.symm | exact f3.2.2.2.1.symm | exact f3.2.2.2.2.1.symm
        | exact f3.2.2.2.2.2.1.symm | exact f3.2.2.2.2.2.2.1.symm | exact f3.2.2.2.2.2.2.2.1.symm
        | exact f3.2.2.2.2.2.2.2.2.2.1.symm
    have e1 : r1.get r = regs.get r :=
      (RegFile.get_set_of_ne r0b hne.1.symm _).trans
        (RegFile.get_set_of_ne regs hne.2.2.2.2.1.symm _)
    have e2 : r2.get r = regs.get r :=
      (hf2 r hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.2.1 hne.1).trans e1
    have e3 : r3.get r = regs.get r :=
      (hf3 r hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.2.2.1 hne.1).trans e2
    have e4 : r4.get r = regs.get r :=
      (hf4 r hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.2.2.2.1 hne.1).trans e3
    have e5 : r5.get r = regs.get r :=
      (hf5 r hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.2.2.2.2 hne.2.2.2.2.2.1).trans e4
    exact ⟨e1, e2, e3, e4, e5⟩
  have hx1 : r1.get .x27 = st ⟨bIdx + j, hb⟩ :=
    (RegFile.get_set_of_ne r0b (by decide) _).trans (RegFile.get_set_same regs (by decide) _)
  have ht1 : r1.get .x11 = st ⟨oIdx + j, ho⟩ := RegFile.get_set_same r0b (by decide) _
  have hx2 : r2.get .x27 = st ⟨bIdx + j, hb⟩ :=
    (hf2 .x27 (by decide) (by decide) (by decide)
      f0.2.2.2.2.2.2.2.2.2.2.2.2.2.symm (by decide)).trans hx1
  have hx3 : r3.get .x27 = st ⟨bIdx + j, hb⟩ :=
    (hf3 .x27 (by decide) (by decide) (by decide)
      f1.2.2.2.2.2.2.2.2.2.2.2.2.2.symm (by decide)).trans hx2
  have hx4 : r4.get .x27 = st ⟨bIdx + j, hb⟩ :=
    (hf4 .x27 (by decide) (by decide) (by decide)
      f2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm (by decide)).trans hx3
  have hw0_1 : r1.get w0 = regs.get w0 :=
    (RegFile.get_set_of_ne r0b f0.2.2.2.2.2.2.2.2.1.symm _).trans
      (RegFile.get_set_of_ne regs f0.2.2.2.2.2.2.2.2.2.2.2.2.2.symm _)
  have hw1_2 : r2.get w1 = regs.get w1 :=
    (hf2 w1 f1.2.2.2.2.2.2.2.2.2.2.1 f1.2.2.2.2.2.2.2.2.2.2.2.1 f1.2.2.2.2.2.2.2.2.2.2.2.2.1
      h01.symm f1.2.2.2.2.2.2.2.2.1).trans
    ((RegFile.get_set_of_ne r0b f1.2.2.2.2.2.2.2.2.1.symm _).trans
      (RegFile.get_set_of_ne regs f1.2.2.2.2.2.2.2.2.2.2.2.2.2.symm _))
  have hw2_3 : r3.get w2 = regs.get w2 :=
    (hf3 w2 f2.2.2.2.2.2.2.2.2.2.2.1 f2.2.2.2.2.2.2.2.2.2.2.2.1 f2.2.2.2.2.2.2.2.2.2.2.2.2.1
      h12.symm f2.2.2.2.2.2.2.2.2.1).trans
    ((hf2 w2 f2.2.2.2.2.2.2.2.2.2.2.1 f2.2.2.2.2.2.2.2.2.2.2.2.1 f2.2.2.2.2.2.2.2.2.2.2.2.2.1
      h02.symm f2.2.2.2.2.2.2.2.2.1).trans
    ((RegFile.get_set_of_ne r0b f2.2.2.2.2.2.2.2.2.1.symm _).trans
      (RegFile.get_set_of_ne regs f2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm _)))
  have hw3_4 : r4.get w3 = regs.get w3 :=
    (hf4 w3 f3.2.2.2.2.2.2.2.2.2.2.1 f3.2.2.2.2.2.2.2.2.2.2.2.1 f3.2.2.2.2.2.2.2.2.2.2.2.2.1
      h23.symm f3.2.2.2.2.2.2.2.2.1).trans
    ((hf3 w3 f3.2.2.2.2.2.2.2.2.2.2.1 f3.2.2.2.2.2.2.2.2.2.2.2.1 f3.2.2.2.2.2.2.2.2.2.2.2.2.1
      h13.symm f3.2.2.2.2.2.2.2.2.1).trans
    ((hf2 w3 f3.2.2.2.2.2.2.2.2.2.2.1 f3.2.2.2.2.2.2.2.2.2.2.2.1 f3.2.2.2.2.2.2.2.2.2.2.2.2.1
      h03.symm f3.2.2.2.2.2.2.2.2.1).trans
    ((RegFile.get_set_of_ne r0b f3.2.2.2.2.2.2.2.2.1.symm _).trans
      (RegFile.get_set_of_ne regs f3.2.2.2.2.2.2.2.2.2.2.2.2.2.symm _))))
  have gr5_w1 : r5.get w1 = w1' :=
    (hf5 w1 f1.2.2.2.2.2.2.2.2.2.2.1 f1.2.2.2.2.2.2.2.2.2.2.2.1 f1.2.2.2.2.2.2.2.2.2.2.2.2.1
      h13 h01.symm).trans
    ((hf4 w1 f1.2.2.2.2.2.2.2.2.2.2.1 f1.2.2.2.2.2.2.2.2.2.2.2.1 f1.2.2.2.2.2.2.2.2.2.2.2.2.1
      h12 f1.2.2.2.2.2.2.2.2.1).trans gr3_w1)
  have gr5_w2 : r5.get w2 = w2' :=
    (hf5 w2 f2.2.2.2.2.2.2.2.2.2.2.1 f2.2.2.2.2.2.2.2.2.2.2.2.1 f2.2.2.2.2.2.2.2.2.2.2.2.2.1
      h23 h02.symm).trans gr4_w2
  refine ⟨r5, o, w1', w2', w3', w4', ?_, fun r hr => (hFix r hr).2.2.2.2,
    gr5_w1, gr5_w2, gr5_w3, gr5_w0, ?_⟩
  · rw [show 4 * sw + 4 = 4 * (sw + 1) by omega] at sLwB
    rw [show 4 * (sw + 1) + 4 = 4 * (sw + 2) by omega] at sLwT
    rw [show sw + 2 + 8 = sw + 10 by omega] at sW0
    rw [show 4 * (sw + 10) + 4 = 4 * (sw + 11) by omega] at sSw
    rw [show sw + 11 + 8 = sw + 19 by omega] at sW1
    rw [show sw + 19 + 8 = sw + 27 by omega] at sW2
    rw [show sw + 27 + 8 = sw + 35 by omega] at sW3
    simpa [p2StepLeak, List.append_assoc] using
      (((((sLwB.trans sLwT).trans sW0).trans sSw).trans sW1).trans sW2).trans sW3
  · rw [hw0_1, (hFix .x8 (by simp)).1, hx1, ht1] at hm0
    rw [hw1_2, (hFix .x9 (by simp)).2.1, hx2, gr2_c1] at hm1
    rw [hw2_3, (hFix .x3 (by simp)).2.2.1, hx3, gr3_c2] at hm2
    rw [hw3_4, (hFix .x4 (by simp)).2.2.2.1, hx4, gr4_c3] at hm3
    exact p2_step_alg hm0 hm1 hm2 hm3

/-- **Headline (`p2_4x` Specification, `0x0204..0x0440`):**
Accumulates 4 words of `w + t[0..3] + a[0..3] * b[0..3]`, updating `oIdx..oIdx+3` in place,
leaving the upper 4 words in `(t0, t1, t2, x26)`, advancing `a0 += 16`, `a2 += 16`, and returning
to `ra`. -/
theorem p2_4x_spec {oIdx bIdx : Nat} {ra : BitVec 32}
    {regs : RegFile 32} {st : Fin 76 → BitVec 32} {csrs : CsrFile 32}
    (ho : oIdx + 4 ≤ 76) (hb : bIdx + 4 ≤ 76)
    (hdisj : oIdx + 4 ≤ bIdx ∨ bIdx + 4 ≤ oIdx)
    (hra : regs.get .x1 = ra) (hraEven : ra.toNat % 2 = 0)
    (ha0 : regs.get .x10 = 0x0ed0#32 + BitVec.ofNat 32 (4 * oIdx))
    (ha2 : regs.get .x12 = 0x0ed0#32 + BitVec.ofNat 32 (4 * bIdx)) :
    ∃ (regs' : RegFile 32) (st' : Fin 76 → BitVec 32),
      CtReach onlineSComputeImg 0x0008#32
        ⟨⟨regs, mkOnlineSMem st, csrs⟩, Int64.ofNat 0x0204⟩
        ⟨⟨regs', mkOnlineSMem st', csrs⟩, Int64.ofBitVec (ra.zeroExtend 64)⟩
        (p2_4x_leak oIdx bIdx ra) ∧
      (∀ r : Reg, r ∈ ([.x1, .x2, .x3, .x4, .x8, .x9] : List Reg) → regs'.get r = regs.get r) ∧
      regs'.get .x10 = 0x0ed0#32 + BitVec.ofNat 32 (4 * (oIdx + 4)) ∧
      regs'.get .x12 = 0x0ed0#32 + BitVec.ofNat 32 (4 * (bIdx + 4)) ∧
      (∀ i : Fin 76, ¬(oIdx ≤ i.val ∧ i.val < oIdx + 4) → st' i = st i) ∧
      evalWords32 (stackSlice st' oIdx 4 ho) +
          2 ^ 128 * evalWords32 [regs'.get .x5, regs'.get .x6, regs'.get .x7, regs'.get .x26] =
        evalWords32 [regs.get .x5, regs.get .x6, regs.get .x7, regs.get .x26] +
        evalWords32 (stackSlice st oIdx 4 ho) +
        evalWords32 [regs.get .x8, regs.get .x9, regs.get .x3, regs.get .x4] *
          evalWords32 (stackSlice st bIdx 4 hb) := by
  have hS := p2_4x_words_ok
  unfold p2_4x_specs at hS
  simp only [List.append_assoc] at hS
  have hs0 := checkWordSpecs_append_left hS
  have hr1 := checkWordSpecs_append_right_eq hS (sw' := 164)
    (by simp [p2StepWordSpecs, wmacWordSpecs])
  have hs1 := checkWordSpecs_append_left hr1
  have hr2 := checkWordSpecs_append_right_eq hr1 (sw' := 199)
    (by simp [p2StepWordSpecs, wmacWordSpecs])
  have hs2 := checkWordSpecs_append_left hr2
  have hr3 := checkWordSpecs_append_right_eq hr2 (sw' := 234)
    (by simp [p2StepWordSpecs, wmacWordSpecs])
  have hs3 := checkWordSpecs_append_left hr3
  have hTail' := checkWordSpecs_append_right_eq hr3 (sw' := 269)
    (by simp [p2StepWordSpecs, wmacWordSpecs])
  obtain ⟨r1, o0, w1_1, w2_1, w3_1, w4_1, c0, hf0, g1_6, g1_7, g1_26, g1_5, hm0⟩ :=
    ct_p2_step (sw := 129) (j := 0) (oIdx := oIdx) (bIdx := bIdx)
      (w0 := .x5) (w1 := .x6) (w2 := .x7) (w3 := .x26) (regs := regs) (st := st) (csrs := csrs)
      (by omega) (by omega) (by omega) (by omega) (by simp) hs0 ha0 ha2
  let st1 := stackSet st ⟨oIdx + 0, by omega⟩ o0
  obtain ⟨r2, o1, w1_2, w2_2, w3_2, w4_2, c1, hf1, g2_7, g2_26, g2_5, g2_6, hm1⟩ :=
    ct_p2_step (sw := 164) (j := 1) (oIdx := oIdx) (bIdx := bIdx)
      (w0 := .x6) (w1 := .x7) (w2 := .x26) (w3 := .x5) (regs := r1) (st := st1) (csrs := csrs)
      (by omega) (by omega) (by omega) (by omega) (by simp) hs1
      (by rw [hf0 .x10 (by simp), ha0]) (by rw [hf0 .x12 (by simp), ha2])
  let st2 := stackSet st1 ⟨oIdx + 1, by omega⟩ o1
  obtain ⟨r3, o2, w1_3, w2_3, w3_3, w4_3, c2, hf2, g3_26, g3_5, g3_6, g3_7, hm2⟩ :=
    ct_p2_step (sw := 199) (j := 2) (oIdx := oIdx) (bIdx := bIdx)
      (w0 := .x7) (w1 := .x26) (w2 := .x5) (w3 := .x6) (regs := r2) (st := st2) (csrs := csrs)
      (by omega) (by omega) (by omega) (by omega) (by simp) hs2
      (by rw [hf1 .x10 (by simp), hf0 .x10 (by simp), ha0])
      (by rw [hf1 .x12 (by simp), hf0 .x12 (by simp), ha2])
  let st3 := stackSet st2 ⟨oIdx + 2, by omega⟩ o2
  obtain ⟨r4, o3, w1_4, w2_4, w3_4, w4_4, c3, hf3, g4_5, g4_6, g4_7, g4_26, hm3⟩ :=
    ct_p2_step (sw := 234) (j := 3) (oIdx := oIdx) (bIdx := bIdx)
      (w0 := .x26) (w1 := .x5) (w2 := .x6) (w3 := .x7) (regs := r3) (st := st3) (csrs := csrs)
      (by omega) (by omega) (by omega) (by omega) (by simp) hs3
      (by rw [hf2 .x10 (by simp), hf1 .x10 (by simp), hf0 .x10 (by simp), ha0])
      (by rw [hf2 .x12 (by simp), hf1 .x12 (by simp), hf0 .x12 (by simp), ha2])
  let st4 := stackSet st3 ⟨oIdx + 3, by omega⟩ o3
  have hAdd0 := fetchDecode_compute_of_w32 hTail' (i := 0) (by decide) rfl (by omega) (by omega)
  have hAdd2 := fetchDecode_compute_of_w32 hTail' (i := 1) (by decide) rfl (by omega) (by omega)
  have hRet := fetchDecode_compute_of_w32 hTail' (i := 2) (by decide) rfl (by omega) (by omega)
  have hr4_a0 : r4.get .x10 = 0x0ed0#32 + BitVec.ofNat 32 (4 * oIdx) := by
    rw [hf3 .x10 (by simp), hf2 .x10 (by simp), hf1 .x10 (by simp), hf0 .x10 (by simp), ha0]
  have hr4_a2 : r4.get .x12 = 0x0ed0#32 + BitVec.ofNat 32 (4 * bIdx) := by
    rw [hf3 .x12 (by simp), hf2 .x12 (by simp), hf1 .x12 (by simp), hf0 .x12 (by simp), ha2]
  have hr4_ra : r4.get .x1 = ra := by
    rw [hf3 .x1 (by simp), hf2 .x1 (by simp), hf1 .x1 (by simp), hf0 .x1 (by simp), hra]
  let a0' := 0x0ed0#32 + BitVec.ofNat 32 (4 * (oIdx + 4))
  let a2' := 0x0ed0#32 + BitVec.ofNat 32 (4 * (bIdx + 4))
  have sAdd0 := ct_step_imm (d := ⟨r4, mkOnlineSMem st4, csrs⟩) (v := a0') (by omega) hAdd0
    (Or.inl ⟨.x10, 16, rfl, by
      rw [hr4_a0]
      have h1 := stackAddr_add_imm oIdx 16 (by omega)
      simpa [a0', Nat.mul_add] using h1.symm⟩)
  let r5 := r4.set .x10 a0'
  have sAdd2 := ct_step_imm (d := ⟨r5, mkOnlineSMem st4, csrs⟩) (v := a2') (by omega) hAdd2
    (Or.inl ⟨.x12, 16, rfl, by
      dsimp only [r5]
      rw [RegFile.get_set_of_ne _ (by decide : Reg.x10 ≠ .x12), hr4_a2]
      have h1 := stackAddr_add_imm bIdx 16 (by omega)
      simpa [a2', Nat.mul_add] using h1.symm⟩)
  let r6 := r5.set .x12 a2'
  have sRet := ct_step_ret (d := ⟨r6, mkOnlineSMem st4, csrs⟩) (ra := ra) (by omega) hraEven hRet
    (by
      dsimp only [r6, r5]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hr4_ra])
  refine ⟨r6, st4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [p2_4x_leak, List.append_assoc, st1, st2, st3, st4, r5, r6] using
      (((((c0.trans c1).trans c2).trans c3).trans sAdd0).trans sAdd2).trans sRet
  · intro r hr
    have hrNe : r ≠ .x10 ∧ r ≠ .x12 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hr8 : r ∈ ([.x1, .x2, .x3, .x4, .x8, .x9, .x10, .x12] : List Reg) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      grind
    dsimp only [r6, r5]
    rw [RegFile.get_set_of_ne _ hrNe.2.symm, RegFile.get_set_of_ne _ hrNe.1.symm,
      hf3 r hr8, hf2 r hr8, hf1 r hr8, hf0 r hr8]
  · simp [r6, r5, RegFile.get_set_same, RegFile.get_set_of_ne, a0']
  · simp [r6, RegFile.get_set_same, a2']
  · intro i hi
    simp only [st4, st3, st2, st1]
    repeat (rw [stackSet_ne _ (by simp only [ne_eq, Fin.ext_iff]; omega)])
  · have hO : stackSlice st4 oIdx 4 ho = [o0, o1, o2, o3] := by
      apply List.ext_getElem (by simp [stackSlice_length])
      intro k hk _
      rw [stackSlice_length] at hk
      rw [stackSlice_getElem _ _ _ _ hk]
      have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;>
        simp [st4, st3, st2, st1, stackSet, Fin.ext_iff] <;> omega
    have hT : stackSlice st oIdx 4 ho =
        [st ⟨oIdx + 0, by omega⟩, st ⟨oIdx + 1, by omega⟩,
         st ⟨oIdx + 2, by omega⟩, st ⟨oIdx + 3, by omega⟩] := by
      apply List.ext_getElem (by simp [stackSlice_length])
      intro k hk _
      rw [stackSlice_length] at hk
      rw [stackSlice_getElem _ _ _ _ hk]
      have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;> rfl
    have hB : stackSlice st bIdx 4 hb =
        [st ⟨bIdx + 0, by omega⟩, st ⟨bIdx + 1, by omega⟩,
         st ⟨bIdx + 2, by omega⟩, st ⟨bIdx + 3, by omega⟩] := by
      apply List.ext_getElem (by simp [stackSlice_length])
      intro k hk _
      rw [stackSlice_length] at hk
      rw [stackSlice_getElem _ _ _ _ hk]
      have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;> rfl
    have hst1b : st1 ⟨bIdx + 1, by omega⟩ = st ⟨bIdx + 1, by omega⟩ :=
      stackSet_ne st (by simp only [ne_eq, Fin.ext_iff]; omega) o0
    have hst1o : st1 ⟨oIdx + 1, by omega⟩ = st ⟨oIdx + 1, by omega⟩ :=
      stackSet_ne st (by simp only [ne_eq, Fin.ext_iff]; omega) o0
    have hst2b : st2 ⟨bIdx + 2, by omega⟩ = st ⟨bIdx + 2, by omega⟩ := by
      simp only [st2, st1]
      repeat (rw [stackSet_ne _ (by simp only [ne_eq, Fin.ext_iff]; omega)])
    have hst2o : st2 ⟨oIdx + 2, by omega⟩ = st ⟨oIdx + 2, by omega⟩ := by
      simp only [st2, st1]
      repeat (rw [stackSet_ne _ (by simp only [ne_eq, Fin.ext_iff]; omega)])
    have hst3b : st3 ⟨bIdx + 3, by omega⟩ = st ⟨bIdx + 3, by omega⟩ := by
      simp only [st3, st2, st1]
      repeat (rw [stackSet_ne _ (by simp only [ne_eq, Fin.ext_iff]; omega)])
    have hst3o : st3 ⟨oIdx + 3, by omega⟩ = st ⟨oIdx + 3, by omega⟩ := by
      simp only [st3, st2, st1]
      repeat (rw [stackSet_ne _ (by simp only [ne_eq, Fin.ext_iff]; omega)])
    have hFixA : ∀ r : Reg, r ∈ ([.x8, .x9, .x3, .x4] : List Reg) →
        r1.get r = regs.get r ∧ r2.get r = regs.get r ∧ r3.get r = regs.get r := fun r hr => by
      have hr8 : r ∈ ([.x1, .x2, .x3, .x4, .x8, .x9, .x10, .x12] : List Reg) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; grind
      exact ⟨hf0 r hr8, (hf1 r hr8).trans (hf0 r hr8),
        (hf2 r hr8).trans ((hf1 r hr8).trans (hf0 r hr8))⟩
    have hr6w : r6.get .x5 = w1_4 ∧ r6.get .x6 = w2_4 ∧ r6.get .x7 = w3_4 ∧ r6.get .x26 = w4_4 := by
      dsimp only [r6, r5]
      exact
        ⟨by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), g4_5],
         by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), g4_6],
         by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), g4_7],
         by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), g4_26]⟩
    rw [hO, hT, hB, hr6w.1, hr6w.2.1, hr6w.2.2.1, hr6w.2.2.2]
    exact p2_4x_alg hm0
      (by simpa [g1_6, g1_7, g1_26, g1_5, hst1b, hst1o,
        (hFixA .x8 (by simp)).1, (hFixA .x9 (by simp)).1,
        (hFixA .x3 (by simp)).1, (hFixA .x4 (by simp)).1] using hm1)
      (by simpa [g2_7, g2_26, g2_5, g2_6, hst2b, hst2o,
        (hFixA .x8 (by simp)).2.1, (hFixA .x9 (by simp)).2.1,
        (hFixA .x3 (by simp)).2.1, (hFixA .x4 (by simp)).2.1] using hm2)
      (by simpa [g3_26, g3_5, g3_6, g3_7, hst3b, hst3o,
        (hFixA .x8 (by simp)).2.2, (hFixA .x9 (by simp)).2.2,
        (hFixA .x3 (by simp)).2.2, (hFixA .x4 (by simp)).2.2] using hm3)

/-! ## 4. `mul_8x8_mac` (`0x0440..0x04e0`) Specification -/

noncomputable def mul_8x8_mac_specs : List WordSpec :=
  [ .w32 ⟨.SW .x1 { base := .x2, offset := .int64 292 }⟩
  , .w32 ⟨.SW .x11 { base := .x2, offset := .int64 296 }⟩
  , .w32 ⟨.SW .x12 { base := .x2, offset := .int64 300 }⟩
  , .w32 ⟨.ADDI .x10 .x2 (.int64 0)⟩
  , .w32 ⟨.LW .x8 { base := .x11, offset := .int64 0 }⟩
  , .w32 ⟨.LW .x9 { base := .x11, offset := .int64 4 }⟩
  , .w32 ⟨.LW .x3 { base := .x11, offset := .int64 8 }⟩
  , .w32 ⟨.LW .x4 { base := .x11, offset := .int64 12 }⟩
  , .w32 ⟨.ADDI .x5 .x0 (.int64 0)⟩
  , .w32 ⟨.ADDI .x6 .x0 (.int64 0)⟩
  , .w32 ⟨.ADDI .x7 .x0 (.int64 0)⟩
  , .w32 ⟨.ADDI .x26 .x0 (.int64 0)⟩
  , .w32 ⟨.BNE .x14 .x0 (.int64 16)⟩
  , .w32 ⟨.JAL .x1 (.int64 (-1132))⟩
  , .w32 ⟨.JAL .x1 (.int64 (-1136))⟩
  , .w32 ⟨.JAL .x0 (.int64 12)⟩
  , .w32 ⟨.JAL .x1 (.int64 (-636))⟩
  , .w32 ⟨.JAL .x1 (.int64 (-640))⟩
  , .w32 ⟨.SW .x5 { base := .x10, offset := .int64 0 }⟩
  , .w32 ⟨.SW .x6 { base := .x10, offset := .int64 4 }⟩
  , .w32 ⟨.SW .x7 { base := .x10, offset := .int64 8 }⟩
  , .w32 ⟨.SW .x26 { base := .x10, offset := .int64 12 }⟩
  , .w32 ⟨.LW .x11 { base := .x2, offset := .int64 296 }⟩
  , .w32 ⟨.LW .x12 { base := .x2, offset := .int64 300 }⟩
  , .w16 ⟨.LW .x8 { base := .x11, offset := .int64 16 }⟩
         ⟨.LW .x9 { base := .x11, offset := .int64 20 }⟩
  , .w32 ⟨.LW .x3 { base := .x11, offset := .int64 24 }⟩
  , .w32 ⟨.LW .x4 { base := .x11, offset := .int64 28 }⟩
  , .w32 ⟨.ADDI .x5 .x0 (.int64 0)⟩
  , .w32 ⟨.ADDI .x6 .x0 (.int64 0)⟩
  , .w32 ⟨.ADDI .x7 .x0 (.int64 0)⟩
  , .w32 ⟨.ADDI .x26 .x0 (.int64 0)⟩
  , .w32 ⟨.ADDI .x10 .x2 (.int64 16)⟩
  , .w32 ⟨.JAL .x1 (.int64 (-700))⟩
  , .w32 ⟨.JAL .x1 (.int64 (-704))⟩
  , .w32 ⟨.SW .x5 { base := .x10, offset := .int64 0 }⟩
  , .w32 ⟨.SW .x6 { base := .x10, offset := .int64 4 }⟩
  , .w32 ⟨.SW .x7 { base := .x10, offset := .int64 8 }⟩
  , .w32 ⟨.SW .x26 { base := .x10, offset := .int64 12 }⟩
  , .w32 ⟨.LW .x1 { base := .x2, offset := .int64 292 }⟩
  , .w16 ⟨.JALR .x0 .x1 (.int64 0)⟩ ⟨.ADDI .x0 .x0 (.int64 0)⟩ ]

theorem mul_8x8_mac_words_ok : checkWordSpecs 272 mul_8x8_mac_specs = true := by decide +kernel

/-- Exact public leak trace of `mul_8x8_mac`, parameterized solely by `(aIdx, bIdx, mode, ra)`. -/
noncomputable def mul_8x8_mac_leak (aIdx bIdx : Nat) (mode : Bool) (ra : BitVec 32) :
    LeakTrace 32 :=
  [ .fetch 0x440#32 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * 73)) .W32
  , .fetch 0x444#32 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * 74)) .W32
  , .fetch 0x448#32 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * 75)) .W32
  , .fetch 0x44c#32 4
  , .fetch 0x450#32 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * aIdx)) .W32
  , .fetch 0x454#32 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * (aIdx + 1))) .W32
  , .fetch 0x458#32 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * (aIdx + 2))) .W32
  , .fetch 0x45c#32 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * (aIdx + 3))) .W32
  , .fetch 0x460#32 4, .fetch 0x464#32 4, .fetch 0x468#32 4, .fetch 0x46c#32 4
  , .fetch 0x470#32 4, .branch mode ] ++
  (if mode then
    [ .fetch 0x480#32 4, .jump ] ++ p2_4x_leak 0 bIdx 0x484#32 ++
    [ .fetch 0x484#32 4, .jump ] ++ p2_4x_leak 4 (bIdx + 4) 0x488#32
  else
    [ .fetch 0x474#32 4, .jump ] ++ p1_4x_leak 0 bIdx 0x478#32 ++
    [ .fetch 0x478#32 4, .jump ] ++ p1_4x_leak 4 (bIdx + 4) 0x47c#32 ++
    [ .fetch 0x47c#32 4, .jump ]) ++
  [ .fetch 0x488#32 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * 8)) .W32
  , .fetch 0x48c#32 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * 9)) .W32
  , .fetch 0x490#32 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * 10)) .W32
  , .fetch 0x494#32 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * 11)) .W32
  , .fetch 0x498#32 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 74)) .W32
  , .fetch 0x49c#32 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 75)) .W32
  , .fetch 0x4a0#32 2, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * (aIdx + 4))) .W32
  , .fetch 0x4a2#32 2, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * (aIdx + 5))) .W32
  , .fetch 0x4a4#32 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * (aIdx + 6))) .W32
  , .fetch 0x4a8#32 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * (aIdx + 7))) .W32
  , .fetch 0x4ac#32 4, .fetch 0x4b0#32 4, .fetch 0x4b4#32 4, .fetch 0x4b8#32 4
  , .fetch 0x4bc#32 4
  , .fetch 0x4c0#32 4, .jump ] ++ p2_4x_leak 4 bIdx 0x4c4#32 ++
  [ .fetch 0x4c4#32 4, .jump ] ++ p2_4x_leak 8 (bIdx + 4) 0x4c8#32 ++
  [ .fetch 0x4c8#32 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * 12)) .W32
  , .fetch 0x4cc#32 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * 13)) .W32
  , .fetch 0x4d0#32 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * 14)) .W32
  , .fetch 0x4d4#32 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * 15)) .W32
  , .fetch 0x4d8#32 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 73)) .W32
  , .fetch 0x4dc#32 2, .jalr ra ]

/-- Setting 4 consecutive slots `[off..off+3]` sets `stackSlice st off 4` to `[v0, v1, v2, v3]`. -/
theorem stackSlice_set4 (st : Fin 76 → BitVec 32) (off : Nat) (h : off + 4 ≤ 76)
    (v0 v1 v2 v3 : BitVec 32) :
    stackSlice (stackSet (stackSet (stackSet (stackSet st ⟨off, by omega⟩ v0)
      ⟨off + 1, by omega⟩ v1) ⟨off + 2, by omega⟩ v2) ⟨off + 3, by omega⟩ v3) off 4 h =
      [v0, v1, v2, v3] := by
  apply List.ext_getElem (by simp [stackSlice_length])
  intro k hk _
  rw [stackSlice_length] at hk
  rw [stackSlice_getElem _ _ _ _ hk]
  have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl
  · rw [stackSet_ne _ (by simp [Fin.ext_iff]), stackSet_ne _ (by simp [Fin.ext_iff]),
      stackSet_ne _ (by simp [Fin.ext_iff]),
      show (⟨off + 0, by omega⟩ : Fin 76) = ⟨off, by omega⟩ from Fin.ext (Nat.add_zero off),
      stackSet_same]; rfl
  · rw [stackSet_ne _ (by simp [Fin.ext_iff]), stackSet_ne _ (by simp [Fin.ext_iff]),
      stackSet_same]; rfl
  · rw [stackSet_ne _ (by simp [Fin.ext_iff]), stackSet_same]; rfl
  · rw [stackSet_same]; rfl

/-- Helper: concatenate two 4-word `stackSlice`s into an 8-word `stackSlice`. -/
theorem stackSlice_split8 (st : Fin 76 → BitVec 32) (off : Nat) (h : off + 8 ≤ 76) :
    stackSlice st off 8 h =
      stackSlice st off 4 (by omega) ++ stackSlice st (off + 4) 4 (by omega) := by
  apply List.ext_getElem (by simp [stackSlice_length])
  intro i hi _
  rw [stackSlice_length] at hi
  rw [stackSlice_getElem _ _ _ _ hi]
  by_cases h4 : i < 4
  · rw [List.getElem_append_left (by rw [stackSlice_length]; omega), stackSlice_getElem _ _ _ _ h4]
  · rw [List.getElem_append_right (by rw [stackSlice_length]; omega),
      stackSlice_getElem _ _ _ _ (by rw [stackSlice_length]; omega)]
    congr 1; simp only [Fin.ext_iff, stackSlice_length]; omega

/-- Helper: split a 16-word `stackSlice` at `0` into four 4-word `stackSlice`s. -/
theorem evalWords32_stackSlice16 (st : Fin 76 → BitVec 32) :
    evalWords32 (stackSlice st 0 16 (by decide)) =
      evalWords32 (stackSlice st 0 4 (by decide)) +
      2 ^ 128 * (evalWords32 (stackSlice st 4 4 (by decide)) +
        2 ^ 128 * (evalWords32 (stackSlice st 8 4 (by decide)) +
          2 ^ 128 * evalWords32 (stackSlice st 12 4 (by decide)))) := by
  have h16 : stackSlice st 0 16 (by decide) =
      stackSlice st 0 8 (by decide) ++ stackSlice st 8 8 (by decide) := by
    apply List.ext_getElem (by simp [stackSlice_length])
    intro i hi _
    rw [stackSlice_length] at hi
    rw [stackSlice_getElem _ _ _ _ hi]
    by_cases h8 : i < 8
    · rw [List.getElem_append_left (by rw [stackSlice_length]; omega),
        stackSlice_getElem _ _ _ _ h8]
    · rw [List.getElem_append_right (by rw [stackSlice_length]; omega),
        stackSlice_getElem _ _ _ _ (by rw [stackSlice_length]; omega)]
      congr 1; simp only [Fin.ext_iff, stackSlice_length]; omega
  rw [h16, stackSlice_split8 st 0 (by decide), stackSlice_split8 st 8 (by decide)]
  simp only [evalWords32_append, stackSlice_length]
  grind

/-- Extracted Pass-1 helper (`mode = false` 2×`p1_4x` or `mode = true` 2×`p2_4x`) for
`mul_8x8_mac_spec`, keeping every declaration well below 450 LOC. -/
private theorem mul_8x8_mac_pass1_body {aIdx bIdx : Nat} {mode : Bool}
    {r11 : RegFile 32} {st st3 : Fin 76 → BitVec 32} {csrs : CsrFile 32}
    (haLo : 16 ≤ aIdx) (haHi : aIdx + 8 ≤ 73) (hbLo : 16 ≤ bIdx) (hbHi : bIdx + 8 ≤ 73)
    (hfd : ∀ (i : Nat) (hi : i < mul_8x8_mac_specs.length) (ins : Instr),
      mul_8x8_mac_specs[i] = .w32 ins →
      fetchDecode Config.rv32imc onlineSComputeImg 0x0008#32 (Int64.ofNat (4 * (272 + i))) =
        some (4, ins))
    (st3_eq : ∀ i : Fin 76, i.val < 73 → st3 i = st i)
    (hr11_sp : r11.get .x2 = 0x0ed0#32)
    (hr11_a0 : r11.get .x10 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 0))
    (hr11_a2 : r11.get .x12 = 0x0ed0#32 + BitVec.ofNat 32 (4 * bIdx))
    (hr11_w : r11.get .x5 = 0#32 ∧ r11.get .x6 = 0#32 ∧
      r11.get .x7 = 0#32 ∧ r11.get .x26 = 0#32)
    (hr11_a : evalWords32 [r11.get .x8, r11.get .x9, r11.get .x3, r11.get .x4] =
      evalWords32 (stackSlice st aIdx 4 (by omega))) :
    ∃ (rP1 : RegFile 32) (stP1 : Fin 76 → BitVec 32),
      CtReach onlineSComputeImg 0x0008#32
        ⟨⟨r11, mkOnlineSMem st3, csrs⟩, Int64.ofNat (if mode then 0x480 else 0x474)⟩
        ⟨⟨rP1, mkOnlineSMem stP1, csrs⟩, Int64.ofNat 0x488⟩
        (if mode then
          [ .fetch 0x480#32 4, .jump ] ++ p2_4x_leak 0 bIdx 0x484#32 ++
          [ .fetch 0x484#32 4, .jump ] ++ p2_4x_leak 4 (bIdx + 4) 0x488#32
        else
          [ .fetch 0x474#32 4, .jump ] ++ p1_4x_leak 0 bIdx 0x478#32 ++
          [ .fetch 0x478#32 4, .jump ] ++ p1_4x_leak 4 (bIdx + 4) 0x47c#32 ++
          [ .fetch 0x47c#32 4, .jump ]) ∧
      rP1.get .x2 = 0x0ed0#32 ∧
      rP1.get .x10 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 8) ∧
      (∀ i : Fin 76, 8 ≤ i.val → stP1 i = st3 i) ∧
      evalWords32 (stackSlice stP1 0 4 (by decide)) +
          2 ^ 128 * (evalWords32 (stackSlice stP1 4 4 (by decide)) +
            2 ^ 128 * evalWords32 [rP1.get .x5, rP1.get .x6, rP1.get .x7, rP1.get .x26]) =
        (if mode then evalWords32 (stackSlice st 0 8 (by decide)) else 0) +
        evalWords32 (stackSlice st aIdx 4 (by omega)) *
          evalWords32 (stackSlice st bIdx 8 (by omega)) := by
  have _ := haLo
  cases mode
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    have sj1 := ct_step_jal (d := ⟨r11, mkOnlineSMem st3, csrs⟩) (tgt := 0x0008)
      (by omega) (by decide) (by decide) (hfd 13 (by decide) _ rfl) (by decide)
    obtain ⟨rA, stA, cA, hfA, ga0A, ga2A, hstA, hmA⟩ :=
      p1_4x_spec (oIdx := 0) (bIdx := bIdx) (ra := 0x478#32)
        (regs := r11.set .x1 0x478#32) (st := st3) (csrs := csrs)
        (by decide) (by omega) (Or.inl (by omega))
        (RegFile.get_set_same _ (by decide) _) (by decide)
        (by rw [RegFile.get_set_of_ne _ (by decide)]; exact hr11_a0)
        (by rw [RegFile.get_set_of_ne _ (by decide)]; exact hr11_a2)
    have sj2 := ct_step_jal (d := ⟨rA, mkOnlineSMem stA, csrs⟩) (tgt := 0x0008)
      (by omega) (by decide) (by decide) (hfd 14 (by decide) _ rfl) (by decide)
    obtain ⟨rB, stB, cB, hfB, ga0B, _, hstB, hmB⟩ :=
      p1_4x_spec (oIdx := 4) (bIdx := bIdx + 4) (ra := 0x47c#32)
        (regs := rA.set .x1 0x47c#32) (st := stA) (csrs := csrs)
        (by decide) (by omega) (Or.inl (by omega))
        (RegFile.get_set_same _ (by decide) _) (by decide)
        (by rw [RegFile.get_set_of_ne _ (by decide)]; exact ga0A)
        (by rw [RegFile.get_set_of_ne _ (by decide)]; exact ga2A)
    have sj3 := ct_step_jal (d := ⟨rB, mkOnlineSMem stB, csrs⟩) (tgt := 0x488)
      (by omega) (by decide) (by decide) (hfd 15 (by decide) _ rfl) (by decide)
    have hset0 : rB.set .x0 (BitVec.ofNat 32 (4 * (272 + 15) + 4)) = rB := rfl
    rw [hset0] at sj3
    refine ⟨rB, stB, ?_, ?_, ga0B, fun i hi => (hstB i (by omega)).trans (hstA i (by omega)), ?_⟩
    · simpa [List.append_assoc] using (((sj1.trans cA).trans sj2).trans cB).trans sj3
    · rw [hfB .x2 (by simp), RegFile.get_set_of_ne _ (by decide), hfA .x2 (by simp),
        RegFile.get_set_of_ne _ (by decide), hr11_sp]
    · have hstB0 : stackSlice stB 0 4 (by decide) = stackSlice stA 0 4 (by decide) :=
        stackSlice_eq_of_eq _ fun k hk => hstB ⟨0 + k, by omega⟩ (by dsimp; omega)
      have hst3B0 : stackSlice st3 bIdx 4 (by omega) = stackSlice st bIdx 4 (by omega) :=
        stackSlice_eq_of_eq _ fun k hk => st3_eq ⟨bIdx + k, by omega⟩ (by dsimp; omega)
      have hstAB1 : stackSlice stA (bIdx + 4) 4 (by omega) =
          stackSlice st (bIdx + 4) 4 (by omega) :=
        stackSlice_eq_of_eq _ fun k hk =>
          (hstA ⟨bIdx + 4 + k, by omega⟩ (by dsimp; omega)).trans
            (st3_eq ⟨bIdx + 4 + k, by omega⟩ (by dsimp; omega))
      have hw0 : evalWords32 [(r11.set .x1 0x478#32).get .x5, (r11.set .x1 0x478#32).get .x6,
          (r11.set .x1 0x478#32).get .x7, (r11.set .x1 0x478#32).get .x26] = 0 := by
        rw [RegFile.get_set_of_ne r11 (by decide), RegFile.get_set_of_ne r11 (by decide),
          RegFile.get_set_of_ne r11 (by decide), RegFile.get_set_of_ne r11 (by decide),
          hr11_w.1, hr11_w.2.1, hr11_w.2.2.1, hr11_w.2.2.2]
        decide
      have haA : evalWords32 [(r11.set .x1 0x478#32).get .x8, (r11.set .x1 0x478#32).get .x9,
          (r11.set .x1 0x478#32).get .x3, (r11.set .x1 0x478#32).get .x4] =
          evalWords32 (stackSlice st aIdx 4 (by omega)) := by
        rw [RegFile.get_set_of_ne r11 (by decide), RegFile.get_set_of_ne r11 (by decide),
          RegFile.get_set_of_ne r11 (by decide), RegFile.get_set_of_ne r11 (by decide)]
        exact hr11_a
      have haB : evalWords32 [(rA.set .x1 0x47c#32).get .x8, (rA.set .x1 0x47c#32).get .x9,
          (rA.set .x1 0x47c#32).get .x3, (rA.set .x1 0x47c#32).get .x4] =
          evalWords32 (stackSlice st aIdx 4 (by omega)) := by
        rw [RegFile.get_set_of_ne rA (by decide), RegFile.get_set_of_ne rA (by decide),
          RegFile.get_set_of_ne rA (by decide), RegFile.get_set_of_ne rA (by decide),
          hfA .x8 (by simp), hfA .x9 (by simp), hfA .x3 (by simp), hfA .x4 (by simp)]
        exact haA
      have hwB : evalWords32 [(rA.set .x1 0x47c#32).get .x5, (rA.set .x1 0x47c#32).get .x6,
          (rA.set .x1 0x47c#32).get .x7, (rA.set .x1 0x47c#32).get .x26] =
          evalWords32 [rA.get .x5, rA.get .x6, rA.get .x7, rA.get .x26] := by
        rw [RegFile.get_set_of_ne rA (by decide), RegFile.get_set_of_ne rA (by decide),
          RegFile.get_set_of_ne rA (by decide), RegFile.get_set_of_ne rA (by decide)]
      simp only [hw0, haA, hst3B0, Nat.zero_add] at hmA
      simp only [hwB, haB, hstAB1] at hmB
      rw [hstB0, stackSlice_split8 st bIdx (by omega), evalWords32_append, stackSlice_length]
      grind
  · simp only [↓reduceIte]
    have sj1 := ct_step_jal (d := ⟨r11, mkOnlineSMem st3, csrs⟩) (tgt := 0x0204)
      (by omega) (by decide) (by decide) (hfd 16 (by decide) _ rfl) (by decide)
    obtain ⟨rA, stA, cA, hfA, ga0A, ga2A, hstA, hmA⟩ :=
      p2_4x_spec (oIdx := 0) (bIdx := bIdx) (ra := 0x484#32)
        (regs := r11.set .x1 0x484#32) (st := st3) (csrs := csrs)
        (by decide) (by omega) (Or.inl (by omega))
        (RegFile.get_set_same _ (by decide) _) (by decide)
        (by rw [RegFile.get_set_of_ne _ (by decide)]; exact hr11_a0)
        (by rw [RegFile.get_set_of_ne _ (by decide)]; exact hr11_a2)
    have sj2 := ct_step_jal (d := ⟨rA, mkOnlineSMem stA, csrs⟩) (tgt := 0x0204)
      (by omega) (by decide) (by decide) (hfd 17 (by decide) _ rfl) (by decide)
    obtain ⟨rB, stB, cB, hfB, ga0B, _, hstB, hmB⟩ :=
      p2_4x_spec (oIdx := 4) (bIdx := bIdx + 4) (ra := 0x488#32)
        (regs := rA.set .x1 0x488#32) (st := stA) (csrs := csrs)
        (by decide) (by omega) (Or.inl (by omega))
        (RegFile.get_set_same _ (by decide) _) (by decide)
        (by rw [RegFile.get_set_of_ne _ (by decide)]; exact ga0A)
        (by rw [RegFile.get_set_of_ne _ (by decide)]; exact ga2A)
    refine ⟨rB, stB, ?_, ?_, ga0B, fun i hi => (hstB i (by omega)).trans (hstA i (by omega)), ?_⟩
    · simpa [List.append_assoc] using ((sj1.trans cA).trans sj2).trans cB
    · rw [hfB .x2 (by simp), RegFile.get_set_of_ne _ (by decide), hfA .x2 (by simp),
        RegFile.get_set_of_ne _ (by decide), hr11_sp]
    · have hstB0 : stackSlice stB 0 4 (by decide) = stackSlice stA 0 4 (by decide) :=
        stackSlice_eq_of_eq _ fun k hk => hstB ⟨0 + k, by omega⟩ (by dsimp; omega)
      have hst3Z0 : stackSlice st3 0 4 (by decide) = stackSlice st 0 4 (by decide) :=
        stackSlice_eq_of_eq _ fun k hk => st3_eq ⟨0 + k, by omega⟩ (by dsimp; omega)
      have hstAZ1 : stackSlice stA 4 4 (by decide) = stackSlice st 4 4 (by decide) :=
        stackSlice_eq_of_eq _ fun k hk =>
          (hstA ⟨4 + k, by omega⟩ (by dsimp; omega)).trans
            (st3_eq ⟨4 + k, by omega⟩ (by dsimp; omega))
      have hst3B0 : stackSlice st3 bIdx 4 (by omega) = stackSlice st bIdx 4 (by omega) :=
        stackSlice_eq_of_eq _ fun k hk => st3_eq ⟨bIdx + k, by omega⟩ (by dsimp; omega)
      have hstAB1 : stackSlice stA (bIdx + 4) 4 (by omega) =
          stackSlice st (bIdx + 4) 4 (by omega) :=
        stackSlice_eq_of_eq _ fun k hk =>
          (hstA ⟨bIdx + 4 + k, by omega⟩ (by dsimp; omega)).trans
            (st3_eq ⟨bIdx + 4 + k, by omega⟩ (by dsimp; omega))
      have hw0 : evalWords32 [(r11.set .x1 0x484#32).get .x5, (r11.set .x1 0x484#32).get .x6,
          (r11.set .x1 0x484#32).get .x7, (r11.set .x1 0x484#32).get .x26] = 0 := by
        rw [RegFile.get_set_of_ne r11 (by decide), RegFile.get_set_of_ne r11 (by decide),
          RegFile.get_set_of_ne r11 (by decide), RegFile.get_set_of_ne r11 (by decide),
          hr11_w.1, hr11_w.2.1, hr11_w.2.2.1, hr11_w.2.2.2]
        decide
      have haA : evalWords32 [(r11.set .x1 0x484#32).get .x8, (r11.set .x1 0x484#32).get .x9,
          (r11.set .x1 0x484#32).get .x3, (r11.set .x1 0x484#32).get .x4] =
          evalWords32 (stackSlice st aIdx 4 (by omega)) := by
        rw [RegFile.get_set_of_ne r11 (by decide), RegFile.get_set_of_ne r11 (by decide),
          RegFile.get_set_of_ne r11 (by decide), RegFile.get_set_of_ne r11 (by decide)]
        exact hr11_a
      have haB : evalWords32 [(rA.set .x1 0x488#32).get .x8, (rA.set .x1 0x488#32).get .x9,
          (rA.set .x1 0x488#32).get .x3, (rA.set .x1 0x488#32).get .x4] =
          evalWords32 (stackSlice st aIdx 4 (by omega)) := by
        rw [RegFile.get_set_of_ne rA (by decide), RegFile.get_set_of_ne rA (by decide),
          RegFile.get_set_of_ne rA (by decide), RegFile.get_set_of_ne rA (by decide),
          hfA .x8 (by simp), hfA .x9 (by simp), hfA .x3 (by simp), hfA .x4 (by simp)]
        exact haA
      have hwB : evalWords32 [(rA.set .x1 0x488#32).get .x5, (rA.set .x1 0x488#32).get .x6,
          (rA.set .x1 0x488#32).get .x7, (rA.set .x1 0x488#32).get .x26] =
          evalWords32 [rA.get .x5, rA.get .x6, rA.get .x7, rA.get .x26] := by
        rw [RegFile.get_set_of_ne rA (by decide), RegFile.get_set_of_ne rA (by decide),
          RegFile.get_set_of_ne rA (by decide), RegFile.get_set_of_ne rA (by decide)]
      simp only [hw0, haA, hst3Z0, hst3B0, Nat.zero_add] at hmA
      simp only [hwB, haB, hstAZ1, hstAB1] at hmB
      rw [hstB0, stackSlice_split8 st 0 (by decide), stackSlice_split8 st bIdx (by omega)]
      simp only [evalWords32_append, stackSlice_length]
      grind

/-- **Headline (`mul_8x8_mac` Specification, `0x0440..0x04e0`):**
For `aIdx, bIdx ∈ [16, 64]` (disjoint from `T[0..15]` and scratch `73..75`), computes exact
512-bit product `T[0..15] = (if mode then z[0..7] else 0) + a[0..7] * b[0..7]` in slots `0..15`,
preserving `sp`, `ra`, and all stack slots `16..72`. -/
theorem mul_8x8_mac_spec {aIdx bIdx : Nat} {mode : Bool} {ra : BitVec 32}
    {regs : RegFile 32} {st : Fin 76 → BitVec 32} {csrs : CsrFile 32}
    (haLo : 16 ≤ aIdx) (haHi : aIdx + 8 ≤ 73)
    (hbLo : 16 ≤ bIdx) (hbHi : bIdx + 8 ≤ 73)
    (hsp : regs.get .x2 = 0x0ed0#32)
    (hra : regs.get .x1 = ra) (hraEven : ra.toNat % 2 = 0)
    (ha1 : regs.get .x11 = 0x0ed0#32 + BitVec.ofNat 32 (4 * aIdx))
    (ha2 : regs.get .x12 = 0x0ed0#32 + BitVec.ofNat 32 (4 * bIdx))
    (ha4 : regs.get .x14 = if mode then 1#32 else 0#32) :
    ∃ (regs' : RegFile 32) (st' : Fin 76 → BitVec 32),
      CtReach onlineSComputeImg 0x0008#32
        ⟨⟨regs, mkOnlineSMem st, csrs⟩, Int64.ofNat 0x0440⟩
        ⟨⟨regs', mkOnlineSMem st', csrs⟩, Int64.ofBitVec (ra.zeroExtend 64)⟩
        (mul_8x8_mac_leak aIdx bIdx mode ra) ∧
      regs'.get .x2 = 0x0ed0#32 ∧ regs'.get .x1 = ra ∧
      (∀ i : Fin 76, 16 ≤ i.val → i.val < 73 → st' i = st i) ∧
      evalWords32 (stackSlice st' 0 16 (by decide)) =
        (if mode then evalWords32 (stackSlice st 0 8 (by decide)) else 0) +
        evalWords32 (stackSlice st aIdx 8 (by omega)) *
          evalWords32 (stackSlice st bIdx 8 (by omega)) := by
  have hS := mul_8x8_mac_words_ok
  have hfd : ∀ (i : Nat) (hi : i < mul_8x8_mac_specs.length) (ins : Instr),
      mul_8x8_mac_specs[i] = .w32 ins →
      fetchDecode Config.rv32imc onlineSComputeImg 0x0008#32 (Int64.ofNat (4 * (272 + i))) =
        some (4, ins) := fun i hi ins hsp =>
    fetchDecode_compute_of_w32 hS hi hsp (by omega) (by simp [mul_8x8_mac_specs] at hi; omega)
  have hfd24 := fetchDecode_compute_of_w16 hS (i := 24) (by decide) rfl (by omega) (by omega)
  have hfd39 := fetchDecode_compute_of_w16 hS (i := 39) (by decide) rfl (by omega) (by omega)
  -- Prologue: save ra, a1, a2 at slots 73, 74, 75
  have s0 := ct_step_sw_stack (regs := regs) (st := st) (csrs := csrs) (idx := ⟨73, by decide⟩)
    (by omega) (hfd 0 (by decide) _ rfl) (by rw [hsp]; decide)
  rw [hra] at s0
  let st1 := stackSet st ⟨73, by decide⟩ ra
  have s1 := ct_step_sw_stack (regs := regs) (st := st1) (csrs := csrs) (idx := ⟨74, by decide⟩)
    (by omega) (hfd 1 (by decide) _ rfl) (by rw [hsp]; decide)
  rw [ha1] at s1
  let st2 := stackSet st1 ⟨74, by decide⟩ (0x0ed0#32 + BitVec.ofNat 32 (4 * aIdx))
  have s2 := ct_step_sw_stack (regs := regs) (st := st2) (csrs := csrs) (idx := ⟨75, by decide⟩)
    (by omega) (hfd 2 (by decide) _ rfl) (by rw [hsp]; decide)
  rw [ha2] at s2
  let st3 := stackSet st2 ⟨75, by decide⟩ (0x0ed0#32 + BitVec.ofNat 32 (4 * bIdx))
  -- mv a0, sp; lw s0..tp, 0..12(a1); li t0..x26, 0
  have s3 := ct_step_imm (d := ⟨regs, mkOnlineSMem st3, csrs⟩) (v := 0x0ed0#32) (by omega)
    (hfd 3 (by decide) _ rfl) (Or.inl ⟨.x2, 0, rfl, by rw [hsp]; decide⟩)
  let r3 := regs.set .x10 0x0ed0#32
  have st3_eq : ∀ i : Fin 76, i.val < 73 → st3 i = st i := fun i hi => by
    simp only [st3, st2, st1]
    repeat (rw [stackSet_ne _ (by simp only [ne_eq, Fin.ext_iff]; omega)])
  have s4 := ct_step_lw_stack (regs := r3) (st := st3) (csrs := csrs) (idx := ⟨aIdx + 0, by omega⟩)
    (by omega) (hfd 4 (by decide) _ rfl)
    (by rw [RegFile.get_set_of_ne regs (by decide), ha1]; exact stackAddr_add aIdx 0 (by omega))
  let r4 := r3.set .x8 (st3 ⟨aIdx + 0, by omega⟩)
  have s5 := ct_step_lw_stack (regs := r4) (st := st3) (csrs := csrs) (idx := ⟨aIdx + 1, by omega⟩)
    (by omega) (hfd 5 (by decide) _ rfl)
    (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ha1]
        exact stackAddr_add aIdx 1 (by omega))
  let r5 := r4.set .x9 (st3 ⟨aIdx + 1, by omega⟩)
  have s6 := ct_step_lw_stack (regs := r5) (st := st3) (csrs := csrs) (idx := ⟨aIdx + 2, by omega⟩)
    (by omega) (hfd 6 (by decide) _ rfl)
    (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), ha1]
        exact stackAddr_add aIdx 2 (by omega))
  let r6 := r5.set .x3 (st3 ⟨aIdx + 2, by omega⟩)
  have s7 := ct_step_lw_stack (regs := r6) (st := st3) (csrs := csrs) (idx := ⟨aIdx + 3, by omega⟩)
    (by omega) (hfd 7 (by decide) _ rfl)
    (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ha1]
        exact stackAddr_add aIdx 3 (by omega))
  let r7 := r6.set .x4 (st3 ⟨aIdx + 3, by omega⟩)
  have s8 := ct_step_imm (d := ⟨r7, mkOnlineSMem st3, csrs⟩) (v := 0#32) (by omega)
    (hfd 8 (by decide) _ rfl) (Or.inl ⟨.x0, 0, rfl, rfl⟩)
  let r8 := r7.set .x5 0#32
  have s9 := ct_step_imm (d := ⟨r8, mkOnlineSMem st3, csrs⟩) (v := 0#32) (by omega)
    (hfd 9 (by decide) _ rfl) (Or.inl ⟨.x0, 0, rfl, rfl⟩)
  let r9 := r8.set .x6 0#32
  have s10 := ct_step_imm (d := ⟨r9, mkOnlineSMem st3, csrs⟩) (v := 0#32) (by omega)
    (hfd 10 (by decide) _ rfl) (Or.inl ⟨.x0, 0, rfl, rfl⟩)
  let r10 := r9.set .x7 0#32
  have s11 := ct_step_imm (d := ⟨r10, mkOnlineSMem st3, csrs⟩) (v := 0#32) (by omega)
    (hfd 11 (by decide) _ rfl) (Or.inl ⟨.x0, 0, rfl, rfl⟩)
  let r11 := r10.set .x26 0#32
  -- bnez a4, .Lm_p1_mac (0x470 -> 0x480 if mode, else 0x474)
  have hr11_14 : r11.get .x14 = if mode then 1#32 else 0#32 := by
    simp only [r11, r10, r9, r8, r7, r6, r5, r4, r3]
    repeat (rw [RegFile.get_set_of_ne _ (by decide)])
    exact ha4
  have s12 := ct_step_bne (d := ⟨r11, mkOnlineSMem st3, csrs⟩) (tgt := 0x480) (taken := mode)
    (by omega) (by decide) (by decide) (hfd 12 (by decide) _ rfl)
    (by rw [hr11_14, show r11.get .x0 = 0#32 from rfl]; cases mode <;> decide) (by decide)
  -- Key initial register reads on r11
  have hr11_sp : r11.get .x2 = 0x0ed0#32 := by
    simp only [r11, r10, r9, r8, r7, r6, r5, r4, r3]
    repeat (rw [RegFile.get_set_of_ne _ (by decide)])
    exact hsp
  have hr11_a0 : r11.get .x10 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 0) := by
    simp only [r11, r10, r9, r8, r7, r6, r5, r4, r3]
    repeat (rw [RegFile.get_set_of_ne _ (by decide)])
    rw [RegFile.get_set_same _ (by decide)]; decide
  have hr11_a2 : r11.get .x12 = 0x0ed0#32 + BitVec.ofNat 32 (4 * bIdx) := by
    simp only [r11, r10, r9, r8, r7, r6, r5, r4, r3]
    repeat (rw [RegFile.get_set_of_ne _ (by decide)])
    exact ha2
  have hr11_w : r11.get .x5 = 0#32 ∧ r11.get .x6 = 0#32 ∧ r11.get .x7 = 0#32 ∧
      r11.get .x26 = 0#32 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [r11, r10, r9, r8]; repeat (rw [RegFile.get_set_of_ne _ (by decide)])
      exact RegFile.get_set_same _ (by decide) _
    · simp only [r11, r10, r9]; repeat (rw [RegFile.get_set_of_ne _ (by decide)])
      exact RegFile.get_set_same _ (by decide) _
    · simp only [r11, r10]; rw [RegFile.get_set_of_ne _ (by decide)]
      exact RegFile.get_set_same _ (by decide) _
    · exact RegFile.get_set_same _ (by decide) _
  have hr11_a : evalWords32 [r11.get .x8, r11.get .x9, r11.get .x3, r11.get .x4] =
      evalWords32 (stackSlice st aIdx 4 (by omega)) := by
    have g8 : r11.get .x8 = st ⟨aIdx + 0, by omega⟩ := by
      simp only [r11, r10, r9, r8, r7, r6, r5, r4]
      repeat (rw [RegFile.get_set_of_ne _ (by decide)])
      rw [RegFile.get_set_same _ (by decide), st3_eq _ (by dsimp; omega)]
    have g9 : r11.get .x9 = st ⟨aIdx + 1, by omega⟩ := by
      simp only [r11, r10, r9, r8, r7, r6, r5]
      repeat (rw [RegFile.get_set_of_ne _ (by decide)])
      rw [RegFile.get_set_same _ (by decide), st3_eq _ (by dsimp; omega)]
    have g3 : r11.get .x3 = st ⟨aIdx + 2, by omega⟩ := by
      simp only [r11, r10, r9, r8, r7, r6]
      repeat (rw [RegFile.get_set_of_ne _ (by decide)])
      rw [RegFile.get_set_same _ (by decide), st3_eq _ (by dsimp; omega)]
    have g4 : r11.get .x4 = st ⟨aIdx + 3, by omega⟩ := by
      simp only [r11, r10, r9, r8, r7]
      repeat (rw [RegFile.get_set_of_ne _ (by decide)])
      rw [RegFile.get_set_same _ (by decide), st3_eq _ (by dsimp; omega)]
    rw [g8, g9, g3, g4]
    apply congrArg evalWords32
    apply List.ext_getElem (by simp [stackSlice_length])
    intro k hk _
    have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by simp at hk; omega
    rcases h4 with rfl | rfl | rfl | rfl <;>
      simp [stackSlice_getElem]
  -- Pass 1 (unified across `mode = false` and `mode = true`)
  obtain ⟨rP1, stP1, cP1, hrP1_sp, hrP1_a0, hstP1_hi, hmP1⟩ :=
    mul_8x8_mac_pass1_body haLo haHi hbLo hbHi hfd st3_eq hr11_sp hr11_a0 hr11_a2 hr11_w hr11_a
  -- Store Pass-1 top window into T[8..11] (`0x488..0x494`)
  have s18 := ct_step_sw_stack (regs := rP1) (st := stP1) (csrs := csrs) (idx := ⟨8, by decide⟩)
    (by omega) (hfd 18 (by decide) _ rfl) (by rw [hrP1_a0]; exact stackAddr_add 8 0 (by decide))
  let stW1 := stackSet stP1 ⟨8, by decide⟩ (rP1.get .x5)
  have s19 := ct_step_sw_stack (regs := rP1) (st := stW1) (csrs := csrs) (idx := ⟨9, by decide⟩)
    (by omega) (hfd 19 (by decide) _ rfl) (by rw [hrP1_a0]; exact stackAddr_add 8 1 (by decide))
  let stW2 := stackSet stW1 ⟨9, by decide⟩ (rP1.get .x6)
  have s20 := ct_step_sw_stack (regs := rP1) (st := stW2) (csrs := csrs) (idx := ⟨10, by decide⟩)
    (by omega) (hfd 20 (by decide) _ rfl) (by rw [hrP1_a0]; exact stackAddr_add 8 2 (by decide))
  let stW3 := stackSet stW2 ⟨10, by decide⟩ (rP1.get .x7)
  have s21 := ct_step_sw_stack (regs := rP1) (st := stW3) (csrs := csrs) (idx := ⟨11, by decide⟩)
    (by omega) (hfd 21 (by decide) _ rfl) (by rw [hrP1_a0]; exact stackAddr_add 8 3 (by decide))
  let stM := stackSet stW3 ⟨11, by decide⟩ (rP1.get .x26)
  have hstM_hi : ∀ i : Fin 76, 12 ≤ i.val → stM i = st3 i := fun i hi => by
    simp only [stM, stW3, stW2, stW1]
    repeat (rw [stackSet_ne _ (by simp only [ne_eq, Fin.ext_iff]; omega)])
    exact hstP1_hi i (by omega)
  have hstM_73 : stM ⟨73, by decide⟩ = ra := by
    rw [hstM_hi _ (by decide)]
    simp only [st3, st2, st1]
    rw [stackSet_ne _ (by decide), stackSet_ne _ (by decide), stackSet_same]
  have hstM_74 : stM ⟨74, by decide⟩ = 0x0ed0#32 + BitVec.ofNat 32 (4 * aIdx) := by
    rw [hstM_hi _ (by decide)]
    simp only [st3, st2]
    rw [stackSet_ne _ (by decide), stackSet_same]
  have hstM_75 : stM ⟨75, by decide⟩ = 0x0ed0#32 + BitVec.ofNat 32 (4 * bIdx) := by
    rw [hstM_hi _ (by decide)]; simp [st3]
  -- Reload a1, a2, load a[4..7], zero t0..x26, a0 := sp + 16
  have s22 := ct_step_lw_stack (regs := rP1) (st := stM) (csrs := csrs) (idx := ⟨74, by decide⟩)
    (by omega) (hfd 22 (by decide) _ rfl) (by rw [hrP1_sp]; decide)
  let q1 := rP1.set .x11 (stM ⟨74, by decide⟩)
  have s23 := ct_step_lw_stack (regs := q1) (st := stM) (csrs := csrs) (idx := ⟨75, by decide⟩)
    (by omega) (hfd 23 (by decide) _ rfl)
    (by rw [RegFile.get_set_of_ne _ (by decide), hrP1_sp]; decide)
  let q2 := q1.set .x12 (stM ⟨75, by decide⟩)
  have hq2_a1 : q2.get .x11 = 0x0ed0#32 + BitVec.ofNat 32 (4 * aIdx) := by
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), hstM_74]
  have s24a := ct_step_lw_stack (regs := q2) (st := stM) (csrs := csrs)
    (idx := ⟨aIdx + 4, by omega⟩) (by omega) hfd24.1
    (by rw [hq2_a1]; exact stackAddr_add aIdx 4 (by omega))
  let q3 := q2.set .x8 (stM ⟨aIdx + 4, by omega⟩)
  have s24b := ct_step_lw_stack (regs := q3) (st := stM) (csrs := csrs)
    (idx := ⟨aIdx + 5, by omega⟩) (by omega) hfd24.2
    (by rw [RegFile.get_set_of_ne _ (by decide), hq2_a1]; exact stackAddr_add aIdx 5 (by omega))
  let q4 := q3.set .x9 (stM ⟨aIdx + 5, by omega⟩)
  have s25 := ct_step_lw_stack (regs := q4) (st := stM) (csrs := csrs) (idx := ⟨aIdx + 6, by omega⟩)
    (by omega) (hfd 25 (by decide) _ rfl)
    (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hq2_a1]
        exact stackAddr_add aIdx 6 (by omega))
  let q5 := q4.set .x3 (stM ⟨aIdx + 6, by omega⟩)
  have s26 := ct_step_lw_stack (regs := q5) (st := stM) (csrs := csrs) (idx := ⟨aIdx + 7, by omega⟩)
    (by omega) (hfd 26 (by decide) _ rfl)
    (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), hq2_a1]
        exact stackAddr_add aIdx 7 (by omega))
  let q6 := q5.set .x4 (stM ⟨aIdx + 7, by omega⟩)
  have s27 := ct_step_imm (d := ⟨q6, mkOnlineSMem stM, csrs⟩) (v := 0#32) (by omega)
    (hfd 27 (by decide) _ rfl) (Or.inl ⟨.x0, 0, rfl, rfl⟩)
  let q7 := q6.set .x5 0#32
  have s28 := ct_step_imm (d := ⟨q7, mkOnlineSMem stM, csrs⟩) (v := 0#32) (by omega)
    (hfd 28 (by decide) _ rfl) (Or.inl ⟨.x0, 0, rfl, rfl⟩)
  let q8 := q7.set .x6 0#32
  have s29 := ct_step_imm (d := ⟨q8, mkOnlineSMem stM, csrs⟩) (v := 0#32) (by omega)
    (hfd 29 (by decide) _ rfl) (Or.inl ⟨.x0, 0, rfl, rfl⟩)
  let q9 := q8.set .x7 0#32
  have s30 := ct_step_imm (d := ⟨q9, mkOnlineSMem stM, csrs⟩) (v := 0#32) (by omega)
    (hfd 30 (by decide) _ rfl) (Or.inl ⟨.x0, 0, rfl, rfl⟩)
  let q10 := q9.set .x26 0#32
  have hq10_sp : q10.get .x2 = 0x0ed0#32 := by
    simp only [q10, q9, q8, q7, q6, q5, q4, q3, q2, q1]
    repeat (rw [RegFile.get_set_of_ne _ (by decide)])
    exact hrP1_sp
  have s31 := ct_step_imm (d := ⟨q10, mkOnlineSMem stM, csrs⟩)
    (v := 0x0ed0#32 + BitVec.ofNat 32 (4 * 4)) (by omega) (hfd 31 (by decide) _ rfl)
    (Or.inl ⟨.x2, 16, rfl, by rw [hq10_sp]; decide⟩)
  let q11 := q10.set .x10 (0x0ed0#32 + BitVec.ofNat 32 (4 * 4))
  -- Pass 2: 2× p2_4x (oIdx = 4, then oIdx = 8)
  have s32 := ct_step_jal (d := ⟨q11, mkOnlineSMem stM, csrs⟩) (tgt := 0x0204)
    (by omega) (by decide) (by decide) (hfd 32 (by decide) _ rfl) (by decide)
  have hq11_a2 : q11.get .x12 = 0x0ed0#32 + BitVec.ofNat 32 (4 * bIdx) := by
    simp only [q11, q10, q9, q8, q7, q6, q5, q4, q3, q2]
    repeat (rw [RegFile.get_set_of_ne _ (by decide)])
    rw [RegFile.get_set_same _ (by decide), hstM_75]
  obtain ⟨rC, stC, cC, hfC, ga0C, ga2C, hstC, hmC⟩ :=
    p2_4x_spec (oIdx := 4) (bIdx := bIdx) (ra := 0x4c4#32)
      (regs := q11.set .x1 0x4c4#32) (st := stM) (csrs := csrs)
      (by decide) (by omega) (Or.inl (by omega))
      (RegFile.get_set_same _ (by decide) _) (by decide)
      (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)])
      (by rw [RegFile.get_set_of_ne _ (by decide)]; exact hq11_a2)
  have s33 := ct_step_jal (d := ⟨rC, mkOnlineSMem stC, csrs⟩) (tgt := 0x0204)
    (by omega) (by decide) (by decide) (hfd 33 (by decide) _ rfl) (by decide)
  obtain ⟨rD, stD, cD, hfD, ga0D, _, hstD, hmD⟩ :=
    p2_4x_spec (oIdx := 8) (bIdx := bIdx + 4) (ra := 0x4c8#32)
      (regs := rC.set .x1 0x4c8#32) (st := stC) (csrs := csrs)
      (by decide) (by omega) (Or.inl (by omega))
      (RegFile.get_set_same _ (by decide) _) (by decide)
      (by rw [RegFile.get_set_of_ne _ (by decide)]; exact ga0C)
      (by rw [RegFile.get_set_of_ne _ (by decide)]; exact ga2C)
  -- Store Pass-2 top window into T[12..15] (`0x4c8..0x4d4`), reload ra, ret
  have s34 := ct_step_sw_stack (regs := rD) (st := stD) (csrs := csrs) (idx := ⟨12, by decide⟩)
    (by omega) (hfd 34 (by decide) _ rfl) (by rw [ga0D]; exact stackAddr_add 12 0 (by decide))
  let stF1 := stackSet stD ⟨12, by decide⟩ (rD.get .x5)
  have s35 := ct_step_sw_stack (regs := rD) (st := stF1) (csrs := csrs) (idx := ⟨13, by decide⟩)
    (by omega) (hfd 35 (by decide) _ rfl) (by rw [ga0D]; exact stackAddr_add 12 1 (by decide))
  let stF2 := stackSet stF1 ⟨13, by decide⟩ (rD.get .x6)
  have s36 := ct_step_sw_stack (regs := rD) (st := stF2) (csrs := csrs) (idx := ⟨14, by decide⟩)
    (by omega) (hfd 36 (by decide) _ rfl) (by rw [ga0D]; exact stackAddr_add 12 2 (by decide))
  let stF3 := stackSet stF2 ⟨14, by decide⟩ (rD.get .x7)
  have s37 := ct_step_sw_stack (regs := rD) (st := stF3) (csrs := csrs) (idx := ⟨15, by decide⟩)
    (by omega) (hfd 37 (by decide) _ rfl) (by rw [ga0D]; exact stackAddr_add 12 3 (by decide))
  let stF := stackSet stF3 ⟨15, by decide⟩ (rD.get .x26)
  have hrD_sp : rD.get .x2 = 0x0ed0#32 := by
    rw [hfD .x2 (by simp), RegFile.get_set_of_ne _ (by decide), hfC .x2 (by simp),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hq10_sp]
  have hstF_hi : ∀ i : Fin 76, 16 ≤ i.val → stF i = stM i := fun i hi => by
    simp only [stF, stF3, stF2, stF1]
    repeat (rw [stackSet_ne _ (by simp only [ne_eq, Fin.ext_iff]; omega)])
    exact (hstD i (by omega)).trans (hstC i (by omega))
  have hstF_73 : stF ⟨73, by decide⟩ = ra := (hstF_hi _ (by decide)).trans hstM_73
  have s38 := ct_step_lw_stack (regs := rD) (st := stF) (csrs := csrs) (idx := ⟨73, by decide⟩)
    (by omega) (hfd 38 (by decide) _ rfl) (by rw [hrD_sp]; decide)
  rw [hstF_73] at s38
  let rF := rD.set .x1 ra
  have s39 := ct_step_ret (d := ⟨rF, mkOnlineSMem stF, csrs⟩) (ra := ra) (by omega) hraEven
    hfd39.1 (RegFile.get_set_same rD (r := .x1) (by decide) ra)
  refine ⟨rF, stF, ?_, ?_, RegFile.get_set_same rD (r := .x1) (by decide) ra, ?_, ?_⟩
  · have hPre := (((((((((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6).trans
      s7).trans s8).trans s9).trans s10).trans s11).trans s12
    have hMid := ((((((((((((((s18.trans s19).trans s20).trans s21).trans s22).trans s23).trans
      s24a).trans s24b).trans s25).trans s26).trans s27).trans s28).trans s29).trans s30).trans
      s31).trans s32
    have hPost := ((((((cC.trans s33).trans cD).trans s34).trans s35).trans s36).trans s37).trans
      (s38.trans s39)
    simpa [mul_8x8_mac_leak, List.append_assoc, st1, st2, st3, r3, r4, r5, r6, r7, r8, r9, r10,
      r11, stW1, stW2, stW3, stM, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11,
      stF1, stF2, stF3, stF, rF] using ((hPre.trans cP1).trans hMid).trans hPost
  · rw [RegFile.get_set_of_ne _ (by decide), hrD_sp]
  · intro i h16 h73
    exact (hstF_hi i h16).trans ((hstM_hi i (by omega)).trans (st3_eq i h73))
  · -- Stitch Pass 1 + Pass 2 algebraically via `mul_8x8_mac_alg`
    have hF0 : stackSlice stF 0 4 (by decide) = stackSlice stP1 0 4 (by decide) :=
      stackSlice_eq_of_eq _ fun k hk => by
        simp only [stF, stF3, stF2, stF1]
        repeat (rw [stackSet_ne _ (by simp only [ne_eq, Fin.ext_iff]; omega)])
        rw [hstD _ (by dsimp; omega), hstC _ (by dsimp; omega)]
        simp only [stM, stW3, stW2, stW1]
        repeat (rw [stackSet_ne _ (by simp only [ne_eq, Fin.ext_iff]; omega)])
    have hF4 : stackSlice stF 4 4 (by decide) = stackSlice stC 4 4 (by decide) :=
      stackSlice_eq_of_eq _ fun k hk => by
        simp only [stF, stF3, stF2, stF1]
        repeat (rw [stackSet_ne _ (by simp only [ne_eq, Fin.ext_iff]; omega)])
        exact hstD _ (by dsimp; omega)
    have hF8 : stackSlice stF 8 4 (by decide) = stackSlice stD 8 4 (by decide) :=
      stackSlice_eq_of_eq _ fun k hk => by
        simp only [stF, stF3, stF2, stF1]
        repeat (rw [stackSet_ne _ (by simp only [ne_eq, Fin.ext_iff]; omega)])
    have hF12 : stackSlice stF 12 4 (by decide) =
        [rD.get .x5, rD.get .x6, rD.get .x7, rD.get .x26] :=
      stackSlice_set4 stD 12 (by decide) _ _ _ _
    have hM4 : stackSlice stM 4 4 (by decide) = stackSlice stP1 4 4 (by decide) :=
      stackSlice_eq_of_eq _ fun k hk => by
        simp only [stM, stW3, stW2, stW1]
        repeat (rw [stackSet_ne _ (by simp only [ne_eq, Fin.ext_iff]; omega)])
    have hC8 : stackSlice stC 8 4 (by decide) =
        [rP1.get .x5, rP1.get .x6, rP1.get .x7, rP1.get .x26] :=
      (stackSlice_eq_of_eq _ fun k hk => hstC _ (by dsimp; omega)).trans
        (stackSlice_set4 stP1 8 (by decide) _ _ _ _)
    have hMB0 : stackSlice stM bIdx 4 (by omega) = stackSlice st bIdx 4 (by omega) :=
      stackSlice_eq_of_eq _ fun k hk =>
        (hstM_hi _ (by dsimp; omega)).trans (st3_eq _ (by dsimp; omega))
    have hCB1 : stackSlice stC (bIdx + 4) 4 (by omega) = stackSlice st (bIdx + 4) 4 (by omega) :=
      stackSlice_eq_of_eq _ fun k hk =>
        (hstC _ (by dsimp; omega)).trans
          ((hstM_hi _ (by dsimp; omega)).trans (st3_eq _ (by dsimp; omega)))
    have hq11_w : evalWords32 [(q11.set .x1 0x4c4#32).get .x5, (q11.set .x1 0x4c4#32).get .x6,
        (q11.set .x1 0x4c4#32).get .x7, (q11.set .x1 0x4c4#32).get .x26] = 0 := by
      have g5 : (q11.set .x1 0x4c4#32).get .x5 = 0#32 := by
        simp only [q11, q10, q9, q8, q7]; repeat (rw [RegFile.get_set_of_ne _ (by decide)])
        exact RegFile.get_set_same _ (by decide) _
      have g6 : (q11.set .x1 0x4c4#32).get .x6 = 0#32 := by
        simp only [q11, q10, q9, q8]; repeat (rw [RegFile.get_set_of_ne _ (by decide)])
        exact RegFile.get_set_same _ (by decide) _
      have g7 : (q11.set .x1 0x4c4#32).get .x7 = 0#32 := by
        simp only [q11, q10, q9]; repeat (rw [RegFile.get_set_of_ne _ (by decide)])
        exact RegFile.get_set_same _ (by decide) _
      have g26 : (q11.set .x1 0x4c4#32).get .x26 = 0#32 := by
        simp only [q11, q10]; repeat (rw [RegFile.get_set_of_ne _ (by decide)])
        exact RegFile.get_set_same _ (by decide) _
      rw [g5, g6, g7, g26]; decide
    have hq11_a : evalWords32 [(q11.set .x1 0x4c4#32).get .x8, (q11.set .x1 0x4c4#32).get .x9,
        (q11.set .x1 0x4c4#32).get .x3, (q11.set .x1 0x4c4#32).get .x4] =
        evalWords32 (stackSlice st (aIdx + 4) 4 (by omega)) := by
      have g8 : (q11.set .x1 0x4c4#32).get .x8 = st ⟨aIdx + 4, by omega⟩ := by
        simp only [q11, q10, q9, q8, q7, q6, q5, q4, q3]
        repeat (rw [RegFile.get_set_of_ne _ (by decide)])
        rw [RegFile.get_set_same _ (by decide), hstM_hi _ (by dsimp; omega),
          st3_eq _ (by dsimp; omega)]
      have g9 : (q11.set .x1 0x4c4#32).get .x9 = st ⟨aIdx + 5, by omega⟩ := by
        simp only [q11, q10, q9, q8, q7, q6, q5, q4]
        repeat (rw [RegFile.get_set_of_ne _ (by decide)])
        rw [RegFile.get_set_same _ (by decide), hstM_hi _ (by dsimp; omega),
          st3_eq _ (by dsimp; omega)]
      have g3 : (q11.set .x1 0x4c4#32).get .x3 = st ⟨aIdx + 6, by omega⟩ := by
        simp only [q11, q10, q9, q8, q7, q6, q5]
        repeat (rw [RegFile.get_set_of_ne _ (by decide)])
        rw [RegFile.get_set_same _ (by decide), hstM_hi _ (by dsimp; omega),
          st3_eq _ (by dsimp; omega)]
      have g4 : (q11.set .x1 0x4c4#32).get .x4 = st ⟨aIdx + 7, by omega⟩ := by
        simp only [q11, q10, q9, q8, q7, q6]
        repeat (rw [RegFile.get_set_of_ne _ (by decide)])
        rw [RegFile.get_set_same _ (by decide), hstM_hi _ (by dsimp; omega),
          st3_eq _ (by dsimp; omega)]
      rw [g8, g9, g3, g4]
      apply congrArg evalWords32
      apply List.ext_getElem (by simp [stackSlice_length])
      intro k hk _
      have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by simp at hk; omega
      rcases h4 with rfl | rfl | rfl | rfl <;>
        (rw [stackSlice_getElem _ _ _ _ (by omega)];
         simp only [List.getElem_cons_zero, List.getElem_cons_succ])
    have hrC_a : evalWords32 [(rC.set .x1 0x4c8#32).get .x8, (rC.set .x1 0x4c8#32).get .x9,
        (rC.set .x1 0x4c8#32).get .x3, (rC.set .x1 0x4c8#32).get .x4] =
        evalWords32 (stackSlice st (aIdx + 4) 4 (by omega)) := by
      rw [RegFile.get_set_of_ne rC (by decide), RegFile.get_set_of_ne rC (by decide),
        RegFile.get_set_of_ne rC (by decide), RegFile.get_set_of_ne rC (by decide),
        hfC .x8 (by simp), hfC .x9 (by simp), hfC .x3 (by simp), hfC .x4 (by simp)]
      exact hq11_a
    have hrC_w : evalWords32 [(rC.set .x1 0x4c8#32).get .x5, (rC.set .x1 0x4c8#32).get .x6,
        (rC.set .x1 0x4c8#32).get .x7, (rC.set .x1 0x4c8#32).get .x26] =
        evalWords32 [rC.get .x5, rC.get .x6, rC.get .x7, rC.get .x26] := by
      rw [RegFile.get_set_of_ne rC (by decide), RegFile.get_set_of_ne rC (by decide),
        RegFile.get_set_of_ne rC (by decide), RegFile.get_set_of_ne rC (by decide)]
    simp only [hq11_w, hq11_a, hM4, hMB0, Nat.zero_add] at hmC
    simp only [hrC_w, hrC_a, hC8, hCB1] at hmD
    have hP2 : evalWords32 (stackSlice stC 4 4 (by decide)) +
        2 ^ 128 * (evalWords32 (stackSlice stD 8 4 (by decide)) +
          2 ^ 128 * evalWords32 [rD.get .x5, rD.get .x6, rD.get .x7, rD.get .x26]) =
        (evalWords32 (stackSlice stP1 4 4 (by decide)) +
          2 ^ 128 * evalWords32 [rP1.get .x5, rP1.get .x6, rP1.get .x7, rP1.get .x26]) +
        evalWords32 (stackSlice st (aIdx + 4) 4 (by omega)) *
          evalWords32 (stackSlice st bIdx 8 (by omega)) := by
      rw [stackSlice_split8 st bIdx (by omega), evalWords32_append, stackSlice_length]
      grind
    rw [evalWords32_stackSlice16 stF, hF0, hF4, hF8, hF12,
      stackSlice_split8 st aIdx (by omega), evalWords32_append, stackSlice_length]
    grind

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
