/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio.MicroVm

/-!
# Complete Mixed Jacobian-Affine Point Addition (`Verify1Bio.PointAdd`)

Symbolic verification over `Eventually verifyStep` of `point_add_aff_ws` (`0x940..0x9e0`),
handling optional point negation (`negFlag ∈ {0, 1}`), `R = ∞`, `P = Q` (`prog_dbl`),
`P = -Q` (`∞`), and general `H ≠ 0` (`prog_add_p2`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

private theorem point_add_case_z0 {d2 : MachineData 32}
    {wsPtr sp sp16 negFlag : BitVec 32} {ws wsC stkOld stkHi0 : List (BitVec 32)}
    {qx qy qyEff : Nat} {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (hwsCL : wsC.length = 96) (hstkLen : stkOld.length = 28) (hstkHi0L : stkHi0.length = 4)
    (hsp16Al : sp16.toNat % 4 = 0) (hsp16Fit : sp16.toNat + 16 ≤ 2 ^ 32)
    (hwsAl : wsPtr.toNat % 4 = 0) (hwsRo : 0x0d24 ≤ wsPtr.toNat ∧ wsPtr.toNat + 384 ≤ 0x1000)
    (hwsFit : wsPtr.toNat + 384 ≤ 2 ^ 32)
    (hQeffEq : (if negFlag ≠ 0#32 then affNeg (.pt qx qy) else .pt qx qy) = .pt qx qyEff)
    (hQeffOn : (AffPt.pt qx qyEff).onCurve)
    (hjacC : jacPtOfSlots wsC = jacPtOfSlots ws)
    (hZ0 : slotVal wsC 2 = 0)
    (hs3M : slotM wsC 3 = toFp qx) (hs4M : slotM wsC 4 = toFp qyEff)
    (hs9 : slotWords wsC 9 = slotWords ws 9)
    (hs10 : slotWords wsC 10 = slotWords ws 10)
    (hs11 : slotWords wsC 11 = slotWords ws 11)
    (hstk1 : stkHi0[1]'(by omega) = wsPtr)
    (hFroWs : FramePreserved wsPtr 96 (fun dm => F dm ∧ HasVerifyRodata dm))
    (hsp2 : d2.regs.get .x2 = sp16)
    (hmC : d2.dmem =⋆ WordsAt (sp - 112#32) (stkOld.take 24) ⋆
      (WordsAt sp16 stkHi0 ⋆ (WordsAt wsPtr wsC ⋆ R)))
    (hFroC : F d2.dmem ∧ HasVerifyRodata d2.dmem)
    (hRetStep : ∀ (dF : MachineData 32) (stkLoF wsF : List (BitVec 32)),
      stkLoF.length = 24 → wsF.length = 96 →
      (jacPtOfSlots wsF).onCurve → Slot2Clean wsF →
      jacToAff (jacPtOfSlots wsF) =
        affAdd (jacToAff (jacPtOfSlots ws))
          (if negFlag ≠ 0#32 then affNeg (.pt qx qy) else .pt qx qy) →
      slotWords wsF 9 = slotWords ws 9 →
      slotWords wsF 10 = slotWords ws 10 →
      slotWords wsF 11 = slotWords ws 11 →
      dF.regs.get .x2 = sp16 →
      (dF.dmem =⋆ WordsAt (sp - 112#32) stkLoF ⋆ (WordsAt sp16 stkHi0 ⋆ (WordsAt wsPtr wsF ⋆ R))) →
      (F dF.dmem ∧ HasVerifyRodata dF.dmem) →
      Eventually verifyStep post ⟨dF, Int64.ofNat 0x9dc⟩) :
    Eventually verifyStep post ⟨d2, Int64.ofNat 0x978⟩ := by
  let Fro : Mem 32 → Prop := fun dm => F dm ∧ HasVerifyRodata dm
  have hd2m : d2.dmem = d2.dmem := rfl
  have hFroSlot : ∀ i (hi : i < 12), FramePreserved (wsPtr + BitVec.ofNat 32 (32 * i)) 8 Fro :=
    fun i hi => framePreserved_slot hwsFit hi hFroWs
  have hFroSlot2 : ∀ i (hi : i + 1 < 12),
      FramePreserved (wsPtr + BitVec.ofNat 32 (32 * i)) 16 Fro := fun i hi => by
    have ha : (wsPtr + BitVec.ofNat 32 (32 * i)).toNat = wsPtr.toNat + 32 * i := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    exact fun dm a v h h1 h2 => hFroWs dm a v h (by omega) (by omega)
  have h64Nat : (wsPtr + 64#32).toNat = wsPtr.toNat + 64 := by
    simp only [BitVec.toNat_add, show (64#32 : BitVec 32).toNat = 64 by decide]; omega
  have hstkHasC : MemHasWords d2.dmem sp16 stkHi0 := by
    have c := Std.ExtHashMap.sep_comm_l (WordsAt (sp - 112#32) (stkOld.take 24))
      (WordsAt sp16 stkHi0) (WordsAt wsPtr wsC ⋆ R)
    exact memHasWords_of_sep (c ▸ hmC) (by rw [hstkHi0L]; decide)
  have hwsHasC : MemHasWords d2.dmem wsPtr wsC := by
    have c1 := Std.ExtHashMap.sep_comm_l (WordsAt sp16 stkHi0) (WordsAt wsPtr wsC) R
    have c2 := Std.ExtHashMap.sep_comm_l (WordsAt (sp - 112#32) (stkOld.take 24))
      (WordsAt wsPtr wsC) (WordsAt sp16 stkHi0 ⋆ R)
    rw [c1, c2] at hmC
    exact memHasWords_of_sep hmC (by rw [hwsCL]; decide)
  refine verifyStep_lw (pc := 0x978) (sz := 2) (rd := .x10) (rs1 := .x2) (off := 4) (v := wsPtr)
    (by decide)
    (by rw [hd2m, hsp2, bv32_pos4]
        have h := memHasWords_idx hstkHasC (by rw [hstkHi0L]; decide) (i := 1) (by omega)
        simpa [hstk1] using h)
    (by rw [hsp2, bv32_pos4]; exact aligned_base_idx (k := 1) hsp16Al (by omega)) ?_
  refine verifyStep_aluRun (pc := 0x97a) (n := 2) (pcEnd := 0x980)
    (ops := [(0x97a, .ADDI .x11 .x10 (.int64 96)), (0x97e, .ADDI .x12 .x0 (.int64 16))])
    (by decide) ?_
  refine verifyStep_jal (pc := 0x980) (sz := 2) (tgt := 0x504) (rd := .x1) (off := -1148)
    (by decide) (by decide) (by decide) (by decide) ?_
  have hmemS01 : d2.dmem =⋆ WordsAt wsPtr (wsC.take 16) ⋆
      (WordsAt (wsPtr + 64#32) (wsC.drop 16) ⋆
        (WordsAt (sp - 112#32) (stkOld.take 24) ⋆ (WordsAt sp16 stkHi0 ⋆ R))) := by
    rw [hd2m]
    have c1 := Std.ExtHashMap.sep_comm_l (WordsAt sp16 stkHi0) (WordsAt wsPtr wsC) R
    have c2 := Std.ExtHashMap.sep_comm_l (WordsAt (sp - 112#32) (stkOld.take 24))
      (WordsAt wsPtr wsC) (WordsAt sp16 stkHi0 ⋆ R)
    rw [c1, c2] at hmC
    have hsp01 := WordsAt_append wsPtr (wsC.take 16) (wsC.drop 16) (by simp [hwsCL])
    rw [List.take_append_drop, List.length_take_of_le (by omega : 16 ≤ wsC.length),
      show BitVec.ofNat 32 (4 * 16) = 64#32 by decide] at hsp01
    rw [hsp01, Std.ExtHashMap.sep_assoc] at hmC
    exact hmC
  have hhasS34 : MemHasWords d2.dmem (wsPtr + 96#32) (slotWords wsC 3 ++ slotWords wsC 4) := by
    rw [hd2m]
    have h1 := memHasWords_slice hwsHasC (by rw [hwsCL]; decide) (off := 24) (len := 16) (by omega)
    have heq : (wsC.drop 24).take 16 = slotWords wsC 3 ++ slotWords wsC 4 := by
      apply List.ext_getElem
      · simp [slotWords, hwsCL]
      · intro k hk _
        have hk16 : k < 16 := by simp [hwsCL] at hk; exact hk
        by_cases h8 : k < 8
        · rw [List.getElem_append_left (by rw [slotWords_len hwsCL (by decide)]; exact h8)]
          simp [slotWords]
        · rw [List.getElem_append_right (by rw [slotWords_len hwsCL (by decide)]; omega)]
          simp [slotWords]; congr 1; omega
    rw [heq, show BitVec.ofNat 32 (4 * 24) = 96#32 by decide] at h1
    exact h1
  have h96Nat : (wsPtr + 96#32).toNat = wsPtr.toNat + 96 := by
    simp only [BitVec.toNat_add, show (96#32 : BitVec 32).toNat = 96 by decide]; omega
  have hNP01_34 : NonPartialOverlap wsPtr (wsPtr + 96#32) 16 :=
    Or.inr (Or.inl (by omega))
  have hs3L : (slotWords wsC 3).length = 8 := slotWords_len hwsCL (by decide)
  have hs4L : (slotWords wsC 4).length = 8 := slotWords_len hwsCL (by decide)
  refine eventually_verifyStep_join (copy_w_spec (n := 16) (retPc := 0x982)
    (srcWs := slotWords wsC 3 ++ slotWords wsC 4) (by decide)
    (by rw [List.length_take_of_le (by omega)]) (by simp [hs3L, hs4L]) (by decide) (by decide)
    hwsAl (by omega) (by omega) (by omega) hNP01_34 (by simpa using hFroSlot2 0 (by decide))
    (by vreg_norm) (by vreg_norm)
    (by vreg_norm; rw [show (96 : Int64).toBitVec.setWidth 32 = 96#32 by decide])
    (by vreg_norm; decide) hmemS01 hhasS34 (hd2m.symm ▸ hFroC)
    fun d3 hlp3 hmem3 hFro3 => ?_)
  have hsp3 : d3.regs.get .x2 = sp16 := by rw [hlp3.1]; vreg_norm; exact hsp2
  let wsA := setSlotWords (setSlotWords wsC 0 (slotWords wsC 3)) 1 (slotWords wsC 4)
  have hwsAL : wsA.length = 96 := setSlotWords_len (setSlotWords_len hwsCL hs3L (by decide))
    hs4L (by decide)
  have hmem3Ws : d3.dmem =⋆ WordsAt (sp - 112#32) (stkOld.take 24) ⋆
      (WordsAt sp16 stkHi0 ⋆ (WordsAt wsPtr wsA ⋆ R)) := by
    have heq : slotWords wsC 3 ++ slotWords wsC 4 ++ wsC.drop 16 = wsA := by
      simpa using set2Slots_eq wsC (slotWords wsC 3) (slotWords wsC 4) 0 hwsCL hs3L hs4L (by decide)
    have happ := WordsAt_append wsPtr (slotWords wsC 3 ++ slotWords wsC 4) (wsC.drop 16)
      (by simp [hs3L, hs4L, hwsCL])
    rw [show (slotWords wsC 3 ++ slotWords wsC 4).length = 16 by simp [hs3L, hs4L],
      show BitVec.ofNat 32 (4 * 16) = 64#32 by decide, heq] at happ
    rw [← Std.ExtHashMap.sep_assoc, ← happ] at hmem3
    have c1 := Std.ExtHashMap.sep_comm_l (WordsAt wsPtr wsA)
      (WordsAt (sp - 112#32) (stkOld.take 24)) (WordsAt sp16 stkHi0 ⋆ R)
    have c2 := Std.ExtHashMap.sep_comm_l (WordsAt wsPtr wsA) (WordsAt sp16 stkHi0) R
    rw [c1, c2] at hmem3
    exact hmem3
  have hstkHas3 : MemHasWords d3.dmem sp16 stkHi0 := by
    have c := Std.ExtHashMap.sep_comm_l (WordsAt (sp - 112#32) (stkOld.take 24))
      (WordsAt sp16 stkHi0) (WordsAt wsPtr wsA ⋆ R)
    exact memHasWords_of_sep (c ▸ hmem3Ws) (by rw [hstkHi0L]; decide)
  refine verifyStep_lw (pc := 0x982) (sz := 2) (rd := .x10) (rs1 := .x2) (off := 4) (v := wsPtr)
    (by decide)
    (by rw [hsp3, bv32_pos4]
        have h := memHasWords_idx hstkHas3 (by rw [hstkHi0L]; decide) (i := 1) (by omega)
        simpa [hstk1] using h)
    (by rw [hsp3, bv32_pos4]; exact aligned_base_idx (k := 1) hsp16Al (by omega)) ?_
  refine verifyStep_alu (pc := 0x984) (sz := 4) (op := .ADDI .x10 .x10 (.int64 64))
    (by decide) rfl ?_
  refine verifyStep_la (pc := 0x988) (rd := .x11) (addr := 0x0c84#32) (hi := 0) (lo := 764)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine verifyStep_alu (pc := 0x990) (sz := 2) (op := .ADDI .x12 .x0 (.int64 8))
    (by decide) rfl ?_
  refine verifyStep_jal (pc := 0x992) (sz := 2) (tgt := 0x504) (rd := .x1) (off := -1166)
    (by decide) (by decide) (by decide) (by decide) ?_
  have hmemS2 : d3.dmem =⋆ WordsAt (wsPtr + 64#32) (slotWords wsA 2) ⋆
      ((WordsAt wsPtr (wsA.take 16) ⋆ WordsAt (wsPtr + 96#32) (wsA.drop 24)) ⋆
        (WordsAt (sp - 112#32) (stkOld.take 24) ⋆ (WordsAt sp16 stkHi0 ⋆ R))) := by
    have c1 := Std.ExtHashMap.sep_comm_l (WordsAt sp16 stkHi0) (WordsAt wsPtr wsA) R
    have c2 := Std.ExtHashMap.sep_comm_l (WordsAt (sp - 112#32) (stkOld.take 24))
      (WordsAt wsPtr wsA) (WordsAt sp16 stkHi0 ⋆ R)
    rw [c1, c2] at hmem3Ws
    rw [wordsAt_ws_slice hwsAL (by decide : 2 < 12), Std.ExtHashMap.sep_assoc] at hmem3Ws
    simpa [show BitVec.ofNat 32 (32 * 2) = 64#32 by decide,
      show BitVec.ofNat 32 (32 * 3) = 96#32 by decide] using hmem3Ws
  have hNP_s2_one : NonPartialOverlap (wsPtr + 64#32) 0x0c84#32 8 :=
    Or.inr (Or.inr (by have : (0x0c84#32 : BitVec 32).toNat = 0xc84 := rfl; omega))
  refine eventually_verifyStep_join (copy_w_spec (n := 8) (retPc := 0x994)
    (srcWs := constOnepWords) (by decide) (slotWords_len hwsAL (by decide)) (by decide)
    (by decide) (by decide) (by omega) (by decide) (by omega) (by decide) hNP_s2_one
    (by simpa [show BitVec.ofNat 32 (32 * 2) = 64#32 by decide] using hFroSlot 2 (by decide))
    (by vreg_norm) (by vreg_norm; rw [show (64 : Int64).toBitVec.setWidth 32 = 64#32 by decide])
    (by vreg_norm) (by vreg_norm; exact bv32_pos8) hmemS2 (hasVerifyRodata_constOnep hFro3.2)
    hFro3 fun d4 hlp4 hmem4' hFro4 => ?_)
  refine verifyStep_jal (pc := 0x994) (sz := 2) (tgt := 0x9dc) (rd := .x0) (off := 72)
    (by decide) (by decide) (by decide) (by decide) ?_
  let wsF := setSlotWords wsA 2 constOnepWords
  have hwsFL : wsF.length = 96 := setSlotWords_len hwsAL (by decide) (by decide)
  have hmem4Ws : d4.dmem =⋆ WordsAt (sp - 112#32) (stkOld.take 24) ⋆
      (WordsAt sp16 stkHi0 ⋆ (WordsAt wsPtr wsF ⋆ R)) := by
    rw [← Std.ExtHashMap.sep_assoc (WordsAt (wsPtr + 64#32) constOnepWords),
      show (64#32 : BitVec 32) = BitVec.ofNat 32 (32 * 2) by decide,
      show (96#32 : BitVec 32) = BitVec.ofNat 32 (32 * 3) by decide,
      wordsAt_ws_rejoin hwsAL (by decide) (by decide)] at hmem4'
    have c1 := Std.ExtHashMap.sep_comm_l (WordsAt wsPtr wsF)
      (WordsAt (sp - 112#32) (stkOld.take 24)) (WordsAt sp16 stkHi0 ⋆ R)
    have c2 := Std.ExtHashMap.sep_comm_l (WordsAt wsPtr wsF) (WordsAt sp16 stkHi0) R
    rw [c1, c2] at hmem4'
    exact hmem4'
  have hjacF : jacPtOfSlots wsF = ⟨qx, qyEff, 1⟩ := by
    have h0 : slotM wsF 0 = toFp qx := by
      dsimp only [wsF, wsA]
      rw [slotM_setSlotWords hwsAL (by decide) (by decide) (by decide), ite_eq_right (by decide),
        slotM_setSlotWords (setSlotWords_len hwsCL (slotWords_len hwsCL (by decide)) (by decide))
          (slotWords_len hwsCL (by decide)) (by decide) (by decide), ite_eq_right (by decide),
        slotM_setSlotWords hwsCL (slotWords_len hwsCL (by decide)) (by decide) (by decide),
        ite_eq_left rfl]
      exact hs3M
    have h1 : slotM wsF 1 = toFp qyEff := by
      dsimp only [wsF, wsA]
      rw [slotM_setSlotWords hwsAL (by decide) (by decide) (by decide), ite_eq_right (by decide),
        slotM_setSlotWords (setSlotWords_len hwsCL (slotWords_len hwsCL (by decide)) (by decide))
          (slotWords_len hwsCL (by decide)) (by decide) (by decide), ite_eq_left rfl]
      exact hs4M
    have h2 : slotM wsF 2 = 1 := by
      dsimp only [wsF]
      rw [slotM_setSlotWords hwsAL (by decide) (by decide) (by decide), ite_eq_left rfl,
        evalWords32_constOnep]
      apply Fin.ext
      change ((p256Delta % p256) * (p256RInv % p256)) % p256 = 1 % p256
      decide
    unfold jacPtOfSlots
    rw [h0, h1, h2, toFp_val_of_lt hQeffOn.1, toFp_val_of_lt hQeffOn.2.1]
    rfl
  have hOnF : (jacPtOfSlots wsF).onCurve := by
    rw [hjacF]
    refine ⟨⟨hQeffOn.1, hQeffOn.2.1, show 1 < p256 by decide⟩, Or.inr ?_⟩
    simpa [fpSqr, fpMul, Nat.mul_one, show (1 : Nat) % p256 = 1 by decide,
      Nat.mod_eq_of_lt hQeffOn.1, Nat.mod_eq_of_lt (by decide : b256 < p256)] using hQeffOn.2.2
  have hClF : Slot2Clean wsF := by
    right
    unfold slotVal
    rw [slotWords_setSlotWords hwsAL (by decide) (by decide) (by decide), ite_eq_left rfl,
      evalWords32_constOnep]
    decide
  have hAffF : jacToAff (jacPtOfSlots wsF) =
      affAdd (jacToAff (jacPtOfSlots ws))
        (if negFlag ≠ 0#32 then affNeg (.pt qx qy) else .pt qx qy) := by
    have hPinf : jacToAff (jacPtOfSlots ws) = .inf := by
      unfold jacToAff
      have hz : (jacPtOfSlots ws).Z % p256 = 0 := by
        rw [← hjacC]
        have hm0 : slotM wsC 2 = 0 := slotM_eq_zero_iff.mpr (by rw [hZ0]; rfl)
        simp [jacPtOfSlots, hm0]
      rw [ite_eq_left hz]
    rw [hPinf, affAdd_inf_left, hQeffEq, hjacF]
    exact jacToAff_mk1 hQeffOn.1 hQeffOn.2.1 hQeffOn
  have hkeep : ∀ j, j ∈ [9, 10, 11] → slotWords wsF j = slotWords ws j := by
    intro j hj
    rcases (by simp at hj; exact hj : j = 9 ∨ j = 10 ∨ j = 11) with rfl | rfl | rfl
    · dsimp only [wsF, wsA]
      rw [slotWords_setSlotWords hwsAL (by decide) (by decide) (by decide),
        ite_eq_right (by decide),
        slotWords_setSlotWords (setSlotWords_len hwsCL (slotWords_len hwsCL (by decide)) (by
          decide))
          (slotWords_len hwsCL (by decide)) (by decide) (by decide), ite_eq_right (by decide),
        slotWords_setSlotWords hwsCL (slotWords_len hwsCL (by decide)) (by decide) (by decide),
        ite_eq_right (by decide), hs9]
    · dsimp only [wsF, wsA]
      rw [slotWords_setSlotWords hwsAL (by decide) (by decide) (by decide),
        ite_eq_right (by decide),
        slotWords_setSlotWords (setSlotWords_len hwsCL (slotWords_len hwsCL (by decide)) (by
          decide))
          (slotWords_len hwsCL (by decide)) (by decide) (by decide), ite_eq_right (by decide),
        slotWords_setSlotWords hwsCL (slotWords_len hwsCL (by decide)) (by decide) (by decide),
        ite_eq_right (by decide), hs10]
    · dsimp only [wsF, wsA]
      rw [slotWords_setSlotWords hwsAL (by decide) (by decide) (by decide),
        ite_eq_right (by decide),
        slotWords_setSlotWords (setSlotWords_len hwsCL (slotWords_len hwsCL (by decide)) (by
          decide))
          (slotWords_len hwsCL (by decide)) (by decide) (by decide), ite_eq_right (by decide),
        slotWords_setSlotWords hwsCL (slotWords_len hwsCL (by decide)) (by decide) (by decide),
        ite_eq_right (by decide), hs11]
  exact hRetStep _ (stkOld.take 24) wsF (by simp [hstkLen]) hwsFL hOnF hClF hAffF
    (hkeep 9 (by simp)) (hkeep 10 (by simp)) (hkeep 11 (by simp))
    (by vreg_norm; rw [hlp4.1]; vreg_norm; exact hsp3) hmem4Ws hFro4

private theorem point_add_case_h0 {d4 : MachineData 32}
    {wsPtr sp sp16 negFlag : BitVec 32} {ws ws3 stkLo3 stkHi0 : List (BitVec 32)}
    {qx qy qyEff : Nat} {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (hlo3L : stkLo3.length = 24) (hws3L : ws3.length = 96) (hstkHi0L : stkHi0.length = 4)
    (hPon : (jacPtOfSlots ws).onCurve)
    (hsp112Eq : sp16 - 96#32 = sp - 112#32)
    (hsp16Nat : sp16.toNat = sp.toNat - 16) (hspGe : 112 ≤ sp.toNat)
    (hsp16Al : sp16.toNat % 4 = 0) (hsp16Fit : sp16.toNat + 16 ≤ 2 ^ 32)
    (hwsAl : wsPtr.toNat % 4 = 0) (hwsFit : wsPtr.toNat + 384 ≤ 2 ^ 32)
    (hspRo : 0x0d24 ≤ (sp - 112#32).toNat ∧ (sp - 112#32).toNat + 112 ≤ 0x1000)
    (hwsRo : 0x0d24 ≤ wsPtr.toNat ∧ wsPtr.toNat + 384 ≤ 0x1000)
    (hdisjWs_stk : (sp - 112#32).toNat + 112 ≤ wsPtr.toNat ∨
      wsPtr.toNat + 384 ≤ (sp - 112#32).toNat)
    (hFstk : FramePreserved (sp - 112#32) 28 F) (hFws : FramePreserved wsPtr 96 F)
    (hQeffEq : (if negFlag ≠ 0#32 then affNeg (.pt qx qy) else .pt qx qy) = .pt qx qyEff)
    (hQeffOn : (AffPt.pt qx qyEff).onCurve)
    (hjac3 : jacPtOfSlots ws3 = jacPtOfSlots ws)
    (hZ3ne : slotM ws3 2 ≠ 0)
    (hH0 : slotVal ws3 6 = 0) (hH0iff : slotVal ws3 6 = 0 ↔ slotM ws3 6 = 0)
    (hR0iff : slotVal ws3 7 = 0 ↔ slotM ws3 7 = 0)
    (hHM : slotM ws3 6 = toFp qx * slotM ws3 2 ^ 2 - slotM ws3 0)
    (hRM : slotM ws3 7 = toFp qyEff * slotM ws3 2 ^ 3 - slotM ws3 1)
    (hws3_9 : slotWords ws3 9 = slotWords ws 9)
    (hws3_10 : slotWords ws3 10 = slotWords ws 10)
    (hws3_11 : slotWords ws3 11 = slotWords ws 11)
    (hstk1 : stkHi0[1]'(by omega) = wsPtr)
    (hsp4 : d4.regs.get .x2 = sp16)
    (hmem3 : d4.dmem =⋆ WordsAt (sp16 - 96#32) stkLo3 ⋆
      (WordsAt wsPtr ws3 ⋆ (WordsAt sp16 stkHi0 ⋆ R)))
    (hro3 : HasVerifyRodata d4.dmem) (hF3 : F d4.dmem)
    (hRetStep : ∀ (dF : MachineData 32) (stkLoF wsF : List (BitVec 32)),
      stkLoF.length = 24 → wsF.length = 96 →
      (jacPtOfSlots wsF).onCurve → Slot2Clean wsF →
      jacToAff (jacPtOfSlots wsF) =
        affAdd (jacToAff (jacPtOfSlots ws))
          (if negFlag ≠ 0#32 then affNeg (.pt qx qy) else .pt qx qy) →
      slotWords wsF 9 = slotWords ws 9 →
      slotWords wsF 10 = slotWords ws 10 →
      slotWords wsF 11 = slotWords ws 11 →
      dF.regs.get .x2 = sp16 →
      (dF.dmem =⋆ WordsAt (sp - 112#32) stkLoF ⋆ (WordsAt sp16 stkHi0 ⋆ (WordsAt wsPtr wsF ⋆ R))) →
      (F dF.dmem ∧ HasVerifyRodata dF.dmem) →
      Eventually verifyStep post ⟨dF, Int64.ofNat 0x9dc⟩) :
    Eventually verifyStep post ⟨d4, Int64.ofNat 0x9ac⟩ := by
  let Fro : Mem 32 → Prop := fun dm => F dm ∧ HasVerifyRodata dm
  have hd4m : d4.dmem = d4.dmem := rfl
  have hFroWs : FramePreserved wsPtr 96 Fro :=
    framePreserved_and hFws (framePreserved_rodata hwsRo.1 hwsRo.2)
  have hFroSlot : ∀ i (hi : i < 12), FramePreserved (wsPtr + BitVec.ofNat 32 (32 * i)) 8 Fro :=
    fun i hi => framePreserved_slot hwsFit hi hFroWs
  have h64Nat : (wsPtr + 64#32).toNat = wsPtr.toNat + 64 := by
    simp only [BitVec.toNat_add, show (64#32 : BitVec 32).toNat = 64 by decide]; omega
  have hmem3Re : d4.dmem =⋆ WordsAt (sp - 112#32) stkLo3 ⋆
      (WordsAt sp16 stkHi0 ⋆ (WordsAt wsPtr ws3 ⋆ R)) := by
    have hm := hmem3
    rw [hsp112Eq] at hm
    have c := Std.ExtHashMap.sep_comm_l (WordsAt wsPtr ws3) (WordsAt sp16 stkHi0) R
    rw [c] at hm
    exact hm
  have hstkHas3 : MemHasWords d4.dmem sp16 stkHi0 := by
    have c := Std.ExtHashMap.sep_comm_l (WordsAt (sp - 112#32) stkLo3) (WordsAt sp16 stkHi0)
      (WordsAt wsPtr ws3 ⋆ R)
    exact memHasWords_of_sep (c ▸ hmem3Re) (by rw [hstkHi0L]; decide)
  have hwsHas3 : MemHasWords d4.dmem wsPtr ws3 := by
    have c := Std.ExtHashMap.sep_comm_l (WordsAt (sp - 112#32) stkLo3) (WordsAt wsPtr ws3)
      (WordsAt sp16 stkHi0 ⋆ R)
    have hm := hmem3; rw [hsp112Eq] at hm
    exact memHasWords_of_sep (c ▸ hm) (by rw [hws3L]; decide)
  have hslotHas3 : ∀ i (hi : i < 12),
      MemHasWords d4.dmem (wsPtr + BitVec.ofNat 32 (32 * i)) (slotWords ws3 i) := fun i hi => by
    have h1 := memHasWords_slice hwsHas3 (by rw [hws3L]; decide) (off := 8 * i) (len :=
      8) (by omega)
    simpa only [slotWords, show 4 * (8 * i) = 32 * i by omega] using h1
  refine verifyStep_lw (pc := 0x9ac) (sz := 2) (rd := .x10) (rs1 := .x2) (off := 4) (v := wsPtr)
    (by decide)
    (by rw [hd4m, hsp4, bv32_pos4]
        have h := memHasWords_idx hstkHas3 (by rw [hstkHi0L]; decide) (i := 1) (by omega)
        simpa [hstk1] using h)
    (by rw [hsp4, bv32_pos4]; exact aligned_base_idx (k := 1) hsp16Al (by omega)) ?_
  refine verifyStep_alu (pc := 0x9ae) (sz := 4) (op := .ADDI .x10 .x10 (.int64 224))
    (by decide) rfl ?_
  refine verifyStep_jal (pc := 0x9b2) (sz := 2) (tgt := 0x51e) (rd := .x1) (off := -1172)
    (by decide) (by decide) (by decide) (by decide) ?_
  have h224Nat : (wsPtr + 224#32).toNat = wsPtr.toNat + 224 := by
    simp only [BitVec.toNat_add, show (224#32 : BitVec 32).toNat = 224 by decide]; omega
  refine eventually_verifyStep_join (is_zero8_spec (base := wsPtr + 224#32) (retPc := 0x9b4)
    (xs := slotWords ws3 7) (slotWords_len hws3L (by decide)) (by decide) (by decide)
    (by omega) (by omega) (by vreg_norm)
    (by vreg_norm; rw [show (224 : Int64).toBitVec.setWidth 32 = 224#32 by decide])
    (by rw [hd4m]; have h := hslotHas3 7 (by decide)
        rwa [show BitVec.ofNat 32 (32 * 7) = 224#32 by decide] at h)
    fun d5 hd5m hlp5 ha0_5 => ?_)
  have hsp5 : d5.regs.get .x2 = sp16 := by rw [hlp5.1]; vreg_norm; exact hsp4
  have hd5m' : d5.dmem = d4.dmem := hd5m
  refine verifyStep_beq (pc := 0x9b4) (sz := 2) (tgt := 0x9c4) (rs1 := .x10) (rs2 := .x0)
    (off := 16) (by decide) (by decide) (by decide) (by decide) ?_
  rw [ha0_5, RegFile.get_x0]
  have hPzNe : (jacPtOfSlots ws).Z % p256 ≠ 0 := by
    rw [← hjac3]; intro hz
    have h1 := toFp_eq_zero_iff.mpr hz
    exact hZ3ne (by simpa [jacPtOfSlots, toFp_val_self] using h1)
  have hPxEq : fpMul (jacPtOfSlots ws).X (fpSqr (fpInv (jacPtOfSlots ws).Z)) = qx := by
    have hHm0 := hH0iff.mp hH0
    rw [hHM] at hHm0
    have hxEq : slotM ws3 0 = toFp qx * slotM ws3 2 ^ 2 := by grobner
    have hzi : toFp (fpInv (jacPtOfSlots ws3).Z) * slotM ws3 2 = 1 := by
      have h1 := congrArg toFp (fpInv_mul_eq_one (a :=
        (jacPtOfSlots ws3).Z) (by rw [hjac3]; exact hPzNe))
      rw [toFp_mul] at h1
      have h2 : toFp (jacPtOfSlots ws3).Z = slotM ws3 2 := toFp_val_self (slotM ws3 2)
      rw [h2] at h1
      simpa [show toFp 1 = 1 by decide] using h1
    have hpxF : toFp (fpMul (jacPtOfSlots ws3).X (fpSqr (fpInv (jacPtOfSlots ws3).Z))) =
        toFp qx := by
      simp only [toFp_mul, toFp_sqr]
      have hx0 : toFp (jacPtOfSlots ws3).X = slotM ws3 0 := toFp_val_self (slotM ws3 0)
      rw [hx0]
      grobner
    rw [← hjac3]
    have hv := congrArg Fin.val hpxF
    have hltX : fpMul (jacPtOfSlots ws3).X (fpSqr (fpInv (jacPtOfSlots ws3).Z)) < p256 :=
      Nat.mod_lt _ (by decide)
    rw [toFp_val_of_lt hltX, toFp_val_of_lt hQeffOn.1] at hv
    exact hv
  by_cases hR0 : slotVal ws3 7 = 0
  · -- Subcase 2a: `H = 0, R_ = 0` → `P = Q`, call `prog_dbl`!
    have hR0' : evalWords32 (slotWords ws3 7) = 0 := hR0
    rw [ite_eq_left hR0', ite_eq_right (by decide : 1#32 ≠ 0#32)]
    have hPyEq : fpMul (jacPtOfSlots ws).Y
        (fpMul (fpSqr (fpInv (jacPtOfSlots ws).Z)) (fpInv (jacPtOfSlots ws).Z)) = qyEff := by
      have hRm0 := hR0iff.mp hR0
      rw [hRM] at hRm0
      have hyEq : slotM ws3 1 = toFp qyEff * slotM ws3 2 ^ 3 := by grobner
      have hzi : toFp (fpInv (jacPtOfSlots ws3).Z) * slotM ws3 2 = 1 := by
        have h1 := congrArg toFp (fpInv_mul_eq_one (a :=
          (jacPtOfSlots ws3).Z) (by rw [hjac3]; exact hPzNe))
        rw [toFp_mul] at h1
        have h2 : toFp (jacPtOfSlots ws3).Z = slotM ws3 2 := toFp_val_self (slotM ws3 2)
        rw [h2] at h1
        simpa [show toFp 1 = 1 by decide] using h1
      have hpyF : toFp (fpMul (jacPtOfSlots ws3).Y
          (fpMul (fpSqr (fpInv (jacPtOfSlots ws3).Z)) (fpInv (jacPtOfSlots ws3).Z))) =
          toFp qyEff := by
        simp only [toFp_mul, toFp_sqr]
        have hy0 : toFp (jacPtOfSlots ws3).Y = slotM ws3 1 := toFp_val_self (slotM ws3 1)
        rw [hy0]
        grobner
      rw [← hjac3]
      have hv := congrArg Fin.val hpyF
      have hltY : fpMul (jacPtOfSlots ws3).Y
          (fpMul (fpSqr (fpInv (jacPtOfSlots ws3).Z)) (fpInv (jacPtOfSlots ws3).Z)) < p256 :=
        Nat.mod_lt _ (by decide)
      rw [toFp_val_of_lt hltY, toFp_val_of_lt hQeffOn.2.1] at hv
      exact hv
    refine verifyStep_la (pc := 0x9b6) (rd := .x10) (addr := 0x0bb0#32) (hi := 0) (lo := 506)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine verifyStep_lw (pc := 0x9be) (sz := 2) (rd := .x11) (rs1 := .x2) (off := 4)
      (v := wsPtr) (by decide)
      (by vreg_norm; rw [hd5m', hsp5, bv32_pos4]
          have h := memHasWords_idx hstkHas3 (by rw [hstkHi0L]; decide) (i := 1) (by omega)
          simpa [hstk1] using h)
      (by vreg_norm; rw [hsp5, bv32_pos4]; exact aligned_base_idx (k := 1) hsp16Al (by omega)) ?_
    refine verifyStep_jal (pc := 0x9c0) (sz := 2) (tgt := 0x8d4) (rd := .x1) (off := -236)
      (by decide) (by decide) (by decide) (by decide) ?_
    have hmemDbl : d5.dmem =⋆ WordsAt (sp16 - 96#32) stkLo3 ⋆
        (WordsAt wsPtr ws3 ⋆ (WordsAt sp16 stkHi0 ⋆ R)) := by
      rw [hd5m']; exact hmem3
    refine eventually_verifyStep_join (exec_ops_spec (retPc := 0x9c2) (hs := progDblHalfs)
      (fr := fun _ => false) progDbl_valid hlo3L hws3L (by decide) (by decide)
      (by decide) (by decide) (by omega) hsp16Al hwsAl
      (by rw [hsp112Eq]; exact ⟨hspRo.1, by omega⟩) hwsRo
      (by rw [hsp112Eq]; rcases hdisjWs_stk with h | h <;> omega)
      (by rw [hsp112Eq]; exact fun dm a v h h1 h2 => hFstk dm a v h h1 (by omega)) hFws
      (fun _ hf => by cases hf) (by vreg_norm) (by vreg_norm; exact hsp5) (by vreg_norm)
      (by vreg_norm) hmemDbl (hasVerifyRodata_progDbl (hd5m'.symm ▸ hro3))
      (hd5m'.symm ▸ hro3) (hd5m'.symm ▸ hF3)
      fun d6 stkLo6 ws6 hlo6L hws6L hM6 _ hTouch6 hsp6 hmem6 hro6 hF6 => ?_)
    refine verifyStep_jal (pc := 0x9c2) (sz := 2) (tgt := 0x9dc) (rd := .x0) (off := 26)
      (by decide) (by decide) (by decide) (by decide) ?_
    have hmem6Re : d6.dmem =⋆ WordsAt (sp - 112#32) stkLo6 ⋆
        (WordsAt sp16 stkHi0 ⋆ (WordsAt wsPtr ws6 ⋆ R)) := by
      rw [hsp112Eq] at hmem6
      have c := Std.ExtHashMap.sep_comm_l (WordsAt wsPtr ws6) (WordsAt sp16 stkHi0) R
      rw [c] at hmem6
      exact hmem6
    have ⟨hD0, hD1, hD2⟩ := progDbl_jacDouble (fun j => slotM ws3 j.val)
    have ⟨hOn6, hCl6, hAff6⟩ := jacPtOfSlots_onCurve_double (hjac3.symm ▸ hPon) hZ3ne
      ((hM6 0).trans hD0) ((hM6 1).trans hD1) ((hM6 2).trans hD2)
    rw [hjac3] at hAff6
    have hPeqQ : jacToAff (jacPtOfSlots ws) = .pt qx qyEff := by
      rw [jacToAff_eq_pair hPzNe, hPxEq, hPyEq]
    exact hRetStep _ stkLo6 ws6 hlo6L hws6L hOn6 hCl6
      (by rw [hAff6, hQeffEq, ← hPeqQ])
      ((hTouch6 9 progDbl_untouched.2.2.1).trans hws3_9)
      ((hTouch6 10 progDbl_untouched.2.2.2.1).trans hws3_10)
      ((hTouch6 11 progDbl_untouched.2.2.2.2).trans hws3_11)
      (by vreg_norm; exact hsp6) hmem6Re ⟨hF6, hro6⟩
  · -- Subcase 2b: `H = 0, R_ ≠ 0` → `P = -Q`, set `Z ← 0` (`∞`)!
    have hRne0 : evalWords32 (slotWords ws3 7) ≠ 0 := hR0
    rw [ite_eq_right hRne0, ite_eq_left rfl]
    have hPyNe : fpMul (jacPtOfSlots ws).Y
        (fpMul (fpSqr (fpInv (jacPtOfSlots ws).Z)) (fpInv (jacPtOfSlots ws).Z)) ≠ qyEff := by
      intro hpyEq
      have hRm0 : slotM ws3 7 = 0 := by
        rw [hRM]
        have hzi : toFp (fpInv (jacPtOfSlots ws3).Z) * slotM ws3 2 = 1 := by
          have h1 := congrArg toFp (fpInv_mul_eq_one (a :=
            (jacPtOfSlots ws3).Z) (by rw [hjac3]; exact hPzNe))
          rw [toFp_mul] at h1
          have h2 : toFp (jacPtOfSlots ws3).Z = slotM ws3 2 := toFp_val_self (slotM ws3 2)
          rw [h2] at h1
          simpa [show toFp 1 = 1 by decide] using h1
        have hpyF : toFp (fpMul (jacPtOfSlots ws3).Y
            (fpMul (fpSqr (fpInv (jacPtOfSlots ws3).Z)) (fpInv (jacPtOfSlots ws3).Z))) =
            toFp qyEff := by
          rw [hjac3, hpyEq]
        simp only [toFp_mul, toFp_sqr] at hpyF
        have hy0 : toFp (jacPtOfSlots ws3).Y = slotM ws3 1 := toFp_val_self (slotM ws3 1)
        rw [hy0] at hpyF
        grobner
      exact hR0 (hR0iff.mpr hRm0)
    refine verifyStep_lw (pc := 0x9c4) (sz := 2) (rd := .x10) (rs1 := .x2) (off := 4)
      (v := wsPtr) (by decide)
      (by rw [hd5m', hsp5, bv32_pos4]
          have h := memHasWords_idx hstkHas3 (by rw [hstkHi0L]; decide) (i := 1) (by omega)
          simpa [hstk1] using h)
      (by rw [hsp5, bv32_pos4]; exact aligned_base_idx (k := 1) hsp16Al (by omega)) ?_
    refine verifyStep_aluRun (pc := 0x9c6) (n := 2) (pcEnd := 0x9cc)
      (ops := [(0x9c6, .ADDI .x10 .x10 (.int64 64)), (0x9ca, .ADDI .x11 .x0 (.int64 8))])
      (by decide) ?_
    refine verifyStep_jal (pc := 0x9cc) (sz := 2) (tgt := 0x512) (rd := .x1) (off := -1210)
      (by decide) (by decide) (by decide) (by decide) ?_
    have hmemS2 : d5.dmem =⋆ WordsAt (wsPtr + 64#32) (slotWords ws3 2) ⋆
        ((WordsAt wsPtr (ws3.take 16) ⋆ WordsAt (wsPtr + 96#32) (ws3.drop 24)) ⋆
          (WordsAt (sp - 112#32) stkLo3 ⋆ (WordsAt sp16 stkHi0 ⋆ R))) := by
      rw [hd5m']
      have c := Std.ExtHashMap.sep_comm_l (WordsAt (sp16 - 96#32) stkLo3) (WordsAt wsPtr ws3)
        (WordsAt sp16 stkHi0 ⋆ R)
      rw [c, hsp112Eq] at hmem3
      rw [wordsAt_ws_slice hws3L (by decide : 2 < 12), Std.ExtHashMap.sep_assoc] at hmem3
      simpa [show BitVec.ofNat 32 (32 * 2) = 64#32 by decide,
        show BitVec.ofNat 32 (32 * 3) = 96#32 by decide] using hmem3
    have hFslot2 : FramePreserved (wsPtr + 64#32) 8 Fro := by
      have h := hFroSlot 2 (by decide)
      rwa [show BitVec.ofNat 32 (32 * 2) = 64#32 by decide] at h
    refine eventually_verifyStep_join (zero_w_spec (n := 8) (retPc := 0x9ce)
      (by decide) (slotWords_len hws3L (by decide)) (by decide) (by decide) (by omega)
      (by omega) hFslot2 (by vreg_norm)
      (by vreg_norm; rw [show (64 : Int64).toBitVec.setWidth 32 = 64#32 by decide])
      (by vreg_norm; exact bv32_pos8) hmemS2 (hd5m'.symm ▸ ⟨hF3, hro3⟩)
      fun d6 hlp6 hmem6 hFro6 => ?_)
    refine verifyStep_jal (pc := 0x9ce) (sz := 2) (tgt := 0x9dc) (rd := .x0) (off := 14)
      (by decide) (by decide) (by decide) (by decide) ?_
    let wsF := setSlotWords ws3 2 (List.replicate 8 0#32)
    have hwsFL : wsF.length = 96 := setSlotWords_len hws3L (by decide) (by decide)
    have hmem6Re : d6.dmem =⋆ WordsAt (sp - 112#32) stkLo3 ⋆
        (WordsAt sp16 stkHi0 ⋆ (WordsAt wsPtr wsF ⋆ R)) := by
      rw [← Std.ExtHashMap.sep_assoc (WordsAt (wsPtr + 64#32) (List.replicate 8 0#32)),
        show (64#32 : BitVec 32) = BitVec.ofNat 32 (32 * 2) by decide,
        show (96#32 : BitVec 32) = BitVec.ofNat 32 (32 * 3) by decide,
        wordsAt_ws_rejoin hws3L (by decide) (by decide)] at hmem6
      have c1 := Std.ExtHashMap.sep_comm_l (WordsAt wsPtr wsF)
        (WordsAt (sp - 112#32) stkLo3) (WordsAt sp16 stkHi0 ⋆ R)
      have c2 := Std.ExtHashMap.sep_comm_l (WordsAt wsPtr wsF) (WordsAt sp16 stkHi0) R
      rw [c1, c2] at hmem6
      exact hmem6
    have hZ0F : slotVal wsF 2 = 0 := by
      unfold slotVal wsF
      rw [slotWords_setSlotWords hws3L (by decide) (by decide) (by decide), ite_eq_left rfl,
        evalWords32_replicate_zero]
    have hOnF : (jacPtOfSlots wsF).onCurve := by
      refine ⟨⟨(slotM wsF 0).isLt, (slotM wsF 1).isLt, (slotM wsF 2).isLt⟩, Or.inl ?_⟩
      have hm0 : slotM wsF 2 = 0 := slotM_eq_zero_iff.mpr (by rw [hZ0F]; rfl)
      simp [jacPtOfSlots, hm0]
    have hAffF : jacToAff (jacPtOfSlots wsF) =
        affAdd (jacToAff (jacPtOfSlots ws))
          (if negFlag ≠ 0#32 then affNeg (.pt qx qy) else .pt qx qy) := by
      have hL : jacToAff (jacPtOfSlots wsF) = .inf := by
        unfold jacToAff
        have hm0 : slotM wsF 2 = 0 := slotM_eq_zero_iff.mpr (by rw [hZ0F]; rfl)
        simp [jacPtOfSlots, hm0]
      rw [hL, hQeffEq, jacToAff_eq_pair hPzNe, hPxEq]
      unfold affAdd
      simp [hPyNe]
    have hkeepF : ∀ j, j ∈ [9, 10, 11] → slotWords wsF j = slotWords ws j := by
      intro j hj
      rcases (by simp at hj; exact hj : j = 9 ∨ j = 10 ∨ j = 11) with rfl | rfl | rfl
      · dsimp only [wsF]
        rw [slotWords_setSlotWords hws3L (by decide) (by decide) (by decide),
          ite_eq_right (by decide), hws3_9]
      · dsimp only [wsF]
        rw [slotWords_setSlotWords hws3L (by decide) (by decide) (by decide),
          ite_eq_right (by decide), hws3_10]
      · dsimp only [wsF]
        rw [slotWords_setSlotWords hws3L (by decide) (by decide) (by decide),
          ite_eq_right (by decide), hws3_11]
    exact hRetStep _ stkLo3 wsF hlo3L hwsFL hOnF (Or.inl hZ0F) hAffF
      (hkeepF 9 (by simp)) (hkeepF 10 (by simp)) (hkeepF 11 (by simp))
      (by vreg_norm; rw [hlp6.1]; vreg_norm; exact hsp5) hmem6Re hFro6

private theorem point_add_case_nz {d2 : MachineData 32}
    {wsPtr sp sp16 negFlag : BitVec 32} {ws wsC stkOld stkHi0 : List (BitVec 32)}
    {qx qy qyEff : Nat} {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (hwsCL : wsC.length = 96) (hstkLen : stkOld.length = 28) (hstkHi0L : stkHi0.length = 4)
    (hPon : (jacPtOfSlots ws).onCurve)
    (hsp112Eq : sp16 - 96#32 = sp - 112#32)
    (hsp16Nat : sp16.toNat = sp.toNat - 16) (hspGe : 112 ≤ sp.toNat)
    (hsp16Al : sp16.toNat % 4 = 0) (hsp16Fit : sp16.toNat + 16 ≤ 2 ^ 32)
    (hwsAl : wsPtr.toNat % 4 = 0) (hwsFit : wsPtr.toNat + 384 ≤ 2 ^ 32)
    (hspRo : 0x0d24 ≤ (sp - 112#32).toNat ∧ (sp - 112#32).toNat + 112 ≤ 0x1000)
    (hwsRo : 0x0d24 ≤ wsPtr.toNat ∧ wsPtr.toNat + 384 ≤ 0x1000)
    (hdisjWs_stk : (sp - 112#32).toNat + 112 ≤ wsPtr.toNat ∨
      wsPtr.toNat + 384 ≤ (sp - 112#32).toNat)
    (hFstk : FramePreserved (sp - 112#32) 28 F) (hFws : FramePreserved wsPtr 96 F)
    (hQeffEq : (if negFlag ≠ 0#32 then affNeg (.pt qx qy) else .pt qx qy) = .pt qx qyEff)
    (hQeffOn : (AffPt.pt qx qyEff).onCurve)
    (hjacC : jacPtOfSlots wsC = jacPtOfSlots ws)
    (hZneM : slotM wsC 2 ≠ 0)
    (hs3M : slotM wsC 3 = toFp qx) (hs4M : slotM wsC 4 = toFp qyEff)
    (hs9 : slotWords wsC 9 = slotWords ws 9)
    (hs10 : slotWords wsC 10 = slotWords ws 10)
    (hs11 : slotWords wsC 11 = slotWords ws 11)
    (hstk1 : stkHi0[1]'(by omega) = wsPtr)
    (hsp2 : d2.regs.get .x2 = sp16)
    (hmC : d2.dmem =⋆ WordsAt (sp - 112#32) (stkOld.take 24) ⋆
      (WordsAt sp16 stkHi0 ⋆ (WordsAt wsPtr wsC ⋆ R)))
    (hFroC : F d2.dmem ∧ HasVerifyRodata d2.dmem)
    (hRetStep : ∀ (dF : MachineData 32) (stkLoF wsF : List (BitVec 32)),
      stkLoF.length = 24 → wsF.length = 96 →
      (jacPtOfSlots wsF).onCurve → Slot2Clean wsF →
      jacToAff (jacPtOfSlots wsF) =
        affAdd (jacToAff (jacPtOfSlots ws))
          (if negFlag ≠ 0#32 then affNeg (.pt qx qy) else .pt qx qy) →
      slotWords wsF 9 = slotWords ws 9 →
      slotWords wsF 10 = slotWords ws 10 →
      slotWords wsF 11 = slotWords ws 11 →
      dF.regs.get .x2 = sp16 →
      (dF.dmem =⋆ WordsAt (sp - 112#32) stkLoF ⋆ (WordsAt sp16 stkHi0 ⋆ (WordsAt wsPtr wsF ⋆ R))) →
      (F dF.dmem ∧ HasVerifyRodata dF.dmem) →
      Eventually verifyStep post ⟨dF, Int64.ofNat 0x9dc⟩) :
    Eventually verifyStep post ⟨d2, Int64.ofNat 0x996⟩ := by
  have hd2m : d2.dmem = d2.dmem := rfl
  have hstkHasC : MemHasWords d2.dmem sp16 stkHi0 := by
    have c := Std.ExtHashMap.sep_comm_l (WordsAt (sp - 112#32) (stkOld.take 24))
      (WordsAt sp16 stkHi0) (WordsAt wsPtr wsC ⋆ R)
    exact memHasWords_of_sep (c ▸ hmC) (by rw [hstkHi0L]; decide)
  refine verifyStep_la (pc := 0x996) (rd := .x10) (addr := 0x0bd8#32) (hi := 0) (lo := 578)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine verifyStep_lw (pc := 0x99e) (sz := 2) (rd := .x11) (rs1 := .x2) (off := 4) (v := wsPtr)
    (by decide)
    (by vreg_norm; rw [hd2m, hsp2, bv32_pos4]
        have h := memHasWords_idx hstkHasC (by rw [hstkHi0L]; decide) (i := 1) (by omega)
        simpa [hstk1] using h)
    (by vreg_norm; rw [hsp2, bv32_pos4]; exact aligned_base_idx (k := 1) hsp16Al (by omega)) ?_
  refine verifyStep_jal (pc := 0x9a0) (sz := 2) (tgt := 0x8d4) (rd := .x1) (off := -204)
    (by decide) (by decide) (by decide) (by decide) ?_
  have hmemP1 : d2.dmem =⋆ WordsAt (sp16 - 96#32) (stkOld.take 24) ⋆
      (WordsAt wsPtr wsC ⋆ (WordsAt sp16 stkHi0 ⋆ R)) := by
    rw [hd2m, hsp112Eq]
    have c := Std.ExtHashMap.sep_comm_l (WordsAt sp16 stkHi0) (WordsAt wsPtr wsC) R
    rw [c] at hmC
    exact hmC
  refine eventually_verifyStep_join (exec_ops_spec (retPc := 0x9a2) (hs := progAddP1Halfs)
    (fr := fun _ => false) progAddP1_valid (by simp [hstkLen]) hwsCL (by decide) (by decide)
    (by decide) (by decide) (by omega) hsp16Al hwsAl
    (by rw [hsp112Eq]; exact ⟨hspRo.1, by omega⟩) hwsRo
    (by rw [hsp112Eq]; rcases hdisjWs_stk with h | h <;> omega)
    (by rw [hsp112Eq]; exact fun dm a v h h1 h2 => hFstk dm a v h h1 (by omega)) hFws
    (fun _ hf => by cases hf) (by vreg_norm) (by vreg_norm; exact hsp2) (by vreg_norm)
    (by vreg_norm) hmemP1 (hasVerifyRodata_progAddP1 (hd2m.symm ▸ hFroC.2))
    (hd2m.symm ▸ hFroC.2) (hd2m.symm ▸ hFroC.1)
    fun d3 stkLo3 ws3 hlo3L hws3L hM3 hFr3 hTouch3 hsp3 hmem3 hro3 hF3 => ?_)
  have hmem3Re : d3.dmem =⋆ WordsAt (sp - 112#32) stkLo3 ⋆
      (WordsAt sp16 stkHi0 ⋆ (WordsAt wsPtr ws3 ⋆ R)) := by
    rw [hsp112Eq] at hmem3
    have c := Std.ExtHashMap.sep_comm_l (WordsAt wsPtr ws3) (WordsAt sp16 stkHi0) R
    rw [c] at hmem3
    exact hmem3
  have hstkHas3 : MemHasWords d3.dmem sp16 stkHi0 := by
    have c := Std.ExtHashMap.sep_comm_l (WordsAt (sp - 112#32) stkLo3) (WordsAt sp16 stkHi0)
      (WordsAt wsPtr ws3 ⋆ R)
    exact memHasWords_of_sep (c ▸ hmem3Re) (by rw [hstkHi0L]; decide)
  have hwsHas3 : MemHasWords d3.dmem wsPtr ws3 := by
    have c := Std.ExtHashMap.sep_comm_l (WordsAt (sp - 112#32) stkLo3) (WordsAt wsPtr ws3)
      (WordsAt sp16 stkHi0 ⋆ R)
    rw [hsp112Eq] at hmem3
    exact memHasWords_of_sep (c ▸ hmem3) (by rw [hws3L]; decide)
  have hslotHas3 : ∀ i (hi : i < 12),
      MemHasWords d3.dmem (wsPtr + BitVec.ofNat 32 (32 * i)) (slotWords ws3 i) := fun i hi => by
    have h1 := memHasWords_slice hwsHas3 (by rw [hws3L]; decide) (off := 8 * i) (len :=
      8) (by omega)
    simpa only [slotWords, show 4 * (8 * i) = 32 * i by omega] using h1
  have hws3_0 : slotWords ws3 0 = slotWords wsC 0 := hTouch3 0 progAddP1_untouched.1
  have hws3_1 : slotWords ws3 1 = slotWords wsC 1 := hTouch3 1 progAddP1_untouched.2.1
  have hws3_2 : slotWords ws3 2 = slotWords wsC 2 := hTouch3 2 progAddP1_untouched.2.2.1
  have hws3_9 : slotWords ws3 9 = slotWords ws 9 :=
    (hTouch3 9 progAddP1_untouched.2.2.2.2.2.1).trans hs9
  have hws3_10 : slotWords ws3 10 = slotWords ws 10 :=
    (hTouch3 10 progAddP1_untouched.2.2.2.2.2.2.1).trans hs10
  have hws3_11 : slotWords ws3 11 = slotWords ws 11 :=
    (hTouch3 11 progAddP1_untouched.2.2.2.2.2.2.2).trans hs11
  have hjac3 : jacPtOfSlots ws3 = jacPtOfSlots ws := by
    rw [← hjacC]; unfold jacPtOfSlots slotM slotVal; rw [hws3_0, hws3_1, hws3_2]
  have hHlt : slotVal ws3 6 < p256 := hFr3 6 progAddP1_frozen.1
  have hRlt : slotVal ws3 7 < p256 := hFr3 7 progAddP1_frozen.2
  have hHM : slotM ws3 6 = toFp qx * slotM ws3 2 ^ 2 - slotM ws3 0 := by
    have hm6 : slotM ws3 6 = mopEvalFp progAddP1Halfs (fun j => slotM wsC j.val) 6 := hM3 6
    rw [hm6, (progAddP1_eval _).1]
    change slotM wsC 3 * (slotM wsC 2 * slotM wsC 2) - slotM wsC 0 = _
    rw [hs3M]
    have : slotM ws3 0 = slotM wsC 0 ∧ slotM ws3 2 = slotM wsC 2 := by
      unfold slotM slotVal; rw [hws3_0, hws3_2]; exact ⟨rfl, rfl⟩
    rw [this.1, this.2]; grobner
  have hRM : slotM ws3 7 = toFp qyEff * slotM ws3 2 ^ 3 - slotM ws3 1 := by
    have hm7 : slotM ws3 7 = mopEvalFp progAddP1Halfs (fun j => slotM wsC j.val) 7 := hM3 7
    rw [hm7, (progAddP1_eval _).2]
    change slotM wsC 4 * (slotM wsC 2 * (slotM wsC 2 * slotM wsC 2)) - slotM wsC 1 = _
    rw [hs4M]
    have : slotM ws3 1 = slotM wsC 1 ∧ slotM ws3 2 = slotM wsC 2 := by
      unfold slotM slotVal; rw [hws3_1, hws3_2]; exact ⟨rfl, rfl⟩
    rw [this.1, this.2]; grobner
  have hH0iff : slotVal ws3 6 = 0 ↔ slotM ws3 6 = 0 := by
    rw [slotM_eq_zero_iff, Nat.mod_eq_of_lt hHlt]
  have hR0iff : slotVal ws3 7 = 0 ↔ slotM ws3 7 = 0 := by
    rw [slotM_eq_zero_iff, Nat.mod_eq_of_lt hRlt]
  refine verifyStep_lw (pc := 0x9a2) (sz := 2) (rd := .x10) (rs1 := .x2) (off := 4) (v := wsPtr)
    (by decide)
    (by rw [hsp3, bv32_pos4]
        have h := memHasWords_idx hstkHas3 (by rw [hstkHi0L]; decide) (i := 1) (by omega)
        simpa [hstk1] using h)
    (by rw [hsp3, bv32_pos4]; exact aligned_base_idx (k := 1) hsp16Al (by omega)) ?_
  refine verifyStep_alu (pc := 0x9a4) (sz := 4) (op := .ADDI .x10 .x10 (.int64 192))
    (by decide) rfl ?_
  refine verifyStep_jal (pc := 0x9a8) (sz := 2) (tgt := 0x51e) (rd := .x1) (off := -1162)
    (by decide) (by decide) (by decide) (by decide) ?_
  have h192Nat : (wsPtr + 192#32).toNat = wsPtr.toNat + 192 := by
    simp only [BitVec.toNat_add, show (192#32 : BitVec 32).toNat = 192 by decide]; omega
  refine eventually_verifyStep_join (is_zero8_spec (base := wsPtr + 192#32) (retPc := 0x9aa)
    (xs := slotWords ws3 6) (slotWords_len hws3L (by decide)) (by decide) (by decide) (by omega)
    (by omega) (by vreg_norm)
    (by vreg_norm; rw [show (192 : Int64).toBitVec.setWidth 32 = 192#32 by decide])
    (by have h := hslotHas3 6 (by decide)
        rwa [show BitVec.ofNat 32 (32 * 6) = 192#32 by decide] at h)
    fun d4 hd4m hlp4 ha0_4 => ?_)
  have hsp4 : d4.regs.get .x2 = sp16 := by rw [hlp4.1]; vreg_norm; exact hsp3
  refine verifyStep_beq (pc := 0x9aa) (sz := 2) (tgt := 0x9d0) (rs1 := .x10) (rs2 := .x0)
    (off := 38) (by decide) (by decide) (by decide) (by decide) ?_
  rw [ha0_4, RegFile.get_x0]
  by_cases hH0 : slotVal ws3 6 = 0
  · have hH0' : evalWords32 (slotWords ws3 6) = 0 := hH0
    rw [ite_eq_left hH0', ite_eq_right (by decide : 1#32 ≠ 0#32)]
    have hZ3ne : slotM ws3 2 ≠ 0 := by unfold slotM slotVal; rw [hws3_2]; exact hZneM
    exact point_add_case_h0 hlo3L hws3L hstkHi0L hPon hsp112Eq hsp16Nat hspGe hsp16Al hsp16Fit
      hwsAl hwsFit hspRo hwsRo hdisjWs_stk hFstk hFws hQeffEq hQeffOn hjac3 hZ3ne hH0 hH0iff
      hR0iff hHM hRM hws3_9 hws3_10 hws3_11 hstk1 hsp4 (hd4m.symm ▸ hmem3) (hd4m.symm ▸ hro3)
      (hd4m.symm ▸ hF3) hRetStep
  · have hHne0 : evalWords32 (slotWords ws3 6) ≠ 0 := hH0
    rw [ite_eq_right hHne0, ite_eq_left rfl]
    have hZ3ne : slotM ws3 2 ≠ 0 := by unfold slotM slotVal; rw [hws3_2]; exact hZneM
    have hHneM : slotM ws3 6 ≠ 0 := fun h0 => hH0 (hH0iff.mpr h0)
    refine verifyStep_la (pc := 0x9d0) (rd := .x10) (addr := 0x0bea#32) (hi := 0) (lo := 538)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine verifyStep_lw (pc := 0x9d8) (sz := 2) (rd := .x11) (rs1 := .x2) (off := 4)
      (v := wsPtr) (by decide)
      (by vreg_norm; rw [hd4m, hsp4, bv32_pos4]
          have h := memHasWords_idx hstkHas3 (by rw [hstkHi0L]; decide) (i := 1) (by omega)
          simpa [hstk1] using h)
      (by vreg_norm; rw [hsp4, bv32_pos4]; exact aligned_base_idx (k := 1) hsp16Al (by omega)) ?_
    refine verifyStep_jal (pc := 0x9da) (sz := 2) (tgt := 0x8d4) (rd := .x1) (off := -262)
      (by decide) (by decide) (by decide) (by decide) ?_
    have hmemP2 : d4.dmem =⋆ WordsAt (sp16 - 96#32) stkLo3 ⋆
        (WordsAt wsPtr ws3 ⋆ (WordsAt sp16 stkHi0 ⋆ R)) := by
      rw [hd4m]; exact hmem3
    refine eventually_verifyStep_join (exec_ops_spec (retPc := 0x9dc) (hs := progAddP2Halfs)
      (fr := fun _ => false) progAddP2_valid hlo3L hws3L (by decide) (by decide)
      (by decide) (by decide) (by omega) hsp16Al hwsAl
      (by rw [hsp112Eq]; exact ⟨hspRo.1, by omega⟩) hwsRo
      (by rw [hsp112Eq]; rcases hdisjWs_stk with h | h <;> omega)
      (by rw [hsp112Eq]; exact fun dm a v h h1 h2 => hFstk dm a v h h1 (by omega)) hFws
      (fun _ hf => by cases hf) (by vreg_norm) (by vreg_norm; exact hsp4) (by vreg_norm)
      (by vreg_norm) hmemP2 (hasVerifyRodata_progAddP2 (hd4m.symm ▸ hro3))
      (hd4m.symm ▸ hro3) (hd4m.symm ▸ hF3)
      fun d5 stkLo5 ws5 hlo5L hws5L hM5 _ hTouch5 hsp5 hmem5 hro5 hF5 => ?_)
    have hmem5Re : d5.dmem =⋆ WordsAt (sp - 112#32) stkLo5 ⋆
        (WordsAt sp16 stkHi0 ⋆ (WordsAt wsPtr ws5 ⋆ R)) := by
      rw [hsp112Eq] at hmem5
      have c := Std.ExtHashMap.sep_comm_l (WordsAt wsPtr ws5) (WordsAt sp16 stkHi0) R
      rw [c] at hmem5
      exact hmem5
    have ⟨hA0, hA1, hA2⟩ := progAddP2_jacAdd (fun j => slotM ws3 j.val) qx qyEff
      hZ3ne hHM hRM hHneM
    let Qjac : JacPt := ⟨qx, qyEff, 1⟩
    have hQjacOn : Qjac.onCurve := by
      refine ⟨⟨hQeffOn.1, hQeffOn.2.1, show 1 < p256 by decide⟩, Or.inr ?_⟩
      simpa [Qjac, fpSqr, fpMul, Nat.mul_one, show (1 : Nat) % p256 = 1 by decide,
        Nat.mod_eq_of_lt hQeffOn.1, Nat.mod_eq_of_lt (by decide : b256 < p256)] using hQeffOn.2.2
    have hSOn : (jacAdd (jacPtOfSlots ws3) Qjac).onCurve :=
      jacAdd_onCurve (hjac3.symm ▸ hPon) hQjacOn
    have hjac5 : jacPtOfSlots ws5 = jacAdd (jacPtOfSlots ws3) Qjac := by
      have hCan := hSOn.1
      unfold jacPtOfSlots
      have hx : (slotM ws5 0).val = (jacAdd (jacPtOfSlots ws3) Qjac).X := by
        have hm0 : slotM ws5 0 = mopEvalFp progAddP2Halfs (fun j => slotM ws3 j.val) 0 := hM5 0
        rw [hm0, hA0]
        exact toFp_val_of_lt hCan.1
      have hy : (slotM ws5 1).val = (jacAdd (jacPtOfSlots ws3) Qjac).Y := by
        have hm1 : slotM ws5 1 = mopEvalFp progAddP2Halfs (fun j => slotM ws3 j.val) 1 := hM5 1
        rw [hm1, hA1]
        exact toFp_val_of_lt hCan.2.1
      have hz : (slotM ws5 2).val = (jacAdd (jacPtOfSlots ws3) Qjac).Z := by
        have hm2 : slotM ws5 2 = mopEvalFp progAddP2Halfs (fun j => slotM ws3 j.val) 2 := hM5 2
        rw [hm2, hA2]
        exact toFp_val_of_lt hCan.2.2
      cases hJ : jacAdd (jacPtOfSlots ws3) Qjac with
      | mk X Y Z =>
        rw [hJ] at hx hy hz
        dsimp only at hx hy hz
        rw [hx, hy, hz]
        exact hJ.symm
    have hCl5 : Slot2Clean ws5 := by
      right
      intro hz
      have hm0 : slotM ws5 2 = 0 := slotM_eq_zero_iff.mpr hz
      have hmHZ : slotM ws5 2 = slotM ws3 6 * slotM ws3 2 := by
        have hm2 : slotM ws5 2 = mopEvalFp progAddP2Halfs (fun j => slotM ws3 j.val) 2 := hM5 2
        have h3 : (jacAdd (jacPtOfSlots ws3) Qjac).Z =
            fpMul (fpMul (jacPtOfSlots ws3).Z 1)
              (fpSub (fpMul qx (fpSqr (jacPtOfSlots ws3).Z))
                (fpMul (jacPtOfSlots ws3).X (fpSqr 1))) := by
          have hZ1n : (jacPtOfSlots ws3).Z % p256 ≠ 0 := by
            intro h0
            exact hZ3ne
              (by simpa [jacPtOfSlots, toFp_val_self] using toFp_eq_zero_iff.mpr h0)
          have hHval : toFp (fpSub (fpMul qx (fpSqr (jacPtOfSlots ws3).Z))
              (fpMul (jacPtOfSlots ws3).X (fpSqr 1))) = slotM ws3 6 := by
            simp only [toFp_sub, toFp_mul, toFp_sqr, jacPtOfSlots, toFp_val_self, hHM]
            have : toFp 1 = 1 := by decide
            rw [this]; grobner
          have hHnat : fpSub (fpMul qx (fpSqr (jacPtOfSlots ws3).Z))
              (fpMul (jacPtOfSlots ws3).X (fpSqr 1)) ≠ 0 := fun h0 => by
            rw [h0] at hHval; exact hHneM (by rw [← hHval]; decide)
          dsimp only [jacAdd, Qjac]
          rw [ite_eq_right hZ1n, ite_eq_right (by decide : (1 : Nat) % p256 ≠ 0),
            ite_eq_right (fun h => hHnat h.1)]
          rfl
        have hA2' : toFp (jacAdd (jacPtOfSlots ws3) Qjac).Z = slotM ws3 6 * slotM ws3 2 := by
          rw [h3]
          simp only [toFp_mul, toFp_sub, toFp_sqr, jacPtOfSlots, toFp_val_self, hHM]
          have : toFp 1 = 1 := by decide
          rw [this]; grobner
        exact (hm2.trans hA2).trans hA2'
      rw [hmHZ] at hm0
      exact hZ3ne (fp_mul_cancel hHneM (by rw [Fin.mul_zero]; exact hm0))
    have hAff5 : jacToAff (jacPtOfSlots ws5) =
        affAdd (jacToAff (jacPtOfSlots ws))
          (if negFlag ≠ 0#32 then affNeg (.pt qx qy) else .pt qx qy) := by
      rw [hjac5, jacAdd_toAff (hjac3.symm ▸ hPon) hQjacOn, hjac3, hQeffEq]
      rw [jacToAff_mk1 hQeffOn.1 hQeffOn.2.1 hQeffOn]
    exact hRetStep d5 stkLo5 ws5 hlo5L hws5L (hjac5.symm ▸ hSOn) hCl5 hAff5
      ((hTouch5 9 progAddP2_untouched.1).trans hws3_9)
      ((hTouch5 10 progAddP2_untouched.2.1).trans hws3_10)
      ((hTouch5 11 progAddP2_untouched.2.2).trans hws3_11)
      hsp5 hmem5Re ⟨hF5, hro5⟩

private theorem point_add_neg_branch {d1 : MachineData 32} {wsPtr sp sp16 : BitVec 32}
    {ws ws1 stkOld stkHi0 : List (BitVec 32)} {qx qy : Nat}
    {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (hws1L : ws1.length = 96) (hstkHi0L : stkHi0.length = 4)
    (hsp16Al : sp16.toNat % 4 = 0) (hsp16Fit : sp16.toNat + 16 ≤ 2 ^ 32)
    (hwsAl : wsPtr.toNat % 4 = 0) (hwsFit : wsPtr.toNat + 384 ≤ 2 ^ 32)
    (hwsRo : 0x0d24 ≤ wsPtr.toNat ∧ wsPtr.toNat + 384 ≤ 0x1000)
    (hstk1 : stkHi0[1]'(by omega) = wsPtr)
    (hFroSlot : ∀ i, i < 12 →
      FramePreserved (wsPtr + BitVec.ofNat 32 (32 * i)) 8 (fun dm => F dm ∧ HasVerifyRodata dm))
    (hws1_keep : ∀ i, i ∈ [0, 1, 2, 9, 10, 11] → slotWords ws1 i = slotWords ws i)
    (hws1_3M : slotM ws1 3 = toFp qx) (hws1_4M : slotM ws1 4 = toFp qy)
    (hsp_d1 : d1.regs.get .x2 = sp16)
    (hmemWs1 : d1.dmem =⋆ WordsAt (sp - 112#32) (stkOld.take 24) ⋆
      (WordsAt sp16 stkHi0 ⋆ (WordsAt wsPtr ws1 ⋆ R)))
    (hFro1 : F d1.dmem ∧ HasVerifyRodata d1.dmem)
    (hChkr : ∀ (dC : MachineData 32) (wsC : List (BitVec 32)),
      wsC.length = 96 →
      slotWords wsC 0 = slotWords ws 0 → slotWords wsC 1 = slotWords ws 1 →
      slotWords wsC 2 = slotWords ws 2 →
      slotM wsC 3 = toFp qx → slotM wsC 4 = toFp (fpOpp qy) →
      slotWords wsC 9 = slotWords ws 9 → slotWords wsC 10 = slotWords ws 10 →
      slotWords wsC 11 = slotWords ws 11 →
      dC.regs.get .x2 = sp16 →
      (dC.dmem =⋆ WordsAt (sp - 112#32) (stkOld.take 24) ⋆
        (WordsAt sp16 stkHi0 ⋆ (WordsAt wsPtr wsC ⋆ R))) →
      (F dC.dmem ∧ HasVerifyRodata dC.dmem) →
      Eventually verifyStep post ⟨dC, Int64.ofNat 0x96e⟩) :
    Eventually verifyStep post ⟨d1, Int64.ofNat 0x956⟩ := by
  let Fro : Mem 32 → Prop := fun dm => F dm ∧ HasVerifyRodata dm
  have hstkHas1 : MemHasWords d1.dmem sp16 stkHi0 := by
    have c := Std.ExtHashMap.sep_comm_l (WordsAt (sp - 112#32) (stkOld.take 24))
      (WordsAt sp16 stkHi0) (WordsAt wsPtr ws1 ⋆ R)
    exact memHasWords_of_sep (c ▸ hmemWs1) (by rw [hstkHi0L]; decide)
  refine verifyStep_lw (pc := 0x956) (sz := 2) (rd := .x10) (rs1 := .x2) (off := 4) (v := wsPtr)
    (by decide)
    (by rw [hsp_d1, bv32_pos4]
        have h := memHasWords_idx hstkHas1 (by rw [hstkHi0L]; decide) (i := 1) (by omega)
        simpa [hstk1] using h)
    (by rw [hsp_d1, bv32_pos4]; exact aligned_base_idx (k := 1) hsp16Al (by omega)) ?_
  refine verifyStep_aluRun (pc := 0x958) (n := 2) (pcEnd := 0x95e)
    (ops := [(0x958, .ADDI .x10 .x10 (.int64 160)), (0x95c, .ADDI .x11 .x0 (.int64 8))])
    (by decide) ?_
  refine verifyStep_jal (pc := 0x95e) (sz := 2) (tgt := 0x512) (rd := .x1) (off := -1100)
    (by decide) (by decide) (by decide) (by decide) ?_
  have h160Nat : (wsPtr + 160#32).toNat = wsPtr.toNat + 160 := by
    simp only [BitVec.toNat_add, show (160#32 : BitVec 32).toNat = 160 by decide]; omega
  have h128Nat : (wsPtr + 128#32).toNat = wsPtr.toNat + 128 := by
    simp only [BitVec.toNat_add, show (128#32 : BitVec 32).toNat = 128 by decide]; omega
  have hmemS5 : d1.dmem =⋆ WordsAt (wsPtr + 160#32) (slotWords ws1 5) ⋆
      ((WordsAt wsPtr (ws1.take 40) ⋆ WordsAt (wsPtr + 192#32) (ws1.drop 48)) ⋆
        (WordsAt (sp - 112#32) (stkOld.take 24) ⋆ (WordsAt sp16 stkHi0 ⋆ R))) := by
    have c1 := Std.ExtHashMap.sep_comm_l (WordsAt sp16 stkHi0) (WordsAt wsPtr ws1) R
    have c2 := Std.ExtHashMap.sep_comm_l (WordsAt (sp - 112#32) (stkOld.take 24))
      (WordsAt wsPtr ws1) (WordsAt sp16 stkHi0 ⋆ R)
    rw [c1, c2] at hmemWs1
    rw [wordsAt_ws_slice hws1L (by decide : 5 < 12), Std.ExtHashMap.sep_assoc] at hmemWs1
    simpa [show BitVec.ofNat 32 (32 * 5) = 160#32 by decide,
      show BitVec.ofNat 32 (32 * 6) = 192#32 by decide] using hmemWs1
  have hFslot5 : FramePreserved (wsPtr + 160#32) 8 Fro := by
    have h := hFroSlot 5 (by decide)
    rwa [show BitVec.ofNat 32 (32 * 5) = 160#32 by decide] at h
  refine eventually_verifyStep_join (zero_w_spec (n := 8) (retPc := 0x960)
    (by decide) (slotWords_len hws1L (by decide)) (by decide) (by decide) (by omega)
    (by omega) hFslot5 (by vreg_norm)
    (by vreg_norm; rw [show (160 : Int64).toBitVec.setWidth 32 = 160#32 by decide])
    (by vreg_norm; exact bv32_pos8) hmemS5 hFro1 fun d2 hlp2 hmem2 hFro2 => ?_)
  have hsp_d2 : d2.regs.get .x2 = sp16 := by rw [hlp2.1]; vreg_norm; exact hsp_d1
  let ws2 := setSlotWords ws1 5 (List.replicate 8 0#32)
  have hws2L : ws2.length = 96 := setSlotWords_len hws1L (by decide) (by decide)
  have hmemWs2 : d2.dmem =⋆ WordsAt (sp - 112#32) (stkOld.take 24) ⋆
      (WordsAt sp16 stkHi0 ⋆ (WordsAt wsPtr ws2 ⋆ R)) := by
    rw [← Std.ExtHashMap.sep_assoc (WordsAt (wsPtr + 160#32) (List.replicate 8 0#32)),
      show (160#32 : BitVec 32) = BitVec.ofNat 32 (32 * 5) by decide,
      show (192#32 : BitVec 32) = BitVec.ofNat 32 (32 * 6) by decide,
      wordsAt_ws_rejoin hws1L (by decide) (by decide)] at hmem2
    have c1 := Std.ExtHashMap.sep_comm_l (WordsAt wsPtr ws2)
      (WordsAt (sp - 112#32) (stkOld.take 24)) (WordsAt sp16 stkHi0 ⋆ R)
    have c2 := Std.ExtHashMap.sep_comm_l (WordsAt wsPtr ws2) (WordsAt sp16 stkHi0) R
    rw [c1, c2] at hmem2
    exact hmem2
  have hstkHas2 : MemHasWords d2.dmem sp16 stkHi0 := by
    have c := Std.ExtHashMap.sep_comm_l (WordsAt (sp - 112#32) (stkOld.take 24))
      (WordsAt sp16 stkHi0) (WordsAt wsPtr ws2 ⋆ R)
    exact memHasWords_of_sep (c ▸ hmemWs2) (by rw [hstkHi0L]; decide)
  have hwsHas2 : MemHasWords d2.dmem wsPtr ws2 := by
    have c1 := Std.ExtHashMap.sep_comm_l (WordsAt sp16 stkHi0) (WordsAt wsPtr ws2) R
    have c2 := Std.ExtHashMap.sep_comm_l (WordsAt (sp - 112#32) (stkOld.take 24))
      (WordsAt wsPtr ws2) (WordsAt sp16 stkHi0 ⋆ R)
    rw [c1, c2] at hmemWs2
    exact memHasWords_of_sep hmemWs2 (by rw [hws2L]; decide)
  refine verifyStep_lw (pc := 0x960) (sz := 2) (rd := .x13) (rs1 := .x2) (off := 4) (v := wsPtr)
    (by decide)
    (by rw [hsp_d2, bv32_pos4]
        have h := memHasWords_idx hstkHas2 (by rw [hstkHi0L]; decide) (i := 1) (by omega)
        simpa [hstk1] using h)
    (by rw [hsp_d2, bv32_pos4]; exact aligned_base_idx (k := 1) hsp16Al (by omega)) ?_
  refine verifyStep_aluRun (pc := 0x962) (n := 3) (pcEnd := 0x96c)
    (ops := [(0x962, .ADDI .x10 .x13 (.int64 128)), (0x966, .ADDI .x11 .x13 (.int64 160)),
      (0x96a, .ADD .x12 .x0 .x10)]) (by decide) ?_
  refine verifyStep_jal (pc := 0x96c) (sz := 2) (tgt := 0x60e) (rd := .x1) (off := -862)
    (by decide) (by decide) (by decide) (by decide) ?_
  have hmemS4 : d2.dmem =⋆ WordsAt (wsPtr + 128#32) (slotWords ws2 4) ⋆
      ((WordsAt wsPtr (ws2.take 32) ⋆ WordsAt (wsPtr + 160#32) (ws2.drop 40)) ⋆
        (WordsAt (sp - 112#32) (stkOld.take 24) ⋆ (WordsAt sp16 stkHi0 ⋆ R))) := by
    have c1 := Std.ExtHashMap.sep_comm_l (WordsAt sp16 stkHi0) (WordsAt wsPtr ws2) R
    have c2 := Std.ExtHashMap.sep_comm_l (WordsAt (sp - 112#32) (stkOld.take 24))
      (WordsAt wsPtr ws2) (WordsAt sp16 stkHi0 ⋆ R)
    rw [c1, c2] at hmemWs2
    rw [wordsAt_ws_slice hws2L (by decide : 4 < 12), Std.ExtHashMap.sep_assoc] at hmemWs2
    simpa [show BitVec.ofNat 32 (32 * 4) = 128#32 by decide,
      show BitVec.ofNat 32 (32 * 5) = 160#32 by decide] using hmemWs2
  have hhas5 : MemHasWords d2.dmem (wsPtr + 160#32) (slotWords ws2 5) := by
    have h1 := memHasWords_slice hwsHas2 (by rw [hws2L]; decide) (off := 40) (len := 8) (by omega)
    simpa only [slotWords, show 4 * 40 = 160 by decide] using h1
  have hhas4 : MemHasWords d2.dmem (wsPtr + 128#32) (slotWords ws2 4) := by
    have h1 := memHasWords_slice hwsHas2 (by rw [hws2L]; decide) (off := 32) (len := 8) (by omega)
    simpa only [slotWords, show 4 * 32 = 128 by decide] using h1
  have hFslot4 : FramePreserved (wsPtr + 128#32) 8 Fro := by
    have h := hFroSlot 4 (by decide)
    rwa [show BitVec.ofNat 32 (32 * 4) = 128#32 by decide] at h
  have hNP45 : NonPartialOverlap (wsPtr + 128#32) (wsPtr + 160#32) 8 := by
    have h := nonPartialOverlap_slots hwsFit (by decide : 4 < 12) (by decide : 5 < 12)
    rwa [show BitVec.ofNat 32 (32 * 4) = 128#32 by decide,
      show BitVec.ofNat 32 (32 * 5) = 160#32 by decide] at h
  refine eventually_verifyStep_join (fe_sub_spec (retPc := 0x96e)
    (xs := slotWords ws2 5) (ys := slotWords ws2 4)
    (slotWords_len hws2L (by decide)) (slotWords_len hws2L (by decide))
    (slotWords_len hws2L (by decide)) (by decide) (by decide) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hNP45 (Or.inl rfl) hFslot4
    (by vreg_norm) (by vreg_norm; rw [show (128 : Int64).toBitVec.setWidth 32 = 128#32 by decide])
    (by vreg_norm; rw [show (160 : Int64).toBitVec.setWidth 32 = 160#32 by decide])
    (by vreg_norm; rw [show (128 : Int64).toBitVec.setWidth 32 = 128#32 by decide])
    hmemS4 hFro2.2 hFro2 hhas5 hhas4 fun d3 negOut hnegL hnegEq hsp3 _ hmem3 _ hFro3 => ?_)
  let ws3 := setSlotWords ws2 4 negOut
  have hws3L : ws3.length = 96 := setSlotWords_len hws2L hnegL (by decide)
  have hmemWs3 : d3.dmem =⋆ WordsAt (sp - 112#32) (stkOld.take 24) ⋆
      (WordsAt sp16 stkHi0 ⋆ (WordsAt wsPtr ws3 ⋆ R)) := by
    rw [← Std.ExtHashMap.sep_assoc (WordsAt (wsPtr + 128#32) negOut),
      show (128#32 : BitVec 32) = BitVec.ofNat 32 (32 * 4) by decide,
      show (160#32 : BitVec 32) = BitVec.ofNat 32 (32 * 5) by decide,
      wordsAt_ws_rejoin hws2L hnegL (by decide)] at hmem3
    have c1 := Std.ExtHashMap.sep_comm_l (WordsAt wsPtr ws3)
      (WordsAt (sp - 112#32) (stkOld.take 24)) (WordsAt sp16 stkHi0 ⋆ R)
    have c2 := Std.ExtHashMap.sep_comm_l (WordsAt wsPtr ws3) (WordsAt sp16 stkHi0) R
    rw [c1, c2] at hmem3
    exact hmem3
  have hws3_keep : ∀ i, i ∈ [0, 1, 2, 9, 10, 11] → slotWords ws3 i = slotWords ws i := by
    intro i hi
    rcases (by simp at hi; exact hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 9 ∨ i = 10 ∨ i = 11) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    · dsimp only [ws3, ws2]
      rw [slotWords_setSlotWords hws2L hnegL (by decide) (by decide), ite_eq_right (by decide),
        slotWords_setSlotWords hws1L (by decide) (by decide) (by decide), ite_eq_right (by decide)]
      exact hws1_keep _ (by simp)
  have hws3_3M : slotM ws3 3 = toFp qx := by
    dsimp only [ws3, ws2]
    rw [slotM_setSlotWords hws2L hnegL (by decide) (by decide), ite_eq_right (by decide),
      slotM_setSlotWords hws1L (by decide) (by decide) (by decide), ite_eq_right (by decide)]
    exact hws1_3M
  have hws3_4M : slotM ws3 4 = toFp (fpOpp qy) := by
    dsimp only [ws3]
    rw [slotM_setSlotWords hws2L hnegL (by decide) (by decide), ite_eq_left rfl]
    have h1 : toFp (evalWords32 negOut) =
        toFp (fpSub (slotVal ws2 5) (slotVal ws2 4)) := by
      apply Fin.ext
      change evalWords32 negOut % p256 = fpSub (slotVal ws2 5) (slotVal ws2 4) % p256
      dsimp only [slotVal]
      rw [hnegEq]
      unfold fpSub
      rw [Nat.mod_mod]
    have h5z : slotM ws2 5 = 0 := by
      dsimp only [ws2]
      rw [slotM_setSlotWords hws1L (by decide) (by decide) (by decide), ite_eq_left rfl,
        evalWords32_replicate_zero]
      exact Fin.zero_mul _
    have h4q : slotM ws2 4 = toFp qy := by
      dsimp only [ws2]
      rw [slotM_setSlotWords hws1L (by decide) (by decide) (by decide), ite_eq_right (by decide)]
      exact hws1_4M
    rw [h1, toFp_sub, toFp_opp]
    unfold slotM at h5z h4q
    grobner
  exact hChkr d3 ws3 hws3L (hws3_keep 0 (by simp)) (hws3_keep 1 (by simp))
    (hws3_keep 2 (by simp)) hws3_3M hws3_4M (hws3_keep 9 (by simp))
    (hws3_keep 10 (by simp)) (hws3_keep 11 (by simp))
    (by rw [hsp3]; vreg_norm; exact hsp_d2) hmemWs3 hFro3

/-- Full specification of `point_add_aff_ws` (`0x940..0x9e0`): adds `(if negFlag ≠
  0 then -Q else Q)`
to the Jacobian point in workspace slots `0, 1, 2`, using 112 bytes of stack `[sp - 112, sp)`. -/
theorem point_add_aff_ws_spec {d : MachineData 32} {wsPtr ptPtr sp negFlag : BitVec 32}
    {ws qxWs qyWs stkOld : List (BitVec 32)} {qx qy retPc : Nat}
    {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (hwsLen : ws.length = 96) (hqxLen : qxWs.length = 8) (hqyLen : qyWs.length = 8)
    (hstkLen : stkOld.length = 28)
    (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (hQon : (AffPt.pt qx qy).onCurve)
    (hqxM : toFp (evalWords32 qxWs) * toFp p256RInv = toFp qx)
    (hqyM : toFp (evalWords32 qyWs) * toFp p256RInv = toFp qy)
    (hPon : (jacPtOfSlots ws).onCurve) (hClean : Slot2Clean ws)
    (hspGe : 112 ≤ sp.toNat) (hspAl : sp.toNat % 4 = 0)
    (hwsAl : wsPtr.toNat % 4 = 0) (hptAl : ptPtr.toNat % 4 = 0)
    (hptFit : ptPtr.toNat + 64 ≤ 2 ^ 32)
    (hspRo : 0x0d24 ≤ (sp - 112#32).toNat ∧ (sp - 112#32).toNat + 112 ≤ 0x1000)
    (hwsRo : 0x0d24 ≤ wsPtr.toNat ∧ wsPtr.toNat + 384 ≤ 0x1000)
    (hdisjWs_stk : (sp - 112#32).toNat + 112 ≤ wsPtr.toNat ∨
      wsPtr.toNat + 384 ≤ (sp - 112#32).toNat)
    (hdisjPt_stk : (sp - 112#32).toNat + 112 ≤ ptPtr.toNat ∨
      ptPtr.toNat + 64 ≤ (sp - 112#32).toNat)
    (hdisjPt_slot34 : (wsPtr + 96#32).toNat + 64 ≤ ptPtr.toNat ∨
      ptPtr.toNat + 64 ≤ (wsPtr + 96#32).toNat)
    (hFstk : FramePreserved (sp - 112#32) 28 F) (hFws : FramePreserved wsPtr 96 F)
    (hra : d.regs.get .x1 = BitVec.ofNat 32 retPc) (hsp : d.regs.get .x2 = sp)
    (ha0 : d.regs.get .x10 = wsPtr) (ha1 : d.regs.get .x11 = ptPtr)
    (ha2 : d.regs.get .x12 = negFlag)
    (hmem : d.dmem =⋆ WordsAt (sp - 112#32) stkOld ⋆ (WordsAt wsPtr ws ⋆ R))
    (hHasPt : MemHasWords d.dmem ptPtr (qxWs ++ qyWs))
    (hro : HasVerifyRodata d.dmem) (hFd : F d.dmem)
    (hpost : ∀ (d' : MachineData 32) (stk' ws' : List (BitVec 32)),
      stk'.length = 28 → ws'.length = 96 →
      (jacPtOfSlots ws').onCurve → Slot2Clean ws' →
      jacToAff (jacPtOfSlots ws') =
        affAdd (jacToAff (jacPtOfSlots ws))
          (if negFlag ≠ 0#32 then affNeg (.pt qx qy) else .pt qx qy) →
      slotWords ws' 9 = slotWords ws 9 →
      slotWords ws' 10 = slotWords ws 10 →
      slotWords ws' 11 = slotWords ws 11 →
      d'.regs.get .x2 = sp →
      (d'.dmem =⋆ WordsAt (sp - 112#32) stk' ⋆ (WordsAt wsPtr ws' ⋆ R)) →
      HasVerifyRodata d'.dmem → F d'.dmem →
      post ⟨d', Int64.ofNat retPc⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0x940⟩ := by
  let sp16 := sp - 16#32
  have hsp112Eq : sp16 - 96#32 = sp - 112#32 := by
    simp only [sp16, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have hsp16Nat : sp16.toNat = sp.toNat - 16 := by
    simp only [sp16, BitVec.toNat_sub, show (16#32 : BitVec 32).toNat = 16 by decide]
    have := sp.isLt; omega
  have hsp112Nat : (sp - 112#32).toNat = sp.toNat - 112 := by
    simp only [BitVec.toNat_sub, show (112#32 : BitVec 32).toNat = 112 by decide]
    have := sp.isLt; omega
  have hsp16Al : sp16.toNat % 4 = 0 := by omega
  have hsp16Fit : sp16.toNat + 16 ≤ 2 ^ 32 := by have := sp.isLt; omega
  have hwsFit : wsPtr.toNat + 384 ≤ 2 ^ 32 := by omega
  have hspAdd96 : sp - 112#32 + 96#32 = sp16 := by
    rw [← hsp112Eq, BitVec.sub_eq_add_neg, BitVec.add_assoc,
      show (-96#32 : BitVec 32) + 96#32 = 0#32 by decide, BitVec.add_zero]
  have hstkSplit : WordsAt (sp - 112#32) stkOld =
      WordsAt (sp - 112#32) (stkOld.take 24) ⋆ WordsAt sp16 (stkOld.drop 24) := by
    have h := WordsAt_append (sp - 112#32) (stkOld.take 24) (stkOld.drop 24) (by simp [hstkLen])
    rw [List.take_append_drop, List.length_take_of_le (by omega : 24 ≤ stkOld.length)] at h
    simpa [show BitVec.ofNat 32 (4 * 24) = 96#32 by decide, hspAdd96] using h
  rw [hstkSplit, Std.ExtHashMap.sep_assoc] at hmem
  have hmemHi : d.dmem =⋆ WordsAt sp16 (stkOld.drop 24) ⋆
      (WordsAt (sp - 112#32) (stkOld.take 24) ⋆ (WordsAt wsPtr ws ⋆ R)) := by
    have h := Std.ExtHashMap.sep_comm_l (WordsAt (sp - 112#32) (stkOld.take 24))
      (WordsAt sp16 (stkOld.drop 24)) (WordsAt wsPtr ws ⋆ R)
    exact h ▸ hmem
  let Fpt : Mem 32 → Prop := fun dm =>
    F dm ∧ HasVerifyRodata dm ∧ MemHasWords dm ptPtr (qxWs ++ qyWs)
  let Fro : Mem 32 → Prop := fun dm => F dm ∧ HasVerifyRodata dm
  have hFptHi : FramePreserved sp16 4 Fpt :=
    framePreserved_and (fun dm a v h h1 h2 => hFstk dm a v h (by omega) (by omega)) <|
      framePreserved_and (framePreserved_rodata (by omega) (by omega))
        (framePreserved_hasWords hsp16Fit (by simp [hqxLen, hqyLen]; omega)
          (by simp [hqxLen, hqyLen]; rcases hdisjPt_stk with h | h <;> omega))
  have hFroWs : FramePreserved wsPtr 96 Fro :=
    framePreserved_and hFws (framePreserved_rodata hwsRo.1 hwsRo.2)
  have hFroSlot : ∀ i (hi : i < 12), FramePreserved (wsPtr + BitVec.ofNat 32 (32 * i)) 8 Fro :=
    fun i hi => framePreserved_slot hwsFit hi hFroWs
  have hFroSlot2 : ∀ i (hi : i + 1 < 12), FramePreserved (wsPtr + BitVec.ofNat 32 (32 *
    i)) 16 Fro :=
    fun i hi => by
      have ha : (wsPtr + BitVec.ofNat 32 (32 * i)).toNat = wsPtr.toNat + 32 * i := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      exact fun dm a v h h1 h2 => hFroWs dm a v h (by omega) (by omega)
  have hFroStkLo : FramePreserved (sp16 - 96#32) 24 Fro :=
    framePreserved_and (by rw [hsp112Eq]; exact fun dm a v h h1 h2 => hFstk dm a v h h1 (by omega))
      (framePreserved_rodata (by rw [hsp112Eq]; exact hspRo.1) (by rw [hsp112Eq]; omega))
  -- Prologue `0x940..0x950`
  refine verifyStep_alu (pc := 0x940) (sz := 2) (op := .ADDI .x2 .x2 (.int64 (-16)))
    (by decide) rfl ?_
  have hsp1 : (execAluOp 0x940 d.regs (.ADDI .x2 .x2 (.int64 (-16)))).get .x2 = sp16 := by
    vreg_norm; rw [hsp, bv32_sub16_m]
  refine verifyStep_sw_wordsAt (pc := 0x942) (sz := 2) (rs2 := .x1) (rs1 := .x2) (off := 0)
    (base := sp16) (ws := stkOld.drop 24) (i := 0) (by decide) hmemHi (by simp [hstkLen])
    (by simp [hstkLen]) (by rw [hsp1, bv32_add_zero_i64]; simp)
    (aligned_base_idx (k := 0) hsp16Al (by omega)) ?_
  intro dm1 hdm1 hmem1
  have hF1 : Fpt dm1 := hdm1 ▸ framePreserved_idx_m hFptHi hsp16Fit (by decide) ⟨hFd, hro, hHasPt⟩
  refine verifyStep_sw_wordsAt (pc := 0x944) (sz := 2) (rs2 := .x10) (rs1 := .x2) (off := 4)
    (base := sp16) (i := 1) (by decide) hmem1 (by simp [hstkLen]) (by simp [hstkLen])
    (by rw [hsp1, bv32_pos4]) (aligned_base_idx (k := 1) hsp16Al (by omega)) ?_
  intro dm2 hdm2 hmem2
  have hF2 : Fpt dm2 := hdm2 ▸ framePreserved_idx_m hFptHi hsp16Fit (by decide) hF1
  refine verifyStep_sw_wordsAt (pc := 0x946) (sz := 2) (rs2 := .x11) (rs1 := .x2) (off := 8)
    (base := sp16) (i := 2) (by decide) hmem2 (by simp [hstkLen]) (by simp [hstkLen])
    (by rw [hsp1, bv32_pos8]) (aligned_base_idx (k := 2) hsp16Al (by omega)) ?_
  intro dm3 hdm3 hmem3
  have hF3 : Fpt dm3 := hdm3 ▸ framePreserved_idx_m hFptHi hsp16Fit (by decide) hF2
  refine verifyStep_sw_wordsAt (pc := 0x948) (sz := 2) (rs2 := .x12) (rs1 := .x2) (off := 12)
    (base := sp16) (i := 3) (by decide) hmem3 (by simp [hstkLen]) (by simp [hstkLen])
    (by rw [hsp1, show (12 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 3) by decide])
    (aligned_base_idx (k := 3) hsp16Al (by omega)) ?_
  intro dm4 hdm4 hmem4
  have hF4 : Fpt dm4 := hdm4 ▸ framePreserved_idx_m hFptHi hsp16Fit (by decide) hF3
  have hra1 : (execAluOp 0x940 d.regs (.ADDI .x2 .x2 (.int64 (-16)))).get .x1 =
      BitVec.ofNat 32 retPc := by vreg_norm; exact hra
  have ha01 : (execAluOp 0x940 d.regs (.ADDI .x2 .x2 (.int64 (-16)))).get .x10 = wsPtr := by
    vreg_norm; exact ha0
  have ha11 : (execAluOp 0x940 d.regs (.ADDI .x2 .x2 (.int64 (-16)))).get .x11 = ptPtr := by
    vreg_norm; exact ha1
  have ha21 : (execAluOp 0x940 d.regs (.ADDI .x2 .x2 (.int64 (-16)))).get .x12 = negFlag := by
    vreg_norm; exact ha2
  rw [hra1, ha01, ha11, ha21] at hmem4
  let stkHi0 := ((((stkOld.drop 24).set 0 (BitVec.ofNat 32 retPc)).set 1 wsPtr).set 2 ptPtr).set
    3 negFlag
  have hstkHi0L : stkHi0.length = 4 := by simp [stkHi0, hstkLen]
  -- Copy `ptPtr` (16 words) into `wsPtr + 96` (slots 3, 4)
  refine verifyStep_aluRun (pc := 0x94a) (n := 2) (pcEnd := 0x950)
    (ops := [(0x94a, .ADDI .x10 .x10 (.int64 96)), (0x94e, .ADDI .x12 .x0 (.int64 16))])
    (by decide) ?_
  refine verifyStep_jal (pc := 0x950) (sz := 2) (tgt := 0x504) (rd := .x1) (off := -1100)
    (by decide) (by decide) (by decide) (by decide) ?_
  have hmemWs0 : dm4 =⋆ WordsAt wsPtr ws ⋆
      (WordsAt (sp - 112#32) (stkOld.take 24) ⋆ (WordsAt sp16 stkHi0 ⋆ R)) := by
    have h1 := Std.ExtHashMap.sep_comm_l (WordsAt (sp -
      112#32) (stkOld.take 24)) (WordsAt wsPtr ws) R
    have h2 := Std.ExtHashMap.sep_comm_l (WordsAt sp16 stkHi0) (WordsAt wsPtr ws)
      (WordsAt (sp - 112#32) (stkOld.take 24) ⋆ R)
    have h3 := Std.ExtHashMap.sep_comm_l (WordsAt sp16 stkHi0)
      (WordsAt (sp - 112#32) (stkOld.take 24)) R
    rw [h1, h2, h3] at hmem4
    exact hmem4
  have hmemS34 : dm4 =⋆ WordsAt (wsPtr + 96#32) ((ws.drop 24).take 16) ⋆
      ((WordsAt wsPtr (ws.take 24) ⋆ WordsAt (wsPtr + 160#32) (ws.drop 40)) ⋆
        (WordsAt (sp - 112#32) (stkOld.take 24) ⋆ (WordsAt sp16 stkHi0 ⋆ R))) := by
    have h := wordsAt_ws_slice2 (wsPtr := wsPtr) (ws := ws) (i := 3) hwsLen (by decide)
    rw [h, Std.ExtHashMap.sep_assoc] at hmemWs0
    simpa [show BitVec.ofNat 32 (32 * 3) = 96#32 by decide,
      show BitVec.ofNat 32 (32 * 5) = 160#32 by decide] using hmemWs0
  have h96Nat : (wsPtr + 96#32).toNat = wsPtr.toNat + 96 := by
    simp only [BitVec.toNat_add, show (96#32 : BitVec 32).toNat = 96 by decide]; omega
  have hNP_s34_pt : NonPartialOverlap (wsPtr + 96#32) ptPtr 16 := by
    rcases hdisjPt_slot34 with h | h
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  refine eventually_verifyStep_join (copy_w_spec (n := 16) (retPc := 0x952) (srcWs := qxWs ++ qyWs)
    (by decide) (by rw [List.length_take_of_le (by rw [List.length_drop, hwsLen]; omega)])
    (by simp [hqxLen, hqyLen]) (by decide) (by decide) (by omega) hptAl (by omega) hptFit
    hNP_s34_pt (hFroSlot2 3 (by decide)) (by vreg_norm)
    (by vreg_norm; rw [ha0, show (96 : Int64).toBitVec.setWidth 32 = 96#32 by decide])
    (by vreg_norm; exact ha1) (by vreg_norm; decide) hmemS34 hF4.2.2 ⟨hF4.1, hF4.2.1⟩
    fun d1 hlp1 hmem1' hFro1 => ?_)
  have hsp_d1 : d1.regs.get .x2 = sp16 := by rw [hlp1.1]; vreg_norm; exact hsp1
  let ws1 := setSlotWords (setSlotWords ws 3 qxWs) 4 qyWs
  have hws1L : ws1.length = 96 := setSlotWords_len (setSlotWords_len hwsLen hqxLen (by decide))
    hqyLen (by decide)
  have hmemWs1 : d1.dmem =⋆ WordsAt (sp - 112#32) (stkOld.take 24) ⋆
      (WordsAt sp16 stkHi0 ⋆ (WordsAt wsPtr ws1 ⋆ R)) := by
    have hre := wordsAt_ws_slice2 (wsPtr := wsPtr) (ws := ws1) (i := 3) hws1L (by decide)
    have h1 : ws.take 24 ++ (qxWs ++ qyWs) ++ ws.drop 40 = ws1 :=
      set2Slots_eq ws qxWs qyWs 3 hwsLen hqxLen hqyLen (by decide)
    have hmid : (ws1.drop 24).take 16 = qxWs ++ qyWs := by
      rw [← h1]
      have hl : (ws.take 24).length = 24 := List.length_take_of_le (by omega)
      have hql : (qxWs ++ qyWs).length = 16 := by simp [hqxLen, hqyLen]
      rw [List.append_assoc, List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
        hl, Nat.sub_self, List.drop_zero,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have htk : ws1.take 24 = ws.take 24 := by
      rw [← h1, List.append_assoc]
      have hl : (ws.take 24).length = 24 := List.length_take_of_le (by omega)
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hdr : ws1.drop 40 = ws.drop 40 := by
      rw [← h1]
      have hl : (ws.take 24 ++ (qxWs ++ qyWs)).length = 40 := by
        simp [List.length_take_of_le (by omega : 24 ≤ ws.length), hqxLen, hqyLen]
      rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
        hl, Nat.sub_self, List.drop_zero]
    rw [hmid, htk, hdr] at hre
    rw [← Std.ExtHashMap.sep_assoc (WordsAt (wsPtr + 96#32) (qxWs ++ qyWs)),
      show (96#32 : BitVec 32) = BitVec.ofNat 32 (32 * 3) by decide,
      show (160#32 : BitVec 32) = BitVec.ofNat 32 (32 * 5) by decide, ← hre] at hmem1'
    have c1 := Std.ExtHashMap.sep_comm_l (WordsAt wsPtr ws1)
      (WordsAt (sp - 112#32) (stkOld.take 24)) (WordsAt sp16 stkHi0 ⋆ R)
    have c2 := Std.ExtHashMap.sep_comm_l (WordsAt wsPtr ws1) (WordsAt sp16 stkHi0) R
    rw [c1, c2] at hmem1'
    exact hmem1'
  -- Helper: epilogue `.Lpaa_ret` (`0x9dc..0x9e0`)
  have hRetStep : ∀ (dF : MachineData 32) (stkLoF wsF : List (BitVec 32)),
      stkLoF.length = 24 → wsF.length = 96 →
      (jacPtOfSlots wsF).onCurve → Slot2Clean wsF →
      jacToAff (jacPtOfSlots wsF) =
        affAdd (jacToAff (jacPtOfSlots ws))
          (if negFlag ≠ 0#32 then affNeg (.pt qx qy) else .pt qx qy) →
      slotWords wsF 9 = slotWords ws 9 →
      slotWords wsF 10 = slotWords ws 10 →
      slotWords wsF 11 = slotWords ws 11 →
      dF.regs.get .x2 = sp16 →
      (dF.dmem =⋆ WordsAt (sp - 112#32) stkLoF ⋆ (WordsAt sp16 stkHi0 ⋆ (WordsAt wsPtr wsF ⋆ R))) →
      Fro dF.dmem →
      Eventually verifyStep post ⟨dF, Int64.ofNat 0x9dc⟩ := by
    intro dF stkLoF wsF hloFL hwsFL hOnF hClF hAffF hs9 hs10 hs11 hspF hmF hFroF
    have hstkHasF : MemHasWords dF.dmem sp16 stkHi0 := by
      have c := Std.ExtHashMap.sep_comm_l (WordsAt (sp - 112#32) stkLoF) (WordsAt sp16 stkHi0)
        (WordsAt wsPtr wsF ⋆ R)
      exact memHasWords_of_sep (c ▸ hmF) (by rw [hstkHi0L]; decide)
    refine verifyStep_lw (pc := 0x9dc) (sz := 2) (rd := .x1) (rs1 := .x2) (off := 0)
      (v := BitVec.ofNat 32 retPc) (by decide)
      (by rw [hspF, bv32_add_zero_i64]
          have h := memHasWords_idx hstkHasF (by rw [hstkHi0L]; decide) (i := 0) (by omega)
          simpa [stkHi0] using h)
      (by rw [hspF, bv32_add_zero_i64]; exact isAligned_w32_of_mod hsp16Al) ?_
    refine verifyStep_alu (pc := 0x9de) (sz := 2) (op := .ADDI .x2 .x2 (.int64 16))
      (by decide) rfl ?_
    refine verifyStep_jalr0 (pc := 0x9e0) (sz := 2) (rd := .x0) (rs1 := .x1) (retPc := retPc)
      (by decide) (by vreg_norm) hretEven hretLt ?_
    have hstkRe : WordsAt (sp - 112#32) stkLoF ⋆ WordsAt sp16 stkHi0 =
        WordsAt (sp - 112#32) (stkLoF ++ stkHi0) := by
      have h := WordsAt_append (sp - 112#32) stkLoF stkHi0 (by simp [hloFL, hstkHi0L])
      rw [hloFL, show BitVec.ofNat 32 (4 * 24) = 96#32 by decide, hspAdd96] at h
      exact h.symm
    rw [← Std.ExtHashMap.sep_assoc, hstkRe] at hmF
    exact .done _ (hpost _ (stkLoF ++ stkHi0) wsF (by simp [hloFL, hstkHi0L]) hwsFL hOnF hClF
      hAffF hs9 hs10 hs11 (by vreg_norm; rw [hspF]; exact bv32_sub16_add16_m sp)
      hmF hFroF.2 hFroF.1)
  -- Continuation from `.Lpaa_chkr` (`0x96e`) once slots 3, 4 hold `(qx, qy')`
  let qyEff : Nat := if negFlag ≠ 0#32 then fpOpp qy else qy
  have hQeffEq : (if negFlag ≠ 0#32 then affNeg (.pt qx qy) else .pt qx qy) = .pt qx qyEff := by
    by_cases hneg : negFlag ≠ 0#32 <;> simp [hneg, qyEff, affNeg]
  have hQeffOn : (AffPt.pt qx qyEff).onCurve := by
    rw [← hQeffEq]
    by_cases hneg : negFlag ≠ 0#32
    · rw [ite_eq_left hneg]; exact affNeg_onCurve hQon
    · rw [ite_eq_right hneg]; exact hQon
  have hChkr : ∀ (dC : MachineData 32) (wsC : List (BitVec 32)),
      wsC.length = 96 →
      slotWords wsC 0 = slotWords ws 0 → slotWords wsC 1 = slotWords ws 1 →
      slotWords wsC 2 = slotWords ws 2 →
      slotM wsC 3 = toFp qx → slotM wsC 4 = toFp qyEff →
      slotWords wsC 9 = slotWords ws 9 → slotWords wsC 10 = slotWords ws 10 →
      slotWords wsC 11 = slotWords ws 11 →
      dC.regs.get .x2 = sp16 →
      (dC.dmem =⋆ WordsAt (sp - 112#32) (stkOld.take 24) ⋆
        (WordsAt sp16 stkHi0 ⋆ (WordsAt wsPtr wsC ⋆ R))) →
      Fro dC.dmem →
      Eventually verifyStep post ⟨dC, Int64.ofNat 0x96e⟩ := by
    intro dC wsC hwsCL hs0 hs1 hs2 hs3M hs4M hs9 hs10 hs11 hspC hmC hFroC
    have hstkHasC : MemHasWords dC.dmem sp16 stkHi0 := by
      have c := Std.ExtHashMap.sep_comm_l (WordsAt (sp -
        112#32) (stkOld.take 24)) (WordsAt sp16 stkHi0)
        (WordsAt wsPtr wsC ⋆ R)
      exact memHasWords_of_sep (c ▸ hmC) (by rw [hstkHi0L]; decide)
    have hwsHasC : MemHasWords dC.dmem wsPtr wsC := by
      have c1 := Std.ExtHashMap.sep_comm_l (WordsAt sp16 stkHi0) (WordsAt wsPtr wsC) R
      have c2 := Std.ExtHashMap.sep_comm_l (WordsAt (sp -
        112#32) (stkOld.take 24)) (WordsAt wsPtr wsC)
        (WordsAt sp16 stkHi0 ⋆ R)
      rw [c1, c2] at hmC
      exact memHasWords_of_sep hmC (by rw [hwsCL]; decide)
    have hslotHasC : ∀ i (hi : i < 12),
        MemHasWords dC.dmem (wsPtr + BitVec.ofNat 32 (32 * i)) (slotWords wsC i) := fun i hi => by
      have h1 := memHasWords_slice hwsHasC (by rw [hwsCL]; decide) (off := 8 * i) (len :=
        8) (by omega)
      simpa only [slotWords, show 4 * (8 * i) = 32 * i by omega] using h1
    have hjacC : jacPtOfSlots wsC = jacPtOfSlots ws := by
      unfold jacPtOfSlots slotM slotVal; rw [hs0, hs1, hs2]
    refine verifyStep_lw (pc := 0x96e) (sz := 2) (rd := .x10) (rs1 := .x2) (off := 4) (v := wsPtr)
      (by decide)
      (by rw [hspC, bv32_pos4]
          have h := memHasWords_idx hstkHasC (by rw [hstkHi0L]; decide) (i := 1) (by omega)
          simpa [stkHi0] using h)
      (by rw [hspC, bv32_pos4]; exact aligned_base_idx (k := 1) hsp16Al (by omega)) ?_
    refine verifyStep_alu (pc := 0x970) (sz := 4) (op := .ADDI .x10 .x10 (.int64 64))
      (by decide) rfl ?_
    refine verifyStep_jal (pc := 0x974) (sz := 2) (tgt := 0x51e) (rd := .x1) (off := -1110)
      (by decide) (by decide) (by decide) (by decide) ?_
    have h64Nat : (wsPtr + 64#32).toNat = wsPtr.toNat + 64 := by
      simp only [BitVec.toNat_add, show (64#32 : BitVec 32).toNat = 64 by decide]; omega
    refine eventually_verifyStep_join (is_zero8_spec (base := wsPtr + 64#32) (retPc := 0x976)
      (xs := slotWords wsC 2) (slotWords_len hwsCL (by decide)) (by decide) (by decide) (by omega)
      (by omega) (by vreg_norm)
      (by vreg_norm; rw [show (64 : Int64).toBitVec.setWidth 32 = 64#32 by decide])
      (by have h := hslotHasC 2 (by decide)
          rwa [show BitVec.ofNat 32 (32 * 2) = 64#32 by decide] at h)
      fun d2 hd2m hlp2 ha0_2 => ?_)
    have hsp2 : d2.regs.get .x2 = sp16 := by rw [hlp2.1]; vreg_norm; exact hspC
    refine verifyStep_beq (pc := 0x976) (sz := 2) (tgt := 0x996) (rs1 := .x10) (rs2 := .x0)
      (off := 32) (by decide) (by decide) (by decide) (by decide) ?_
    rw [ha0_2, RegFile.get_x0]
    by_cases hZ0 : slotVal wsC 2 = 0
    · have hZ0' : evalWords32 (slotWords wsC 2) = 0 := hZ0
      rw [ite_eq_left hZ0', ite_eq_right (by decide : 1#32 ≠ 0#32)]
      exact point_add_case_z0 hwsCL hstkLen hstkHi0L hsp16Al hsp16Fit hwsAl hwsRo hwsFit
        hQeffEq hQeffOn hjacC hZ0 hs3M hs4M hs9 hs10 hs11 (by simp [stkHi0]) hFroWs hsp2
        (hd2m.symm ▸ hmC) (hd2m.symm ▸ hFroC) hRetStep
    · have hZne0 : evalWords32 (slotWords wsC 2) ≠ 0 := hZ0
      rw [ite_eq_right hZne0, ite_eq_left rfl]
      have hZneM : slotM wsC 2 ≠ 0 := by
        intro h0
        have hmod := slotM_eq_zero_iff.mp h0
        have hcl : slotVal ws 2 = 0 ∨ slotVal ws 2 % p256 ≠ 0 := hClean
        unfold slotVal at hcl hZ0 hmod
        rw [hs2] at hZ0 hmod
        rcases hcl with h | h <;> contradiction
      exact point_add_case_nz hwsCL hstkLen hstkHi0L hPon hsp112Eq hsp16Nat hspGe hsp16Al hsp16Fit
        hwsAl hwsFit hspRo hwsRo hdisjWs_stk hFstk hFws hQeffEq hQeffOn hjacC hZneM hs3M hs4M
        hs9 hs10 hs11 (by simp [stkHi0]) hsp2 (hd2m.symm ▸ hmC) (hd2m.symm ▸ hFroC) hRetStep
  -- Check `negFlag` (`0x952..0x96c`)
  have hstkHas1 : MemHasWords d1.dmem sp16 stkHi0 := by
    have c := Std.ExtHashMap.sep_comm_l (WordsAt (sp - 112#32) (stkOld.take 24))
      (WordsAt sp16 stkHi0) (WordsAt wsPtr ws1 ⋆ R)
    exact memHasWords_of_sep (c ▸ hmemWs1) (by rw [hstkHi0L]; decide)
  have hws1_keep : ∀ i, i ∈ [0, 1, 2, 9, 10, 11] → slotWords ws1 i = slotWords ws i := by
    intro i hi
    rcases (by simp at hi; exact hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 9 ∨ i = 10 ∨ i = 11) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    · dsimp only [ws1]
      rw [slotWords_setSlotWords (setSlotWords_len hwsLen hqxLen (by decide)) hqyLen (by decide) (by
        decide),
        ite_eq_right (by decide),
        slotWords_setSlotWords hwsLen hqxLen (by decide) (by decide), ite_eq_right (by decide)]
  have hws1_3M : slotM ws1 3 = toFp qx := by
    dsimp only [ws1]
    rw [slotM_setSlotWords (setSlotWords_len hwsLen hqxLen (by decide)) hqyLen (by decide) (by
      decide),
      ite_eq_right (by decide),
      slotM_setSlotWords hwsLen hqxLen (by decide) (by decide), ite_eq_left rfl]
    exact hqxM
  have hws1_4M : slotM ws1 4 = toFp qy := by
    dsimp only [ws1]
    rw [slotM_setSlotWords (setSlotWords_len hwsLen hqxLen (by decide)) hqyLen (by decide) (by
      decide),
      ite_eq_left rfl]
    exact hqyM
  refine verifyStep_lw (pc := 0x952) (sz := 2) (rd := .x13) (rs1 := .x2) (off := 12) (v := negFlag)
    (by decide)
    (by rw [hsp_d1, show (12 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 3) by decide]
        have h := memHasWords_idx hstkHas1 (by rw [hstkHi0L]; decide) (i := 3) (by omega)
        simpa [stkHi0] using h)
    (by rw [hsp_d1, show (12 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 3) by decide]
        exact aligned_base_idx (k := 3) hsp16Al (by omega)) ?_
  refine verifyStep_beq (pc := 0x954) (sz := 2) (tgt := 0x96e) (rs1 := .x13) (rs2 := .x0)
    (off := 26) (by decide) (by decide) (by decide) (by decide) ?_
  vreg_norm
  by_cases hneg : negFlag = 0#32
  · rw [ite_eq_left hneg]
    have hqyEff0 : qyEff = qy := by simp [qyEff, hneg]
    exact hChkr _ ws1 hws1L (hws1_keep 0 (by simp)) (hws1_keep 1 (by simp))
      (hws1_keep 2 (by simp)) hws1_3M (by rw [hqyEff0]; exact hws1_4M)
      (hws1_keep 9 (by simp)) (hws1_keep 10 (by simp)) (hws1_keep 11 (by simp))
      (by vreg_norm; exact hsp_d1) hmemWs1 hFro1
  · rw [ite_eq_right hneg]
    have hqyEff1 : qyEff = fpOpp qy := by simp [qyEff, hneg]
    exact point_add_neg_branch hws1L hstkHi0L hsp16Al hsp16Fit hwsAl hwsFit hwsRo
      (by simp [stkHi0]) hFroSlot hws1_keep hws1_3M hws1_4M
      (by vreg_norm; exact hsp_d1) hmemWs1 hFro1
      (fun dC wsC hL h0 h1 h2 h3 h4 h9 h10 h11 hspC hmC hFC =>
        hChkr dC wsC hL h0 h1 h2 h3 (by rw [hqyEff1]; exact h4) h9 h10 h11 hspC hmC hFC)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio
