/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAlg
public import LeanQbe.T.Examples.BRep.Spec.VKernelAlg
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgWpBase
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgGcdBallWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgRatPolyWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBufHelpers
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBivResCoreHelpers
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgPolyMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBivMath
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Bareiss Determinant & Newton Interpolation WPs
  (`BRep/Proofs/VKernelAlgBivResCoreWp.lean`)

FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`, `0 sorry`) WP proofs:
1. `brep_vkalg_mat_det_bareiss_wp` (exact fraction-free Bareiss integer determinant)
2. `brep_vkalg_newton_interp_wp` (exact Newton forward-difference integer interpolation)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelAlg
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

private theorem vk_br_xor1_eq {s : BitVec 64} (hs : s.toNat ≤ 1) :
    (s ^^^ 1).toNat = if s.toNat = 0 then 1 else 0 := by
  have hS := BitVec.eq_of_toNat_eq (vkAlg_bv64_ofNat_toNat (n := s.toNat) (by omega))
  rw [← hS]; change (BitVec.ofNat 64 s.toNat ^^^ 1#64).toNat = _
  rw [vkAlg_bv64_xor01_toNat hs (Nat.le_refl 1)]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with h | h <;> simp [h]

private theorem vk_br_piv_val0 {st : VkAlgArenaState} {xs : List VkAlgNumModel} {idx : Nat}
    (hLt : idx < xs.length) (hIn : VkAlgNumInArena st (xs[idx]'hLt))
    (h0 : (xs[idx]'hLt).len = 0) : (xs.map (vkAlgNumVal st.limbs)).getD idx 0 = 0 := by
  rw [vk_br_map_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLt, Option.getD_some]
  exact (vkAlgNumVal_eq_zero_iff hIn.2).mpr h0

private theorem vk_br_piv_valNe {st : VkAlgArenaState} {xs : List VkAlgNumModel} {idx : Nat}
    (hLt : idx < xs.length) (hIn : VkAlgNumInArena st (xs[idx]'hLt))
    (hPos : 0 < (xs[idx]'hLt).len) : (xs.map (vkAlgNumVal st.limbs)).getD idx 0 ≠ 0 := by
  rw [vk_br_map_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLt, Option.getD_some]
  intro h0; have := (vkAlgNumVal_eq_zero_iff hIn.2).mp h0; omega

private abbrev VkBrOuterPost (n : Nat) (A : Nat → Nat → CReal) (k sN : Nat)
    (stK : VkAlgArenaState) (t4 : VkAlgNumModel) (matK : List VkAlgNumModel) : Prop :=
  (k < n → VkAlgBareissInv n k A (matK.map (vkAlgNumVal stK.limbs)) (vkAlgNumVal stK.limbs t4) sN) ∧
  (k = n → CReal.ofRat ((if sN = 1 then
      -(vkAlgNumVal stK.limbs (matK.getD ((n - 1) * n + (n - 1)) default))
    else vkAlgNumVal stK.limbs (matK.getD ((n - 1) * n + (n - 1)) default)) : Rat) =
    vkAlgDetReal n A)

public theorem brep_vkalg_mat_det_bareiss_wp (Γ : Env)
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    (hDiv : Γ.Has "brep_vkalg_bi_div_exact" brepVkAlgBiDivExactSpec) :
    ∀ xs m Q X, brepVkAlgMatDetBareissSpec xs m Q X →
      Func.wp Γ brep_vkalg_mat_det_bareiss.body xs m Q X := by
  dsimp [brep_vkalg_mat_det_bareiss]
  rintro ⟨arenaPtr, matPtr, nBv, outPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, st, mat, R, hMatLen, hNLe, hMatIn, hm0, hQ⟩
  have hP40 := vkAlg_prefix12_open4 (fperm% hm0 : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) m)
  obtain ⟨hWf, hmAr0⟩ := vkAlgArenaLimbsAt_open
    (fperm% [VkAlgArenaPrefixAt] hP40 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  obtain ⟨hLdLP0, hLdLen0, hLdCap0, hLdTmp0⟩ :=
    vkAlg_arena_hdr_loads (fperm% hmAr0 : (array64 arenaPtr _ ⋆ _) m)
  have hRet5_0 : Q (5#64, ()) m :=
    hQ 5#64 st m vkAlg_statusOk_5 hWf (vkAlgArenaExtends_refl st) (fun h => absurd h (by decide))
      (fun _ => by
        have hW := vkAlgNumArrayAt_to_wordSlots_sep
          (fperm% hm0 : (VkAlgNumArrayAt matPtr mat ⋆ _) m)
        rw [hMatLen] at hW; exact fperm% hW)
  have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl
  have hN2Le : nBv.toNat * nBv.toNat ≤ 576 := Nat.mul_le_mul hNLe hNLe
  have hI4 := vkAlg_bv64_idx32_k (k := 4#64) (c := 128#64)
  have hI5 := vkAlg_bv64_idx32_k (k := 5#64) (c := 160#64)
  have hI6 := vkAlg_bv64_idx32_k (k := 6#64) (c := 192#64)
  have hI7 := vkAlg_bv64_idx32_k (k := 7#64) (c := 224#64)
  have hP40H : VkAlgHide _ := ⟨hP40⟩; have hm0H : VkAlgHide _ := ⟨hm0⟩; clear hmAr0 hP40 hm0
  unfold Func.wp brep_vkalg_mat_det_bareiss_body
  sym =>
    fsteps_nogrp
    · ftactic =>
      apply vkAlg_wp_load64 hLdLen0; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_load64 hLdCap0; sym =>
        fsteps_nogrp
        · ftactic => exact hRet5_0
        ftactic =>
        have hFit := vkAlg_bv64_fit_of_not_ult hWf (need := 1) (by decide) (by assumption)
        obtain ⟨hWf1, hExt1, hIn1, hVal1, hAdd1, okL, okLen, od0, od1, od2, od3, hmOut⟩ :=
          vk_bivres_store_u1_slot hWf hFit (v := 1) (by decide) (by decide)
            (fperm% [VkAlgArenaPrefixAt] hm0H.val :
              (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgNumSlot outPtr ⋆ _) m)
        have hmOutH : VkAlgHide _ := ⟨hmOut⟩; clear hmOut
        apply vkAlg_wp_load64 hLdLP0; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_store64_imm okL; sym => fsteps_nogrp; ftactic =>
        rw [hAdd1]; apply vkAlg_wp_store64 okLen; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_store64 od0; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_store64_imm od1; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_store64_imm od2; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_store64_imm od3
        have hW := vkAlgNumArrayAt_to_wordSlots_sep
          (fperm% hmOutH.val : (VkAlgNumArrayAt matPtr mat ⋆ _) _)
        rw [hMatLen] at hW
        have hN0 : nBv.toNat = 0 := congrArg BitVec.toNat (by assumption : nBv = 0)
        exact hQ 1#64 _ _ vkAlg_statusOk_1 hWf1 hExt1
          (fun _ => ⟨⟨st.len, 1, 0, 0⟩, hIn1,
            by rw [hVal1, hN0]; rfl, fperm% [VkAlgArenaPrefixAt] hW⟩)
          (fun h => absurd rfl h)
    ftactic =>
    have hNPos : 0 < nBv.toNat := Nat.pos_of_ne_zero fun h0 =>
      (by assumption : nBv ≠ 0) (BitVec.eq_of_toNat_eq h0)
    let A : Nat → Nat → CReal := fun r c =>
      CReal.ofRat (vkAlgNumVal st.limbs (mat.getD (r * nBv.toNat + c) default) : Rat)
    apply vkAlg_wp_load64 hLdTmp0; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_load64 hLdLen0; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_load64 hLdCap0; sym =>
      fsteps_nogrp
      · ftactic => exact hRet5_0
      ftactic =>
      have hFit := vkAlg_bv64_fit_of_not_ult hWf (need := 1) (by decide) (by assumption)
      obtain ⟨hWf1, hExt1, hIn1, hVal1, hAdd1, okL, okLen, ot0, ot1, ot2, ot3, hmT4⟩ :=
        vk_bivres_store_u1_slot hWf hFit (v := 1) (by decide) (by decide)
          (fperm% [VkAlgArenaPrefixAt] hP40H.val :
            (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgNumSlot (tmpPtr + 128#64) ⋆ _) m)
      have hmT4H : VkAlgHide _ := ⟨hmT4⟩; clear hmT4
      apply vkAlg_wp_load64 hLdLP0; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_store64_imm okL; sym => fsteps_nogrp; ftactic =>
      rw [hAdd1]; apply vkAlg_wp_store64 okLen; sym => fsteps_nogrp; ftactic =>
      (try dsimp only); rw [hI4]; apply vkAlg_wp_store64 ot0; sym => fsteps_nogrp; ftactic =>
      (try dsimp only); rw [hI4]; apply vkAlg_wp_store64_imm ot1; sym => fsteps_nogrp; ftactic =>
      (try dsimp only); rw [hI4]; apply vkAlg_wp_store64_imm ot2; sym => fsteps_nogrp; ftactic =>
      (try dsimp only); rw [hI4]; apply vkAlg_wp_store64_imm ot3
      obtain ⟨hMatIn1, _⟩ := vkAlgListNumInArena_extends hWf hWf1 hExt1 hMatIn
      floop_inv
        (inv := fun (signNeg, k, ()) ml =>
          k.toNat ≤ nBv.toNat ∧ signNeg.toNat ≤ 1 ∧
          ∃ (stK : VkAlgArenaState) (t4 : VkAlgNumModel) (matK : List VkAlgNumModel),
            stK.Wf ∧ st.Extends stK ∧ matK.length = nBv.toNat * nBv.toNat ∧
            (∀ x ∈ matK, VkAlgNumInArena stK x) ∧ VkAlgNumInArena stK t4 ∧
            VkAlgHide (VkBrOuterPost nBv.toNat A k.toNat signNeg.toNat stK t4 matK) ∧
            VkBareissState arenaPtr limbsPtr tmpPtr matPtr outPtr stK t4 matK R ml)
        (μ := fun (_, k, ()) => nBv.toNat - k.toNat)
      · fjump
        refine ⟨Nat.zero_le _, by decide, _, ⟨st.len, 1, 0, 0⟩, mat, hWf1, hExt1, hMatLen,
          hMatIn1, hIn1, ⟨fun _ => ?_, fun h0 => by
            have : (0 : BitVec 64).toNat = 0 := rfl; omega⟩,
          by unfold VkBareissState VkAlgArenaPrefixAt; exact fperm% hmT4H.val⟩
        have hVal1' : vkAlgNumVal (st.limbs.set st.len 1) ⟨st.len, 1, 0, 0⟩ = (1 : Int) := hVal1
        rw [vkAlgNumVal_map_extends hWf hWf1 hExt1 hMatIn, hVal1',
          show (0 : BitVec 64).toNat = 0 from rfl]
        simpa only [A, vk_br_map_getD] using
          vkAlgBareissInv_init nBv.toNat (mat.map (vkAlgNumVal st.limbs)) (by simp [hMatLen])
      rename_i ml ihK hKLe hSgnLe stK t4 matK hWfK hExtK hMLenK hMInK hT4InK hBInvK hmK
      have hmKH : VkAlgHide _ := ⟨hmK⟩; clear hmK
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hKLt : k.toNat < nBv.toNat := by omega
          have hInvK := hBInvK.val.1 hKLt
          floop_inv
            (inv := fun (piv, ()) mlP => ml = mlP ∧ k.toNat ≤ piv.toNat ∧ piv.toNat ≤ nBv.toNat ∧
              VkAlgHide (∀ r, k.toNat ≤ r → r < piv.toNat →
                (matK.map (vkAlgNumVal stK.limbs)).getD (r * nBv.toNat + k.toNat) 0 = 0))
            (μ := fun (piv, ()) => nBv.toNat - piv.toNat)
          · fjump; exact ⟨rfl, Nat.le_refl _, hKLe, ⟨fun _ h1 h2 => by omega⟩⟩
          rename_i ihP hPGe hPLe hCol0P
          apply wp_join_group (ts := []) (P := fun () mlP =>
            ml = mlP ∧ k.toNat ≤ piv.toNat ∧ piv.toNat ≤ nBv.toNat ∧
            VkAlgHide ((∀ r, k.toNat ≤ r → r < piv.toNat →
                (matK.map (vkAlgNumVal stK.limbs)).getD (r * nBv.toNat + k.toNat) 0 = 0) ∧
              (piv.toNat < nBv.toNat →
                (matK.map (vkAlgNumVal stK.limbs)).getD (piv.toNat * nBv.toNat + k.toNat) 0 ≠ 0)))
          · rintro _Jp ⟨⟩ _ ⟨rfl, hPGe2, hPLe2, hPivFacts⟩
            sym =>
              fsteps_nogrp
              · ftactic =>
                have hPivEqN : piv.toNat = nBv.toNat :=
                  congrArg BitVec.toNat (by assumption : piv = nBv)
                obtain ⟨_, hmArK⟩ := vkAlgArenaLimbsAt_open
                  (fperm% [VkAlgArenaPrefixAt] hmKH.val :
                    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stK ⋆ _) ml)
                obtain ⟨_, hLdLenK, _, _⟩ := vkAlg_arena_hdr_loads
                  (fperm% hmArK : (array64 arenaPtr _ ⋆ _) ml)
                obtain ⟨od0, od1, od2, od3, hmOut⟩ := vk_bivres_store_zero_slot (off := stK.len)
                  (by have := hWfK.1; have := hWfK.2.1; omega)
                  (fperm% hmKH.val : (VkAlgNumSlot outPtr ⋆ _) ml)
                have hmOutH : VkAlgHide _ := ⟨hmOut⟩; clear hmArK hmOut
                apply vkAlg_wp_load64 hLdLenK; sym => fsteps_nogrp; ftactic =>
                apply vkAlg_wp_store64 od0; sym => fsteps_nogrp; ftactic =>
                apply vkAlg_wp_store64_imm od1; sym => fsteps_nogrp; ftactic =>
                apply vkAlg_wp_store64_imm od2; sym => fsteps_nogrp; ftactic =>
                apply vkAlg_wp_store64_imm od3
                exact hQ 1#64 stK _ vkAlg_statusOk_1 hWfK hExtK
                  (fun _ => ⟨⟨stK.len, 0, 0, 0⟩, vk_bivres_zero_in_arena hWfK (Nat.le_refl _),
                    by rw [vkAlgBareissInv_zero_col hInvK hKLt
                        (fun r h1 h2 => hPivFacts.val.1 r h1 (hPivEqN ▸ h2))]; rfl,
                    vk_bivres_bareiss_close_ok hMLenK (fperm% hmOutH.val)⟩)
                  (fun h => absurd rfl h)
              ftactic =>
              have hPLt2 : piv.toNat < nBv.toNat := by
                have hne : piv ≠ nBv := by assumption
                by_cases hEq : piv.toNat = nBv.toNat
                · exact absurd (BitVec.eq_of_toNat_eq hEq) hne
                · omega
              apply wp_join_group (ts := [i64]) (P := fun (sN, ()) mlS => sN.toNat ≤ 1 ∧
                ∃ matS : List VkAlgNumModel, matS.length = nBv.toNat * nBv.toNat ∧
                  (∀ x ∈ matS, VkAlgNumInArena stK x) ∧
                  VkAlgHide (VkAlgBareissInv nBv.toNat k.toNat A (matS.map (vkAlgNumVal stK.limbs))
                      (vkAlgNumVal stK.limbs t4) sN.toNat ∧
                    (matS.map (vkAlgNumVal stK.limbs)).getD (k.toNat * nBv.toNat + k.toNat) 0 ≠ 0) ∧
                  VkBareissState arenaPtr limbsPtr tmpPtr matPtr outPtr stK t4 matS R mlS)
              · rintro _Js ⟨sN, ⟨⟩⟩ mlS ⟨hSNLe, matS, hMLenS, hMInS, hInvS, hmS⟩
                have hK1Nat : (k + 1).toNat = k.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
                have hmSH : VkAlgHide _ := ⟨hmS⟩; clear hmS; sym => fsteps_nogrp; ftactic =>
                floop_inv
                  (inv := fun (i, ()) mlI => k.toNat + 1 ≤ i.toNat ∧ i.toNat ≤ nBv.toNat ∧
                    ∃ (stI : VkAlgArenaState) (matI : List VkAlgNumModel),
                      stI.Wf ∧ stK.Extends stI ∧ matI.length = nBv.toNat * nBv.toNat ∧
                      (∀ x ∈ matI, VkAlgNumInArena stI x) ∧ VkAlgNumInArena stI t4 ∧
                      VkAlgHide (VkBrElimInv nBv.toNat k.toNat i.toNat (k.toNat + 1)
                        (vkAlgNumVal stK.limbs t4) (matS.map (vkAlgNumVal stK.limbs))
                        (matI.map (vkAlgNumVal stI.limbs))) ∧
                      VkBareissState arenaPtr limbsPtr tmpPtr matPtr outPtr stI t4 matI R mlI)
                  (μ := fun (i, ()) => nBv.toNat - i.toNat)
                · fjump
                  refine ⟨by rw [hK1Nat]; omega, by rw [hK1Nat]; omega, stK, matS, hWfK,
                    vkAlgArenaExtends_refl stK, hMLenS, hMInS, hT4InK, ⟨fun r c _ _ => ?_⟩,
                    hmSH.val⟩
                  simp only [show ¬ (k.toNat < r ∧ k.toNat < c ∧ (r < (k + 1).toNat ∨
                    (r = (k + 1).toNat ∧ c < k.toNat + 1))) by rw [hK1Nat]; omega, ↓reduceIte]
                rename_i mlI ihI hIGe hILe stI matI hWfI hExtI hMLenI hMInI hT4InI hElimI hmI
                have hmIH : VkAlgHide _ := ⟨hmI⟩; clear hmI
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    have hILt : i.toNat < nBv.toNat := by omega
                    have hI1Nat : (i + 1).toNat = i.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
                    floop_inv
                      (inv := fun (j, ()) mlJ => k.toNat + 1 ≤ j.toNat ∧ j.toNat ≤ nBv.toNat ∧
                        ∃ (stJ : VkAlgArenaState) (matJ : List VkAlgNumModel),
                          stJ.Wf ∧ stI.Extends stJ ∧ matJ.length = nBv.toNat * nBv.toNat ∧
                          (∀ x ∈ matJ, VkAlgNumInArena stJ x) ∧ VkAlgNumInArena stJ t4 ∧
                          VkAlgHide (VkBrElimInv nBv.toNat k.toNat i.toNat j.toNat
                            (vkAlgNumVal stK.limbs t4) (matS.map (vkAlgNumVal stK.limbs))
                            (matJ.map (vkAlgNumVal stJ.limbs))) ∧
                          VkBareissState arenaPtr limbsPtr tmpPtr matPtr outPtr stJ t4 matJ R mlJ)
                      (μ := fun (j, ()) => nBv.toNat - j.toNat)
                    · fjump; exact ⟨by rw [hK1Nat]; omega, by rw [hK1Nat]; omega, stI, matI, hWfI,
                        vkAlgArenaExtends_refl stI, hMLenI, hMInI, hT4InI,
                        ⟨by rw [hK1Nat]; exact hElimI.val⟩, hmIH.val⟩
                    rename_i mlJ ihJ hJGe hJLe stJ matJ hWfJ hExtJ hMLenJ hMInJ hT4InJ hElimJ hmJ
                    have hmJH : VkAlgHide _ := ⟨hmJ⟩; clear hmJ
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                        have hJLt : j.toNat < nBv.toNat := by omega
                        have hJ1Nat : (j + 1).toNat = j.toNat + 1 :=
                          vkAlg_bv64_add1_toNat (by omega)
                        let iKK := k.toNat * nBv.toNat + k.toNat
                        let iIJ := i.toNat * nBv.toNat + j.toNat
                        let iIK := i.toNat * nBv.toNat + k.toNat
                        let iKJ := k.toNat * nBv.toNat + j.toNat
                        have hKKLt : iKK < matJ.length := hMLenJ ▸ vk_bivres_idx_lt hKLt hKLt
                        have hIJLt : iIJ < matJ.length := hMLenJ ▸ vk_bivres_idx_lt hILt hJLt
                        have hIKLt : iIK < matJ.length := hMLenJ ▸ vk_bivres_idx_lt hILt hKLt
                        have hKJLt : iKJ < matJ.length := hMLenJ ▸ vk_bivres_idx_lt hKLt hJLt
                        have hKKB := vk_bivres_mat_idx (a := k) (n := nBv) (b := k) (by omega)
                        have hIJB := vk_bivres_mat_idx (a := i) (n := nBv) (b := j) (by omega)
                        have hIKB := vk_bivres_mat_idx (a := i) (n := nBv) (b := k) (by omega)
                        have hKJB := vk_bivres_mat_idx (a := k) (n := nBv) (b := j) (by omega)
                        have hExt0J := vkAlgArenaExtends_trans hExtK
                          (vkAlgArenaExtends_trans hExtI hExtJ)
                        (try dsimp only); rw [hI5]
                        apply vk_bivres_call_mul_chk hMul (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
                          (outPtr := tmpPtr + 160#64) (hMInJ _ (List.getElem_mem hKKLt))
                          (hMInJ _ (List.getElem_mem hIJLt))
                          (fperm% [VkAlgArenaPrefixAt] hmJH.val) (fun mF hmF => ⟨by
                            rw [vkAlg_bv64_mul32, hKKB]
                            exact (vkAlgNumArrayAt_to_ro (by omega)
                              (fperm% hmF : (VkAlgNumArrayAt matPtr matJ ⋆ _) mF)).2 iKK hKKLt, by
                            rw [vkAlg_bv64_mul32, hIJB]
                            exact (vkAlgNumArrayAt_to_ro (by omega)
                              (fperm% hmF : (VkAlgNumArrayAt matPtr matJ ⋆ _) mF)).2 iIJ hIJLt⟩)
                          (fun st1 m1 hWf1 hExt1 hm1 => hQ 5#64 st1 m1 vkAlg_statusOk_5 hWf1
                            (vkAlgArenaExtends_trans hExt0J hExt1) (fun h => absurd h (by decide))
                            (fun _ => vk_bivres_bareiss_close_err_arr hMLenJ (fperm% hm1)))
                        intro st1 p1 m1 hWf1 hExt1 hInP1 hValP1 hm1
                        obtain ⟨hMIn1, _⟩ := vkAlgListNumInArena_extends hWfJ hWf1 hExt1 hMInJ
                        sym => fsteps_nogrp; ftactic =>
                        (try dsimp only); rw [hI6]
                        apply vk_bivres_call_mul_chk hMul (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
                          (outPtr := tmpPtr + 192#64) (hMIn1 _ (List.getElem_mem hIKLt))
                          (hMIn1 _ (List.getElem_mem hKJLt)) (fperm% hm1) (fun mF hmF => ⟨by
                            rw [vkAlg_bv64_mul32, hIKB]
                            exact (vkAlgNumArrayAt_to_ro (by omega)
                              (fperm% hmF : (VkAlgNumArrayAt matPtr matJ ⋆ _) mF)).2 iIK hIKLt, by
                            rw [vkAlg_bv64_mul32, hKJB]
                            exact (vkAlgNumArrayAt_to_ro (by omega)
                              (fperm% hmF : (VkAlgNumArrayAt matPtr matJ ⋆ _) mF)).2 iKJ hKJLt⟩)
                          (fun st2 m2 hWf2 hExt2 hm2 => by
                            have s5 := vkAlgNumAt_to_slot_sep
                              (fperm% hm2 : (VkAlgNumAt (tmpPtr + 160#64) p1 ⋆ _) m2)
                            exact hQ 5#64 st2 m2 vkAlg_statusOk_5 hWf2
                              (vkAlgArenaExtends_trans hExt0J (vkAlgArenaExtends_trans hExt1 hExt2))
                              (fun h => absurd h (by decide))
                              (fun _ => vk_bivres_bareiss_close_err_arr hMLenJ (fperm% s5)))
                        intro st2 p2 m2 hWf2 hExt2 hInP2 hValP2 hm2
                        have hExt12 := vkAlgArenaExtends_trans hExt1 hExt2
                        obtain ⟨hInP12, hValP12⟩ := vkAlgNumInArena_extends hWf1 hWf2 hExt2 hInP1
                        sym => fsteps_nogrp; ftactic =>
                        (try dsimp only); rw [hI5, hI6, hI7]
                        apply vk_bivres_call_add_chk hAdd (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
                          (outPtr := tmpPtr + 224#64) hInP12 hInP2 (fperm% hm2)
                          (fun mF hmF =>
                            ⟨vkAlgNumAt_to_ro (fperm% hmF :
                               (VkAlgNumAt (tmpPtr + 160#64) p1 ⋆ _) mF),
                             vkAlgNumAt_to_ro (fperm% hmF :
                               (VkAlgNumAt (tmpPtr + 192#64) p2 ⋆ _) mF)⟩)
                          (fun st3 m3 hWf3 hExt3 hm3 => by
                            have s5 := vkAlgNumAt_to_slot_sep (fperm% hm3 :
                              (VkAlgNumAt (tmpPtr + 160#64) p1 ⋆ _) m3)
                            have s6 := vkAlgNumAt_to_slot_sep (fperm% s5 :
                              (VkAlgNumAt (tmpPtr + 192#64) p2 ⋆ _) m3)
                            exact hQ 5#64 st3 m3 vkAlg_statusOk_5 hWf3
                              (vkAlgArenaExtends_trans hExt0J
                                (vkAlgArenaExtends_trans hExt12 hExt3))
                              (fun h => absurd h (by decide))
                              (fun _ => vk_bivres_bareiss_close_err_arr hMLenJ (fperm% s6)))
                        intro st3 p3 m3 hWf3 hExt3 hInP3 hValP3 hm3
                        have hExt13 := vkAlgArenaExtends_trans hExt12 hExt3
                        obtain ⟨hT4In3, hT4Val3⟩ := vkAlgNumInArena_extends hWfJ hWf3 hExt13 hT4InJ
                        have hSpIJ := vkAlgNumArrayAt_split_elem hIJLt
                          (fperm% [VkAlgArenaPrefixAt] hm3 : (VkAlgNumArrayAt matPtr matJ ⋆ _) m3)
                        have hSlIJ := vkAlgNumAt_to_slot_sep (fperm% hSpIJ :
                          (VkAlgNumAt (matPtr + BitVec.ofNat 64 (32 * iIJ)) _ ⋆ _) m3)
                        sym => fsteps_nogrp; ftactic =>
                        (try dsimp only); rw [hI7, hI4, vkAlg_bv64_mul32 (i := i * nBv + j), hIJB]
                        apply vk_bivres_call_div_chk hDiv (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
                          (outPtr := matPtr + BitVec.ofNat 64 (32 * iIJ)) hInP3 hT4In3
                          (fperm% [VkAlgArenaPrefixAt] hSlIJ) (fun mF hmF =>
                            ⟨vkAlgNumAt_to_ro (fperm% hmF :
                               (VkAlgNumAt (tmpPtr + 224#64) p3 ⋆ _) mF),
                             vkAlgNumAt_to_ro (fperm% hmF :
                               (VkAlgNumAt (tmpPtr + 128#64) t4 ⋆ _) mF)⟩)
                          (fun rc4 st4 m4 hRc4 hNe4 hWf4 hExt4 hm4 => by
                            have hW := vk_bivres_numArray_split_to_words hIJLt (fperm% hm4)
                            rw [hMLenJ] at hW
                            have s5 := vkAlgNumAt_to_slot_sep (fperm% hW :
                              (VkAlgNumAt (tmpPtr + 160#64) p1 ⋆ _) m4)
                            have s6 := vkAlgNumAt_to_slot_sep (fperm% s5 :
                              (VkAlgNumAt (tmpPtr + 192#64) p2 ⋆ _) m4)
                            have s7 := vkAlgNumAt_to_slot_sep (fperm% s6 :
                              (VkAlgNumAt (tmpPtr + 224#64) p3 ⋆ _) m4)
                            exact hQ rc4 st4 m4 hRc4 hWf4
                              (vkAlgArenaExtends_trans hExt0J
                                (vkAlgArenaExtends_trans hExt13 hExt4))
                              (fun h => absurd h hNe4)
                              (fun _ => vk_bivres_bareiss_close_err (fperm% s7)))
                        intro st4 q4 m4 hWf4 hExt4 hInQ4 hValQ4 hm4
                        have hExt14 := vkAlgArenaExtends_trans hExt13 hExt4
                        have hJoin := vkAlgNumArrayAt_join_elem hIJLt q4 (fperm% hm4)
                        have s5 := vkAlgNumAt_to_slot_sep
                          (fperm% hJoin : (VkAlgNumAt (tmpPtr + 160#64) p1 ⋆ _) m4)
                        have s6 := vkAlgNumAt_to_slot_sep
                          (fperm% s5 : (VkAlgNumAt (tmpPtr + 192#64) p2 ⋆ _) m4)
                        have s7 := vkAlgNumAt_to_slot_sep
                          (fperm% s6 : (VkAlgNumAt (tmpPtr + 224#64) p3 ⋆ _) m4)
                        obtain ⟨hMIn4, _⟩ := vkAlgListNumInArena_extends hWfJ hWf4 hExt14 hMInJ
                        obtain ⟨hT4In4, _⟩ := vkAlgNumInArena_extends hWfJ hWf4 hExt14 hT4InJ
                        sym =>
                          fsteps_nogrp
                          · ftactic => rw [hJ1Nat]; omega
                          · ftactic =>
                            have hT4ValKJ := (vkAlgNumInArena_extends hWfK hWfJ
                              (vkAlgArenaExtends_trans hExtI hExtJ) hT4InK).2
                            have hIK1 := (vkAlgNumInArena_extends hWfJ hWf1 hExt1
                              (hMInJ _ (List.getElem_mem hIKLt))).2
                            have hKJ1 := (vkAlgNumInArena_extends hWfJ hWf1 hExt1
                              (hMInJ _ (List.getElem_mem hKJLt))).2
                            have hStep := vk_br_elim_step hWfJ hWf4 hExt14 hMInJ hMLenJ hKLt
                              (by omega) hILt (by omega) hJLt hElimJ.val hIJLt (by
                                rw [← hT4ValKJ, ← hT4Val3, hValQ4, hValP3,
                                  ite_eq_left_of_eq_true _ _ (eq_true (by decide)),
                                  hValP12, hValP1, hValP2, hIK1, hKJ1]
                                simp only [List.getD_eq_getElem?_getD,
                                  List.getElem?_eq_getElem hKKLt, List.getElem?_eq_getElem hIJLt,
                                  List.getElem?_eq_getElem hIKLt, List.getElem?_eq_getElem hKJLt,
                                  Option.getD_some, iKK, iIJ, iIK, iKJ])
                            exact ⟨by rw [hJ1Nat]; omega, by rw [hJ1Nat]; omega, st4,
                              matJ.set iIJ q4, hWf4, vkAlgArenaExtends_trans hExtJ hExt14,
                              by simp [hMLenJ], vk_bivres_list_set_in_arena hMIn4 hInQ4,
                              hT4In4, ⟨by rw [hJ1Nat]; exact hStep⟩, fperm% s7⟩
                      · ftactic => rw [hI1Nat]; omega
                      · ftactic =>
                        have hJEqN : j.toNat = nBv.toNat := by omega
                        exact ⟨by rw [hI1Nat]; omega, by rw [hI1Nat]; omega, stJ, matJ, hWfJ,
                          vkAlgArenaExtends_trans hExtI hExtJ, hMLenJ, hMInJ, hT4InJ,
                          ⟨by rw [hI1Nat]; exact vk_br_elim_next_row (hJEqN ▸ hElimJ.val)⟩,
                          hmJH.val⟩
                  ftactic =>
                  have hIEqN : i.toNat = nBv.toNat := by omega
                  have hKKLt : k.toNat * nBv.toNat + k.toNat < matI.length :=
                    hMLenI ▸ vk_bivres_idx_lt hKLt hKLt
                  have hKKIdx := vk_bivres_mat_idx (a := k) (n := nBv) (b := k) (by omega)
                  have hmIS4 := vkAlgNumAt_to_slot_sep
                    (fperm% hmIH.val : (VkAlgNumAt (tmpPtr + 128#64) t4 ⋆ _) mlI)
                  (try dsimp only); rw [hI4]
                  apply wp_call_of_spec; apply hCopy
                  dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
                  refine ⟨matI[k.toNat * nBv.toNat + k.toNat]'hKKLt, _, fperm% hmIS4,
                    fun mF hmF => by
                      rw [vkAlg_bv64_mul32, hKKIdx]
                      exact (vkAlgNumArrayAt_to_ro (by omega) (fperm% hmF :
                        (VkAlgNumArrayAt matPtr matI ⋆ _) mF)).2 _ hKKLt, ?_⟩
                  intro m1 hm1; sym =>
                    fsteps_nogrp
                    · ftactic => rw [hK1Nat]; omega
                    · ftactic =>
                      have hFin := vk_br_k_finish hKLt hMLenI hInvS.val.1 hInvS.val.2
                        (hIEqN ▸ hElimI.val)
                      refine ⟨by rw [hK1Nat]; omega, hSNLe, stI, { matI[k.toNat * nBv.toNat +
                        k.toNat]'hKKLt with pad := 0 }, matI, hWfI,
                        vkAlgArenaExtends_trans hExtK hExtI, hMLenI, hMInI,
                        vkAlgNumInArena_zeroPad (hMInI _ (List.getElem_mem hKKLt)), ⟨fun hk1 => by
                          rw [hK1Nat] at hk1 ⊢; rw [vkAlgNumVal_zeroPad]
                          have hG := hFin.1 hk1
                          rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hKKLt,
                            Option.getD_some] at hG,
                        fun hk1 => hFin.2 (hK1Nat ▸ hk1)⟩, fperm% hm1⟩
              intro Js hJs; sym =>
                fsteps_nogrp
                · ftactic =>
                  have hXorEq := vk_br_xor1_eq hSgnLe
                  have hXor : (signNeg ^^^ 1).toNat ≤ 1 := by rw [hXorEq]; split <;> omega
                  have hPN : k.toNat < piv.toNat := by
                    have hne : piv ≠ k := by assumption
                    by_cases hEq : piv.toNat = k.toNat
                    · exact absurd (BitVec.eq_of_toNat_eq hEq) hne
                    · omega
                  exact vk_bivres_bareiss_swap_wp hCopy hNLe hKLt hPN hPLt2 hSgnLe hMLenK hMInK
                    hmKH.val fun matC mlC hMLenC hMInC hSwC hmC => by
                      have hSF := vk_br_swap_finish hKLt hPN hPLt2 hMLenC hInvK
                        (hPivFacts.val.2 hPLt2) hSwC
                      exact hJs (signNeg ^^^ 1, ()) mlC
                        ⟨hXor, matC, hMLenC, hMInC, ⟨hXorEq.symm ▸ hSF.1, hSF.2⟩, hmC⟩
                · ftactic =>
                  have hPEqK : piv.toNat = k.toNat :=
                    congrArg BitVec.toNat (by assumption : piv = k)
                  exact ⟨hSgnLe, matK, hMLenK, hMInK,
                    ⟨hInvK, hPEqK ▸ hPivFacts.val.2 hPLt2⟩, hmKH.val⟩
          intro Jp hJp; sym =>
            fsteps_nogrp
            · ftactic =>
              have hPLt : piv.toNat < nBv.toNat := by omega
              have hP1Nat : (piv + 1).toNat = piv.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
              have hPKLt : piv.toNat * nBv.toNat + k.toNat < matK.length :=
                hMLenK ▸ vk_bivres_idx_lt hPLt hKLt
              have hPKIdx := vk_bivres_mat_idx (a := piv) (n := nBv) (b := k) (by omega)
              have hRoPK := (vkAlgNumArrayAt_to_ro (by omega)
                (fperm% hmKH.val : (VkAlgNumArrayAt matPtr matK ⋆ _) ml)).2
                (piv.toNat * nBv.toNat + k.toNat) hPKLt
              have hLdPK : loadVal ml i64 (matPtr + (piv * nBv + k) * (32 : BitVec 64) + 8#64) =
                  some (BitVec.ofNat 64 (matK[piv.toNat * nBv.toNat + k.toNat]'hPKLt).len) := by
                rw [vkAlg_bv64_mul32, hPKIdx]; exact hRoPK.2.2.2.2.2.1
              apply vkAlg_wp_load64 hLdPK; sym =>
                fsteps_nogrp
                · ftactic => rw [hP1Nat]; omega
                · ftactic =>
                  have hVal0 := vk_br_piv_val0 hPKLt (hMInK _ (List.getElem_mem hPKLt))
                    (vkAlg_bv64_eq0_nat hRoPK.2.1 (by assumption))
                  refine ⟨rfl, by rw [hP1Nat]; omega, by rw [hP1Nat]; omega, ⟨fun r h1 h2 => ?_⟩⟩
                  rw [hP1Nat] at h2; by_cases hre : r = piv.toNat
                  · subst hre; exact hVal0
                  · exact hCol0P.val r h1 (by omega)
                · ftactic =>
                  have hValNe := vk_br_piv_valNe hPKLt (hMInK _ (List.getElem_mem hPKLt))
                    (vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 _ ≠ 0))
                  exact ⟨rfl, hPGe, hPLe, ⟨hCol0P.val, fun _ => hValNe⟩⟩
            · ftactic => exact ⟨rfl, hPGe, hPLe, ⟨hCol0P.val, fun hlt => by omega⟩⟩
        ftactic =>
        have hKEqN : k.toNat = nBv.toNat := by omega
        obtain ⟨hLastLt, w2, w3, hLO, hLL, hLN, hLdLO, oo0, hLdLL1, oo1, hLdOutL2, hLdLN2,
          hmO2⟩ := vk_bivres_bareiss_last_prep (outPtr := outPtr) hNPos hNLe hMLenK
            (fperm% hmKH.val)
        let elL := matK[(nBv.toNat - 1) * nBv.toNat + (nBv.toNat - 1)]'hLastLt
        have hElIn := hMInK elL (List.getElem_mem hLastLt)
        have hmO2H : VkAlgHide _ := ⟨hmO2⟩; clear hmO2
        apply vkAlg_wp_load64 hLdLO; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_store64 oo0; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_load64 hLdLL1; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_store64 oo1; sym => fsteps_nogrp; ftactic =>
        exact vk_bivres_bareiss_last_wp hMLenK hSgnLe hElIn hLO hLL hLdOutL2 hLdLN2
          (fperm% hmO2H.val) (fun det m' hInDet hDetVal hm' =>
            hQ 1#64 stK m' vkAlg_statusOk_1 hWfK hExtK (fun _ => ⟨det, hInDet, by
              rw [hDetVal]; have hF := hBInvK.val.2 hKEqN
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLastLt,
                Option.getD_some] at hF
              dsimp only; by_cases hs : signNeg.toNat = 1 <;>
                simp only [hs, ↓reduceIte, Rat.intCast_neg] at hF ⊢ <;> exact hF, hm'⟩)
              (fun h => absurd rfl h))

private theorem vk_bivres_newton_diff_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    {arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr degBv : BitVec 64}
    {outCap : Nat} {st : VkAlgArenaState} {ys : List VkAlgNumModel}
    {mR m : Mem 64} {R : Mem 64 → Prop} {kExit : Expr Val Cont [i64]} {hc1 hc2 hc3 : _}
    (hRm : R mR) (hDegLe : degBv.toNat ≤ vkAlgMaxDeg) (hYLen : ys.length = degBv.toNat + 1)
    (hWf : st.Wf) (hYsIn : ∀ x ∈ ys, VkAlgNumInArena st x)
    (hm : VkNewtonBase arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr outCap st
      (VkAlgNumSlot (tmpPtr + 384#64)) ys mR m)
    (hQErr : ∀ (st' : VkAlgArenaState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
       VkAlgWordSlots yPtr (4 * (degBv.toNat + 1)) ⋆ VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆ R) m' →
      Q (5#64, ()) m')
    (hCont : ∀ (stK : VkAlgArenaState) (ysK : List VkAlgNumModel) (ml : Mem 64),
      stK.Wf → st.Extends stK → ysK.length = degBv.toNat + 1 →
      (∀ x ∈ ysK, VkAlgNumInArena stK x) →
      (∀ r, r ≤ degBv.toNat → vkAlgNumVal stK.limbs (ysK.getD r default) =
        vkAlgFwdDiff (fun m => vkAlgNumVal st.limbs (ys.getD m default)) r 0) →
      VkNewtonBase arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr outCap stK
        (VkAlgNumSlot (tmpPtr + 384#64)) ysK mR ml →
      wp Γ Q X kExit ml) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun JsK => Blocks.cons (fun pk =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ule i64 Ty.bool hc1) (Arg.var pk.fst) (Arg.var degBv))
            fun c1 => Expr.jnz (Arg.var c1.fst)
            (Expr.group (sig := [[i64]])
              (fun JsJ => Blocks.cons (fun pj =>
                Expr.let_ (op2 (OpCode.cmp CmpOp.uge i64 Ty.bool hc2) (Arg.var pj.fst)
                  (Arg.var pk.fst)) fun c2 => Expr.jnz (Arg.var c2.fst)
                  (eIdx32 (Arg.var yPtr) (Arg.var pj.fst) fun pY1 =>
                   Expr.let_ (op2 (OpCode.sub i64) (Arg.var pj.fst) (Arg.imm 1)) fun jm1 =>
                   eIdx32 (Arg.var yPtr) (Arg.var jm1.fst) fun pY2 =>
                   eTmpIdx tmpPtr 12 fun pT12 =>
                   Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_add_sub"
                     (Arg.var arenaPtr, Arg.var pY1, Arg.var pY2, Arg.imm 1, Arg.var pT12, ())
                     fun rc => eChkRc (hc := hc3) rc.fst
                     (eIdx32 (Arg.var yPtr) (Arg.var pj.fst) fun pY3 =>
                      eTmpIdx tmpPtr 12 fun pT12b =>
                      Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
                        (Arg.var pY3, Arg.var pT12b, ()) fun _ =>
                      Expr.let_ (op2 (OpCode.sub i64) (Arg.var pj.fst) (Arg.imm 1)) fun jm2 =>
                      Expr.jump JsJ.fst (Arg.var jm2.fst, ())))
                  (eAdd (Arg.var pk.fst) (Arg.imm 1) fun k1 => Expr.jump JsK.fst (Arg.var k1, ())))
                Blocks.nil)
              (fun JsJ => Expr.jump JsJ.fst (Arg.var degBv, ())))
            kExit) Blocks.nil)
        (fun JsK => Expr.jump JsK.fst (Arg.imm 1, ()))) m := by
  have hMaxD : vkAlgMaxDeg = 32 := rfl
  have hI12 := vkAlg_bv64_idx32_k (k := 12#64) (c := 384#64)
  have hmH : VkAlgHide _ := ⟨hm⟩; clear hm
  let y0 : Nat → Int := fun m => vkAlgNumVal st.limbs (ys.getD m default)
  floop_inv
    (inv := fun (k, ()) ml =>
      1 ≤ k.toNat ∧ k.toNat ≤ degBv.toNat + 1 ∧
      ∃ (stK : VkAlgArenaState) (ysK : List VkAlgNumModel),
        stK.Wf ∧ st.Extends stK ∧ ysK.length = degBv.toNat + 1 ∧
        (∀ x ∈ ysK, VkAlgNumInArena stK x) ∧
        VkAlgHide (∀ r, r ≤ degBv.toNat → vkAlgNumVal stK.limbs (ysK.getD r default) =
          if r < k.toNat then vkAlgFwdDiff y0 r 0
          else vkAlgFwdDiff y0 (k.toNat - 1) (r - (k.toNat - 1))) ∧
        VkNewtonBase arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr outCap stK
          (VkAlgNumSlot (tmpPtr + 384#64)) ysK mR ml)
    (μ := fun (k, ()) => degBv.toNat + 1 - k.toNat)
  · fjump
    refine ⟨by decide, by rw [show (1 : BitVec 64).toNat = 1 from rfl]; omega,
      st, ys, hWf, vkAlgArenaExtends_refl st, hYLen, hYsIn, ⟨fun r _ => ?_⟩, hmH.val⟩
    rw [show (1 : BitVec 64).toNat = 1 from rfl]
    by_cases hr0 : r = 0
    · subst hr0; rfl
    · simp [show ¬ (r < 1) by omega, vkAlgFwdDiff, y0]
  rename_i ml ihK hKGe hKLe stK ysK hWfK hExtK hYLenK hYInK hKDiff hmK
  have hmKH : VkAlgHide _ := ⟨hmK⟩; clear hmK
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hKLeD : k.toNat ≤ degBv.toNat := by omega
      have hK1Nat : (k + 1).toNat = k.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
      floop_inv
        (inv := fun (j, ()) mlJ =>
          k.toNat - 1 ≤ j.toNat ∧ j.toNat ≤ degBv.toNat ∧
          ∃ (stJ : VkAlgArenaState) (ysJ : List VkAlgNumModel),
            stJ.Wf ∧ stK.Extends stJ ∧ ysJ.length = degBv.toNat + 1 ∧
            (∀ x ∈ ysJ, VkAlgNumInArena stJ x) ∧
            VkAlgHide (∀ r, r ≤ degBv.toNat → vkAlgNumVal stJ.limbs (ysJ.getD r default) =
              if r < k.toNat then vkAlgFwdDiff y0 r 0
              else if j.toNat < r then vkAlgFwdDiff y0 k.toNat (r - k.toNat)
              else vkAlgFwdDiff y0 (k.toNat - 1) (r - (k.toNat - 1))) ∧
            VkNewtonBase arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr outCap stJ
              (VkAlgNumSlot (tmpPtr + 384#64)) ysJ mR mlJ)
        (μ := fun (j, ()) => j.toNat)
      · fjump
        refine ⟨by omega, Nat.le_refl _, stK, ysK, hWfK, vkAlgArenaExtends_refl stK,
          hYLenK, hYInK, ⟨fun r hr => ?_⟩, hmKH.val⟩
        rw [hKDiff.val r hr]
        by_cases hlt : r < k.toNat
        · simp [hlt]
        · simp [hlt, show ¬ (degBv.toNat < r) by omega]
      rename_i mlJ ihJ hJGe hJLe stJ ysJ hWfJ hExtJ hYLenJ hYInJ hJDiff hmJ
      have hmJH : VkAlgHide _ := ⟨hmJ⟩; clear hmJ
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hJK : k.toNat ≤ j.toNat := by omega
          have hJm1 : (j - 1).toNat = j.toNat - 1 := vkAlg_bv64_sub1_toNat (by omega)
          have hJLt : j.toNat < ysJ.length := by omega
          have hJm1Lt : j.toNat - 1 < ysJ.length := by omega
          have hExt0J := vkAlgArenaExtends_trans hExtK hExtJ
          (try dsimp only); rw [hI12]
          apply vk_bivres_call_add_chk hAdd (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
            (outPtr := tmpPtr + 384#64) (hYInJ _ (List.getElem_mem hJLt))
            (hYInJ _ (List.getElem_mem hJm1Lt)) (fperm% [VkAlgArenaPrefixAt] hmJH.val)
            (fun mF hmF => ⟨by
              rw [vkAlg_bv64_mul32]
              exact (vkAlgNumArrayAt_to_ro (by omega)
                (fperm% hmF : (VkAlgNumArrayAt yPtr ysJ ⋆ _) mF)).2 j.toNat hJLt, by
              rw [vkAlg_bv64_mul32, hJm1]
              exact (vkAlgNumArrayAt_to_ro (by omega)
                (fperm% hmF : (VkAlgNumArrayAt yPtr ysJ ⋆ _) mF)).2 (j.toNat - 1) hJm1Lt⟩)
            (fun st1 m1 hWf1 hExt1 hm1 => hQErr st1 m1 hWf1 (vkAlgArenaExtends_trans hExt0J hExt1)
              (vk_bivres_newton_err_base hRm hYLenJ (fperm% [VkAlgArenaPrefixAt] hm1)))
          intro st1 d1 m1 hWf1 hExt1 hInD1 hValD1 hm1
          obtain ⟨hYIn1, _⟩ := vkAlgListNumInArena_extends hWfJ hWf1 hExt1 hYInJ
          sym => fsteps_nogrp; ftactic =>
          (try dsimp only); rw [hI12, vkAlg_bv64_mul32 (i := j)]
          apply vk_wp_copy_into_arr hCopy hJLt
            (fperm% [VkAlgArenaPrefixAt] hm1 : (VkAlgNumArrayAt yPtr ysJ ⋆ _) m1)
            (fun mF hmF => vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 384#64) d1 ⋆ _) mF))
          intro m2 hm2
          have hm2S := vkAlgNumAt_to_slot_sep
            (fperm% hm2 : (VkAlgNumAt (tmpPtr + 384#64) d1 ⋆ _) m2)
          sym =>
            fsteps_nogrp
            · ftactic => rw [hJm1]; omega
            · ftactic =>
              refine ⟨by rw [hJm1]; omega, by rw [hJm1]; omega, st1,
                ysJ.set j.toNat { d1 with pad := 0 }, hWf1, vkAlgArenaExtends_trans hExtJ hExt1,
                by simp [hYLenJ],
                vk_bivres_list_set_in_arena hYIn1 (vkAlgNumInArena_zeroPad hInD1), ⟨fun r hr => ?_⟩,
                by unfold VkAlgArenaPrefixAt; exact fperm% hm2S⟩
              rw [vk_br_getD_set _ _ _ _ _ hJLt, hJm1]
              by_cases hre : r = j.toNat
              · subst hre
                simp only [↓reduceIte, vkAlgNumVal_zeroPad, hValD1,
                  show ((1 : BitVec 64).toNat % 2 = 1) = True by decide,
                  show ¬ (j.toNat < k.toNat) by omega, show j.toNat - 1 < j.toNat by omega]
                have hCurJ := hJDiff.val j.toNat hJLe
                simp only [show ¬ (j.toNat < k.toNat) by omega, Nat.lt_irrefl, ↓reduceIte,
                  List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hJLt, Option.getD_some]
                  at hCurJ
                have hCurJm1 := hJDiff.val (j.toNat - 1) (by omega)
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hJm1Lt,
                  Option.getD_some] at hCurJm1
                have hJm1Eq : vkAlgNumVal stJ.limbs (ysJ[j.toNat - 1]'hJm1Lt) =
                    vkAlgFwdDiff y0 (k.toNat - 1) (j.toNat - k.toNat) := by
                  rw [hCurJm1]
                  by_cases hjk : j.toNat = k.toNat
                  · rw [hjk]; simp [show k.toNat - 1 < k.toNat by omega]
                  · simp [show ¬ (j.toNat - 1 < k.toNat) by omega,
                      show ¬ (j.toNat < j.toNat - 1) by omega,
                      show j.toNat - 1 - (k.toNat - 1) = j.toNat - k.toNat by omega]
                have hfd : vkAlgFwdDiff y0 k.toNat (j.toNat - k.toNat) =
                    vkAlgFwdDiff y0 (k.toNat - 1) ((j.toNat - k.toNat) + 1) -
                    vkAlgFwdDiff y0 (k.toNat - 1) (j.toNat - k.toNat) := by
                  have hk : k.toNat = (k.toNat - 1) + 1 := by omega
                  generalize j.toNat - k.toNat = d; rw [hk]; rfl
                rw [hCurJ, hJm1Eq, hfd,
                  show j.toNat - (k.toNat - 1) = (j.toNat - k.toNat) + 1 by omega]
              · simp only [hre, ↓reduceIte]
                have hRLt : r < ysJ.length := by omega
                have hRExt := (vkAlgNumInArena_extends hWfJ hWf1 hExt1
                  (hYInJ _ (List.getElem_mem hRLt))).2
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hRLt, Option.getD_some,
                  hRExt, ← Option.getD_some (a := ysJ[r]'hRLt) (b := default),
                  ← List.getElem?_eq_getElem hRLt, ← List.getD_eq_getElem?_getD, hJDiff.val r hr]
                by_cases hrk : r < k.toNat
                · simp [hrk]
                · by_cases hrj : j.toNat < r
                  · simp [hrk, hrj, show j.toNat - 1 < r by omega]
                  · simp [hrk, hrj, show ¬ (j.toNat - 1 < r) by omega]
        · ftactic => rw [hK1Nat]; omega
        · ftactic =>
          have hJEq : j.toNat = k.toNat - 1 := by omega
          refine ⟨by rw [hK1Nat]; omega, by rw [hK1Nat]; omega, stJ, ysJ, hWfJ,
            vkAlgArenaExtends_trans hExtK hExtJ, hYLenJ, hYInJ, ⟨fun r hr => ?_⟩, hmJH.val⟩
          rw [hK1Nat, Nat.add_sub_cancel, hJDiff.val r hr, hJEq]
          by_cases hrk : r < k.toNat
          · simp [hrk, show r < k.toNat + 1 by omega]
          · by_cases hre : r = k.toNat
            · subst hre
              simp [show ¬ (k.toNat < k.toNat) by omega, show k.toNat < k.toNat + 1 by omega,
                show k.toNat - 1 < k.toNat by omega]
            · simp [hrk, show ¬ (r < k.toNat + 1) by omega, show k.toNat - 1 < r by omega]
    · ftactic =>
      have hKEq : k.toNat = degBv.toNat + 1 := by omega
      exact hCont stK ysK ml hWfK hExtK hYLenK hYInK (fun r hr => by
        have h := hKDiff.val r hr; rw [hKEq] at h
        simp only [show r < degBv.toNat + 1 by omega, ↓reduceIte] at h; exact h) hmKH.val

private theorem vk_bivres_newton_fact_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    (hDiv : Γ.Has "brep_vkalg_bi_div_exact" brepVkAlgBiDivExactSpec)
    {arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr degBv : BitVec 64}
    {outCap : Nat} {stK : VkAlgArenaState} {fact0 : VkAlgNumModel} {ysK : List VkAlgNumModel}
    {mR ml0 : Mem 64} {R : Mem 64 → Prop} {kExit : Expr Val Cont [i64]} {hc1 hc2 hc3 hc4 : _}
    (hRm : R mR) (hDegLe : degBv.toNat ≤ vkAlgMaxDeg) (hYLenK : ysK.length = degBv.toNat + 1)
    (hWfK : stK.Wf) (hFactIn0 : VkAlgNumInArena stK fact0)
    (hFactVal0 : vkAlgNumVal stK.limbs fact0 = 1)
    (hYInK : ∀ x ∈ ysK, VkAlgNumInArena stK x)
    (hm0 : VkNewtonBase arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr outCap stK
      (VkAlgNumAt (tmpPtr + 384#64) fact0) ysK mR ml0)
    (hQErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → stK.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
       VkAlgWordSlots yPtr (4 * (degBv.toNat + 1)) ⋆ VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆ R) m' →
      Q (rc, ()) m')
    (hCont : ∀ (stF : VkAlgArenaState) (ysF : List VkAlgNumModel) (mlF : Mem 64),
      stF.Wf → stK.Extends stF → ysF.length = degBv.toNat + 1 →
      (∀ x ∈ ysF, VkAlgNumInArena stF x) →
      (∀ r, r ≤ degBv.toNat →
        vkAlgNumVal stF.limbs (ysF.getD r default) * (vkAlgFact r : Int) =
          vkAlgNumVal stK.limbs (ysK.getD r default)) →
      VkNewtonBase arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr outCap stF
        (VkAlgNumSlot (tmpPtr + 384#64)) ysF mR mlF →
      wp Γ Q X kExit mlF) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun pk =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ule i64 Ty.bool hc1) (Arg.var pk.fst) (Arg.var degBv))
            fun c1 => Expr.jnz (Arg.var c1.fst)
            (eAdd (Arg.var arenaPtr) (Arg.imm 8) fun p8 => Expr.load i64 (Arg.var p8) fun b2 =>
             eAdd (Arg.var arenaPtr) (Arg.imm 16) fun p16 => Expr.load i64 (Arg.var p16) fun cap =>
             Expr.let_ (op2 (OpCode.sub i64) (Arg.var cap) (Arg.var b2)) fun rem =>
             Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool hc2) (Arg.imm 1) (Arg.var rem.fst))
               fun c2 => Expr.jnz (Arg.var c2.fst) (Expr.ret (Arg.imm 5, ()))
               (Expr.load i64 (Arg.var arenaPtr) fun lp =>
                Expr.let_ (op2 (OpCode.mul i64) (Arg.var b2) (Arg.imm 8)) fun off =>
                eAdd (Arg.var lp) (Arg.var off.fst) fun lp2 =>
                Expr.store (t := i64) (Arg.var pk.fst) (Arg.var lp2)
                  (eAdd (Arg.var b2) (Arg.imm 1) fun b2p =>
                   eAdd (Arg.var arenaPtr) (Arg.imm 8) fun p8b =>
                   Expr.store (t := i64) (Arg.var b2p) (Arg.var p8b)
                     (eTmpIdx tmpPtr 13 fun t13a =>
                       Expr.store (t := i64) (Arg.var b2) (Arg.var t13a)
                        (eTmpIdx tmpPtr 13 fun t13b => eAdd (Arg.var t13b) (Arg.imm 8) fun t13b8 =>
                         Expr.store (t := i64) (Arg.imm 1) (Arg.var t13b8)
                           (eTmpIdx tmpPtr 13 fun t13c =>
                            eAdd (Arg.var t13c) (Arg.imm 16) fun t13c16 =>
                            Expr.store (t := i64) (Arg.imm 0) (Arg.var t13c16)
                              (eTmpIdx tmpPtr 13 fun t13d =>
                               eAdd (Arg.var t13d) (Arg.imm 24) fun t13d24 =>
                               Expr.store (t := i64) (Arg.imm 0) (Arg.var t13d24)
                                 (eTmpIdx tmpPtr 12 fun p12 => eTmpIdx tmpPtr 13 fun p13 =>
                                  eTmpIdx tmpPtr 14 fun p14 =>
                                  Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
                                    "brep_vkalg_bi_mul"
                                    (Arg.var arenaPtr, Arg.var p12, Arg.var p13, Arg.var p14, ())
                                    fun rc1 => eChkRc (hc := hc3) rc1.fst
                                    (eTmpIdx tmpPtr 12 fun p12b => eTmpIdx tmpPtr 14 fun p14b =>
                                     Expr.call (as := [i64, i64]) (bs := [i64])
                                       "brep_vkalg_copy_num"
                                       (Arg.var p12b, Arg.var p14b, ()) fun _ =>
                                     eIdx32 (Arg.var yPtr) (Arg.var pk.fst) fun pYk =>
                                     eTmpIdx tmpPtr 12 fun p12c => eTmpIdx tmpPtr 14 fun p14c =>
                                     Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
                                       "brep_vkalg_bi_div_exact"
                                       (Arg.var arenaPtr, Arg.var pYk, Arg.var p12c,
                                        Arg.var p14c, ())
                                       fun rc2 => eChkRc (hc := hc4) rc2.fst
                                       (eIdx32 (Arg.var yPtr) (Arg.var pk.fst) fun pYk2 =>
                                        eTmpIdx tmpPtr 14 fun p14d =>
                                        Expr.call (as := [i64, i64]) (bs := [i64])
                                          "brep_vkalg_copy_num"
                                          (Arg.var pYk2, Arg.var p14d, ()) fun _ =>
                                       eAdd (Arg.var pk.fst) (Arg.imm 1) fun k1 =>
                                       Expr.jump Js.fst (Arg.var k1, ())))))))))))
            kExit) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 1, ()))) ml0 := by
  have hMaxD : vkAlgMaxDeg = 32 := rfl
  have hI12 := vkAlg_bv64_idx32_k (k := 12#64) (c := 384#64)
  have hI13 := vkAlg_bv64_idx32_k (k := 13#64) (c := 416#64)
  have hI14 := vkAlg_bv64_idx32_k (k := 14#64) (c := 448#64)
  have hm0H : VkAlgHide _ := ⟨hm0⟩; clear hm0
  floop_inv
    (inv := fun (k, ()) mlF =>
      1 ≤ k.toNat ∧ k.toNat ≤ degBv.toNat + 1 ∧
      ∃ (stF : VkAlgArenaState) (factF : VkAlgNumModel) (ysF : List VkAlgNumModel),
        stF.Wf ∧ stK.Extends stF ∧ ysF.length = degBv.toNat + 1 ∧
        VkAlgNumInArena stF factF ∧ (∀ x ∈ ysF, VkAlgNumInArena stF x) ∧
        VkAlgHide (vkAlgNumVal stF.limbs factF = (vkAlgFact (k.toNat - 1) : Int) ∧
          ∀ r, r ≤ degBv.toNat →
            (r < k.toNat → vkAlgNumVal stF.limbs (ysF.getD r default) * (vkAlgFact r : Int) =
              vkAlgNumVal stK.limbs (ysK.getD r default)) ∧
            (k.toNat ≤ r → vkAlgNumVal stF.limbs (ysF.getD r default) =
              vkAlgNumVal stK.limbs (ysK.getD r default))) ∧
        VkNewtonBase arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr outCap stF
          (VkAlgNumAt (tmpPtr + 384#64) factF) ysF mR mlF)
    (μ := fun (k, ()) => degBv.toNat + 1 - k.toNat)
  · fjump
    refine ⟨by decide, by rw [show (1 : BitVec 64).toNat = 1 from rfl]; omega,
      stK, fact0, ysK, hWfK, vkAlgArenaExtends_refl stK, hYLenK, hFactIn0, hYInK,
      ⟨by rw [show (1 : BitVec 64).toNat = 1 from rfl]; exact hFactVal0, fun r _ =>
        ⟨fun hlt => by
          rw [show (1 : BitVec 64).toNat = 1 from rfl] at hlt
          have hr0 : r = 0 := by omega
          subst hr0; simp [vkAlgFact], fun _ => rfl⟩⟩, hm0H.val⟩
  rename_i mlF ihF hKFGe hKFLe stF factF ysF hWfF hExtF hYLenF hFactIn hYInF hFactInv hmF
  have hmFH : VkAlgHide _ := ⟨hmF⟩; clear hmF
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hKFLeD : k.toNat ≤ degBv.toNat := by omega
      have hKF1 : (k + 1).toNat = k.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
      have hKFLt : k.toNat < ysF.length := by omega
      obtain ⟨_, hmArF⟩ := vkAlgArenaLimbsAt_open
        (fperm% [VkAlgArenaPrefixAt] hmFH.val :
          (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stF ⋆ _) mlF)
      obtain ⟨hLdLPF, hLdLenF, hLdCapF, _⟩ :=
        vkAlg_arena_hdr_loads (fperm% hmArF : (array64 arenaPtr _ ⋆ _) mlF)
      clear hmArF
      apply vkAlg_wp_load64 hLdLenF; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_load64 hLdCapF; sym =>
        fsteps_nogrp
        · ftactic =>
          have s12 := vkAlgNumAt_to_slot_sep
            (fperm% hmFH.val : (VkAlgNumAt (tmpPtr + 384#64) factF ⋆ _) mlF)
          exact hQErr 5#64 stF mlF vkAlg_statusOk_5 (by decide) hWfF hExtF
            (vk_bivres_newton_err_base hRm hYLenF (fperm% s12))
        ftactic =>
        have hFitF := vkAlg_bv64_fit_of_not_ult hWfF (need := 1) (by decide) (by assumption)
        obtain ⟨hWf1, hExt1, hInK1, hValK1, hAdd1, okL1, okLen1, ot0, ot1, ot2, ot3, hmT13⟩ :=
          vk_bivres_store_u1_slot hWfF hFitF (v := k.toNat) (by omega) (by omega)
            (fperm% [VkAlgArenaPrefixAt] hmFH.val :
              (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stF ⋆
               VkAlgNumSlot (tmpPtr + 416#64) ⋆ _) mlF)
        have hKEq : k = BitVec.ofNat 64 k.toNat :=
          BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
        have hmT13H : VkAlgHide _ := ⟨hmT13⟩; clear hmT13
        apply vkAlg_wp_load64 hLdLPF; sym => fsteps_nogrp; ftactic =>
        rw [hKEq]; apply vkAlg_wp_store64 okL1; sym => fsteps_nogrp; ftactic =>
        rw [hAdd1]; apply vkAlg_wp_store64 okLen1; sym => fsteps_nogrp; ftactic =>
        (try dsimp only); rw [hI13]; apply vkAlg_wp_store64 ot0; sym => fsteps_nogrp; ftactic =>
        (try dsimp only); rw [hI13]; apply vkAlg_wp_store64_imm ot1; sym => fsteps_nogrp; ftactic =>
        (try dsimp only); rw [hI13]; apply vkAlg_wp_store64_imm ot2; sym => fsteps_nogrp; ftactic =>
        (try dsimp only); rw [hI13]; apply vkAlg_wp_store64_imm ot3; sym => fsteps_nogrp; ftactic =>
        obtain ⟨hFactIn1, hFactVal1⟩ := vkAlgNumInArena_extends hWfF hWf1 hExt1 hFactIn
        (try dsimp only); rw [hI12, hI13, hI14]
        apply vk_bivres_call_mul_chk hMul (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
          (outPtr := tmpPtr + 448#64) hFactIn1 hInK1 (fperm% hmT13H.val) (fun mG hmG =>
            ⟨vkAlgNumAt_to_ro (fperm% hmG : (VkAlgNumAt (tmpPtr + 384#64) factF ⋆ _) mG),
             vkAlgNumAt_to_ro (fperm% hmG : (VkAlgNumAt (tmpPtr + 416#64) _ ⋆ _) mG)⟩)
          (fun st2 m2 hWf2 hExt2 hm2 => by
            have s12 := vkAlgNumAt_to_slot_sep
              (fperm% hm2 : (VkAlgNumAt (tmpPtr + 384#64) factF ⋆ _) m2)
            have s13 := vkAlgNumAt_to_slot_sep
              (fperm% s12 : (VkAlgNumAt (tmpPtr + 416#64) _ ⋆ _) m2)
            exact hQErr 5#64 st2 m2 vkAlg_statusOk_5 (by decide) hWf2
              (vkAlgArenaExtends_trans hExtF (vkAlgArenaExtends_trans hExt1 hExt2))
              (vk_bivres_newton_err_base hRm hYLenF (fperm% [VkAlgArenaPrefixAt] s13)))
        intro st2 p2 m2 hWf2 hExt2 hInP2 hValP2 hm2
        have hExtF2 := vkAlgArenaExtends_trans hExt1 hExt2
        have hP2Fact : vkAlgNumVal st2.limbs p2 = (vkAlgFact k.toNat : Int) := by
          rw [hValP2, hFactVal1, hValK1, hFactInv.val.1,
            show k.toNat = (k.toNat - 1) + 1 by omega]
          simp only [vkAlgFact, Nat.add_sub_cancel]; push_cast; rw [Int.mul_comm]
        have s12 := vkAlgNumAt_to_slot_sep
          (fperm% hm2 : (VkAlgNumAt (tmpPtr + 384#64) factF ⋆ _) m2)
        have s13 := vkAlgNumAt_to_slot_sep
          (fperm% s12 : (VkAlgNumAt (tmpPtr + 416#64) _ ⋆ _) m2)
        sym => fsteps_nogrp; ftactic =>
        (try dsimp only); rw [hI12, hI14]
        apply wp_call_of_spec; apply hCopy
        dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
        refine ⟨p2, _, fperm% s13, fun mG hmG => vkAlgNumAt_to_ro
          (fperm% hmG : (VkAlgNumAt (tmpPtr + 448#64) p2 ⋆ _) mG), ?_⟩
        intro m3 hm3
        have s14 := vkAlgNumAt_to_slot_sep (fperm% hm3 : (VkAlgNumAt (tmpPtr + 448#64) p2 ⋆ _) m3)
        obtain ⟨hYIn2, _⟩ := vkAlgListNumInArena_extends hWfF hWf2 hExtF2 hYInF
        sym => fsteps_nogrp; ftactic =>
        (try dsimp only); rw [hI12, hI14]
        apply vk_bivres_call_div_chk hDiv (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
          (outPtr := tmpPtr + 448#64) (hYIn2 _ (List.getElem_mem hKFLt))
          (vkAlgNumInArena_zeroPad hInP2) (fperm% [VkAlgArenaPrefixAt] s14) (fun mG hmG =>
            ⟨by rw [vkAlg_bv64_mul32, vkAlg_bv64_ofNat_toNat (by omega)]
                exact (vkAlgNumArrayAt_to_ro (by omega)
                  (fperm% hmG : (VkAlgNumArrayAt yPtr ysF ⋆ _) mG)).2 k.toNat hKFLt,
             vkAlgNumAt_to_ro (fperm% hmG : (VkAlgNumAt (tmpPtr + 384#64) _ ⋆ _) mG)⟩)
          (fun rc4 st4 m4 hRc4 hNe4 hWf4 hExt4 hm4 => by
            have s12 := vkAlgNumAt_to_slot_sep
              (fperm% hm4 : (VkAlgNumAt (tmpPtr + 384#64) _ ⋆ _) m4)
            exact hQErr rc4 st4 m4 hRc4 hNe4 hWf4
              (vkAlgArenaExtends_trans hExtF (vkAlgArenaExtends_trans hExtF2 hExt4))
              (vk_bivres_newton_err_base hRm hYLenF (fperm% s12)))
        intro st4 q4 m4 hWf4 hExt4 hInQ4 hValQ4 hm4
        have hExtF4 := vkAlgArenaExtends_trans hExtF2 hExt4
        sym => fsteps_nogrp; ftactic =>
        (try dsimp only)
        rw [hI14, vkAlg_bv64_mul32 (i := BitVec.ofNat 64 k.toNat),
          vkAlg_bv64_ofNat_toNat (by omega)]
        apply vk_wp_copy_into_arr hCopy hKFLt (fperm% hm4 : (VkAlgNumArrayAt yPtr ysF ⋆ _) m4)
          (fun mG hmG => vkAlgNumAt_to_ro (fperm% hmG : (VkAlgNumAt (tmpPtr + 448#64) q4 ⋆ _) mG))
        intro m5 hm5
        have s14 := vkAlgNumAt_to_slot_sep (fperm% hm5 : (VkAlgNumAt (tmpPtr + 448#64) q4 ⋆ _) m5)
        obtain ⟨hYIn4, _⟩ := vkAlgListNumInArena_extends hWfF hWf4 hExtF4 hYInF
        obtain ⟨hP24, hP2Val4⟩ := vkAlgNumInArena_extends hWf2 hWf4 hExt4
          (vkAlgNumInArena_zeroPad hInP2)
        sym =>
          fsteps_nogrp
          · ftactic => rw [← hKEq, hKF1]; omega
          · ftactic =>
            rw [← hKEq]
            refine ⟨by rw [hKF1]; omega, by rw [hKF1]; omega, st4, { p2 with pad := 0 },
              ysF.set k.toNat { q4 with pad := 0 }, hWf4, vkAlgArenaExtends_trans hExtF hExtF4,
              by simp [hYLenF], hP24,
              vk_bivres_list_set_in_arena hYIn4 (vkAlgNumInArena_zeroPad hInQ4),
              ⟨by rw [hKF1, Nat.add_sub_cancel, hP2Val4, vkAlgNumVal_zeroPad, hP2Fact],
               fun r hr => ?_⟩, fperm% s14⟩
            rw [vk_br_getD_set _ _ _ _ _ hKFLt, hKF1]
            by_cases hre : r = k.toNat
            · subst hre
              simp only [↓reduceIte, vkAlgNumVal_zeroPad]
              refine ⟨fun _ => ?_, fun h => by omega⟩
              rw [vkAlgNumVal_zeroPad, hP2Fact] at hValQ4
              have hYk2 := (vkAlgNumInArena_extends hWfF hWf2 hExtF2
                (hYInF _ (List.getElem_mem hKFLt))).2
              rw [hValQ4, hYk2, ← Option.getD_some (a := ysF[k.toNat]'hKFLt) (b := default),
                ← List.getElem?_eq_getElem hKFLt, ← List.getD_eq_getElem?_getD]
              exact (hFactInv.val.2 k.toNat hKFLeD).2 (Nat.le_refl _)
            · simp only [hre, ↓reduceIte]
              have hRLt : r < ysF.length := by omega
              have hRExt := (vkAlgNumInArena_extends hWfF hWf4 hExtF4
                (hYInF _ (List.getElem_mem hRLt))).2
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hRLt, Option.getD_some,
                hRExt, ← Option.getD_some (a := ysF[r]'hRLt) (b := default),
                ← List.getElem?_eq_getElem hRLt, ← List.getD_eq_getElem?_getD]
              exact ⟨fun hlt => (hFactInv.val.2 r hr).1 (by omega),
                fun hge => (hFactInv.val.2 r hr).2 (by omega)⟩
    · ftactic =>
      have hKEq : k.toNat = degBv.toNat + 1 := by omega
      have s12 := vkAlgNumAt_to_slot_sep
        (fperm% hmFH.val : (VkAlgNumAt (tmpPtr + 384#64) factF ⋆ _) mlF)
      exact hCont stF ysF mlF hWfF hExtF hYLenF hYInF
        (fun r hr => (hFactInv.val.2 r hr).1 (by omega)) (fperm% s12)

private theorem vk_br_newton_step_proof {cFn : Nat → Int} {x0 deg k plen : Nat}
    {stF stH stN stM stA : VkAlgArenaState} {ysF accCs nxtM accC : List VkAlgNumModel}
    {sA : VkAlgNumModel}
    (hWfF : stF.Wf) (hWfH : stH.Wf) (hWfN : stN.Wf) (hWfM : stM.Wf) (hWfA : stA.Wf)
    (hExtFH : stF.Extends stH) (hExtN : stH.Extends stN) (hExtM : stN.Extends stM)
    (hExtA : stM.Extends stA) (hKPos : 0 < k) (hAccLen : accCs.length = plen)
    (hMLen : nxtM.length = plen + 1) (hNxt0Lt : 0 < nxtM.length) (hKm1Lt : k - 1 < ysF.length)
    (hAccIn : ∀ x ∈ accCs, VkAlgNumInArena stH x) (hYInF : ∀ x ∈ ysF, VkAlgNumInArena stF x)
    (hMIn : ∀ x ∈ nxtM, VkAlgNumInArena stM x)
    (hCFn : ∀ r, cFn r = vkAlgNumVal stF.limbs (ysF.getD r default))
    (hValSA : vkAlgNumVal stA.limbs sA =
      (if (0 : BitVec 64).toNat % 2 = 1 then
        vkAlgNumVal stM.limbs (nxtM[0]'hNxt0Lt) - vkAlgNumVal stM.limbs (ysF[k - 1]'hKm1Lt)
       else vkAlgNumVal stM.limbs (nxtM[0]'hNxt0Lt) + vkAlgNumVal stM.limbs (ysF[k - 1]'hKm1Lt)))
    (hCMap : accC.map (vkAlgNumVal stA.limbs) =
      ((nxtM.set 0 { sA with pad := 0 }).take (plen + 1)).map (vkAlgNumVal stA.limbs))
    (hMVal : ∀ r, r < plen + 1 →
      vkAlgNumVal stM.limbs (nxtM.getD r default) =
        (if r = 0 then (0 : Int) else vkAlgNumVal stN.limbs (accCs.getD (r - 1) default)) -
        (if r < plen then
          vkAlgNumVal stN.limbs (accCs.getD r default) * ((x0 + (k - 1) : Nat) : Int)
         else 0))
    (hHorner : vkAlgPoly1Eq
      (vkAlgNewtonHorner cFn x0 k (accCs.map (vkAlgNumVal stH.limbs)))
      (vkAlgNewtonHorner cFn x0 deg [cFn deg])) :
    vkAlgPoly1Eq
      (vkAlgNewtonHorner cFn x0 (k - 1) (accC.map (vkAlgNumVal stA.limbs)))
      (vkAlgNewtonHorner cFn x0 deg [cFn deg]) := by
  let nxtA := nxtM.set 0 { sA with pad := 0 }
  have hAccCVal : accC.map (vkAlgNumVal stA.limbs) = nxtA.map (vkAlgNumVal stA.limbs) := by
    rw [hCMap, show (plen + 1) = nxtA.length by simp [nxtA, hMLen], List.take_length]
  have hStepEq : vkAlgPoly1Eq (accC.map (vkAlgNumVal stA.limbs))
      (vkAlgPoly1Add (vkAlgPoly1Sub (0 :: accCs.map (vkAlgNumVal stH.limbs))
        (vkAlgPoly1Scale ((x0 + (k - 1) : Nat) : Int) (accCs.map (vkAlgNumVal stH.limbs))))
        [cFn (k - 1)]) := by
    rw [hAccCVal]
    apply vk_br_newton_step_poly1Eq (plen := plen) (by simp [hAccLen]) (by simp [nxtA, hMLen])
    intro r hr
    rw [vk_br_map_getD, vk_br_getD_set _ _ _ _ _ hNxt0Lt]
    have hAccExt : accCs.map (vkAlgNumVal stN.limbs) = accCs.map (vkAlgNumVal stH.limbs) :=
      vkAlgNumVal_map_extends hWfH hWfN hExtN hAccIn
    by_cases hr0 : r = 0
    · subst hr0
      simp only [↓reduceIte, vkAlgNumVal_zeroPad, hValSA,
        show ((0 : BitVec 64).toNat % 2 = 1) = False by decide]
      have hM0 := hMVal 0 (by omega)
      simp only [↓reduceIte] at hM0
      conv at hM0 => lhs; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hNxt0Lt,
        Option.getD_some]
      have hYKm := (vkAlgNumInArena_extends hWfF hWfM
        (vkAlgArenaExtends_trans hExtFH (vkAlgArenaExtends_trans hExtN hExtM))
        (hYInF _ (List.getElem_mem hKm1Lt))).2
      have hCF : vkAlgNumVal stM.limbs (ysF[k - 1]'hKm1Lt) = cFn (k - 1) := by
        rw [hCFn, hYKm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hKm1Lt,
          Option.getD_some]
      rw [hM0, hCF, ← vk_br_map_getD, hAccExt]
    · simp only [hr0, ↓reduceIte, Int.add_zero]
      have hRLt : r < nxtM.length := by omega
      have hRExt := (vkAlgNumInArena_extends hWfM hWfA hExtA (hMIn _ (List.getElem_mem hRLt))).2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hRLt, Option.getD_some, hRExt,
        ← Option.getD_some (a := nxtM[r]'hRLt) (b := default), ← List.getElem?_eq_getElem hRLt,
        ← List.getD_eq_getElem?_getD, hMVal r hr]
      simp only [hr0, ↓reduceIte, ← vk_br_map_getD, hAccExt]
  apply vkAlgPoly1Eq_trans (vk_br_newton_horner_congr cFn x0 (k - 1) _ _ hStepEq)
  rw [show k = (k - 1) + 1 by omega] at hHorner; exact hHorner

public theorem brep_vkalg_newton_interp_wp (Γ : Env)
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    (hDiv : Γ.Has "brep_vkalg_bi_div_exact" brepVkAlgBiDivExactSpec) :
    ∀ xs m Q X, brepVkAlgNewtonInterpSpec xs m Q X →
      Func.wp Γ brep_vkalg_newton_interp.body xs m Q X := by
  dsimp [brep_vkalg_newton_interp]
  rintro ⟨arenaPtr, yPtr, degBv, x0Bv, outPtr, scrPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, outCPtr, numsPtr, polysPtr, bivsPtr, ratsPtr,
     nCap, pCap, bCap, rCap, outCap, st, ys, R, hDegLe, hX0Lt, hYLen, hYsIn, hm0, hRoR, hQ⟩
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ VkAlgNumArrayAt yPtr ys ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 66)) ⋆ R) m)
  have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ VkAlgNumArrayAt yPtr ys ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  have hScrR := hRoR mR hRm
  have hP40 := vk_bivres_p16_open4 (fperm% hmEq0)
  obtain ⟨hWf, hmAr0⟩ := vkAlgArenaLimbsAt_open
    (fperm% [VkAlgArenaPrefixAt] hP40 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  obtain ⟨_, _, _, hLdTmp0⟩ := vkAlg_arena_hdr_loads (fperm% hmAr0 : (array64 arenaPtr _ ⋆ _) m)
  obtain ⟨mB0, mRest0, huB0, hdjB0, ⟨hOutCapLe, oldOutLen, outPad, hOutSep0⟩, hRest0⟩ := sep_iff.mp
    (fperm% hmEq0 : (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ _) m)
  have hLdOCap : loadVal m i64 (outPtr + 16#64) = some (BitVec.ofNat 64 outCap) := by
    have hA : (array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
        (VkAlgWordSlots outCPtr (4 * outCap) ⋆ _)) m :=
      fperm% (sep_iff.mpr ⟨mB0, mRest0, huB0, hdjB0, hOutSep0, hRest0⟩)
    simpa using loadVal_array64 (i := 2) (by simp) hA
  have hMaxD : vkAlgMaxDeg = 32 := rfl; have hMaxP : vkAlgMaxPoly1Len = 33 := rfl
  have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl
  have hI12 := vkAlg_bv64_idx32_k (k := 12#64) (c := 384#64)
  have hI13 := vkAlg_bv64_idx32_k (k := 13#64) (c := 416#64)
  have hI14 := vkAlg_bv64_idx32_k (k := 14#64) (c := 448#64)
  have hI1104 := vkAlg_bv64_idx32_k (k := 1104#64) (c := BitVec.ofNat 64 (32 * 1104))
  have hI1137 := vkAlg_bv64_idx32_k (k := 1137#64) (c := BitVec.ofNat 64 (32 * 1137))
  have hP40H : VkAlgHide _ := ⟨hP40⟩
  have hRet5_0 : Q (5#64, ()) m :=
    hQ 5#64 st m vkAlg_statusOk_5 hWf (vkAlgArenaExtends_refl st) (fun h => absurd h (by decide))
      (fun _ => vk_bivres_newton_err_base hRm hYLen (fperm% hP40H.val))
  clear hmAr0 hP40 hmEq0 hm0 hOutSep0 hRest0
  unfold Func.wp brep_vkalg_newton_interp_body
  sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdOCap; sym =>
    fsteps_nogrp
    · ftactic => exact hRet5_0
    ftactic =>
    have hDeg1LeCap : degBv.toNat + 1 ≤ outCap := by
      have hD1 : (degBv + 1).toNat = degBv.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
      have hOC := vkAlg_bv64_ofNat_toNat (n := outCap) (by omega)
      have h1 : (1 : BitVec 64).toNat = 1 := rfl
      have hNLt : ¬ (BitVec.ofNat 64 outCap).toNat < (degBv + 1).toNat := by
        have : ¬ outCap % 2 ^ 64 < (degBv.toNat + (1 : BitVec 64).toNat) % 2 ^ 64 := by assumption
        rw [BitVec.toNat_ofNat, BitVec.toNat_add]; exact this
      rw [hOC, hD1] at hNLt; omega
    apply vkAlg_wp_load64 hLdTmp0; sym => fsteps_nogrp; ftactic =>
    apply vk_bivres_newton_diff_wp hCopy hAdd hRm hDegLe hYLen hWf hYsIn (fperm% hP40H.val)
      (fun stE mE hWfE hExtE hmE => hQ 5#64 stE mE vkAlg_statusOk_5 hWfE hExtE
        (fun h => absurd h (by decide)) (fun _ => hmE))
    intro stK ysK ml hWfK hExtK hYLenK hYInK hDiffVal hmK
    unfold VkNewtonBase at hmK
    have hmKH : VkAlgHide _ := ⟨hmK⟩; clear hmK
    obtain ⟨_, hmArK⟩ := vkAlgArenaLimbsAt_open
      (fperm% [VkAlgArenaPrefixAt] hmKH.val :
        (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stK ⋆ _) ml)
    obtain ⟨hLdLPK, hLdLenK, hLdCapK, _⟩ :=
      vkAlg_arena_hdr_loads (fperm% hmArK : (array64 arenaPtr _ ⋆ _) ml)
    clear hmArK
    sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_load64 hLdLenK; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_load64 hLdCapK; sym =>
      fsteps_nogrp
      · ftactic =>
        exact hQ 5#64 stK ml vkAlg_statusOk_5 hWfK hExtK (fun h => absurd h (by decide))
          (fun _ => vk_bivres_newton_err_base hRm hYLenK hmKH.val)
      ftactic =>
      have hFit := vkAlg_bv64_fit_of_not_ult hWfK (need := 1) (by decide) (by assumption)
      obtain ⟨hWfF0, hExtF0, hInF0, hValF0, hAddF0, okL, okLen, ot0, ot1, ot2, ot3, hmF0⟩ :=
        vk_bivres_store_u1_slot hWfK hFit (v := 1) (by decide) (by decide)
          (fperm% [VkAlgArenaPrefixAt] hmKH.val :
            (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stK ⋆
             VkAlgNumSlot (tmpPtr + 384#64) ⋆ _) ml)
      have hmF0H : VkAlgHide _ := ⟨hmF0⟩; clear hmF0
      apply vkAlg_wp_load64 hLdLPK; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_store64_imm okL; sym => fsteps_nogrp; ftactic =>
      rw [hAddF0]; apply vkAlg_wp_store64 okLen; sym => fsteps_nogrp; ftactic =>
      (try dsimp only); rw [hI12]; apply vkAlg_wp_store64 ot0; sym => fsteps_nogrp; ftactic =>
      (try dsimp only); rw [hI12]; apply vkAlg_wp_store64_imm ot1; sym => fsteps_nogrp; ftactic =>
      (try dsimp only); rw [hI12]; apply vkAlg_wp_store64_imm ot2; sym => fsteps_nogrp; ftactic =>
      (try dsimp only); rw [hI12]; apply vkAlg_wp_store64_imm ot3
      obtain ⟨hYInF0, _⟩ := vkAlgListNumInArena_extends hWfK hWfF0 hExtF0 hYInK
      have hExt0F0 := vkAlgArenaExtends_trans hExtK hExtF0
      apply vk_bivres_newton_fact_wp hCopy hMul hDiv hRm hDegLe hYLenK hWfF0 hInF0 hValF0 hYInF0
        (by unfold VkNewtonBase VkAlgArenaPrefixAt; exact fperm% hmF0H.val)
        (fun rc stE mE hRc hNe hWfE hExtE hmE => hQ rc stE mE hRc hWfE
          (vkAlgArenaExtends_trans hExt0F0 hExtE) (fun h => absurd h hNe) (fun _ => hmE))
      intro stF ysF mlF hWfF hExtF0F hYLenF hYInF hFactRes hmF
      have hExtF := vkAlgArenaExtends_trans hExt0F0 hExtF0F
      let cFn : Nat → Int := fun r => vkAlgNumVal stF.limbs (ysF.getD r default)
      have hCDiv : ∀ r, r ≤ degBv.toNat →
          cFn r * (vkAlgFact r : Int) =
            vkAlgFwdDiff (fun m => vkAlgNumVal st.limbs (ys.getD m default)) r 0 :=
        fun r hr => by
          have h1 := hFactRes r hr
          have hRLt : r < ysK.length := by omega
          have hExtRK := (vkAlgNumInArena_extends hWfK hWfF0 hExtF0
            (hYInK _ (List.getElem_mem hRLt))).2
          conv at h1 => rhs; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hRLt,
            Option.getD_some, hExtRK, ← Option.getD_some (a := ysK[r]'hRLt) (b := default),
            ← List.getElem?_eq_getElem hRLt, ← List.getD_eq_getElem?_getD, hDiffVal r hr]
          exact h1
      have hSp66 := vk_bivres_words66_split (fperm% hmF)
      have hLdNums : loadVal mlF i64 scrPtr = some numsPtr :=
        (vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mlF) hScrR).2.2.2.2.2.2.2.2.1
      have hDegLt : degBv.toNat < ysF.length := by omega
      have hSp66H : VkAlgHide _ := ⟨hSp66⟩; clear hmF hSp66
      sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_load64 hLdNums; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdNums; sym => fsteps_nogrp; ftactic =>
          (try dsimp only); rw [hI1104, hI1137, vkAlg_bv64_idx32_0]
          apply vk_wp_copy_snoc0 hCopy (arrPtr := numsPtr + BitVec.ofNat 64 (32 * 1104))
            (cap := 33) (by decide) (fperm% hSp66H.val) (fun mG hmG => by
              rw [vkAlg_bv64_mul32]
              exact (vkAlgNumArrayAt_to_ro (by omega)
                (fperm% hmG : (VkAlgNumArrayAt yPtr ysF ⋆ _) mG)).2 degBv.toNat hDegLt)
          intro mH0 hmH0; have hmH0H : VkAlgHide _ := ⟨hmH0⟩; clear hmH0
          sym => fsteps_nogrp; ftactic =>
          floop_inv
            (inv := fun (k, plen, ()) mlH => k.toNat + plen.toNat = degBv.toNat + 1 ∧
              1 ≤ plen.toNat ∧ ∃ (stH : VkAlgArenaState) (accCs : List VkAlgNumModel),
                stH.Wf ∧ stF.Extends stH ∧ accCs.length = plen.toNat ∧
                (∀ x ∈ accCs, VkAlgNumInArena stH x) ∧ (∀ x ∈ ysF, VkAlgNumInArena stH x) ∧
                VkAlgHide (vkAlgPoly1Eq
                  (vkAlgNewtonHorner cFn x0Bv.toNat k.toNat (accCs.map (vkAlgNumVal stH.limbs)))
                  (vkAlgNewtonHorner cFn x0Bv.toNat degBv.toNat [cFn degBv.toNat])) ∧
                VkNewtonHorner arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr outCap stH
                  (VkAlgNumSlot (tmpPtr + 384#64)) ysF accCs
                  (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1137)) (4 * 33)) mR mlH)
            (μ := fun (k, _, ()) => k.toNat)
          · fjump
            refine ⟨by rw [show (1 : BitVec 64).toNat = 1 from rfl], by decide,
              stF, [{ ysF[degBv.toNat]'hDegLt with pad := 0 }], hWfF,
              vkAlgArenaExtends_refl stF, rfl, fun _ hx => by
                simp only [List.mem_singleton] at hx; subst hx
                exact vkAlgNumInArena_zeroPad (hYInF _ (List.getElem_mem hDegLt)),
              hYInF, ⟨?_⟩, fperm% hmH0H.val⟩
            simp only [List.map_cons, List.map_nil, vkAlgNumVal_zeroPad]
            have hD : vkAlgNumVal stF.limbs (ysF[degBv.toNat]'hDegLt) = cFn degBv.toNat := by
              dsimp only [cFn]
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hDegLt, Option.getD_some]
            rw [hD]; exact vkAlgPoly1Eq_refl _
          rename_i mlH ihH hKP hPlenGe stH accCs hWfH hExtFH hAccLen hAccIn hYsInH hHornerH hmH
          have hExtH := vkAlgArenaExtends_trans hExtF hExtFH
          have hmHH : VkAlgHide _ := ⟨hmH⟩; clear hmH
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hKPos : 0 < k.toNat := by have : (0 : BitVec 64).toNat = 0 := rfl; omega
              have hKm1 : (k - 1).toNat = k.toNat - 1 := vkAlg_bv64_sub1_toNat hKPos
              have hPlenLe : plen.toNat ≤ 32 := by omega
              have hPlen1 : (plen + 1).toNat = plen.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
              have hNodeAdd : (x0Bv + (k - 1)).toNat = x0Bv.toNat + (k.toNat - 1) := by
                rw [BitVec.toNat_add, hKm1, Nat.mod_eq_of_lt (by omega)]
              obtain ⟨_, hmArH⟩ := vkAlgArenaLimbsAt_open
                (fperm% [VkAlgArenaPrefixAt] hmHH.val :
                  (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stH ⋆ _) mlH)
              obtain ⟨hLdLPH, hLdLenH, hLdCapH, _⟩ :=
                vkAlg_arena_hdr_loads (fperm% hmArH : (array64 arenaPtr _ ⋆ _) mlH)
              clear hmArH
              apply vkAlg_wp_load64 hLdLenH; sym => fsteps_nogrp; ftactic =>
              apply vkAlg_wp_load64 hLdCapH; sym =>
                fsteps_nogrp
                · ftactic =>
                  have hNilNxt := vk_bivres_words_to_nil_arr (cap := 33) (fperm% hmHH.val :
                    (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1137)) (4 * 33) ⋆ _) mlH)
                  exact hQ 5#64 stH mlH vkAlg_statusOk_5 hWfH hExtH (fun h => absurd h (by decide))
                    (fun _ => vk_bivres_newton_err_horner hRm hYLenF (by omega) (by decide)
                      (fperm% hNilNxt))
                ftactic =>
                have hFitH := vkAlg_bv64_fit_of_not_ult hWfH (need := 1) (by decide) (by assumption)
                apply wp_join_group (ts := []) (P := fun () mlN =>
                  ∃ (stN : VkAlgArenaState) (t12 : VkAlgNumModel),
                    stN.Wf ∧ stH.Extends stN ∧ VkAlgNumInArena stN t12 ∧
                    vkAlgNumVal stN.limbs t12 = ((x0Bv.toNat + (k.toNat - 1) : Nat) : Int) ∧
                    VkNewtonHorner arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr outCap stN
                      (VkAlgNumAt (tmpPtr + 384#64) t12) ysF accCs
                      (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1137)) (4 * 33)) mR mlN)
                · rintro _Jn ⟨⟩ mlN ⟨stN, t12, hWfN, hExtN, hT12In, hT12Val, hmN⟩
                  obtain ⟨hAccInN, _⟩ := vkAlgListNumInArena_extends hWfH hWfN hExtN hAccIn
                  obtain ⟨hYsInN, _⟩ := vkAlgListNumInArena_extends hWfH hWfN hExtN hYsInH
                  have hmNH : VkAlgHide _ := ⟨hmN⟩; clear hmN; sym => fsteps_nogrp; ftactic =>
                  (try dsimp only)
                  apply vk_bivres_newton_zero_nxt_wp hWfN hPlenLe (fperm% hmNH.val)
                  intro nxtZ mlZ hZFull hZIn hZVal hmZ; have hmZH : VkAlgHide _ := ⟨hmZ⟩; clear hmZ
                  floop_inv
                    (inv := fun (i, ()) mlS => i.toNat ≤ plen.toNat ∧
                      ∃ nxtS : List VkAlgNumModel, nxtS.length = plen.toNat + 1 ∧
                        (∀ x ∈ nxtS, VkAlgNumInArena stN x) ∧
                        VkAlgHide (∀ r, r < plen.toNat + 1 →
                          vkAlgNumVal stN.limbs (nxtS.getD r default) =
                            if 0 < r ∧ r ≤ i.toNat then
                              vkAlgNumVal stN.limbs (accCs.getD (r - 1) default) else 0) ∧
                        VkNewtonHorner arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr outCap
                          stN (VkAlgNumAt (tmpPtr + 384#64) t12) ysF accCs (VkNewtonArrTail
                            (numsPtr + BitVec.ofNat 64 (32 * 1137)) nxtS 33) mR mlS)
                    (μ := fun (i, ()) => plen.toNat - i.toNat)
                  · fjump
                    exact ⟨Nat.zero_le _, nxtZ, hZFull, hZIn,
                      ⟨fun r hr => by
                        rw [ite_eq_right_of_eq_false _ _ (eq_false (by
                          have : (0 : BitVec 64).toNat = 0 := rfl; omega))]
                        exact hZVal r hr⟩, fperm% hmZH.val⟩
                  rename_i mlS ihS hSLe nxtS hSLen hSIn hSVal hmS
                  have hmSH : VkAlgHide _ := ⟨hmS⟩; clear hmS
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                      have hSLt : i.toNat < plen.toNat := by omega
                      have hI1 : (i + 1).toNat = i.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
                      have hNxtI : i.toNat + 1 < nxtS.length := by omega
                      have hAccI : i.toNat < accCs.length := by omega
                      (try dsimp only); rw [vkAlg_bv64_mul32 (i := i + 1), hI1]
                      apply vk_wp_copy_into_arr hCopy hNxtI (fperm% hmSH.val) (fun mG hmG => by
                        rw [vkAlg_bv64_mul32]
                        exact (vkAlgNumArrayAt_to_ro (by omega)
                          (fperm% hmG : (VkAlgNumArrayAt _ accCs ⋆ _) mG)).2 i.toNat hAccI)
                      intro mS1 hmS1
                      sym =>
                        fsteps_nogrp
                        · ftactic => rw [hI1]; omega
                        · ftactic =>
                          refine ⟨by rw [hI1]; omega,
                            nxtS.set (i.toNat + 1) { accCs[i.toNat]'hAccI with pad := 0 },
                            by simp [hSLen],
                            vk_bivres_list_set_in_arena hSIn
                              (vkAlgNumInArena_zeroPad (hAccInN _ (List.getElem_mem hAccI))),
                            ⟨fun r hr => ?_⟩,
                            by simp only [List.length_set]; exact fperm% hmS1⟩
                          rw [vk_br_getD_set _ _ _ _ _ hNxtI, hI1]
                          by_cases hre : r = i.toNat + 1
                          · subst hre
                            simp only [↓reduceIte, vkAlgNumVal_zeroPad, Nat.zero_lt_succ,
                              Nat.le_refl, and_self, Nat.add_sub_cancel,
                              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hAccI,
                              Option.getD_some]
                          · simp only [hre, ↓reduceIte, hSVal.val r hr]
                            by_cases hlt : 0 < r ∧ r ≤ i.toNat
                            · simp [hlt.1, hlt.2, show r ≤ i.toNat + 1 by omega]
                            · simp [hlt, show ¬ (0 < r ∧ r ≤ i.toNat + 1) by omega]
                    ftactic =>
                    have hIEqP : i.toNat = plen.toNat := by omega
                    have hLdT12L : loadVal mlS i64 (tmpPtr + 384#64 + 8#64) =
                        some (BitVec.ofNat 64 t12.len) :=
                      (vkAlgNumAt_to_ro
                        (fperm% hmSH.val : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) mlS)).2.2.2.2.2.1
                    apply wp_join_group (ts := [i64]) (P := fun _ mlM =>
                      ∃ (stM : VkAlgArenaState) (nxtM : List VkAlgNumModel),
                        stM.Wf ∧ stN.Extends stM ∧ nxtM.length = plen.toNat + 1 ∧
                        (∀ x ∈ nxtM, VkAlgNumInArena stM x) ∧
                        VkAlgHide (∀ r, r < plen.toNat + 1 →
                          vkAlgNumVal stM.limbs (nxtM.getD r default) =
                            (if r = 0 then (0 : Int)
                             else vkAlgNumVal stN.limbs (accCs.getD (r - 1) default)) -
                            (if r < plen.toNat then
                              vkAlgNumVal stN.limbs (accCs.getD r default) *
                                ((x0Bv.toNat + (k.toNat - 1) : Nat) : Int)
                             else 0)) ∧
                        VkNewtonHorner arenaPtr limbsPtr tmpPtr yPtr outPtr outCPtr numsPtr outCap
                          stM (VkAlgNumSlot (tmpPtr + 384#64)) ysF accCs
                          (VkNewtonArrTail (numsPtr + BitVec.ofNat 64 (32 * 1137)) nxtM 33) mR
                          mlM)
                    · rintro _Jm ⟨_iM, ⟨⟩⟩ mlM ⟨stM, nxtM, hWfM, hExtM, hMLen, hMIn, hMVal, hmM⟩
                      have hExtHM := vkAlgArenaExtends_trans hExtN hExtM
                      have hExt0M := vkAlgArenaExtends_trans hExtH hExtHM
                      obtain ⟨hYsInM, _⟩ := vkAlgListNumInArena_extends hWfN hWfM hExtM hYsInN
                      have hNxt0Lt : 0 < nxtM.length := by omega
                      have hKm1Lt : k.toNat - 1 < ysF.length := by omega
                      sym => fsteps_nogrp; ftactic =>
                      (try dsimp only); rw [vkAlg_bv64_idx32_0, hI14]
                      apply vk_bivres_call_add_chk hAdd (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
                        (outPtr := tmpPtr + 448#64) (hMIn _ (List.getElem_mem hNxt0Lt))
                        (hYsInM _ (List.getElem_mem hKm1Lt)) (fperm% [VkAlgArenaPrefixAt] hmM)
                        (fun mG hmG => ⟨by
                          simpa using (vkAlgNumArrayAt_to_ro (by omega)
                            (fperm% hmG : (VkAlgNumArrayAt _ nxtM ⋆ _) mG)).2 0 hNxt0Lt, by
                          rw [vkAlg_bv64_mul32, hKm1]
                          exact (vkAlgNumArrayAt_to_ro (by omega)
                            (fperm% hmG : (VkAlgNumArrayAt yPtr ysF ⋆ _) mG)).2
                            (k.toNat - 1) hKm1Lt⟩)
                        (fun stA mA hWfA hExtA hmA => hQ 5#64 stA mA vkAlg_statusOk_5 hWfA
                          (vkAlgArenaExtends_trans hExt0M hExtA) (fun h => absurd h (by decide))
                          (fun _ => vk_bivres_newton_err_horner hRm hYLenF (by omega) (by omega)
                            (fperm% [VkAlgArenaPrefixAt] hmA)))
                      intro stA sA mA hWfA hExtA hInSA hValSA hmA
                      sym => fsteps_nogrp; ftactic =>
                      (try dsimp only); rw [vkAlg_bv64_idx32_0, hI14]
                      conv => arg 4; arg 2; arg 1; arg 1
                              rw [show numsPtr + BitVec.ofNat 64 (32 * 1137) =
                                numsPtr + BitVec.ofNat 64 (32 * 1137) + BitVec.ofNat 64 (32 * 0) by
                                  rw [show 32 * 0 = 0 by rfl, BitVec.add_zero]]
                      apply vk_wp_copy_into_arr hCopy hNxt0Lt
                        (fperm% [VkAlgArenaPrefixAt] hmA : (VkAlgNumArrayAt _ nxtM ⋆ _) mA)
                        (fun mG hmG => vkAlgNumAt_to_ro
                          (fperm% hmG : (VkAlgNumAt (tmpPtr + 448#64) sA ⋆ _) mG))
                      intro mA2 hmA2
                      have s14 := vkAlgNumAt_to_slot_sep
                        (fperm% hmA2 : (VkAlgNumAt (tmpPtr + 448#64) sA ⋆ _) mA2)
                      have hAccW := vk_bivres_arr_tail_to_words
                        (p := numsPtr + BitVec.ofNat 64 (32 * 1104)) (xs := accCs) (cap := 33)
                        (by omega) (fperm% s14)
                      let nxtA := nxtM.set 0 { sA with pad := 0 }
                      obtain ⟨hMInA, _⟩ := vkAlgListNumInArena_extends hWfM hWfA hExtA hMIn
                      obtain ⟨hYsInA, _⟩ := vkAlgListNumInArena_extends hWfM hWfA hExtA hYsInM
                      have hNxtAIn := vk_bivres_list_set_in_arena (i := 0) hMInA
                        (vkAlgNumInArena_zeroPad hInSA)
                      have hAccWH : VkAlgHide _ := ⟨hAccW⟩; clear s14 hAccW
                      sym => fsteps_nogrp; ftactic =>
                      (try dsimp only)
                      apply vk_bivres_copy_arr_loop_wp hCopy (dstCap := 33)
                        (by rw [hPlen1]; omega)
                        (by rw [hPlen1, List.length_set, hMLen]; exact Nat.le_refl _)
                        (by rw [List.length_set, hMLen]; omega) hNxtAIn (fperm% hAccWH.val)
                      intro accC mlC hCLen hCIn hCMap hmC
                      have hNxtW := vk_bivres_arr_tail_to_words
                        (p := numsPtr + BitVec.ofNat 64 (32 * 1137)) (xs := nxtA) (cap := 33)
                        (by rw [List.length_set, hMLen]; omega)
                        (by rw [show nxtA.length = nxtM.length by simp [nxtA]]
                            exact fperm% hmC)
                      sym =>
                        fsteps_nogrp
                        · ftactic => rw [hKm1]; omega
                        · ftactic =>
                          have hExtFA := vkAlgArenaExtends_trans hExtFH
                            (vkAlgArenaExtends_trans hExtHM hExtA)
                          have hHNext := vk_br_newton_step_proof hWfF hWfH hWfN hWfM hWfA hExtFH
                            hExtN hExtM hExtA hKPos hAccLen hMLen hNxt0Lt hKm1Lt hAccIn hYInF hMIn
                            (fun _ => rfl) hValSA (hPlen1 ▸ hCMap) hMVal.val hHornerH.val
                          exact ⟨by rw [hKm1, hPlen1]; omega, by rw [hPlen1]; omega, stA, accC,
                            hWfA, hExtFA, hCLen, hCIn, hYsInA, ⟨by rw [hKm1]; exact hHNext⟩,
                            by unfold VkAlgArenaPrefixAt; exact fperm% hNxtW⟩
                    intro Jm hJm
                    sym => fsteps_nogrp; ftactic =>
                    (try dsimp only); rw [hI12]; apply vkAlg_wp_load64 hLdT12L; sym =>
                      fsteps_nogrp
                      · ftactic =>
                        (try dsimp only)
                        apply vk_bivres_newton_mulsub_loop_wp hCopy hMul hAdd (jExit := Jm)
                          hWfN hPlenLe hAccLen hSLen hAccInN hSIn hT12In (fperm% hmSH.val)
                          (fun stE nxtE mE hWfE hExtE hELen hmE => hQ 5#64 stE mE vkAlg_statusOk_5
                            hWfE (vkAlgArenaExtends_trans hExtH
                              (vkAlgArenaExtends_trans hExtN hExtE))
                            (fun h => absurd h (by decide))
                            (fun _ => vk_bivres_newton_err_horner hRm hYLenF (by omega) (by omega)
                              (fperm% hmE)))
                        intro iE stB nxtB mlB hWfB hExtB hBLen hBIn hBVal hmB
                        apply hJm
                        refine ⟨stB, nxtB, hWfB, hExtB, hBLen, hBIn, ⟨fun r hr => ?_⟩, fperm% hmB⟩
                        rw [hBVal r hr, hSVal.val r hr, hIEqP, hT12Val]
                        by_cases hr0 : r = 0
                        · subst hr0; simp
                        · simp [hr0, show 0 < r by omega, show r ≤ plen.toNat by omega]
                      · ftactic =>
                        have hT12Len0 : t12.len = 0 := by
                          have hLenLt : t12.len < 2 ^ 64 := by
                            have := hT12In.1; have := hWfN.1; have := hWfN.2.1
                            have : vkAlgMaxCount = 0x0FFFFFFF := rfl; omega
                          have hc0 : ¬ (0 : BitVec 64).toNat < t12.len % 2 ^ 64 := by assumption
                          rw [Nat.mod_eq_of_lt hLenLt,
                            show (0 : BitVec 64).toNat = 0 from rfl] at hc0
                          omega
                        have hT12Z : vkAlgNumVal stN.limbs t12 = 0 :=
                          (vkAlgNumVal_eq_zero_iff hT12In.2).mpr hT12Len0
                        have s12 := vkAlgNumAt_to_slot_sep
                          (fperm% hmSH.val : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) mlS)
                        refine ⟨stN, nxtS, hWfN, vkAlgArenaExtends_refl stN, hSLen, hSIn,
                          ⟨fun r hr => ?_⟩, fperm% s12⟩
                        rw [hSVal.val r hr, hIEqP, ← hT12Val, hT12Z]
                        by_cases hr0 : r = 0
                        · subst hr0; simp
                        · simp [hr0, show 0 < r by omega, show r ≤ plen.toNat by omega]
                intro Jn hJn
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    have hNode0 : x0Bv.toNat + (k.toNat - 1) = 0 := by
                      have h0 : x0Bv + (k - 1) = 0 := by assumption
                      rw [← hNodeAdd, h0]; rfl
                    obtain ⟨ot0, ot1, ot2, ot3, hmT0⟩ := vk_bivres_store_zero_slot (off := stH.len)
                      (by have := hWfH.1; have := hWfH.2.1; omega)
                      (fperm% hmHH.val : (VkAlgNumSlot (tmpPtr + 384#64) ⋆ _) _)
                    have hmT0H : VkAlgHide _ := ⟨hmT0⟩; clear hmT0
                    (try dsimp only); rw [hI12]; apply vkAlg_wp_store64 ot0
                    sym => fsteps_nogrp; ftactic =>
                    (try dsimp only); rw [hI12]; apply vkAlg_wp_store64_imm ot1
                    sym => fsteps_nogrp; ftactic =>
                    (try dsimp only); rw [hI12]; apply vkAlg_wp_store64_imm ot2
                    sym => fsteps_nogrp; ftactic =>
                    (try dsimp only); rw [hI12]; apply vkAlg_wp_store64_imm ot3
                    apply hJn
                    exact ⟨stH, ⟨stH.len, 0, 0, 0⟩, hWfH, vkAlgArenaExtends_refl stH,
                      vk_bivres_zero_in_arena hWfH (Nat.le_refl _),
                      by rw [hNode0]; rfl, fperm% hmT0H.val⟩
                  · ftactic =>
                    have hNodePos : 0 < x0Bv.toNat + (k.toNat - 1) := by
                      apply Nat.pos_of_ne_zero; intro h0
                      exact (by assumption : x0Bv + (k - 1) ≠ 0)
                        (BitVec.eq_of_toNat_eq (by rw [hNodeAdd]; exact h0))
                    obtain ⟨hWfN, hExtN, hInN, hValN, hAddN, okLN, okLenN, ot0, ot1, ot2, ot3,
                      hmTN⟩ := vk_bivres_store_u1_slot hWfH hFitH
                        (v := x0Bv.toNat + (k.toNat - 1)) hNodePos (by omega)
                        (fperm% [VkAlgArenaPrefixAt] hmHH.val :
                          (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stH ⋆
                           VkAlgNumSlot (tmpPtr + 384#64) ⋆ _) mlH)
                    have hNodeEq : x0Bv + (k - 1) =
                        BitVec.ofNat 64 (x0Bv.toNat + (k.toNat - 1)) :=
                      BitVec.eq_of_toNat_eq (by rw [hNodeAdd, vkAlg_bv64_ofNat_toNat (by omega)])
                    have hmTNH : VkAlgHide _ := ⟨hmTN⟩; clear hmTN
                    apply vkAlg_wp_load64 hLdLPH; sym => fsteps_nogrp; ftactic =>
                    rw [hNodeEq]; apply vkAlg_wp_store64 okLN; sym => fsteps_nogrp; ftactic =>
                    rw [hAddN]; apply vkAlg_wp_store64 okLenN; sym => fsteps_nogrp; ftactic =>
                    (try dsimp only); rw [hI12]; apply vkAlg_wp_store64 ot0
                    sym => fsteps_nogrp; ftactic =>
                    (try dsimp only); rw [hI12]; apply vkAlg_wp_store64_imm ot1
                    sym => fsteps_nogrp; ftactic =>
                    (try dsimp only); rw [hI12]; apply vkAlg_wp_store64_imm ot2
                    sym => fsteps_nogrp; ftactic =>
                    (try dsimp only); rw [hI12]; apply vkAlg_wp_store64_imm ot3
                    apply hJn
                    exact ⟨_, ⟨stH.len, 1, 0, 0⟩, hWfN, hExtN, hInN, hValN,
                      by unfold VkAlgArenaPrefixAt; exact fperm% hmTNH.val⟩
            ftactic =>
            have hK0 : k.toNat = 0 := by have : (0 : BitVec 64).toNat = 0 := rfl; omega
            (try dsimp only)
            exact vk_bivres_newton_trim_copy_wp hCopy hRm hYLenF hOutCapLe (by omega) hAccLen hAccIn
              hmHH.val (fun outCs m' hOutLe hOutEq hm' => hQ 1#64 stH m' vkAlg_statusOk_1 hWfH hExtH
                (fun _ => ⟨outCs, by omega, fun m hm => by
                  have hH0 := hHornerH.val; rw [hK0] at hH0; simp only [vkAlgNewtonHorner] at hH0
                  rw [vk_br_evalInt_of_poly1Eq (vkAlgPoly1Eq_trans hOutEq hH0)]
                  exact vkAlg_newton_horner_eval cFn x0Bv.toNat degBv.toNat m hm
                    (fun r => vkAlgNumVal st.limbs (ys.getD r default)) hCDiv, hm'⟩)
                (fun h => absurd rfl h))


#assert_std3 brep_vkalg_mat_det_bareiss_wp
#assert_std3 brep_vkalg_newton_interp_wp

end LeanQbe.T.Examples.BRep.Proofs
