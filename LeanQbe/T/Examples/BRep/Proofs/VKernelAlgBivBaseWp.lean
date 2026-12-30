/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAlg
public import LeanQbe.T.Examples.BRep.Spec.VKernelAlg
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgWpBase
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBufHelpers
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBivBaseHelpers
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgPolyMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBivMath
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
# Layer 3 Bivariate Polynomial Base Operation WPs (`BRep/Proofs/VKernelAlgBivBaseWp.lean`)

FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`) complete WP proofs:
1. `brep_vkalg_poly2_lc_v_wp` (fn 17: leading `v`-coefficient `lc_v(F)(u)`)
2. `brep_vkalg_poly2_deriv_uv_wp` (fn 18: partial derivatives `∂F/∂u` and `∂F/∂v`)
3. `brep_vkalg_poly2_eval_u_rat_wp` (fn 19: homogeneous fiber specialization `q^{deg_u} F(p/q, v)`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelAlg
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

public theorem brep_vkalg_poly2_lc_v_wp (Γ : Env)
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec) :
    ∀ xs m Q X, brepVkAlgPoly2LcVSpec xs m Q X →
      Func.wp Γ brep_vkalg_poly2_lc_v.body xs m Q X := by
  dsimp [brep_vkalg_poly2_lc_v]
  rintro ⟨fPtr, outPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp brep_vkalg_poly2_lc_v_body
  rcases hSpec with ⟨hNull, hQ3⟩ | ⟨hFP, hOP, outCPtr, st, lenU, lenV, strideU, outCap,
      grid, R, hGridIn, hm0, hRoR, hQ⟩
  · sym => fsteps_nogrp <;> (ftactic => exact hQ3)
  · obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp hm0
    have hmEq0 : (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ Eq mR) m :=
      sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩
    have hFRoR := hRoR mR hRm
    have hFRo := vkAlgPoly2RoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hFRoR
    rcases hFRo with ⟨cPtr, hLuLeSu, hSuLeBiv, hLvLeBiv, hGLen, hLdFC, hLdLu, hLdLv, hLdSu, _⟩
    obtain ⟨mB, mRestB, huB, hdjB, ⟨hOutCapLe, oldOutLen, outPad, hOutSep⟩, hRestB⟩ :=
      sep_iff.mp hmEq0
    have hmOpen0 : (array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
        VkAlgWordSlots outCPtr (4 * outCap) ⋆ Eq mR) m :=
      fperm% (sep_iff.mpr ⟨mB, mRestB, huB, hdjB, hOutSep, hRestB⟩)
    have hMaxB : vkAlgMaxBivLen = 13 := rfl
    have hMaxP : vkAlgMaxPoly1Len = 33 := rfl
    have hLu64 := vkAlg_bv64_ofNat_toNat (n := lenU) (by omega)
    have hLv64 := vkAlg_bv64_ofNat_toNat (n := lenV) (by omega)
    have hSu64 := vkAlg_bv64_ofNat_toNat (n := strideU) (by omega)
    have hOCap64 := vkAlg_bv64_ofNat_toNat (n := outCap) (by omega)
    have hLdOCap : loadVal m i64 (outPtr + 16#64) = some (BitVec.ofNat 64 outCap) := by
      simpa using loadVal_array64 (i := 2) (by simp) (fperm% hmOpen0 : (array64 outPtr _ ⋆ _) m)
    have hRet5 : Q (5#64, ()) m :=
      hQ 5#64 m vkAlg_statusOk_5 (fun h => absurd h (by decide)) (fun _ => hm0)
    have hmOpenHide : VkAlgHide _ := ⟨hmOpen0⟩
    clear hm0 hmEq0 hmOpen0
    sym =>
      fsteps_nogrp; ftactic =>
      apply vkAlg_wp_load64 hLdLu; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_load64 hLdLv; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_load64 hLdLu; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_load64 hLdSu; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_load64 hLdSu; sym => fsteps_nogrp; ftactic =>
      apply wp_join_group (ts := []) (P := fun () mF => mF = m ∧ (lenV = 0 ∨ lenU = 0))
      · rintro _Jz ⟨⟩ mF ⟨rfl, hZero⟩
        sym => fsteps_nogrp; ftactic =>
        obtain ⟨okL0, hmPack⟩ := vk_poly1_nil_pack (st := st) hOutCapLe hmOpenHide.val
        apply vkAlg_wp_store64_imm okL0
        exact hQ 1#64 _ vkAlg_statusOk_1
          (fun _ => ⟨[], (vk_bb_lc_v_zero _ _ _ _ _ hZero).symm,
            vkAlg_sep_eq_to_pred hRm hmPack⟩) (fun h => absurd rfl h)
      intro Jz hJz
      sym =>
        fsteps_nogrp; ftactic =>
        apply vkAlg_wp_load64 hLdLv; sym =>
          fsteps_nogrp
          · ftactic => exact ⟨rfl, Or.inl (vkAlg_bv64_eq0_nat (by omega) (by assumption))⟩
          · ftactic =>
            apply vkAlg_wp_load64 hLdLu; sym =>
              fsteps_nogrp
              · ftactic => exact ⟨rfl, Or.inr (vkAlg_bv64_eq0_nat (by omega) (by assumption))⟩
              · ftactic =>
                have hLvPos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 lenV ≠ 0)
                have hLuPos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 lenU ≠ 0)
                apply vkAlg_wp_load64 hLdLu; sym => fsteps_nogrp; ftactic =>
                apply vkAlg_wp_load64 hLdOCap; sym =>
                  fsteps_nogrp
                  · ftactic => exact hRet5
                  · ftactic =>
                    have hLuLeOCap : lenU ≤ outCap := by omega
                    apply vkAlg_wp_load64 hLdLv; sym => fsteps_nogrp; ftactic =>
                    apply vkAlg_wp_load64 hLdSu; sym => fsteps_nogrp; ftactic =>
                    have hRowLe : (lenV - 1) * strideU ≤ 169 := by
                      have h1 := Nat.mul_le_mul (by omega : lenV - 1 ≤ 13)
                        (by omega : strideU ≤ 13)
                      omega
                    have hRowNat : ((BitVec.ofNat 64 lenV - 1) *
                        BitVec.ofNat 64 strideU).toNat = (lenV - 1) * strideU := by
                      have hSub : (BitVec.ofNat 64 lenV - 1#64).toNat = lenV - 1 := by
                        rw [vkAlg_bv64_sub1_toNat (by omega), hLv64]
                      rw [vk_bv64_mul_toNat (by
                        change (BitVec.ofNat 64 lenV - 1#64).toNat * _ < _
                        rw [hSub, hSu64]; omega),
                        show (BitVec.ofNat 64 lenV - 1).toNat = lenV - 1 from hSub, hSu64]
                    floop_inv
                      (inv := fun (i, ()) ml =>
                        i.toNat ≤ lenU ∧
                        ∃ done : List VkAlgNumModel,
                          done.length = i.toNat ∧ (∀ n ∈ done, VkAlgNumInArena st n) ∧
                          VkAlgHide (done.map (vkAlgNumVal st.limbs) =
                            (List.range i.toNat).map fun k =>
                              vkAlgNumVal st.limbs (grid.getD ((lenV - 1) * strideU + k) default)) ∧
                          (array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
                           VkAlgNumArrayAt outCPtr done ⋆
                           VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * done.length))
                             (4 * (outCap - done.length)) ⋆ Eq mR) ml)
                      (μ := fun (i, ()) => lenU - i.toNat)
                    · fjump
                      refine ⟨Nat.zero_le _, [], rfl, fun _ h => by simp at h, ⟨rfl⟩, ?_⟩
                      simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero,
                        vkAlgNumArrayAt_nil, BitVec.add_zero]
                      exact fperm% hmOpenHide.val
                    · rename_i ml ih hILe done hDoneLen hDoneIn hDoneMap hmL
                      have hFRoL := vkAlgPoly2RoAt_lift (fperm% hmL : (_ ⋆ Eq mR) ml) hFRoR
                      rcases hFRoL with ⟨cPtrL, _, _, _, _, hLdFCL, hLdLuL, _, _, _⟩
                      have hLdOCL : loadVal ml i64 outPtr = some outCPtr := by
                        simpa using loadVal_array64 (i := 0) (by simp)
                          (fperm% hmL : (array64 outPtr _ ⋆ _) ml)
                      have hmLHide : VkAlgHide _ := ⟨hmL⟩; clear hmL
                      apply vkAlg_wp_load64 hLdLuL; sym =>
                        fsteps_nogrp
                        · ftactic =>
                          have hILt : i.toNat < lenU := by omega
                          have hIdxLt : (lenV - 1) * strideU + i.toNat < grid.length := by
                            have h1 : (lenV - 1) * strideU + strideU = lenV * strideU := by
                              rw [← Nat.succ_mul, show (lenV - 1).succ = lenV by omega]
                            omega
                          have hSumNat : (((BitVec.ofNat 64 lenV - 1) *
                              BitVec.ofNat 64 strideU) + i).toNat =
                              (lenV - 1) * strideU + i.toNat := by
                            rw [vk_bv64_add_toNat (by rw [hRowNat]; omega), hRowNat]
                          have hI1Nat : (i + 1).toNat = i.toNat + 1 := by
                            change (i + 1#64).toNat = _; exact vkAlg_bv64_add1_toNat (by omega)
                          apply vkAlg_wp_load64 hLdOCL; sym => fsteps_nogrp; ftactic =>
                          apply vkAlg_wp_load64 hLdFCL; sym => fsteps_nogrp; ftactic =>
                          have hSp := vkAlgWordSlots_split_sep
                            (n := 4 * (outCap - done.length)) 4 (by omega)
                            (fperm% hmLHide.val :
                              (VkAlgWordSlots _ (4 * (outCap - done.length)) ⋆ _) ml)
                          rw [vkAlg_bv64_add_ofNat,
                            show 32 * done.length + 8 * 4 = 32 * (done.length + 1) by omega,
                            show 4 * (outCap - done.length) - 4 =
                              4 * (outCap - (done.length + 1)) by omega,
                            show VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * done.length)) 4 =
                              VkAlgNumSlot (outCPtr + BitVec.ofNat 64 (32 * done.length))
                              from rfl] at hSp
                          let el := grid[(lenV - 1) * strideU + i.toNat]'hIdxLt
                          (try dsimp only); rw [vkAlg_bv64_mul32, ← hDoneLen]
                          apply wp_call_of_spec; apply hCopy
                          dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
                          refine ⟨el, _, fperm% hSp, fun mF hmF => by
                            rw [vkAlg_bv64_mul32, hSumNat]
                            exact vk_poly2Ro_elem_at hIdxLt hFRoR
                              (fperm% hmLHide.val) hLdFCL (fperm% hmF), ?_⟩
                          intro m1 hm1
                          sym =>
                            fsteps_nogrp
                            · ftactic => rw [hI1Nat]; omega
                            · ftactic =>
                              have hSnoc := vkAlgNumArrayAt_snoc (xs := done)
                                (x := { el with pad := 0 })
                                (fperm% hm1 : (VkAlgNumArrayAt outCPtr done ⋆
                                  VkAlgNumAt (outCPtr + BitVec.ofNat 64 (32 * done.length))
                                    { el with pad := 0 } ⋆ _) m1)
                              refine ⟨by rw [hI1Nat]; omega,
                                done ++ [{ el with pad := 0 }],
                                by rw [hI1Nat]; simp [hDoneLen], fun n hn => ?_, ⟨by
                                  rw [hI1Nat, List.map_append, List.map_singleton,
                                    List.range_succ, List.map_append, List.map_singleton,
                                    hDoneMap.val, vkAlgNumVal_zeroPad, List.getD_eq_getElem?_getD,
                                    List.getElem?_eq_getElem hIdxLt, Option.getD_some]⟩,
                                by rw [List.length_append, List.length_singleton]
                                   exact fperm% hSnoc⟩
                              simp only [List.mem_append, List.mem_singleton] at hn
                              rcases hn with hn | rfl
                              · exact hDoneIn n hn
                              · exact vkAlgNumInArena_zeroPad
                                  (hGridIn (lenV - 1) i.toNat (by omega) hILt hIdxLt)
                        · ftactic =>
                          have hDoneFull : done.length = lenU := by omega
                          have hMapFull : done.map (vkAlgNumVal st.limbs) =
                              (List.range lenU).map fun k =>
                                vkAlgNumVal st.limbs
                                  (grid.getD ((lenV - 1) * strideU + k) default) := by
                            have hiEq : i.toNat = lenU := by omega
                            rw [← hiEq]; exact hDoneMap.val
                          apply vkAlg_wp_load64 hLdLuL
                          apply vk_bb_trim_loop_wp (n0 := lenU) (by omega) hDoneFull hLdOCL
                            (fperm% hmLHide.val : (VkAlgNumArrayAt outCPtr done ⋆ _) ml)
                          intro l hLLe hTop hTail
                          sym => fsteps_nogrp; ftactic =>
                          obtain ⟨okLen, hmLen⟩ := store_array64 (BitVec.ofNat 64 l) (i := 1)
                            (by simp) (fperm% hmLHide.val : (array64 outPtr _ ⋆ _) ml)
                          simp only [List.set_cons_succ, List.set_cons_zero] at hmLen
                          apply vkAlg_wp_store64 okLen
                          have hPack := vkAlgPoly1BufSlot_pack (st := st) (xs := done) (dlen := l)
                            hOutCapLe hLLe (by omega)
                            (fun n hn => hDoneIn n (List.mem_of_mem_take hn))
                            (fun hp => by simpa [List.getElem_take] using hTop hp) (fperm% hmLen)
                          have hValEq : (done.take l).map (vkAlgNumVal st.limbs) =
                              vkAlgPoly2LcV (vkAlgGridToPoly2 st.limbs lenU lenV strideU grid) := by
                            rw [vkAlgPoly2LcV, vk_bb_grid_getLastD _ _ _ _ _ hLvPos, ← hMapFull]
                            exact vk_bb_norm_take_of_len hLLe hDoneIn hTop hTail
                          exact hQ 1#64 _ vkAlg_statusOk_1
                            (fun _ => ⟨done.take l, hValEq, fperm% (vkAlg_sep_eq_to_pred hRm
                              (fperm% hPack : (_ ⋆ Eq mR) _))⟩)
                            (fun h => absurd rfl h)

public theorem brep_vkalg_poly2_deriv_uv_wp (Γ : Env)
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec) :
    ∀ xs m Q X, brepVkAlgPoly2DerivUvSpec xs m Q X →
      Func.wp Γ brep_vkalg_poly2_deriv_uv.body xs m Q X := by
  rintro ⟨arenaPtr, fPtr, axisBv, outPtr, ⟨⟩⟩ m Q X hSpec
  rcases hSpec with ⟨hNull, hQ3⟩ | ⟨hAP, hFP, hOP, limbsPtr, tmpPtr, outCPtr, st, lenU, lenV,
      strideU, outSu, grid, R, hGridIn, hm0, hRoR, hQ⟩
  · dsimp [brep_vkalg_poly2_deriv_uv]; unfold Func.wp brep_vkalg_poly2_deriv_uv_body
    sym => fsteps_nogrp <;> (ftactic => exact hQ3)
  · by_cases hA0 : axisBv = 0#64
    · subst hA0; exact vk_deriv_axis0_wp Γ hMul hAP hFP hOP hGridIn hm0 hRoR hQ
    · by_cases hA1 : axisBv = 1#64
      · subst hA1; exact vk_deriv_axis1_wp Γ hMul hAP hFP hOP hGridIn hm0 hRoR hQ
      · have hAGt1 : (1 : BitVec 64).toNat < axisBv.toNat := by
          have h0 : axisBv.toNat ≠ 0 := fun h => hA0 (BitVec.eq_of_toNat_eq h)
          have h1 : axisBv.toNat ≠ 1 := fun h => hA1 (BitVec.eq_of_toNat_eq h)
          have h1v : (1 : BitVec 64).toNat = 1 := rfl; omega
        have hWf := (vkAlgArenaLimbsAt_open (fperm% (vkAlg_prefix12_open_limbs
          (fperm% hm0 : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) m)) :
          (VkAlgArenaLimbsAt _ _ _ _ ⋆ _) m)).1
        dsimp [brep_vkalg_poly2_deriv_uv]; unfold Func.wp brep_vkalg_poly2_deriv_uv_body
        sym => fsteps_nogrp; ftactic =>
        exact hQ 3#64 st m vkAlg_statusOk_3 hWf (vkAlgArenaExtends_refl st)
          (fun h => absurd h (by decide)) (fun _ => hm0)

/-! ## 4. Function 19: `brep_vkalg_poly2_eval_u_rat_wp` -/

private abbrev VkBbEvalState (arenaPtr limbsPtr tmpPtr outPtr outCPtr oldOutLen outPad : BitVec 64)
    (outCap : Nat) (st : VkAlgArenaState) (t4P t5P t6P t7P : Mem 64 → Prop)
    (done : List VkAlgNumModel) (mR : Mem 64) : Mem 64 → Prop :=
  VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgWordSlots tmpPtr 16 ⋆
  t4P ⋆ t5P ⋆ t6P ⋆ t7P ⋆ VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
  array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
  VkAlgNumArrayAt outCPtr done ⋆
  VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * done.length)) (4 * (outCap - done.length)) ⋆ Eq mR

private theorem vk_eval_u_close_err {arenaPtr limbsPtr tmpPtr outPtr outCPtr oldOutLen outPad :
    BitVec 64} {outCap : Nat} {stE : VkAlgArenaState} {done : List VkAlgNumModel}
    {R : Mem 64 → Prop} {mR mE : Mem 64} (hRm : R mR)
    (hOutCapLe : outCap ≤ vkAlgMaxPoly1Len) (hDoneLe : done.length ≤ outCap)
    (hm : VkBbEvalState arenaPtr limbsPtr tmpPtr outPtr outCPtr oldOutLen outPad outCap stE
      (VkAlgNumSlot (tmpPtr + 128#64)) (VkAlgNumSlot (tmpPtr + 160#64))
      (VkAlgNumSlot (tmpPtr + 192#64)) (VkAlgNumSlot (tmpPtr + 224#64)) done mR mE) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 12 ⋆
     VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) mE := by
  have h12 := vkAlg_prefix12_close_limbs (fperm% hm)
  have hSlot := vkAlgPoly1BufSlot_repack hOutCapLe hDoneLe
    (fperm% h12 : (array64 outPtr _ ⋆ VkAlgNumArrayAt outCPtr done ⋆ VkAlgWordSlots _ _ ⋆ _) mE)
  exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hSlot : (_ ⋆ Eq mR) mE))

private theorem vk_eval_u_err45 {arenaPtr limbsPtr tmpPtr outPtr outCPtr oldOutLen outPad :
    BitVec 64} {outCap : Nat} {stE : VkAlgArenaState} {n4 n5 : VkAlgNumModel}
    {done : List VkAlgNumModel} {R : Mem 64 → Prop} {mR mE : Mem 64} (hRm : R mR)
    (hOutCapLe : outCap ≤ vkAlgMaxPoly1Len) (hDoneLe : done.length ≤ outCap)
    (hm : VkBbEvalState arenaPtr limbsPtr tmpPtr outPtr outCPtr oldOutLen outPad outCap stE
      (VkAlgNumAt (tmpPtr + 128#64) n4) (VkAlgNumAt (tmpPtr + 160#64) n5)
      (VkAlgNumSlot (tmpPtr + 192#64)) (VkAlgNumSlot (tmpPtr + 224#64)) done mR mE) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 12 ⋆
     VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) mE := by
  have s4 := vkAlgNumAt_to_slot_sep (fperm% hm : (VkAlgNumAt (tmpPtr + 128#64) n4 ⋆ _) mE)
  have s5 := vkAlgNumAt_to_slot_sep (fperm% s4 : (VkAlgNumAt (tmpPtr + 160#64) n5 ⋆ _) mE)
  exact vk_eval_u_close_err hRm hOutCapLe hDoneLe (fperm% s5)

private theorem vk_eval_u_err456 {arenaPtr limbsPtr tmpPtr outPtr outCPtr oldOutLen outPad :
    BitVec 64} {outCap : Nat} {stE : VkAlgArenaState} {n4 n5 n6 : VkAlgNumModel}
    {done : List VkAlgNumModel} {R : Mem 64 → Prop} {mR mE : Mem 64} (hRm : R mR)
    (hOutCapLe : outCap ≤ vkAlgMaxPoly1Len) (hDoneLe : done.length ≤ outCap)
    (hm : VkBbEvalState arenaPtr limbsPtr tmpPtr outPtr outCPtr oldOutLen outPad outCap stE
      (VkAlgNumAt (tmpPtr + 128#64) n4) (VkAlgNumAt (tmpPtr + 160#64) n5)
      (VkAlgNumAt (tmpPtr + 192#64) n6) (VkAlgNumSlot (tmpPtr + 224#64)) done mR mE) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 12 ⋆
     VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) mE := by
  have s6 := vkAlgNumAt_to_slot_sep (fperm% hm : (VkAlgNumAt (tmpPtr + 192#64) n6 ⋆ _) mE)
  exact vk_eval_u_err45 hRm hOutCapLe hDoneLe (fperm% s6)

private theorem vk_eval_u_err567 {arenaPtr limbsPtr tmpPtr outPtr outCPtr oldOutLen outPad :
    BitVec 64} {outCap : Nat} {stE : VkAlgArenaState} {n5 n6 n7 : VkAlgNumModel}
    {done : List VkAlgNumModel} {R : Mem 64 → Prop} {mR mE : Mem 64} (hRm : R mR)
    (hOutCapLe : outCap ≤ vkAlgMaxPoly1Len) (hDoneLe : done.length ≤ outCap)
    (hm : VkBbEvalState arenaPtr limbsPtr tmpPtr outPtr outCPtr oldOutLen outPad outCap stE
      (VkAlgNumSlot (tmpPtr + 128#64)) (VkAlgNumAt (tmpPtr + 160#64) n5)
      (VkAlgNumAt (tmpPtr + 192#64) n6) (VkAlgNumAt (tmpPtr + 224#64) n7) done mR mE) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 12 ⋆
     VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) mE := by
  have s5 := vkAlgNumAt_to_slot_sep (fperm% hm : (VkAlgNumAt (tmpPtr + 160#64) n5 ⋆ _) mE)
  have s6 := vkAlgNumAt_to_slot_sep (fperm% s5 : (VkAlgNumAt (tmpPtr + 192#64) n6 ⋆ _) mE)
  have s7 := vkAlgNumAt_to_slot_sep (fperm% s6 : (VkAlgNumAt (tmpPtr + 224#64) n7 ⋆ _) mE)
  exact vk_eval_u_close_err hRm hOutCapLe hDoneLe (fperm% s7)

private theorem vk_eval_u_store1_t5 {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    (hWf : st.Wf) (hFit : 1 ≤ st.cap - st.len)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆
      VkAlgNumSlot (tmpPtr + 160#64) ⋆ F) m) :
    let st1 : VkAlgArenaState := ⟨st.limbs.set st.len 1, st.len + 1, st.cap⟩
    let q1 : VkAlgNumModel := ⟨st.len, 1, 0, 0⟩
    let m1 := storeMem m i64 (limbsPtr + BitVec.ofNat 64 st.len * (8 : BitVec 64)) 1#64
    let m2 := storeMem m1 i64 (arenaPtr + 8#64) (BitVec.ofNat 64 (st.len + 1))
    let m3 := storeMem m2 i64 (tmpPtr + 160#64) (BitVec.ofNat 64 st.len)
    let m4 := storeMem m3 i64 (tmpPtr + 160#64 + 8#64) 1#64
    let m5 := storeMem m4 i64 (tmpPtr + 160#64 + 16#64) 0#64
    let m6 := storeMem m5 i64 (tmpPtr + 160#64 + 24#64) 0#64
    st1.Wf ∧ st.Extends st1 ∧ VkAlgNumInArena st1 q1 ∧ vkAlgNumVal st1.limbs q1 = 1 ∧
    BitVec.ofNat 64 st.len + 1 = BitVec.ofNat 64 (st.len + 1) ∧
    storeOk m i64 (limbsPtr + BitVec.ofNat 64 st.len * (8 : BitVec 64)) ∧
    storeOk m1 i64 (arenaPtr + 8#64) ∧ storeOk m2 i64 (tmpPtr + 160#64) ∧
    storeOk m3 i64 (tmpPtr + 160#64 + 8#64) ∧ storeOk m4 i64 (tmpPtr + 160#64 + 16#64) ∧
    storeOk m5 i64 (tmpPtr + 160#64 + 24#64) ∧
    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st1 ⋆
     VkAlgNumAt (tmpPtr + 160#64) q1 ⋆ F) m6 := by
  have hLen := hWf.1; have hCap := hWf.2.1; have hM : vkAlgMaxCount = 0x0FFFFFFF := rfl
  obtain ⟨hWf1, hExt1, hInQ1, hAdd1, okL, okLen, hm2⟩ :=
    vkAlg_arena_store1_steps (v := 1) hWf hFit (by decide) (by decide)
      (fperm% hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  obtain ⟨oq0, oq1, oq2, oq3, hm6⟩ := vkAlgNumSlot_store ⟨st.len, 1, 0, 0⟩
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    (fperm% hm2 : (VkAlgNumSlot (tmpPtr + 160#64) ⋆ _) _)
  exact ⟨hWf1, hExt1, hInQ1, vkAlg_arena_store1_val hWf hFit (by decide) (by decide),
    hAdd1, okL, okLen, oq0, oq1, oq2, oq3, fperm% hm6⟩

private theorem vk_eval_u_open0 {arenaPtr limbsPtr tmpPtr fPtr uPtr outPtr outCPtr : BitVec 64}
    {st : VkAlgArenaState} {lenU lenV strideU outCap : Nat} {grid : List VkAlgNumModel}
    {uq : VkAlgRatModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hm0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) m)
    (hRoR : ∀ mR, R mR → VkAlgPoly2RoAt fPtr lenU lenV strideU grid mR ∧ VkAlgRatRoAt uPtr uq mR) :
    ∃ (mR : Mem 64) (oldOutLen outPad : BitVec 64),
      R mR ∧ st.Wf ∧ outCap ≤ vkAlgMaxPoly1Len ∧
      VkAlgPoly2RoAt fPtr lenU lenV strideU grid mR ∧ VkAlgRatRoAt uPtr uq mR ∧
      VkAlgPoly2RoAt fPtr lenU lenV strideU grid m ∧ VkAlgRatRoAt uPtr uq m ∧
      loadVal m i64 (arenaPtr + 24#64) = some tmpPtr ∧
      loadVal m i64 (outPtr + 16#64) = some (BitVec.ofNat 64 outCap) ∧
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
       array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
       VkAlgWordSlots outCPtr (4 * outCap) ⋆ Eq mR) m ∧
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgWordSlots tmpPtr 16 ⋆
       VkAlgNumSlot (tmpPtr + 128#64) ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
       VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
       VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
       array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
       VkAlgWordSlots outCPtr (4 * outCap) ⋆ Eq mR) m := by
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap) ⋆ R) m)
  have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨hFRoR, hURoR⟩ := hRoR mR hRm
  have hFRo := vkAlgPoly2RoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hFRoR
  have hURo := vkAlgRatRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hURoR
  obtain ⟨mB, mRestB, huB, hdjB, ⟨hOutCapLe, oldOutLen, outPad, hOutSep⟩, hRestB⟩ := sep_iff.mp
    (fperm% hmEq0 : (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ _) m)
  have hmOpen0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
      VkAlgWordSlots outCPtr (4 * outCap) ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mB, mRestB, huB, hdjB, hOutSep, hRestB⟩)
  have hP40 := vkAlg_prefix12_open_limbs (fperm% hmOpen0 : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) m)
  obtain ⟨hWf, hmAr0⟩ := vkAlgArenaLimbsAt_open
    (fperm% hP40 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  obtain ⟨_, _, _, hLdTmp⟩ := vkAlg_arena_hdr_loads (fperm% hmAr0 : (array64 arenaPtr _ ⋆ _) m)
  have hLdOCap : loadVal m i64 (outPtr + 16#64) = some (BitVec.ofNat 64 outCap) := by
    simpa using loadVal_array64 (i := 2) (by simp) (fperm% hmOpen0 : (array64 outPtr _ ⋆ _) m)
  exact ⟨mR, oldOutLen, outPad, hRm, hWf, hOutCapLe, hFRoR, hURoR, hFRo, hURo, hLdTmp, hLdOCap,
    hmOpen0, fperm% hP40⟩

private theorem vk_eval_u_trim_pack {arenaPtr limbsPtr tmpPtr outPtr outCPtr oldOutLen outPad :
    BitVec 64} {outCap l : Nat} {st' : VkAlgArenaState} {done : List VkAlgNumModel}
    {R : Mem 64 → Prop} {mR ml : Mem 64} (hRm : R mR)
    (hOutCapLe : outCap ≤ vkAlgMaxPoly1Len) (hLLe : l ≤ done.length)
    (hDoneLe : done.length ≤ outCap) (hDoneIn : ∀ n ∈ done, VkAlgNumInArena st' n)
    (hTop : (hp : 0 < l) → 0 < (done[l - 1]'(by omega)).len)
    (hm : VkBbEvalState arenaPtr limbsPtr tmpPtr outPtr outCPtr oldOutLen outPad outCap st'
      (VkAlgNumSlot (tmpPtr + 128#64)) (VkAlgNumSlot (tmpPtr + 160#64))
      (VkAlgNumSlot (tmpPtr + 192#64)) (VkAlgNumSlot (tmpPtr + 224#64)) done mR ml) :
    storeOk ml i64 (outPtr + 8#64) ∧
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
     VkAlgPoly1BufAt outPtr outCPtr outCap st' (done.take l) ⋆ R)
      (storeMem ml i64 (outPtr + 8#64) (BitVec.ofNat 64 l)) := by
  obtain ⟨okLen, hmLen⟩ := store_array64 (BitVec.ofNat 64 l) (i := 1) (by simp)
    (fperm% hm : (array64 outPtr _ ⋆ _) ml)
  simp only [List.set_cons_succ, List.set_cons_zero] at okLen hmLen
  have h12 := vkAlg_prefix12_close_limbs (fperm% hmLen)
  have hPack := vkAlgPoly1BufSlot_pack (st := st') (xs := done) (dlen := l) hOutCapLe hLLe hDoneLe
    (fun n hn => hDoneIn n (List.mem_of_mem_take hn))
    (fun hp => by simpa [List.getElem_take] using hTop hp) (fperm% h12)
  exact ⟨okLen, fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hPack : (_ ⋆ Eq mR) _))⟩

private theorem vk_eval_u_snoc_finish {arenaPtr limbsPtr tmpPtr outPtr outCPtr oldOutLen outPad :
    BitVec 64} {outCap : Nat} {st' stA : VkAlgArenaState} {acc : VkAlgNumModel}
    {done : List VkAlgNumModel} {mR m2 : Mem 64}
    (hWf' : st'.Wf) (hWfA : stA.Wf) (hExtA : st'.Extends stA)
    (hDoneIn : ∀ n ∈ done, VkAlgNumInArena st' n) (hInAcc : VkAlgNumInArena stA acc)
    (hm2 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stA ⋆ VkAlgWordSlots tmpPtr 16 ⋆
      VkAlgNumAt (tmpPtr + 128#64) acc ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
      VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
      VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
      array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
      VkAlgNumArrayAt outCPtr done ⋆
      VkAlgNumAt (outCPtr + BitVec.ofNat 64 (32 * done.length)) { acc with pad := 0 } ⋆
      VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * (done.length + 1)))
        (4 * (outCap - (done.length + 1))) ⋆ Eq mR) m2) :
    (∀ n ∈ done ++ [{ acc with pad := 0 }], VkAlgNumInArena stA n) ∧
    VkBbEvalState arenaPtr limbsPtr tmpPtr outPtr outCPtr oldOutLen outPad outCap stA
      (VkAlgNumSlot (tmpPtr + 128#64)) (VkAlgNumSlot (tmpPtr + 160#64))
      (VkAlgNumSlot (tmpPtr + 192#64)) (VkAlgNumSlot (tmpPtr + 224#64))
      (done ++ [{ acc with pad := 0 }]) mR m2 := by
  have s4 := vkAlgNumAt_to_slot_sep (fperm% hm2 : (VkAlgNumAt (tmpPtr + 128#64) acc ⋆ _) m2)
  have hSnoc := vkAlgNumArrayAt_snoc (xs := done) (x := { acc with pad := 0 })
    (fperm% s4 : (VkAlgNumArrayAt outCPtr done ⋆
      VkAlgNumAt (outCPtr + BitVec.ofNat 64 (32 * done.length)) { acc with pad := 0 } ⋆ _) m2)
  obtain ⟨hDoneInA, _⟩ := vkAlgListNumInArena_extends hWf' hWfA hExtA hDoneIn
  refine ⟨fun n hn => ?_, by
    unfold VkBbEvalState; rw [List.length_append, List.length_singleton]; exact fperm% hSnoc⟩
  simp only [List.mem_append, List.mem_singleton] at hn
  rcases hn with hn | rfl
  · exact hDoneInA n hn
  · exact vkAlgNumInArena_zeroPad hInAcc

private theorem vk_eval_u_row_last {j : BitVec 64} {lenU lenV strideU gLen : Nat}
    (hLuPos : 0 < lenU) (hLuLe : lenU ≤ strideU) (hSuLe : strideU ≤ 13)
    (hLvLe : lenV ≤ 13) (hGLen : gLen = lenV * strideU) (hJLt : j.toNat < lenV) :
    j.toNat * strideU + strideU ≤ gLen ∧
    j.toNat * strideU + (lenU - 1) < gLen ∧
    (j * BitVec.ofNat 64 strideU + BitVec.ofNat 64 lenU - 1).toNat =
      j.toNat * strideU + (lenU - 1) ∧
    (j + 1).toNat = j.toNat + 1 := by
  have hRowEnd : j.toNat * strideU + strideU ≤ gLen := by
    have h1 : (j.toNat + 1) * strideU ≤ lenV * strideU := Nat.mul_le_mul_right strideU (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hLu64 := vkAlg_bv64_ofNat_toNat (n := lenU) (by omega)
  have hSum := vk_biv_idx_toNat (j := j) (i := BitVec.ofNat 64 lenU) (su := strideU)
    (by omega) (by omega) (by rw [hLu64]; omega)
  rw [hLu64] at hSum
  refine ⟨hRowEnd, by omega, ?_,
    (by change (j + 1#64).toNat = _; exact vkAlg_bv64_add1_toNat (by omega))⟩
  change (j * BitVec.ofNat 64 strideU + BitVec.ofNat 64 lenU - 1#64).toNat = _
  rw [vkAlg_bv64_sub1_toNat (by rw [hSum]; omega), hSum]; omega

private theorem vk_eval_u_split_out {outCPtr : BitVec 64} {outCap k : Nat} {F : Mem 64 → Prop}
    {m : Mem 64} (hk : k < outCap)
    (hm : (VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * k)) (4 * (outCap - k)) ⋆ F) m) :
    (VkAlgNumSlot (outCPtr + BitVec.ofNat 64 (32 * k)) ⋆
     VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * (k + 1)))
       (4 * (outCap - (k + 1))) ⋆ F) m := by
  have hSp := vkAlgWordSlots_split_sep (n := 4 * (outCap - k)) 4 (by omega) hm
  rw [vkAlg_bv64_add_ofNat, show 32 * k + 8 * 4 = 32 * (k + 1) by omega,
    show 4 * (outCap - k) - 4 = 4 * (outCap - (k + 1)) by omega] at hSp
  unfold VkAlgNumSlot; exact fperm% hSp

private theorem vk_bb_hom_base (row : List Int) (p q : Int) (hPos : 0 < row.length) :
    (row.getD (row.length - 1) 0, 1) = vkAlgEvalPoly1HomAux p q (row.drop (row.length - 1)) := by
  have hDrop : row.drop (row.length - 1) = [row[row.length - 1]'(by omega)] := by
    have h1 := List.drop_eq_getElem_cons (i := row.length - 1) (l := row) (by omega)
    rw [show row.length - 1 + 1 = row.length by omega, List.drop_length] at h1; exact h1
  rw [hDrop, vkAlgEvalPoly1HomAux, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega), Option.getD_some]

private theorem vk_bb_hom_step (row : List Int) (p q acc qpow : Int) (k : Nat)
    (hkPos : 0 < k) (hkLt : k < row.length)
    (hPrev : (acc, qpow) = vkAlgEvalPoly1HomAux p q (row.drop k)) :
    (acc * p + row.getD (k - 1) 0 * (qpow * q), qpow * q) =
      vkAlgEvalPoly1HomAux p q (row.drop (k - 1)) := by
  have hDrop : row.drop (k - 1) = row[k - 1]'(by omega) :: row.drop k := by
    have h1 := List.drop_eq_getElem_cons (i := k - 1) (l := row) (by omega)
    rwa [show k - 1 + 1 = k by omega] at h1
  have hNe : row.drop k ≠ [] := by
    intro h0; have := congrArg List.length h0; simp at this; omega
  cases hRest : row.drop k with
  | nil => exact absurd hRest hNe
  | cons c1 tail =>
    rw [hDrop, hRest]; simp only [vkAlgEvalPoly1HomAux]; rw [← hRest, ← hPrev]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

private theorem vk_bb_eval_u_row_eq (limbs : List Nat) (lu lv su : Nat)
    (grid : List VkAlgNumModel) (p q : Int) (hLuPos : 0 < lu) :
    vkAlgPoly2EvalURat (vkAlgGridToPoly2 limbs lu lv su grid) (lu - 1) p q =
      (List.range lv).map fun j =>
        vkAlgEvalPoly1Hom
          ((List.range lu).map fun i => vkAlgNumVal limbs (grid.getD (j * su + i) default))
          p q := by
  unfold vkAlgPoly2EvalURat vkAlgGridToPoly2
  rw [List.map_map]; apply List.map_congr_left; intro j _
  dsimp only [Function.comp]
  simp [show lu - 1 + 1 - lu = 0 by omega]

private theorem vk_bb_row_getD (limbs : List Nat) (lu su j i : Nat) (grid : List VkAlgNumModel)
    (hi : i < lu) (hIdx : j * su + i < grid.length) :
    ((List.range lu).map fun c => vkAlgNumVal limbs (grid.getD (j * su + c) default)).getD i 0 =
      vkAlgNumVal limbs (grid[j * su + i]'hIdx) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]), Option.getD_some,
    List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hIdx, Option.getD_some]

private theorem vk_eval_u_hom_base_eq {limbs : List Nat} {lu su j : Nat}
    {grid : List VkAlgNumModel} {p q : Int} (hLuPos : 0 < lu)
    (hLastIdx : j * su + (lu - 1) < grid.length) :
    (vkAlgNumVal limbs (grid[j * su + (lu - 1)]'hLastIdx), 1) =
      vkAlgEvalPoly1HomAux p q
        (((List.range lu).map fun i => vkAlgNumVal limbs (grid.getD (j * su + i) default)).drop
          (lu - 1)) := by
  let rowJ := (List.range lu).map fun i => vkAlgNumVal limbs (grid.getD (j * su + i) default)
  have hBase := vk_bb_hom_base rowJ p q (by simp [rowJ, hLuPos])
  have hRL : rowJ.length = lu := by simp [rowJ]
  rw [hRL, vk_bb_row_getD _ _ _ _ _ _ (by omega) hLastIdx] at hBase
  exact hBase

private theorem vk_eval_u_hom_step_eq {limbs : List Nat} {lu su j k : Nat}
    {grid : List VkAlgNumModel} {p q acc qpow : Int} (hKPos : 0 < k) (hKLt : k < lu)
    (hIdxK : j * su + (k - 1) < grid.length)
    (hPrev : (acc, qpow) = vkAlgEvalPoly1HomAux p q
      (((List.range lu).map fun i => vkAlgNumVal limbs (grid.getD (j * su + i) default)).drop k)) :
    (acc * p + vkAlgNumVal limbs (grid[j * su + (k - 1)]'hIdxK) * (qpow * q), qpow * q) =
      vkAlgEvalPoly1HomAux p q
        (((List.range lu).map fun i => vkAlgNumVal limbs (grid.getD (j * su + i) default)).drop
          (k - 1)) := by
  let rowJ := (List.range lu).map fun i => vkAlgNumVal limbs (grid.getD (j * su + i) default)
  have hSt := vk_bb_hom_step rowJ p q acc qpow k hKPos (by simp [rowJ, hKLt]) hPrev
  rw [vk_bb_row_getD _ _ _ _ _ _ (by omega) hIdxK] at hSt
  exact hSt

private theorem vk_eval_u_row1_eq {limbs : List Nat} {lu su j : Nat}
    {grid : List VkAlgNumModel} {p q : Int} (hLu1 : lu = 1)
    (hLastIdx : j * su + (lu - 1) < grid.length) :
    vkAlgNumVal limbs (grid[j * su + (lu - 1)]'hLastIdx) =
      vkAlgEvalPoly1Hom
        ((List.range lu).map fun i => vkAlgNumVal limbs (grid.getD (j * su + i) default)) p q := by
  have hRow1 :
      ((List.range lu).map fun i => vkAlgNumVal limbs (grid.getD (j * su + i) default)) =
      [vkAlgNumVal limbs (grid[j * su + (lu - 1)]'hLastIdx)] := by
    rw [show List.range lu = [0] by rw [hLu1]; rfl, List.map_cons, List.map_nil,
      show j * su + 0 = j * su + (lu - 1) by omega,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLastIdx, Option.getD_some]
  rw [hRow1, vkAlgEvalPoly1Hom, vkAlgEvalPoly1HomAux]

private theorem vk_eval_u_final_val {st st' : VkAlgArenaState} {lu lv su l : Nat}
    {grid done : List VkAlgNumModel} {uq : VkAlgRatModel}
    (hLuPos : 0 < lu) (hLvPos : 0 < lv) (hLLe : l ≤ done.length)
    (hDoneIn : ∀ n ∈ done, VkAlgNumInArena st' n)
    (hTop : (hl : 0 < l) → 0 < (done[l - 1]'(by omega)).len)
    (hTail : ∀ k, l ≤ k → (hk : k < done.length) → (done[k]'hk).len = 0)
    (hMapFull : done.map (vkAlgNumVal st'.limbs) =
      (List.range lv).map fun r => vkAlgEvalPoly1Hom
        ((List.range lu).map fun i => vkAlgNumVal st.limbs (grid.getD (r * su + i) default))
        (vkAlgNumVal st.limbs uq.num) (vkAlgNumVal st.limbs uq.den)) :
    (done.take l).map (vkAlgNumVal st'.limbs) =
      (if lu = 0 ∨ lv = 0 then [] else vkAlgPoly1Norm
        (vkAlgPoly2EvalURat (vkAlgGridToPoly2 st.limbs lu lv su grid) (lu - 1)
          (vkAlgNumVal st.limbs uq.num) (vkAlgNumVal st.limbs uq.den))) := by
  have hNotZ : ¬ (lu = 0 ∨ lv = 0) := by omega
  simp only [hNotZ, ↓reduceIte, vk_bb_eval_u_row_eq _ _ _ _ _ _ _ hLuPos, ← hMapFull]
  exact vk_bb_norm_take_of_len hLLe hDoneIn hTop hTail

public theorem brep_vkalg_poly2_eval_u_rat_wp (Γ : Env)
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec) :
    ∀ xs m Q X, brepVkAlgPoly2EvalURatSpec xs m Q X →
      Func.wp Γ brep_vkalg_poly2_eval_u_rat.body xs m Q X := by
  dsimp [brep_vkalg_poly2_eval_u_rat]
  rintro ⟨arenaPtr, fPtr, uPtr, outPtr, scrPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp brep_vkalg_poly2_eval_u_rat_body
  rcases hSpec with ⟨hNull, hQ3⟩ | ⟨hAP, hFP, hUP, hOP, hSP, limbsPtr, tmpPtr, outCPtr, st,
      lenU, lenV, strideU, outCap, grid, uq, R, hGridIn, hInUN, hInUD, hm0, hRoR, hQ⟩
  · sym => fsteps_nogrp <;> (ftactic => exact hQ3)
  · obtain ⟨mR, oldOutLen, outPad, hRm, hWf, hOutCapLe, hFRoR, hURoR, hFRo, hURo, hLdTmp,
      hLdOCap, hmOpen0, hP40⟩ := vk_eval_u_open0 hm0 hRoR
    rcases hFRo with ⟨cPtr, hLuLeSu, hSuLeBiv, hLvLeBiv, hGLen, hLdFC, hLdLu, hLdLv, hLdSu, _⟩
    have hMaxB : vkAlgMaxBivLen = 13 := rfl; have hMaxP : vkAlgMaxPoly1Len = 33 := rfl
    have hLu64 := vkAlg_bv64_ofNat_toNat (n := lenU) (by omega)
    have hLv64 := vkAlg_bv64_ofNat_toNat (n := lenV) (by omega)
    have hSu64 := vkAlg_bv64_ofNat_toNat (n := strideU) (by omega)
    have hOCap64 := vkAlg_bv64_ofNat_toNat (n := outCap) (by omega)
    have hRet3 : Q (3#64, ()) m := hQ 3#64 st m vkAlg_statusOk_3 hWf (vkAlgArenaExtends_refl st)
      (fun h => absurd h (by decide)) (fun _ => hm0)
    have hRet5 : Q (5#64, ()) m := hQ 5#64 st m vkAlg_statusOk_5 hWf (vkAlgArenaExtends_refl st)
      (fun h => absurd h (by decide)) (fun _ => hm0)
    have hI4 := vkAlg_bv64_idx32_k (k := 4#64) (c := 128#64)
    have hI5 := vkAlg_bv64_idx32_k (k := 5#64) (c := 160#64)
    have hI6 := vkAlg_bv64_idx32_k (k := 6#64) (c := 192#64)
    have hI7 := vkAlg_bv64_idx32_k (k := 7#64) (c := 224#64)
    have hmOpenHide : VkAlgHide _ := ⟨hmOpen0⟩; have hP40Hide : VkAlgHide _ := ⟨hP40⟩
    clear hm0 hmOpen0 hP40
    sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_load64_add hURo.2.2.2.2.2.2.1; sym =>
      fsteps_nogrp
      · ftactic => exact hRet3
      · ftactic =>
        apply vkAlg_wp_load64_add hURo.2.2.2.2.2.2.2.1; sym =>
          fsteps_nogrp
          · ftactic => exact hRet3
          · ftactic =>
            have hDenPos : 0 < uq.den.len :=
              vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 uq.den.len ≠ 0)
            have hDenNeg0 : uq.den.neg = 0 :=
              vkAlg_bv64_eq0_nat hURo.2.2.2.1 (by assumption : BitVec.ofNat 64 uq.den.neg = 0)
            apply vkAlg_wp_load64 hLdLu; sym => fsteps_nogrp; ftactic =>
            apply vkAlg_wp_load64 hLdLv; sym => fsteps_nogrp; ftactic =>
            apply vkAlg_wp_load64 hLdLu; sym => fsteps_nogrp; ftactic =>
            apply vkAlg_wp_load64 hLdSu; sym => fsteps_nogrp; ftactic =>
            apply vkAlg_wp_load64 hLdSu; sym => fsteps_nogrp; ftactic =>
            apply wp_join_group (ts := []) (P := fun () mF => mF = m ∧ (lenU = 0 ∨ lenV = 0))
            · rintro _Jz ⟨⟩ mF ⟨rfl, hZero⟩
              sym => fsteps_nogrp; ftactic =>
              obtain ⟨okL0, hmPack⟩ := vk_poly1_nil_pack (st := st) hOutCapLe
                (fperm% hmOpenHide.val)
              apply vkAlg_wp_store64_imm okL0
              exact hQ 1#64 st _ vkAlg_statusOk_1 hWf (vkAlgArenaExtends_refl st)
                (fun _ => ⟨[], hDenPos, hDenNeg0, by simp [hZero],
                  fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hmPack : (_ ⋆ Eq mR) _))⟩)
                (fun h => absurd rfl h)
            intro Jz hJz
            sym => fsteps_nogrp; ftactic =>
            apply vkAlg_wp_load64 hLdLv; sym =>
              fsteps_nogrp
              · ftactic => exact ⟨rfl, Or.inr (vkAlg_bv64_eq0_nat (by omega) (by assumption))⟩
              · ftactic =>
                apply vkAlg_wp_load64 hLdLu; sym =>
                  fsteps_nogrp
                  · ftactic => exact ⟨rfl, Or.inl (vkAlg_bv64_eq0_nat (by omega) (by assumption))⟩
                  · ftactic =>
                    have hLvPos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 lenV ≠ 0)
                    have hLuPos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 lenU ≠ 0)
                    apply vkAlg_wp_load64 hLdLv; sym => fsteps_nogrp; ftactic =>
                    apply vkAlg_wp_load64 hLdOCap; sym =>
                      fsteps_nogrp
                      · ftactic => exact hRet5
                      · ftactic =>
                        have hLvLeOCap : lenV ≤ outCap := by omega
                        apply vkAlg_wp_load64 hLdTmp
                        floop_inv
                          (inv := fun (j, ()) ml =>
                            j.toNat ≤ lenV ∧
                            ∃ (st' : VkAlgArenaState) (done : List VkAlgNumModel),
                              st'.Wf ∧ st.Extends st' ∧ done.length = j.toNat ∧
                              (∀ n ∈ done, VkAlgNumInArena st' n) ∧
                              VkAlgHide (done.map (vkAlgNumVal st'.limbs) =
                                (List.range j.toNat).map fun r => vkAlgEvalPoly1Hom
                                  ((List.range lenU).map fun i => vkAlgNumVal st.limbs
                                    (grid.getD (r * strideU + i) default))
                                  (vkAlgNumVal st.limbs uq.num) (vkAlgNumVal st.limbs uq.den)) ∧
                              VkBbEvalState arenaPtr limbsPtr tmpPtr outPtr outCPtr oldOutLen
                                outPad outCap st' (VkAlgNumSlot (tmpPtr + 128#64))
                                (VkAlgNumSlot (tmpPtr + 160#64)) (VkAlgNumSlot (tmpPtr + 192#64))
                                (VkAlgNumSlot (tmpPtr + 224#64)) done mR ml)
                          (μ := fun (j, ()) => lenV - j.toNat)
                        · fjump
                          refine ⟨Nat.zero_le _, st, [], hWf, vkAlgArenaExtends_refl st,
                            rfl, fun _ h => by simp at h, ⟨rfl⟩, ?_⟩
                          unfold VkBbEvalState
                          simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero,
                            vkAlgNumArrayAt_nil, BitVec.add_zero]
                          exact fperm% hP40Hide.val
                        · rename_i ml ihJ hJLe st' done hWf' hExt' hDoneLen hDoneIn hDoneMap hmL
                          have hFRoL := vkAlgPoly2RoAt_lift (fperm% hmL : (_ ⋆ Eq mR) ml) hFRoR
                          rcases hFRoL with ⟨cPtrL, _, _, _, _, hLdFCL, hLdLuL, hLdLvL, hLdSuL, _⟩
                          have hLdOCL : loadVal ml i64 outPtr = some outCPtr := by
                            simpa using loadVal_array64 (i := 0) (by simp)
                              (fperm% hmL : (array64 outPtr _ ⋆ _) ml)
                          have hmLHide : VkAlgHide _ := ⟨hmL⟩; clear hmL
                          apply vkAlg_wp_load64 hLdLvL; sym =>
                            fsteps_nogrp
                            · ftactic =>
                              have hJLt : j.toNat < lenV := by omega
                              let rowJ : List Int := (List.range lenU).map fun i =>
                                vkAlgNumVal st.limbs (grid.getD (j.toNat * strideU + i) default)
                              obtain ⟨hRowEnd, hLastIdx, hLastNat, hJ1Nat⟩ := vk_eval_u_row_last
                                hLuPos hLuLeSu (by omega) (by omega) hGLen hJLt
                              apply vkAlg_wp_load64 hLdSuL; sym => fsteps_nogrp; ftactic =>
                              apply vkAlg_wp_load64 hLdFCL; sym => fsteps_nogrp; ftactic =>
                              apply vkAlg_wp_load64 hLdLuL; sym => fsteps_nogrp; ftactic =>
                              let cLast := grid[j.toNat * strideU + (lenU - 1)]'hLastIdx
                              let cLast0 : VkAlgNumModel := { cLast with pad := 0 }
                              (try dsimp only); rw [hI4]
                              apply wp_call_of_spec; apply hCopy
                              dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
                              refine ⟨cLast, _, fperm% hmLHide.val, fun mF hmF => by
                                rw [vkAlg_bv64_mul32, hLastNat]
                                exact vk_poly2Ro_elem_at hLastIdx hFRoR
                                  (fperm% hmLHide.val) hLdFCL (fperm% hmF), ?_⟩
                              intro m1 hm1
                              obtain ⟨hLastIn', hLastVal'⟩ := vkAlgNumInArena_extends hWf hWf' hExt'
                                (hGridIn j.toNat (lenU - 1) hJLt (by omega) hLastIdx)
                              have hLast0In : VkAlgNumInArena st' cLast0 :=
                                vkAlgNumInArena_zeroPad hLastIn'
                              have hm1Hide : VkAlgHide _ := ⟨hm1⟩; clear hm1
                              apply wp_join_group (ts := []) (P := fun () mF =>
                                ∃ (stA : VkAlgArenaState) (acc : VkAlgNumModel),
                                  stA.Wf ∧ st'.Extends stA ∧ VkAlgNumInArena stA acc ∧
                                  VkAlgHide (vkAlgNumVal stA.limbs acc = vkAlgEvalPoly1Hom rowJ
                                    (vkAlgNumVal st.limbs uq.num) (vkAlgNumVal st.limbs uq.den)) ∧
                                  VkBbEvalState arenaPtr limbsPtr tmpPtr outPtr outCPtr oldOutLen
                                    outPad outCap stA (VkAlgNumAt (tmpPtr + 128#64) acc)
                                    (VkAlgNumSlot (tmpPtr + 160#64))
                                    (VkAlgNumSlot (tmpPtr + 192#64))
                                    (VkAlgNumSlot (tmpPtr + 224#64)) done mR mF)
                              · rintro _Ja ⟨⟩ mF ⟨stA, acc, hWfA, hExtA, hInAcc, hAccVal, hmF⟩
                                have hLdOCF : loadVal mF i64 outPtr = some outCPtr := by
                                  simpa using loadVal_array64 (i := 0) (by simp)
                                    (fperm% hmF : (array64 outPtr _ ⋆ _) mF)
                                have hSp := vk_eval_u_split_out (by omega) (fperm% hmF :
                                  (VkAlgWordSlots _ (4 * (outCap - done.length)) ⋆ _) mF)
                                have hSpHide : VkAlgHide _ := ⟨hSp⟩; clear hmF hSp
                                sym => fsteps_nogrp; ftactic =>
                                apply vkAlg_wp_load64 hLdOCF; sym => fsteps_nogrp; ftactic =>
                                (try dsimp only); rw [hI4, vkAlg_bv64_mul32, ← hDoneLen]
                                apply wp_call_of_spec; apply hCopy
                                dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
                                refine ⟨acc, _, fperm% hSpHide.val, fun mC hmC =>
                                  vkAlgNumAt_to_ro (fperm% hmC :
                                    (VkAlgNumAt (tmpPtr + 128#64) acc ⋆ _) mC), ?_⟩
                                intro m2 hm2
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => rw [hJ1Nat]; omega
                                  · ftactic =>
                                    obtain ⟨hInNext, hmNext⟩ := vk_eval_u_snoc_finish hWf' hWfA
                                      hExtA hDoneIn hInAcc (fperm% hm2)
                                    exact ⟨by rw [hJ1Nat]; omega, stA,
                                      done ++ [{ acc with pad := 0 }], hWfA,
                                      vkAlgArenaExtends_trans hExt' hExtA,
                                      by rw [hJ1Nat]; simp [hDoneLen], hInNext, ⟨by
                                        rw [hJ1Nat, List.map_append, List.map_singleton,
                                          List.range_succ, List.map_append, List.map_singleton,
                                          vkAlgNumVal_map_extends hWf' hWfA hExtA hDoneIn,
                                          hDoneMap.val, vkAlgNumVal_zeroPad, hAccVal.val]⟩, hmNext⟩
                              intro Ja hJa
                              have hFRo1 := vkAlgPoly2RoAt_lift
                                (fperm% hm1Hide.val : (_ ⋆ Eq mR) m1) hFRoR
                              rcases hFRo1 with ⟨_, _, _, _, _, _, hLdLu1, _, _, _⟩
                              sym => fsteps_nogrp; ftactic =>
                              apply vkAlg_wp_load64 hLdLu1; sym =>
                                fsteps_nogrp
                                · ftactic =>
                                  obtain ⟨_, hmAr1⟩ := vkAlgArenaLimbsAt_open
                                    (fperm% hm1Hide.val :
                                      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ _) m1)
                                  obtain ⟨hLdLP1, hLdLen1, hLdCap1, _⟩ := vkAlg_arena_hdr_loads
                                    (fperm% hmAr1 : (array64 arenaPtr _ ⋆ _) m1)
                                  clear hmAr1
                                  apply vkAlg_wp_load64 hLdLen1; sym => fsteps_nogrp; ftactic =>
                                  apply vkAlg_wp_load64 hLdCap1; sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                      have s4 := vkAlgNumAt_to_slot_sep (fperm% hm1Hide.val :
                                        (VkAlgNumAt (tmpPtr + 128#64) cLast0 ⋆ _) m1)
                                      exact hQ 5#64 st' m1 vkAlg_statusOk_5 hWf' hExt'
                                        (fun h => absurd h (by decide))
                                        (fun _ => vk_eval_u_close_err hRm hOutCapLe (by omega)
                                          (fperm% s4))
                                    · ftactic =>
                                      have hFit1 := vkAlg_bv64_fit_of_not_ult hWf' (need := 1)
                                        (by decide) (by assumption)
                                      obtain ⟨hWf1, hExt1, hInQ1, hValQ1, hAdd1, okL, okLen, oq0,
                                        oq1, oq2, oq3, hmQ1⟩ := vk_eval_u_store1_t5 hWf' hFit1
                                          (fperm% hm1Hide.val)
                                      have hFRoQ := vkAlgPoly2RoAt_lift
                                        (fperm% hmQ1 : (_ ⋆ Eq mR) _) hFRoR
                                      rcases hFRoQ with ⟨_, _, _, _, _, _, hLdLuQ, _, _, _⟩
                                      have hmQ1Hide : VkAlgHide _ := ⟨hmQ1⟩; clear hmQ1
                                      apply vkAlg_wp_load64 hLdLP1; sym => fsteps_nogrp; ftactic =>
                                      apply vkAlg_wp_store64_imm okL
                                      sym => fsteps_nogrp; ftactic =>
                                      rw [hAdd1]; apply vkAlg_wp_store64 okLen
                                      sym => fsteps_nogrp; ftactic =>
                                      (try dsimp only); rw [hI5]; apply vkAlg_wp_store64 oq0
                                      sym => fsteps_nogrp; ftactic =>
                                      (try dsimp only); rw [hI5]; apply vkAlg_wp_store64_imm oq1
                                      sym => fsteps_nogrp; ftactic =>
                                      (try dsimp only); rw [hI5]; apply vkAlg_wp_store64_imm oq2
                                      sym => fsteps_nogrp; ftactic =>
                                      (try dsimp only); rw [hI5]; apply vkAlg_wp_store64_imm oq3
                                      sym => fsteps_nogrp; ftactic =>
                                      apply vkAlg_wp_load64 hLdLuQ; sym => fsteps_nogrp; ftactic =>
                                      have hLuM1 : (BitVec.ofNat 64 lenU - 1).toNat = lenU - 1 := by
                                        change (BitVec.ofNat 64 lenU - 1#64).toNat = _
                                        rw [vkAlg_bv64_sub1_toNat (by omega), hLu64]
                                      floop_inv
                                        (inv := fun (k, ()) mlI =>
                                          k.toNat < lenU ∧
                                          ∃ (stI : VkAlgArenaState) (acc qpow : VkAlgNumModel),
                                            stI.Wf ∧ st'.Extends stI ∧
                                            VkAlgNumInArena stI acc ∧ VkAlgNumInArena stI qpow ∧
                                            VkAlgHide ((vkAlgNumVal stI.limbs acc,
                                                vkAlgNumVal stI.limbs qpow) =
                                              vkAlgEvalPoly1HomAux (vkAlgNumVal st.limbs uq.num)
                                                (vkAlgNumVal st.limbs uq.den)
                                                (rowJ.drop k.toNat)) ∧
                                            VkBbEvalState arenaPtr limbsPtr tmpPtr outPtr outCPtr
                                              oldOutLen outPad outCap stI
                                              (VkAlgNumAt (tmpPtr + 128#64) acc)
                                              (VkAlgNumAt (tmpPtr + 160#64) qpow)
                                              (VkAlgNumSlot (tmpPtr + 192#64))
                                              (VkAlgNumSlot (tmpPtr + 224#64)) done mR mlI)
                                        (μ := fun (k, ()) => k.toNat)
                                      · fjump
                                        obtain ⟨hInL1, hValL1⟩ :=
                                          vkAlgNumInArena_extends hWf' hWf1 hExt1 hLast0In
                                        refine ⟨by rw [hLuM1]; omega, _, cLast0,
                                          ⟨st'.len, 1, 0, 0⟩, hWf1, hExt1, hInL1, hInQ1, ⟨?_⟩,
                                          fperm% hmQ1Hide.val⟩
                                        rw [hLuM1, hValL1, vkAlgNumVal_zeroPad, hLastVal', hValQ1]
                                        exact vk_eval_u_hom_base_eq hLuPos hLastIdx
                                      · rename_i mlI ihI hKLt stI acc qpow hWfI hExtI hInAccI
                                          hInQpI hHomI hmI
                                        have hExt0I := vkAlgArenaExtends_trans hExt' hExtI
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                            have hKPos : 0 < k.toNat := by
                                              have h0 : (0 : BitVec 64).toNat = 0 := rfl; omega
                                            have hKm1 : (k - 1).toNat = k.toNat - 1 :=
                                              vkAlg_bv64_sub1_toNat hKPos
                                            obtain ⟨hInUD_I, hValUD_I⟩ :=
                                              vkAlgNumInArena_extends hWf hWfI hExt0I hInUD
                                            obtain ⟨hInUN_I, hValUN_I⟩ :=
                                              vkAlgNumInArena_extends hWf hWfI hExt0I hInUN
                                            (try dsimp only); rw [hI5, hI6]
                                            apply vk_call_bi_mul_chk (hMul := hMul)
                                              (hInA := hInQpI) (hInB := hInUD_I)
                                            · exact fperm% hmI
                                            · intro mF hmF
                                              exact ⟨vkAlgNumAt_to_ro (fperm% hmF :
                                                  (VkAlgNumAt (tmpPtr + 160#64) qpow ⋆ _) mF),
                                                vkAlgNumRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF)
                                                  hURoR.2⟩
                                            · intro st1 mA hWfA hExtA hmA
                                              exact hQ 5#64 st1 mA vkAlg_statusOk_5 hWfA
                                                (vkAlgArenaExtends_trans hExt0I hExtA)
                                                (fun h => absurd h (by decide))
                                                (fun _ => vk_eval_u_err45 hRm hOutCapLe (by omega)
                                                  (fperm% hmA))
                                            · intro st1 qp1 mA hWfA hExtA hInQp1 hValQp1 hmA
                                              let qp1c : VkAlgNumModel := { qp1 with pad := 0 }
                                              have hInQp1c := vkAlgNumInArena_zeroPad hInQp1
                                              have hmA' := vkAlgNumAt_to_slot_sep (fperm% hmA :
                                                (VkAlgNumAt (tmpPtr + 160#64) qpow ⋆ _) mA)
                                              sym => fsteps_nogrp; ftactic =>
                                              (try dsimp only); rw [hI5, hI6]
                                              apply wp_call_of_spec; apply hCopy
                                              dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
                                              refine ⟨qp1, _, fperm% hmA', fun mF hmF =>
                                                vkAlgNumAt_to_ro (fperm% hmF :
                                                  (VkAlgNumAt (tmpPtr + 192#64) qp1 ⋆ _) mF), ?_⟩
                                              intro mB hmB
                                              have hmB' := vkAlgNumAt_to_slot_sep (fperm% hmB :
                                                (VkAlgNumAt (tmpPtr + 192#64) qp1 ⋆ _) mB)
                                              obtain ⟨hInAccA, hValAccA⟩ := vkAlgNumInArena_extends
                                                hWfI hWfA hExtA hInAccI
                                              obtain ⟨hInUNA, hValUNA⟩ := vkAlgNumInArena_extends
                                                hWfI hWfA hExtA hInUN_I
                                              sym => fsteps_nogrp; ftactic =>
                                              (try dsimp only); rw [hI4, hI6]
                                              apply vk_call_bi_mul_chk (hMul := hMul)
                                                (hInA := hInAccA) (hInB := hInUNA)
                                              · exact fperm% hmB'
                                              · intro mF hmF
                                                exact ⟨vkAlgNumAt_to_ro (fperm% hmF :
                                                    (VkAlgNumAt (tmpPtr + 128#64) acc ⋆ _) mF),
                                                  vkAlgNumRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF)
                                                    hURoR.1⟩
                                              · intro st2 mC hWfB hExtB hmC
                                                exact hQ 5#64 st2 mC vkAlg_statusOk_5 hWfB
                                                  (vkAlgArenaExtends_trans hExt0I
                                                    (vkAlgArenaExtends_trans hExtA hExtB))
                                                  (fun h => absurd h (by decide))
                                                  (fun _ => vk_eval_u_err45 hRm hOutCapLe
                                                    (by omega) (fperm% hmC))
                                              · intro st2 t6 mC hWfB hExtB hInT6 hValT6 hmC
                                                have hExt0B := vkAlgArenaExtends_trans hExt0I
                                                  (vkAlgArenaExtends_trans hExtA hExtB)
                                                have hIdxK : j.toNat * strideU + (k.toNat - 1) <
                                                    grid.length := by omega
                                                have hSumK : (j * BitVec.ofNat 64 strideU +
                                                    (k - 1)).toNat =
                                                    j.toNat * strideU + (k.toNat - 1) := by
                                                  have h1 := vk_biv_idx_toNat (j := j) (i := k - 1)
                                                    (su := strideU) (by omega) (by omega)
                                                    (by rw [hKm1]; omega)
                                                  rwa [hKm1] at h1
                                                obtain ⟨hInCkB, hValCkB⟩ := vkAlgNumInArena_extends
                                                  hWf hWfB hExt0B (hGridIn j.toNat (k.toNat - 1)
                                                    hJLt (by omega) hIdxK)
                                                obtain ⟨hInQpB, hValQpB⟩ := vkAlgNumInArena_extends
                                                  hWfA hWfB hExtB hInQp1c
                                                have hFRoC := vkAlgPoly2RoAt_lift
                                                  (fperm% hmC : (_ ⋆ Eq mR) mC) hFRoR
                                                rcases hFRoC with ⟨cPtrC, _, _, _, _, hLdFCC, _,
                                                  _, _, _⟩
                                                apply vkAlg_wp_load64 hLdFCC
                                                sym => fsteps_nogrp; ftactic =>
                                                (try dsimp only); rw [hI5, hI7]
                                                apply vk_call_bi_mul_chk (hMul := hMul)
                                                  (hInA := hInCkB) (hInB := hInQpB)
                                                · exact fperm% hmC
                                                · intro mF hmF
                                                  exact ⟨by rw [vkAlg_bv64_mul32, hSumK]
                                                            exact vk_poly2Ro_elem_at hIdxK hFRoR
                                                              (fperm% hmC) hLdFCC (fperm% hmF),
                                                    vkAlgNumAt_to_ro (fperm% hmF :
                                                      (VkAlgNumAt (tmpPtr + 160#64) qp1c ⋆ _) mF)⟩
                                                · intro st3 mD hWfC hExtC hmD
                                                  exact hQ 5#64 st3 mD vkAlg_statusOk_5 hWfC
                                                    (vkAlgArenaExtends_trans hExt0B hExtC)
                                                    (fun h => absurd h (by decide))
                                                    (fun _ => vk_eval_u_err456 hRm hOutCapLe
                                                      (by omega) (fperm% hmD))
                                                · intro st3 t7 mD hWfC hExtC hInT7 hValT7 hmD
                                                  have hExt0C :=
                                                    vkAlgArenaExtends_trans hExt0B hExtC
                                                  have hmD' := vkAlgNumAt_to_slot_sep (fperm% hmD :
                                                    (VkAlgNumAt (tmpPtr + 128#64) acc ⋆ _) mD)
                                                  obtain ⟨hInT6C, hValT6C⟩ :=
                                                    vkAlgNumInArena_extends hWfB hWfC hExtC hInT6
                                                  sym => fsteps_nogrp; ftactic =>
                                                  (try dsimp only); rw [hI4, hI6, hI7]
                                                  apply vk_bb_call_bi_add_chk (hAdd := hAdd)
                                                    (hInA := hInT6C) (hInB := hInT7)
                                                  · exact fperm% hmD'
                                                  · intro mF hmF
                                                    exact ⟨vkAlgNumAt_to_ro (fperm% hmF :
                                                        (VkAlgNumAt (tmpPtr + 192#64) t6 ⋆ _) mF),
                                                      vkAlgNumAt_to_ro (fperm% hmF :
                                                        (VkAlgNumAt (tmpPtr + 224#64) t7 ⋆ _) mF)⟩
                                                  · intro st4 mE hWfD hExtD hmE
                                                    exact hQ 5#64 st4 mE vkAlg_statusOk_5 hWfD
                                                      (vkAlgArenaExtends_trans hExt0C hExtD)
                                                      (fun h => absurd h (by decide))
                                                      (fun _ => vk_eval_u_err567 hRm hOutCapLe
                                                        (by omega) (fperm% hmE))
                                                  · intro st4 acc4 mE hWfD hExtD hInAcc4 hValAcc4
                                                      hmE
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic => rw [hKm1]; omega
                                                      · ftactic =>
                                                        have s6 := vkAlgNumAt_to_slot_sep (fperm%
                                                          hmE : (VkAlgNumAt (tmpPtr + 192#64)
                                                            t6 ⋆ _) mE)
                                                        have s7 := vkAlgNumAt_to_slot_sep (fperm%
                                                          s6 : (VkAlgNumAt (tmpPtr + 224#64)
                                                            t7 ⋆ _) mE)
                                                        obtain ⟨hInQpD, hValQpD⟩ :=
                                                          vkAlgNumInArena_extends hWfB hWfD
                                                            (vkAlgArenaExtends_trans hExtC hExtD)
                                                            hInQpB
                                                        have hExtID := vkAlgArenaExtends_trans hExtI
                                                          (vkAlgArenaExtends_trans hExtA
                                                            (vkAlgArenaExtends_trans hExtB
                                                              (vkAlgArenaExtends_trans hExtC
                                                                hExtD)))
                                                        refine ⟨by rw [hKm1]; omega, st4, acc4,
                                                          qp1c, hWfD, hExtID, hInAcc4, hInQpD,
                                                          ⟨?_⟩, fperm% s7⟩
                                                        rw [hKm1, hValAcc4, hValT6C, hValT6,
                                                          hValAccA, hValUNA, hValUN_I, hValT7,
                                                          hValCkB, hValQpB, hValQpD, hValQpB,
                                                          vkAlgNumVal_zeroPad, hValQp1, hValUD_I]
                                                        exact vk_eval_u_hom_step_eq hKPos hKLt
                                                          hIdxK hHomI.val
                                          · ftactic =>
                                            have hK0 : k.toNat = 0 := by
                                              have h0 : (0 : BitVec 64).toNat = 0 := rfl; omega
                                            have s5 := vkAlgNumAt_to_slot_sep (fperm% hmI :
                                              (VkAlgNumAt (tmpPtr + 160#64) qpow ⋆ _) mlI)
                                            have hH := hHomI.val
                                            rw [hK0, List.drop_zero] at hH
                                            exact ⟨stI, acc, hWfI, hExtI, hInAccI,
                                              ⟨congrArg Prod.fst hH⟩, fperm% s5⟩
                                · ftactic =>
                                  have hLu1 : lenU = 1 := by
                                    have h1 : (1 : BitVec 64).toNat = 1 := rfl; omega
                                  exact ⟨st', cLast0, hWf', vkAlgArenaExtends_refl st', hLast0In,
                                    ⟨by rw [vkAlgNumVal_zeroPad, hLastVal']
                                        exact vk_eval_u_row1_eq hLu1 hLastIdx⟩,
                                    fperm% hm1Hide.val⟩
                            · ftactic =>
                              have hDoneFull : done.length = lenV := by omega
                              have hMapFull : done.map (vkAlgNumVal st'.limbs) =
                                  (List.range lenV).map fun r => vkAlgEvalPoly1Hom
                                    ((List.range lenU).map fun i => vkAlgNumVal st.limbs
                                      (grid.getD (r * strideU + i) default))
                                    (vkAlgNumVal st.limbs uq.num) (vkAlgNumVal st.limbs uq.den) :=
                                (show j.toNat = lenV by omega) ▸ hDoneMap.val
                              apply vkAlg_wp_load64 hLdLvL
                              apply vk_bb_trim_loop_wp (n0 := lenV) (by omega) hDoneFull hLdOCL
                                (fperm% hmLHide.val : (VkAlgNumArrayAt outCPtr done ⋆ _) ml)
                              intro l hLLe hTop hTail; sym => fsteps_nogrp; ftactic =>
                              obtain ⟨okLen, hmFin⟩ := vk_eval_u_trim_pack hRm hOutCapLe hLLe
                                (by omega) hDoneIn hTop (fperm% hmLHide.val)
                              apply vkAlg_wp_store64 okLen
                              exact hQ 1#64 st' _ vkAlg_statusOk_1 hWf' hExt'
                                (fun _ => ⟨done.take l, hDenPos, hDenNeg0, vk_eval_u_final_val
                                  hLuPos hLvPos hLLe hDoneIn hTop hTail hMapFull, hmFin⟩)
                                (fun h => absurd rfl h)

#assert_std3 brep_vkalg_poly2_lc_v_wp
#assert_std3 brep_vkalg_poly2_deriv_uv_wp
#assert_std3 brep_vkalg_poly2_eval_u_rat_wp

end LeanQbe.T.Examples.BRep.Proofs
