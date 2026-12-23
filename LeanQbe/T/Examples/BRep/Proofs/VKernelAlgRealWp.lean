/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAlg
public import LeanQbe.T.Examples.BRep.Spec.VKernelAlg
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgWpBase
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBufHelpers
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgPolyMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgRealHelpers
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
# Exact Real Algebraic Number WPs (`BRep/Proofs/VKernelAlgRealWp.lean`)

FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`, `0 sorry`) Tier-1
full functional `byteSem` WP proofs for Layer 2 algebraic-real operations:
- `brep_vkalg_bisect_rat_step_wp` (15a: exact common-denom midpoint bisection step)
- `brep_vkalg_algreal_refine_wp` (15: exact `2^-steps` isolating-bracket refinement)
- `brep_vkalg_algreal_cmp_wp` (16: exact real algebraic comparison `{-1, 0, +1}`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Flint.Ref LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref LeanQbe.T.Examples.BRep.Src.VKernelAlg LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Function 15a: `brep_vkalg_bisect_rat_step_wp` -/

private theorem vk_bisect_mid_val {st stJ st1 st2 : VkAlgArenaState}
    {lo hi loJ hiJ : VkAlgRatModel} {midN midD : VkAlgNumModel}
    (hWfJ : stJ.Wf) (hWf1 : st1.Wf) (hWf2 : st2.Wf)
    (hExt1 : stJ.Extends st1) (hExt2 : st1.Extends st2)
    (hInLoJ : VkAlgRatInArena stJ loJ) (_hInHiJ : VkAlgRatInArena stJ hiJ)
    (hInMidN : VkAlgNumInArena st1 midN)
    (hLoEq : vkAlgRatToReal (loJ.toRat stJ.limbs) = vkAlgRatToReal (lo.toRat st.limbs))
    (hHiEq : vkAlgRatToReal (hiJ.toRat stJ.limbs) = vkAlgRatToReal (hi.toRat st.limbs))
    (hDenEq : vkAlgNumVal stJ.limbs loJ.den = vkAlgNumVal stJ.limbs hiJ.den)
    (hValN : vkAlgNumVal st1.limbs midN =
      vkAlgNumVal stJ.limbs loJ.num + vkAlgNumVal stJ.limbs hiJ.num)
    (hValD : vkAlgNumVal st2.limbs midD =
      vkAlgNumVal st1.limbs loJ.den + vkAlgNumVal st1.limbs loJ.den) :
    vkAlgRatToReal ((⟨midN, midD⟩ : VkAlgRatModel).toRat st2.limbs) =
      (vkAlgRatToReal (lo.toRat st.limbs) + vkAlgRatToReal (hi.toRat st.limbs)) / (2 : CReal) := by
  have hN2 : vkAlgNumVal st2.limbs midN =
      vkAlgNumVal stJ.limbs loJ.num + vkAlgNumVal stJ.limbs hiJ.num := by
    rw [(vkAlgNumInArena_extends hWf1 hWf2 hExt2 hInMidN).2, hValN]
  have hD2 : vkAlgNumVal st2.limbs midD =
      vkAlgNumVal stJ.limbs loJ.den + vkAlgNumVal stJ.limbs loJ.den := by
    rw [hValD, (vkAlgNumInArena_extends hWfJ hWf1 hExt1 hInLoJ.2.1).2]
  have hR : (⟨midN, midD⟩ : VkAlgRatModel).toRat st2.limbs =
      ⟨vkAlgNumVal stJ.limbs loJ.num + vkAlgNumVal stJ.limbs hiJ.num,
       vkAlgNumVal stJ.limbs loJ.den + vkAlgNumVal stJ.limbs loJ.den⟩ := by
    unfold VkAlgRatModel.toRat; rw [hN2, hD2]
  have hDPos : 0 < vkAlgNumVal stJ.limbs loJ.den := vkReal_rat_valid hInLoJ
  rw [hR, vkReal_mid_val hDPos, ← hLoEq, ← hHiEq]
  unfold VkAlgRatModel.toRat; rw [hDenEq]

private theorem vk_bisect_common_den_eq {st st1 st2 st3 : VkAlgArenaState}
    {lo hi : VkAlgRatModel} {t12 t13 t14 : VkAlgNumModel}
    (hWf : st.Wf) (hWf1 : st1.Wf) (hWf2 : st2.Wf) (hWf3 : st3.Wf)
    (hExt1 : st.Extends st1) (hExt2 : st1.Extends st2) (hExt3 : st2.Extends st3)
    (hInLo : VkAlgRatInArena st lo) (hInHi : VkAlgRatInArena st hi)
    (hInT12 : VkAlgNumInArena st1 t12) (hInT13 : VkAlgNumInArena st2 t13)
    (hValT12 : vkAlgNumVal st1.limbs t12 =
      vkAlgNumVal st.limbs lo.num * vkAlgNumVal st.limbs hi.den)
    (hValT13 : vkAlgNumVal st2.limbs t13 =
      vkAlgNumVal st1.limbs hi.num * vkAlgNumVal st1.limbs lo.den)
    (hValT14 : vkAlgNumVal st3.limbs t14 =
      vkAlgNumVal st2.limbs lo.den * vkAlgNumVal st2.limbs hi.den) :
    vkAlgRatToReal ((⟨{ t12 with pad := 0 }, { t14 with pad := 0 }⟩ : VkAlgRatModel).toRat
        st3.limbs) = vkAlgRatToReal (lo.toRat st.limbs) ∧
    vkAlgRatToReal ((⟨{ t13 with pad := 0 }, { t14 with pad := 0 }⟩ : VkAlgRatModel).toRat
        st3.limbs) = vkAlgRatToReal (hi.toRat st.limbs) := by
  have hExt02 := vkAlgArenaExtends_trans hExt1 hExt2
  have h12 : vkAlgNumVal st3.limbs t12 =
      vkAlgNumVal st.limbs lo.num * vkAlgNumVal st.limbs hi.den := by
    rw [(vkAlgNumInArena_extends hWf1 hWf3 (vkAlgArenaExtends_trans hExt2 hExt3) hInT12).2,
      hValT12]
  have h13 : vkAlgNumVal st3.limbs t13 =
      vkAlgNumVal st.limbs hi.num * vkAlgNumVal st.limbs lo.den := by
    rw [(vkAlgNumInArena_extends hWf2 hWf3 hExt3 hInT13).2, hValT13,
      (vkAlgNumInArena_extends hWf hWf1 hExt1 hInHi.1).2,
      (vkAlgNumInArena_extends hWf hWf1 hExt1 hInLo.2.1).2]
  have h14 : vkAlgNumVal st3.limbs t14 =
      vkAlgNumVal st.limbs lo.den * vkAlgNumVal st.limbs hi.den := by
    rw [hValT14, (vkAlgNumInArena_extends hWf hWf2 hExt02 hInLo.2.1).2,
      (vkAlgNumInArena_extends hWf hWf2 hExt02 hInHi.2.1).2]
  constructor
  · unfold VkAlgRatModel.toRat; rw [vkAlgNumVal_zeroPad, vkAlgNumVal_zeroPad, h12, h14]
    exact vkReal_rat_scale_eq (vkReal_rat_valid hInLo) (vkReal_rat_valid hInHi)
  · unfold VkAlgRatModel.toRat
    rw [vkAlgNumVal_zeroPad, vkAlgNumVal_zeroPad, h13, h14,
      Int.mul_comm (vkAlgNumVal st.limbs lo.den) (vkAlgNumVal st.limbs hi.den)]
    exact vkReal_rat_scale_eq (vkReal_rat_valid hInHi) (vkReal_rat_valid hInLo)

private theorem vk_bisect_dbl_val {st stJ st1 st2 st3 st4 : VkAlgArenaState}
    {q qJ : VkAlgRatModel} {midD n2 : VkAlgNumModel}
    (hWfJ : stJ.Wf) (hWf1 : st1.Wf) (hWf2 : st2.Wf) (hWf3 : st3.Wf) (hWf4 : st4.Wf)
    (hExt1 : stJ.Extends st1) (hExt2 : st1.Extends st2) (hExt3 : st2.Extends st3)
    (hExt4 : st3.Extends st4) (hInQJ : VkAlgRatInArena stJ qJ) (hInMidD : VkAlgNumInArena st2 midD)
    (hQEq : vkAlgRatToReal (qJ.toRat stJ.limbs) = vkAlgRatToReal (q.toRat st.limbs))
    (hValN2 : vkAlgNumVal st4.limbs n2 =
      vkAlgNumVal st3.limbs qJ.num + vkAlgNumVal st3.limbs qJ.num)
    (hValD2 : vkAlgNumVal st2.limbs midD =
      vkAlgNumVal st1.limbs qJ.den + vkAlgNumVal st1.limbs qJ.den) :
    vkAlgRatToReal ((⟨{ n2 with pad := 0 }, { midD with pad := 0 }⟩ : VkAlgRatModel).toRat
      st4.limbs) = vkAlgRatToReal (q.toRat st.limbs) := by
  have hExtJ3 := vkAlgArenaExtends_trans (vkAlgArenaExtends_trans hExt1 hExt2) hExt3
  have hN : vkAlgNumVal st4.limbs n2 =
      vkAlgNumVal stJ.limbs qJ.num + vkAlgNumVal stJ.limbs qJ.num := by
    rw [hValN2, (vkAlgNumInArena_extends hWfJ hWf3 hExtJ3 hInQJ.1).2]
  have hD : vkAlgNumVal st4.limbs midD =
      vkAlgNumVal stJ.limbs qJ.den + vkAlgNumVal stJ.limbs qJ.den := by
    rw [(vkAlgNumInArena_extends hWf2 hWf4 (vkAlgArenaExtends_trans hExt3 hExt4) hInMidD).2,
      hValD2, (vkAlgNumInArena_extends hWfJ hWf1 hExt1 hInQJ.2.1).2]
  unfold VkAlgRatModel.toRat; rw [vkAlgNumVal_zeroPad, vkAlgNumVal_zeroPad, hN, hD]
  exact (vkReal_rat_dbl_eq (vkReal_rat_valid hInQJ)).trans hQEq

public theorem brep_vkalg_bisect_rat_step_wp (Γ : Env)
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hCopyRat : Γ.Has "brep_vkalg_copy_rat" brepVkAlgCopyRatSpec)
    (hCmp : Γ.Has "brep_vkalg_bi_cmp" brepVkAlgBiCmpSpec)
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    (hEval : Γ.Has "brep_vkalg_poly1_eval_rat_sgn" brepVkAlgPoly1EvalRatSgnSpec) :
    ∀ xs m Q X, brepVkAlgBisectRatStepSpec xs m Q X →
      Func.wp Γ brep_vkalg_bisect_rat_step.body xs m Q X := by
  dsimp [brep_vkalg_bisect_rat_step]
  rintro ⟨arenaPtr, pPtr, loPtr, hiPtr, sloBv, midPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, st, poly, lo, hi, R, hPolyIn, hInLo, hInHi, hm0, hRoR, hQ⟩
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp (fperm% hm0 :
    ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ VkAlgRatAt loPtr lo ⋆
      VkAlgRatAt hiPtr hi ⋆ VkAlgRatSlot midPtr) ⋆ R) m)
  have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ VkAlgRatAt loPtr lo ⋆
      VkAlgRatAt hiPtr hi ⋆ VkAlgRatSlot midPtr ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  have hPRoR := hRoR mR hRm
  have hLimbs0 := vk_prefix12_to_limbs (fperm% (vkAlg_prefix16_open12
    (fperm% hmEq0 : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) m)) : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) m)
  obtain ⟨hWf, hmAr0⟩ := vkAlgArenaLimbsAt_open
    (fperm% hLimbs0 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  obtain ⟨hLdLP0, _, _, hLdTmp0⟩ :=
    vkAlg_arena_hdr_loads (fperm% hmAr0 : (array64 arenaPtr _ ⋆ _) m)
  have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl; have hCap0 := hWf.2.1; have hLLen0 := hWf.2.2.1
  have hArrRo0 := vkAlgU64ArrayAt_to_ro (by omega)
    (fperm% hmAr0 : (VkAlgU64ArrayAt limbsPtr st.limbs ⋆ _) m)
  have hLoRo0 := vkAlgRatAt_to_ro (fperm% hmEq0 : (VkAlgRatAt loPtr lo ⋆ _) m)
  have hHiRo0 := vkAlgRatAt_to_ro (fperm% hmEq0 : (VkAlgRatAt hiPtr hi ⋆ _) m)
  have hI12 := vkAlg_bv64_idx32_k (k := 12#64) (c := 384#64)
  have hI13 := vkAlg_bv64_idx32_k (k := 13#64) (c := 416#64)
  have hI14 := vkAlg_bv64_idx32_k (k := 14#64) (c := 448#64)
  have hLimbs0Hide : VkAlgHide _ := ⟨hLimbs0⟩; clear hm0 hmEq0 hLimbs0 hmAr0
  unfold Func.wp brep_vkalg_bisect_rat_step_body
  sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdTmp0; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdLP0; sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hCmp
  dsimp only [vals, Arg.val, brepVkAlgBiCmpSpec]
  refine ⟨st.limbs, lo.den, hi.den, hArrRo0, hLoRo0.2, hHiRo0.2, hInLo.2.1.2, hInHi.2.1.2, ?_⟩
  apply wp_join_group (ts := [i64]) (P := fun (_, ()) mJ =>
    ∃ (stJ : VkAlgArenaState) (loJ hiJ : VkAlgRatModel),
      stJ.Wf ∧ st.Extends stJ ∧ VkAlgRatInArena stJ loJ ∧ VkAlgRatInArena stJ hiJ ∧
      VkAlgHide (vkAlgRatToReal (loJ.toRat stJ.limbs) = vkAlgRatToReal (lo.toRat st.limbs) ∧
        vkAlgRatToReal (hiJ.toRat stJ.limbs) = vkAlgRatToReal (hi.toRat st.limbs) ∧
        vkAlgNumVal stJ.limbs loJ.den = vkAlgNumVal stJ.limbs hiJ.den) ∧
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stJ ⋆ VkAlgWordSlots tmpPtr 48 ⋆ VkTmp4 tmpPtr ⋆
       VkAlgRatAt loPtr loJ ⋆ VkAlgRatAt hiPtr hiJ ⋆ VkAlgRatSlot midPtr ⋆ Eq mR) mJ)
  · rintro _Jd ⟨_rcJ, ⟨⟩⟩ mJ ⟨stJ, loJ, hiJ, hWfJ, hExtJ, hInLoJ, hInHiJ, hJValH, hmJ⟩
    have hmJSp := vkAlgRatSlot_split (fperm% hmJ : (VkAlgRatSlot midPtr ⋆ _) mJ)
    have hmJHide : VkAlgHide _ := ⟨hmJSp⟩; clear hmJ hmJSp
    sym => fsteps_nogrp; ftactic =>
    apply vk_call_bi_add_chk (hAdd := hAdd) (hInA := hInLoJ.1) (hInB := hInHiJ.1)
    · exact fperm% hmJHide.val
    · exact fun mF hmF =>
        ⟨(vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt loPtr loJ ⋆ _) mF)).1,
         (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt hiPtr hiJ ⋆ _) mF)).1⟩
    · intro st1 m1 hWf1 hExt1 hm1; sym => fsteps_nogrp; ftactic =>
      have hM := vkAlgRatSlot_join (fperm% hm1 :
        (VkAlgNumSlot midPtr ⋆ VkAlgNumSlot (midPtr + 32#64) ⋆ _) m1)
      exact hQ 5#64 st1 m1 vkAlg_statusOk_5 hWf1 (vkAlgArenaExtends_trans hExtJ hExt1)
        (fun h => absurd h (by decide)) (fun _ => vk_bisect_close_err_rats hRm (fperm% hM))
    · intro st1 midN m1 hWf1 hExt1 hInMidN hValMidN hm1
      have hExt01 := vkAlgArenaExtends_trans hExtJ hExt1
      have hInLo1 := (vkAlgRatInArena_extends hWfJ hWf1 hExt1 hInLoJ).1
      have hInHi1 := (vkAlgRatInArena_extends hWfJ hWf1 hExt1 hInHiJ).1
      sym => fsteps_nogrp; ftactic =>
      apply vk_call_bi_add_chk (hAdd := hAdd) (hInA := hInLo1.2.1) (hInB := hInLo1.2.1)
      · exact fperm% hm1
      · intro mF hmF
        let hLR := (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt loPtr loJ ⋆ _) mF)).2
        exact ⟨hLR, hLR⟩
      · intro st2 m2 hWf2 hExt2 hm2; sym => fsteps_nogrp; ftactic =>
        have sM := vkAlgNumAt_to_slot_sep (fperm% hm2 : (VkAlgNumAt midPtr midN ⋆ _) m2)
        have hM := vkAlgRatSlot_join (fperm% sM :
          (VkAlgNumSlot midPtr ⋆ VkAlgNumSlot (midPtr + 32#64) ⋆ _) m2)
        exact hQ 5#64 st2 m2 vkAlg_statusOk_5 hWf2 (vkAlgArenaExtends_trans hExt01 hExt2)
          (fun h => absurd h (by decide)) (fun _ => vk_bisect_close_err_rats hRm (fperm% hM))
      · intro st2 midD m2 hWf2 hExt2 hInMidD hValMidD hm2
        have hExt02 := vkAlgArenaExtends_trans hExt01 hExt2
        have hInLo2 := (vkAlgRatInArena_extends hWf1 hWf2 hExt2 hInLo1).1
        have hInHi2 := (vkAlgRatInArena_extends hWf1 hWf2 hExt2 hInHi1).1
        have hMidDPos := vk_pos_dbl hInLo2.2.1.2 hInMidD.2 hInLo2.2.2.1 hInLo2.2.2.2
          (by rw [hValMidD, (vkAlgNumInArena_extends hWf1 hWf2 hExt2 hInLo1.2.1).2])
        let midM : VkAlgRatModel := ⟨midN, midD⟩
        have hInMid2 : VkAlgRatInArena st2 midM :=
          ⟨(vkAlgNumInArena_extends hWf1 hWf2 hExt2 hInMidN).1, hInMidD, hMidDPos.1, hMidDPos.2⟩
        have hMidValH : VkAlgHide (vkAlgRatToReal (midM.toRat st2.limbs) =
            (vkAlgRatToReal (lo.toRat st.limbs) + vkAlgRatToReal (hi.toRat st.limbs)) /
              (2 : CReal)) :=
          ⟨vk_bisect_mid_val hWfJ hWf1 hWf2 hExt1 hExt2 hInLoJ hInHiJ hInMidN
            hJValH.val.1 hJValH.val.2.1 hJValH.val.2.2 hValMidN hValMidD⟩
        have hm2Hide : VkAlgHide _ := ⟨vkAlg_prefix16_close12 (fperm% (vk_limbs_to_prefix12 (fperm%
          (vk_ratAt_close (fperm% hm2 : (VkAlgNumAt midPtr midN ⋆
            VkAlgNumAt (midPtr + 32#64) midD ⋆ _) m2)))))⟩; clear hm2
        sym => fsteps_nogrp; ftactic =>
        rename_i smPtr bsSm _ _ _ _ done hDone mSm1 hmSm1Eq
        have hmSm1Hide : VkAlgHide _ := ⟨vk_stack8_of_eq_bytes0 hm2Hide.val hmSm1Eq⟩
        have hRetErr : ∀ {rcE : BitVec 64} {stE : VkAlgArenaState} {mE : Mem 64},
            vkAlgStatusOk rcE → rcE ≠ 1#64 → stE.Wf → st.Extends stE →
            (VkSlot8 smPtr ⋆ VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 16 ⋆
             VkAlgRatSlot loPtr ⋆ VkAlgRatSlot hiPtr ⋆ VkAlgRatSlot midPtr ⋆ Eq mR) mE →
            ∃ m', (Eq m' ⋆ region smPtr 8) mE ∧ Q (rcE, ()) m' :=
          fun hRcE hNeE hWfE hExtE hmE => vk_stack8_exit_slot (fperm% hmE : (VkSlot8 smPtr ⋆ _) _)
            fun m' hm' => hQ _ _ m' hRcE hWfE hExtE (fun h => absurd h hNeE)
              (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hm' : (_ ⋆ Eq mR) m')))
        have hRetOk : ∀ {stE : VkAlgArenaState} {loE hiE : VkAlgRatModel} {mE : Mem 64},
            stE.Wf → st.Extends stE → VkAlgRatInArena stE loE → VkAlgRatInArena stE hiE →
            vkAlgBisectStepVal (poly.toIntList st.limbs) (lo.toRat st.limbs) (hi.toRat st.limbs)
              sloBv.toInt (loE.toRat stE.limbs) (hiE.toRat stE.limbs) →
            (VkSlot8 smPtr ⋆ VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 16 ⋆
             VkAlgRatAt loPtr loE ⋆ VkAlgRatAt hiPtr hiE ⋆ VkAlgRatSlot midPtr ⋆ Eq mR) mE →
            done (1#64, ()) mE := fun hWfE hExtE hLoE hHiE hVal hmE => hDone (1#64, ()) _
          (vk_stack8_exit_slot (fperm% hmE : (VkSlot8 smPtr ⋆ _) _) fun m' hm' =>
            hQ 1#64 _ m' vkAlg_statusOk_1 hWfE hExtE (fun _ => ⟨_, _, hLoE, hHiE, hVal, fperm%
              (vkAlg_sep_eq_to_pred hRm (fperm% hm' : (_ ⋆ Eq mR) m'))⟩) (fun h => absurd rfl h))
        (try dsimp only)
        apply vk_call_eval_p16_chk (hEval := hEval)
          (hPolyIn := (vkAlgListNumInArena_extends hWf hWf2 hExt02 hPolyIn).1) (hInX := hInMid2)
        · exact fperm% hmSm1Hide.val
        · exact fun mF hmF => ⟨vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hPRoR,
            vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt midPtr midM ⋆ _) mF)⟩
        · intro rc3 st3 m3 hRc3 hNe3 hWf3 hExt3 hm3; sym => fsteps_nogrp; ftactic =>
          have sL := vkAlgRatAt_to_slot_sep (fperm% (vk_slot8_of_cell
            (fperm% hm3 : (cell64 smPtr 0#64 ⋆ _) m3)) : (VkAlgRatAt loPtr loJ ⋆ _) m3)
          have sM := vkAlgRatAt_to_slot_sep (fperm% (vkAlgRatAt_to_slot_sep
            (fperm% sL : (VkAlgRatAt hiPtr hiJ ⋆ _) m3)) : (VkAlgRatAt midPtr midM ⋆ _) m3)
          exact hRetErr hRc3 hNe3 hWf3 (vkAlgArenaExtends_trans hExt02 hExt3) (fperm% sM)
        · intro st3 m3 hSmC hWf3 hExt3 hm3
          let sm := vkAlgRealSign (vkAlgEvalPoly1Real (poly.toIntList st2.limbs)
            (vkAlgRatToReal (midM.toRat st2.limbs)))
          have hSmEq : sm = vkAlgRealSign (vkAlgEvalPoly1Real (poly.toIntList st.limbs)
              ((vkAlgRatToReal (lo.toRat st.limbs) + vkAlgRatToReal (hi.toRat st.limbs)) /
                (2 : CReal))) := by
            dsimp only [sm]; unfold VkAlgPoly1Model.toIntList
            rw [vkAlgNumVal_map_extends hWf hWf2 hExt02 hPolyIn, hMidValH.val]
          have hExt03 := vkAlgArenaExtends_trans hExt02 hExt3
          have hLdSm : loadVal m3 i64 smPtr = some (BitVec.ofInt 64 sm) :=
            loadVal_cell64 (fperm% hm3 : (cell64 smPtr _ ⋆ _) m3)
          have hInLo3 := (vkAlgRatInArena_extends hWf2 hWf3 hExt3 hInLo2).1
          have hInHi3 := (vkAlgRatInArena_extends hWf2 hWf3 hExt3 hInHi2).1
          have hInMid3 := (vkAlgRatInArena_extends hWf2 hWf3 hExt3 hInMid2).1
          have hm3Hide : VkAlgHide _ :=
            ⟨vk_slot8_of_cell (fperm% hm3 : (cell64 smPtr _ ⋆ _) m3)⟩; clear hm3
          apply wp_join_group (ts := [i64]) (P := fun (_, ()) mF => done (1#64, ()) mF)
          · rintro _Jf ⟨_, ⟨⟩⟩ mF hFin; exact hFin
          intro Jf hJf; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdSm; sym =>
            fsteps_nogrp
            · ftactic =>
              have hSm0 : sm = 0 :=
                (vkReal_bv_ofInt_inj hSmC (Or.inr (Or.inl rfl))).mp (by assumption)
              apply vk_call_copy_rat hCopyRat (fperm% (vkAlgRatAt_to_slot_sep
                (fperm% hm3Hide.val : (VkAlgRatAt loPtr loJ ⋆ _) m3)))
                (fun mF hmF => vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt midPtr midM ⋆ _) mF))
              intro m4 hm4; sym => fsteps_nogrp; ftactic =>
              apply vk_call_copy_rat hCopyRat (fperm% (vkAlgRatAt_to_slot_sep
                (fperm% hm4 : (VkAlgRatAt hiPtr hiJ ⋆ _) m4)))
                (fun mF hmF => vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt midPtr midM ⋆ _) mF))
              intro m5 hm5
              have sM := vkAlgRatAt_to_slot_sep (fperm% hm5 : (VkAlgRatAt midPtr midM ⋆ _) m5)
              have hInMid0 := vkAlgRatInArena_zeroPad hInMid3
              have hMid3 : vkAlgRatToReal ((⟨{ midM.num with pad := 0 },
                  { midM.den with pad := 0 }⟩ : VkAlgRatModel).toRat st3.limbs) =
                  (vkAlgRatToReal (lo.toRat st.limbs) + vkAlgRatToReal (hi.toRat st.limbs)) /
                    (2 : CReal) := by
                rw [vkReal_rat_zeroPad, vkReal_rat_extends hWf2 hWf3 hExt3 hInMid2, hMidValH.val]
              have hStep : vkAlgBisectStepVal (poly.toIntList st.limbs) (lo.toRat st.limbs)
                  (hi.toRat st.limbs) sloBv.toInt
                  ((⟨{ midM.num with pad := 0 }, { midM.den with pad := 0 }⟩ : VkAlgRatModel).toRat
                    st3.limbs)
                  ((⟨{ midM.num with pad := 0 }, { midM.den with pad := 0 }⟩ : VkAlgRatModel).toRat
                    st3.limbs) :=
                ⟨fun _ => ⟨hMid3, hMid3⟩, fun h => absurd (hSmEq.symm.trans hSm0) h,
                  fun h => absurd (hSmEq.symm.trans hSm0) h⟩
              exact hJf (1#64, ()) m5 (hRetOk hWf3 hExt03 hInMid0 hInMid0 hStep (fperm% sM))
            · ftactic =>
              have hSmNe0 : sm ≠ 0 := fun h0 =>
                (by assumption : BitVec.ofInt 64 sm ≠ 0#64) (by rw [h0]; rfl)
              apply wp_join_group (ts := [i64]) (P := fun (_, ()) mF => done (1#64, ()) mF)
              · rintro _Jf2 ⟨x, ⟨⟩⟩ mF hFin; exact hJf (x, ()) mF hFin
              intro Jf2 hJf2; sym => fsteps_nogrp; ftactic =>
              apply vkAlg_wp_load64 hLdSm; sym =>
                fsteps_nogrp
                · ftactic =>
                  have hSmEqSlo : sm = sloBv.toInt := by
                    have hBv : BitVec.ofInt 64 sm = sloBv := by assumption
                    rw [← hBv]; dsimp only [sm]; rcases hSmC with h | h | h <;> (rw [h]; decide)
                  apply vk_call_copy_rat hCopyRat (fperm% (vkAlgRatAt_to_slot_sep
                    (fperm% hm3Hide.val : (VkAlgRatAt loPtr loJ ⋆ _) m3)))
                    (fun mF hmF => vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt midPtr midM ⋆ _) mF))
                  intro m4 hm4
                  have hm4L := vk_prefix12_to_limbs (fperm% (vkAlg_prefix16_open12
                    (fperm% hm4 : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) m4)) :
                    (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) m4)
                  sym => fsteps_nogrp; ftactic =>
                  (try dsimp only); rw [hI12]
                  apply vk_call_bi_add_chk (hAdd := hAdd) (hInA := hInHi3.1) (hInB := hInHi3.1)
                  · exact fperm% hm4L
                  · exact fun mF hmF => let h := (vkAlgRatAt_to_ro
                      (fperm% hmF : (VkAlgRatAt hiPtr hiJ ⋆ _) mF)).1; ⟨h, h⟩
                  · intro st4 m5 hWf4 hExt4 hm5; sym => fsteps_nogrp; ftactic =>
                    have h16 := vkAlg_prefix16_close12 (fperm% (vk_limbs_to_prefix12 (fperm% hm5)))
                    have sL := vkAlgRatAt_to_slot_sep (fperm% h16 : (VkAlgRatAt loPtr _ ⋆ _) m5)
                    have sH := vkAlgRatAt_to_slot_sep (fperm% sL : (VkAlgRatAt hiPtr hiJ ⋆ _) m5)
                    have sM := vkAlgRatAt_to_slot_sep (fperm% sH : (VkAlgRatAt midPtr midM ⋆ _) m5)
                    obtain ⟨m', hSep, hD⟩ := hRetErr vkAlg_statusOk_5 (by decide) hWf4
                      (vkAlgArenaExtends_trans hExt03 hExt4) (fperm% sM)
                    exact ⟨m', hSep, by sym => fsteps_nogrp; ftactic => exact hD⟩
                  · intro st4 hiN2 m5 hWf4 hExt4 hInHiN2 hValHiN2 hm5
                    have hm5S := vkAlgNumAt_to_slot_sep (fperm% (vk_ratAt_open
                      (fperm% hm5 : (VkAlgRatAt hiPtr hiJ ⋆ _) m5)) :
                      (VkAlgNumAt hiPtr hiJ.num ⋆ _) m5)
                    sym => fsteps_nogrp; ftactic =>
                    (try dsimp only); rw [hI12]
                    apply vk_call_copy_num hCopy hm5S (fun mF hmF =>
                      vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 384#64) hiN2 ⋆ _) mF))
                    intro m6 hm6; sym => fsteps_nogrp; ftactic =>
                    apply vk_call_copy_num hCopy (vkAlgNumAt_to_slot_sep
                      (fperm% hm6 : (VkAlgNumAt (hiPtr + 32#64) hiJ.den ⋆ _) m6)) (fun mF hmF =>
                      (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt midPtr midM ⋆ _) mF)).2)
                    intro m7 hm7
                    have hm7H := vk_ratAt_close (fperm% hm7 :
                      (VkAlgNumAt hiPtr { hiN2 with pad := 0 } ⋆
                       VkAlgNumAt (hiPtr + 32#64) { midM.den with pad := 0 } ⋆ _) m7)
                    have sM := vkAlgRatAt_to_slot_sep (fperm% (vkAlgNumAt_to_slot_sep
                      (fperm% hm7H : (VkAlgNumAt (tmpPtr + 384#64) hiN2 ⋆ _) m7)) :
                      (VkAlgRatAt midPtr midM ⋆ _) m7)
                    have h16 := vkAlg_prefix16_close12 (fperm% (vk_limbs_to_prefix12 (fperm% sM)))
                    have hInMid4 := (vkAlgRatInArena_extends hWf3 hWf4 hExt4 hInMid3).1
                    have hMid4 : vkAlgRatToReal ((⟨{ midM.num with pad := 0 },
                        { midM.den with pad := 0 }⟩ : VkAlgRatModel).toRat st4.limbs) =
                        (vkAlgRatToReal (lo.toRat st.limbs) +
                          vkAlgRatToReal (hi.toRat st.limbs)) / (2 : CReal) := by
                      rw [vkReal_rat_zeroPad,
                        vkReal_rat_extends hWf2 hWf4 (vkAlgArenaExtends_trans hExt3 hExt4) hInMid2,
                        hMidValH.val]
                    have hHi4 := vk_bisect_dbl_val hWfJ hWf1 hWf2 hWf3 hWf4 hExt1 hExt2 hExt3 hExt4
                      hInHiJ hInMidD hJValH.val.2.1 hValHiN2 (by
                        rw [hValMidD, (vkAlgNumInArena_extends hWfJ hWf1 hExt1 hInLoJ.2.1).2,
                          hJValH.val.2.2, (vkAlgNumInArena_extends hWfJ hWf1 hExt1 hInHiJ.2.1).2])
                    have hStep : vkAlgBisectStepVal (poly.toIntList st.limbs) (lo.toRat st.limbs)
                        (hi.toRat st.limbs) sloBv.toInt
                        ((⟨{ midM.num with pad := 0 }, { midM.den with pad := 0 }⟩ :
                          VkAlgRatModel).toRat st4.limbs)
                        ((⟨{ hiN2 with pad := 0 }, { midM.den with pad := 0 }⟩ :
                          VkAlgRatModel).toRat st4.limbs) :=
                      ⟨fun h => absurd (hSmEq.trans h) hSmNe0, fun _ _ => ⟨hMid4, hHi4⟩,
                        fun _ h => absurd (hSmEq.symm.trans hSmEqSlo) h⟩
                    exact hJf2 (1#64, ()) m7 (hRetOk (hiE := ⟨{ hiN2 with pad := 0 },
                        { midM.den with pad := 0 }⟩) hWf4 (vkAlgArenaExtends_trans hExt03 hExt4)
                      (vkAlgRatInArena_zeroPad hInMid4) ⟨vkAlgNumInArena_zeroPad hInHiN2,
                        vkAlgNumInArena_zeroPad hInMid4.2.1, hInMid4.2.2.1, hInMid4.2.2.2⟩
                      hStep (fperm% h16))
                · ftactic =>
                  have hSmNeSlo : sm ≠ sloBv.toInt := fun hEq =>
                    (by assumption : BitVec.ofInt 64 sm ≠ sloBv) (by rw [hEq, BitVec.ofInt_toInt])
                  apply vk_call_copy_rat hCopyRat (fperm% (vkAlgRatAt_to_slot_sep
                    (fperm% hm3Hide.val : (VkAlgRatAt hiPtr hiJ ⋆ _) m3)))
                    (fun mF hmF => vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt midPtr midM ⋆ _) mF))
                  intro m4 hm4
                  have hm4L := vk_prefix12_to_limbs (fperm% (vkAlg_prefix16_open12
                    (fperm% hm4 : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) m4)) :
                    (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) m4)
                  sym => fsteps_nogrp; ftactic =>
                  (try dsimp only); rw [hI12]
                  apply vk_call_bi_add_chk (hAdd := hAdd) (hInA := hInLo3.1) (hInB := hInLo3.1)
                  · exact fperm% hm4L
                  · exact fun mF hmF => let h := (vkAlgRatAt_to_ro
                      (fperm% hmF : (VkAlgRatAt loPtr loJ ⋆ _) mF)).1; ⟨h, h⟩
                  · intro st4 m5 hWf4 hExt4 hm5; sym => fsteps_nogrp; ftactic =>
                    have h16 := vkAlg_prefix16_close12 (fperm% (vk_limbs_to_prefix12 (fperm% hm5)))
                    have sL := vkAlgRatAt_to_slot_sep (fperm% h16 : (VkAlgRatAt loPtr loJ ⋆ _) m5)
                    have sH := vkAlgRatAt_to_slot_sep (fperm% sL : (VkAlgRatAt hiPtr _ ⋆ _) m5)
                    have sM := vkAlgRatAt_to_slot_sep (fperm% sH : (VkAlgRatAt midPtr midM ⋆ _) m5)
                    obtain ⟨m', hSep, hD⟩ := hRetErr vkAlg_statusOk_5 (by decide) hWf4
                      (vkAlgArenaExtends_trans hExt03 hExt4) (fperm% sM)
                    exact ⟨m', hSep, by sym => fsteps_nogrp; ftactic => exact hD⟩
                  · intro st4 loN2 m5 hWf4 hExt4 hInLoN2 hValLoN2 hm5
                    have hm5S := vkAlgNumAt_to_slot_sep (fperm% (vk_ratAt_open
                      (fperm% hm5 : (VkAlgRatAt loPtr loJ ⋆ _) m5)) :
                      (VkAlgNumAt loPtr loJ.num ⋆ _) m5)
                    sym => fsteps_nogrp; ftactic =>
                    (try dsimp only); rw [hI12]
                    apply vk_call_copy_num hCopy hm5S (fun mF hmF =>
                      vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 384#64) loN2 ⋆ _) mF))
                    intro m6 hm6; sym => fsteps_nogrp; ftactic =>
                    apply vk_call_copy_num hCopy (vkAlgNumAt_to_slot_sep
                      (fperm% hm6 : (VkAlgNumAt (loPtr + 32#64) loJ.den ⋆ _) m6)) (fun mF hmF =>
                      (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt midPtr midM ⋆ _) mF)).2)
                    intro m7 hm7
                    have hm7L := vk_ratAt_close (fperm% hm7 :
                      (VkAlgNumAt loPtr { loN2 with pad := 0 } ⋆
                       VkAlgNumAt (loPtr + 32#64) { midM.den with pad := 0 } ⋆ _) m7)
                    have sM := vkAlgRatAt_to_slot_sep (fperm% (vkAlgNumAt_to_slot_sep
                      (fperm% hm7L : (VkAlgNumAt (tmpPtr + 384#64) loN2 ⋆ _) m7)) :
                      (VkAlgRatAt midPtr midM ⋆ _) m7)
                    have h16 := vkAlg_prefix16_close12 (fperm% (vk_limbs_to_prefix12 (fperm% sM)))
                    have hInMid4 := (vkAlgRatInArena_extends hWf3 hWf4 hExt4 hInMid3).1
                    have hMid4 : vkAlgRatToReal ((⟨{ midM.num with pad := 0 },
                        { midM.den with pad := 0 }⟩ : VkAlgRatModel).toRat st4.limbs) =
                        (vkAlgRatToReal (lo.toRat st.limbs) +
                          vkAlgRatToReal (hi.toRat st.limbs)) / (2 : CReal) := by
                      rw [vkReal_rat_zeroPad,
                        vkReal_rat_extends hWf2 hWf4 (vkAlgArenaExtends_trans hExt3 hExt4) hInMid2,
                        hMidValH.val]
                    have hLo4 := vk_bisect_dbl_val hWfJ hWf1 hWf2 hWf3 hWf4 hExt1 hExt2 hExt3 hExt4
                      hInLoJ hInMidD hJValH.val.1 hValLoN2 hValMidD
                    have hStep : vkAlgBisectStepVal (poly.toIntList st.limbs) (lo.toRat st.limbs)
                        (hi.toRat st.limbs) sloBv.toInt
                        ((⟨{ loN2 with pad := 0 }, { midM.den with pad := 0 }⟩ :
                          VkAlgRatModel).toRat st4.limbs)
                        ((⟨{ midM.num with pad := 0 }, { midM.den with pad := 0 }⟩ :
                          VkAlgRatModel).toRat st4.limbs) :=
                      ⟨fun h => absurd (hSmEq.trans h) hSmNe0,
                        fun _ h => absurd (hSmEq.trans h) hSmNeSlo, fun _ _ => ⟨hLo4, hMid4⟩⟩
                    exact hJf2 (1#64, ()) m7 (hRetOk (loE := ⟨{ loN2 with pad := 0 },
                        { midM.den with pad := 0 }⟩) hWf4 (vkAlgArenaExtends_trans hExt03 hExt4)
                      ⟨vkAlgNumInArena_zeroPad hInLoN2, vkAlgNumInArena_zeroPad hInMid4.2.1,
                        hInMid4.2.2.1, hInMid4.2.2.2⟩ (vkAlgRatInArena_zeroPad hInMid4)
                      hStep (fperm% h16))
  intro Jd hJd
  sym =>
    fsteps_nogrp
    · ftactic =>
      (try dsimp only); rw [hI12]
      apply vk_call_bi_mul_ret_chk (hMul := hMul) (hInA := hInLo.1) (hInB := hInHi.2.1)
      · exact fperm% hLimbs0Hide.val
      · intro mF hmF
        exact ⟨(vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt loPtr lo ⋆ _) mF)).1,
          (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt hiPtr hi ⋆ _) mF)).2⟩
      · intro st1 m1 hWf1 hExt1 hm1
        exact hQ 5#64 st1 m1 vkAlg_statusOk_5 hWf1 hExt1
          (fun h => absurd h (by decide)) (fun _ => vk_bisect_close_err_rats hRm (fperm% hm1))
      · intro st1 t12 m1 hWf1 hExt1 hInT12 hValT12 hm1
        have hInLo1 := (vkAlgRatInArena_extends hWf hWf1 hExt1 hInLo).1
        have hInHi1 := (vkAlgRatInArena_extends hWf hWf1 hExt1 hInHi).1
        sym => fsteps_nogrp; ftactic =>
        (try dsimp only); rw [hI13]
        apply vk_call_bi_mul_ret_chk (hMul := hMul) (hInA := hInHi1.1) (hInB := hInLo1.2.1)
        · exact fperm% hm1
        · intro mF hmF
          exact ⟨(vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt hiPtr hi ⋆ _) mF)).1,
            (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt loPtr lo ⋆ _) mF)).2⟩
        · intro st2 m2 hWf2 hExt2 hm2
          have s12 := vkAlgNumAt_to_slot_sep
            (fperm% hm2 : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) m2)
          exact hQ 5#64 st2 m2 vkAlg_statusOk_5 hWf2 (vkAlgArenaExtends_trans hExt1 hExt2)
            (fun h => absurd h (by decide)) (fun _ => vk_bisect_close_err_rats hRm (fperm% s12))
        · intro st2 t13 m2 hWf2 hExt2 hInT13 hValT13 hm2
          have hExt02 := vkAlgArenaExtends_trans hExt1 hExt2
          have hInLo2 := (vkAlgRatInArena_extends hWf1 hWf2 hExt2 hInLo1).1
          have hInHi2 := (vkAlgRatInArena_extends hWf1 hWf2 hExt2 hInHi1).1
          sym => fsteps_nogrp; ftactic =>
          (try dsimp only); rw [hI14]
          apply vk_call_bi_mul_ret_chk (hMul := hMul) (hInA := hInLo2.2.1) (hInB := hInHi2.2.1)
          · exact fperm% hm2
          · intro mF hmF
            exact ⟨(vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt loPtr lo ⋆ _) mF)).2,
              (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt hiPtr hi ⋆ _) mF)).2⟩
          · intro st3 m3 hWf3 hExt3 hm3
            have s12 := vkAlgNumAt_to_slot_sep
              (fperm% hm3 : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) m3)
            have s13 := vkAlgNumAt_to_slot_sep
              (fperm% s12 : (VkAlgNumAt (tmpPtr + 416#64) t13 ⋆ _) m3)
            exact hQ 5#64 st3 m3 vkAlg_statusOk_5 hWf3 (vkAlgArenaExtends_trans hExt02 hExt3)
              (fun h => absurd h (by decide)) (fun _ => vk_bisect_close_err_rats hRm (fperm% s13))
          · intro st3 t14 m3 hWf3 hExt3 hInT14 hValT14 hm3
            have hExt03 := vkAlgArenaExtends_trans hExt02 hExt3
            have hInLo3 := (vkAlgRatInArena_extends hWf2 hWf3 hExt3 hInLo2).1
            have hInHi3 := (vkAlgRatInArena_extends hWf2 hWf3 hExt3 hInHi2).1
            have hT14Pos := vk_pos_mul hInLo3.2.1.2 hInHi3.2.1.2 hInT14.2 hInLo3.2.2.1 hInLo3.2.2.2
              hInHi3.2.2.1 hInHi3.2.2.2 (by rw [hValT14,
                (vkAlgNumInArena_extends hWf2 hWf3 hExt3 hInLo2.2.1).2,
                (vkAlgNumInArena_extends hWf2 hWf3 hExt3 hInHi2.2.1).2])
            have hm3H := vk_ratAt_open (fperm% (vk_ratAt_open
              (fperm% hm3 : (VkAlgRatAt loPtr lo ⋆ _) m3)) : (VkAlgRatAt hiPtr hi ⋆ _) m3)
            sym => fsteps_nogrp; ftactic =>
            (try dsimp only); rw [hI12]
            apply vk_call_copy_num hCopy (vkAlgNumAt_to_slot_sep
              (fperm% hm3H : (VkAlgNumAt loPtr lo.num ⋆ _) m3)) (fun mF hmF =>
              vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) mF))
            intro m4 hm4; sym => fsteps_nogrp; ftactic =>
            (try dsimp only); rw [hI14]
            apply vk_call_copy_num hCopy (vkAlgNumAt_to_slot_sep
              (fperm% hm4 : (VkAlgNumAt (loPtr + 32#64) lo.den ⋆ _) m4)) (fun mF hmF =>
              vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) mF))
            intro m5 hm5; sym => fsteps_nogrp; ftactic =>
            (try dsimp only); rw [hI13]
            apply vk_call_copy_num hCopy (vkAlgNumAt_to_slot_sep
              (fperm% hm5 : (VkAlgNumAt hiPtr hi.num ⋆ _) m5)) (fun mF hmF =>
              vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 416#64) t13 ⋆ _) mF))
            intro m6 hm6; sym => fsteps_nogrp; ftactic =>
            (try dsimp only); rw [hI14]
            apply vk_call_copy_num hCopy (vkAlgNumAt_to_slot_sep
              (fperm% hm6 : (VkAlgNumAt (hiPtr + 32#64) hi.den ⋆ _) m6)) (fun mF hmF =>
              vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) mF))
            intro m7 hm7
            have hm7H := vk_ratAt_close (fperm% (vk_ratAt_close (fperm% hm7 :
              (VkAlgNumAt loPtr { t12 with pad := 0 } ⋆
               VkAlgNumAt (loPtr + 32#64) { t14 with pad := 0 } ⋆ _) m7)) :
              (VkAlgNumAt hiPtr { t13 with pad := 0 } ⋆
               VkAlgNumAt (hiPtr + 32#64) { t14 with pad := 0 } ⋆ _) m7)
            have s13 := vkAlgNumAt_to_slot_sep (fperm% (vkAlgNumAt_to_slot_sep
              (fperm% hm7H : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) m7)) :
              (VkAlgNumAt (tmpPtr + 416#64) t13 ⋆ _) m7)
            have s14 := vkAlgNumAt_to_slot_sep
              (fperm% s13 : (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) m7)
            have ⟨hLoE, hHiE⟩ := vk_bisect_common_den_eq hWf hWf1 hWf2 hWf3 hExt1 hExt2 hExt3
              hInLo hInHi hInT12 hInT13 hValT12 hValT13 hValT14
            exact hJd (1#64, ()) m7 ⟨st3, ⟨{ t12 with pad := 0 }, { t14 with pad := 0 }⟩,
              ⟨{ t13 with pad := 0 }, { t14 with pad := 0 }⟩, hWf3, hExt03,
              ⟨vkAlgNumInArena_zeroPad (vkAlgNumInArena_extends hWf1 hWf3
                (vkAlgArenaExtends_trans hExt2 hExt3) hInT12).1,
                vkAlgNumInArena_zeroPad hInT14, hT14Pos.1, hT14Pos.2⟩,
              ⟨vkAlgNumInArena_zeroPad (vkAlgNumInArena_extends hWf2 hWf3 hExt3 hInT13).1,
                vkAlgNumInArena_zeroPad hInT14, hT14Pos.1, hT14Pos.2⟩,
              ⟨hLoE, hHiE, rfl⟩, fperm% s14⟩
    · ftactic =>
      have hDenEq : vkAlgNumVal st.limbs lo.den = vkAlgNumVal st.limbs hi.den := by
        have hS0 : vkAlgIntSign (vkAlgNumVal st.limbs lo.den - vkAlgNumVal st.limbs hi.den) = 0 :=
          (vkReal_bv_ofInt_inj (vk_intSign_cases _) (Or.inr (Or.inl rfl))).mp (by assumption)
        unfold vkAlgIntSign at hS0; split at hS0; · omega
        · split at hS0 <;> omega
      exact ⟨st, lo, hi, hWf, vkAlgArenaExtends_refl st, hInLo, hInHi, ⟨rfl, rfl, hDenEq⟩,
        fperm% hLimbs0Hide.val⟩

/-! ## 2. Function 15: `brep_vkalg_algreal_refine_wp` -/

public theorem brep_vkalg_algreal_refine_wp (Γ : Env)
    (hCopyRat : Γ.Has "brep_vkalg_copy_rat" brepVkAlgCopyRatSpec)
    (hRatCmp : Γ.Has "brep_vkalg_rat_cmp" brepVkAlgRatCmpSpec)
    (hEval : Γ.Has "brep_vkalg_poly1_eval_rat_sgn" brepVkAlgPoly1EvalRatSgnSpec)
    (hBisect : Γ.Has "brep_vkalg_bisect_rat_step" brepVkAlgBisectRatStepSpec) :
    ∀ xs m Q X, brepVkAlgAlgrealRefineSpec xs m Q X →
      Func.wp Γ brep_vkalg_algreal_refine.body xs m Q X := by
  dsimp [brep_vkalg_algreal_refine]
  rintro ⟨arenaPtr, xPtr, stepsBv, scrPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp brep_vkalg_algreal_refine_body
  rcases hSpec with ⟨hNull, hQ3⟩ | ⟨hAP, hXP, hSP, limbsPtr, tmpPtr, cPtr, numsPtr, polysPtr,
      bivsPtr, ratsPtr, nCap, pCap, bCap, rCap, st, poly, lo, hi, R, hm0, hRoR, hQ⟩
  · sym => fsteps_nogrp <;> (ftactic => exact hQ3)
  · obtain ⟨mR, hRm, hmEq0⟩ := vk_sep_split_eq (fperm% hm0 :
      ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ VkAlgRealAt xPtr cPtr st poly lo hi ⋆
        VkAlgWordSlots ratsPtr 8) ⋆ R) m)
    obtain ⟨hArrR, hScrRoR⟩ := hRoR mR hRm
    have hScrRo0 := vkAlgScratchHdrRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hScrRoR
    obtain ⟨mX, mRestX, huX, hdjX, ⟨hInLo, hInHi, hPolyIn, hPLenLe, hPCapLe, hPadLt, hXSep⟩,
      hRestX⟩ := sep_iff.mp (fperm% hmEq0 : (VkAlgRealAt xPtr cPtr st poly lo hi ⋆ _) m)
    have hmOpen0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
        array64 xPtr [cPtr, BitVec.ofNat 64 poly.coeffs.length, BitVec.ofNat 64 poly.cap,
          BitVec.ofNat 64 poly.pad] ⋆
        VkAlgRatAt (xPtr + 32#64) lo ⋆ VkAlgRatAt (xPtr + 96#64) hi ⋆
        VkAlgWordSlots ratsPtr 8 ⋆ Eq mR) m :=
      fperm% (sep_iff.mpr ⟨mX, mRestX, huX, hdjX, hXSep, hRestX⟩)
    have hWf : st.Wf := vk_p16_wf (fperm% hmOpen0 : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) m)
    have hLdPLen : loadVal m i64 (xPtr + 8#64) = some (BitVec.ofNat 64 poly.coeffs.length) := by
      simpa using loadVal_array64 (i := 1) (by simp) (fperm% hmOpen0 : (array64 xPtr _ ⋆ _) m)
    have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl; have hMaxP : vkAlgMaxPoly1Len = 33 := rfl
    have hRGe16 := hScrRoR.2.2.2.2.2.2.1; have hRLeMax := hScrRoR.2.2.2.2.2.2.2.1
    have hR64 := vkAlg_bv64_ofNat_toNat (n := rCap) (by omega)
    have hPL64 := vkAlg_bv64_ofNat_toNat (n := poly.coeffs.length) (by omega)
    have hRetInit : ∀ rc : BitVec 64, vkAlgStatusOk rc → rc ≠ 1#64 → Q (rc, ()) m :=
      fun rc hRc hNe => hQ rc st m hRc hWf (vkAlgArenaExtends_refl st) (fun h => absurd h hNe)
        (fun _ => by
          have sH := vkAlgRatAt_to_slot_sep (fperm% (vkAlgRatAt_to_slot_sep (fperm% hmOpen0 :
            (VkAlgRatAt (xPtr + 32#64) lo ⋆ _) m)) : (VkAlgRatAt (xPtr + 96#64) hi ⋆ _) m)
          exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% (vk_real_to_slots20 (fperm% sH)) :
            (_ ⋆ Eq mR) m)))
    have hmOpenHide : VkAlgHide _ := ⟨hmOpen0⟩; clear hm0 hmEq0 hmOpen0
    sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_load64 hScrRo0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_load64 hLdPLen; sym =>
      fsteps_nogrp
      · ftactic => exact hRetInit 3#64 vkAlg_statusOk_3 (by decide)
      · ftactic =>
        apply vkAlg_wp_load64 hLdPLen; sym =>
          fsteps_nogrp
          · ftactic => exact hRetInit 5#64 vkAlg_statusOk_5 (by decide)
          · ftactic =>
            have hStepsLe : stepsBv.toNat ≤ 256 := by
              have : (256 : BitVec 64).toNat = 256 := rfl; omega
            rename_i sloPtr bs _ _ _ _ done hDone mS1 hmS1Eq
            have hmS1Hide : VkAlgHide _ := ⟨vk_stack8_of_eq_bytes0 hmOpenHide.val hmS1Eq⟩
            let hdr := array64 xPtr [cPtr, BitVec.ofNat 64 poly.coeffs.length,
              BitVec.ofNat 64 poly.cap, BitVec.ofNat 64 poly.pad]
            let pErr := fun (stE : VkAlgArenaState) =>
              VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 16 ⋆ hdr ⋆
              VkAlgRatSlot (xPtr + 32#64) ⋆ VkAlgRatSlot (xPtr + 96#64) ⋆
              VkAlgWordSlots ratsPtr 8 ⋆ Eq mR
            let pOk := fun (stE : VkAlgArenaState) (loE hiE : VkAlgRatModel) =>
              VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 16 ⋆ hdr ⋆
              VkAlgRatAt (xPtr + 32#64) loE ⋆ VkAlgRatAt (xPtr + 96#64) hiE ⋆
              VkAlgWordSlots ratsPtr 8 ⋆ Eq mR
            have hRetErr : ∀ {rcE : BitVec 64} {stE : VkAlgArenaState} {mE : Mem 64},
                vkAlgStatusOk rcE → rcE ≠ 1#64 → stE.Wf → st.Extends stE →
                (VkSlot8 sloPtr ⋆ pErr stE) mE →
                ∃ m', (Eq m' ⋆ region sloPtr 8) mE ∧ Q (rcE, ()) m' :=
              fun hRcE hNeE hWfE hExtE hmE =>
                vk_stack8_exit_slot (fperm% hmE : (VkSlot8 sloPtr ⋆ _) _) fun m' hm' =>
                  hQ _ _ m' hRcE hWfE hExtE (fun h => absurd h hNeE) (fun _ => fperm%
                    (vkAlg_sep_eq_to_pred hRm (fperm% (vk_real_to_slots20 (fperm% hm')) :
                      (_ ⋆ Eq mR) m')))
            have hRetOk : ∀ {stE : VkAlgArenaState} {loE hiE : VkAlgRatModel} {mE : Mem 64},
                stE.Wf → st.Extends stE → VkAlgRatInArena stE loE → VkAlgRatInArena stE hiE →
                (∀ α : CReal,
                  vkAlgIsoBracket (poly.toIntList st.limbs) (lo.toRat st.limbs)
                    (hi.toRat st.limbs) α →
                  vkAlgIsoBracket (poly.toIntList st.limbs) (loE.toRat stE.limbs)
                    (hiE.toRat stE.limbs) α ∧
                  vkAlgRatToReal (lo.toRat st.limbs) ≤ vkAlgRatToReal (loE.toRat stE.limbs) ∧
                  vkAlgRatToReal (hiE.toRat stE.limbs) ≤ vkAlgRatToReal (hi.toRat st.limbs) ∧
                  vkAlgRatToReal (hiE.toRat stE.limbs) - vkAlgRatToReal (loE.toRat stE.limbs) ≤
                    (vkAlgRatToReal (hi.toRat st.limbs) - vkAlgRatToReal (lo.toRat st.limbs)) /
                      vkAlgRealPow (2 : CReal) stepsBv.toNat) →
                (VkSlot8 sloPtr ⋆ pOk stE loE hiE) mE →
                ∃ m', (Eq m' ⋆ region sloPtr 8) mE ∧ Q (1#64, ()) m' :=
              fun hWfE hExtE hLoE hHiE hRef hmE =>
                vk_stack8_exit_slot (fperm% hmE : (VkSlot8 sloPtr ⋆ _) _) fun m' hm' =>
                  hQ 1#64 _ m' vkAlg_statusOk_1 hWfE hExtE (fun _ => ⟨_, _, hStepsLe, hRef, fperm%
                    (vkAlg_sep_eq_to_pred hRm (fperm% (vk_realAt_close hLoE hHiE
                      (vkAlgListNumInArena_extends hWf hWfE hExtE hPolyIn).1
                      hPLenLe hPCapLe hPadLt (fperm% hm')) : (_ ⋆ Eq mR) m'))⟩)
                    (fun h => absurd rfl h)
            (try dsimp only)
            apply vk_call_eval_p16_chk (hEval := hEval) (hPolyIn := hPolyIn) (hInX := hInLo)
            · exact fperm% hmS1Hide.val
            · exact fun mF hmF => ⟨vk_realHdr_to_poly1Ro hPLenLe hPCapLe hPadLt hArrR (fperm% hmF),
                vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (xPtr + 32#64) lo ⋆ _) mF)⟩
            · intro rc1 st1 m1 hRc1 hNe1 hWf1 hExt1 hm1; sym => fsteps_nogrp; ftactic =>
              have sH := vkAlgRatAt_to_slot_sep (fperm% (vkAlgRatAt_to_slot_sep (fperm%
                (vk_slot8_of_cell (fperm% hm1 : (cell64 sloPtr 0#64 ⋆ _) m1)) :
                (VkAlgRatAt (xPtr + 32#64) lo ⋆ _) m1)) : (VkAlgRatAt (xPtr + 96#64) hi ⋆ _) m1)
              exact hRetErr hRc1 hNe1 hWf1 hExt1 (fperm% sH)
            · intro st1 m1 hSloC hWf1 hExt1 hm1
              let slo := vkAlgRealSign (vkAlgEvalPoly1Real (poly.toIntList st.limbs)
                (vkAlgRatToReal (lo.toRat st.limbs)))
              have hScr1 := vkAlgScratchHdrRoAt_lift (fperm% hm1 : (_ ⋆ Eq mR) m1) hScrRoR
              have hm1Hide : VkAlgHide _ := ⟨hm1⟩; clear hm1
              apply vkAlg_wp_load64 hScr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              sym => fsteps_nogrp; ftactic =>
              floop_inv
                (inv := fun (_rcL, it, ()) ml => it.toNat ≤ stepsBv.toNat ∧
                  ∃ (stL : VkAlgArenaState) (loL hiL : VkAlgRatModel),
                    stL.Wf ∧ st.Extends stL ∧ VkAlgRatInArena stL loL ∧ VkAlgRatInArena stL hiL ∧
                    VkAlgHide (VkRealRefineInv (poly.toIntList st.limbs) (lo.toRat st.limbs)
                      (hi.toRat st.limbs) (loL.toRat stL.limbs) (hiL.toRat stL.limbs)
                      slo it.toNat) ∧
                    (cell64 sloPtr (BitVec.ofInt 64 slo) ⋆ pOk stL loL hiL) ml)
                (μ := fun (_, it, ()) => stepsBv.toNat - it.toNat)
              · fjump
                have hInv0 : VkRealRefineInv (poly.toIntList st.limbs) (lo.toRat st.limbs)
                    (hi.toRat st.limbs) (lo.toRat st1.limbs) (hi.toRat st1.limbs) slo 0 := by
                  rw [vkReal_rat_extends hWf hWf1 hExt1 hInLo,
                    vkReal_rat_extends hWf hWf1 hExt1 hInHi]
                  exact vkReal_refine_inv_init rfl
                exact ⟨Nat.zero_le _, st1, lo, hi, hWf1, hExt1,
                  (vkAlgRatInArena_extends hWf hWf1 hExt1 hInLo).1,
                  (vkAlgRatInArena_extends hWf hWf1 hExt1 hInHi).1, ⟨hInv0⟩, fperm% hm1Hide.val⟩
              · rename_i ml ih hItLe stL loL hiL hWfL hExtL hInLoL hInHiL hInvH hmL
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    have hItLt : it.toNat < stepsBv.toNat := by omega
                    have hIt1 : (it + 1).toNat = it.toNat + 1 := by
                      change (it + 1#64).toNat = _; exact vkAlg_bv64_add1_toNat (by omega)
                    rename_i cPtrS bsC _ _ _ _ doneC hDoneC mC1 hmC1Eq
                    have hmC1Hide : VkAlgHide _ := ⟨vk_stack8_of_eq_bytes0 hmL hmC1Eq⟩; clear hmL
                    have hRetCErr : ∀ {rcE : BitVec 64} {stE : VkAlgArenaState} {mE : Mem 64},
                        vkAlgStatusOk rcE → rcE ≠ 1#64 → stE.Wf → st.Extends stE →
                        (VkSlot8 cPtrS ⋆ VkSlot8 sloPtr ⋆ pErr stE) mE →
                        ∃ m', (Eq m' ⋆ region cPtrS 8) mE ∧
                          ∃ m1, (Eq m1 ⋆ region sloPtr 8) m' ∧ Q (rcE, ()) m1 :=
                      fun hRcE hNeE hWfE hExtE hmE => vk_stack8_exit_slot
                        (fperm% hmE : (VkSlot8 cPtrS ⋆ _) _) fun m' hm' =>
                          hRetErr hRcE hNeE hWfE hExtE (fperm% hm')
                    have hRetCOk : ∀ {stE : VkAlgArenaState} {loE hiE : VkAlgRatModel}
                        {mE : Mem 64}, stE.Wf → st.Extends stE →
                        VkAlgRatInArena stE loE → VkAlgRatInArena stE hiE →
                        (∀ α : CReal,
                          vkAlgIsoBracket (poly.toIntList st.limbs) (lo.toRat st.limbs)
                            (hi.toRat st.limbs) α →
                          vkAlgIsoBracket (poly.toIntList st.limbs) (loE.toRat stE.limbs)
                            (hiE.toRat stE.limbs) α ∧
                          vkAlgRatToReal (lo.toRat st.limbs) ≤
                            vkAlgRatToReal (loE.toRat stE.limbs) ∧
                          vkAlgRatToReal (hiE.toRat stE.limbs) ≤
                            vkAlgRatToReal (hi.toRat st.limbs) ∧
                          vkAlgRatToReal (hiE.toRat stE.limbs) -
                            vkAlgRatToReal (loE.toRat stE.limbs) ≤
                            (vkAlgRatToReal (hi.toRat st.limbs) -
                              vkAlgRatToReal (lo.toRat st.limbs)) /
                              vkAlgRealPow (2 : CReal) stepsBv.toNat) →
                        (VkSlot8 cPtrS ⋆ VkSlot8 sloPtr ⋆ pOk stE loE hiE) mE →
                        ∃ m', (Eq m' ⋆ region cPtrS 8) mE ∧
                          ∃ m1, (Eq m1 ⋆ region sloPtr 8) m' ∧ Q (1#64, ()) m1 :=
                      fun hWfE hExtE hLoE hHiE hRef hmE => vk_stack8_exit_slot
                        (fperm% hmE : (VkSlot8 cPtrS ⋆ _) _) fun m' hm' =>
                          hRetOk hWfE hExtE hLoE hHiE hRef (fperm% hm')
                    (try dsimp only)
                    apply vk_call_rat_cmp_p16_chk (hRatCmp := hRatCmp) (hInA := hInLoL)
                      (hInB := hInHiL)
                    · exact fperm% hmC1Hide.val
                    · exact fun mF hmF =>
                        ⟨vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (xPtr + 32#64) loL ⋆ _) mF),
                         vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (xPtr + 96#64) hiL ⋆ _) mF)⟩
                    · intro rc2 st2 m2 hRc2 hNe2 hWf2 hExt2 hm2; sym => fsteps_nogrp; ftactic =>
                      have sH := vkAlgRatAt_to_slot_sep (fperm% (vkAlgRatAt_to_slot_sep (fperm%
                        (vk_slot8_2 (fperm% hm2 : (cell64 cPtrS _ ⋆ cell64 sloPtr _ ⋆ _) m2)) :
                        (VkAlgRatAt (xPtr + 32#64) loL ⋆ _) m2)) :
                        (VkAlgRatAt (xPtr + 96#64) hiL ⋆ _) m2)
                      obtain ⟨m', hSep, hD⟩ := hRetCErr hRc2 hNe2 hWf2
                        (vkAlgArenaExtends_trans hExtL hExt2) (fperm% sH)
                      exact ⟨m', hSep, by sym => fsteps_nogrp; ftactic => exact hD⟩
                    · intro st2 m2 hCvC hWf2 hExt2 hm2
                      let cv := vkAlgRatCmp (loL.toRat stL.limbs) (hiL.toRat stL.limbs)
                      have hExt02 := vkAlgArenaExtends_trans hExtL hExt2
                      have hLdC : loadVal m2 i64 cPtrS = some (BitVec.ofInt 64 cv) :=
                        loadVal_cell64 (fperm% hm2 : (cell64 cPtrS _ ⋆ _) m2)
                      have hLdSlo : loadVal m2 i64 sloPtr = some (BitVec.ofInt 64 slo) :=
                        loadVal_cell64 (fperm% hm2 : (cell64 sloPtr _ ⋆ _) m2)
                      have hInLo2 := (vkAlgRatInArena_extends hWfL hWf2 hExt2 hInLoL).1
                      have hInHi2 := (vkAlgRatInArena_extends hWfL hWf2 hExt2 hInHiL).1
                      have hLo2Ext := vkReal_rat_extends hWfL hWf2 hExt2 hInLoL
                      have hHi2Ext := vkReal_rat_extends hWfL hWf2 hExt2 hInHiL
                      have hm2Hide : VkAlgHide _ :=
                        ⟨vk_slot8_of_cell (fperm% hm2 : (cell64 cPtrS _ ⋆ _) m2)⟩; clear hm2
                      apply vkAlg_wp_load64 hLdC; sym =>
                        fsteps_nogrp
                        · ftactic =>
                          have sH := vkAlgRatAt_to_slot_sep (fperm% (vkAlgRatAt_to_slot_sep (fperm%
                            (vk_slot8_of_cell (fperm% hm2Hide.val : (cell64 sloPtr _ ⋆ _) m2)) :
                            (VkAlgRatAt (xPtr + 32#64) loL ⋆ _) m2)) :
                            (VkAlgRatAt (xPtr + 96#64) hiL ⋆ _) m2)
                          obtain ⟨m', hSep, hD⟩ :=
                            hRetCErr vkAlg_statusOk_6 (by decide) hWf2 hExt02 (fperm% sH)
                          exact ⟨m', hSep, by sym => fsteps_nogrp; ftactic => exact hD⟩
                        · ftactic =>
                          have hNotGt : BitVec.slt 0#64 (BitVec.ofInt 64 cv) = false := by
                            assumption
                          apply vkAlg_wp_load64 hLdC; sym =>
                            fsteps_nogrp
                            · ftactic =>
                              have hCv0 : cv = 0 :=
                                (vkReal_bv_ofInt_inj hCvC (Or.inr (Or.inl rfl))).mp (by assumption)
                              have hEqR := vkReal_ratCmp_eq_real (vkReal_rat_valid hInLoL)
                                (vkReal_rat_valid hInHiL) hCv0
                              have hRef := vkReal_refine_early_eq (steps := stepsBv.toNat)
                                hEqR hInvH.val
                              rw [← hLo2Ext, ← hHi2Ext] at hRef
                              obtain ⟨m', hSep, hD⟩ := hRetCOk hWf2 hExt02 hInLo2 hInHi2 hRef
                                (fperm% (vk_slot8_of_cell (fperm% hm2Hide.val :
                                  (cell64 sloPtr _ ⋆ _) m2)))
                              exact ⟨m', hSep, by sym => fsteps_nogrp; ftactic => exact hD⟩
                            · ftactic =>
                              have hCvNeg : cv = -1 := by
                                have hNe0 : cv ≠ 0 := fun h0 =>
                                  (by assumption : BitVec.ofInt 64 cv ≠ 0#64) (by rw [h0]; rfl)
                                rcases hCvC with h | h | h
                                · exact h
                                · exact absurd h hNe0
                                · exfalso; dsimp only [cv] at hNotGt; rw [h] at hNotGt
                                  exact absurd hNotGt (by decide)
                              have hLtR := vkReal_ratCmp_lt_real (vkReal_rat_valid hInLoL)
                                (vkReal_rat_valid hInHiL) hCvNeg
                              apply vkAlg_wp_load64 hLdSlo; sym =>
                                fsteps_nogrp
                                · ftactic =>
                                  have hSlo0 : slo = 0 := (vkReal_bv_ofInt_inj hSloC
                                    (Or.inr (Or.inl rfl))).mp (by assumption)
                                  apply vk_call_copy_rat hCopyRat (fperm% (vkAlgRatAt_to_slot_sep
                                    (fperm% hm2Hide.val : (VkAlgRatAt (xPtr + 96#64) hiL ⋆ _) m2)))
                                    (fun mF hmF => vkAlgRatAt_to_ro
                                      (fperm% hmF : (VkAlgRatAt (xPtr + 32#64) loL ⋆ _) mF))
                                  intro m3 hm3
                                  have hRef := vkReal_refine_early_slo0 (steps := stepsBv.toNat)
                                    hLtR (hSlo0 ▸ hInvH.val)
                                  have hLoZ : (⟨{ loL.num with pad := 0 },
                                      { loL.den with pad := 0 }⟩ : VkAlgRatModel).toRat st2.limbs =
                                      loL.toRat stL.limbs := by
                                    rw [vkReal_rat_zeroPad, hLo2Ext]
                                  have hRef' : ∀ α : CReal,
                                      vkAlgIsoBracket (poly.toIntList st.limbs) (lo.toRat st.limbs)
                                        (hi.toRat st.limbs) α →
                                      vkAlgIsoBracket (poly.toIntList st.limbs)
                                        (loL.toRat st2.limbs)
                                        ((⟨{ loL.num with pad := 0 }, { loL.den with pad := 0 }⟩ :
                                          VkAlgRatModel).toRat st2.limbs) α ∧
                                      vkAlgRatToReal (lo.toRat st.limbs) ≤
                                        vkAlgRatToReal (loL.toRat st2.limbs) ∧
                                      vkAlgRatToReal ((⟨{ loL.num with pad := 0 },
                                          { loL.den with pad := 0 }⟩ : VkAlgRatModel).toRat
                                            st2.limbs) ≤ vkAlgRatToReal (hi.toRat st.limbs) ∧
                                      vkAlgRatToReal ((⟨{ loL.num with pad := 0 },
                                          { loL.den with pad := 0 }⟩ : VkAlgRatModel).toRat
                                            st2.limbs) - vkAlgRatToReal (loL.toRat st2.limbs) ≤
                                        (vkAlgRatToReal (hi.toRat st.limbs) -
                                          vkAlgRatToReal (lo.toRat st.limbs)) /
                                          vkAlgRealPow (2 : CReal) stepsBv.toNat := by
                                    rw [hLo2Ext, hLoZ]; exact hRef
                                  obtain ⟨m', hSep, hD⟩ := hRetCOk hWf2 hExt02 hInLo2
                                    (vkAlgRatInArena_zeroPad hInLo2) hRef' (fperm% (vk_slot8_of_cell
                                      (fperm% hm3 : (cell64 sloPtr _ ⋆ _) m3)))
                                  exact hDoneC (1000#32, _, _, 1#64, ()) m3
                                    ⟨m', hSep, by sym => fsteps_nogrp; ftactic => exact hD⟩
                                · ftactic =>
                                  apply vkAlg_wp_load64 hLdSlo; sym => fsteps_nogrp; ftactic =>
                                  (try dsimp only); rw [vkAlg_bv64_idx64_k (k := 0#64)
                                    (c := 0#64), BitVec.add_zero]
                                  apply vk_call_bisect_chk (hBisect := hBisect)
                                    (hPolyIn := (vkAlgListNumInArena_extends hWf hWf2
                                      hExt02 hPolyIn).1) (hInLo := hInLo2) (hInHi := hInHi2)
                                  · exact fperm% [VkAlgRatSlot] hm2Hide.val
                                  · exact fun mF hmF => vk_realHdr_to_poly1Ro hPLenLe hPCapLe
                                      hPadLt hArrR (fperm% hmF)
                                  · intro rc3 st3 m3 hRc3 hNe3 hWf3 hExt3 hm3
                                    sym => fsteps_nogrp; ftactic =>
                                    have s0 := vk_slot8_of_cell
                                      (fperm% hm3 : (cell64 sloPtr _ ⋆ _) m3)
                                    obtain ⟨m', hSep, hD⟩ := hRetCErr hRc3 hNe3 hWf3
                                      (vkAlgArenaExtends_trans hExt02 hExt3)
                                      (by dsimp only [pErr]; exact fperm% [VkAlgRatSlot] s0)
                                    exact ⟨m', hSep, by sym => fsteps_nogrp; ftactic => exact hD⟩
                                  · intro st3 lo3 hi3 m3 hWf3 hExt3 hInLo3 hInHi3 hStp hm3
                                    have hSloInt : (BitVec.ofInt 64 slo).toInt = slo := by
                                      dsimp only [slo]
                                      rcases hSloC with h | h | h <;> (rw [h]; decide)
                                    have hP2 : poly.toIntList st2.limbs =
                                        poly.toIntList st.limbs :=
                                      vkAlgNumVal_map_extends hWf hWf2 hExt02 hPolyIn
                                    rw [hSloInt, hP2, hLo2Ext, hHi2Ext] at hStp
                                    have hInvNext := vkReal_refine_inv_step
                                      (vkReal_rat_valid hInLoL) (vkReal_rat_valid hInHiL)
                                      (vkReal_rat_valid hInLo3) (vkReal_rat_valid hInHi3)
                                      hLtR hInvH.val hStp
                                    sym => fsteps_nogrp; ftactic =>
                                    exact vk_stack8_exit_slot
                                      (fperm% hm3 : (VkSlot8 cPtrS ⋆ _) m3) fun m' hm' => by
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic => rw [hIt1]; omega
                                          · ftactic =>
                                            exact ⟨by rw [hIt1]; omega, st3, lo3, hi3, hWf3,
                                              vkAlgArenaExtends_trans hExt02 hExt3, hInLo3,
                                              hInHi3, ⟨by rw [hIt1]; exact hInvNext⟩,
                                              fperm% [VkAlgRatSlot] hm'⟩
                  · ftactic =>
                    have hItEq : it.toNat = stepsBv.toNat := by omega
                    exact hRetOk hWfL hExtL hInLoL hInHiL (hItEq ▸ hInvH.val.2)
                      (fperm% (vk_slot8_of_cell (fperm% hmL : (cell64 sloPtr _ ⋆ _) ml)))

/-! ## 3. Function 16: `brep_vkalg_algreal_cmp_wp` -/

private def VkCmpLoopInv (st stL : VkAlgArenaState) (ra rb : VkAlgRealModel)
    (aloL ahiL bloL bhiL : VkAlgRatModel) (saloV sbloV : Int) : Prop :=
  (∀ α : CReal, vkAlgIsoBracket (ra.poly.toIntList st.limbs) (ra.lo.toRat st.limbs)
    (ra.hi.toRat st.limbs) α →
    vkAlgIsoBracket (ra.poly.toIntList st.limbs) (aloL.toRat stL.limbs)
      (ahiL.toRat stL.limbs) α) ∧
  (∀ β : CReal, vkAlgIsoBracket (rb.poly.toIntList st.limbs) (rb.lo.toRat st.limbs)
    (rb.hi.toRat st.limbs) β →
    vkAlgIsoBracket (rb.poly.toIntList st.limbs) (bloL.toRat stL.limbs)
      (bhiL.toRat stL.limbs) β) ∧
  (vkAlgRatToReal (aloL.toRat stL.limbs) < vkAlgRatToReal (ahiL.toRat stL.limbs) →
    saloV = vkAlgRealSign (vkAlgEvalPoly1Real (ra.poly.toIntList st.limbs)
      (vkAlgRatToReal (aloL.toRat stL.limbs)))) ∧
  (vkAlgRatToReal (bloL.toRat stL.limbs) < vkAlgRatToReal (bhiL.toRat stL.limbs) →
    sbloV = vkAlgRealSign (vkAlgEvalPoly1Real (rb.poly.toIntList st.limbs)
      (vkAlgRatToReal (bloL.toRat stL.limbs))))

private theorem vk_cmp_loop_init {st stJ st7 : VkAlgArenaState} {ra rb : VkAlgRealModel}
    (hWf : st.Wf) (hWfJ : stJ.Wf) (hWf7 : st7.Wf)
    (hExtJ : st.Extends stJ) (hExtJ7 : stJ.Extends st7)
    (hRaLo : VkAlgRatInArena st ra.lo) (hRaHi : VkAlgRatInArena st ra.hi)
    (hRbLo : VkAlgRatInArena st rb.lo) (hRbHi : VkAlgRatInArena st rb.hi)
    (hRaPIn : ∀ n ∈ ra.poly.coeffs, VkAlgNumInArena st n)
    (hRbPIn : ∀ n ∈ rb.poly.coeffs, VkAlgNumInArena st n) :
    let saloV := vkAlgRealSign (vkAlgEvalPoly1Real (ra.poly.toIntList stJ.limbs)
      (vkAlgRatToReal ((⟨{ ra.lo.num with pad := 0 }, { ra.lo.den with pad := 0 }⟩ :
        VkAlgRatModel).toRat stJ.limbs)))
    let sbloV := vkAlgRealSign (vkAlgEvalPoly1Real (rb.poly.toIntList st7.limbs)
      (vkAlgRatToReal ((⟨{ rb.lo.num with pad := 0 }, { rb.lo.den with pad := 0 }⟩ :
        VkAlgRatModel).toRat st7.limbs)))
    VkCmpLoopInv st st7 ra rb
      ⟨{ ra.lo.num with pad := 0 }, { ra.lo.den with pad := 0 }⟩
      ⟨{ ra.hi.num with pad := 0 }, { ra.hi.den with pad := 0 }⟩
      ⟨{ rb.lo.num with pad := 0 }, { rb.lo.den with pad := 0 }⟩
      ⟨{ rb.hi.num with pad := 0 }, { rb.hi.den with pad := 0 }⟩ saloV sbloV := by
  intro saloV sbloV
  have hExt07 := vkAlgArenaExtends_trans hExtJ hExtJ7
  have hAL := vkReal_rat_extends hWf hWf7 hExt07 hRaLo
  have hAH := vkReal_rat_extends hWf hWf7 hExt07 hRaHi
  have hBL := vkReal_rat_extends hWf hWf7 hExt07 hRbLo
  have hBH := vkReal_rat_extends hWf hWf7 hExt07 hRbHi
  refine ⟨fun α h => by rw [vkReal_rat_zeroPad, vkReal_rat_zeroPad, hAL, hAH]; exact h,
    fun β h => by rw [vkReal_rat_zeroPad, vkReal_rat_zeroPad, hBL, hBH]; exact h,
    fun _ => by
      dsimp only [saloV]; unfold VkAlgPoly1Model.toIntList
      rw [vkReal_rat_zeroPad, vkReal_rat_zeroPad, vkAlgNumVal_map_extends hWf hWfJ hExtJ hRaPIn,
        vkReal_rat_extends hWf hWfJ hExtJ hRaLo, hAL],
    fun _ => by
      dsimp only [sbloV]; unfold VkAlgPoly1Model.toIntList
      rw [vkReal_rat_zeroPad, vkAlgNumVal_map_extends hWf hWf7 hExt07 hRbPIn, hBL]⟩

private theorem vk_cmp_a_step {st stL stB stC stJA : VkAlgArenaState} {ra rb : VkAlgRealModel}
    {aloL ahiL bloL bhiL aloJA ahiJA : VkAlgRatModel} {saloV sbloV : Int}
    (hWf : st.Wf) (hWfL : stL.Wf) (hWfB : stB.Wf) (hWfC : stC.Wf) (hWfJA : stJA.Wf)
    (hExtLB : stL.Extends stB) (hExtBC : stB.Extends stC) (hExtCJA : stC.Extends stJA)
    (hExt0C : st.Extends stC)
    (hRaPIn : ∀ n ∈ ra.poly.coeffs, VkAlgNumInArena st n)
    (hInALo : VkAlgRatInArena stL aloL) (hInAHi : VkAlgRatInArena stL ahiL)
    (hInBLo : VkAlgRatInArena stL bloL) (hInBHi : VkAlgRatInArena stL bhiL)
    (hInALoJ : VkAlgRatInArena stJA aloJA) (hInAHiJ : VkAlgRatInArena stJA ahiJA)
    (hCaC : vkAlgRatCmp (aloL.toRat stB.limbs) (ahiL.toRat stB.limbs) = -1 ∨
      vkAlgRatCmp (aloL.toRat stB.limbs) (ahiL.toRat stB.limbs) = 0 ∨
      vkAlgRatCmp (aloL.toRat stB.limbs) (ahiL.toRat stB.limbs) = 1)
    (hInv : VkCmpLoopInv st stL ra rb aloL ahiL bloL bhiL saloV sbloV)
    (hAStep : vkAlgRatCmp (aloL.toRat stB.limbs) (ahiL.toRat stB.limbs) < 0 →
      vkAlgBisectStepVal (ra.poly.toIntList stC.limbs) (aloL.toRat stC.limbs)
        (ahiL.toRat stC.limbs) saloV (aloJA.toRat stJA.limbs) (ahiJA.toRat stJA.limbs))
    (hANo : ¬ vkAlgRatCmp (aloL.toRat stB.limbs) (ahiL.toRat stB.limbs) < 0 →
      aloJA.toRat stJA.limbs = aloL.toRat stC.limbs ∧
      ahiJA.toRat stJA.limbs = ahiL.toRat stC.limbs) :
    (vkAlgRatCmp (aloL.toRat stB.limbs) (ahiL.toRat stB.limbs) = 0 →
      vkAlgRatToReal (aloJA.toRat stJA.limbs) = vkAlgRatToReal (ahiJA.toRat stJA.limbs)) ∧
    (∀ α : CReal, vkAlgIsoBracket (ra.poly.toIntList st.limbs) (ra.lo.toRat st.limbs)
      (ra.hi.toRat st.limbs) α →
      vkAlgIsoBracket (ra.poly.toIntList st.limbs) (aloJA.toRat stJA.limbs)
        (ahiJA.toRat stJA.limbs) α) ∧
    (∀ β : CReal, vkAlgIsoBracket (rb.poly.toIntList st.limbs) (rb.lo.toRat st.limbs)
      (rb.hi.toRat st.limbs) β →
      vkAlgIsoBracket (rb.poly.toIntList st.limbs) (bloL.toRat stJA.limbs)
        (bhiL.toRat stJA.limbs) β) ∧
    (vkAlgRatToReal (aloJA.toRat stJA.limbs) < vkAlgRatToReal (ahiJA.toRat stJA.limbs) →
      saloV = vkAlgRealSign (vkAlgEvalPoly1Real (ra.poly.toIntList st.limbs)
        (vkAlgRatToReal (aloJA.toRat stJA.limbs)))) ∧
    (vkAlgRatToReal (bloL.toRat stJA.limbs) < vkAlgRatToReal (bhiL.toRat stJA.limbs) →
      sbloV = vkAlgRealSign (vkAlgEvalPoly1Real (rb.poly.toIntList st.limbs)
        (vkAlgRatToReal (bloL.toRat stJA.limbs)))) := by
  have hExtLC := vkAlgArenaExtends_trans hExtLB hExtBC
  have hExtLJA := vkAlgArenaExtends_trans hExtLC hExtCJA
  have hALoB := vkReal_rat_extends hWfL hWfB hExtLB hInALo
  have hAHiB := vkReal_rat_extends hWfL hWfB hExtLB hInAHi
  have hALoC := vkReal_rat_extends hWfL hWfC hExtLC hInALo
  have hAHiC := vkReal_rat_extends hWfL hWfC hExtLC hInAHi
  have hBLoJ := vkReal_rat_extends hWfL hWfJA hExtLJA hInBLo
  have hBHiJ := vkReal_rat_extends hWfL hWfJA hExtLJA hInBHi
  have hPaC : ra.poly.toIntList stC.limbs = ra.poly.toIntList st.limbs :=
    vkAlgNumVal_map_extends hWf hWfC hExt0C hRaPIn
  refine ⟨fun h0 => ?_, fun α hA => ?_, fun β hB => by rw [hBLoJ, hBHiJ]; exact hInv.2.1 β hB,
    fun hlt' => ?_, fun hlt' => by rw [hBLoJ, hBHiJ] at hlt'; rw [hBLoJ]; exact hInv.2.2.2 hlt'⟩
  · obtain ⟨h1, h2⟩ := hANo (by omega)
    rw [h1, h2, hALoC, hAHiC]; rw [hALoB, hAHiB] at h0
    exact vkReal_ratCmp_eq_real (vkReal_rat_valid hInALo) (vkReal_rat_valid hInAHi) h0
  · by_cases hlt : vkAlgRatCmp (aloL.toRat stB.limbs) (ahiL.toRat stB.limbs) < 0
    · have h1 : vkAlgRatCmp (aloL.toRat stL.limbs) (ahiL.toRat stL.limbs) = -1 := by
        rw [← hALoB, ← hAHiB]; rcases hCaC with h | h | h <;> omega
      have hltR := vkReal_ratCmp_lt_real (vkReal_rat_valid hInALo) (vkReal_rat_valid hInAHi) h1
      have hStp := hAStep hlt; rw [hPaC, hALoC, hAHiC] at hStp
      exact (vkAlg_bisectStepVal_preserves_iso (vkReal_rat_valid hInALo) (vkReal_rat_valid hInAHi)
        (vkReal_rat_valid hInALoJ) (vkReal_rat_valid hInAHiJ) (hInv.1 α hA)
        (hInv.2.2.1 hltR) hStp).1
    · obtain ⟨h1, h2⟩ := hANo hlt; rw [h1, h2, hALoC, hAHiC]; exact hInv.1 α hA
  · by_cases hlt : vkAlgRatCmp (aloL.toRat stB.limbs) (ahiL.toRat stB.limbs) < 0
    · have h1 : vkAlgRatCmp (aloL.toRat stL.limbs) (ahiL.toRat stL.limbs) = -1 := by
        rw [← hALoB, ← hAHiB]; rcases hCaC with h | h | h <;> omega
      have hltR := vkReal_ratCmp_lt_real (vkReal_rat_valid hInALo) (vkReal_rat_valid hInAHi) h1
      have hStp := hAStep hlt; rw [hPaC, hALoC, hAHiC] at hStp
      dsimp only [vkAlgBisectStepVal] at hStp
      let midR := (vkAlgRatToReal (aloL.toRat stL.limbs) +
        vkAlgRatToReal (ahiL.toRat stL.limbs)) / (2 : CReal)
      by_cases hsm0 : vkAlgRealSign (vkAlgEvalPoly1Real (ra.poly.toIntList st.limbs) midR) = 0
      · obtain ⟨h1, h2⟩ := hStp.1 hsm0; rw [h1, h2] at hlt'; exact absurd rfl hlt'.2
      · by_cases hsmS : vkAlgRealSign (vkAlgEvalPoly1Real (ra.poly.toIntList st.limbs) midR) = saloV
        · obtain ⟨h1, _⟩ := hStp.2.1 hsm0 hsmS; rw [h1]; exact hsmS.symm
        · obtain ⟨h1, _⟩ := hStp.2.2 hsm0 hsmS; rw [h1]; exact hInv.2.2.1 hltR
    · obtain ⟨h1, h2⟩ := hANo hlt
      rw [h1, h2, hALoC, hAHiC] at hlt'; rw [h1, hALoC]; exact hInv.2.2.1 hlt'

private theorem vk_cmp_ov_lo_lift {st st2 st3 st5 : VkAlgArenaState} {ra rb : VkAlgRealModel}
    {ovLo : VkAlgRatModel} (hWf : st.Wf) (hWf2 : st2.Wf) (hWf3 : st3.Wf) (hWf5 : st5.Wf)
    (hExt02 : st.Extends st2) (hExt35 : st3.Extends st5)
    (hRaLo : VkAlgRatInArena st ra.lo) (hRbLo : VkAlgRatInArena st rb.lo)
    (hOvLo : VkAlgRatInArena st3 ovLo)
    (h : vkAlgRatToReal (ra.lo.toRat st2.limbs) ≤ vkAlgRatToReal (ovLo.toRat st3.limbs) ∧
      vkAlgRatToReal (rb.lo.toRat st2.limbs) ≤ vkAlgRatToReal (ovLo.toRat st3.limbs) ∧
      (vkAlgRatToReal (ovLo.toRat st3.limbs) = vkAlgRatToReal (ra.lo.toRat st2.limbs) ∨
       vkAlgRatToReal (ovLo.toRat st3.limbs) = vkAlgRatToReal (rb.lo.toRat st2.limbs))) :
    vkAlgRatToReal (ra.lo.toRat st.limbs) ≤ vkAlgRatToReal (ovLo.toRat st5.limbs) ∧
    vkAlgRatToReal (rb.lo.toRat st.limbs) ≤ vkAlgRatToReal (ovLo.toRat st5.limbs) ∧
    (vkAlgRatToReal (ovLo.toRat st5.limbs) = vkAlgRatToReal (ra.lo.toRat st.limbs) ∨
     vkAlgRatToReal (ovLo.toRat st5.limbs) = vkAlgRatToReal (rb.lo.toRat st.limbs)) := by
  rwa [vkReal_rat_extends hWf hWf2 hExt02 hRaLo, vkReal_rat_extends hWf hWf2 hExt02 hRbLo,
    ← vkReal_rat_extends hWf3 hWf5 hExt35 hOvLo] at h

private theorem vk_cmp_ov_hi_lift {st st3 st4 st5 : VkAlgArenaState} {ra rb : VkAlgRealModel}
    {ovHi : VkAlgRatModel} (hWf : st.Wf) (hWf3 : st3.Wf) (hWf4 : st4.Wf) (hWf5 : st5.Wf)
    (hExt03 : st.Extends st3) (hExt45 : st4.Extends st5)
    (hRaHi : VkAlgRatInArena st ra.hi) (hRbHi : VkAlgRatInArena st rb.hi)
    (hOvHi : VkAlgRatInArena st4 ovHi)
    (h : vkAlgRatToReal (ovHi.toRat st4.limbs) ≤ vkAlgRatToReal (ra.hi.toRat st3.limbs) ∧
      vkAlgRatToReal (ovHi.toRat st4.limbs) ≤ vkAlgRatToReal (rb.hi.toRat st3.limbs) ∧
      (vkAlgRatToReal (ovHi.toRat st4.limbs) = vkAlgRatToReal (ra.hi.toRat st3.limbs) ∨
       vkAlgRatToReal (ovHi.toRat st4.limbs) = vkAlgRatToReal (rb.hi.toRat st3.limbs))) :
    vkAlgRatToReal (ovHi.toRat st5.limbs) ≤ vkAlgRatToReal (ra.hi.toRat st.limbs) ∧
    vkAlgRatToReal (ovHi.toRat st5.limbs) ≤ vkAlgRatToReal (rb.hi.toRat st.limbs) ∧
    (vkAlgRatToReal (ovHi.toRat st5.limbs) = vkAlgRatToReal (ra.hi.toRat st.limbs) ∨
     vkAlgRatToReal (ovHi.toRat st5.limbs) = vkAlgRatToReal (rb.hi.toRat st.limbs)) := by
  rwa [vkReal_rat_extends hWf hWf3 hExt03 hRaHi, vkReal_rat_extends hWf hWf3 hExt03 hRbHi,
    ← vkReal_rat_extends hWf4 hWf5 hExt45 hOvHi] at h

private theorem vk_cmp_gcd_lift {st st4 st5 : VkAlgArenaState} {ra rb : VkAlgRealModel}
    {gCs : List VkAlgNumModel} (hWf : st.Wf) (hWf4 : st4.Wf) (hExt04 : st.Extends st4)
    (hRaPIn : ∀ n ∈ ra.poly.coeffs, VkAlgNumInArena st n)
    (hRbPIn : ∀ n ∈ rb.poly.coeffs, VkAlgNumInArena st n)
    (h : vkAlgPoly1IsGcdQ (ra.poly.toIntList st4.limbs) (rb.poly.toIntList st4.limbs)
      (gCs.map (vkAlgNumVal st5.limbs))) :
    vkAlgPoly1IsGcdQ (ra.poly.toIntList st.limbs) (rb.poly.toIntList st.limbs)
      (gCs.map (vkAlgNumVal st5.limbs)) := by
  unfold VkAlgPoly1Model.toIntList at h ⊢
  rwa [vkAlgNumVal_map_extends hWf hWf4 hExt04 hRaPIn,
    vkAlgNumVal_map_extends hWf hWf4 hExt04 hRbPIn] at h

private theorem vk_cmp_loop_init6 {st stJ st6 st7 : VkAlgArenaState} {ra rb : VkAlgRealModel}
    (hWf : st.Wf) (hWfJ : stJ.Wf) (hWf6 : st6.Wf) (hWf7 : st7.Wf)
    (hExtJ : st.Extends stJ) (hExtJ6 : stJ.Extends st6) (hExt67 : st6.Extends st7)
    (hRaLo : VkAlgRatInArena st ra.lo) (hRaHi : VkAlgRatInArena st ra.hi)
    (hRbLo : VkAlgRatInArena st rb.lo) (hRbHi : VkAlgRatInArena st rb.hi)
    (hRaPIn : ∀ n ∈ ra.poly.coeffs, VkAlgNumInArena st n)
    (hRbPIn : ∀ n ∈ rb.poly.coeffs, VkAlgNumInArena st n) :
    VkCmpLoopInv st st7 ra rb
      ⟨{ ra.lo.num with pad := 0 }, { ra.lo.den with pad := 0 }⟩
      ⟨{ ra.hi.num with pad := 0 }, { ra.hi.den with pad := 0 }⟩
      ⟨{ rb.lo.num with pad := 0 }, { rb.lo.den with pad := 0 }⟩
      ⟨{ rb.hi.num with pad := 0 }, { rb.hi.den with pad := 0 }⟩
      (vkAlgRealSign (vkAlgEvalPoly1Real (ra.poly.toIntList stJ.limbs)
        (vkAlgRatToReal ((⟨{ ra.lo.num with pad := 0 }, { ra.lo.den with pad := 0 }⟩ :
          VkAlgRatModel).toRat stJ.limbs))))
      (vkAlgRealSign (vkAlgEvalPoly1Real (rb.poly.toIntList st6.limbs)
        (vkAlgRatToReal ((⟨{ rb.lo.num with pad := 0 }, { rb.lo.den with pad := 0 }⟩ :
          VkAlgRatModel).toRat st6.limbs)))) := by
  have hExt06 := vkAlgArenaExtends_trans hExtJ hExtJ6
  have hExtJ7 := vkAlgArenaExtends_trans hExtJ6 hExt67
  have hExt07 := vkAlgArenaExtends_trans hExt06 hExt67
  have hEq : vkAlgRealSign (vkAlgEvalPoly1Real (rb.poly.toIntList st6.limbs)
      (vkAlgRatToReal ((⟨{ rb.lo.num with pad := 0 }, { rb.lo.den with pad := 0 }⟩ :
        VkAlgRatModel).toRat st6.limbs))) =
      vkAlgRealSign (vkAlgEvalPoly1Real (rb.poly.toIntList st7.limbs)
      (vkAlgRatToReal ((⟨{ rb.lo.num with pad := 0 }, { rb.lo.den with pad := 0 }⟩ :
        VkAlgRatModel).toRat st7.limbs))) := by
    unfold VkAlgPoly1Model.toIntList
    rw [vkAlgNumVal_map_extends hWf hWf6 hExt06 hRbPIn,
      vkAlgNumVal_map_extends hWf hWf7 hExt07 hRbPIn, vkReal_rat_zeroPad, vkReal_rat_zeroPad,
      vkReal_rat_extends hWf hWf6 hExt06 hRbLo, vkReal_rat_extends hWf hWf7 hExt07 hRbLo]
  rw [hEq]
  exact vk_cmp_loop_init hWf hWfJ hWf7 hExtJ hExtJ7 hRaLo hRaHi hRbLo hRbHi hRaPIn hRbPIn

private theorem vk_cmp_err_ca {arenaPtr cmpOutPtr oldCmp lp tp np pp rp c1Ptr c2Ptr clPtr chPtr
    saloPtr sbloPtr caPtr rcE v1 v2 v3 v4 v5 : BitVec 64} {st stB stE : VkAlgArenaState}
    {ra rb : VkAlgRealModel} {alo ahi blo bhi : VkAlgRatModel} {mS mE : Mem 64} {Q : Post [i64]}
    (hRetCa : VkCmpRet arenaPtr cmpOutPtr oldCmp lp tp np pp rp st ra rb mS
      (VkSlot8 caPtr ⋆ (VkSlot8 sbloPtr ⋆ (VkSlot8 saloPtr ⋆ (VkSlot8 chPtr ⋆
        (VkSlot8 clPtr ⋆ (VkSlot8 c2Ptr ⋆ (VkSlot8 c1Ptr ⋆ emp))))))) Q)
    (hRc : vkAlgStatusOk rcE) (hNe : rcE ≠ 1#64) (hWf : stE.Wf)
    (hExt0B : st.Extends stB) (hExtE : stB.Extends stE)
    (hmE : (VkAlgArenaPrefixAt arenaPtr lp tp stE 16 ⋆ cell64 caPtr v5 ⋆ cell64 saloPtr v3 ⋆
      cell64 sbloPtr v4 ⋆ VkSlot8 chPtr ⋆ VkSlot8 clPtr ⋆ cell64 c2Ptr v2 ⋆ cell64 c1Ptr v1 ⋆
      emp ⋆ cell64 cmpOutPtr oldCmp ⋆ VkCmpScrG np pp rp ⋆ VkAlgRatSlot rp ⋆
      VkAlgRatAt (rp + 384#64) alo ⋆ VkAlgRatAt (rp + 448#64) ahi ⋆
      VkAlgRatAt (rp + 512#64) blo ⋆ VkAlgRatAt (rp + 576#64) bhi ⋆ Eq mS) mE) :
    Q (rcE, ()) mE := by
  have sCa := vk_slot8_of_cell (fperm%
    (vk_cmp_close_s4 rp c1Ptr c2Ptr saloPtr sbloPtr (fperm% hmE)) : (cell64 caPtr _ ⋆ _) mE)
  exact vk_cmpRet_err hRetCa hRc hNe hWf (vkAlgArenaExtends_trans hExt0B hExtE) (fperm% sCa)

private theorem vk_cmp_err_ca_slots {arenaPtr cmpOutPtr oldCmp lp tp np pp rp c1Ptr c2Ptr clPtr
    chPtr saloPtr sbloPtr caPtr rcE v1 v2 v3 v4 v5 : BitVec 64} {st stC stE : VkAlgArenaState}
    {ra rb : VkAlgRealModel} {blo bhi : VkAlgRatModel} {mS mE : Mem 64} {Q : Post [i64]}
    (hRetCa : VkCmpRet arenaPtr cmpOutPtr oldCmp lp tp np pp rp st ra rb mS
      (VkSlot8 caPtr ⋆ (VkSlot8 sbloPtr ⋆ (VkSlot8 saloPtr ⋆ (VkSlot8 chPtr ⋆
        (VkSlot8 clPtr ⋆ (VkSlot8 c2Ptr ⋆ (VkSlot8 c1Ptr ⋆ emp))))))) Q)
    (hRc : vkAlgStatusOk rcE) (hNe : rcE ≠ 1#64) (hWf : stE.Wf)
    (hExt0C : st.Extends stC) (hExtE : stC.Extends stE)
    (hmE : (VkAlgArenaPrefixAt arenaPtr lp tp stE 16 ⋆ cell64 caPtr v5 ⋆ cell64 saloPtr v3 ⋆
      cell64 sbloPtr v4 ⋆ VkSlot8 chPtr ⋆ VkSlot8 clPtr ⋆ cell64 c2Ptr v2 ⋆ cell64 c1Ptr v1 ⋆
      emp ⋆ cell64 cmpOutPtr oldCmp ⋆ VkCmpScrG np pp rp ⋆ VkAlgRatSlot rp ⋆
      VkAlgRatSlot (rp + 384#64) ⋆ VkAlgRatSlot (rp + 448#64) ⋆
      VkAlgRatAt (rp + 512#64) blo ⋆ VkAlgRatAt (rp + 576#64) bhi ⋆ Eq mS) mE) :
    Q (rcE, ()) mE := by
  have s9 := vkAlgRatAt_to_slot_sep (fperm% (vkAlgRatAt_to_slot_sep (fperm% hmE :
    (VkAlgRatAt (rp + 512#64) blo ⋆ _) mE)) : (VkAlgRatAt (rp + 576#64) bhi ⋆ _) mE)
  have sCa := vk_slot8_of_cell (fperm% (vk_cmp_close_s4_slots rp c1Ptr c2Ptr saloPtr sbloPtr
    (fperm% s9)) : (cell64 caPtr _ ⋆ _) mE)
  exact vk_cmpRet_err hRetCa hRc hNe hWf (vkAlgArenaExtends_trans hExt0C hExtE) (fperm% sCa)

private theorem vk_cmp_err_ov_lo {arenaPtr cmpOutPtr oldCmp lp tp np pp rp c1Ptr c2Ptr clPtr
    rc3 v1 v2 : BitVec 64} {st st2 st3 : VkAlgArenaState} {ra rb : VkAlgRealModel}
    {mS m3 : Mem 64} {Q : Post [i64]}
    (hRetL : VkCmpRet arenaPtr cmpOutPtr oldCmp lp tp np pp rp st ra rb mS
      (VkSlot8 clPtr ⋆ (VkSlot8 c2Ptr ⋆ (VkSlot8 c1Ptr ⋆ emp))) Q)
    (hRc : vkAlgStatusOk rc3) (hNe : rc3 ≠ 1#64) (hWf3 : st3.Wf)
    (hExt02 : st.Extends st2) (hExt3 : st2.Extends st3)
    (hm3 : (VkAlgArenaPrefixAt arenaPtr lp tp st3 16 ⋆ VkSlot8 clPtr ⋆
      VkAlgRatSlot (rp + 256#64) ⋆ cell64 c2Ptr v2 ⋆ cell64 c1Ptr v1 ⋆ emp ⋆
      cell64 cmpOutPtr oldCmp ⋆ VkAlgWordSlots np (4 * 396) ⋆
      VkAlgWordSlots (np + BitVec.ofNat 64 (32 * 396)) (4 * 33) ⋆ VkAlgWordSlots pp (4 * 12) ⋆
      VkAlgWordSlots (pp + 384#64) 4 ⋆ VkAlgRatSlot (rp + 320#64) ⋆ VkCmpScrLoop rp ⋆ Eq mS) m3) :
    Q (rc3, ()) m3 :=
  vk_cmpRet_err hRetL hRc hNe hWf3 (vkAlgArenaExtends_trans hExt02 hExt3) (fperm% (vk_slot8_2
    (fperm% (vk_cmp_scrG_close (fperm% hm3)) : (cell64 c1Ptr _ ⋆ cell64 c2Ptr _ ⋆ _) m3)))

private theorem vk_cmp_err_ov_hi {arenaPtr cmpOutPtr oldCmp lp tp np pp rp c1Ptr c2Ptr clPtr chPtr
    rc4 v1 v2 : BitVec 64} {st st3 st4 : VkAlgArenaState} {ra rb : VkAlgRealModel}
    {ovLo : VkAlgRatModel} {mS m4 : Mem 64} {Q : Post [i64]}
    (hRetH : VkCmpRet arenaPtr cmpOutPtr oldCmp lp tp np pp rp st ra rb mS
      (VkSlot8 chPtr ⋆ (VkSlot8 clPtr ⋆ (VkSlot8 c2Ptr ⋆ (VkSlot8 c1Ptr ⋆ emp)))) Q)
    (hRc : vkAlgStatusOk rc4) (hNe : rc4 ≠ 1#64) (hWf4 : st4.Wf)
    (hExt03 : st.Extends st3) (hExt4 : st3.Extends st4)
    (hm4 : (VkAlgArenaPrefixAt arenaPtr lp tp st4 16 ⋆ VkSlot8 chPtr ⋆
      VkAlgRatSlot (rp + 320#64) ⋆ VkSlot8 clPtr ⋆ VkAlgRatAt (rp + 256#64) ovLo ⋆
      cell64 c2Ptr v2 ⋆ cell64 c1Ptr v1 ⋆ emp ⋆ cell64 cmpOutPtr oldCmp ⋆
      VkAlgWordSlots np (4 * 396) ⋆ VkAlgWordSlots (np + BitVec.ofNat 64 (32 * 396)) (4 * 33) ⋆
      VkAlgWordSlots pp (4 * 12) ⋆ VkAlgWordSlots (pp + 384#64) 4 ⋆ VkCmpScrLoop rp ⋆ Eq mS) m4) :
    Q (rc4, ()) m4 := by
  have sLo := vkAlgRatAt_to_slot_sep (fperm% hm4 : (VkAlgRatAt (rp + 256#64) ovLo ⋆ _) m4)
  exact vk_cmpRet_err hRetH hRc hNe hWf4 (vkAlgArenaExtends_trans hExt03 hExt4) (fperm% (vk_slot8_2
    (fperm% (vk_cmp_scrG_close (fperm% sLo)) : (cell64 c1Ptr _ ⋆ cell64 c2Ptr _ ⋆ _) m4)))

private abbrev VkCmpLoopHeap (arenaPtr cmpOutPtr oldCmp lp tp np pp rp c1Ptr c2Ptr clPtr chPtr
    saloPtr sbloPtr : BitVec 64) (saloV sbloV : Int) (stL : VkAlgArenaState)
    (aloL ahiL bloL bhiL : VkAlgRatModel) (c1L c2L : BitVec 64) (mS : Mem 64) : Mem 64 → Prop :=
  cell64 sbloPtr (BitVec.ofInt 64 sbloV) ⋆ cell64 saloPtr (BitVec.ofInt 64 saloV) ⋆
  VkSlot8 chPtr ⋆ VkSlot8 clPtr ⋆ cell64 c2Ptr c2L ⋆ cell64 c1Ptr c1L ⋆ emp ⋆
  VkAlgArenaPrefixAt arenaPtr lp tp stL 16 ⋆ cell64 cmpOutPtr oldCmp ⋆ VkCmpScrG np pp rp ⋆
  VkAlgRatSlot rp ⋆ VkAlgRatAt (rp + 384#64) aloL ⋆ VkAlgRatAt (rp + 448#64) ahiL ⋆
  VkAlgRatAt (rp + 512#64) bloL ⋆ VkAlgRatAt (rp + 576#64) bhiL ⋆ Eq mS

private theorem vk_cmp_copy4_wp {Γ : Env}
    (hCopyRat : Γ.Has "brep_vkalg_copy_rat" brepVkAlgCopyRatSpec)
    {aPtr bPtr rp : BitVec 64} {ra rb : VkAlgRealModel} {mS mJ : Mem 64} {F : Mem 64 → Prop}
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (hAS : VkAlgRealRoAt aPtr ra mS) (hBS : VkAlgRealRoAt bPtr rb mS)
    (hmJ : (VkAlgRatSlot (rp + 384#64) ⋆ VkAlgRatSlot (rp + 448#64) ⋆
      VkAlgRatSlot (rp + 512#64) ⋆ VkAlgRatSlot (rp + 576#64) ⋆ F ⋆ Eq mS) mJ)
    (hCont : ∀ m4,
      (VkAlgRatAt (rp + 384#64) ⟨{ ra.lo.num with pad := 0 }, { ra.lo.den with pad := 0 }⟩ ⋆
       VkAlgRatAt (rp + 448#64) ⟨{ ra.hi.num with pad := 0 }, { ra.hi.den with pad := 0 }⟩ ⋆
       VkAlgRatAt (rp + 512#64) ⟨{ rb.lo.num with pad := 0 }, { rb.lo.den with pad := 0 }⟩ ⋆
       VkAlgRatAt (rp + 576#64) ⟨{ rb.hi.num with pad := 0 }, { rb.hi.den with pad := 0 }⟩ ⋆
       F ⋆ Eq mS) m4 → wp Γ Q X k m4) :
    wp Γ Q X (Expr.let_ (op2 (OpCode.add i64) (Arg.var aPtr) (Arg.imm 32#64)) fun p1 =>
      Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_rat"
        (Arg.var (rp + 384#64), Arg.var p1.fst, ()) fun _ =>
      Expr.let_ (op2 (OpCode.add i64) (Arg.var aPtr) (Arg.imm 96#64)) fun p2 =>
      Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_rat"
        (Arg.var (rp + 448#64), Arg.var p2.fst, ()) fun _ =>
      Expr.let_ (op2 (OpCode.add i64) (Arg.var bPtr) (Arg.imm 32#64)) fun p3 =>
      Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_rat"
        (Arg.var (rp + 512#64), Arg.var p3.fst, ()) fun _ =>
      Expr.let_ (op2 (OpCode.add i64) (Arg.var bPtr) (Arg.imm 96#64)) fun p4 =>
      Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_rat"
        (Arg.var (rp + 576#64), Arg.var p4.fst, ()) fun _ => k) mJ := by
  sym => fsteps_nogrp; ftactic =>
  apply vk_call_copy_rat (hCopyRat := hCopyRat)
    (hm := (fperm% hmJ : (VkAlgRatSlot (rp + 384#64) ⋆ _) mJ))
    (hRoR := fun mF hmF => (vkAlgRealRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hAS).2.1)
  intro m1 hm1; sym => fsteps_nogrp; ftactic =>
  apply vk_call_copy_rat (hCopyRat := hCopyRat)
    (hm := (fperm% hm1 : (VkAlgRatSlot (rp + 448#64) ⋆ _) m1))
    (hRoR := fun mF hmF => (vkAlgRealRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hAS).2.2)
  intro m2 hm2; sym => fsteps_nogrp; ftactic =>
  apply vk_call_copy_rat (hCopyRat := hCopyRat)
    (hm := (fperm% hm2 : (VkAlgRatSlot (rp + 512#64) ⋆ _) m2))
    (hRoR := fun mF hmF => (vkAlgRealRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hBS).2.1)
  intro m3 hm3; sym => fsteps_nogrp; ftactic =>
  apply vk_call_copy_rat (hCopyRat := hCopyRat)
    (hm := (fperm% hm3 : (VkAlgRatSlot (rp + 576#64) ⋆ _) m3))
    (hRoR := fun mF hmF => (vkAlgRealRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hBS).2.2)
  intro m4 hm4; exact hCont m4 (fperm% hm4)

public theorem brep_vkalg_algreal_cmp_wp (Γ : Env)
    (hCopyRat : Γ.Has "brep_vkalg_copy_rat" brepVkAlgCopyRatSpec)
    (hRatCmp : Γ.Has "brep_vkalg_rat_cmp" brepVkAlgRatCmpSpec)
    (hEval : Γ.Has "brep_vkalg_poly1_eval_rat_sgn" brepVkAlgPoly1EvalRatSgnSpec)
    (hGcd : Γ.Has "brep_vkalg_poly1_gcd_prs" brepVkAlgPoly1GcdPrsSpec)
    (hSturm : Γ.Has "brep_vkalg_poly1_sturm_count" brepVkAlgPoly1SturmCountSpec)
    (hBisect : Γ.Has "brep_vkalg_bisect_rat_step" brepVkAlgBisectRatStepSpec) :
    ∀ xs m Q X, brepVkAlgAlgrealCmpSpec xs m Q X →
      Func.wp Γ brep_vkalg_algreal_cmp.body xs m Q X := by
  dsimp [brep_vkalg_algreal_cmp]
  rintro ⟨arenaPtr, aPtr, bPtr, cmpOutPtr, scrPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp brep_vkalg_algreal_cmp_body
  rcases hSpec with ⟨hNull, hQ3⟩ | ⟨hAP, hAaP, hAbP, hCP, hSP, st, ra, rb, oldCmp, R,
      hRaPIn, hRaLoIn, hRaHiIn, hRbPIn, hRbLoIn, hRbHiIn, hm0, hRoR, hQ⟩
  · sym => fsteps_nogrp <;> (ftactic => exact hQ3)
  · obtain ⟨lp, tp, np, pp, bp, rp, nc, pc, bc, rcC, mS, hWf, hN1, hN2, hP1, hP2, hB1, hB2,
      hR1, hR2, hScrS, hAS, hBS, hmEq0, hRet0⟩ := vk_cmp_open0 hm0 hRoR hQ
    obtain ⟨_, hLdNC0, _, hLdPC0, _, hLdRC0⟩ :=
      vk_scr_loads (vkAlgScratchHdrRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mS) m) hScrS)
    have hA0 := vkAlgRealRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mS) m) hAS
    have hB0 := vkAlgRealRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mS) m) hBS
    have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl; have hMaxP : vkAlgMaxPoly1Len = 33 := rfl
    have hN64 := vkAlg_bv64_ofNat_toNat (n := nc) (by omega)
    have hP64 := vkAlg_bv64_ofNat_toNat (n := pc) (by omega)
    have hR64 := vkAlg_bv64_ofNat_toNat (n := rcC) (by omega)
    have hI12 := vkAlg_bv64_idx32_k (k := 12#64) (c := 384#64)
    have hI396 := vkAlg_bv64_idx32_k (k := 396#64) (c := BitVec.ofNat 64 (32 * 396))
    let i6 (k c : BitVec 64) (h : k * 64#64 = c) := vkAlg_bv64_idx64_k (k := k) (c := c) (h := h)
    have hR0 := i6 0#64 0#64 rfl; have hR4 := i6 4#64 256#64 rfl; have hR5 := i6 5#64 320#64 rfl
    have hR6 := i6 6#64 384#64 rfl; have hR7 := i6 7#64 448#64 rfl; have hR8 := i6 8#64 512#64 rfl
    have hR9 := i6 9#64 576#64 rfl
    have hmEqHide : VkAlgHide _ := ⟨hmEq0⟩; clear hm0 hmEq0
    sym =>
    fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdNC0
    fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdPC0
    fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdRC0
    fsteps_nogrp; ftactic =>
    rcases hA0.1 with ⟨_, _, _, _, _, hLdALen, _, _, _, _⟩
    rcases hB0.1 with ⟨_, _, _, _, _, hLdBLen, _, _, _, _⟩
    apply vkAlg_wp_load64 hLdALen; sym =>
      fsteps_nogrp
      · ftactic =>
          exact vk_cmpRet_err hRet0 vkAlg_statusOk_3 (by decide) hWf
            (vkAlgArenaExtends_refl st) hmEqHide.val
      · ftactic =>
        apply vkAlg_wp_load64 hLdBLen; sym =>
          fsteps_nogrp
          · ftactic =>
              exact vk_cmpRet_err hRet0 vkAlg_statusOk_3 (by decide) hWf
                (vkAlgArenaExtends_refl st) hmEqHide.val
          · ftactic =>
            rename_i c1Ptr bs1 _ _ _ _ done1 hDone1 m1a hm1Eq
            have hRet1 := vk_cmpRet_push (p := c1Ptr) hRet0
            have hDoneRet1 := vk_cmpRet_done hRet1 hDone1
            have hm1aHide : VkAlgHide _ := ⟨vk_stack8_of_eq_bytes0 hmEqHide.val hm1Eq⟩
            (try dsimp only)
            apply vk_cmp_early_rat_chk (hRatCmp := hRatCmp) (hIn1 := hRaHiIn) (hIn2 := hRbLoIn)
            · exact fperm% hm1aHide.val
            · exact fun mF hmF => ⟨(vkAlgRealRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hAS).2.2,
                (vkAlgRealRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hBS).2.1⟩
            · intro rc1 st1 m1 hRc1 hNe1 hWf1 hExt1 hm1; sym => fsteps_nogrp; ftactic =>
              exact vk_cmpRet_err hRet1 hRc1 hNe1 hWf1 hExt1
                (fperm% (vk_slot8_of_cell (fperm% hm1 : (cell64 c1Ptr _ ⋆ _) m1)))
            · intro st1 m1 hWf1 hExt1 hSep1 hm1
              obtain ⟨okW, hmW⟩ := store_cell64 (BitVec.ofInt 64 (-1))
                (fperm% hm1 : (cell64 cmpOutPtr oldCmp ⋆ _) m1)
              have hmWHide : VkAlgHide _ := ⟨hmW⟩; clear hm1 hmW; sym => fsteps_nogrp; ftactic =>
              rw [vkAlg_bv64_neg1_eq]; apply vkAlg_wp_store64 okW; sym => fsteps_nogrp; ftactic =>
              exact vk_cmpRet_ok hRet1 (Or.inl rfl) (vkReal_cmp_lt_of_sep hSep1) hWf1 hExt1
                (fperm% (vk_slot8_of_cell (fperm% hmWHide.val : (cell64 c1Ptr _ ⋆ _) _)))
            · intro st1 m1 hWf1 hExt1 hNotSep1 hm1
              have hNotSep1H : VkAlgHide _ := ⟨hNotSep1⟩; have hm1Hide : VkAlgHide _ := ⟨hm1⟩
              clear hNotSep1 hm1; sym => fsteps_nogrp; ftactic =>
              rename_i c2Ptr bs2 _ _ _ _ done2 hDone2 m2a hm2Eq
              have hRet2 := vk_cmpRet_push (p := c2Ptr) hDoneRet1
              have hDoneRet2 := vk_cmpRet_done hRet2 hDone2
              have hm2aHide : VkAlgHide _ := ⟨vk_stack8_of_eq_bytes0 hm1Hide.val hm2Eq⟩
              (try dsimp only)
              apply vk_cmp_early_rat_chk (hRatCmp := hRatCmp)
                (hIn1 := (vkAlgRatInArena_extends hWf hWf1 hExt1 hRbHiIn).1)
                (hIn2 := (vkAlgRatInArena_extends hWf hWf1 hExt1 hRaLoIn).1)
              · exact fperm% hm2aHide.val
              · exact fun mF hmF => ⟨(vkAlgRealRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hBS).2.2,
                  (vkAlgRealRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hAS).2.1⟩
              · intro rc2 st2 m2 hRc2 hNe2 hWf2 hExt2 hm2; sym => fsteps_nogrp; ftactic =>
                exact vk_cmpRet_err hRet2 hRc2 hNe2 hWf2 (vkAlgArenaExtends_trans hExt1 hExt2)
                  (fperm% (vk_slot8_2 (fperm% hm2 : (cell64 c1Ptr _ ⋆ cell64 c2Ptr _ ⋆ _) m2)))
              · intro st2 m2 hWf2 hExt2 hSep2 hm2
                rw [vkReal_rat_extends hWf hWf1 hExt1 hRbHiIn,
                  vkReal_rat_extends hWf hWf1 hExt1 hRaLoIn] at hSep2
                obtain ⟨okW, hmW⟩ := vk_store_cmp_imm 1#64 (c := 1) (by decide)
                  (fperm% hm2 : (cell64 cmpOutPtr oldCmp ⋆ _) m2)
                have hmWHide : VkAlgHide _ := ⟨hmW⟩; clear hm2 hmW
                apply vkAlg_wp_store64_imm okW; sym => fsteps_nogrp; ftactic =>
                exact vk_cmpRet_ok hRet2 (Or.inr (Or.inr rfl)) (vkReal_cmp_gt_of_sep hSep2) hWf2
                  (vkAlgArenaExtends_trans hExt1 hExt2) (fperm% (vk_slot8_2
                    (fperm% hmWHide.val : (cell64 c1Ptr _ ⋆ cell64 c2Ptr _ ⋆ _) _)))
              · intro st2 m2 hWf2 hExt2 hNotSep2 hm2
                rw [vkReal_rat_extends hWf hWf1 hExt1 hRbHiIn,
                  vkReal_rat_extends hWf hWf1 hExt1 hRaLoIn] at hNotSep2
                have hNotSep2H : VkAlgHide _ := ⟨hNotSep2⟩; have hm2Hide : VkAlgHide _ := ⟨hm2⟩
                have hExt02 := vkAlgArenaExtends_trans hExt1 hExt2
                have hScr2 := vk_scr_loads
                  (vkAlgScratchHdrRoAt_lift (fperm% hm2 : (_ ⋆ Eq mS) m2) hScrS)
                clear hNotSep2 hm2
                sym =>
                fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hScr2.2.2.2.2.1
                fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hScr2.2.2.2.2.1
                fsteps_nogrp; ftactic =>
                rename_i clPtr bsL _ _ _ _ doneL hDoneL mLa hmLEq
                have hRetL := vk_cmpRet_push (p := clPtr) hDoneRet2
                have hDoneRetL := vk_cmpRet_done hRetL hDoneL
                have hmLaHide : VkAlgHide _ := ⟨vk_cmp_scrG_open (fperm%
                  (vk_stack8_of_eq_bytes0 hm2Hide.val hmLEq) : (VkCmpScrG np pp rp ⋆ _) mLa)⟩
                (try dsimp only); rw [hR4]
                apply vk_cmp_ov_minmax (hRatCmp := hRatCmp) (hCopyRat := hCopyRat) (aBase := aPtr)
                  (bBase := bPtr) (off := 32#64)
                  (hInA := (vkAlgRatInArena_extends hWf hWf2 hExt02 hRaLoIn).1)
                  (hInB := (vkAlgRatInArena_extends hWf hWf2 hExt02 hRbLoIn).1)
                · exact fperm% hmLaHide.val
                · exact fun mF hmF => ⟨(vkAlgRealRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hAS).2.1,
                    (vkAlgRealRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hBS).2.1⟩
                · intro rc3 st3 m3 hRc3 hNe3 hWf3 hExt3 hm3
                  exact vk_cmp_err_ov_lo hDoneRetL hRc3 hNe3 hWf3 hExt02 hExt3 (fperm% hm3)
                · intro st3 ovLo m3 hWf3 hExt3 hInOvLo hOvLoGe _ hm3
                  have hExt03 := vkAlgArenaExtends_trans hExt02 hExt3
                  have hOvLoH : VkAlgHide _ := ⟨hOvLoGe rfl⟩; have hm3Hide : VkAlgHide _ := ⟨hm3⟩
                  clear hm3 hOvLoGe; sym => fsteps_nogrp; ftactic =>
                  rename_i chPtr bsH _ _ _ _ doneH hDoneH mHa hmHEq
                  have hRetH := vk_cmpRet_push (p := chPtr) hDoneRetL
                  have hDoneRetH := vk_cmpRet_done hRetH hDoneH
                  have hmHaHide : VkAlgHide _ := ⟨vk_stack8_of_eq_bytes0 hm3Hide.val hmHEq⟩
                  (try dsimp only); rw [hR5]
                  apply vk_cmp_ov_minmax (hRatCmp := hRatCmp) (hCopyRat := hCopyRat) (aBase := aPtr)
                    (bBase := bPtr) (off := 96#64)
                    (hInA := (vkAlgRatInArena_extends hWf hWf3 hExt03 hRaHiIn).1)
                    (hInB := (vkAlgRatInArena_extends hWf hWf3 hExt03 hRbHiIn).1)
                  · exact fperm% hmHaHide.val
                  · exact fun mF hmF => ⟨(vkAlgRealRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hAS).2.2,
                      (vkAlgRealRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hBS).2.2⟩
                  · intro rc4 st4 m4 hRc4 hNe4 hWf4 hExt4 hm4
                    exact vk_cmp_err_ov_hi hDoneRetH hRc4 hNe4 hWf4 hExt03 hExt4 (fperm% hm4)
                  · intro st4 ovHi m4 hWf4 hExt4 hInOvHi _ hOvHiLe hm4
                    have hExt04 := vkAlgArenaExtends_trans hExt03 hExt4
                    have hInOvLo4 := (vkAlgRatInArena_extends hWf3 hWf4 hExt4 hInOvLo).1
                    have hOvHiH : VkAlgHide _ := ⟨hOvHiLe rfl⟩
                    have hScr4 := vk_scr_loads
                      (vkAlgScratchHdrRoAt_lift (fperm% hm4 : (_ ⋆ Eq mS) m4) hScrS)
                    obtain ⟨og0, og2, og1, og3, hmGInit⟩ := vkAlgPoly1BufSlot_init4_steps
                      (cap := 33) (by decide) (fperm% hm4 : (VkAlgWordSlots (pp + 384#64) 4 ⋆
                        VkAlgWordSlots (np + BitVec.ofNat 64 (32 * 396)) (4 * 33) ⋆ _) m4)
                    have hmGInitHide : VkAlgHide _ := ⟨hmGInit⟩; clear hm4 hmGInit hOvHiLe
                    sym =>
                    fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hScr4.2.2.1
                    fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hScr4.1
                    fsteps_nogrp; ftactic =>
                      (try dsimp only); rw [hI12, hI396]; apply vkAlg_wp_store64 og0
                    fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm og2
                    fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm og1
                    fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm og3
                    fsteps_nogrp; ftactic =>
                    apply vk_cmp_gcd_p16 (hGcd := hGcd)
                      (hPaIn := (vkAlgListNumInArena_extends hWf hWf4 hExt04 hRaPIn).1)
                      (hPbIn := (vkAlgListNumInArena_extends hWf hWf4 hExt04 hRbPIn).1)
                    · exact fperm% hmGInitHide.val
                    · exact fun mF hmF =>
                        ⟨(vkAlgRealRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hAS).1,
                         (vkAlgRealRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hBS).1,
                         vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hScrS⟩
                    intro rc5 st5 m5 hRc5 hWf5 hExt5 h5Ok h5Err
                    have hExt05 := vkAlgArenaExtends_trans hExt04 hExt5
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                        have hNe5 : rc5 ≠ 1#64 := by assumption
                        exact vk_cmpRet_err hRetH hRc5 hNe5 hWf5 hExt05 (fperm% (vk_slot8_2 (fperm%
                          (vk_cmp_scrG_close_slot (fperm% (h5Err hNe5))) :
                          (cell64 c1Ptr _ ⋆ cell64 c2Ptr _ ⋆ _) m5)))
                      · ftactic =>
                        obtain ⟨gCs, hGcd5, hm5⟩ := h5Ok (by assumption)
                        apply wp_join_group (ts := [i64]) (P := fun (_, ()) mJ =>
                          ∃ stJ : VkAlgArenaState, stJ.Wf ∧ st.Extends stJ ∧
                            (VkSlot8 chPtr ⋆ VkSlot8 clPtr ⋆
                             cell64 c2Ptr (BitVec.ofInt 64 (vkAlgRatCmp (rb.hi.toRat st1.limbs)
                               (ra.lo.toRat st1.limbs))) ⋆
                             cell64 c1Ptr (BitVec.ofInt 64 (vkAlgRatCmp (ra.hi.toRat st.limbs)
                               (rb.lo.toRat st.limbs))) ⋆ emp ⋆
                             VkAlgArenaPrefixAt arenaPtr lp tp stJ 16 ⋆ cell64 cmpOutPtr oldCmp ⋆
                             VkCmpScrG np pp rp ⋆ VkCmpScrLoop rp ⋆ Eq mS) mJ)
                        · rintro _Jg ⟨_, ⟨⟩⟩ mJ ⟨stJ, hWfJ, hExtJ, hmJ⟩
                          have hScrJ := vk_scr_loads
                            (vkAlgScratchHdrRoAt_lift (fperm% hmJ : (_ ⋆ Eq mS) mJ) hScrS)
                          have hmJHide : VkAlgHide _ :=
                            ⟨vk_cmp_scrLoop_open (fperm% hmJ : (VkCmpScrLoop rp ⋆ _) mJ)⟩; clear hmJ
                          sym =>
                          fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hScrJ.2.2.2.2.1
                          fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hScrJ.2.2.2.2.1
                          fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hScrJ.2.2.2.2.1
                          fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hScrJ.2.2.2.2.1
                          fsteps_nogrp; ftactic =>
                          (try dsimp only); rw [hR6, hR7, hR8, hR9]
                          apply vk_cmp_copy4_wp hCopyRat hAS hBS (fperm% hmJHide.val)
                          intro mC4 hmC4; have hmC4Hide : VkAlgHide _ := ⟨hmC4⟩; clear hmC4
                          sym => fsteps_nogrp; ftactic =>
                          rename_i saloPtr bsSa _ _ _ _ doneSa hDoneSa mSa hmSaEq
                            sbloPtr bsSb _ _ _ _ doneSb hDoneSb mSb hmSbEq
                          have hRetSa := vk_cmpRet_push (p := saloPtr) hDoneRetH
                          have hRetSb := vk_cmpRet_push (p := sbloPtr)
                            (vk_cmpRet_done hRetSa hDoneSa)
                          have hmSbHide : VkAlgHide _ := ⟨vk_stack8_of_eq_bytes0
                            (vk_stack8_of_eq_bytes0 hmC4Hide.val hmSaEq) hmSbEq⟩
                          let extZ := fun {q} (h : VkAlgRatInArena st q) =>
                            vkAlgRatInArena_zeroPad (vkAlgRatInArena_extends hWf hWfJ hExtJ h).1
                          have hRaLoJ := extZ hRaLoIn; have hRaHiJ := extZ hRaHiIn
                          have hRbLoJ := extZ hRbLoIn; have hRbHiJ := extZ hRbHiIn
                          (try dsimp only)
                          apply vk_call_eval_p16_chk (hEval := hEval)
                            (hPolyIn := (vkAlgListNumInArena_extends hWf hWfJ hExtJ hRaPIn).1)
                            (hInX := hRaLoJ)
                          · exact fperm% hmSbHide.val
                          · exact fun mF hmF =>
                              ⟨(vkAlgRealRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hAS).1,
                               vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (rp + 384#64) _ ⋆ _) mF)⟩
                          · intro rcE stE mE hRcE hNeE hWfE hExtE hmE
                            sym => fsteps_nogrp; ftactic =>
                            exact vk_cmpRet_err_s4 hRetSb hRcE hNeE hWfE
                              (vkAlgArenaExtends_trans hExtJ hExtE) (fperm% hmE)
                          · intro st6 m6 hSaloC hWf6 hExt6 hm6
                            let saloV := vkAlgRealSign (vkAlgEvalPoly1Real (ra.poly.toIntList
                              stJ.limbs) (vkAlgRatToReal ((⟨{ ra.lo.num with pad := 0 },
                                { ra.lo.den with pad := 0 }⟩ : VkAlgRatModel).toRat stJ.limbs)))
                            have hExt06 := vkAlgArenaExtends_trans hExtJ hExt6
                            have hm6Hide : VkAlgHide _ := ⟨hm6⟩; clear hm6
                            sym => fsteps_nogrp; ftactic =>
                            apply vk_call_eval_p16_chk (hEval := hEval)
                              (hPolyIn := (vkAlgListNumInArena_extends hWf hWf6 hExt06 hRbPIn).1)
                              (hInX := (vkAlgRatInArena_extends hWfJ hWf6 hExt6 hRbLoJ).1)
                            · exact fperm% hm6Hide.val
                            · exact fun mF hmF =>
                                ⟨(vkAlgRealRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hBS).1,
                                 vkAlgRatAt_to_ro (fperm% hmF :
                                   (VkAlgRatAt (rp + 512#64) _ ⋆ _) mF)⟩
                            · intro rcE stE mE hRcE hNeE hWfE hExtE hmE
                              sym => fsteps_nogrp; ftactic =>
                              exact vk_cmpRet_err_s4 hRetSb hRcE hNeE hWfE
                                (vkAlgArenaExtends_trans hExt06 hExtE) (fperm% hmE)
                            · intro st7 m7 hSbloC hWf7 hExt7 hm7
                              let sbloV := vkAlgRealSign (vkAlgEvalPoly1Real (rb.poly.toIntList
                                st6.limbs) (vkAlgRatToReal ((⟨{ rb.lo.num with pad := 0 },
                                  { rb.lo.den with pad := 0 }⟩ : VkAlgRatModel).toRat st6.limbs)))
                              have hExt07 := vkAlgArenaExtends_trans hExt06 hExt7
                              have hExtJ7 := vkAlgArenaExtends_trans hExt6 hExt7
                              have hScr7 := vk_scr_loads
                                (vkAlgScratchHdrRoAt_lift (fperm% hm7 : (_ ⋆ Eq mS) m7) hScrS)
                              have hm7Hide : VkAlgHide _ := ⟨hm7⟩; clear hm7
                              sym => fsteps_nogrp; ftactic =>
                              apply vkAlg_wp_load64 hScr7.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
                              floop_inv
                                (inv := fun (_rcL, it, ()) ml => it.toNat ≤ 256 ∧
                                  ∃ (stL : VkAlgArenaState) (aloL ahiL bloL bhiL : VkAlgRatModel)
                                    (c1L c2L : BitVec 64), stL.Wf ∧ st.Extends stL ∧
                                    VkAlgRatInArena stL aloL ∧ VkAlgRatInArena stL ahiL ∧
                                    VkAlgRatInArena stL bloL ∧ VkAlgRatInArena stL bhiL ∧
                                    VkAlgHide (VkCmpLoopInv st stL ra rb aloL ahiL bloL bhiL
                                      saloV sbloV) ∧
                                    VkCmpLoopHeap arenaPtr cmpOutPtr oldCmp lp tp np pp rp c1Ptr
                                      c2Ptr clPtr chPtr saloPtr sbloPtr saloV sbloV stL aloL ahiL
                                      bloL bhiL c1L c2L mS ml)
                                (μ := fun (_, it, ()) => 256 - it.toNat)
                              · fjump
                                exact ⟨Nat.zero_le _, st7, _, _, _, _, _, _, hWf7, hExt07,
                                  (vkAlgRatInArena_extends hWfJ hWf7 hExtJ7 hRaLoJ).1,
                                  (vkAlgRatInArena_extends hWfJ hWf7 hExtJ7 hRaHiJ).1,
                                  (vkAlgRatInArena_extends hWfJ hWf7 hExtJ7 hRbLoJ).1,
                                  (vkAlgRatInArena_extends hWfJ hWf7 hExtJ7 hRbHiJ).1,
                                  ⟨vk_cmp_loop_init6 hWf hWfJ hWf6 hWf7 hExtJ hExt6 hExt7
                                    hRaLoIn hRaHiIn hRbLoIn hRbHiIn hRaPIn hRbPIn⟩,
                                  fperm% hm7Hide.val⟩
                              · rename_i ml ih hItLe stL aloL ahiL bloL bhiL c1L c2L hWfL hExtL
                                  hInALo hInAHi hInBLo hInBHi hLInvH hmL
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                    have hItLt : it.toNat < 256 := by
                                      have : (256 : BitVec 64).toNat = 256 := rfl; omega
                                    have hIt1 : (it + 1#64).toNat = it.toNat + 1 :=
                                      vkAlg_bv64_add1_toNat (by omega)
                                    have hmLHide : VkAlgHide _ := ⟨hmL⟩; clear hmL
                                    (try dsimp only)
                                    apply vk_cmp_early_rat_chk (hRatCmp := hRatCmp)
                                      (hIn1 := hInAHi) (hIn2 := hInBLo)
                                    · exact fperm% hmLHide.val
                                    · exact fun mF hmF =>
                                        ⟨vkAlgRatAt_to_ro (fperm% hmF :
                                           (VkAlgRatAt (rp + 448#64) ahiL ⋆ _) mF),
                                         vkAlgRatAt_to_ro (fperm% hmF :
                                           (VkAlgRatAt (rp + 512#64) bloL ⋆ _) mF)⟩
                                    · intro rcE stE mE hRcE hNeE hWfE hExtE hmE
                                      sym => fsteps_nogrp; ftactic =>
                                      exact vk_cmpRet_err_s4 hRetSb hRcE hNeE hWfE
                                        (vkAlgArenaExtends_trans hExtL hExtE) (fperm% hmE)
                                    · intro stE mE hWfE hExtE hSepA hmE
                                      obtain ⟨okW, hmW⟩ := store_cell64 (BitVec.ofInt 64 (-1))
                                        (fperm% hmE : (cell64 cmpOutPtr oldCmp ⋆ _) mE)
                                      have hmWHide : VkAlgHide _ := ⟨hmW⟩; clear hmE hmW
                                      sym =>
                                      fsteps_nogrp; ftactic =>
                                        rw [vkAlg_bv64_neg1_eq]; apply vkAlg_wp_store64 okW
                                      fsteps_nogrp; ftactic =>
                                      exact vk_cmpRet_ok_s4 hRetSb (Or.inl rfl)
                                        (fun α β hA hB => vkReal_cmp_lt_of_sep hSepA α β
                                          (hLInvH.val.1 α hA) (hLInvH.val.2.1 β hB))
                                        hWfE (vkAlgArenaExtends_trans hExtL hExtE)
                                        (fperm% hmWHide.val)
                                    · intro stA mA hWfA hExtA _ hmA
                                      have hExt0A := vkAlgArenaExtends_trans hExtL hExtA
                                      have hmAHide : VkAlgHide _ := ⟨hmA⟩; clear hmA
                                      (try dsimp only)
                                      apply vk_cmp_early_rat_chk (hRatCmp := hRatCmp)
                                        (hIn1 := (vkAlgRatInArena_extends hWfL hWfA hExtA hInBHi).1)
                                        (hIn2 := (vkAlgRatInArena_extends hWfL hWfA hExtA hInALo).1)
                                      · exact fperm% hmAHide.val
                                      · exact fun mF hmF =>
                                          ⟨vkAlgRatAt_to_ro (fperm% hmF :
                                             (VkAlgRatAt (rp + 576#64) bhiL ⋆ _) mF),
                                           vkAlgRatAt_to_ro (fperm% hmF :
                                             (VkAlgRatAt (rp + 384#64) aloL ⋆ _) mF)⟩
                                      · intro rcE stE mE hRcE hNeE hWfE hExtE hmE
                                        sym => fsteps_nogrp; ftactic =>
                                        exact vk_cmpRet_err_s4 hRetSb hRcE hNeE hWfE
                                          (vkAlgArenaExtends_trans hExt0A hExtE) (fperm% hmE)
                                      · intro stE mE hWfE hExtE hSepB hmE
                                        rw [vkReal_rat_extends hWfL hWfA hExtA hInBHi,
                                          vkReal_rat_extends hWfL hWfA hExtA hInALo] at hSepB
                                        obtain ⟨okW, hmW⟩ := vk_store_cmp_imm 1#64 (c := 1)
                                          (by decide)
                                          (fperm% hmE : (cell64 cmpOutPtr oldCmp ⋆ _) mE)
                                        have hmWHide : VkAlgHide _ := ⟨hmW⟩; clear hmE hmW
                                        apply vkAlg_wp_store64_imm okW
                                        sym => fsteps_nogrp; ftactic =>
                                        exact vk_cmpRet_ok_s4 hRetSb (Or.inr (Or.inr rfl))
                                          (fun α β hA hB => vkReal_cmp_gt_of_sep hSepB α β
                                            (hLInvH.val.1 α hA) (hLInvH.val.2.1 β hB))
                                          hWfE (vkAlgArenaExtends_trans hExt0A hExtE)
                                          (fperm% hmWHide.val)
                                      · intro stB mB hWfB hExtB _ hmB
                                        have hExt0B := vkAlgArenaExtends_trans hExt0A hExtB
                                        have hExtLB := vkAlgArenaExtends_trans hExtA hExtB
                                        let extB := fun {q} (h : VkAlgRatInArena stL q) =>
                                          (vkAlgRatInArena_extends hWfL hWfB hExtLB h).1
                                        have hInALoB := extB hInALo; have hInAHiB := extB hInAHi
                                        have hInBLoB := extB hInBLo; have hInBHiB := extB hInBHi
                                        have hmBHide : VkAlgHide _ := ⟨hmB⟩; clear hmB
                                        sym => fsteps_nogrp; ftactic =>
                                        rename_i caPtr bsCa _ _ _ _ doneCa hDoneCa mCa hmCaEq
                                        have hRetCa := vk_cmpRet_push (p := caPtr) hRetSb
                                        have hmCaHide : VkAlgHide _ :=
                                          ⟨vk_stack8_of_eq_bytes0 hmBHide.val hmCaEq⟩
                                        (try dsimp only)
                                        apply vk_call_rat_cmp_p16_chk (hRatCmp := hRatCmp)
                                          (hInA := hInALoB) (hInB := hInAHiB)
                                        · exact fperm% hmCaHide.val
                                        · exact fun mF hmF =>
                                            ⟨vkAlgRatAt_to_ro (fperm% hmF :
                                               (VkAlgRatAt (rp + 384#64) aloL ⋆ _) mF),
                                             vkAlgRatAt_to_ro (fperm% hmF :
                                               (VkAlgRatAt (rp + 448#64) ahiL ⋆ _) mF)⟩
                                        · intro rcE stE mE hRcE hNeE hWfE hExtE hmE
                                          sym => fsteps_nogrp; ftactic =>
                                          obtain ⟨m', hSep, hD⟩ := vk_cmp_err_ca hRetCa hRcE hNeE
                                            hWfE hExt0B hExtE (fperm% hmE)
                                          exact ⟨m', hSep,
                                            by sym => fsteps_nogrp; ftactic => exact hD⟩
                                        · intro stC mC hCaC hWfC hExtC hmC
                                          have hExt0C := vkAlgArenaExtends_trans hExt0B hExtC
                                          (try dsimp only); rw [hR0, BitVec.add_zero]
                                          apply vk_cmp_bisect_if_wp (hBisect := hBisect)
                                            (hWf := hWfC)
                                            (hPolyIn := (vkAlgListNumInArena_extends hWf hWfC
                                              hExt0C hRaPIn).1)
                                            (hInLo :=
                                              (vkAlgRatInArena_extends hWfB hWfC hExtC hInALoB).1)
                                            (hInHi :=
                                              (vkAlgRatInArena_extends hWfB hWfC hExtC hInAHiB).1)
                                            hCaC hSaloC
                                          · exact fperm% hmC
                                          · exact fun mF hmF => (vkAlgRealRoAt_lift
                                              (fperm% hmF : (_ ⋆ Eq mS) mF) hAS).1
                                          · intro rcE stE mE hRcE hNeE hWfE hExtE hmE
                                            sym => fsteps_nogrp; ftactic =>
                                            obtain ⟨m', hSep, hD⟩ := vk_cmp_err_ca_slots hRetCa
                                              hRcE hNeE hWfE hExt0C hExtE (fperm% hmE)
                                            exact ⟨m', hSep,
                                              by sym => fsteps_nogrp; ftactic => exact hD⟩
                                          · intro rcJA stJA aloJA ahiJA mJA hWfJA hExtJA hInALoJ
                                              hInAHiJ hAStep hANo hmJA
                                            have hExt0JA := vkAlgArenaExtends_trans hExt0C hExtJA
                                            have hExtBJA := vkAlgArenaExtends_trans hExtC hExtJA
                                            obtain ⟨hCa0Eq, hIsoAJA, hIsoBJA, hSaloJA, hSbloJA⟩ :=
                                              vk_cmp_a_step hWf hWfL hWfB hWfC hWfJA hExtLB hExtC
                                                hExtJA hExt0C hRaPIn hInALo hInAHi hInBLo hInBHi
                                                hInALoJ hInAHiJ hCaC hLInvH.val hAStep hANo
                                            (try dsimp only)
                                            apply vk_cmp_cb_eq_wp hRatCmp hBisect hWf hWfJA
                                              hExt0JA hCaC hSbloC hCa0Eq hIsoAJA hIsoBJA hSbloJA
                                              hRbPIn hInALoJ hInAHiJ
                                              (vkAlgRatInArena_extends hWfB hWfJA hExtBJA hInBLoB).1
                                              (vkAlgRatInArena_extends hWfB hWfJA hExtBJA hInBHiB).1
                                              hBS (fun rc c st' m0 hRc hWf' hExt' hOk hErr => by
                                                obtain ⟨m', hSep, hD⟩ :=
                                                  hRetCa rc c st' m0 hRc hWf' hExt' hOk hErr
                                                exact hDoneCa (1000#32, 1#64, it, rc, ()) m0
                                                  ⟨m', hSep,
                                                   by sym => fsteps_nogrp; ftactic => exact hD⟩)
                                            · exact fperm% hmJA
                                            · intro rcN stN aloN ahiN bloN bhiN mN hWfN hExtN hAL
                                                hAH hBL hBH hIsoAN hIsoBN hSbloN hALoEq hAHiEq hmN
                                              refine hDoneCa (0#32, rcN, it + 1#64, 0#64, ()) mN ?_
                                              exact vk_stack8_exit hmN fun m2 hm2 => by
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic => rw [hIt1]; omega
                                                  · ftactic =>
                                                    exact ⟨by rw [hIt1]; omega, stN, aloN, ahiN,
                                                      bloN, bhiN, _, _, hWfN, hExtN, hAL, hAH,
                                                      hBL, hBH, ⟨hIsoAN, hIsoBN, fun hlt' => by
                                                        rw [hALoEq, hAHiEq] at hlt'
                                                        rw [hALoEq]; exact hSaloJA hlt', hSbloN⟩,
                                                      fperm% hm2⟩
                                  · ftactic =>
                                    exact vk_cmpRet_err_s4 hRetSb vkAlg_statusOk_2 (by decide)
                                      hWfL hExtL (fperm% hmL)
                        intro Jg hJg
                        exact vk_cmp_g_branch_wp hRatCmp hEval hSturm hWf5 hExt05
                          (vkAlgRatInArena_extends hWf4 hWf5 hExt5 hInOvLo4).1
                          (vkAlgRatInArena_extends hWf4 hWf5 hExt5 hInOvHi).1
                          (vk_cmp_gcd_lift hWf hWf4 hExt04 hRaPIn hRbPIn hGcd5)
                          (vk_cmp_ov_lo_lift hWf hWf2 hWf3 hWf5 hExt02
                            (vkAlgArenaExtends_trans hExt4 hExt5) hRaLoIn hRbLoIn hInOvLo
                            hOvLoH.val)
                          (vk_cmp_ov_hi_lift hWf hWf3 hWf4 hWf5 hExt03 hExt5 hRaHiIn hRbHiIn
                            hInOvHi hOvHiH.val)
                          hNotSep1H.val hNotSep2H.val hScrS hDoneRetH
                          (fun rc' stJ mJ hWfJ hExtJ hmJ =>
                            hJg (rc', ()) mJ ⟨stJ, hWfJ, hExtJ, hmJ⟩) (fperm% hm5)

#assert_std3 brep_vkalg_bisect_rat_step_wp
#assert_std3 brep_vkalg_algreal_refine_wp
#assert_std3 brep_vkalg_algreal_cmp_wp

end LeanQbe.T.Examples.BRep.Proofs
