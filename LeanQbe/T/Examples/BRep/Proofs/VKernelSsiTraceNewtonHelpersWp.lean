/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelSsiTrace
public import LeanQbe.T.Examples.BRep.Spec.VKernelSsiTrace
public import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceEvalWp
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
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Layer 2 Normal-Plane Newton Projector WP Proofs (`13`–`14`, 100% Tier-1)
  (`BRep/Proofs/VKernelSsiTraceNewtonHelpersWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100% #assert_std3`) WP proofs for Fns `13`–`14`:
13. `vkst_newton_axis_delta_wp` (`brep_vkst_newton_axis_delta`)
14. `vkst_newton_project_step_wp` (`brep_vkst_newton_project_step`)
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
open LeanQbe.T.Examples.BRep.Src.VKernelSsiTrace
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable `VkstRatPt3` / `VkstNewtonOut` Memory Helpers -/

/-- Convert `VkstRatPt3At p pt` back into 4 writable word slots. -/
public theorem vkst_word64Slots_of_ratPt3At {p : BitVec 64} {pt : VkstRatPt3Model}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkstRatPt3At p pt ⋆ R) m) :
    (VkstWord64Slots p 4 ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨_, _, _, _, hC⟩, hR⟩ := sep_iff.mp hm
  have h0 := sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩
  have h1 := vkst_word64Slots_of_cell64 (fperm% h0 : (cell64 p _ ⋆ _) m)
  have h2 := vkst_word64Slots_of_cell64 (fperm% h1 : (cell64 (p + 8#64) _ ⋆ _) m)
  have h3 := vkst_word64Slots_of_cell64 (fperm% h2 : (cell64 (p + 16#64) _ ⋆ _) m)
  have h4 := vkst_word64Slots_of_cell64 (fperm% h3 : (cell64 (p + 24#64) _ ⋆ _) m)
  have s1 := vkst_word64Slots_append p 1 3
  have s2 := vkst_word64Slots_append (p + 8#64) 1 2
  have s3 := vkst_word64Slots_append (p + 16#64) 1 1
  simp only [BitVec.add_assoc] at s2 s3
  change VkstWord64Slots (p + 8#64) 3 = (VkstWord64Slots (p + 8#64) 1 ⋆ VkstWord64Slots (p +
    16#64) 2) at s2
  change VkstWord64Slots (p + 16#64) 2 = (VkstWord64Slots (p + 16#64) 1 ⋆ VkstWord64Slots (p +
    24#64) 1) at s3
  rw [s1, s2, s3]; fperm h4

/-- Extract read-only `VkstRatPt3RoAt` from `VkstRatPt3At`. -/
public theorem vkst_ratPt3RoAt_of_at {p : BitVec 64} {pt : VkstRatPt3Model}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkstRatPt3At p pt ⋆ R) m) :
    VkstRatPt3RoAt p pt m := by
  obtain ⟨m1, m2, hu, hdj, ⟨hx, hy, hz, hq, hC⟩, hR⟩ := sep_iff.mp hm
  have h0 := sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩
  exact ⟨hx, hy, hz, hq,
    loadVal_cell64 (fperm% h0 : (cell64 p _ ⋆ _) m),
    loadVal_cell64 (fperm% h0 : (cell64 (p + 8#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% h0 : (cell64 (p + 16#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% h0 : (cell64 (p + 24#64) _ ⋆ _) m)⟩

#assert_std3 vkst_word64Slots_of_ratPt3At
#assert_std3 vkst_ratPt3RoAt_of_at

/-! ## 2. Function `13`: `brep_vkst_newton_axis_delta` WP Proof -/

/-- 13. `brep_vkst_newton_axis_delta`: exact 128-bit single-axis normal-plane Newton delta. -/
public theorem vkst_newton_axis_delta_wp (Γ : Env)
    (hMul128 : Γ.Has "brep_vkst_mul_i128_i64" vkstMulI128I64Spec)
    (hAdd128 : Γ.Has "brep_vkst_add_i128" vkstAddI128Spec)
    (hDiv128 : Γ.Has "brep_vkst_div_round_i128" vkstDivRoundI128Spec) :
    ∀ xs m Q X, vkstNewtonAxisDeltaSpec xs m Q X →
      Func.wp Γ brep_vkst_newton_axis_delta.body xs m Q X := by
  dsimp [brep_vkst_newton_axis_delta, vkstNewtonAxisDeltaSpec]
  rintro ⟨pOut, gaC, gbC, qOut, ⟨⟩⟩ m Q X
    ⟨alpha, beta, den, R, hA1, hA2, hB1, hB2, hGa, hGb, hq1, hq2, hD1, hD2, hMem, hQ⟩
  dsimp only at hA1 hA2 hB1 hB2 hGa hGb hq1 hq2 hD1 hD2 hMem hQ
  have hS2 : (VkstWord64Slots (pOut + 336#64) 2 ⋆ VkstWord64Slots (pOut + 352#64) 2 ⋆
      VkstI128At (pOut + 48#64) alpha ⋆ VkstI128At (pOut + 64#64) beta ⋆
      VkstI128At (pOut + 320#64) den ⋆ R) m := by
    have a := vkst_word64Slots_append (pOut + 336#64) 2 2
    simp only [BitVec.add_assoc] at a
    change VkstWord64Slots (pOut + 336#64) 4 = (VkstWord64Slots (pOut + 336#64) 2 ⋆
      VkstWord64Slots (pOut + 352#64) 2) at a
    rw [a] at hMem; fperm hMem
  have hP1 : -(6 * 2 ^ 114 : Int) ≤ vkabI128Val alpha * gaC.toInt ∧
      vkabI128Val alpha * gaC.toInt ≤ (6 * 2 ^ 114 : Int) := by
    unfold vkstInGrad vkstGradBound at hGa
    have h1 := vkst_int_mul_bound (A := 6 * 2 ^ 86) (B := 268435456) ⟨hA1, hA2⟩ hGa; omega
  have hP2 : -(6 * 2 ^ 114 : Int) ≤ vkabI128Val beta * gbC.toInt ∧
      vkabI128Val beta * gbC.toInt ≤ (6 * 2 ^ 114 : Int) := by
    unfold vkstInGrad vkstGradBound at hGb
    have h1 := vkst_int_mul_bound (A := 6 * 2 ^ 86) (B := 268435456) ⟨hB1, hB2⟩ hGb; omega
  have hSumB : -(12 * 2 ^ 114 : Int) ≤ vkabI128Val alpha * gaC.toInt +
    vkabI128Val beta * gbC.toInt ∧
      vkabI128Val alpha * gaC.toInt + vkabI128Val beta * gbC.toInt ≤ (12 * 2 ^ 114 : Int) := by
        omega
  have hqInt : qOut.toInt = (qOut.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; unfold vkstMaxQ at hq2
    rw [ite_eq_left (by omega)]
  have hNumB : -(2 ^ 126 : Int) <
      (vkabI128Val alpha * gaC.toInt + vkabI128Val beta * gbC.toInt) * (qOut.toNat : Int) ∧
      (vkabI128Val alpha * gaC.toInt + vkabI128Val beta * gbC.toInt) * (qOut.toNat : Int) <
        (2 ^ 126 : Int) := by
    unfold vkstMaxQ at hq2
    have h1 := vkst_int_mul_bound (A := 12 * 2 ^ 114) (B := 256) hSumB (b := (qOut.toNat : Int)) (by
      omega); omega
  let p1 := vkabI128Val alpha * gaC.toInt
  let p2 := vkabI128Val beta * gbC.toInt
  let s12 := p1 + p2
  let numF := s12 * (qOut.toNat : Int)
  unfold Func.wp brep_vkst_newton_axis_delta_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hMul128
      dsimp only [vals, Arg.val, vkstMulI128I64Spec]
      have hARo : VkstI128RoAt (pOut + 48) alpha m :=
        vkst_i128RoAt_of_i128At (fperm% hS2 : (VkstI128At (pOut + 48#64) alpha ⋆ _) m)
      have hS2' : (VkstWord64Slots (pOut + 336) 2 ⋆ (VkstWord64Slots (pOut + 352#64) 2 ⋆
          VkstI128At (pOut + 48#64) alpha ⋆ VkstI128At (pOut + 64#64) beta ⋆
          VkstI128At (pOut + 320#64) den ⋆ R)) m := by
        rw [show (336 : BitVec 64) = 336#64 from rfl]; fperm hS2
      refine ⟨alpha, _, ⟨by omega, by omega⟩, hARo, hS2', fun m1 hm1 => ?_⟩
      change (VkstI128At (pOut + 336#64) _ ⋆ _) m1 at hm1
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hMul128
          dsimp only [vals, Arg.val, vkstMulI128I64Spec]
          have hBRo : VkstI128RoAt (pOut + 64) beta m1 :=
            vkst_i128RoAt_of_i128At (fperm% hm1 : (VkstI128At (pOut + 64#64) beta ⋆ _) m1)
          have hm1' : (VkstWord64Slots (pOut + 352) 2 ⋆
              (VkstI128At (pOut + 336#64) (vkabI128OfInt p1) ⋆
               VkstI128At (pOut + 48#64) alpha ⋆ VkstI128At (pOut + 64#64) beta ⋆
               VkstI128At (pOut + 320#64) den ⋆ R)) m1 := by
            rw [show (352 : BitVec 64) = 352#64 from rfl]; fperm hm1
          refine ⟨beta, _, ⟨by omega, by omega⟩, hBRo, hm1', fun m2 hm2 => ?_⟩
          change (VkstI128At (pOut + 352#64) _ ⋆ _) m2 at hm2
          have hTmpRo := vkst_i128RoAt_of_i128At
            (fperm% hm2 : (VkstI128At (pOut + 352#64) (vkabI128OfInt p2) ⋆ _) m2)
          have hAddOff : pOut + 352#64 + 8#64 = pOut + 360#64 := by rw [BitVec.add_assoc]; rfl
          sym =>
            fsteps_nogrp; ftactic => apply vkst_wp_load64 hTmpRo.2.2.1
            fsteps_nogrp; ftactic => apply vkst_wp_load64 (by simpa [hAddOff] using hTmpRo.2.2.2)
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hAdd128
              dsimp only [vals, Arg.val, vkstAddI128Spec]
              have hSumEq : vkabI128Val (vkabI128OfInt p1) +
                  ((BitVec.ofInt 64 (vkabI128OfInt p2).hi).toInt * (2 ^ 64 : Int) +
                   ((BitVec.ofNat 64 (vkabI128OfInt p2).lo).toNat : Int)) = s12 := by
                rw [vkst_i128_val_ofInt ⟨by omega, by omega⟩,
                  vkst_bv64_ofInt_toInt hTmpRo.2.1, vkst_bv64_ofNat_toNat hTmpRo.1]
                have := vkst_i128_val_ofInt (v := p2) ⟨by omega, by omega⟩
                unfold vkabI128Val at this; omega
              have hm2' : (VkstI128At (pOut + 336) (vkabI128OfInt p1) ⋆
                  (VkstI128At (pOut + 352#64) (vkabI128OfInt p2) ⋆
                   VkstI128At (pOut + 48#64) alpha ⋆ VkstI128At (pOut + 64#64) beta ⋆
                   VkstI128At (pOut + 320#64) den ⋆ R)) m2 := by
                rw [show (336 : BitVec 64) = 336#64 from rfl]; fperm hm2
              refine ⟨vkabI128OfInt p1, _, by rw [hSumEq]; constructor <;> omega,
                hm2', fun m3 hm3 => ?_⟩
              change (VkstI128At (pOut + 336#64) _ ⋆ _) m3 at hm3
              rw [hSumEq] at hm3
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; apply hMul128
                  dsimp only [vals, Arg.val, vkstMulI128I64Spec]
                  have hNumRo : VkstI128RoAt (pOut + 336) (vkabI128OfInt s12) m3 :=
                    vkst_i128RoAt_of_i128At (fperm% hm3 : (VkstI128At (pOut +
                      336#64) (vkabI128OfInt s12) ⋆ _) m3)
                  have hNumSlots := vkst_word64Slots_of_i128At
                    (fperm% hm3 : (VkstI128At (pOut + 336#64) (vkabI128OfInt s12) ⋆ _) m3)
                  have hMulEq : vkabI128Val (vkabI128OfInt s12) * qOut.toInt = numF := by
                    rw [vkst_i128_val_ofInt (by dsimp only [s12, p1, p2]; constructor <;> omega),
                      hqInt]
                  have hNumSl' : (VkstWord64Slots (pOut + 336) 2 ⋆
                      (VkstI128At (pOut + 352#64) (vkabI128OfInt p2) ⋆
                       VkstI128At (pOut + 48#64) alpha ⋆ VkstI128At (pOut + 64#64) beta ⋆
                       VkstI128At (pOut + 320#64) den ⋆ R)) m3 := by
                    rw [show (336 : BitVec 64) = 336#64 from rfl]; fperm hNumSlots
                  refine ⟨vkabI128OfInt s12, _, by
                      rw [hMulEq]; dsimp only [numF, s12, p1, p2]; constructor <;> omega,
                    hNumRo, hNumSl', fun m4 hm4 => ?_⟩
                  change (VkstI128At (pOut + 336#64) _ ⋆ _) m4 at hm4
                  rw [hMulEq] at hm4
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wp_call_of_spec; apply hDiv128
                      dsimp only [vals, Arg.val, vkstDivRoundI128Spec]
                      have hNF : VkstI128RoAt (pOut + 336) (vkabI128OfInt numF) m4 :=
                        vkst_i128RoAt_of_i128At (fperm% hm4 : (VkstI128At (pOut +
                          336#64) (vkabI128OfInt numF) ⋆ _) m4)
                      have hDenRo : VkstI128RoAt (pOut + 320) den m4 :=
                        vkst_i128RoAt_of_i128At (fperm% hm4 : (VkstI128At (pOut + 320#64) den ⋆
                          _) m4)
                      have hNFVal : vkabI128Val (vkabI128OfInt numF) = numF :=
                        vkst_i128_val_ofInt (by
                          dsimp only [numF, s12, p1, p2]; constructor <;> omega)
                      refine ⟨vkabI128OfInt numF, den, hNF, hDenRo,
                        by rw [hNFVal]; exact hNumB.1, by rw [hNFVal]; exact hNumB.2,
                        hD1, hD2, ?_⟩
                      rw [hNFVal]
                      apply hQ
                      have hs1 := vkst_word64Slots_of_i128At
                        (fperm% hm4 : (VkstI128At (pOut + 336#64) _ ⋆ _) m4)
                      have hs2 := vkst_word64Slots_of_i128At
                        (fperm% hs1 : (VkstI128At (pOut + 352#64) _ ⋆ _) m4)
                      have a := vkst_word64Slots_append (pOut + 336#64) 2 2
                      simp only [BitVec.add_assoc] at a
                      change VkstWord64Slots (pOut + 336#64) 4 = (VkstWord64Slots (pOut +
                        336#64) 2 ⋆ VkstWord64Slots (pOut + 352#64) 2) at a
                      have hm4' : ((VkstWord64Slots (pOut + 336#64) 2 ⋆
                          VkstWord64Slots (pOut + 352#64) 2) ⋆
                          VkstI128At (pOut + 48#64) alpha ⋆
                          VkstI128At (pOut + 64#64) beta ⋆
                          VkstI128At (pOut + 320#64) den ⋆ R) m4 := by fperm hs2
                      rw [← a] at hm4'; fperm hm4'

#assert_std3 vkst_newton_axis_delta_wp

/-! ## 3. Function `14`: `brep_vkst_newton_project_step` WP Proof -/

public theorem vkst_rescale_coord_wp_eq (v : Int) (qCur qOut : Nat)
    (hqC1 : 1 ≤ qCur) (hqC2 : qCur ≤ vkstMaxQ) (hqO1 : 1 ≤ qOut) (hqO2 : qOut ≤ vkstMaxQ)
    (hv : vkstInScaledQ qCur v) :
    let sx := BitVec.ofInt 64 v * BitVec.ofNat 64 qOut
    let ux := if sx.slt 0#64 then (0 : BitVec 64) - sx else sx
    let rx := (ux + (BitVec.ofNat 64 qCur >>> (1 : Nat))) / BitVec.ofNat 64 qCur
    let res := if sx.slt 0#64 then (0 : BitVec 64) - rx else rx
    (qCur ≠ qOut → res = BitVec.ofInt 64 (vkstRescaleCoord v qCur qOut)) ∧
    vkstInI64 (vkstRescaleCoord v qCur qOut) := by
  dsimp only
  unfold vkstInScaledQ vkstCoordBound at hv
  unfold vkstMaxQ at hqC2 hqO2
  have hsB : -(2 ^ 31 : Int) ≤ v * (qOut : Int) ∧ v * (qOut : Int) ≤ (2 ^ 31 : Int) := by
    have := vkst_int_mul_bound (a := v) (b := (qOut : Int)) (A := 16384 * 256) (B := 256)
      (by omega) (by omega); omega
  have hsEq : BitVec.ofInt 64 v * BitVec.ofNat 64 qOut = BitVec.ofInt 64 (v * (qOut : Int)) := by
    change BitVec.ofInt 64 v * BitVec.ofInt 64 (qOut : Int) = _; exact vkst_bv64_ofInt_mul _ _
  have hsSlt : (BitVec.ofInt 64 (v * (qOut : Int))).slt 0#64 = true ↔ v * (qOut : Int) < 0 := by
    rw [show (0#64 : BitVec 64) = BitVec.ofInt 64 0 from rfl]
    exact vkst_bv64_slt_iff ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hUxN : (if (BitVec.ofInt 64 (v * (qOut : Int))).slt 0#64
      then (0 : BitVec 64) - BitVec.ofInt 64 (v * (qOut : Int))
      else BitVec.ofInt 64 (v * (qOut : Int))).toNat = (v * (qOut : Int)).natAbs := by
    by_cases h : v * (qOut : Int) < 0
    · rw [ite_eq_left (hsSlt.mpr h), vkst_bv64_neg_ofInt, BitVec.toNat_ofInt,
        Int.emod_eq_of_lt (by omega) (by omega)]; omega
    · rw [ite_eq_right (mt hsSlt.mp h), BitVec.toNat_ofInt,
        Int.emod_eq_of_lt (by omega) (by omega)]; omega
  have hShr : (BitVec.ofNat 64 qCur >>> (1 : Nat)).toNat = qCur / 2 := by
    rw [BitVec.toNat_ushiftRight, vkst_bv64_ofNat_toNat (by omega), Nat.shiftRight_eq_div_pow,
      Nat.pow_one]
  have hRxN : (((if (BitVec.ofInt 64 (v * (qOut : Int))).slt 0#64
      then (0 : BitVec 64) - BitVec.ofInt 64 (v * (qOut : Int))
      else BitVec.ofInt 64 (v * (qOut : Int))) +
      (BitVec.ofNat 64 qCur >>> (1 : Nat))) / BitVec.ofNat 64 qCur).toNat =
      ((v * (qOut : Int)).natAbs + qCur / 2) / qCur := by
    rw [BitVec.toNat_udiv, BitVec.toNat_add, hUxN, hShr,
      vkst_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
  have hRxLe : ((v * (qOut : Int)).natAbs + qCur / 2) / qCur ≤ 2 ^ 32 := by
    have := Nat.div_le_self ((v * (qOut : Int)).natAbs + qCur / 2) qCur; omega
  constructor
  · intro hNe
    rw [hsEq]; unfold vkstRescaleCoord; rw [ite_eq_right hNe]; dsimp only
    by_cases h : v * (qOut : Int) < 0
    · rw [ite_eq_left (hsSlt.mpr h), ite_eq_left h]
      have hRxBv : ((if (BitVec.ofInt 64 (v * (qOut : Int))).slt 0#64
          then (0 : BitVec 64) - BitVec.ofInt 64 (v * (qOut : Int))
          else BitVec.ofInt 64 (v * (qOut : Int))) +
          (BitVec.ofNat 64 qCur >>> (1 : Nat))) / BitVec.ofNat 64 qCur =
          BitVec.ofInt 64 ((((v * (qOut : Int)).natAbs + qCur / 2) / qCur : Nat) : Int) := by
        apply BitVec.eq_of_toNat_eq
        rw [hRxN, BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
      rw [hRxBv, vkst_bv64_neg_ofInt]
    · rw [ite_eq_right (mt hsSlt.mp h), ite_eq_right h]
      apply BitVec.eq_of_toNat_eq
      rw [hRxN, BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  · unfold vkstRescaleCoord
    split
    · constructor <;> omega
    · dsimp only; split <;> constructor <;> omega

public theorem vkst_newton_recover_46 {pOut : BitVec 64} {cur : VkstRatPt3Model}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkstWord64Slots pOut 12 ⋆ VkstWord64Slots (pOut + 96#64) 12 ⋆
      VkstWord64Slots (pOut + 192#64) 12 ⋆ VkstRatPt3At (pOut + 288#64) cur ⋆
      VkstWord64Slots (pOut + 320#64) 6 ⋆ R) m) :
    (VkstWord64Slots pOut 46 ⋆ R) m := by
  have h1 := vkst_word64Slots_of_ratPt3At (fperm% hm : (VkstRatPt3At (pOut + 288#64) cur ⋆ _) m)
  have a1 := vkst_word64Slots_append pOut 12 34
  have a2 := vkst_word64Slots_append (pOut + 96#64) 12 22
  have a3 := vkst_word64Slots_append (pOut + 192#64) 12 10
  have a4 := vkst_word64Slots_append (pOut + 288#64) 4 6
  simp only [BitVec.add_assoc] at a2 a3 a4
  change VkstWord64Slots (pOut + 96#64) 34 = (VkstWord64Slots (pOut + 96#64) 12 ⋆
    VkstWord64Slots (pOut + 192#64) 22) at a2
  change VkstWord64Slots (pOut + 192#64) 22 = (VkstWord64Slots (pOut + 192#64) 12 ⋆
    VkstWord64Slots (pOut + 288#64) 10) at a3
  change VkstWord64Slots (pOut + 288#64) 10 = (VkstWord64Slots (pOut + 288#64) 4 ⋆
    VkstWord64Slots (pOut + 320#64) 6) at a4
  rw [a1, a2, a3, a4]; fperm h1

public theorem vkst_newton_gram_bounds {fa fb gax gay gaz gbx gby gbz : Int}
    (hfa : vkstInVal fa) (hfb : vkstInVal fb)
    (hgax : vkstInGrad gax) (hgay : vkstInGrad gay) (hgaz : vkstInGrad gaz)
    (hgbx : vkstInGrad gbx) (hgby : vkstInGrad gby) (hgbz : vkstInGrad gbz) :
    let gaa := gax * gax + gay * gay + gaz * gaz
    let gab := gax * gbx + gay * gby + gaz * gbz
    let gbb := gbx * gbx + gby * gby + gbz * gbz
    let (detG, alphaNum, betaNum) := vkstGramCramer fa fb gax gay gaz gbx gby gbz
    vkstInI64 gaa ∧ vkstInI64 gab ∧ vkstInI64 gbb ∧
    (-(2 ^ 116 : Int) ≤ gaa * gbb ∧ gaa * gbb ≤ 2 ^ 116) ∧
    (-(2 ^ 116 : Int) ≤ gab * gab ∧ gab * gab ≤ 2 ^ 116) ∧
    (-(2 ^ 117 : Int) ≤ detG ∧ detG ≤ 2 ^ 117) ∧
    (-(2 ^ 91 : Int) ≤ gbb * fa ∧ gbb * fa ≤ 2 ^ 91) ∧
    (-(2 ^ 91 : Int) ≤ gab * fb ∧ gab * fb ≤ 2 ^ 91) ∧
    (-(6 * 2 ^ 86 : Int) ≤ alphaNum ∧ alphaNum ≤ 6 * 2 ^ 86) ∧
    (-(2 ^ 91 : Int) ≤ gaa * fb ∧ gaa * fb ≤ 2 ^ 91) ∧
    (-(2 ^ 91 : Int) ≤ gab * fa ∧ gab * fa ≤ 2 ^ 91) ∧
    (-(6 * 2 ^ 86 : Int) ≤ betaNum ∧ betaNum ≤ 6 * 2 ^ 86) := by
  unfold vkstInVal vkstValBound at hfa hfb
  unfold vkstInGrad vkstGradBound at hgax hgay hgaz hgbx hgby hgbz
  have hG := fun {u v : Int} (hu : -268435456 ≤ u ∧ u ≤ 268435456)
      (hv : -268435456 ≤ v ∧ v ≤ 268435456) =>
    vkst_int_mul_bound hu hv
  have ha1 := hG hgax hgax; have ha2 := hG hgay hgay; have ha3 := hG hgaz hgaz
  have hab1 := hG hgax hgbx; have hab2 := hG hgay hgby; have hab3 := hG hgaz hgbz
  have hb1 := hG hgbx hgbx; have hb2 := hG hgby hgby; have hb3 := hG hgbz hgbz
  have hgaaB : -(3 * 2 ^ 56 : Int) ≤ gax * gax + gay * gay + gaz * gaz ∧
      gax * gax + gay * gay + gaz * gaz ≤ 3 * 2 ^ 56 := by omega
  have hgabB : -(3 * 2 ^ 56 : Int) ≤ gax * gbx + gay * gby + gaz * gbz ∧
      gax * gbx + gay * gby + gaz * gbz ≤ 3 * 2 ^ 56 := by omega
  have hgbbB : -(3 * 2 ^ 56 : Int) ≤ gbx * gbx + gby * gby + gbz * gbz ∧
      gbx * gbx + gby * gby + gbz * gbz ≤ 3 * 2 ^ 56 := by omega
  have hm1 := vkst_int_mul_bound hgaaB hgbbB
  have hm2 := vkst_int_mul_bound hgabB hgabB
  have hm3 := vkst_int_mul_bound hgbbB hfa
  have hm4 := vkst_int_mul_bound hgabB hfb
  have hm5 := vkst_int_mul_bound hgaaB hfb
  have hm6 := vkst_int_mul_bound hgabB hfa
  dsimp only [vkstGramCramer]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

public theorem vkst_i128_mul_store_eq {a b : Int}
    (_ha : vkstInI64 a) (_hb : vkstInI64 b) (hp : -(2 ^ 126 : Int) ≤ a * b ∧ a * b ≤ 2 ^ 126) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofNat 64 (vkabI128OfInt (a * b)).lo ∧
    BitVec.ofInt 64 (vkstMul128Hi a b) = BitVec.ofInt 64 (vkabI128OfInt (a * b)).hi := by
  have hRng := vkst_i128_ofInt_range (v := a * b) ⟨by omega, by omega⟩
  constructor
  · rw [vkst_bv64_ofInt_mul]; apply BitVec.eq_of_toNat_eq
    unfold vkabI128OfInt; dsimp only
    rw [BitVec.toNat_ofInt]; exact (vkst_bv64_ofNat_toNat hRng.1).symm
  · congr 1; unfold vkstMul128Hi vkabI128OfInt; dsimp only
    have hModGe : 0 ≤ (a * b) % (2 ^ 64 : Int) := Int.emod_nonneg _ (by decide)
    have hToN : (((a * b) % (2 ^ 64 : Int)).toNat : Int) = (a * b) % (2 ^ 64 : Int) :=
      Int.toNat_of_nonneg hModGe
    have hdm := Int.mul_ediv_add_emod (a * b) (2 ^ 64 : Int)
    have hDiff : a * b - (((a * b) % (2 ^ 64 : Int)).toNat : Int) =
        ((a * b) / (2 ^ 64 : Int)) * (2 ^ 64 : Int) := by rw [hToN]; omega
    rw [hDiff, Int.mul_ediv_cancel _ (by decide : (2 ^ 64 : Int) ≠ 0)]; rfl

public theorem vkst_i128_gt0_iff {v : Int} (hv : -(2 ^ 126 : Int) ≤ v ∧ v ≤ 2 ^ 126) :
    let m := vkabI128OfInt v
    ((BitVec.ofInt 64 m.hi).slt 0#64 = true ∨ (BitVec.ofInt 64 m.hi = 0#64 ∧ BitVec.ofNat 64 m.lo =
      0#64)) ↔
      v ≤ 0 := by
  dsimp only
  have hRng := vkst_i128_ofInt_range (v := v) ⟨by omega, by omega⟩
  have hLo : (vkabI128OfInt v).lo < 2 ^ 64 := hRng.1
  have hHi : vkstInI64 (vkabI128OfInt v).hi := hRng.2
  have hVal : vkabI128Val (vkabI128OfInt v) = v := vkst_i128_val_ofInt ⟨by omega, by omega⟩
  rw [show (0#64 : BitVec 64) = BitVec.ofInt 64 0 from rfl,
    vkst_bv64_slt_iff (b := 0) hHi ⟨by omega, by omega⟩,
    vkst_bv64_ofInt_eq_iff (b := 0) hHi ⟨by omega, by omega⟩]
  have hLo0 : BitVec.ofNat 64 (vkabI128OfInt v).lo = BitVec.ofInt 64 0 ↔ (vkabI128OfInt v).lo = 0 :=
    by
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl]
    constructor
    · intro h; have := congrArg BitVec.toNat h
      rw [vkst_bv64_ofNat_toNat hLo, show (0#64 : BitVec 64).toNat = 0 from rfl] at this; exact this
    · intro h; rw [h]
  rw [hLo0]; unfold vkabI128Val at hVal; omega

public theorem vkst_newton_slots_split12 (pOut : BitVec 64) :
    VkstWord64Slots pOut 12 =
      (VkstWord64Slots pOut 4 ⋆ VkstWord64Slots (pOut + 32#64) 2 ⋆
       VkstWord64Slots (pOut + 48#64) 2 ⋆ VkstWord64Slots (pOut + 64#64) 2 ⋆
       VkstWord64Slots (pOut + 80#64) 1 ⋆ VkstWord64Slots (pOut + 88#64) 1) := by
  have a1 := vkst_word64Slots_append pOut 4 8
  have a2 := vkst_word64Slots_append (pOut + 32#64) 2 6
  have a3 := vkst_word64Slots_append (pOut + 48#64) 2 4
  have a4 := vkst_word64Slots_append (pOut + 64#64) 2 2
  have a5 := vkst_word64Slots_append (pOut + 80#64) 1 1
  simp only [BitVec.add_assoc] at a2 a3 a4 a5
  change VkstWord64Slots (pOut + 32#64) 8 = (VkstWord64Slots (pOut + 32#64) 2 ⋆
    VkstWord64Slots (pOut + 48#64) 6) at a2
  change VkstWord64Slots (pOut + 48#64) 6 = (VkstWord64Slots (pOut + 48#64) 2 ⋆
    VkstWord64Slots (pOut + 64#64) 4) at a3
  change VkstWord64Slots (pOut + 64#64) 4 = (VkstWord64Slots (pOut + 64#64) 2 ⋆
    VkstWord64Slots (pOut + 80#64) 2) at a4
  change VkstWord64Slots (pOut + 80#64) 2 = (VkstWord64Slots (pOut + 80#64) 1 ⋆
    VkstWord64Slots (pOut + 88#64) 1) at a5
  rw [a1, a2, a3, a4, a5]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkst_newton_slots_split6 (p : BitVec 64) :
    VkstWord64Slots p 6 = (VkstWord64Slots p 2 ⋆ VkstWord64Slots (p + 16#64) 4) := by
  have a := vkst_word64Slots_append p 2 4; exact a


#assert_std3 vkst_rescale_coord_wp_eq
#assert_std3 vkst_newton_recover_46
#assert_std3 vkst_newton_gram_bounds
#assert_std3 vkst_i128_mul_store_eq
#assert_std3 vkst_i128_gt0_iff
#assert_std3 vkst_newton_slots_split12
#assert_std3 vkst_newton_slots_split6

end LeanQbe.T.Examples.BRep.Proofs
