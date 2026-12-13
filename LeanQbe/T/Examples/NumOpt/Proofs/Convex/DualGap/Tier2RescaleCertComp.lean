/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Math
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2PrimalComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2GroupCommon
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.GroupConjHiCases
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2RateHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Tier2RescaleCertComp`: Tier-2 Rescale & Certification Completeness

Proves Tier-2 (`∀ j, 0 < P.rho j`) completeness (`<= std3`, zero `maxHeartbeats` overrides) for:
1. `bwen_rescale_kaczmarz_t2_comp_wp` (no-op since `rho[j] > 0` for all `j`),
2. `bwen_rescale_compute_alpha_t2_comp_wp` (returns `1.0` since `rho[j] > 0` and `is_pure = false`),
3. `bwen_rescale_dual_for_beta_t2_comp_wp` (copies `r`, scales by `1.0`, retry 0 succeeds!),
4. `bwen_check_cert_validated_t2_comp_wp` (returns `true`, `certified = 1#64`, `gap_hi ≤ tol`,
   plus full `UnifiedCertWitness`!).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2RescaleCertComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHiCases
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Math
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupCommon
open LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Native.Std3Guard
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

public section

private structure BoxP (P : Prop) : Prop where
  unbox : P

private def T2HelperMem (probPtr thetaOutPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (thetaWs : List (BitVec 64))
    (outL : BwenCertOutStruct) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  ProbMem probPtr ps pb ⋆ array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R

private def T2RescaleMem (probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (betaWs rWs thetaWs : List (BitVec 64))
    (outL : BwenCertOutStruct) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
  array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R

private theorem t2_helper_view_all {probPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : T2HelperMem probPtr thetaOutPtr outPtr ps pb thetaWs outL R m) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pRho pb.rhoWs ⋆
      (if ps.nGroups = 0#64 then emp
       else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
            array64 ps.pGroupW pb.gWws) ⋆
      Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        array64 thetaOutPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R)) m := by
  unfold T2HelperMem ProbMem BwenProbMem BwenProbStruct.toWords at hm
  unfold Shield; exact sep_cast hm (by sep_perm)

private theorem t2_rescale_view_r_theta {probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : T2RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs outL R m) :
    (array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs ⋆
      Shield (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ BwenCertOutMem outPtr outL ⋆
        R)) m := by
  unfold T2RescaleMem at hm; unfold Shield; exact sep_cast hm (by sep_perm)

private theorem t2_rescale_of_r_theta {probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs thetaWs' : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs' ⋆
      Shield (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ BwenCertOutMem outPtr outL ⋆ R)) m) :
    T2RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs' outL R m := by
  unfold Shield at hm; unfold T2RescaleMem; exact sep_cast hm (by sep_perm)

private theorem t2_rescale_view_theta {probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs thetaWs : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : T2RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs outL R m) :
    (array64 thetaOutPtr thetaWs ⋆
      Shield (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 rPtr rWs ⋆
        BwenCertOutMem outPtr outL ⋆ R)) m := by
  unfold T2RescaleMem at hm; unfold Shield; exact sep_cast hm (by sep_perm)

private theorem t2_rescale_of_theta {probPtr betaPtr rPtr thetaOutPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs thetaWs' : List (BitVec 64)}
    {outL : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 thetaOutPtr thetaWs' ⋆
      Shield (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 rPtr rWs ⋆
        BwenCertOutMem outPtr outL ⋆ R)) m) :
    T2RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs' outL R m := by
  unfold Shield at hm; unfold T2RescaleMem; exact sep_cast hm (by sep_perm)

private theorem t2_fmul_one_exact {x y : BitVec 64}
    (hxF : f64IsFinite x = true) (hxAbs : (f64ValRat x).abs ≤ pow2Z 950)
    (hRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d 0x3FF0000000000000#64) (unpackFloat .d x)) y) :
    f64IsFinite y = true ∧ f64ValRat y = f64ValRat x := by
  obtain ⟨hnan, hno⟩ := fmul_nearestOrOverflow f64IsFinite_one hxF
  have heq : y = f64Mul 0x3FF0000000000000#64 x := floatResultRel_eq_pack_of_res_not_nan hRel hnan
  have h1x : (f64ValRat 0x3FF0000000000000#64 * f64ValRat x).abs ≤ pow2Z 950 := by
    rw [f64ValRat_one, show (1 : Rat) * f64ValRat x = f64ValRat x by grind]; exact hxAbs
  have hyFin : f64IsFinite (f64Mul 0x3FF0000000000000#64 x) = true :=
    f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000 h1x (by omega))
  have hnear := fmul_isNearestF64 f64IsFinite_one hxF hyFin
  have h := hnear.2 x hxF
  rw [f64ValRat_one, show (1 : Rat) * f64ValRat x = f64ValRat x by grind] at h
  have h0 : (f64ValRat x - f64ValRat x).abs = 0 := by
    rw [show f64ValRat x - f64ValRat x = 0 by grind, show (0 : Rat).abs = 0 by decide]
  rw [h0, rat_abs_le_iff] at h
  exact ⟨heq ▸ hyFin, by rw [heq]; grind⟩

private theorem t2_rho_eq_zero_false {w : BitVec 64} {r : Rat}
    (hwF : f64IsFinite w = true) (hwV : f64ValRat w = r) (hrPos : 0 < r) :
    fcmpLeaf .eq .d w 0#64 = false := by
  by_cases he : fcmpLeaf .eq .d w 0#64 = true
  · exfalso; have h0 := (fcmpLeaf_eq_zero_iff hwF).mp he; grind
  · exact Bool.eq_false_iff.mpr he

/-! ## 1. `bwen_rescale_kaczmarz_t2_comp_wp` (No-Op When `∀ j, 0 < P.rho j`) -/

public theorem bwen_rescale_kaczmarz_t2_comp_wp (Γ : Env) :
    ∀ xs m Q X, bwenRescaleKaczmarzT2CompSpec xs m Q X →
      Func.wp Γ bwen_rescale_kaczmarz_project_body xs m Q X := by
  rintro ⟨probPtr, thetaOutPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, thetaWs, out0, Rm, hm, hVal, hRhoPos, hQ⟩
  unfold Func.wp bwen_rescale_kaczmarz_project_body
  have hQp : BoxP (Q () mem) := ⟨hQ⟩; clear hQ
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  have hpM : P.p ≤ bwenMaxDim := P.hp.2; have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hngP : P.ng ≤ P.p := P.hng
  have hrhoL : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoord := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hC := t2_helper_view_all (probPtr := probPtr) (thetaOutPtr := thetaOutPtr) (outPtr :=
    outPtr) hm
  sym =>
    fsteps_nogrp
    fjoin_same (fun (ng : BitVec 64) => ng.toNat = P.effNg)
    · rename_i ng hngEq
      fsteps_nogrp
      ftactic =>
        refine wp_loop_inv_same (ts := [.bool, i64])
          (fun (hz, g, ()) => hz = false ∧ g.toNat ≤ P.effNg)
          (fun (_, g, ()) => P.effNg - g.toNat)
          (fun J2 hJ2 => by sym => fsteps; tactic => exact ⟨rfl, Nat.zero_le _⟩)
          (fun J2 (hz, g, ()) ⟨hhz, hgLe⟩ ih2 => ?_)
        subst hhz
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hgLt : g.toNat < P.effNg := by unfold UnifiedProb.effNg; rw [← hngEq]; assumption
              let gF : Fin P.effNg := ⟨g.toNat, hgLt⟩
              have hg0E := valid_grp_g0 hVal hgLt
              have hg1E := valid_grp_g1 hVal hgLt
              refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.g0 gF)
                (fun _ _ => by
                  sym =>
                    fsteps_nogrp
                    · tactic => have h0 : ps.nGroups = 0#64 := (by assumption); exact hg0E.1 h0
                    · ftactic =>
                        have hne : ps.nGroups ≠ 0#64 := by assumption
                        have hCpos := hC; simp only [hne, ↓reduceIte] at hCpos; clear hC
                        have ⟨hgpL, hgpV⟩ := hg0E.2 hne
                        sym =>
                          fsteps_nogrp
                          tactic =>
                            rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 (i :=
                              g.toNat) (j := g.toNat) (by omega) rfl]; exact hgpV)
                (fun _ (g0, ()) hg0 => ?_)
              peel_blocks; dsimp only at hg0
              refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.g1 gF)
                (fun _ _ => by
                  sym =>
                    fsteps_nogrp
                    · tactic => have h0 : ps.nGroups = 0#64 := (by assumption); exact hg1E.1 h0
                    · ftactic =>
                        have hne : ps.nGroups ≠ 0#64 := by assumption
                        have hCpos := hC; simp only [hne, ↓reduceIte] at hCpos; clear hC
                        have ⟨hgpL, hgpV⟩ := hg1E.2 hne
                        have hg1N : (g + 1#64).toNat = g.toNat + 1 :=
                          bv64_add1_toNat g (by split at hgLt <;> omega)
                        sym =>
                          fsteps_nogrp
                          tactic =>
                            rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 (i :=
                              g.toNat + 1) (j := g.toNat + 1) (by omega) rfl]; exact hgpV)
                (fun _ (g1, ()) hg1 => ?_)
              peel_blocks; dsimp only at hg1
              refine wp_join_same_eb (ts := [i32]) (fun _ => True)
                (fun _ _ => by
                  sym =>
                    fsteps_nogrp
                    · tactic => trivial
                    · ftactic =>
                        have hne : ps.nGroups ≠ 0#64 := by assumption
                        have hCpos := hC; simp only [hne, ↓reduceIte] at hCpos; clear hC
                        have ⟨_, _, _, hgkL, _, _, _, _⟩ := valid_grp_lens hVal hgLt hne
                        sym => fsteps_nogrp; tactic => trivial)
                (fun _ (kd, ()) _ => ?_)
              peel_blocks
              refine wp_join_same_eb (ts := [f64]) (fun _ => True)
                (fun _ _ => by
                  sym =>
                    fsteps_nogrp
                    · tactic => trivial
                    · ftactic =>
                        have hne : ps.nGroups ≠ 0#64 := by assumption
                        have hCpos := hC; simp only [hne, ↓reduceIte] at hCpos; clear hC
                        have ⟨_, _, _, _, hgwL, _, _, _⟩ := valid_grp_lens hVal hgLt hne
                        sym => fsteps_nogrp; tactic => trivial)
                (fun _ (gw, ()) _ => ?_)
              peel_blocks
              sym =>
                fjoin_same (fun (hz' : Bool) => hz' = false)
                · ftactic =>
                    rename_i hz' hhz'; subst hhz'
                    have hg1N : (g + 1).toNat = g.toNat + 1 :=
                      bv64_add1_toNat g (by split at hgLt <;> omega)
                    sym =>
                      fsteps
                      · tactic => rw [hg1N]; omega
                      · tactic => exact ⟨rfl, by rw [hg1N]; omega⟩
                · fjoin0_same
                  · ftactic =>
                      have hg01 : P.g0 gF ≤ P.g1 gF := Nat.le_of_lt (P.hgPtrMono gF)
                      have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
                      refine wp_loop_inv_same (ts := [.bool, i64])
                        (fun (hz3, j, ()) => hz3 = false ∧ j.toNat ≤ g1.toNat)
                        (fun (_, j, ()) => g1.toNat - j.toNat)
                        (fun J3 hJ3 => by sym => fsteps; tactic => exact ⟨rfl, by omega⟩)
                        (fun J3 (hz3, j, ()) ⟨hhz3, hjLe⟩ ih3 => ?_)
                      subst hhz3
                      sym =>
                        fsteps_nogrp
                        · fjoin_same (fun (hz' : Bool) => hz' = false)
                          · ftactic =>
                              rename_i hz' hhz'; subst hhz'
                              have hj1 : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat j (by omega)
                              sym =>
                                fsteps
                                · tactic => rw [hj1]; omega
                                · tactic => exact ⟨rfl, by rw [hj1]; omega⟩
                          · fsteps_nogrp
                            · tactic =>
                                have hjLt : j.toNat < P.p := by omega
                                let jF : Fin P.p := ⟨j.toNat, hjLt⟩
                                have hCj := hCoord jF
                                have hgrho := getElem_eq_getD pb.rhoWs 0#64 (i := j.toNat) (j :=
                                  j.toNat) (by omega) rfl
                                have hF :=
                                  t2_rho_eq_zero_false (hgrho.symm ▸ hCj.2.2.2.2.1) (by
                                  rw [hgrho];
                                  exact hCj.2.2.2.2.2.1) (hRhoPos jF)
                                have hT : fcmpLeaf .eq .d (pb.rhoWs[j.toNat]'(by omega)) 0#64 =
                                  true := by assumption
                                rw [hF] at hT; cases hT
                            · tactic => rfl
                        · tactic => rfl
                  · fsteps
                    tactic => rfl
          · fsteps; tactic => exact hQp.unbox
    · fsteps
      · tactic =>
          have h0 : ps.nGroups = 0#64 := by assumption
          have hPng0 : P.ng = 0 := by have h0n : ps.nGroups.toNat = 0 := by rw [h0]; rfl
                                      omega
          unfold UnifiedProb.effNg; simp [hPng0]
      · tactic =>
          have hne : ps.nGroups ≠ 0#64 := by assumption
          have hPngPos : 0 < P.ng := by
            by_cases h0 : P.ng = 0
            · exfalso; exact hne (BitVec.eq_of_toNat_eq (by rw [hPng, h0]; rfl))
            · omega
          unfold UnifiedProb.effNg; have hf : (P.ng == 0) = false := beq_false_of_ne (by omega)
          simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact hPng

/-! ## 2. `bwen_rescale_compute_alpha_t2_comp_wp` (Returns `1.0` When `∀ j, 0 < P.rho j`) -/

public theorem bwen_rescale_compute_alpha_t2_comp_wp (Γ : Env)
    (hPure : Γ.Has "bwen_group_is_pure" bwenGroupIsPureT2CompSpec) :
    ∀ xs m Q X, bwenRescaleComputeAlphaT2CompSpec xs m Q X →
      Func.wp Γ bwen_rescale_compute_alpha_body xs m Q X := by
  rintro ⟨probPtr, thetaOutPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, thetaWs, out0, Rm, hm, hVal, hRhoPos, hQ⟩
  unfold Func.wp bwen_rescale_compute_alpha_body
  have hQp : BoxP (Q (0x3FF0000000000000#64, ()) mem) := ⟨hQ⟩; clear hQ
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  have hp1 : 0 < P.p := P.hp.1; have hpM : P.p ≤ bwenMaxDim := P.hp.2;
    have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hngP : P.ng ≤ P.p := P.hng
  have hrhoL : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoord := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hC := t2_helper_view_all (probPtr := probPtr) (thetaOutPtr := thetaOutPtr) (outPtr :=
    outPtr) hm
  sym =>
    fsteps_nogrp
    fjoin_same (fun (ng : BitVec 64) => ng.toNat = P.effNg)
    · rename_i ng hngEq
      fsteps_nogrp
      ftactic =>
        -- Loop 1 (`while (j < p)`): breaks immediately on `j = 0` since `rho[0] > 0`!
        refine wp_while_break_state (brkTs := [.bool, i64]) (lpTs := [i64])
          (fun x => x) (fun (pz, _, ()) mlB => mlB = mem ∧ pz = false)
          (fun x => x) (fun (j9, ()) => P.p - j9.toNat)
          (fun (j9, ()) ml9 => ml9 = mem ∧ j9 = 0#64)
          (fun B9 (pz, j9, ()) mlB ⟨hmlB, hpzF⟩ => ?_)
          (fun B9 L9 (j9, ()) ml9 _ _ ⟨hml9, hj9⟩ => ?_)
          (fun _ _ _ _ => by sym => fsteps; tactic => exact ⟨rfl, rfl⟩)
        · rcases hmlB.symm with rfl; rcases hpzF with rfl
          -- Loop 2 (`while (g < ng && pure_zero_conj)`): exits immediately!
          refine wp_loop_inv_same (ts := [.bool, i64])
            (fun (pz10, _, ()) => pz10 = false) (fun _ => 0)
            (fun J10 hJ10 => by sym => fsteps; tactic => rfl)
            (fun J10 (pz10, g10, ()) hpz10 _ => ?_)
          subst hpz10; peel_blocks
          sym =>
            fjoin0_same
            · ftactic =>
                -- Loop 3 (`g < ng`): `alpha = 1.0` untouched across all groups!
                refine wp_loop_inv_same (ts := [i64, i64, f64])
                  (fun (_, g11, alpha, ()) => alpha = 0x3FF0000000000000#64 ∧ g11.toNat ≤ P.effNg)
                  (fun (_, g11, _, ()) => P.effNg - g11.toNat)
                  (fun J11 hJ11 => by sym => fsteps; tactic => exact ⟨rfl, Nat.zero_le _⟩)
                  (fun J11 (j11, g11, alpha, ()) ⟨hα1, hg11Le⟩ ih11 => ?_)
                subst hα1
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hgLt : g11.toNat < P.effNg := by
                        unfold UnifiedProb.effNg; rw [← hngEq];
                        assumption
                      let gF : Fin P.effNg := ⟨g11.toNat, hgLt⟩
                      have hg0E := valid_grp_g0 hVal hgLt
                      have hg1E := valid_grp_g1 hVal hgLt
                      have hg01 : P.g0 gF < P.g1 gF := P.hgPtrMono gF
                      have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
                      refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.g0 gF)
                        (fun _ _ => by
                          sym =>
                            fsteps_nogrp
                            · tactic =>
                                have h0 : ps.nGroups = 0#64 := (by assumption);
                                exact hg0E.1 h0
                            · ftactic =>
                                have hne : ps.nGroups ≠ 0#64 := by assumption
                                have hCpos := hC; simp only [hne, ↓reduceIte] at hCpos; clear hC
                                have ⟨hgpL, hgpV⟩ := hg0E.2 hne
                                sym =>
                                  fsteps_nogrp
                                  tactic =>
                                    rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 (i :=
                                      g11.toNat) (j := g11.toNat) (by omega) rfl]; exact hgpV)
                        (fun _ (g0, ()) hg0 => ?_)
                      peel_blocks; dsimp only at hg0
                      refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.g1 gF)
                        (fun _ _ => by
                          sym =>
                            fsteps_nogrp
                            · tactic =>
                                have h0 : ps.nGroups = 0#64 := (by assumption);
                                exact hg1E.1 h0
                            · ftactic =>
                                have hne : ps.nGroups ≠ 0#64 := by assumption
                                have hCpos := hC; simp only [hne, ↓reduceIte] at hCpos; clear hC
                                have ⟨hgpL, hgpV⟩ := hg1E.2 hne
                                have hg1N : (g11 + 1#64).toNat = g11.toNat + 1 :=
                                  bv64_add1_toNat g11 (by split at hgLt <;> omega)
                                sym =>
                                  fsteps_nogrp
                                  tactic =>
                                    rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 (i :=
                                      g11.toNat + 1) (j := g11.toNat + 1) (by omega) rfl];
                                      exact hgpV)
                        (fun _ (g1, ()) hg1 => ?_)
                      peel_blocks; dsimp only at hg1
                      refine wp_join_same_eb (ts := [i32]) (fun _ => True)
                        (fun _ _ => by
                          sym =>
                            fsteps_nogrp
                            · tactic => trivial
                            · ftactic =>
                                have hne : ps.nGroups ≠ 0#64 := by assumption
                                have hCpos := hC; simp only [hne, ↓reduceIte] at hCpos; clear hC
                                have ⟨_, _, _, hgkL, _, _, _, _⟩ := valid_grp_lens hVal hgLt hne
                                sym => fsteps_nogrp; tactic => trivial)
                        (fun _ (kd, ()) _ => ?_)
                      peel_blocks
                      refine wp_join_same_eb (ts := [f64]) (fun _ => True)
                        (fun _ _ => by
                          sym =>
                            fsteps_nogrp
                            · tactic => trivial
                            · ftactic =>
                                have hne : ps.nGroups ≠ 0#64 := by assumption
                                have hCpos := hC; simp only [hne, ↓reduceIte] at hCpos; clear hC
                                have ⟨_, _, _, _, hgwL, _, _, _⟩ := valid_grp_lens hVal hgLt hne
                                sym => fsteps_nogrp; tactic => trivial)
                        (fun _ (gw, ()) _ => ?_)
                      peel_blocks
                      refine wp_join_same_eb (ts := [i64, f64])
                        (fun xs => xs.2.1 = 0x3FF0000000000000#64) (fun _ _ => ?_)
                        (fun _ (_, a', ()) ha' => ?_)
                      · sym =>
                          fjoin0_same
                          · ftactic =>
                              refine wp_while_break_state (brkTs := [i64, f64]) (lpTs := [i64, f64])
                                (fun x => x) (fun (_, aB, ()) mlB12 =>
                                  mlB12 = mem ∧ aB = 0x3FF0000000000000#64)
                                (fun x => x) (fun (j12, _, ()) => g1.toNat - j12.toNat)
                                (fun (j12, a12, ()) ml12 =>
                                  ml12 = mem ∧ j12.toNat ≤ g1.toNat ∧ a12 = 0x3FF0000000000000#64)
                                (fun _ (_, aB, ()) _ ⟨hml, ha⟩ => by
                                  rcases hml.symm with rfl;
                                  rcases ha with rfl; sym => fsteps; tactic => rfl)
                                (fun _ _ (j12, a12, ()) _ _ ih12 ⟨hml, hj12Le, ha12⟩ => ?_)
                                (fun _ _ _ _ => by
                                  sym =>
                                  fsteps;
                                  tactic => exact ⟨rfl, by omega, rfl⟩)
                              rcases hml.symm with rfl; rcases ha12 with rfl
                              sym =>
                                fsteps_nogrp
                                · fjoin_same (fun (a' : BitVec 64) => a' = 0x3FF0000000000000#64)
                                  · ftactic =>
                                      rename_i a' ha'; subst ha'
                                      have hj1 : (j12 + 1).toNat = j12.toNat + 1 :=
                                        bv64_add1_toNat j12 (by omega)
                                      sym =>
                                        fsteps
                                        · tactic => rw [hj1]; omega
                                        · tactic => exact ⟨rfl, by rw [hj1]; omega, rfl⟩
                                  · fsteps_nogrp
                                    · tactic =>
                                        have hjLt : j12.toNat < P.p := by omega
                                        let jF : Fin P.p := ⟨j12.toNat, hjLt⟩
                                        have hCj := hCoord jF
                                        have hgrho := getElem_eq_getD pb.rhoWs 0#64 (i :=
                                          j12.toNat) (j := j12.toNat) (by omega) rfl
                                        have hF :=
                                          t2_rho_eq_zero_false (hgrho.symm ▸ hCj.2.2.2.2.1)
                                          (by rw [hgrho]; exact hCj.2.2.2.2.2.1) (hRhoPos jF)
                                        have hT : fcmpLeaf .eq .d (pb.rhoWs[j12.toNat]'(by omega))
                                          0#64 = true := by assumption
                                        rw [hF] at hT; cases hT
                                    · tactic => rfl
                                · tactic => exact ⟨rfl, rfl⟩
                          · fsteps_nogrp
                            fjoin_same (fun (a' : BitVec 64) => a' = 0x3FF0000000000000#64)
                            · fsteps_nogrp
                              tactic => assumption
                            · fsteps_nogrp
                              · ftactic =>
                                  refine head_wp_call (vs := (probPtr, g0, g1, ())) rfl
                                    (hPure (probPtr, g0, g1, ()) mem _ X ⟨ps, pb, P, _,
                                      sep_cast hm (by sep_perm),
                                      hVal, by omega, by omega, hRhoPos, ?_⟩)
                                  sym => fsteps; tactic => rfl
                              · tactic => rfl
                      · peel_blocks; dsimp only at ha'; subst ha'
                        have hg1N : (g11 + 1).toNat = g11.toNat + 1 :=
                          bv64_add1_toNat g11 (by
                          unfold UnifiedProb.effNg at hgLt;
                          split at hgLt <;> omega)
                        sym =>
                          fsteps
                          · tactic => rw [hg1N]; omega
                          · tactic => exact ⟨rfl, by rw [hg1N]; omega⟩
                  · ftactic =>
                      have h1gt0 : fcmpLeaf .gt .d 0x3FF0000000000000#64 0#64 = true := by decide
                      sym =>
                        fsteps_nogrp
                        fjoin_same (fun (aRet : BitVec 64) => aRet = 0x3FF0000000000000#64)
                        · ftactic =>
                            rename_i aRet haRet; subst haRet; sym =>
                            fsteps;
                            tactic => exact hQp.unbox
                        · fsteps_nogrp
                          fjoin_same (fun (a2 : BitVec 64) => a2 = 0x3FF0000000000000#64)
                          · fsteps; tactic => assumption
                          · fsteps; tactic => rfl
            · fsteps
        · subst hml9; subst hj9
          -- Iteration `j = 0`: `rho[0] > 0.0` is TRUE, immediately breaks with `pure_zero_conj =
          -- false`!
          let j0 : Fin P.p := ⟨0, hp1⟩
          have hC0 := hCoord j0
          have hgrho := getElem_eq_getD pb.rhoWs 0#64 (i := 0) (j := 0) (by omega) rfl
          have hpos : 0 < f64ValRat (pb.rhoWs[0]'(by omega)) := by
            rw [hgrho, hC0.2.2.2.2.2.1];
            exact hRhoPos j0
          have hT : fcmpLeaf .gt .d (pb.rhoWs[0]'(by omega)) 0#64 = true :=
            (fcmpLeaf_gt_zero_iff (hgrho.symm ▸ hC0.2.2.2.2.1)).mpr hpos
          sym =>
            fsteps_nogrp
            tactic => exact ⟨rfl, rfl⟩
    · fsteps
      · tactic =>
          have h0 : ps.nGroups = 0#64 := by assumption
          have hPng0 : P.ng = 0 := by have h0n : ps.nGroups.toNat = 0 := by rw [h0]; rfl
                                      omega
          unfold UnifiedProb.effNg; simp [hPng0]
      · tactic =>
          have hne : ps.nGroups ≠ 0#64 := by assumption
          have hPngPos : 0 < P.ng := by
            by_cases h0 : P.ng = 0
            · exfalso; exact hne (BitVec.eq_of_toNat_eq (by rw [hPng, h0]; rfl))
            · omega
          unfold UnifiedProb.effNg; have hf : (P.ng == 0) = false := beq_false_of_ne (by omega)
          simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact hPng

/-! ## 3. `bwen_rescale_dual_for_beta_t2_comp_wp` (Retry 0 Succeeds with `θ = r`) -/

public theorem bwen_rescale_dual_for_beta_t2_comp_wp (Γ : Env)
    (hDual : Γ.Has "bwen_dual_lower" bwenDualLowerT2CompSpec)
    (hKacz : Γ.Has "bwen_rescale_kaczmarz_project" bwenRescaleKaczmarzT2CompSpec)
    (hAlpha : Γ.Has "bwen_rescale_compute_alpha" bwenRescaleComputeAlphaT2CompSpec) :
    ∀ xs m Q X, bwenRescaleDualForBetaT2CompSpec xs m Q X →
      Func.wp Γ bwen_rescale_dual_for_beta_body xs m Q X := by
  rintro ⟨probPtr, betaPtr, rPtr, thetaOutPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, T2, betaWs, rWs, thetaWs, out0, Rm, hm, hVal, hbetaNe, hbetaL, hrL, hthetaL,
      hBetaFin, hBoxFeas, hIdent, hβNear, hIdentFp, hrBd, hQ⟩
  unfold Func.wp bwen_rescale_dual_for_beta_body
  have hQp : BoxP _ := ⟨hQ⟩; clear hQ
  have hPn : ps.n.toNat = P.n := hVal.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2; have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hMrH950 : T2.boxReg.M_rHat ≤ pow2Z 950 :=
    Rat.le_trans (t2_pow2_bounds T2).2.1 (pow2Z_le_of_le (by omega))
  have hm0 : T2RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thetaWs out0 Rm
    mem := hm
  obtain ⟨_, hHdr0⟩ := probMem_view_hdr
    (F :=
      array64 betaPtr betaWs ⋆ array64 rPtr rWs ⋆ array64 thetaOutPtr thetaWs ⋆
      BwenCertOutMem outPtr out0 ⋆ Rm)
    (by unfold T2RescaleMem at hm0; exact sep_cast hm0 (by sep_perm))
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      -- Loop 1: copy `r` -> `theta_out`
      refine wp_loop_inv (ts := [i64])
        (fun (i, ()) ml => i.toNat ≤ P.n ∧
          ∃ thL, thL.length = P.n ∧
            T2RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs thL out0 Rm ml ∧
            ∀ k : Fin P.n, k.val < i.toNat → thL.getD k.val 0#64 = rWs.getD k.val 0#64)
        (fun (i, ()) _ => P.n - i.toNat)
        (fun J1 hJ1 => by
          sym =>
          fsteps;
          tactic => exact ⟨Nat.zero_le _, thetaWs, hthetaL, hm0, fun _ h => by simp at h⟩)
        (fun J1 (i, ()) ml hinv1 ih1 => ?_)
      rcases hinv1 with ⟨hiLe, thL, hthL, hmL, hEq1⟩
      have hRT := t2_rescale_view_r_theta hmL; clear hm0 hHdr0
      sym =>
        fsteps_nogrp
        · tactic =>
            have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat i (by omega);
            rw [hi1]; omega
        · tactic =>
            rename_i pk hpkEq hpkLen hm'
            have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat i (by omega)
            have hiLt : i.toNat < P.n := by omega
            refine ⟨by
              rw [hi1];
              omega, pk, by omega, t2_rescale_of_r_theta (sep_cast hm' (by sep_perm)), fun k hk =>
              ?_⟩
            rw [hi1] at hk
            by_cases hki : k.val = i.toNat
            · rw [hki, hpkEq, getD_set_self thL i.toNat _ 0#64 (by omega),
                getElem_eq_getD rWs 0#64 (i := i.toNat) (j := i.toNat) (by omega) rfl]
            · rw [hpkEq, getD_set_ne thL i.toNat k.val _ 0#64 (by omega)]; exact hEq1 k (by omega)
        · tactic =>
            have hiLt : i.toNat < P.n := by omega
            have hgr := getElem_eq_getD rWs 0#64 (i := i.toNat) (j := i.toNat) (by omega) rfl
            exact False.elim (not_iv_is_finite_false (hgr.symm ▸ (hrBd ⟨i.toNat,
              hiLt⟩).1) (by assumption))
        · ftactic =>
            have hAll1 : ∀ k : Fin P.n, thL.getD k.val 0#64 = rWs.getD k.val 0#64 := fun k =>
              hEq1 k (by omega)
            clear hRT J1 ih1 hiLe hEq1
            let Rext : Mem 64 → Prop := array64 betaPtr betaWs ⋆ array64 rPtr rWs ⋆ Rm
            refine head_wp_call (vs := (probPtr, thetaOutPtr, outPtr, ())) rfl
              (hKacz (probPtr, thetaOutPtr, outPtr, ()) ml _ X
                ⟨ps, pb, P, thL, out0, Rext,
                  by
                    unfold T2RescaleMem at hmL; dsimp only [Rext];
                    exact sep_cast hmL (by sep_perm),
                  hVal, T2.hρPos, ?_⟩)
            refine head_wp_call (vs := (probPtr, thetaOutPtr, outPtr, ())) rfl
              (hAlpha (probPtr, thetaOutPtr, outPtr, ()) ml _ X
                ⟨ps, pb, P, thL, out0, Rext,
                  by
                    unfold T2RescaleMem at hmL; dsimp only [Rext];
                    exact sep_cast hmL (by sep_perm),
                  hVal, T2.hρPos, ?_⟩)
            -- Loop 2: `theta_out[i] = 1.0 * theta_out[i]`
            refine wp_loop_inv (ts := [i64])
              (fun (i14, ()) ml14 => i14.toNat ≤ P.n ∧
                ∃ th14, th14.length = P.n ∧
                  T2RescaleMem probPtr betaPtr rPtr thetaOutPtr outPtr ps pb betaWs rWs th14 out0 Rm
                    ml14 ∧
                  ∀ k : Fin P.n,
                    f64IsFinite (th14.getD k.val 0#64) = true ∧
                    f64ValRat (th14.getD k.val 0#64) = f64ValRat (rWs.getD k.val 0#64))
              (fun (i14, ()) _ => P.n - i14.toNat)
              (fun J14 hJ14 => by
                sym =>
                  fsteps; tactic =>
                  exact ⟨Nat.zero_le _, thL, hthL, hmL, fun k => by
                    rw [hAll1 k];
                    exact ⟨(hrBd k).1, rfl⟩⟩)
              (fun J14 (i14, ()) ml14 hinv14 ih14 => ?_)
            rcases hinv14 with ⟨hi14Le, th14, hth14, hm14, hPres14⟩
            have hTh14 := t2_rescale_view_theta hm14
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hi1 : (i14 + 1).toNat = i14.toNat + 1 := bv64_add1_toNat i14 (by omega);
                  rw [hi1]; omega
              · tactic =>
                  rename_i r hRel _m14' pk14 hpkEq hpkLen hm14'
                  have hi1 : (i14 + 1).toNat = i14.toNat + 1 := bv64_add1_toNat i14 (by omega)
                  have hiLt : i14.toNat < P.n := by omega
                  have hgt := getElem_eq_getD th14 0#64 (i := i14.toNat) (j :=
                    i14.toNat) (by omega) rfl
                  have ⟨hcurF, hcurV⟩ := hPres14 ⟨i14.toNat, hiLt⟩
                  have ⟨hyF, hyV⟩ := t2_fmul_one_exact (hgt.symm ▸ hcurF)
                    (by
                      rw [hgt, hcurV];
                      exact Rat.le_trans (hrBd ⟨i14.toNat, hiLt⟩).2.1 hMrH950) hRel
                  refine ⟨by
                    rw [hi1];
                    omega, pk14, by omega, t2_rescale_of_theta (sep_cast hm14' (by sep_perm)),
                    fun k => ?_⟩
                  by_cases hki : k.val = i14.toNat
                  · rw [hki, hpkEq,
                      GrindCheckers.Common.getD_set_self th14 i14.toNat r 0#64 (by omega), hyV, hgt,
                      hcurV]
                    exact ⟨hyF, rfl⟩
                  · rw [hpkEq,
                      GrindCheckers.Common.getD_set_ne th14 i14.toNat k.val r 0#64 (by omega)]
                    exact hPres14 k
              · ftactic =>
                  clear hTh14 J14 ih14 hi14Le
                  refine wp_while_break_state (brkTs := [i64, i32]) (lpTs := [i64, i32])
                    (fun x => x) (fun _ _ => False)
                    (fun x => x) (fun (_, r15, ()) => 10 - r15.toNat)
                    (fun (_, r15, ()) ml15 => r15 = 0#32 ∧ ml15 = ml14)
                    (fun _ _ _ hFalse => False.elim hFalse)
                    (fun _ _ (i15, r15, ()) ml15 _ _ ⟨hr15, hml15⟩ => ?_)
                    (fun _ _ _ _ => by sym => fsteps; tactic => exact ⟨rfl, rfl⟩)
                  subst hr15 hml15
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine head_wp_call (vs := (probPtr, betaPtr, thetaOutPtr, outPtr, ())) rfl
                        (hDual (probPtr, betaPtr, thetaOutPtr, outPtr, ()) ml15 _ X
                          ⟨ps, pb, P, T2, betaWs, th14, out0, array64 rPtr rWs ⋆ Rm,
                            by unfold T2RescaleMem at hm14; exact sep_cast hm14 (by sep_perm),
                            hVal, hbetaNe, hbetaL, hth14, hBetaFin, hBoxFeas, hIdent, hβNear,
                              hIdentFp,
                            fun i => ⟨(hPres14 i).1, by
                              dsimp only; rw [(hPres14 i).2];
                              exact (hrBd i).2.1,
                              by dsimp only; rw [(hPres14 i).2]; exact (hrBd i).2.2⟩,
                            fun out' m' _ hm' _ _ _ _ => ?_⟩)
                      dsimp only
                      sym =>
                        fsteps
                        tactic =>
                          exact hQp.unbox th14 out' m' hth14 (sep_cast hm' (by sep_perm)) hPres14

/-! ## 4. `bwen_check_cert_validated_t2_comp_wp` (`certified = 1#64`, `gap_hi ≤ tol`) -/

private theorem t2_checkCert_gap_math {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} {_θ : RVec P.n} {sβ sβ' : Fin P.effNg → Rat}
    {pHi dLo tolVal : Rat}
    (hBox : P.BoxFeas β) (hsβ : P.NormBounds β sβ) (_hsβ' : P.NormBounds β sβ')
    (_hEcertLt : T2.E_cert_t2 < tolVal)
    (hTarget : P.unifiedObj β sβ - P.unifiedObj T2.βstar T2.sStar ≤
      min ((tolVal - T2.E_cert_t2) / ((1 + 4 * u64) * T2.C_dual_t2)) T2.ε_ident)
    (hPhiLo : P.unifiedObj β sβ' ≤ pHi)
    (hPhiUbAll : ∀ s' : Fin P.effNg → Rat,
      P.NormBounds β s' → pHi ≤ P.unifiedObj β s' + T2.E_primal_t2)
    (hWeakD : dLo ≤ P.unifiedObj β sβ')
    (hDloAbs : dLo.abs ≤ pow2Z 800)
    (hDloGap : P.unifiedObj T2.βstar T2.sStar - dLo ≤
      (T2.C_blk_dual + (P.p : Rat) * T2.C_coord_global +
        (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X) * normSq (vecSub β T2.βstar) +
      (1 + (P.p : Rat) * T2.C_coord_global) * T2.boxReg.δ_res2 + T2.E_dual_t2) :
    normSq (vecSub β T2.βstar) ≤ min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))) ∧
    (pHi - dLo).abs ≤ pow2Z 950 ∧
    ∀ gapHi : Rat,
      pHi - dLo ≤ gapHi →
      gapHi ≤ pHi - dLo + 4 * u64 * (pHi - dLo).abs + 4 * eta64 →
      0 ≤ gapHi ∧ gapHi ≤ tolVal := by
  have hρMin := T2.R.hρMinPos
  have hDist := unifiedObj_strong_convex_dist_sq_rat P hρMin T2.R.hrhoLo hBox hsβ
    T2.hsc.2.1 T2.hsc.2.2.1 T2.hsc.2.2.2.1
  have hDistDiv : normSq (vecSub β T2.βstar) ≤ (2 / T2.R.ρMin) * (P.unifiedObj β sβ -
    P.unifiedObj T2.βstar T2.sStar) := by
    have h1 := rat_div_le_div_of_nonneg_right hDist (by grind : 0 < T2.R.ρMin / 2)
    have he1 : (T2.R.ρMin / 2) * normSq (vecSub β T2.βstar) / (T2.R.ρMin / 2) =
      normSq (vecSub β T2.βstar) := by grind
    have he2 : (P.unifiedObj β sβ - P.unifiedObj T2.βstar T2.sStar) / (T2.R.ρMin / 2) =
        (2 / T2.R.ρMin) * (P.unifiedObj β sβ - P.unifiedObj T2.βstar T2.sStar) := by grind
    rw [he1, he2] at h1; exact h1
  have hMinR : P.unifiedObj β sβ - P.unifiedObj T2.βstar T2.sStar ≤ T2.ε_ident := by
    have : min ((tolVal - T2.E_cert_t2) / ((1 + 4 * u64) * T2.C_dual_t2)) T2.ε_ident ≤
      T2.ε_ident := by
      change (if _ then _ else _) ≤ _; split <;> grind
    exact Rat.le_trans hTarget this
  have hβNear : normSq (vecSub β T2.βstar) ≤
    min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))) := by
    have h1 :=
      Rat.mul_le_mul_of_nonneg_left hMinR (rat_div_nonneg (by decide : (0 : Rat) ≤ 2) hρMin)
    unfold Tier2DualGapRegime.ε_ident at h1
    have h2 : (2 / T2.R.ρMin) *
      ((T2.R.ρMin / 4) * min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident)))) =
        (1 / 2) * min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))) := by grind
    have hmnNN : 0 ≤ min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))) := by
      change 0 ≤ if ratSq (T2.δ_sc / 2) ≤ ratSq (T2.δ_sc / (4 * T2.L_ident)) then
        ratSq (T2.δ_sc / 2) else ratSq (T2.δ_sc / (4 * T2.L_ident))
      split <;> exact ratSq_nonneg _
    rw [h2] at h1; grind
  have hDiffNN : 0 ≤ pHi - dLo := by grind
  -- `pHi ≤ pow2Z 500` so `|pHi - dLo| = pHi - dLo ≤ pow2Z 500 + pow2Z 800 ≤ pow2Z 950`!
  have hPhi900 : pHi ≤ pow2Z 900 := by
    have ⟨hMr221, _, _, _, _, _, _, _, _, _, _, _, hMreg0, hMreg363, _, _, _, _⟩ :=
      t2_pow2_bounds T2
    have hn20 : (P.n : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hn.2
    have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
    have hfitUb : normSq (P.res β) ≤ T2.boxReg.M_fit := by
      unfold normSq BwenBoxRegime.M_fit; rw [← finSum_const (n := P.n)]
      refine finSum_le fun i => rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn T2.boxReg.M_r_nonneg]
        have h1 := rat_abs_add_le (P.y i) (-(finSum fun j : Fin P.p => P.X i j * β j))
        rw [rat_abs_neg, show P.y i + -(finSum fun j : Fin P.p => P.X i j * β j) = P.res β i by
          unfold UnifiedProb.res UnifiedProb.matVec vecSub; grind] at h1
        have h2 : (finSum fun j : Fin P.p =>
          P.X i j * β j).abs ≤ (P.p : Rat) * T2.R.M_X * T2.R.M_β := by
          have ha := finSum_abs_le_l1 (fun j : Fin P.p => P.X i j * β j); unfold l1Norm at ha
          have hb : finSum (fun j : Fin P.p => (P.X i j * β j).abs) ≤ finSum (fun _ : Fin P.p =>
            T2.R.M_X * T2.R.M_β) :=
            finSum_le fun j => by
              rw [rat_abs_mul]
              exact rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) (T2.R.hX i j)
                (Tier2PrimalComp.t2_pen_coord_bd T2 hBox j).1
          rw [finSum_const] at hb; grind
        have := T2.R.hy i; unfold BwenBoxRegime.M_r;
          change (P.res β i).abs ≤ T2.R.M_y + (P.p : Rat) * T2.R.M_X * T2.R.M_β; grind)
    have hMfit470 : T2.boxReg.M_fit ≤ pow2Z 470 := by
      unfold BwenBoxRegime.M_fit
      have h1 :=
        pow2Z_mul_le_z T2.boxReg.M_r_nonneg T2.boxReg.M_r_nonneg hMr221 hMr221
        (by omega : (221 : Int) + 221 ≤ 442)
      have h2 :=
        pow2Z_mul_le_z Rat.natCast_nonneg (ratSq_nonneg _) hn20 h1 (by
        omega : (20 : Int) + 442 ≤
        462)
      exact Rat.le_trans h2 (pow2Z_le_of_le (by omega))
    -- Use `sTight` (`P.NormBounds β sTight`, `P.unifiedObj β sTight ≤ M_fit + M_reg_t2`) +
    -- `E_primal_t2`!
    let sTight : Fin P.effNg → Rat := fun k => rangeSum (P.g0 k) (P.g1 k) (fun c => (β c).abs)
    have hTightNB : P.NormBounds β sTight := fun k => by
      refine ⟨rangeSum_nonneg fun _ _ _ => rat_abs_nonneg _, ?_⟩
      have aux : ∀ m, P.g0 k ≤ m → m ≤ P.p →
          rangeSum (P.g0 k) m (fun c => ratSq (β c)) ≤ ratSq (rangeSum (P.g0 k) m (fun c =>
            (β c).abs)) := by
        intro m hm0 hmp; induction m with
        | zero =>
          have h0 : P.g0 k = 0 := by omega
          rw [h0]; simp only [rangeSum_empty]; unfold ratSq; grind
        | succ m ih =>
          by_cases heq : P.g0 k = m + 1
          · rw [heq]; simp only [rangeSum_empty]; unfold ratSq; grind
          · rw [rangeSum_step (by omega) (by omega), rangeSum_step (by omega) (by omega)]
            have hp := ih (by omega) (by omega)
            have hnn := rangeSum_nonneg (p := P.p) (g0 := P.g0 k) (g1 := m) (f := fun c =>
              (β c).abs) (fun _ _ _ => rat_abs_nonneg _)
            have hcross := Rat.mul_nonneg hnn (rat_abs_nonneg (β ⟨m, by omega⟩))
            have hsq := rat_abs_sq (β ⟨m, by omega⟩)
            have hexp : ratSq (rangeSum (P.g0 k) m (fun c => (β c).abs) + (β ⟨m, by omega⟩).abs) =
                ratSq (rangeSum (P.g0 k) m (fun c => (β c).abs)) +
                2 * (rangeSum (P.g0 k) m (fun c => (β c).abs) * (β ⟨m, by omega⟩).abs) +
                ratSq ((β ⟨m, by omega⟩).abs) := by unfold ratSq; grind
            rw [hexp, hsq]; grind
      exact aux (P.g1 k) (Nat.le_of_lt (P.hgPtrMono k)) (P.g1_le_p k)
    have hObjTight : P.unifiedObj β sTight ≤ T2.boxReg.M_fit + T2.M_reg_t2 := by
      have hreg := Tier2PrimalComp.t2_prefix_blockPen_le_M_reg T2 hBox P.effNg
      dsimp only at hreg
      have heq : finSum (fun k : Fin P.effNg =>
        if k.val < P.effNg then P.blockPen k β (sTight k) else 0) =
          finSum (fun k : Fin P.effNg => P.blockPen k β (sTight k)) := finSum_congr fun k =>
            by simp [k.isLt]
      have hreg2 : finSum (fun k : Fin P.effNg => P.blockPen k β (sTight k)) ≤ T2.M_reg_t2 := by
        rw [← heq]; exact hreg.2
      have hfitHalf : (1 / 2) * normSq (P.res β) ≤ T2.boxReg.M_fit := by
        have := normSq_nonneg (P.res β); grind
      unfold UnifiedProb.unifiedObj; dsimp only [sTight] at hreg2 ⊢; grind
    have hEp475 : T2.E_primal_t2 ≤ pow2Z 475 := by
      unfold Tier2DualGapRegime.E_primal_t2 BwenBoxRegime.E_primal_hi
      have hnp : (P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1 ≤ pow2Z 42 := by
        have hm :=
          pow2Z_mul_le_z Rat.natCast_nonneg Rat.natCast_nonneg hn20 hp20 (by
          omega : (20 : Int) +
          20 ≤ 40)
        have h1 : (P.n : Rat) ≤ pow2Z 40 := Rat.le_trans hn20 (pow2Z_le_of_le (by omega))
        have h2 : (P.p : Rat) ≤ pow2Z 40 := Rat.le_trans hp20 (pow2Z_le_of_le (by omega))
        have h3 : (1 : Rat) ≤ pow2Z 40 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
        have h42 : pow2Z 42 = 4 * pow2Z 40 := by
          rw [show (42 : Int) = ((2 : Nat) : Int) + 40 by omega, pow2Z_add, pow2Z_nat_eq 2]; grind
        have := pow2Z_pos 40; grind
      have hp121 : (P.p : Rat) + 1 ≤ pow2Z 21 := by
        have h1 : (1 : Rat) ≤ pow2Z 20 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
        have := pow2Z_add_one 20; grind
      have h512u : 512 * ((P.n : Rat) + (P.p : Rat) + 1) * u64 ≤ 1 := by
        have h1 : (P.n : Rat) + (P.p : Rat) + 1 ≤ pow2Z 42 := by
          have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a := P.p));
            grind
        have h512 : 512 * ((P.n : Rat) + (P.p : Rat) + 1) ≤ pow2Z 51 := by
          have := Rat.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Rat) ≤ 512)
          have h51 : (512 : Rat) * pow2Z 42 = pow2Z 51 := by
            rw [show (51 : Int) = ((9 : Nat) : Int) + 42 by omega, pow2Z_add, pow2Z_nat_eq 9]; grind
          grind only
        have hm := pow2Z_mul_le_z (by
          have := Rat.natCast_nonneg (a := P.n);
          have := Rat.natCast_nonneg (a := P.p); grind)
          (Rat.le_of_lt u64_pos) h512 u64_le_pow2Z_z (by omega : (51 : Int) + (-53) ≤ 0)
        rwa [pow2Z_zero] at hm
      have h256u : 256 * ((P.p : Rat) + 1) * ((P.p : Rat) + 1) * u64 ≤ 1 := by
        have hsq := pow2Z_mul_le_z (by
          have := Rat.natCast_nonneg (a := P.p);
          grind) (by
          have := Rat.natCast_nonneg (a := P.p);
          grind) hp121 hp121 (by omega : (21 : Int) + 21 ≤ 42)
        have h256 : 256 * (((P.p : Rat) + 1) * ((P.p : Rat) + 1)) ≤ pow2Z 50 := by
          have := Rat.mul_le_mul_of_nonneg_left hsq (by decide : (0 : Rat) ≤ 256)
          have h50 : (256 : Rat) * pow2Z 42 = pow2Z 50 := by
            rw [show (50 : Int) = ((8 : Nat) : Int) + 42 by omega, pow2Z_add, pow2Z_nat_eq 8]; grind
          grind only
        have hm := pow2Z_mul_le_z (by
          have := Rat.natCast_nonneg (a := P.p);
          have :=
          Rat.mul_nonneg (show 0 ≤ (P.p : Rat) + 1 by grind) (show 0 ≤ (P.p : Rat) + 1 by grind);
          grind)
          (Rat.le_of_lt u64_pos) h256 u64_le_pow2Z_z (by omega : (50 : Int) + (-53) ≤ 0)
        rw [pow2Z_zero] at hm; grind
      have hMreg1 : T2.boxReg.M_reg ≤ T2.M_reg_t2 := by
        unfold Tier2DualGapRegime.M_reg_t2; have := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.2.2.1; grind
      have ht1 :=
        Rat.mul_le_mul_of_nonneg_right h512u (Rat.add_nonneg T2.boxReg.M_fit_nonneg
        T2.boxReg.M_reg_nonneg)
      have ht3 := Rat.mul_le_mul_of_nonneg_right h256u (by grind : 0 ≤ T2.M_reg_t2 + 1)
      have ht2 : 512 * ((P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) +
        1) * (T2.boxReg.M_r + T2.R.M_ρ + 1) * eta64 ≤ pow2Z 470 := by
        have hR : T2.boxReg.M_r + T2.R.M_ρ + 1 ≤ pow2Z 223 := by
          have h1 : T2.R.M_ρ ≤ pow2Z 221 :=
            Rat.le_trans T2.R.hNoOverflow.2.2.2.2.1 (pow2Z_le_of_le (by omega))
          have h2 : (1 : Rat) ≤ pow2Z 221 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
          have h223 : pow2Z 223 = 4 * pow2Z 221 := by
            rw [show (223 : Int) = ((2 : Nat) : Int) + 221 by omega, pow2Z_add, pow2Z_nat_eq 2];
            grind
          have := pow2Z_pos 221; grind
        have h512 : 512 * ((P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1) ≤
          pow2Z 51 := by
          have := Rat.mul_le_mul_of_nonneg_left hnp (by decide : (0 : Rat) ≤ 512)
          have h51 : (512 : Rat) * pow2Z 42 = pow2Z 51 := by
            rw [show (51 : Int) = ((9 : Nat) : Int) + 42 by omega, pow2Z_add, pow2Z_nat_eq 9]; grind
          grind only
        have hm1 := pow2Z_mul_le_z (by
          have := Rat.natCast_nonneg (a := P.n);
          have := Rat.natCast_nonneg (a := P.p);
          have := Rat.mul_nonneg this (Rat.natCast_nonneg (a := P.n)); grind)
          (by
            have := T2.boxReg.M_r_nonneg; have := T2.R.hMρ;
            grind) h512 hR (by omega : (51 : Int) + 223 ≤ 274)
        exact pow2Z_mul_le_z (Rat.mul_nonneg (by
          have := Rat.natCast_nonneg (a := P.n);
          have := Rat.natCast_nonneg (a := P.p);
          have := Rat.mul_nonneg this (Rat.natCast_nonneg (a := P.n)); grind)
          (by
            have := T2.boxReg.M_r_nonneg; have := T2.R.hMρ;
            grind)) (Rat.le_of_lt eta64_pos) hm1 eta64_le_pow2Z_z (by omega)
      have ht4 : 256 * ((P.p : Rat) + 1) * (T2.R.M_w + T2.R.M_β + 1) * eta64 ≤ pow2Z 470 := by
        have hW : T2.R.M_w + T2.R.M_β + 1 ≤ pow2Z 102 := by
          have h1 : (1 : Rat) ≤ pow2Z 100 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
          have h102 : pow2Z 102 = 4 * pow2Z 100 := by
            rw [show (102 : Int) = ((2 : Nat) : Int) + 100 by omega, pow2Z_add, pow2Z_nat_eq 2];
            grind
          have := T2.R.hNoOverflow.2.2.2.2.2.1; have := T2.R.hNoOverflow.2.2.1;
            have := pow2Z_pos 100; grind
        have h256 : 256 * ((P.p : Rat) + 1) ≤ pow2Z 29 := by
          have := Rat.mul_le_mul_of_nonneg_left hp121 (by decide : (0 : Rat) ≤ 256)
          have h29 : (256 : Rat) * pow2Z 21 = pow2Z 29 := by
            rw [show (29 : Int) = ((8 : Nat) : Int) + 21 by omega, pow2Z_add, pow2Z_nat_eq 8]; grind
          grind only
        have hm1 := pow2Z_mul_le_z (by
          have := Rat.natCast_nonneg (a := P.p);
          grind) (by
          have := T2.R.hMw; have := T2.R.hMβ;
          grind) h256 hW (by omega : (29 : Int) + 102 ≤ 131)
        exact pow2Z_mul_le_z (Rat.mul_nonneg (by
          have := Rat.natCast_nonneg (a := P.p);
          grind) (by have := T2.R.hMw; have := T2.R.hMβ; grind))
          (Rat.le_of_lt eta64_pos) hm1 eta64_le_pow2Z_z (by omega)
      have h363 : pow2Z 363 ≤ pow2Z 470 := pow2Z_le_of_le (by omega)
      have h1_470 : (1 : Rat) ≤ pow2Z 470 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      have h475 : pow2Z 475 = 32 * pow2Z 470 := by
        rw [show (475 : Int) = ((5 : Nat) : Int) + 470 by omega, pow2Z_add, pow2Z_nat_eq 5]; grind
      have hρEq : T2.boxReg.M_ρ = T2.R.M_ρ := rfl
      rw [hρEq]; have := pow2Z_pos 470; grind
    have hPhiTight := hPhiUbAll sTight hTightNB
    have h363 : pow2Z 363 ≤ pow2Z 475 := pow2Z_le_of_le (by omega)
    have h470 : pow2Z 470 ≤ pow2Z 475 := pow2Z_le_of_le (by omega)
    have h477 : pow2Z 477 = 4 * pow2Z 475 := by
      rw [show (477 : Int) = ((2 : Nat) : Int) + 475 by omega, pow2Z_add, pow2Z_nat_eq 2]; grind
    have := pow2Z_pos 475
    exact Rat.le_trans (by grind : pHi ≤ pow2Z 477) (pow2Z_le_of_le (by omega))
  have hPhiUb : pHi ≤ P.unifiedObj β sβ + T2.E_primal_t2 := hPhiUbAll sβ hsβ
  have hSub950 : (pHi - dLo).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn hDiffNN]
    have h1 := (rat_abs_le_iff.mp hDloAbs).1
    have h800 : pow2Z 800 ≤ pow2Z 900 := pow2Z_le_of_le (by omega)
    have h901 := pow2Z_add_one 900
    exact Rat.le_trans (by grind : pHi - dLo ≤ pow2Z 901) (pow2Z_le_of_le (by omega))
  refine ⟨hβNear, hSub950, fun gapHi hgapGe hgapLe => ?_⟩
  have hCblkNN : 0 ≤ T2.C_blk_dual + (P.p : Rat) * T2.C_coord_global +
    (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X := by
    have hδPos := T2.hsc.1
    have h1 : 0 ≤ T2.C_blk_dual := by
      unfold Tier2DualGapRegime.C_blk_dual
      have :=
        rat_div_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a :=
        P.p)) T2.R.hMw) (by decide : (0 : Rat) < 2)
      have := rat_div_nonneg T2.R.hMw hδPos
      have hδ2 : 0 < ratSq T2.δ_sc := rat_mul_pos hδPos hδPos
      have := rat_div_nonneg (Rat.add_nonneg
        (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by
          decide : (0 : Rat) ≤
          4) (Rat.natCast_nonneg (a := P.p))) (Rat.natCast_nonneg (a :=
          P.p))) (ratSq_nonneg T2.R.M_w))
        (rat_div_nonneg (Rat.mul_nonneg (by
          decide : (0 : Rat) ≤
          256) (ratSq_nonneg T2.R.M_w)) hδ2)) hρMin
      grind
    have h2 : 0 ≤ T2.C_coord_global := by
      unfold Tier2DualGapRegime.C_coord_global
      exact rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by
        decide : (0 : Rat) ≤
        4) (Rat.natCast_nonneg (a := P.n))) (ratSq_nonneg T2.R.M_X))
        (by
          have :=
          Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a :=
          P.p))) (ratSq_nonneg T2.R.M_X); grind)) hρMin
    have h3 :=
      Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a :=
      P.p))) (ratSq_nonneg T2.R.M_X)
    have h4 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) h2
    grind
  have hCdualPos : 0 < T2.C_dual_t2 := by
    unfold Tier2DualGapRegime.C_dual_t2
    have := Rat.mul_nonneg (rat_div_nonneg (by decide : (0 : Rat) ≤ 2) hρMin) hCblkNN; grind
  have hMinL : P.unifiedObj β sβ - P.unifiedObj T2.βstar T2.sStar ≤
      (tolVal - T2.E_cert_t2) / ((1 + 4 * u64) * T2.C_dual_t2) := by
    have : min ((tolVal - T2.E_cert_t2) / ((1 + 4 * u64) * T2.C_dual_t2)) T2.ε_ident ≤
        (tolVal - T2.E_cert_t2) / ((1 + 4 * u64) * T2.C_dual_t2) := by
      change (if _ then _ else _) ≤ _; split <;> grind
    exact Rat.le_trans hTarget this
  have hSubLe : pHi - dLo ≤ T2.C_dual_t2 * (P.unifiedObj β sβ - P.unifiedObj T2.βstar T2.sStar) +
      ((1 + (P.p : Rat) * T2.C_coord_global) * T2.boxReg.δ_res2 + T2.E_primal_t2 +
        T2.E_dual_t2) := by
    have hm := Rat.mul_le_mul_of_nonneg_left hDistDiv hCblkNN
    unfold Tier2DualGapRegime.C_dual_t2; grind
  rw [rat_abs_of_nn hDiffNN] at hgapLe
  have h1u : 0 < (1 + 4 * u64) * T2.C_dual_t2 := rat_mul_pos (by have := u64_pos; grind) hCdualPos
  have hMulSub := Rat.mul_le_mul_of_nonneg_left hSubLe (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
  have hMulTar := Rat.mul_le_mul_of_nonneg_left hMinL (Rat.le_of_lt h1u)
  have hcan : (1 + 4 * u64) * T2.C_dual_t2 * ((tolVal -
    T2.E_cert_t2) / ((1 + 4 * u64) * T2.C_dual_t2)) =
      tolVal - T2.E_cert_t2 := by grind
  rw [hcan] at hMulTar
  unfold Tier2DualGapRegime.E_cert_t2 at hMulTar
  exact ⟨by grind, by grind⟩

/-- **Tier-2 Completeness for `bwen_check_cert_validated` (`<= std3`, zero `maxHeartbeats`):**
Guarantees `return true`, `out'.certified = 1#64`, `out'.errCode = 0#64`, and full
`UnifiedCertWitness`! -/
public theorem bwen_check_cert_validated_t2_comp_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hPrimal : Γ.Has "bwen_primal_upper" bwenPrimalUpperT2CompSpec)
    (hDual : Γ.Has "bwen_dual_lower" bwenDualLowerT2CompSpec) :
    ∀ xs m Q X, bwenCheckCertValidatedT2CompSpec xs m Q X →
      Func.wp Γ bwen_check_cert_validated_body xs m Q X := by
  rintro ⟨probPtr, betaPtr, thetaPtr, tol, work2nPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, T2, sβ, betaWs, thetaWs, w2nWs, out0, Rm, hm, hVal, hbNe, htNe, hwNe,
      hbetaL, hthetaL, hw2nL, htolF, htolNN, hBetaFin, hBox, hsβ, hIdent, hIdentFp,
      hEcertLt, hTarget, hThetaBd, hQ⟩
  unfold Func.wp bwen_check_cert_validated_body
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hQp : BoxP _ := ⟨hQ⟩; clear hQ
  have hmUnfold : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 thetaPtr thetaWs ⋆
      array64 work2nPtr w2nWs ⋆
      array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo,
        out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆ Rm) mem := hm
  clear hm
  have htolGe0 : fcmpLeaf .ge .d tol 0#64 = true := (fcmpLeaf_ge_zero_iff htolF).mpr htolNN
  sym =>
    fsteps
    · ftactic =>
        let outInit : BwenCertOutStruct :=
          ⟨ivNInfBits, ivPInfBits, ivPInfBits, ivPInfBits, out0.tmp_lo, out0.tmp_hi,
            0#64, out0.screenedCount, bwenErrOk⟩
        refine head_wp_call (vs := (probPtr, betaPtr, work2nPtr, outPtr, ())) rfl
          (hPrimal (probPtr, betaPtr, work2nPtr, outPtr, ()) _ _ X
            ⟨ps, pb, P, T2, betaWs, w2nWs, outInit, array64 thetaPtr thetaWs ⋆ Rm, ?_,
              hVal, hbetaL, hw2nL, hBetaFin, hBox,
              fun w2nWs1 out1 m1 hw2n1 hm1 hPhiF hBoxU ⟨sβ', hsβ', hPhiLo, hPhiUbAll⟩ => ?_⟩)
        · dsimp only [BwenCertOutMem, BwenCertOutStruct.toWords, outInit, ivNInfBits, ivPInfBits,
            bwenErrOk]
          framecalc
        · dsimp only
          have hβNear : normSq (vecSub β T2.βstar) ≤
              min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))) := by
            have hρMin := T2.R.hρMinPos
            have hDist := unifiedObj_strong_convex_dist_sq_rat P hρMin T2.R.hrhoLo hBox hsβ
              T2.hsc.2.1 T2.hsc.2.2.1 T2.hsc.2.2.2.1
            have hMinR : P.unifiedObj β sβ - P.unifiedObj T2.βstar T2.sStar ≤ T2.ε_ident := by
              have : min ((f64ValRat tol -
                T2.E_cert_t2) / ((1 + 4 * u64) * T2.C_dual_t2)) T2.ε_ident ≤ T2.ε_ident := by
                change (if _ then _ else _) ≤ _; split <;> grind
              exact Rat.le_trans hTarget this
            have h1 := rat_div_le_div_of_nonneg_right hDist (by grind : 0 < T2.R.ρMin / 2)
            have he1 : (T2.R.ρMin / 2) * normSq (vecSub β T2.βstar) / (T2.R.ρMin / 2) =
              normSq (vecSub β T2.βstar) := by grind
            have he2 : (P.unifiedObj β sβ - P.unifiedObj T2.βstar T2.sStar) / (T2.R.ρMin / 2) =
                (2 / T2.R.ρMin) * (P.unifiedObj β sβ - P.unifiedObj T2.βstar T2.sStar) := by grind
            rw [he1, he2] at h1
            have h2 :=
              Rat.mul_le_mul_of_nonneg_left hMinR (rat_div_nonneg (by decide : (0 : Rat) ≤ 2) hρMin)
            unfold Tier2DualGapRegime.ε_ident at h2
            have h3 : (2 / T2.R.ρMin) *
              ((T2.R.ρMin / 4) * min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident)))) =
                (1 / 2) * min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))) := by grind
            have hmnNN : 0 ≤ min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))) := by
              change 0 ≤ if ratSq (T2.δ_sc / 2) ≤ ratSq (T2.δ_sc / (4 * T2.L_ident)) then
                ratSq (T2.δ_sc / 2) else ratSq (T2.δ_sc / (4 * T2.L_ident))
              split <;> exact ratSq_nonneg _
            rw [h3] at h2; grind
          sym =>
            fsteps
            ftactic =>
              refine head_wp_call (vs := (probPtr, betaPtr, thetaPtr, outPtr, ())) rfl
                (hDual (probPtr, betaPtr, thetaPtr, outPtr, ()) m1 _ X
                  ⟨ps, pb, P, T2, betaWs, thetaWs, out1, array64 work2nPtr w2nWs1 ⋆ Rm,
                    sep_cast hm1 (by sep_perm), hVal, hbNe, hbetaL, hthetaL, hBetaFin, hBox,
                    hIdent, hβNear, hIdentFp, hThetaBd,
                    fun out2 m2 hp2 hm2 hDloF hDloAbs ⟨C, hDloC, hCb⟩ hDloGap => ?_⟩)
              have hm2' : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
                  array64 thetaPtr thetaWs ⋆ array64 work2nPtr w2nWs1 ⋆
                  array64 outPtr [out2.D_lo, out2.P_hi, out2.gap_hi, out2.rad_hi, out2.tmp_lo,
                    out2.tmp_hi, out2.certified, out2.screenedCount, out2.errCode] ⋆ Rm) m2 :=
                sep_cast hm2 (by dsimp only [BwenCertOutMem, BwenCertOutStruct.toWords]; sep_perm)
              have hWeakD : f64ValRat out2.D_lo ≤ P.unifiedObj β sβ' :=
                Rat.le_trans hDloC (P.weak_duality hBox hsβ' hCb)
              have hMath := t2_checkCert_gap_math T2 (_θ := θ) hBox hsβ hsβ' hEcertLt hTarget
                (hp2 ▸ hPhiLo) (fun s' hs' => hp2 ▸ hPhiUbAll s' hs') hWeakD hDloAbs hDloGap
              clear hm2 hm1; dsimp only
              sym =>
                fsteps
                ftactic =>
                  refine head_wp_call (vs := (out2.P_hi, out2.D_lo, ())) rfl
                    (hSubHi (out2.P_hi, out2.D_lo, ()) m2 _ X
                      ⟨hp2 ▸ hPhiF, hDloF, hMath.2.1, fun gapHi hgapF hgapGe hgapLe => ?_⟩)
                  obtain ⟨hgapNN, hgapLeTol⟩ := hMath.2.2 (f64ValRat gapHi) hgapGe hgapLe
                  sym =>
                    fsteps
                    · ftactic =>
                        refine head_wp_call (vs := (0x4000000000000000#64, gapHi, ())) rfl
                          (hMulHi (0x4000000000000000#64, gapHi, ()) _ _ X fun twoGap _ => ?_)
                        sym =>
                          fsteps
                          ftactic =>
                            refine head_wp_call (vs := (twoGap, ())) rfl
                              (hSqrtHi (twoGap, ()) _ _ X fun radHi _ => ?_)
                            sym =>
                              fsteps
                              · tactic =>
                                  refine hQp.unbox w2nWs1
                                    ⟨out2.D_lo, out2.P_hi, gapHi, radHi, out2.tmp_lo,
                                      out2.tmp_hi, 1#64, out2.screenedCount, bwenErrOk⟩
                                    _ hw2n1 ?_ rfl rfl
                                    ⟨hbetaL, htolF, htolNN, hDloF, hp2 ▸ hPhiF, hgapF, hgapNN,
                                      hgapLeTol, hgapGe, hBetaFin, sβ', θ, C,
                                      hBoxU, hsβ', hp2 ▸ hPhiLo, hDloC, hCb⟩
                                  dsimp only [BwenCertOutMem, BwenCertOutStruct.toWords, bwenErrOk]
                                  framecalc
                              · tactic =>
                                  have h1 := (fcmpLeaf_eq_rat_le hgapF htolF).mpr hgapLeTol
                                  have h2 : fcmpLeaf .le .d gapHi tol = false := by assumption
                                  rw [h1] at h2; cases h2
                    · tactic =>
                        have h1 := (fcmpLeaf_ge_zero_iff hgapF).mpr hgapNN
                        have h2 : fcmpLeaf .ge .d gapHi 0#64 = false := by assumption
                        rw [h1] at h2; cases h2
                    · tactic => exact False.elim (not_iv_is_finite_false hgapF (by assumption))
    · tactic => exact False.elim (not_iv_is_finite_false htolF (by assumption))

#assert_std3 bwen_rescale_kaczmarz_t2_comp_wp
#assert_std3 bwen_rescale_compute_alpha_t2_comp_wp
#assert_std3 bwen_rescale_dual_for_beta_t2_comp_wp
#assert_std3 bwen_check_cert_validated_t2_comp_wp

end

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2RescaleCertComp
