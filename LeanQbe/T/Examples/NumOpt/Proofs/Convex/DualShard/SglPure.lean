/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.SliceAndElitist
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.GroupConjHiCases
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualShard.SglPure`: Pure Group-SGL Evaluator WP Proof (`<= std3`)

Verifies `bwen_ds_sgl_pure_eval` (`bwen_dual_shard.h`) with `0` `sorry` and `0` `maxHeartbeats`
overrides.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk false
set_option framecalc.normIdx false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualShard.SglPure

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.DualShard
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHiCases
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Helpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.SliceAndElitist
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Group-SGL Helpers -/

private theorem finSum_eq_of_dim {m1 m2 : Nat} (hm : m1 = m2)
    (f1 : Fin m1 → Rat) (f2 : Fin m2 → Rat)
    (hall : ∀ k (h1 : k < m1) (h2 : k < m2), f1 ⟨k, h1⟩ = f2 ⟨k, h2⟩) :
    finSum f1 = finSum f2 := by
  subst hm; exact finSum_congr fun i => hall i.val i.isLt i.isLt

private theorem groupSgl_pure_blockConj_ds (P : UnifiedProb) (g : Fin P.effNg)
    (v : RVec P.p) {s : RVec P.p} {sqHi normHi : Rat}
    (hkind : P.gKind g = .groupSgl)
    (hsNN : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g → 0 ≤ s j)
    (hsBd : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      v j - P.lamPos j ≤ s j ∧ -v j - P.lamNeg j ≤ s j)
    (hsq : rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (s j)) ≤ sqHi)
    (hnormNN : 0 ≤ normHi) (hnormSq : sqHi ≤ ratSq normHi)
    (hnormLe : normHi ≤ P.gWeight g) :
    P.BlockConjBound g v 0 := by
  let u : RVec P.p := fun j => ratSoftAsym (P.lamPos j) (P.lamNeg j) (v j)
  have huLe : rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (u j)) ≤ ratSq (P.gWeight g) := by
    have hpt : rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (u j)) ≤
        rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (s j)) := by
      unfold rangeSum
      refine finSum_le fun j => ?_
      split
      · rename_i hlt
        have ⟨hp, hn⟩ := hsBd j hlt.1 hlt.2
        have hlp := P.hlamPos j; have hln := P.hlamNeg j
        have hle : (u j).abs ≤ s j := by
          dsimp only [u]; unfold ratSoftAsym
          by_cases hgt : P.lamPos j < v j
          · simp only [hgt, ↓reduceIte, rat_abs_eq]; split <;> grind
          · by_cases hlt' : v j < -P.lamNeg j
            · simp only [hgt, hlt', ↓reduceIte, rat_abs_eq]; split <;> grind
            · simp only [hgt, hlt', ↓reduceIte]; exact hsNN j hlt.1 hlt.2
        have hsq' := ratSq_le_of_le_nonneg (rat_abs_nonneg (u j)) hle
        have habsSq : ratSq (u j).abs = ratSq (u j) := by
          unfold ratSq; rw [rat_abs_eq]; split <;> grind
        rwa [habsSq] at hsq'
      · exact Rat.le_refl
    exact Rat.le_trans hpt
      (Rat.le_trans hsq (Rat.le_trans hnormSq (ratSq_le_of_le_nonneg hnormNN hnormLe)))
  have h0sum : rangeSum (p := P.p) (P.g0 g) (P.g1 g) (fun _ => (0 : Rat)) = 0 := by
    unfold rangeSum
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by split <;> rfl), finSum_zero]
  exact groupSgl_infconv_blockConj P g v u (fun _ => 0) hkind huLe
    (fun j _ _ z _ _ => by
      have hlp := P.hlamPos j; have hln := P.hlamNeg j
      have hrho_nn : 0 ≤ (P.rho j / 2) * ratSq z :=
        Rat.mul_nonneg (rat_div_nonneg (P.hrho j) (by decide)) (ratSq_nonneg z)
      have hvu : -P.lamNeg j ≤ v j - u j ∧ v j - u j ≤ P.lamPos j := by
        dsimp only [u]; unfold ratSoftAsym
        by_cases hgt : P.lamPos j < v j
        · simp [hgt]; grind
        · by_cases hlt : v j < -P.lamNeg j
          · simp [hgt, hlt]; grind
          · simp [hgt, hlt]; grind
      unfold UnifiedProb.penCoord ratPosPart ratNegPart
      by_cases hz : 0 ≤ z
      · by_cases hz0 : z ≤ 0
        · have : z = 0 := by grind
          subst this; simp [ratSq]; grind
        · simp only [hz, hz0, ↓reduceIte]
          have := Rat.mul_le_mul_of_nonneg_right hvu.2 hz; grind
      · have hz' : z ≤ 0 := by grind
        simp only [hz, hz', ↓reduceIte]
        have := Rat.mul_le_mul_of_nonneg_right (by grind : -(v j - u j) ≤ P.lamNeg j)
          (by grind : 0 ≤ -z); grind)
    (by rw [h0sum]; exact Rat.le_refl)

/-! ## 2. `bwen_ds_sgl_pure_eval_wp` -/

private c0_subexpr! dsSglPureFallbackSub from bwen_ds_sgl_pure_eval_body at
  [to_group, body 0, to_jnz, jnzF, after_call "f64_sqrt_hi"]

private c0_subexpr! dsSglPureFbSoftSub from dsSglPureFallbackSub at
  [to_group, entry, to_group, body 0, to_group, body 0, to_jnz, jnzT,
   after_call "iv_dot_f64", to_jnz, jnzT, to_group, body 0]

private theorem ds_sgl_pure_fb_soft_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {Jf : Cont [f64, i64]}
    {probPtr g0 g1 thetaPtr outPtr sqFb jf : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {thetaWs : List (BitVec 64)}
    {out0 out3 : BwenDsOutStruct} {ab0 ab3 : DsAuxBufs} {R : Mem 64 → Prop} {mC : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hMeta : ValidatedMeta ps pb)
    (hg1p : g1.toNat ≤ ps.p.toNat) (hjfLo : g0.toNat ≤ jf.toNat) (hjfLt : jf.toNat < g1.toNat)
    (hloLe : f64ValRat out3.tmp_lo ≤
      dot (fun i : Fin ps.n.toNat =>
          f64ValRat (((pb.xWs.drop (jf.toNat * ps.n.toNat)).take ps.n.toNat).getD i.val 0#64))
        (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)))
    (hhiGe : dot (fun i : Fin ps.n.toNat =>
          f64ValRat (((pb.xWs.drop (jf.toNat * ps.n.toNat)).take ps.n.toNat).getD i.val 0#64))
        (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)) ≤
      f64ValRat out3.tmp_hi)
    (hSqFb : f64IsFinite sqFb = true →
      ∀ (P : UnifiedProb), ValidatedProb ps pb P →
        ∃ sVec : RVec P.p,
          rangeSum g0.toNat jf.toNat (fun c => ratSq (sVec c)) ≤ f64ValRat sqFb ∧
          ∀ c : Fin P.p, g0.toNat ≤ c.val → c.val < jf.toNat →
            let v := P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c
            0 ≤ sVec c ∧ v - P.lamPos c ≤ sVec c ∧ -v - P.lamNeg c ≤ sVec c)
    (hme2 : DsOutMetaEq out3 out0) (hreg2 : out3.partial_reg_hi = out0.partial_reg_hi)
    (hs43 : ab3.s4Ws.length = 4) (ha23 : ab3.a2Ws.length = 4)
    (hv13 : ab3.vloWs.length = ab0.vloWs.length) (hv23 : ab3.vhiWs.length = ab0.vhiWs.length)
    (hcn3 : ab3.cnWs.length = ab0.cnWs.length) (hscr3 : ab3.scrBs = ab0.scrBs)
    (hmC : (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
      BwenDsOutMem outPtr out3 ⋆ DsAuxMem out0 ab3 ⋆ R) mC)
    (hFail : ∀ (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      DsOutMetaEq out' out0 → out'.partial_reg_hi = out0.partial_reg_hi →
      ab'.s4Ws.length = 4 → ab'.a2Ws.length = 4 →
      ab'.vloWs.length = ab0.vloWs.length → ab'.vhiWs.length = ab0.vhiWs.length →
      ab'.cnWs.length = ab0.cnWs.length → ab'.scrBs = ab0.scrBs →
      (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' →
      Q (false, ()) m')
    (hNext : ∀ (sqNext : BitVec 64),
      (f64IsFinite sqNext = true →
        ∀ (P : UnifiedProb), ValidatedProb ps pb P →
          ∃ sVec : RVec P.p,
            rangeSum g0.toNat (jf.toNat + 1) (fun c => ratSq (sVec c)) ≤ f64ValRat sqNext ∧
            ∀ c : Fin P.p, g0.toNat ≤ c.val → c.val < jf.toNat + 1 →
              let v := P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c
              0 ≤ sVec c ∧ v - P.lamPos c ≤ sVec c ∧ -v - P.lamNeg c ≤ sVec c) →
      Jf (sqNext, jf + 1#64, ()) mC) :
    wp Γ Q X (dsSglPureFbSoftSub probPtr outPtr (Jf, ()) sqFb jf) mC := by
  unfold dsSglPureFbSoftSub
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hp58 : ps.p.toNat < 2 ^ 58 := by unfold bwenMaxDim at hpM; omega
  have hlpL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmCU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
        ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi,
        ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      (if ps.nGroups = 0#64 then emp
       else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
            array64 ps.pGroupW pb.gWws) ⋆
      array64 thetaPtr thetaWs ⋆
      array64 outPtr [out3.D_lo, out3.P_hi, out3.gap_hi, out3.rad_hi,
        out3.tmp_lo, out3.tmp_hi, out3.inv_1mc_hi, out3.ct_hi, out3.eta_n,
        out3.partial_conj_hi, out3.partial_reg_hi, out3.pS4, out3.pA2_4,
        out3.pCacheVlo, out3.pCacheVhi, out3.pCacheCn, out3.pScreenOut,
        out3.screenBase, out3.certified, out3.screenedCount, out3.errCode] ⋆
      DsAuxMem out0 ab3 ⋆ R) mC := by
    unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem BwenDsOutStruct.toWords at hmC
    exact sep_cast hmC (by ac_rfl)
  clear hmC
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [f64])
        (fun (sj, ()) m' => m' = mC ∧
          (f64IsFinite sj = true →
            let vLo := out3.tmp_lo
            let vHi := out3.tmp_hi
            let lp := pb.lpWs.getD jf.toNat 0#64
            let ln := pb.lnWs.getD jf.toNat 0#64
            0 ≤ f64ValRat sj ∧
            ∀ v : Rat, f64ValRat vLo ≤ v → v ≤ f64ValRat vHi →
              v - f64ValRat lp ≤ f64ValRat sj ∧ -v - f64ValRat ln ≤ f64ValRat sj))
        (fun _ (sj, ()) m' ⟨hm', hsjBd⟩ => by
          subst m'
          sym =>
            fsteps_nogrp
            · fcall hMulHi; rename_i sj2 hSj2
              fsteps_nogrp
              fcall hAddHi; rename_i sqNext hSqNext
              fsteps_nogrp
              tactic =>
                have hsjF : f64IsFinite sj = true :=
                  (f64IsFinite_iff_expMask sj).mpr (by assumption)
                intro hSNF P hVal
                obtain ⟨hsqKF, hsj2F, haddLe⟩ := hSqNext hSNF
                obtain ⟨_, _, hmulLe⟩ := hSj2 hsj2F
                obtain ⟨sPrev, hsumP, hbdP⟩ := hSqFb hsqKF P hVal
                have hPn := hVal.1; have hPp := hVal.2.1
                have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                let sNext : RVec P.p := fun c => if c.val = jf.toNat then f64ValRat sj else sPrev c
                refine ⟨sNext, ?_, fun c hc1 hc2 => ?_⟩
                · have hst := rangeSum_update (p := P.p) (g0 := g0.toNat) (j := jf.toNat)
                    (by omega) (by omega) (fun c => ratSq (sPrev c)) (ratSq (f64ValRat sj))
                  have hcongr : rangeSum g0.toNat (jf.toNat + 1) (fun c => ratSq (sNext c)) =
                      rangeSum g0.toNat (jf.toNat + 1)
                        (fun c =>
                          if c.val = jf.toNat then ratSq (f64ValRat sj) else ratSq (sPrev c)) :=
                    rangeSum_congr fun c _ _ => by dsimp only [sNext]; split <;> rfl
                  have hsqLe : ratSq (f64ValRat sj) ≤ f64ValRat sj2 := by unfold ratSq; exact hmulLe
                  rw [hcongr, hst]; grind
                · dsimp only [sNext]
                  by_cases heq : c.val = jf.toNat
                  · simp only [heq, ↓reduceIte]
                    have hCc := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c
                    have hdotEq : dot (fun i : Fin ps.n.toNat =>
                        f64ValRat
                          (((pb.xWs.drop (jf.toNat * ps.n.toNat)).take ps.n.toNat).getD i.val 0#64))
                        (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)) =
                        P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c := by
                      unfold dot UnifiedProb.xtVec UnifiedProb.col
                      refine finSum_eq_of_dim hPn _ _ fun i hi1 hi2 => ?_
                      have h1 : ((pb.xWs.drop (jf.toNat * ps.n.toNat)).take ps.n.toNat).getD i 0#64
                        =
                          pb.xWs.getD (jf.toNat * P.n + i) 0#64 := by
                        rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi1,
                          List.getElem?_drop, hPn]; rfl
                      dsimp only; rw [h1, ← heq, (hX ⟨i, hi2⟩ c).2]
                    have hbd2 := (hsjBd hsjF).2 _ (hdotEq ▸ hloLe) (hdotEq ▸ hhiGe)
                    rw [← heq, hCc.2.1, hCc.2.2.2.1] at hbd2
                    exact ⟨(hsjBd hsjF).1, hbd2.1, hbd2.2⟩
                  · simp only [heq, ↓reduceIte]; exact hbdP c hc1 (by omega)
            · tactic =>
                let outE : BwenDsOutStruct := { out3 with errCode := bwenErrDualNonfin }
                refine hFail outE ab3 _ hme2 hreg2 hs43 ha23 hv13 hv23 hcn3 hscr3 ?_
                rw [dsAuxMem_eq_of_meta (out1 := outE) ab3 hme2]
                dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords, BwenDsOutMem,
                  BwenDsOutStruct.toWords, outE, bwenErrDualNonfin]; framecalc)
        (fun Jsh hJsh => by
          sym =>
            fsteps
            fcall hSubHi; rename_i sp hsp
            fsteps
            fcall hSubHi; rename_i sn hsn
            ftactic =>
              clear hmCU hNext hFail
              sym =>
                fsteps
                all_goals tactic =>
                  refine ⟨rfl, fun hRetF => ?_⟩
                  first
                  | exact absurd (by decide) ((f64IsFinite_iff_expMask _).mp hRetF)
                  | (have hspF : f64IsFinite sp = true :=
                    (f64IsFinite_iff_expMask sp).mpr (by assumption)
                     have hsnF : f64IsFinite sn = true :=
                       (f64IsFinite_iff_expMask sn).mpr (by assumption)
                     have hglp : pb.lpWs[jf.toNat]'(by omega) = pb.lpWs.getD jf.toNat 0#64 :=
                       getElem_eq_getD _ 0#64 (by omega) rfl
                     have hgln : pb.lnWs[jf.toNat]'(by omega) = pb.lnWs.getD jf.toNat 0#64 :=
                       getElem_eq_getD _ 0#64 (by omega) rfl
                     rw [hglp] at hsp; rw [hgln] at hsn
                     refine ⟨(ds_soft_hi_bounds (v := f64ValRat out3.tmp_lo) Rat.le_refl
                       (Rat.le_trans hloLe hhiGe) hsp hsn hspF hsnF rfl
                         (by simp only [show (0 : BitVec 64) = 0#64 from rfl] at *
                             simp only [*, ↓reduceIte, Bool.false_eq_true])).2.1,
                       fun v hv1 hv2 => (ds_soft_hi_bounds hv1 hv2 hsp hsn hspF hsnF rfl
                         (by simp only [show (0 : BitVec 64) = 0#64 from rfl] at *
                             simp only [*, ↓reduceIte, Bool.false_eq_true])).2.2⟩))

private theorem ds_sgl_pure_fallback_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr g0 g1 gw thetaPtr outPtr sqHi j normHi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {thetaWs : List (BitVec 64)}
    {out0 outL : BwenDsOutStruct} {ab0 abL : DsAuxBufs} {R : Mem 64 → Prop} {mL : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hMeta : ValidatedMeta ps pb) (hCtx : DualCtxSound ps.n.toNat thetaWs out0)
    (_hg01 : g0.toNat ≤ g1.toNat) (hg1p : g1.toNat ≤ ps.p.toNat)
    (hgwF : f64IsFinite gw = true)
    (hCacheL : out0.pCacheVlo ≠ 0#64 →
      ab0.vloWs.length = ps.p.toNat ∧ ab0.vhiWs.length = ps.p.toNat ∧ ab0.cnWs.length = ps.p.toNat)
    (hjEq : j.toNat = g1.toNat)
    (hXdone : ∀ c : Nat, g0.toNat ≤ c → c < j.toNat → ValidatedColX pb ps.n.toNat c)
    (hSqInv : f64IsFinite sqHi = true →
      ∀ (P : UnifiedProb), ValidatedProb ps pb P →
        ∃ sVec : RVec P.p,
          rangeSum g0.toNat j.toNat (fun c => ratSq (sVec c)) ≤ f64ValRat sqHi ∧
          ∀ c : Fin P.p, g0.toNat ≤ c.val → c.val < j.toNat →
            let v := P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c
            0 ≤ sVec c ∧ v - P.lamPos c ≤ sVec c ∧ -v - P.lamNeg c ≤ sVec c)
    (hNormHi : f64IsFinite normHi = true →
      f64IsFinite sqHi = true ∧ 0 ≤ f64ValRat sqHi ∧ 0 ≤ f64ValRat normHi ∧
      f64ValRat sqHi ≤ ratSq (f64ValRat normHi))
    (hmeL : DsOutMetaEq outL out0) (hregL : outL.partial_reg_hi = out0.partial_reg_hi)
    (hs4L : abL.s4Ws.length = 4) (ha2L : abL.a2Ws.length = 4)
    (hv1L : abL.vloWs.length = ab0.vloWs.length) (hv2L : abL.vhiWs.length = ab0.vhiWs.length)
    (hcnL : abL.cnWs.length = ab0.cnWs.length) (hscrEq : abL.scrBs = ab0.scrBs)
    (hmLU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆
        array64 thetaPtr thetaWs ⋆
        array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi, outL.tmp_lo, outL.tmp_hi,
          outL.inv_1mc_hi, outL.ct_hi, outL.eta_n, outL.partial_conj_hi, outL.partial_reg_hi,
          outL.pS4, outL.pA2_4, outL.pCacheVlo, outL.pCacheVhi, outL.pCacheCn, outL.pScreenOut,
          outL.screenBase, outL.certified, outL.screenedCount, outL.errCode] ⋆
        DsAuxMem out0 abL ⋆ R) mL)
    (hQ : ∀ (ok : Bool) (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      DsOutMetaEq out' out0 → out'.partial_reg_hi = out0.partial_reg_hi →
      ab'.s4Ws.length = 4 → ab'.a2Ws.length = 4 →
      ab'.vloWs.length = ab0.vloWs.length → ab'.vhiWs.length = ab0.vhiWs.length →
      ab'.cnWs.length = ab0.cnWs.length → ab'.scrBs = ab0.scrBs →
      (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' →
      (ok = true →
        out'.partial_conj_hi = 0#64 ∧
        (∀ c : Nat, g0.toNat ≤ c → c < g1.toNat → ValidatedColX pb ps.n.toNat c) ∧
        ∀ (P : UnifiedProb), ValidatedProb ps pb P →
          ∀ (g : Fin P.effNg), P.g0 g = g0.toNat → P.g1 g = g1.toNat →
            P.gKind g = .groupSgl → P.gWeight g = f64ValRat gw →
            P.BlockConjBound g (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64))) 0) →
      Q (ok, ()) m') :
    wp Γ Q X (dsSglPureFallbackSub probPtr g0 g1 gw thetaPtr outPtr ps.n sqHi j normHi) mL := by
  unfold dsSglPureFallbackSub
  have hnM : ps.n.toNat ≤ bwenMaxDim := hMeta.2.1
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hn58 : ps.n.toNat < 2 ^ 58 := by unfold bwenMaxDim at hnM; omega
  have hp58 : ps.p.toNat < 2 ^ 58 := by unfold bwenMaxDim at hpM; omega
  have hthL : thetaWs.length = ps.n.toNat := hCtx.1
  have hlpL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hFail : ∀ (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      DsOutMetaEq out' out0 → out'.partial_reg_hi = out0.partial_reg_hi →
      ab'.s4Ws.length = 4 → ab'.a2Ws.length = 4 →
      ab'.vloWs.length = ab0.vloWs.length → ab'.vhiWs.length = ab0.vhiWs.length →
      ab'.cnWs.length = ab0.cnWs.length → ab'.scrBs = ab0.scrBs →
      (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' →
      Q (false, ()) m' := fun out' ab' m' hme hr h1 h2 h3 h4 h5 h6 hm' =>
    hQ false out' ab' m' hme hr h1 h2 h3 h4 h5 h6 hm' (fun h => nomatch h)
  sym =>
    fsteps_nogrp
    fstep
    ftactic =>
      have hmL : (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
          BwenDsOutMem outPtr outL ⋆ DsAuxMem out0 abL ⋆ R) mL := by
        unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem BwenDsOutStruct.toWords
        exact sep_cast hmLU (by ac_rfl)
      clear hmLU
      have hAllX : ∀ c : Nat, g0.toNat ≤ c → c < g1.toNat → ValidatedColX pb ps.n.toNat c :=
        fun c hc1 hc2 => hXdone c hc1 (by omega)
      have hJretTrue : ∀ (sqF jF normF : BitVec 64)
          (outF : BwenDsOutStruct) (abF : DsAuxBufs) (mF : Mem 64),
          DsOutMetaEq outF out0 → outF.partial_reg_hi = out0.partial_reg_hi →
          abF.s4Ws.length = 4 → abF.a2Ws.length = 4 →
          abF.vloWs.length = ab0.vloWs.length → abF.vhiWs.length = ab0.vhiWs.length →
          abF.cnWs.length = ab0.cnWs.length → abF.scrBs = ab0.scrBs →
          (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
            BwenDsOutMem outPtr outF ⋆ DsAuxMem out0 abF ⋆ R) mF →
          (∀ (P : UnifiedProb), ValidatedProb ps pb P →
            ∀ (g : Fin P.effNg), P.g0 g = g0.toNat → P.g1 g = g1.toNat →
              P.gKind g = .groupSgl → P.gWeight g = f64ValRat gw →
              P.BlockConjBound g (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64))) 0) →
          J (sqF, jF, normF, ()) mF := by
        intro sqF jF normF outF abF mF hmeF hregF hs4F ha2F hv1F hv2F hcnF hscrF hmF hBlk
        apply hJ (sqF, jF, normF, ()) mF
        have hmFU : (array64 outPtr [outF.D_lo, outF.P_hi, outF.gap_hi, outF.rad_hi,
            outF.tmp_lo, outF.tmp_hi, outF.inv_1mc_hi, outF.ct_hi, outF.eta_n,
            outF.partial_conj_hi, outF.partial_reg_hi, outF.pS4, outF.pA2_4,
            outF.pCacheVlo, outF.pCacheVhi, outF.pCacheCn, outF.pScreenOut,
            outF.screenBase, outF.certified, outF.screenedCount, outF.errCode] ⋆
            (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ DsAuxMem out0 abF ⋆ R)) mF := by
          unfold BwenDsOutMem BwenDsOutStruct.toWords at hmF; exact sep_cast hmF (by ac_rfl)
        clear hmF
        sym =>
          fsteps_nogrp
          tactic =>
            let outOk : BwenDsOutStruct := { outF with partial_conj_hi := 0#64 }
            refine hQ true outOk abF _ hmeF hregF hs4F ha2F hv1F hv2F hcnF hscrF ?_
              fun _ => ⟨rfl, hAllX, hBlk⟩
            rw [dsAuxMem_eq_of_meta (out1 := outOk) abF hmeF]
            dsimp only [BwenDsOutMem, BwenDsOutStruct.toWords, outOk]; framecalc
      clear hJ
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_group (ts := []) (fun _ m' => m' = mL)
            (fun _ _ m' hm' => by
              subst m'
              refine wp_loop_inv (ts := [f64, i64])
                (fun (sqFb, jf, ()) m2 =>
                  g0.toNat ≤ jf.toNat ∧ jf.toNat ≤ g1.toNat ∧
                  (f64IsFinite sqFb = true →
                    ∀ (P : UnifiedProb), ValidatedProb ps pb P →
                      ∃ sVec : RVec P.p,
                        rangeSum g0.toNat jf.toNat (fun c => ratSq (sVec c)) ≤ f64ValRat sqFb ∧
                        ∀ c : Fin P.p, g0.toNat ≤ c.val → c.val < jf.toNat →
                          let v := P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c
                          0 ≤ sVec c ∧ v - P.lamPos c ≤ sVec c ∧ -v - P.lamNeg c ≤ sVec c) ∧
                  ∃ (out2 : BwenDsOutStruct) (ab2 : DsAuxBufs),
                    DsOutMetaEq out2 out0 ∧ out2.partial_reg_hi = out0.partial_reg_hi ∧
                    ab2.s4Ws.length = 4 ∧ ab2.a2Ws.length = 4 ∧
                    ab2.vloWs.length = ab0.vloWs.length ∧ ab2.vhiWs.length = ab0.vhiWs.length ∧
                    ab2.cnWs.length = ab0.cnWs.length ∧ ab2.scrBs = ab0.scrBs ∧
                    (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                      BwenDsOutMem outPtr out2 ⋆ DsAuxMem out0 ab2 ⋆ R) m2)
                (fun (_, jf, ()) _ => g1.toNat - jf.toNat)
                (fun Jf hJf => by
                  sym => fsteps_nogrp; tactic =>
                    have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
                    exact ⟨Nat.le_refl _, by omega,
                      fun _ P _ => ⟨fun _ => 0, by rw [rangeSum_empty, hz0]; decide,
                        fun _ h1 h2 => by omega⟩,
                      outL, abL, hmeL, hregL, hs4L, ha2L, hv1L, hv2L, hcnL, hscrEq, hmL⟩)
                (fun Jf (sqFb, jf, ()) m2 hinvF ihF => ?_)
              clear hmL
              rcases hinvF with ⟨hjfLo, hjfHi, hSqFb, out2, ab2, hme2, hreg2,
                hs4L2, ha2L2, hv1L2, hv2L2, hcnL2, hscrEq2, hm2⟩
              have hm2P : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                    ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi,
                    ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
                  (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
                   array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
                   array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
                   (if ps.nGroups = 0#64 then emp
                    else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                         array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                         array64 ps.pGroupW pb.gWws) ⋆
                   array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out2 ⋆
                   DsAuxMem out0 ab2 ⋆ R)) m2 := by
                unfold ProbMem BwenProbMem BwenProbStruct.toWords at hm2
                exact sep_cast hm2 (by ac_rfl)
              generalize (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
                array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
                array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
                (if ps.nGroups = 0#64 then emp
                 else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                      array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                      array64 ps.pGroupW pb.gWws) ⋆
                array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out2 ⋆
                DsAuxMem out0 ab2 ⋆ R) = Rprob2 at hm2P
              sym =>
                fsteps_nogrp
                · ftactic =>
                    clear hm2P Rprob2
                    have hjfLt : jf.toNat < g1.toNat := by assumption
                    have hmDot : (cell64 (outPtr + 32#64) out2.tmp_lo ⋆
                        cell64 (outPtr + 40#64) out2.tmp_hi ⋆
                        (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                         array64 outPtr [out2.D_lo, out2.P_hi, out2.gap_hi, out2.rad_hi] ⋆
                         array64 (outPtr + 48#64)
                           [out2.inv_1mc_hi, out2.ct_hi, out2.eta_n, out2.partial_conj_hi,
                            out2.partial_reg_hi, out2.pS4, out2.pA2_4, out2.pCacheVlo,
                            out2.pCacheVhi, out2.pCacheCn, out2.pScreenOut, out2.screenBase,
                            out2.certified, out2.screenedCount, out2.errCode] ⋆
                         DsAuxMem out0 ab2 ⋆ R)) m2 := by
                      rw [bwenDsOutMem_split_tmp] at hm2; exact sep_cast hm2 (by ac_rfl)
                    clear hm2
                    have hcolL : ((pb.xWs.drop (jf.toNat * ps.n.toNat)).take ps.n.toNat).length =
                      ps.n.toNat := by
                      have hxL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.1
                      have h1 : (jf.toNat + 1) * ps.n.toNat ≤ ps.p.toNat * ps.n.toNat :=
                        Nat.mul_le_mul_right ps.n.toNat (by omega)
                      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ps.p.toNat] at h1
                      simp [List.length_take, List.length_drop]; omega
                    refine head_wp_call
                      (vs := (ps.pX + jf * ps.n * 8#64, thetaPtr, ps.n, outPtr + 32#64, outPtr +
                        40#64, ())) rfl
                      (hDot (ps.pX + jf * ps.n * 8#64, thetaPtr, ps.n, outPtr + 32#64, outPtr +
                        40#64, ()) m2 _ X
                        ⟨(pb.xWs.drop (jf.toNat * ps.n.toNat)).take ps.n.toNat,
                         thetaWs, out2.tmp_lo, out2.tmp_hi, _, hmDot,
                         fun mR hmR =>
                           ⟨probMem_col1_slice_meta (R := array64 thetaPtr thetaWs ⋆
                              array64 outPtr [out2.D_lo, out2.P_hi, out2.gap_hi, out2.rad_hi] ⋆
                              array64 (outPtr + 48#64)
                                [out2.inv_1mc_hi, out2.ct_hi, out2.eta_n, out2.partial_conj_hi,
                                 out2.partial_reg_hi, out2.pS4, out2.pA2_4, out2.pCacheVlo,
                                 out2.pCacheVhi, out2.pCacheCn, out2.pScreenOut, out2.screenBase,
                                 out2.certified, out2.screenedCount, out2.errCode] ⋆
                              DsAuxMem out0 ab2 ⋆ R)
                              (sep_cast hmR (by ac_rfl)) hMeta (by omega),
                            ⟨ProbMem probPtr ps pb ⋆
                              array64 outPtr [out2.D_lo, out2.P_hi, out2.gap_hi, out2.rad_hi] ⋆
                              array64 (outPtr + 48#64)
                                [out2.inv_1mc_hi, out2.ct_hi, out2.eta_n, out2.partial_conj_hi,
                                 out2.partial_reg_hi, out2.pS4, out2.pA2_4, out2.pCacheVlo,
                                 out2.pCacheVhi, out2.pCacheCn, out2.pScreenOut, out2.screenBase,
                                 out2.certified, out2.screenedCount, out2.errCode] ⋆
                              DsAuxMem out0 ab2 ⋆ R,
                             sep_cast hmR (by ac_rfl)⟩⟩,
                         hcolL, hthL, hn58, fun okD lo' hi' m3 hm3 hokD => ?_⟩)
                    clear hmDot
                    let out3 : BwenDsOutStruct := { out2 with tmp_lo := lo', tmp_hi := hi' }
                    have hm3Full : (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                        BwenDsOutMem outPtr out3 ⋆ DsAuxMem out0 ab2 ⋆ R) m3 := by
                      rw [bwenDsOutMem_split_tmp]; dsimp only [out3] at hm3 ⊢
                      exact sep_cast hm3 (by ac_rfl)
                    clear hm3
                    cases okD
                    · have hm3U : (array64 outPtr [out3.D_lo, out3.P_hi, out3.gap_hi, out3.rad_hi,
                          out3.tmp_lo, out3.tmp_hi, out3.inv_1mc_hi, out3.ct_hi, out3.eta_n,
                          out3.partial_conj_hi, out3.partial_reg_hi, out3.pS4, out3.pA2_4,
                          out3.pCacheVlo, out3.pCacheVhi, out3.pCacheCn, out3.pScreenOut,
                          out3.screenBase, out3.certified, out3.screenedCount, out3.errCode] ⋆
                          (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ DsAuxMem out0 ab2 ⋆
                            R)) m3 := by
                        unfold BwenDsOutMem BwenDsOutStruct.toWords at hm3Full
                        exact sep_cast hm3Full (by ac_rfl)
                      clear hm3Full
                      sym =>
                        fsteps_nogrp; tactic =>
                          let outE : BwenDsOutStruct := { out3 with errCode := bwenErrDualNonfin }
                          refine hFail outE ab2 _ hme2 hreg2 hs4L2 ha2L2 hv1L2 hv2L2 hcnL2 hscrEq2
                            ?_
                          rw [dsAuxMem_eq_of_meta (out1 := outE) ab2 hme2]
                          dsimp only [BwenDsOutMem, BwenDsOutStruct.toWords, outE,
                            bwenErrDualNonfin]
                          framecalc
                    obtain ⟨_, _, _, hloLe, hhiGe⟩ := hokD rfl
                    have hjf1 : (jf + 1#64).toNat = jf.toNat + 1 := bv64_add1_toNat jf (by omega)
                    -- Optional cache write (`if out->cache_vlo != NULL`)
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join_group (ts := [])
                          (fun _ mC => ∃ ab3 : DsAuxBufs,
                            ab3.s4Ws.length = 4 ∧ ab3.a2Ws.length = 4 ∧
                            ab3.vloWs.length = ab0.vloWs.length ∧
                              ab3.vhiWs.length = ab0.vhiWs.length ∧
                            ab3.cnWs.length = ab0.cnWs.length ∧ ab3.scrBs = ab0.scrBs ∧
                            (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                              BwenDsOutMem outPtr out3 ⋆ DsAuxMem out0 ab3 ⋆ R) mC)
                          (fun _ _ mC ⟨ab3, hs43, ha23, hv13, hv23, hcn3, hscr3, hmC⟩ => by
                            fsplit_wp (ds_sgl_pure_fb_soft_wp (out3 := out3) (ab3 :=
                              ab3) hAddHi hSubHi hMulHi hMeta hg1p hjfLo hjfLt
                              hloLe hhiGe hSqFb hme2 hreg2 hs43 ha23 hv13 hv23 hcn3 hscr3 hmC hFail
                              fun sqNext hSqN =>
                                ihF (sqNext, jf + 1#64, ()) mC (by dsimp only; rw [hjf1]; omega)
                                ⟨by rw [hjf1]; omega, by rw [hjf1]; omega,
                                 by rw [hjf1]; exact hSqN,
                                 out3, ab3, hme2, hreg2, hs43, ha23, hv13, hv23, hcn3, hscr3, hmC⟩))
                          (fun Jc hJc => by
                            by_cases hc0 : out0.pCacheVlo = 0#64
                            · have hc0' : out3.pCacheVlo = 0#64 := hme2.2.2.2.2.2.1.trans hc0
                              have hm3C : (array64 outPtr [out3.D_lo, out3.P_hi, out3.gap_hi,
                                out3.rad_hi,
                                  out3.tmp_lo, out3.tmp_hi, out3.inv_1mc_hi, out3.ct_hi, out3.eta_n,
                                  out3.partial_conj_hi, out3.partial_reg_hi, out3.pS4, out3.pA2_4,
                                  out3.pCacheVlo, out3.pCacheVhi, out3.pCacheCn, out3.pScreenOut,
                                  out3.screenBase, out3.certified, out3.screenedCount,
                                    out3.errCode] ⋆
                                  ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                                    DsAuxMem out0 ab2 ⋆ R) m3 := by
                                unfold BwenDsOutMem BwenDsOutStruct.toWords at hm3Full
                                exact sep_cast hm3Full (by ac_rfl)
                              clear hm3Full
                              sym =>
                                fsteps_nogrp
                                tactic =>
                                  refine ⟨ab2, hs4L2, ha2L2, hv1L2, hv2L2, hcnL2, hscrEq2, ?_⟩
                                  unfold BwenDsOutMem BwenDsOutStruct.toWords
                                  exact sep_cast hm3C (by ac_rfl)
                            · have hcNe : out3.pCacheVlo ≠ 0#64 := fun h =>
                                hc0 (hme2.2.2.2.2.2.1.symm.trans h)
                              obtain ⟨hvL, hvH, hcn'⟩ := hCacheL hc0
                              have hm3C : (array64 outPtr [out3.D_lo, out3.P_hi, out3.gap_hi,
                                out3.rad_hi,
                                  out3.tmp_lo, out3.tmp_hi, out3.inv_1mc_hi, out3.ct_hi, out3.eta_n,
                                  out3.partial_conj_hi, out3.partial_reg_hi, out3.pS4, out3.pA2_4,
                                  out3.pCacheVlo, out3.pCacheVhi, out3.pCacheCn, out3.pScreenOut,
                                  out3.screenBase, out3.certified, out3.screenedCount,
                                    out3.errCode] ⋆
                                  ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                                  array64 out0.pS4 ab2.s4Ws ⋆ array64 out0.pA2_4 ab2.a2Ws ⋆
                                  array64 out3.pCacheVlo ab2.vloWs ⋆
                                    array64 out3.pCacheVhi ab2.vhiWs ⋆
                                  array64 out3.pCacheCn ab2.cnWs ⋆
                                  (if out0.pScreenOut =
                                    0#64 then emp else array (t := i8) out0.pScreenOut ab2.scrBs) ⋆
                                      R) m3 := by
                                unfold DsAuxMem BwenDsOutMem BwenDsOutStruct.toWords at hm3Full
                                simp only [hc0, ↓reduceIte] at hm3Full
                                rw [← hme2.2.2.2.2.2.1, ← hme2.2.2.2.2.2.2.1,
                                  ← hme2.2.2.2.2.2.2.2.1] at hm3Full
                                dsimp only [out3] at hm3Full ⊢
                                exact sep_cast hm3Full (by ac_rfl)
                              clear hm3Full
                              sym =>
                                fsteps_nogrp
                                tactic =>
                                  let ab3 : DsAuxBufs :=
                                    { ab2 with vloWs := ab2.vloWs.set jf.toNat out3.tmp_lo
                                               vhiWs := ab2.vhiWs.set jf.toNat out3.tmp_hi }
                                  refine ⟨ab3, hs4L2, ha2L2, by simp [ab3, hv1L2],
                                    by simp [ab3, hv2L2], hcnL2, hscrEq2, ?_⟩
                                  dsimp only [DsAuxMem, BwenDsOutMem, BwenDsOutStruct.toWords, ab3,
                                    out3]
                                  simp only [hc0, ↓reduceIte]
                                  rw [← hme2.2.2.2.2.2.1, ← hme2.2.2.2.2.2.2.1,
                                    ← hme2.2.2.2.2.2.2.2.1]; framecalc)
                · -- Exit fallback loop: check `f64_sqrt_hi(sq_hi) <= gw`
                  fcall hSqrtHi; rename_i normFb hNormFb
                  ftactic =>
                    have hm2U : (array64 outPtr [out2.D_lo, out2.P_hi, out2.gap_hi, out2.rad_hi,
                        out2.tmp_lo, out2.tmp_hi, out2.inv_1mc_hi, out2.ct_hi, out2.eta_n,
                        out2.partial_conj_hi, out2.partial_reg_hi, out2.pS4, out2.pA2_4,
                        out2.pCacheVlo, out2.pCacheVhi, out2.pCacheCn, out2.pScreenOut,
                        out2.screenBase, out2.certified, out2.screenedCount, out2.errCode] ⋆
                        (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ DsAuxMem out0 ab2 ⋆
                          R)) m2 := by
                      unfold BwenDsOutMem BwenDsOutStruct.toWords at hm2
                      exact sep_cast hm2 (by ac_rfl)
                    clear hm2P
                    sym =>
                      fsteps
                      all_goals ftactic =>
                        first
                        | (guard_target = Q (false, ()) _;
                           clear hm2;
                           let outE : BwenDsOutStruct := { out2 with errCode := bwenErrDualInfeas };
                           refine hFail outE ab2 _ hme2 hreg2 hs4L2 ha2L2 hv1L2 hv2L2 hcnL2 hscrEq2
                             ?_;
                           rw [dsAuxMem_eq_of_meta (out1 := outE) ab2 hme2];
                           dsimp only [BwenDsOutMem, BwenDsOutStruct.toWords, outE,
                             bwenErrDualInfeas];
                           framecalc)
                        | (have hjfEq : jf.toNat = g1.toNat := by omega;
                           have hnormF : f64IsFinite normFb = true :=
                             (f64IsFinite_iff_expMask normFb).mpr (by assumption);
                           have hnormLe : f64ValRat normFb ≤ f64ValRat gw :=
                             (fcmpLeaf_eq_rat_le hnormF hgwF).mp (by assumption);
                           obtain ⟨hsqF, _, hnormNN, hnormSq⟩ := hNormFb hnormF;
                           refine hJretTrue sqFb jf normFb out2 ab2 m2 hme2 hreg2 hs4L2 ha2L2 hv1L2
                             hv2L2 hcnL2 hscrEq2 hm2
                             fun P hVal gF hg0E hg1E hkdE hgwE => ?_;
                           obtain ⟨sVec, hsumS, hbdS⟩ := hSqFb hsqF P hVal;
                           rw [hjfEq, ← hg0E, ← hg1E] at hsumS hbdS;
                           exact groupSgl_pure_blockConj_ds P gF _ hkdE
                             (fun c h1 h2 => (hbdS c h1 h2).1) (fun c h1 h2 => (hbdS c h1 h2).2)
                             hsumS hnormNN hnormSq (hgwE ▸ hnormLe)))
            (fun Jfb hJfb => by
              sym =>
                fsteps_nogrp
                all_goals ftactic =>
                  first
                  | (guard_target = mL = mL; rfl)
                  | (guard_target = J _ mL;
                     have hnormF : f64IsFinite normHi = true :=
                       (f64IsFinite_iff_expMask normHi).mpr (by assumption);
                     have hnormLe : f64ValRat normHi ≤ f64ValRat gw :=
                       (fcmpLeaf_eq_rat_le hnormF hgwF).mp (by assumption);
                     obtain ⟨hsqF, _, hnormNN, hnormSq⟩ := hNormHi hnormF;
                     refine hJretTrue sqHi j normHi outL abL mL hmeL hregL hs4L ha2L hv1L hv2L hcnL
                       hscrEq hmL
                       fun P hVal gF hg0E hg1E hkdE hgwE => ?_;
                     obtain ⟨sVec, hsumS, hbdS⟩ := hSqInv hsqF P hVal;
                     rw [hjEq, ← hg0E, ← hg1E] at hsumS hbdS;
                     exact groupSgl_pure_blockConj_ds P gF _ hkdE
                       (fun c h1 h2 => (hbdS c h1 h2).1) (fun c h1 h2 => (hbdS c h1 h2).2)
                       hsumS hnormNN hnormSq (hgwE ▸ hnormLe)))


private c0_subexpr! dsSglPureKLoopSub from bwen_ds_sgl_pure_eval_body at
  [to_group, body 0, to_jnz, jnzT, to_group, body 0, to_group, body 0]

private theorem ds_sgl_pure_kloop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {J1 : Cont [f64, i64]}
    {probPtr g0 g1 thetaPtr outPtr sqHi j cnt : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {thetaWs s4N a2N : List (BitVec 64)}
    {out0 outL : BwenDsOutStruct} {ab0 abL : DsAuxBufs} {R : Mem 64 → Prop} {mD : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hEncCache : Γ.Has "bwen_ds_enclose_cache" bwenDsEncloseCacheSpec)
    (hMeta : ValidatedMeta ps pb) (hCtx : DualCtxSound ps.n.toNat thetaWs out0)
    (_hg01 : g0.toNat ≤ g1.toNat) (hg1p : g1.toNat ≤ ps.p.toNat)
    (hCacheL : out0.pCacheVlo ≠ 0#64 →
      ab0.vloWs.length = ps.p.toNat ∧ ab0.vhiWs.length = ps.p.toNat ∧ ab0.cnWs.length = ps.p.toNat)
    (hjLo : g0.toNat ≤ j.toNat) (hcntCases : cnt = 4#64 ∨ cnt = 1#64)
    (hcntBound : j.toNat + cnt.toNat ≤ g1.toNat)
    (hs4NL : s4N.length = 4) (ha2NL : a2N.length = 4)
    (hDotOk : ∀ t : Nat, t < cnt.toNat →
      DsColDotNormOk pb ps.n.toNat thetaWs (j.toNat + t) (s4N.getD t 0#64) (a2N.getD t 0#64))
    (hSqInv : f64IsFinite sqHi = true →
      ∀ (P : UnifiedProb), ValidatedProb ps pb P →
        ∃ sVec : RVec P.p,
          rangeSum g0.toNat j.toNat (fun c => ratSq (sVec c)) ≤ f64ValRat sqHi ∧
          ∀ c : Fin P.p, g0.toNat ≤ c.val → c.val < j.toNat →
            let v := P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c
            0 ≤ sVec c ∧ v - P.lamPos c ≤ sVec c ∧ -v - P.lamNeg c ≤ sVec c)
    (hmeL : DsOutMetaEq outL out0) (hregL : outL.partial_reg_hi = out0.partial_reg_hi)
    (hv1L : abL.vloWs.length = ab0.vloWs.length) (hv2L : abL.vhiWs.length = ab0.vhiWs.length)
    (hcnL : abL.cnWs.length = ab0.cnWs.length) (hscrEq : abL.scrBs = ab0.scrBs)
    (hmD : (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr outL ⋆
      DsAuxMem out0 { abL with s4Ws := s4N, a2Ws := a2N } ⋆ R) mD)
    (hFail : ∀ (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      DsOutMetaEq out' out0 → out'.partial_reg_hi = out0.partial_reg_hi →
      ab'.s4Ws.length = 4 → ab'.a2Ws.length = 4 →
      ab'.vloWs.length = ab0.vloWs.length → ab'.vhiWs.length = ab0.vhiWs.length →
      ab'.cnWs.length = ab0.cnWs.length → ab'.scrBs = ab0.scrBs →
      (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' →
      Q (false, ()) m')
    (hDone : ∀ (sqK : BitVec 64) (out2 : BwenDsOutStruct) (ab2 : DsAuxBufs) (m2 : Mem 64),
      DsOutMetaEq out2 out0 → out2.partial_reg_hi = out0.partial_reg_hi →
      ab2.s4Ws.length = 4 → ab2.a2Ws.length = 4 →
      ab2.vloWs.length = ab0.vloWs.length → ab2.vhiWs.length = ab0.vhiWs.length →
      ab2.cnWs.length = ab0.cnWs.length → ab2.scrBs = ab0.scrBs →
      (f64IsFinite sqK = true →
        ∀ (P : UnifiedProb), ValidatedProb ps pb P →
          ∃ sVec : RVec P.p,
            rangeSum g0.toNat (j.toNat + cnt.toNat) (fun c => ratSq (sVec c)) ≤ f64ValRat sqK ∧
            ∀ c : Fin P.p, g0.toNat ≤ c.val → c.val < j.toNat + cnt.toNat →
              let v := P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c
              0 ≤ sVec c ∧ v - P.lamPos c ≤ sVec c ∧ -v - P.lamNeg c ≤ sVec c) →
      (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out2 ⋆ DsAuxMem out0 ab2 ⋆ R) m2 →
      J1 (sqK, j + cnt, ()) m2) :
    wp Γ Q X (dsSglPureKLoopSub probPtr outPtr out0.pS4 out0.pA2_4 (J1, ()) sqHi j cnt) mD := by
  unfold dsSglPureKLoopSub
  have hnM : ps.n.toNat ≤ bwenMaxDim := hMeta.2.1
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hn58 : ps.n.toNat < 2 ^ 58 := by unfold bwenMaxDim at hnM; omega
  have hp58 : ps.p.toNat < 2 ^ 58 := by unfold bwenMaxDim at hpM; omega
  have hlpL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let abD : DsAuxBufs := { abL with s4Ws := s4N, a2Ws := a2N }
  refine wp_loop_inv (ts := [f64, i64])
    (fun (sqK, k, ()) m2 =>
      k.toNat ≤ cnt.toNat ∧
      (f64IsFinite sqK = true →
        ∀ (P : UnifiedProb), ValidatedProb ps pb P →
          ∃ sVec : RVec P.p,
            rangeSum g0.toNat (j.toNat + k.toNat) (fun c => ratSq (sVec c)) ≤ f64ValRat sqK ∧
            ∀ c : Fin P.p, g0.toNat ≤ c.val → c.val < j.toNat + k.toNat →
              let v := P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c
              0 ≤ sVec c ∧ v - P.lamPos c ≤ sVec c ∧ -v - P.lamNeg c ≤ sVec c) ∧
      ∃ (out2 : BwenDsOutStruct) (ab2 : DsAuxBufs),
        DsOutMetaEq out2 out0 ∧ out2.partial_reg_hi = out0.partial_reg_hi ∧
        ab2.s4Ws = s4N ∧ ab2.a2Ws = a2N ∧
        ab2.vloWs.length = ab0.vloWs.length ∧ ab2.vhiWs.length = ab0.vhiWs.length ∧
        ab2.cnWs.length = ab0.cnWs.length ∧ ab2.scrBs = ab0.scrBs ∧
        (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
          BwenDsOutMem outPtr out2 ⋆ DsAuxMem out0 ab2 ⋆ R) m2)
    (fun (_, k, ()) _ => cnt.toNat - k.toNat)
    (fun Jk hJk => by
      sym => fsteps_nogrp; tactic =>
        have h0 : ((0 : BitVec 64)).toNat = 0 := rfl
        exact ⟨by rw [h0]; exact Nat.zero_le _,
          fun h => by rw [h0, Nat.add_zero]; exact hSqInv h,
          outL, abD, hmeL, hregL, rfl, rfl, hv1L, hv2L, hcnL, hscrEq, hmD⟩)
    (fun Jk (sqK, k, ()) m2 hinvK ihK => ?_)
  rcases hinvK with ⟨hkLe, hSqK, out2, ab2, hme2, hreg2,
    hs4Eq, ha2Eq, hv1L2, hv2L2, hcnL2, hscrEq2, hm2⟩
  have hm2S : (array64 out0.pS4 s4N ⋆ array64 out0.pA2_4 a2N ⋆
      (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
       BwenDsOutMem outPtr out2 ⋆
       (if out0.pCacheVlo = 0#64 then emp
        else array64 out0.pCacheVlo ab2.vloWs ⋆
             array64 out0.pCacheVhi ab2.vhiWs ⋆
             array64 out0.pCacheCn ab2.cnWs) ⋆
       (if out0.pScreenOut = 0#64 then emp
        else array (t := i8) out0.pScreenOut ab2.scrBs) ⋆ R)) m2 := by
    unfold DsAuxMem at hm2; rw [hs4Eq, ha2Eq] at hm2; exact sep_cast hm2 (by ac_rfl)
  clear hm2
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hm2 : (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
            BwenDsOutMem outPtr out2 ⋆ DsAuxMem out0 ab2 ⋆ R) m2 := by
          unfold DsAuxMem; rw [hs4Eq, ha2Eq]; exact sep_cast hm2S (by ac_rfl)
        clear hm2S
        have hkLt : k.toNat < cnt.toNat := by assumption
        have hcntLe4 : cnt.toNat ≤ 4 := by rcases hcntCases with rfl | rfl <;> decide
        have hjk : (j + k).toNat = j.toNat + k.toNat := bv64_add_toNat j k (by omega)
        have hdn := hDotOk k.toNat hkLt
        have hgs4 : s4N[k.toNat]'(by omega) = s4N.getD k.toNat 0#64 :=
          getElem_eq_getD _ 0#64 (by omega) rfl
        have hga2 : a2N[k.toNat]'(by omega) = a2N.getD k.toNat 0#64 :=
          getElem_eq_getD _ 0#64 (by omega) rfl
        have hmEnc : (BwenDsOutMem outPtr out2 ⋆
            (if out2.pCacheVlo = 0#64 then emp
             else array64 out2.pCacheVlo ab2.vloWs ⋆
                  array64 out2.pCacheVhi ab2.vhiWs ⋆
                  array64 out2.pCacheCn ab2.cnWs) ⋆
            (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
             array64 out0.pS4 ab2.s4Ws ⋆ array64 out0.pA2_4 ab2.a2Ws ⋆
             (if out0.pScreenOut = 0#64 then emp
              else array (t := i8) out0.pScreenOut ab2.scrBs) ⋆ R)) m2 := by
          unfold DsAuxMem at hm2
          rw [← hme2.2.2.2.2.2.1, ← hme2.2.2.2.2.2.2.1, ← hme2.2.2.2.2.2.2.2.1] at hm2
          exact sep_cast hm2 (by ac_rfl)
        clear hm2
        refine head_wp_call
          (vs := (s4N[k.toNat]'(by omega), a2N[k.toNat]'(by omega), j + k, outPtr, ())) rfl
          (hEncCache (s4N[k.toNat]'(by omega), a2N[k.toNat]'(by omega), j + k, outPtr, ()) m2 _ X
            ⟨out2, ab2.vloWs, ab2.vhiWs, ab2.cnWs, _, hmEnc,
             fun hne => by have h := hCacheL (fun h0 => hne (hme2.2.2.2.2.2.1.trans h0)); omega,
             fun okE out3 vlo' vhi' cn' m3 hme3 hreg3' hv1' hv2' hcn' hm3 hokE => ?_⟩)
        clear hmEnc
        have hme30 : DsOutMetaEq out3 out0 := dsOutMetaEq_trans hme3 hme2
        have hreg3 : out3.partial_reg_hi = out0.partial_reg_hi := hreg3'.trans hreg2
        let ab3 : DsAuxBufs := { ab2 with vloWs := vlo', vhiWs := vhi', cnWs := cn' }
        have hm3Full : (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
            BwenDsOutMem outPtr out3 ⋆ DsAuxMem out0 ab3 ⋆ R) m3 := by
          unfold DsAuxMem; dsimp only [ab3]
          rw [hme2.2.2.2.2.2.1, hme2.2.2.2.2.2.2.1, hme2.2.2.2.2.2.2.2.1] at hm3
          exact sep_cast hm3 (by ac_rfl)
        clear hm3
        cases okE
        · sym =>
            fsteps_nogrp
            tactic =>
              exact hFail out3 ab3 m3 hme30 hreg3 (by rw [hs4Eq, hs4NL])
                (by rw [ha2Eq, ha2NL]) (hv1'.trans hv1L2) (hv2'.trans hv2L2)
                (hcn'.trans hcnL2) hscrEq2
                (by rw [dsAuxMem_eq_of_meta ab3 hme30]; exact hm3Full)
        obtain ⟨_, _, hEncBd⟩ := hokE rfl
        have hCtx2 : DualCtxSound ps.n.toNat thetaWs out2 := by
          unfold DualCtxSound at hCtx ⊢
          rwa [← hme2.1, ← hme2.2.1, ← hme2.2.2.1] at hCtx
        obtain ⟨errHi, cnHi, _, hcnF, hcnNN, hcaSq, herrLe, hloLe, hhiGe⟩ :=
          hEncBd hCtx2.2.2.2.1 hCtx2.2.2.2.2.2.1
        rw [hgs4] at hloLe hhiGe
        rw [hga2] at hcaSq
        have hEnc := ds_cs_dot_enclose hCtx2 hcnF hcnNN
          hdn.2.2.2.2.1 hdn.2.2.2.2.2 hcaSq herrLe hloLe hhiGe
        have hm3U : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
              ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi,
              ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
            array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
            array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
            array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
            (if ps.nGroups = 0#64 then emp
             else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                  array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                  array64 ps.pGroupW pb.gWws) ⋆
            array64 thetaPtr thetaWs ⋆
            array64 outPtr [out3.D_lo, out3.P_hi, out3.gap_hi, out3.rad_hi,
              out3.tmp_lo, out3.tmp_hi, out3.inv_1mc_hi, out3.ct_hi, out3.eta_n,
              out3.partial_conj_hi, out3.partial_reg_hi, out3.pS4, out3.pA2_4,
              out3.pCacheVlo, out3.pCacheVhi, out3.pCacheCn, out3.pScreenOut,
              out3.screenBase, out3.certified, out3.screenedCount, out3.errCode] ⋆
            DsAuxMem out0 ab3 ⋆ R) m3 := by
          unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem
            BwenDsOutStruct.toWords at hm3Full
          exact sep_cast hm3Full (by ac_rfl)
        clear hm3Full
        have hk1 := bv64_add1_toNat k (by omega)
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_group (ts := [f64])
              (fun (sj, ()) m' => m' = m3 ∧
                (f64IsFinite sj = true →
                  let vLo := out3.tmp_lo
                  let vHi := out3.tmp_hi
                  let lp := pb.lpWs.getD (j.toNat + k.toNat) 0#64
                  let ln := pb.lnWs.getD (j.toNat + k.toNat) 0#64
                  0 ≤ f64ValRat sj ∧
                  ∀ v : Rat, f64ValRat vLo ≤ v → v ≤ f64ValRat vHi →
                    v - f64ValRat lp ≤ f64ValRat sj ∧ -v - f64ValRat ln ≤ f64ValRat sj))
              (fun _ (sj, ()) m' ⟨hm', hsjBd⟩ => by
                subst m'
                sym =>
                  fsteps_nogrp
                  · fcall hMulHi; rename_i sj2 hSj2
                    fsteps_nogrp
                    fcall hAddHi; rename_i sqNext hSqNext
                    fsteps_nogrp
                    · tactic => rw [hk1]; omega
                    · tactic =>
                        have hm3Full : (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                            BwenDsOutMem outPtr out3 ⋆ DsAuxMem out0 ab3 ⋆ R) m3 := by
                          unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem
                            BwenDsOutStruct.toWords
                          exact sep_cast hm3U (by ac_rfl)
                        have hsjF : f64IsFinite sj = true :=
                          (f64IsFinite_iff_expMask sj).mpr (by assumption)
                        refine ⟨by rw [hk1]; omega, fun hSNF P hVal => ?_,
                          out3, ab3, hme30, hreg3, hs4Eq, ha2Eq, hv1'.trans hv1L2,
                          hv2'.trans hv2L2, hcn'.trans hcnL2, hscrEq2, hm3Full⟩
                        obtain ⟨hsqKF, hsj2F, haddLe⟩ := hSqNext hSNF
                        obtain ⟨_, _, hmulLe⟩ := hSj2 hsj2F
                        obtain ⟨sPrev, hsumP, hbdP⟩ := hSqK hsqKF P hVal
                        have hPn := hVal.1; have hPp := hVal.2.1
                        have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                        let sNext : RVec P.p := fun c =>
                          if c.val = j.toNat + k.toNat then f64ValRat sj else sPrev c
                        refine ⟨sNext, ?_, fun c hc1 hc2 => ?_⟩
                        · rw [hk1, ← Nat.add_assoc]
                          have hst := rangeSum_update (p := P.p) (g0 := g0.toNat)
                            (j := j.toNat + k.toNat) (by omega) (by omega)
                            (fun c => ratSq (sPrev c)) (ratSq (f64ValRat sj))
                          have hcongr : rangeSum g0.toNat (j.toNat + k.toNat + 1) (fun c =>
                            ratSq (sNext c)) =
                              rangeSum g0.toNat (j.toNat + k.toNat + 1)
                                (fun c => if c.val = j.toNat +
                                  k.toNat then ratSq (f64ValRat sj) else ratSq (sPrev c)) :=
                            rangeSum_congr fun c _ _ => by dsimp only [sNext]; split <;> rfl
                          have hsqLe : ratSq (f64ValRat sj) ≤ f64ValRat sj2 := by
                            unfold ratSq; exact hmulLe
                          rw [hcongr, hst]; grind
                        · rw [hk1, ← Nat.add_assoc] at hc2
                          dsimp only [sNext]
                          by_cases heq : c.val = j.toNat + k.toNat
                          · simp only [heq, ↓reduceIte]
                            have hCc := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c
                            have hdotEq : dot (fun i : Fin ps.n.toNat =>
                                f64ValRat (pb.xWs.getD ((j.toNat + k.toNat) * ps.n.toNat +
                                  i.val) 0#64))
                                (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)) =
                                P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c := by
                              unfold dot UnifiedProb.xtVec UnifiedProb.col
                              refine finSum_eq_of_dim hPn _ _ fun i hi1 hi2 => ?_
                              dsimp only; rw [hPn, ← heq, (hX ⟨i, hi2⟩ c).2]
                            have hbd2 := (hsjBd hsjF).2 _ (hdotEq ▸ hEnc.1) (hdotEq ▸ hEnc.2)
                            rw [← heq, hCc.2.1, hCc.2.2.2.1] at hbd2
                            exact ⟨(hsjBd hsjF).1, hbd2.1, hbd2.2⟩
                          · simp only [heq, ↓reduceIte]; exact hbdP c hc1 (by omega)
                  · tactic =>
                      let outE : BwenDsOutStruct := { out3 with errCode := bwenErrDualNonfin }
                      refine hFail outE ab3 _ hme30 hreg3 (by rw [hs4Eq, hs4NL])
                        (by rw [ha2Eq, ha2NL]) (hv1'.trans hv1L2) (hv2'.trans hv2L2)
                        (hcn'.trans hcnL2) hscrEq2 ?_
                      rw [dsAuxMem_eq_of_meta (out1 := outE) ab3 hme30]
                      dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords, BwenDsOutMem,
                        BwenDsOutStruct.toWords, outE, bwenErrDualNonfin]; framecalc)
              (fun Jsh hJsh => by
                sym =>
                  fsteps
                  fcall hSubHi; rename_i sp hsp
                  fsteps
                  fcall hSubHi; rename_i sn hsn
                  fsteps
                  all_goals tactic =>
                    refine ⟨rfl, fun hRetF => ?_⟩
                    first
                    | exact absurd (by decide) ((f64IsFinite_iff_expMask _).mp hRetF)
                    | (have hspF : f64IsFinite sp = true :=
                      (f64IsFinite_iff_expMask sp).mpr (by assumption)
                       have hsnF : f64IsFinite sn = true :=
                         (f64IsFinite_iff_expMask sn).mpr (by assumption)
                       have hglp : pb.lpWs[j.toNat + k.toNat]'(by omega) =
                         pb.lpWs.getD (j.toNat + k.toNat) 0#64 :=
                         getElem_eq_getD _ 0#64 (by omega) rfl
                       have hgln : pb.lnWs[j.toNat + k.toNat]'(by omega) =
                         pb.lnWs.getD (j.toNat + k.toNat) 0#64 :=
                         getElem_eq_getD _ 0#64 (by omega) rfl
                       rw [hglp] at hsp; rw [hgln] at hsn
                       refine ⟨(ds_soft_hi_bounds (v := f64ValRat out3.tmp_lo) Rat.le_refl
                         (Rat.le_trans hEnc.1 hEnc.2) hsp hsn hspF hsnF rfl
                           (by simp only [show (0 : BitVec 64) = 0#64 from rfl] at *
                               simp only [*, ↓reduceIte, Bool.false_eq_true])).2.1,
                         fun v hv1 hv2 => (ds_soft_hi_bounds hv1 hv2 hsp hsn hspF hsnF rfl
                           (by simp only [show (0 : BitVec 64) = 0#64 from rfl] at *
                               simp only [*, ↓reduceIte, Bool.false_eq_true])).2.2⟩))
    · -- Exit inner k loop (`k = cnt`): hand off to `hDone`
      tactic =>
        have hm2 : (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
            BwenDsOutMem outPtr out2 ⋆ DsAuxMem out0 ab2 ⋆ R) m2 := by
          unfold DsAuxMem; rw [hs4Eq, ha2Eq]; exact sep_cast hm2S (by ac_rfl)
        have hkEq : k.toNat = cnt.toNat := by omega
        exact hDone sqK out2 ab2 m2 hme2 hreg2 (by rw [hs4Eq, hs4NL])
          (by rw [ha2Eq, ha2NL]) hv1L2 hv2L2 hcnL2 hscrEq2 (hkEq ▸ hSqK) hm2

public theorem bwen_ds_sgl_pure_eval_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hDot4 : Γ.Has "iv_dot4_and_norm_f64" ivDot4AndNormF64Spec)
    (hEncCache : Γ.Has "bwen_ds_enclose_cache" bwenDsEncloseCacheSpec) :
    ∀ xs m Q X, bwenDsSglPureEvalSpec xs m Q X →
      Func.wp Γ bwen_ds_sgl_pure_eval_body xs m Q X := by
  rintro ⟨probPtr, g0, g1, gw, thetaPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, thetaWs, out0, ab0, R, hm, hMeta, hCtx, hg01, hg1p, hColsM, hgwF, hgwNN,
     hs4L0, ha2L0, hCacheL, hQ⟩
  unfold Func.wp bwen_ds_sgl_pure_eval_body
  have hnM : ps.n.toNat ≤ bwenMaxDim := hMeta.2.1
  have hpM : ps.p.toNat ≤ bwenMaxDim := hMeta.2.2.2.1
  have hn58 : ps.n.toNat < 2 ^ 58 := by unfold bwenMaxDim at hnM; omega
  have hp58 : ps.p.toNat < 2 ^ 58 := by unfold bwenMaxDim at hpM; omega
  have hthL : thetaWs.length = ps.n.toNat := hCtx.1
  have hFail : ∀ (out' : BwenDsOutStruct) (ab' : DsAuxBufs) (m' : Mem 64),
      DsOutMetaEq out' out0 → out'.partial_reg_hi = out0.partial_reg_hi →
      ab'.s4Ws.length = 4 → ab'.a2Ws.length = 4 →
      ab'.vloWs.length = ab0.vloWs.length → ab'.vhiWs.length = ab0.vhiWs.length →
      ab'.cnWs.length = ab0.cnWs.length → ab'.scrBs = ab0.scrBs →
      (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
        BwenDsOutMem outPtr out' ⋆ DsAuxMem out' ab' ⋆ R) m' →
      Q (false, ()) m' := fun out' ab' m' hme hreg h1 h2 h3 h4 h5 h6 hm' =>
    hQ false out' ab' m' hme hreg h1 h2 h3 h4 h5 h6 hm' (fun h => nomatch h)
  have hmU0 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      (if ps.nGroups = 0#64 then emp
       else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
            array64 ps.pGroupW pb.gWws) ⋆
      array64 thetaPtr thetaWs ⋆
      array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo, out0.tmp_hi,
        out0.inv_1mc_hi, out0.ct_hi, out0.eta_n, out0.partial_conj_hi, out0.partial_reg_hi,
        out0.pS4, out0.pA2_4, out0.pCacheVlo, out0.pCacheVhi, out0.pCacheCn, out0.pScreenOut,
        out0.screenBase, out0.certified, out0.screenedCount, out0.errCode] ⋆
      DsAuxMem out0 ab0 ⋆ R) mem := by
    unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem BwenDsOutStruct.toWords at hm
    exact sep_cast hm (by ac_rfl)
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      have hmPack0 : (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
          BwenDsOutMem outPtr out0 ⋆ DsAuxMem out0 ab0 ⋆ R) mem := by
        unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem BwenDsOutStruct.toWords
        exact sep_cast hmU0 (by ac_rfl)
      clear hmU0
      -- Loop 1: 4-col AVX2 fast pass accumulating `sq_hi = ∑ s_j^2`
      refine wp_loop_inv (ts := [f64, i64])
        (fun (sqHi, j, ()) mL =>
          g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
          (∀ c : Nat, g0.toNat ≤ c → c < j.toNat → ValidatedColX pb ps.n.toNat c) ∧
          (f64IsFinite sqHi = true →
            ∀ (P : UnifiedProb), ValidatedProb ps pb P →
              ∃ sVec : RVec P.p,
                rangeSum g0.toNat j.toNat (fun c => ratSq (sVec c)) ≤ f64ValRat sqHi ∧
                ∀ c : Fin P.p, g0.toNat ≤ c.val → c.val < j.toNat →
                  let v := P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c
                  0 ≤ sVec c ∧ v - P.lamPos c ≤ sVec c ∧ -v - P.lamNeg c ≤ sVec c) ∧
          ∃ (outL : BwenDsOutStruct) (abL : DsAuxBufs),
            DsOutMetaEq outL out0 ∧ outL.partial_reg_hi = out0.partial_reg_hi ∧
            abL.s4Ws.length = 4 ∧ abL.a2Ws.length = 4 ∧
            abL.vloWs.length = ab0.vloWs.length ∧ abL.vhiWs.length = ab0.vhiWs.length ∧
            abL.cnWs.length = ab0.cnWs.length ∧ abL.scrBs = ab0.scrBs ∧
            (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
              BwenDsOutMem outPtr outL ⋆ DsAuxMem out0 abL ⋆ R) mL)
        (fun (_, j, ()) _ => g1.toNat - j.toNat)
        (fun J1 hJ1 => by
          sym => fsteps_nogrp; tactic =>
            have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
            exact ⟨Nat.le_refl _, by omega, fun _ h1 h2 => by omega,
              fun _ P _ => ⟨fun _ => 0, by rw [rangeSum_empty, hz0]; decide,
                fun _ h1 h2 => by omega⟩,
              out0, ab0, dsOutMetaEq_refl out0, rfl, hs4L0, ha2L0, rfl, rfl, rfl, rfl, hmPack0⟩)
        (fun J1 (sqHi, j, ()) mL hinv1 ih1 => ?_)
      clear hmPack0
      rcases hinv1 with ⟨hjLo, hjHi, hXdone, hSqInv, outL, abL, hmeL, hregL,
        hs4L, ha2L, hv1L, hv2L, hcnL, hscrEq, hmL⟩
      have hmLU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
            ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
          array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
          array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
          array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
          (if ps.nGroups = 0#64 then emp
           else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                array64 ps.pGroupW pb.gWws) ⋆
          array64 thetaPtr thetaWs ⋆
          array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi, outL.tmp_lo, outL.tmp_hi,
            outL.inv_1mc_hi, outL.ct_hi, outL.eta_n, outL.partial_conj_hi, outL.partial_reg_hi,
            outL.pS4, outL.pA2_4, outL.pCacheVlo, outL.pCacheVhi, outL.pCacheCn, outL.pScreenOut,
            outL.screenBase, outL.certified, outL.screenedCount, outL.errCode] ⋆
          DsAuxMem out0 abL ⋆ R) mL := by
        unfold ProbMem BwenProbMem BwenProbStruct.toWords
          BwenDsOutMem BwenDsOutStruct.toWords at hmL
        exact sep_cast hmL (by ac_rfl)
      clear hmL
      sym =>
        fsteps_nogrp
        · -- Body `j < g1`: `cnt = (j + 4 <= g1) ? 4 : 1` -> dot4/dot1 -> inner k loop
          fstep
          ftactic =>
            have hmL : (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                BwenDsOutMem outPtr outL ⋆ DsAuxMem out0 abL ⋆ R) mL := by
              unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenDsOutMem BwenDsOutStruct.toWords
              exact sep_cast hmLU (by ac_rfl)
            have hjLt : j.toNat < g1.toNat := by assumption
            have hJcnt : ∀ cnt : BitVec 64,
                (cnt = 4#64 ∨ cnt = 1#64) ∧ j.toNat + cnt.toNat ≤ g1.toNat → J (cnt, ()) mL := by
              rintro cnt ⟨hcntCases, hcntBound⟩
              apply hJ (cnt, ()) mL
              sym =>
                fsteps_nogrp
                fstep
                ftactic =>
                  have hJafterDot : ∀ (s4N a2N : List (BitVec 64)) (mD : Mem 64),
                      s4N.length = 4 → a2N.length = 4 →
                      (∀ t : Nat, t < cnt.toNat →
                        DsColDotNormOk pb ps.n.toNat thetaWs (j.toNat + t)
                          (s4N.getD t 0#64) (a2N.getD t 0#64)) →
                      (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                        BwenDsOutMem outPtr outL ⋆
                        DsAuxMem out0 { abL with s4Ws := s4N, a2Ws := a2N } ⋆ R) mD →
                      J () mD := by
                    intro s4N a2N mD hs4NL ha2NL hDotOk hmD
                    apply hJ () mD
                    let abD : DsAuxBufs := { abL with s4Ws := s4N, a2Ws := a2N }
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        have hDoneK : ∀ (sqK : BitVec 64) (out2 : BwenDsOutStruct) (ab2 : DsAuxBufs)
                          (m2 : Mem 64),
                            DsOutMetaEq out2 out0 → out2.partial_reg_hi = out0.partial_reg_hi →
                            ab2.s4Ws.length = 4 → ab2.a2Ws.length = 4 →
                            ab2.vloWs.length = ab0.vloWs.length →
                              ab2.vhiWs.length = ab0.vhiWs.length →
                            ab2.cnWs.length = ab0.cnWs.length → ab2.scrBs = ab0.scrBs →
                            (f64IsFinite sqK = true →
                              ∀ (P : UnifiedProb), ValidatedProb ps pb P →
                                ∃ sVec : RVec P.p,
                                  rangeSum g0.toNat (j.toNat + cnt.toNat) (fun c =>
                                    ratSq (sVec c)) ≤ f64ValRat sqK ∧
                                  ∀ c : Fin P.p, g0.toNat ≤ c.val → c.val < j.toNat + cnt.toNat →
                                    let v :=
                                      P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) c
                                    0 ≤ sVec c ∧ v - P.lamPos c ≤ sVec c ∧
                                      -v - P.lamNeg c ≤ sVec c) →
                            (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                              BwenDsOutMem outPtr out2 ⋆ DsAuxMem out0 ab2 ⋆ R) m2 →
                            J1 (sqK, j + cnt, ()) m2 := by
                          intro sqK out2 ab2 m2 hme2 hreg2 hs42 ha22 hv12 hv22 hcn2 hscr2 hSq2 hm2
                          have hjNext : (j + cnt).toNat = j.toNat + cnt.toNat :=
                            bv64_add_toNat j cnt (by omega)
                          have hmeas : g1.toNat - (j + cnt).toNat < g1.toNat - j.toNat := by
                            rw [hjNext]; rcases hcntCases with rfl | rfl <;> simp <;> omega
                          refine ih1 (sqK, j + cnt, ()) m2 hmeas
                            ⟨by rw [hjNext]; omega, by rw [hjNext]; omega, fun c hc1 hc2 => ?_,
                             by rw [hjNext]; exact hSq2,
                             out2, ab2, hme2, hreg2, hs42, ha22, hv12, hv22, hcn2, hscr2, hm2⟩
                          rw [hjNext] at hc2
                          by_cases hlt : c < j.toNat
                          · exact hXdone c hc1 hlt
                          · have ht : c - j.toNat < cnt.toNat := by omega
                            have hdx := hDotOk (c - j.toNat) ht
                            unfold DsColDotNormOk at hdx
                            have hdx1 := hdx.1
                            rwa [show j.toNat + (c - j.toNat) = c by omega] at hdx1
                        fsplit_wp (ds_sgl_pure_kloop_wp hAddHi hSubHi hMulHi hEncCache hMeta hCtx
                          (Nat.le_of_lt hg01) hg1p hCacheL hjLo hcntCases hcntBound hs4NL ha2NL
                            hDotOk hSqInv
                          hmeL hregL hv1L hv2L hcnL hscrEq hmD hFail hDoneK)
                  clear hJ
                  rcases hcntCases with rfl | rfl
                  · have h4n : (4#64).toNat = 4 := rfl
                    rw [h4n] at hcntBound
                    have hmD4 : (array64 out0.pS4 abL.s4Ws ⋆ array64 out0.pA2_4 abL.a2Ws ⋆
                        (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                          BwenDsOutMem outPtr outL ⋆
                         (if out0.pCacheVlo = 0#64 then emp
                          else array64 out0.pCacheVlo abL.vloWs ⋆ array64 out0.pCacheVhi abL.vhiWs ⋆
                               array64 out0.pCacheCn abL.cnWs) ⋆
                         (if out0.pScreenOut = 0#64 then emp
                          else array (t := i8) out0.pScreenOut abL.scrBs) ⋆ R)) mL := by
                      unfold DsAuxMem at hmL; exact sep_cast hmL (by ac_rfl)
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine head_wp_call
                          (vs := (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, out0.pS4, out0.pA2_4,
                            ())) rfl
                          (hDot4 (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, out0.pS4, out0.pA2_4,
                            ()) mL _ X
                            ⟨(pb.xWs.drop (j.toNat * ps.n.toNat)).take (4 * ps.n.toNat),
                             thetaWs, abL.s4Ws, abL.a2Ws, _, hmD4,
                             fun mR hmR =>
                               ⟨probMem_col4_slice (R := array64 thetaPtr thetaWs ⋆
                                 BwenDsOutMem outPtr outL ⋆
                                  (if out0.pCacheVlo = 0#64 then emp
                                   else array64 out0.pCacheVlo abL.vloWs ⋆
                                     array64 out0.pCacheVhi abL.vhiWs ⋆
                                        array64 out0.pCacheCn abL.cnWs) ⋆
                                  (if out0.pScreenOut = 0#64 then emp
                                   else array (t := i8) out0.pScreenOut abL.scrBs) ⋆ R)
                                  (sep_cast hmR (by ac_rfl)) hMeta (by omega),
                                ⟨ProbMem probPtr ps pb ⋆ BwenDsOutMem outPtr outL ⋆
                                  (if out0.pCacheVlo = 0#64 then emp
                                   else array64 out0.pCacheVlo abL.vloWs ⋆
                                     array64 out0.pCacheVhi abL.vhiWs ⋆
                                        array64 out0.pCacheCn abL.cnWs) ⋆
                                  (if out0.pScreenOut = 0#64 then emp
                                   else array (t := i8) out0.pScreenOut abL.scrBs) ⋆ R,
                                 sep_cast hmR (by ac_rfl)⟩⟩,
                             by have hxL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.1
                                have h1 : (j.toNat + 4) * ps.n.toNat ≤ ps.p.toNat * ps.n.toNat :=
                                  Nat.mul_le_mul_right ps.n.toNat (by omega)
                                rw [Nat.add_mul, Nat.mul_comm ps.p.toNat] at h1
                                simp [List.length_take, List.length_drop]; omega,
                             hthL, hs4L, ha2L, hn58, fun ok4 s4' a2' mD hs4' ha2' hmD' hok4 => ?_⟩)
                        have hmDFull : (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                            BwenDsOutMem outPtr outL ⋆
                              DsAuxMem out0 { abL with s4Ws := s4', a2Ws := a2' } ⋆ R) mD := by
                          unfold DsAuxMem; exact sep_cast hmD' (by ac_rfl)
                        cases ok4
                        · have hmDU : (array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi,
                            outL.rad_hi,
                              outL.tmp_lo, outL.tmp_hi, outL.inv_1mc_hi, outL.ct_hi, outL.eta_n,
                              outL.partial_conj_hi, outL.partial_reg_hi, outL.pS4, outL.pA2_4,
                              outL.pCacheVlo, outL.pCacheVhi, outL.pCacheCn, outL.pScreenOut,
                              outL.screenBase, outL.certified, outL.screenedCount, outL.errCode] ⋆
                              (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                               DsAuxMem out0 { abL with s4Ws := s4', a2Ws := a2' } ⋆ R)) mD := by
                            unfold BwenDsOutMem BwenDsOutStruct.toWords at hmDFull
                            exact sep_cast hmDFull (by ac_rfl)
                          clear hmDFull hmD'
                          sym =>
                            fsteps_nogrp; tactic =>
                              let outE : BwenDsOutStruct :=
                                { outL with errCode := bwenErrDualNonfin }
                              refine hFail outE { abL with s4Ws := s4', a2Ws := a2' } _
                                hmeL hregL hs4' ha2' hv1L hv2L hcnL hscrEq ?_
                              rw [dsAuxMem_eq_of_meta (out1 := outE) _ hmeL]
                              dsimp only [BwenDsOutMem, BwenDsOutStruct.toWords, outE,
                                bwenErrDualNonfin]
                              framecalc
                        · sym =>
                            fsteps_nogrp; tactic =>
                              exact hJafterDot s4' a2' mD hs4' ha2'
                                (fun t ht => dsColDotNormOk_of_dot4 (hok4 rfl).2 t ht) hmDFull
                  · have h1n : (1#64).toNat = 1 := rfl
                    have hmD1 : (cell64 out0.pS4 (abL.s4Ws.getD 0 0#64) ⋆
                        cell64 out0.pA2_4 (abL.a2Ws.getD 0 0#64) ⋆
                        (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                          BwenDsOutMem outPtr outL ⋆
                         array64 (out0.pS4 + 8#64) (abL.s4Ws.drop 1) ⋆
                         array64 (out0.pA2_4 + 8#64) (abL.a2Ws.drop 1) ⋆
                         (if out0.pCacheVlo = 0#64 then emp
                          else array64 out0.pCacheVlo abL.vloWs ⋆ array64 out0.pCacheVhi abL.vhiWs ⋆
                               array64 out0.pCacheCn abL.cnWs) ⋆
                         (if out0.pScreenOut = 0#64 then emp
                          else array (t := i8) out0.pScreenOut abL.scrBs) ⋆ R)) mL := by
                      unfold DsAuxMem at hmL
                      rw [array64_split_head (by omega : 1 ≤ abL.s4Ws.length),
                          array64_split_head (by omega : 1 ≤ abL.a2Ws.length)] at hmL
                      exact sep_cast hmL (by ac_rfl)
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine head_wp_call
                          (vs := (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, out0.pS4, out0.pA2_4,
                            ())) rfl
                          (hDotNorm (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, out0.pS4, out0.pA2_4,
                            ()) mL _ X
                            ⟨(pb.xWs.drop (j.toNat * ps.n.toNat)).take ps.n.toNat,
                             thetaWs, abL.s4Ws.getD 0 0#64, abL.a2Ws.getD 0 0#64, _, hmD1,
                             fun mR hmR =>
                               ⟨probMem_col1_slice_meta (R := array64 thetaPtr thetaWs ⋆
                                 BwenDsOutMem outPtr outL ⋆
                                  array64 (out0.pS4 + 8#64) (abL.s4Ws.drop 1) ⋆
                                  array64 (out0.pA2_4 + 8#64) (abL.a2Ws.drop 1) ⋆
                                  (if out0.pCacheVlo = 0#64 then emp
                                   else array64 out0.pCacheVlo abL.vloWs ⋆
                                     array64 out0.pCacheVhi abL.vhiWs ⋆
                                        array64 out0.pCacheCn abL.cnWs) ⋆
                                  (if out0.pScreenOut = 0#64 then emp
                                   else array (t := i8) out0.pScreenOut abL.scrBs) ⋆ R)
                                  (sep_cast hmR (by ac_rfl)) hMeta (by omega),
                                ⟨ProbMem probPtr ps pb ⋆ BwenDsOutMem outPtr outL ⋆
                                  array64 (out0.pS4 + 8#64) (abL.s4Ws.drop 1) ⋆
                                  array64 (out0.pA2_4 + 8#64) (abL.a2Ws.drop 1) ⋆
                                  (if out0.pCacheVlo = 0#64 then emp
                                   else array64 out0.pCacheVlo abL.vloWs ⋆
                                     array64 out0.pCacheVhi abL.vhiWs ⋆
                                        array64 out0.pCacheCn abL.cnWs) ⋆
                                  (if out0.pScreenOut = 0#64 then emp
                                   else array (t := i8) out0.pScreenOut abL.scrBs) ⋆ R,
                                 sep_cast hmR (by ac_rfl)⟩⟩,
                             by have hxL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.1
                                have h1 : (j.toNat + 1) * ps.n.toNat ≤ ps.p.toNat * ps.n.toNat :=
                                  Nat.mul_le_mul_right ps.n.toNat (by omega)
                                rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ps.p.toNat] at h1
                                simp [List.length_take, List.length_drop]; omega,
                             hthL, hn58, fun ok1 s0 a2_0 mD hmD' hok1 => ?_⟩)
                        let s4' := abL.s4Ws.set 0 s0
                        let a2' := abL.a2Ws.set 0 a2_0
                        have hs4' : s4'.length = 4 := by simp [s4', hs4L]
                        have ha2' : a2'.length = 4 := by simp [a2', ha2L]
                        have hmDFull : (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                            BwenDsOutMem outPtr outL ⋆
                              DsAuxMem out0 { abL with s4Ws := s4', a2Ws := a2' } ⋆ R) mD := by
                          unfold DsAuxMem; dsimp only [s4', a2']
                          rw [← array64_join_head (by omega : 1 ≤ abL.s4Ws.length),
                              ← array64_join_head (by omega : 1 ≤ abL.a2Ws.length)]
                          exact sep_cast hmD' (by ac_rfl)
                        cases ok1
                        · have hmDU : (array64 outPtr [outL.D_lo, outL.P_hi, outL.gap_hi,
                            outL.rad_hi,
                              outL.tmp_lo, outL.tmp_hi, outL.inv_1mc_hi, outL.ct_hi, outL.eta_n,
                              outL.partial_conj_hi, outL.partial_reg_hi, outL.pS4, outL.pA2_4,
                              outL.pCacheVlo, outL.pCacheVhi, outL.pCacheCn, outL.pScreenOut,
                              outL.screenBase, outL.certified, outL.screenedCount, outL.errCode] ⋆
                              (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                               DsAuxMem out0 { abL with s4Ws := s4', a2Ws := a2' } ⋆ R)) mD := by
                            unfold BwenDsOutMem BwenDsOutStruct.toWords at hmDFull
                            exact sep_cast hmDFull (by ac_rfl)
                          clear hmDFull hmD'
                          sym =>
                            fsteps_nogrp; tactic =>
                              let outE : BwenDsOutStruct :=
                                { outL with errCode := bwenErrDualNonfin }
                              refine hFail outE { abL with s4Ws := s4', a2Ws := a2' } _
                                hmeL hregL hs4' ha2' hv1L hv2L hcnL hscrEq ?_
                              rw [dsAuxMem_eq_of_meta (out1 := outE) _ hmeL]
                              dsimp only [BwenDsOutMem, BwenDsOutStruct.toWords, outE,
                                bwenErrDualNonfin]
                              framecalc
                        · sym =>
                            fsteps_nogrp; tactic =>
                              refine hJafterDot s4' a2' mD hs4' ha2' (fun t ht => ?_) hmDFull
                              rw [h1n] at ht
                              have ht0 : t = 0 := by omega
                              subst ht0
                              rw [list_getD_set_eq (by omega), list_getD_set_eq (by omega)]
                              exact dsColDotNormOk_of_dot1 (hok1 rfl)
            clear hJ hmL
            sym =>
              fsteps_nogrp
              · tactic =>
                  have h4n : (4 : BitVec 64).toNat = 4 := rfl
                  exact ⟨Or.inl rfl, by change j.toNat + 4 ≤ g1.toNat; omega⟩
              · tactic =>
                  exact ⟨Or.inr rfl, by change j.toNat + 1 ≤ g1.toNat; omega⟩
        · -- Exit Loop 1 (`j = g1`): check `norm_hi <= gw`, fallback or return `0.0`
          fcall hSqrtHi; rename_i normHi hNormHi
          ftactic =>
            have hjEq : j.toNat = g1.toNat := by omega
            fsplit_wp (ds_sgl_pure_fallback_wp hAddHi hSubHi hMulHi hSqrtHi hDot
              hMeta hCtx (Nat.le_of_lt hg01) hg1p hgwF hCacheL hjEq hXdone hSqInv hNormHi
              hmeL hregL hs4L ha2L hv1L hv2L hcnL hscrEq hmLU hQ)

#assert_std3 bwen_ds_sgl_pure_eval_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualShard.SglPure
