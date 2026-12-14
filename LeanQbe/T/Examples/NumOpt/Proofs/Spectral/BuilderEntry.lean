/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.ApplyEntryTail
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.BuilderEntryBranches
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Spectral.BuilderEntry`: WP Proofs for Part-B Tail (`<= std3`)

Verifies 3 `bwen_spectral_cond.h` builder functions (EXPORT 2 is in `CondEntry.lean`):
1. `bwen_sc_sharp_and_psd_wp` (memory safety + termination)
2. `bwen_sc_dark_cov_wp` (memory safety + termination)
3. `bwen_spectral_build_banded_L_wp` (memory safety + termination)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.BuilderEntry

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec LeanQbe.T.Examples.NumOpt.Spec.Spectral
open LeanQbe.T.Examples.NumOpt.Src.Spectral LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Helpers
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.ApplyEntryTail
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.BuilderEntryBranches
open LeanQbe.T.Examples.NumOpt.Proofs.Tactics LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

public section

/-! ## 1. Shared BitVec & Array Framing Helpers -/

private theorem bv64_toNat_0 : ((0 : BitVec 64)).toNat = 0 := rfl
private theorem bv64_toNat_1 : ((1 : BitVec 64)).toNat = 1 := rfl
private theorem bv64_toNat_2 : ((2 : BitVec 64)).toNat = 2 := rfl
private theorem bv64_toNat_16 : ((16 : BitVec 64)).toNat = 16 := rfl
private theorem bv64_toNat_32 : ((32 : BitVec 64)).toNat = 32 := rfl
private theorem bv64_toNat_256 : ((256 : BitVec 64)).toNat = 256 := rfl
private theorem bv64_toNat_ne_zero {x : BitVec 64} (h : x ≠ 0#64) : 1 ≤ x.toNat := by
  have : x.toNat ≠ 0 := fun h0 => h (BitVec.eq_of_toNat_eq h0); omega
private theorem focus_spc1_hdr {C : BuildCtx} {m : Mem 64}
    (hSpc8 : 8 ≤ C.spc1Len) (h : BuildSplitState C m) :
    ∃ (len0 : BitVec 64) (hdr : List (BitVec 64)) (F : Mem 64 → Prop), hdr.length = 8 ∧
      (cell64 C.spc1LenPtr len0 ⋆ cell64 C.spc1Ptr (hdr.getD 0 0#64) ⋆
        cell64 (C.spc1Ptr + 8#64) (hdr.getD 1 0#64) ⋆
        cell64 (C.spc1Ptr + 16#64) (hdr.getD 2 0#64) ⋆
        cell64 (C.spc1Ptr + 24#64) (hdr.getD 3 0#64) ⋆
        cell64 (C.spc1Ptr + 32#64) (hdr.getD 4 0#64) ⋆
        cell64 (C.spc1Ptr + 40#64) (hdr.getD 5 0#64) ⋆
        cell64 (C.spc1Ptr + 48#64) (hdr.getD 6 0#64) ⋆
        cell64 (C.spc1Ptr + 56#64) (hdr.getD 7 0#64) ⋆ F) m ∧
      ∀ (len' w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) (m' : Mem 64),
        (cell64 C.spc1LenPtr len' ⋆ cell64 C.spc1Ptr w0 ⋆ cell64 (C.spc1Ptr + 8#64) w1 ⋆
          cell64 (C.spc1Ptr + 16#64) w2 ⋆ cell64 (C.spc1Ptr + 24#64) w3 ⋆
          cell64 (C.spc1Ptr + 32#64) w4 ⋆ cell64 (C.spc1Ptr + 40#64) w5 ⋆
          cell64 (C.spc1Ptr + 48#64) w6 ⋆ cell64 (C.spc1Ptr + 56#64) w7 ⋆ F) m' →
        BuildSplitState C m' := by
  obtain ⟨len0, spc1Ws, sigW, maskW, rnW, wW, tmpW, normsW, fW, F0, hspcL, h7, h8, h9, h10, h11,
    h12, h13, hm, hBack⟩ := h.focus_core
  have hSp := array64_split_at C.spc1Ptr spc1Ws 8 (by omega)
  have hhdrL : (spc1Ws.take 8).length = 8 := by simp only [List.length_take]; omega
  rw [array64_hdr8_split (p := C.spc1Ptr) hhdrL] at hSp
  let F : Mem 64 → Prop := array64 C.probPtr C.pws ⋆ array64 C.cfgPtr C.cws ⋆
    array64 (C.spc1Ptr + 64#64) (spc1Ws.drop 8) ⋆ array64 C.sigEffPtr sigW ⋆
    array64 C.maskPtr maskW ⋆ array64 C.rnPtr rnW ⋆ array64 C.wStackPtr wW ⋆
    array64 C.tmpNPtr tmpW ⋆ array64 C.normsPtr normsW ⋆ array64 C.fStackPtr fW ⋆ F0
  refine ⟨len0, spc1Ws.take 8, F, hhdrL,
    by rw [hSp] at hm; exact sep_cast hm (by dsimp only [F]; fperm),
    fun len' w0 w1 w2 w3 w4 w5 w6 w7 m' hm' => ?_⟩
  let hdr' : List (BitVec 64) := [w0, w1, w2, w3, w4, w5, w6, w7]
  refine hBack len' (hdr' ++ spc1Ws.drop 8) sigW maskW rnW wW tmpW normsW fW m'
    (by simp only [hdr', List.length_append, List.length_cons, List.length_nil,
      List.length_drop]; omega) h7 h8 h9 h10 h11 h12 h13 ?_
  rw [array64_append, show hdr'.length = 8 from rfl]
  dsimp only [hdr']; rw [← array64_hdr8_join]; exact sep_cast hm' (by dsimp only [F]; fperm)

/-! ## 2. `bwen_sc_sharp_and_psd_wp` -/

private def SharpState (sxPtr xPtr : BitVec 64) (sxLen : Nat) (xws : List (BitVec 64))
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ sxws : List (BitVec 64), sxws.length = sxLen ∧ (array64 sxPtr sxws ⋆ array64 xPtr xws ⋆ R) m

public theorem bwen_sc_sharp_and_psd_wp (Γ : Env)
    (hSinCos : Γ.Has "bwen_sc_sin_cos" bwenScSinCosSpec) :
    ∀ xs m Q X, bwenScSharpAndPsdSpec xs m Q X →
      Func.wp Γ bwen_sc_sharp_and_psd_body xs m Q X := by
  rintro ⟨xPtr, n, p, sxPtr, ⟨⟩⟩ mem Q X ⟨hBad, hGood⟩
  unfold Func.wp bwen_sc_sharp_and_psd_body
  have h0 := bv64_toNat_0; have h1 := bv64_toNat_1; have h16 := bv64_toNat_16
  have h32 := bv64_toNat_32; have h256 := bv64_toNat_256
  sym =>
    fsteps_nogrp
    · tactic => exact Or.inl (by assumption)
    · tactic => exact Or.inr (Or.inl (by assumption))
    · tactic => exact Or.inr (Or.inr (Or.inl (by assumption)))
    · tactic => exact Or.inr (Or.inr (Or.inr (by assumption)))
    · ftactic =>
      have hxNe : xPtr ≠ 0#64 := by assumption
      have hsxNe : sxPtr ≠ 0#64 := by assumption
      have hn1 : 1 ≤ n.toNat := bv64_toNat_ne_zero (by assumption)
      have hp1 : 1 ≤ p.toNat := bv64_toNat_ne_zero (by assumption)
      obtain ⟨hnMax, hpMax, xws, sxws0, R, hm0, hxLen, hsxLen, hQ⟩ := hGood hxNe hsxNe hn1 hp1
      have hnM := hnMax; have hpM := hpMax; unfold bwenMaxDim at hnM hpM
      sym =>
        floop_inv (inv := fun (kf, ()) mk => kf.toNat ≤ 32 ∧
            SharpState sxPtr xPtr sxws0.length xws R mk) (μ := fun (kf, ()) => 32 - kf.toNat)
        · fjump; tactic => exact ⟨by omega, sxws0, rfl, hm0⟩
        · ftactic =>
          rename_i mk ihk hkfLe hSt; rcases hSt with ⟨sxws, hsxL, hmk⟩
          sym =>
            fsteps_nogrp
            · tactic => have h := bv64_add1_toNat kf (by omega); rw [h]; omega
            · tactic =>
              have h := bv64_add1_toNat kf (by omega)
              refine ⟨by rw [h]; omega, _, ?_, sep_cast (by assumption) (by fperm)⟩; omega
            · fjoin_same (fun (ns : BitVec 64) => ns.toNat = min p.toNat 16)
              · ftactic =>
                rename_i ns hns
                have hns1 : 1 ≤ ns.toNat := by omega
                have hnsNe : ns ≠ 0#64 := fun h => by rw [h] at hns1; exact absurd hns1 (by decide)
                sym =>
                  fsteps_nogrp
                  fjoin_same (fun (st : BitVec 64) =>
                    st.toNat = if ns.toNat < p.toNat then p.toNat / ns.toNat else 1)
                  · ftactic =>
                    rename_i st hst
                    sym =>
                      fsteps_nogrp
                      fjoin_same (fun (stepI : BitVec 64) =>
                        1 ≤ stepI.toNat ∧ stepI.toNat ≤ n.toNat)
                      · ftactic =>
                        rename_i stepI hstep1 hstepLe
                        sym =>
                          fsteps_nogrp
                          floop_inv (inv := fun (_, _, sc, ()) msc => sc.toNat ≤ ns.toNat ∧
                              SharpState sxPtr xPtr sxws0.length xws R msc)
                            (μ := fun (_, _, sc, ()) => ns.toNat - sc.toNat)
                          · fjump; tactic => exact ⟨by omega, sxws, hsxL, hmk⟩
                          · ftactic =>
                            rename_i msc ihsc hscLe hStsc; rcases hStsc with ⟨sxws1, hsxL1, hmsc⟩
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                have hscLt : sc.toNat < ns.toNat := by assumption
                                have hscInc := bv64_add1_toNat sc (by omega)
                                have hcolLt := stride_col_lt hns1 (by omega) hst hscLt
                                obtain ⟨xjWs, Fx, hxjLen, hXsp⟩ := array64_col_focus (base := xPtr)
                                  (xs := xws) (cBV := sc) (stBV := st) (nBV := n) hcolLt rfl
                                  hpMax hnMax (by omega)
                                let xjPtr := xPtr + sc * st * n * 8
                                have hmsc' : (array64 sxPtr sxws1 ⋆ array64 xjPtr xjWs ⋆
                                    (Fx ⋆ R)) msc := by
                                  rw [hXsp] at hmsc
                                  exact sep_cast hmsc (by dsimp only [xjPtr]; fperm)
                                clear hmsc
                                sym =>
                                  fsteps_nogrp
                                  floop_inv (inv := fun (_, _, ii, ()) mii =>
                                      mii = msc ∧ ii.toNat ≤ n.toNat)
                                    (μ := fun (_, _, ii, ()) => n.toNat - ii.toNat)
                                  · fjump; tactic => exact ⟨rfl, by omega⟩
                                  · ftactic =>
                                    rename_i ihii hiiLe; sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                        have hiiLt : ii.toNat < n.toNat := by assumption
                                        have hii1 := bv64_add1_toNat ii (by omega)
                                        sym =>
                                          fjoin_same (fun (_ : BitVec 64) => True)
                                          · fsteps_nogrp
                                            · tactic => rw [hii1]; omega
                                            · tactic => exact ⟨rfl, by rw [hii1]; omega⟩
                                          · fsteps_nogrp; all_goals tactic => trivial
                                      · floop_inv (inv := fun (kf2, _, _, _, ()) mk2 =>
                                            kf2.toNat ≤ 32 ∧
                                            SharpState sxPtr xjPtr sxws0.length xjWs (Fx ⋆ R) mk2)
                                          (μ := fun (kf2, _, _, _, ()) => 32 - kf2.toNat)
                                        · fjump; tactic => exact ⟨by omega, sxws1, hsxL1, hmsc'⟩
                                        · ftactic =>
                                          rename_i mk2 ihk2 hkf2Le hSt2
                                          rcases hSt2 with ⟨sxws2, hsxL2, hmk2⟩
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                              have hkf2Lt : kf2.toNat < 32 := by assumption
                                              have hkf2Inc := bv64_add1_toNat kf2 (by omega)
                                              sym =>
                                                fsteps_nogrp
                                                floop_inv (inv := fun (ii2, _, _, ()) mii2 =>
                                                    mii2 = mk2 ∧ ii2.toNat ≤ n.toNat + stepI.toNat)
                                                  (μ := fun (ii2, _, _, ()) => n.toNat - ii2.toNat)
                                                · fjump; tactic => exact ⟨rfl, by omega⟩
                                                · ftactic =>
                                                  rename_i ihii2 hii2Le; sym =>
                                                    fsteps_nogrp
                                                    · ftactic =>
                                                      have hii2Lt : ii2.toNat < n.toNat :=
                                                        by assumption
                                                      have hiiAdd : (ii2 + stepI).toNat =
                                                          ii2.toNat + stepI.toNat :=
                                                        bv64_add_small (by omega)
                                                      sym =>
                                                        fsteps_nogrp; fcall hSinCos
                                                        fsteps_nogrp; fcall hSinCos; fsteps_nogrp
                                                        · tactic => rw [hiiAdd]; omega
                                                        · tactic =>
                                                          exact ⟨rfl, by rw [hiiAdd]; omega⟩
                                                    · fsteps_nogrp; fjoin_same (fun _ => True)
                                                      · fsteps_nogrp
                                                        · tactic => rw [hkf2Inc]; omega
                                                        · tactic =>
                                                          refine ⟨by rw [hkf2Inc]; omega, _, ?_,
                                                            sep_cast (by assumption)
                                                              (by fperm)⟩; omega
                                                      · fsteps_nogrp
                                                        · fjoin_same (fun _ => True)
                                                          · tactic => trivial
                                                          · fsteps_nogrp
                                                            all_goals tactic => trivial
                                                        · tactic => trivial
                                            · ftactic =>
                                              have hmk2F : (array64 sxPtr sxws2 ⋆
                                                  array64 xPtr xws ⋆ R) mk2 := by
                                                rw [hXsp]
                                                exact sep_cast hmk2 (by dsimp only [xjPtr]; fperm)
                                              sym =>
                                                fjoin_same (fun _ => True)
                                                · fsteps_nogrp
                                                  · tactic => rw [hscInc]; omega
                                                  · tactic =>
                                                    exact ⟨by rw [hscInc]; omega, sxws2, hsxL2,
                                                      hmk2F⟩
                                                · fsteps; all_goals tactic => trivial
                              · fsteps; all_goals tactic => exact hQ _ sxws1 msc hsxL1 hmsc
                      · fsteps_nogrp
                        · tactic =>
                          rw [BitVec.toNat_udiv, h256]
                          exact ⟨Nat.div_pos (by omega) (by omega), Nat.div_le_self _ _⟩
                        · tactic => omega
                  · fsteps_nogrp
                    · tactic => rw [BitVec.toNat_udiv, ite_eq_left (by omega)]
                    · tactic => rw [ite_eq_right (by omega)]; exact h1
              · fsteps_nogrp; all_goals tactic => omega

/-! ## 3. `bwen_sc_dark_cov_wp` -/

private def DarkCovState (sigPtr rnPtr darkPtr : BitVec 64) (sLen rLen : Nat)
    (dws : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ sws rws : List (BitVec 64), sws.length = sLen ∧ rws.length = rLen ∧
    (array64 sigPtr sws ⋆ array64 rnPtr rws ⋆ array64 darkPtr dws ⋆ R) m

public theorem bwen_sc_dark_cov_wp (Γ : Env) :
    ∀ xs m Q X, bwenScDarkCovSpec xs m Q X → Func.wp Γ bwen_sc_dark_cov_body xs m Q X := by
  rintro ⟨darkPtr, n, nDark, maxLag, sigPtr, rnPtr, ⟨⟩⟩ mem Q X ⟨hBad, hGood⟩
  unfold Func.wp bwen_sc_dark_cov_body
  have h0 := bv64_toNat_0; have h1 := bv64_toNat_1; have h2 := bv64_toNat_2
  sym =>
    fsteps_nogrp
    · tactic => exact Or.inl (by assumption)
    · tactic => exact Or.inr (Or.inl (by assumption))
    · tactic => exact Or.inr (Or.inr (Or.inl (by assumption)))
    · tactic => exact Or.inr (Or.inr (Or.inr (Or.inl (by assumption))))
    · tactic => exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
    · ftactic =>
      have hDNe : darkPtr ≠ 0#64 := by assumption
      have hSNe : sigPtr ≠ 0#64 := by assumption
      have hRNe : rnPtr ≠ 0#64 := by assumption
      have hn1 : 1 ≤ n.toNat := bv64_toNat_ne_zero (by assumption)
      have hnd2 : 2 ≤ nDark.toNat := by omega
      obtain ⟨hnMax, hndMax, dws, sws0, rws0, R, hm0, hdLen, hsLen, hrLen, hQ⟩ :=
        hGood hDNe hSNe hRNe hn1 hnd2
      unfold bwenMaxDim at hnMax
      have hndn : nDark.toNat * n.toNat ≤ 65535 * 1048576 := Nat.mul_le_mul hndMax hnMax
      sym =>
        fsteps_nogrp
        floop_inv (inv := fun (_, i, ()) mi => i.toNat ≤ n.toNat ∧
            DarkCovState sigPtr rnPtr darkPtr sws0.length rws0.length dws R mi)
          (μ := fun (_, i, ()) => n.toNat - i.toNat)
        · fjump; tactic => exact ⟨by omega, sws0, rws0, rfl, rfl, hm0⟩
        · ftactic =>
          rename_i mi ihi hiLe hSt; rcases hSt with ⟨sws, rws, hsL, hrL, hmi⟩
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hiLt : i.toNat < n.toNat := by assumption
              have hiInc := bv64_add1_toNat i (by omega)
              sym =>
                fsteps_nogrp
                floop_inv (inv := fun (_, d, ()) md => md = mi ∧ d.toNat ≤ nDark.toNat)
                  (μ := fun (_, d, ()) => nDark.toNat - d.toNat)
                · fjump; tactic => exact ⟨rfl, by omega⟩
                · ftactic =>
                  rename_i ihd hdLe
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                      have hdLt : d.toNat < nDark.toNat := by assumption
                      have hdInc := bv64_add1_toNat d (by omega)
                      have hidxLt : d.toNat * n.toNat + i.toNat < dws.length := by
                        have hm1 := Nat.mul_le_mul_right n.toNat hdLt
                        rw [Nat.succ_mul, Nat.mul_comm nDark.toNat n.toNat] at hm1; omega
                      have hdnLe := Nat.mul_le_mul (Nat.le_of_lt hdLt) (Nat.le_refl n.toNat)
                      have hdn : (d * n).toNat = d.toNat * n.toNat := bv64_mul_small (by omega)
                      have hdni : (d * n + i).toNat = d.toNat * n.toNat + i.toNat := by
                        rw [bv64_add_small (by rw [hdn]; omega), hdn]
                      sym =>
                        fsteps_nogrp; all_goals tactic =>
                          first | (rw [hdInc]; omega) | exact ⟨rfl, by rw [hdInc]; omega⟩
                    · tactic => rw [hiInc]; omega
                    · tactic =>
                      refine ⟨by rw [hiInc]; omega, _, rws, ?_, hrL,
                        sep_cast (by assumption) (by fperm)⟩; omega
            · fsteps_nogrp; fjoin_same (fun _ => True)
              · fsteps_nogrp
                floop_inv (inv := fun (i, ()) mi2 => i.toNat ≤ n.toNat ∧
                    DarkCovState sigPtr rnPtr darkPtr sws0.length rws0.length dws R mi2)
                  (μ := fun (i, ()) => n.toNat - i.toNat)
                · fjump; tactic => exact ⟨by omega, sws, rws, hsL, hrL, hmi⟩
                · ftactic =>
                  rename_i mi2 ihi2 hi2Le hSt2; rcases hSt2 with ⟨sws2, rws2, hsL2, hrL2, hmi2⟩
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                      have hi2Lt : i.toNat < n.toNat := by assumption
                      have hi2Inc := bv64_add1_toNat i (by omega)
                      sym =>
                        fsteps_nogrp; fjoin_same (fun _ => True)
                        · fsteps_nogrp
                          · tactic => rw [hi2Inc]; omega
                          · tactic =>
                            refine ⟨by rw [hi2Inc]; omega, _, rws2, ?_, hrL2,
                              sep_cast (by assumption) (by fperm)⟩; omega
                        · fsteps_nogrp; all_goals tactic => trivial
                    · fsteps_nogrp; fjoin_same (fun (ml : BitVec 64) => ml.toNat < n.toNat)
                      · ftactic =>
                        rename_i ml hmlLt
                        sym =>
                          fsteps_nogrp
                          floop_inv (inv := fun (_, lag, ()) mlag => lag.toNat ≤ ml.toNat + 1 ∧
                              DarkCovState sigPtr rnPtr darkPtr sws0.length rws0.length dws R mlag)
                            (μ := fun (_, lag, ()) => ml.toNat + 1 - lag.toNat)
                          · fjump; tactic => exact ⟨by omega, sws2, rws2, hsL2, hrL2, hmi2⟩
                          · ftactic =>
                            rename_i mlag ihlag hlagLe hStL
                            rcases hStL with ⟨sws3, rws3, hsL3, hrL3, hmlag⟩
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                have hlagLeMl : lag.toNat ≤ ml.toNat := by assumption
                                have hlagInc := bv64_add1_toNat lag (by omega)
                                have hlimEq : (n - lag).toNat = n.toNat - lag.toNat :=
                                  bv64_sub_small (by omega)
                                sym =>
                                  fsteps_nogrp
                                  floop_inv (inv := fun (_, d, ()) md =>
                                      md = mlag ∧ d.toNat ≤ nDark.toNat)
                                    (μ := fun (_, d, ()) => nDark.toNat - d.toNat)
                                  · fjump; tactic => exact ⟨rfl, by omega⟩
                                  · ftactic =>
                                    rename_i ihd2 hd2Le
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                        have hd2Lt : d.toNat < nDark.toNat := by assumption
                                        have hd2Inc := bv64_add1_toNat d (by omega)
                                        have hdn2 :=
                                          Nat.mul_le_mul (Nat.le_of_lt hd2Lt) (Nat.le_refl n.toNat)
                                        obtain ⟨efWs, Fd, hefL, hDsp, _⟩ :=
                                          array64_row_focus (base := darkPtr) (xs := dws) (iBV := d)
                                            (wBV := n) (n := nDark.toNat) (w := n.toNat) hd2Lt rfl
                                            (by omega) (by rw [Nat.mul_comm]; exact hdLen)
                                        let efPtr := darkPtr + d * n * 8
                                        have hmlag' : (array64 sigPtr sws3 ⋆ array64 rnPtr rws3 ⋆
                                            array64 efPtr efWs ⋆ (Fd ⋆ R)) mlag := by
                                          rw [hDsp] at hmlag
                                          exact sep_cast hmlag (by dsimp only [efPtr]; fperm)
                                        clear hmlag
                                        sym =>
                                          fsteps_nogrp
                                          floop_inv (inv := fun (_, t, ()) mt =>
                                              mt = mlag ∧ t.toNat ≤ (n - lag).toNat)
                                            (μ := fun (_, t, ()) => (n - lag).toNat - t.toNat)
                                          · fjump; tactic => exact ⟨rfl, by omega⟩
                                          · ftactic =>
                                            rename_i iht htLe
                                            sym =>
                                              fsteps_nogrp
                                              · tactic =>
                                                have htInc := bv64_add1_toNat t (by omega)
                                                rw [htInc]; omega
                                              · tactic =>
                                                have htInc := bv64_add1_toNat t (by omega)
                                                exact ⟨rfl, by rw [htInc]; omega⟩
                                              · tactic => rw [hd2Inc]; omega
                                              · tactic => exact ⟨rfl, by rw [hd2Inc]; omega⟩
                                      · fsteps_nogrp
                                        fjoin (fun _ mlag2 => DarkCovState sigPtr rnPtr darkPtr
                                          sws0.length rws0.length dws R mlag2)
                                        · ftactic =>
                                          rename_i mlag2 hStL2
                                          sym =>
                                            fsteps_nogrp
                                            · tactic => rw [hlagInc]; omega
                                            · tactic => exact ⟨by rw [hlagInc]; omega, hStL2⟩
                                        · fsteps_nogrp
                                          · fjoin_same (fun _ => True)
                                            · fsteps_nogrp
                                              tactic =>
                                                refine ⟨sws3, _, hsL3, ?_,
                                                  sep_cast (by assumption) (by fperm)⟩; omega
                                            · fsteps_nogrp; all_goals tactic => trivial
                                          · tactic =>
                                            refine ⟨sws3, _, hsL3, ?_,
                                              sep_cast (by assumption) (by fperm)⟩; omega
                              · tactic => exact hQ sws3 rws3 mlag hsL3 hrL3 hmlag
                      · fsteps_nogrp; all_goals tactic =>
                          have hnm1 : (n - (1 : BitVec 64)).toNat = n.toNat - 1 :=
                            bv64_sub_small (by omega)
                          omega
              · fsteps_nogrp; all_goals tactic => trivial

/-! ## 4. `bwen_spectral_build_banded_L_wp` (Sliced Entry & Remaining Branches) -/

private c0_subexpr! buildIdentitySub from buildModeDispatchSub at [to_group 1, body 0]
private c0_subexpr! buildIdWrHdrSub from buildIdentitySub at
  [after_call "bwen_sc_cond_bytes_size", to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF]
private c0_subexpr! buildPostModeSub from buildNonIdSub at [to_group 1, body 0]
private c0_subexpr! buildPresScaleAndWrSub from buildPostModeSub at
  [to_group 1, body 0, after_call "bwen_sc_cond_bytes_size", to_jnz 1, jnzF,
   after_call "bwen_sc_form_normal_and_chol", to_jnz 1, jnzT]
private c0_subexpr! buildPresWrHdrSub from buildPresScaleAndWrSub at [to_group 1, body 0]
private c0_subexpr! buildPresPostCSub from buildPresScaleAndWrSub at
  [to_group 1, entry, to_jnz 1, jnzT, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_jnz 1, jnzF]
private c0_subexpr! buildPrepPostInitSub from buildPrepSub at
  [to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzF]
private c0_subexpr_slice! buildHeadSlice from bwen_spectral_build_banded_L_body at []
  cut [k at [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
             to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
             to_jnz 1, jnzF, to_jnz 1, jnzF,
             to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF]]

private theorem spc1_has_band (C : BuildCtx) {outB : Nat}
    (h1 : outB ≤ spcMaxBw)
    (h2 : ∀ mCap : Nat, C.mBV.toNat ≤ mCap → outB ≤ 2 * mCap + 16) :
    8 + 2 * ((outB + 1) * C.n) ≤ C.spc1Len := by
  rcases C.hmCap with ⟨mCap, hmLe, hspc⟩
  have hle : outB ≤ min spcMaxBw (2 * mCap + 16) := Nat.le_min.mpr ⟨h1, h2 mCap hmLe⟩
  unfold scSpc1MaxBytes spc1HdrBytes at hspc; dsimp only at hspc
  have hmin : min spcMaxBw (min spcMaxBw (2 * mCap + 16)) = min spcMaxBw (2 * mCap + 16) := by
    omega
  rw [hmin] at hspc
  have hmul : (outB + 1) * C.n ≤ (min spcMaxBw (2 * mCap + 16) + 1) * C.n :=
    Nat.mul_le_mul_right C.n (by omega)
  unfold BuildCtx.n at hmul ⊢
  have h16 : 2 * (min spcMaxBw (2 * mCap + 16) + 1) * C.nBV.toNat * 8 =
      16 * ((min spcMaxBw (2 * mCap + 16) + 1) * C.nBV.toNat) := by grind
  rw [h16] at hspc; omega

private theorem spc1_has_id (C : BuildCtx) : 8 + 3 * C.n ≤ C.spc1Len := by
  rcases C.hmCap with ⟨mCap, _, hspc⟩
  unfold scSpc1MaxBytes spc1HdrBytes at hspc; dsimp only at hspc
  have hge1 : 1 ≤ min spcMaxBw (min spcMaxBw (2 * mCap + 16)) + 1 := by omega
  have hmul : C.n ≤ (min spcMaxBw (min spcMaxBw (2 * mCap + 16)) + 1) * C.n := by
    have := Nat.mul_le_mul_right C.n hge1; omega
  unfold BuildCtx.n at hmul ⊢
  have h16 : 2 * (min spcMaxBw (min spcMaxBw (2 * mCap + 16)) + 1) * C.nBV.toNat * 8 =
      16 * ((min spcMaxBw (min spcMaxBw (2 * mCap + 16)) + 1) * C.nBV.toNat) := by grind
  rw [h16] at hspc; omega

private theorem spc1_split_id {base : BitVec 64} {ws : List (BitVec 64)} {n : Nat}
    (h : 8 + 3 * n ≤ ws.length) :
    array64 base ws =
      (array64 base (ws.take 8) ⋆ array64 (base + BitVec.ofNat 64 (8 * 8)) ((ws.drop 8).take n) ⋆
        array64 (base + BitVec.ofNat 64 (8 * (8 + n))) ((ws.drop (8 + n)).take n) ⋆
        array64 (base + BitVec.ofNat 64 (8 * (8 + 2 * n))) ((ws.drop (8 + 2 * n)).take n) ⋆
        array64 (base + BitVec.ofNat 64 (8 * (8 + 3 * n))) (ws.drop (8 + 3 * n))) := by
  rw [array64_split_at base ws 8 (by omega),
    array64_split_add base (ws.drop 8) 8 n (by simp only [List.length_drop]; omega),
    List.drop_drop,
    array64_split_add base (ws.drop (8 + n)) (8 + n) n (by simp only [List.length_drop]; omega),
    List.drop_drop, show 8 + n + n = 8 + 2 * n by omega,
    array64_split_add base (ws.drop (8 + 2 * n)) (8 + 2 * n) n
      (by simp only [List.length_drop]; omega),
    List.drop_drop, show 8 + 2 * n + n = 8 + 3 * n by omega]; fperm

private theorem spc1_join_id {base : BitVec 64} {n : Nat} (hW lW wW mW tW : List (BitVec 64))
    (hh : hW.length = 8) (hl : lW.length = n) (hw : wW.length = n) (hm : mW.length = n) :
    (array64 base hW ⋆ array64 (base + BitVec.ofNat 64 (8 * 8)) lW ⋆
      array64 (base + BitVec.ofNat 64 (8 * (8 + n))) wW ⋆
      array64 (base + BitVec.ofNat 64 (8 * (8 + 2 * n))) mW ⋆
      array64 (base + BitVec.ofNat 64 (8 * (8 + 3 * n))) tW) =
      array64 base (hW ++ lW ++ wW ++ mW ++ tW) := by
  repeat rw [array64_append]
  simp only [List.length_append, hh, hl, hw, hm, show 8 + n + n = 8 + 2 * n by omega,
    show 8 + 2 * n + n = 8 + 3 * n by omega, sep_assoc]

private theorem spc1_band_focus {base bandEnt : BitVec 64} {ws : List (BitVec 64)}
    (h : 8 + 2 * bandEnt.toNat ≤ ws.length) :
    ∃ (lWs mWs : List (BitVec 64)) (F : Mem 64 → Prop),
      lWs.length = bandEnt.toNat ∧ mWs.length = bandEnt.toNat ∧
      array64 base ws =
        (array64 (base + 64) lWs ⋆ array64 (base + 64 + bandEnt * 8) mWs ⋆ F) ∧
      ∀ (lWs' mWs' : List (BitVec 64)),
        lWs'.length = bandEnt.toNat → mWs'.length = bandEnt.toNat →
        ∃ ws' : List (BitVec 64), ws'.length = ws.length ∧
          (array64 (base + 64) lWs' ⋆ array64 (base + 64 + bandEnt * 8) mWs' ⋆ F) =
            array64 base ws' := by
  let b := bandEnt.toNat
  have hlAddr : base + BitVec.ofNat 64 (8 * 8) = base + 64 := rfl
  have hmAddr : base + BitVec.ofNat 64 (8 * (8 + b)) = base + 64 + bandEnt * 8 :=
    (bv64_ptr_mul8_step (a := 8) rfl bandEnt rfl).symm
  refine ⟨(ws.drop 8).take b, (ws.drop (8 + b)).take b,
    array64 base (ws.take 8) ⋆
      array64 (base + BitVec.ofNat 64 (8 * (8 + 2 * b))) (ws.drop (8 + 2 * b)),
    by simp only [List.length_take, List.length_drop]; omega,
    by simp only [List.length_take, List.length_drop]; omega, ?_, ?_⟩
  · rw [array64_split_at base ws 8 (by omega),
      array64_split_add base (ws.drop 8) 8 b (by simp only [List.length_drop]; omega),
      List.drop_drop,
      array64_split_add base (ws.drop (8 + b)) (8 + b) b (by simp only [List.length_drop]; omega),
      List.drop_drop, show 8 + b + b = 8 + 2 * b by omega, hlAddr, hmAddr]; fperm
  · intro l' m' hl' hm'
    refine ⟨ws.take 8 ++ l' ++ m' ++ ws.drop (8 + 2 * b),
      by simp only [List.length_append, List.length_take, List.length_drop, hl', hm']; omega, ?_⟩
    repeat rw [array64_append]
    simp only [List.length_append, List.length_take, hl', hm', show min 8 ws.length = 8 by omega]
    rw [show 8 + bandEnt.toNat + bandEnt.toNat = 8 + 2 * b by omega, hlAddr, hmAddr]; fperm

private theorem inv_of_mem3 {p1 p2 p3 : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {a1 a2 a3 : List (BitVec 64)}
    (hm : (array64 p1 a1 ⋆ (array64 p2 a2 ⋆ (array64 p3 a3 ⋆ R))) m)
    (h1 : a1.length = n) (h2 : a2.length = n) (h3 : a3.length = n) :
    ∃ x1 x2 x3 : List (BitVec 64), x1.length = n ∧ x2.length = n ∧ x3.length = n ∧
      (array64 p1 x1 ⋆ (array64 p2 x2 ⋆ (array64 p3 x3 ⋆ R))) m :=
  ⟨a1, a2, a3, h1, h2, h3, hm⟩

private theorem pack_nmn_bits {nBV fmBV nbBV : BitVec 64}
    (hn : nBV.toNat < 2 ^ 32) (hfm : fmBV.toNat ≤ 32) (hnb : nbBV.toNat ≤ 3) :
    let nmn := nBV ||| (fmBV <<< (32 : Nat)) ||| (nbBV <<< (40 : Nat))
    (nmn &&& 0xFFFFFFFF#64).toNat = nBV.toNat ∧
    ((nmn >>> 32#64) &&& 255#64).toNat = fmBV.toNat ∧
    ((nmn >>> 40#64) &&& 255#64).toNat = nbBV.toNat := by
  have h1 : (nBV ||| (fmBV <<< (32 : Nat)) ||| (nbBV <<< (40 : Nat))) &&& 0xFFFFFFFF#64 = nBV := by
    ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_shiftLeft,
      bv64_mask32_bit i hi]
    by_cases h32 : i < 32
    · simp [h32, show i < 40 by omega]
    · simp [h32, bv64_bit_zero_of_lt nBV 32 i hi hn (by omega)]
  have h2 : ((nBV ||| (fmBV <<< (32 : Nat)) ||| (nbBV <<< (40 : Nat))) >>> (32 : Nat)) &&& 255#64 =
      fmBV := by
    ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_ushiftRight, bv64_mask8_bit i hi]
    by_cases h8 : i < 8
    · rw [decide_eq_true h8, Bool.and_true, BitVec.getLsbD_eq_getElem (by omega)]
      simp [BitVec.getElem_or, BitVec.getElem_shiftLeft,
        bv64_bit_zero_of_lt nBV 32 (32 + i) (by omega) hn (by omega),
        show ¬(32 + i < 32) by omega, show 32 + i < 40 by omega]
    · simp [h8, bv64_bit_zero_of_lt fmBV 8 i hi (by omega) (by omega)]
  have h3 : ((nBV ||| (fmBV <<< (32 : Nat)) ||| (nbBV <<< (40 : Nat))) >>> (40 : Nat)) &&& 255#64 =
      nbBV := by
    ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_ushiftRight, bv64_mask8_bit i hi]
    by_cases h8 : i < 8
    · rw [decide_eq_true h8, Bool.and_true, BitVec.getLsbD_eq_getElem (by omega)]
      simp [BitVec.getElem_or, BitVec.getElem_shiftLeft,
        bv64_bit_zero_of_lt nBV 32 (40 + i) (by omega) hn (by omega),
        bv64_bit_zero_of_lt fmBV 8 (40 + i - 32) (by omega) (by omega) (by omega),
        show ¬(40 + i < 32) by omega, show ¬(40 + i < 40) by omega]
    · simp [h8, bv64_bit_zero_of_lt nbBV 8 i hi (by omega) (by omega)]
  exact ⟨congrArg BitVec.toNat h1, congrArg BitVec.toNat h2, congrArg BitVec.toNat h3⟩

private theorem pack_cap_flags_lo32 {nBV spFl shFl : BitVec 64} (hn : nBV.toNat < 2 ^ 32) :
    ((nBV ||| (spFl <<< (32 : Nat)) ||| (shFl <<< (33 : Nat))) &&& 0xFFFFFFFF#64).toNat =
      nBV.toNat := by
  have h1 : (nBV ||| (spFl <<< (32 : Nat)) ||| (shFl <<< (33 : Nat))) &&& 0xFFFFFFFF#64 = nBV := by
    ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_shiftLeft,
      bv64_mask32_bit i hi]
    by_cases h32 : i < 32
    · simp [h32, show i < 33 by omega]
    · simp [h32, bv64_bit_zero_of_lt nBV 32 i hi hn (by omega)]
  exact congrArg BitVec.toNat h1

private theorem call_form_normal_chol {Γ : Env} {bs : List Ty} {Q : Post bs} {X : XPost}
    (hChol : Γ.Has "bwen_sc_form_normal_and_chol" bwenScFormNormalAndCholSpec)
    {fPtr wPtr nmn delta mPtr lPtr : BitVec 64} {fws wws mws lws : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [.bool] → Expr Val Cont bs} {n mv nblk : Nat}
    (hnEq : (nmn &&& 0xFFFFFFFF#64).toNat = n) (hmvEq : ((nmn >>> 32#64) &&& 255#64).toNat = mv)
    (hnbEq : ((nmn >>> 40#64) &&& 255#64).toNat = nblk)
    (hfL : nblk * (n * (2 * mv + 1)) ≤ fws.length) (hwL : nblk * n ≤ wws.length)
    (hmL : (min (n - 1) (2 * mv) + 1) * n ≤ mws.length)
    (hlL : (min (n - 1) (2 * mv) + 1) * n ≤ lws.length)
    (hm : (array64 mPtr mws ⋆ array64 lPtr lws ⋆ array64 fPtr fws ⋆ array64 wPtr wws ⋆ R) m)
    (hk : ∀ (ok : Bool) (mws' lws' : List (BitVec 64)) (m' : Mem 64),
      mws'.length = mws.length → lws'.length = lws.length →
      (array64 mPtr mws' ⋆ array64 lPtr lws' ⋆ array64 fPtr fws ⋆ array64 wPtr wws ⋆ R) m' →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call («as» := [i64, i64, i64, f64, i64, i64]) "bwen_sc_form_normal_and_chol"
      (Arg.var fPtr, Arg.var wPtr, Arg.var nmn, Arg.var delta, Arg.var mPtr, Arg.var lPtr, ()) k)
      m := by
  refine head_wp_call (vs := (fPtr, wPtr, nmn, delta, mPtr, lPtr, ())) rfl
    (hChol _ m _ X ⟨fun _ => hk false mws lws m rfl rfl hm, fun _ _ _ _ _ _ _ _ _ => ?_⟩)
  rw [hnEq, hmvEq, hnbEq]; exact ⟨fws, wws, mws, lws, R, hm, hfL, hwL, hmL, hlL, hk⟩

private theorem build_id_wr_hdr_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (C : BuildCtx) {sigmaCap cflags csize : BitVec 64} {mi : Mem 64}
    (hSpc8 : 8 ≤ C.spc1Len) (hStI : BuildSplitState C mi) (hQ : BuildPost C Q) :
    wp Γ Q X (buildIdWrHdrSub C.spc1Ptr C.spc1LenPtr C.nBV sigmaCap cflags csize) mi := by
  unfold buildIdWrHdrSub
  obtain ⟨len', hdr, F, _, hmH, hRej⟩ := focus_spc1_hdr hSpc8 hStI
  sym =>
    fsteps
    tactic =>
      rename_i hmFin
      exact buildSplitState_to_state
        (hRej csize spc1WireMagic spc1WireVersion C.nBV 0#64 cflags r 0#64 csize _
          (sep_cast hmFin (by fperm)))

private theorem build_identity_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hCondSz : Γ.Has "bwen_sc_cond_bytes_size" bwenScCondBytesSizeSpec)
    (C : BuildCtx) {sigmaCap : BitVec 64} {mem : Mem 64}
    (hSt : BuildSplitState C mem) (hQ : BuildPost C Q) :
    wp Γ Q X (buildIdentitySub C.spc1Ptr C.spc1LenPtr C.nBV sigmaCap C.sigEffPtr C.maskPtr)
      mem := by
  unfold buildIdentitySub
  have hFalse : Q (false, ()) mem := buildPost_of_split hQ false hSt
  have hSpcId := spc1_has_id C; have hnMax := C.hnMax; unfold bwenMaxDim at hnMax
  obtain ⟨len', spc1Ws, sigW, maskW, rnW, wW, tmpW, normsW, fW, F0, hspcL, h7, h8, h9, h10, h11,
    h12, h13, hm, hBack⟩ := hSt.focus_core
  let Rrest : Mem 64 → Prop := array64 C.probPtr C.pws ⋆ array64 C.cfgPtr C.cws ⋆
    array64 C.rnPtr rnW ⋆ array64 C.wStackPtr wW ⋆ array64 C.tmpNPtr tmpW ⋆
    array64 C.normsPtr normsW ⋆ array64 C.fStackPtr fW ⋆ F0
  sym =>
    fsteps_nogrp; fcall hCondSz; fsteps_nogrp
    · tactic => exact hFalse
    · ftactic =>
      let lPtr := C.spc1Ptr + 64; let wPtr := C.spc1Ptr + 64 + C.nBV * 8
      let mPtr := C.spc1Ptr + 64 + 2 * C.nBV * 8
      have hlAddr : C.spc1Ptr + BitVec.ofNat 64 (8 * 8) = lPtr := rfl
      have hwAddr : C.spc1Ptr + BitVec.ofNat 64 (8 * (8 + C.n)) = wPtr := by
        dsimp only [wPtr]; exact (bv64_ptr_mul8_step (a := 8) rfl C.nBV rfl).symm
      have hmAddr : C.spc1Ptr + BitVec.ofNat 64 (8 * (8 + 2 * C.n)) = mPtr := by
        dsimp only [mPtr]
        have h2n : ((2 : BitVec 64) * C.nBV).toNat = 2 * C.n :=
          bv64_mul_small (by change 2 * C.n < 2 ^ 64; unfold BuildCtx.n; omega)
        exact (bv64_ptr_mul8_step (a := 8) rfl ((2 : BitVec 64) * C.nBV) h2n).symm
      have hSpcSp := spc1_split_id (base := C.spc1Ptr) (ws := spc1Ws) (n := C.n) (by omega)
      rw [hlAddr, hwAddr, hmAddr] at hSpcSp
      let hdrWs := spc1Ws.take 8; let lWs0 := (spc1Ws.drop 8).take C.n
      let wWs0 := (spc1Ws.drop (8 + C.n)).take C.n; let mWs0 := (spc1Ws.drop (8 + 2 * C.n)).take C.n
      let tWs := spc1Ws.drop (8 + 3 * C.n)
      have hLs : hdrWs.length = 8 ∧ lWs0.length = C.n ∧ wWs0.length = C.n ∧ mWs0.length = C.n ∧
          tWs.length = C.spc1Len - (8 + 3 * C.n) := by
        simp only [hdrWs, lWs0, wWs0, mWs0, tWs, List.length_take, List.length_drop]; omega
      let Rloc : Mem 64 → Prop := cell64 C.spc1LenPtr len' ⋆ array64 C.spc1Ptr hdrWs ⋆
        array64 (C.spc1Ptr + BitVec.ofNat 64 (8 * (8 + 3 * C.n))) tWs ⋆ Rrest
      have hmInit : (array64 wPtr wWs0 ⋆ (array64 mPtr mWs0 ⋆ (array64 lPtr lWs0 ⋆
          (array64 C.sigEffPtr sigW ⋆ (array64 C.maskPtr maskW ⋆ Rloc))))) mem := by
        rw [hSpcSp] at hm
        exact sep_cast hm (by dsimp only [Rloc, Rrest, hdrWs, lWs0, wWs0, mWs0, tWs]; fperm)
      clear hm
      sym =>
        floop_inv (inv := fun (i, ()) mi => i.toNat ≤ C.n ∧ ∃ wWs mWs lWs : List (BitVec 64),
            wWs.length = C.n ∧ mWs.length = C.n ∧ lWs.length = C.n ∧
            (array64 wPtr wWs ⋆ (array64 mPtr mWs ⋆ (array64 lPtr lWs ⋆
              (array64 C.sigEffPtr sigW ⋆ (array64 C.maskPtr maskW ⋆ Rloc))))) mi)
          (μ := fun (i, ()) => C.n - i.toNat)
        · fjump; tactic =>
            exact ⟨by change 0 ≤ C.n; omega, wWs0, mWs0, lWs0, hLs.2.2.1, hLs.2.2.2.1, hLs.2.1,
              hmInit⟩
        · ftactic =>
          rename_i mi ihi hiLe wWs mWs lWs hwL hmL hlL hmi; have hnDef : C.n = C.nBV.toNat := rfl
          sym =>
            fsteps_nogrp
            · tactic => have hiInc := bv64_add1_toNat i (by omega); rw [hiInc]; omega
            · tactic =>
              have hiInc := bv64_add1_toNat i (by omega)
              exact ⟨by rw [hiInc]; omega,
                inv_of_mem3 (by assumption) (by omega) (by omega) (by omega)⟩
            · ftactic =>
              have hJ := spc1_join_id (base := C.spc1Ptr) hdrWs lWs wWs mWs tWs hLs.1 hlL hwL hmL
              rw [hlAddr, hwAddr, hmAddr] at hJ
              refine build_id_wr_hdr_wp C (by omega)
                (hBack len' (hdrWs ++ lWs ++ wWs ++ mWs ++ tWs) sigW maskW rnW wW tmpW normsW fW mi
                  (by simp only [List.length_append, hLs.1, hlL, hwL, hmL, hLs.2.2.2.2]; omega)
                  h7 h8 h9 h10 h11 h12 h13 ?_) hQ
              rw [← hJ]; exact sep_cast hmi (by dsimp only [Rloc, Rrest]; fperm)

private theorem build_pres_wr_hdr_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (C : BuildCtx) {outB csize : BitVec 64} {mJ : Mem 64}
    (hSpc8 : 8 ≤ C.spc1Len) (hStJ : BuildSplitState C mJ) (hQ : BuildPost C Q) :
    wp Γ Q X (buildPresWrHdrSub C.spc1Ptr C.spc1LenPtr C.nBV outB csize) mJ := by
  unfold buildPresWrHdrSub
  obtain ⟨len', hdr, F, _, hmWr, hRej⟩ := focus_spc1_hdr hSpc8 hStJ
  sym =>
    fsteps
    tactic =>
      rename_i hmFin
      exact buildSplitState_to_state
        (hRej csize spc1WireMagic spc1WireVersion C.nBV outB 2#64 0#64 0#64 csize _
          (sep_cast hmFin (by fperm)))

private theorem build_pres_post_c_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSort : Γ.Has "bwen_sc_sort_f64" bwenScSortF64Spec)
    {pBV normsPtr bandEnt lOutPtr mOutPtr ns iEnd : BitVec 64} {Jp : Tup Cont [[i64]]}
    {lWs0 mWs0 n0W n1W : List (BitVec 64)} {Rloc : Mem 64 → Prop} {mc : Mem 64}
    (hpMax : pBV.toNat ≤ bwenMaxDim) (hns1 : 1 ≤ ns.toNat) (hnsLe : ns.toNat ≤ pBV.toNat)
    (hbandMax : bandEnt.toNat ≤ 65 * 1048576)
    (hlL0 : lWs0.length = bandEnt.toNat) (hmL0 : mWs0.length = bandEnt.toNat)
    (hn0L : n0W.length = pBV.toNat) (hn1L : n1W.length = pBV.toNat)
    (hmc : (array64 lOutPtr lWs0 ⋆ array64 mOutPtr mWs0 ⋆ array64 normsPtr n0W ⋆
      array64 (normsPtr + pBV * 8) n1W ⋆ Rloc) mc)
    (hDone : ∀ (lW mW n0S n1S : List (BitVec 64)) (mF : Mem 64),
      lW.length = bandEnt.toNat → mW.length = bandEnt.toNat →
      n0S.length = pBV.toNat → n1S.length = pBV.toNat →
      (array64 lOutPtr lW ⋆ array64 mOutPtr mW ⋆ array64 normsPtr n0S ⋆
        array64 (normsPtr + pBV * 8) n1S ⋆ Rloc) mF → Jp.fst (iEnd, ()) mF) :
    wp Γ Q X (buildPresPostCSub pBV normsPtr bandEnt lOutPtr mOutPtr Jp ns iEnd) mc := by
  unfold buildPresPostCSub; unfold bwenMaxDim at hpMax; have h1 : (1 : BitVec 64).toNat = 1 := rfl
  refine call_sort_f64_prefix hSort (ws := n0W) (by unfold bwenMaxDim; omega) (by omega)
    (sep_cast hmc (by fperm)) fun n0S m1 hn0SL hm1 => ?_
  sym =>
    fsteps_nogrp
    ftactic =>
      refine call_sort_f64_prefix hSort (ws := n1W) (by unfold bwenMaxDim; omega) (by omega)
        (sep_cast hm1 (by fperm)) fun n1S m2 hn1SL hm2 => ?_
      have hmid : (ns >>> (1 : Nat)).toNat = ns.toNat / 2 := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have hmedB : ns.toNat / 2 < n0S.length ∧ ns.toNat / 2 < n1S.length := by omega
      have hnsNe0 : ns ≠ 0#64 := fun h => by rw [h] at hns1; exact absurd hns1 (by decide)
      have hEvenSub : (ns &&& (1 : BitVec 64)) ≠ (1 : BitVec 64) →
          (ns >>> (1 : Nat) - (1 : BitVec 64)).toNat = ns.toNat / 2 - 1 ∧ 1 ≤ ns.toNat / 2 := by
        intro hne
        have hodd : (ns &&& (1 : BitVec 64)).toNat ≠ 1 := fun heq => hne (BitVec.eq_of_toNat_eq heq)
        rw [BitVec.toNat_and, h1, Nat.and_one_is_mod] at hodd
        exact ⟨by rw [bv64_sub_small (by omega), hmid, h1], by omega⟩
      sym =>
        fjoin_same (fun (_ : BitVec 64) => True)
        · fsteps_nogrp; fjoin_same (fun (_ : BitVec 64) => True)
          · fsteps_nogrp
            fjoin0 (fun mF => ∃ lW mW : List (BitVec 64),
              lW.length = bandEnt.toNat ∧ mW.length = bandEnt.toNat ∧
              (array64 lOutPtr lW ⋆ (array64 mOutPtr mW ⋆
                (array64 normsPtr n0S ⋆ array64 (normsPtr + pBV * 8) n1S ⋆ Rloc))) mF)
            · ftactic =>
              rename_i mF lW mW hlW hmW hmF
              exact hDone lW mW n0S n1S mF hlW hmW (by omega) (by omega) (sep_cast hmF (by fperm))
            · fsteps_nogrp
              · floop_inv
                  (inv := fun (t, ()) mt =>
                    t.toNat ≤ bandEnt.toNat ∧ ∃ lW mW : List (BitVec 64),
                      lW.length = bandEnt.toNat ∧ mW.length = bandEnt.toNat ∧
                      (array64 lOutPtr lW ⋆ (array64 mOutPtr mW ⋆
                        (array64 normsPtr n0S ⋆ array64 (normsPtr + pBV * 8) n1S ⋆ Rloc))) mt)
                  (μ := fun (t, ()) => bandEnt.toNat - t.toNat)
                · fjump
                  tactic =>
                    exact ⟨by change 0 ≤ bandEnt.toNat; omega, lWs0, mWs0, hlL0, hmL0,
                      sep_cast hm2 (by fperm)⟩
                · ftactic =>
                  rename_i mt iht htLe lW mW hlW hmW hmt
                  sym =>
                    fsteps_nogrp
                    · tactic => have htInc := bv64_add1_toNat t (by omega); rw [htInc]; omega
                    · tactic =>
                      have htInc := bv64_add1_toNat t (by omega); rename_i pkM _ hpkM hmNew
                      refine ⟨by rw [htInc]; omega, _, pkM, ?_, ?_,
                        sep_cast hmNew (by fperm)⟩ <;> omega
                    · tactic => exact ⟨lW, mW, hlW, hmW, hmt⟩
              · tactic => exact ⟨lWs0, mWs0, hlL0, hmL0, sep_cast hm2 (by fperm)⟩
              · tactic => exact ⟨lWs0, mWs0, hlL0, hmL0, sep_cast hm2 (by fperm)⟩
          · fsteps_nogrp
            · tactic => trivial
            · ftactic =>
              have ⟨_, _⟩ := hEvenSub (by assumption); sym => fsteps_nogrp; tactic => trivial
        · fsteps_nogrp
          · tactic => trivial
          · ftactic =>
            have ⟨_, _⟩ := hEvenSub (by assumption); sym => fsteps_nogrp; tactic => trivial

private theorem build_pres_scale_and_wr_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSort : Γ.Has "bwen_sc_sort_f64" bwenScSortF64Spec)
    (C : BuildCtx) {iDead outB csize bandEnt lOutPtr mOutPtr : BitVec 64} {mem : Mem 64}
    (houtBLe : outB.toNat ≤ spcMaxBw)
    (houtBMax : ∀ mCap : Nat, C.mBV.toNat ≤ mCap → outB.toNat ≤ 2 * mCap + 16)
    (hbandEq : bandEnt.toNat = (outB.toNat + 1) * C.n)
    (hlOutEq : lOutPtr = C.spc1Ptr + 64) (hmOutEq : mOutPtr = C.spc1Ptr + 64 + bandEnt * 8)
    (hSt : BuildSplitState C mem) (hQ : BuildPost C Q) :
    wp Γ Q X (buildPresScaleAndWrSub C.spc1Ptr C.spc1LenPtr C.nBV C.pBV C.mflags
      C.xInPtr C.normsPtr iDead outB csize bandEnt lOutPtr mOutPtr) mem := by
  unfold buildPresScaleAndWrSub
  have hnDef : C.n = C.nBV.toNat := rfl; have hpDef : C.p = C.pBV.toNat := rfl
  have hn1 := C.hn1; have hnMax := C.hnMax; have hp1 := C.hp1; have hpMax := C.hpMax
  have hSpcB := spc1_has_band C houtBLe houtBMax
  unfold bwenMaxDim at hnMax hpMax; unfold spcMaxBw at houtBLe
  have hbandMax : bandEnt.toNat ≤ 65 * 1048576 := by
    rw [hbandEq]; exact Nat.mul_le_mul (by omega) hnMax
  have h1 : (1 : BitVec 64).toNat = 1 := rfl; have h32 : (32 : BitVec 64).toNat = 32 := rfl
  refine wp_join_group (ts := [i64]) (fun _ mJ => BuildSplitState C mJ)
    (fun _ _ mJ hStJ => build_pres_wr_hdr_wp C (by omega) hStJ hQ) (fun Jp hJp => ?_)
  sym =>
    fsteps_nogrp
    · ftactic =>
      obtain ⟨len', spc1Ws, sigW, maskW, rnW, wW, tmpW, normsW, fW, F0, hspcL, h7, h8, h9, h10, h11,
        h12, h13, hm, hBack⟩ := hSt.focus_core
      obtain ⟨lWs0, mWs0, Fspc, hlL0, hmL0, hSpcSp, hSpcJ⟩ :=
        spc1_band_focus (base := C.spc1Ptr) (bandEnt := bandEnt) (ws := spc1Ws)
          (by rw [hbandEq]; omega)
      rw [← hmOutEq, ← hlOutEq] at hSpcSp
      have hpLen := C.hpLen
      have hProbSp := array64_slice_split C.probPtr C.pws 8 (C.n * C.p)
        (by unfold BuildCtx.n BuildCtx.p; omega)
      rw [← C.hxInPtr] at hProbSp
      let xWs := (C.pws.drop 8).take (C.n * C.p)
      have hxL : xWs.length = C.n * C.p := by
        simp only [xWs, List.length_take, List.length_drop]; unfold BuildCtx.n BuildCtx.p; omega
      let n0Ws0 := normsW.take C.p; let n1Ws0 := normsW.drop C.p
      let norms1Ptr := C.normsPtr + C.pBV * 8
      have hn1Ptr : C.normsPtr + BitVec.ofNat 64 (8 * C.p) = norms1Ptr := by
        dsimp only [norms1Ptr]; rw [bv64_mul8_eq C.pBV rfl]; rfl
      have hNormsSp := array64_split_at C.normsPtr normsW C.p (by omega); rw [hn1Ptr] at hNormsSp
      have hn0L0 : n0Ws0.length = C.p := by simp only [n0Ws0, List.length_take]; omega
      have hn1L0 : n1Ws0.length = C.p := by simp only [n1Ws0, List.length_drop]; omega
      let Rloc : Mem 64 → Prop := array64 C.probPtr (C.pws.take 8) ⋆
        array64 (C.probPtr + BitVec.ofNat 64 (8 * (8 + C.n * C.p))) (C.pws.drop (8 + C.n * C.p)) ⋆
        array64 C.cfgPtr C.cws ⋆ cell64 C.spc1LenPtr len' ⋆ Fspc ⋆ array64 C.sigEffPtr sigW ⋆
        array64 C.maskPtr maskW ⋆ array64 C.rnPtr rnW ⋆ array64 C.wStackPtr wW ⋆
        array64 C.tmpNPtr tmpW ⋆ array64 C.fStackPtr fW ⋆ F0
      have hRejoin : ∀ (lW mW n0W n1W : List (BitVec 64)) (mF : Mem 64),
          lW.length = bandEnt.toNat → mW.length = bandEnt.toNat →
          n0W.length = C.p → n1W.length = C.p →
          (array64 lOutPtr lW ⋆ array64 mOutPtr mW ⋆ array64 C.normsPtr n0W ⋆
            array64 norms1Ptr n1W ⋆ array64 C.xInPtr xWs ⋆ Rloc) mF → BuildSplitState C mF := by
        intro lW mW n0W n1W mF hlW hmW hn0W hn1W hmF
        obtain ⟨spc1Ws', hspcL', hJ1⟩ := hSpcJ lW mW hlW hmW; rw [← hmOutEq, ← hlOutEq] at hJ1
        refine hBack len' spc1Ws' sigW maskW rnW wW tmpW (n0W ++ n1W) fW mF (by omega) h7 h8 h9
          h10 h11 (by rw [List.length_append, hn0W, hn1W]; omega) h13 ?_
        have hJ2 : (array64 C.normsPtr n0W ⋆ array64 norms1Ptr n1W) =
            array64 C.normsPtr (n0W ++ n1W) := by rw [array64_append, hn0W, hn1Ptr]
        rw [← hJ1, ← hJ2, hProbSp]; exact sep_cast hmF (by dsimp only [Rloc, xWs]; fperm)
      have hm0 : (array64 lOutPtr lWs0 ⋆ array64 mOutPtr mWs0 ⋆ array64 C.normsPtr n0Ws0 ⋆
          array64 norms1Ptr n1Ws0 ⋆ array64 C.xInPtr xWs ⋆ Rloc) mem := by
        rw [hSpcSp, hProbSp, hNormsSp] at hm
        exact sep_cast hm (by dsimp only [Rloc, xWs, n0Ws0, n1Ws0]; fperm)
      clear hm
      sym =>
        fjoin_same (fun (ns : BitVec 64) => ns.toNat = min C.p 32)
        · ftactic =>
          rename_i ns hns
          have hns1 : 1 ≤ ns.toNat := by unfold BuildCtx.p at *; omega
          have hnsNe : ns ≠ 0#64 := fun h => by rw [h] at hns1; exact absurd hns1 (by decide)
          sym =>
            fsteps_nogrp
            fjoin_same (fun (st : BitVec 64) =>
              st.toNat = if ns.toNat < C.p then C.p / ns.toNat else 1)
            · ftactic =>
              rename_i st hst
              sym =>
                fsteps_nogrp
                floop_inv
                  (inv := fun (_, c, ()) mc =>
                    c.toNat ≤ ns.toNat ∧
                    ∃ n0W n1W : List (BitVec 64), n0W.length = C.p ∧ n1W.length = C.p ∧
                      (array64 norms1Ptr n1W ⋆ (array64 C.normsPtr n0W ⋆
                        (array64 lOutPtr lWs0 ⋆ array64 mOutPtr mWs0 ⋆
                          array64 C.xInPtr xWs ⋆ Rloc))) mc)
                  (μ := fun (_, c, ()) => ns.toNat - c.toNat)
                · fjump
                  tactic =>
                    exact ⟨by change 0 ≤ ns.toNat; omega, n0Ws0, n1Ws0, hn0L0, hn1L0,
                      sep_cast hm0 (by fperm)⟩
                · ftactic =>
                  rename_i mc ihc hcLe n0W n1W hn0L hn1L hmc
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                      have hcLt : c.toNat < ns.toNat := by assumption
                      have hcInc := bv64_add1_toNat c (by omega)
                      have hcolLt := stride_col_lt hns1 (by omega) hst hcLt
                      obtain ⟨xjWs, Fx, hxjL, hXsp⟩ :=
                        array64_col_focus (base := C.xInPtr) (xs := xWs) (cBV := c) (stBV := st)
                          (nBV := C.nBV) hcolLt rfl C.hpMax C.hnMax
                          (by rw [hxL]; unfold BuildCtx.n BuildCtx.p; omega)
                      let xjPtr := C.xInPtr + c * st * C.nBV * 8
                      let Rx : Mem 64 → Prop := Fx ⋆ Rloc
                      have hmc' : (array64 norms1Ptr n1W ⋆ (array64 C.normsPtr n0W ⋆
                          (array64 lOutPtr lWs0 ⋆ (array64 mOutPtr mWs0 ⋆
                            (array64 xjPtr xjWs ⋆ Rx))))) mc := by
                        rw [hXsp] at hmc; exact sep_cast hmc (by dsimp only [Rx, xjPtr]; fperm)
                      clear hmc
                      sym =>
                        fsteps_nogrp
                        floop_inv
                          (inv := fun (i, _, _, ()) mi => mi = mc ∧ i.toNat ≤ C.n)
                          (μ := fun (i, _, _, ()) => C.n - i.toNat)
                        · fjump; tactic => exact ⟨rfl, by change 0 ≤ C.n; omega⟩
                        · ftactic =>
                          rename_i ihi hiLe
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                              have hiLt : i.toNat < C.n := by omega
                              have hiInc := bv64_add1_toNat i (by omega)
                              have hnm1 : (C.nBV - (1 : BitVec 64)).toNat = C.n - 1 :=
                                bv64_sub_small (by omega)
                              have hnm1i : (C.nBV - (1 : BitVec 64) - i).toNat =
                                  C.n - 1 - i.toNat := by
                                rw [bv64_sub_small (by rw [hnm1]; omega), hnm1]
                              sym =>
                                fsteps_nogrp
                                fjoin_same (fun (dm : BitVec 64) =>
                                  dm.toNat ≤ outB.toNat ∧ dm.toNat ≤ C.n - 1 - i.toNat)
                                · ftactic =>
                                  rename_i dm hdm1 hdm2
                                  sym =>
                                    fsteps_nogrp
                                    floop_inv
                                      (inv := fun (_, d, ()) md => md = mc ∧ d.toNat ≤ dm.toNat + 1)
                                      (μ := fun (_, d, ()) => dm.toNat + 1 - d.toNat)
                                    · fjump
                                      tactic => exact ⟨rfl, by change 0 ≤ dm.toNat + 1; omega⟩
                                    · ftactic =>
                                      rename_i ihd hdLe; sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                          have hdLeDm : d.toNat ≤ dm.toNat := by assumption
                                          have hdInc := bv64_add1_toNat d (by omega)
                                          have hdnLe : d.toNat * C.n ≤ 64 * 1048576 :=
                                            Nat.mul_le_mul (by omega) hnMax
                                          have hdn : (d * C.nBV).toNat = d.toNat * C.n :=
                                            bv64_mul_small (by rw [← hnDef]; omega)
                                          have hdni : (d * C.nBV + i).toNat =
                                              d.toNat * C.n + i.toNat := by
                                            rw [bv64_add_small (by rw [hdn]; omega), hdn]
                                          have hidxLt : d.toNat * C.n + i.toNat < lWs0.length := by
                                            have hm1 := Nat.mul_le_mul_right C.n
                                              (by omega : d.toNat + 1 ≤ outB.toNat + 1)
                                            rw [Nat.succ_mul] at hm1; rw [hlL0, hbandEq]; omega
                                          have hid : (i + d).toNat = i.toNat + d.toNat :=
                                            bv64_add_small (by omega)
                                          sym =>
                                            fsteps_nogrp; all_goals tactic =>
                                              first | (rw [hdInc]; omega)
                                                    | exact ⟨rfl, by rw [hdInc]; omega⟩
                                        · tactic => rw [hiInc]; omega
                                        · tactic => exact ⟨rfl, by rw [hiInc]; omega⟩
                                · fsteps_nogrp; all_goals tactic => omega
                            · tactic => rw [hcInc]; omega
                            · tactic =>
                              rename_i pk0 _ hpk0 _ _ _ pk1 _ hpk1 hmN
                              refine ⟨by rw [hcInc]; omega, pk0, pk1, by omega, by omega, ?_⟩
                              rw [hXsp]; exact sep_cast hmN (by dsimp only [Rx, xjPtr]; fperm)
                    · ftactic =>
                      exact build_pres_post_c_wp hSort C.hpMax hns1
                        (by dsimp only; rw [← hpDef]; omega) hbandMax hlL0 hmL0 hn0L hn1L
                        (sep_cast hmc (by fperm))
                        fun lW mW n0S n1S mF hlW hmW hn0S hn1S hmF =>
                          hJp _ mF (hRejoin lW mW n0S n1S mF hlW hmW hn0S hn1S
                            (sep_cast hmF (by fperm)))
            · fsteps_nogrp
              · tactic => rw [BitVec.toNat_udiv, ite_eq_left (by unfold BuildCtx.p; omega)]; rfl
              · tactic => rw [ite_eq_right (by unfold BuildCtx.p; omega)]; exact h1
        · fsteps_nogrp; all_goals tactic => unfold BuildCtx.p; omega
    · tactic => exact hSt

private theorem build_post_mode_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hCondSz : Γ.Has "bwen_sc_cond_bytes_size" bwenScCondBytesSizeSpec)
    (hSort : Γ.Has "bwen_sc_sort_f64" bwenScSortF64Spec)
    (hChol : Γ.Has "bwen_sc_form_normal_and_chol" bwenScFormNormalAndCholSpec)
    (C : BuildCtx) {delta iDead nblkBV filtMBV : BitVec 64} {mem : Mem 64}
    (hnb3 : nblkBV.toNat ≤ 3) (hfmLe : filtMBV.toNat ≤ 32)
    (hfmMc : filtMBV.toNat ≤ C.mc)
    (hfmCap : ∀ mCap : Nat, C.mBV.toNat ≤ mCap → 2 * filtMBV.toNat ≤ 2 * mCap + 16)
    (hSt : BuildSplitState C mem) (hQ : BuildPost C Q) :
    wp Γ Q X (buildPostModeSub C.spc1Ptr C.spc1LenPtr C.nBV C.pBV C.mflags delta
      C.xInPtr C.wStackPtr C.normsPtr C.fStackPtr iDead nblkBV filtMBV) mem := by
  unfold buildPostModeSub
  have hn1 := C.hn1; have hnMax := C.hnMax; unfold bwenMaxDim at hnMax
  have hFalse : Q (false, ()) mem := buildPost_of_split hQ false hSt
  have hnm1 : (C.nBV - (1 : BitVec 64)).toNat = C.n - 1 :=
    bv64_sub_small (by change 1 ≤ C.nBV.toNat; omega)
  have h2fm : ((2 : BitVec 64) * filtMBV).toNat = 2 * filtMBV.toNat :=
    bv64_mul_small (by change 2 * filtMBV.toNat < 2 ^ 64; omega)
  sym =>
    fsteps_nogrp
    fjoin_same (fun (outB : BitVec 64) => outB.toNat = min (C.n - 1) (2 * filtMBV.toNat))
    · ftactic =>
      rename_i outB houtB
      have houtBLe : outB.toNat ≤ spcMaxBw := by unfold spcMaxBw; omega
      have houtBMax : ∀ mCap : Nat, C.mBV.toNat ≤ mCap → outB.toNat ≤ 2 * mCap + 16 :=
        fun mCap hm => by have := hfmCap mCap hm; omega
      have hSpcB := spc1_has_band C houtBLe houtBMax
      sym =>
        fcall hCondSz; rename_i csize; fsteps_nogrp
        · tactic => exact hFalse
        · ftactic =>
          have hob1 := bv64_add1_toNat outB (by unfold spcMaxBw at houtBLe; omega)
          have hbandEq : ((outB + (1 : BitVec 64)) * C.nBV).toNat = (outB.toNat + 1) * C.n := by
            have hmul : (outB.toNat + 1) * C.n ≤ 65 * 1048576 :=
              Nat.mul_le_mul (by unfold spcMaxBw at houtBLe; omega) hnMax
            have hlt : (outB + (1 : BitVec 64)).toNat * C.nBV.toNat < 2 ^ 64 := by
              rw [hob1]; change (outB.toNat + 1) * C.n < 2 ^ 64; omega
            rw [bv64_mul_small hlt, hob1]; rfl
          obtain ⟨len', spc1Ws, sigW, maskW, rnW, wW, tmpW, normsW, fW, F0, hspcL, h7, h8, h9, h10,
            h11, h12, h13, hm, hBack⟩ := hSt.focus_core
          let bandEnt := (outB + (1 : BitVec 64)) * C.nBV
          let lOutPtr := C.spc1Ptr + 64; let mOutPtr := C.spc1Ptr + 64 + bandEnt * 8
          obtain ⟨lWs0, mWs0, Fspc, hlL0, hmL0, hSpcSp, hSpcJ⟩ :=
            spc1_band_focus (base := C.spc1Ptr) (bandEnt := bandEnt) (ws := spc1Ws)
              (by rw [hbandEq]; omega)
          let Rchol : Mem 64 → Prop := array64 C.probPtr C.pws ⋆ array64 C.cfgPtr C.cws ⋆
            cell64 C.spc1LenPtr len' ⋆ Fspc ⋆ array64 C.sigEffPtr sigW ⋆ array64 C.maskPtr maskW ⋆
            array64 C.rnPtr rnW ⋆ array64 C.tmpNPtr tmpW ⋆ array64 C.normsPtr normsW ⋆ F0
          have hmChol : (array64 mOutPtr mWs0 ⋆ array64 lOutPtr lWs0 ⋆
              array64 C.fStackPtr fW ⋆ array64 C.wStackPtr wW ⋆ Rchol) mem := by
            rw [hSpcSp] at hm; exact sep_cast hm (by dsimp only [Rchol, lOutPtr, mOutPtr]; fperm)
          have hpk := pack_nmn_bits (nBV := C.nBV) (fmBV := filtMBV) (nbBV := nblkBV)
            (by omega) hfmLe hnb3
          have hfGe : nblkBV.toNat * (C.n * (2 * filtMBV.toNat + 1)) ≤ fW.length := by
            rw [h13]; unfold BuildCtx.fLen BuildCtx.wMax
            have h1 := Nat.mul_le_mul_left C.n (by omega : 2 * filtMBV.toNat + 1 ≤ 2 * C.mc + 1)
            have h2 := Nat.mul_le_mul hnb3 h1; rw [Nat.mul_assoc]; exact h2
          have hwGe : nblkBV.toNat * C.n ≤ wW.length := by
            rw [h10]; exact Nat.mul_le_mul_right C.n hnb3
          sym =>
            fsteps_nogrp; ftactic =>
              refine call_form_normal_chol hChol hpk.1 hpk.2.1 hpk.2.2 hfGe hwGe
                (by rw [hmL0, hbandEq, houtB]; exact Nat.le_refl _)
                (by rw [hlL0, hbandEq, houtB]; exact Nat.le_refl _) hmChol
                fun ok mWs' lWs' m1 hmL' hlL' hm1 => ?_
              obtain ⟨spc1Ws', hspcL', hJ⟩ := hSpcJ lWs' mWs' (by omega) (by omega)
              have hSt1 : BuildSplitState C m1 := by
                refine hBack len' spc1Ws' sigW maskW rnW wW tmpW normsW fW m1 (by omega) h7 h8 h9
                  h10 h11 h12 h13 ?_
                rw [← hJ]; exact sep_cast hm1 (by dsimp only [Rchol, lOutPtr, mOutPtr]; fperm)
              cases ok
              · sym => fsteps; tactic => exact buildPost_of_split hQ false hSt1
              · sym => fstep; tactic =>
                  exact build_pres_scale_and_wr_wp hSort C houtBLe houtBMax hbandEq rfl rfl hSt1 hQ
    · fsteps_nogrp; all_goals tactic => unfold BuildCtx.n at *; omega

private theorem build_non_id_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (E : BuildCalleeEnv Γ) (C : BuildCtx) {alpha delta iDead effMode : BitVec 64} {sharpB : Bool}
    {mem : Mem 64} (hSt : BuildSplitState C mem) (hQ : BuildPost C Q) :
    wp Γ Q X (buildNonIdSub C.spc1Ptr C.spc1LenPtr C.scrPtr C.nBV C.pBV C.mflags alpha delta
      C.mBV C.degBV C.arQBV C.gridIn C.xInPtr C.k012Ptr C.extPtr C.arAPtr C.arIvPtr C.sxPtr
      C.snPtr C.sigEffPtr C.rnPtr C.wStackPtr C.normsPtr C.fStackPtr sharpB iDead C.maskPtr
      effMode) mem := by
  unfold buildNonIdSub
  refine wp_join_group (ts := [i64, i64, i64])
    (fun (_, nblk, filtM, ()) mJ =>
      nblk.toNat ≤ 3 ∧ filtM.toNat ≤ 32 ∧ filtM.toNat ≤ C.mc ∧
      (∀ mCap : Nat, C.mBV.toNat ≤ mCap → 2 * filtM.toNat ≤ 2 * mCap + 16) ∧
      BuildSplitState C mJ)
    (fun _ (_, nblk, filtM, ()) mJ ⟨hnb3, hfm32, hfmMc, hfmCap, hStJ⟩ =>
      build_post_mode_wp E.hCondSz E.hSort E.hChol C hnb3 hfm32 hfmMc hfmCap hStJ hQ)
    (fun Jm hJm => ?_)
  have harQLe := C.harQLe; have hmLe := C.hmLe
  refine wp_join_group (ts := []) (fun _ mA => BuildSplitState C mA)
    (fun _ _ mA hStA => build_ar8_wp E.hAR C hStA hQ fun iV m' hSt' =>
      hJm (iV, 1#64, C.arQBV, ()) m' ⟨by decide, by omega, by unfold BuildCtx.mc; omega,
        fun _ _ => by omega, hSt'⟩)
    (fun Ja hJa => ?_)
  sym =>
    fsteps_nogrp
    · tactic => exact hSt
    · fjoin0 (fun mB => BuildSplitState C mB)
      · ftactic =>
        rename_i mB hStB
        refine wp_join_group (ts := [i64, i64, i64])
          (fun (_, nblk, filtM, ()) mJ =>
            nblk.toNat ≤ 3 ∧ filtM.toNat ≤ 32 ∧ filtM.toNat ≤ C.mc ∧
            (∀ mCap : Nat, C.mBV.toNat ≤ mCap → 2 * filtM.toNat ≤ 2 * mCap + 16) ∧
            BuildSplitState C mJ)
          (fun _ (iV, nblk, filtM, ()) mJ hInv => hJm (iV, nblk, filtM, ()) mJ hInv)
          (fun Jf hJf => ?_)
        sym =>
          fsteps_nogrp
          · tactic =>
            exact build_ar8_ms_wp E.hSmooth E.hExtrap E.hComp E.hAR C hStB hQ
              fun iV fm m' hfm32 hfmMc hfmCap hSt' =>
                hJf (iV, 1#64, fm, ()) m' ⟨by decide, hfm32, hfmMc, hfmCap, hSt'⟩
          · tactic =>
            exact build_ms012_wp E.hSinCos E.hSort E.hDeriv E.hExtrap E.hComp E.hCVar C hStB hQ
              fun iV m' hSt' =>
                hJf (iV, 3#64, C.mBV, ()) m' ⟨by decide, hmLe, by unfold BuildCtx.mc; omega,
                  fun _ hm => by omega, hSt'⟩
      · fsteps_nogrp; all_goals tactic => exact hSt

private theorem build_mode_dispatch_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (E : BuildCalleeEnv Γ) (C : BuildCtx) {alpha sigmaCap delta iDead effMode : BitVec 64}
    {sharpB : Bool} {mem : Mem 64} (hSt : BuildSplitState C mem) (hQ : BuildPost C Q) :
    wp Γ Q X (buildModeDispatchSub C.spc1Ptr C.spc1LenPtr C.scrPtr C.nBV C.pBV C.mflags alpha
      sigmaCap delta C.mBV C.degBV C.arQBV C.gridIn C.xInPtr C.k012Ptr C.extPtr C.arAPtr
      C.arIvPtr C.sxPtr C.snPtr C.sigEffPtr C.rnPtr C.wStackPtr C.normsPtr C.fStackPtr
      sharpB iDead C.maskPtr effMode) mem := by
  unfold buildModeDispatchSub
  refine wp_join_group (ts := []) (fun _ mI => BuildSplitState C mI)
    (fun _ _ mI hStI => build_identity_wp E.hCondSz C hStI hQ) (fun Ji hJi => ?_)
  sym =>
    fsteps_nogrp
    · tactic => exact hSt
    · tactic => exact hSt
    · ftactic =>
      refine wp_join_group (ts := []) (fun _ mN => BuildSplitState C mN)
        (fun _ _ mN hStN => build_non_id_wp E C hStN hQ) (fun Jn hJn => ?_)
      sym => fsteps_nogrp; all_goals tactic => exact hSt

private theorem build_post_cap_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (E : BuildCalleeEnv Γ) (C : BuildCtx) {mode alpha sigmaCap delta iDead : BitVec 64}
    {sharpB : Bool} {mem : Mem 64}
    (hMaskEq : C.sigEffPtr + C.nBV * 8 = C.maskPtr)
    (hSt : BuildSplitState C mem) (hQ : BuildPost C Q) :
    wp Γ Q X (buildPostCapSub C.spc1Ptr C.spc1LenPtr C.scrPtr C.nBV C.pBV C.mflags mode
      C.nDarkBV alpha sigmaCap delta C.mBV C.degBV C.arQBV C.rnIn C.darkIn C.gridIn C.xInPtr
      C.k012Ptr C.extPtr C.arAPtr C.arIvPtr C.sxPtr C.snPtr C.sigEffPtr C.rnPtr C.wStackPtr
      C.normsPtr C.fStackPtr sharpB iDead) mem := by
  unfold buildPostCapSub
  sym =>
    fsteps_nogrp; fjoin_same (fun (_ : Bool) => True)
    · fsteps_nogrp; fjoin_same (fun (_ : BitVec 64) => True)
      · tactic => rw [hMaskEq]; exact build_mode_dispatch_wp E C hSt hQ
      · fsteps; all_goals tactic => trivial
    · fsteps; all_goals tactic => trivial

private theorem call_sharp_and_psd {Γ : Env} {bs : List Ty} {Q : Post bs} {X : XPost}
    (hSharp : Γ.Has "bwen_sc_sharp_and_psd" bwenScSharpAndPsdSpec)
    (C : BuildCtx) {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont bs}
    (hSt : BuildSplitState C m)
    (hk : ∀ (rc : BitVec 64) (m' : Mem 64), BuildSplitState C m' → wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call («as» := [i64, i64, i64, i64]) "bwen_sc_sharp_and_psd"
      (Arg.var C.xInPtr, Arg.var C.nBV, Arg.var C.pBV, Arg.var C.sxPtr, ()) k) m := by
  rcases hSt with ⟨len', spc1Ws, smallW, k012W, extW, araW, arivW, sxW, snW, sigW, maskW, rnW,
    wW, tmpW, normsW, fW, tailW, hspcL, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, hm⟩
  have hPsp := array64_slice_split C.probPtr C.pws 8 (C.n * C.p)
    (by have := C.hpLen; unfold BuildCtx.n BuildCtx.p; omega)
  rw [← C.hxInPtr] at hPsp
  let xWs := (C.pws.drop 8).take (C.n * C.p)
  let Rsh : Mem 64 → Prop :=
    array64 C.probPtr (C.pws.take 8) ⋆
      array64 (C.probPtr + BitVec.ofNat 64 (8 * (8 + C.n * C.p))) (C.pws.drop (8 + C.n * C.p)) ⋆
      array64 C.cfgPtr C.cws ⋆ cell64 C.spc1LenPtr len' ⋆ array64 C.spc1Ptr spc1Ws ⋆
      array64 C.scrPtr smallW ⋆ array64 C.k012Ptr k012W ⋆ array64 C.extPtr extW ⋆
      array64 C.arAPtr araW ⋆ array64 C.arIvPtr arivW ⋆ array64 C.snPtr snW ⋆
      array64 C.sigEffPtr sigW ⋆ array64 C.maskPtr maskW ⋆ array64 C.rnPtr rnW ⋆
      array64 C.wStackPtr wW ⋆ array64 C.tmpNPtr tmpW ⋆ array64 C.normsPtr normsW ⋆
      array64 C.fStackPtr fW ⋆ array64 (C.scrPtr + BitVec.ofNat 64 (8 * C.scrUsed)) tailW ⋆ C.R
  have hmS : (array64 C.sxPtr sxW ⋆ array64 C.xInPtr xWs ⋆ Rsh) m := by
    rw [hPsp] at hm; exact sep_cast hm (by dsimp only [Rsh, xWs]; fperm)
  refine head_wp_call (vs := (C.xInPtr, C.nBV, C.pBV, C.sxPtr, ())) rfl
    (hSharp _ m _ X ⟨fun _ => hk 0#64 m ⟨len', spc1Ws, smallW, k012W, extW, araW, arivW, sxW,
      snW, sigW, maskW, rnW, wW, tmpW, normsW, fW, tailW, hspcL, h0, h1, h2, h3, h4, h5, h6, h7,
      h8, h9, h10, h11, h12, h13, h14, hm⟩, fun _ _ _ _ => ?_⟩)
  refine ⟨C.hnMax, C.hpMax, xWs, sxW, Rsh, hmS,
    by have := C.hpLen; simp only [xWs, List.length_take, List.length_drop]
       unfold BuildCtx.n BuildCtx.p; omega,
    by omega, fun rc sxW' m' hsx' hm' => ?_⟩
  refine hk rc m' ⟨len', spc1Ws, smallW, k012W, extW, araW, arivW, sxW', snW, sigW, maskW, rnW,
    wW, tmpW, normsW, fW, tailW, hspcL, h0, h1, h2, h3, h4, by omega, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, ?_⟩
  rw [hPsp]; exact sep_cast hm' (by dsimp only [Rsh, xWs]; fperm)

private theorem call_dark_cov {Γ : Env} {bs : List Ty} {Q : Post bs} {X : XPost}
    (hDark : Γ.Has "bwen_sc_dark_cov" bwenScDarkCovSpec)
    (C : BuildCtx) {maxLag : BitVec 64} {m : Mem 64} {k : Tup Val [] → Expr Val Cont bs}
    (hSt : BuildSplitState C m)
    (hk : ∀ m' : Mem 64, BuildSplitState C m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call («as» := [i64, i64, i64, i64, i64, i64]) "bwen_sc_dark_cov"
      (Arg.var C.darkIn, Arg.var C.nBV, Arg.var C.nDarkBV, Arg.var maxLag,
        Arg.var C.tmpNPtr, Arg.var C.rnPtr, ()) k) m := by
  refine head_wp_call (vs := (C.darkIn, C.nBV, C.nDarkBV, maxLag, C.tmpNPtr, C.rnPtr, ())) rfl
    (hDark _ m _ X ⟨fun _ => hk m hSt, fun hDNe _ _ _ _ => ?_⟩)
  obtain ⟨_, off, hoffBd, hdp⟩ := C.hdarkIn hDNe
  obtain ⟨len', spc1Ws, sigW, maskW, rnW, wW, tmpW, normsW, fW, F0, hspcL, h7, h8, h9, h10, h11,
    h12, h13, hm, hBack⟩ := hSt.focus_core
  have hCsp := array64_slice_split C.cfgPtr C.cws off (C.nBV.toNat * C.nDarkBV.toNat) hoffBd
  rw [← hdp] at hCsp
  let dWs := (C.cws.drop off).take (C.nBV.toNat * C.nDarkBV.toNat)
  let Rd : Mem 64 → Prop := array64 C.probPtr C.pws ⋆ array64 C.cfgPtr (C.cws.take off) ⋆
    array64 (C.cfgPtr + BitVec.ofNat 64 (8 * (off + C.nBV.toNat * C.nDarkBV.toNat)))
      (C.cws.drop (off + C.nBV.toNat * C.nDarkBV.toNat)) ⋆ cell64 C.spc1LenPtr len' ⋆
    array64 C.spc1Ptr spc1Ws ⋆ array64 C.sigEffPtr sigW ⋆ array64 C.maskPtr maskW ⋆
    array64 C.wStackPtr wW ⋆ array64 C.normsPtr normsW ⋆ array64 C.fStackPtr fW ⋆ F0
  have hmD : (array64 C.tmpNPtr tmpW ⋆ array64 C.rnPtr rnW ⋆ array64 C.darkIn dWs ⋆ Rd) m := by
    rw [hCsp] at hm; exact sep_cast hm (by dsimp only [Rd, dWs]; fperm)
  refine ⟨C.hnMax, C.hnDarkLe, dWs, tmpW, rnW, Rd, hmD,
    by dsimp only; simp only [dWs, List.length_take, List.length_drop]; omega,
    by dsimp only; rw [h11]; unfold BuildCtx.n; omega, by dsimp only; rw [h9]; exact Nat.le_refl _,
    fun tmpW' rnW' m' htmp' hrn' hm' => hk m' (hBack len' spc1Ws sigW maskW rnW' wW tmpW' normsW fW
      m' hspcL h7 h8 (by omega) h10 (by omega) h12 h13
      (by rw [hCsp]; exact sep_cast hm' (by dsimp only [Rd, dWs]; fperm)))⟩

private theorem call_cap_sigma_spikes {Γ : Env} {bs : List Ty} {Q : Post bs} {X : XPost}
    (hCap : Γ.Has "bwen_sc_cap_sigma_and_spikes" bwenScCapSigmaAndSpikesSpec)
    (C : BuildCtx) {effSig nFlags sigmaCap : BitVec 64} {m : Mem 64}
    {k : Tup Val [.bool] → Expr Val Cont bs}
    (hnEq : (nFlags &&& 0xFFFFFFFF#64).toNat = C.n)
    (heffSig : effSig = C.sigIn ∨ effSig = C.tmpNPtr)
    (hSt : BuildSplitState C m)
    (hk : ∀ (ok : Bool) (m' : Mem 64), BuildSplitState C m' → wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call («as» := [i64, i64, i64, f64, i64, i64]) "bwen_sc_cap_sigma_and_spikes"
      (Arg.var C.yInPtr, Arg.var effSig, Arg.var nFlags, Arg.var sigmaCap,
        Arg.var C.sigEffPtr, Arg.var C.wStackPtr, ()) k) m := by
  refine head_wp_call (vs := (C.yInPtr, effSig, nFlags, sigmaCap, C.sigEffPtr, C.wStackPtr, ()))
    rfl (hCap _ m _ X ⟨fun _ => hk false m hSt, fun _ _ _ _ _ => ?_⟩)
  obtain ⟨len', spc1Ws, sigW, maskW, rnW, wW, tmpW, normsW, fW, F0, hspcL, h7, h8, h9, h10, h11,
    h12, h13, hm, hBack⟩ := hSt.focus_core
  have hPsp := array64_slice_split C.probPtr C.pws (8 + C.nBV.toNat * C.pBV.toNat) C.n
    (by have := C.hpLen; unfold BuildCtx.n; omega)
  rw [← C.hyInPtr] at hPsp
  let yWs := (C.pws.drop (8 + C.nBV.toNat * C.pBV.toNat)).take C.n
  have hyL : yWs.length = C.n := by
    have := C.hpLen; simp only [yWs, List.length_take, List.length_drop]
    unfold BuildCtx.n at *; omega
  have hSigJoin : (array64 C.sigEffPtr sigW ⋆ array64 C.maskPtr maskW) =
      array64 C.sigEffPtr (sigW ++ maskW) := by
    rw [array64_append, h7, C.hsigEffPtr, C.hmaskPtr, bv64_ptr_add, Nat.mul_add]; rfl
  have hSigSplit : ∀ ows' : List (BitVec 64), ows'.length = 2 * C.n →
      array64 C.sigEffPtr ows' =
        (array64 C.sigEffPtr (ows'.take C.n) ⋆ array64 C.maskPtr (ows'.drop C.n)) :=
    fun ows' howsL => by
      rw [array64_split_at C.sigEffPtr ows' C.n (by omega), C.hsigEffPtr, C.hmaskPtr,
        bv64_ptr_add, Nat.mul_add]; rfl
  let Rcore : Mem 64 → Prop := array64 C.probPtr (C.pws.take (8 + C.nBV.toNat * C.pBV.toNat)) ⋆
    array64 (C.probPtr + BitVec.ofNat 64 (8 * (8 + C.nBV.toNat * C.pBV.toNat + C.n)))
      (C.pws.drop (8 + C.nBV.toNat * C.pBV.toNat + C.n)) ⋆ cell64 C.spc1LenPtr len' ⋆
    array64 C.spc1Ptr spc1Ws ⋆ array64 C.rnPtr rnW ⋆ array64 C.normsPtr normsW ⋆
    array64 C.fStackPtr fW ⋆ F0
  have hDone : ∀ (ok : Bool) (ows' wW' : List (BitVec 64)) (m' : Mem 64),
      ows'.length = 2 * C.n → wW'.length = 3 * C.n →
      (array64 C.sigEffPtr ows' ⋆ array64 C.wStackPtr wW' ⋆ array64 C.yInPtr yWs ⋆
        array64 C.cfgPtr C.cws ⋆ array64 C.tmpNPtr tmpW ⋆ Rcore) m' → wp Γ Q X (k (ok, ())) m' := by
    intro ok ows' wW' m' ho2n hw' hm'
    rw [hSigSplit ows' ho2n] at hm'
    refine hk ok m' (hBack len' spc1Ws (ows'.take C.n) (ows'.drop C.n) rnW wW' tmpW normsW fW m'
      hspcL (by simp only [List.length_take]; omega) (by simp only [List.length_drop]; omega)
      h9 hw' h11 h12 h13 ?_)
    rw [hPsp]; exact sep_cast hm' (by dsimp only [Rcore, yWs]; fperm)
  by_cases hes : effSig = 0#64
  · rw [hnEq]
    refine ⟨yWs, [], sigW ++ maskW, wW, array64 C.cfgPtr C.cws ⋆ array64 C.tmpNPtr tmpW ⋆ Rcore,
      ?_, by omega, fun h => absurd hes h, by rw [List.length_append, h7, h8]; omega,
      by rw [h10]; exact Nat.le_refl _, fun ok ows' wW' m' ho' hw' hm' => ?_⟩
    · rw [ite_eq_left hes]; rw [hPsp] at hm
      have hm1 : (array64 C.sigEffPtr sigW ⋆ array64 C.maskPtr maskW ⋆ array64 C.wStackPtr wW ⋆
          array64 C.yInPtr yWs ⋆ array64 C.cfgPtr C.cws ⋆ array64 C.tmpNPtr tmpW ⋆ Rcore) m :=
        sep_cast hm (by dsimp only [Rcore, yWs]; fperm)
      rw [← hSigJoin]; exact sep_cast hm1 (by fperm)
    · rw [ite_eq_left hes] at hm'
      exact hDone ok ows' wW' m' (by rw [ho', List.length_append, h7, h8]; omega) (by omega)
        (sep_cast hm' (by fperm))
  · rcases heffSig with rfl | rfl
    · obtain ⟨off, hoffBd, hsp⟩ := C.hsigIn hes
      have hCsp := array64_slice_split C.cfgPtr C.cws off C.n hoffBd; rw [← hsp] at hCsp
      let sWs := (C.cws.drop off).take C.n
      let Rc : Mem 64 → Prop :=
        array64 C.cfgPtr (C.cws.take off) ⋆
          array64 (C.cfgPtr + BitVec.ofNat 64 (8 * (off + C.n))) (C.cws.drop (off + C.n)) ⋆
          array64 C.tmpNPtr tmpW ⋆ Rcore
      rw [hnEq]
      refine ⟨yWs, sWs, sigW ++ maskW, wW, Rc, ?_, by omega,
        fun _ => by
          simp only [sWs, List.length_take, List.length_drop]; unfold BuildCtx.n at *; omega,
        by rw [List.length_append, h7, h8]; omega, by rw [h10]; exact Nat.le_refl _,
        fun ok ows' wW' m' ho' hw' hm' => ?_⟩
      · rw [ite_eq_right hes]; rw [hPsp, hCsp] at hm
        have hm1 : (array64 C.sigEffPtr sigW ⋆ array64 C.maskPtr maskW ⋆ array64 C.wStackPtr wW ⋆
            array64 C.yInPtr yWs ⋆ array64 C.sigIn sWs ⋆ Rc) m :=
          sep_cast hm (by dsimp only [Rc, Rcore, yWs, sWs]; fperm)
        rw [← hSigJoin]; exact sep_cast hm1 (by fperm)
      · rw [ite_eq_right hes] at hm'
        refine hDone ok ows' wW' m' (by rw [ho', List.length_append, h7, h8]; omega) (by omega) ?_
        rw [hCsp]; exact sep_cast hm' (by dsimp only [Rc, sWs]; fperm)
    · rw [hnEq]
      refine ⟨yWs, tmpW, sigW ++ maskW, wW, array64 C.cfgPtr C.cws ⋆ Rcore, ?_, by omega,
        fun _ => by rw [h11]; omega, by rw [List.length_append, h7, h8]; omega,
        by rw [h10]; exact Nat.le_refl _, fun ok ows' wW' m' ho' hw' hm' => ?_⟩
      · rw [ite_eq_right hes]; rw [hPsp] at hm
        have hm1 : (array64 C.sigEffPtr sigW ⋆ array64 C.maskPtr maskW ⋆ array64 C.wStackPtr wW ⋆
            array64 C.yInPtr yWs ⋆ array64 C.tmpNPtr tmpW ⋆ array64 C.cfgPtr C.cws ⋆ Rcore) m :=
          sep_cast hm (by dsimp only [Rcore, yWs]; fperm)
        rw [← hSigJoin]; exact sep_cast hm1 (by fperm)
      · rw [ite_eq_right hes] at hm'
        exact hDone ok ows' wW' m' (by rw [ho', List.length_append, h7, h8]; omega) (by omega)
          (sep_cast hm' (by fperm))

private theorem build_prep_post_init_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (E : BuildCalleeEnv Γ) (C : BuildCtx) {mode alpha sigmaCap delta iDead : BitVec 64}
    {sharpB : Bool} {mi : Mem 64} (hMaskEq : C.sigEffPtr + C.nBV * 8 = C.maskPtr)
    (hSt2 : BuildSplitState C mi) (hQ' : BuildPost C Q) :
    wp Γ Q X (buildPrepPostInitSub C.spc1Ptr C.spc1LenPtr C.scrPtr C.nBV C.pBV C.mflags mode
      C.nDarkBV C.rLenBV alpha sigmaCap delta C.mBV C.degBV C.arQBV C.sigIn C.rnIn C.darkIn
      C.gridIn C.xInPtr C.yInPtr C.k012Ptr C.extPtr C.arAPtr C.arIvPtr C.sxPtr C.snPtr
      C.sigEffPtr C.rnPtr C.wStackPtr C.tmpNPtr C.normsPtr C.fStackPtr sharpB iDead) mi := by
  unfold buildPrepPostInitSub
  have hnM := C.hnMax; unfold bwenMaxDim at hnM
  sym =>
    fjoin (fun (es : Tup Val [i64]) m2 =>
      (es.fst = C.sigIn ∨ es.fst = C.tmpNPtr) ∧ BuildSplitState C m2)
    · ftactic =>
      rename_i effSig m2 hesEq hSt3
      sym =>
        fjoin (fun (_ : Tup Val [i64]) m3 => BuildSplitState C m3)
        · ftactic =>
          rename_i iEnd m3 hSt4
          sym =>
            fjoin_same (fun (_ : BitVec 64) => True)
            · ftactic =>
              rename_i spFl _
              sym =>
                fjoin_same (fun (_ : BitVec 64) => True)
                · ftactic =>
                  rename_i shFl _
                  have hpk := pack_cap_flags_lo32 (nBV := C.nBV) (spFl := spFl)
                    (shFl := shFl) (by omega)
                  sym =>
                    fsteps_nogrp; ftactic =>
                      refine call_cap_sigma_spikes E.hCap C hpk hesEq hSt4 fun okC m4 hSt5 => ?_
                      cases okC
                      · sym => fsteps; tactic => exact buildSplitState_to_state hSt5
                      · sym => fstep; tactic => exact build_post_cap_wp E C hMaskEq hSt5 hQ'
                · fsteps_nogrp; all_goals tactic => trivial
            · fsteps_nogrp; all_goals tactic => trivial
        · fsteps_nogrp
          · ftactic =>
            have hRnNe : C.rnIn ≠ 0#64 := by assumption
            obtain ⟨hr1, off, hoffBd, hrp⟩ := C.hrnIn hRnNe
            obtain ⟨l3, sp3, sg3, mk3, rn3, w3, tm3, nm3, f3, F0, hsp3, h7', h8', h9', h10', h11',
              h12', h13', hm3, hBack⟩ := hSt3.focus_core
            have hCsp := array64_slice_split C.cfgPtr C.cws off C.rLenBV.toNat hoffBd
            rw [← hrp] at hCsp
            let rnInW := (C.cws.drop off).take C.rLenBV.toNat
            have hrnInL : rnInW.length = C.rLenBV.toNat := by
              simp only [rnInW, List.length_take, List.length_drop]; omega
            let Rrn : Mem 64 → Prop := array64 C.probPtr C.pws ⋆ array64 C.cfgPtr (C.cws.take off) ⋆
              array64 (C.cfgPtr + BitVec.ofNat 64 (8 * (off + C.rLenBV.toNat)))
                (C.cws.drop (off + C.rLenBV.toNat)) ⋆ cell64 C.spc1LenPtr l3 ⋆
              array64 C.spc1Ptr sp3 ⋆ array64 C.sigEffPtr sg3 ⋆ array64 C.maskPtr mk3 ⋆
              array64 C.wStackPtr w3 ⋆ array64 C.tmpNPtr tm3 ⋆ array64 C.normsPtr nm3 ⋆
              array64 C.fStackPtr f3 ⋆ F0
            have hmRn : (array64 C.rnPtr rn3 ⋆ array64 C.rnIn rnInW ⋆ Rrn) m2 := by
              rw [hCsp] at hm3; exact sep_cast hm3 (by dsimp only [Rrn, rnInW]; fperm)
            clear hm3
            sym =>
              fjoin_same (fun (lim : BitVec 64) => lim.toNat ≤ C.n ∧ lim.toNat ≤ C.rLenBV.toNat)
              · ftactic =>
                rename_i lim hlimN hlimR
                sym =>
                  fsteps_nogrp; fjoin_same (fun (_ : BitVec 64) => True)
                  · fsteps_nogrp
                    floop_inv (inv := fun (i2, ()) mi2 => i2.toNat ≤ lim.toNat ∧
                        ∃ rn4 : List (BitVec 64), rn4.length = C.n ∧
                          (array64 C.rnPtr rn4 ⋆ array64 C.rnIn rnInW ⋆ Rrn) mi2)
                      (μ := fun (i2, ()) => lim.toNat - i2.toNat)
                    · fjump; tactic => exact ⟨by change 0 ≤ lim.toNat; omega, rn3, h9', hmRn⟩
                    · ftactic =>
                      rename_i mi2 ihi2 hi2Le rn4 hrn4L hmi2
                      sym =>
                        fsteps_nogrp
                        · tactic => have hi2Inc := bv64_add1_toNat i2 (by omega); rw [hi2Inc]; omega
                        · tactic =>
                          have hi2Inc := bv64_add1_toNat i2 (by omega); rename_i pkR _ hpkR hmR
                          exact ⟨by rw [hi2Inc]; omega, pkR, by omega, sep_cast hmR (by fperm)⟩
                        · tactic =>
                          refine hBack l3 sp3 sg3 mk3 rn4 w3 tm3 nm3 f3 mi2 hsp3 h7' h8' hrn4L
                            h10' h11' h12' h13' ?_
                          rw [hCsp]; exact sep_cast hmi2 (by dsimp only [Rrn, rnInW]; fperm)
                  · fsteps_nogrp; all_goals tactic => trivial
              · fsteps_nogrp; all_goals tactic => unfold BuildCtx.n; omega
          · tactic => exact hSt3
    · fsteps_nogrp
      · fjoin_same (fun (_ : BitVec 64) => True)
        · ftactic =>
          refine call_dark_cov E.hDark C hSt2 fun mD hStD => ?_
          sym =>
            fsteps
            · tactic => exact ⟨Or.inr rfl, hStD⟩
            · tactic => exact ⟨Or.inl rfl, hStD⟩
        · fsteps_nogrp; all_goals tactic => trivial
      · tactic => exact ⟨Or.inl rfl, hSt2⟩
      · tactic => exact ⟨Or.inl rfl, hSt2⟩

private structure BuildGuards where
  probPtr : BitVec 64
  cfgPtr : BitVec 64
  spc1Ptr : BitVec 64
  spc1LenPtr : BitVec 64
  scrPtr : BitVec 64
  scrCap : BitVec 64
  nBV : BitVec 64
  pBV : BitVec 64
  mflags : BitVec 64
  m0 : BitVec 64
  arQ0 : BitVec 64
  nDarkBV : BitVec 64
  rLenBV : BitVec 64
  pws : List (BitVec 64)
  cws : List (BitVec 64)
  spc1Len : Nat
  R : Mem 64 → Prop
  hProbNe : probPtr ≠ 0#64
  hCfgNe : cfgPtr ≠ 0#64
  hSpc1Ne : spc1Ptr ≠ 0#64
  hSpc1LenNe : spc1LenPtr ≠ 0#64
  hScrNe : scrPtr ≠ 0#64
  hn1 : 1 ≤ nBV.toNat
  hnMax : nBV.toNat ≤ bwenMaxDim
  hp1 : 1 ≤ pBV.toNat
  hpMax : pBV.toNat ≤ bwenMaxDim
  hm0Le : m0.toNat ≤ 32
  harQ0Le : arQ0.toNat ≤ 8
  hnDarkLe : nDarkBV.toNat ≤ 65535
  hrLenLe : rLenBV.toNat ≤ 65535
  hmCap : let mCap := if m0.toNat = 0 then min (if nBV.toNat > 1 then nBV.toNat - 1 else 0) 8
      else min (if nBV.toNat > 1 then nBV.toNat - 1 else 0) m0.toNat
    scSpc1MaxBytes nBV.toNat (min spcMaxBw (2 * mCap + 16)) ≤ spc1Len * 8
  hpLen : 8 + nBV.toNat * pBV.toNat + nBV.toNat ≤ pws.length
  hcLen : 8 + (if (mflags &&& 16#64) != 0#64 then nBV.toNat else 0) +
    (if (mflags &&& 32#64) != 0#64 then rLenBV.toNat else 0) +
    (if (mflags &&& 64#64) != 0#64 then nBV.toNat * nDarkBV.toNat else 0) +
    (if (mflags &&& 1024#64) != 0#64 then nBV.toNat else 0) ≤ cws.length

private def BuildGuards.mCap (G : BuildGuards) : Nat :=
  if G.m0.toNat = 0 then min (if G.nBV.toNat > 1 then G.nBV.toNat - 1 else 0) 8
  else min (if G.nBV.toNat > 1 then G.nBV.toNat - 1 else 0) G.m0.toNat

private def BuildGuards.St (G : BuildGuards) (m : Mem 64) : Prop :=
  ∃ (len0 : BitVec 64) (spc1Ws scrWs : List (BitVec 64)),
    spc1Ws.length = G.spc1Len ∧ scrWs.length = G.scrCap.toNat ∧
    (array64 G.probPtr G.pws ⋆ array64 G.cfgPtr G.cws ⋆ cell64 G.spc1LenPtr len0 ⋆
      array64 G.spc1Ptr spc1Ws ⋆ array64 G.scrPtr scrWs ⋆ G.R) m

private def BuildGuards.Post (G : BuildGuards) (Q : Post [.bool]) : Prop :=
  ∀ (ok : Bool) (m' : Mem 64), G.St m' → Q (ok, ()) m'

private theorem build_prep_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (E : BuildCalleeEnv Γ) (G : BuildGuards)
    {mode alpha sigmaCap delta mBV degBV arQBV sigIn rnIn darkIn gridIn : BitVec 64} {mem : Mem 64}
    (hmLe : mBV.toNat ≤ 32) (hmCapLe : mBV.toNat ≤ G.mCap)
    (hmLtN : 1 < G.nBV.toNat → mBV.toNat < G.nBV.toNat) (hmZ : G.nBV.toNat = 1 → mBV.toNat = 0)
    (harQLe : arQBV.toNat ≤ 8) (harQLtN : 1 < G.nBV.toNat → arQBV.toNat < G.nBV.toNat)
    (harQZ : G.nBV.toNat = 1 → arQBV.toNat = 0)
    (hScrCap : scBuildScrF64s G.nBV.toNat G.pBV.toNat mBV.toNat ≤ G.scrCap.toNat)
    (hsigIn : sigIn ≠ 0#64 → ∃ off, off + G.nBV.toNat ≤ G.cws.length ∧
      sigIn = G.cfgPtr + BitVec.ofNat 64 (8 * off))
    (hrnIn : rnIn ≠ 0#64 → 1 ≤ G.rLenBV.toNat ∧ ∃ off, off + G.rLenBV.toNat ≤ G.cws.length ∧
      rnIn = G.cfgPtr + BitVec.ofNat 64 (8 * off))
    (hdarkIn : darkIn ≠ 0#64 → 1 ≤ G.nDarkBV.toNat ∧ ∃ off,
      off + G.nBV.toNat * G.nDarkBV.toNat ≤ G.cws.length ∧
      darkIn = G.cfgPtr + BitVec.ofNat 64 (8 * off))
    (hgridIn : gridIn ≠ 0#64 → ∃ off, off + G.nBV.toNat ≤ G.cws.length ∧
      gridIn = G.cfgPtr + BitVec.ofNat 64 (8 * off))
    (hSt0 : G.St mem) (hQ : G.Post Q) :
    wp Γ Q X (buildPrepSub G.probPtr G.spc1Ptr G.spc1LenPtr G.scrPtr G.nBV G.pBV G.mflags mode
      G.nDarkBV G.rLenBV alpha sigmaCap delta mBV degBV arQBV sigIn rnIn darkIn gridIn) mem := by
  unfold buildPrepSub
  have hnM := G.hnMax; have hpM := G.hpMax; unfold bwenMaxDim at hnM hpM
  have hnpEq : (G.nBV * G.pBV).toNat = G.nBV.toNat * G.pBV.toNat :=
    bv64_mul_small (by have := Nat.mul_le_mul hnM hpM; omega)
  have h2nEq : ((2 : BitVec 64) * G.nBV).toNat = 2 * G.nBV.toNat :=
    bv64_mul_small (by change 2 * G.nBV.toNat < 2 ^ 64; omega)
  have h3nEq : ((3 : BitVec 64) * G.nBV).toNat = 3 * G.nBV.toNat :=
    bv64_mul_small (by change 3 * G.nBV.toNat < 2 ^ 64; omega)
  have h2pEq : ((2 : BitVec 64) * G.pBV).toNat = 2 * G.pBV.toNat :=
    bv64_mul_small (by change 2 * G.pBV.toNat < 2 ^ 64; omega)
  let sigEffPtr := G.scrPtr + 4096 * 8; let maskPtr := sigEffPtr + G.nBV * 8
  let rnPtr := sigEffPtr + 2 * G.nBV * 8; let wStackPtr := rnPtr + G.nBV * 8
  let tmpNPtr := wStackPtr + 3 * G.nBV * 8; let normsPtr := tmpNPtr + 2 * G.nBV * 8
  have hsigP : sigEffPtr = G.scrPtr + BitVec.ofNat 64 (8 * 4096) := rfl
  have hrnP : rnPtr = G.scrPtr + BitVec.ofNat 64 (8 * (4096 + 2 * G.nBV.toNat)) :=
    bv64_ptr_mul8_step hsigP ((2 : BitVec 64) * G.nBV) h2nEq
  have hwP : wStackPtr = G.scrPtr + BitVec.ofNat 64 (8 * (4096 + 3 * G.nBV.toNat)) := by
    have h := bv64_ptr_mul8_step hrnP G.nBV rfl
    rwa [show 4096 + 2 * G.nBV.toNat + G.nBV.toNat = 4096 + 3 * G.nBV.toNat by omega] at h
  have htmpP : tmpNPtr = G.scrPtr + BitVec.ofNat 64 (8 * (4096 + 6 * G.nBV.toNat)) := by
    have h := bv64_ptr_mul8_step hwP ((3 : BitVec 64) * G.nBV) h3nEq
    rwa [show 4096 + 3 * G.nBV.toNat + 3 * G.nBV.toNat = 4096 + 6 * G.nBV.toNat by omega] at h
  have hnormsP : normsPtr = G.scrPtr + BitVec.ofNat 64 (8 * (4096 + 8 * G.nBV.toNat)) := by
    have h := bv64_ptr_mul8_step htmpP ((2 : BitVec 64) * G.nBV) h2nEq
    rwa [show 4096 + 6 * G.nBV.toNat + 2 * G.nBV.toNat = 4096 + 8 * G.nBV.toNat by omega] at h
  let C : BuildCtx :=
    ⟨G.probPtr, G.cfgPtr, G.spc1Ptr, G.spc1LenPtr, G.scrPtr, G.nBV, G.pBV, G.mflags, mBV, degBV,
      arQBV, G.nDarkBV, G.rLenBV, sigIn, rnIn, darkIn, gridIn, G.probPtr + 64,
      G.probPtr + 64 + G.nBV * G.pBV * 8, G.scrPtr + 1024 * 8, G.scrPtr + 1280 * 8,
      G.scrPtr + 3584 * 8, G.scrPtr + 3664 * 8, G.scrPtr + 3680 * 8, G.scrPtr + 3712 * 8,
      sigEffPtr, maskPtr, rnPtr, wStackPtr, tmpNPtr, normsPtr, normsPtr + 2 * G.pBV * 8,
      G.pws, G.cws, G.spc1Len, G.scrCap.toNat, G.R, G.hProbNe, G.hCfgNe, G.hSpc1Ne, G.hSpc1LenNe,
      G.hScrNe, G.hn1, G.hnMax, G.hp1, G.hpMax, hmLe, hmLtN, hmZ, harQLe, harQLtN, harQZ,
      G.hnDarkLe, G.hrLenLe, ⟨G.mCap, hmCapLe, G.hmCap⟩, hScrCap, G.hpLen, hsigIn, hrnIn, hdarkIn,
      hgridIn, rfl, bv64_ptr_mul8_step (a := 8) rfl (G.nBV * G.pBV) hnpEq, rfl, rfl, rfl, rfl, rfl,
      rfl, hsigP, bv64_ptr_mul8_step hsigP G.nBV rfl, hrnP, hwP, htmpP, hnormsP,
      bv64_ptr_mul8_step hnormsP ((2 : BitVec 64) * G.pBV) h2pEq⟩
  have hStSplit0 : BuildSplitState C mem := buildState_to_split hSt0
  sym =>
    fsteps_nogrp; fjoin (fun (_ : Tup Val [.bool]) m1 => BuildSplitState C m1)
    · ftactic =>
      rename_i sharpB m1 hSt1
      obtain ⟨len', spc1Ws, sigW, maskW, rnW, wW, tmpW, normsW, fW, F0, hspcL, h7, h8, h9, h10, h11,
        h12, h13, hm1, hBack⟩ := hSt1.focus_core
      let Rinit : Mem 64 → Prop := array64 C.probPtr C.pws ⋆ array64 C.cfgPtr C.cws ⋆
        cell64 C.spc1LenPtr len' ⋆ array64 C.spc1Ptr spc1Ws ⋆ array64 C.sigEffPtr sigW ⋆
        array64 C.maskPtr maskW ⋆ array64 C.wStackPtr wW ⋆ array64 C.normsPtr normsW ⋆
        array64 C.fStackPtr fW ⋆ F0
      sym =>
        floop_inv (inv := fun (i, ()) mi => i.toNat ≤ G.nBV.toNat ∧
            ∃ rnW1 tmpW1 : List (BitVec 64), rnW1.length = G.nBV.toNat ∧
              tmpW1.length = 2 * G.nBV.toNat ∧
              (array64 tmpNPtr tmpW1 ⋆ (array64 rnPtr rnW1 ⋆ Rinit)) mi)
          (μ := fun (i, ()) => G.nBV.toNat - i.toNat)
        · fjump; tactic =>
            exact ⟨by change 0 ≤ G.nBV.toNat; omega, rnW, tmpW, h9, h11,
              sep_cast hm1 (by dsimp only [Rinit]; fperm)⟩
        · ftactic =>
          rename_i mi ihi hiLe rnW1 tmpW1 hrn1L htmp1L hmi
          sym =>
            fsteps_nogrp
            · fjoin_same (fun (_ : BitVec 64) => True)
              · fsteps_nogrp
                · tactic => have hiInc := bv64_add1_toNat i (by omega); rw [hiInc]; omega
                · tactic =>
                  have hiInc := bv64_add1_toNat i (by omega)
                  rename_i pkR _ hpkR _ _ pkT _ hpkT hmT
                  exact ⟨by rw [hiInc]; omega, pkR, pkT, by omega, by omega,
                    sep_cast hmT (by fperm)⟩
              · fsteps_nogrp; all_goals tactic => trivial
            · tactic =>
              exact build_prep_post_init_wp E C rfl
                (hBack len' spc1Ws sigW maskW rnW1 wW tmpW1 normsW fW mi hspcL h7 h8 hrn1L h10
                  htmp1L h12 h13 (sep_cast hmi (by dsimp only [Rinit]; fperm))) hQ
    · fjoin0 (fun mS => BuildSplitState C mS)
      · ftactic =>
        rename_i mS hStS
        refine call_sharp_and_psd E.hSharp C hStS fun _ mS' hStS' => ?_
        sym => fsteps; all_goals tactic => exact hStS'
      · fsteps_nogrp; all_goals tactic => exact hStSplit0

private theorem bv64_coff_step {w0 d : Nat} {coff dBV f mask : BitVec 64}
    (hc : coff = BitVec.ofNat 64 (8 * w0)) (hd : dBV.toNat = d) (hne : (f &&& mask) ≠ 0#64) :
    coff + dBV * (8 : BitVec 64) =
      BitVec.ofNat 64 (8 * (w0 + if (f &&& mask) != 0#64 then d else 0)) := by
  have hb : (f &&& mask) != 0#64 := bne_iff_ne.mpr hne
  rw [hb, ite_eq_left rfl, hc, bv64_mul8_eq dBV hd, ← BitVec.ofNat_add, ← Nat.mul_add]

private theorem bv64_coff_skip {w0 d : Nat} {coff f mask : BitVec 64}
    (hc : coff = BitVec.ofNat 64 (8 * w0)) (heq : (f &&& mask) = 0#64) :
    coff = BitVec.ofNat 64 (8 * (w0 + if (f &&& mask) != 0#64 then d else 0)) := by
  have hb : ((f &&& mask) != 0#64) = false := bne_eq_false_iff_eq.mpr heq
  rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact hc

private theorem build_after_guards_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (E : BuildCalleeEnv Γ) (G : BuildGuards) {alpha sigmaCap delta mode deg0 : BitVec 64}
    {mem : Mem 64} (hSt0 : G.St mem) (hQ : G.Post Q) :
    wp Γ Q X (buildAfterGuardsSub G.probPtr G.cfgPtr G.spc1Ptr G.spc1LenPtr G.scrPtr G.scrCap
      G.nBV G.pBV G.mflags alpha sigmaCap delta mode G.m0 deg0 G.arQ0 G.nDarkBV G.rLenBV) mem := by
  unfold buildAfterGuardsSub
  have hFalse : Q (false, ()) mem := hQ false mem hSt0
  have hn1 := G.hn1; have hnM := G.hnMax; have hp1 := G.hp1; have hpM := G.hpMax
  have hm0Le := G.hm0Le; have harQ0Le := G.harQ0Le; have hnDarkLe := G.hnDarkLe
  have hrLenLe := G.hrLenLe; have hcLen := G.hcLen; unfold bwenMaxDim at hnM hpM
  have h0 : (0 : BitVec 64).toNat = 0 := rfl; have h1 : (1 : BitVec 64).toNat = 1 := rfl
  have h8 : (8 : BitVec 64).toNat = 8 := rfl; have h32 : (32 : BitVec 64).toNat = 32 := rfl
  sym =>
    fjoin_same (fun (_ : BitVec 64) => True)
    · fjoin_same (fun (_ : BitVec 64) => True)
      · fjoin_same (fun (_ : BitVec 64) => True)
        · fjoin_same (fun (m1 : BitVec 64) =>
            m1.toNat ≤ 32 ∧ m1.toNat ≤ (if G.m0.toNat = 0 then 8 else G.m0.toNat))
          · ftactic =>
            rename_i m1 hm1Le hm1Cap; sym =>
              fjoin_same (fun (mBV : BitVec 64) => mBV.toNat ≤ 32 ∧ mBV.toNat ≤ G.mCap ∧
                (1 < G.nBV.toNat → mBV.toNat < G.nBV.toNat) ∧ (G.nBV.toNat = 1 → mBV.toNat = 0))
              · ftactic =>
                rename_i mBV hmLe hmCapLe hmLtN hmZ; sym =>
                  fjoin_same (fun (_ : BitVec 64) => True)
                  · fjoin_same (fun (q1 : BitVec 64) => q1.toNat ≤ 8)
                    · ftactic =>
                      rename_i q1 hq1Le; sym =>
                        fjoin_same (fun (arQBV : BitVec 64) => arQBV.toNat ≤ 8 ∧
                          (1 < G.nBV.toNat → arQBV.toNat < G.nBV.toNat) ∧
                          (G.nBV.toNat = 1 → arQBV.toNat = 0))
                        · ftactic =>
                          rename_i arQBV harQLe harQLtN harQZ; sym =>
                            fsteps_nogrp
                            fjoin_same (fun (mc : BitVec 64) => mc.toNat = min 32 (mBV.toNat + 8))
                            · ftactic =>
                              rename_i mc hmc; sym =>
                                fsteps_nogrp
                                · tactic => exact hFalse
                                · ftactic =>
                                  have hScrCap : scBuildScrF64s G.nBV.toNat G.pBV.toNat mBV.toNat ≤
                                      G.scrCap.toNat := by
                                    unfold scBuildScrF64s; dsimp only
                                    have hnw := Nat.mul_le_mul
                                      (by omega : 3 * G.nBV.toNat ≤ 3 * 1048576)
                                      (by omega : 2 * mc.toNat + 1 ≤ 65)
                                    have hle : (4096 + 3 * G.nBV.toNat * ((2 * mc.toNat + 1) %
                                        2 ^ 64) + 8 * G.nBV.toNat + 2 * G.pBV.toNat + 256) %
                                        2 ^ 64 ≤ G.scrCap.toNat := by assumption
                                    rw [Nat.mod_eq_of_lt (by omega : 2 * mc.toNat + 1 < 2 ^ 64),
                                      Nat.mod_eq_of_lt (by omega), hmc] at hle; exact hle
                                  let w1 : Nat :=
                                    8 + if (G.mflags &&& 16#64) != 0#64 then G.nBV.toNat else 0
                                  let w2 : Nat :=
                                    w1 + if (G.mflags &&& 32#64) != 0#64 then G.rLenBV.toNat else 0
                                  let w3 : Nat := w2 + if (G.mflags &&& 64#64) != 0#64 then
                                    G.nBV.toNat * G.nDarkBV.toNat else 0
                                  sym =>
                                    fjoin_same (fun (p1 : Tup Val [i64, i64]) =>
                                      p1.fst = BitVec.ofNat 64 (8 * w1) ∧
                                      (p1.snd.fst ≠ 0#64 → ∃ off, off + G.nBV.toNat ≤ w1 ∧
                                        p1.snd.fst = G.cfgPtr + BitVec.ofNat 64 (8 * off)))
                                    · ftactic =>
                                      rename_i coff1 sigIn hcoff1 hsig1; sym =>
                                        fjoin_same (fun (p2 : Tup Val [i64, i64]) =>
                                          p2.fst = BitVec.ofNat 64 (8 * w2) ∧
                                          (p2.snd.fst ≠ 0#64 → 1 ≤ G.rLenBV.toNat ∧
                                            ∃ off, off + G.rLenBV.toNat ≤ w2 ∧
                                              p2.snd.fst = G.cfgPtr + BitVec.ofNat 64 (8 * off)))
                                        · ftactic =>
                                          rename_i coff2 rnIn hcoff2 hrn1; sym =>
                                            fjoin_same (fun (p3 : Tup Val [i64, i64]) =>
                                              p3.fst = BitVec.ofNat 64 (8 * w3) ∧
                                              (p3.snd.fst ≠ 0#64 → 1 ≤ G.nDarkBV.toNat ∧
                                                ∃ off, off + G.nBV.toNat * G.nDarkBV.toNat ≤ w3 ∧
                                                  p3.snd.fst =
                                                    G.cfgPtr + BitVec.ofNat 64 (8 * off)))
                                            · ftactic =>
                                              rename_i coff3 darkIn hcoff3 hdark1; sym =>
                                                fjoin_same (fun (gridIn : BitVec 64) =>
                                                  gridIn ≠ 0#64 →
                                                    ∃ off, off + G.nBV.toNat ≤ G.cws.length ∧
                                                      gridIn = G.cfgPtr + BitVec.ofNat 64 (8 * off))
                                                · ftactic =>
                                                  rename_i gridIn hgrid1
                                                  exact build_prep_wp E G hmLe hmCapLe hmLtN hmZ
                                                    harQLe harQLtN harQZ hScrCap
                                                    (fun h => let ⟨o, ho, he⟩ := hsig1 h
                                                      ⟨o, by omega, he⟩)
                                                    (fun h => let ⟨h1, o, ho, he⟩ := hrn1 h
                                                      ⟨h1, o, by omega, he⟩)
                                                    (fun h => let ⟨h1, o, ho, he⟩ := hdark1 h
                                                      ⟨h1, o, by omega, he⟩) hgrid1 hSt0 hQ
                                                · fsteps_nogrp
                                                  · tactic =>
                                                    intro _
                                                    have hb : (G.mflags &&& 1024#64) != 0#64 :=
                                                      bne_iff_ne.mpr (by assumption)
                                                    refine ⟨w3, ?_, by rw [hcoff3]⟩
                                                    rw [hb] at hcLen
                                                    simp only [↓reduceIte] at hcLen
                                                    dsimp only [w3, w2, w1] at *; omega
                                                  · tactic => intro h; exact absurd rfl h
                                            · fsteps_nogrp
                                              · tactic => exact hFalse
                                              · tactic =>
                                                have hb : (G.mflags &&& 64#64) != 0#64 :=
                                                  bne_iff_ne.mpr (by assumption)
                                                have hndn : (G.nBV * G.nDarkBV).toNat =
                                                    G.nBV.toNat * G.nDarkBV.toNat :=
                                                  bv64_mul_small (by
                                                    have := Nat.mul_le_mul hnM hnDarkLe; omega)
                                                exact ⟨bv64_coff_step hcoff2 hndn (by assumption),
                                                  fun _ => ⟨bv64_toNat_ne_zero (by assumption), w2,
                                                    by dsimp only [w3]; rw [hb]
                                                       simp only [↓reduceIte]; omega,
                                                    by rw [hcoff2]⟩⟩
                                              · tactic =>
                                                exact ⟨bv64_coff_skip hcoff2 (by assumption),
                                                  fun h => absurd rfl h⟩
                                        · fsteps_nogrp
                                          · tactic => exact hFalse
                                          · tactic =>
                                            have hb : (G.mflags &&& 32#64) != 0#64 :=
                                              bne_iff_ne.mpr (by assumption)
                                            exact ⟨bv64_coff_step hcoff1 rfl (by assumption),
                                              fun _ => ⟨bv64_toNat_ne_zero (by assumption), w1,
                                                by dsimp only [w2]; rw [hb]
                                                   simp only [↓reduceIte]; omega,
                                                by rw [hcoff1]⟩⟩
                                          · tactic =>
                                            exact ⟨bv64_coff_skip hcoff1 (by assumption),
                                              fun h => absurd rfl h⟩
                                    · fsteps_nogrp
                                      · tactic =>
                                        have hb : (G.mflags &&& 16#64) != 0#64 :=
                                          bne_iff_ne.mpr (by assumption)
                                        exact ⟨bv64_coff_step (w0 := 8) rfl rfl (by assumption),
                                          fun _ => ⟨8, by dsimp only [w1]; rw [hb]
                                                          simp only [↓reduceIte]; omega, rfl⟩⟩
                                      · tactic =>
                                        exact ⟨bv64_coff_skip (w0 := 8) rfl (by assumption),
                                          fun h => absurd rfl h⟩
                            · fsteps; all_goals tactic =>
                                have ha : (mBV + (8 : BitVec 64)).toNat = mBV.toNat + 8 := by
                                  have h := bv64_add_small (a := mBV) (b := (8 : BitVec 64))
                                    (by omega)
                                  rwa [h8] at h
                                simp only [ha] at *; omega
                        · fsteps; all_goals tactic =>
                            have hsub := bv64_sub_small (a := G.nBV) (b := (1 : BitVec 64))
                              (by omega)
                            rw [h1] at hsub; omega
                    · fsteps_nogrp; all_goals tactic => omega
                  · fsteps_nogrp; all_goals tactic => trivial
              · fsteps; all_goals tactic =>
                  have hsub := bv64_sub_small (a := G.nBV) (b := (1 : BitVec 64)) (by omega)
                  rw [h1] at hsub; dsimp only [BuildGuards.mCap]
                  by_cases hn1' : 1 < G.nBV.toNat
                  · rw [ite_eq_left hn1']; split at hm1Cap <;> split <;> omega
                  · rw [ite_eq_right hn1']; split at hm1Cap <;> split <;> omega
          · fsteps; all_goals tactic =>
              have hm00 : G.m0 = 0#64 ↔ G.m0.toNat = 0 :=
                ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
              split <;> grind
        · fsteps; all_goals tactic => trivial
      · fsteps; all_goals tactic => trivial
    · fsteps; all_goals tactic => trivial

private theorem build_head_eq (a0 a1 a2 a3 a4 a5 : Val i64) :
    bwen_spectral_build_banded_L_body Val Cont (a0, a1, a2, a3, a4, a5, ()) =
      buildHeadSlice a0 a1 a2 a3 a4 (buildAfterGuardsSub a0 a1 a2 a3 a4 a5) :=
  (buildHeadSlice_eq a0 a1 a2 a3 a4 a5).trans
    (congrArg (buildHeadSlice a0 a1 a2 a3 a4)
      (by funext _ _ _ _ _ _ _ _ _ _ _ _; unfold buildAfterGuardsSub; c0_ast_rfl))

private theorem build_head_slice_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr cfgPtr spc1Ptr spc1LenPtr scrPtr scrCap : BitVec 64} {mem : Mem 64}
    {k : Val i64 → Val i64 → Val i64 → Val f64 → Val f64 → Val f64 →
         Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Expr Val Cont [.bool]}
    (hSpec : bwenSpectralBuildBandedLSpec
      (probPtr, cfgPtr, spc1Ptr, spc1LenPtr, scrPtr, scrCap, ()) mem Q X)
    (hk : ∀ (G : BuildGuards) (alpha sigmaCap delta mode deg0 : BitVec 64),
      G.probPtr = probPtr → G.cfgPtr = cfgPtr → G.spc1Ptr = spc1Ptr → G.spc1LenPtr = spc1LenPtr →
      G.scrPtr = scrPtr → G.scrCap = scrCap → G.St mem → G.Post Q →
      wp Γ Q X (k G.nBV G.pBV G.mflags alpha sigmaCap delta mode G.m0 deg0 G.arQ0
        G.nDarkBV G.rLenBV) mem) :
    wp Γ Q X (buildHeadSlice probPtr cfgPtr spc1Ptr spc1LenPtr scrPtr k) mem := by
  rcases hSpec with ⟨hBad, hGood⟩
  unfold buildHeadSlice
  sym =>
    fsteps_nogrp
    · tactic => exact Or.inl (by assumption)
    · tactic => exact Or.inr (Or.inl (by assumption))
    · tactic => exact Or.inr (Or.inr (Or.inl (by assumption)))
    · tactic => exact Or.inr (Or.inr (Or.inr (Or.inl (by assumption))))
    · tactic => exact Or.inr (Or.inr (Or.inr (Or.inr (by assumption))))
    · ftactic =>
      have hProbNe : probPtr ≠ 0#64 := by assumption
      have hCfgNe : cfgPtr ≠ 0#64 := by assumption
      have hSpc1Ne : spc1Ptr ≠ 0#64 := by assumption
      have hSpc1LenNe : spc1LenPtr ≠ 0#64 := by assumption
      have hScrNe : scrPtr ≠ 0#64 := by assumption
      obtain ⟨pws, cws, spc1Ws, scrWs, len0, R, hm0, hp8, hc8, hscrL, hSpec2, hQ⟩ :=
        hGood hProbNe hCfgNe hSpc1Ne hSpc1LenNe hScrNe
      have hFalse : Q (false, ()) mem := hQ false len0 spc1Ws scrWs mem rfl rfl hm0
      have hgetP2 : pws[2]'(by omega) = pws.getD 2 0#64 := getElem_eq_getD pws 0#64 (by omega) rfl
      have hgetP3 : pws[3]'(by omega) = pws.getD 3 0#64 := getElem_eq_getD pws 0#64 (by omega) rfl
      have hgetC2 : cws[2]'(by omega) = cws.getD 2 0#64 := getElem_eq_getD cws 0#64 (by omega) rfl
      have hgetC3 : cws[3]'(by omega) = cws.getD 3 0#64 := getElem_eq_getD cws 0#64 (by omega) rfl
      have h16 : (65535#64 : BitVec 64).toNat = 2 ^ 16 - 1 := rfl
      have hMask16 : ∀ x : BitVec 64, (x &&& 65535#64).toNat ≤ 65535 := fun x => by
        rw [BitVec.toNat_and, h16, Nat.and_two_pow_sub_one_eq_mod]; omega
      sym =>
        fsteps_nogrp
        all_goals try tactic => exact hFalse
        ftactic =>
          rcases hSpec2 with ⟨hn1, hnMax, hp1, hpMax, hpLen, hcLen, hSpcMax⟩
          have h255 : (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 := rfl
          have hm0Le : (cws[3]'(by omega) &&& 255#64).toNat ≤ 32 := by
            rw [BitVec.toNat_and, h255, Nat.and_two_pow_sub_one_eq_mod]; omega
          have harQ0Le : ((cws[3]'(by omega) >>> (16 : Nat)) &&& 255#64).toNat ≤ 8 := by
            rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h255,
              Nat.and_two_pow_sub_one_eq_mod]; omega
          simp only [← hgetP2, ← hgetP3, ← hgetC2, ← hgetC3] at hn1 hnMax hp1 hpMax hpLen hcLen
          simp only [← hgetP2, ← hgetC3] at hSpcMax
          exact hk ⟨probPtr, cfgPtr, spc1Ptr, spc1LenPtr, scrPtr, scrCap, pws[2]'(by omega),
            pws[3]'(by omega), cws[2]'(by omega), cws[3]'(by omega) &&& 255#64,
            (cws[3]'(by omega) >>> (16 : Nat)) &&& 255#64,
            (cws[3]'(by omega) >>> (24 : Nat)) &&& 65535#64,
            (cws[3]'(by omega) >>> (40 : Nat)) &&& 65535#64, pws, cws, spc1Ws.length, R, hProbNe,
            hCfgNe, hSpc1Ne, hSpc1LenNe, hScrNe, hn1, hnMax, hp1, hpMax, hm0Le, harQ0Le,
            hMask16 _, hMask16 _, hSpcMax, hpLen, hcLen⟩ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
            ⟨len0, spc1Ws, scrWs, rfl, hscrL, hm0⟩
            (fun ok m' ⟨l', s1, s2, hs1, hs2, hm'⟩ => hQ ok l' s1 s2 m' hs1 (hs2.trans hscrL.symm)
              hm')

public theorem bwen_spectral_build_banded_L_wp (Γ : Env)
    (hCondSz : Γ.Has "bwen_sc_cond_bytes_size" bwenScCondBytesSizeSpec)
    (hSinCos : Γ.Has "bwen_sc_sin_cos" bwenScSinCosSpec)
    (hSort : Γ.Has "bwen_sc_sort_f64" bwenScSortF64Spec)
    (hSmooth : Γ.Has "bwen_sc_ms_smooth_kernel" bwenScMsSmoothKernelSpec)
    (hDeriv : Γ.Has "bwen_sc_ms_deriv_kernels" bwenScMsDerivKernelsSpec)
    (hExtrap : Γ.Has "bwen_sc_build_edge_extrap" bwenScBuildEdgeExtrapSpec)
    (hComp : Γ.Has "bwen_sc_compose_filter" bwenScComposeFilterSpec)
    (hCVar : Γ.Has "bwen_sc_colored_var_banded" bwenScColoredVarBandedSpec)
    (hAR : Γ.Has "bwen_sc_ar_levinson_durbin" bwenScArLevinsonDurbinSpec)
    (hCap : Γ.Has "bwen_sc_cap_sigma_and_spikes" bwenScCapSigmaAndSpikesSpec)
    (hChol : Γ.Has "bwen_sc_form_normal_and_chol" bwenScFormNormalAndCholSpec)
    (hSharp : Γ.Has "bwen_sc_sharp_and_psd" bwenScSharpAndPsdSpec)
    (hDark : Γ.Has "bwen_sc_dark_cov" bwenScDarkCovSpec) :
    ∀ xs m Q X, bwenSpectralBuildBandedLSpec xs m Q X →
      Func.wp Γ bwen_spectral_build_banded_L_body xs m Q X := by
  rintro ⟨probPtr, cfgPtr, spc1Ptr, spc1LenPtr, scrPtr, scrCap, ⟨⟩⟩ mem Q X hSpec
  change wp Γ Q X (bwen_spectral_build_banded_L_body Val Cont
    (probPtr, cfgPtr, spc1Ptr, spc1LenPtr, scrPtr, scrCap, ())) mem
  refine Eq.mp (congrArg (fun e => wp Γ Q X e mem)
    (build_head_eq probPtr cfgPtr spc1Ptr spc1LenPtr scrPtr scrCap).symm) ?_
  refine build_head_slice_wp hSpec fun G alpha sigmaCap delta mode deg0 h0 h1 h2 h3 h4 h5 hSt hQ =>
    ?_
  rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5]
  exact build_after_guards_wp
    ⟨hCondSz, hSinCos, hSort, hSmooth, hDeriv, hExtrap, hComp, hCVar, hAR, hCap, hChol,
     hSharp, hDark⟩ G hSt hQ

#assert_std3 bwen_sc_sharp_and_psd_wp
#assert_std3 bwen_sc_dark_cov_wp
#assert_std3 bwen_spectral_build_banded_L_wp

end

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.BuilderEntry
