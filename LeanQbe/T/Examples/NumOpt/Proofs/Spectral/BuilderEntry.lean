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
private theorem bv64_toNat_ne_zero {x : BitVec 64} (h : x ≠ 0#64) : 1 ≤ x.toNat :=
  Nat.pos_of_ne_zero fun h0 => h (BitVec.eq_of_toNat_eq h0)
private theorem bv_inc_tot {x : BitVec 64} {n : Nat} (hx : x.toNat < n) (hn : n ≤ 65 * 1048576) :
    (x + 1).toNat = x.toNat + 1 :=
  bv64_add1_toNat x (Nat.lt_of_le_of_lt hx (Nat.lt_of_le_of_lt hn (by decide)))
private theorem bv_inc_n {x : BitVec 64} {n : Nat} (hx : x.toNat < n) (hn : n ≤ 1048576) :
    (x + 1).toNat = x.toNat + 1 := bv_inc_tot hx (Nat.le_trans hn (by decide))
private theorem dec_sub {t : BitVec 64} {n : Nat}
    (h1 : (t + 1).toNat = t.toNat + 1) (ht : t.toNat < n) : n - (t + 1).toNat < n - t.toNat :=
  h1 ▸ Nat.sub_lt_sub_left ht (Nat.lt_succ_self _)
private theorem inc_le {t : BitVec 64} {n : Nat}
    (h1 : (t + 1).toNat = t.toNat + 1) (ht : t.toNat < n) : (t + 1).toNat ≤ n := h1 ▸ ht
private theorem dec_sub_n {t : BitVec 64} {n : Nat} (ht : t.toNat < n) (hn : n ≤ 1048576) :
    n - (t + 1).toNat < n - t.toNat := dec_sub (bv_inc_n ht hn) ht
private theorem inc_le_n {t : BitVec 64} {n : Nat} (ht : t.toNat < n) (hn : n ≤ 1048576) :
    (t + 1).toNat ≤ n := inc_le (bv_inc_n ht hn) ht
private theorem dec_sub_tot {t : BitVec 64} {n : Nat} (ht : t.toNat < n) (hn : n ≤ 65 * 1048576) :
    n - (t + 1).toNat < n - t.toNat := dec_sub (bv_inc_tot ht hn) ht
private theorem inc_le_tot {t : BitVec 64} {n : Nat} (ht : t.toNat < n) (hn : n ≤ 65 * 1048576) :
    (t + 1).toNat ≤ n := inc_le (bv_inc_tot ht hn) ht
private theorem len_drop_take {α : Type} {xs : List α} {a b : Nat} (h : a + b ≤ xs.length) :
    ((xs.drop a).take b).length = b := by
  rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' h)]
private theorem add_k_mul (a b k : Nat) : a + k * b + b = a + (k + 1) * b := by
  rw [Nat.add_assoc, ← Nat.succ_mul]
private theorem add_km_mul (a b k m : Nat) : a + k * b + m * b = a + (k + m) * b := by
  rw [Nat.add_assoc, ← Nat.add_mul]
private theorem mul_2_8_assoc (a b : Nat) : 2 * a * b * 8 = 16 * (a * b) := by
  rw [Nat.mul_assoc 2 a b, Nat.mul_comm _ 8, ← Nat.mul_assoc 8 2]
private theorem sub_sub_comm1 (n i : Nat) : n - 1 - i = n - (i + 1) := by
  rw [Nat.sub_sub, Nat.add_comm 1 i]
private theorem mat_idx_bds {d n i : BitVec 64} {R L : Nat}
    (hd : d.toNat < R) (hR : R ≤ 65535) (hi : i.toNat < n.toNat) (hn : n.toNat ≤ 1048576)
    (hL : R * n.toNat ≤ L) :
    (d * n).toNat = d.toNat * n.toNat ∧ (d * n + i).toNat = d.toNat * n.toNat + i.toNat ∧
    d.toNat * n.toNat + i.toNat < L := by
  have hdnLe := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt hd) hR) hn
  have hdn : (d * n).toNat = d.toNat * n.toNat :=
    bv64_mul_small (Nat.lt_of_le_of_lt hdnLe (by decide : 65535 * 1048576 < 2 ^ 64))
  have hsum := Nat.add_le_add hdnLe (Nat.le_trans (Nat.le_of_lt hi) hn)
  have hdni : (d * n + i).toNat = d.toNat * n.toNat + i.toNat := by
    rw [bv64_add_small (hdn.symm ▸ Nat.lt_of_le_of_lt hsum
      (by decide : 65535 * 1048576 + 1048576 < 2 ^ 64)), hdn]
  have hm := Nat.succ_mul d.toNat n.toNat ▸ Nat.mul_le_mul_right n.toNat hd
  exact ⟨hdn, hdni, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) (Nat.le_trans hm hL)⟩
private theorem mcap_eq (n m0 : Nat) :
    (if m0 = 0 then min (if n > 1 then n - 1 else 0) 8 else min (if n > 1 then n - 1 else 0) m0) =
    min (if 1 < n then n - 1 else 0) (if m0 = 0 then 8 else m0) := by
  by_cases h : m0 = 0
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
private theorem clamp_sub1_bounds {n m v : Nat} (hn1 : 1 ≤ n) (hvN : v ≤ n - 1) (hvM : v ≤ m) :
    v ≤ min (if 1 < n then n - 1 else 0) m ∧ (1 < n → v < n) ∧ (n = 1 → v = 0) := by
  refine ⟨Nat.le_min.mpr ⟨?_, hvM⟩, fun h => Nat.lt_of_le_of_lt hvN (Nat.sub_lt hn1 (by decide)),
    fun h => by rw [h] at hvN; exact Nat.le_zero.mp hvN⟩
  by_cases h : 1 < n
  · rw [ite_eq_left h]; exact hvN
  · rw [ite_eq_right h]
    have h1 := Nat.le_antisymm (Nat.le_of_not_lt h) hn1; rw [h1] at hvN; exact hvN
private theorem clamp_bv_sub1 {nBV x : BitVec 64} {cap m : Nat} (hn1 : 1 ≤ nBV.toNat)
    (hge : nBV.toNat ≤ x.toNat) (hxC : x.toNat ≤ cap) (hxM : x.toNat ≤ m) :
    (nBV - 1).toNat ≤ cap ∧ (nBV - 1).toNat ≤ min (if 1 < nBV.toNat then nBV.toNat - 1 else 0) m ∧
    (1 < nBV.toNat → (nBV - 1).toNat < nBV.toNat) ∧ (nBV.toNat = 1 → (nBV - 1).toNat = 0) := by
  have hsub : (nBV - (1 : BitVec 64)).toNat = nBV.toNat - 1 := bv64_sub_small hn1
  have hle : nBV.toNat - 1 ≤ x.toNat := Nat.le_trans (Nat.sub_le _ _) hge
  have hbd := clamp_sub1_bounds hn1 (Nat.le_refl _) (Nat.le_trans hle hxM)
  exact ⟨hsub ▸ Nat.le_trans hle hxC, hsub ▸ hbd.1, hsub ▸ hbd.2.1, hsub ▸ hbd.2.2⟩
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
  have h8le : 8 ≤ spc1Ws.length := hspcL.symm ▸ hSpc8
  have hSp := array64_split_at C.spc1Ptr spc1Ws 8 h8le
  have hhdrL : (spc1Ws.take 8).length = 8 := List.length_take_of_le h8le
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
    (by rw [List.length_append, show hdr'.length = 8 from rfl, List.length_drop, hspcL]
        exact Nat.add_sub_of_le hSpc8) h7 h8 h9 h10 h11 h12 h13 ?_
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
  have h1 : (1 : BitVec 64).toNat = 1 := rfl; have h256 : (256 : BitVec 64).toNat = 256 := rfl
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
        · fjump; tactic => exact ⟨Nat.zero_le _, sxws0, rfl, hm0⟩
        · ftactic =>
          rename_i mk ihk hkfLe hSt; rcases hSt with ⟨sxws, hsxL, hmk⟩
          sym =>
            fsteps_nogrp
            · tactic => exact dec_sub_n (by assumption) (by decide)
            · tactic =>
              refine ⟨inc_le_n (by assumption) (by decide), _, ?_,
                sep_cast (by assumption) (by fperm)⟩
              exact Eq.trans (by assumption) hsxL
            · fjoin_same (fun (ns : BitVec 64) => ns.toNat = min p.toNat 16)
              · ftactic =>
                rename_i ns hns
                have hns1 : 1 ≤ ns.toNat := hns.symm ▸ Nat.le_min.mpr ⟨hp1, by decide⟩
                have hnsLeP : ns.toNat ≤ p.toNat := hns ▸ Nat.min_le_left _ _
                have hns16 : ns.toNat ≤ 16 := hns ▸ Nat.min_le_right _ _
                have hnsNe : ns ≠ 0#64 := fun h => by rw [h] at hns1; exact absurd hns1 (by decide)
                sym =>
                  fsteps_nogrp
                  fjoin_same (fun (st : BitVec 64) =>
                    st.toNat = if ns.toNat < p.toNat then p.toNat / ns.toNat else 1)
                  · ftactic =>
                    rename_i st hst; sym =>
                      fsteps_nogrp
                      fjoin_same (fun (stepI : BitVec 64) =>
                        1 ≤ stepI.toNat ∧ stepI.toNat ≤ n.toNat)
                      · ftactic =>
                        rename_i stepI hstep1 hstepLe; sym =>
                          fsteps_nogrp
                          floop_inv (inv := fun (_, _, sc, ()) msc => sc.toNat ≤ ns.toNat ∧
                              SharpState sxPtr xPtr sxws0.length xws R msc)
                            (μ := fun (_, _, sc, ()) => ns.toNat - sc.toNat)
                          · fjump; tactic => exact ⟨Nat.zero_le _, sxws, hsxL, hmk⟩
                          · ftactic =>
                            rename_i msc ihsc hscLe hStsc; rcases hStsc with ⟨sxws1, hsxL1, hmsc⟩
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                have hscLt : sc.toNat < ns.toNat := by assumption
                                have hscInc := bv_inc_n hscLt (Nat.le_trans hns16 (by decide))
                                have hcolLt := stride_col_lt hns1 hnsLeP hst hscLt
                                obtain ⟨xjWs, Fx, hxjLen, hXsp⟩ := array64_col_focus (base := xPtr)
                                  (xs := xws) (cBV := sc) (stBV := st) (nBV := n) hcolLt rfl
                                  hpMax hnMax hxLen
                                let xjPtr := xPtr + sc * st * n * 8
                                have hmsc' : (array64 sxPtr sxws1 ⋆ array64 xjPtr xjWs ⋆
                                    (Fx ⋆ R)) msc := by
                                  rw [hXsp] at hmsc
                                  exact sep_cast hmsc (by dsimp only [xjPtr]; fperm)
                                clear hmsc; sym =>
                                  fsteps_nogrp
                                  floop_inv (inv := fun (_, _, ii, ()) mii =>
                                      mii = msc ∧ ii.toNat ≤ n.toNat)
                                    (μ := fun (_, _, ii, ()) => n.toNat - ii.toNat)
                                  · fjump; tactic => exact ⟨rfl, Nat.zero_le _⟩
                                  · ftactic =>
                                    rename_i ihii hiiLe; sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                        have hiiLt : ii.toNat < n.toNat := by assumption
                                        have hii1 := bv_inc_n hiiLt hnM; sym =>
                                          fjoin_same (fun (_ : BitVec 64) => True)
                                          · fsteps_nogrp
                                            · tactic => exact dec_sub hii1 hiiLt
                                            · tactic => exact ⟨rfl, inc_le hii1 hiiLt⟩
                                          · fsteps_nogrp; all_goals tactic => trivial
                                      · floop_inv (inv := fun (kf2, _, _, _, ()) mk2 =>
                                            kf2.toNat ≤ 32 ∧
                                            SharpState sxPtr xjPtr sxws0.length xjWs (Fx ⋆ R) mk2)
                                          (μ := fun (kf2, _, _, _, ()) => 32 - kf2.toNat)
                                        · fjump; tactic =>
                                            exact ⟨Nat.zero_le _, sxws1, hsxL1, hmsc'⟩
                                        · ftactic =>
                                          rename_i mk2 ihk2 hkf2Le hSt2
                                          rcases hSt2 with ⟨sxws2, hsxL2, hmk2⟩; sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                              have hkf2Lt : kf2.toNat < 32 := by assumption
                                              have hkf2Inc := bv_inc_n hkf2Lt (by decide); sym =>
                                                fsteps_nogrp
                                                floop_inv (inv := fun (ii2, _, _, ()) mii2 =>
                                                    mii2 = mk2 ∧ ii2.toNat ≤ n.toNat + stepI.toNat)
                                                  (μ := fun (ii2, _, _, ()) => n.toNat - ii2.toNat)
                                                · fjump; tactic => exact ⟨rfl, Nat.zero_le _⟩
                                                · ftactic =>
                                                  rename_i ihii2 hii2Le; sym =>
                                                    fsteps_nogrp
                                                    · ftactic =>
                                                      have hii2Lt : ii2.toNat < n.toNat :=
                                                        by assumption
                                                      have hiiAdd : (ii2 + stepI).toNat =
                                                          ii2.toNat + stepI.toNat :=
                                                        bv64_add_small (Nat.lt_of_le_of_lt
                                                          (Nat.add_le_add
                                                            (Nat.le_trans (Nat.le_of_lt hii2Lt) hnM)
                                                            (Nat.le_trans hstepLe hnM)) (by decide))
                                                      sym =>
                                                        fsteps_nogrp; fcall hSinCos
                                                        fsteps_nogrp; fcall hSinCos; fsteps_nogrp
                                                        · tactic =>
                                                          exact hiiAdd ▸ Nat.sub_lt_sub_left hii2Lt
                                                            (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
                                                              (Nat.add_le_add_left hstep1 _))
                                                        · tactic =>
                                                          exact ⟨rfl, hiiAdd ▸ Nat.add_le_add_right
                                                            (Nat.le_of_lt hii2Lt) _⟩
                                                    · fsteps_nogrp; fjoin_same (fun _ => True)
                                                      · fsteps_nogrp
                                                        · tactic => exact dec_sub hkf2Inc hkf2Lt
                                                        · tactic =>
                                                          refine ⟨inc_le hkf2Inc hkf2Lt, _, ?_,
                                                            sep_cast (by assumption) (by fperm)⟩
                                                          exact Eq.trans (by assumption) hsxL2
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
                                                  · tactic => exact dec_sub hscInc hscLt
                                                  · tactic =>
                                                    exact ⟨inc_le hscInc hscLt, sxws2, hsxL2, hmk2F⟩
                                                · fsteps; all_goals tactic => trivial
                              · fsteps; all_goals tactic => exact hQ _ sxws1 msc hsxL1 hmsc
                      · fsteps_nogrp
                        · tactic =>
                          rw [BitVec.toNat_udiv, h256]
                          exact ⟨Nat.div_pos (Nat.le_of_lt (by assumption)) (by decide),
                            Nat.div_le_self _ _⟩
                        · tactic => exact hn1
                  · fsteps_nogrp
                    · tactic => rw [BitVec.toNat_udiv, ite_eq_left (by assumption)]
                    · tactic => rw [ite_eq_right (by assumption)]; exact h1
              · fsteps_nogrp
                · tactic => exact (Nat.min_eq_left (Nat.le_of_lt (by assumption))).symm
                · tactic => exact (Nat.min_eq_right (Nat.le_of_not_lt (by assumption))).symm

/-! ## 3. `bwen_sc_dark_cov_wp` -/
private def DarkCovState (sigPtr rnPtr darkPtr : BitVec 64) (sLen rLen : Nat)
    (dws : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ sws rws : List (BitVec 64), sws.length = sLen ∧ rws.length = rLen ∧
    (array64 sigPtr sws ⋆ array64 rnPtr rws ⋆ array64 darkPtr dws ⋆ R) m

public theorem bwen_sc_dark_cov_wp (Γ : Env) :
    ∀ xs m Q X, bwenScDarkCovSpec xs m Q X → Func.wp Γ bwen_sc_dark_cov_body xs m Q X := by
  rintro ⟨darkPtr, n, nDark, maxLag, sigPtr, rnPtr, ⟨⟩⟩ mem Q X ⟨hBad, hGood⟩
  unfold Func.wp bwen_sc_dark_cov_body; have h1 : (1 : BitVec 64).toNat = 1 := rfl
  sym =>
    fsteps_nogrp
    · tactic => exact Or.inl (by assumption)
    · tactic => exact Or.inr (Or.inl (by assumption))
    · tactic => exact Or.inr (Or.inr (Or.inl (by assumption)))
    · tactic => exact Or.inr (Or.inr (Or.inr (Or.inl (by assumption))))
    · tactic => exact Or.inr (Or.inr (Or.inr (Or.inr (by assumption))))
    · ftactic =>
      have hDNe : darkPtr ≠ 0#64 := by assumption
      have hSNe : sigPtr ≠ 0#64 := by assumption
      have hRNe : rnPtr ≠ 0#64 := by assumption
      have hn1 : 1 ≤ n.toNat := bv64_toNat_ne_zero (by assumption)
      have hnd2 : 2 ≤ nDark.toNat := Nat.le_of_not_lt (by assumption)
      obtain ⟨hnMax, hndMax, dws, sws0, rws0, R, hm0, hdLen, hsLen, hrLen, hQ⟩ :=
        hGood hDNe hSNe hRNe hn1 hnd2
      unfold bwenMaxDim at hnMax
      have hndn : nDark.toNat * n.toNat ≤ 65535 * 1048576 := Nat.mul_le_mul hndMax hnMax
      sym =>
        fsteps_nogrp
        floop_inv (inv := fun (_, i, ()) mi => i.toNat ≤ n.toNat ∧
            DarkCovState sigPtr rnPtr darkPtr sws0.length rws0.length dws R mi)
          (μ := fun (_, i, ()) => n.toNat - i.toNat)
        · fjump; tactic => exact ⟨Nat.zero_le _, sws0, rws0, rfl, rfl, hm0⟩
        · ftactic =>
          rename_i mi ihi hiLe hSt; rcases hSt with ⟨sws, rws, hsL, hrL, hmi⟩; sym =>
            fsteps_nogrp
            · ftactic =>
              have hiLt : i.toNat < n.toNat := by assumption
              have hiInc := bv_inc_n hiLt hnMax; sym =>
                fsteps_nogrp
                floop_inv (inv := fun (_, d, ()) md => md = mi ∧ d.toNat ≤ nDark.toNat)
                  (μ := fun (_, d, ()) => nDark.toNat - d.toNat)
                · fjump; tactic => exact ⟨rfl, Nat.zero_le _⟩
                · ftactic =>
                  rename_i ihd hdLe; sym =>
                    fsteps_nogrp
                    · ftactic =>
                      have hdLt : d.toNat < nDark.toNat := by assumption
                      have hdInc := bv_inc_n hdLt (Nat.le_trans hndMax (by decide))
                      have ⟨hdn, hdni, hidxLt⟩ :=
                        mat_idx_bds hdLt hndMax hiLt hnMax (Nat.mul_comm n.toNat _ ▸ hdLen)
                      sym =>
                        fsteps_nogrp
                        · tactic => exact dec_sub hdInc hdLt
                        · tactic => exact ⟨rfl, inc_le hdInc hdLt⟩
                    · tactic => exact dec_sub hiInc hiLt
                    · tactic =>
                      refine ⟨inc_le hiInc hiLt, _, rws, ?_, hrL,
                        sep_cast (by assumption) (by fperm)⟩
                      exact Eq.trans (by assumption) hsL
            · fsteps_nogrp; fjoin_same (fun _ => True)
              · fsteps_nogrp
                floop_inv (inv := fun (i, ()) mi2 => i.toNat ≤ n.toNat ∧
                    DarkCovState sigPtr rnPtr darkPtr sws0.length rws0.length dws R mi2)
                  (μ := fun (i, ()) => n.toNat - i.toNat)
                · fjump; tactic => exact ⟨Nat.zero_le _, sws, rws, hsL, hrL, hmi⟩
                · ftactic =>
                  rename_i mi2 ihi2 hi2Le hSt2; rcases hSt2 with ⟨sws2, rws2, hsL2, hrL2, hmi2⟩
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                      have hi2Lt : i.toNat < n.toNat := by assumption
                      have hi2Inc := bv_inc_n hi2Lt hnMax; sym =>
                        fsteps_nogrp; fjoin_same (fun _ => True)
                        · fsteps_nogrp
                          · tactic => exact dec_sub hi2Inc hi2Lt
                          · tactic =>
                            refine ⟨inc_le hi2Inc hi2Lt, _, rws2, ?_, hrL2,
                              sep_cast (by assumption) (by fperm)⟩
                            exact Eq.trans (by assumption) hsL2
                        · fsteps_nogrp; all_goals tactic => trivial
                    · fsteps_nogrp; fjoin_same (fun (ml : BitVec 64) => ml.toNat < n.toNat)
                      · ftactic =>
                        rename_i ml hmlLt; sym =>
                          fsteps_nogrp
                          floop_inv (inv := fun (_, lag, ()) mlag => lag.toNat ≤ ml.toNat + 1 ∧
                              DarkCovState sigPtr rnPtr darkPtr sws0.length rws0.length dws R mlag)
                            (μ := fun (_, lag, ()) => ml.toNat + 1 - lag.toNat)
                          · fjump; tactic => exact ⟨Nat.zero_le _, sws2, rws2, hsL2, hrL2, hmi2⟩
                          · ftactic =>
                            rename_i mlag ihlag hlagLe hStL
                            rcases hStL with ⟨sws3, rws3, hsL3, hrL3, hmlag⟩; sym =>
                              fsteps_nogrp
                              · ftactic =>
                                have hlagLeMl : lag.toNat ≤ ml.toNat := by assumption
                                have hlagLt1 := Nat.lt_succ_of_le hlagLeMl
                                have hlagInc := bv_inc_n hlagLt1 (Nat.le_trans hmlLt hnMax)
                                have hlimEq : (n - lag).toNat = n.toNat - lag.toNat :=
                                  bv64_sub_small (Nat.le_of_lt (Nat.lt_of_le_of_lt hlagLeMl hmlLt))
                                sym =>
                                  fsteps_nogrp
                                  floop_inv (inv := fun (_, d, ()) md =>
                                      md = mlag ∧ d.toNat ≤ nDark.toNat)
                                    (μ := fun (_, d, ()) => nDark.toNat - d.toNat)
                                  · fjump; tactic => exact ⟨rfl, Nat.zero_le _⟩
                                  · ftactic =>
                                    rename_i ihd2 hd2Le; sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                        have hd2Lt : d.toNat < nDark.toNat := by assumption
                                        have hd2Inc := bv_inc_n hd2Lt
                                          (Nat.le_trans hndMax (by decide))
                                        have hdn2 :=
                                          Nat.mul_le_mul (Nat.le_of_lt hd2Lt) (Nat.le_refl n.toNat)
                                        obtain ⟨efWs, Fd, hefL, hDsp, _⟩ :=
                                          array64_row_focus (base := darkPtr) (xs := dws) (iBV := d)
                                            (wBV := n) (n := nDark.toNat) (w := n.toNat) hd2Lt rfl
                                            (Nat.lt_of_le_of_lt (Nat.le_trans hdn2 hndn)
                                              (by decide)) (by rw [Nat.mul_comm]; exact hdLen)
                                        let efPtr := darkPtr + d * n * 8
                                        have hmlag' : (array64 sigPtr sws3 ⋆ array64 rnPtr rws3 ⋆
                                            array64 efPtr efWs ⋆ (Fd ⋆ R)) mlag := by
                                          rw [hDsp] at hmlag
                                          exact sep_cast hmlag (by dsimp only [efPtr]; fperm)
                                        clear hmlag; sym =>
                                          fsteps_nogrp
                                          floop_inv (inv := fun (_, t, ()) mt =>
                                              mt = mlag ∧ t.toNat ≤ (n - lag).toNat)
                                            (μ := fun (_, t, ()) => (n - lag).toNat - t.toNat)
                                          · fjump; tactic => exact ⟨rfl, Nat.zero_le _⟩
                                          · ftactic =>
                                            rename_i iht htLe; sym =>
                                              fsteps_nogrp
                                              · tactic =>
                                                exact dec_sub_n (hlimEq.symm ▸ by assumption)
                                                  (hlimEq.symm ▸ Nat.le_trans (Nat.sub_le _ _)
                                                    hnMax)
                                              · tactic =>
                                                exact ⟨rfl, inc_le_n (hlimEq.symm ▸ by assumption)
                                                  (hlimEq.symm ▸ Nat.le_trans (Nat.sub_le _ _)
                                                    hnMax)⟩
                                              · tactic => exact dec_sub hd2Inc hd2Lt
                                              · tactic => exact ⟨rfl, inc_le hd2Inc hd2Lt⟩
                                      · fsteps_nogrp
                                        fjoin (fun _ mlag2 => DarkCovState sigPtr rnPtr darkPtr
                                          sws0.length rws0.length dws R mlag2)
                                        · ftactic =>
                                          rename_i mlag2 hStL2; sym =>
                                            fsteps_nogrp
                                            · tactic => exact dec_sub hlagInc hlagLt1
                                            · tactic => exact ⟨inc_le hlagInc hlagLt1, hStL2⟩
                                        · fsteps_nogrp
                                          · fjoin_same (fun _ => True)
                                            · fsteps_nogrp; tactic =>
                                                refine ⟨sws3, _, hsL3, ?_,
                                                  sep_cast (by assumption) (by fperm)⟩
                                                exact Eq.trans (by assumption) hrL3
                                            · fsteps_nogrp; all_goals tactic => trivial
                                          · tactic =>
                                            refine ⟨sws3, _, hsL3, ?_,
                                              sep_cast (by assumption) (by fperm)⟩
                                            exact Eq.trans (by assumption) hrL3
                              · tactic => exact hQ sws3 rws3 mlag hsL3 hrL3 hmlag
                      · fsteps_nogrp
                        · tactic => exact Nat.lt_trans (by assumption) (Nat.sub_lt hn1 (by decide))
                        · tactic =>
                          rw [bv64_sub_small (a := n) (b := 1) hn1, h1]
                          exact Nat.sub_lt hn1 (by decide)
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
private theorem spc1_has_band (C : BuildCtx) {outB : Nat} (h1 : outB ≤ spcMaxBw)
    (h2 : ∀ mCap : Nat, C.mBV.toNat ≤ mCap → outB ≤ 2 * mCap + 16) :
    8 + 2 * ((outB + 1) * C.n) ≤ C.spc1Len := by
  rcases C.hmCap with ⟨mCap, hmLe, hspc⟩
  have hle : outB ≤ min spcMaxBw (2 * mCap + 16) := Nat.le_min.mpr ⟨h1, h2 mCap hmLe⟩
  unfold scSpc1MaxBytes spc1HdrBytes at hspc; dsimp only at hspc
  have hmin : min spcMaxBw (min spcMaxBw (2 * mCap + 16)) = min spcMaxBw (2 * mCap + 16) :=
    Nat.min_eq_right (Nat.min_le_left _ _)
  rw [hmin] at hspc
  have hmul : (outB + 1) * C.n ≤ (min spcMaxBw (2 * mCap + 16) + 1) * C.n :=
    Nat.mul_le_mul_right C.n (Nat.add_le_add_right hle 1)
  unfold BuildCtx.n at hmul ⊢
  rw [mul_2_8_assoc] at hspc
  have h8 : (8 + 2 * ((outB + 1) * C.nBV.toNat)) * 8 ≤ C.spc1Len * 8 := by
    rw [Nat.add_mul, show 2 * ((outB + 1) * C.nBV.toNat) * 8 = 16 * ((outB + 1) * C.nBV.toNat) from
      by rw [Nat.mul_comm _ 8, ← Nat.mul_assoc]]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 16 hmul) 64)
      (le_of_add_le_left hspc)
  exact Nat.le_of_mul_le_mul_right h8 (by decide)
private theorem spc1_has_id (C : BuildCtx) : 8 + 3 * C.n ≤ C.spc1Len := by
  rcases C.hmCap with ⟨mCap, _, hspc⟩
  unfold scSpc1MaxBytes spc1HdrBytes at hspc; dsimp only at hspc
  have hmul : C.n ≤ (min spcMaxBw (min spcMaxBw (2 * mCap + 16)) + 1) * C.n :=
    Nat.le_mul_of_pos_left C.n (Nat.succ_pos _)
  unfold BuildCtx.n at hmul ⊢
  rw [mul_2_8_assoc] at hspc
  have h8 : (8 + 3 * C.nBV.toNat) * 8 ≤ C.spc1Len * 8 := by
    have h24 : 3 * C.nBV.toNat * 8 = 16 * C.nBV.toNat + C.nBV.toNat * 8 := by
      rw [Nat.mul_comm (3 * C.nBV.toNat) 8, ← Nat.mul_assoc 8 3, show 8 * 3 = 16 + 8 from rfl,
        Nat.add_mul, Nat.mul_comm 8]
    rw [Nat.add_mul, h24, ← Nat.add_assoc]
    exact Nat.le_trans
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 16 hmul) 64) _) hspc
  exact Nat.le_of_mul_le_mul_right h8 (by decide)
private theorem spc1_split_id {base : BitVec 64} {ws : List (BitVec 64)} {n : Nat}
    (h : 8 + 3 * n ≤ ws.length) :
    array64 base ws =
      (array64 base (ws.take 8) ⋆ array64 (base + BitVec.ofNat 64 (8 * 8)) ((ws.drop 8).take n) ⋆
        array64 (base + BitVec.ofNat 64 (8 * (8 + n))) ((ws.drop (8 + n)).take n) ⋆
        array64 (base + BitVec.ofNat 64 (8 * (8 + 2 * n))) ((ws.drop (8 + 2 * n)).take n) ⋆
        array64 (base + BitVec.ofNat 64 (8 * (8 + 3 * n))) (ws.drop (8 + 3 * n))) := by
  have h3 : 8 + 2 * n + n ≤ ws.length := (add_k_mul 8 n 2).symm ▸ h
  have h2 : 8 + n + n ≤ ws.length :=
    (Nat.add_assoc 8 n n ▸ (Nat.two_mul n).symm ▸ le_of_add_le_left h3)
  have h1 : 8 + n ≤ ws.length := le_of_add_le_left h2
  rw [array64_split_at base ws 8 (le_of_add_le_left h1), array64_split_add base (ws.drop 8) 8 n
      (List.length_drop ▸ Nat.le_sub_of_add_le' h1),
    List.drop_drop,
    array64_split_add base (ws.drop (8 + n)) (8 + n) n
      (List.length_drop ▸ Nat.le_sub_of_add_le' h2),
    List.drop_drop, show 8 + n + n = 8 + 2 * n from by rw [Nat.add_assoc, ← Nat.two_mul],
    array64_split_add base (ws.drop (8 + 2 * n)) (8 + 2 * n) n
      (List.length_drop ▸ Nat.le_sub_of_add_le' h3),
    List.drop_drop, add_k_mul 8 n 2]; fperm
private theorem spc1_join_id {base : BitVec 64} {n : Nat} (hW lW wW mW tW : List (BitVec 64))
    (hh : hW.length = 8) (hl : lW.length = n) (hw : wW.length = n) (hm : mW.length = n) :
    (array64 base hW ⋆ array64 (base + BitVec.ofNat 64 (8 * 8)) lW ⋆
      array64 (base + BitVec.ofNat 64 (8 * (8 + n))) wW ⋆
      array64 (base + BitVec.ofNat 64 (8 * (8 + 2 * n))) mW ⋆
      array64 (base + BitVec.ofNat 64 (8 * (8 + 3 * n))) tW) =
      array64 base (hW ++ lW ++ wW ++ mW ++ tW) := by
  repeat rw [array64_append]
  simp only [List.length_append, hh, hl, hw, hm,
    show 8 + n + n = 8 + 2 * n from by rw [Nat.add_assoc, ← Nat.two_mul],
    add_k_mul 8 n 2, sep_assoc]
private theorem spc1_band_focus {base bandEnt : BitVec 64} {ws : List (BitVec 64)}
    (h : 8 + 2 * bandEnt.toNat ≤ ws.length) :
    ∃ (lWs mWs : List (BitVec 64)) (F : Mem 64 → Prop),
      lWs.length = bandEnt.toNat ∧ mWs.length = bandEnt.toNat ∧
      array64 base ws = (array64 (base + 64) lWs ⋆ array64 (base + 64 + bandEnt * 8) mWs ⋆ F) ∧
      ∀ (lWs' mWs' : List (BitVec 64)), lWs'.length = bandEnt.toNat → mWs'.length = bandEnt.toNat →
        ∃ ws' : List (BitVec 64), ws'.length = ws.length ∧
          (array64 (base + 64) lWs' ⋆ array64 (base + 64 + bandEnt * 8) mWs' ⋆ F) =
            array64 base ws' := by
  let b := bandEnt.toNat
  have h2b : 8 + b + b = 8 + 2 * b := by rw [Nat.add_assoc, ← Nat.two_mul]
  have hb2 : 8 + b + b ≤ ws.length := h2b.symm ▸ h
  have hb1 : 8 + b ≤ ws.length := le_of_add_le_left hb2
  have hb0 : 8 ≤ ws.length := le_of_add_le_left hb1
  have hlAddr : base + BitVec.ofNat 64 (8 * 8) = base + 64 := rfl
  have hmAddr : base + BitVec.ofNat 64 (8 * (8 + b)) = base + 64 + bandEnt * 8 :=
    (bv64_ptr_mul8_step (a := 8) rfl bandEnt rfl).symm
  refine ⟨(ws.drop 8).take b, (ws.drop (8 + b)).take b, array64 base (ws.take 8) ⋆
      array64 (base + BitVec.ofNat 64 (8 * (8 + 2 * b))) (ws.drop (8 + 2 * b)),
    len_drop_take hb1, len_drop_take hb2, ?_, ?_⟩
  · rw [array64_split_at base ws 8 hb0,
      array64_split_add base (ws.drop 8) 8 b (List.length_drop ▸ Nat.le_sub_of_add_le' hb1),
      List.drop_drop,
      array64_split_add base (ws.drop (8 + b)) (8 + b) b
        (List.length_drop ▸ Nat.le_sub_of_add_le' hb2),
      List.drop_drop, h2b, hlAddr, hmAddr]; fperm
  · intro l' m' hl' hm'
    have htk8 : (ws.take 8).length = 8 := List.length_take_of_le hb0
    refine ⟨ws.take 8 ++ l' ++ m' ++ ws.drop (8 + 2 * b), by
      rw [List.length_append, List.length_append, List.length_append, htk8, hl', hm',
        List.length_drop, h2b]; exact Nat.add_sub_of_le h, ?_⟩
    repeat rw [array64_append]
    simp only [List.length_append, htk8, hl', hm']
    rw [h2b, hlAddr, hmAddr]; fperm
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
    · simp [h32, Nat.lt_trans h32 (by decide : 32 < 40)]
    · simp [h32, bv64_bit_zero_of_lt nBV 32 i hi hn (Nat.le_of_not_lt h32)]
  have h2 : ((nBV ||| (fmBV <<< (32 : Nat)) ||| (nbBV <<< (40 : Nat))) >>> (32 : Nat)) &&& 255#64 =
      fmBV := by
    ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_ushiftRight, bv64_mask8_bit i hi]
    by_cases h8 : i < 8
    · have h32i : 32 + i < 64 := Nat.lt_trans (Nat.add_lt_add_left h8 32) (by decide)
      rw [decide_eq_true h8, Bool.and_true, BitVec.getLsbD_eq_getElem h32i]
      simp [BitVec.getElem_or, BitVec.getElem_shiftLeft,
        bv64_bit_zero_of_lt nBV 32 (32 + i) h32i hn (Nat.le_add_right 32 i),
        Nat.not_lt.mpr (Nat.le_add_right 32 i), Nat.add_lt_add_left h8 32]
    · simp [h8, bv64_bit_zero_of_lt fmBV 8 i hi (Nat.lt_of_le_of_lt hfm (by decide))
        (Nat.le_of_not_lt h8)]
  have h3 : ((nBV ||| (fmBV <<< (32 : Nat)) ||| (nbBV <<< (40 : Nat))) >>> (40 : Nat)) &&& 255#64 =
      nbBV := by
    ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_ushiftRight, bv64_mask8_bit i hi]
    by_cases h8 : i < 8
    · have h40i : 40 + i < 64 := Nat.lt_trans (Nat.add_lt_add_left h8 40) (by decide)
      have hge32 : 32 ≤ 40 + i := Nat.le_trans (by decide) (Nat.le_add_right 40 i)
      have hsub : 40 + i - 32 = 8 + i := by
        rw [Nat.add_comm 40 i, Nat.add_sub_assoc (by decide : 32 ≤ 40), Nat.add_comm]
      rw [decide_eq_true h8, Bool.and_true, BitVec.getLsbD_eq_getElem h40i]
      simp [BitVec.getElem_or, BitVec.getElem_shiftLeft,
        bv64_bit_zero_of_lt nBV 32 (40 + i) h40i hn hge32,
        bv64_bit_zero_of_lt fmBV 8 (40 + i - 32) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) h40i)
          (Nat.lt_of_le_of_lt hfm (by decide)) (hsub.symm ▸ Nat.le_add_right 8 i),
        Nat.not_lt.mpr hge32, Nat.not_lt.mpr (Nat.le_add_right 40 i)]
    · simp [h8, bv64_bit_zero_of_lt nbBV 8 i hi (Nat.lt_of_le_of_lt hnb (by decide))
        (Nat.le_of_not_lt h8)]
  exact ⟨congrArg BitVec.toNat h1, congrArg BitVec.toNat h2, congrArg BitVec.toNat h3⟩
private theorem pack_cap_flags_lo32 {nBV spFl shFl : BitVec 64} (hn : nBV.toNat < 2 ^ 32) :
    ((nBV ||| (spFl <<< (32 : Nat)) ||| (shFl <<< (33 : Nat))) &&& 0xFFFFFFFF#64).toNat =
      nBV.toNat := by
  have h1 : (nBV ||| (spFl <<< (32 : Nat)) ||| (shFl <<< (33 : Nat))) &&& 0xFFFFFFFF#64 = nBV := by
    ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_shiftLeft,
      bv64_mask32_bit i hi]
    by_cases h32 : i < 32
    · simp [h32, Nat.lt_trans h32 (by decide : 32 < 33)]
    · simp [h32, bv64_bit_zero_of_lt nBV 32 i hi hn (Nat.le_of_not_lt h32)]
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
  unfold buildIdentitySub; have hFalse : Q (false, ()) mem := buildPost_of_split hQ false hSt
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
          bv64_mul_small (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hnMax) (by decide))
        exact (bv64_ptr_mul8_step (a := 8) rfl ((2 : BitVec 64) * C.nBV) h2n).symm
      have hSpcWs : 8 + 3 * C.n ≤ spc1Ws.length := hspcL.symm ▸ hSpcId
      have hSpcSp := spc1_split_id (base := C.spc1Ptr) (ws := spc1Ws) (n := C.n) hSpcWs
      rw [hlAddr, hwAddr, hmAddr] at hSpcSp
      let hdrWs := spc1Ws.take 8; let lWs0 := (spc1Ws.drop 8).take C.n
      let wWs0 := (spc1Ws.drop (8 + C.n)).take C.n; let mWs0 := (spc1Ws.drop (8 + 2 * C.n)).take C.n
      let tWs := spc1Ws.drop (8 + 3 * C.n)
      have hb3 : 8 + 2 * C.n + C.n ≤ spc1Ws.length := (add_k_mul 8 C.n 2).symm ▸ hSpcWs
      have hb2 : 8 + C.n + C.n ≤ spc1Ws.length :=
        (Nat.add_assoc 8 C.n C.n ▸ (Nat.two_mul C.n).symm ▸ le_of_add_le_left hb3)
      have hb1 : 8 + C.n ≤ spc1Ws.length := le_of_add_le_left hb2
      have hLs : hdrWs.length = 8 ∧ lWs0.length = C.n ∧ wWs0.length = C.n ∧ mWs0.length = C.n ∧
          tWs.length = C.spc1Len - (8 + 3 * C.n) :=
        ⟨List.length_take_of_le (le_of_add_le_left hb1), len_drop_take hb1, len_drop_take hb2,
          len_drop_take hb3, hspcL ▸ List.length_drop⟩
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
            exact ⟨Nat.zero_le _, wWs0, mWs0, lWs0, hLs.2.2.1, hLs.2.2.2.1, hLs.2.1, hmInit⟩
        · ftactic =>
          rename_i mi ihi hiLe wWs mWs lWs hwL hmL hlL hmi; have hnDef : C.n = C.nBV.toNat := rfl
          sym =>
            fsteps_nogrp
            · tactic => exact dec_sub_n (by assumption) hnMax
            · tactic =>
              exact ⟨inc_le_n (by assumption) hnMax,
                inv_of_mem3 (by assumption) (Eq.trans (by assumption) hwL)
                  (Eq.trans (by assumption) hmL) (Eq.trans (by assumption) hlL)⟩
            · ftactic =>
              have hJ := spc1_join_id (base := C.spc1Ptr) hdrWs lWs wWs mWs tWs hLs.1 hlL hwL hmL
              rw [hlAddr, hwAddr, hmAddr] at hJ
              refine build_id_wr_hdr_wp C (le_of_add_le_left hSpcId)
                (hBack len' (hdrWs ++ lWs ++ wWs ++ mWs ++ tWs) sigW maskW rnW wW tmpW normsW fW mi
                  (by simp only [List.length_append, hLs.1, hlL, hwL, hmL, hLs.2.2.2.2,
                        show 8 + C.n + C.n = 8 + 2 * C.n from by rw [Nat.add_assoc, ← Nat.two_mul],
                        add_k_mul 8 C.n 2]
                      exact Nat.add_sub_of_le hSpcId)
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
  unfold buildPresPostCSub; have h1 : (1 : BitVec 64).toNat = 1 := rfl
  refine call_sort_f64_prefix hSort (ws := n0W) (Nat.le_trans hnsLe hpMax) (hn0L.symm ▸ hnsLe)
    (sep_cast hmc (by fperm)) fun n0S m1 hn0SL hm1 => ?_
  sym =>
    fsteps_nogrp
    ftactic =>
      refine call_sort_f64_prefix hSort (ws := n1W) (Nat.le_trans hnsLe hpMax) (hn1L.symm ▸ hnsLe)
        (sep_cast hm1 (by fperm)) fun n1S m2 hn1SL hm2 => ?_
      have hmid : (ns >>> (1 : Nat)).toNat = ns.toNat / 2 := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have hdivLt : ns.toNat / 2 < ns.toNat := Nat.div_lt_self hns1 (by decide)
      have hmedB : ns.toNat / 2 < n0S.length ∧ ns.toNat / 2 < n1S.length :=
        ⟨(hn0SL.trans hn0L).symm ▸ Nat.lt_of_lt_of_le hdivLt hnsLe,
          (hn1SL.trans hn1L).symm ▸ Nat.lt_of_lt_of_le hdivLt hnsLe⟩
      have hnsNe0 : ns ≠ 0#64 := fun h => by rw [h] at hns1; exact absurd hns1 (by decide)
      have hEvenSub : (ns &&& (1 : BitVec 64)) ≠ (1 : BitVec 64) →
          (ns >>> (1 : Nat) - (1 : BitVec 64)).toNat = ns.toNat / 2 - 1 ∧ 1 ≤ ns.toNat / 2 := by
        intro hne
        have hodd : (ns &&& (1 : BitVec 64)).toNat ≠ 1 := fun heq => hne (BitVec.eq_of_toNat_eq heq)
        rw [BitVec.toNat_and, h1, Nat.and_one_is_mod] at hodd
        have hmod0 : ns.toNat % 2 = 0 := Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne
            (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) hodd)) (Nat.zero_le _)
        have hdivPos : 1 ≤ ns.toNat / 2 := Nat.pos_of_ne_zero fun h0 => Nat.ne_of_gt hns1
            (by rw [← Nat.div_add_mod ns.toNat 2, h0, hmod0])
        exact ⟨by rw [bv64_sub_small (hmid.symm ▸ hdivPos), hmid, h1], hdivPos⟩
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
              exact hDone lW mW n0S n1S mF hlW hmW (hn0SL.trans hn0L) (hn1SL.trans hn1L)
                (sep_cast hmF (by fperm))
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
                    exact ⟨Nat.zero_le _, lWs0, mWs0, hlL0, hmL0, sep_cast hm2 (by fperm)⟩
                · ftactic =>
                  rename_i mt iht htLe lW mW hlW hmW hmt
                  sym =>
                    fsteps_nogrp
                    · tactic => exact dec_sub_tot (by assumption) hbandMax
                    · tactic =>
                      rename_i pkM _ hpkM hmNew
                      refine ⟨inc_le_tot (by assumption) hbandMax, _, pkM, ?_, hpkM.trans hmW,
                        sep_cast hmNew (by fperm)⟩
                      exact Eq.trans (by assumption) hlW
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
  have hbandMax : bandEnt.toNat ≤ 65 * 1048576 :=
    hbandEq.symm ▸ Nat.mul_le_mul (Nat.add_le_add_right houtBLe 1) hnMax
  have h1 : (1 : BitVec 64).toNat = 1 := rfl; have h32 : (32 : BitVec 64).toNat = 32 := rfl
  refine wp_join_group (ts := [i64]) (fun _ mJ => BuildSplitState C mJ)
    (fun _ _ mJ hStJ => build_pres_wr_hdr_wp C (le_of_add_le_left hSpcB) hStJ hQ) (fun Jp hJp => ?_)
  sym =>
    fsteps_nogrp
    · ftactic =>
      obtain ⟨len', spc1Ws, sigW, maskW, rnW, wW, tmpW, normsW, fW, F0, hspcL, h7, h8, h9, h10, h11,
        h12, h13, hm, hBack⟩ := hSt.focus_core
      obtain ⟨lWs0, mWs0, Fspc, hlL0, hmL0, hSpcSp, hSpcJ⟩ :=
        spc1_band_focus (base := C.spc1Ptr) (bandEnt := bandEnt) (ws := spc1Ws)
          (hspcL.symm ▸ hbandEq.symm ▸ hSpcB)
      rw [← hmOutEq, ← hlOutEq] at hSpcSp
      have hpLen8 : 8 + C.n * C.p ≤ C.pws.length := le_of_add_le_left C.hpLen
      have hProbSp := array64_slice_split C.probPtr C.pws 8 (C.n * C.p) hpLen8
      rw [← C.hxInPtr] at hProbSp
      let xWs := (C.pws.drop 8).take (C.n * C.p)
      have hxL : xWs.length = C.n * C.p := len_drop_take hpLen8
      let n0Ws0 := normsW.take C.p; let n1Ws0 := normsW.drop C.p
      let norms1Ptr := C.normsPtr + C.pBV * 8
      have hn1Ptr : C.normsPtr + BitVec.ofNat 64 (8 * C.p) = norms1Ptr := by
        dsimp only [norms1Ptr]; rw [bv64_mul8_eq C.pBV rfl]; rfl
      have hpLeN : C.p ≤ normsW.length := h12.symm ▸ Nat.le_mul_of_pos_left C.p (by decide)
      have hNormsSp := array64_split_at C.normsPtr normsW C.p hpLeN; rw [hn1Ptr] at hNormsSp
      have hn0L0 : n0Ws0.length = C.p := List.length_take_of_le hpLeN
      have hn1L0 : n1Ws0.length = C.p := by
        dsimp only [n1Ws0]; rw [List.length_drop, h12, Nat.two_mul, Nat.add_sub_cancel]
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
        refine hBack len' spc1Ws' sigW maskW rnW wW tmpW (n0W ++ n1W) fW mF (hspcL'.trans hspcL)
          h7 h8 h9 h10 h11 (by rw [List.length_append, hn0W, hn1W, ← Nat.two_mul]) h13 ?_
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
          have hns1 : 1 ≤ ns.toNat := hns.symm ▸ Nat.le_min.mpr ⟨hp1, by decide⟩
          have hnsLeP : ns.toNat ≤ C.p := hns ▸ Nat.min_le_left _ _
          have hns32 : ns.toNat ≤ 32 := hns ▸ Nat.min_le_right _ _
          have hnsNe : ns ≠ 0#64 := fun h => by rw [h] at hns1; exact absurd hns1 (by decide)
          sym =>
            fsteps_nogrp
            fjoin_same (fun (st : BitVec 64) =>
              st.toNat = if ns.toNat < C.p then C.p / ns.toNat else 1)
            · ftactic =>
              rename_i st hst; sym =>
                fsteps_nogrp
                floop_inv (inv := fun (_, c, ()) mc => c.toNat ≤ ns.toNat ∧
                    ∃ n0W n1W : List (BitVec 64), n0W.length = C.p ∧ n1W.length = C.p ∧
                      (array64 norms1Ptr n1W ⋆ (array64 C.normsPtr n0W ⋆
                        (array64 lOutPtr lWs0 ⋆ array64 mOutPtr mWs0 ⋆
                          array64 C.xInPtr xWs ⋆ Rloc))) mc)
                  (μ := fun (_, c, ()) => ns.toNat - c.toNat)
                · fjump; tactic =>
                    exact ⟨Nat.zero_le _, n0Ws0, n1Ws0, hn0L0, hn1L0, sep_cast hm0 (by fperm)⟩
                · ftactic =>
                  rename_i mc ihc hcLe n0W n1W hn0L hn1L hmc; sym =>
                    fsteps_nogrp
                    · ftactic =>
                      have hcLt : c.toNat < ns.toNat := by assumption
                      have hcInc := bv_inc_n hcLt (Nat.le_trans hns32 (by decide))
                      have hcolLt := stride_col_lt hns1 hnsLeP hst hcLt
                      obtain ⟨xjWs, Fx, hxjL, hXsp⟩ :=
                        array64_col_focus (base := C.xInPtr) (xs := xWs) (cBV := c) (stBV := st)
                          (nBV := C.nBV) hcolLt rfl C.hpMax C.hnMax (hxL.symm ▸ Nat.le_refl _)
                      let xjPtr := C.xInPtr + c * st * C.nBV * 8
                      let Rx : Mem 64 → Prop := Fx ⋆ Rloc
                      have hmc' : (array64 norms1Ptr n1W ⋆ (array64 C.normsPtr n0W ⋆
                          (array64 lOutPtr lWs0 ⋆ (array64 mOutPtr mWs0 ⋆
                            (array64 xjPtr xjWs ⋆ Rx))))) mc := by
                        rw [hXsp] at hmc; exact sep_cast hmc (by dsimp only [Rx, xjPtr]; fperm)
                      clear hmc; sym =>
                        fsteps_nogrp
                        floop_inv (inv := fun (i, _, _, ()) mi => mi = mc ∧ i.toNat ≤ C.n)
                          (μ := fun (i, _, _, ()) => C.n - i.toNat)
                        · fjump; tactic => exact ⟨rfl, Nat.zero_le _⟩
                        · ftactic =>
                          rename_i ihi hiLe; sym =>
                            fsteps_nogrp
                            · ftactic =>
                              have hiLt : i.toNat < C.n := by assumption
                              have hiInc := bv_inc_n hiLt hnMax
                              have hnm1 : (C.nBV - (1 : BitVec 64)).toNat = C.n - 1 :=
                                bv64_sub_small hn1
                              have hnm1i : (C.nBV - (1 : BitVec 64) - i).toNat =
                                  C.n - 1 - i.toNat := by
                                rw [bv64_sub_small (hnm1.symm ▸ Nat.le_pred_of_lt hiLt), hnm1]
                              sym =>
                                fsteps_nogrp
                                fjoin_same (fun (dm : BitVec 64) =>
                                  dm.toNat ≤ outB.toNat ∧ dm.toNat ≤ C.n - 1 - i.toNat)
                                · ftactic =>
                                  rename_i dm hdm1 hdm2
                                  have hdm64 : dm.toNat ≤ 64 := Nat.le_trans hdm1 houtBLe
                                  sym =>
                                    fsteps_nogrp
                                    floop_inv
                                      (inv := fun (_, d, ()) md => md = mc ∧ d.toNat ≤ dm.toNat + 1)
                                      (μ := fun (_, d, ()) => dm.toNat + 1 - d.toNat)
                                    · fjump; tactic => exact ⟨rfl, Nat.zero_le _⟩
                                    · ftactic =>
                                      rename_i ihd hdLe; sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                          have hdLeDm : d.toNat ≤ dm.toNat := by assumption
                                          have hdLt1 := Nat.lt_succ_of_le hdLeDm
                                          have hdInc := bv_inc_n hdLt1
                                            (Nat.le_trans (Nat.add_le_add_right hdm64 1)
                                              (by decide))
                                          have ⟨hdn, hdni, hidxLt⟩ := mat_idx_bds
                                            (Nat.lt_succ_of_le (Nat.le_trans hdLeDm hdm1))
                                            (Nat.le_trans (Nat.add_le_add_right houtBLe 1)
                                              (by decide)) hiLt hnMax
                                            (Nat.le_of_eq (hbandEq.symm.trans hlL0.symm))
                                          have hid : (i + d).toNat = i.toNat + d.toNat :=
                                            bv64_add_small (Nat.lt_of_le_of_lt
                                              (Nat.add_le_add (Nat.le_trans (Nat.le_of_lt hiLt)
                                                hnMax) (Nat.le_trans hdLeDm hdm64)) (by decide))
                                          sym =>
                                            fsteps_nogrp
                                            · tactic => exact dec_sub hdInc hdLt1
                                            · tactic => exact ⟨rfl, inc_le hdInc hdLt1⟩
                                        · tactic => exact dec_sub hiInc hiLt
                                        · tactic => exact ⟨rfl, inc_le hiInc hiLt⟩
                                · fsteps_nogrp
                                  · tactic =>
                                      exact ⟨Nat.le_refl _,
                                        sub_sub_comm1 C.n i.toNat ▸ Nat.le_of_lt (by assumption)⟩
                                  · tactic =>
                                      exact ⟨hnm1i ▸ sub_sub_comm1 C.n i.toNat ▸ by assumption,
                                        hnm1i ▸ Nat.le_refl _⟩
                            · tactic => exact dec_sub hcInc hcLt
                            · tactic =>
                              rename_i pk0 _ hpk0 _ _ _ pk1 _ hpk1 hmN
                              refine ⟨inc_le hcInc hcLt, pk0, pk1, hpk0.trans hn0L, hpk1.trans hn1L,
                                ?_⟩
                              rw [hXsp]; exact sep_cast hmN (by dsimp only [Rx, xjPtr]; fperm)
                    · ftactic =>
                      exact build_pres_post_c_wp hSort C.hpMax hns1 hnsLeP hbandMax hlL0 hmL0
                        hn0L hn1L (sep_cast hmc (by fperm))
                        fun lW mW n0S n1S mF hlW hmW hn0S hn1S hmF =>
                          hJp _ mF (hRejoin lW mW n0S n1S mF hlW hmW hn0S hn1S
                            (sep_cast hmF (by fperm)))
            · fsteps_nogrp
              · tactic => rw [BitVec.toNat_udiv, ite_eq_left (by assumption)]; rfl
              · tactic => rw [ite_eq_right (by assumption)]; exact h1
        · fsteps_nogrp
          · tactic => exact (Nat.min_eq_left (Nat.le_of_lt (by assumption))).symm
          · tactic => exact (Nat.min_eq_right (Nat.le_of_not_lt (by assumption))).symm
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
  unfold buildPostModeSub; have hn1 := C.hn1; have hnMax := C.hnMax; unfold bwenMaxDim at hnMax
  have hFalse : Q (false, ()) mem := buildPost_of_split hQ false hSt
  have hnm1 : (C.nBV - (1 : BitVec 64)).toNat = C.n - 1 := bv64_sub_small hn1
  have h2fm : ((2 : BitVec 64) * filtMBV).toNat = 2 * filtMBV.toNat :=
    bv64_mul_small (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hfmLe) (by decide))
  sym =>
    fsteps_nogrp
    fjoin_same (fun (outB : BitVec 64) => outB.toNat = min (C.n - 1) (2 * filtMBV.toNat))
    · ftactic =>
      rename_i outB houtB
      have houtBLe : outB.toNat ≤ spcMaxBw :=
        houtB.symm ▸ Nat.le_trans (Nat.min_le_right _ _) (Nat.mul_le_mul_left 2 hfmLe)
      have houtBMax : ∀ mCap : Nat, C.mBV.toNat ≤ mCap → outB.toNat ≤ 2 * mCap + 16 :=
        fun mCap hm => houtB.symm ▸ Nat.le_trans (Nat.min_le_right _ _) (hfmCap mCap hm)
      have hSpcB := spc1_has_band C houtBLe houtBMax
      sym =>
        fcall hCondSz; rename_i csize; fsteps_nogrp
        · tactic => exact hFalse
        · ftactic =>
          have hob1 := bv_inc_n (Nat.lt_succ_of_le houtBLe) (by decide)
          have hbandEq : ((outB + (1 : BitVec 64)) * C.nBV).toNat = (outB.toNat + 1) * C.n := by
            have hmul : (outB.toNat + 1) * C.n ≤ 65 * 1048576 :=
              Nat.mul_le_mul (Nat.add_le_add_right houtBLe 1) hnMax
            rw [bv64_mul_small (hob1.symm ▸ Nat.lt_of_le_of_lt hmul (by decide)), hob1]; rfl
          obtain ⟨len', spc1Ws, sigW, maskW, rnW, wW, tmpW, normsW, fW, F0, hspcL, h7, h8, h9, h10,
            h11, h12, h13, hm, hBack⟩ := hSt.focus_core
          let bandEnt := (outB + (1 : BitVec 64)) * C.nBV
          let lOutPtr := C.spc1Ptr + 64; let mOutPtr := C.spc1Ptr + 64 + bandEnt * 8
          obtain ⟨lWs0, mWs0, Fspc, hlL0, hmL0, hSpcSp, hSpcJ⟩ :=
            spc1_band_focus (base := C.spc1Ptr) (bandEnt := bandEnt) (ws := spc1Ws)
              (hspcL.symm ▸ hbandEq.symm ▸ hSpcB)
          let Rchol : Mem 64 → Prop := array64 C.probPtr C.pws ⋆ array64 C.cfgPtr C.cws ⋆
            cell64 C.spc1LenPtr len' ⋆ Fspc ⋆ array64 C.sigEffPtr sigW ⋆ array64 C.maskPtr maskW ⋆
            array64 C.rnPtr rnW ⋆ array64 C.tmpNPtr tmpW ⋆ array64 C.normsPtr normsW ⋆ F0
          have hmChol : (array64 mOutPtr mWs0 ⋆ array64 lOutPtr lWs0 ⋆
              array64 C.fStackPtr fW ⋆ array64 C.wStackPtr wW ⋆ Rchol) mem := by
            rw [hSpcSp] at hm; exact sep_cast hm (by dsimp only [Rchol, lOutPtr, mOutPtr]; fperm)
          have hpk := pack_nmn_bits (nBV := C.nBV) (fmBV := filtMBV) (nbBV := nblkBV)
            (Nat.lt_of_le_of_lt hnMax (by decide)) hfmLe hnb3
          have hfGe : nblkBV.toNat * (C.n * (2 * filtMBV.toNat + 1)) ≤ fW.length := by
            rw [h13]; unfold BuildCtx.fLen BuildCtx.wMax
            have h1 := Nat.mul_le_mul_left C.n
              (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hfmMc) 1)
            have h2 := Nat.mul_le_mul hnb3 h1; rw [Nat.mul_assoc]; exact h2
          have hwGe : nblkBV.toNat * C.n ≤ wW.length := by
            rw [h10]; exact Nat.mul_le_mul_right C.n hnb3
          sym =>
            fsteps_nogrp; ftactic =>
              refine call_form_normal_chol hChol hpk.1 hpk.2.1 hpk.2.2 hfGe hwGe
                (by rw [hmL0, hbandEq, houtB]; exact Nat.le_refl _)
                (by rw [hlL0, hbandEq, houtB]; exact Nat.le_refl _) hmChol
                fun ok mWs' lWs' m1 hmL' hlL' hm1 => ?_
              obtain ⟨spc1Ws', hspcL', hJ⟩ := hSpcJ lWs' mWs' (hlL'.trans hlL0) (hmL'.trans hmL0)
              have hSt1 : BuildSplitState C m1 := by
                refine hBack len' spc1Ws' sigW maskW rnW wW tmpW normsW fW m1
                  (hspcL'.trans hspcL) h7 h8 h9 h10 h11 h12 h13 ?_
                rw [← hJ]; exact sep_cast hm1 (by dsimp only [Rchol, lOutPtr, mOutPtr]; fperm)
              cases ok
              · sym => fsteps; tactic => exact buildPost_of_split hQ false hSt1
              · sym => fstep; tactic =>
                  exact build_pres_scale_and_wr_wp hSort C houtBLe houtBMax hbandEq rfl rfl hSt1 hQ
    · fsteps_nogrp
      · tactic => exact hnm1.trans (Nat.min_eq_left (Nat.le_of_lt (by assumption))).symm
      · tactic => exact h2fm.trans (Nat.min_eq_right (by assumption)).symm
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
      hJm (iV, 1#64, C.arQBV, ()) m' ⟨by decide, Nat.le_trans harQLe (by decide),
        Nat.le_min.mpr ⟨Nat.le_trans harQLe (by decide), Nat.le_trans harQLe (Nat.le_add_left 8 _)⟩,
        fun _ _ => Nat.le_trans (Nat.mul_le_mul_left 2 harQLe) (Nat.le_add_left 16 _), hSt'⟩)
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
                hJf (iV, 3#64, C.mBV, ()) m' ⟨by decide, hmLe,
                  Nat.le_min.mpr ⟨hmLe, Nat.le_add_right _ _⟩,
                  fun _ hm => Nat.le_trans (Nat.mul_le_mul_left 2 hm) (Nat.le_add_right _ _), hSt'⟩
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
  have hpLen8 : 8 + C.n * C.p ≤ C.pws.length := le_of_add_le_left C.hpLen
  have hPsp := array64_slice_split C.probPtr C.pws 8 (C.n * C.p) hpLen8
  rw [← C.hxInPtr] at hPsp
  let xWs := (C.pws.drop 8).take (C.n * C.p)
  let Rsh : Mem 64 → Prop := array64 C.probPtr (C.pws.take 8) ⋆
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
    (len_drop_take hpLen8).symm ▸ Nat.le_refl _, h5.symm ▸ Nat.le_refl _,
    fun rc sxW' m' hsx' hm' => ?_⟩
  refine hk rc m' ⟨len', spc1Ws, smallW, k012W, extW, araW, arivW, sxW', snW, sigW, maskW, rnW,
    wW, tmpW, normsW, fW, tailW, hspcL, h0, h1, h2, h3, h4, hsx'.trans h5, h6, h7, h8, h9, h10, h11,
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
  refine ⟨C.hnMax, C.hnDarkLe, dWs, tmpW, rnW, Rd, hmD, (len_drop_take hoffBd).symm ▸ Nat.le_refl _,
    h11.symm ▸ Nat.le_mul_of_pos_left C.n (by decide), h9.symm ▸ Nat.le_refl _,
    fun tmpW' rnW' m' htmp' hrn' hm' => hk m' (hBack len' spc1Ws sigW maskW rnW' wW tmpW' normsW fW
      m' hspcL h7 h8 (hrn'.trans h9) h10 (htmp'.trans h11) h12 h13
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
  have hPsp := array64_slice_split C.probPtr C.pws (8 + C.nBV.toNat * C.pBV.toNat) C.n C.hpLen
  rw [← C.hyInPtr] at hPsp
  let yWs := (C.pws.drop (8 + C.nBV.toNat * C.pBV.toNat)).take C.n
  have hyL : yWs.length = C.n := len_drop_take C.hpLen
  have hsmL : (sigW ++ maskW).length = 2 * C.n := by rw [List.length_append, h7, h8, ← Nat.two_mul]
  have hSigJoin : (array64 C.sigEffPtr sigW ⋆ array64 C.maskPtr maskW) =
      array64 C.sigEffPtr (sigW ++ maskW) := by
    rw [array64_append, h7, C.hsigEffPtr, C.hmaskPtr, bv64_ptr_add, Nat.mul_add]; rfl
  have hSigSplit : ∀ ows' : List (BitVec 64), ows'.length = 2 * C.n → array64 C.sigEffPtr ows' =
        (array64 C.sigEffPtr (ows'.take C.n) ⋆ array64 C.maskPtr (ows'.drop C.n)) :=
    fun ows' howsL => by
      rw [array64_split_at C.sigEffPtr ows' C.n
          (howsL.symm ▸ Nat.le_mul_of_pos_left C.n (by decide)),
        C.hsigEffPtr, C.hmaskPtr, bv64_ptr_add, Nat.mul_add]; rfl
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
      hspcL (List.length_take_of_le (ho2n.symm ▸ Nat.le_mul_of_pos_left C.n (by decide)))
      (by rw [List.length_drop, ho2n, Nat.two_mul, Nat.add_sub_cancel])
      h9 hw' h11 h12 h13 ?_)
    rw [hPsp]; exact sep_cast hm' (by dsimp only [Rcore, yWs]; fperm)
  by_cases hes : effSig = 0#64
  · rw [hnEq]
    refine ⟨yWs, [], sigW ++ maskW, wW, array64 C.cfgPtr C.cws ⋆ array64 C.tmpNPtr tmpW ⋆ Rcore,
      ?_, hyL.symm ▸ Nat.le_refl _, fun h => absurd hes h, hsmL.symm ▸ Nat.le_refl _,
      h10.symm ▸ Nat.le_refl _, fun ok ows' wW' m' ho' hw' hm' => ?_⟩
    · rw [ite_eq_left hes]; rw [hPsp] at hm
      have hm1 : (array64 C.sigEffPtr sigW ⋆ array64 C.maskPtr maskW ⋆ array64 C.wStackPtr wW ⋆
          array64 C.yInPtr yWs ⋆ array64 C.cfgPtr C.cws ⋆ array64 C.tmpNPtr tmpW ⋆ Rcore) m :=
        sep_cast hm (by dsimp only [Rcore, yWs]; fperm)
      rw [← hSigJoin]; exact sep_cast hm1 (by fperm)
    · rw [ite_eq_left hes] at hm'
      exact hDone ok ows' wW' m' (ho'.trans hsmL) (hw'.trans h10) (sep_cast hm' (by fperm))
  · rcases heffSig with rfl | rfl
    · obtain ⟨off, hoffBd, hsp⟩ := C.hsigIn hes
      have hCsp := array64_slice_split C.cfgPtr C.cws off C.n hoffBd; rw [← hsp] at hCsp
      let sWs := (C.cws.drop off).take C.n
      let Rc : Mem 64 → Prop := array64 C.cfgPtr (C.cws.take off) ⋆
          array64 (C.cfgPtr + BitVec.ofNat 64 (8 * (off + C.n))) (C.cws.drop (off + C.n)) ⋆
          array64 C.tmpNPtr tmpW ⋆ Rcore
      rw [hnEq]
      refine ⟨yWs, sWs, sigW ++ maskW, wW, Rc, ?_, hyL.symm ▸ Nat.le_refl _,
        fun _ => (len_drop_take hoffBd).symm ▸ Nat.le_refl _, hsmL.symm ▸ Nat.le_refl _,
        h10.symm ▸ Nat.le_refl _, fun ok ows' wW' m' ho' hw' hm' => ?_⟩
      · rw [ite_eq_right hes]; rw [hPsp, hCsp] at hm
        have hm1 : (array64 C.sigEffPtr sigW ⋆ array64 C.maskPtr maskW ⋆ array64 C.wStackPtr wW ⋆
            array64 C.yInPtr yWs ⋆ array64 C.sigIn sWs ⋆ Rc) m :=
          sep_cast hm (by dsimp only [Rc, Rcore, yWs, sWs]; fperm)
        rw [← hSigJoin]; exact sep_cast hm1 (by fperm)
      · rw [ite_eq_right hes] at hm'
        refine hDone ok ows' wW' m' (ho'.trans hsmL) (hw'.trans h10) ?_
        rw [hCsp]; exact sep_cast hm' (by dsimp only [Rc, sWs]; fperm)
    · rw [hnEq]
      refine ⟨yWs, tmpW, sigW ++ maskW, wW, array64 C.cfgPtr C.cws ⋆ Rcore, ?_,
        hyL.symm ▸ Nat.le_refl _, fun _ => h11.symm ▸ Nat.le_mul_of_pos_left C.n (by decide),
        hsmL.symm ▸ Nat.le_refl _, h10.symm ▸ Nat.le_refl _, fun ok ows' wW' m' ho' hw' hm' => ?_⟩
      · rw [ite_eq_right hes]; rw [hPsp] at hm
        have hm1 : (array64 C.sigEffPtr sigW ⋆ array64 C.maskPtr maskW ⋆ array64 C.wStackPtr wW ⋆
            array64 C.yInPtr yWs ⋆ array64 C.tmpNPtr tmpW ⋆ array64 C.cfgPtr C.cws ⋆ Rcore) m :=
          sep_cast hm (by dsimp only [Rcore, yWs]; fperm)
        rw [← hSigJoin]; exact sep_cast hm1 (by fperm)
      · rw [ite_eq_right hes] at hm'
        exact hDone ok ows' wW' m' (ho'.trans hsmL) (hw'.trans h10) (sep_cast hm' (by fperm))
private theorem build_prep_post_init_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (E : BuildCalleeEnv Γ) (C : BuildCtx) {mode alpha sigmaCap delta iDead : BitVec 64}
    {sharpB : Bool} {mi : Mem 64} (hMaskEq : C.sigEffPtr + C.nBV * 8 = C.maskPtr)
    (hSt2 : BuildSplitState C mi) (hQ' : BuildPost C Q) :
    wp Γ Q X (buildPrepPostInitSub C.spc1Ptr C.spc1LenPtr C.scrPtr C.nBV C.pBV C.mflags mode
      C.nDarkBV C.rLenBV alpha sigmaCap delta C.mBV C.degBV C.arQBV C.sigIn C.rnIn C.darkIn
      C.gridIn C.xInPtr C.yInPtr C.k012Ptr C.extPtr C.arAPtr C.arIvPtr C.sxPtr C.snPtr
      C.sigEffPtr C.rnPtr C.wStackPtr C.tmpNPtr C.normsPtr C.fStackPtr sharpB iDead) mi := by
  unfold buildPrepPostInitSub; have hnM := C.hnMax; unfold bwenMaxDim at hnM
  sym =>
    fjoin (fun (es : Tup Val [i64]) m2 =>
      (es.fst = C.sigIn ∨ es.fst = C.tmpNPtr) ∧ BuildSplitState C m2)
    · ftactic =>
      rename_i effSig m2 hesEq hSt3; sym =>
        fjoin (fun (_ : Tup Val [i64]) m3 => BuildSplitState C m3)
        · ftactic =>
          rename_i iEnd m3 hSt4; sym =>
            fjoin_same (fun (_ : BitVec 64) => True)
            · ftactic =>
              rename_i spFl _; sym =>
                fjoin_same (fun (_ : BitVec 64) => True)
                · ftactic =>
                  rename_i shFl _
                  have hpk := pack_cap_flags_lo32 (nBV := C.nBV) (spFl := spFl)
                    (shFl := shFl) (Nat.lt_of_le_of_lt hnM (by decide))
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
            have hrnInL : rnInW.length = C.rLenBV.toNat := len_drop_take hoffBd
            let Rrn : Mem 64 → Prop := array64 C.probPtr C.pws ⋆ array64 C.cfgPtr (C.cws.take off) ⋆
              array64 (C.cfgPtr + BitVec.ofNat 64 (8 * (off + C.rLenBV.toNat)))
                (C.cws.drop (off + C.rLenBV.toNat)) ⋆ cell64 C.spc1LenPtr l3 ⋆
              array64 C.spc1Ptr sp3 ⋆ array64 C.sigEffPtr sg3 ⋆ array64 C.maskPtr mk3 ⋆
              array64 C.wStackPtr w3 ⋆ array64 C.tmpNPtr tm3 ⋆ array64 C.normsPtr nm3 ⋆
              array64 C.fStackPtr f3 ⋆ F0
            have hmRn : (array64 C.rnPtr rn3 ⋆ array64 C.rnIn rnInW ⋆ Rrn) m2 := by
              rw [hCsp] at hm3; exact sep_cast hm3 (by dsimp only [Rrn, rnInW]; fperm)
            clear hm3; sym =>
              fjoin_same (fun (lim : BitVec 64) => lim.toNat ≤ C.n ∧ lim.toNat ≤ C.rLenBV.toNat)
              · ftactic =>
                rename_i lim hlimN hlimR; sym =>
                  fsteps_nogrp; fjoin_same (fun (_ : BitVec 64) => True)
                  · fsteps_nogrp
                    floop_inv (inv := fun (i2, ()) mi2 => i2.toNat ≤ lim.toNat ∧
                        ∃ rn4 : List (BitVec 64), rn4.length = C.n ∧
                          (array64 C.rnPtr rn4 ⋆ array64 C.rnIn rnInW ⋆ Rrn) mi2)
                      (μ := fun (i2, ()) => lim.toNat - i2.toNat)
                    · fjump; tactic => exact ⟨Nat.zero_le _, rn3, h9', hmRn⟩
                    · ftactic =>
                      rename_i mi2 ihi2 hi2Le rn4 hrn4L hmi2; sym =>
                        fsteps_nogrp
                        · tactic => exact dec_sub_n (by assumption) (Nat.le_trans hlimN hnM)
                        · tactic =>
                          rename_i pkR _ hpkR hmR
                          exact ⟨inc_le_n (by assumption) (Nat.le_trans hlimN hnM), pkR,
                            hpkR.trans hrn4L, sep_cast hmR (by fperm)⟩
                        · tactic =>
                          refine hBack l3 sp3 sg3 mk3 rn4 w3 tm3 nm3 f3 mi2 hsp3 h7' h8' hrn4L
                            h10' h11' h12' h13' ?_
                          rw [hCsp]; exact sep_cast hmi2 (by dsimp only [Rrn, rnInW]; fperm)
                  · fsteps_nogrp; all_goals tactic => trivial
              · fsteps_nogrp
                · tactic => exact ⟨Nat.le_refl _, Nat.le_of_lt (by assumption)⟩
                · tactic => exact ⟨Nat.le_of_not_lt (by assumption), Nat.le_refl _⟩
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
  unfold buildPrepSub; have hnM := G.hnMax; have hpM := G.hpMax; unfold bwenMaxDim at hnM hpM
  have hnpEq : (G.nBV * G.pBV).toNat = G.nBV.toNat * G.pBV.toNat :=
    bv64_mul_small (Nat.lt_of_le_of_lt (Nat.mul_le_mul hnM hpM) (by decide))
  have h2nEq : ((2 : BitVec 64) * G.nBV).toNat = 2 * G.nBV.toNat :=
    bv64_mul_small (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hnM) (by decide))
  have h3nEq : ((3 : BitVec 64) * G.nBV).toNat = 3 * G.nBV.toNat :=
    bv64_mul_small (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 3 hnM) (by decide))
  have h2pEq : ((2 : BitVec 64) * G.pBV).toNat = 2 * G.pBV.toNat :=
    bv64_mul_small (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hpM) (by decide))
  let sigEffPtr := G.scrPtr + 4096 * 8; let maskPtr := sigEffPtr + G.nBV * 8
  let rnPtr := sigEffPtr + 2 * G.nBV * 8; let wStackPtr := rnPtr + G.nBV * 8
  let tmpNPtr := wStackPtr + 3 * G.nBV * 8; let normsPtr := tmpNPtr + 2 * G.nBV * 8
  have hsigP : sigEffPtr = G.scrPtr + BitVec.ofNat 64 (8 * 4096) := rfl
  have hrnP : rnPtr = G.scrPtr + BitVec.ofNat 64 (8 * (4096 + 2 * G.nBV.toNat)) :=
    bv64_ptr_mul8_step hsigP ((2 : BitVec 64) * G.nBV) h2nEq
  have hwP : wStackPtr = G.scrPtr + BitVec.ofNat 64 (8 * (4096 + 3 * G.nBV.toNat)) :=
    add_k_mul 4096 G.nBV.toNat 2 ▸ bv64_ptr_mul8_step hrnP G.nBV rfl
  have htmpP : tmpNPtr = G.scrPtr + BitVec.ofNat 64 (8 * (4096 + 6 * G.nBV.toNat)) :=
    add_km_mul 4096 G.nBV.toNat 3 3 ▸ bv64_ptr_mul8_step hwP ((3 : BitVec 64) * G.nBV) h3nEq
  have hnormsP : normsPtr = G.scrPtr + BitVec.ofNat 64 (8 * (4096 + 8 * G.nBV.toNat)) :=
    add_km_mul 4096 G.nBV.toNat 6 2 ▸ bv64_ptr_mul8_step htmpP ((2 : BitVec 64) * G.nBV) h2nEq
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
            exact ⟨Nat.zero_le _, rnW, tmpW, h9, h11, sep_cast hm1 (by dsimp only [Rinit]; fperm)⟩
        · ftactic =>
          rename_i mi ihi hiLe rnW1 tmpW1 hrn1L htmp1L hmi
          sym =>
            fsteps_nogrp
            · fjoin_same (fun (_ : BitVec 64) => True)
              · fsteps_nogrp
                · tactic => exact dec_sub_n (by assumption) hnM
                · tactic =>
                  rename_i pkR _ hpkR _ _ pkT _ hpkT hmT
                  exact ⟨inc_le_n (by assumption) hnM, pkR, pkT, hpkR.trans hrn1L,
                    hpkT.trans htmp1L, sep_cast hmT (by fperm)⟩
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
private theorem scr_cap_of_mod {n p mc m cap : Nat} (hn : n ≤ 1048576) (hp : p ≤ 1048576)
    (hmc : mc = min 32 (m + 8))
    (hle : (4096 + 3 * n * ((2 * mc + 1) % 2 ^ 64) + 8 * n + 2 * p + 256) % 2 ^ 64 ≤ cap) :
    scBuildScrF64s n p m ≤ cap := by
  unfold scBuildScrF64s; dsimp only
  have h2m1 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hmc ▸ Nat.min_le_left _ _)) 1
  have hnw := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hn) h2m1
  have htot := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hnw 4096)
    (Nat.mul_le_mul_left 8 hn)) (Nat.mul_le_mul_left 2 hp)) 256
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h2m1 (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt htot (by decide)), hmc] at hle; exact hle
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
private theorem coff_step_le {w0 d : Nat} {f mask : BitVec 64} (hne : (f &&& mask) ≠ 0#64) :
    w0 + d ≤ w0 + if (f &&& mask) != 0#64 then d else 0 := by
  rw [bne_iff_ne.mpr hne]; simp only [↓reduceIte]; exact Nat.le_refl _
private theorem build_after_guards_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (E : BuildCalleeEnv Γ) (G : BuildGuards) {alpha sigmaCap delta mode deg0 : BitVec 64}
    {mem : Mem 64} (hSt0 : G.St mem) (hQ : G.Post Q) :
    wp Γ Q X (buildAfterGuardsSub G.probPtr G.cfgPtr G.spc1Ptr G.spc1LenPtr G.scrPtr G.scrCap
      G.nBV G.pBV G.mflags alpha sigmaCap delta mode G.m0 deg0 G.arQ0 G.nDarkBV G.rLenBV) mem := by
  unfold buildAfterGuardsSub; have hFalse : Q (false, ()) mem := hQ false mem hSt0
  have hn1 := G.hn1; have hnM := G.hnMax; have hpM := G.hpMax; have hm0Le := G.hm0Le
  have harQ0Le := G.harQ0Le; have hnDarkLe := G.hnDarkLe; have hcLen := G.hcLen
  unfold bwenMaxDim at hnM hpM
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
                                  have hScrCap := scr_cap_of_mod hnM hpM hmc (by assumption)
                                  let w1 := 8 +
                                    if (G.mflags &&& 16#64) != 0#64 then G.nBV.toNat else 0
                                  let w2 := w1 +
                                    if (G.mflags &&& 32#64) != 0#64 then G.rLenBV.toNat else 0
                                  let w3 := w2 + if (G.mflags &&& 64#64) != 0#64
                                    then G.nBV.toNat * G.nDarkBV.toNat else 0
                                  have hw3Le := le_of_add_le_left hcLen
                                  have hw2Le := Nat.le_trans (Nat.le_add_right _ _) hw3Le
                                  have hw1Le := Nat.le_trans (Nat.le_add_right _ _) hw2Le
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
                                                      ⟨o, Nat.le_trans ho hw1Le, he⟩)
                                                    (fun h => let ⟨h1, o, ho, he⟩ := hrn1 h
                                                      ⟨h1, o, Nat.le_trans ho hw2Le, he⟩)
                                                    (fun h => let ⟨h1, o, ho, he⟩ := hdark1 h
                                                      ⟨h1, o, Nat.le_trans ho hw3Le, he⟩)
                                                    hgrid1 hSt0 hQ
                                                · fsteps_nogrp
                                                  · tactic =>
                                                    intro _
                                                    have hb : (G.mflags &&& 1024#64) != 0#64 :=
                                                      bne_iff_ne.mpr (by assumption)
                                                    refine ⟨w3, ?_, by rw [hcoff3]⟩
                                                    rw [hb] at hcLen
                                                    simp only [↓reduceIte] at hcLen; exact hcLen
                                                  · tactic => intro h; exact absurd rfl h
                                            · fsteps_nogrp
                                              · tactic => exact hFalse
                                              · tactic =>
                                                have hndn : (G.nBV * G.nDarkBV).toNat =
                                                    G.nBV.toNat * G.nDarkBV.toNat :=
                                                  bv64_mul_small (Nat.lt_of_le_of_lt
                                                    (Nat.mul_le_mul hnM hnDarkLe) (by decide))
                                                exact ⟨bv64_coff_step hcoff2 hndn (by assumption),
                                                  fun _ => ⟨bv64_toNat_ne_zero (by assumption), w2,
                                                    coff_step_le (by assumption), by rw [hcoff2]⟩⟩
                                              · tactic =>
                                                exact ⟨bv64_coff_skip hcoff2 (by assumption),
                                                  fun h => absurd rfl h⟩
                                        · fsteps_nogrp
                                          · tactic => exact hFalse
                                          · tactic =>
                                            exact ⟨bv64_coff_step hcoff1 rfl (by assumption),
                                              fun _ => ⟨bv64_toNat_ne_zero (by assumption), w1,
                                                coff_step_le (by assumption), by rw [hcoff1]⟩⟩
                                          · tactic =>
                                            exact ⟨bv64_coff_skip hcoff1 (by assumption),
                                              fun h => absurd rfl h⟩
                                    · fsteps_nogrp
                                      · tactic =>
                                        exact ⟨bv64_coff_step (w0 := 8) rfl rfl (by assumption),
                                          fun _ => ⟨8, coff_step_le (by assumption), rfl⟩⟩
                                      · tactic =>
                                        exact ⟨bv64_coff_skip (w0 := 8) rfl (by assumption),
                                          fun h => absurd rfl h⟩
                            · fsteps
                              · tactic =>
                                exact (Nat.min_eq_left (Nat.le_of_lt (by assumption))).symm
                              · tactic =>
                                have ha : (mBV + (8 : BitVec 64)).toNat = mBV.toNat + 8 :=
                                  bv64_add_small (Nat.lt_of_le_of_lt
                                    (Nat.add_le_add_right hmLe 8) (by decide))
                                exact ha.trans (Nat.min_eq_right (by assumption)).symm
                        · fsteps
                          · tactic =>
                            have h := clamp_bv_sub1 hn1 (by assumption) hq1Le hq1Le
                            exact ⟨h.1, h.2.2.1, h.2.2.2⟩
                          · tactic => exact ⟨fun h => absurd h (by assumption), fun _ => rfl⟩
                          · tactic =>
                            have hlt : q1.toNat < G.nBV.toNat := Nat.lt_of_not_le (by assumption)
                            exact ⟨hq1Le, fun _ => hlt, fun h => by
                              rw [h] at hlt; exact Nat.le_zero.mp (Nat.le_of_lt_succ hlt)⟩
                    · fsteps_nogrp
                      · tactic => exact Nat.le_refl 8
                      · tactic => exact harQ0Le
                  · fsteps_nogrp; all_goals tactic => trivial
              · fsteps
                · tactic =>
                  dsimp only [BuildGuards.mCap]; rw [mcap_eq]
                  exact clamp_bv_sub1 hn1 (by assumption) hm1Le hm1Cap
                · tactic => exact ⟨Nat.zero_le _, fun h => absurd h (by assumption), fun _ => rfl⟩
                · tactic =>
                  have hbd := clamp_sub1_bounds hn1
                    (Nat.le_pred_of_lt (Nat.lt_of_not_le (by assumption))) hm1Cap
                  dsimp only [BuildGuards.mCap]; rw [mcap_eq]
                  exact ⟨hm1Le, hbd.1, hbd.2.1, hbd.2.2⟩
          · fsteps; all_goals tactic =>
              by_cases h0m : G.m0.toNat = 0
              · rw [ite_eq_left h0m]
                first | exact Nat.le_refl 8 | (rw [h0m]; exact ⟨by decide, by decide⟩)
              · rw [ite_eq_right h0m]
                first
                | exact absurd (congrArg BitVec.toNat (by assumption : G.m0 = 0#64)) h0m
                | exact ⟨hm0Le, Nat.le_refl _⟩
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
      have hp2 := Nat.lt_of_lt_of_le (by decide : 2 < 8) hp8
      have hp3 := Nat.lt_of_lt_of_le (by decide : 3 < 8) hp8
      have hc2 := Nat.lt_of_lt_of_le (by decide : 2 < 8) hc8
      have hc3 := Nat.lt_of_lt_of_le (by decide : 3 < 8) hc8
      have hgetP2 := getElem_eq_getD pws 0#64 hp2 rfl
      have hgetP3 := getElem_eq_getD pws 0#64 hp3 rfl
      have hgetC2 := getElem_eq_getD cws 0#64 hc2 rfl
      have hgetC3 := getElem_eq_getD cws 0#64 hc3 rfl
      have h16 : (65535#64 : BitVec 64).toNat = 2 ^ 16 - 1 := rfl
      have hMask16 : ∀ x : BitVec 64, (x &&& 65535#64).toNat ≤ 65535 := fun x => by
        rw [BitVec.toNat_and, h16, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
      sym =>
        fsteps_nogrp
        all_goals try tactic => exact hFalse
        ftactic =>
          rcases hSpec2 with ⟨hn1, hnMax, hp1, hpMax, hpLen, hcLen, hSpcMax⟩
          have h255 : (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 := rfl
          have hm0Le : (cws[3]'hc3 &&& 255#64).toNat ≤ 32 := by
            rw [BitVec.toNat_and, h255, Nat.and_two_pow_sub_one_eq_mod]; exact by assumption
          have harQ0Le : ((cws[3]'hc3 >>> (16 : Nat)) &&& 255#64).toNat ≤ 8 := by
            rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h255,
              Nat.and_two_pow_sub_one_eq_mod]; exact by assumption
          simp only [← hgetP2, ← hgetP3, ← hgetC2, ← hgetC3] at hn1 hnMax hp1 hpMax hpLen hcLen
          simp only [← hgetP2, ← hgetC3] at hSpcMax
          exact hk ⟨probPtr, cfgPtr, spc1Ptr, spc1LenPtr, scrPtr, scrCap, pws[2]'hp2,
            pws[3]'hp3, cws[2]'hc2, cws[3]'hc3 &&& 255#64,
            (cws[3]'hc3 >>> (16 : Nat)) &&& 255#64,
            (cws[3]'hc3 >>> (24 : Nat)) &&& 65535#64,
            (cws[3]'hc3 >>> (40 : Nat)) &&& 65535#64, pws, cws, spc1Ws.length, R, hProbNe,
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
