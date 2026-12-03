/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_vector_sift
public import LeanQbe.T.Examples.Kissat.Src.Watch
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Watch.SortHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_vector_sift`
(`Proofs.Watch.kissat_vector_sift`)

Verifies `Src.Watch.kissat_vector_sift_body` against `Spec.Watch.vectorSiftSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Watch

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Src.Watch

private def WsortHoleParent (wvec ws : List (BitVec 32)) (lo n root : Nat) : Prop :=
  lo ≤ root ∧ root < n ∧
  ∀ c, c = 2 * root + 1 ∨ c = 2 * root + 2 → c < n → root ≠ lo →
    watchOff wvec (wsVal ws c) ≤ watchOff wvec (wsVal ws ((root - 1) / 2))

private def WsortMaxHeapExcept (wvec ws : List (BitVec 32)) (lo n root : Nat) : Prop :=
  ∀ i, lo ≤ i → i < n → i ≠ root →
    let p := watchOff wvec (wsVal ws i)
    (2 * i + 1 < n → watchOff wvec (wsVal ws (2 * i + 1)) ≤ p) ∧
    (2 * i + 2 < n → watchOff wvec (wsVal ws (2 * i + 2)) ≤ p)

private theorem wsortMaxHeap_sift_done {wvec ws : List (BitVec 32)} {lo n root : Nat}
    (hmax : WsortMaxHeapExcept wvec ws lo n root)
    (h1 : 2 * root + 1 < n →
      watchOff wvec (wsVal ws (2 * root + 1)) ≤ watchOff wvec (wsVal ws root))
    (h2 : 2 * root + 2 < n →
      watchOff wvec (wsVal ws (2 * root + 2)) ≤ watchOff wvec (wsVal ws root)) :
    WsortMaxHeap wvec ws lo n := fun i hlo hi =>
  if hir : i = root then hir ▸ ⟨h1, h2⟩ else hmax i hlo hi hir

private theorem wsort_sift_step {wvec ws : List (BitVec 32)} {lo n root ch : Nat}
    (hlo : lo ≤ root) (hch : ch < n) (hrel : ch = 2 * root + 1 ∨ ch = 2 * root + 2)
    (hil : root < ws.length) (hjl : ch < ws.length)
    (hmax : WsortMaxHeapExcept wvec ws lo n root)
    (hpar : WsortHoleParent wvec ws lo n root)
    (hlt : watchOff wvec (wsVal ws root) < watchOff wvec (wsVal ws ch))
    (hmaxch :
      (2 * root + 1 < n →
        watchOff wvec (wsVal ws (2 * root + 1)) ≤ watchOff wvec (wsVal ws ch)) ∧
      (2 * root + 2 < n →
        watchOff wvec (wsVal ws (2 * root + 2)) ≤ watchOff wvec (wsVal ws ch))) :
    WsortMaxHeapExcept wvec (swapIdx ws root ch) lo n ch ∧
    WsortHoleParent wvec (swapIdx ws root ch) lo n ch := by
  let ws' := swapIdx ws root ch
  let key : List (BitVec 32) → Nat → Nat := fun xs k => watchOff wvec (wsVal xs k)
  have hk_root : key ws' root = key ws ch := by simp [key, ws', wsVal_swap hil hjl]
  have hk_ch : key ws' ch = key ws root := by
    have : root < ch := by omega
    simp [key, ws', wsVal_swap hil hjl, show ch ≠ root by omega]
  have hk_other : ∀ k, k ≠ root → k ≠ ch → key ws' k = key ws k := fun k hkr hkc => by
    simp [key, ws', wsVal_swap hil hjl, hkr, hkc]
  have hrc : root < ch := by omega
  have hpar_ch : (ch - 1) / 2 = root := by omega
  dsimp only [key] at hk_root hk_ch hk_other
  refine ⟨fun i hloi hi hich => ?_, ⟨by omega, hch, fun c hc hc_lt _ => ?_⟩⟩
  · change (2 * i + 1 < n → key ws' (2 * i + 1) ≤ key ws' i) ∧
      (2 * i + 2 < n → key ws' (2 * i + 2) ≤ key ws' i)
    dsimp only [key]
    by_cases hir : i = root
    · subst hir; rw [hk_root]
      refine ⟨fun hc1 => ?_, fun hc2 => ?_⟩
      · by_cases h1c : 2 * i + 1 = ch
        · rw [h1c, hk_ch]; omega
        · rw [hk_other _ (by omega) h1c]; exact hmaxch.1 hc1
      · by_cases h2c : 2 * i + 2 = ch
        · rw [h2c, hk_ch]; omega
        · rw [hk_other _ (by omega) h2c]; exact hmaxch.2 hc2
    · rw [hk_other i hir hich]; have hold := hmax i hloi hi hir
      refine ⟨fun hc1 => ?_, fun hc2 => ?_⟩
      · by_cases h1c : 2 * i + 1 = ch
        · have : (ch - 1) / 2 = i := by rw [← h1c]; omega
          omega
        · by_cases h1r : 2 * i + 1 = root
          · rw [h1r, hk_root]
            have hpr : (root - 1) / 2 = i := by rw [← h1r]; omega
            rw [← hpr]; exact hpar.2.2 ch hrel hch (by omega)
          · rw [hk_other _ h1r h1c]; exact hold.1 hc1
      · by_cases h2c : 2 * i + 2 = ch
        · have : (ch - 1) / 2 = i := by rw [← h2c]; omega
          omega
        · by_cases h2r : 2 * i + 2 = root
          · rw [h2r, hk_root]
            have hpr : (root - 1) / 2 = i := by rw [← h2r]; omega
            rw [← hpr]; exact hpar.2.2 ch hrel hch (by omega)
          · rw [hk_other _ h2r h2c]; exact hold.2 hc2
  · change key ws' c ≤ key ws' ((ch - 1) / 2)
    dsimp only [key]; rw [hpar_ch, hk_root, hk_other c (by omega) (by omega)]
    have hmch := hmax ch (by omega) hch (by omega)
    rcases hc with rfl | rfl
    · exact hmch.1 hc_lt
    · exact hmch.2 hc_lt

/-- FrameCalc WP soundness proof for `kissat_vector_sift`. -/
public theorem kissat_vector_sift_wp (Γ : Env) :
    ∀ a m Q X, vectorSiftSpec a m Q X → Func.wp Γ kissat_vector_sift_body a m Q X := by
  rintro ⟨wvec_ptr, ws_ptr, start, n, ⟨⟩⟩ m Q X
    ⟨nlits, wvec, ws, R, hnl, hst_lt, hn_bd, hn_len, hcov, hmax0, hm, hQ⟩
  unfold Func.wp kissat_vector_sift_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_break_state (brkTs := [i64]) (lpTs := [i64])
        (α := BitVec 64 × List (BitVec 32)) (β := BitVec 64 × List (BitVec 32))
        (fun (r, _) => (r, ()))
        (fun (_, ws') m1 => ws'.length = ws.length ∧ ws'.Perm ws ∧
          (∀ i, i < start.toNat ∨ n.toNat ≤ i → ws'[i]? = ws[i]?) ∧
          WsortMaxHeap wvec ws' start.toNat n.toNat ∧
          (array (t := i32) wvec_ptr wvec ⋆ array (t := i32) ws_ptr ws' ⋆ R) m1)
        (fun (root, _) => (root, ())) (fun (root, _) => n.toNat - root.toNat)
        (fun (root, wsS) mS =>
          start.toNat ≤ root.toNat ∧ root.toNat < n.toNat ∧
          wsS.length = ws.length ∧ wsS.Perm ws ∧
          (∀ i, i < start.toNat ∨ n.toNat ≤ i → wsS[i]? = ws[i]?) ∧
          (∀ i < n.toNat, (wsS[i]?.getD 0#32).toNat < nlits) ∧
          WsortMaxHeapExcept wvec wsS start.toNat n.toNat root.toNat ∧
          WsortHoleParent wvec wsS start.toNat n.toNat root.toNat ∧
          (array (t := i32) wvec_ptr wvec ⋆ array (t := i32) ws_ptr wsS ⋆ R) mS)
        (fun B (_, ws') m1 ⟨hwsl, hperm, hpres, hmax, hm1⟩ => by
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            ftactic => exact hQ ws' m1 hwsl hperm hpres hmax hm1)
        ?_
        (fun B L hB hL => by
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hL (start, ws) m ⟨Nat.le_refl _, hst_lt, rfl, .refl _,
                fun _ _ => rfl, hcov, fun i _ h2 _ => hmax0 i (by omega) h2,
                ⟨Nat.le_refl _, hst_lt, fun _ _ _ hne => absurd rfl hne⟩, hm⟩)
      intro B L (root, wsS) mS hJs ih1
        ⟨hloS, hrt_lt, hwsS, hpermS, hpresS, hcovS, hmaxS, hparS, hmS⟩
      rw [Blocks.get_here]; dsimp only
      have hch1_eq : ((root <<< (1 : Nat)) + 1#64).toNat = 2 * root.toNat + 1 := by bv_omega
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hge : n.toNat ≤ 2 * root.toNat + 1 := by bv_omega
            exact hJs (root, wsS) mS ⟨hwsS, hpermS, hpresS,
              wsortMaxHeap_sift_done hmaxS (fun h => by omega) (fun h => by omega), hmS⟩
        · ftactic =>
            have hch1_lt : 2 * root.toNat + 1 < n.toNat := by bv_omega
            have hch1_ws : 2 * root.toNat + 1 < wsS.length := by omega
            have hwc1_bd : (wsS[2 * root.toNat + 1]'hch1_ws).toNat < nlits := by
              have h0 := hcovS _ hch1_lt
              rwa [List.getElem?_eq_getElem hch1_ws, Option.getD_some] at h0
            have hwvc1 : 2 * (wsS[2 * root.toNat + 1]'hch1_ws).toNat < wvec.length := by omega
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_state (ts := [i64, i32])
                  (α := BitVec 64 × BitVec 32) (fun (ch, co) => (ch, co, ()))
                  (fun (ch, co) mJ =>
                    (ch.toNat = 2 * root.toNat + 1 ∨ ch.toNat = 2 * root.toNat + 2) ∧
                    ch.toNat < n.toNat ∧ co = wvec[2 * wsVal wsS ch.toNat]?.getD 0#32 ∧
                    (2 * root.toNat + 1 < n.toNat →
                      watchOff wvec (wsVal wsS (2 * root.toNat + 1)) ≤ co.toNat) ∧
                    (2 * root.toNat + 2 < n.toNat →
                      watchOff wvec (wsVal wsS (2 * root.toNat + 2)) ≤ co.toNat) ∧
                    mS = mJ)
                  (fun J2 (ch, co) mJ ⟨hch_or, hch_lt, hco_eq, hmax_c1, hmax_c2, hmJ⟩ => by
                    rw [Blocks.get_here]; dsimp only
                    subst hmJ
                    have hrt_ws : root.toNat < wsS.length := by omega
                    have hwr : (wsS[root.toNat]'hrt_ws).toNat < nlits := by
                      have h0 := hcovS root.toNat hrt_lt
                      rwa [List.getElem?_eq_getElem hrt_ws, Option.getD_some] at h0
                    have hwvr : 2 * (wsS[root.toNat]'hrt_ws).toNat < wvec.length := by omega
                    have hco_nat : co.toNat = watchOff wvec (wsVal wsS ch.toNat) := by
                      rw [hco_eq]; rfl
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hro_nat :
                              (wvec[2 * (wsS[root.toNat]'hrt_ws).toNat]'(by omega)).toNat =
                                watchOff wvec (wsVal wsS root.toNat) := by
                            unfold watchOff
                            rw [wsVal_getElem hrt_ws, List.getElem?_eq_getElem hwvr,
                              Option.getD_some]
                          have hge : co.toNat ≤ watchOff wvec (wsVal wsS root.toNat) := by
                            rw [← hro_nat]; bv_omega
                          exact hJs (root, wsS) mS ⟨hwsS, hpermS, hpresS,
                            wsortMaxHeap_sift_done hmaxS
                              (fun h => Nat.le_trans (hmax_c1 h) hge)
                              (fun h => Nat.le_trans (hmax_c2 h) hge), hmS⟩
                      · ftactic =>
                          have hch_ws : ch.toNat < wsS.length := by omega
                          have hro_nat :
                              (wvec[2 * (wsS[root.toNat]'hrt_ws).toNat]'(by omega)).toNat =
                                watchOff wvec (wsVal wsS root.toNat) := by
                            unfold watchOff
                            rw [wsVal_getElem hrt_ws, List.getElem?_eq_getElem hwvr,
                              Option.getD_some]
                          have hlt : watchOff wvec (wsVal wsS root.toNat) <
                              watchOff wvec (wsVal wsS ch.toNat) := by
                            rw [← hro_nat, ← hco_nat]; bv_omega
                          have hws'_eq : (wsS.set root.toNat (wsS[ch.toNat]'hch_ws)).set
                              ch.toNat (wsS[root.toNat]'hrt_ws) =
                              swapIdx wsS root.toNat ch.toNat := by
                            simp [swapIdx, hrt_ws, hch_ws]
                          have hstep := wsort_sift_step hloS hch_lt hch_or hrt_ws hch_ws
                            hmaxS hparS hlt
                            ⟨fun h => by rw [← hco_nat]; exact hmax_c1 h,
                             fun h => by rw [← hco_nat]; exact hmax_c2 h⟩
                          refine ih1 (ch, swapIdx wsS root.toNat ch.toNat) _ (by dsimp only; omega)
                            ⟨by omega, hch_lt, by rw [swapIdx_length, hwsS],
                              swapIdx_perm.trans hpermS, fun i hi => ?_, fun i hi => ?_,
                              hstep.1, hstep.2, ?_⟩
                          · by_cases hil : i < wsS.length
                            · rw [List.getElem?_eq_getElem (by rw [swapIdx_length]; exact hil),
                                swapIdx_getElem_other hrt_ws hch_ws hil
                                  (by rcases hi with h | h <;> omega)
                                  (by rcases hi with h | h <;> omega),
                                ← List.getElem?_eq_getElem hil]
                              exact hpresS i hi
                            · rw [List.getElem?_eq_none (by rw [swapIdx_length]; omega),
                                List.getElem?_eq_none (by omega)]
                          · rw [List.getElem?_eq_getElem (by rw [swapIdx_length, hwsS]; omega),
                              Option.getD_some]
                            have hcov_fn : ∀ (k : Nat) (hk : k < n.toNat),
                                (wsS[k]'(Nat.lt_of_lt_of_le hk (hwsS ▸ hn_len))).toNat < nlits :=
                              fun k hk => by
                                have h0 := hcovS k hk
                                rwa [List.getElem?_eq_getElem
                                  (Nat.lt_of_lt_of_le hk (hwsS ▸ hn_len)), Option.getD_some] at h0
                            by_cases kir : i = root.toNat
                            · subst kir; rw [(swapIdx_getElem_self hrt_ws hch_ws).1]
                              exact hcov_fn _ hch_lt
                            · by_cases kic : i = ch.toNat
                              · subst kic; rw [(swapIdx_getElem_self hrt_ws hch_ws).2]
                                exact hcov_fn _ hrt_lt
                              · rw [swapIdx_getElem_other hrt_ws hch_ws (by omega) kir kic]
                                exact hcov_fn i hi
                          · rw [← hws'_eq]; framecalc)
                  (fun J2 hJ2 => ?_)
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hch2_lt : 2 * root.toNat + 2 < n.toNat := by bv_omega
                      have hch2_ws : 2 * root.toNat + 2 < wsS.length := by omega
                      have hwc2_bd : (wsS[2 * root.toNat + 2]'hch2_ws).toNat < nlits := by
                        have h0 := hcovS _ hch2_lt
                        rwa [List.getElem?_eq_getElem hch2_ws, Option.getD_some] at h0
                      have hwvc2 :
                          2 * (wsS[2 * root.toNat + 2]'hch2_ws).toNat < wvec.length := by omega
                      sym =>
                        fsteps
                        · ftactic =>
                            have hco1_eq :
                                wvec[2 * (wsS[2 * root.toNat + 1]'hch1_ws).toNat]'hwvc1 =
                                  wvec[2 * wsVal wsS (2 * root.toNat + 1)]?.getD 0#32 := by
                              rw [wsVal_getElem hch1_ws, List.getElem?_eq_getElem hwvc1,
                                Option.getD_some]
                            have hco2_eq :
                                wvec[2 * (wsS[2 * root.toNat + 2]'hch2_ws).toNat]'hwvc2 =
                                  wvec[2 * wsVal wsS (2 * root.toNat + 2)]?.getD 0#32 := by
                              rw [wsVal_getElem hch2_ws, List.getElem?_eq_getElem hwvc2,
                                Option.getD_some]
                            refine hJ2 (root <<< (1 : Nat) + 1#64 + 1#64,
                              wvec[2 * (wsS[2 * root.toNat + 2]'hch2_ws).toNat]'hwvc2) mS
                              ⟨Or.inr (by bv_omega), by bv_omega, ?_, ?_, ?_, rfl⟩
                            · rw [hco2_eq, show (root <<< (1 : Nat) + 1#64 + 1#64).toNat =
                                2 * root.toNat + 2 by bv_omega]
                            · intro _; unfold watchOff
                              rw [← hco1_eq]; bv_omega
                            · intro _; unfold watchOff
                              rw [← hco2_eq]; exact Nat.le_refl _
                        · ftactic =>
                            have hco1_eq :
                                wvec[2 * (wsS[2 * root.toNat + 1]'hch1_ws).toNat]'hwvc1 =
                                  wvec[2 * wsVal wsS (2 * root.toNat + 1)]?.getD 0#32 := by
                              rw [wsVal_getElem hch1_ws, List.getElem?_eq_getElem hwvc1,
                                Option.getD_some]
                            have hco2_eq :
                                wvec[2 * (wsS[2 * root.toNat + 2]'hch2_ws).toNat]'hwvc2 =
                                  wvec[2 * wsVal wsS (2 * root.toNat + 2)]?.getD 0#32 := by
                              rw [wsVal_getElem hch2_ws, List.getElem?_eq_getElem hwvc2,
                                Option.getD_some]
                            refine hJ2 ((root <<< (1 : Nat)) + 1#64,
                              wvec[2 * (wsS[2 * root.toNat + 1]'hch1_ws).toNat]'hwvc1) mS
                              ⟨Or.inl hch1_eq, by rw [hch1_eq]; exact hch1_lt, ?_, ?_, ?_, rfl⟩
                            · rw [hco1_eq, hch1_eq]
                            · intro _; unfold watchOff
                              rw [← hco1_eq]; exact Nat.le_refl _
                            · intro _; unfold watchOff; rw [← hco2_eq]; bv_omega
                  · ftactic =>
                      have hch2_ge : n.toNat ≤ 2 * root.toNat + 2 := by bv_omega
                      have hco1_eq :
                          wvec[2 * (wsS[2 * root.toNat + 1]'hch1_ws).toNat]'hwvc1 =
                            wvec[2 * wsVal wsS (2 * root.toNat + 1)]?.getD 0#32 := by
                        rw [wsVal_getElem hch1_ws, List.getElem?_eq_getElem hwvc1,
                          Option.getD_some]
                      refine hJ2 ((root <<< (1 : Nat)) + 1#64,
                        wvec[2 * (wsS[2 * root.toNat + 1]'hch1_ws).toNat]'hwvc1) mS
                        ⟨Or.inl hch1_eq, by rw [hch1_eq]; exact hch1_lt, ?_, ?_,
                          fun h => absurd h (by omega), rfl⟩
                      · rw [hco1_eq, hch1_eq]
                      · intro _; unfold watchOff; rw [← hco1_eq]; exact Nat.le_refl _

end LeanQbe.T.Examples.Kissat.Proofs.Watch
