/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_analyze_clause_fallback
public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.M7Helpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_def_kitten_analyze_clause_fallback`
(`Proofs.Definition.kissat_def_kitten_analyze_clause_fallback`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition

private def AnaClKeep (kbuf kb : List (BitVec 32)) : Prop :=
  kb.length = kbuf.length ∧
  ∀ idx < kbuf.length, idx ≠ 16 → idx ≠ 17 → idx ≠ 18 → idx ≠ 20 →
    (idx < 416 ∨ 608 ≤ idx) → (idx < 2784 ∨ 2912 ≤ idx) → kb[idx]? = kbuf[idx]?

private theorem anaClKeep_set {kbuf kb : List (BitVec 32)} (hk : AnaClKeep kbuf kb)
    {i : Nat}
    (hi : i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 20 ∨ (416 ≤ i ∧ i < 608) ∨ (2784 ≤ i ∧ i < 2912))
    (x : BitVec 32) :
    AnaClKeep kbuf (kb.set i x) :=
  ⟨List.length_set.trans hk.1, fun idx hidx h16 h17 h18 h20 ha hb => by
    rw [List.getElem?_set_ne (by
      rcases hi with rfl | rfl | rfl | rfl | ⟨_, _⟩ | ⟨_, _⟩ <;> omega)]
    exact hk.2 idx hidx h16 h17 h18 h20 ha hb⟩

/-- Canonical FrameCalc WP proof for `kissat_def_kitten_analyze_clause_fallback`. -/
public theorem kissat_def_kitten_analyze_clause_fallback_wp (Γ : Env) :
    ∀ a m Q X, defKittenAnalyzeClauseFallbackSpec a m Q X →
      Func.wp Γ kissat_def_kitten_analyze_clause_fallback_body a m Q X := by
  rintro ⟨pk, cid, skip_v, ⟨⟩⟩ m0 Q X ⟨kbuf, R, hok0, hm0, hQ⟩
  have hlen := k6BufOk_base_ge hok0
  have hlt28 := k6BufOk_len_lt hok0
  have hcap_fit := k6BufOk_acap_fit hok0
  unfold khAcap at hcap_fit
  rw [m7_getD_eq (by omega)] at hcap_fit
  unfold khNana khNkl khNres khOpen at hQ
  unfold Func.wp kissat_def_kitten_analyze_clause_fallback_body
  let Inv (kb : List (BitVec 32)) (m : Mem 64) : Prop :=
    AnaClKeep kbuf kb ∧ (array (t := i32) pk kb ⋆ R) m
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ kbuf m0 rfl (fun _ _ _ _ _ _ _ _ => rfl) hm0
    · ftactic => exact hQ kbuf m0 rfl (fun _ _ _ _ _ _ _ _ => rfl) hm0
    · ftactic => exact hQ kbuf m0 rfl (fun _ _ _ _ _ _ _ _ => rfl) hm0
    · ftactic => exact hQ kbuf m0 rfl (fun _ _ _ _ _ _ _ _ => rfl) hm0
    · ftactic =>
        have hcid : cid.toNat < kbuf[1].toNat :=
          Nat.lt_of_not_le (by assumption : ¬kbuf[1].toNat ≤ cid.toNat)
        have hnc : kbuf[1].toNat ≤ 256 := by
          have h : ¬(256#32).toNat < kbuf[1].toNat := by assumption
          bv_omega
        have hnv0 : kbuf[0].toNat ≤ 64 := by
          have h : ¬(64#32).toNat < kbuf[0].toNat := by assumption
          bv_omega
        have hcl_ok := k6BufOk_clause_ok hok0
          (by unfold khNc; rw [m7_getD_eq (by omega)]; exact hcid)
        unfold khAcap at hcl_ok
        rw [m7_getD_eq (by omega : 1888 + cid.toNat < kbuf.length),
          m7_getD_eq (by omega : 2144 + cid.toNat < kbuf.length),
          m7_getD_eq (by omega : 15 < kbuf.length)] at hcl_ok
        have h1888_lt : (1888#32 + cid).toNat < kbuf.length := by bv_omega
        have h2144_lt : (2144#32 + cid).toNat < kbuf.length := by bv_omega
        have hoff_nat0 : (kbuf[(1888#32 + cid).toNat]'h1888_lt).toNat +
            ((kbuf[(2144#32 + cid).toNat]'h2144_lt) &&& 0xFFFF#32).toNat ≤ kbuf[15].toNat := by
          have he1 := m7_get_congr (xs := kbuf) (by bv_omega : (1888#32 + cid).toNat =
            1888 + cid.toNat) h1888_lt (by omega)
          have he2 := m7_get_congr (xs := kbuf) (by bv_omega : (2144#32 + cid).toNat =
            2144 + cid.toNat) h2144_lt (by omega)
          rw [he1, he2]; exact hcl_ok.1
        have hsz_lt0 : ((kbuf[(2144#32 + cid).toNat]'h2144_lt) &&& 0xFFFF#32).toNat < 65536 :=
          m7_and_ffff_lt _
        have hcap_le0 : 2912 + (kbuf[(1888#32 + cid).toNat]'h1888_lt).toNat +
            ((kbuf[(2144#32 + cid).toNat]'h2144_lt) &&& 0xFFFF#32).toNat ≤ kbuf.length := by omega
        clear hok0 hcl_ok hcap_fit hcid hnc hoff_nat0 hc
        generalize (kbuf[(1888#32 + cid).toNat]'h1888_lt) = off at hcap_le0 ⊢
        generalize ((kbuf[(2144#32 + cid).toNat]'h2144_lt) &&& 0xFFFF#32) = sz at hsz_lt0 hcap_le0 ⊢
        generalize kbuf[0] = nv at hnv0 ⊢
        generalize kbuf[4] = clvl
        clear h1888_lt h2144_lt
        refine wp_join_state0 Inv ?_ ?_
        · intro _ kb1 m1 ⟨hk1, hm1⟩
          rw [Blocks.get_here]
          clear hm0
          refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 32))
            (fun st => st.1)
            (fun st => sz.toNat - st.1.toNat)
            (fun st mi => st.1.toNat ≤ sz.toNat ∧ Inv st.2 mi) ?_ ?_
          · intro _ hL
            sym =>
              fsteps_nogrp
              ftactic => exact hL (0#32, kb1) m1 ⟨Nat.zero_le _, hk1, hm1⟩
          · rintro _ ⟨i, kbi⟩ mi ⟨hi_le, hki, hmi⟩ hL
            rw [Blocks.get_here]; dsimp only at *
            have hki_l := hki.1
            clear hk1 hm1 kb1 m1
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hi_lt : i.toNat < sz.toNat := by assumption
                  have hi1 : (i + 1#32).toNat = i.toNat + 1 := m7_add_toNat (by bv_omega)
                  have hidx_lt : (2912#32 + off + i).toNat < kbi.length := by bv_omega
                  clear hi_le
                  refine wp_join_state0 Inv ?_ ?_
                  · intro _ kbj mj ⟨hkj, hmj⟩
                    rw [Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact hL (i + 1#32, kbj) mj (by rw [hi1]; omega)
                          ⟨by rw [hi1]; omega, hkj, hmj⟩
                  · intro _ hJ
                    generalize (kbi[(2912#32 + off + i).toNat]'hidx_lt) = l
                    clear hidx_lt
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hv_lt : (l >>> (1 : Nat)).toNat < nv.toNat := by assumption
                          refine wp_join_state0 Inv ?_ ?_
                          · intro _ kb2 m2 ⟨hk2, hm2⟩
                            rw [Blocks.get_here]
                            have hk2_l := hk2.1
                            clear hki hmi
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine wp_join_state0 Inv
                                  (fun _ kb3 m3 h3 => by
                                    rw [Blocks.get_here]; exact hJ kb3 m3 h3)
                                  (fun _ hJ3 => ?_)
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      refine wp_join_state0 Inv
                                        (fun _ kb4 m4 h4 => by
                                          rw [Blocks.get_here]; exact hJ3 kb4 m4 h4)
                                        (fun _ hJ4 => ?_)
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            refine wp_join_state0 Inv
                                              (fun _ kb5 m5 h5 => by
                                                rw [Blocks.get_here]; exact hJ4 kb5 m5 h5)
                                              (fun _ hJ5 => ?_)
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  refine hJ5 _ _ ⟨?_, by assumption⟩
                                                  subst_eqs
                                                  have hnr : kb2[18].toNat < 128 := by assumption
                                                  exact anaClKeep_set
                                                    (anaClKeep_set hk2 (by bv_omega) _) (by omega) _
                                              · ftactic =>
                                                  refine hJ5 _ _ ⟨?_, by assumption⟩
                                                  subst_eqs
                                                  exact anaClKeep_set hk2 (by omega) _
                                        · ftactic => exact hJ4 kb2 m2 ⟨hk2, hm2⟩
                                  · ftactic =>
                                      refine wp_join_state0 Inv
                                        (fun _ kb4 m4 h4 => by
                                          rw [Blocks.get_here]; exact hJ3 kb4 m4 h4)
                                        (fun _ hJ4 => ?_)
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            refine hJ4 _ _ ⟨?_, by assumption⟩
                                            subst_eqs
                                            exact anaClKeep_set hk2 (by omega) _
                                        · ftactic =>
                                            refine wp_join_state0 Inv
                                              (fun _ kb5 m5 h5 => by
                                                rw [Blocks.get_here]; exact hJ4 kb5 m5 h5)
                                              (fun _ hJ5 => ?_)
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  refine hJ5 _ _ ⟨?_, by assumption⟩
                                                  subst_eqs
                                                  have hnkl : kb2[17].toNat < 64 := by assumption
                                                  exact anaClKeep_set
                                                    (anaClKeep_set hk2 (by bv_omega) _) (by omega) _
                                              · ftactic => exact hJ5 kb2 m2 ⟨hk2, hm2⟩
                          · intro _ hJ2
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  refine hJ2 _ _ ⟨?_, by assumption⟩
                                  simp only [Nat.reduceDiv] at hc
                                  have hna : _ < 64 := hc
                                  subst_eqs
                                  exact anaClKeep_set (anaClKeep_set
                                    (anaClKeep_set hki (by bv_omega) _)
                                    (by bv_omega) _) (by omega) _
                              · ftactic =>
                                  refine hJ2 _ _ ⟨?_, by assumption⟩
                                  subst_eqs
                                  exact anaClKeep_set hki (by bv_omega) _
                      · ftactic => exact hJ kbi mi ⟨hki, hmi⟩
                      · ftactic => exact hJ kbi mi ⟨hki, hmi⟩
                      · ftactic => exact hJ kbi mi ⟨hki, hmi⟩
              · ftactic => exact hQ kbi mi hki.1 hki.2 hmi
        · intro _ hJ1
          have hk0 : AnaClKeep kbuf kbuf := ⟨rfl, fun _ _ _ _ _ _ _ _ => rfl⟩
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine hJ1 _ _ ⟨?_, by assumption⟩
                subst_eqs
                have hnr : kbuf[18].toNat < 128 := by assumption
                exact anaClKeep_set (anaClKeep_set hk0 (by bv_omega) _) (by omega) _
            · ftactic =>
                refine hJ1 _ _ ⟨?_, by assumption⟩
                subst_eqs
                exact anaClKeep_set hk0 (by omega) _

end LeanQbe.T.Examples.Kissat.Proofs.Definition
