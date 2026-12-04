/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_mtf_fallback
public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.M7Helpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join

/-!
# WP Soundness Proof for `kissat_def_kitten_mtf_fallback`
(`Proofs.Definition.kissat_def_kitten_mtf_fallback`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition

private def MtfKeep (kbuf kb : List (BitVec 32)) : Prop :=
  kb.length = kbuf.length ∧
  ∀ idx < kbuf.length, idx ≠ 8 → idx ≠ 9 → idx ≠ 10 → idx ≠ 11 →
    (idx < 160 ∨ 352 ≤ idx) → kb[idx]? = kbuf[idx]?

private theorem mtfKeep_set {kbuf kb : List (BitVec 32)} (hk : MtfKeep kbuf kb)
    {i : Nat} (hi : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ (160 ≤ i ∧ i < 352)) (x : BitVec 32) :
    MtfKeep kbuf (kb.set i x) :=
  ⟨List.length_set.trans hk.1, fun idx hidx h8 h9 h10 h11 ha => by
    rw [List.getElem?_set_ne (by rcases hi with rfl | rfl | rfl | rfl | ⟨_, _⟩ <;> omega)]
    exact hk.2 idx hidx h8 h9 h10 h11 ha⟩

/-- Canonical FrameCalc WP proof for `kissat_def_kitten_mtf_fallback`. -/
public theorem kissat_def_kitten_mtf_fallback_wp (Γ : Env) :
    ∀ a m Q X, defKittenMtfFallbackSpec a m Q X →
      Func.wp Γ kissat_def_kitten_mtf_fallback_body a m Q X := by
  rintro ⟨pk, v, ⟨⟩⟩ m0 Q X ⟨kbuf, R, hlen, hm0, hQ⟩
  unfold k6Fixed at hlen
  unfold khQfirst khQlast khQsearch khQstamp at hQ
  unfold Func.wp kissat_def_kitten_mtf_fallback_body
  let Inv (kb : List (BitVec 32)) (m : Mem 64) : Prop :=
    MtfKeep kbuf kb ∧ (array (t := i32) pk kb ⋆ R) m
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ kbuf m0 rfl (fun _ _ _ _ _ _ _ => rfl) hm0
    · ftactic => exact hQ kbuf m0 rfl (fun _ _ _ _ _ _ _ => rfl) hm0
    · ftactic => exact hQ kbuf m0 rfl (fun _ _ _ _ _ _ _ => rfl) hm0
    · ftactic =>
        have hnv : kbuf[0].toNat ≤ 64 := by
          have h : ¬(64#32).toNat < kbuf[0].toNat := by assumption
          bv_omega
        have hv_lt : v.toNat < kbuf[0].toNat :=
          Nat.lt_of_not_le (by assumption : ¬kbuf[0].toNat ≤ v.toNat)
        have hv_shl : (v <<< (1 : Nat)).toNat = 2 * v.toNat :=
          m7_shl1_toNat (n := 64) (by omega) (by omega)
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_state0 Inv ?_ ?_
            · intro _ kb1 m1 ⟨hk1, hm1⟩
              rw [Blocks.get_here]
              have hl1 := hk1.1
              refine wp_join_state0 Inv ?_ ?_
              · intro _ kb2 m2 ⟨hk2, hm2⟩
                rw [Blocks.get_here]
                have hl2 := hk2.1
                refine wp_join_state0 Inv ?_ ?_
                · intro _ kb3 m3 ⟨hk3, hm3⟩
                  rw [Blocks.get_here]
                  have hl3 := hk3.1
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_state0 Inv ?_ ?_
                      · intro _ kb4 m4 ⟨hk4, hm4⟩
                        rw [Blocks.get_here]
                        have hl4 := hk4.1
                        refine wp_join_state0 Inv ?_ ?_
                        · intro _ kb5 m5 ⟨hk5, hm5⟩
                          rw [Blocks.get_here]
                          have hl5 := hk5.1
                          refine wp_join_state0 Inv ?_ ?_
                          · intro _ kb6 m6 ⟨hk6, hm6⟩
                            rw [Blocks.get_here]
                            sym =>
                              fsteps_nogrp
                              ftactic => exact hQ kb6 m6 hk6.1 hk6.2 hm6
                          · intro _ hJ6
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  refine hJ6 _ _ ⟨?_, by assumption⟩
                                  subst_eqs
                                  exact mtfKeep_set hk5 (by omega) _
                              · ftactic => exact hJ6 kb5 m5 ⟨hk5, hm5⟩
                        · intro _ hJ5
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                refine hJ5 _ _ ⟨?_, by assumption⟩
                                subst_eqs
                                exact mtfKeep_set (mtfKeep_set hk4 (by omega) _) (by bv_omega) _
                            · ftactic => exact hJ5 kb4 m4 ⟨hk4, hm4⟩
                      · intro _ hJ4
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              refine hJ4 _ _ ⟨?_, by assumption⟩
                              subst_eqs
                              exact mtfKeep_set (mtfKeep_set (mtfKeep_set
                                (mtfKeep_set hk3 (by bv_omega) _)
                                (by bv_omega) _) (by omega) _) (by omega) _
                          · ftactic =>
                              refine hJ4 _ _ ⟨?_, by assumption⟩
                              subst_eqs
                              simp only [Nat.reduceDiv, Nat.zero_div] at *
                              exact mtfKeep_set (mtfKeep_set (mtfKeep_set
                                (mtfKeep_set hk3 (by bv_omega) _)
                                (by bv_omega) _) (by omega) _) (by bv_omega) _
                · intro _ hJ3
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        refine hJ3 _ _ ⟨?_, by assumption⟩
                        subst_eqs; exact mtfKeep_set hk2 (by omega) _
                    · ftactic =>
                        refine hJ3 _ _ ⟨?_, by assumption⟩
                        subst_eqs
                        have hnxt_eq : kbuf[(224#32 + v).toNat]'(by bv_omega) =
                            kbuf[(224 + v.toNat) % 2 ^ 32]'(by bv_omega) :=
                          m7_get_congr (by bv_omega) _ _
                        have hnxt_lt : (kbuf[(224#32 + v).toNat]'(by bv_omega)).toNat <
                            kbuf[0].toNat := by
                          have h : ¬kbuf[0].toNat ≤
                              (kbuf[(224#32 + v).toNat]'(by bv_omega)).toNat := by
                            rw [hnxt_eq]; assumption
                          omega
                        exact mtfKeep_set hk2 (by bv_omega) _
              · intro _ hJ2
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine hJ2 _ _ ⟨?_, by assumption⟩
                      subst_eqs; exact mtfKeep_set hk1 (by omega) _
                  · ftactic =>
                      refine hJ2 _ _ ⟨?_, by assumption⟩
                      subst_eqs
                      have hpv_eq : kbuf[(160#32 + v).toNat]'(by bv_omega) =
                          kbuf[(160 + v.toNat) % 2 ^ 32]'(by bv_omega) :=
                        m7_get_congr (by bv_omega) _ _
                      have hpv_lt : (kbuf[(160#32 + v).toNat]'(by bv_omega)).toNat <
                          kbuf[0].toNat := by
                        have h : ¬kbuf[0].toNat ≤
                            (kbuf[(160#32 + v).toNat]'(by bv_omega)).toNat := by
                          rw [hpv_eq]; assumption
                        omega
                      exact mtfKeep_set hk1 (by bv_omega) _
            · intro _ hJ1
              have hk0 : MtfKeep kbuf kbuf := ⟨rfl, fun _ _ _ _ _ _ _ => rfl⟩
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine wp_join_state0 Inv (fun _ kb m h => by
                      rw [Blocks.get_here]; exact hJ1 kb m h) ?_
                    intro _ hJ1a
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          refine hJ1a _ _ ⟨?_, by assumption⟩
                          subst_eqs; exact mtfKeep_set hk0 (by omega) _
                      · ftactic =>
                          refine wp_join_state0 Inv (fun _ kb m h => by
                            rw [Blocks.get_here]; exact hJ1a kb m h) ?_
                          intro _ hJ1b
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                refine hJ1b _ _ ⟨?_, by assumption⟩
                                subst_eqs; exact mtfKeep_set hk0 (by omega) _
                            · ftactic => exact hJ1b kbuf m0 ⟨hk0, hm0⟩
                · ftactic => exact hJ1 kbuf m0 ⟨hk0, hm0⟩
                · ftactic => exact hJ1 kbuf m0 ⟨hk0, hm0⟩

end LeanQbe.T.Examples.Kissat.Proofs.Definition
