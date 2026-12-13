/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_sift_pairs
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

/-!
# WP Soundness of `kissat_congruence_sift_pairs`
(`Proofs.Congruence.kissat_congruence_sift_pairs`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence

public theorem congPairsOk_swap {P : BitVec 32 → BitVec 32 → Prop}
    {a : List (BitVec 32)} {n i j : Nat}
    (hp : CongPairsOk P a n) (hi : i < n) (hj : j < n) (hn : 2 * n ≤ a.length) :
    CongPairsOk P ((((a.set (2 * i) (a[2 * j]'(by omega))).set
      (2 * i + 1) (a[2 * j + 1]'(by omega))).set
      (2 * j) (a[2 * i]'(by omega))).set (2 * j + 1) (a[2 * i + 1]'(by omega))) n := by
  intro k hk
  by_cases hkj : k = j
  · subst hkj
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp; omega),
      List.getElem?_set_self (by simp; omega), Option.getD_some, Option.getD_some]
    simpa [List.getElem?_eq_getElem (by omega : 2 * i < a.length),
      List.getElem?_eq_getElem (by omega : 2 * i + 1 < a.length)] using hp i hi
  · by_cases hki : k = i
    · subst hki
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega),
        List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_self (by simp; omega), Option.getD_some, Option.getD_some]
      simpa [List.getElem?_eq_getElem (by omega : 2 * j < a.length),
        List.getElem?_eq_getElem (by omega : 2 * j + 1 < a.length)] using hp j hj
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      exact hp k hk

public theorem congPairsOk_of_prefix {P : BitVec 32 → BitVec 32 → Prop}
    {a b : List (BitVec 32)} {n m : Nat}
    (hpm : CongPairsOk P b m) (hpn : CongPairsOk P a n)
    (heq : ∀ idx, 2 * m ≤ idx → b[idx]? = a[idx]?) :
    CongPairsOk P b n := by
  intro k hk
  by_cases hkm : k < m
  · exact hpm k hkm
  · rw [heq (2 * k) (by omega), heq (2 * k + 1) (by omega)]
    exact hpn k hk

public theorem swap_suffix_eq {a : List (BitVec 32)} {n i j : Nat}
    (hi : i < n) (hj : j < n) (hn : 2 * n ≤ a.length) {idx : Nat} (hidx : 2 * n ≤ idx) :
    ((((a.set (2 * i) (a[2 * j]'(by omega))).set
      (2 * i + 1) (a[2 * j + 1]'(by omega))).set
      (2 * j) (a[2 * i]'(by omega))).set (2 * j + 1) (a[2 * i + 1]'(by omega)))[idx]? =
      a[idx]? := by
  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
    List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]

public theorem kissat_congruence_sift_pairs_wp (Γ : Env) :
    ∀ a m Q X, congSiftPairsSpec a m Q X →
      Func.wp Γ kissat_congruence_sift_pairs_body a m Q X := by
  rintro ⟨ap, start, n, ⟨⟩⟩ m0 Q X ⟨P, a0, R, hstart, h2n, halen, hp0, hm0, hQ⟩
  have hn_lt : n.toNat < 2 ^ 60 := by omega
  dsimp only [Func.wp, kissat_congruence_sift_pairs_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_loop_break_group (brkTs := [i64]) (lpTs := [i64])
          (fun (_, ()) mf => ∃ af : List (BitVec 32),
            af.length = a0.length ∧ CongPairsOk P af n.toNat ∧
            (∀ idx, 2 * n.toNat ≤ idx → af[idx]? = a0[idx]?) ∧
            (array (t := i32) ap af ⋆ R) mf)
          (fun rem (i, ()) mi => ∃ ai : List (BitVec 32),
            n.toNat - i.toNat ≤ rem ∧ i.toNat < n.toNat ∧ ai.length = a0.length ∧
            CongPairsOk P ai n.toNat ∧ (∀ idx, 2 * n.toNat ≤ idx → ai[idx]? = a0[idx]?) ∧
            (array (t := i32) ap ai ⋆ R) mi)
          (fun J _ mf ⟨af, hlen_f, hpf, hsuf_f, hmf⟩ => by
            sym => fsteps; ftactic => exact hQ af mf hlen_f hpf hsuf_f hmf)
          (fun _ Lp rem (i, ()) mi hBp hLp ⟨ai, hrem_i, hi_lt, hlen_i, hpi, hsuf_i, hmi⟩ => ?_)
          (fun _ L _ hL => by
            sym =>
              fsteps
              ftactic =>
                exact hL (n.toNat - start.toNat) (start, ()) m0
                  ⟨a0, Nat.le_refl _, hstart, rfl, hp0, fun _ _ => rfl, hm0⟩)
        sym =>
          fsteps_nogrp
          · ftactic =>
              exact ⟨ai, hlen_i, hpi, hsuf_i, hmi⟩
          · ftactic =>
              have hcl : 2 * i.toNat + 1 < n.toNat := by assumption
              let c : BitVec 64 := (i <<< 1#64) + 1#64
              have hc_eq : c.toNat = 2 * i.toNat + 1 := by simp [c]; bv_alg
              let Pbest : Tup Val [i64, i32, i32] → Mem 64 → Prop :=
                fun (best, b0, b1, ()) mb => mb = mi ∧ i.toNat ≤ best.toNat ∧ best.toNat < n.toNat ∧
                  b0 = ai[2 * best.toNat]?.getD 0#32 ∧ b1 = ai[2 * best.toNat + 1]?.getD 0#32
              refine wp_join_group (ts := [i64, i32, i32]) Pbest ?_ ?_
              · rintro _ ⟨best, b0, b1, ⟨⟩⟩ _ ⟨rfl, hib, hbn, hb0, hb1⟩
                have hb0_eq : b0 = ai[2 * best.toNat]'(by omega) := by
                  rw [hb0, List.getElem?_eq_getElem (by omega), Option.getD_some]
                have hb1_eq : b1 = ai[2 * best.toNat + 1]'(by omega) := by
                  rw [hb1, List.getElem?_eq_getElem (by omega), Option.getD_some]
                subst hb0_eq hb1_eq
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine wp_join_group (ts := [i64, i32, i32]) Pbest ?_ ?_
                      · rintro _ ⟨best', b0', b1', ⟨⟩⟩ _ ⟨rfl, hib', hbn', hb0', hb1'⟩
                        have hb0'_eq : b0' = ai[2 * best'.toNat]'(by omega) := by
                          rw [hb0', List.getElem?_eq_getElem (by omega), Option.getD_some]
                        have hb1'_eq : b1' = ai[2 * best'.toNat + 1]'(by omega) := by
                          rw [hb1', List.getElem?_eq_getElem (by omega), Option.getD_some]
                        subst hb0'_eq hb1'_eq
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              exact ⟨ai, hlen_i, hpi, hsuf_i, hmi⟩
                          · ftactic =>
                              rename_i _ pk3 _ _ _ _ pk2 _ _ _ _ pk1 _ _ _ m' pk0 _ _ hm'
                              subst pk3 pk2 pk1 pk0
                              have hne : best'.toNat ≠ i.toNat := fun he => by
                                exact ‹best' ≠ i› (BitVec.eq_of_toNat_eq he)
                              refine hLp (n.toNat - best'.toNat) (best', ()) m' (by omega)
                                ⟨_, Nat.le_refl _, hbn', by simp [hlen_i],
                                  congPairsOk_swap hpi hi_lt hbn' (by omega),
                                  fun idx hidx => (swap_suffix_eq hi_lt hbn' (by omega) hidx).trans
                                    (hsuf_i idx hidx),
                                  hm'⟩
                      · intro J3 hJ3
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hr_lt : 2 * i.toNat + 2 < n.toNat := by omega
                              refine wp_join_group (ts := [i64, i32, i32]) Pbest
                                (fun _ ⟨b', b0', b1', ⟨⟩⟩ mb h => by
                                  sym => fsteps) ?_
                              intro J4 hJ4
                              have hr_eq : ((i <<< (1 : Nat) + 1#64 + 1#64 : BitVec 64)).toNat =
                                  2 * i.toNat + 2 := by bv_alg
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    dsimp only [Pbest]
                                    rw [show (i <<< OfNat.ofNat 1 + 1 + 1 : BitVec 64).toNat =
                                      2 * i.toNat + 2 from hr_eq]
                                    exact ⟨rfl, by omega, hr_lt,
                                      by rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                                         congr 1; omega,
                                      by rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                                         congr 1; omega⟩
                                · ftactic =>
                                    dsimp only [Pbest]
                                    rw [show (i <<< OfNat.ofNat 1 + 1 + 1 : BitVec 64).toNat =
                                      2 * i.toNat + 2 from hr_eq]
                                    exact ⟨rfl, by omega, hr_lt,
                                      by rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                                         congr 1; omega,
                                      by rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                                         congr 1; omega⟩
                                · ftactic =>
                                    exact ⟨rfl, hib, hbn, hb0, hb1⟩
                                · ftactic =>
                                    exact ⟨rfl, hib, hbn, hb0, hb1⟩
                          · ftactic =>
                              exact ⟨rfl, hib, hbn, hb0, hb1⟩
              · intro J2 hJ2
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      dsimp only [Pbest]
                      rw [show (i <<< OfNat.ofNat 1 + 1).toNat = 2 * i.toNat + 1 from hc_eq]
                      exact ⟨rfl, by omega, hcl,
                        by rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                           congr 1; omega,
                        by rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                           congr 1; omega⟩
                  · ftactic =>
                      dsimp only [Pbest]
                      rw [show (i <<< OfNat.ofNat 1 + 1).toNat = 2 * i.toNat + 1 from hc_eq]
                      exact ⟨rfl, by omega, hcl,
                        by rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                           congr 1; omega,
                        by rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                           congr 1; omega⟩
                  · ftactic =>
                      exact ⟨rfl, Nat.le_refl _, hi_lt,
                        by rw [List.getElem?_eq_getElem (by omega), Option.getD_some],
                        by rw [List.getElem?_eq_getElem (by omega), Option.getD_some]⟩
                  · ftactic =>
                      exact ⟨rfl, Nat.le_refl _, hi_lt,
                        by rw [List.getElem?_eq_getElem (by omega), Option.getD_some],
                        by rw [List.getElem?_eq_getElem (by omega), Option.getD_some]⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
