/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_sift_pairs
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_sort_pairs
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_sift_pairs
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# WP Soundness of `kissat_congruence_sort_pairs`
(`Proofs.Congruence.kissat_congruence_sort_pairs`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.fcall.v2 true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence

public theorem kissat_congruence_sort_pairs_wp (Γ : Env)
    (hSift : Γ.Has "kissat_congruence_sift_pairs" congSiftPairsSpec) :
    ∀ a m Q X, congSortPairsSpec a m Q X →
      Func.wp Γ kissat_congruence_sort_pairs_body a m Q X := by
  rintro ⟨ap, n, ⟨⟩⟩ m0 Q X ⟨P, a0, R, h2n, halen, hp0, hm0, hQ⟩
  have hn_lt : n.toNat < 2 ^ 60 := by omega
  dsimp only [Func.wp, kissat_congruence_sort_pairs_body]
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ a0 m0 rfl hp0 (fun _ _ => rfl) hm0
    · ftactic =>
        have hn_gt1 : 1 < n.toNat := by bv_omega
        refine wp_loop_inv (ts := [i64])
          (fun (s_i, ()) ms => ∃ as_ : List (BitVec 32),
            s_i.toNat ≤ n.toNat / 2 ∧ as_.length = a0.length ∧ CongPairsOk P as_ n.toNat ∧
            (∀ idx, 2 * n.toNat ≤ idx → as_[idx]? = a0[idx]?) ∧
            (array (t := i32) ap as_ ⋆ R) ms)
          (fun (s_i, ()) _ => s_i.toNat)
          (fun J1 hJ1 => by
            sym =>
              fsteps
              ftactic =>
                exact ⟨a0, by simp [Nat.shiftRight_eq_div_pow], rfl, hp0, fun _ _ => rfl, hm0⟩)
          (fun J1 (s_i, ()) ms ⟨as_, hsi_le, hlen_s, hps, hsuf_s, hms⟩ ih1 => ?_)
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hs_pos : 0 < s_i.toNat := by assumption
              refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply (hSift _ _ _ _)
              refine ⟨P, as_, R, by bv_omega, by omega, by omega, hps, hms,
                fun as1 m1 hlen1 hp1 hsuf1 hm1 => by
                  sym =>
                    fsteps
                    · ftactic => bv_omega
                    · ftactic =>
                        exact ⟨as1, by bv_omega, hlen1.trans hlen_s, hp1,
                          fun idx hidx => (hsuf1 idx hidx).trans (hsuf_s idx hidx), hm1⟩⟩
          · ftactic =>
              refine wp_loop_inv (ts := [i64])
                (fun (e_i, ()) me => ∃ ae : List (BitVec 32),
                  1 ≤ e_i.toNat ∧ e_i.toNat ≤ n.toNat ∧ ae.length = a0.length ∧
                  CongPairsOk P ae n.toNat ∧ (∀ idx, 2 * n.toNat ≤ idx → ae[idx]? = a0[idx]?) ∧
                  (array (t := i32) ap ae ⋆ R) me)
                (fun (e_i, ()) _ => e_i.toNat)
                (fun J2 hJ2 => by
                  sym =>
                    fsteps
                    ftactic => exact ⟨as_, by omega, Nat.le_refl _, hlen_s, hps, hsuf_s, hms⟩)
                (fun J2 (e_i, ()) me ⟨ae, he1, hen, hlen_e, hpe, hsuf_e, hme⟩ ih2 => ?_)
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have he_gt1 : 1 < e_i.toNat := by assumption
                    have he1_n : (e_i - 1#64).toNat = e_i.toNat - 1 := by bv_omega
                    rename_i _ pk3 _ _ _ _ pk2 _ _ _ _ pk1 _ _ _ m_sw pk0 _ _ hm_sw
                    subst pk3 pk2 pk1 pk0
                    have hpk3_idx :
                        (ae.set 0 (ae[2 * e_i.toNat - 2]'(by omega)))[2 * e_i.toNat - 1]? =
                        ae[2 * e_i.toNat - 1]? := List.getElem?_set_ne (by omega)
                    have hsw_eq :
                        ((((ae.set 0 (ae[2 * e_i.toNat - 2]'(by omega))).set 1
                          ((ae.set 0 (ae[2 * e_i.toNat - 2]'(by omega)))[2 * e_i.toNat - 1]'(by
                            rw [List.length_set]; omega))).set
                          (2 * e_i.toNat - 2) (ae[0]'(by omega))).set
                          (2 * e_i.toNat - 1) (ae[1]'(by omega))) =
                        ((((ae.set (2 * 0) (ae[2 * (e_i - 1#64).toNat]'(by omega))).set
                          (2 * 0 + 1) (ae[2 * (e_i - 1#64).toNat + 1]'(by omega))).set
                          (2 * (e_i - 1#64).toNat) (ae[2 * 0]'(by omega))).set
                          (2 * (e_i - 1#64).toNat + 1) (ae[2 * 0 + 1]'(by omega))) := by
                      rw [List.getElem_set_ne (by omega)]
                      simp only [Nat.mul_zero, Nat.zero_add, he1_n,
                        show 2 * (e_i.toNat - 1) = 2 * e_i.toNat - 2 by omega,
                        show 2 * e_i.toNat - 2 + 1 = 2 * e_i.toNat - 1 by omega]
                    have hp_sw : CongPairsOk P
                        ((((ae.set 0 (ae[2 * e_i.toNat - 2]'(by omega))).set 1
                          ((ae.set 0 (ae[2 * e_i.toNat - 2]'(by omega)))[2 * e_i.toNat - 1]'(by
                            rw [List.length_set]; omega))).set
                          (2 * e_i.toNat - 2) (ae[0]'(by omega))).set
                          (2 * e_i.toNat - 1) (ae[1]'(by omega))) n.toNat :=
                      hsw_eq ▸ congPairsOk_swap (i := 0) (j := (e_i - 1#64).toNat) hpe
                        (by omega) (by rw [he1_n]; omega) (by omega)
                    have hsuf_sw : ∀ idx, 2 * n.toNat ≤ idx →
                        ((((ae.set 0 (ae[2 * e_i.toNat - 2]'(by omega))).set 1
                          ((ae.set 0 (ae[2 * e_i.toNat - 2]'(by omega)))[2 * e_i.toNat - 1]'(by
                            rw [List.length_set]; omega))).set
                          (2 * e_i.toNat - 2) (ae[0]'(by omega))).set
                          (2 * e_i.toNat - 1) (ae[1]'(by omega)))[idx]? = a0[idx]? := by
                      intro idx hidx
                      rw [hsw_eq]
                      exact (swap_suffix_eq (i := 0) (j := (e_i - 1#64).toNat)
                        (by omega) (by rw [he1_n]; omega) (by omega) hidx).trans (hsuf_e idx hidx)
                    refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply (hSift _ _ _ _)
                    exact ⟨P, _, R, by bv_omega,
                      by simp only [List.length_set, hlen_e]; bv_omega,
                      by simp only [List.length_set, hlen_e]; exact halen,
                      fun k hk => hp_sw k (by bv_omega), hm_sw,
                      fun ae2 m2 hlen2 hp2 hsuf2 hm2 => by
                        sym =>
                          fsteps
                          · ftactic => bv_omega
                          · ftactic =>
                              exact ⟨ae2, by bv_omega, by bv_omega,
                                hlen2.trans (by simp [hlen_e]),
                                congPairsOk_of_prefix hp2 hp_sw hsuf2,
                                fun idx hidx => (hsuf2 idx (by bv_omega)).trans (hsuf_sw idx hidx),
                                hm2⟩⟩
                · ftactic =>
                    exact hQ ae me hlen_e hpe hsuf_e hme

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
