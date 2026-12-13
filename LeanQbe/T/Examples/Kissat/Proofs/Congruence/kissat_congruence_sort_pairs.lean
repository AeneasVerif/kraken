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
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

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

private noncomputable def sortPairsSwap4 (ae : List (BitVec 32)) (k : Nat)
    (hk1 : 1 < k) (hkl : 2 * k ≤ ae.length) : List (BitVec 32) :=
  have hb0 : 0 < ae.length := by omega
  have hb1 : 1 < ae.length := by omega
  have hb2 : 2 * k - 2 < ae.length := by omega
  have hb3 : 2 * k - 1 < (ae.set 0 (ae[2 * k - 2]'hb2)).length := by rw [List.length_set]; omega
  ((((ae.set 0 (ae[2 * k - 2]'hb2)).set 1
    ((ae.set 0 (ae[2 * k - 2]'hb2))[2 * k - 1]'hb3)).set
    (2 * k - 2) (ae[0]'hb0)).set
    (2 * k - 1) (ae[1]'hb1))

private theorem sort_pairs_swap4_ok {P : BitVec 32 → BitVec 32 → Prop}
    {ae a0 : List (BitVec 32)} {n : Nat} {e_i : BitVec 64}
    (he_gt1 : 1 < e_i.toNat) (hen : e_i.toNat ≤ n)
    (he1_n : (e_i - 1#64).toNat = e_i.toNat - 1)
    (h2n : 2 * n ≤ ae.length)
    (hpe : CongPairsOk P ae n)
    (hsuf : ∀ idx, 2 * n ≤ idx → ae[idx]? = a0[idx]?) :
    let sw := sortPairsSwap4 ae e_i.toNat he_gt1 (Nat.le_trans (Nat.mul_le_mul_left 2 hen) h2n)
    sw.length = ae.length ∧ CongPairsOk P sw n ∧
      (∀ idx, 2 * n ≤ idx → sw[idx]? = a0[idx]?) := by
  have hk2 : 2 * e_i.toNat ≤ ae.length := Nat.le_trans (Nat.mul_le_mul_left 2 hen) h2n
  have hsw_eq : sortPairsSwap4 ae e_i.toNat he_gt1 hk2 =
      ((((ae.set (2 * 0) (ae[2 * (e_i - 1#64).toNat]'(by omega))).set
        (2 * 0 + 1) (ae[2 * (e_i - 1#64).toNat + 1]'(by omega))).set
        (2 * (e_i - 1#64).toNat) (ae[2 * 0]'(by omega))).set
        (2 * (e_i - 1#64).toNat + 1) (ae[2 * 0 + 1]'(by omega))) := by
    unfold sortPairsSwap4
    dsimp only
    rw [List.getElem_set_ne (by omega)]
    simp only [Nat.mul_zero, Nat.zero_add, he1_n,
      show 2 * (e_i.toNat - 1) = 2 * e_i.toNat - 2 by omega,
      show 2 * e_i.toNat - 2 + 1 = 2 * e_i.toNat - 1 by omega]
  refine ⟨by unfold sortPairsSwap4; dsimp only; simp only [List.length_set],
    hsw_eq ▸ congPairsOk_swap (i := 0) (j := (e_i - 1#64).toNat) hpe
      (by omega) (by rw [he1_n]; omega) h2n,
    fun idx hidx => by
      rw [hsw_eq]
      exact (swap_suffix_eq (i := 0) (j := (e_i - 1#64).toNat)
        (by omega) (by rw [he1_n]; omega) h2n hidx).trans (hsuf idx hidx)⟩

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
        have hn_gt1 : 1 < n.toNat := by bv_alg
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
              refine ⟨P, as_, R, by bv_alg, by omega, by omega, hps, hms,
                fun as1 m1 hlen1 hp1 hsuf1 hm1 => by
                  sym =>
                    fsteps
                    · ftactic => bv_alg
                    · ftactic =>
                        exact ⟨as1, by bv_alg, hlen1.trans hlen_s, hp1,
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
                    have he1_n : (e_i - 1#64).toNat = e_i.toNat - 1 := by bv_alg
                    have h2n_ae : 2 * n.toNat ≤ ae.length := hlen_e.symm ▸ h2n
                    obtain ⟨hlen_sw, hp_sw, hsuf_sw⟩ :=
                      sort_pairs_swap4_ok he_gt1 hen he1_n h2n_ae hpe hsuf_e
                    rename_i _ pk3 _ _ _ _ pk2 _ _ _ _ pk1 _ _ _ m_sw pk0 _ _ hm_sw
                    have hpk0_eq : pk0 = sortPairsSwap4 ae e_i.toNat he_gt1
                        (Nat.le_trans (Nat.mul_le_mul_left 2 hen) h2n_ae) := by
                      subst pk3 pk2 pk1 pk0; rfl
                    rw [hpk0_eq] at hm_sw
                    refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply (hSift _ _ _ _)
                    exact ⟨P, _, R, by bv_alg,
                      by rw [hlen_sw, hlen_e]; bv_alg,
                      by rw [hlen_sw, hlen_e]; exact halen,
                      fun k hk => hp_sw k (by bv_alg), hm_sw,
                      fun ae2 m2 hlen2 hp2 hsuf2 hm2 => by
                        sym =>
                          fsteps
                          · ftactic => bv_alg
                          · ftactic =>
                              exact ⟨ae2, by bv_alg, by bv_alg,
                                hlen2.trans (hlen_sw.trans hlen_e),
                                congPairsOk_of_prefix hp2 hp_sw hsuf2,
                                fun idx hidx => (hsuf2 idx (by bv_alg)).trans (hsuf_sw idx hidx),
                                hm2⟩⟩
                · ftactic =>
                    exact hQ ae me hlen_e hpe hsuf_e hme

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
