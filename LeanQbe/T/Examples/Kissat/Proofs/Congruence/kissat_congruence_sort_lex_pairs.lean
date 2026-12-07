/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_sift_lex_pairs
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_sort_lex_pairs
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_sift_pairs
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness of `kissat_congruence_sort_lex_pairs`
(`Proofs.Congruence.kissat_congruence_sort_lex_pairs`)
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

private theorem congPairsOk_swap_self {P : BitVec 32 → BitVec 32 → Prop}
    (hsym : ∀ x y, P x y → P y x) {a : List (BitVec 32)} {n i : Nat}
    (hp : CongPairsOk P a n) (hi : i < n) (hn : 2 * n ≤ a.length) :
    CongPairsOk P
      ((a.set (2 * i) (a[2 * i + 1]'(by omega))).set (2 * i + 1) (a[2 * i]'(by omega))) n := by
  intro k hk
  by_cases hki : k = i
  · subst hki
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega),
      List.getElem?_set_self (by simp; omega), Option.getD_some, Option.getD_some]
    exact hsym _ _ (by
      simpa [List.getElem?_eq_getElem (by omega : 2 * k < a.length),
        List.getElem?_eq_getElem (by omega : 2 * k + 1 < a.length)] using hp k hk)
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    exact hp k hk

public theorem kissat_congruence_sort_lex_pairs_wp (Γ : Env)
    (hSift : Γ.Has "kissat_congruence_sift_lex_pairs" congSiftLexPairsSpec) :
    ∀ a m Q X, congSortLexPairsSpec a m Q X →
      Func.wp Γ kissat_congruence_sort_lex_pairs_body a m Q X := by
  rintro ⟨ap, np, ⟨⟩⟩ m0 Q X ⟨P, a0, R, hsym, h2n, halen, hp0, hm0, hQ⟩
  have hnp_lt : np.toNat < 2 ^ 60 := by omega
  dsimp only [Func.wp, kissat_congruence_sort_lex_pairs_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_loop_inv (ts := [i64])
          (fun (pi, ()) mp => ∃ ap_ : List (BitVec 32),
            pi.toNat ≤ np.toNat ∧ ap_.length = a0.length ∧ CongPairsOk P ap_ np.toNat ∧
            (∀ idx, 2 * np.toNat ≤ idx → ap_[idx]? = a0[idx]?) ∧
            (array (t := i32) ap ap_ ⋆ R) mp)
          (fun (pi, ()) _ => np.toNat - pi.toNat)
          (fun J0 hJ0 => by
            sym =>
              fsteps
              ftactic =>
                exact ⟨a0, Nat.zero_le _, rfl, hp0, fun _ _ => rfl, hm0⟩)
          (fun J0 (pi, ()) mp ⟨ap_, hpi_le, hlen_p, hpp, hsuf_p, hmp⟩ ih0 => ?_)
        rw [Blocks.get_here]; dsimp only
        sym =>
          fstep
          fstep
          · ftactic =>
              have hpi_lt : pi.toNat < np.toNat := by assumption
              have hpi1 : (pi + 1#64).toNat = pi.toNat + 1 := by bv_omega
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_group (ts := [])
                    (fun () mn => ∃ an : List (BitVec 32),
                      an.length = a0.length ∧ CongPairsOk P an np.toNat ∧
                      (∀ idx, 2 * np.toNat ≤ idx → an[idx]? = a0[idx]?) ∧
                      (array (t := i32) ap an ⋆ R) mn)
                    (fun _ ⟨⟩ mn ⟨an, hlen_n, hpn, hsuf_n, hmn⟩ => by
                      sym =>
                        fsteps
                        · ftactic =>
                            rw [show (pi + 1 : BitVec 64).toNat = pi.toNat + 1 from hpi1]; omega
                        · ftactic =>
                            refine ⟨an, ?_, hlen_n, hpn, hsuf_n, hmn⟩
                            rw [show (pi + 1 : BitVec 64).toNat = pi.toNat + 1 from hpi1]; omega)
                    (fun Jc hJc => by
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            rename_i _ _ pk1 _ _ _ _ pk0 _ hm'
                            subst pk1 pk0
                            exact ⟨_, by simp [hlen_p],
                              congPairsOk_swap_self hsym hpp hpi_lt (by omega),
                              fun idx hidx => by
                                rw [List.getElem?_set_ne (by omega),
                                  List.getElem?_set_ne (by omega)]
                                exact hsuf_p idx hidx,
                              hm'⟩
                        · ftactic => exact ⟨ap_, hlen_p, hpp, hsuf_p, hmp⟩)
          · ftactic =>
              sym =>
                fsteps_nogrp
                · ftactic => exact hQ ap_ mp hlen_p hpp hsuf_p hmp
                · ftactic =>
                    have hnp_gt1 : 1 < np.toNat := by bv_omega
                    refine wp_loop_inv (ts := [i64])
                      (fun (st, ()) ms => ∃ as_ : List (BitVec 32),
                        st.toNat ≤ np.toNat / 2 ∧ as_.length = a0.length ∧
                        CongPairsOk P as_ np.toNat ∧
                        (∀ idx, 2 * np.toNat ≤ idx → as_[idx]? = a0[idx]?) ∧
                        (array (t := i32) ap as_ ⋆ R) ms)
                      (fun (st, ()) _ => st.toNat)
                      (fun J1 hJ1 => by
                        sym =>
                          fsteps
                          ftactic =>
                            exact ⟨ap_, by simp [Nat.shiftRight_eq_div_pow], hlen_p, hpp,
                              hsuf_p, hmp⟩)
                      (fun J1 (st, ()) ms ⟨as_, hst_le, hlen_s, hps, hsuf_s, hms⟩ ih1 => ?_)
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hst_pos : 0 < st.toNat := by assumption
                          refine wp_call_of_spec _ _ ?_
                          dsimp only [vals, Arg.val]
                          apply hSift
                          refine ⟨P, as_, R, by bv_omega, by omega, by omega, hps, hms,
                            fun as1 m1 hlen1 hp1 hsuf1 hm1 => by
                              sym =>
                                fsteps
                                · ftactic => bv_omega
                                · ftactic =>
                                    exact ⟨as1, by bv_omega, hlen1.trans hlen_s, hp1,
                                      fun idx hidx => (hsuf1 idx hidx).trans (hsuf_s idx hidx),
                                      hm1⟩⟩
                      · ftactic =>
                          refine wp_loop_inv (ts := [i64])
                            (fun (en, ()) me => ∃ ae : List (BitVec 32),
                              1 ≤ en.toNat ∧ en.toNat ≤ np.toNat ∧ ae.length = a0.length ∧
                              CongPairsOk P ae np.toNat ∧
                              (∀ idx, 2 * np.toNat ≤ idx → ae[idx]? = a0[idx]?) ∧
                              (array (t := i32) ap ae ⋆ R) me)
                            (fun (en, ()) _ => en.toNat)
                            (fun J2 hJ2 => by
                              sym =>
                                fsteps
                                ftactic =>
                                  exact ⟨as_, by omega, Nat.le_refl _, hlen_s, hps, hsuf_s, hms⟩)
                            (fun J2 (en, ()) me ⟨ae, he1, hen, hlen_e, hpe, hsuf_e, hme⟩ ih2 => ?_)
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have he_gt1 : 1 < en.toNat := by assumption
                                have he1_n : (en - 1#64).toNat = en.toNat - 1 := by bv_omega
                                rename_i _ pk3 _ _ _ _ pk2 _ _ _ _ pk1 _ _ _ m_sw pk0 _ _ hm_sw
                                subst pk3 pk2 pk1 pk0
                                have hsw_eq :
                                    ((((ae.set 0 (ae[2 * en.toNat - 2]'(by omega))).set 1
                                      ((ae.set 0 (ae[2 * en.toNat - 2]'(by omega)))[
                                        2 * en.toNat - 1]'
                                        (by
                                          rw [List.length_set]; omega))).set
                                      (2 * en.toNat - 2) (ae[0]'(by omega))).set
                                      (2 * en.toNat - 1) (ae[1]'(by omega))) =
                                    ((((ae.set (2 * 0) (ae[2 * (en - 1#64).toNat]'(by omega))).set
                                      (2 * 0 + 1) (ae[2 * (en - 1#64).toNat + 1]'(by omega))).set
                                      (2 * (en - 1#64).toNat) (ae[2 * 0]'(by omega))).set
                                      (2 * (en - 1#64).toNat + 1) (ae[2 * 0 + 1]'(by omega))) := by
                                  rw [List.getElem_set_ne (by omega)]
                                  simp only [Nat.mul_zero, Nat.zero_add, he1_n,
                                    show 2 * (en.toNat - 1) = 2 * en.toNat - 2 by omega,
                                    show 2 * en.toNat - 2 + 1 = 2 * en.toNat - 1 by omega]
                                have hp_sw : CongPairsOk P
                                    ((((ae.set 0 (ae[2 * en.toNat - 2]'(by omega))).set 1
                                      ((ae.set 0 (ae[2 * en.toNat - 2]'(by omega)))[
                                        2 * en.toNat - 1]'
                                        (by
                                          rw [List.length_set]; omega))).set
                                      (2 * en.toNat - 2) (ae[0]'(by omega))).set
                                      (2 * en.toNat - 1) (ae[1]'(by omega))) np.toNat :=
                                  hsw_eq ▸ congPairsOk_swap (i := 0) (j := (en - 1#64).toNat) hpe
                                    (by omega) (by rw [he1_n]; omega) (by omega)
                                have hsuf_sw : ∀ idx, 2 * np.toNat ≤ idx →
                                    ((((ae.set 0 (ae[2 * en.toNat - 2]'(by omega))).set 1
                                      ((ae.set 0 (ae[2 * en.toNat - 2]'(by omega)))[
                                        2 * en.toNat - 1]'
                                        (by
                                          rw [List.length_set]; omega))).set
                                      (2 * en.toNat - 2) (ae[0]'(by omega))).set
                                      (2 * en.toNat - 1) (ae[1]'(by omega)))[idx]? = a0[idx]? := by
                                  intro idx hidx
                                  rw [hsw_eq]
                                  exact (swap_suffix_eq (i := 0) (j := (en - 1#64).toNat)
                                    (by omega) (by rw [he1_n]; omega) (by omega) hidx).trans
                                    (hsuf_e idx hidx)
                                refine wp_call_of_spec _ _ ?_
                                dsimp only [vals, Arg.val]
                                apply hSift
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
                                            fun idx hidx =>
                                              (hsuf2 idx (by bv_omega)).trans (hsuf_sw idx hidx),
                                            hm2⟩⟩
                            · ftactic =>
                                exact hQ ae me hlen_e hpe hsuf_e hme

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
