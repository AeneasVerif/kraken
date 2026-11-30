/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_match_ternary_clause_fallback
public import LeanQbe.T.Examples.Kissat.Proofs.Gates.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_match_ternary_clause_fallback`
(`Proofs.Gates.kissat_match_ternary_clause_fallback`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Gates
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates

public theorem kissat_match_ternary_clause_fallback_wp (Γ : Env) :
    ∀ a m Q X, matchTernaryClauseFallbackSpec a m Q X →
      Func.wp Γ kissat_match_ternary_clause_fallback_body a m Q X := by
  intro (hp, opp_lit, x, y, opp_off, opp_n, ()) m0 Q X
    ⟨h, ar, vals, scr, nv, R, hvals, hscr, hooff, hon, hent_n, hm0, hQ⟩
  have hQw : False ∨
      ∀ (r : BitVec 32) (scr' : List (BitVec 32)) (m' : Mem 64),
        ScrFrame scr scr' 1058 1059 →
        (r = 0xFFFFFFFF#32 ∨ (r &&& 0x7FFFFFFF#32).toNat < opp_n.toNat) →
        (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (r, ()) m' := Or.inr hQ
  clear hQ
  unfold Func.wp kissat_match_ternary_clause_fallback_body
  sym =>
    fsteps_nogrp
    ftactic => (
      refine wp_loop_group (ts := [i32])
        (fun rem (j, ()) mj => ∃ scr_j : List (BitVec 32),
          ScrFrame scr scr_j 1058 1059 ∧ j.toNat ≤ opp_n.toNat ∧ rem = opp_n.toNat - j.toNat ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
            array (t := i32) h.scratch_buf scr_j ⋆ R) mj)
        ?_ ?_
      · rintro L rem ⟨j, ⟨⟩⟩ mj hL ⟨scr_j, hfj, hj_le, rfl, hmj⟩
        have h1058 : 1058 < scr_j.length := by rw [hfj.1]; omega
        sym =>
          fsteps_nogrp
          · ftactic => (
              have hj_lt : j.toNat < opp_n.toNat := by assumption
              have hj1 : (j + 1#32).toNat = j.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have hoj_eq : (opp_off + j).toNat = opp_off.toNat + j.toNat := by
                rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
              have hoj_lt : opp_off.toNat + j.toNat < scr.length := by omega
              sym =>
                fsteps_nogrp
                ftactic => (
                  rename_i m_s scr_s hscr_s_eq hscr_s_len hm_s
                  have hf_s : ScrFrame scr scr_s 1058 1059 := by
                    rw [hscr_s_eq]
                    exact scrFrame_set_trans hfj (by omega) (by omega)
                  have hm_s' :
                      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
                        array (t := i32) h.scratch_buf scr_s ⋆ R) m_s := by
                    simpa only [sep_assoc] using hm_s
                  clear hm_s
                  have hoj_sc : (opp_off + j).toNat < scr_s.length := by rw [hf_s.1]; omega
                  have hwj_eq :
                      scr_s[(opp_off + j).toNat]'hoj_sc =
                        scr[opp_off.toNat + j.toNat]?.getD 0#32 := by
                    have hget := hf_s.2 (opp_off.toNat + j.toNat) hoj_lt (Or.inl (by omega))
                    rw [List.getElem?_eq_getElem (by rw [hf_s.1]; omega)] at hget
                    rw [← hget, Option.getD_some]
                    exact getElem_congr hoj_eq _ _
                  refine wp_join_group (ts := []) (fun _ mj' => mj' = m_s) ?_ ?_
                  · rintro _ ⟨⟩ _ rfl
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps
                      ftactic => (
                        exact hL (opp_n.toNat - (j + 1#32).toNat) (j + 1#32, ()) m_s (by omega)
                          ⟨scr_s, hf_s, by omega, rfl, hm_s'⟩)
                  · intro _ hJj
                    sym =>
                      fsteps_nogrp
                      · ftactic => (
                          refine wp_join_group (ts := []) (fun _ mb' => mb' = m_s) ?_ ?_
                          · rintro _ ⟨⟩ _ rfl
                            rw [Blocks.get_here]; dsimp only
                            sym =>
                              fsteps
                              ftactic => (
                                rcases hQw with hF | hQ
                                · exact hF.elim
                                exact hQ (j ||| 0x80000000#32) scr_s m_s hf_s
                                  (Or.inr (by
                                    rw [u32_and7fff_or8000_toNat j (by omega)]; exact hj_lt))
                                  hm_s')
                          · intro _ hJret
                            sym =>
                              fsteps
                              · ftactic => exact rfl
                              · ftactic => exact rfl
                              · ftactic => exact rfl)
                      · ftactic => (
                          let w := scr_s[(opp_off + j).toNat]'hoj_sc
                          have hw_nb : (w &&& 0x80000000#32) = 0#32 := by assumption
                          have hcl_w : GateClauseOk ar nv w.toNat := by
                            have hent := hent_n j.toNat hj_lt
                            rw [← hwj_eq] at hent
                            exact gateEntryOk_clause hent hw_nb
                          have ⟨hw2_lt, hsz_eq⟩ := gateClauseOk_sz_lt hcl_w
                          have hw2_nat :
                              (w.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = w.toNat + 2 := by
                            have := w.isLt; omega
                          let sz := ar[w.toNat + 2]'hw2_lt
                          have hsz_nat : sz.toNat = (ar[w.toNat + 2]?.getD 0#32).toNat := hsz_eq
                          sym =>
                            fsteps_nogrp
                            ftactic => (
                              refine wp_loop_break_group (brkTs := [.bool, .bool, .bool, i32])
                                (lpTs := [.bool, .bool, i32])
                                (fun (ok_b, sx_b, sy_b, _, ()) mb => mb = m_s)
                                (fun rem_k (sx_k, sy_k, k, ()) mk =>
                                  mk = m_s ∧ k.toNat ≤ sz.toNat ∧ rem_k = sz.toNat - k.toNat)
                                ?_ ?_ ?_
                              · rintro _ ⟨ok_b, sx_b, sy_b, _, ⟨⟩⟩ _ rfl
                                rw [Blocks.get_here]; dsimp only
                                sym =>
                                  fsteps_nogrp
                                  ftactic => (
                                    refine wp_join_group (ts := []) (fun _ mb' => mb' = m_s) ?_ ?_
                                    · rintro _ ⟨⟩ _ rfl
                                      rw [Blocks.get_here]
                                      simp only [wp_jump]
                                      exact hJj () m_s rfl
                                    · intro _ hJskip
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => (
                                            refine wp_join_group (ts := [])
                                              (fun _ ms' => ms' = m_s) ?_ ?_
                                            · rintro _ ⟨⟩ _ rfl
                                              rw [Blocks.get_here]; dsimp only
                                              sym =>
                                                fsteps_nogrp
                                                ftactic => (
                                                  refine wp_join_group (ts := [])
                                                    (fun _ mo' => mo' = m_s) ?_ ?_
                                                  · rintro _ ⟨⟩ _ rfl
                                                    rw [Blocks.get_here]
                                                    sym =>
                                                      fsteps
                                                      ftactic => (
                                                        rcases hQw with hF | hQ
                                                        · exact hF.elim
                                                        exact hQ (j ||| 0x80000000#32) scr_s m_s
                                                          hf_s
                                                          (Or.inr (by
                                                            rw [u32_and7fff_or8000_toNat j
                                                              (by omega)]
                                                            exact hj_lt)) hm_s')
                                                  · intro _ hJor
                                                    sym =>
                                                      fsteps
                                                      · ftactic => exact rfl
                                                      · ftactic => exact rfl
                                                      · ftactic => exact rfl)
                                            · intro _ hJns
                                              sym =>
                                                fsteps
                                                · ftactic => (
                                                    rcases hQw with hF | hQ
                                                    · exact hF.elim
                                                    exact hQ j scr_s m_s hf_s
                                                      (Or.inr (by
                                                        rw [u32_and7fff_self j (by omega)]
                                                        exact hj_lt)) hm_s')
                                                · ftactic => exact rfl
                                                · ftactic => exact rfl)
                                        · ftactic => exact rfl)
                              · rintro Bk Lk rem_k ⟨sx_k, sy_k, k, ⟨⟩⟩ _ hBk hLk ⟨rfl, hk_le, rfl⟩
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => (
                                      have hk_lt : k.toNat < sz.toNat := by
                                        have hc' : k.toNat <
                                            ar[(w.toNat + 2) % 2 ^ 64 *
                                              (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat := by assumption
                                        simpa only [sz, hw2_nat] using hc'
                                      have ⟨hwk_lt, hl_lt⟩ :=
                                        gateClauseOk_lit_lt hcl_w (i := k) (by omega)
                                      have hwk_idx :
                                          ((w.setWidth 64 + 3#64 + k.setWidth 64) *
                                            4#64).toNat / 4 = w.toNat + 3 + k.toNat := by
                                        have := w.isLt; have := k.isLt
                                        simp only [BitVec.toNat_mul, BitVec.toNat_add,
                                          zext32_toNat, BitVec.toNat_ofNat]
                                        omega
                                      have hwk_ar :
                                          ((w.setWidth 64 + 3#64 + k.setWidth 64) *
                                            4#64).toNat / 4 < ar.length := by
                                        rw [hwk_idx]; exact hwk_lt
                                      have hl_v :
                                          (ar[((w.setWidth 64 + 3#64 + k.setWidth 64) *
                                            4#64).toNat / 4]'hwk_ar).toNat < vals.length := by
                                        rw [getElem_congr hwk_idx hwk_ar hwk_lt]; omega
                                      dsimp only [w] at hwk_lt hl_lt hwk_idx hwk_ar hl_v
                                      have hk1 : (k + 1#32).toNat = k.toNat + 1 := by
                                        rw [BitVec.toNat_add,
                                          show (1#32 : BitVec 32).toNat = 1 from rfl,
                                          Nat.mod_eq_of_lt (by have := sz.isLt; omega)]
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => exact rfl
                                        · ftactic => (
                                            refine wp_join_group
                                              (fun _ mk' => mk' = m_s) ?_ ?_
                                            · rintro _ ⟨_, sx', sy', ⟨⟩⟩ _ rfl
                                              rw [Blocks.get_here]; dsimp only
                                              sym =>
                                                fsteps
                                                ftactic => (
                                                  exact hLk (sz.toNat - (k + 1#32).toNat)
                                                    (sx', sy', k + 1#32, ()) m_s (by omega)
                                                    ⟨rfl, by omega, rfl⟩)
                                            · intro _ hJk
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic => (
                                                    refine wp_join_group
                                                      (fun _ mk' => mk' = m_s) ?_ ?_
                                                    · rintro _ _ _ rfl
                                                      rw [Blocks.get_here]; dsimp only
                                                      simp only [wp_jump]
                                                      exact hJk _ m_s rfl
                                                    · intro _ hJxy
                                                      sym =>
                                                        fsteps
                                                        · ftactic => exact rfl
                                                        · ftactic => exact rfl
                                                        · ftactic => exact rfl)
                                                · ftactic => exact rfl
                                                · ftactic => exact rfl))
                                  · ftactic => exact rfl
                              · intro _ Lk _ hLk
                                simp only [wp_jump]
                                exact hLk sz.toNat (false, false, 0#32, ()) m_s
                                  ⟨rfl, Nat.zero_le _, by simp⟩))))
          · ftactic => (
              rcases hQw with hF | hQ
              · exact hF.elim
              exact hQ 0xFFFFFFFF#32 scr_j mj hfj (Or.inl rfl) hmj)
          · ftactic => (
              rcases hQw with hF | hQ
              · exact hF.elim
              exact hQ 0xFFFFFFFF#32 scr_j mj hfj (Or.inl rfl) hmj)
      · intro L hL
        simp only [wp_jump]
        exact hL opp_n.toNat (0#32, ()) m0
          ⟨scr, scrFrame_refl scr _ _, Nat.zero_le _, by simp, hm0⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Gates
