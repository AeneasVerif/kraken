/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_match_ternary_clause
public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Gates.BasicM8
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_match_ternary_clause`
(`Proofs.Gates.kissat_match_ternary_clause`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Src.Gates

private theorem bv64_4132_mul4 : (BitVec.ofNat 64 4132 * 4#64).toNat / 4 = 4132 := by
  bv_omega

private theorem bv32_add_idx_mul4 (a b : BitVec 32) (h : a.toNat + b.toNat < 2 ^ 32) :
    (((a + b).setWidth 64) * 4#64).toNat / 4 = a.toNat + b.toNat := by
  bv_omega

private theorem bv32_w2_mul4 (w : BitVec 32) :
    (((w.setWidth 64) + 2#64) * 4#64).toNat / 4 = w.toNat + 2 := by
  have hw : w.toNat < 2 ^ 32 := w.isLt
  bv_omega

private theorem bv32_w3k_mul4 (w k : BitVec 32) :
    (((w.setWidth 64) + 3#64 + k.setWidth 64) * 4#64).toNat / 4 = w.toNat + 3 + k.toNat := by
  have hw : w.toNat < 2 ^ 32 := w.isLt
  have hk : k.toNat < 2 ^ 32 := k.isLt
  bv_omega

/-- Canonical FrameCalc WP proof for `kissat_match_ternary_clause`. -/
public theorem kissat_match_ternary_clause_wp (Γ : Env) :
    ∀ a m Q X, matchTernaryClauseSpec a m Q X →
      Func.wp Γ kissat_match_ternary_clause_body a m Q X := by
  rintro ⟨hp, opp_lit, x, y, opp_off, opp_n, ⟨⟩⟩ m0 Q X
    ⟨h, ar, scr, vals, nv, R, hvals, hscr, hooff, hon, hent_n, hm0, hQ⟩
  have hscr_ge : 16384 ≤ scr.length := hscr
  have hooff_le : opp_off.toNat + opp_n.toNat ≤ 4002 := hooff
  have hon_le : opp_n.toNat ≤ 2001 := hon
  unfold Func.wp kissat_match_ternary_clause_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 32))
        (fun st => st.1) (fun st => opp_n.toNat - st.1.toNat)
        (fun (j, scr_j) mj =>
          j.toNat ≤ opp_n.toNat ∧ ScrFrame scr scr_j 4132 4133 ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
            array (t := i32) h.scratch_buf scr_j ⋆ R) mj)
        ?_ ?_
      · intro L hL
        sym =>
          fsteps_nogrp
          ftactic => exact hL (0#32, scr) m0 ⟨Nat.zero_le _, scrFrame_refl scr _ _, hm0⟩
      · rintro L ⟨j, scr_j⟩ mj ⟨hj_le, hfr_j, hmj⟩ hRec
        rw [Blocks.get_here]; dsimp only
        have h4132_lt : 4132 < scr_j.length := by have := hfr_j.1; omega
        have h4132_m := bv64_4132_mul4
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hj_lt : j.toNat < opp_n.toNat := by assumption
              have hidx := bv32_add_idx_mul4 opp_off j (by omega)
              have hscr_s_len : (scr_j.set 4132 (scr_j[4132] + 1#32)).length = scr_j.length :=
                List.length_set
              have hsc_oj : opp_off.toNat + j.toNat <
                  (scr_j.set 4132 (scr_j[4132] + 1#32)).length := by
                rw [hscr_s_len, hfr_j.1]; omega
              let scr_s := scr_j.set (16528 / 4) (scr_j[4132] + 1#32)
              have hsc_s_eq : scr_s = scr_j.set 4132 (scr_j[4132] + 1#32) := rfl
              have hfr_s : ScrFrame scr scr_s 4132 4133 :=
                scrFrame_trans hfr_j (scrFrame_set (by omega) (by omega))
              have hw_eq : scr_s[opp_off.toNat + j.toNat]? = scr[opp_off.toNat + j.toNat]? :=
                hfr_s.2 (opp_off.toNat + j.toNat) (by omega) (Or.inl (by omega))
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i m_s pk_s pk_hs hpk_s hm_s
                  refine wp_join0 (fun mj' =>
                    (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
                      array (t := i32) h.scratch_buf scr_s ⋆ R) mj')
                    ?_ ?_
                  · rintro Jj mj' hmj'
                    rw [Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        have hj1 : (j + 1#32).toNat = j.toNat + 1 := by bv_omega
                        exact hRec (j + 1#32, scr_s) mj' (by dsimp only; rw [hj1]; omega)
                          ⟨by omega, hfr_s, hmj'⟩
                  · intro Jj hJj
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          refine wp_join0 (fun mb' =>
                            (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
                              array (t := i8) h.values vals ⋆
                              array (t := i32) h.scratch_buf scr_s ⋆ R) mb')
                            ?_ ?_
                          · rintro Js mb' hmb'
                            rw [Blocks.get_here]
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                exact hQ (j ||| 0x80000000#32) scr_s mb' hfr_s
                                  (Or.inr (by
                                    rw [u32_and7fff_or8000_toNat j (by omega)]; exact hj_lt))
                                  hmb'
                          · intro Js hJs
                            sym =>
                              fsteps_nogrp
                              · ftactic => framecalc
                              · ftactic => framecalc
                              · ftactic => framecalc
                      · ftactic =>
                          have hmod_oj : (opp_off.toNat + j.toNat) % 2 ^ 32 =
                              opp_off.toNat + j.toNat := Nat.mod_eq_of_lt (by omega)
                          have hsc_oj' : opp_off.toNat + j.toNat < scr_s.length := by
                            rw [hsc_s_eq]; exact hsc_oj
                          let w := scr_s[opp_off.toNat + j.toNat]'hsc_oj'
                          have hw_nb : (w &&& 0x80000000#32) = 0#32 := by
                            dsimp only [w]
                            have h1 : ∀ l : List (BitVec 32),
                                l = scr_j.set (16528 / 4) (scr_j[4132] + 1#32) →
                                (hl : (opp_off.toNat + j.toNat) % 2 ^ 32 < l.length) →
                                l[(opp_off.toNat + j.toNat) % 2 ^ 32] &&& 0x80000000#32 = 0#32 →
                                scr_s[(opp_off.toNat + j.toNat) % 2 ^ 32]'(by
                                  rw [hmod_oj]; exact hsc_oj') &&& 0x80000000#32 = 0#32 := by
                              rintro l rfl _ hl; exact hl
                            have hc0 := h1 _ (by assumption) _ hc
                            simpa only [hmod_oj] using hc0
                          have hent_j := hent_n j.toNat hj_lt
                          have hw_get : scr[opp_off.toNat + j.toNat]?.getD 0#32 = w := by
                            rw [← hw_eq, getElem?_getD_eq scr_s hsc_oj' 0#32]
                          rw [hw_get] at hent_j
                          unfold GateEntryOk at hent_j
                          rw [ite_eq_right (fun h => h hw_nb)] at hent_j
                          have hsz_bd : w.toNat + 3 + (ar[w.toNat + 2]?.getD 0#32).toNat ≤
                              ar.length := hent_j.1
                          have hw2_ar : w.toNat + 2 < ar.length := by omega
                          have hw2_m := bv32_w2_mul4 w
                          have hw2_m' : (w.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                              w.toNat + 2 := by
                            have := w.isLt
                            rw [Nat.mod_eq_of_lt (by omega : w.toNat + 2 < 2 ^ 64)]
                            show (w.toNat + 2) * 4 % 2 ^ 64 / 4 = w.toNat + 2
                            rw [Nat.mod_eq_of_lt (by omega)]; omega
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              let sz := ar[w.toNat + 2]
                              have hsz_eq : sz.toNat = (ar[w.toNat + 2]?.getD 0#32).toNat := by
                                rw [getElem?_getD_eq ar hw2_ar 0#32]
                              have hsz_bd' : w.toNat + 3 + sz.toNat ≤ ar.length := by
                                rw [hsz_eq]; exact hsz_bd
                              refine wp_while_break_state
                                (brkTs := [.bool, .bool, .bool, i32])
                                (lpTs := [.bool, .bool, i32])
                                (β := Bool × Bool × Bool × BitVec 32)
                                (α := Bool × Bool × BitVec 32)
                                (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2, ()))
                                (fun _ mb => (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
                                  array (t := i8) h.values vals ⋆
                                  array (t := i32) h.scratch_buf scr_s ⋆ R) mb)
                                (fun st => (st.1, st.2.1, st.2.2, ()))
                                (fun st => sz.toNat - st.2.2.toNat)
                                (fun (_, _, k) mk => k.toNat ≤ sz.toNat ∧
                                  (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
                                    array (t := i8) h.values vals ⋆
                                    array (t := i32) h.scratch_buf scr_s ⋆ R) mk)
                                ?_ ?_ ?_
                              · rintro Bk ⟨ok_b, sx_b, sy_b, kb⟩ mb hmb
                                rw [Blocks.get_here]; dsimp only
                                refine wp_join0 (fun mb' =>
                                  (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
                                    array (t := i8) h.values vals ⋆
                                    array (t := i32) h.scratch_buf scr_s ⋆ R) mb') ?_ ?_
                                · rintro Js mb' hmb'
                                  rw [Blocks.get_here]
                                  sym =>
                                    fsteps_nogrp
                                    ftactic => exact hmb'
                                · intro Js hJs
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        refine wp_join0 (fun mb' =>
                                          (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
                                            array (t := i8) h.values vals ⋆
                                            array (t := i32) h.scratch_buf scr_s ⋆ R) mb') ?_ ?_
                                        · rintro Js1 mb' hmb'
                                          rw [Blocks.get_here]
                                          refine wp_join0 (fun mb'' =>
                                            (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
                                              array (t := i8) h.values vals ⋆
                                              array (t := i32) h.scratch_buf scr_s ⋆ R) mb'')
                                            ?_ ?_
                                          · rintro Js2 mb'' hmb''
                                            rw [Blocks.get_here]
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                exact hQ (j ||| 0x80000000#32) scr_s mb'' hfr_s
                                                  (Or.inr (by
                                                    rw [u32_and7fff_or8000_toNat j (by omega)]
                                                    exact hj_lt))
                                                  hmb''
                                          · intro Js2 hJs2
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic => exact hmb'
                                              · ftactic => exact hmb'
                                              · ftactic => exact hmb'
                                        · intro Js1 hJs1
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                exact hQ j scr_s mb hfr_s
                                                  (Or.inr (by
                                                    rw [u32_and7fff_self j (by omega)]
                                                    exact hj_lt))
                                                  hmb
                                            · ftactic => exact hmb
                                            · ftactic => exact hmb
                                    · ftactic => exact hmb
                              · rintro Bk Lk ⟨sx_k, sy_k, k⟩ mk hBk hLk ⟨hk_le, hmk⟩
                                rw [Blocks.get_here]; dsimp only
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hk_lt : k.toNat < sz.toNat := by
                                        have hscr_mod :
                                            scr_s[(opp_off.toNat + j.toNat) % 2 ^ 32]'(by
                                              rw [hmod_oj]; exact hsc_oj') = w := by
                                          simp only [hmod_oj]; rfl
                                        have har_sz :
                                            ar[(w.toNat + 2) % 2 ^ 64 *
                                                (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                                              rw [hw2_m']; exact hw2_ar) = sz := by
                                          simp only [hw2_m']; rfl
                                        have h1 : ∀ l : List (BitVec 32),
                                            l = scr_j.set (16528 / 4) (scr_j[4132] + 1#32) →
                                            (hl : (opp_off.toNat + j.toNat) % 2 ^ 32 < l.length) →
                                            (ha : (l[(opp_off.toNat + j.toNat) % 2 ^ 32].toNat +
                                                2) %
                                              2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 < ar.length) →
                                            k.toNat < ar[(l[(opp_off.toNat +
                                                j.toNat) % 2 ^ 32].toNat +
                                              2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat →
                                            k.toNat < sz.toNat := by
                                          rintro l rfl _ _ hc0
                                          have hscr_mod' :
                                              (scr_j.set (16528 / 4) (scr_j[4132] + 1#32))[(
                                                  opp_off.toNat + j.toNat) % 2 ^ 32]'(by
                                                rw [hmod_oj]; exact hsc_oj') = w := hscr_mod
                                          have hc1 : k.toNat < ar[(w.toNat + 2) % 2 ^ 64 *
                                              (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat := by
                                            simpa only [hscr_mod'] using hc0
                                          simpa only [har_sz] using hc1
                                        exact h1 _ (by assumption) _ _ hc
                                      have hwk_m := bv32_w3k_mul4 w k
                                      have hwk_ar : w.toNat + 3 + k.toNat < ar.length := by omega
                                      have hl_lt : (ar[w.toNat + 3 + k.toNat]).toNat < 2 * nv := by
                                        have := hent_j.2 k.toNat (by omega)
                                        rwa [getElem?_getD_eq ar hwk_ar 0#32] at this
                                      have hl_vals :
                                          ((ar[w.toNat + 3 + k.toNat]).setWidth 64).toNat <
                                            vals.length := by
                                        rw [bv32_setWidth64_toNat]; omega
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => exact hBk (false, sx_k, sy_k, k) mk hmk
                                        · ftactic =>
                                            refine wp_join_state_pure
                                              (ts := [.bool, .bool, .bool])
                                              (α := Bool × Bool × Bool)
                                              (fun p => (p.1, p.2.1, p.2.2, ())) (fun _ => True)
                                              ?_ ?_
                                            · rintro Jk ⟨ok', sx', sy'⟩ _
                                              rw [Blocks.get_here]; dsimp only
                                              sym =>
                                                fsteps_nogrp
                                                ftactic =>
                                                  have hk1 : (k + 1#32).toNat = k.toNat + 1 := by
                                                    bv_omega
                                                  exact hLk (sx', sy', k + 1#32) mk
                                                    (by dsimp only; rw [hk1]; omega) ⟨by omega, hmk⟩
                                            · intro Jk hJk
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    refine wp_join_state_pure
                                                      (ts := [.bool, .bool, .bool])
                                                      (α := Bool × Bool × Bool)
                                                      (fun p => (p.1, p.2.1, p.2.2, ()))
                                                      (fun _ => True) ?_ ?_
                                                    · rintro Jk2 p _; rw [Blocks.get_here]
                                                      dsimp only
                                                      sym =>
                                                        fsteps_nogrp
                                                        ftactic => trivial
                                                    · intro Jk2 hJk2
                                                      sym =>
                                                        fsteps_nogrp
                                                        · ftactic =>
                                                            exact hJk2 (true, true, sy_k) trivial
                                                        · ftactic =>
                                                            exact hJk2 (true, sx_k, true) trivial
                                                        · ftactic =>
                                                            exact hBk (false, sx_k, sy_k, k) mk hmk
                                                · ftactic => exact hJk (true, sx_k, sy_k) trivial
                                                · ftactic => exact hJk (true, sx_k, sy_k) trivial
                                  · ftactic => exact hBk (true, sx_k, sy_k, k) mk hmk
                              · intro Bk Lk hBk hLk
                                refine hLk (false, false, 0#32) m_s ⟨Nat.zero_le _, ?_⟩
                                rw [show scr_s = pk_s from pk_hs.symm]
                                framecalc
          · ftactic => exact hQ 0xFFFFFFFF#32 scr_j mj hfr_j (Or.inl rfl) hmj
          · ftactic => exact hQ 0xFFFFFFFF#32 scr_j mj hfr_j (Or.inl rfl) hmj

end LeanQbe.T.Examples.Kissat.Proofs.Gates
