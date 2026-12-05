/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_elim_heap_down
public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Gates.BasicM8
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_elim_heap_down`
(`Proofs.Gates.kissat_elim_heap_down`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Src.Gates

/-- Canonical FrameCalc WP proof for `kissat_elim_heap_down`. -/
public theorem kissat_elim_heap_down_wp (Γ : Env) :
    ∀ a m Q X, elimHeapDownSpec a m Q X →
      Func.wp Γ kissat_elim_heap_down_body a m Q X := by
  rintro ⟨hp, hlen, v, ⟨⟩⟩ m0 Q X ⟨h, ws1, ss, R, hb, hm0, hQ⟩
  have hmx := hb.max_vars_lt
  unfold dimacsBound at hmx
  have hcv := hb.cur_vars_le
  have hws1 := hb.ws1_len
  have hss := hb.ss_len
  unfold Func.wp kissat_elim_heap_down_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ ws1 m0 hws1 hm0
    · ftactic => exact hQ ws1 m0 hws1 hm0
    · ftactic => exact hQ ws1 m0 hws1 hm0
    · ftactic =>
        have hv_lt : v.toNat < h.cur_vars.toNat := by grind
        have hlen_le : hlen.toNat ≤ h.cur_vars.toNat := by grind
        have hmv_v : ((h.max_vars + v.setWidth 64) * 4#64).toNat / 4 =
            h.max_vars.toNat + v.toNat := by grind
        have hmv_v_lt : ((h.max_vars + v.setWidth 64) * 4#64).toNat / 4 < ws1.length := by
          rw [hmv_v]; omega
        have hv_ss : v.toNat < ss.length := by omega
        have hv_ss64 : (v.setWidth 64).toNat < ss.length := by
          rw [bv32_setWidth64_toNat]; exact hv_ss
        let p0 := (ws1[h.max_vars.toNat + v.toNat]'(by omega)).setWidth 64
        have hp0_lt : p0.toNat < hlen.toNat := by grind
        refine wp_loop_break_group (brkTs := [i64]) (lpTs := [i64])
          (fun (pf, _) mf => ∃ ws1f : List (BitVec 32),
            ws1f.length = 2 * h.max_vars.toNat ∧ pf.toNat < hlen.toNat ∧
            (Eq (h.At hp) ⋆ array (t := i32) h.work_stk1 ws1f ⋆
              array64 h.sim_sig ss ⋆ R) mf)
          (fun rem (pi, _) mi => ∃ ws1i : List (BitVec 32),
            ws1i.length = 2 * h.max_vars.toNat ∧ pi.toNat < hlen.toNat ∧
            rem = hlen.toNat - pi.toNat ∧
            (Eq (h.At hp) ⋆ array (t := i32) h.work_stk1 ws1i ⋆
              array64 h.sim_sig ss ⋆ R) mi)
          ?_ ?_ ?_
        · rintro _ ⟨pf, ⟨⟩⟩ mf ⟨ws1f, hws1f, hpf_lt, hmf⟩
          rw [Blocks.get_here]; dsimp only
          have hpf_lt1 : pf.toNat < ws1f.length := by omega
          have hmv_v' : h.max_vars.toNat + v.toNat < ws1f.length := by omega
          sym =>
            fsteps_nogrp
            ftactic =>
              refine hQ _ _ ?_ (by framecalc)
              omega
        · rintro B L rem ⟨pi, ⟨⟩⟩ mi hB hL ⟨ws1i, hws1i, hpi_lt, rfl, hmi⟩
          have hl_eq : ((pi <<< 1#64) + 1#64).toNat = 2 * pi.toNat + 1 := by grind
          sym =>
            fsteps_nogrp
            · ftactic => exact ⟨ws1i, hws1i, hpi_lt, hmi⟩
            · ftactic => exact ⟨ws1i, hws1i, hpi_lt, hmi⟩
            · ftactic =>
                let l := (pi <<< 1#64) + 1#64
                have hl_lt : l.toNat < hlen.toNat := by grind
                have hl_ws : 2 * pi.toNat + 1 < ws1i.length := by omega
                let bv0 := ws1i[2 * pi.toNat + 1]'hl_ws
                have hbv0_lt : bv0.toNat < h.cur_vars.toNat := by grind
                have hbv0_ss : (bv0.setWidth 64).toNat < ss.length := by
                  rw [bv32_setWidth64_toNat]; omega
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_group (ts := [i32, i64, i64])
                      (fun (bv, best, bk, _) m1 => m1 = mi ∧
                        pi.toNat < best.toNat ∧ best.toNat < hlen.toNat ∧
                        bv.toNat < h.cur_vars.toNat)
                      ?_ ?_
                    · rintro _ ⟨bv, best, bk, ⟨⟩⟩ m1 ⟨rfl, hpi_best, hbest_lt, hbv_lt⟩
                      rw [Blocks.get_here]; dsimp only
                      have hpi_ws : pi.toNat < ws1i.length := by omega
                      have hmv_bv : h.max_vars.toNat + bv.toNat < ws1i.length := by omega
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact ⟨ws1i, hws1i, hpi_lt, hmi⟩
                        · ftactic =>
                            have hrem : hlen.toNat - best.toNat < hlen.toNat - pi.toNat := by omega
                            refine hL (hlen.toNat - best.toNat) (best, ()) _ hrem
                              ⟨_, ?_, hbest_lt, rfl, by framecalc⟩
                            omega
                    · intro J hJ
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hr_eq : (l + 1#64).toNat = 2 * pi.toNat + 2 := by grind
                            have hr_lt : (l + 1#64).toNat < hlen.toNat := by grind
                            have hr_ws : 2 * pi.toNat + 2 < ws1i.length := by omega
                            let rv := ws1i[2 * pi.toNat + 2]'hr_ws
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine wp_join_group (ts := [i32, i64, i64])
                                  (fun (bv, best, bk, _) m1 => m1 = mi ∧
                                    pi.toNat < best.toNat ∧ best.toNat < hlen.toNat ∧
                                    bv.toNat < h.cur_vars.toNat)
                                  ?_ ?_
                                · rintro _ ⟨bv1, best1, bk1, ⟨⟩⟩ m1 hm1
                                  rw [Blocks.get_here]; dsimp only
                                  rw [wp_jump]
                                  exact hJ (bv1, best1, bk1, ()) m1 hm1
                                · intro J1 hJ1
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        exact ⟨rfl, by grind, hr_lt, by grind⟩
                                    · ftactic =>
                                        exact ⟨rfl, by grind, hl_lt, hbv0_lt⟩
                                    · ftactic =>
                                        exact ⟨rfl, by grind, hl_lt, hbv0_lt⟩
                        · ftactic =>
                            exact ⟨rfl, by grind, hl_lt, hbv0_lt⟩
        · intro B L hB hL
          simp only [wp_jump]
          exact hL (hlen.toNat - p0.toNat) (p0, ()) m0 ⟨ws1, hws1, hp0_lt, rfl, hm0⟩

end LeanQbe.T.Examples.Kissat.Proofs.Gates
