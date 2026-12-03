/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_elim_heap_up
public import LeanQbe.T.Examples.Kissat.Src.Eliminate
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_elim_heap_up`
(`Proofs.Eliminate.kissat_elim_heap_up`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Src.Eliminate

private theorem u64_sub1_lshr1_toNat {p : BitVec 64} (hp : 0 < p.toNat) :
    ((p - 1#64) >>> (1 : Nat)).toNat = (p.toNat - 1) / 2 := by
  have hp_lt := p.isLt
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  omega

/-- Canonical FrameCalc WP soundness proof for `kissat_elim_heap_up`. -/
public theorem kissat_elim_heap_up_wp (Γ : Env) :
    ∀ a m Q X, elimHeapUpSpec a m Q X →
      Func.wp Γ kissat_elim_heap_up_body a m Q X := by
  rintro ⟨hp, hlen, v, ⟨⟩⟩ m Q X ⟨h, ws1, ss, R, hok, hm, hQ⟩
  have hmx : h.max_vars.toNat < 2 * dimacsBound := hok.max_vars_lt
  unfold dimacsBound at hmx
  have hcv : h.cur_vars.toNat ≤ h.max_vars.toNat := hok.cur_vars_le
  have hws1_len : ws1.length = 2 * h.max_vars.toNat := hok.ws1_len
  have hss_len : ss.length = h.max_vars.toNat := hok.ss_len
  unfold Func.wp kissat_elim_heap_up_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ ws1 m hws1_len hm
    · ftactic => exact hQ ws1 m hws1_len hm
    · ftactic => exact hQ ws1 m hws1_len hm
    · ftactic =>
        have hv_lt : v.toNat < h.cur_vars.toNat := by
          have h1 : ¬h.cur_vars.toNat ≤ v.toNat % 2 ^ 64 := by assumption
          have := v.isLt; omega
        have hhl_le : hlen.toNat ≤ h.cur_vars.toNat := by
          have h1 : ¬h.cur_vars.toNat < hlen.toNat := by assumption
          omega
        have hp0_lt : (ws1[h.max_vars.toNat + v.toNat]'(by omega)).toNat < hlen.toNat := by
          have h1 : ¬hlen.toNat ≤ (ws1[h.max_vars.toNat + v.toNat]'(by omega)).toNat % 2 ^ 64 := by
            assumption
          have := (ws1[h.max_vars.toNat + v.toNat]'(by omega)).isLt; omega
        let St := BitVec 64 × List (BitVec 32)
        let Inv : St → Mem 64 → Prop := fun (p, ws1') m' =>
          p.toNat < hlen.toNat ∧ ws1'.length = 2 * h.max_vars.toNat ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.work_stk1 ws1' ⋆ array64 h.sim_sig ss ⋆ R) m'
        refine wp_while_break_state (β := St) (α := St)
          (fun st => (st.1, ())) Inv
          (fun st => (st.1, ())) (fun st => st.1.toNat) Inv ?_ ?_ ?_
        · rintro _ ⟨p, ws1'⟩ m' ⟨hp_lt, hlen', hm'⟩
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hQ ((ws1'.set p.toNat v).set (h.max_vars.toNat + v.toNat) (p.setWidth 32)) _
                (by rw [List.length_set, List.length_set, hlen']) (by framecalc)
        · rintro _ _ ⟨p, ws1'⟩ m' hB hL ⟨hp_lt, hlen', hm'⟩
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic => exact hB (p, ws1') m' ⟨hp_lt, hlen', hm'⟩
            · ftactic => exact hB (p, ws1') m' ⟨hp_lt, hlen', hm'⟩
            · ftactic =>
                have hp_pos : 0 < p.toNat := by assumption
                have hpar_n : ((p - 1#64) >>> (1 : Nat)).toNat = (p.toNat - 1) / 2 :=
                  u64_sub1_lshr1_toNat hp_pos
                have hpv_lt :
                    (ws1'[((p - 1#64) >>> (1 : Nat)).toNat]'(by omega)).toNat <
                      h.cur_vars.toNat := by
                  have h1 : ¬h.cur_vars.toNat ≤
                      (ws1'[((p - 1#64) >>> (1 : Nat)).toNat]'(by omega)).toNat % 2 ^ 64 := by
                    simp only [hpar_n]; assumption
                  have := (ws1'[((p - 1#64) >>> (1 : Nat)).toNat]'(by omega)).isLt; omega
                exact hL ((p - 1#64) >>> (1 : Nat),
                  (ws1'.set p.toNat (ws1'[((p - 1#64) >>> (1 : Nat)).toNat]'(by omega))).set
                    (h.max_vars.toNat +
                      (ws1'[((p - 1#64) >>> (1 : Nat)).toNat]'(by omega)).toNat)
                    (p.setWidth 32)) _
                  (by dsimp only; rw [hpar_n]; omega)
                  ⟨by rw [hpar_n]; omega,
                   by rw [List.length_set, List.length_set, hlen'],
                   by framecalc⟩
            · ftactic => exact hB (p, ws1') m' ⟨hp_lt, hlen', hm'⟩
        · intro _ _ _ hL
          exact hL (BitVec.setWidth 64 (ws1[h.max_vars.toNat + v.toNat]'(by omega)), ws1) m
            ⟨by rw [BitVec.toNat_setWidth]
                have := (ws1[h.max_vars.toNat + v.toNat]'(by omega)).isLt; omega,
             hws1_len, hm⟩

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
