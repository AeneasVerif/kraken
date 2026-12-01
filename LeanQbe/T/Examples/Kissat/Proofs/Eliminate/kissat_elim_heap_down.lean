/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_elim_heap_down
public import LeanQbe.T.Examples.Kissat.Src.Eliminate
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_elim_heap_down`
(`Proofs.Eliminate.kissat_elim_heap_down`)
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

private theorem u64_shl1_add1_toNat {p : BitVec 64} (hp : p.toNat < 2 ^ 30) :
    (p <<< (1 : BitVec 64) + 1).toNat = 2 * p.toNat + 1 := by
  have hsh : (p <<< (1 : BitVec 64)) = (p <<< (1 : Nat)) := rfl
  have h1 : (1 : BitVec 64).toNat = 1 := rfl
  rw [hsh, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, h1]; omega

private theorem u64_shl1_add2_toNat {p : BitVec 64} (hp : p.toNat < 2 ^ 30) :
    (p <<< (1 : BitVec 64) + 1 + 1).toNat = 2 * p.toNat + 2 := by
  have h1 : (1 : BitVec 64).toNat = 1 := rfl
  rw [BitVec.toNat_add, u64_shl1_add1_toNat hp, h1]; omega

/-- Canonical FrameCalc WP soundness proof for `kissat_elim_heap_down`. -/
public theorem kissat_elim_heap_down_wp (Γ : Env) :
    ∀ a m Q X, elimHeapDownSpec a m Q X →
      Func.wp Γ kissat_elim_heap_down_body a m Q X := by
  rintro ⟨hp, hlen, v, ⟨⟩⟩ m Q X ⟨h, ws1, ss, R, hok, hm, hQ⟩
  have hmx : h.max_vars.toNat < 2 * dimacsBound := hok.max_vars_lt
  unfold dimacsBound at hmx
  have hcv : h.cur_vars.toNat ≤ h.max_vars.toNat := hok.cur_vars_le
  have hws1_len : ws1.length = 2 * h.max_vars.toNat := hok.ws1_len
  have hss_len : ss.length = h.max_vars.toNat := hok.ss_len
  unfold Func.wp kissat_elim_heap_down_body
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
          (fun st => (st.1, ())) (fun st => hlen.toNat - st.1.toNat) Inv ?_ ?_ ?_
        · rintro _ ⟨p, ws1'⟩ m' ⟨hp_lt, hlen', hm'⟩
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hQ ((ws1'.set p.toNat v).set (h.max_vars.toNat + v.toNat) (p.setWidth 32)) _
                (by rw [List.length_set, List.length_set, hlen']) (by framecalc)
        · rintro _ _ ⟨p, ws1'⟩ m' hB hL ⟨hp_lt, hlen', hm'⟩
          rw [Blocks.get_here]; dsimp only
          have hl_n : (p <<< (1 : BitVec 64) + 1).toNat = 2 * p.toNat + 1 :=
            u64_shl1_add1_toNat (by omega)
          have hr_n : (p <<< (1 : BitVec 64) + 1 + 1).toNat = 2 * p.toNat + 2 :=
            u64_shl1_add2_toNat (by omega)
          have hl_gt : p.toNat < (p <<< (1 : BitVec 64) + 1).toNat := by rw [hl_n]; omega
          have hr_gt : p.toNat < (p <<< (1 : BitVec 64) + 1 + 1).toNat := by rw [hr_n]; omega
          sym =>
            fsteps_nogrp
            · ftactic => exact hB (p, ws1') m' ⟨hp_lt, hlen', hm'⟩
            · ftactic => exact hB (p, ws1') m' ⟨hp_lt, hlen', hm'⟩
            · ftactic =>
                let JSt := BitVec 32 × BitVec 64 × BitVec 64
                let JInv : JSt → Mem 64 → Prop := fun (bv, _bk, best) m2 =>
                  p.toNat < best.toNat ∧ best.toNat < hlen.toNat ∧
                  bv.toNat < h.cur_vars.toNat ∧ m2 = m'
                refine wp_join_state (ts := [i32, i64, i64])
                  (fun (bv, bk, best) => (bv, bk, best, ())) JInv ?_ ?_
                · rintro _ ⟨bv, bk, best⟩ m2 ⟨hgt, hlt, hbv_lt, hm2⟩
                  subst hm2
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact hB (p, ws1') m2 ⟨hp_lt, hlen', hm'⟩
                    · ftactic =>
                        exact hL (best,
                          (ws1'.set p.toNat bv).set (h.max_vars.toNat + bv.toNat) (p.setWidth 32))
                          _ (Nat.sub_lt_sub_left hp_lt hgt)
                          ⟨hlt, by rw [List.length_set, List.length_set, hlen'], by framecalc⟩
                · intro _ hJ
                  have hl_lt : (p <<< (1 : BitVec 64) + 1).toNat < hlen.toNat := by
                    have h1 :
                        ¬hlen.toNat ≤
                          ((p <<< (1 : BitVec 64)).toNat + BitVec.toNat 1#64) % 2 ^ 64 := by
                      assumption
                    have hsh : (p <<< (1 : BitVec 64)).toNat = (p <<< (1 : Nat)).toNat := rfl
                    rw [hsh] at h1
                    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq] at h1
                    rw [hl_n]; omega
                  have hbv0_lt : (ws1'[2 * p.toNat + 1]'(by omega)).toNat < h.cur_vars.toNat := by
                    have h1 :
                        ¬h.cur_vars.toNat ≤ (ws1'[2 * p.toNat + 1]'(by omega)).toNat % 2 ^ 64 := by
                      assumption
                    have := (ws1'[2 * p.toNat + 1]'(by omega)).isLt; omega
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        refine wp_join_state (ts := [i32, i64, i64])
                          (fun (bv, bk, best) => (bv, bk, best, ())) JInv
                          (fun _ st m2 hst => by rw [Blocks.get_here]; exact hJ st m2 hst) ?_
                        intro _ hJ1
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hr_lt : (p <<< (1 : BitVec 64) + 1 + 1).toNat < hlen.toNat := by
                                have h1 :
                                    ((p <<< (1 : BitVec 64)).toNat + BitVec.toNat 1#64 +
                                      BitVec.toNat 1#64) % 2 ^ 64 < hlen.toNat := by
                                  assumption
                                have hsh :
                                    (p <<< (1 : BitVec 64)).toNat = (p <<< (1 : Nat)).toNat := rfl
                                rw [hsh] at h1
                                simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
                                  Nat.shiftLeft_eq] at h1
                                rw [hr_n]; omega
                              have hrv_lt :
                                  (ws1'[2 * p.toNat + 2]'(by omega)).toNat < h.cur_vars.toNat := by
                                have h1 :
                                    (ws1'[2 * p.toNat + 2]'(by omega)).toNat % 2 ^ 64 <
                                      h.cur_vars.toNat := by
                                  assumption
                                have := (ws1'[2 * p.toNat + 2]'(by omega)).isLt; omega
                              exact hJ1 (_, _, _) m' ⟨hr_gt, hr_lt, hrv_lt, rfl⟩
                          · ftactic => exact hJ1 (_, _, _) m' ⟨hl_gt, hl_lt, hbv0_lt, rfl⟩
                          · ftactic => exact hJ1 (_, _, _) m' ⟨hl_gt, hl_lt, hbv0_lt, rfl⟩
                    · ftactic => exact hJ (_, _, _) m' ⟨hl_gt, hl_lt, hbv0_lt, rfl⟩
        · intro _ _ _ hL
          exact hL (BitVec.setWidth 64 (ws1[h.max_vars.toNat + v.toNat]'(by omega)), ws1) m
            ⟨by rw [BitVec.toNat_setWidth]
                have := (ws1[h.max_vars.toNat + v.toNat]'(by omega)).isLt; omega,
             hws1_len, hm⟩

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
