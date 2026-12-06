/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Eliminate
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_generate_resolvent_pair
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_generate_resolvent_pair_lit
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_generate_resolvent_pair`
(`Proofs.Eliminate.kissat_generate_resolvent_pair`)

Proves `kissat_generate_resolvent_pair_wp` by delegating
`kissat_generate_resolvent_pair(h, v, pc, nc)` directly to
`kissat_generate_resolvent_pair_lit(h, v << 1, pc, nc) != 0u`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Src.Eliminate
open LeanQbe.T.Examples.Kissat.Proofs.Common

private theorem nat_two_mul_xor_one (n : Nat) : (2 * n) ^^^ 1 = 2 * n + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  cases i with
  | zero =>
    simp [Nat.testBit_zero]
  | succ k =>
    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    simp [show (2 * n + 1) / 2 = n by omega]

/-- Canonical FrameCalc WP soundness proof for `kissat_generate_resolvent_pair`. -/
public theorem kissat_generate_resolvent_pair_wp (Γ : Env)
    (hLit : Γ.Has "kissat_generate_resolvent_pair_lit" generateResolventPairLitSpec) :
    ∀ a m Q X, generateResolventPairSpec a m Q X →
      Func.wp Γ kissat_generate_resolvent_pair_body a m Q X := by
  rintro ⟨hp, v, pc, nc, ⟨⟩⟩ m Q X
    ⟨h, F_cur, vs, R, hb, hsc_ge, hsc_lt, hlens, ha, hsrch, hnd, hvs, hlm, hw, hv_lt, hpc, hnc,
      hpc_unsat, hheap, hm, hQ⟩
  have hv_bound : v.toNat < 2 * dimacsBound := by
    have := hb.max_vars_lt; have := hb.cur_vars_le; omega
  have hshl : (v <<< (1 : Nat)).toNat = 2 * v.toNat := (elim_pl_nl_eq v hv_bound).1
  unfold Func.wp kissat_generate_resolvent_pair_body
  dsimp only [vals, Arg.val]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hLit _ m _ _ ?_)
      dsimp only [generateResolventPairLitSpec, vals, Arg.val]
      refine ⟨h, F_cur, vs, R, hb, hsc_ge, hsc_lt, hlens, ha, hsrch, hnd, hvs, hlm, hw,
        by rw [hshl]; omega, ?_, by rw [hshl, nat_two_mul_xor_one]; exact hnc,
        by simpa only [hshl] using hpc_unsat, hheap, hm, ?_⟩
      · rw [hshl]
        unfold BveEntryOk at hpc
        by_cases hbin : (pc &&& 0x80000000#32) ≠ 0#32
        · rw [ite_eq_left hbin] at hpc ⊢; exact hpc
        · rw [ite_eq_right hbin] at hpc ⊢
          exact ⟨hpc.1, ha.lits_lt _ hpc.1 hpc.2, hnd _ hpc.1 hpc.2, ha.entails _ hpc.1 hpc.2⟩
      · intro r ag' ni' nr' tl' vs' m' hlens' hva' hwv' hws' hqs' hsc' hlm' hfl' hgarb' hscr'
          hheap' htl' _ _ hent' hm'
        sym =>
          fsteps_nogrp
          ftactic =>
            refine hQ (decide (r ≠ 0#32)) ag' ni' nr' tl' vs' m' hlens' hva' hwv' hws' hqs' hsc'
              hlm' hfl' hgarb' hscr' hheap' htl' ?_ hm'
            intro hok
            exact hent' (of_decide_eq_true hok)

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
