/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_allocate_clause
public import LeanQbe.T.Examples.Kissat.Src.Arena
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `kissat_allocate_clause` (`Proofs.Arena.kissat_allocate_clause`)
-/

set_option autoImplicit false
set_option framecalc.check false

namespace LeanQbe.T.Examples.Kissat.Proofs.Arena

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Src.Arena

/-- WP soundness proof for `kissat_allocate_clause` against `allocClauseSpec`. -/
public theorem kissat_allocate_clause_wp (Γ : Env) :
    ∀ a m Q X, allocClauseSpec a m Q X →
      Func.wp Γ kissat_allocate_clause_body a m Q X := by
  rintro ⟨hp, sz, glue, red, ⟨⟩⟩ m Q X ⟨h, ar, R, hok, hm, hQ⟩
  have hle : h.arena_len.toNat ≤ h.arena_cap.toNat := hok.len_le
  have hcap : ar.length = h.arena_cap.toNat := hok.cap
  have hcap_lt : h.arena_cap.toNat < 2 ^ 62 := hok.cap_lt
  unfold Func.wp kissat_allocate_clause_body
  sym =>
    fsteps
    · ftactic =>
        have hoom : h.arena_cap.toNat - h.arena_len.toNat < 3 + sz.toNat := by bv_omega
        rw [ite_eq_left hoom] at hQ
        exact hQ
    all_goals
      ftactic =>
        have hfit : h.arena_len.toNat + 3 + sz.toNat ≤ h.arena_cap.toNat := by bv_omega
        have hnot : ¬ (h.arena_cap.toNat - h.arena_len.toNat < 3 + sz.toNat) := by omega
        rw [ite_eq_right hnot] at hQ
        refine hQ _ ?_
        unfold arenaHdrWord
        framecalc

end LeanQbe.T.Examples.Kissat.Proofs.Arena
