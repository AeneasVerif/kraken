/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base

/-!
# Specification of `kissat_mark_reason_clauses_impl`
(`Spec.Collect.kissat_mark_reason_clauses_impl`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Collect

open LeanQbe.T
open Std.ExtHashMap
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

/-- Precondition bounds for `kissat_mark_reason_clauses_impl` (vacuous when `cur_level = 0`). -/
@[expose] def MarkReasonsPre (h : FullHdr) (trl lvl rsns ftrl ar : List (BitVec 32)) : Prop :=
  h.cur_level ≠ 0#64 →
    1 < ftrl.length ∧ ftrl.length ≤ 2 * dimacsBound ∧
    (ftrl[1]?.getD 0#32).toNat ≤ h.trail_end.toNat ∧
    h.trail_end.toNat ≤ trl.length ∧ trl.length < 2 * dimacsBound ∧
    h.cur_vars.toNat ≤ lvl.length ∧ lvl.length < 2 * dimacsBound ∧
    h.cur_vars.toNat ≤ rsns.length ∧ rsns.length < 2 * dimacsBound ∧
    h.arena_len.toNat ≤ ar.length ∧ ar.length < 2 * dimacsBound

/-- Small-footprint contract for `kissat_mark_reason_clauses_impl(h, set_flag)`. -/
@[expose] def markReasonsSpec : Spec [i64, .bool] [] :=
  fun (hp, set_flag, ()) m Q _ =>
    ∃ (h : FullHdr) (trl lvl rsns ftrl ar : List (BitVec 32)) (R : Mem 64 → Prop),
      MarkReasonsPre h trl lvl rsns ftrl ar ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.trail trl ⋆ array (t := i32) h.level lvl ⋆
        array (t := i32) h.reason rsns ⋆ array (t := i32) h.frame_trail ftrl ⋆
        array (t := i32) h.arena ar ⋆ R) m ∧
      ∀ m',
        (Eq (h.At hp) ⋆ array (t := i32) h.trail trl ⋆ array (t := i32) h.level lvl ⋆
          array (t := i32) h.reason rsns ⋆ array (t := i32) h.frame_trail ftrl ⋆
          array (t := i32) h.arena (markReasonsEff set_flag h trl lvl rsns ftrl ar) ⋆ R) m' →
        Q () m'

theorem markReasonsSpec_xfree : Spec.XFree markReasonsSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Collect
