/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.Base

/-!
# Specification of `kissat_compact_queue_sift` (`Spec.Compact.kissat_compact_queue_sift`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Compact

open LeanQbe.T

/-- Small-footprint `2`-array specification of `kissat_compact_queue_sift(qs, ws, start, n)`:
max-heap sift-down over `ws[0 ..< n)` ordered by read-only `qs` (`q_stamp`). -/
@[expose] def compactSiftQSpec : Spec [i64, i64, i64, i64] [] :=
  fun (qsp, wsp, start, n, ()) m Q _ =>
    ∃ (qs ws : List (BitVec 32)) (R : Mem 64 → Prop),
      start.toNat < n.toNat ∧ n.toNat ≤ ws.length ∧ n.toNat < 2 ^ 62 ∧
      (∀ k < n.toNat, (ws[k]?.getD 0#32).toNat < qs.length) ∧
      (array (t := i32) qsp qs ⋆ array (t := i32) wsp ws ⋆ R) m ∧
      ∀ (ws' : List (BitVec 32)) (m' : Mem 64),
        ws'.length = ws.length →
        (∀ k, n.toNat ≤ k → ws'[k]? = ws[k]?) →
        (∀ k < n.toNat, ∃ j < n.toNat, ws'[k]? = ws[j]?) →
        (array (t := i32) qsp qs ⋆ array (t := i32) wsp ws' ⋆ R) m' →
        Q () m'

theorem compactSiftQSpec_xfree : Spec.XFree compactSiftQSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Compact
