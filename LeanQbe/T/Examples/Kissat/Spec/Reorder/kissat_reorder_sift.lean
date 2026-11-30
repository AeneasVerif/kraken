/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Reorder.Base

/-!
# Specification of `kissat_reorder_sift` (`Spec.Reorder.kissat_reorder_sift`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Reorder

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `3`-array contract for `kissat_reorder_sift(h, start, n)`: sifts `wsort` in
place over `[0 ..< n)` while preserving `wsort.length`, `WsortBounded`, and suffix `j ≥ n`. -/
@[expose] def reorderSiftSpec : Spec [i64, i64, i64] [] :=
  fun (hp, _start, n, ()) m Q _ =>
    ∃ (h : FullHdr) (ws : List (BitVec 32)) (wl : List (BitVec 64))
      (qs : List (BitVec 32)) (R : Mem 64 → Prop),
      SiftOk h ws wl qs ∧ WsortBounded ws n.toNat h.cur_vars.toNat ∧
      (SiftMem hp h ws wl qs ⋆ R) m ∧
      ∀ (ws' : List (BitVec 32)) (m' : Mem 64),
        ws'.length = ws.length →
        WsortBounded ws' n.toNat h.cur_vars.toNat →
        (∀ j, n.toNat ≤ j → ws'[j]? = ws[j]?) →
        (SiftMem hp h ws' wl qs ⋆ R) m' → Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Reorder
