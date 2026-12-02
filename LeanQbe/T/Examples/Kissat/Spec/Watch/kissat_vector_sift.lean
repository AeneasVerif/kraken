/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base

/-!
# Specification of `kissat_vector_sift` (`Spec.Watch.kissat_vector_sift`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Watch

open LeanQbe.T

/-- Specification of `kissat_vector_sift(wvec, ws, start, n)`: restores `WsortMaxHeap` on
`ws[start ..< n)` keyed by `watchOff wvec`, preserving `ws.Perm` outside `[start, n)`. -/
@[expose] def vectorSiftSpec : Spec [i64, i64, i64, i64] [] :=
  fun (wvec_ptr, ws_ptr, start, n, ()) m Q _ =>
    ∃ (nlits : Nat) (wvec ws : List (BitVec 32)) (R : Mem 64 → Prop),
      2 * nlits ≤ wvec.length ∧
      start.toNat < n.toNat ∧
      n.toNat < 2 ^ 62 ∧
      n.toNat ≤ ws.length ∧
      (∀ i < n.toNat, (ws[i]?.getD 0#32).toNat < nlits) ∧
      WsortMaxHeap wvec ws (start.toNat + 1) n.toNat ∧
      (array (t := i32) wvec_ptr wvec ⋆ array (t := i32) ws_ptr ws ⋆ R) m ∧
      ∀ (ws' : List (BitVec 32)) (m' : Mem 64),
        ws'.length = ws.length →
        ws'.Perm ws →
        (∀ i, i < start.toNat ∨ n.toNat ≤ i → ws'[i]? = ws[i]?) →
        WsortMaxHeap wvec ws' start.toNat n.toNat →
        (array (t := i32) wvec_ptr wvec ⋆ array (t := i32) ws_ptr ws' ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Watch
