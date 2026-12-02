/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base

/-!
# Specification of `kissat_vector_radix_sort` (`Spec.Watch.kissat_vector_radix_sort`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Watch

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Specification of `kissat_vector_radix_sort(wvec, ws, tmp, cnt, n, max_off)`: sorts
`ws[0 ..< n)` in non-decreasing order of `watchOff wvec (wsVal ws j)` using auxiliary
`tmp` and `cnt` (`256` entries) buffers, preserving `ws[n ..)`. -/
@[expose] def vectorRadixSortSpec : Spec [i64, i64, i64, i64, i64, i64] [] :=
  fun (wvec_ptr, ws_ptr, tmp_ptr, cnt_ptr, n, max_off, ()) m Q _ =>
    ∃ (wvec ws tmp cnt : List (BitVec 32)) (R : Mem 64 → Prop),
      n.toNat ≤ ws.length ∧
      n.toNat ≤ tmp.length ∧
      256 ≤ cnt.length ∧
      n.toNat < 2 ^ 31 ∧
      max_off.toNat < 2 ^ 32 ∧
      (∀ j < n.toNat, 2 * wsVal ws j + 1 < wvec.length ∧
        watchOff wvec (wsVal ws j) ≤ max_off.toNat) ∧
      (array (t := i32) wvec_ptr wvec ⋆ array (t := i32) ws_ptr ws ⋆
        array (t := i32) tmp_ptr tmp ⋆ array (t := i32) cnt_ptr cnt ⋆ R) m ∧
      ∀ (ws' tmp' cnt' : List (BitVec 32)) (m' : Mem 64),
        ws'.length = ws.length →
        tmp'.length = tmp.length →
        cnt'.length = cnt.length →
        (ws'.take n.toNat).Perm (ws.take n.toNat) →
        SortedRange (watchOff wvec) ws' 0 n.toNat →
        (∀ i, n.toNat ≤ i → ws'[i]? = ws[i]?) →
        (array (t := i32) wvec_ptr wvec ⋆ array (t := i32) ws_ptr ws' ⋆
          array (t := i32) tmp_ptr tmp' ⋆ array (t := i32) cnt_ptr cnt' ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Watch
