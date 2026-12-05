/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.Base

/-!
# Specification of `kissat_find_ite_gate_side_fallback`
(`Spec.Gates.kissat_find_ite_gate_side_fallback`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Gates

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Minimal-footprint contract for `kissat_find_ite_gate_side_fallback(h, v, np, nn, neg)`.
Reads `arena`/`values` and writes only `scratch_buf[1024..1066)`. -/
@[expose] def findIteGateSideFallbackSpec : Spec [i64, i32, i32, i32, .bool] [.bool] :=
  fun (hp, _v, np, nn, _neg, ()) m Q _ =>
    ∃ (h : FullHdr) (ar : List (BitVec 32)) (vals : List (BitVec 8))
      (scr : List (BitVec 32)) (nv : Nat) (R : Mem 64 → Prop),
      2 * nv ≤ vals.length ∧ 1066 ≤ scr.length ∧
      np.toNat ≤ 512 ∧ nn.toNat ≤ 512 ∧
      (∀ i < np.toNat, GateEntryOk ar nv (scr[i]?.getD 0#32)) ∧
      (∀ j < nn.toNat, GateEntryOk ar nv (scr[512 + j]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
        ScrFrame scr scr' 1024 1066 →
        scr'[1059]? = scr[1059]? →
        (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Gates
