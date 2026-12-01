/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.Base

/-!
# Specification of `kissat_find_ite_gate_side`
(`Spec.Gates.kissat_find_ite_gate_side`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Gates

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Minimal-footprint contract for `kissat_find_ite_gate_side(h, v, np, nn, neg)`.
Reads `arena`/`values` and writes at most `scratch_buf[4002 .. 4138)`. -/
@[expose] def findIteGateSideSpec : Spec [i64, i32, i32, i32, .bool] [.bool] :=
  fun (hp, v, np, nn, _neg, ()) m Q _ =>
    ∃ (h : FullHdr) (ar scr : List (BitVec 32)) (vals : List (BitVec 8))
      (nv : Nat) (R : Mem 64 → Prop),
      2 * nv ≤ vals.length ∧ 2 * nv ≤ 2 ^ 32 ∧
      v.toNat < nv ∧ gatesM8Ite.capMin ≤ scr.length ∧
      np.toNat ≤ gatesM8Ite.half ∧ nn.toNat ≤ gatesM8Ite.half ∧
      (∀ i < np.toNat, GateEntryOk ar nv (scr[i]?.getD 0#32)) ∧
      (∀ j < nn.toNat, GateEntryOk ar nv (scr[gatesM8Ite.half + j]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
        ScrFrame scr scr' gatesM8Ite.winLo gatesM8Ite.winHi →
        (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Gates
