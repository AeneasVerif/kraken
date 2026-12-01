/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.Base

/-!
# Specification of `kissat_find_equivalence_gate_fallback`
(`Spec.Gates.kissat_find_equivalence_gate_fallback`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Gates

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Minimal-footprint contract for `kissat_find_equivalence_gate_fallback(h, np, nn)`.
Reads `values`, temporarily marks/clears `lit_mark`, and writes only `scratch_buf[1024..1058)`. -/
@[expose] def findEquivGateFallbackSpec : Spec [i64, i32, i32] [.bool] :=
  fun (hp, np, nn, ()) m Q _ =>
    ∃ (h : FullHdr) (vals lm : List (BitVec 8)) (scr : List (BitVec 32)) (nv : Nat)
      (R : Mem 64 → Prop),
      2 * nv ≤ vals.length ∧ 2 * nv ≤ lm.length ∧ LitMarkClear lm ∧
      1058 ≤ scr.length ∧ np.toNat ≤ 512 ∧ nn.toNat ≤ 512 ∧
      (∀ i < np.toNat, GateBinEntryOk nv (scr[i]?.getD 0#32)) ∧
      (∀ j < nn.toNat, GateBinEntryOk nv (scr[512 + j]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm ⋆
        array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (ok : Bool) (lm' : List (BitVec 8)) (scr' : List (BitVec 32)) (m' : Mem 64),
        lm'.length = lm.length → LitMarkClear lm' → ScrFrame scr scr' 1024 1058 →
        (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm' ⋆
          array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Gates
