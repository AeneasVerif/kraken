/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.Base

/-!
# Specification of `kissat_vivify_subsumes_binary` (`Spec.Vivify.kissat_vivify_subsumes_binary`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Vivify

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`3` arrays) read-only specification of
`kissat_vivify_subsumes_binary(h, a, b)`: checks whether binary clause `(a, b)` is subsumed by
marked literals (`lit_mark`) and level-0 falsified literals (`values`, `level`). -/
@[expose] def vivSubsumesBinSpec : Spec [i64, i32, i32] [.bool] :=
  fun (hp, a, b, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      a.toNat < 2 * h.cur_vars.toNat ∧
      b.toNat < 2 * h.cur_vars.toNat ∧
      ArrLensOk h vivSubsumesBinArrs vs ∧
      VivValsDomain h.cur_vars.toNat vs.values ∧
      (Eq (h.At hp) ⋆ ArrSet h vivSubsumesBinArrs vs ⋆ R) m ∧
      ∀ ok : Bool,
        (ok = true →
          (vs.lit_mark[a.toNat]?.getD 0#8 ≠ 0#8 ∨
            (vs.values[a.toNat]?.getD 0#8 = 0xFF#8 ∧
              (vs.level[a.toNat / 2]?.getD 0#32).toNat = 0)) ∧
          (vs.lit_mark[b.toNat]?.getD 0#8 ≠ 0#8 ∨
            (vs.values[b.toNat]?.getD 0#8 = 0xFF#8 ∧
              (vs.level[b.toNat / 2]?.getD 0#32).toNat = 0))) →
        Q (ok, ()) m

theorem vivSubsumesBinSpec_xfree : Spec.XFree vivSubsumesBinSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Vivify
