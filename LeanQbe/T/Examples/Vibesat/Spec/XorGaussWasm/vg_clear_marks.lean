/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.Base

/-!
# Specification of `vg_clear_marks` (`Vibesat.Spec.XorGaussWasm.vg_clear_marks`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm

open Std.ExtHashMap
open LeanQbe.T

/-- Sparse reset of `mrk[tq[0 ..< cnt)]` to `0#8`, preserving all untouched entries. -/
@[expose] def vgClearMarksSpec : Spec [i64, i64, i64] [] :=
  fun (mrkPtr, tqPtr, cnt, ()) m Q _ =>
    ∃ (mrk : List (BitVec 8)) (tq : List (BitVec 32)) (R : Mem 64 → Prop),
      cnt.toNat ≤ tq.length ∧ tq.length < 2 ^ 62 ∧ mrk.length < 2 ^ 62 ∧
      (∀ j < cnt.toNat, (tq[j]?.getD 0#32).toNat < mrk.length) ∧
      (array (t := i8) mrkPtr mrk ⋆ array (t := i32) tqPtr tq ⋆ R) m ∧
      ∀ mrk' m', mrk'.length = mrk.length →
        (∀ j < cnt.toNat, mrk'[(tq[j]?.getD 0#32).toNat]? = some 0#8) →
        (∀ v < mrk.length, (∀ j < cnt.toNat, (tq[j]?.getD 0#32).toNat ≠ v) →
          mrk'[v]? = mrk[v]?) →
        (array (t := i8) mrkPtr mrk' ⋆ array (t := i32) tqPtr tq ⋆ R) m' → Q () m'

theorem vgClearMarksSpec_xfree : Spec.XFree vgClearMarksSpec := by xfree

end LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
