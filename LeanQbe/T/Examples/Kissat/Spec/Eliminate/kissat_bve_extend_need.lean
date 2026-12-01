/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.Base

/-!
# Specification of `kissat_bve_extend_need`
(`Spec.Eliminate.kissat_bve_extend_need`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Eliminate

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `2`-array read-only specification of `kissat_bve_extend_need(h, off, cnt)`:
computes the extension-stack word budget needed to weaken `scratch_buf[off ..< off + cnt)` without
mutating memory. -/
@[expose] def bveExtendNeedSpec : Spec [i64, i32, i32] [i64] :=
  fun (hp, off, cnt, ()) m Q _ =>
    ∃ (h : FullHdr) (ar scr : List (BitVec 32)) (R : Mem 64 → Prop),
      BveExtNeedOk h ar scr ∧
      off.toNat + cnt.toNat ≤ h.scratch_cap.toNat ∧
      (∀ i < cnt.toNat,
        let w := scr[off.toNat + i]?.getD 0#32
        (w &&& 0x80000000#32) ≠ 0#32 ∨ w.toNat + 2 < h.arena_cap.toNat) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ r : BitVec 64, Q (r, ()) m

theorem bveExtendNeedSpec_xfree : Spec.XFree bveExtendNeedSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Eliminate
