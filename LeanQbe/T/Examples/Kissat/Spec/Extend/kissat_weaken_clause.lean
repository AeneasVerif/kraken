/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Extend.Base

/-!
# Specification of `kissat_weaken_clause` (`Spec.Extend.kissat_weaken_clause`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Extend

open LeanQbe.T
open Std.ExtHashMap
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint specification of `kissat_weaken_clause(h, blk_lit, cref)`.
Owns `FullHdr`, `values`, `level`, `arena`, and `extend_stk`, updating only `extend_stk`
(preserving entries below `h.extend_len`) and `h.extend_len`. -/
@[expose] def weakenClauseSpec : Spec [i64, i32, i32] [.bool] :=
  fun (hp, _blkLit, _cref, ()) m Q _ =>
    ∃ (h : FullHdr) (vals : List (BitVec 8)) (lvl ar ext : List (BitVec 32))
      (R : Mem 64 → Prop),
      WeakenClauseOk h vals lvl ar ext ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.level lvl ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.extend_stk ext ⋆ R) m ∧
      ∀ (ok : Bool) (el' : BitVec 64) (ext' : List (BitVec 32)) (m' : Mem 64),
        ext'.length = ext.length →
        el'.toNat ≤ h.extend_cap.toNat →
        (∀ i < h.extend_len.toNat, ext'[i]? = ext[i]?) →
        (Eq ((h.set_extend_len el').At hp) ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.level lvl ⋆ array (t := i32) h.arena ar ⋆
          array (t := i32) h.extend_stk ext' ⋆ R) m' →
        Q (ok, ()) m'

theorem weakenClauseSpec_xfree : Spec.XFree weakenClauseSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Extend
