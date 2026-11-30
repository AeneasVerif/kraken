/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Extend.Base

/-!
# Specification of `kissat_weaken_binary` (`Spec.Extend.kissat_weaken_binary`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Extend

open LeanQbe.T
open Std.ExtHashMap
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint specification of `kissat_weaken_binary(h, blk_lit, other)`.
Owns `FullHdr`, `values`, `level`, and `extend_stk`, updating only `extend_stk` (preserving
entries below `h.extend_len`) and `h.extend_len`. -/
@[expose] def weakenBinarySpec : Spec [i64, i32, i32] [.bool] :=
  fun (hp, _blkLit, _other, ()) m Q _ =>
    ∃ (h : FullHdr) (vals : List (BitVec 8)) (lvl ext : List (BitVec 32))
      (R : Mem 64 → Prop),
      WeakenOk h vals lvl ext ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.level lvl ⋆ array (t := i32) h.extend_stk ext ⋆ R) m ∧
      ∀ (ok : Bool) (el' : BitVec 64) (ext' : List (BitVec 32)) (m' : Mem 64),
        ext'.length = ext.length →
        el'.toNat ≤ h.extend_cap.toNat →
        (∀ i < h.extend_len.toNat, ext'[i]? = ext[i]?) →
        (Eq ((h.set_extend_len el').At hp) ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.level lvl ⋆ array (t := i32) h.extend_stk ext' ⋆ R) m' →
        Q (ok, ()) m'

theorem weakenBinarySpec_xfree : Spec.XFree weakenBinarySpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Extend
