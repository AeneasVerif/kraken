/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.Base

/-!
# Spec for `bv_copy_lits` (`Spec.OpsShiftMul.bv_copy_lits`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec

public section

/-- Canonical spec for `bv_copy_lits(h, dst_off, src_off, w)`. -/
@[expose] def bvCopyLitsSpec : Spec [i64, i32, i32, i32] [] :=
  fun ⟨h, dstOff, srcOff, w, ⟨⟩⟩ m Q _X =>
    ∃ (hdr : BVHdrState) (litsPool : List (BitVec 32)) (R : Mem 64 → Prop),
      litsPool.length < 2 ^ 32 ∧
      dstOff.toNat + w.toNat ≤ litsPool.length ∧
      srcOff.toNat + w.toNat ≤ litsPool.length ∧
      (dstOff.toNat + w.toNat ≤ srcOff.toNat ∨ srcOff.toNat + w.toNat ≤ dstOff.toNat) ∧
      (bvHdrMem h hdr ⋆ array (t := i32) hdr.lits_ptr litsPool ⋆ R) m ∧
      ∀ (litsPool' : List (BitVec 32)) (m' : Mem 64),
        litsPool'.length = litsPool.length →
        (∀ p, p < dstOff.toNat ∨ dstOff.toNat + w.toNat ≤ p →
          litsPool'.getD p 0#32 = litsPool.getD p 0#32) →
        (∀ j < w.toNat,
          litsPool'.getD (dstOff.toNat + j) 0#32 = litsPool.getD (srcOff.toNat + j) 0#32) →
        (bvHdrMem h hdr ⋆ array (t := i32) hdr.lits_ptr litsPool' ⋆ R) m' →
        Q ⟨⟩ m'

theorem bvCopyLitsSpec_xfree : bvCopyLitsSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul
