/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Aig.Base

/-!
# Spec for `bv_aig_init` (`Spec.Aig.bv_aig_init`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.Aig

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec

public section

/-- Canonical spec for `bv_aig_init(h, aig_ptr, aig_cap, ht_ptr, ht_mask, num_atoms)`. -/
@[expose] def bvAigInitSpec : Spec [i64, i64, i32, i64, i32, i32] [] :=
  fun ⟨h, aigPtr, aigCap, htPtr, htMask, numAtoms, ⟨⟩⟩ m Q _X =>
    ∃ (hdr : BVHdrState) (htSlots : List (BitVec 32)) (R : Mem 64 → Prop),
      htSlots.length = htMask.toNat + 1 ∧
      htSlots.length ≤ 2 ^ 30 ∧
      numAtoms.toNat + 1 < 2 ^ 32 ∧
      (bvHdrMem h hdr ⋆ array (t := i32) htPtr htSlots ⋆ R) m ∧
      ∀ m' : Mem 64,
        (bvHdrMem h { hdr with
            aig_ptr := aigPtr, aig_cap := aigCap, ht_ptr := htPtr,
            ht_mask := htMask, num_atoms := numAtoms,
            aig_len := numAtoms + 1#32, oom := 0#32 } ⋆
          array (t := i32) htPtr (List.replicate (htMask.toNat + 1) 0#32) ⋆ R) m' →
        Q ⟨⟩ m'

theorem bvAigInitSpec_xfree : bvAigInitSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.Aig
