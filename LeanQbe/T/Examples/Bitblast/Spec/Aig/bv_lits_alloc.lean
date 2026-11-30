/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Aig.Base

/-!
# Spec for `bv_lits_alloc` (`Spec.Aig.bv_lits_alloc`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.Aig

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec

public section

/-- Canonical spec for `bv_lits_alloc(h, count)`. -/
@[expose] def bvLitsAllocSpec : Spec [i64, i32] [i32] :=
  fun ⟨h, count, ⟨⟩⟩ m Q _X =>
    ∃ (hdr : BVHdrState) (R : Mem 64 → Prop),
      (bvHdrMem h hdr ⋆ R) m ∧
      if hdr.oom = 0#32 ∧ hdr.lits_len.toNat ≤ hdr.lits_cap.toNat ∧
          count.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat then
        ∀ m' : Mem 64,
          (bvHdrMem h { hdr with lits_len := hdr.lits_len + count } ⋆ R) m' →
          Q (hdr.lits_len, ⟨⟩) m'
      else
        let oom' := if hdr.oom ≠ 0#32 then hdr.oom else 1#32
        ∀ m' : Mem 64,
          (bvHdrMem h { hdr with oom := oom' } ⋆ R) m' →
          Q (0xFFFFFFFF#32, ⟨⟩) m'

theorem bvLitsAllocSpec_xfree : bvLitsAllocSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.Aig
