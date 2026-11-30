/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.Base

/-!
# Spec for `bv_blast_append` (`Spec.OpsCore.bv_blast_append`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.OpsCore

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec

public section

/-- Canonical spec for `bv_blast_append(h, lhs_off, lw, rhs_off, rw)`. -/
@[expose] def bvBlastAppendSpec : Spec [i64, i32, i32, i32, i32] [i32] :=
  fun (h, lhs_off, lw, rhs_off, rw, ⟨⟩) m Q _X =>
    ∃ hdr litsPool R,
      (bvHdrMem h hdr ⋆ array (t := i32) hdr.lits_ptr litsPool ⋆ R) m ∧
      hdr.lits_cap.toNat ≤ litsPool.length ∧
      ∀ (ret : BitVec 32) (hdr' : BVHdrState) (litsPool' : List (BitVec 32)) (m' : Mem 64),
        hdr.BlastFrame hdr' →
        hdr'.aig_len = hdr.aig_len →
        litsPool'.length = litsPool.length →
        (∀ i < hdr.lits_len.toNat, litsPool'.getD i 0#32 = litsPool.getD i 0#32) →
        (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
        (hdr.oom = 0#32 → sliceBoundsOk hdr lhs_off lw = true →
          sliceBoundsOk hdr rhs_off rw = true →
          lw.toNat + rw.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat → hdr'.oom = 0#32) →
        (hdr'.oom = 0#32 →
          hdr.oom = 0#32 ∧ sliceBoundsOk hdr lhs_off lw = true ∧
          sliceBoundsOk hdr rhs_off rw = true ∧
          lw.toNat + rw.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat ∧
          ret = hdr.lits_len ∧ hdr'.lits_len = hdr.lits_len + (lw + rw) ∧
          (lw + rw).toNat = lw.toNat + rw.toNat ∧
          (∀ j < rw.toNat,
            litsPool'.getD (ret.toNat + j) 0#32 = litsPool.getD (rhs_off.toNat + j) 0#32) ∧
          (∀ j < lw.toNat,
            litsPool'.getD (ret.toNat + rw.toNat + j) 0#32 =
              litsPool.getD (lhs_off.toNat + j) 0#32)) →
        (hdr'.oom ≠ 0#32 → hdr'.lits_len = hdr.lits_len ∧ litsPool' = litsPool ∧
          ret = 0xFFFFFFFF#32) →
        (bvHdrMem h hdr' ⋆ array (t := i32) hdr'.lits_ptr litsPool' ⋆ R) m' →
        Q (ret, ⟨⟩) m'

theorem bvBlastAppendSpec_xfree : bvBlastAppendSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.OpsCore
