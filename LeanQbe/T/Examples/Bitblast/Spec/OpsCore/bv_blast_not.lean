/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.Base

/-!
# Spec for `bv_blast_not` (`Spec.OpsCore.bv_blast_not`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.OpsCore

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec

public section

/-- Canonical spec for `bv_blast_not(h, a_off, w)`. -/
@[expose] def bvBlastNotSpec : Spec [i64, i32, i32] [i32] :=
  fun (h, a_off, w, ⟨⟩) m Q _X =>
    ∃ hdr litsPool R,
      (bvHdrMem h hdr ⋆ array (t := i32) hdr.lits_ptr litsPool ⋆ R) m ∧
      hdr.lits_cap.toNat ≤ litsPool.length ∧
      ∀ (ret : BitVec 32) (hdr' : BVHdrState) (litsPool' : List (BitVec 32)) (m' : Mem 64),
        hdr.BlastFrame hdr' →
        hdr'.aig_len = hdr.aig_len →
        litsPool'.length = litsPool.length →
        (∀ i < hdr.lits_len.toNat, litsPool'.getD i 0#32 = litsPool.getD i 0#32) →
        (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
        (hdr.oom = 0#32 → sliceBoundsOk hdr a_off w = true →
          w.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat → hdr'.oom = 0#32) →
        (hdr'.oom = 0#32 →
          hdr.oom = 0#32 ∧ sliceBoundsOk hdr a_off w = true ∧
          w.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat ∧
          ret = hdr.lits_len ∧ hdr'.lits_len = hdr.lits_len + w ∧
          ∀ j < w.toNat, litsPool'.getD (ret.toNat + j) 0#32 =
            litsPool.getD (a_off.toNat + j) 0#32 ^^^ 1#32) →
        (hdr'.oom ≠ 0#32 → hdr'.lits_len = hdr.lits_len ∧ litsPool' = litsPool ∧
          ret = 0xFFFFFFFF#32) →
        (bvHdrMem h hdr' ⋆ array (t := i32) hdr'.lits_ptr litsPool' ⋆ R) m' →
        Q (ret, ⟨⟩) m'

theorem bvBlastNotSpec_xfree : bvBlastNotSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.OpsCore
