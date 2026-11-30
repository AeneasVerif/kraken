/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.Base

/-!
# Spec for `bv_blast_get_lsb_d` (`Spec.OpsCore.bv_blast_get_lsb_d`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.OpsCore

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec

public section

/-- Canonical spec for `bv_blast_get_lsb_d(h, a_off, aw, idx)`. -/
@[expose] def bvBlastGetLsbDSpec : Spec [i64, i32, i32, i32] [i32] :=
  fun (h, a_off, aw, idx, ⟨⟩) m Q _X =>
    ∃ hdr litsPool R,
      (bvHdrMem h hdr ⋆ array (t := i32) hdr.lits_ptr litsPool ⋆ R) m ∧
      hdr.lits_len.toNat ≤ litsPool.length ∧
      ∀ (ret : BitVec 32) (hdr' : BVHdrState) (m' : Mem 64),
        hdr.AigFrame hdr' →
        hdr'.aig_len = hdr.aig_len →
        (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
        (hdr.oom = 0#32 → sliceBoundsOk hdr a_off aw = true → hdr'.oom = 0#32) →
        (hdr'.oom = 0#32 →
          hdr.oom = 0#32 ∧ sliceBoundsOk hdr a_off aw = true ∧
          ret = if idx < aw then litsPool.getD (a_off.toNat + idx.toNat) 0#32 else 0#32) →
        (hdr'.oom ≠ 0#32 → ret = 0#32) →
        (bvHdrMem h hdr' ⋆ array (t := i32) hdr'.lits_ptr litsPool ⋆ R) m' →
        Q (ret, ⟨⟩) m'

theorem bvBlastGetLsbDSpec_xfree : bvBlastGetLsbDSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.OpsCore
