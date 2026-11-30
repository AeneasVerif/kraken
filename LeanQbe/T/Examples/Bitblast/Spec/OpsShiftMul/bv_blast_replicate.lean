/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.Base

/-!
# Spec for `bv_blast_replicate` (`Spec.OpsShiftMul.bv_blast_replicate`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec

public section

/-- Canonical spec for `bv_blast_replicate(h, a_off, aw, n)`. -/
@[expose] def bvBlastReplicateSpec : Spec [i64, i32, i32, i32] [i32] :=
  fun ⟨h, aOff, aw, n, ⟨⟩⟩ m Q _X =>
    bvLitsPureOpBody h
      (fun hdr => decide (hdr.oom = 0#32 ∧ sliceOkBool hdr aOff aw = true ∧
        aw.toNat * n.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat))
      (BitVec.ofNat 32 (aw.toNat * n.toNat))
      (fun j => aOff.toNat + j % aw.toNat) m Q

theorem bvBlastReplicateSpec_xfree : bvBlastReplicateSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul
