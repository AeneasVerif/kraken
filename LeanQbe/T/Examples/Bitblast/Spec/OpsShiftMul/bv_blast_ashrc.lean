/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.Base

/-!
# Spec for `bv_blast_ashrc` (`Spec.OpsShiftMul.bv_blast_ashrc`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec

public section

/-- Canonical spec for `bv_blast_ashrc(h, a_off, w, n)`. -/
@[expose] def bvBlastAshrcSpec : Spec [i64, i32, i32, i32] [i32] :=
  fun ⟨h, aOff, w, n, ⟨⟩⟩ m Q _X =>
    bvLitsPureOpBody h
      (fun hdr => decide (hdr.oom = 0#32 ∧ sliceOkBool hdr aOff w = true ∧
        w.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat))
      w
      (fun j => aOff.toNat + (if n.toNat + j < w.toNat then n.toNat + j else w.toNat - 1))
      m Q

theorem bvBlastAshrcSpec_xfree : bvBlastAshrcSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul
