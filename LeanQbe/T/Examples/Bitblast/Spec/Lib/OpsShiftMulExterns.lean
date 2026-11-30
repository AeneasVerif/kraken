/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.Base

/-!
# Localized Extern Specs for `OpsShiftMul` (`Spec.Lib.OpsShiftMulExterns`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Spec

public section

/-- Canonical spec for extern `bv_slice_ok(h, off, w)`. -/
@[expose] def smBvSliceOkSpec : Spec [i64, i32, i32] [.bool] :=
  fun ⟨h, off, w, ⟨⟩⟩ m Q _X =>
    ∃ (hdr : BVHdrState) (R : Mem 64 → Prop),
      (bvHdrMem h hdr ⋆ R) m ∧
      Q (sliceOkBool hdr off w, ⟨⟩) m

theorem smBvSliceOkSpec_xfree : smBvSliceOkSpec.XFree :=
  fun _ _ _ _ _ h => h

/-- Canonical spec for extern `bv_blast_add(h, a_off, b_off, w)`. -/
@[expose] def smBvBlastAddSpec : Spec [i64, i32, i32, i32] [i32] :=
  fun ⟨h, aOff, bOff, w, ⟨⟩⟩ m Q _X =>
    bvBlastBinOpSpecBody h aOff w bOff w true (· + ·) true m Q

theorem smBvBlastAddSpec_xfree : smBvBlastAddSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul
