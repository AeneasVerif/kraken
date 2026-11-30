/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.Base

/-!
# Spec for `bv_slice_ok` (`Spec.OpsCore.bv_slice_ok`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.OpsCore

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec

public section

/-- Canonical spec for `bv_slice_ok(h, off, w)`. -/
@[expose] def bvSliceOkSpec : Spec [i64, i32, i32] [Ty.bool] :=
  fun (h, off, w, ⟨⟩) m Q _X =>
    ∃ hdr R,
      (bvHdrMem h hdr ⋆ R) m ∧
      Q (sliceBoundsOk hdr off w, ⟨⟩) m

theorem bvSliceOkSpec_xfree : bvSliceOkSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.OpsCore
