/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.Base

/-!
# Spec for `bv_blast_ashr` (`Spec.OpsShiftMul.bv_blast_ashr`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec

public section

/-- Canonical spec for `bv_blast_ashr(h, a_off, w, b_off, nw)`. -/
@[expose] def bvBlastAshrSpec : Spec [i64, i32, i32, i32, i32] [i32] :=
  fun ⟨h, aOff, w, bOff, nw, ⟨⟩⟩ m Q _X =>
    bvBlastBinOpSpecBody h aOff w bOff nw true BitVec.sshiftRight' false m Q

theorem bvBlastAshrSpec_xfree : bvBlastAshrSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul
