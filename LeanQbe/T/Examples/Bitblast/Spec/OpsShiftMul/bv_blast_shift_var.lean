/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.Base

/-!
# Spec for `bv_blast_shift_var` (`Spec.OpsShiftMul.bv_blast_shift_var`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec

public section

/-- Canonical spec for `bv_blast_shift_var(h, a_off, w, b_off, nw, op)`. -/
@[expose] def bvBlastShiftVarSpec : Spec [i64, i32, i32, i32, i32, i32] [i32] :=
  fun ⟨h, aOff, w, bOff, nw, op, ⟨⟩⟩ m Q _X =>
    bvBlastBinOpSpecBody h aOff w bOff nw
      (decide (op = 19#32 ∨ op = 20#32 ∨ op = 21#32))
      (bvShiftSem op) false m Q

theorem bvBlastShiftVarSpec_xfree : bvBlastShiftVarSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul
