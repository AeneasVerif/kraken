/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Driver.Base
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.DriverTemplates
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.AtSpecs

/-!
# Spec for `bv_eval_ops_shift_mul` (`Spec.Driver.bv_eval_ops_shift_mul`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.Driver

open Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec

public section

/-- Canonical spec for `bv_eval_ops_shift_mul(h, node_idx)`. -/
abbrev bvEvalOpsShiftMulSpec : Spec [i64, i32] [.bool] :=
  bvEvalSubSpec

theorem bvEvalOpsShiftMulSpec_xfree : bvEvalOpsShiftMulSpec.XFree :=
  bvEvalSubSpec_xfree

end

end LeanQbe.T.Examples.Bitblast.Spec.Driver
