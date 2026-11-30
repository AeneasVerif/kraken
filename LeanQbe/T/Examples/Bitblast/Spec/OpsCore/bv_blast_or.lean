/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.Base
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.OpsCoreTemplates

/-!
# Spec for `bv_blast_or` (`Spec.OpsCore.bv_blast_or`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.OpsCore

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec

public section

/-- Canonical spec for `bv_blast_or(h, a_off, b_off, w)`. -/
@[expose] def bvBlastOrSpec : Spec [i64, i32, i32, i32] [i32] := bvBlastBitwiseSpec (· || ·) 1

theorem bvBlastOrSpec_xfree : bvBlastOrSpec.XFree :=
  bvBlastBitwiseSpec_xfree

end

end LeanQbe.T.Examples.Bitblast.Spec.OpsCore
