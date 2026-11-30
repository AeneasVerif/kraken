/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Aig.Base
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.AigTemplates

/-!
# Spec for `bv_aig_beq` (`Spec.Aig.bv_aig_beq`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.Aig

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec

public section

/-- Canonical spec for `bv_aig_beq(h, a, b)`. -/
abbrev bvAigBeqSpec : Spec [i64, i32, i32] [i32] :=
  bvAigBinSpec (· == ·) 3

theorem bvAigBeqSpec_xfree : bvAigBeqSpec.XFree :=
  bvAigBinSpec_xfree

end

end LeanQbe.T.Examples.Bitblast.Spec.Aig
