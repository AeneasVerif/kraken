/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Aig.Base

/-!
# Spec for `bv_aig_not` (`Spec.Aig.bv_aig_not`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.Aig

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec

public section

/-- Canonical spec for `bv_aig_not(l)`. -/
@[expose] def bvAigNotSpec : Spec [i32] [i32] :=
  fun ⟨l, ⟨⟩⟩ m Q _X => Q (l ^^^ 1#32, ⟨⟩) m

theorem bvAigNotSpec_xfree : bvAigNotSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.Aig
