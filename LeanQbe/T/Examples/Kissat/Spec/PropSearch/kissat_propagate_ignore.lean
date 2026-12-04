/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.Base
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_propagate_ignore_hot

/-!
# Specification of `kissat_propagate_ignore` (`Spec.PropSearch.kissat_propagate_ignore`)

(`0` `Src.*` imports, `0` `Proof.*` imports, `0` `public section`, `1` `: Spec` decl.)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Spec.PropSearch

open LeanQbe.T

/-- Small-footprint (`12`-array `propSearchArrs` + `M6HdrExt`) specification of
`kissat_propagate_ignore(h, ignore_ref)`. -/
@[expose] public def propagateIgnoreSpec : Spec [i64, i64] [i64] :=
  propagateIgnoreHotSpec

public theorem propagateIgnoreSpec_xfree : Spec.XFree propagateIgnoreSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.PropSearch
