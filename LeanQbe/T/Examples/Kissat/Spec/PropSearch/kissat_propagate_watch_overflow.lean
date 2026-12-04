/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.Base
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch

/-!
# Specification of `kissat_propagate_watch_overflow`
(`Spec.PropSearch.kissat_propagate_watch_overflow`)

(`0` `Src.*` imports, `0` `Proof.*` imports, `0` `public section`, `1` `: Spec` decl.)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Spec.PropSearch

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec.Watch

/-- Small-footprint (`3`-array `watchPushArrs`) specification of
`kissat_propagate_watch_overflow(h, rw, w0, cref)` (`kissat_push_watch(h, rw, w0, cref, 2u)`). -/
@[expose] public def propagateWatchOverflowSpec : Spec [i64, i32, i32, i32] [.bool] :=
  fun (hp, rw, w0, cref, ()) m Q X =>
    pushWatchSpec (hp, rw, w0, cref, 2#32, ()) m Q X

public theorem propagateWatchOverflowSpec_xfree :
    Spec.XFree propagateWatchOverflowSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.PropSearch
