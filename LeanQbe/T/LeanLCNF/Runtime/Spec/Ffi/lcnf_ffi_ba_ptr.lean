/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.Base

/-!
# Specification of `lcnf_ffi_ba_ptr` (`Runtime.Spec.Ffi.lcnf_ffi_ba_ptr`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

/-- `lcnf_ffi_ba_ptr(ba) -> ba + 24`: zero-copy payload pointer for any `ByteArray`. -/
@[expose] public def ffiBaPtrSpec : Spec [i64] [i64] := fun (ba, ()) m Q _ =>
  Q (ba + 24#64, ()) m

public theorem ffiBaPtrSpec_xfree : Spec.XFree ffiBaPtrSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
