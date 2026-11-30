/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.Base

/-!
# Specification of `r2b_utf8_len` (`Runtime.Spec.Strings.r2b_utf8_len`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

@[expose] public def r2bUtf8LenSpec : Spec [i64] [i64] := fun (cp, ()) m Q _ =>
  Q (BitVec.ofNat 64 (utf8LenNat cp.toNat), ()) m

public theorem r2bUtf8LenSpec_xfree : Spec.XFree r2bUtf8LenSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
