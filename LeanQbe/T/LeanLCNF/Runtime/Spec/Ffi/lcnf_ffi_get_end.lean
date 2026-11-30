/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.Base

/-!
# Specification of `lcnf_ffi_get_end` (`Runtime.Spec.Ffi.lcnf_ffi_get_end`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

/-- `lcnf_ffi_get_end(rt) -> s_end`: reads the current arena high-water mark `r->s.end`. -/
@[expose] public def ffiGetEndSpec : Spec [i64] [i64] := fun (rt, ()) m Q _ =>
  ∃ (st : RtC0State) (R : Mem 64 → Prop),
    (rtC0Inv rt st ⋆ R) m ∧ Q (st.hdr.s_end, ()) m

public theorem ffiGetEndSpec_xfree : Spec.XFree ffiGetEndSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
