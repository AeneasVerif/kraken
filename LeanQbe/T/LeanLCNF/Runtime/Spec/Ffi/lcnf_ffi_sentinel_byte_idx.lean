/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.Base

/-!
# Specification of `lcnf_ffi_sentinel_byte_idx` (`Runtime.Spec.Ffi.lcnf_ffi_sentinel_byte_idx`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

/-- `lcnf_ffi_sentinel_byte_idx(w) -> k`: pure word scan returning `sentinelByteIdx w`. -/
@[expose] public def ffiSentinelByteIdxSpec : Spec [i64] [i64] := fun (w, ()) m Q _ =>
  Q (BitVec.ofNat 64 (sentinelByteIdx w), ()) m

public theorem ffiSentinelByteIdxSpec_xfree : Spec.XFree ffiSentinelByteIdxSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
