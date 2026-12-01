/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.Base

/-!
# Specification of `r2b_utf8_decode_cp` (`Runtime.Spec.Strings.r2b_utf8_decode_cp`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

@[expose] public def r2bUtf8DecodeCpSpec : Spec [i64, i64, i64] [i64] :=
  fun (data, sz, idx, ()) m Q _ =>
  ∃ (bs : List UInt8) (R : Mem 64 → Prop),
    bs.length = sz.toNat ∧ (bytes data bs ⋆ R) m ∧
    Q (utf8DecodeCpAt bs idx.toNat, ()) m

public theorem r2bUtf8DecodeCpSpec_xfree : Spec.XFree r2bUtf8DecodeCpSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
