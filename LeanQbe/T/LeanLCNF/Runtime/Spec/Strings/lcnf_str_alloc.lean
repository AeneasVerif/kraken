/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.Base

/-!
# Specification of `lcnf_str_alloc` (`Runtime.Spec.Strings.lcnf_str_alloc`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

@[expose] public def lcnfStrAllocSpec : Spec [i64, i64, i64] [i64] := fun (rt, sz, len, ()) m Q X =>
  if strMaxCap ≤ sz.toNat then
    X "lcnf_panic" [i64, i64] (rt, panicCapCode, ()) m
  else
    let reqBytes := strAllocBytes (sz.toNat + 1)
    ∃ (st : RtC0State) (R : Mem 64 → Prop),
      (st.hasFree reqBytes ∨ reqBytes ≤ st.rem) ∧
      (rtC0Inv rt st ⋆ R) m ∧
      ∀ p st' m',
        p ≠ 0#64 → p.toNat % 8 = 0 → st'.PreservesMeta st →
        st'.rem ≤ st.rem → st.rem - reqBytes ≤ st'.rem →
        (rtC0Inv rt st' ⋆ cell64 p strHeaderWord ⋆
          cell64 (p + 8#64) (sz + 1#64) ⋆ cell64 (p + 16#64) (sz + 1#64) ⋆
          cell64 (p + 24#64) len ⋆ region (p + 32#64) sz.toNat ⋆
          bytes (p + 32#64 + sz) [(0 : UInt8)] ⋆
          region (p + 32#64 + sz + 1#64) (reqBytes - (32 + sz.toNat + 1)) ⋆ R) m' →
        Q (p, ()) m'

end LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
