/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.Base

/-!
# Specification of `r2b_str_alloc_cap` (`Runtime.Spec.Strings.r2b_str_alloc_cap`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

@[expose] public def r2bStrAllocCapSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, cap, sz, len, ()) m Q X =>
    if sz.toNat < strMaxCap ∧ sz.toNat < cap.toNat ∧ cap.toNat ≤ strMaxCap then
      let reqBytes := strAllocBytes cap.toNat
      ∃ (st : RtC0State) (R : Mem 64 → Prop),
        (st.hasFree reqBytes ∨ reqBytes ≤ st.rem) ∧
        (rtC0Inv rt st ⋆ R) m ∧
        ∀ p st' m',
          p ≠ 0#64 → p.toNat % 8 = 0 → st'.PreservesMeta st →
          st'.rem ≤ st.rem → st.rem - reqBytes ≤ st'.rem →
          (rtC0Inv rt st' ⋆ cell64 p strHeaderWord ⋆
            cell64 (p + 8#64) (sz + 1#64) ⋆ cell64 (p + 16#64) cap ⋆
            cell64 (p + 24#64) len ⋆ region (p + 32#64) sz.toNat ⋆
            bytes (p + 32#64 + sz) [(0 : UInt8)] ⋆
            region (p + 32#64 + sz + 1#64) (reqBytes - (32 + sz.toNat + 1)) ⋆ R) m' →
          Q (p, ()) m'
    else
      X "lcnf_panic" [i64, i64] (rt, panicCapCode, ()) m

end LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
