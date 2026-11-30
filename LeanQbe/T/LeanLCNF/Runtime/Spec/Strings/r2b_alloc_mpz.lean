/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.Base

/-!
# Specification of `r2b_alloc_mpz` (`Runtime.Spec.Strings.r2b_alloc_mpz`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

@[expose] public def r2bAllocMpzSpec : Spec [i64, i64, i64] [i64] := fun (rt, cap, sz, ()) m Q X =>
  if sz.toNat ≤ cap.toNat ∧ cap.toNat ≤ 33554429 then
    let bytes := mpzAllocBytes cap.toNat
    ∃ (st : RtC0State) (R : Mem 64 → Prop),
      (st.hasFree bytes ∨ bytes ≤ st.rem) ∧
      (rtC0Inv rt st ⋆ R) m ∧
      ∀ p st' m',
        p ≠ 0#64 → p.toNat % 8 = 0 → st'.PreservesMeta st →
        st'.rem ≤ st.rem → st.rem - bytes ≤ st'.rem →
        (rtC0Inv rt st' ⋆ cell64 p mpzHeaderWord ⋆
          cell64 (p + 8#64) (cap ||| (sz <<< 32)) ⋆
          region (p + 16#64) (8 * cap.toNat) ⋆ R) m' →
        Q (p, ()) m'
  else
    X "lcnf_panic" [i64, i64] (rt, panicCapCode, ()) m

end LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
