/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.Base

/-!
# Specification of `r2b_utf8_write` (`Runtime.Spec.Strings.r2b_utf8_write`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

@[expose] public def r2bUtf8WriteSpec : Spec [i64, i64] [i64] := fun (dst, cp, ()) m Q _ =>
  let bs := utf8EncodeBytes cp.toNat
  ∃ (remCap : Nat) (R : Mem 64 → Prop),
    bs.length ≤ remCap ∧ remCap ≤ 2 ^ 64 ∧
    (region dst remCap ⋆ R) m ∧
    ∀ m', (bytes dst bs ⋆ region (dst + BitVec.ofNat 64 bs.length) (remCap - bs.length) ⋆ R) m' →
      Q (BitVec.ofNat 64 bs.length, ()) m'

public theorem r2bUtf8WriteSpec_xfree : Spec.XFree r2bUtf8WriteSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
