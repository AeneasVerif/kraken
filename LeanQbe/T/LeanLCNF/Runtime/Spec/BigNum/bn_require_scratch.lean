/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base

/-!
# Specification of `bn_require_scratch` (`Runtime.Spec.BigNum.bn_require_scratch`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

@[expose] def bnRequireScratchSpec : Spec [i64, i64] [i64] := fun (rt, need, ()) m Q _ =>
  ∃ (scr cap : BitVec 64) (R : Mem 64 → Prop),
    scr ≠ 0#64 ∧ need.toNat ≤ cap.toNat ∧
    (cell64 (rt + 33672#64) scr ⋆ cell64 (rt + 33680#64) cap ⋆ R) m ∧
    Q (scr, ()) m

theorem bnRequireScratchSpec_xfree : Spec.XFree bnRequireScratchSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

end
