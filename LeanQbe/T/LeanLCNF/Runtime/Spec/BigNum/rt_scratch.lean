/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base

/-!
# Specification of `rt_scratch` (`Runtime.Spec.BigNum.rt_scratch`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

@[expose] def rtScratchSpec : Spec [i64] [i64] := fun (rt, ()) m Q _ =>
  ∃ (scr : BitVec 64) (R : Mem 64 → Prop),
    (cell64 (rt + 33672#64) scr ⋆ R) m ∧ Q (scr, ()) m

theorem rtScratchSpec_xfree : Spec.XFree rtScratchSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

end
