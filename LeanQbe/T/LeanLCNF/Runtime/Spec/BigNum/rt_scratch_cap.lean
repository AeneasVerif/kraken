/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base

/-!
# Specification of `rt_scratch_cap` (`Runtime.Spec.BigNum.rt_scratch_cap`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

@[expose] def rtScratchCapSpec : Spec [i64] [i64] := fun (rt, ()) m Q _ =>
  ∃ (cap : BitVec 64) (R : Mem 64 → Prop),
    (cell64 (rt + 33680#64) cap ⋆ R) m ∧ Q (cap, ()) m

theorem rtScratchCapSpec_xfree : Spec.XFree rtScratchCapSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

end
