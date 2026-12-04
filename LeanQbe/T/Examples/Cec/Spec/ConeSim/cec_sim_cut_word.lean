/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSim.Base

/-!
# Specification of `cec_sim_cut_word` (`Spec.ConeSim.cec_sim_cut_word`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ConeSim

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec

/-- 64-bit truth-table pattern word for cut input `j < 12` in 64-pattern chunk `chunk`. -/
@[expose] public def cecSimCutWordSpec : Spec [i32, i32] [i64] :=
  fun (j, chunk, ()) m Q _ =>
    j.toNat < cecSimMaxCutNat ∧
    ∀ w : BitVec 64,
      (∀ b, b < 64 → w.getLsbD b = (((chunk.toNat * 64 + b) >>> j.toNat) % 2 == 1)) →
      Q (w, ()) m

end LeanQbe.T.Examples.Cec.Spec.ConeSim
