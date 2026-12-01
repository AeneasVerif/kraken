/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backbone.Base

/-!
# Specification of `kissat_backbone_round` (`Spec.Backbone.kissat_backbone_round`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Backbone

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `10`-array backbone probing round contract for
`kissat_backbone_round(h, cand_n, stop_early)`: probes candidates, collects entailed unary
backbone literals into `work_stk2`, unwinds to entry level `0`, and compacts remaining
candidates in `work_stk1[0 ..< keep')`. -/
@[expose] def backboneRoundSpec : Spec [i64, i64, .bool] [i64] :=
  fun (hp, cand_n, _stop_early, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      BbRoundPre F_cur h vs cand_n.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h bbRoundArrs vs ⋆ R) m ∧
      ∀ (keep' : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        BbRoundPost F_cur h h' vs vs' keep'.toNat →
        (Eq (h'.At hp) ⋆ ArrSet h' bbRoundArrs vs' ⋆ R) m' →
        Q (keep', ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Backbone
