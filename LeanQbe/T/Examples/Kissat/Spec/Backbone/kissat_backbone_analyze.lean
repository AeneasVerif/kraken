/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backbone.Base

/-!
# Specification of `kissat_backbone_analyze` (`Spec.Backbone.kissat_backbone_analyze`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Backbone

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `4`-array binary 1UIP conflict analysis contract for
`kissat_backbone_analyze(h, c0, c1, saved)`: returns `0xFFFFFFFF#32` or a UIP literal whose
negation is entailed by `F_cur`, leaving `mark[0 ..< max_vars)` cleared and `h` untouched. -/
@[expose] def backboneAnalyzeSpec : Spec [i64, i32, i32, i64] [i32] :=
  fun (hp, c0, c1, saved, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      BbAnalyzePre F_cur h vs c0 c1 saved.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h bbAnalyzeArrs vs ⋆ R) m ∧
      ∀ (uip : BitVec 32) (mrk' : List (BitVec 8)) (m' : Mem 64),
        BbAnalyzePost F_cur h uip mrk' →
        (Eq (h.At hp) ⋆ ArrSet h bbAnalyzeArrs { vs with mark := mrk' } ⋆ R) m' →
        Q (uip, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Backbone
