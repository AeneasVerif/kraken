/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.Base

/-!
# Specification of `kissat_walk_connect_occurrences`
(`Spec.Walk.kissat_walk_connect_occurrences`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Walk

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `7`-array specification of `kissat_walk_connect_occurrences(h, ncl)`:
populates `sat`, `upos`, `unsat`, and occurrence lists inside `scratch_buf[2200 ..)` while
preserving `scratch_buf[0 ..< 2200)` (`WalkScrPrefixPres`) and returning `r.toNat ≤ ncl.toNat`. -/
@[expose] def walkConnectOccsSpec : Spec [i64, i64] [i64] :=
  fun (hp, ncl, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      WalkHdrBounds h ∧
      ArrLensOk h walkConnectArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h walkConnectArrs vs ⋆ R) m ∧
      ∀ (ws' tmk' trc' scr' : List (BitVec 32)) (r : BitVec 64) (m' : Mem 64),
        ws'.length = vs.wsort.length →
        tmk'.length = vs.tarjan_mark.length →
        trc'.length = vs.tarjan_reach.length →
        scr'.length = vs.scratch_buf.length →
        WalkScrPrefixPres vs.scratch_buf scr' →
        r.toNat ≤ ncl.toNat →
        let vs' := (((vs.set .wsort ws').set .tarjan_mark tmk').set .tarjan_reach trc').set
          .scratch_buf scr'
        (Eq (h.At hp) ⋆ ArrSet h walkConnectArrs vs' ⋆ R) m' →
        Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Walk
