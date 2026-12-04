/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.Base

/-!
# Specification of `kissat_walk_flip_literal` (`Spec.Walk.kissat_walk_flip_literal`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Walk

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `4`-array specification of `kissat_walk_flip_literal(h, flip_lit, ncl, ulen)`:
flips `flip_lit` in `walk_vals`, updates `sat`/`upos`/`unsat` inside `scratch_buf[2200 ..)`,
preserves `scratch_buf[0 ..< 2200)` (`WalkScrPrefixPres`), and bounds `(r &&& 0xFFFFFFFF#64) ≤ ncl`.
-/
@[expose] def walkFlipLiteralSpec : Spec [i64, i32, i64, i64] [i64] :=
  fun (hp, _, ncl, _, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      WalkHdrBounds h ∧
      ArrLensOk h walkFlipArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h walkFlipArrs vs ⋆ R) m ∧
      ∀ (wvals' : List (BitVec 8)) (scr' : List (BitVec 32)) (r : BitVec 64) (m' : Mem 64),
        wvals'.length = vs.walk_vals.length →
        scr'.length = vs.scratch_buf.length →
        WalkScrPrefixPres vs.scratch_buf scr' →
        (r &&& 0xFFFFFFFF#64).toNat ≤ ncl.toNat →
        let vs' := (vs.set .walk_vals wvals').set .scratch_buf scr'
        (Eq (h.At hp) ⋆ ArrSet h walkFlipArrs vs' ⋆ R) m' →
        Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Walk
