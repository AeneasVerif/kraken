/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.Base

/-!
# Specification of `kissat_factor_update_literal`
(`Spec.Factor.kissat_factor_update_literal`)

Small-footprint `4`-array contract for `kissat_factor_update_literal(h, fheap, fpos, deg,
cur_nl, hsz_tl)` (`0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Factor

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `4`-array (`factorUpdLitArrs`: `watch_vec`, `repr`, `tarjan_mark`,
`tarjan_reach`) contract for `kissat_factor_update_literal(h, fheap, fpos, deg, cur_nl,
hsz_tl)`: recomputes literal `tl`'s degree from `watch_vec`, updates `deg[tl]`, inserts or
re-heaps `tl` in `(fheap, fpos)`, and preserves header, `watch_vec`, and literal bounds over
the new heap prefix `[0 ..< hsz')`. -/
@[expose] def factorUpdateLiteralSpec : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (hp, fp_hp, fp_ps, fp_deg, cur_nl, hsz_tl, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      let hsz := (hsz_tl >>> 32#64).setWidth 32
      let tl := hsz_tl.setWidth 32
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      ArrLensOk h factorUpdLitArrs vs ∧
      fp_hp = h.tarjan_mark ∧ fp_ps = h.tarjan_reach ∧ fp_deg = h.repr ∧
      cur_nl.toNat = 2 * h.cur_vars.toNat ∧
      tl.toNat < 2 * h.cur_vars.toNat ∧
      hsz.toNat ≤ 2 * h.cur_vars.toNat ∧
      (∀ i < hsz.toNat, (vs.tarjan_mark[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h factorUpdLitArrs vs ⋆ R) m ∧
      ∀ (hsz' : BitVec 32) (rp' tm' tr' : List (BitVec 32)) (m' : Mem 64),
        let vs' := ((vs.set .repr rp').set .tarjan_mark tm').set .tarjan_reach tr'
        ArrLensOk h factorUpdLitArrs vs' →
        hsz'.toNat ≤ 2 * h.cur_vars.toNat →
        (∀ i < hsz'.toNat, (tm'[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) →
        (Eq (h.At hp) ⋆ ArrSet h factorUpdLitArrs vs' ⋆ R) m' →
        Q (hsz', ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Factor
