/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base

/-!
# Specification of `kissat_delete_binary` (`Spec.Watch.kissat_delete_binary`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Watch

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint (`3`-array) specification of `kissat_delete_binary(h, a, b)`: removes
`(a, b)` and `(b, a)` binary watches, updates `flags` / `num_binary` / `wusable`, and
preserves `WatchStackLayout` and `ModeWatchesInv`. -/
@[expose] def deleteBinarySpec : Spec [i64, i32, i32] [] :=
  fun (hp, a, b, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      WatchHdrBounds h ∧
      ArrLensOk h deleteBinaryArrs vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      a.toNat < 2 * h.max_vars.toNat ∧
      b.toNat < 2 * h.max_vars.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h deleteBinaryArrs vs ⋆ R) m ∧
      ∀ (flags' wvec' wstk' : List (BitVec 32)) (wu' nb' : BitVec 64) (m' : Mem 64),
        let h' := deleteBinaryHdr h wu' nb'
        let vs' := ((vs.set .flags flags').set .watch_vec wvec').set .watch_stk wstk'
        ArrLensOk h' deleteBinaryArrs vs' →
        WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
        (∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
          ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
            vs.watch_vec vs.watch_stk →
          ModeWatchesInv F_cur h'.cur_vars.toNat alen h'.wlen.toNat h'.dense_mode ar
            wvec' wstk') →
        (Eq (h'.At hp) ⋆ ArrSet h' deleteBinaryArrs vs' ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Watch
