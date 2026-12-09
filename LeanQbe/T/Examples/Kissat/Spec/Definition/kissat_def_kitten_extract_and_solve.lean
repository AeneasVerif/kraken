/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base

/-!
# Specification of `kissat_def_kitten_extract_and_solve`
(`Spec.Definition.kissat_def_kitten_extract_and_solve`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Definition

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates

/-- Canonical witness-free `6`-array contract for
`kissat_def_kitten_extract_and_solve(h, v, np, nn, mode, tick_lim)`: returns `0#64` (no core),
`1#64` (solved core in K6, leaving `FidK6BufOk` ready for `shrink_and_shuffle`), or `2#64`
(trivial unit contradiction). -/
@[expose] def defKittenExtractAndSolveSpec : Spec [i64, i32, i32, i32, i32, i32] [i64] :=
  fun (hp, v, np, nn, _mode, _tick_lim, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      DefHdrBounds h ∧ DefArrLensOk h defExtractArrs vs ∧
      TmkZeroArr vs.tarjan_mark h.cur_vars.toNat ∧ m8MinCap ≤ h.scratch_cap.toNat ∧
      v.toNat < h.cur_vars.toNat ∧ np.toNat ≤ m8NegOff ∧ nn.toNat ≤ m8NegOff ∧
      (∀ i < np.toNat,
        GateEntryOk vs.arena h.cur_vars.toNat (vs.scratch_buf[i]?.getD 0#32)) ∧
      (∀ j < nn.toNat,
        GateEntryOk vs.arena h.cur_vars.toNat (vs.scratch_buf[m8NegOff + j]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ ArrSet h defExtractArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (fuel' : BitVec 64)
        (tmp' wsort' tmk' scr' : List (BitVec 32)) (m' : Mem 64),
        let h' := h.set_fuel fuel'
        let vs' :=
          { vs with tmp_lits := tmp', wsort := wsort', tarjan_mark := tmk', scratch_buf := scr' }
        DefArrLensOk h' defExtractArrs vs' →
        TmkZeroArr tmk' h.cur_vars.toNat →
        fuel'.toNat ≤ h.fuel.toNat →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) →
        (r = 1#64 →
          let mv := (scr'[fkhMaxV]?.getD 0#32).toNat
          FidK6BufOk scr' ∧
          0 < (scr'[fkhNv]?.getD 0#32).toNat ∧
          (scr'[fkhNv]?.getD 0#32).toNat ≤ mv ∧
          (scr'[fkhOrigNc]?.getD 0#32).toNat ≤ 2 * mv ∧
          (scr'[fkhOrigNc]?.getD 0#32).toNat ≤ (scr'[fkhNc]?.getD 0#32).toNat ∧
          DefK6Inv scr' ∧ DefK6CoreUnsat scr' ∧ DefK6MaskCoversCore scr' ∧
          ∃ exp : Nat → Nat,
            DefK6OrigMapped vs.arena vs.scratch_buf v.toNat np.toNat nn.toNat exp scr') →
        (r = 2#64 → DefK6TrivOk vs.arena vs.scratch_buf scr' v.toNat np.toNat nn.toNat) →
        (∀ i < m8PosMask, scr'[i]? = vs.scratch_buf[i]?) →
        (∀ i, 4132 ≤ i → i < fidK6Base → scr'[i]? = vs.scratch_buf[i]?) →
        (Eq (h'.At hp) ⋆ ArrSet h' defExtractArrs vs' ⋆ R) m' →
        Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Definition