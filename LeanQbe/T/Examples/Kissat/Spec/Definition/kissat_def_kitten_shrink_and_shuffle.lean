/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base

/-!
# Specification of `kissat_def_kitten_shrink_and_shuffle`
(`Spec.Definition.kissat_def_kitten_shrink_and_shuffle`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Definition

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Minimal-footprint contract for `kissat_def_kitten_shrink_and_shuffle(h, tick_lim)`:
compacts core clauses in the fidelity K6 slab, randomly shuffles variable queue order and watch
lists using `kissat_def_pick_random`, re-solves, and writes gate/core masks into
`scratch_buf[m8PosMask .. 4132)` while preserving `[0 .. m8PosMask)` and `[4132 .. fkhGenLo)`. -/
@[expose] def defKittenShrinkAndShuffleSpec : Spec [i64, i32] [.bool] :=
  fun (hp, _tick_lim, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      FidK6BufOk scr ∧
      0 < (scr[fkhNv]?.getD 0#32).toNat ∧
      (scr[fkhNv]?.getD 0#32).toNat ≤ mv ∧
      (scr[fkhOrigNc]?.getD 0#32).toNat ≤ 2 * mv ∧
      (scr[fkhOrigNc]?.getD 0#32).toNat ≤ (scr[fkhNc]?.getD 0#32).toNat ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (ok : Bool) (fuel' : BitVec 64) (scr' : List (BitVec 32)) (m' : Mem 64),
        let h' : FullHdr := h.set_fuel fuel'
        scr'.length = scr.length →
        fuel'.toNat ≤ h.fuel.toNat →
        (∀ i < m8PosMask, scr'[i]? = scr[i]?) →
        (∀ i, 4132 ≤ i → i < fkhGenLo → scr'[i]? = scr[i]?) →
        (DefK6Inv scr → ok = true →
          DefK6CoreUnsat scr' ∧ DefK6MaskCoversCore scr' ∧ DefK6OrigSubset scr scr') →
        (Eq (h'.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Definition