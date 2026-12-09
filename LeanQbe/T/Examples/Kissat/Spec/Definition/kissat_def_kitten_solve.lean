/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base

/-!
# Specification of `kissat_def_kitten_solve`
(`Spec.Definition.kissat_def_kitten_solve`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Definition

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Minimal-footprint contract for `kissat_def_kitten_solve`. -/
@[expose] def defKittenSolveSpec : Spec [i64, i32] [i64] :=
  fun (hp, _tick_lim, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      FidK6BufOk scr ∧
      (scr[fkhOrigNc]?.getD 0#32).toNat ≤ (scr[fkhNc]?.getD 0#32).toNat ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (r : BitVec 64) (scr' : List (BitVec 32)) (fuel' : BitVec 64) (m' : Mem 64),
        let h' : FullHdr := h.set_fuel fuel'
        FidK6BufOk scr' → scr'.length = scr.length →
        (∀ i < fidK6Base, scr'[i]? = scr[i]?) →
        scr'[fkhOrigNc]? = scr[fkhOrigNc]? → scr'[fkhMaxV]? = scr[fkhMaxV]? →
        (scr[fkhOrigNc]?.getD 0#32).toNat ≤ (scr'[fkhNc]?.getD 0#32).toNat →
        (∀ cid < (scr[fkhOrigNc]?.getD 0#32).toNat,
          scr'[4224 + 37 * mv + cid]? = scr[4224 + 37 * mv + cid]?) →
        scr'[fkhNv]? = scr[fkhNv]? →
        fuel'.toNat ≤ h.fuel.toNat →
        (DefK6Inv scr →
          DefK6Inv scr' ∧ DefK6OrigPres scr scr' ∧
          (r = 20#64 → scr'[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)) →
        (Eq (h'.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Definition
