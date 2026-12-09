/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base

/-!
# Specification of `kissat_def_kitten_assign`
(`Spec.Definition.kissat_def_kitten_assign`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Definition

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Minimal-footprint contract for `kissat_def_kitten_assign`. -/
@[expose] def defKittenAssignSpec : Spec [i64, i32, i32] [] :=
  fun (hp, lit, rsn_cid, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      FidK6BufOk scr ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        FidK6BufOk scr' →
        DefK6AssignFrame scr scr' →
        (scr[fkhNunits]?.getD 0#32).toNat ≤ (scr'[fkhNunits]?.getD 0#32).toNat →
        (DefK6AssignPre scr lit rsn_cid →
          DefK6Inv scr' ∧
          ∀ l < 2 * (scr[fkhNv]?.getD 0#32).toNat,
            scr[4224 + 9 * (scr[fkhMaxV]?.getD 0#32).toNat + l]?.getD 0#32 ≠ 0#32 →
            scr'[4224 + 9 * (scr[fkhMaxV]?.getD 0#32).toNat + l]? =
              scr[4224 + 9 * (scr[fkhMaxV]?.getD 0#32).toNat + l]?) →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Definition
