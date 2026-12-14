/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backbone.Base

/-!
# Specification of `kissat_binary_clauses_backbone` (`Spec.Backbone.kissat_binary_clauses_backbone`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Backbone

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `24`-array + `M6HdrExt` contract for
`kissat_binary_clauses_backbone(h, tick_lim)`: preserves sparse soundness (`CoreWitnessInv` at
level `0` and `dense_mode = 0`), restores `probing`, never increases `fuel`, and certifies
`F0.Unsat` whenever returning `20#64`. -/
@[expose] def binaryClausesBackboneSpec : Spec [i64, i64] [i64] :=
  fun (hp, _tick_lim, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (ext : List (BitVec 64)) (vs : ArrVals)
      (R : Mem 64 → Prop),
      BbTopOk hp h F0 ext vs ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h bbTopArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (m' : Mem 64),
        BbTopPost hp h h' F0 ext ext' vs vs' r →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' bbTopArrs vs' ⋆ R) m' →
        Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Backbone
