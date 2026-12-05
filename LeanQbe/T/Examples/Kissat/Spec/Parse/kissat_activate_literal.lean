/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Parse.Base

/-!
# Specification of `kissat_activate_literal` (`Spec.Parse.kissat_activate_literal`)

Small-footprint `ActivateMem` contract (`8` arrays, `0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Parse

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint contract for `kissat_activate_literal(h, v)`: activates variable `v` in
`flags`, updates VMTF queue links, VSIDS `score`, and `heap`/`pos` when `stable ≠ 0`,
while preserving `h.CfgEq`, `ArrLensOk`, and all unrelated header fields. -/
@[expose] def activateLiteralSpec : Spec [i64, i32] [] :=
  fun (hp, _v, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      ActivateBounds h ∧ ArrLensOk h activateArrs vs ∧ (ActivateMem hp h vs ⋆ R) m ∧
      ∀ (unass' ql' qf' qcs' qsi' qss' hl' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
        let h' := activateHdr h unass' ql' qf' qcs' qsi' qss' hl'
        ArrLensOk h' activateArrs vs' →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (ActivateMem hp h' vs' ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Parse
