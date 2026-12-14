/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Decide.Base

/-!
# Specification of `kissat_decide` (`Spec.Decide.kissat_decide`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Decide

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Tiers

/-- Small-footprint contract for `kissat_decide(h)`: owns `FullHdr`, `M6HdrExt`, and the `16`
arrays in `decideArrs`; wraps `kissat_decide_core` and initializes/increments decision-rate state in
`M6HdrExt` on `r = 1#64` while preserving W2a tier/watermark words (`M6ExtW2aPres`). -/
@[expose] def decideSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ ArrLensOk h decideArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ DecideFrameDecOk h vs.frame_dec ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h decideArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → DecidePost F0 F_cur h h' vs vs' r →
        (r = 0#64 → ext' = ext) →
        (r = 1#64 → Config.M6ExtInitOk ext' ∧
          (Config.M6ExtInitOk ext → M6ExtW2aPres ext ext')) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' decideArrs vs' ⋆ R) m' →
        Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Decide
