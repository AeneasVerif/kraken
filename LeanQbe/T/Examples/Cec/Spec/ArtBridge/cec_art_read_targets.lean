/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.Base

/-!
# Specification of `cec_art_read_targets` (`Spec.ArtBridge.cec_art_read_targets`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ArtBridge

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header

/-- Contract for reading and validating `w` original target nodes `tgts[j]` against `subst` and
`pairs[j]` (`cec_art_read_targets(cx, pairs, tgts, w)`). -/
@[expose] public def cecArtReadTargetsSpec : Spec [i64, i64, i64, i32] [.bool] :=
  fun (cxPtr, pairsPtr, tgtsPtr, w, ()) m Q _ =>
    ∃ (s : CecCtxState) (sub pairs tgts : List (BitVec 32)) (hintsBs : List UInt8)
      (R : Mem 64 → Prop),
      w.toNat ≤ cecMaxArtWidthNat ∧
      SubstInv s sub ∧
      StreamReadable s.hints_ptr s.hints_pos s.hints_end hintsBs ∧
      pairs.length = 2 * w.toNat ∧
      tgts.length = w.toNat ∧
      (cecCtxMem cxPtr s ⋆ array (t := i32) s.subst sub ⋆
        array (t := i32) pairsPtr pairs ⋆ array (t := i32) tgtsPtr tgts ⋆
        bytesMem s.hints_ptr hintsBs ⋆ R) m ∧
      ∀ (ok : Bool) (s' : CecCtxState) (tgts' : List (BitVec 32)) m',
        s' = { s with hints_pos := s'.hints_pos } →
        StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs →
        tgts'.length = w.toNat →
        (ok = true → CutTargetsOk s sub pairs tgts' w.toNat) →
        (cecCtxMem cxPtr s' ⋆ array (t := i32) s.subst sub ⋆
          array (t := i32) pairsPtr pairs ⋆ array (t := i32) tgtsPtr tgts' ⋆
          bytesMem s.hints_ptr hintsBs ⋆ R) m' →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Cec.Spec.ArtBridge
