/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.Base

/-!
# Specification of `cec_art_read_pairs` (`Spec.ArtBridge.cec_art_read_pairs`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ArtBridge

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header

/-- Contract for reading `2 * w` working-AIG miter literals (`lhs[w] ++ rhs[w]`) from the
hints stream into `pairs` (`cec_art_read_pairs(cx, pairs, w)`). -/
@[expose] public def cecArtReadPairsSpec : Spec [i64, i64, i32] [.bool, i32] :=
  fun (cxPtr, pairsPtr, w, ()) m Q _ =>
    ∃ (s : CecCtxState) (pairs : List (BitVec 32)) (hintsBs : List UInt8) (R : Mem 64 → Prop),
      StreamReadable s.hints_ptr s.hints_pos s.hints_end hintsBs ∧
      pairs.length = 2 * w.toNat ∧
      (cecCtxMem cxPtr s ⋆ array (t := i32) pairsPtr pairs ⋆
        bytesMem s.hints_ptr hintsBs ⋆ R) m ∧
      ∀ (ok : Bool) (cnt : BitVec 32) (s' : CecCtxState) (pairs' : List (BitVec 32)) m',
        s' = { s with hints_pos := s'.hints_pos } →
        StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs →
        pairs'.length = pairs.length →
        (ok = true →
          1 ≤ w.toNat ∧ w.toNat ≤ cecMaxArtWidthNat ∧
          cnt = BitVec.ofNat 32 (2 * w.toNat) ∧
          ∀ j, j < 2 * w.toNat → ∃ l, pairs'[j]? = some l ∧ l.toNat / 2 < s.new_len.toNat) →
        (cecCtxMem cxPtr s' ⋆ array (t := i32) pairsPtr pairs' ⋆
          bytesMem s.hints_ptr hintsBs ⋆ R) m' →
        Q (ok, cnt, ()) m'

end LeanQbe.T.Examples.Cec.Spec.ArtBridge
