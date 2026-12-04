/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.Base

/-!
# Specification of `cec_art_read_aux_olits` (`Spec.ArtBridge.cec_art_read_aux_olits`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ArtBridge

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header

/-- Contract for assembling `2 * (w_lo + w_hi)` miter output literals
`[R_L[w_lo], map(Y_L[w_hi]), R_R[w_lo], map(Y_R[w_hi])]` into `olit`
(`cec_art_read_aux_olits(cx, pairs, olit, w_lo, w_hi, nv)`). -/
@[expose] public def cecArtReadAuxOlitsSpec :
    Spec [i64, i64, i64, i32, i32, i32] [.bool] :=
  fun (cxPtr, pairsPtr, olitPtr, wLo, wHi, _nv, ()) m Q _ =>
    ∃ (s : CecCtxState) (n2l pairs olit : List (BitVec 32)) (hintsBs : List UInt8)
      (R : Mem 64 → Prop),
      wLo.toNat + wHi.toNat ≤ cecMaxArtWidthNat ∧
      1 ≤ wHi.toNat ∧
      pairs.length = 2 * wHi.toNat ∧
      olit.length = 2 * (wLo.toNat + wHi.toNat) ∧
      n2l.length = s.new_cap.toNat ∧
      s.new_len.toNat ≤ s.new_cap.toNat ∧
      s.new_cap.toNat ≤ cecMaxNodesNat + 4 * cecMaxOutNat ∧
      (∀ j, j < 2 * wHi.toNat → ∃ l, pairs[j]? = some l ∧ l.toNat / 2 < s.new_len.toNat) ∧
      (∀ nd v, nd < s.new_cap.toNat → n2l[nd]? = some v → v ≠ cecNone32 →
        v.toNat < s.new_len.toNat) ∧
      StreamReadable s.hints_ptr s.hints_pos s.hints_end hintsBs ∧
      (cecCtxMem cxPtr s ⋆ array (t := i32) s.node_to_local n2l ⋆
        array (t := i32) pairsPtr pairs ⋆ array (t := i32) olitPtr olit ⋆
        bytesMem s.hints_ptr hintsBs ⋆ R) m ∧
      ∀ (ok : Bool) (s' : CecCtxState) (olit' : List (BitVec 32)) m',
        s' = { s with hints_pos := s'.hints_pos } →
        StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs →
        olit'.length = 2 * (wLo.toNat + wHi.toNat) →
        (ok = true →
          (∀ j, j < wHi.toNat →
            ∃ l ol, pairs[j]? = some l ∧ olit'[wLo.toNat + j]? = some ol ∧
              CutLitMapped (n2lFun n2l) (UInt32.ofBitVec l) (UInt32.ofBitVec ol)) ∧
          (∀ j, j < wHi.toNat →
            ∃ r ol, pairs[wHi.toNat + j]? = some r ∧
              olit'[2 * wLo.toNat + wHi.toNat + j]? = some ol ∧
              CutLitMapped (n2lFun n2l) (UInt32.ofBitVec r) (UInt32.ofBitVec ol))) →
        (cecCtxMem cxPtr s' ⋆ array (t := i32) s.node_to_local n2l ⋆
          array (t := i32) pairsPtr pairs ⋆ array (t := i32) olitPtr olit' ⋆
          bytesMem s.hints_ptr hintsBs ⋆ R) m' →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Cec.Spec.ArtBridge
