/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.Base

/-!
# Specification of `cec_art_map_cut` (`Spec.ArtBridge.cec_art_map_cut`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ArtBridge

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header

/-- Contract for mapping node `0 ↦ 0` and `n_cut` distinct cut nodes `cut[k] ↦ k + 1`
(`cec_art_map_cut(cx, n_cut)`), restoring `LocalClearInv` on any failure. -/
@[expose] public def cecArtMapCutSpec : Spec [i64, i32] [.bool, i32] :=
  fun (cxPtr, nCut, ()) m Q _ =>
    ∃ (s : CecCtxState) (n2l l2n : List (BitVec 32)) (hintsBs : List UInt8) (R : Mem 64 → Prop),
      1 ≤ s.new_len.toNat ∧ s.new_len.toNat ≤ s.new_cap.toNat ∧
      LocalClearInv s.new_cap.toNat n2l ∧
      l2n.length = s.new_cap.toNat ∧
      StreamReadable s.hints_ptr s.hints_pos s.hints_end hintsBs ∧
      (cecCtxMem cxPtr s ⋆ array (t := i32) s.node_to_local n2l ⋆
        array (t := i32) s.local_to_node l2n ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m ∧
      ∀ (ok : Bool) (nv : BitVec 32) (s' : CecCtxState) (n2l' l2n' : List (BitVec 32)) m',
        s' = { s with hints_pos := s'.hints_pos } →
        StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs →
        l2n'.length = s.new_cap.toNat →
        (ok = true → CutMapInv s.new_len.toNat s.new_cap.toNat nCut.toNat nv.toNat n2l' l2n') →
        (ok = false → LocalClearInv s.new_cap.toNat n2l') →
        (cecCtxMem cxPtr s' ⋆ array (t := i32) s.node_to_local n2l' ⋆
          array (t := i32) s.local_to_node l2n' ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m' →
        Q (ok, nv, ()) m'

end LeanQbe.T.Examples.Cec.Spec.ArtBridge
