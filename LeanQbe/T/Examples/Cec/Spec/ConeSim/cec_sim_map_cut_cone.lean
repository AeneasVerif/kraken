/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSim.Base

/-!
# Specification of `cec_sim_map_cut_cone` (`Spec.ConeSim.cec_sim_map_cut_cone`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ConeSim

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.ConeSat

/-- Map `0 ↦ 0`, `n_cut` cut nodes `1..n_cut`, and validate + map topological cone gates
`1+n_cut..nv-1`, restoring `LocalClearInv` on any failure. -/
@[expose] public def cecSimMapCutConeSpec : Spec [i64, i32, i32] [.bool, i32] :=
  fun (cxPtr, nCut, nCone, ()) m Q _ =>
    ∃ (s : CecCtxState) (newW : List (BitVec 64)) (n2l l2n cone : List (BitVec 32))
      (hintsBs : List UInt8) (ng : Aig) (R : Mem 64 → Prop),
      1 ≤ s.new_len.toNat ∧
      s.new_len.toNat ≤ s.new_cap.toNat ∧
      1 + nCut.toNat + nCone.toNat ≤ s.new_len.toNat ∧
      NewAigInv s newW ng ∧
      LocalClearInv s.new_cap.toNat n2l ∧
      l2n.length = s.new_cap.toNat ∧
      cone.length = s.new_cap.toNat ∧
      StreamReadable s.hints_ptr s.hints_pos s.hints_end hintsBs ∧
      (cecCtxMem cxPtr s ⋆ array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2l ⋆
        array (t := i32) s.local_to_node l2n ⋆ array (t := i32) s.cone_buf cone ⋆
        bytesMem s.hints_ptr hintsBs ⋆ R) m ∧
      ∀ (ok : Bool) (nv : BitVec 32) (s' : CecCtxState)
        (n2l' l2n' cone' : List (BitVec 32)) m',
        s' = { s with hints_pos := s'.hints_pos } →
        StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs →
        l2n'.length = s.new_cap.toNat →
        cone'.length = s.new_cap.toNat →
        (ok = true →
          SimCutConeInv s ng nCut.toNat nCone.toNat nv.toNat n2l' l2n' cone') →
        (ok = false → LocalClearInv s.new_cap.toNat n2l') →
        (cecCtxMem cxPtr s' ⋆ array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2l' ⋆
          array (t := i32) s.local_to_node l2n' ⋆ array (t := i32) s.cone_buf cone' ⋆
          bytesMem s.hints_ptr hintsBs ⋆ R) m' →
        Q (ok, nv, ()) m'

end LeanQbe.T.Examples.Cec.Spec.ConeSim
