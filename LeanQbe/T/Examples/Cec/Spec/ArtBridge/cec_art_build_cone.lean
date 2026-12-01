/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.Base

/-!
# Specification of `cec_art_build_cone` (`Spec.ArtBridge.cec_art_build_cone`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ArtBridge

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Spec

/-- Contract for building the local cut-cone `aig` gate array over `cone_buf[0 .. n_cone - 1]`
(`cec_art_build_cone(cx, aig_ptr, n_cone, nv)`), restoring `LocalClearInv` on any failure. -/
@[expose] public def cecArtBuildConeSpec : Spec [i64, i64, i32, i32] [.bool, i32] :=
  fun (cxPtr, aigPtr, nCone, nv, ()) m Q _ =>
    ∃ (s : CecCtxState) (newW aig : List (BitVec 64)) (n2l l2n cone : List (BitVec 32))
      (ng : Aig) (nCut : Nat) (R : Mem 64 → Prop),
      NewAigInv s newW ng ∧
      ConeBufValid s.n_pi.toNat s.new_len.toNat nCone.toNat cone ∧
      CutMapInv s.new_len.toNat s.new_cap.toNat nCut nv.toNat n2l l2n ∧
      aig.length = nv.toNat + nCone.toNat ∧
      (cecCtxMem cxPtr s ⋆ array64 s.new_aig newW ⋆
        array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
        array (t := i32) s.cone_buf cone ⋆ array64 aigPtr aig ⋆ R) m ∧
      ∀ (ok : Bool) (nv' : BitVec 32) (n2l' l2n' : List (BitVec 32))
        (aig' : List (BitVec 64)) m',
        l2n'.length = s.new_cap.toNat →
        aig'.length = aig.length →
        (ok = true → CutConeInv s ng nCut nCone.toNat nv'.toNat n2l' l2n' aig') →
        (ok = false → LocalClearInv s.new_cap.toNat n2l') →
        (cecCtxMem cxPtr s ⋆ array64 s.new_aig newW ⋆
          array (t := i32) s.node_to_local n2l' ⋆ array (t := i32) s.local_to_node l2n' ⋆
          array (t := i32) s.cone_buf cone ⋆ array64 aigPtr aig' ⋆ R) m' →
        Q (ok, nv', ()) m'

end LeanQbe.T.Examples.Cec.Spec.ArtBridge
