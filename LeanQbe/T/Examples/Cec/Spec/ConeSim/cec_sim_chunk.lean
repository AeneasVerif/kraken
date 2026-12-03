/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSim.Base

/-!
# Specification of `cec_sim_chunk` (`Spec.ConeSim.cec_sim_chunk`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ConeSim

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec

/-- Evaluate one 64-pattern simulation chunk in `cx->dimacs_buf` over `(n_cut, n_cone)`. -/
@[expose] public def cecSimChunkSpec : Spec [i64, i32, i32, i32, i32, i32] [.bool] :=
  fun (cxPtr, lhs, rhs, nCut, nCone, chunk, ()) m Q _ =>
    ∃ (s : CecCtxState) (newW : List (BitVec 64)) (n2l l2n cone : List (BitVec 32))
      (dimBs : List UInt8) (ng : Aig) (R : Mem 64 → Prop),
      nCut.toNat ≤ cecSimMaxCutNat ∧
      1 + nCut.toNat + nCone.toNat ≤ s.new_len.toNat ∧
      8 * (1 + nCut.toNat + nCone.toNat) ≤ dimBs.length ∧
      dimBs.length ≤ 2 ^ 64 ∧
      s.dimacs_buf.toNat + dimBs.length < 2 ^ 64 ∧
      (lhs >>> 1).toNat < s.new_len.toNat ∧
      (rhs >>> 1).toNat < s.new_len.toNat ∧
      NewAigInv s newW ng ∧
      SimCutConeInv s ng nCut.toNat nCone.toNat (1 + nCut.toNat + nCone.toNat) n2l l2n cone ∧
      (∃ vl, n2l[(lhs >>> 1).toNat]? = some vl ∧ vl ≠ cecNone32) ∧
      (∃ vr, n2l[(rhs >>> 1).toNat]? = some vr ∧ vr ≠ cecNone32) ∧
      (cecCtxMem cxPtr s ⋆ array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2l ⋆
        array (t := i32) s.cone_buf cone ⋆ bytesMem s.dimacs_buf dimBs ⋆ R) m ∧
      ∀ (ok : Bool) (dimBs' : List UInt8) m',
        dimBs'.length = dimBs.length →
        (cecCtxMem cxPtr s ⋆ array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2l ⋆
          array (t := i32) s.cone_buf cone ⋆ bytesMem s.dimacs_buf dimBs' ⋆ R) m' →
        (ok = true → ∀ b, b < 64 →
          evalSimLit ng n2l l2n nCut.toNat (chunk.toNat * 64 + b) (UInt32.ofBitVec lhs) =
            evalSimLit ng n2l l2n nCut.toNat (chunk.toNat * 64 + b) (UInt32.ofBitVec rhs)) →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Cec.Spec.ConeSim
