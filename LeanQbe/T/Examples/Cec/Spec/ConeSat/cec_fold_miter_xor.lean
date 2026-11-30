/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSat.Base

/-!
# Specification of `cec_fold_miter_xor` (`Spec.ConeSat.cec_fold_miter_xor`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ConeSat

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Bitblast.Ref

/-- Deterministic miter XOR-OR folding over all `n_out` substituted output pairs. -/
@[expose] public def cecFoldMiterXorSpec : Spec [i64] [i32] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : CecCtxState) (newW outW : List (BitVec 64)) (sub ht : List (BitVec 32))
      (ng : Aig) (outs : List (UInt32 × UInt32)) (R : Mem 64 → Prop),
      NewAigInv s newW ng ∧
      HtInv s newW ht ∧
      SubstInv s sub ∧
      OutPairsInv s outW outs ∧
      s.cur = s.orig_len ∧
      (cecCtxMem cxPtr s ⋆ array64 s.new_aig newW ⋆ array (t := i32) s.ht ht ⋆
        array (t := i32) s.subst sub ⋆ array64 s.out_pairs outW ⋆ R) m ∧
      ∀ (acc : BitVec 32) (s' : CecCtxState) (newW' : List (BitVec 64))
        (ht' : List (BitVec 32)) (ng' : Aig) m',
        NewAigInv s' newW' ng' →
        HtInv s' newW' ht' →
        NgExtends ng ng' →
        s' = { s with new_len := s'.new_len } →
        (cecCtxMem cxPtr s' ⋆ array64 s.new_aig newW' ⋆ array (t := i32) s.ht ht' ⋆
          array (t := i32) s.subst sub ⋆ array64 s.out_pairs outW ⋆ R) m' →
        (acc ≠ cecNone32 →
          (acc >>> 1).toNat < s'.new_len.toNat ∧
          let modelRes := foldMiterXor ng (sub.map UInt32.ofBitVec).toArray 0 outs
          ng'.A = modelRes.1.A ∧ acc = modelRes.2.toBitVec ∧
          (∀ ρ, ng'.evalLit ρ (UInt32.ofBitVec acc) =
            outs.any (fun p => xor
              (ng.evalLit ρ (substLit (sub.map UInt32.ofBitVec).toArray p.1))
              (ng.evalLit ρ (substLit (sub.map UInt32.ofBitVec).toArray p.2))))) →
        Q (acc, ()) m'

end LeanQbe.T.Examples.Cec.Spec.ConeSat
