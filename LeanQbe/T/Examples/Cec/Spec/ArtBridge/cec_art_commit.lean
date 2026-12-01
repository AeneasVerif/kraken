/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.Base

/-!
# Specification of `cec_art_commit` (`Spec.ArtBridge.cec_art_commit`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ArtBridge

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec

/-- Contract for committing verified cut-cone equivalences `sub[tgts[j]] := pairs[w + j]`
(`cec_art_commit(cx, pairs, tgts, w)`), preserving `SubstInv` and `SubstOk` even with duplicate
targets. -/
@[expose] public def cecArtCommitSpec : Spec [i64, i64, i64, i32] [] :=
  fun (cxPtr, pairsPtr, tgtsPtr, w, ()) m Q _ =>
    ∃ (s : CecCtxState) (sub pairs tgts : List (BitVec 32)) (orig ng : Aig)
      (R : Mem 64 → Prop),
      w.toNat ≤ cecMaxArtWidthNat ∧
      s.new_len.toNat = ng.A + 1 + ng.nodes.size ∧
      SubstInv s sub ∧
      SubstOk orig ng (sub.map UInt32.ofBitVec).toArray s.cur.toNat ∧
      CutTargetsOk s sub pairs tgts w.toNat ∧
      pairs.length = 2 * w.toNat ∧
      (∀ j, j < w.toNat → ∃ l r,
        pairs[j]? = some l ∧ pairs[w.toNat + j]? = some r ∧
        r.toNat / 2 < s.new_len.toNat ∧
        ∀ ρ : Nat → Bool, ng.evalLit ρ (UInt32.ofBitVec l) = ng.evalLit ρ (UInt32.ofBitVec r)) ∧
      (cecCtxMem cxPtr s ⋆ array (t := i32) s.subst sub ⋆
        array (t := i32) pairsPtr pairs ⋆ array (t := i32) tgtsPtr tgts ⋆ R) m ∧
      ∀ (sub' : List (BitVec 32)) m',
        SubstInv s sub' →
        SubstOk orig ng (sub'.map UInt32.ofBitVec).toArray s.cur.toNat →
        (cecCtxMem cxPtr s ⋆ array (t := i32) s.subst sub' ⋆
          array (t := i32) pairsPtr pairs ⋆ array (t := i32) tgtsPtr tgts ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Cec.Spec.ArtBridge
