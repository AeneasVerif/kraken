/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.Base

/-!
# Specification of `cec_art_map_olit` (`Spec.ArtBridge.cec_art_map_olit`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ArtBridge

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec

/-- Contract for translating `pairs[0 .. 2*w - 1]` into local cut-cone output literals
`olit[0 .. 2*w - 1]` via `node_to_local` (`cec_art_map_olit(cx, pairs, olit, w)`). -/
@[expose] public def cecArtMapOlitSpec : Spec [i64, i64, i64, i32] [.bool] :=
  fun (cxPtr, pairsPtr, olitPtr, w, ()) m Q _ =>
    ∃ (s : CecCtxState) (n2l pairs olit : List (BitVec 32)) (R : Mem 64 → Prop),
      w.toNat ≤ cecMaxArtWidthNat ∧
      pairs.length = 2 * w.toNat ∧
      olit.length = 2 * w.toNat ∧
      n2l.length = s.new_cap.toNat ∧
      s.new_len.toNat ≤ s.new_cap.toNat ∧
      s.new_cap.toNat ≤ cecMaxNodesNat + 4 * cecMaxOutNat ∧
      (∀ j, j < 2 * w.toNat → ∃ l, pairs[j]? = some l ∧ l.toNat / 2 < s.new_len.toNat) ∧
      (∀ nd v, nd < s.new_cap.toNat → n2l[nd]? = some v → v ≠ cecNone32 →
        v.toNat < s.new_len.toNat) ∧
      (cecCtxMem cxPtr s ⋆ array (t := i32) s.node_to_local n2l ⋆
        array (t := i32) pairsPtr pairs ⋆ array (t := i32) olitPtr olit ⋆ R) m ∧
      ∀ (ok : Bool) (olit' : List (BitVec 32)) m',
        olit'.length = 2 * w.toNat →
        (ok = true → CutOlitMapped n2l pairs olit' (2 * w.toNat)) →
        (cecCtxMem cxPtr s ⋆ array (t := i32) s.node_to_local n2l ⋆
          array (t := i32) pairsPtr pairs ⋆ array (t := i32) olitPtr olit' ⋆ R) m' →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Cec.Spec.ArtBridge
