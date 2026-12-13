/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_next_word
public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_rd32
public import LeanQbe.T.Examples.Arisca.Src.Header
import LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `ar_next_word` (`Arisca.Proofs.Header.ar_next_word`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Header

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Src.Header

/-- WP soundness proof for `ar_next_word` against `arNextWordSpec`. -/
public theorem ar_next_word_wp (Γ : Env)
    (hRd : Γ.Has "ar_rd32" arRd32Spec) :
    ∀ xs m Q X, arNextWordSpec xs m Q X → Func.wp Γ ar_next_word_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X ⟨s, artBytes, R, hart, hnw, hm, hQ⟩
  sym =>
    fsteps
    · ftactic =>
        have hge : ¬ s.pos.toNat < s.nw.toNat := by wnf_omega
        exact hQ false 0#32 s m (by simp [hge]) hm
    · fcall (Env.Has.of_le (as := [i64]) (bs := [i32]) hRd
        (S := fun ⟨p, ⟨⟩⟩ m Q _ => ∃ base bs R,
          p = base + BitVec.ofNat 64 (4 * s.pos.toNat) ∧
          4 * s.pos.toNat + 4 ≤ bs.length ∧ bs.length ≤ 2 ^ 64 ∧ (bytes base bs ⋆ R) m ∧
          Q (BitVec.ofNat 32 (wordAt bs s.pos.toNat), ⟨⟩) m)
        fun _ _ _ _ ⟨base, bs, R, h⟩ => ⟨base, bs, 4 * s.pos.toNat, R, h⟩)
      fsteps
      ftactic =>
        have hlt : s.pos.toNat < s.nw.toNat := by wnf_omega
        exact hQ true (BitVec.ofNat 32 (wordAt artBytes s.pos.toNat))
          { s with pos := s.pos + 1 } _ (by simp [hlt]) (by framecalc)

end LeanQbe.T.Examples.Arisca.Proofs.Header
