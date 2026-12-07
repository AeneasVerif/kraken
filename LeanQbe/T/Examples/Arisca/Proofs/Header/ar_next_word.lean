/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_next_word
public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_rd32
public import LeanQbe.T.Examples.Arisca.Src.Header
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Ctx
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
meta import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
import LeanQbe.T.Logic.C0StepAttr
meta import LeanQbe.T.Logic.C0StepAttr
import LeanQbe.T.Logic.Arith

/-!
# WP Soundness Proof for `ar_next_word` (`Arisca.Proofs.Header.ar_next_word`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.Proofs.Header

open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Src.Header

/-- WP soundness proof for `ar_next_word` against `arNextWordSpec`. -/
public theorem ar_next_word_wp (Γ : Env)
    (hRd : Γ.Has "ar_rd32" arRd32Spec) :
    ∀ xs m Q X, arNextWordSpec xs m Q X → Func.wp Γ ar_next_word_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X ⟨s, artBytes, R, hart, hnw, hm, hQ⟩
  ar_hstraight
  ar_hsplit
  · ar_hstraight
    have hge : ¬ s.pos.toNat < s.nw.toNat := by c0_bv_omega [hc]
    exact hQ false 0#32 s m (by simp [hge]) hm
  · have hlt : s.pos.toNat < s.nw.toNat := by c0_bv_omega [hc]
    clear hc
    ar_hstraight
    have hp : s.art + 4 * s.pos = s.art + BitVec.ofNat 64 (4 * s.pos.toNat) :=
      congrArg (s.art + ·) (BitVec.eq_of_toNat_eq (by c0_bv_omega [hart, hnw, hlt]))
    refine wp_call_of_spec _ _ (hRd _ _ _ _ ⟨s.art, artBytes, 4 * s.pos.toNat,
        (arCtxMem cx s ⋆ R), hp, by omega, by omega, by framecalc, ?_⟩)
    ar_hstraight
    have hw : u32LE (artBytes.getD (4 * s.pos.toNat) 0)
        (artBytes.getD (4 * s.pos.toNat + 1) 0)
        (artBytes.getD (4 * s.pos.toNat + 2) 0)
        (artBytes.getD (4 * s.pos.toNat + 3) 0) = wordAt artBytes s.pos.toNat := rfl
    rw [hw]
    exact hQ true (BitVec.ofNat 32 (wordAt artBytes s.pos.toNat))
      { s with pos := s.pos + 1 } _ (by simp [hlt]) (by framecalc)

end LeanQbe.T.Examples.Arisca.Proofs.Header
