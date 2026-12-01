/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_add_ticks
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Views
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Proof for `kitten_add_ticks` (`Proofs.Kitten.kitten_add_ticks`)

Zero `Proof.*` imports, zero `public section`, `set_option framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

private theorem k1_hdr_set_ticks (ks : KittenState) (tk : BitVec 32) :
    (kittenHdrWords ks).set (44 / 4) tk = kittenHdrWords { ks with ticks := tk } := rfl

/-- FrameCalc `Func.wp` proof for `kitten_add_ticks`. -/
public theorem kitten_add_ticks_wp (Γ : Env) :
    ∀ args m Q X, kittenAddTicksSpec args m Q X →
      Func.wp Γ kitten_add_ticks_body args m Q X := by
  rintro ⟨kPtr, delta, ⟨⟩⟩ m Q X ⟨E, ks, R, _hE, hsh, hm, hQ⟩
  have hkh : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hsh.hdrTail_len
  have h11 : (kittenHdrWords ks)[44 / 4]'(by omega) = ks.ticks := rfl
  unfold Func.wp kitten_add_ticks_body
  rw [kittenMem_eq_hdr_tail, sep_assoc] at hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine k1_wp_val_group (kittenAddTicksVal ks.ticks delta, ()) ?_ ?_
      · intro J
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i _ pk pk_h _ hm'
            have htail_eq : kittenTailMem E kPtr
                  { ks with ticks := kittenAddTicksVal ks.ticks delta } =
                kittenTailMem E kPtr ks := rfl
            have hhd : pk = kittenHdrWords
                { ks with ticks := kittenAddTicksVal ks.ticks delta } := by
              rw [pk_h, k1_hdr_set_ticks]
            refine hQ (kittenAddTicksVal ks.ticks delta) _ ?_
            rw [kittenMem_eq_hdr_tail, sep_assoc, htail_eq, ← hhd]
            exact hm'
      · intro J hJ
        rw [h11]
        t_wp_unfold
        unfold kittenAddTicksVal at hJ
        simp only [LeanQbe.T.vals, LeanQbe.T.Arg.val] at *
        grind [BitVec.ule]

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
