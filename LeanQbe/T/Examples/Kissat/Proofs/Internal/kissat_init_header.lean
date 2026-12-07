/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_header
public import LeanQbe.T.Examples.Kissat.Src.Internal
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Examples.Kissat.Proofs.Internal.Tactics

/-!
# WP Soundness Proof for `kissat_init_header` (`Proofs.Internal.kissat_init_header`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Internal

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Proofs.Internal
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Src.Internal

/-- Tail-array WP soundness proof for `kissat_init_header` (owns only `hp + 32 .. hp + 1152`). -/
public theorem kissat_init_header_wp_gen (Γ : Env) (hd0 : FullHdr)
    (hp mv max_v fuel : BitVec 64) (m : Mem 64) (R : Mem 64 → Prop)
    (Q : Post []) (X : XPost)
    (hm : (array64 (hp + 32) (hdrWords140 hd0) ⋆ R) m)
    (hQ : ∀ m', (array64 (hp + 32) (hdrWords140 (initHeaderUpd hd0 mv max_v fuel)) ⋆ R) m' →
      Q () m') :
    Func.wp Γ kissat_init_header_body (hp, mv, max_v, fuel, ()) m Q X := by
  obtain ⟨ws, hws⟩ : ∃ ws, ws = hdrWords140 hd0 := ⟨_, rfl⟩
  have hws_len : ws.length = 140 := by rw [hws, hdrWords140_len]
  rw [← hws] at hm
  sym =>
    fsteps
    ftactic => (
      rename_i m_out pk_out pk_h_out hpk_out hm_out
      have heq : pk_out = hdrWords140 (initHeaderUpd hd0 mv max_v fuel) := by
        rw_pk_sets
        rw [hws]
        dsimp [hdrWords140, hdrChunkA, hdrChunkB, hdrChunkC, hdrChunkD, initHeaderUpd]
      rw [← heq]
      exact hm_out)

/-- WP soundness proof for `kissat_init_header`. -/
public theorem kissat_init_header_wp (Γ : Env) :
    ∀ a m Q X, kissatInitHeaderSpec a m Q X →
      Func.wp Γ kissat_init_header_body a m Q X := by
  rintro ⟨hp, mv, max_v, fuel, ⟨⟩⟩ m Q X ⟨hd, R, hm, hQ⟩
  rw [hdrAt_eq_dimacs_array64] at hm
  refine kissat_init_header_wp_gen Γ hd hp mv max_v fuel m (Eq (hd.d.At hp) ⋆ R) Q X
    (by framecalc) fun m' hm' => hQ m' ?_
  have hd'd : (initHeaderUpd hd mv max_v fuel).d = hd.d := rfl
  rw [hdrAt_eq_dimacs_array64, hd'd]
  framecalc

end LeanQbe.T.Examples.Kissat.Proofs.Internal
