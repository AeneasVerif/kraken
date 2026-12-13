/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_flush_trail
public import LeanQbe.T.Examples.Kissat.Proofs.Compact.Callees
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WnfLemmas
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# FrameCalc WP Proof for `kissat_compact_flush_trail` (`Proofs.Compact.kissat_compact_flush_trail`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Src.Compact

/-- Framed FrameCalc WP proof for `kissat_compact_flush_trail`. -/
private theorem kissat_compact_flush_trail_wp_framed (Γ : Env)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (as : List ArrayFieldTag := compactFlushArrs)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop := M6ExtW2aRel)
    (hExtRefl : ∀ e, ExtRel e e)
    (hFlush : Γ.Has "kissat_flush_trail" (compactFlushSpecWith F as ExtRel)) :
    ∀ a m Q X, compactFlushSpecWith F as ExtRel a m Q X →
      Func.wp Γ kissat_compact_flush_trail_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F0, ext, vs, R, hg, hb, hdc, hlen, hw, hwat, hnd, hdm, hm, hQ⟩
  unfold Func.wp kissat_compact_flush_trail_body
  sym =>
    fsteps
    all_goals
      ftactic =>
        first
        | refine wp_call_of_spec _ _ (hFlush _ m _ X ?_)
          dsimp only [compactFlushSpecWith, vals, Arg.val]
          exact ⟨h, F0, ext, vs, R, hg, hb, hdc, hlen, hw, hwat, hnd, hdm, hm, hQ⟩
        | exact hQ 1#64 h ext vs m hg (hExtRefl ext) (DenseHdrFrame.refl h) hb hlen
            hw hwat hnd hdm rfl rfl (Nat.le_refl _) (Or.inr (Or.inl rfl)) (Nat.le_refl _)
            (fun h20 => absurd h20 (by decide))
            (fun _ => ⟨by wnf_omega,
              BitVec.eq_of_toNat_eq (Nat.le_antisymm hb.propagated_le (by wnf_omega)),
              by wnf_omega, fun hcl0 => by wnf_omega⟩) rfl hm

/-- Canonical FrameCalc WP proof for `kissat_compact_flush_trail`. -/
public theorem kissat_compact_flush_trail_wp (Γ : Env)
    (hFlush : Γ.Has "kissat_flush_trail" compactFlushSpec) :
    ∀ a m Q X, compactFlushSpec a m Q X →
      Func.wp Γ kissat_compact_flush_trail_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F0, ext, vs, R, hg, hb, hdc, hlen, hw, hwat, hnd, hdm, hm, hQ⟩
  exact kissat_compact_flush_trail_wp_framed Γ compactEmpFrame compactFlushArrs M6ExtW2aRel
    Dense.m6ExtW2aRel_refl (compactFlushSpecWith_emp_of_spec hFlush) (hp, ()) m Q X
    ⟨h, F0, ext, vs, R, hg, hb, hdc, hlen, hw, hwat, hnd, hdm,
      by fperm [compactEmpFrame] hm,
      fun r h' ext' vs' m' hg' hw2a' hfr' hb' hlen' hw' hwat' hnd' hdm' href' hfred_eq hcl' hr
          hfu' h20 h1 hgu hm' =>
        hQ r h' ext' vs' m' hg' hw2a' hfr' hb' hlen' hw' hwat' hnd' hdm' href' hfred_eq hcl' hr
          hfu' h20 h1 hgu (by fperm [compactEmpFrame] hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Compact