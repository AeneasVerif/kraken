/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Examples.Kissat.Proof.Definition.Spec
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Definition.ShimCommon
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_solve
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_core

/-!
# Definition DFa2 Legacy Compatibility Shim (`Proof.Definition.ShimFa2`)

Certifies rows `21–22` (`kissat_def_kitten_solve`, `kissat_def_kitten_core`) against the legacy
`Proof.Definition.Spec` contracts via the canonical FrameCalc proofs in
`Proofs.Definition.{kissat_def_kitten_solve,kissat_def_kitten_core}` and `ShimCommon`.
Zero witness construction; zero `WpFid*` imports.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Definition.ShimFa2

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Src.Definition
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge
open LeanQbe.T.Examples.Kissat.Proof.Definition
open LeanQbe.T.Examples.Kissat.Proof.Definition.Spec
open LeanQbe.T.Examples.Kissat.Proof.Definition.ShimCommon
open LeanQbe.T.Examples.Kissat.Proofs.Definition

/-- Legacy `FullMem` scratch-split frame predicate for `kissat_def_kitten_solve_wp_framed`. -/
private def legacyScrFrame : SolveFrame :=
  fun hp h len Fr =>
    ∃ (c : FullCfg) (s : FullState),
      hp = c.hdr ∧ h = toFullHdr c s ∧ s.LengthsOk c ∧ len = c.scratch_cap ∧ Fr = scrRest c s

private theorem legacyScrFrame_set_fuel :
    ∀ hp h len Fr fl, legacyScrFrame hp h len Fr → legacyScrFrame hp (h.set_fuel fl) len Fr := by
  rintro hp h len Fr fl ⟨c, s, rfl, rfl, hlen, hcap, rfl⟩
  refine ⟨c, m8ScrFuelSt s fl s.scratch.scratch_buf, rfl, rfl,
    m8ScrFuelSt_lengthsOk hlen hlen.scratch_ok.scratch_buf_len fl, hcap, rfl⟩

private theorem scrRest_m8 (c : FullCfg) (s : FullState) (scr : List (BitVec 32)) :
    scrRest c (m8ScrSt s scr) = scrRest c s := rfl

private theorem open_scr_m8 {c : FullCfg} {s : FullState}
    {scr scr' : List (BitVec 32)} {R : Mem 64 → Prop} {m' : Mem 64}
    (hm' : (FullMem c (m8ScrSt (m8ScrSt s scr) scr') ⋆ R) m') :
    (Eq ((toFullHdr c s).At c.hdr) ⋆
      array (t := i32) (toFullHdr c s).scratch_buf scr' ⋆ scrRest c s ⋆ R) m' := by
  have h := fullMem_open_scr hm'
  rw [toFullHdr_m8ScrSt, toFullHdr_m8ScrSt, m8ScrSt_buf, scrRest_m8, scrRest_m8] at h
  simpa only [sep_assoc] using h

private theorem adapt_backtrack :
    (defKittenBacktrackSpecWith legacyScrFrame).Le fidK6BacktrackSpec := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨h, scr, Fr, R, ⟨c, s, rfl, rfl, hlen, hcap, rfl⟩, hok, hm, hQ⟩
  refine ⟨c, m8ScrSt s scr, R, rfl, m8ScrSt_lengthsOk hlen hcap, hok,
    fullMem_close_scr (by simpa only [sep_assoc] using hm), fun scr' m' hlen' hpres hm' => ?_⟩
  exact hQ scr' m' (hlen'.trans hcap.symm)
    (fun idx hidx => hpres idx (by omega)) (open_scr_m8 hm')

private theorem adapt_assign :
    (defKittenAssignSpecWith legacyScrFrame).Le fidK6AssignSpec := by
  rintro ⟨hp, lit, rsn, ⟨⟩⟩ m Q X ⟨h, scr, Fr, R, ⟨c, s, rfl, rfl, hlen, hcap, rfl⟩, hok, hm, hQ⟩
  refine ⟨c, m8ScrSt s scr, R, rfl, m8ScrSt_lengthsOk hlen hcap, hok,
    fullMem_close_scr (by simpa only [sep_assoc] using hm), fun scr' m' hlen' hpres hm' => ?_⟩
  exact hQ scr' m' (hlen'.trans hcap.symm)
    (fun idx hidx => hpres idx (by omega)) (open_scr_m8 hm')

private theorem adapt_propagate :
    (defKittenPropagateSpecWith legacyScrFrame).Le fidK6PropSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, scr, Fr, R, ⟨c, s, rfl, rfl, hlen, hcap, rfl⟩, hok, hm, hQ⟩
  refine ⟨c, m8ScrSt s scr, R, rfl, m8ScrSt_lengthsOk hlen hcap, hok,
    fullMem_close_scr (by simpa only [sep_assoc] using hm),
    fun r scr' m' hok' hlen' h1 h2 h3 h4 h5 h6 hm' => ?_⟩
  exact hQ r scr' m' hok' (hlen'.trans hcap.symm) h1 h2 h3 h4 h5 h6 (open_scr_m8 hm')

private theorem adapt_analyze :
    (defKittenAnalyzeSpecWith legacyScrFrame).Le fidK6AnalyzeSpec := by
  rintro ⟨hp, cid, ⟨⟩⟩ m Q X ⟨h, scr, Fr, R, ⟨c, s, rfl, rfl, hlen, hcap, rfl⟩, hok, hm, hQ⟩
  refine ⟨c, m8ScrSt s scr, R, rfl, m8ScrSt_lengthsOk hlen hcap, hok,
    fullMem_close_scr (by simpa only [sep_assoc] using hm),
    fun ok scr' m' hok' hlen' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hm' => ?_⟩
  exact hQ ok scr' m' hok' (hlen'.trans hcap.symm) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    (open_scr_m8 hm')

private theorem adapt_solve :
    fidK6SolveSpec.Le (defKittenSolveSpecWith legacyScrFrame) := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hok, hnc, hm, hQ⟩
  have hsl : s.scratch.scratch_buf.length = c.scratch_cap := hlen.scratch_ok.scratch_buf_len
  refine ⟨toFullHdr c s, s.scratch.scratch_buf, scrRest c s, R,
    ⟨c, s, rfl, rfl, hlen, hsl, rfl⟩, hok, hnc,
    by simpa only [sep_assoc] using fullMem_open_scr hm,
    fun r scr' fuel' m' hok' hlen' h1 h2 h3 h4 h5 hfuel hm' => ?_⟩
  exact hQ r scr' fuel' m' hok' (hlen'.trans hsl) h1 h2 h3 h4 h5 hfuel
    (fullMem_close_scr_fuel (by simpa only [sep_assoc] using hm'))

public theorem kissat_def_kitten_solve_impl (Γ : Env)
    (hBt : Γ.Has "kissat_def_kitten_backtrack" fidK6BacktrackSpec)
    (hAssign : Γ.Has "kissat_def_kitten_assign" fidK6AssignSpec)
    (hProp : Γ.Has "kissat_def_kitten_propagate" fidK6PropSpec)
    (hAna : Γ.Has "kissat_def_kitten_analyze" fidK6AnalyzeSpec) :
    ∀ a m Q X, fidK6SolveSpec a m Q X →
      Func.wp Γ kissat_def_kitten_solve_body a m Q X :=
  fun a m Q X hsp =>
    kissat_def_kitten_solve_wp_framed Γ legacyScrFrame legacyScrFrame_set_fuel
      (fun a m Q X h => hBt a m Q X (adapt_backtrack a m Q X h))
      (fun a m Q X h => hAssign a m Q X (adapt_assign a m Q X h))
      (fun a m Q X h => hProp a m Q X (adapt_propagate a m Q X h))
      (fun a m Q X h => hAna a m Q X (adapt_analyze a m Q X h))
      a m Q X (adapt_solve a m Q X hsp)

public theorem kissat_def_kitten_core_impl (Γ : Env) :
    ∀ a m Q X, fidK6CoreSpec a m Q X →
      Func.wp Γ kissat_def_kitten_core_body a m Q X :=
  fun a m Q X hsp =>
    kissat_def_kitten_core_wp Γ a m Q X (core_legacy_le a m Q X hsp)

end LeanQbe.T.Examples.Kissat.Proof.Definition.ShimFa2
