/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Probe.kissat_probe_delta_ticks
public import LeanQbe.T.Examples.Kissat.Proofs.Probe.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_get_watermark
public import LeanQbe.T.Examples.Kissat.Spec.Config.Base
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Src.Probe
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic

/-!
# FrameCalc WP Soundness Proof for `kissat_probe_delta_ticks`
(`Proofs.Probe.kissat_probe_delta_ticks`)

Verifies `kissat_probe_delta_ticks_body` against `Spec.Probe.probeDeltaTicksSpec`
(`set_option framecalc.check true`, zero `Proof.*` imports, zero `FullMem`, zero `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Probe

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Probe
open LeanQbe.T.Examples.Kissat.Src.Probe
open LeanQbe.T.Examples.Kissat.Proofs.Tiers
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-- Framed WP soundness proof for `kissat_probe_delta_ticks`. -/
public theorem kissat_probe_delta_ticks_wp_framed (Γ : Env) (F : ProbeExtraFrame)
    (HRel : FullHdr → FullHdr → Prop) (hHrefl : ∀ h, HRel h h)
    (Rel : List (BitVec 64) → List (BitVec 64) → Prop) (hRefl : ∀ ext, Rel ext ext)
    (hGetWm : Γ.Has "kissat_get_watermark" (dtGetWmSpec F HRel Rel)) :
    ∀ a m Q X, probeDeltaTicksSpecWith F HRel Rel a m Q X →
      Func.wp Γ kissat_probe_delta_ticks_body a m Q X := by
  rintro ⟨hp, initial, ⟨⟩⟩ m Q X ⟨h, ext, R, hm6, hm, hQ⟩
  unfold Func.wp kissat_probe_delta_ticks_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ 10000000#64 h ext m hm6 (hHrefl h) (hRefl ext) hm
    · ftactic => (
        refine wp_call_of_spec _ _ ?_
        dsimp only [LeanQbe.T.vals, Arg.val]
        apply hGetWm
        dsimp only [dtGetWmSpec]
        refine ⟨h, ext, R, by decide, hm6, ?_, ?_⟩
        · framecalc using hm
        · intro last_p h' ext' m' hm6' hh' hrel hm'
          refine wp_join_group (ts := [i64]) (fun _ ml => m' = ml) ?_ ?_
          · rintro _ ⟨delta, ⟨⟩⟩ ml rfl
            rw [Blocks.get_here]; dsimp only
            refine wp_join_group (ts := [i64]) (fun _ ml2 => m' = ml2) ?_ ?_
            · rintro _ ⟨res, ⟨⟩⟩ ml2 rfl
              rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps_nogrp
                · ftactic => exact hQ res h' ext' m' hm6' hh' hrel hm'
            · intro _ _
              sym =>
                fsteps_nogrp
                all_goals ftactic => exact rfl
          · intro _ _
            sym =>
              fsteps_nogrp
              all_goals ftactic => exact rfl)

private theorem dtGetWm_implies_getWatermark :
    ∀ xs m Q X, dtGetWmSpec probeEmpFrame Eq M6ExtW2aRel xs m Q X →
      getWatermarkSpec xs m Q X := by
  rintro ⟨hp, kind, ⟨⟩⟩ m Q X ⟨h, ext, R, hlt, hm6, hm, hQ⟩
  dsimp only [getWatermarkSpec]
  simp only [hlt, ite_true]
  rw [fullHdr_eq_switched_sep h hp] at hm
  dsimp only [probeEmpFrame] at hm
  refine ⟨false, ext, h.switched,
    (bytes hp ((FullHdr.toBytes h).take 560) ⋆
      bytes (hp + 568#64) ((FullHdr.toBytes h).drop 568)) ⋆ R,
    hlt, hm6.len, (fun hc => by cases hc), ?_, ?_⟩
  · rw [wmMem_false_eq]
    dsimp only [m6SwitchedOff] at hm ⊢
    framecalc using hm
  · intro last_p ext' m' hinit' heq' _ _ hm'
    rw [wmMem_false_eq] at hm'
    have hm1 : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ probeEmpFrame hp h ⋆ R) m' := by
      rw [fullHdr_eq_switched_sep h hp]
      dsimp only [probeEmpFrame, m6SwitchedOff] at hm' ⊢
      framecalc using hm'
    have hm6' : M6Geom hp ext' := ⟨hm6.cfg, hinit'.1⟩
    have hw2a' : M6ExtW2aRel ext ext' := fun hi =>
      ⟨hinit', fun _ _ _ => by rw [heq' hi]⟩
    exact hQ last_p h ext' m' hm6' rfl hw2a' hm1

/-- Canonical soundness proof for `kissat_probe_delta_ticks`. -/
public theorem kissat_probe_delta_ticks_wp (Γ : Env)
    (hGetWm : Γ.Has "kissat_get_watermark" getWatermarkSpec) :
    ∀ a m Q X, probeDeltaTicksSpec a m Q X →
      Func.wp Γ kissat_probe_delta_ticks_body a m Q X := by
  rintro ⟨hp, initial, ⟨⟩⟩ m Q X ⟨h, ext, R, hm6, hm, hQ⟩
  apply kissat_probe_delta_ticks_wp_framed Γ probeEmpFrame Eq (fun _ => rfl) M6ExtW2aRel
    m6ExtW2aRel_refl (fun xs m Q X hs => hGetWm xs m Q X (dtGetWm_implies_getWatermark xs m Q X hs))
  refine ⟨h, ext, R, hm6, ?_, ?_⟩
  · dsimp only [probeEmpFrame]
    framecalc using hm
  · intro r h' ext' m' hm6' hheq hw2a' hm'
    subst hheq
    dsimp only [probeEmpFrame] at hm'
    exact hQ r ext' m' hm6' hw2a' (by framecalc using hm')

end LeanQbe.T.Examples.Kissat.Proofs.Probe
