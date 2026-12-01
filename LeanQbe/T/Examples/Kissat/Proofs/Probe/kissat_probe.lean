/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Probe
public import LeanQbe.T.Examples.Kissat.Proofs.Probe.CommonPhases
public import LeanQbe.T.Examples.Kissat.Proofs.Probe.InitPhases
public import LeanQbe.T.Examples.Kissat.Proofs.Probe.LoopPhases
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc

/-!
# FrameCalc WP Soundness Proof for `kissat_probe` (`Proofs.Probe.kissat_probe`)

Composes `wp_probe_shell`, `wp_probe_init`, and `wp_probe_loop` into
`kissat_probe_wp_framed` (over arbitrary `ProbeExtraFrameOk F`) and `kissat_probe_wp`
(over `probeEmpFrame`, matching `Spec.Probe.probeSpec`).

`set_option framecalc.check true`, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Probe

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Probe
open LeanQbe.T.Examples.Kissat.Src.Probe

/-- Frame-polymorphic FrameCalc soundness theorem for `kissat_probe`. -/
public theorem kissat_probe_wp_framed (Γ : Env) (F : ProbeExtraFrame)
    (hF : ProbeExtraFrameOk F) (deps : ProbeFramedDeps Γ F) :
    ∀ a m Q X, probeSpecWith F a m Q X → Func.wp Γ kissat_probe_body a m Q X := by
  rintro ⟨hp, initial, ⟨⟩⟩ m Q X ⟨F0, h0, ext0, vs0, R, hm60, hb0, hl0, hsp0, hm0, hQ⟩
  exact wp_probe_shell Γ F hF deps hp initial m Q X F0 h0 ext0 vs0 R hm60 hb0 hl0 hsp0 hm0 hQ
    (fun _ dt _ _ _ _ J_t hs2 hm2 hJt => wp_probe_init Γ F hF deps hQ hs2 hm2 hJt)
    (fun _ dt _ _ _ _ J_t hs2 hm2 hJt => wp_probe_loop Γ F hF deps hQ hs2 hm2 hJt)

/-- Canonical `probeEmpFrame` soundness theorem for `kissat_probe`. -/
public theorem kissat_probe_wp (Γ : Env) (deps : ProbeFramedDeps Γ probeEmpFrame) :
    ∀ a m Q X, probeSpec a m Q X → Func.wp Γ kissat_probe_body a m Q X := by
  rintro ⟨hp, initial, ⟨⟩⟩ m Q X ⟨F0, h0, ext0, vs0, R, hm60, hb0, hl0, hsp0, hm0, hQ⟩
  exact kissat_probe_wp_framed Γ probeEmpFrame probeEmpFrame_ok deps (hp, initial, ()) m Q X
    ⟨F0, h0, ext0, vs0, R, hm60, hb0, hl0, hsp0,
      (by unfold ProbeMem at hm0 ⊢; dsimp only [probeEmpFrame]; framecalc using hm0),
      fun r h' ext' vs' m' hm6' hcfg' hb' hl' hfl' hr h20 hsp' hm' =>
        hQ r h' ext' vs' m' hm6' hcfg' hb' hl' hfl' hr h20 hsp'
          (by unfold ProbeMem at hm' ⊢; dsimp only [probeEmpFrame] at hm'; framecalc using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Probe
