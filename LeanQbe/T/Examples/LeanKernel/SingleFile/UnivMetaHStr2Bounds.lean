/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Base
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormModels
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStep
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Sharpness Obstructions & Zero-Residual `CrMetaBaseWfB` (`Sort 0..8`)
(`SingleFile/UnivMetaHStr2Bounds`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) Avenue C sharpness analysis +
zero-residual bounded CR core `CrMetaBaseWfB`:

1. **Obstruction 1 (`envBadHStr2` — Mathematical Necessity of `DefEqsSynInvB`/`GEnvModel` for
   `hStr2`!):**
   - Concrete closed environment `envBadHStr2` (`BadA : Prop`, `df : (λ _ : BadA, vTrue) ≡
     (λ _ : BadA, BadA) : BadA → Prop`), proved 100% sound in the standard setoid model
     `EnvModel H VBudget.top envBadHStr2` for EVERY `H : SemHierarchy InBound` (including
     `boundedHierarchy8` at `Sort 0..8` AND unbounded `SemHierarchy (fun _ => True)`!).
   - In `[BadA]`, `CtxWfB`/`CtxWf13` holds and `vBadTrueProof : BadA` is derivable (at `Sort 0..1`),
     yet in `[]`, `¬ HasTypeB InBound8 VBudget.top envBadHStr2 ... vBadTrueProof BadA` (`0` hyps,
     `<= std3`!) and (over any `H : SemHierarchy (fun _ => True)`)
     `¬ envBadHStr2.HasType 0 [] ...`!
   - Proves unrestricted `hStr2` is **FALSE** for arbitrary `env.Closed` (even at `Sort 0..1`, even
     with `CtxWf13` on BOTH contexts, even with a standard `EnvModel`!).
2. **Obstruction 2 (`obstruct_unbounded13_not_in_bounded8` — Exact `Sort 9` vs `Sort 0..8`
   Sharpness Boundary):**
   - On `VEnv.empty`, proves `CtxWf13` + `VEnv.empty.HasType 0 [vFalse] (.sort l9) (.sort l10)`
     hold, while `¬ ∃ T, HasTypeB InBound8 VBudget.empty VEnv.empty 0 (fun _ => 1) [] (.sort l9) T`
     and `¬ CtxWfB InBound8 ... [.sort l9]` (`0` hyps, `<= std3`!).
3. **Zero-Residual Bounded CR Core (`CrMetaBaseWfB`) & Full `SfMetaIndWfMetaBundleB` Discharge:**
   - Exact 4-field mirror `CrMetaBaseWfB InBound bud env v` of `CrMetaBaseWf` with `InBound`-bounded
     `ctx_strengthen.2` (`HasTypeB → env.HasType` on `CtxWfB`),
   - **`crMetaBaseWfB_of_gEnvModel`**: constructs `CrMetaBaseWfB` with **ZERO `hStr2` residual**
     directly at finite `Sort 0..8` (`boundedHierarchy8`, `<= std3`, `0` `OmegaInaccessible`!),
   - Full downstream projections (`to_castBTypeTo13Wf`, `to_piDomTransferWf`,
     `ctxWfCastB_to_ctxWf13`, `pi_sort_disj_of_dEnvModel`, `to_betaOneWf`, `to_succArgWf`,
     `to_whnfRecSpineWf`), plus `StrengthenLcUninhWfB` (ALL 10 non-`.proj` constructors including
     `.letE`!) and **`sfMetaIndState_to_wfMetaBundleB_of_crMetaBaseWfB`** (`0` `hStr2` residual!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Bounds

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound (isDefEqCastB_levelWF)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase (lkExprNoLetProj)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormModels
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Base

open scoped LeanQbe.T.BvHom

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaHStr2Bounds leaked arch imports: {arch.toList}"

public section

/-! ## 1. Obstruction 1: Arbitrary `env.Closed` Refutes `hStr2` Even at `Sort 0..1` -/

@[expose] def vNameBadA : VName := .str .anonymous "BadA".toUTF8.toList

@[expose] def vBadTrue : VExpr :=
  .forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))

@[expose] def vBadTrueProof : VExpr :=
  .lam (.sort .zero) (.lam (.bvar 0) (.bvar 0))

@[expose] def vBadDf : VDefEq :=
  ⟨0,
   .lam (.const vNameBadA []) vBadTrue,
   .lam (.const vNameBadA []) (.const vNameBadA []),
   .forallE (.const vNameBadA []) (.sort .zero)⟩

/-- Concrete closed environment where `BadA : Prop` is semantically uninhabited (`H.propFalse`)
and `df : (λ _ : BadA, vTrue) ≡ (λ _ : BadA, BadA) : BadA → Prop` is semantically valid in the
standard setoid model, yet breaks 13-rule strengthening across `[BadA]` at `Sort 0..1`! -/
@[expose] def envBadHStr2 : Spec.VEnv :=
  (Spec.VEnv.empty.addConstRaw vNameBadA ⟨0, .sort .zero⟩).addDefEq vBadDf

theorem envBadHStr2_closed : envBadHStr2.Closed := by
  refine ⟨fun c ci hc => ?_, fun df hd => ?_⟩
  · simp only [envBadHStr2, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty] at hc
    split at hc
    · injection hc with h; subst h; exact ⟨trivial, trivial⟩
    · cases hc
  · simp only [envBadHStr2, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty] at hd
    rcases hd with h | rfl
    · cases h
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
        simp [vBadDf, vBadTrue, VExpr.LevelWF, VExpr.ClosedN, VLevel.WF]

/-- Standard setoid model soundness (`EnvModel`) of `envBadHStr2` over ANY `H : SemHierarchy
InBound` (interpreting `BadA ↦ H.propFalse` with empty carrier!). -/
theorem envBadHStr2_envModel {InBound : Nat → Prop} (H : SemHierarchy InBound) :
    EnvModel H VBudget.top envBadHStr2 ⟨fun _ _ => H.propFalse⟩ := by
  have hCarF : H.car H.propFalse = H.empty := by
    simp [SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid]
  refine ⟨fun c ci us hc hlen _ => ?_, fun df us hd hlen _ => ?_⟩
  · simp only [envBadHStr2, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty] at hc
    split at hc
    · injection hc with h; subst h
      dsimp only
      have hEv : evalExpr H ⟨fun _ _ => H.propFalse⟩ (fun i => us.getD i 0) [] (.sort .zero) =
          H.USetoid 0 H.inBound_zero := evalExpr_sort_inBound H _ _ _ .zero H.inBound_zero
      rw [hEv]
      exact ⟨H.isSetoid_USetoid 0 H.inBound_zero,
        H.mem_USetoid_zero.mpr (H.mem_propSet.mpr (Or.inl rfl))⟩
    · cases hc
  · simp only [envBadHStr2, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty] at hd
    rcases hd with h | rfl
    · cases h
    · dsimp only
      let M : ConstInterp H := ⟨fun _ _ => H.propFalse⟩
      let v0 : Nat → Nat := fun i => us.getD i 0
      have hEvTy : evalExpr H M v0 [] vBadDf.type =
          H.sPi H.propFalse (fun _ => H.USetoid 0 H.inBound_zero) := by
        simp only [vBadDf, evalExpr, M, VLevel.eval, evalSort_inBound H H.inBound_zero]
      have hR : H.IsRespFam H.propFalse (fun _ => H.USetoid 0 H.inBound_zero) :=
        ⟨H.isSetoid_propFalse, fun _ _ => H.isSetoid_USetoid 0 H.inBound_zero, fun _ _ _ => rfl⟩
      change H.IsSetoid (evalExpr H M v0 [] vBadDf.type) ∧
        H.sEq (evalExpr H M v0 [] vBadDf.type)
          (evalExpr H M v0 [] vBadDf.lhs) (evalExpr H M v0 [] vBadDf.rhs)
      rw [hEvTy]
      refine ⟨H.isSetoid_sPi_of_resp hR, (H.sEq_sPi hR).mpr ?_⟩
      have hMemLam : ∀ (f : H.Val → H.Val),
          H.mem (H.rawLam H.empty f)
            (H.car (H.sPi H.propFalse (fun _ => H.USetoid 0 H.inBound_zero))) := fun f => by
        rw [H.mem_car_sPi hR, hCarF]
        refine ⟨H.rawLam_mem_rawPi fun x hx => False.elim (H.not_mem_empty _ hx), fun x _ hxy => ?_⟩
        have hx := H.isSetoid_propFalse.sEq_mem_left hxy
        rw [hCarF] at hx; exact False.elim (H.not_mem_empty _ hx)
      refine ⟨by simpa only [vBadDf, evalExpr, M, hCarF] using hMemLam _,
              by simpa only [vBadDf, evalExpr, M, hCarF] using hMemLam _,
              fun x hx => ?_⟩
      rw [hCarF] at hx; exact False.elim (H.not_mem_empty _ hx)

/-- Positive derivation in `[BadA]` (`Sort 0..1`): `CtxWfB`, `CtxWf13`, AND
`vBadTrueProof : BadA` hold in `[BadA]`! -/
theorem envBadHStr2_hasTypeB_in_ext {InBound : Nat → Prop} (H : SemHierarchy InBound) :
    CtxWfB InBound VBudget.top envBadHStr2 0 (fun _ => 1) [.const vNameBadA []] ∧
    HasTypeB InBound VBudget.top envBadHStr2 0 (fun _ => 1) [.const vNameBadA []]
      (vBadTrueProof.liftN 1 0) ((VExpr.const vNameBadA []).liftN 1 0) ∧
    CtxWf13 envBadHStr2 0 [.const vNameBadA []] ∧
    envBadHStr2.HasType 0 [.const vNameBadA []]
      (vBadTrueProof.liftN 1 0) ((VExpr.const vNameBadA []).liftN 1 0) := by
  have hcA : envBadHStr2.constants vNameBadA = some ⟨0, .sort .zero⟩ := by
    simp [envBadHStr2, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw]
  have hdA : envBadHStr2.defeqs vBadDf := Or.inr rfl
  have hA0 : HasTypeB InBound VBudget.top envBadHStr2 0 (fun _ => 1) []
      (.const vNameBadA []) (.sort .zero) :=
    .constDF hcA rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil trivial
  have hA1 : HasTypeB InBound VBudget.top envBadHStr2 0 (fun _ => 1) [.const vNameBadA []]
      (.const vNameBadA []) (.sort .zero) :=
    .constDF hcA rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil trivial
  have hWfB : CtxWfB InBound VBudget.top envBadHStr2 0 (fun _ => 1) [.const vNameBadA []] :=
    .cons .nil (u := .zero) H.inBound_zero hA0
  have hEx : IsDefEqB InBound VBudget.top envBadHStr2 0 (fun _ => 1) [.const vNameBadA []]
      (.lam (.const vNameBadA []) vBadTrue) (.lam (.const vNameBadA []) (.const vNameBadA []))
      (.forallE (.const vNameBadA []) (.sort .zero)) := by
    simpa [vBadDf, VExpr.instL, VLevel.inst, vBadTrue] using
      IsDefEqB.extra (InBound := InBound) (bud := VBudget.top) (U := 0) (v := fun _ => 1)
        (Γ := [.const vNameBadA []]) (ls := []) hdA rfl (fun _ h => nomatch h) trivial
  have hBv : HasTypeB InBound VBudget.top envBadHStr2 0 (fun _ => 1) [.const vNameBadA []]
      (.bvar 0) (.const vNameBadA []) := by
    simpa [HasTypeB, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound) (bud := VBudget.top)
      (env := envBadHStr2) (U := 0) (v := fun _ => 1) (Γ := [.const vNameBadA []]) .zero
  have hApp : IsDefEqB InBound VBudget.top envBadHStr2 0 (fun _ => 1) [.const vNameBadA []]
      (.app (.lam (.const vNameBadA []) vBadTrue) (.bvar 0))
      (.app (.lam (.const vNameBadA []) (.const vNameBadA [])) (.bvar 0)) (.sort .zero) := by
    simpa [VExpr.inst] using IsDefEqB.appDF hEx hBv
  have hB0 : HasTypeB InBound VBudget.top envBadHStr2 0 (fun _ => 1)
      [.const vNameBadA [], .const vNameBadA []] vBadTrue (.sort .zero) := by
    have hS0 : HasTypeB InBound VBudget.top envBadHStr2 0 (fun _ => 1)
        [.const vNameBadA [], .const vNameBadA []] (.sort .zero) (.sort (.succ .zero)) :=
      .sortDF trivial trivial (VLevel.equiv_refl _) H.inBound_one
    have hP0 : HasTypeB InBound VBudget.top envBadHStr2 0 (fun _ => 1)
        [.sort .zero, .const vNameBadA [], .const vNameBadA []] (.bvar 0) (.sort .zero) :=
      .bvar .zero
    have hP1 : HasTypeB InBound VBudget.top envBadHStr2 0 (fun _ => 1)
        [.bvar 0, .sort .zero, .const vNameBadA [], .const vNameBadA []]
        (.bvar 1) (.sort .zero) := .bvar (.succ .zero)
    have hImp : HasTypeB InBound VBudget.top envBadHStr2 0 (fun _ => 1)
        [.sort .zero, .const vNameBadA [], .const vNameBadA []]
        (.forallE (.bvar 0) (.bvar 1)) (.sort (.imax .zero .zero)) :=
      .forallEDF (u := .zero) (w := .zero) H.inBound_zero H.inBound_zero hP0 hP1
    have hIm0 : IsDefEqB InBound VBudget.top envBadHStr2 0 (fun _ => 1)
        [.const vNameBadA [], .const vNameBadA []] vBadTrue vBadTrue
        (.sort (.imax (.succ .zero) (.imax .zero .zero))) :=
      .forallEDF (u := .succ .zero) (w := .imax .zero .zero) H.inBound_one
        (by simpa [VLevel.eval] using H.inBound_zero) hS0 hImp
    have hEq0 : IsDefEqB InBound VBudget.top envBadHStr2 0 (fun _ => 1)
        [.const vNameBadA [], .const vNameBadA []]
        (.sort (.imax (.succ .zero) (.imax .zero .zero))) (.sort .zero)
        (.sort (.succ (.imax (.succ .zero) (.imax .zero .zero)))) :=
      .sortDF ⟨trivial, ⟨trivial, trivial⟩⟩ trivial
        (fun _ => by simp [VLevel.eval]) (by simpa [VLevel.eval] using H.inBound_one)
    exact .defeq (u := .succ (.imax (.succ .zero) (.imax .zero .zero)))
      (by simpa [VLevel.eval] using H.inBound_one) hEq0 hIm0
  have hB1 : HasTypeB InBound VBudget.top envBadHStr2 0 (fun _ => 1)
      [.const vNameBadA [], .const vNameBadA []] (.const vNameBadA []) (.sort .zero) :=
    .constDF hcA rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil trivial
  have hBeta1 : IsDefEqB InBound VBudget.top envBadHStr2 0 (fun _ => 1) [.const vNameBadA []]
      (.app (.lam (.const vNameBadA []) vBadTrue) (.bvar 0)) vBadTrue (.sort .zero) := by
    simpa [vBadTrue, VExpr.inst] using IsDefEqB.beta (u := .zero) H.inBound_zero hA1 hB0 hBv
  have hBeta2 : IsDefEqB InBound VBudget.top envBadHStr2 0 (fun _ => 1) [.const vNameBadA []]
      (.app (.lam (.const vNameBadA []) (.const vNameBadA [])) (.bvar 0))
      (.const vNameBadA []) (.sort .zero) := by
    simpa [VExpr.inst] using IsDefEqB.beta (u := .zero) H.inBound_zero hA1 hB1 hBv
  have hEq : IsDefEqB InBound VBudget.top envBadHStr2 0 (fun _ => 1) [.const vNameBadA []]
      vBadTrue (.const vNameBadA []) (.sort .zero) :=
    .trans (.symm hBeta1) (.trans hApp hBeta2)
  have hPf : HasTypeB InBound VBudget.top envBadHStr2 0 (fun _ => 1) [.const vNameBadA []]
      vBadTrueProof vBadTrue := by
    have hS0 : HasTypeB InBound VBudget.top envBadHStr2 0 (fun _ => 1) [.const vNameBadA []]
        (.sort .zero) (.sort (.succ .zero)) :=
      .sortDF trivial trivial (VLevel.equiv_refl _) H.inBound_one
    have hLam : HasTypeB InBound VBudget.top envBadHStr2 0 (fun _ => 1)
        [.sort .zero, .const vNameBadA []] (.lam (.bvar 0) (.bvar 0))
        (.forallE (.bvar 0) (.bvar 1)) :=
      .lamDF (u := .zero) H.inBound_zero (.bvar .zero) (.bvar .zero)
    exact .lamDF (u := .succ .zero) H.inBound_one hS0 hLam
  have hFinal : HasTypeB InBound VBudget.top envBadHStr2 0 (fun _ => 1) [.const vNameBadA []]
      (vBadTrueProof.liftN 1 0) ((VExpr.const vNameBadA []).liftN 1 0) := by
    simpa [HasTypeB, vBadTrueProof, VExpr.liftN] using
      IsDefEqB.defeq (u := .zero) H.inBound_zero hEq hPf
  exact ⟨hWfB, hFinal, .cons .nil hA0.toIsDefEq, hFinal.toIsDefEq⟩

/-- Negative refutation in `[]`: over ANY `H : SemHierarchy InBound`, `vBadTrueProof : BadA` is
PROVABLY UNDERIVABLE in `[]`! -/
theorem envBadHStr2_not_hasTypeB_empty {InBound : Nat → Prop} (H : SemHierarchy InBound) :
    ¬ HasTypeB InBound VBudget.top envBadHStr2 0 (fun _ => 1) []
        vBadTrueProof (.const vNameBadA []) := by
  intro h
  obtain ⟨_, hS, hEq⟩ := h.sound envBadHStr2_closed (envBadHStr2_envModel H) .nil
  have hm := hS.sEq_mem_left hEq
  simp only [evalExpr, SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] at hm
  exact H.not_mem_empty _ hm

/-- **Zero-Hypothesis Obstruction 1 (`Sort 0..8`, `<= std3`):**
For arbitrary `env.Closed` (even with `EnvModel boundedHierarchy8`!), `HasTypeB InBound8`
strengthening on `CtxWfB` FAILS at `Sort 0..1` — proving `DefEqsSynInvB` / `GEnvModel` is
mathematically necessary! -/
theorem obstruct_hStr2_arbitrary_closed_bounded8 :
    envBadHStr2.Closed ∧
    EnvModel boundedHierarchy8 VBudget.top envBadHStr2 ⟨fun _ _ => boundedHierarchy8.propFalse⟩ ∧
    CtxWfB InBound8 VBudget.top envBadHStr2 0 (fun _ => 1) [.const vNameBadA []] ∧
    HasTypeB InBound8 VBudget.top envBadHStr2 0 (fun _ => 1) [.const vNameBadA []]
      (vBadTrueProof.liftN 1 0) ((VExpr.const vNameBadA []).liftN 1 0) ∧
    ¬ HasTypeB InBound8 VBudget.top envBadHStr2 0 (fun _ => 1) []
      vBadTrueProof (.const vNameBadA []) := by
  have hExt := envBadHStr2_hasTypeB_in_ext boundedHierarchy8
  exact ⟨envBadHStr2_closed, envBadHStr2_envModel boundedHierarchy8,
    hExt.1, hExt.2.1, envBadHStr2_not_hasTypeB_empty boundedHierarchy8⟩

/-- **Regime B Obstruction 1 (Unbounded 13-Rule `VEnv.HasType`):**
over ANY `H : SemHierarchy (fun _ => True)`, `envBadHStr2` directly refutes universal 13-rule
`CrMetaBaseWf.ctx_strengthen.2` across arbitrary `env.Closed`! -/
theorem obstruct_hStr2_arbitrary_closed_unbounded13 (H : SemHierarchy (fun _ => True)) :
    envBadHStr2.Closed ∧
    CtxWf13 envBadHStr2 0 [.const vNameBadA []] ∧
    envBadHStr2.HasType 0 [.const vNameBadA []]
      (vBadTrueProof.liftN 1 0) ((VExpr.const vNameBadA []).liftN 1 0) ∧
    ¬ envBadHStr2.HasType 0 [] vBadTrueProof (.const vNameBadA []) := by
  have hExt := envBadHStr2_hasTypeB_in_ext H
  exact ⟨envBadHStr2_closed, hExt.2.2.1, hExt.2.2.2, fun h =>
    envBadHStr2_not_hasTypeB_empty H (isDefEq_to_isDefEqB_unbounded h)⟩

/-! ## 2. Obstruction 2: Exact `Sort 9` vs `Sort 0..8` Sharpness Boundary -/

@[expose] def vLevel9 : VLevel :=
  .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

@[expose] def vFalseH : VExpr :=
  .forallE (.sort .zero) (.bvar 0)

/-- **Zero-Hypothesis Obstruction 2 (`Sort 9` vs `InBound8`, `<= std3`):**
certifies the exact mathematical boundary separating unrestricted 13-rule `VEnv.HasType` (which
admits `Sort 9 : Sort 10` under `CtxWf13`) from `InBound8` (`boundedHierarchy8`, `Sort 0..8`)! -/
theorem obstruct_unbounded13_not_in_bounded8 :
    CtxWf13 Spec.VEnv.empty 0 [vFalseH] ∧
    CtxWf13 Spec.VEnv.empty 0 [.sort vLevel9] ∧
    Spec.VEnv.empty.HasType 0 [vFalseH]
      ((VExpr.sort vLevel9).liftN 1 0) ((VExpr.sort (.succ vLevel9)).liftN 1 0) ∧
    (¬ ∃ T, HasTypeB InBound8 VBudget.empty Spec.VEnv.empty 0 (fun _ => 1) []
        (.sort vLevel9) T) ∧
    ¬ CtxWfB InBound8 VBudget.empty Spec.VEnv.empty 0 (fun _ => 1) [.sort vLevel9] := by
  have hwf9 : vLevel9.WF 0 := by simp [vLevel9, VLevel.WF]
  have hFalse13 : Spec.VEnv.empty.HasType 0 [] vFalseH (.sort (.imax (.succ .zero) .zero)) :=
    .forallEDF (.sortDF trivial trivial (VLevel.equiv_refl _)) (.bvar .zero)
  have hSort9 : Spec.VEnv.empty.HasType 0 [] (.sort vLevel9) (.sort (.succ vLevel9)) :=
    .sortDF hwf9 hwf9 (VLevel.equiv_refl _)
  have hSort9Ext : Spec.VEnv.empty.HasType 0 [vFalseH]
      ((VExpr.sort vLevel9).liftN 1 0) ((VExpr.sort (.succ vLevel9)).liftN 1 0) :=
    .sortDF hwf9 hwf9 (VLevel.equiv_refl _)
  have hNo9 : ¬ ∃ T, HasTypeB InBound8 VBudget.empty Spec.VEnv.empty 0 (fun _ => 1) []
      (.sort vLevel9) T := by
    rintro ⟨T, hT⟩
    have hcl : Spec.VEnv.empty.Closed := ⟨(fun _ _ h => nomatch h), (fun _ h => nomatch h)⟩
    have hM := gEnvModel_empty boundedHierarchy8 VBudget.empty 0 (fun _ => 1)
    have hSyn := defEqsSynInvB_empty InBound8 VBudget.empty
    obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB boundedHierarchy8 VBudget.empty Spec.VEnv.empty
      0 (fun _ => 1) hcl (fun _ _ => Nat.le_refl 1) hM .nil
    have hEq := (isDefEqB_sem_type_inv boundedHierarchy8 VBudget.empty Spec.VEnv.empty
      0 (fun _ => 1) hcl (fun _ _ => Nat.le_refl 1) hM hSyn hT hS0.to_envRel).1.2.1 vLevel9 rfl
    have hGT := (gEval_sound_sem_isDefEqB boundedHierarchy8 VBudget.empty Spec.VEnv.empty
      0 (fun _ => 1) hcl (fun _ _ => Nat.le_refl 1) hM hT hS0.to_envRel).2.1
    have hBs : InBound8 ((VLevel.succ vLevel9).eval (fun _ => 1)) := by
      cases T with
      | sort l' =>
        have hlEq :=
          gSort_inj_lvl boundedHierarchy8 VBudget.empty Spec.VEnv.empty 0 (fun _ => 1) hEq
        rw [← hlEq (fun _ => 1)]; exact hGT.2
      | forallE _ _ =>
        exact False.elim (gPi_ne_gSort boundedHierarchy8 VBudget.empty Spec.VEnv.empty
          0 (fun _ => 1) _ _ (.succ vLevel9) hEq)
      | bvar _ | const _ _ | app _ _ | lam _ _ =>
        obtain ⟨u, _, hBu, hmem⟩ := hGT
        rw [hEq] at hmem
        obtain ⟨_, _, _, _, _, _, _, _, hEqG, _⟩ :=
          mem_gSortCar_isGTypeAt boundedHierarchy8 VBudget.empty Spec.VEnv.empty 0 (fun _ => 1) hmem
        have hLvl : decLvlSet boundedHierarchy8
            (gLvl boundedHierarchy8 (gSort boundedHierarchy8 VBudget.empty Spec.VEnv.empty
              0 (fun _ => 1) (.succ vLevel9))) u := by
          rw [hEqG, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
        unfold gSort at hLvl; dsimp only at hLvl
        rw [gLvl_gType, decLvlSet_encLvlSet] at hLvl
        have hev : (VLevel.succ vLevel9).eval (fun _ => 1) + 1 = u.eval (fun _ => 1) :=
          hLvl (fun _ => 1)
        exact boundedHierarchy8.inBound_down (by omega) hBu
    simp [InBound8, vLevel9, VLevel.eval] at hBs
  refine ⟨.cons .nil hFalse13, .cons .nil hSort9, hSort9Ext, hNo9, fun hWf => ?_⟩
  cases hWf with
  | cons _ _ hA => exact hNo9 ⟨_, hA⟩

/-! ## 3. Zero-Residual Bounded CR Core `CrMetaBaseWfB` & `SfMetaIndWfMetaBundleB` -/

theorem ctxWfB_to_ctxWf13 {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} :
    ∀ {Γ : List VExpr}, CtxWfB InBound bud env U v Γ → CtxWf13 env U Γ
  | [], .nil => .nil
  | _ :: _, .cons hwf _ hA => .cons (ctxWfB_to_ctxWf13 hwf) hA.toIsDefEq

/-- **Zero-Residual `InBound`-Bounded CR Core (`CrMetaBaseWfB`):**
exact 4-field mirror of `CrMetaBaseWf` where `ctx_strengthen.2` is the `InBound`-bounded 13-rule
strengthening law (`CtxWfB → CtxWfB → CtxLift → HasTypeB → env.HasType`) — 100% discharged from
`GEnvModel` at finite `Sort 0..8` (`boundedHierarchy8`, `<= std3`, `0` `OmegaInaccessible`!)
with **ZERO `hStr2` residual**! -/
structure CrMetaBaseWfB (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (v : Nat → Nat) : Prop where
  castB_type_to_13 : CastBTypeTo13Wf InBound bud env (fun _ _ _ _ _ _ => False) v
  pi_dom_transfer : PiDomTransferCastBWf InBound bud env (fun _ _ _ _ _ _ => False) v
  head_cr :
    (∀ {U Γ e A B w},
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ →
      w.eval v = 0 →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e (.forallE A B) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e (.sort w) →
      ∃ u, InBound (u.eval v) ∧
        IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
          (.forallE A B) (.sort w) (.sort u)) ∧
    (∀ {U Γ e A B I ls args},
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ →
      (∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
        (decl.types[d]'hd).name = I ∧
        env.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e (.forallE A B) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e
        (VExpr.apps (.const I ls) args) → False) ∧
    (∀ {U Γ u' I ls args},
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ →
      (∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
        (decl.types[d]'hd).name = I ∧
        env.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (.sort u')
        (VExpr.apps (.const I ls) args) → False) ∧
    (∀ {U Γ x u1 u2 α1 α2 r1 r2},
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ →
      QuotInitialized env →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ α1 (.sort u1) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ r1
        (.forallE α1 (.forallE (α1.liftN 1 0) (.sort .zero))) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ α2 (.sort u2) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ r2
        (.forallE α2 (.forallE (α2.liftN 1 0) (.sort .zero))) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
        (VExpr.apps (.const vNameQuot [u1]) [α1, r1]) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
        (VExpr.apps (.const vNameQuot [u2]) [α2, r2]) →
      u1.Equiv u2 ∧
      IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ α1 α2 (.sort u1) ∧
      IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ r1 r2
        (.forallE α1 (.forallE (α1.liftN 1 0) (.sort .zero)))) ∧
    (∀ {U Γ x} {decl : VInductDecl} {d : Nat} {hd : d < decl.types.length}
        {us1 us2 ps1 ps2 idxs1 idxs2},
      let it := decl.types[d]'hd
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ →
      (∀ df ∈ decl.allDefEqs, env.defeqs df) →
      env.constants it.name = some ⟨decl.uvars, decl.indTypeExpr it⟩ →
      (hP1 : ps1.length = decl.numParams) → (hI1 : idxs1.length = it.indices.length) →
      (hP2 : ps2.length = decl.numParams) → (hI2 : idxs2.length = it.indices.length) →
      (∀ (i : Nat) (hi : i < ps1.length),
        ∃ T, HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (ps1[i]'hi) T) →
      (∀ (j : Nat) (hj : j < idxs1.length),
        ∃ T, HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (idxs1[j]'hj) T) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
        (VExpr.apps (.const it.name us1) (ps1 ++ idxs1)) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
        (VExpr.apps (.const it.name us2) (ps2 ++ idxs2)) →
      VLevel.ListEquiv us1 us2 ∧
      (∀ (i : Nat) (hi : i < ps1.length),
        ∃ T, IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
          (ps1[i]'hi) (ps2[i]'(by omega)) T) ∧
      (∀ (j : Nat) (hj : j < idxs1.length),
        ∃ T, IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
          (idxs1[j]'hj) (idxs2[j]'(by omega)) T))
  ctx_strengthen :
    (∀ {U Γ A e0 T},
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v (A :: Γ) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v (A :: Γ) (e0.liftN 1 0) T →
      ∃ T0, HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e0 T0) ∧
    (∀ {U k n Γ Γ' e0 T0},
      CtxWfB InBound bud env U v Γ →
      CtxWfB InBound bud env U v Γ' →
      CtxLift k n Γ Γ' →
      HasTypeB InBound bud env U v Γ' (e0.liftN n k) (T0.liftN n k) →
      env.HasType U Γ e0 T0)

/-- **Zero-Residual Assembly of `CrMetaBaseWfB`** from `GEnvModel` + `DefEqsSynInvB` +
inductive/quotient head obligations (ZERO `hStr2` parameter! Works directly at finite
`boundedHierarchy8` `Sort 0..8` AND in Regime B!). -/
theorem crMetaBaseWfB_of_gEnvModel {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {v : Nat → Nat}
    (hcl : env.Closed) (hvPos : ∀ i, 1 ≤ v i)
    (hM : ∀ U, ∃ M, GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env)
    (hPiInd : ∀ {U Γ e A B I ls args},
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ →
      (∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
        (decl.types[d]'hd).name = I ∧
        env.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e (.forallE A B) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e
        (VExpr.apps (.const I ls) args) → False)
    (hSortInd : ∀ {U Γ u' I ls args},
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ →
      (∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
        (decl.types[d]'hd).name = I ∧
        env.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (.sort u')
        (VExpr.apps (.const I ls) args) → False)
    (hQuotInj : ∀ {U Γ x u1 u2 α1 α2 r1 r2},
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ → QuotInitialized env →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ α1 (.sort u1) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ r1
        (.forallE α1 (.forallE (α1.liftN 1 0) (.sort .zero))) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ α2 (.sort u2) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ r2
        (.forallE α2 (.forallE (α2.liftN 1 0) (.sort .zero))) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
        (VExpr.apps (.const vNameQuot [u1]) [α1, r1]) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
        (VExpr.apps (.const vNameQuot [u2]) [α2, r2]) →
      u1.Equiv u2 ∧
      IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ α1 α2 (.sort u1) ∧
      IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ r1 r2
        (.forallE α1 (.forallE (α1.liftN 1 0) (.sort .zero))))
    (hIndInj : ∀ {U Γ x} {decl : VInductDecl} {d : Nat} {hd : d < decl.types.length}
        {us1 us2 ps1 ps2 idxs1 idxs2},
      let it := decl.types[d]'hd
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ →
      (∀ df ∈ decl.allDefEqs, env.defeqs df) →
      env.constants it.name = some ⟨decl.uvars, decl.indTypeExpr it⟩ →
      (hP1 : ps1.length = decl.numParams) → (hI1 : idxs1.length = it.indices.length) →
      (hP2 : ps2.length = decl.numParams) → (hI2 : idxs2.length = it.indices.length) →
      (∀ (i : Nat) (hi : i < ps1.length),
        ∃ T, HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (ps1[i]'hi) T) →
      (∀ (j : Nat) (hj : j < idxs1.length),
        ∃ T, HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (idxs1[j]'hj) T) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
        (VExpr.apps (.const it.name us1) (ps1 ++ idxs1)) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
        (VExpr.apps (.const it.name us2) (ps2 ++ idxs2)) →
      VLevel.ListEquiv us1 us2 ∧
      (∀ (i : Nat) (hi : i < ps1.length),
        ∃ T, IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
          (ps1[i]'hi) (ps2[i]'(by omega)) T) ∧
      (∀ (j : Nat) (hj : j < idxs1.length),
        ∃ T, IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
          (idxs1[j]'hj) (idxs2[j]'(by omega)) T)) :
    CrMetaBaseWfB InBound bud env v where
  castB_type_to_13 := castBTypeTo13Wf_of_gEnvModel H hcl hvPos hM hSyn
  pi_dom_transfer := piDomTransferCastBWf_of_gEnvModel H hcl hvPos hM hSyn
  head_cr :=
    ⟨fun {U _ _ _ _ _} hwf _ h1 h2 => by
      obtain ⟨M, hMU⟩ := hM U
      exact False.elim (pi_sort_disj_castB_wf_of_gEnvModel H hcl (fun i _ => hvPos i)
        hMU hSyn hwf h1 h2),
     hPiInd, hSortInd, hQuotInj, hIndInj⟩
  ctx_strengthen :=
    ⟨fun {U _ _ _ _} hwf h => by
      obtain ⟨M, hMU⟩ := hM U
      exact ctx_strengthen_castB_wf_of_gEnvModel H bud env U v hcl (fun i _ => hvPos i)
        hMU hSyn hwf h,
     fun {U _ _ _ _ _ _} hwf hwf' hl h => by
      obtain ⟨M, hMU⟩ := hM U
      exact ctx_strengthen_hasTypeB_to_13_wf H bud env U v hcl (fun i _ => hvPos i)
        hMU hSyn hwf hwf' hl h⟩

/-- Bridge from `CrMetaBaseWfB` + unbounded `hStr2` directly to verbatim `CrMetaBaseWf`. -/
theorem crMetaBaseWf_of_crMetaBaseWfB {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {v : Nat → Nat} (C : CrMetaBaseWfB InBound bud env v)
    (hStr2 : ∀ {U Γ A pre pre' e0 T0},
      CtxWf13 env U (A :: Γ) →
      CtxLift pre.length 1 (pre ++ Γ) (pre' ++ A :: Γ) →
      env.HasType U (pre' ++ A :: Γ) (e0.liftN 1 pre.length) (T0.liftN 1 pre.length) →
      env.HasType U (pre ++ Γ) e0 T0) :
    CrMetaBaseWf InBound bud env v where
  castB_type_to_13 := C.castB_type_to_13
  pi_dom_transfer := C.pi_dom_transfer
  head_cr := C.head_cr
  ctx_strengthen := ⟨C.ctx_strengthen.1, hStr2⟩

theorem CrMetaBaseWfB.to_castBTypeTo13Wf {InBound bud env v} (C : CrMetaBaseWfB InBound bud env v) :
    CastBTypeTo13Wf InBound bud env (fun _ _ _ _ _ _ => False) v :=
  C.castB_type_to_13

theorem CrMetaBaseWfB.to_piDomTransferWf {InBound bud env v} (C : CrMetaBaseWfB InBound bud env v) :
    PiDomTransferCastBWf InBound bud env (fun _ _ _ _ _ _ => False) v :=
  C.pi_dom_transfer

theorem CrMetaBaseWfB.ctxWfCastB_to_ctxWf13 {InBound bud env v}
    (C : CrMetaBaseWfB InBound bud env v) {U : Nat} :
    ∀ {Γ : List VExpr},
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ → CtxWf13 env U Γ
  | [], .nil => .nil
  | _ :: _, .cons hWf hBu hA =>
    .cons (C.ctxWfCastB_to_ctxWf13 hWf) (C.castB_type_to_13 hWf hBu hA)

theorem CrMetaBaseWfB.pi_sort_disj_of_dEnvModel {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {v : Nat → Nat} {M : VName → List Nat → H.Val}
    (hcl : env.Closed) (hM : DEnvModel H bud env M) (C : CrMetaBaseWfB InBound bud env v)
    {U Γ e A B w}
    (hWf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (h1 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e (.forallE A B))
    (h2 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e (.sort w)) : False := by
  by_cases hw0 : w.eval v = 0
  · obtain ⟨_, _, hPiS⟩ := C.head_cr.1 hWf hw0 h1 h2
    exact pi_ne_sort_of_dEnvModel H hcl hM hPiS
  · exact pi_sort_disj_pos_of_dEnvModel H hcl hM (Or.inl hw0) h1 h2

theorem CrMetaBaseWfB.to_succArgWf {InBound bud env v} (hcl : env.Closed)
    (hApp : DefEqsAppInvCastB InBound bud env (fun _ _ _ _ _ _ => False))
    (hConst : DefEqsConstInvB bud env) (hNat : StdNatPreludeOk bud env)
    (C : CrMetaBaseWfB InBound bud env v) {U Γ a A}
    (hWf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (h : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (.app vNatSucc a) A) :
    HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ a (.const vNameNat []) := by
  obtain ⟨_, _, hf, ha⟩ := isDefEqCastB_app_inv hcl hApp (fun hc => False.elim hc) h
  obtain ⟨_, hsc, _, _⟩ := isDefEqCastB_const_inv hConst hf
  have hne : env.constants vNameNatSucc ≠ none := by simp [hsc]
  obtain ⟨_, _, _, _, hS, hokS⟩ := hNat (Or.inr (Or.inr hne))
  have hfNat : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ vNatSucc
      (.forallE (.const vNameNat []) (.const vNameNat [])) :=
    .constDF hS rfl rfl (fun _ hm => nomatch hm) (fun _ hm => nomatch hm) .nil hokS
  exact C.pi_dom_transfer hWf hf hfNat ha

theorem CrMetaBaseWfB.to_betaOneWf {InBound bud env v} (hcl : env.Closed)
    (hApp : DefEqsAppInvCastB InBound bud env (fun _ _ _ _ _ _ => False))
    (hLam : DefEqsLamInvCastB InBound bud env (fun _ _ _ _ _ _ => False))
    (C : CrMetaBaseWfB InBound bud env v) :
    BetaOneSoundCastBWf InBound bud env (fun _ _ _ _ _ _ => False) v := by
  intro _ _ _ _ _ _ hWf hT
  obtain ⟨_, _, hf, ha⟩ := isDefEqCastB_app_inv hcl hApp (fun hc => False.elim hc) hT
  obtain ⟨_, _, hBuD, hDSort, hBody⟩ := isDefEqCastB_lam_inv hcl hLam (fun hc => False.elim hc) hf
  have haD := C.pi_dom_transfer hWf hf (.lamDF hBuD hDSort hBody) ha
  exact .defeq_cast (.beta hBuD hDSort hBody haD) hT

private theorem peel_foralls_lt_of_piDomWfB {InBound bud env v}
    (hcl : env.Closed) (hApp : DefEqsAppInvCastB InBound bud env (fun _ _ _ _ _ _ => False))
    (hPiTr : PiDomTransferCastBWf InBound bud env (fun _ _ _ _ _ _ => False) v)
    {U Γ} (hWf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ) :
    ∀ {args : List VExpr} {f : VExpr} {doms : List VExpr} {body T : VExpr},
      args.length < doms.length →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ f (VExpr.foralls doms body) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (VExpr.apps f args) T →
      ∃ D' R', HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
        (VExpr.apps f args) (.forallE D' R')
  | [], _, [], _, _, hlt, _, _ => absurd hlt (Nat.not_lt_zero _)
  | [], _, D :: rs, body, _, _, hf, _ => ⟨D, VExpr.foralls rs body, hf⟩
  | _ :: _, _, [], _, _, hlt, _, _ => absurd hlt (Nat.not_lt_zero _)
  | a :: as, f, D :: rs, body, T, hlt, hf, hApps => by
    simp only [VExpr.apps, List.foldl_cons] at hApps
    obtain ⟨_, hFa⟩ := isDefEqCastB_apps_head_inv hcl hApp (fun hc => False.elim hc) hApps
    obtain ⟨_, _, hf1, ha1⟩ := isDefEqCastB_app_inv hcl hApp (fun hc => False.elim hc) hFa
    have haD := hPiTr hWf hf1 hf ha1
    have hFaTy : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (.app f a)
        (VExpr.foralls (rs.mapIdx (fun i d => d.inst a (0 + i)))
          (body.inst a (0 + rs.length))) := by
      have h1 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (.app f a)
          ((VExpr.foralls rs body).inst a 0) := .appDF hf haD
      simpa only [vExpr_foralls_inst] using h1
    have hlt' : as.length < (rs.mapIdx (fun i d => d.inst a (0 + i))).length := by
      simp only [List.length_mapIdx]; simp only [List.length_cons] at hlt; omega
    exact peel_foralls_lt_of_piDomWfB hcl hApp hPiTr hWf (args := as) (f := .app f a)
      hlt' hFaTy hApps

theorem CrMetaBaseWfB.to_whnfRecSpineWf {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {v : Nat → Nat}
    {M : VName → List Nat → H.Val} (hcl : env.Closed)
    (hApp : DefEqsAppInvCastB InBound bud env (fun _ _ _ _ _ _ => False))
    (hConst : DefEqsConstInvB bud env)
    (hLam : DefEqsLamInvCastB InBound bud env (fun _ _ _ _ _ _ => False))
    (hM : DEnvModel H bud env M)
    (hRecWf : LkEnvRecWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hNZI : NoZeroIndexOneCtor lkenv)
    (C : CrMetaBaseWfB InBound bud env v) :
    WhnfRecSpineMetaCastBWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v where
  pi_dom_transfer := C.pi_dom_transfer
  lam_inv := fun h => isDefEqCastB_lam_inv hcl hLam (fun hc => False.elim hc) h
  pi_sort_disj := fun hWf h1 h2 => C.pi_sort_disj_of_dEnvModel H hcl hM hWf h1 h2
  pi_ind_disj := C.head_cr.2.1
  sort_ind_disj := C.head_cr.2.2.1
  quot_inj := C.head_cr.2.2.2.1
  ind_inj := C.head_cr.2.2.2.2
  eta_trProj_bridge := fun {lps Δ ivVal _ _ _ _ _ _ us' argVs _ _}
      hWf hFind _ _ _ _ _ hCtors hFindC _ hArgLen _ _ hSortApp _ _ _ => by
    exfalso
    obtain ⟨w, _, hAppSort⟩ := hSortApp
    obtain ⟨decl0, d0, hd0, _, hNm0, _, hNi0, _, hCtLen0, _, _, _, hIndC0, _, _, hCt0⟩ :=
      hRecWf.induct_corr hFind
    have hPos : 0 < (decl0.types[d0]'hd0).indices.length := by
      rw [← hNi0]; exact hNZI _ _ _ hFind hCtors
    have hci0 : 0 < (decl0.types[d0]'hd0).ctors.length := by
      rw [← hCtLen0, hCtors]; exact Nat.zero_lt_one
    have hci0' : 0 < ivVal.ctors.length := by rw [hCtors]; exact Nat.zero_lt_one
    obtain ⟨cv0, hFindC0, _, _, hCvNp0, _, _⟩ := hCt0 0 hci0 hci0'
    simp only [hCtors, List.getElem_cons_zero] at hFindC0
    rw [hFindC] at hFindC0; injection hFindC0 with h1; injection h1 with h2; subst h2
    obtain ⟨_, hHdT⟩ := isDefEqCastB_apps_head_inv hcl hApp (fun hc => False.elim hc) hAppSort
    obtain ⟨ci, hci, hUsLen, hOkC⟩ := isDefEqCastB_const_inv hConst hHdT
    rw [hNm0] at hci hAppSort hOkC; rw [hIndC0] at hci; injection hci with hciEq; subst hciEq
    have hUsWf := (isDefEqCastB_levelWF hHdT).1
    have hConstT : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx
        (.const (decl0.types[d0]'hd0).name us')
        ((decl0.indTypeExpr (decl0.types[d0]'hd0)).instL us') :=
      .constDF hIndC0 hUsLen hUsLen hUsWf hUsWf (VLevel.listEquiv_refl _) hOkC
    unfold VInductDecl.indTypeExpr at hConstT; rw [vExpr_foralls_instL] at hConstT
    have hLt : argVs.length <
        ((decl0.params ++ (decl0.types[d0]'hd0).indices).map (·.instL us')).length := by
      simp only [List.length_map, List.length_append]
      rw [hArgLen, hCvNp0]; unfold VInductDecl.numParams; omega
    obtain ⟨D', R', hPiT⟩ := peel_foralls_lt_of_piDomWfB hcl hApp
      C.pi_dom_transfer hWf hLt hConstT hAppSort
    exact C.pi_sort_disj_of_dEnvModel H hcl hM hWf hPiT hAppSort

/-- `TrExprSB`-based uninhabited-binder strengthening interface covering ALL 10 non-`.proj`
constructors (INCLUDING arbitrary nested `.letE`!) at finite `Sort 0..8` (`<= std3`!). -/
@[expose] def StrengthenLcUninhWfB (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (lkenv : LkEnv) (v : Nat → Nat) : Prop :=
  ∀ {lps : List LkName} {Δ : VLCtx} {A : VExpr} {e : LkExpr} {e' T : VExpr},
    CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v (A :: Δ.toVCtx) →
    lkExprNoProj e → lkExprLC e →
    TrExprSB InBound bud env lkenv lps v (Δ.pushLam none A) e e' →
    HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v (A :: Δ.toVCtx) e' T →
    ∃ e0' T0,
      TrExprSB InBound bud env lkenv lps v Δ e e0' ∧
      TrExprS env lkenv lps Δ e e0' ∧
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e0' T0 ∧
      IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) lps.length v (A :: Δ.toVCtx)
        e' (e0'.liftN 1 0) T

/-- Zero-residual `Sort 0..8`-complete meta-theory bundle mirroring `SfMetaIndWfMetaBundle`
with `StrengthenLcUninhWfB` (covering ALL non-`.proj` constructors including `.letE`!). -/
structure SfMetaIndWfMetaBundleB (InBound : Nat → Prop) (budSub bud : VBudget)
    (env : Spec.VEnv) (lkenv : LkEnv) (v : Nat → Nat)
    (Hsem : SemHierarchy InBound) (Msem : VName → List Nat → Hsem.Val) : Prop where
  hIB : InBoundWf InBound
  htrEnv : TrEnvCastB InBound budSub bud env (fun _ _ _ _ _ _ => False) lkenv
  hPi : DefEqsPiInvCastB InBound bud env (fun _ _ _ _ _ _ => False)
  hApp : DefEqsAppInvCastB InBound bud env (fun _ _ _ _ _ _ => False)
  hConst : DefEqsConstInvB bud env
  hSort : DefEqsSortInvCastB InBound bud env
  hLam : DefEqsLamInvCastB InBound bud env (fun _ _ _ _ _ _ => False)
  hLam13 : DefEqsLamInv13 env
  hDefnBud : DefnConstImpliesDefEqB bud env
  hTrEnv' : TrEnv' lkenv env
  hSafe : ∀ nm dv, lkenv.findDefn? nm = some dv → dv.safety = .safeDef
  hLit : StdLitPreludeOk bud env
  hNoLP : ∀ nm dv, lkenv.find? nm = some (.defnInfo dv) → lkExprNoLetProj dv.value
  hnm : NoMultiFieldStruct lkenv
  hnoEta : ∀ nm iv, lkenv.find? nm = some (.inductInfo iv) → iv.hasEta = false
  hQSync : BudQuotSynced bud env
  hEtaBud : BudEtaSynced bud env
  hNatOps : NatOpsEnvSoundCastB InBound bud env (fun _ _ _ _ _ _ => False)
  hRecWf : LkEnvRecWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv
  hProjAr : ProjArityOk env lkenv
  hKLink : ∀ {ivVal : LkInductiveVal} {decl : VInductDecl} {df : VDefEq},
    lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal) →
    decl.numParams = ivVal.numParams → (∀ d ∈ decl.allDefEqs, env.defeqs d) →
    decl.kDefEq? = some df →
    ∃ it, decl.types = [it] ∧ it.name = lkNameToVName ivVal.toConstantVal.name
  hNoEtaEnv : ∀ {decl : VInductDecl} {df : VDefEq},
    (∀ d ∈ decl.allDefEqs, env.defeqs d) → decl.structEtaDefEq? = some df → False
  hDModel : DEnvModel Hsem bud env Msem
  hSpineWf : WhnfRecSpineMetaCastBWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v
  hBetaOneWf : BetaOneSoundCastBWf InBound bud env (fun _ _ _ _ _ _ => False) v
  hSuccArgWf : ∀ {U v0 Γ a A},
    (∀ i, 1 ≤ v0 i) →
    CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ →
    HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ (.app vNatSucc a) A →
    HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v0 Γ a (.const vNameNat [])
  h13Wf : CastBTypeTo13Wf InBound bud env (fun _ _ _ _ _ _ => False) v
  hUninhWfB : StrengthenLcUninhWfB InBound bud env lkenv v

/-- **Zero-Residual Master Discharge of `SfMetaIndWfMetaBundleB`** directly from `SfMetaIndState`
+ `CrMetaBaseWfB` + `GEnvModel` + `DefEqsSynInvB` (ZERO `hStr2` residual, composes directly with
`crMetaBaseWfB_of_gEnvModel` at finite `Sort 0..8` `boundedHierarchy8`!). -/
theorem sfMetaIndState_to_wfMetaBundleB_of_crMetaBaseWfB
    {InBound Hsem budSub bud env lkenv Msem v}
    (S : SfMetaIndState InBound Hsem budSub bud env (fun _ _ _ _ _ _ => False) lkenv Msem)
    (hvPos : ∀ i, 1 ≤ v i)
    (hMG : ∀ U, ∃ M, GEnvModel Hsem bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env)
    (hnm : NoMultiFieldStruct lkenv) (hNZI : NoZeroIndexOneCtor lkenv)
    (hnoEta : ∀ nm iv, lkenv.find? nm = some (.inductInfo iv) → iv.hasEta = false)
    (hKLink : ∀ {ivVal : LkInductiveVal} {decl : VInductDecl} {df : VDefEq},
      lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal) →
      decl.numParams = ivVal.numParams → (∀ d ∈ decl.allDefEqs, env.defeqs d) →
      decl.kDefEq? = some df →
      ∃ it, decl.types = [it] ∧ it.name = lkNameToVName ivVal.toConstantVal.name)
    (hNoEtaEnv : ∀ {decl : VInductDecl} {df : VDefEq},
      (∀ d ∈ decl.allDefEqs, env.defeqs d) → decl.structEtaDefEq? = some df → False)
    (hCrB : ∀ v0, (∀ i, 1 ≤ v0 i) → CrMetaBaseWfB InBound bud env v0) :
    SfMetaIndWfMetaBundleB InBound budSub bud env lkenv v Hsem Msem where
  hIB := S.hIB
  htrEnv := S.to_trEnvCastB
  hPi := S.hPi
  hApp := S.hApp
  hConst := S.hConst
  hSort := S.hSort
  hLam := S.hLam
  hLam13 := S.hLam13
  hDefnBud := S.hDefnBud
  hTrEnv' := S.hTrEnv'
  hSafe := S.hSafe
  hLit := S.hLit
  hNoLP := S.hNoLP
  hnm := hnm
  hnoEta := hnoEta
  hQSync := S.hQSync
  hEtaBud := S.hEtaBud
  hNatOps := S.hNatOps
  hRecWf := S.hRecWf.to_lkEnvRecWf
  hProjAr := S.to_projArityOk
  hKLink := hKLink
  hNoEtaEnv := hNoEtaEnv
  hDModel := S.hDModel
  hSpineWf := (hCrB v hvPos).to_whnfRecSpineWf Hsem S.hCl S.hApp S.hConst S.hLam S.hDModel
    S.hRecWf.to_lkEnvRecWf hNZI
  hBetaOneWf := (hCrB v hvPos).to_betaOneWf S.hCl S.hApp S.hLam
  hSuccArgWf := fun {_ v0 _ _ _} hv0 hWf h =>
    (hCrB v0 hv0).to_succArgWf S.hCl S.hApp S.hConst S.hLit.1 hWf h
  h13Wf := (hCrB v hvPos).to_castBTypeTo13Wf
  hUninhWfB := fun hwf hnp hlc htr hT =>
    strengthenLcUninhWf_trExprSB_noProj_of_gEnvModel Hsem S.hCl hvPos hMG hSyn hwf hnp hlc htr hT

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 vNameBadA
#assert_std3 vBadTrue
#assert_std3 vBadTrueProof
#assert_std3 vBadDf
#assert_std3 envBadHStr2
#assert_std3 envBadHStr2_closed
#assert_std3 envBadHStr2_envModel
#assert_std3 envBadHStr2_hasTypeB_in_ext
#assert_std3 envBadHStr2_not_hasTypeB_empty
#assert_std3 obstruct_hStr2_arbitrary_closed_bounded8
#assert_std3 obstruct_hStr2_arbitrary_closed_unbounded13
#assert_std3 vLevel9
#assert_std3 vFalseH
#assert_std3 obstruct_unbounded13_not_in_bounded8
#assert_std3 ctxWfB_to_ctxWf13
#assert_std3 CrMetaBaseWfB
#assert_std3 crMetaBaseWfB_of_gEnvModel
#assert_std3 crMetaBaseWf_of_crMetaBaseWfB
#assert_std3 CrMetaBaseWfB.to_castBTypeTo13Wf
#assert_std3 CrMetaBaseWfB.to_piDomTransferWf
#assert_std3 CrMetaBaseWfB.ctxWfCastB_to_ctxWf13
#assert_std3 CrMetaBaseWfB.pi_sort_disj_of_dEnvModel
#assert_std3 CrMetaBaseWfB.to_succArgWf
#assert_std3 CrMetaBaseWfB.to_betaOneWf
#assert_std3 CrMetaBaseWfB.to_whnfRecSpineWf
#assert_std3 StrengthenLcUninhWfB
#assert_std3 SfMetaIndWfMetaBundleB
#assert_std3 sfMetaIndState_to_wfMetaBundleB_of_crMetaBaseWfB

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Bounds
