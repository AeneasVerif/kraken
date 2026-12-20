/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
public import LeanQbe.T.Logic.FrameCalc.WnfTactics
public import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Composable Inductive `GEnvModel` + `DefEqsSynInvB` Base State & Tag Toolkit
(`SingleFile/UnivGEnvIndBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) core composable inductive invariant for
constructing `GEnvModel` + `DefEqsSynInvB` + name-tagged non-overlapping head separation
(`hPiInd`, `hSortInd`, `hQuotInj`, `hIndInj`) across arbitrary declaration chains:

1. **`AmbientExt` & `GEnvModelOn`**: ambient future-proof glued model on a prefix `env` evaluated
   inside any closed super-environment `(budA, envA)` agreeing with `(bud, env)` on `env`'s
   constants and defeqs — automatically preserved under fresh constant updates (`update_fresh`)
   and collapsing directly to `GEnvModel H bud env U v M` at `(budA, envA) = (bud, env)`.
2. **Name-Tagged Kripke Signature Toolkit (`gIndTagSet`, `gIndTag`, `gTaggedNeut`,
   `gTaggedDataType`)**: packs `(nm, ls, argSyns)` into a single `H.powerset (encBaseW H)`
   subset with tag kind `3` (living in `gTagPool0 H` for BOTH `Prop` and `Type u`!), giving
   uniform disjointness from `gSort` (tag `0`) and `gPi` (tag `1`) PLUS full injectivity on
   universe levels and every parameter/index Kripke syntax predicate.
3. **`GTagSpec` & `GEnvIndState`**: composable inductive invariant bundling `env.Closed`,
   `EnvUsesOnlyDeclared`, `DefEqsSynInvB`, `DefEqsLamInvCastB`, and ambient-parametric
   `GEnvModelOn` + `GTagSpec`, plus direct projections to `GEnvModel`, `hPiInd`, `hSortInd`,
   `hQuotInj`, `hIndInj`, and the base case `gEnvIndState_empty` for `VEnv.empty`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndBase

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
open scoped LeanQbe.T.BvHom

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivGEnvIndBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. Ambient Extension `AmbientExt` & Prefix Glued Model `GEnvModelOn` -/

/-- Ambient extension relation `(bud, env) ⊑ (budA, envA)`: `envA` is a closed super-environment
of `env` whose budget agrees with `bud` on every constant and defeq belonging to `env`. -/
structure AmbientExt (bud : VBudget) (env : Spec.VEnv)
    (budA : VBudget) (envA : Spec.VEnv) : Prop where
  env_le : env.LE envA
  envA_closed : envA.Closed
  const_iff : ∀ c ci us, env.constants c = some ci → (budA.okConst c us ↔ bud.okConst c us)
  defeq_iff : ∀ df us, env.defeqs df → (budA.okDefEq df us ↔ bud.okDefEq df us)

theorem AmbientExt.refl {bud : VBudget} {env : Spec.VEnv} (hcl : env.Closed) :
    AmbientExt bud env bud env where
  env_le := Spec.VEnv.le_refl env
  envA_closed := hcl
  const_iff := fun _ _ _ _ => Iff.rfl
  defeq_iff := fun _ _ _ => Iff.rfl

theorem AmbientExt.trans {bud0 bud1 budA : VBudget} {env0 env1 envA : Spec.VEnv}
    (hle : env0.LE env1)
    (hC : ∀ c ci us, env0.constants c = some ci → (bud1.okConst c us ↔ bud0.okConst c us))
    (hD : ∀ df us, env0.defeqs df → (bud1.okDefEq df us ↔ bud0.okDefEq df us))
    (h1A : AmbientExt bud1 env1 budA envA) :
    AmbientExt bud0 env0 budA envA where
  env_le := Spec.VEnv.le_trans hle h1A.env_le
  envA_closed := h1A.envA_closed
  const_iff := fun c ci us hc => (h1A.const_iff c ci us (hle.1 c ci hc)).trans (hC c ci us hc)
  defeq_iff := fun df us hd => (h1A.defeq_iff df us (hle.2 df hd)).trans (hD df us hd)

theorem isDefEqB_mono_ambient {InBound : Nat → Prop} {bud budA : VBudget}
    {env envA : Spec.VEnv} {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 T : VExpr}
    (hAmb : AmbientExt bud env budA envA)
    (h : IsDefEqB InBound bud env U v Γ e1 e2 T) :
    IsDefEqB InBound budA envA U v Γ e1 e2 T := by
  induction h with
  | bvar hl => exact .bvar hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 heq hB => exact .sortDF h1 h2 heq hB
  | constDF hc hl1 hl2 hwf1 hwf2 heq hok =>
    exact .constDF (hAmb.env_le.1 _ _ hc) hl1 hl2 hwf1 hwf2 heq
      ((hAmb.const_iff _ _ _ hc).mpr hok)
  | appDF _ _ ih1 ih2 => exact .appDF ih1 ih2
  | lamDF hB _ _ ih1 ih2 => exact .lamDF hB ih1 ih2
  | forallEDF hB1 hB2 _ _ ih1 ih2 => exact .forallEDF hB1 hB2 ih1 ih2
  | defeq hB _ _ ih1 ih2 => exact .defeq hB ih1 ih2
  | beta hB _ _ _ ih1 ih2 ih3 => exact .beta hB ih1 ih2 ih3
  | eta hB _ _ ih1 ih2 => exact .eta hB ih1 ih2
  | proofIrrel _ _ _ ih1 ih2 ih3 => exact .proofIrrel ih1 ih2 ih3
  | extra hd hlen hwf hok =>
    exact .extra (hAmb.env_le.2 _ hd) hlen hwf ((hAmb.defeq_iff _ _ hd).mpr hok)

theorem hasTypeB_mono_ambient {InBound : Nat → Prop} {bud budA : VBudget}
    {env envA : Spec.VEnv} {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e T : VExpr}
    (hAmb : AmbientExt bud env budA envA)
    (h : HasTypeB InBound bud env U v Γ e T) :
    HasTypeB InBound budA envA U v Γ e T :=
  isDefEqB_mono_ambient hAmb h

theorem ctxWfB_mono_ambient {InBound : Nat → Prop} {bud budA : VBudget}
    {env envA : Spec.VEnv} {U : Nat} {v : Nat → Nat} {Γ : List VExpr}
    (hAmb : AmbientExt bud env budA envA)
    (h : CtxWfB InBound bud env U v Γ) :
    CtxWfB InBound budA envA U v Γ := by
  induction h with
  | nil => exact .nil
  | cons _ hB hA ih => exact .cons ih hB (hasTypeB_mono_ambient hAmb hA)

theorem isDefEqCastB_mono_ambient {InBound : Nat → Prop} {bud budA : VBudget}
    {env envA : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 T : VExpr}
    (hAmb : AmbientExt bud env budA envA)
    (h : IsDefEqCastB InBound bud env oc U v Γ e1 e2 T) :
    IsDefEqCastB InBound budA envA oc U v Γ e1 e2 T := by
  refine isDefEqCastB_mono_env hAmb.env_le ?_ ?_ (fun h => h) h
  · intro c us hne hok
    cases hc : env.constants c with
    | none => exact False.elim (hne hc)
    | some ci => exact (hAmb.const_iff c ci us hc).mpr hok
  · intro df us hd hok
    exact (hAmb.defeq_iff df us hd).mpr hok

/-- Partial glued environment model covering the constants and defeqs of prefix `env`, evaluated
inside ambient `(budA, envA)`. At `(budA, envA) = (bud, env)` this coincides identically with
`GEnvModel H bud env U v M`. -/
structure GEnvModelOn {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (budA : VBudget) (envA env : Spec.VEnv) (U : Nat) (v : Nat → Nat)
    (M : VName → List VLevel → H.Val) : Prop where
  const_congr : ∀ {c ci ls1 ls2},
    env.constants c = some ci →
    ls1.length = ci.uvars → ls2.length = ci.uvars →
    (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) →
    VLevel.ListEquiv ls1 ls2 →
    budA.okConst c (ls1.map (VLevel.eval v)) →
    M c ls1 = M c ls2
  const_ok : ∀ {c ci ls},
    env.constants c = some ci →
    ls.length = ci.uvars →
    (∀ l ∈ ls, l.WF U) →
    budA.okConst c (ls.map (VLevel.eval v)) →
    (∃ u, u.WF U ∧ InBound (u.eval v) ∧
      H.mem (gEval H budA envA U v M [] (ci.type.instL ls)) (gSortCar H budA envA U v u)) ∧
    GTypeSem H budA envA U v M [] (ci.type.instL ls) ∧
    H.mem (M c ls) (gEffCar H budA envA U v (gEval H budA envA U v M [] (ci.type.instL ls))) ∧
    (∀ Δ, gSpineSyn H budA envA U v M [] (ci.type.instL ls) Δ []) ∧
    (∀ Δ, gEffRel H budA envA U v (gEval H budA envA U v M [] (ci.type.instL ls)) (M c ls) Δ
      (.const c ls))
  defeq_ok : ∀ {df ls},
    env.defeqs df →
    ls.length = df.uvars →
    (∀ l ∈ ls, l.WF U) →
    budA.okDefEq df (ls.map (VLevel.eval v)) →
    gEval H budA envA U v M [] (df.lhs.instL ls) =
      gEval H budA envA U v M [] (df.rhs.instL ls) ∧
    (∃ u, u.WF U ∧ InBound (u.eval v) ∧
      H.mem (gEval H budA envA U v M [] (df.type.instL ls)) (gSortCar H budA envA U v u)) ∧
    GTypeSem H budA envA U v M [] (df.type.instL ls) ∧
    H.mem (gEval H budA envA U v M [] (df.lhs.instL ls))
      (gEffCar H budA envA U v (gEval H budA envA U v M [] (df.type.instL ls))) ∧
    (∀ l, l.WF U → InBound (l.eval v) →
      H.mem (gEval H budA envA U v M [] (df.lhs.instL ls)) (gSortCar H budA envA U v l) →
      GTypeSem H budA envA U v M [] (df.lhs.instL ls) ∧
      GTypeSem H budA envA U v M [] (df.rhs.instL ls)) ∧
    (∀ A B, df.lhs.instL ls = .forallE A B →
      ∀ Δ, gSpineSyn H budA envA U v M [] (df.lhs.instL ls) Δ []) ∧
    (∀ A B, df.rhs.instL ls = .forallE A B →
      ∀ Δ, gSpineSyn H budA envA U v M [] (df.rhs.instL ls) Δ []) ∧
    (∀ Δ, gSpineSyn H budA envA U v M [] (df.type.instL ls) Δ []) ∧
    (∀ Δ, gEffRel H budA envA U v (gEval H budA envA U v M [] (df.type.instL ls))
      (gEval H budA envA U v M [] (df.lhs.instL ls)) Δ (df.lhs.instL ls)) ∧
    (∀ Δ, gEffRel H budA envA U v (gEval H budA envA U v M [] (df.type.instL ls))
      (gEval H budA envA U v M [] (df.rhs.instL ls)) Δ (df.rhs.instL ls))

theorem GEnvModelOn.to_gEnvModel {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat} {M : VName → List VLevel → H.Val}
    (h : GEnvModelOn H bud env env U v M) :
    GEnvModel H bud env U v M :=
  ⟨h.const_congr, h.const_ok, h.defeq_ok⟩

theorem GEnvModelOn.of_gEnvModel {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat} {M : VName → List VLevel → H.Val}
    (h : GEnvModel H bud env U v M) :
    GEnvModelOn H bud env env U v M :=
  ⟨h.const_congr, h.const_ok, h.defeq_ok⟩

theorem vExpr_hasConst_instL (p : VName → Bool) (ls : List VLevel) :
    ∀ e : VExpr, (e.instL ls).hasConst p = e.hasConst p
  | .bvar _ | .sort _ | .const _ _ => rfl
  | .app f a | .lam f a | .forallE f a => by
    simp [VExpr.instL, VExpr.hasConst, vExpr_hasConst_instL p ls f, vExpr_hasConst_instL p ls a]

theorem gEval_congr_M {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (budA : VBudget) (envA : Spec.VEnv) (U : Nat) (v : Nat → Nat)
    {M1 M2 : VName → List VLevel → H.Val} {p : VName → Bool}
    (hM : ∀ c ls, p c = false → M1 c ls = M2 c ls) :
    ∀ (e : VExpr) (ρ : List H.Val), e.hasConst p = false →
      gEval H budA envA U v M1 ρ e = gEval H budA envA U v M2 ρ e
  | .bvar _, _, _ | .sort _, _, _ => rfl
  | .const c ls, _, hc => hM c ls hc
  | .app f a, ρ, hc => by
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hc
    simp only [gEval, gEval_congr_M H budA envA U v hM f ρ hc.1,
      gEval_congr_M H budA envA U v hM a ρ hc.2]
  | .lam A b, ρ, hc => by
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hc
    simp only [gEval, gEval_congr_M H budA envA U v hM A ρ hc.1]
    exact gLam_congr H budA envA U v fun x _ =>
      gEval_congr_M H budA envA U v hM b (x :: ρ) hc.2
  | .forallE A B, ρ, hc => by
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hc
    simp only [gEval, gEval_congr_M H budA envA U v hM A ρ hc.1]
    exact gPi_congr H budA envA U v fun x _ =>
      gEval_congr_M H budA envA U v hM B (x :: ρ) hc.2

theorem gTypeSem_congr_M {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (budA : VBudget) (envA : Spec.VEnv) (U : Nat) (v : Nat → Nat)
    {M1 M2 : VName → List VLevel → H.Val} {p : VName → Bool}
    (hM : ∀ c ls, p c = false → M1 c ls = M2 c ls) :
    ∀ (e : VExpr) (ρ : List H.Val), e.hasConst p = false →
      (GTypeSem H budA envA U v M1 ρ e ↔ GTypeSem H budA envA U v M2 ρ e)
  | .forallE A B, ρ, hc => by
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hc
    simp only [GTypeSem, gEval_congr_M H budA envA U v hM A ρ hc.1]
    constructor
    · rintro ⟨u, hwu, hBu, hAm, hB⟩
      exact ⟨u, hwu, hBu, hAm, fun x hx =>
        (gTypeSem_congr_M H budA envA U v hM B (x :: ρ) hc.2).mp (hB x hx)⟩
    · rintro ⟨u, hwu, hBu, hAm, hB⟩
      exact ⟨u, hwu, hBu, hAm, fun x hx =>
        (gTypeSem_congr_M H budA envA U v hM B (x :: ρ) hc.2).mpr (hB x hx)⟩
  | .sort _, _, _ => Iff.rfl
  | .bvar _, ρ, hc | .const _ _, ρ, hc | .app _ _, ρ, hc | .lam _ _, ρ, hc => by
    simp only [GTypeSem, gEval_congr_M H budA envA U v hM _ ρ hc]

theorem gSpineSyn_congr_M {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (budA : VBudget) (envA : Spec.VEnv) (U : Nat) (v : Nat → Nat)
    {M1 M2 : VName → List VLevel → H.Val} {p : VName → Bool}
    (hM : ∀ c ls, p c = false → M1 c ls = M2 c ls) :
    ∀ (e : VExpr) (ρ : List H.Val) (Δ σ : List VExpr), e.hasConst p = false →
      (gSpineSyn H budA envA U v M1 ρ e Δ σ ↔ gSpineSyn H budA envA U v M2 ρ e Δ σ)
  | .forallE A B, ρ, Δ, σ, hc => by
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hc
    have hA := gEval_congr_M H budA envA U v hM A ρ hc.1
    have hAB := gEval_congr_M H budA envA U v hM (.forallE A B) ρ
      (by simp [VExpr.hasConst, hc.1, hc.2])
    simp only [gSpineSyn, hA, hAB]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun pre Δ' x ea hcc hx hea =>
        (gSpineSyn_congr_M H budA envA U v hM B (x :: ρ) Δ'
          (ea :: σ.map (·.liftN pre.length 0)) hc.2).mp (h3 pre Δ' x ea hcc hx hea)⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun pre Δ' x ea hcc hx hea =>
        (gSpineSyn_congr_M H budA envA U v hM B (x :: ρ) Δ'
          (ea :: σ.map (·.liftN pre.length 0)) hc.2).mpr (h3 pre Δ' x ea hcc hx hea)⟩
  | .bvar _, ρ, Δ, σ, hc | .sort _, ρ, Δ, σ, hc | .const _ _, ρ, Δ, σ, hc
  | .app _ _, ρ, Δ, σ, hc | .lam _ _, ρ, Δ, σ, hc => by
    simp only [gSpineSyn, gEval_congr_M H budA envA U v hM _ ρ hc]

/-- Updating `M` on fresh constants (`env.constants c = none`) automatically preserves
`GEnvModelOn H budA envA env U v M` whenever `EnvUsesOnlyDeclared env`! -/
theorem GEnvModelOn.update_fresh {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {budA : VBudget} {envA env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {M M' : VName → List VLevel → H.Val}
    (hUses : EnvUsesOnlyDeclared env)
    (hAgree : ∀ c ci, env.constants c = some ci → ∀ ls, M' c ls = M c ls)
    (hM : GEnvModelOn H budA envA env U v M) :
    GEnvModelOn H budA envA env U v M' := by
  have hP : ∀ c ls, (env.constants c).isNone = false → M' c ls = M c ls := by
    intro c ls h
    cases hc : env.constants c with
    | none => simp [hc] at h
    | some ci => exact hAgree c ci hc ls
  refine ⟨?_, ?_, ?_⟩
  · intro c ci ls1 ls2 hc h1 h2 hw1 hw2 heq hok
    rw [hAgree c ci hc ls1, hAgree c ci hc ls2]
    exact hM.const_congr hc h1 h2 hw1 hw2 heq hok
  · intro c ci ls hc hlen hwf hok
    have hTyU : (ci.type.instL ls).hasConst (fun n => (env.constants n).isNone) = false := by
      rw [vExpr_hasConst_instL]; exact hUses.1 c ci hc
    have hEv := gEval_congr_M H budA envA U v hP (ci.type.instL ls) [] hTyU
    have hGT := gTypeSem_congr_M H budA envA U v hP (ci.type.instL ls) [] hTyU
    have hSp := fun Δ => gSpineSyn_congr_M H budA envA U v hP (ci.type.instL ls) [] Δ [] hTyU
    obtain ⟨h1, h2, h3, h4, h5⟩ := hM.const_ok hc hlen hwf hok
    rw [hAgree c ci hc ls, hEv]
    exact ⟨h1, hGT.mpr h2, h3, fun Δ => (hSp Δ).mpr (h4 Δ), h5⟩
  · intro df ls hd hlen hwf hok
    have hLhsU : (df.lhs.instL ls).hasConst (fun n => (env.constants n).isNone) = false := by
      rw [vExpr_hasConst_instL]; exact (hUses.2 df hd).1
    have hRhsU : (df.rhs.instL ls).hasConst (fun n => (env.constants n).isNone) = false := by
      rw [vExpr_hasConst_instL]; exact (hUses.2 df hd).2.1
    have hTyU : (df.type.instL ls).hasConst (fun n => (env.constants n).isNone) = false := by
      rw [vExpr_hasConst_instL]; exact (hUses.2 df hd).2.2
    have hEvL := gEval_congr_M H budA envA U v hP (df.lhs.instL ls) [] hLhsU
    have hEvR := gEval_congr_M H budA envA U v hP (df.rhs.instL ls) [] hRhsU
    have hEvT := gEval_congr_M H budA envA U v hP (df.type.instL ls) [] hTyU
    have hGTL := gTypeSem_congr_M H budA envA U v hP (df.lhs.instL ls) [] hLhsU
    have hGTR := gTypeSem_congr_M H budA envA U v hP (df.rhs.instL ls) [] hRhsU
    have hGTT := gTypeSem_congr_M H budA envA U v hP (df.type.instL ls) [] hTyU
    have hSpL := fun Δ => gSpineSyn_congr_M H budA envA U v hP (df.lhs.instL ls) [] Δ [] hLhsU
    have hSpR := fun Δ => gSpineSyn_congr_M H budA envA U v hP (df.rhs.instL ls) [] Δ [] hRhsU
    have hSpT := fun Δ => gSpineSyn_congr_M H budA envA U v hP (df.type.instL ls) [] Δ [] hTyU
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hM.defeq_ok hd hlen hwf hok
    rw [hEvL, hEvR, hEvT]
    refine ⟨h1, h2, hGTT.mpr h3, h4, fun l hwl hBl hmem => ?_,
      fun A B heq Δ => (hSpL Δ).mpr (h6 A B heq Δ),
      fun A B heq Δ => (hSpR Δ).mpr (h7 A B heq Δ),
      fun Δ => (hSpT Δ).mpr (h8 Δ), h9, h10⟩
    obtain ⟨h5a, h5b⟩ := h5 l hwl hBl hmem
    exact ⟨hGTL.mpr h5a, hGTR.mpr h5b⟩

/-! ## 2. Name-Tagged Kripke Signatures (`gIndTag`) & Reusable Glued Type Constructors -/

/-- Injectively embed `Nat` into `VLevel` (`n ↦ succ^n zero`) for Kripke tag slot indexing. -/
@[expose] def natToVLevel : Nat → VLevel
  | 0 => .zero
  | n + 1 => .succ (natToVLevel n)

theorem natToVLevel_inj : ∀ {m n : Nat}, natToVLevel m = natToVLevel n → m = n
  | 0, 0, _ => rfl
  | m + 1, n + 1, h => by injection h with h'; exact congrArg Nat.succ (natToVLevel_inj h')

/-- Semantic iterated `gApp` corresponding to `VExpr.apps`. -/
@[expose] noncomputable def gApps {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (f : H.Val) (args : List H.Val) : H.Val :=
  args.foldl (gApp H) f

theorem gApps_nil {InBound : Nat → Prop} (H : SemHierarchy InBound) (f : H.Val) :
    gApps H f [] = f := rfl

theorem gApps_cons {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (f a : H.Val) (as : List H.Val) :
    gApps H f (a :: as) = gApps H (gApp H f a) as := rfl

theorem gApps_append {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (f : H.Val) (as bs : List H.Val) :
    gApps H f (as ++ bs) = gApps H (gApps H f as) bs := by
  simp [gApps, List.foldl_append]

theorem gEval_apps {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)
    (M : VName → List VLevel → H.Val) (ρ : List H.Val) :
    ∀ (f : VExpr) (args : List VExpr),
      gEval H bud env U v M ρ (VExpr.apps f args) =
        gApps H (gEval H bud env U v M ρ f) (args.map (gEval H bud env U v M ρ))
  | _, [] => rfl
  | f, a :: as => by
    have h1 := gEval_apps H bud env U v M ρ (.app f a) as
    simpa [VExpr.apps, gApps, gEval] using h1

section TagToolkitSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound)

/-- Tagged Kripke signature subset in `H.powerset (encBaseW H)` uniquely encoding a head name
`nm`, universe-level equivalence class `ls`, and indexed argument Kripke syntax predicates
`argSyns`. -/
@[expose] noncomputable def gIndTagSet (nm : VName) (ls : List VLevel)
    (argSyns : List (List VExpr → VExpr → Prop)) : H.Val :=
  encKSet H fun Δ e =>
    (Δ = [] ∧ ∃ ls', VLevel.ListEquiv ls ls' ∧ e = .const nm ls') ∨
    ∃ (i : Nat) (hi : i < argSyns.length) (Δ' : List VExpr),
      Δ = .sort (natToVLevel i) :: Δ' ∧ (argSyns[i]'hi) Δ' e

/-- Universal tag-kind-3 glued type tag (`H.pair (H.natVal 3) (gIndTagSet ...)`): lives in
`gTagPool0 H` (hence usable at BOTH `Prop` and `Type u`!), disjoint from `gSort` (tag `0`),
`gPi` (tag `1`), and `gNeut` (tag `2`), and injective in `(nm, ls, argSyns)`! -/
@[expose] noncomputable def gIndTag (nm : VName) (ls : List VLevel)
    (argSyns : List (List VExpr → VExpr → Prop)) : H.Val :=
  H.pair (H.natVal 3) (gIndTagSet H nm ls argSyns)

theorem gIndTagSet_mem_powerset (nm : VName) (ls : List VLevel)
    (argSyns : List (List VExpr → VExpr → Prop)) :
    H.mem (gIndTagSet H nm ls argSyns) (H.powerset (encBaseW H)) :=
  encKSet_mem_powerset H _

theorem gIndTag_mem_gTagPool0 (nm : VName) (ls : List VLevel)
    (argSyns : List (List VExpr → VExpr → Prop)) :
    H.mem (gIndTag H nm ls argSyns) (gTagPool0 H) := by
  unfold gTagPool0 gIndTag
  rw [mem_gUnion_iff]; right; rw [mem_gUnion_iff]; right; rw [H.mem_image]
  exact ⟨gIndTagSet H nm ls argSyns, gIndTagSet_mem_powerset H nm ls argSyns, rfl⟩

theorem gIndTag_mem_U1 (nm : VName) (ls : List VLevel)
    (argSyns : List (List VExpr → VExpr → Prop)) :
    H.mem (gIndTag H nm ls argSyns) (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
  (H.groth_U 1 (Nat.le_refl 1) H.inBound_one).1 _ _
    (gIndTag_mem_gTagPool0 H nm ls argSyns) (gTagPool0_mem_U1 H)

theorem gIndTag_fst (nm : VName) (ls : List VLevel)
    (argSyns : List (List VExpr → VExpr → Prop)) :
    H.fst (gIndTag H nm ls argSyns) = H.natVal 3 :=
  H.fst_pair _ _

theorem gIndTag_congr_lvl {nm : VName} {ls1 ls2 : List VLevel}
    (heq : VLevel.ListEquiv ls1 ls2) (argSyns : List (List VExpr → VExpr → Prop)) :
    gIndTag H nm ls1 argSyns = gIndTag H nm ls2 argSyns := by
  unfold gIndTag gIndTagSet; congr 1
  apply encKSet_ext H; intro Δ e; constructor
  · rintro (⟨rfl, ls', h1, rfl⟩ | h2)
    · exact Or.inl ⟨rfl, ls', VLevel.listEquiv_trans (VLevel.listEquiv_symm heq) h1, rfl⟩
    · exact Or.inr h2
  · rintro (⟨rfl, ls', h1, rfl⟩ | h2)
    · exact Or.inl ⟨rfl, ls', VLevel.listEquiv_trans heq h1, rfl⟩
    · exact Or.inr h2

theorem gIndTag_inj {nm1 nm2 : VName} {ls1 ls2 : List VLevel}
    {sy1 sy2 : List (List VExpr → VExpr → Prop)}
    (h : gIndTag H nm1 ls1 sy1 = gIndTag H nm2 ls2 sy2) :
    nm1 = nm2 ∧ VLevel.ListEquiv ls1 ls2 ∧
    (∀ (i : Nat) (h1 : i < sy1.length) (h2 : i < sy2.length), sy1[i]'h1 = sy2[i]'h2) := by
  have hSet : gIndTagSet H nm1 ls1 sy1 = gIndTagSet H nm2 ls2 sy2 := (H.pair_inj h).2
  have hHead : decKSet H (gIndTagSet H nm1 ls1 sy1) [] (.const nm1 ls1) := by
    rw [gIndTagSet, decKSet_encKSet]; exact Or.inl ⟨rfl, ls1, VLevel.listEquiv_refl ls1, rfl⟩
  rw [hSet, gIndTagSet, decKSet_encKSet] at hHead
  rcases hHead with ⟨_, ls', h21, hEqC⟩ | ⟨_, _, _, hNil, _⟩
  · injection hEqC with hNm hLs; subst hLs
    refine ⟨hNm, VLevel.listEquiv_symm h21, fun i h1 h2 => ?_⟩
    funext Δ e; apply propext
    have hSlot := congrArg (fun s => decKSet H s (.sort (natToVLevel i) :: Δ) e) hSet
    simp only [gIndTagSet, decKSet_encKSet] at hSlot
    constructor
    · intro hp
      have hL := (hSlot.mp (Or.inr ⟨i, h1, Δ, rfl, hp⟩))
      rcases hL with ⟨hNil, _⟩ | ⟨j, hj, Δ', hCons, hp2⟩
      · cases hNil
      · injection hCons with hS hD; injection hS with hL'
        have hij := natToVLevel_inj hL'; subst hij; subst hD; exact hp2
    · intro hp
      have hR := (hSlot.mpr (Or.inr ⟨i, h2, Δ, rfl, hp⟩))
      rcases hR with ⟨hNil, _⟩ | ⟨j, hj, Δ', hCons, hp1⟩
      · cases hNil
      · injection hCons with hS hD; injection hS with hL'
        have hij := natToVLevel_inj hL'; subst hij; subst hD; exact hp1
  · cases hNil

theorem gTag_gSort_fst (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat) (l : VLevel) :
    H.fst (gTag H (gSort H bud env U v l)) = H.natVal 0 := by
  unfold gSort; dsimp only; rw [gTag_gType, H.fst_pair]

theorem gTag_gPi_fst (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)
    (S : H.Val) (F : H.Val → H.Val) :
    H.fst (gTag H (gPi H bud env U v S F)) = H.natVal 1 := by
  unfold gPi; dsimp only; split <;> rw [gTag_gType, H.fst_pair]

theorem gTag_gNeut_fst (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)
    (l : VLevel) (syn : H.Val) :
    H.fst (gTag H (gNeut H bud env U v l syn)) = H.natVal 2 := by
  unfold gNeut; dsimp only; split <;> rw [gTag_gType, H.fst_pair]

end TagToolkitSec

section TaggedTypesSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) (env : Spec.VEnv)
variable (U : Nat) (v : Nat → Nat)

/-- Shared neutral-term carrier `gNeutCar syn ⊆ gFallbackCar H` living in `H.U 1`. -/
@[expose] noncomputable def gNeutCar (syn : H.Val) : H.Val :=
  H.sep (fun x => ∃ φ, H.mem φ (H.powerset (encBaseW H)) ∧
    IsTmSyn InBound bud env U v (decKSet H syn) (decKSet H φ) ∧ x = gData H φ)
    (gFallbackCar H)

/-- Reusable glued non-`Prop` data-type constructor whose carrier is `ctorCar ∪ gNeutCar syn`
(with `ctorCar` disjoint from `H.empty` and `gData H _`). Passing `ctorCar := H.empty` recovers
a tagged neutral type at any non-zero level! -/
@[expose] noncomputable def gTaggedDataType (l : VLevel) (tag syn ctorCar : H.Val)
    (ctorRel : H.Val → H.Val) : H.Val :=
  let lvl := encLvlSet H fun l' => l.Equiv l'
  let pt0 := gData H (encKSet H fun _ _ => False)
  let car := gUnion H ctorCar (gNeutCar H bud env U v syn)
  gType H false tag lvl syn car
    (H.rawLam car fun x =>
      @dite _ (∃ φ, H.mem φ (H.powerset (encBaseW H)) ∧ x = gData H φ)
        (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => ctorRel x))
    (H.rawLam (H.powerset (encBaseW H)) fun φ =>
      @ite _ (IsTmSyn InBound bud env U v (decKSet H syn) (decKSet H φ))
        (Classical.propDecidable _) (gData H φ) pt0)
    pt0

theorem gTag_gTaggedDataType (l : VLevel) (tag syn ctorCar : H.Val) (ctorRel : H.Val → H.Val) :
    gTag H (gTaggedDataType H bud env U v l tag syn ctorCar ctorRel) = tag :=
  gTag_gType H ..

theorem gSyn_gTaggedDataType (l : VLevel) (tag syn ctorCar : H.Val) (ctorRel : H.Val → H.Val) :
    gSyn H (gTaggedDataType H bud env U v l tag syn ctorCar ctorRel) = syn :=
  gSyn_gType H ..

theorem isGTypeAt_gTaggedDataType {l : VLevel} {tag syn ctorCar : H.Val} {ctorRel : H.Val → H.Val}
    (hwf : l.WF U) (hnz : l.eval v ≠ 0) (hBl : InBound (l.eval v))
    (htagU1 : H.mem tag (H.U 1 (Nat.le_refl 1) H.inBound_one))
    (hsyn : H.mem syn (H.powerset (encBaseW H)))
    (hTy : IsTySyn InBound bud env U v l (decKSet H syn))
    (hCtorU : H.mem ctorCar (H.U (l.eval v) (Nat.pos_of_ne_zero hnz) hBl))
    (hCtorNoEmp : ¬ H.mem H.empty ctorCar)
    (hCtorNoData : ∀ x, H.mem x ctorCar → ∀ φ, x ≠ gData H φ)
    (hCtorRel : ∀ x, H.mem x ctorCar →
      H.mem (ctorRel x) (H.powerset (encBaseW H)) ∧
      IsTmSyn InBound bud env U v (decKSet H syn) (decKSet H (ctorRel x))) :
    let T := gTaggedDataType H bud env U v l tag syn ctorCar ctorRel
    IsGTypeAt H bud env U v l T ∧
    H.mem T (gSortCar H bud env U v l) := by
  have hge : 1 ≤ l.eval v := Nat.pos_of_ne_zero hnz
  have hG1 := H.groth_U 1 (Nat.le_refl 1) H.inBound_one
  have hGu := H.groth_U (l.eval v) hge hBl
  have hP1 := hG1.2.2.2.2.1 _ (encBaseW_mem_U1 H)
  have hPu : H.mem (H.powerset (encBaseW H)) (H.U (l.eval v) hge hBl) :=
    H.U_mono (Nat.le_refl 1) hge H.inBound_one hBl hP1
  have htagU : H.mem tag (H.U (l.eval v) hge hBl) :=
    H.U_mono (Nat.le_refl 1) hge H.inBound_one hBl htagU1
  have hsynU : H.mem syn (H.U (l.eval v) hge hBl) :=
    H.U_mono (Nat.le_refl 1) hge H.inBound_one hBl (hG1.1 _ _ hsyn hP1)
  have hlvlU : H.mem (encLvlSet H fun l' => l.Equiv l') (H.U (l.eval v) hge hBl) :=
    H.U_mono (Nat.le_refl 1) hge H.inBound_one hBl (encLvlSet_mem_U1 H _)
  let pt0 := gData H (encKSet H fun _ _ => False)
  let neutCar := gNeutCar H bud env U v syn
  let car := gUnion H ctorCar neutCar
  have hEmptyTm : IsTmSyn InBound bud env U v (decKSet H syn)
      (decKSet H (encKSet H fun _ _ => False)) := by
    have hEq : decKSet H (encKSet H fun _ _ => False) = (fun _ _ => False) := by
      funext Δ e; exact propext (decKSet_encKSet H _ Δ e)
    rw [hEq]; exact isTmSyn_empty InBound bud env U v _
  have hptNeut : H.mem pt0 neutCar := by
    dsimp only [neutCar, gNeutCar]
    rw [H.mem_sep]
    exact ⟨(mem_gFallbackCar_iff H).mpr ⟨_, encKSet_mem_powerset H _, rfl⟩,
      _, encKSet_mem_powerset H _, hEmptyTm, rfl⟩
  have hptMem : H.mem pt0 car := (mem_gUnion_iff H).mpr (Or.inr hptNeut)
  have hNeutU : H.mem neutCar (H.U (l.eval v) hge hBl) :=
    H.U_mono (Nat.le_refl 1) hge H.inBound_one hBl
      (hG1.2.2.2.2.2.1 _ _ (gFallbackCar_mem_U1 H))
  have hCarU : H.mem car (H.U (l.eval v) hge hBl) := gUnion_mem_U H hCtorU hNeutU
  have hptU : H.mem pt0 (H.U (l.eval v) hge hBl) := hGu.1 _ _ hptMem hCarU
  have hRelU : H.mem (H.rawLam car fun x =>
      @dite _ (∃ φ, H.mem φ (H.powerset (encBaseW H)) ∧ x = gData H φ)
        (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => ctorRel x))
      (H.U (l.eval v) hge hBl) := by
    refine hGu.rawLam_mem hCarU fun x hx => ?_
    rcases (mem_gUnion_iff H).mp hx with hxc | hxn
    · have hnd : ¬ ∃ φ, H.mem φ (H.powerset (encBaseW H)) ∧ x = gData H φ := by
        rintro ⟨φ, _, heq⟩; exact hCtorNoData x hxc φ heq
      rw [dite_eq_right hnd]; exact hGu.1 _ _ (hCtorRel x hxc).1 hPu
    · obtain ⟨_, φ, hφ, _, rfl⟩ := H.mem_sep.mp hxn
      have hex : ∃ ψ, H.mem ψ (H.powerset (encBaseW H)) ∧ gData H φ = gData H ψ := ⟨φ, hφ, rfl⟩
      rw [dite_eq_left hex]; exact hGu.1 _ _ (Classical.choose_spec hex).1 hPu
  have hReflU : H.mem (H.rawLam (H.powerset (encBaseW H)) fun φ =>
      @ite _ (IsTmSyn InBound bud env U v (decKSet H syn) (decKSet H φ))
        (Classical.propDecidable _) (gData H φ) pt0)
      (H.U (l.eval v) hge hBl) := by
    refine hGu.rawLam_mem hPu fun φ hφ => ?_
    by_cases hTm : IsTmSyn InBound bud env U v (decKSet H syn) (decKSet H φ)
    · rw [ite_eq_left hTm]
      exact H.U_mono (Nat.le_refl 1) hge H.inBound_one hBl
        (hG1.1 _ _ ((mem_gFallbackCar_iff H).mpr ⟨φ, hφ, rfl⟩) (gFallbackCar_mem_U1 H))
    · rw [ite_eq_right hTm]; exact hptU
  have hGt : IsGTypeAt H bud env U v l
      (gTaggedDataType H bud env U v l tag syn ctorCar ctorRel) := by
    refine ⟨hwf, false, tag, syn, car, _, _, pt0, rfl, htagU1, hsyn, hTy, hptMem,
      fun h => absurd h (by decide), ?_, ?_, ?_⟩
    · intro _
      refine ⟨hnz, fun hEmp => ?_⟩
      rcases (mem_gUnion_iff H).mp hEmp with hc | hn
      · exact hCtorNoEmp hc
      · obtain ⟨_, φ, _, _, hEq⟩ := H.mem_sep.mp hn; exact H.pair_ne_empty _ _ hEq.symm
    · intro x hx
      rw [H.rawApp_rawLam hx]
      rcases (mem_gUnion_iff H).mp hx with hxc | hxn
      · have hnd : ¬ ∃ φ, H.mem φ (H.powerset (encBaseW H)) ∧ x = gData H φ := by
          rintro ⟨φ, _, heq⟩; exact hCtorNoData x hxc φ heq
        rw [dite_eq_right hnd]; exact hCtorRel x hxc
      · obtain ⟨_, φ, hφ, hTm, rfl⟩ := H.mem_sep.mp hxn
        have hex : ∃ ψ, H.mem ψ (H.powerset (encBaseW H)) ∧ gData H φ = gData H ψ := ⟨φ, hφ, rfl⟩
        rw [dite_eq_left hex]
        rw [← gData_inj H (Classical.choose_spec hex).2]; exact ⟨hφ, hTm⟩
    · intro φ hφ
      rw [H.rawApp_rawLam hφ]
      by_cases hTm : IsTmSyn InBound bud env U v (decKSet H syn) (decKSet H φ)
      · rw [ite_eq_left hTm]
        have hmem : H.mem (gData H φ) car :=
          (mem_gUnion_iff H).mpr (Or.inr (H.mem_sep.mpr
            ⟨(mem_gFallbackCar_iff H).mpr ⟨φ, hφ, rfl⟩, φ, hφ, hTm, rfl⟩))
        refine ⟨hmem, fun _ Δ e he => ?_⟩
        rw [H.rawApp_rawLam hmem]
        have hex : ∃ ψ, H.mem ψ (H.powerset (encBaseW H)) ∧ gData H φ = gData H ψ := ⟨φ, hφ, rfl⟩
        rw [dite_eq_left hex]
        rwa [← gData_inj H (Classical.choose_spec hex).2]
      · rw [ite_eq_right hTm]; exact ⟨hptMem, fun h => absurd h hTm⟩
  exact ⟨hGt, (mem_gSortCar_pos_iff H bud env U v hnz hBl).mpr
    ⟨hGt, gType_mem_U H htagU hlvlU hsynU hCarU hRelU hReflU hptU,
      by unfold gTaggedDataType; dsimp only; rw [gCar_gType]; exact hCarU⟩⟩

theorem gEffCar_gTaggedDataType {l : VLevel} {tag syn ctorCar : H.Val} {ctorRel : H.Val → H.Val}
    (hGt : IsGTypeAt H bud env U v l (gTaggedDataType H bud env U v l tag syn ctorCar ctorRel))
    (hBl : InBound (l.eval v)) :
    gEffCar H bud env U v (gTaggedDataType H bud env U v l tag syn ctorCar ctorRel) =
      gUnion H ctorCar (gNeutCar H bud env U v syn) := by
  rw [gEffCar_of_isGType H bud env U v (Or.inl ⟨l, hBl, hGt⟩)]; exact gCar_gType H ..

theorem gEffRel_gTaggedDataType_ctor {l : VLevel} {tag syn ctorCar x : H.Val}
    {ctorRel : H.Val → H.Val}
    (hGt : IsGTypeAt H bud env U v l (gTaggedDataType H bud env U v l tag syn ctorCar ctorRel))
    (hBl : InBound (l.eval v))
    (hx : H.mem x ctorCar) (hNoData : ∀ φ, x ≠ gData H φ) {Δ e} :
    gEffRel H bud env U v (gTaggedDataType H bud env U v l tag syn ctorCar ctorRel) x Δ e ↔
      decKSet H (ctorRel x) Δ e := by
  rw [gEffRel_of_isGType H bud env U v (Or.inl ⟨l, hBl, hGt⟩)]
  unfold gTaggedDataType; dsimp only; rw [gRelMap_gType]
  have hxU : H.mem x (gUnion H ctorCar (gNeutCar H bud env U v syn)) :=
    (mem_gUnion_iff H).mpr (Or.inl hx)
  rw [H.rawApp_rawLam hxU]
  have hnd : ¬ ∃ φ, H.mem φ (H.powerset (encBaseW H)) ∧ x = gData H φ := by
    rintro ⟨φ, _, heq⟩; exact hNoData φ heq
  rw [dite_eq_right hnd]

/-- Generalized tagged neutral glued type (works uniformly at BOTH `Prop` and `Type u`!). -/
@[expose] noncomputable def gTaggedNeut (l : VLevel) (tag syn : H.Val) : H.Val :=
  if l.eval v = 0 then
    gType H true tag (encLvlSet H fun l' => l.Equiv l') syn (H.singleton H.empty)
      (H.rawLam (H.singleton H.empty) fun _ =>
        encKSet H fun Δ e => ∃ P, decKSet H syn Δ P ∧ HasTypeB InBound bud env U v Δ e P)
      (H.rawLam (H.powerset (encBaseW H)) fun _ => H.empty)
      H.empty
  else
    gTaggedDataType H bud env U v l tag syn H.empty (fun _ => H.empty)

theorem gTag_gTaggedNeut (l : VLevel) (tag syn : H.Val) :
    gTag H (gTaggedNeut H bud env U v l tag syn) = tag := by
  unfold gTaggedNeut; split
  · exact gTag_gType H ..
  · exact gTag_gTaggedDataType H ..

theorem gSyn_gTaggedNeut (l : VLevel) (tag syn : H.Val) :
    gSyn H (gTaggedNeut H bud env U v l tag syn) = syn := by
  unfold gTaggedNeut; split
  · exact gSyn_gType H ..
  · exact gSyn_gTaggedDataType H ..

theorem gTaggedNeut_congr_lvl {l1 l2 : VLevel} {tag syn : H.Val} (hl : l1.Equiv l2) :
    gTaggedNeut H bud env U v l1 tag syn = gTaggedNeut H bud env U v l2 tag syn := by
  have hlvl : encLvlSet H (fun l' => l1.Equiv l') = encLvlSet H (fun l' => l2.Equiv l') :=
    encLvlSet_ext H fun l' =>
      ⟨fun h1 => VLevel.equiv_trans (VLevel.equiv_symm hl) h1,
       fun h2 => VLevel.equiv_trans hl h2⟩
  unfold gTaggedNeut gTaggedDataType; dsimp only; rw [hl v, hlvl]

theorem gTaggedNeut_mem_gSortCar {l : VLevel} {tag syn : H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hwf : l.WF U) (hBl : InBound (l.eval v))
    (htagU1 : H.mem tag (H.U 1 (Nat.le_refl 1) H.inBound_one))
    (htag0 : l.eval v = 0 → H.mem tag (gTagPool0 H))
    (hsyn : H.mem syn (H.powerset (encBaseW H)))
    (hTy : IsTySyn InBound bud env U v l (decKSet H syn)) :
    H.mem (gTaggedNeut H bud env U v l tag syn) (gSortCar H bud env U v l) := by
  unfold gTaggedNeut
  by_cases hz : l.eval v = 0
  · rw [ite_eq_left hz]
    have hl0 : l.Equiv .zero := (vLevel_eval_eq_zero_iff_equiv_zero hvPos hwf).mp hz
    let Q := fun Δ e => ∃ P, decKSet H syn Δ P ∧ HasTypeB InBound bud env U v Δ e P
    have hQ : IsTmSyn InBound bud env U v (decKSet H syn) Q := by
      refine ⟨fun _ _ ⟨P, hP, he⟩ => ⟨P, hP, he⟩,
        fun Δ pre _ ⟨P, hP, he⟩ =>
          ⟨P.liftN pre.length 0, hTy.2.1 Δ pre P hP, IsDefEqB.weakenN (Δ := pre) hcl he⟩,
        fun Δ1 Δ2 _ hcc ⟨P, hP, he⟩ =>
          ⟨P, hTy.2.2.1 Δ1 Δ2 P hcc hP, isDefEqB_ctxConvB hcl hcc he⟩,
        fun Δ e1 e2 ⟨P1, hP1, he1⟩ ⟨P2, hP2, he2⟩ A hA =>
          .proofIrrel (((hTy.1 Δ A hA).congr_lvl hl0).to_isDefEqB trivial H.inBound_one)
            ((hTy.2.2.2.1 Δ P1 A hP1 hA).transfer_isDefEqB hBl he1)
            ((hTy.2.2.2.1 Δ P2 A hP2 hA).transfer_isDefEqB hBl he2),
        fun _ _ _ _ ⟨A, hA, h12⟩ => ⟨A, hA, IsDefEqB.refl_r h12⟩⟩
    have hQeq : decKSet H (encKSet H Q) = Q := by
      funext Δ e; exact propext (decKSet_encKSet H Q Δ e)
    refine (mem_gSortCar_zero_iff H bud env U v hz).mpr
      ⟨hwf, true, tag, syn, H.singleton H.empty, _, _, H.empty, rfl, htagU1, hsyn, hTy,
        H.mem_singleton.mpr rfl, fun _ => ⟨hz, htag0 hz, rfl, ?_, rfl, rfl⟩,
        fun h => absurd h (by decide), ?_, ?_⟩
    · exact H.rawLam_congr fun _ _ => by rw [H.rawApp_rawLam (H.mem_singleton.mpr rfl)]
    · intro x hx; rw [H.rawApp_rawLam hx]; exact ⟨encKSet_mem_powerset H Q, hQeq.symm ▸ hQ⟩
    · intro φ hφ; rw [H.rawApp_rawLam hφ, H.rawApp_rawLam (H.mem_singleton.mpr rfl)]
      exact ⟨H.mem_singleton.mpr rfl, fun hTm Δ e he => by
        rw [decKSet_encKSet]; exact hTm.1 Δ e he⟩
  · rw [ite_eq_right hz]
    have hge : 1 ≤ l.eval v := Nat.pos_of_ne_zero hz
    exact (isGTypeAt_gTaggedDataType H bud env U v hwf hz hBl htagU1 hsyn hTy
      (H.groth_U (l.eval v) hge hBl).2.1 (H.not_mem_empty _)
      (fun _ hx => False.elim (H.not_mem_empty _ hx))
      (fun _ hx => False.elim (H.not_mem_empty _ hx))).2

end TaggedTypesSec

/-! ## 3. Semantic Tag Invariant `GTagSpec` & Generic Head-CR Discharges -/

section GTagSpecSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound)

/-- Semantic head-separation & injectivity invariant on a partial glued model `M` for prefix `env`
inside ambient `(budA, envA)`. Each obligation depends ONLY on `M` at constants belonging to `env`,
so fresh updates preserve `GTagSpec` automatically! -/
structure GTagSpec (budA : VBudget) (envA env : Spec.VEnv) (U : Nat) (v : Nat → Nat)
    (M : VName → List VLevel → H.Val) : Prop where
  const_congr_all : ∀ {c : VName} {ls1 ls2 : List VLevel},
    (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) → VLevel.ListEquiv ls1 ls2 →
    M c ls1 = M c ls2
  ind_head_ne : ∀ {decl : VInductDecl} {d : Nat} {hd : d < decl.types.length} {ls : List VLevel}
      {argVals : List H.Val} {w : VLevel},
    env.constants (decl.types[d]'hd).name =
      some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩ →
    w.WF U → InBound (w.eval v) →
    H.mem (gApps H (M (decl.types[d]'hd).name ls) argVals) (gSortCar H budA envA U v w) →
    H.fst (gTag H (gApps H (M (decl.types[d]'hd).name ls) argVals)) ≠ H.natVal 0 ∧
    H.fst (gTag H (gApps H (M (decl.types[d]'hd).name ls) argVals)) ≠ H.natVal 1
  quot_tag : ∀ {u : VLevel} {αv rv : H.Val},
    env.constants vNameQuot = some ⟨1, vQuotType⟩ →
    u.WF U → InBound (u.eval v) →
    H.mem αv (gSortCar H budA envA U v u) →
    H.mem rv (gEffCar H budA envA U v (gPi H budA envA U v αv fun _ =>
      gPi H budA envA U v αv fun _ => gSort H budA envA U v .zero)) →
    gTag H (gApp H (gApp H (M vNameQuot [u]) αv) rv) =
      gIndTag H vNameQuot [u]
        [decKSet H (gSyn H αv),
         gEffRel H budA envA U v (gPi H budA envA U v αv fun _ =>
           gPi H budA envA U v αv fun _ => gSort H budA envA U v .zero) rv]
  ind_inj_sem : ∀ {decl : VInductDecl} {d : Nat} {hd : d < decl.types.length}
      {us1 us2 : List VLevel} {args1 args2 : List H.Val} {w1 w2 : VLevel},
    env.constants (decl.types[d]'hd).name =
      some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩ →
    (∀ l ∈ us1, l.WF U) → (∀ l ∈ us2, l.WF U) →
    w1.WF U → InBound (w1.eval v) → w2.WF U → InBound (w2.eval v) →
    H.mem (gApps H (M (decl.types[d]'hd).name us1) args1) (gSortCar H budA envA U v w1) →
    H.mem (gApps H (M (decl.types[d]'hd).name us2) args2) (gSortCar H budA envA U v w2) →
    (ha1 : args1.length = decl.numParams + (decl.types[d]'hd).indices.length) →
    (ha2 : args2.length = decl.numParams + (decl.types[d]'hd).indices.length) →
    gApps H (M (decl.types[d]'hd).name us1) args1 =
      gApps H (M (decl.types[d]'hd).name us2) args2 →
    VLevel.ListEquiv us1 us2 ∧
    (∀ (k : Nat) (hk1 : k < args1.length) (hk2 : k < args2.length),
      let tele := decl.params ++ (decl.types[d]'hd).indices
      let hkT : k < tele.length := by
        simp only [tele, List.length_append]; change k < decl.numParams + _; omega
      let T1k := gEval H budA envA U v M (args1.take k).reverse ((tele[k]'hkT).instL us1)
      let T2k := gEval H budA envA U v M (args2.take k).reverse ((tele[k]'hkT).instL us2)
      gEffRel H budA envA U v T1k (args1[k]'hk1) =
        gEffRel H budA envA U v T2k (args2[k]'hk2))

theorem GTagSpec.update_fresh {budA : VBudget} {envA env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {M M' : VName → List VLevel → H.Val}
    (hUses : EnvUsesOnlyDeclared env)
    (hAgree : ∀ c ci, env.constants c = some ci → ∀ ls, M' c ls = M c ls)
    (hConM' : ∀ {c : VName} {ls1 ls2 : List VLevel},
      (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) → VLevel.ListEquiv ls1 ls2 →
      M' c ls1 = M' c ls2)
    (hT : GTagSpec H budA envA env U v M) :
    GTagSpec H budA envA env U v M' where
  const_congr_all := hConM'
  ind_head_ne := by
    intro decl d hd ls argVals w hc hww hBw hmem
    rw [hAgree _ _ hc ls] at hmem ⊢
    exact hT.ind_head_ne hc hww hBw hmem
  quot_tag := by
    intro u αv rv hc hwu hBu hα hr
    rw [hAgree _ _ hc [u]]
    exact hT.quot_tag hc hwu hBu hα hr
  ind_inj_sem := by
    intro decl d hd us1 us2 args1 args2 w1 w2 hc hw1 hw2 hww1 hBw1 hww2 hBw2
      hm1s hm2s ha1 ha2 heq
    rw [hAgree _ _ hc us1] at hm1s heq
    rw [hAgree _ _ hc us2] at hm2s heq
    obtain ⟨hUs, hRel⟩ := hT.ind_inj_sem hc hw1 hw2 hww1 hBw1 hww2 hBw2 hm1s hm2s ha1 ha2 heq
    refine ⟨hUs, fun k hk1 hk2 => ?_⟩
    have hUsesInd := hUses.1 _ _ hc
    have hForalls : ∀ (ts : List VExpr) (b : VExpr) (p : VName → Bool),
        (VExpr.foralls ts b).hasConst p = false → ∀ t ∈ ts, t.hasConst p = false := by
      intro ts b p h; induction ts with
      | nil => intro _ hm; cases hm
      | cons a rs ih =>
        simp only [VExpr.foralls, List.foldr_cons, VExpr.hasConst, Bool.or_eq_false_iff] at h
        intro t hm; rcases List.mem_cons.mp hm with rfl | htl
        · exact h.1
        · exact ih h.2 t htl
    have hTeleUses : ∀ t ∈ decl.params ++ (decl.types[d]'hd).indices,
        t.hasConst (fun n => (env.constants n).isNone) = false :=
      hForalls _ _ _ hUsesInd
    have hP : ∀ c ls, (env.constants c).isNone = false → M' c ls = M c ls := by
      intro c ls h; cases hcc : env.constants c with
      | none => simp [hcc] at h | some ci => exact hAgree c ci hcc ls
    dsimp only
    have hkT : k < (decl.params ++ (decl.types[d]'hd).indices).length := by
      simp only [List.length_append]; change k < decl.numParams + _; omega
    have htk :=
      hTeleUses ((decl.params ++ (decl.types[d]'hd).indices)[k]'hkT) (List.getElem_mem hkT)
    have h1 := gEval_congr_M H budA envA U v hP
      (((decl.params ++ (decl.types[d]'hd).indices)[k]'hkT).instL us1) (args1.take k).reverse
      (by rw [vExpr_hasConst_instL]; exact htk)
    have h2 := gEval_congr_M H budA envA U v hP
      (((decl.params ++ (decl.types[d]'hd).indices)[k]'hkT).instL us2) (args2.take k).reverse
      (by rw [vExpr_hasConst_instL]; exact htk)
    rw [h1, h2]
    exact hRel k hk1 hk2

/-- Helper: extracting `∃ T, IsDefEqB Γ e1 e2 T` from `gEffRel Tv1 x1 = gEffRel Tv2 x2` when
`Tv1 ∈ gSortCar l`. -/
theorem isDefEqB_exists_of_gEffRel_eq {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {e1 e2 : VExpr} {l : VLevel} {Tv1 Tv2 x1 x2 : H.Val}
    (hBl : InBound (l.eval v))
    (hmemT : H.mem Tv1 (gSortCar H bud env U v l))
    (hMem1 : H.mem x1 (gEffCar H bud env U v Tv1))
    (hRel1 : gEffRel H bud env U v Tv1 x1 Γ e1)
    (hRel2 : gEffRel H bud env U v Tv2 x2 Γ e2)
    (hEqRel : gEffRel H bud env U v Tv1 x1 = gEffRel H bud env U v Tv2 x2) :
    ∃ A, IsDefEqB InBound bud env U v Γ e1 e2 A := by
  have hRel12 : gEffRel H bud env U v Tv1 x1 Γ e2 := by rw [hEqRel]; exact hRel2
  have hGt := mem_gSortCar_isGTypeAt H bud env U v hmemT
  have hGis := isGType_of_mem_gSortCar H bud env U v hBl hmemT
  rw [gEffRel_of_isGType H bud env U v hGis] at hRel1 hRel12
  rw [gEffCar_of_isGType H bud env U v hGis] at hMem1
  obtain ⟨_, _, _, synT, carT, relT, _, _, hTeq, _, _, _, _, _, _, hrelSpec, _⟩ := hGt
  rw [hTeq, gRelMap_gType] at hRel1 hRel12
  rw [hTeq, gCar_gType] at hMem1
  have hTm := (hrelSpec x1 hMem1).2
  obtain ⟨A, hA, _⟩ := hTm.1 Γ e1 hRel1
  exact ⟨A, hTm.2.2.2.1 Γ e1 e2 hRel1 hRel12 A hA⟩

/-- Helper: extracting `IsDefEqCastB Γ α1 α2 (.sort u)` from `TyEqGen u Γ α1 α2` and
`HasTypeCastB Γ α1 (.sort u)` (works EVEN at the `Sort 8` ceiling via `defeq_cast`!). -/
theorem tyEqGen_to_isDefEqCastB {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat}
    {u : VLevel} {Γ : List VExpr} {α1 α2 : VExpr}
    (hTy : TyEqGen InBound bud env U v u Γ α1 α2)
    (hA1 : HasTypeCastB InBound bud env oc U v Γ α1 (.sort u)) :
    IsDefEqCastB InBound bud env oc U v Γ α1 α2 (.sort u) := by
  have hboth : ∀ {X Y}, TyEqGen InBound bud env U v u Γ X Y →
      (HasTypeCastB InBound bud env oc U v Γ X (.sort u) →
        IsDefEqCastB InBound bud env oc U v Γ X Y (.sort u) ∧
        HasTypeCastB InBound bud env oc U v Γ Y (.sort u)) ∧
      (HasTypeCastB InBound bud env oc U v Γ Y (.sort u) →
        IsDefEqCastB InBound bud env oc U v Γ Y X (.sort u) ∧
        HasTypeCastB InBound bud env oc U v Γ X (.sort u)) := by
    intro X Y hxy; induction hxy with
    | base hb =>
      obtain ⟨l', _, _, hd⟩ := hb
      have hdc : IsDefEqCastB InBound bud env oc U v Γ _ _ (.sort l') :=
        isDefEqB_to_isDefEqCastB hd
      refine ⟨fun hX => ?_, fun hY => ?_⟩
      · have hXY : IsDefEqCastB InBound bud env oc U v Γ _ _ (.sort u) := .defeq_cast hdc hX
        exact ⟨hXY, .trans (.symm hXY) hXY⟩
      · have hYX : IsDefEqCastB InBound bud env oc U v Γ _ _ (.sort u) := .defeq_cast (.symm hdc) hY
        exact ⟨hYX, .trans (.symm hYX) hYX⟩
    | symm _ ih => exact ⟨ih.2, ih.1⟩
    | trans _ _ ih1 ih2 =>
      refine ⟨fun hX => ?_, fun hZ => ?_⟩
      · obtain ⟨hXY, hY⟩ := ih1.1 hX; obtain ⟨hYZ, hZ⟩ := ih2.1 hY; exact ⟨.trans hXY hYZ, hZ⟩
      · obtain ⟨hZY, hY⟩ := ih2.2 hZ; obtain ⟨hYX, hX⟩ := ih1.2 hY; exact ⟨.trans hZY hYX, hX⟩
  exact ((hboth hTy).1 hA1).1

theorem isDefEqCastB_sort_of_gSyn_eq {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {u : VLevel} {α1 α2 : VExpr} {α1v α2v : H.Val}
    (hmem1 : H.mem α1v (gSortCar H bud env U v u))
    (hSyn1 : decKSet H (gSyn H α1v) Γ α1)
    (hSyn2 : decKSet H (gSyn H α2v) Γ α2)
    (hEqSyn : decKSet H (gSyn H α1v) = decKSet H (gSyn H α2v))
    (hA1 : HasTypeCastB InBound bud env oc U v Γ α1 (.sort u)) :
    IsDefEqCastB InBound bud env oc U v Γ α1 α2 (.sort u) := by
  have hSyn12 : decKSet H (gSyn H α1v) Γ α2 := by rw [hEqSyn]; exact hSyn2
  obtain ⟨_, _, _, syn1, _, _, _, _, hEq1, _, _, hTy1, _⟩ :=
    mem_gSortCar_isGTypeAt H bud env U v hmem1
  rw [hEq1, gSyn_gType] at hSyn1 hSyn12
  exact tyEqGen_to_isDefEqCastB (hTy1.2.2.2.1 Γ α1 α2 hSyn1 hSyn12) hA1

private theorem apps_const_ne_sort (c : VName) (ls : List VLevel) :
    ∀ (args : List VExpr) (u : VLevel), VExpr.apps (.const c ls) args ≠ .sort u := by
  have hGen : ∀ (hd : VExpr) (args : List VExpr) (u : VLevel),
      (∀ w, hd ≠ .sort w) → VExpr.apps hd args ≠ .sort u := by
    intro hd args; induction args generalizing hd with
    | nil => intro u hne; exact hne u
    | cons a as ih => intro u _; exact ih (.app hd a) u (fun _ h => nomatch h)
  intro args u; exact hGen (.const c ls) args u (fun _ h => nomatch h)

private theorem apps_const_ne_forallE (c : VName) (ls : List VLevel) :
    ∀ (args : List VExpr) (A B : VExpr), VExpr.apps (.const c ls) args ≠ .forallE A B := by
  have hGen : ∀ (hd : VExpr) (args : List VExpr) (A B : VExpr),
      (∀ X Y, hd ≠ .forallE X Y) → VExpr.apps hd args ≠ .forallE A B := by
    intro hd args; induction args generalizing hd with
    | nil => intro A B hne; exact hne A B
    | cons a as ih => intro A B _; exact ih (.app hd a) A B (fun _ _ h => nomatch h)
  intro args A B; exact hGen (.const c ls) args A B (fun _ _ h => nomatch h)

private theorem spineTyEq_apps_const_hasTypeB {bud : VBudget} {env : Spec.VEnv} {U : Nat}
    {v : Nat → Nat} {Γ : List VExpr} {c : VName} {ls : List VLevel} {args : List VExpr}
    {T0 : VExpr}
    (hS : SpineTyEq InBound bud env U v Γ T0 (VExpr.apps (.const c ls) args)) :
    ∃ w, w.WF U ∧ InBound (w.eval v) ∧
      HasTypeB InBound bud env U v Γ (VExpr.apps (.const c ls) args) (.sort w) := by
  generalize hY : VExpr.apps (.const c ls) args = Y at hS
  cases hS with
  | ofTy hBw ht =>
    subst hY
    obtain ⟨w', hww', heq, h1⟩ := ht.symm.hasType_l
    exact ⟨w', hww', heq v ▸ hBw, h1⟩
  | sort _ _ _ _ => exact False.elim (apps_const_ne_sort c ls args _ hY)
  | forallE _ _ _ => exact False.elim (apps_const_ne_forallE c ls args _ _ hY)

private theorem isDefEqB_const_gType_ok {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {M : VName → List VLevel → H.Val}
    (hM : GEnvModel H bud env U v M) (hSyn : DefEqsSynInvB InBound bud env)
    {Γ : List VExpr} {e1 e2 T : VExpr} (h : IsDefEqB InBound bud env U v Γ e1 e2 T) :
    (∀ c ls, e1 = .const c ls → ∃ ci, env.constants c = some ci ∧
      (∃ u, u.WF U ∧ InBound (u.eval v) ∧
        H.mem (gEval H bud env U v M [] (ci.type.instL ls)) (gSortCar H bud env U v u)) ∧
      GTypeSem H bud env U v M [] (ci.type.instL ls) ∧
      (∀ Δ, gSpineSyn H bud env U v M [] (ci.type.instL ls) Δ [])) ∧
    (∀ c ls, e2 = .const c ls → ∃ ci, env.constants c = some ci ∧
      (∃ u, u.WF U ∧ InBound (u.eval v) ∧
        H.mem (gEval H bud env U v M [] (ci.type.instL ls)) (gSortCar H bud env U v u)) ∧
      GTypeSem H bud env U v M [] (ci.type.instL ls) ∧
      (∀ Δ, gSpineSyn H bud env U v M [] (ci.type.instL ls) Δ [])) := by
  induction h with
  | bvar _ | sortDF _ _ _ _ | appDF _ _ _ _ | lamDF _ _ _ _ _ | forallEDF _ _ _ _ _ _ =>
    exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | defeq _ _ _ _ ih2 => exact ih2
  | eta _ _ _ ihf _ => exact ⟨(fun _ _ hc => nomatch hc), ihf.1⟩
  | proofIrrel _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
  | @constDF _ c ci ls1 ls2 hc hl1 hl2 hw1 hw2 heq hok =>
    have hMap : ls1.map (VLevel.eval v) = ls2.map (VLevel.eval v) := by
      clear hc hl1 hl2 hw1 hw2 hok
      induction heq with
      | nil => rfl
      | cons h0 _ ih => simp [h0 v, ih]
    refine ⟨fun c' ls' h => ?_, fun c' ls' h => ?_⟩
    · injection h with h1 h2; subst h1; subst h2
      obtain ⟨h1, h2, _, h4, _⟩ := hM.const_ok hc hl1 hw1 hok
      exact ⟨_, hc, h1, h2, h4⟩
    · injection h with h1 h2; subst h1; subst h2
      obtain ⟨h1, h2, _, h4, _⟩ := hM.const_ok hc hl2 hw2 (hMap ▸ hok)
      exact ⟨_, hc, h1, h2, h4⟩
  | @beta Γ0 A b a B u _ _ _ _ _ ihb iha =>
    refine ⟨(fun _ _ hc => nomatch hc), fun c ls hEq => ?_⟩
    cases b with
    | bvar j =>
      cases j with
      | zero =>
        simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero] at hEq
        exact iha.1 c ls hEq
      | succ _ =>
        simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.succ_ne_zero] at hEq; cases hEq
    | const c0 ls0 => simp only [VExpr.inst] at hEq; exact ihb.1 c ls hEq
    | sort _ | app _ _ | lam _ _ | forallE _ _ => simp only [VExpr.inst] at hEq; cases hEq
  | @extra Γ0 df ls hdf hlen hwf hok =>
    have hCty := hSyn.const_ty df (ls.map (VLevel.eval v)) hdf (by simp [hlen]) hok
    obtain ⟨_, hSort, hGT, _, _, _, _, hSp, _, _⟩ := hM.defeq_ok hdf hlen hwf hok
    refine ⟨fun c cs hEq => ?_, fun c cs hEq => ?_⟩
    · cases hL : df.lhs with
      | const c0 cs0 =>
        rw [hL] at hEq; simp only [VExpr.instL] at hEq
        injection hEq with hc0 hcs0; rcases hc0 with rfl; subst hcs0
        obtain ⟨ci, hc, _, _, hEqT⟩ := hCty.1 c0 cs0 hL
        rw [hEqT, VExpr.instL_instL] at hSort hGT hSp
        exact ⟨ci, hc, hSort, hGT, hSp⟩
      | bvar _ | sort _ | app _ _ | lam _ _ | forallE _ _ =>
        rw [hL] at hEq; simp [VExpr.instL] at hEq
    · cases hR : df.rhs with
      | const c0 cs0 =>
        rw [hR] at hEq; simp only [VExpr.instL] at hEq
        injection hEq with hc0 hcs0; rcases hc0 with rfl; subst hcs0
        obtain ⟨ci, hc, _, _, hEqT⟩ := hCty.2 c0 cs0 hR
        rw [hEqT, VExpr.instL_instL] at hSort hGT hSp
        exact ⟨ci, hc, hSort, hGT, hSp⟩
      | bvar _ | sort _ | app _ _ | lam _ _ | forallE _ _ =>
        rw [hR] at hEq; simp [VExpr.instL] at hEq

private theorem gEval_instSub_closed {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {M : VName → List VLevel → H.Val} (ρ0 : List H.Val) (σ : List VExpr) :
    ∀ (e : VExpr) (pre : List H.Val), e.ClosedN (pre.length + σ.length) →
      gEval H bud env U v M (pre ++ ρ0) (vExprInstSub σ pre.length e) =
        gEval H bud env U v M (pre ++ σ.map (gEval H bud env U v M ρ0)) e
  | .bvar i, pre, hcl => by
    simp only [vExprInstSub, VExpr.ClosedN] at hcl ⊢
    by_cases h1 : i < pre.length
    · rw [ite_eq_left h1]; simp only [gEval, List.getD, List.getElem?_append_left h1]
    · rw [ite_eq_right h1]
      have h2 : i - pre.length < σ.length := by omega
      simp only [gEval, List.getD, List.getElem?_append_right (Nat.le_of_not_lt h1),
        List.getElem?_map, List.getElem?_eq_getElem h2, Option.map_some, Option.getD_some]
      simpa using gEval_liftN H bud env U v M (σ[i - pre.length]'h2) [] pre ρ0
  | .sort _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .app f a, pre, hcl => by
    simp only [vExprInstSub, gEval]
    rw [gEval_instSub_closed ρ0 σ f pre hcl.1, gEval_instSub_closed ρ0 σ a pre hcl.2]
  | .lam A b, pre, hcl => by
    simp only [vExprInstSub, gEval]
    rw [gEval_instSub_closed ρ0 σ A pre hcl.1]
    exact gLam_congr H bud env U v fun x _ =>
      gEval_instSub_closed ρ0 σ b (x :: pre) (by simpa [Nat.succ_add] using hcl.2)
  | .forallE A B, pre, hcl => by
    simp only [vExprInstSub, gEval]
    rw [gEval_instSub_closed ρ0 σ A pre hcl.1]
    exact gPi_congr H bud env U v fun x _ =>
      gEval_instSub_closed ρ0 σ B (x :: pre) (by simpa [Nat.succ_add] using hcl.2)

private theorem vExpr_foralls_instL (ls : List VLevel) (body : VExpr) :
    ∀ tele : List VExpr,
      (VExpr.foralls tele body).instL ls = VExpr.foralls (tele.map (·.instL ls)) (body.instL ls)
  | [] => rfl
  | A :: rs => by
    change (VExpr.forallE A (VExpr.foralls rs body)).instL ls =
      .forallE (A.instL ls) (VExpr.foralls (rs.map (·.instL ls)) (body.instL ls))
    simp only [VExpr.instL, vExpr_foralls_instL ls body rs]

private theorem vExpr_foralls_closedN (body : VExpr) :
    ∀ (tele : List VExpr) (n : Nat),
      (VExpr.foralls tele body).ClosedN n →
      ∀ (k : Nat) (hk : k < tele.length), (tele[k]'hk).ClosedN (n + k)
  | [], _, _, _, hk => nomatch hk
  | A :: rs, n, hcl, k, hk => by
    cases k with
    | zero => simpa using hcl.1
    | succ k' =>
      have h1 := vExpr_foralls_closedN body rs (n + 1) hcl.2 k' (Nat.lt_of_succ_lt_succ hk)
      simpa [Nat.add_assoc, Nat.add_comm 1] using h1

private theorem hasTypeB_apps_foralls_peel {bud : VBudget} {env : Spec.VEnv} {U : Nat}
    {v : Nat → Nat} {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env)
    {Γ : List VExpr} {ρ : List H.Val}
    (hwf : CtxWfB InBound bud env U v Γ)
    (hS : GSubRel H bud env U v M Γ Γ (idSub Γ.length) ρ)
    (body : VExpr) :
    ∀ (args : List VExpr) (tele : List VExpr) (hd T : VExpr) (σ : List VExpr)
      (hLen : args.length = tele.length),
      (VExpr.foralls tele body).ClosedN σ.length →
      HasTypeB InBound bud env U v Γ (VExpr.apps hd args) T →
      (∀ T0, HasTypeB InBound bud env U v Γ hd T0 →
        gEval H bud env U v M ρ T0 =
          gEval H bud env U v M (σ.map (gEval H bud env U v M ρ)) (VExpr.foralls tele body)) →
      (∃ u, u.WF U ∧ InBound (u.eval v) ∧
        H.mem (gEval H bud env U v M (σ.map (gEval H bud env U v M ρ)) (VExpr.foralls tele body))
          (gSortCar H bud env U v u)) →
      GTypeSem H bud env U v M (σ.map (gEval H bud env U v M ρ)) (VExpr.foralls tele body) →
      gSpineSyn H bud env U v M (σ.map (gEval H bud env U v M ρ)) (VExpr.foralls tele body) Γ σ →
      ∀ (k : Nat) (hk : k < args.length),
        let hkT : k < tele.length := hLen ▸ hk
        let ρk := ((args.take k).reverse ++ σ).map (gEval H bud env U v M ρ)
        let Tk := gEval H bud env U v M ρk (tele[k]'hkT)
        ∃ uk, uk.WF U ∧ InBound (uk.eval v) ∧
          H.mem Tk (gSortCar H bud env U v uk) ∧
          H.mem (gEval H bud env U v M ρ (args[k]'hk)) (gEffCar H bud env U v Tk) ∧
          gEffRel H bud env U v Tk (gEval H bud env U v M ρ (args[k]'hk)) Γ (args[k]'hk) := by
  intro args
  induction args with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ hk; exact nomatch hk
  | cons a rest ih =>
    intro tele hd T σ hLen hClF hT hHdEq hSortF hGTF hSpF
    cases tele with
    | nil => cases hLen
    | cons P restT =>
      have hForCons : VExpr.foralls (P :: restT) body = .forallE P (VExpr.foralls restT body) := rfl
      rw [hForCons] at hClF hSortF hGTF hSpF
      have hApp0 : ∃ T0, HasTypeB InBound bud env U v Γ (.app hd a) T0 := by
        have hPeelHd : ∀ (xs : List VExpr) (f0 T' : VExpr),
            HasTypeB InBound bud env U v Γ (VExpr.apps f0 xs) T' →
            ∃ Tf, HasTypeB InBound bud env U v Γ f0 Tf := by
          intro xs; induction xs with
          | nil => intro f0 T' h; exact ⟨T', h⟩
          | cons y ys ih2 =>
            intro f0 T' h
            obtain ⟨T1, h1⟩ := ih2 (.app f0 y) T' h
            obtain ⟨A, B, hf, _, _⟩ :=
              (isDefEqB_sem_type_inv H bud env U v hcl hvPos hM hSyn h1 hS.to_envRel).1.2.2.2.1
                f0 y rfl
            exact ⟨.forallE A B, hf⟩
        exact hPeelHd rest (.app hd a) T hT
      obtain ⟨T0, hApp⟩ := hApp0
      obtain ⟨A, B, hf, ha, _⟩ :=
        (isDefEqB_sem_type_inv H bud env U v hcl hvPos hM hSyn hApp hS.to_envRel).1.2.2.2.1
          hd a rfl
      have hPiEq : gEval H bud env U v M ρ (.forallE A B) =
          gEval H bud env U v M (σ.map (gEval H bud env U v M ρ))
            (.forallE P (VExpr.foralls restT body)) := hHdEq (.forallE A B) hf
      obtain ⟨hSynEq, _⟩ := gPi_inj_syn_body H bud env U v hPiEq
      obtain ⟨_, hGTf, _, _⟩ := gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hf hS.to_envRel
      obtain ⟨uA, hwuA, hBuA, hmemA, _⟩ := hGTf
      obtain ⟨hSynF, _, _, _, _⟩ := gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM hf hS
      have hclA : A.ClosedN Γ.length :=
        (isDefEqB_closedN_type InBound bud env U v hcl hS.to_envRel.ctxClosed hf).1
      have hIdA : vExprInstSub (idSub Γ.length) 0 A = A :=
        instSub_idSub (k := 0) (by simpa using hclA)
      have hAs1 : decKSet H (gSyn H (gEval H bud env U v M ρ A)) Γ A := by
        simpa [hIdA] using hSynF.2.1
      have hPs1 : decKSet H (gSyn H (gEval H bud env U v M ρ A)) Γ (vExprInstSub σ 0 P) := by
        rw [hSynEq]; exact hSpF.2.1
      obtain ⟨_, _, _, synA, _, _, _, _, hAeq, _, _, hTyA, _⟩ :=
        mem_gSortCar_isGTypeAt H bud env U v hmemA
      rw [hAeq, gSyn_gType] at hAs1 hPs1
      have hAP_eq : gEval H bud env U v M ρ A =
          gEval H bud env U v M (σ.map (gEval H bud env U v M ρ)) P := by
        have h1 := tyEqGen_gEval_eq H bud env U v hcl hvPos hM hS.to_envRel
          (hTyA.2.2.2.1 Γ A (vExprInstSub σ 0 P) hAs1 hPs1)
        have h2 := gEval_instSub_closed H (bud := bud) (env := env) (U := U) (v := v)
          (M := M) ρ σ P [] (by simpa using hClF.1)
        exact h1.trans h2
      obtain ⟨_, _, hmem_a, _⟩ :=
        gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM ha hS.to_envRel
      obtain ⟨_, hrel_a, _, _, _⟩ := gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM ha hS
      have hGisA := isGType_of_mem_gSortCar H bud env U v hBuA hmemA
      rw [gSpineCar_of_isGType H bud env U v M hGisA] at hmem_a
      rw [gSpineRel_of_isGType H bud env U v M hGisA] at hrel_a
      have hId_a : vExprInstSub (idSub Γ.length) 0 a = a :=
        instSub_idSub (k := 0) (by simpa using (isDefEqB_closedN hcl ha).1)
      rw [hId_a] at hrel_a
      have hmem_aP : H.mem (gEval H bud env U v M ρ a)
          (gEffCar H bud env U v (gEval H bud env U v M (σ.map (gEval H bud env U v M ρ)) P)) := by
        rwa [← hAP_eq]
      have hrel_aP : gEffRel H bud env U v
          (gEval H bud env U v M (σ.map (gEval H bud env U v M ρ)) P)
          (gEval H bud env U v M ρ a) Γ a := by
        rwa [← hAP_eq]
      have hNextSort : ∃ w, w.WF U ∧ InBound (w.eval v) ∧
          H.mem (gEval H bud env U v M
            ((a :: σ).map (gEval H bud env U v M ρ)) (VExpr.foralls restT body))
            (gSortCar H bud env U v w) := by
        obtain ⟨uF, _, hBuF, hMemF⟩ := hSortF
        have hGisF := isGType_of_mem_gSortCar H bud env U v hBuF hMemF
        obtain ⟨_, wB, _, hwwB, _, hBwB, _, hBmem⟩ :=
          gTypeSem_forallE_of_isGType H bud env U v M hcl hvPos hGTF hGisF
        exact ⟨wB, hwwB, hBwB, by simpa [List.map_cons] using hBmem _ hmem_aP⟩
      have hNextGT : GTypeSem H bud env U v M
          ((a :: σ).map (gEval H bud env U v M ρ)) (VExpr.foralls restT body) := by
        obtain ⟨_, _, _, _, hB⟩ := hGTF
        simpa [List.map_cons] using hB _ hmem_aP
      have hNextSp : gSpineSyn H bud env U v M
          ((a :: σ).map (gEval H bud env U v M ρ)) (VExpr.foralls restT body) Γ (a :: σ) := by
        have h1 := hSpF.2.2 [] Γ (gEval H bud env U v M ρ a) a (.refl Γ) hmem_aP hrel_aP
        have hMapId : σ.map (·.liftN 0 0) = σ := by simp [VExpr.liftN_zero]
        simpa [List.map_cons, hMapId] using h1
      have hNextEq : ∀ T1, HasTypeB InBound bud env U v Γ (.app hd a) T1 →
          gEval H bud env U v M ρ T1 =
            gEval H bud env U v M ((a :: σ).map (gEval H bud env U v M ρ))
              (VExpr.foralls restT body) := by
        intro T1 hT1
        obtain ⟨A', B', hf', ha', hEqT1⟩ :=
          (isDefEqB_sem_type_inv H bud env U v hcl hvPos hM hSyn hT1 hS.to_envRel).1.2.2.2.1
            hd a rfl
        have hPiEq' : gEval H bud env U v M ρ (.forallE A' B') =
            gEval H bud env U v M (σ.map (gEval H bud env U v M ρ))
              (.forallE P (VExpr.foralls restT body)) := hHdEq (.forallE A' B') hf'
        obtain ⟨uF, _, hBuF, hMemF⟩ := hSortF
        have hGisF := isGType_of_mem_gSortCar H bud env U v hBuF hMemF
        obtain ⟨_, _, _, synF, _, _, _, _, hFeq, _, _, hTyF, _⟩ :=
          mem_gSortCar_isGTypeAt H bud env U v hMemF
        obtain ⟨hSynF', _, _, _, _⟩ := gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM hf' hS
        have hclPi' := isDefEqB_closedN_type InBound bud env U v hcl hS.to_envRel.ctxClosed hf'
        have hIdPi' : vExprInstSub (idSub Γ.length) 0 (.forallE A' B') = .forallE A' B' :=
          instSub_idSub (k := 0) (by simpa using hclPi')
        have hPi1 : decKSet H synF Γ (.forallE A' B') := by
          have h1 := hSynF'.1 (by rwa [hPiEq'])
          rw [hIdPi', hPiEq', hFeq, gSyn_gType] at h1; exact h1
        have hPi2 : decKSet H synF Γ
            (.forallE (vExprInstSub σ 0 P) (vExprInstSub σ 1 (VExpr.foralls restT body))) := by
          have h1 := hSpF.1 hGisF
          rw [hFeq, gSyn_gType] at h1; exact h1
        obtain ⟨_, _, _, _, _, _, _, hTyB⟩ := isDefEqB_pi_inj_wf H bud env U v hcl hvPos hM
          hSyn.pi_inv hwf (hTyF.2.2.2.1 Γ _ _ hPi1 hPi2)
        obtain ⟨_, hGTf', _, _⟩ :=
          gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hf' hS.to_envRel
        obtain ⟨uA', hwuA', hBuA', hmemA', _⟩ := hGTf'
        have hGisA' := isGType_of_mem_gSortCar H bud env U v hBuA' hmemA'
        obtain ⟨_, hGTA', hmem_a', _⟩ :=
          gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM ha' hS.to_envRel
        rw [gSpineCar_of_isGType H bud env U v M hGisA'] at hmem_a'
        have hlwA' : A'.LevelWF U :=
          (isDefEqB_levelWF_type InBound bud env U v hcl hS.to_envRel.ctxLevelWF hf').1
        have hGext : GEnvRel H bud env U v M (A' :: Γ) (gEval H bud env U v M ρ a :: ρ) :=
          .cons hS.to_envRel hclPi'.1 hlwA' hwuA' hBuA' hmemA' hGTA' hmem_a'
        have hBEq := tyEqGen_gEval_eq H bud env U v hcl hvPos hM hGext hTyB
        have hEvSub := gEval_instSub_closed H (bud := bud) (env := env) (U := U) (v := v) (M := M)
          ρ σ (VExpr.foralls restT body) [gEval H bud env U v M ρ a]
          (by simpa [Nat.add_comm] using hClF.2)
        rw [hEqT1, hBEq]
        simpa [List.map_cons] using hEvSub
      have hRest := ih restT (.app hd a) T (a :: σ) (Nat.succ.inj hLen)
        (by simpa [Nat.add_comm] using hClF.2) hT hNextEq hNextSort hNextGT hNextSp
      intro k hk
      cases k with
      | zero =>
        simpa [← hAP_eq] using ⟨uA, hwuA, hBuA, hmemA, hmem_a, hrel_a⟩
      | succ k' =>
        have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
        have hR := hRest k' hk'
        simpa [List.take_succ_cons, List.reverse_cons, List.append_assoc] using hR

private theorem vExpr_levelWF_apps_const {U : Nat} {c : VName} {ls : List VLevel} :
    ∀ (args : List VExpr), (VExpr.apps (.const c ls) args).LevelWF U → ∀ l ∈ ls, l.WF U := by
  have hGen : ∀ (hd : VExpr) (args : List VExpr),
      (VExpr.apps hd args).LevelWF U → hd.LevelWF U := by
    intro hd args; induction args generalizing hd with
    | nil => exact fun h => h
    | cons a as ih => intro h; exact (ih (.app hd a) h).1
  intro args h; exact hGen (.const c ls) args h

end GTagSpecSec

/-! ## 4. Composable Inductive State `GEnvIndState`, Base Case, & Direct CR Projections -/

/-- Composable inductive invariant `GEnvIndState H bud env`:
bundles `env.Closed`, `EnvUsesOnlyDeclared`, `DefEqsSynInvB`, `DefEqsLamInvCastB`, and an
ambient-parametric glued model (`GEnvModelOn` + `GTagSpec`) over EVERY closed super-environment
`(budA, envA)` agreeing with `(bud, env)` on `env`'s constants and defeqs. -/
structure GEnvIndState {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (env : Spec.VEnv) : Prop where
  closed : env.Closed
  uses_only : EnvUsesOnlyDeclared env
  syn_inv : DefEqsSynInvB InBound bud env
  lam_inv_cast : DefEqsLamInvCastB InBound bud env (fun _ _ _ _ _ _ => False)
  ambient_model : ∀ (budA : VBudget) (envA : Spec.VEnv),
    AmbientExt bud env budA envA →
    ∀ (U : Nat) (v : Nat → Nat), (∀ i < U, 1 ≤ v i) →
      ∃ M, GEnvModelOn H budA envA env U v M ∧ GTagSpec H budA envA env U v M

theorem GEnvIndState.to_gEnvModel_with_tag {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : Spec.VEnv} (S : GEnvIndState H bud env)
    (U : Nat) (v : Nat → Nat) (hvPos : ∀ i < U, 1 ≤ v i) :
    ∃ M, GEnvModel H bud env U v M ∧ GTagSpec H bud env env U v M := by
  obtain ⟨M, hM, hT⟩ := S.ambient_model bud env (AmbientExt.refl S.closed) U v hvPos
  exact ⟨M, hM.to_gEnvModel, hT⟩

theorem GEnvIndState.to_gEnvModel {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : Spec.VEnv} (S : GEnvIndState H bud env)
    {v : Nat → Nat} (hvPos : ∀ i, 1 ≤ v i) (U : Nat) :
    ∃ M, GEnvModel H bud env U v M := by
  obtain ⟨M, hM, _⟩ := S.to_gEnvModel_with_tag U v (fun i _ => hvPos i)
  exact ⟨M, hM⟩

/-- Direct unconditional projection of `hPiInd` (`pi_ind_disj`) from ANY `GEnvIndState`! -/
theorem GEnvIndState.to_pi_ind_disj {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : Spec.VEnv} {v : Nat → Nat}
    (hvPos : ∀ i, 1 ≤ v i) (S : GEnvIndState H bud env)
    {U : Nat} {Γ : List VExpr} {e A B : VExpr} {I : VName} {ls : List VLevel} {args : List VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (hInd : ∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
      (decl.types[d]'hd).name = I ∧
      env.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩)
    (hPi : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e (.forallE A B))
    (hI : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e
      (VExpr.apps (.const I ls) args)) : False := by
  obtain ⟨decl, d, hd, hNm, hcI⟩ := hInd
  subst hNm
  obtain ⟨M, hM, hTag⟩ := S.to_gEnvModel_with_tag U v (fun i _ => hvPos i)
  have hwfB := ctxWfCastB_to_ctxWfB H bud env U v S.closed (fun i _ => hvPos i) hM S.syn_inv hwf
  obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v S.closed (fun i _ => hvPos i) hM hwfB
  obtain ⟨T1, h1, hS1⟩ :=
    (isDefEqCastB_to_isDefEqTopB H bud env U v S.closed (fun i _ => hvPos i) hM S.syn_inv hwf
      hPi).hasTypeB_l
  obtain ⟨T2, h2, hS2⟩ :=
    (isDefEqCastB_to_isDefEqTopB H bud env U v S.closed (fun i _ => hvPos i) hM S.syn_inv hwf
      hI).hasTypeB_l
  obtain ⟨w, hww, hBw, hTyApp⟩ := spineTyEq_apps_const_hasTypeB hS2
  obtain ⟨_, _, hMemApp, _⟩ :=
    gEval_sound_sem_isDefEqB H bud env U v S.closed (fun i _ => hvPos i) hM hTyApp hS0.to_envRel
  simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hww hBw] at hMemApp
  rw [gEval_apps, gEval] at hMemApp
  have hNe1 := (hTag.ind_head_ne hcI hww hBw hMemApp).2
  have hS12 := isDefEqB_type_uniq_wf H bud env U v S.closed (fun i _ => hvPos i) hM S.syn_inv hwfB
    h1 h2
  have hSPi := (hS1.symm InBound bud env U v S.closed).trans_wf H bud env U v S.closed
    (fun i _ => hvPos i) hM S.syn_inv hwfB
    (hS12.trans_wf H bud env U v S.closed (fun i _ => hvPos i) hM S.syn_inv hwfB hS2)
  have hEv := hSPi.gEval_eq H bud env U v S.closed (fun i _ => hvPos i) hM hS0.to_envRel
  rw [gEval_apps, gEval] at hEv
  have hFst := congrArg (fun x => H.fst (gTag H x)) hEv
  simp only [gEval, gTag_gPi_fst] at hFst
  exact hNe1 hFst.symm

/-- Direct unconditional projection of `hSortInd` (`sort_ind_disj`) from ANY `GEnvIndState`! -/
theorem GEnvIndState.to_sort_ind_disj {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : Spec.VEnv} {v : Nat → Nat}
    (hvPos : ∀ i, 1 ≤ v i) (S : GEnvIndState H bud env)
    {U : Nat} {Γ : List VExpr} {u' : VLevel} {I : VName} {ls : List VLevel} {args : List VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (hInd : ∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
      (decl.types[d]'hd).name = I ∧
      env.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩)
    (hI : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (.sort u')
      (VExpr.apps (.const I ls) args)) : False := by
  obtain ⟨decl, d, hd, hNm, hcI⟩ := hInd
  subst hNm
  obtain ⟨M, hM, hTag⟩ := S.to_gEnvModel_with_tag U v (fun i _ => hvPos i)
  have hwfB := ctxWfCastB_to_ctxWfB H bud env U v S.closed (fun i _ => hvPos i) hM S.syn_inv hwf
  obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v S.closed (fun i _ => hvPos i) hM hwfB
  obtain ⟨T1, h1, hS1⟩ :=
    (isDefEqCastB_to_isDefEqTopB H bud env U v S.closed (fun i _ => hvPos i) hM S.syn_inv hwf
      hI).hasTypeB_l
  obtain ⟨w, hww, hBw, hTyApp⟩ := spineTyEq_apps_const_hasTypeB hS1
  obtain ⟨_, _, hMemApp, _⟩ :=
    gEval_sound_sem_isDefEqB H bud env U v S.closed (fun i _ => hvPos i) hM hTyApp hS0.to_envRel
  simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hww hBw] at hMemApp
  rw [gEval_apps, gEval] at hMemApp
  have hNe0 := (hTag.ind_head_ne hcI hww hBw hMemApp).1
  have hEv1 := (isDefEqB_sem_type_inv H bud env U v S.closed (fun i _ => hvPos i) hM S.syn_inv
    h1 hS0.to_envRel).1.2.1 u' rfl
  have hEv2 := hS1.gEval_eq H bud env U v S.closed (fun i _ => hvPos i) hM hS0.to_envRel
  have hEq := hEv1.symm.trans hEv2
  rw [gEval_apps, gEval] at hEq
  have hFst := congrArg (fun x => H.fst (gTag H x)) hEq
  simp only [gTag_gSort_fst] at hFst
  exact hNe0 hFst.symm

/-- Direct unconditional projection of `hQuotInj` (`quot_inj`) from ANY `GEnvIndState`! -/
theorem GEnvIndState.to_quot_inj {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : Spec.VEnv} {v : Nat → Nat}
    (hvPos : ∀ i, 1 ≤ v i) (S : GEnvIndState H bud env)
    {U : Nat} {Γ : List VExpr} {x : VExpr} {u1 u2 : VLevel} {α1 α2 r1 r2 : VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (hQ : QuotInitialized env)
    (hα1 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ α1 (.sort u1))
    (hr1 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ r1
      (.forallE α1 (.forallE (α1.liftN 1 0) (.sort .zero))))
    (hα2 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ α2 (.sort u2))
    (hr2 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ r2
      (.forallE α2 (.forallE (α2.liftN 1 0) (.sort .zero))))
    (hx1 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
      (VExpr.apps (.const vNameQuot [u1]) [α1, r1]))
    (hx2 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
      (VExpr.apps (.const vNameQuot [u2]) [α2, r2])) :
    u1.Equiv u2 ∧
    IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ α1 α2 (.sort u1) ∧
    IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ r1 r2
      (.forallE α1 (.forallE (α1.liftN 1 0) (.sort .zero))) := by
  obtain ⟨M, hM, hTag⟩ := S.to_gEnvModel_with_tag U v (fun i _ => hvPos i)
  have hwfB := ctxWfCastB_to_ctxWfB H bud env U v S.closed (fun i _ => hvPos i) hM S.syn_inv hwf
  obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v S.closed (fun i _ => hvPos i) hM hwfB
  have h13 := fun {e T} (h : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e T) =>
    isDefEqCastB_to_isDefEqTopB H bud env U v S.closed (fun i _ => hvPos i) hM S.syn_inv hwf h
  obtain ⟨Ta1, ha1B, hSa1⟩ := (h13 hα1).hasTypeB_l
  obtain ⟨Ta2, ha2B, hSa2⟩ := (h13 hα2).hasTypeB_l
  obtain ⟨Tr1, hr1B, hSr1⟩ := (h13 hr1).hasTypeB_l
  obtain ⟨Tr2, hr2B, hSr2⟩ := (h13 hr2).hasTypeB_l
  obtain ⟨Tx1, hx1B, hSx1⟩ := (h13 hx1).hasTypeB_l
  obtain ⟨Tx2, hx2B, hSx2⟩ := (h13 hx2).hasTypeB_l
  have hS12 := isDefEqB_type_uniq_wf H bud env U v S.closed (fun i _ => hvPos i) hM S.syn_inv hwfB
    hx1B hx2B
  have hSQ := (hSx1.symm InBound bud env U v S.closed).trans_wf H bud env U v S.closed
    (fun i _ => hvPos i) hM S.syn_inv hwfB
    (hS12.trans_wf H bud env U v S.closed (fun i _ => hvPos i) hM S.syn_inv hwfB hSx2)
  have hEvQ := hSQ.gEval_eq H bud env U v S.closed (fun i _ => hvPos i) hM hS0.to_envRel
  simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, gEval] at hEvQ
  have hEvalSort : ∀ {α u T},
      HasTypeB InBound bud env U v Γ α T → SpineTyEq InBound bud env U v Γ T (.sort u) →
      u.WF U ∧ InBound (u.eval v) ∧
      H.mem (gEval H bud env U v M ρ0 α) (gSortCar H bud env U v u) ∧
      decKSet H (gSyn H (gEval H bud env U v M ρ0 α)) Γ α := by
    intro α u T hαB hSa
    have hEqS := hSa.gEval_eq H bud env U v S.closed (fun i _ => hvPos i) hM hS0.to_envRel
    have hwu : u.WF U ∧ InBound (u.eval v) := by
      generalize hY : VExpr.sort u = Y at hSa
      cases hSa with
      | ofTy hBw ht =>
        subst hY
        obtain ⟨l', hwl', _, hd⟩ := ht.symm.hasType_l
        have hw1 := (isDefEqB_levelWF S.closed hd).1
        obtain ⟨_, hGT, _, _⟩ :=
          gEval_sound_sem_isDefEqB H bud env U v S.closed (fun i _ => hvPos i) hM hd hS0.to_envRel
        obtain ⟨_, hBl'⟩ := hGT
        have hEv1 := (isDefEqB_sem_type_inv H bud env U v S.closed (fun i _ => hvPos i) hM
          S.syn_inv hd hS0.to_envRel).1.2.1 u rfl
        have hBs : InBound (u.eval v + 1) := by
          have hLvlEq : (VLevel.succ u).eval v = l'.eval v := by
            have hT := congrArg (fun z => H.snd (gTag H z)) hEv1
            simp only [gEval, gSort, gTag_gType, H.snd_pair] at hT
            have hM0 : decLvlSet H (encLvlSet H fun l0 => (VLevel.succ u).Equiv l0) (.succ u) :=
              (decLvlSet_encLvlSet H _ _).mpr (VLevel.equiv_refl _)
            rw [← hT, decLvlSet_encLvlSet] at hM0
            exact (hM0 v).symm
          change InBound ((VLevel.succ u).eval v); rw [hLvlEq]; exact hBl'
        exact ⟨hw1, H.inBound_down (Nat.le_succ _) hBs⟩
      | sort _ hw2 heq hB1 => injection hY with hEqU; subst hEqU; exact ⟨hw2, heq v ▸ hB1⟩
      | forallE _ _ _ => cases hY
    obtain ⟨hwu, hBu⟩ := hwu
    obtain ⟨_, _, hMemα, _⟩ :=
      gEval_sound_sem_isDefEqB H bud env U v S.closed (fun i _ => hvPos i) hM hαB hS0.to_envRel
    obtain ⟨_, hRelα, _, _, _⟩ :=
      gEval_sound_rel_isDefEqB H bud env U v S.closed (fun i _ => hvPos i) hM hαB hS0
    have hGisT : IsGType H bud env U v (gEval H bud env U v M ρ0 T) := by
      rw [hEqS]; exact isGType_gSort H bud env U v hwu hBu
    rw [gSpineCar_of_isGType H bud env U v M hGisT, hEqS, gEval,
      gEffCar_gSort H bud env U v hwu hBu] at hMemα
    rw [gSpineRel_of_isGType H bud env U v M hGisT, hEqS, gEval,
      gEffRel_gSort H bud env U v hwu hBu hMemα] at hRelα
    have hIdα : vExprInstSub (idSub Γ.length) 0 α = α :=
      instSub_idSub (k := 0) (by simpa using (isDefEqB_closedN S.closed hαB).1)
    rw [hIdα] at hRelα
    exact ⟨hwu, hBu, hMemα, hRelα⟩
  obtain ⟨hwu1, hBu1, hMemα1, hSynα1⟩ := hEvalSort ha1B hSa1
  obtain ⟨hwu2, hBu2, hMemα2, hSynα2⟩ := hEvalSort ha2B hSa2
  have hEvalRel : ∀ {α r T} {u : VLevel},
      u.WF U → InBound (u.eval v) →
      H.mem (gEval H bud env U v M ρ0 α) (gSortCar H bud env U v u) →
      HasTypeB InBound bud env U v Γ r T →
      SpineTyEq InBound bud env U v Γ T (.forallE α (.forallE (α.liftN 1 0) (.sort .zero))) →
      let lr := VLevel.imax u (.imax u (.succ .zero))
      let rTy := gPi H bud env U v (gEval H bud env U v M ρ0 α) fun _ =>
        gPi H bud env U v (gEval H bud env U v M ρ0 α) fun _ => gSort H bud env U v .zero
      InBound (lr.eval v) ∧
      H.mem rTy (gSortCar H bud env U v lr) ∧
      H.mem (gEval H bud env U v M ρ0 r) (gEffCar H bud env U v rTy) ∧
      gEffRel H bud env U v rTy (gEval H bud env U v M ρ0 r) Γ r := by
    intro α r T u hwu hBu hMemα hrB hSr
    have hEqR := hSr.gEval_eq H bud env U v S.closed (fun i _ => hvPos i) hM hS0.to_envRel
    have hLiftα : ∀ y, gEval H bud env U v M (y :: ρ0) (α.liftN 1 0) =
        gEval H bud env U v M ρ0 α := fun y => by
      simpa using gEval_liftN H bud env U v M α [] [y] ρ0
    have hPiEq : gEval H bud env U v M ρ0 (.forallE α (.forallE (α.liftN 1 0) (.sort .zero))) =
        gPi H bud env U v (gEval H bud env U v M ρ0 α) fun _ =>
          gPi H bud env U v (gEval H bud env U v M ρ0 α) fun _ => gSort H bud env U v .zero := by
      simp only [gEval]
      exact gPi_congr H bud env U v fun y _ => by simp only [hLiftα y]
    have hBim1 : InBound ((VLevel.imax u (.succ .zero)).eval v) :=
      inBound_imax H (u := u) (w := .succ .zero) hBu H.inBound_one
    have hBim2 : InBound ((VLevel.imax u (.imax u (.succ .zero))).eval v) :=
      inBound_imax H (u := u) (w := .imax u (.succ .zero)) hBu hBim1
    have hInner := (gPi_mem_gSortCar_imax H bud env U v S.closed (fun i _ => hvPos i)
      hwu (w := .succ .zero) trivial hBu H.inBound_one hMemα
      (fun _ _ => (isGTypeAt_gSort H bud env U v S.closed (fun i _ => hvPos i)
        (l := .zero) trivial H.inBound_one).2)).2
    have hOuter := (gPi_mem_gSortCar_imax H bud env U v S.closed (fun i _ => hvPos i)
      hwu (w := .imax u (.succ .zero)) ⟨hwu, trivial⟩ hBu hBim1 hMemα (fun _ _ => hInner)).2
    have hGisR : IsGType H bud env U v (gEval H bud env U v M ρ0 T) := by
      rw [hEqR, hPiEq]; exact isGType_of_mem_gSortCar H bud env U v hBim2 hOuter
    obtain ⟨_, _, hMemR, _⟩ :=
      gEval_sound_sem_isDefEqB H bud env U v S.closed (fun i _ => hvPos i) hM hrB hS0.to_envRel
    obtain ⟨_, hRelR, _, _, _⟩ :=
      gEval_sound_rel_isDefEqB H bud env U v S.closed (fun i _ => hvPos i) hM hrB hS0
    rw [gSpineCar_of_isGType H bud env U v M hGisR, hEqR, hPiEq] at hMemR
    rw [gSpineRel_of_isGType H bud env U v M hGisR, hEqR, hPiEq] at hRelR
    have hIdR : vExprInstSub (idSub Γ.length) 0 r = r :=
      instSub_idSub (k := 0) (by simpa using (isDefEqB_closedN S.closed hrB).1)
    rw [hIdR] at hRelR
    exact ⟨hBim2, hOuter, hMemR, hRelR⟩
  obtain ⟨hBlr1, hMemRTy1, hMemR1, hRelR1⟩ := hEvalRel hwu1 hBu1 hMemα1 hr1B hSr1
  obtain ⟨_, _, hMemR2, hRelR2⟩ := hEvalRel hwu2 hBu2 hMemα2 hr2B hSr2
  have hT1 := hTag.quot_tag hQ.1 hwu1 hBu1 hMemα1 hMemR1
  have hT2 := hTag.quot_tag hQ.1 hwu2 hBu2 hMemα2 hMemR2
  have hTagEq : gIndTag H vNameQuot [u1]
      [decKSet H (gSyn H (gEval H bud env U v M ρ0 α1)),
       gEffRel H bud env U v _ (gEval H bud env U v M ρ0 r1)] =
      gIndTag H vNameQuot [u2]
      [decKSet H (gSyn H (gEval H bud env U v M ρ0 α2)),
       gEffRel H bud env U v _ (gEval H bud env U v M ρ0 r2)] :=
    hT1.symm.trans ((congrArg (gTag H) hEvQ).trans hT2)
  obtain ⟨_, hLsEq, hSlots⟩ := gIndTag_inj H hTagEq
  have huEq : u1.Equiv u2 := by cases hLsEq with | cons h0 _ => exact h0
  have hαEq : decKSet H (gSyn H (gEval H bud env U v M ρ0 α1)) =
      decKSet H (gSyn H (gEval H bud env U v M ρ0 α2)) :=
    hSlots 0 (by simp) (by simp)
  have hrEq := hSlots 1 (by simp) (by simp)
  obtain ⟨Ar, hR12B⟩ := isDefEqB_exists_of_gEffRel_eq H hBlr1 hMemRTy1 hMemR1 hRelR1 hRelR2 hrEq
  exact ⟨huEq,
    isDefEqCastB_sort_of_gSyn_eq H hMemα1 hSynα1 hSynα2 hαEq hα1,
    .defeq_cast (isDefEqB_to_isDefEqCastB hR12B) hr1⟩

/-- Direct unconditional projection of `hIndInj` (`ind_inj`) from ANY `GEnvIndState`! -/
theorem GEnvIndState.to_ind_inj {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : Spec.VEnv} {v : Nat → Nat}
    (hvPos : ∀ i, 1 ≤ v i) (S : GEnvIndState H bud env)
    {U : Nat} {Γ : List VExpr} {x : VExpr}
    {decl : VInductDecl} {d : Nat} {hd : d < decl.types.length}
    {us1 us2 : List VLevel} {ps1 ps2 idxs1 idxs2 : List VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (_hDfs : ∀ df ∈ decl.allDefEqs, env.defeqs df)
    (hcI : env.constants (decl.types[d]'hd).name =
      some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩)
    (hP1 : ps1.length = decl.numParams) (hI1 : idxs1.length = (decl.types[d]'hd).indices.length)
    (hP2 : ps2.length = decl.numParams) (hI2 : idxs2.length = (decl.types[d]'hd).indices.length)
    (_hps : ∀ (i : Nat) (hi : i < ps1.length),
      ∃ T, HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (ps1[i]'hi) T)
    (_hix : ∀ (j : Nat) (hj : j < idxs1.length),
      ∃ T, HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (idxs1[j]'hj) T)
    (hx1 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
      (VExpr.apps (.const (decl.types[d]'hd).name us1) (ps1 ++ idxs1)))
    (hx2 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
      (VExpr.apps (.const (decl.types[d]'hd).name us2) (ps2 ++ idxs2))) :
    VLevel.ListEquiv us1 us2 ∧
    (∀ (i : Nat) (hi : i < ps1.length),
      ∃ T, IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
        (ps1[i]'hi) (ps2[i]'(by omega)) T) ∧
    (∀ (j : Nat) (hj : j < idxs1.length),
      ∃ T, IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
        (idxs1[j]'hj) (idxs2[j]'(by omega)) T) := by
  obtain ⟨M, hM, hTag⟩ := S.to_gEnvModel_with_tag U v (fun i _ => hvPos i)
  have hwfB := ctxWfCastB_to_ctxWfB H bud env U v S.closed (fun i _ => hvPos i) hM S.syn_inv hwf
  obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v S.closed (fun i _ => hvPos i) hM hwfB
  obtain ⟨T1, h1, hS1⟩ :=
    (isDefEqCastB_to_isDefEqTopB H bud env U v S.closed (fun i _ => hvPos i) hM S.syn_inv hwf
      hx1).hasTypeB_l
  obtain ⟨T2, h2, hS2⟩ :=
    (isDefEqCastB_to_isDefEqTopB H bud env U v S.closed (fun i _ => hvPos i) hM S.syn_inv hwf
      hx2).hasTypeB_l
  obtain ⟨w1, hww1, hBw1, hTy1⟩ := spineTyEq_apps_const_hasTypeB hS1
  obtain ⟨w2, hww2, hBw2, hTy2⟩ := spineTyEq_apps_const_hasTypeB hS2
  have hwus1 := vExpr_levelWF_apps_const (ps1 ++ idxs1) (isDefEqB_levelWF S.closed hTy1).1
  have hwus2 := vExpr_levelWF_apps_const (ps2 ++ idxs2) (isDefEqB_levelWF S.closed hTy2).1
  obtain ⟨_, _, hMem1, _⟩ :=
    gEval_sound_sem_isDefEqB H bud env U v S.closed (fun i _ => hvPos i) hM hTy1 hS0.to_envRel
  obtain ⟨_, _, hMem2, _⟩ :=
    gEval_sound_sem_isDefEqB H bud env U v S.closed (fun i _ => hvPos i) hM hTy2 hS0.to_envRel
  simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hww1 hBw1] at hMem1
  simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hww2 hBw2] at hMem2
  rw [gEval_apps, gEval] at hMem1 hMem2
  have hS12 := isDefEqB_type_uniq_wf H bud env U v S.closed (fun i _ => hvPos i) hM S.syn_inv hwfB
    h1 h2
  have hSApp := (hS1.symm InBound bud env U v S.closed).trans_wf H bud env U v S.closed
    (fun i _ => hvPos i) hM S.syn_inv hwfB
    (hS12.trans_wf H bud env U v S.closed (fun i _ => hvPos i) hM S.syn_inv hwfB hS2)
  have hEv := hSApp.gEval_eq H bud env U v S.closed (fun i _ => hvPos i) hM hS0.to_envRel
  rw [gEval_apps, gEval_apps, gEval, gEval] at hEv
  have hPeelConst : ∀ {us : List VLevel} {args : List VExpr} {w : VLevel}
      (hTyA : HasTypeB InBound bud env U v Γ
        (VExpr.apps (.const (decl.types[d]'hd).name us) args) (.sort w))
      (hLenA : args.length = (decl.params ++ (decl.types[d]'hd).indices).length)
      (k : Nat) (hk : k < args.length),
        let tele := decl.params ++ (decl.types[d]'hd).indices
        let hkT : k < tele.length := hLenA ▸ hk
        let ρk := ((args.map (gEval H bud env U v M ρ0)).take k).reverse
        let Tk := gEval H bud env U v M ρk ((tele[k]'hkT).instL us)
        ∃ uk, uk.WF U ∧ InBound (uk.eval v) ∧
          H.mem Tk (gSortCar H bud env U v uk) ∧
          H.mem (gEval H bud env U v M ρ0 (args[k]'hk)) (gEffCar H bud env U v Tk) ∧
          gEffRel H bud env U v Tk (gEval H bud env U v M ρ0 (args[k]'hk)) Γ (args[k]'hk) := by
    intro us args w hTyA hLenA
    have hHead0 : ∃ Th, HasTypeB InBound bud env U v Γ (.const (decl.types[d]'hd).name us) Th := by
      have hPeelHd : ∀ (xs : List VExpr) (f0 T' : VExpr),
          HasTypeB InBound bud env U v Γ (VExpr.apps f0 xs) T' →
          ∃ Tf, HasTypeB InBound bud env U v Γ f0 Tf := by
        intro xs; induction xs with
        | nil => intro f0 T' h; exact ⟨T', h⟩
        | cons y ys ih2 =>
          intro f0 T' h
          obtain ⟨T1, h1⟩ := ih2 (.app f0 y) T' h
          obtain ⟨A, B, hf, _, _⟩ :=
            (isDefEqB_sem_type_inv H bud env U v S.closed (fun i _ => hvPos i) hM S.syn_inv h1
              hS0.to_envRel).1.2.2.2.1 f0 y rfl
          exact ⟨.forallE A B, hf⟩
      exact hPeelHd args _ _ hTyA
    obtain ⟨Th, hHead⟩ := hHead0
    obtain ⟨ci, hc0, hSort0, hGT0, hSp0⟩ :=
      (isDefEqB_const_gType_ok H hM S.syn_inv hHead).1 _ _ rfl
    rw [hcI] at hc0; injection hc0 with hci; subst hci
    have hclInd : (VExpr.foralls (decl.params ++ (decl.types[d]'hd).indices)
        (.sort decl.level)).ClosedN 0 := (S.closed.1 _ _ hcI).2
    have hEqF : ((decl.indTypeExpr (decl.types[d]'hd)).instL us) =
        VExpr.foralls ((decl.params ++ (decl.types[d]'hd).indices).map (·.instL us))
          ((VExpr.sort decl.level).instL us) :=
      vExpr_foralls_instL us (.sort decl.level) _
    rw [hEqF] at hSort0 hGT0 hSp0
    have hPeel := hasTypeB_apps_foralls_peel H S.closed (fun i _ => hvPos i) hM S.syn_inv hwfB hS0
      ((VExpr.sort decl.level).instL us) args
      ((decl.params ++ (decl.types[d]'hd).indices).map (·.instL us))
      (.const (decl.types[d]'hd).name us) (.sort w) [] (by simp [hLenA])
      (by rw [← hEqF]; exact VExpr.closedN_instL hclInd) hTyA
      (fun T0 hT0 => by
        obtain ⟨ci', hc', hEv'⟩ :=
          (isDefEqB_sem_type_inv H bud env U v S.closed (fun i _ => hvPos i) hM S.syn_inv hT0
            hS0.to_envRel).1.2.2.1 _ _ rfl
        rw [hcI] at hc'; injection hc' with hci'; subst hci'
        simpa [hEqF] using hEv')
      (by simpa using hSort0) (by simpa using hGT0) (by simpa using hSp0 Γ)
    intro k hk
    have hPk := hPeel k hk
    dsimp only at hPk ⊢
    rw [List.append_nil, List.getElem_map, List.map_reverse, List.map_take] at hPk
    exact hPk
  have hSpec1 := hPeelConst hTy1 (by simp [VInductDecl.numParams, hP1, hI1])
  have hSpec2 := hPeelConst hTy2 (by simp [VInductDecl.numParams, hP2, hI2])
  obtain ⟨hUsEq, hRelEq⟩ := hTag.ind_inj_sem hcI hwus1 hwus2 hww1 hBw1 hww2 hBw2 hMem1 hMem2
    (by simp [hP1, hI1]) (by simp [hP2, hI2]) hEv
  have hArgEq : ∀ (k : Nat) (hk1 : k < (ps1 ++ idxs1).length) (hk2 : k < (ps2 ++ idxs2).length),
      ∃ T, IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
        ((ps1 ++ idxs1)[k]'hk1) ((ps2 ++ idxs2)[k]'hk2) T := by
    intro k hk1 hk2
    obtain ⟨uk, _, hBuk, hMemTk, hMemAk, hRelAk⟩ := hSpec1 k hk1
    obtain ⟨_, _, _, _, _, hRelBk⟩ := hSpec2 k hk2
    have hEqk := hRelEq k (by simpa using hk1) (by simpa using hk2)
    simp only [List.getElem_map] at hEqk
    obtain ⟨A, hAB⟩ := isDefEqB_exists_of_gEffRel_eq H hBuk hMemTk hMemAk hRelAk hRelBk hEqk
    exact ⟨A, isDefEqB_to_isDefEqCastB hAB⟩
  refine ⟨hUsEq, fun i hi => ?_, fun j hj => ?_⟩
  · have h1 := hArgEq i (by simp; omega) (by simp; omega)
    simpa [List.getElem_append_left hi, List.getElem_append_left (by omega : i < ps2.length)]
      using h1
  · have h2 := hArgEq (ps1.length + j) (by simp; omega) (by simp; omega)
    have hEqP : ps1.length = ps2.length := by omega
    simpa [List.getElem_append_right (Nat.le_add_right ps1.length j),
      List.getElem_append_right (by omega : ps2.length ≤ ps1.length + j), hEqP] using h2

/-- Base case: `VEnv.empty` satisfies `GEnvIndState H bud VEnv.empty` for ANY `H` and `bud`! -/
theorem gEnvIndState_empty {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) :
    GEnvIndState H bud Spec.VEnv.empty where
  closed := ⟨(fun _ _ hc => nomatch hc), (fun _ hd => False.elim hd)⟩
  uses_only := envUsesOnlyDeclared_empty
  syn_inv :=
    { pi_inv := fun _ _ h => nomatch h
      no_sort := fun _ h => nomatch h
      no_forallE := fun _ h => nomatch h
      no_app := fun _ h => nomatch h
      const_ty := fun _ _ h => nomatch h
      lam_ty := fun _ _ h => nomatch h
      const_ty_equiv := by intro _ _ _ _ _ _ hc; cases hc }
  lam_inv_cast := fun _ _ h => nomatch h
  ambient_model := fun _ _ _ _ _ _ =>
    ⟨fun _ _ => H.empty,
      ⟨(fun hc => nomatch hc),
       (fun hc => nomatch hc),
       (fun hd => False.elim hd)⟩,
      ⟨(fun _ _ _ => rfl),
       (fun hc => nomatch hc),
       (fun hc => nomatch hc),
       (fun hc => nomatch hc)⟩⟩

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 AmbientExt
#assert_std3 AmbientExt.refl
#assert_std3 AmbientExt.trans
#assert_std3 isDefEqB_mono_ambient
#assert_std3 hasTypeB_mono_ambient
#assert_std3 ctxWfB_mono_ambient
#assert_std3 isDefEqCastB_mono_ambient
#assert_std3 GEnvModelOn
#assert_std3 GEnvModelOn.to_gEnvModel
#assert_std3 GEnvModelOn.of_gEnvModel
#assert_std3 vExpr_hasConst_instL
#assert_std3 gEval_congr_M
#assert_std3 gTypeSem_congr_M
#assert_std3 gSpineSyn_congr_M
#assert_std3 GEnvModelOn.update_fresh
#assert_std3 natToVLevel
#assert_std3 natToVLevel_inj
#assert_std3 gApps
#assert_std3 gApps_nil
#assert_std3 gApps_cons
#assert_std3 gApps_append
#assert_std3 gEval_apps
#assert_std3 gIndTagSet
#assert_std3 gIndTag
#assert_std3 gIndTagSet_mem_powerset
#assert_std3 gIndTag_mem_gTagPool0
#assert_std3 gIndTag_mem_U1
#assert_std3 gIndTag_fst
#assert_std3 gIndTag_congr_lvl
#assert_std3 gIndTag_inj
#assert_std3 gTag_gSort_fst
#assert_std3 gTag_gPi_fst
#assert_std3 gTag_gNeut_fst
#assert_std3 gNeutCar
#assert_std3 gTaggedDataType
#assert_std3 gTag_gTaggedDataType
#assert_std3 gSyn_gTaggedDataType
#assert_std3 isGTypeAt_gTaggedDataType
#assert_std3 gEffCar_gTaggedDataType
#assert_std3 gEffRel_gTaggedDataType_ctor
#assert_std3 gTaggedNeut
#assert_std3 gTag_gTaggedNeut
#assert_std3 gSyn_gTaggedNeut
#assert_std3 gTaggedNeut_congr_lvl
#assert_std3 gTaggedNeut_mem_gSortCar
#assert_std3 GTagSpec
#assert_std3 GTagSpec.update_fresh
#assert_std3 isDefEqB_exists_of_gEffRel_eq
#assert_std3 tyEqGen_to_isDefEqCastB
#assert_std3 isDefEqCastB_sort_of_gSyn_eq
#assert_std3 GEnvIndState
#assert_std3 GEnvIndState.to_gEnvModel_with_tag
#assert_std3 GEnvIndState.to_gEnvModel
#assert_std3 GEnvIndState.to_pi_ind_disj
#assert_std3 GEnvIndState.to_sort_ind_disj
#assert_std3 GEnvIndState.to_quot_inj
#assert_std3 GEnvIndState.to_ind_inj
#assert_std3 gEnvIndState_empty
