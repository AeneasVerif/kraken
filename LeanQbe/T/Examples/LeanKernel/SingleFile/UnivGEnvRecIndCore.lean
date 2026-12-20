/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
public import LeanQbe.T.Examples.LeanKernel.Spec.ModelIndBase
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Shared Glued Inductive Core (`GEnvModelOn`, `gIndTag`, Telescopes, W-Type Helpers)
(`SingleFile/UnivGEnvRecIndCore`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) shared foundation for general recursive
Phase-1 inductive `GEnvModel` extensions:

1. **Compositional Glued Environment Models (`GEnvModelOn`)**:
   - Evaluates `(envSub, budSub)` inside ANY ambient `(bud, env)` extending `(budSub, envSub)`,
     allowing clean chaining (`VEnv.empty → envEq → envQuot → envNat → envBool → ...`) without
     re-gluing, with `to_gEnvModel`, `empty`, `mono_bud`, `extend_fresh`, and `IsDefEqB` lifting.
2. **Name- & Argument-Tagged Inductive Tags (`gIndTag`)**:
   - Tag `3` (`H.pair (H.natVal 3) payload`) with `payload ∈ H.powerset (encBaseW H)` (so it lives
     in BOTH `gTagPool0 H` for `Prop` inductives AND `H.U 1` for `Type` inductives!),
   - Encodes `(I : VName, us : List VLevel / Equiv, psRel, idxsRel)` injectively (`gIndTag_inj`),
   - Disjoint from `gSort` (`0`), `gPi` (`1`), and `gNeut` (`2`),
   - Uniform `pi_ind_disj_of_gIndTag`, `sort_ind_disj_of_gIndTag`, and `ind_inj_of_gIndTag`!
3. **Glued Telescope & W-Type Primitives**:
   - `foldGApps`, `curriedGLam`, `curriedGPi`, `GTeleMem`, `GTeleRel`, `gTeleSet`,
   - `gWSet`: clean wrapper around `H.wtype_exists` exposing `H.pair s (H.rawLam (B s) f)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvRecIndCore

open scoped LeanQbe.T.BvHom
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivGEnvRecIndCore leaked arch imports: {arch.toList}"

public section

/-! ## 1. Compositional `GEnvModelOn` & `IsDefEqB` Lifting -/

/-- Glued environment model restricted to sub-environment `(envSub, budSub)` inside ambient
`(bud, env)`! Chaining extensions inside one ambient `(bud, env)` needs zero re-gluing, and at
`envSub = env`, `budSub = bud` it yields `GEnvModel H bud env U v M` directly. -/
structure GEnvModelOn {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (env : Spec.VEnv) (envSub : Spec.VEnv) (budSub : VBudget)
    (U : Nat) (v : Nat → Nat) (M : VName → List VLevel → H.Val) : Prop where
  const_congr : ∀ {c ci ls1 ls2},
    envSub.constants c = some ci →
    ls1.length = ci.uvars → ls2.length = ci.uvars →
    (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) →
    VLevel.ListEquiv ls1 ls2 →
    budSub.okConst c (ls1.map (VLevel.eval v)) →
    M c ls1 = M c ls2
  const_ok : ∀ {c ci ls},
    envSub.constants c = some ci →
    ls.length = ci.uvars →
    (∀ l ∈ ls, l.WF U) →
    budSub.okConst c (ls.map (VLevel.eval v)) →
    (∃ u, u.WF U ∧ InBound (u.eval v) ∧
      H.mem (gEval H bud env U v M [] (ci.type.instL ls)) (gSortCar H bud env U v u)) ∧
    GTypeSem H bud env U v M [] (ci.type.instL ls) ∧
    H.mem (M c ls) (gEffCar H bud env U v (gEval H bud env U v M [] (ci.type.instL ls))) ∧
    (∀ Δ, gSpineSyn H bud env U v M [] (ci.type.instL ls) Δ []) ∧
    (∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] (ci.type.instL ls)) (M c ls) Δ
      (.const c ls))
  defeq_ok : ∀ {df ls},
    envSub.defeqs df →
    ls.length = df.uvars →
    (∀ l ∈ ls, l.WF U) →
    budSub.okDefEq df (ls.map (VLevel.eval v)) →
    gEval H bud env U v M [] (df.lhs.instL ls) = gEval H bud env U v M [] (df.rhs.instL ls) ∧
    (∃ u, u.WF U ∧ InBound (u.eval v) ∧
      H.mem (gEval H bud env U v M [] (df.type.instL ls)) (gSortCar H bud env U v u)) ∧
    GTypeSem H bud env U v M [] (df.type.instL ls) ∧
    H.mem (gEval H bud env U v M [] (df.lhs.instL ls))
      (gEffCar H bud env U v (gEval H bud env U v M [] (df.type.instL ls))) ∧
    (∀ l, l.WF U → InBound (l.eval v) →
      H.mem (gEval H bud env U v M [] (df.lhs.instL ls)) (gSortCar H bud env U v l) →
      GTypeSem H bud env U v M [] (df.lhs.instL ls) ∧
      GTypeSem H bud env U v M [] (df.rhs.instL ls)) ∧
    (∀ A B, df.lhs.instL ls = .forallE A B →
      ∀ Δ, gSpineSyn H bud env U v M [] (df.lhs.instL ls) Δ []) ∧
    (∀ A B, df.rhs.instL ls = .forallE A B →
      ∀ Δ, gSpineSyn H bud env U v M [] (df.rhs.instL ls) Δ []) ∧
    (∀ Δ, gSpineSyn H bud env U v M [] (df.type.instL ls) Δ []) ∧
    (∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] (df.type.instL ls))
      (gEval H bud env U v M [] (df.lhs.instL ls)) Δ (df.lhs.instL ls)) ∧
    (∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] (df.type.instL ls))
      (gEval H bud env U v M [] (df.rhs.instL ls)) Δ (df.rhs.instL ls))

theorem GEnvModelOn.to_gEnvModel {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {M : VName → List VLevel → H.Val}
    (h : GEnvModelOn H bud env env bud U v M) : GEnvModel H bud env U v M :=
  ⟨h.const_congr, h.const_ok, h.defeq_ok⟩

theorem GEnvModelOn.of_gEnvModel {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {M : VName → List VLevel → H.Val}
    (h : GEnvModel H bud env U v M) : GEnvModelOn H bud env env bud U v M :=
  ⟨h.const_congr, h.const_ok, h.defeq_ok⟩

theorem gEnvModelOn_empty {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)
    (M : VName → List VLevel → H.Val) :
    GEnvModelOn H bud env Spec.VEnv.empty VBudget.empty U v M :=
  ⟨(fun hc => by cases hc), (fun hc => by cases hc), (fun hd => False.elim hd)⟩

theorem GEnvModelOn.mono_bud {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env envSub : Spec.VEnv} {bud1 bud2 : VBudget}
    {U : Nat} {v : Nat → Nat} {M : VName → List VLevel → H.Val}
    (hC : ∀ c us, bud1.okConst c us → bud2.okConst c us)
    (hD : ∀ df us, bud1.okDefEq df us → bud2.okDefEq df us)
    (h : GEnvModelOn H bud env envSub bud2 U v M) :
    GEnvModelOn H bud env envSub bud1 U v M :=
  ⟨fun hc h1 h2 w1 w2 heq hok => h.const_congr hc h1 h2 w1 w2 heq (hC _ _ hok),
   fun hc h1 w1 hok => h.const_ok hc h1 w1 (hC _ _ hok),
   fun hd h1 w1 hok => h.defeq_ok hd h1 w1 (hD _ _ hok)⟩

theorem gEval_congr_hasConst {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)
    {M1 M2 : VName → List VLevel → H.Val} {p : VName → Bool}
    (hM : ∀ c ls, p c = false → M1 c ls = M2 c ls) :
    ∀ {e : VExpr} (ρ : List H.Val), e.hasConst p = false →
      gEval H bud env U v M1 ρ e = gEval H bud env U v M2 ρ e
  | .bvar _, _, _ => rfl
  | .sort _, _, _ => rfl
  | .const c ls, _, he => hM c ls he
  | .app f a, ρ, he => by
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at he
    simp only [gEval, gEval_congr_hasConst H bud env U v hM ρ he.1,
      gEval_congr_hasConst H bud env U v hM ρ he.2]
  | .lam A b, ρ, he => by
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at he
    simp only [gEval, gEval_congr_hasConst H bud env U v hM ρ he.1]
    congr 1; funext x; exact gEval_congr_hasConst H bud env U v hM (x :: ρ) he.2
  | .forallE A B, ρ, he => by
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at he
    simp only [gEval, gEval_congr_hasConst H bud env U v hM ρ he.1]
    congr 1; funext x; exact gEval_congr_hasConst H bud env U v hM (x :: ρ) he.2

theorem gTypeSem_congr_hasConst {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)
    {M1 M2 : VName → List VLevel → H.Val} {p : VName → Bool}
    (hM : ∀ c ls, p c = false → M1 c ls = M2 c ls) :
    ∀ {e : VExpr} (ρ : List H.Val), e.hasConst p = false →
      (GTypeSem H bud env U v M1 ρ e ↔ GTypeSem H bud env U v M2 ρ e)
  | .sort _, _, _ => Iff.rfl
  | .bvar _, _, he | .const _ _, _, he | .app _ _, _, he | .lam _ _, _, he => by
    simp only [GTypeSem, gEval_congr_hasConst H bud env U v hM _ he]
  | .forallE A B, ρ, he => by
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at he
    simp only [GTypeSem, gEval_congr_hasConst H bud env U v hM ρ he.1]
    constructor
    · rintro ⟨u, hw, hB, hA, hRest⟩
      exact ⟨u, hw, hB, hA, fun x hx =>
        (gTypeSem_congr_hasConst H bud env U v hM (x :: ρ) he.2).mp (hRest x hx)⟩
    · rintro ⟨u, hw, hB, hA, hRest⟩
      exact ⟨u, hw, hB, hA, fun x hx =>
        (gTypeSem_congr_hasConst H bud env U v hM (x :: ρ) he.2).mpr (hRest x hx)⟩

theorem gSpineSyn_congr_hasConst {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)
    {M1 M2 : VName → List VLevel → H.Val} {p : VName → Bool}
    (hM : ∀ c ls, p c = false → M1 c ls = M2 c ls) :
    ∀ {e : VExpr} (ρ : List H.Val) (Δ σ : List VExpr), e.hasConst p = false →
      (gSpineSyn H bud env U v M1 ρ e Δ σ ↔ gSpineSyn H bud env U v M2 ρ e Δ σ)
  | .bvar _, _, _, _, he | .sort _, _, _, _, he | .const _ _, _, _, _, he
  | .app _ _, _, _, _, he | .lam _ _, _, _, _, he => by
    simp only [gSpineSyn, gEval_congr_hasConst H bud env U v hM _ he]
  | .forallE A B, ρ, Δ, σ, he => by
    have hE := gEval_congr_hasConst H bud env U v hM ρ he
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at he
    have hA := gEval_congr_hasConst H bud env U v hM ρ he.1
    simp only [gSpineSyn, hE, hA]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun pre Δ' x ea hcc hx hrel =>
        (gSpineSyn_congr_hasConst H bud env U v hM (x :: ρ) Δ' _ he.2).mp
          (h3 pre Δ' x ea hcc hx hrel)⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun pre Δ' x ea hcc hx hrel =>
        (gSpineSyn_congr_hasConst H bud env U v hM (x :: ρ) Δ' _ he.2).mpr
          (h3 pre Δ' x ea hcc hx hrel)⟩

/-- Updating `M` ONLY on names not in `envSub.constants` preserves `GEnvModelOn` on `envSub`! -/
theorem GEnvModelOn.extend_fresh {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env envSub : Spec.VEnv} {budSub : VBudget}
    {U : Nat} {v : Nat → Nat} {M1 M2 : VName → List VLevel → H.Val}
    (huses : EnvUsesOnlyDeclared envSub)
    (hM1 : GEnvModelOn H bud env envSub budSub U v M1)
    (hAgree : ∀ c ls, (envSub.constants c).isSome = true → M1 c ls = M2 c ls) :
    GEnvModelOn H bud env envSub budSub U v M2 := by
  have hAg : ∀ c ls, (envSub.constants c).isNone = false → M1 c ls = M2 c ls := fun c ls h => by
    apply hAgree c ls
    cases hc : envSub.constants c <;> simp [hc] at h ⊢
  refine ⟨?_, ?_, ?_⟩
  · intro c ci ls1 ls2 hc h1 h2 w1 w2 heq hok
    have hs : (envSub.constants c).isSome = true := by simp [hc]
    rw [← hAgree c ls1 hs, ← hAgree c ls2 hs]
    exact hM1.const_congr hc h1 h2 w1 w2 heq hok
  · intro c ci ls hc hlen hwf hok
    have hs : (envSub.constants c).isSome = true := by simp [hc]
    have hu : (ci.type.instL ls).hasConst (fun n => (envSub.constants n).isNone) = false := by
      rw [hasConst_instL]; exact huses.1 c ci hc
    obtain ⟨h1, h2, h3, h4, h5⟩ := hM1.const_ok hc hlen hwf hok
    have hEv := gEval_congr_hasConst H bud env U v hAg [] hu
    rw [← hAgree c ls hs, ← hEv]
    refine ⟨h1, (gTypeSem_congr_hasConst H bud env U v hAg [] hu).mp h2, h3,
      fun Δ => (gSpineSyn_congr_hasConst H bud env U v hAg [] Δ [] hu).mp (h4 Δ), h5⟩
  · intro df ls hdf hlen hwf hok
    obtain ⟨hul, hur, hut⟩ := huses.2 df hdf
    have hl : (df.lhs.instL ls).hasConst (fun n => (envSub.constants n).isNone) = false := by
      rw [hasConst_instL]; exact hul
    have hr : (df.rhs.instL ls).hasConst (fun n => (envSub.constants n).isNone) = false := by
      rw [hasConst_instL]; exact hur
    have ht : (df.type.instL ls).hasConst (fun n => (envSub.constants n).isNone) = false := by
      rw [hasConst_instL]; exact hut
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hM1.defeq_ok hdf hlen hwf hok
    have hEl := gEval_congr_hasConst H bud env U v hAg [] hl
    have hEr := gEval_congr_hasConst H bud env U v hAg [] hr
    have hEt := gEval_congr_hasConst H bud env U v hAg [] ht
    rw [← hEl, ← hEr, ← hEt]
    refine ⟨h1, h2, (gTypeSem_congr_hasConst H bud env U v hAg [] ht).mp h3, h4,
      fun l hwl hBl hmem =>
        ⟨(gTypeSem_congr_hasConst H bud env U v hAg [] hl).mp (h5 l hwl hBl hmem).1,
         (gTypeSem_congr_hasConst H bud env U v hAg [] hr).mp (h5 l hwl hBl hmem).2⟩,
      fun A B heq Δ => (gSpineSyn_congr_hasConst H bud env U v hAg [] Δ [] hl).mp (h6 A B heq Δ),
      fun A B heq Δ => (gSpineSyn_congr_hasConst H bud env U v hAg [] Δ [] hr).mp (h7 A B heq Δ),
      fun Δ => (gSpineSyn_congr_hasConst H bud env U v hAg [] Δ [] ht).mp (h8 Δ), h9, h10⟩

/-- Lift any `IsDefEqB` derivation from `(budSub, envSub)` into ambient `(bud, env)`. -/
theorem isDefEqB_lift_env {InBound : Nat → Prop} {budSub bud : VBudget} {envSub env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 T : VExpr}
    (hle : envSub.LE env)
    (hC : ∀ c us, budSub.okConst c us → bud.okConst c us)
    (hD : ∀ df us, budSub.okDefEq df us → bud.okDefEq df us)
    (h : IsDefEqB InBound budSub envSub U v Γ e1 e2 T) :
    IsDefEqB InBound bud env U v Γ e1 e2 T := by
  induction h with
  | bvar hl => exact .bvar hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 heq hB => exact .sortDF h1 h2 heq hB
  | constDF hc h1 h2 w1 w2 heq hok =>
    exact .constDF (hle.1 _ _ hc) h1 h2 w1 w2 heq (hC _ _ hok)
  | appDF _ _ ih1 ih2 => exact .appDF ih1 ih2
  | lamDF hBu _ _ ih1 ih2 => exact .lamDF hBu ih1 ih2
  | forallEDF hBu hBw _ _ ih1 ih2 => exact .forallEDF hBu hBw ih1 ih2
  | defeq hBu _ _ ih1 ih2 => exact .defeq hBu ih1 ih2
  | beta hBu _ _ _ ih1 ih2 ih3 => exact .beta hBu ih1 ih2 ih3
  | eta hBu _ _ ih1 ih2 => exact .eta hBu ih1 ih2
  | proofIrrel _ _ _ ih1 ih2 ih3 => exact .proofIrrel ih1 ih2 ih3
  | extra hd hl hw hok => exact .extra (hle.2 _ hd) hl hw (hD _ _ hok)

/-! ## 2. Name- & Argument-Tagged Inductive Tags (`gIndTag`) & Uniform CR Discharges -/

section GIndTagSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound)

/-- Predicate over `Nat` injectively encoding `(I, us / Equiv, psRel, idxsRel)` inside `encBaseW`.
Tags `4/5/6` record list lengths so even empty predicates retain exact arity! -/
@[expose] def gIndTagPred (I : VName) (us : List VLevel)
    (psRel idxsRel : List (List VExpr → VExpr → Prop)) (n : Nat) : Prop :=
  n = natPair 0 (natOfVName I) ∨
  (∃ (i : Nat) (hi : i < us.length) (l' : VLevel),
    n = natPair 1 (natPair i (natOfVLevel l')) ∧ (us[i]'hi).Equiv l') ∨
  (∃ (i : Nat) (hi : i < psRel.length) (Δ : List VExpr) (e : VExpr),
    n = natPair 2 (natPair i (natOfCtxExpr Δ e)) ∧ (psRel[i]'hi) Δ e) ∨
  (∃ (j : Nat) (hj : j < idxsRel.length) (Δ : List VExpr) (e : VExpr),
    n = natPair 3 (natPair j (natOfCtxExpr Δ e)) ∧ (idxsRel[j]'hj) Δ e) ∨
  n = natPair 4 us.length ∨
  n = natPair 5 psRel.length ∨
  n = natPair 6 idxsRel.length

/-- Encoded subset of `encBaseW H` carrying `gIndTagPred`. -/
@[expose] noncomputable def gIndTagPayload (I : VName) (us : List VLevel)
    (psRel idxsRel : List (List VExpr → VExpr → Prop)) : H.Val :=
  H.sep (fun w => ∃ n, w = dWOfNat H n ∧ gIndTagPred I us psRel idxsRel n) (encBaseW H)

/-- Canonical tag-3 inductive tag `gIndTag H I us psRel idxsRel`: lives in BOTH `gTagPool0 H`
(hosting `Prop` inductives) AND `H.U 1` (hosting `Type` inductives), disjoint from `gSort` (`0`),
`gPi` (`1`), and `gNeut` (`2`)! -/
@[expose] noncomputable def gIndTag (I : VName) (us : List VLevel)
    (psRel idxsRel : List (List VExpr → VExpr → Prop)) : H.Val :=
  H.pair (H.natVal 3) (gIndTagPayload H I us psRel idxsRel)

theorem gIndTagPayload_mem_powerset (I : VName) (us : List VLevel)
    (psRel idxsRel : List (List VExpr → VExpr → Prop)) :
    H.mem (gIndTagPayload H I us psRel idxsRel) (H.powerset (encBaseW H)) :=
  H.mem_powerset.mpr fun _ hw => (H.mem_sep.mp hw).1

theorem gIndTag_mem_gTagPool0 (I : VName) (us : List VLevel)
    (psRel idxsRel : List (List VExpr → VExpr → Prop)) :
    H.mem (gIndTag H I us psRel idxsRel) (gTagPool0 H) := by
  unfold gTagPool0 gIndTag
  exact (mem_gUnion_iff H).mpr (Or.inr ((mem_gUnion_iff H).mpr
    (Or.inr (H.mem_image.mpr ⟨_, gIndTagPayload_mem_powerset H I us psRel idxsRel, rfl⟩))))

theorem gIndTag_mem_U1 (I : VName) (us : List VLevel)
    (psRel idxsRel : List (List VExpr → VExpr → Prop)) :
    H.mem (gIndTag H I us psRel idxsRel) (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
  (H.groth_U 1 (Nat.le_refl 1) H.inBound_one).1 _ _
    (gIndTag_mem_gTagPool0 H I us psRel idxsRel) (gTagPool0_mem_U1 H)

theorem mem_gIndTagPayload_iff {I : VName} {us : List VLevel}
    {psRel idxsRel : List (List VExpr → VExpr → Prop)} {n : Nat} :
    H.mem (dWOfNat H n) (gIndTagPayload H I us psRel idxsRel) ↔
      gIndTagPred I us psRel idxsRel n := by
  unfold gIndTagPayload; rw [H.mem_sep]
  constructor
  · rintro ⟨_, m, heq, hp⟩; rw [dWOfNat_inj H heq]; exact hp
  · intro hp; exact ⟨dWOfNat_mem_encBaseW H n, n, rfl, hp⟩

private theorem listEquiv_iff_getElem {us1 us2 : List VLevel} :
    VLevel.ListEquiv us1 us2 ↔
      us1.length = us2.length ∧
      ∀ (i : Nat) (h1 : i < us1.length) (h2 : i < us2.length), (us1[i]'h1).Equiv (us2[i]'h2) := by
  induction us1 generalizing us2 with
  | nil =>
    cases us2 with
    | nil => exact ⟨fun _ => ⟨rfl, fun _ h => nomatch h⟩, fun _ => .nil⟩
    | cons _ _ => exact ⟨(fun h => by cases h), (fun ⟨hl, _⟩ => by cases hl)⟩
  | cons a as ih =>
    cases us2 with
    | nil => exact ⟨(fun h => by cases h), (fun ⟨hl, _⟩ => by cases hl)⟩
    | cons b bs =>
      constructor
      · intro h; cases h with | cons hab htl =>
        obtain ⟨hl, hall⟩ := ih.mp htl
        refine ⟨by simp [hl], fun i h1 h2 => ?_⟩
        cases i with
        | zero => exact hab
        | succ k => exact hall k (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
      · rintro ⟨hl, hall⟩
        refine .cons (hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
          (ih.mpr ⟨by simp at hl; omega,
            fun k h1 h2 => hall (k + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)⟩)

theorem gIndTag_congr {I : VName} {us1 us2 : List VLevel}
    {ps1 ps2 idxs1 idxs2 : List (List VExpr → VExpr → Prop)}
    (hus : VLevel.ListEquiv us1 us2)
    (hpLen : ps1.length = ps2.length)
    (hpEq : ∀ (i : Nat) (h1 : i < ps1.length) (h2 : i < ps2.length) Δ e,
      (ps1[i]'h1) Δ e ↔ (ps2[i]'h2) Δ e)
    (hiLen : idxs1.length = idxs2.length)
    (hiEq : ∀ (j : Nat) (h1 : j < idxs1.length) (h2 : j < idxs2.length) Δ e,
      (idxs1[j]'h1) Δ e ↔ (idxs2[j]'h2) Δ e) :
    gIndTag H I us1 ps1 idxs1 = gIndTag H I us2 ps2 idxs2 := by
  obtain ⟨huLen, huEq⟩ := listEquiv_iff_getElem.mp hus
  unfold gIndTag; congr 1; apply H.ext; intro w
  unfold gIndTagPayload; simp only [H.mem_sep]
  have hPred : ∀ n, gIndTagPred I us1 ps1 idxs1 n ↔ gIndTagPred I us2 ps2 idxs2 n := fun n => by
    unfold gIndTagPred
    constructor
    · rintro (h | ⟨i, hi, l', h, he⟩ | ⟨i, hi, Δ, e, h, hp⟩ | ⟨j, hj, Δ, e, h, hp⟩ | h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨i, huLen ▸ hi, l', h,
          VLevel.equiv_trans (VLevel.equiv_symm (huEq i hi (huLen ▸ hi))) he⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨i, hpLen ▸ hi, Δ, e, h, (hpEq i hi (hpLen ▸ hi) Δ e).mp hp⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hiLen ▸ hj, Δ, e, h,
          (hiEq j hj (hiLen ▸ hj) Δ e).mp hp⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (huLen ▸ h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hpLen ▸ h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hiLen ▸ h))))))
    · rintro (h | ⟨i, hi, l', h, he⟩ | ⟨i, hi, Δ, e, h, hp⟩ | ⟨j, hj, Δ, e, h, hp⟩ | h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨i, huLen.symm ▸ hi, l', h,
          VLevel.equiv_trans (huEq i (huLen.symm ▸ hi) hi) he⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨i, hpLen.symm ▸ hi, Δ, e, h,
          (hpEq i (hpLen.symm ▸ hi) hi Δ e).mpr hp⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hiLen.symm ▸ hj, Δ, e, h,
          (hiEq j (hiLen.symm ▸ hj) hj Δ e).mpr hp⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (huLen.symm ▸ h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hpLen.symm ▸ h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hiLen.symm ▸ h))))))
  constructor
  · rintro ⟨hw, n, rfl, hp⟩; exact ⟨hw, n, rfl, (hPred n).mp hp⟩
  · rintro ⟨hw, n, rfl, hp⟩; exact ⟨hw, n, rfl, (hPred n).mpr hp⟩

/-- Full injectivity of `gIndTag`: recovers `I1 = I2`, `VLevel.ListEquiv us1 us2`, parameter
predicate equality, and index predicate equality! -/
theorem gIndTag_inj {I1 I2 : VName} {us1 us2 : List VLevel}
    {ps1 ps2 idxs1 idxs2 : List (List VExpr → VExpr → Prop)}
    (h : gIndTag H I1 us1 ps1 idxs1 = gIndTag H I2 us2 ps2 idxs2) :
    I1 = I2 ∧
    VLevel.ListEquiv us1 us2 ∧
    ps1.length = ps2.length ∧
    (∀ (i : Nat) (h1 : i < ps1.length) (h2 : i < ps2.length) Δ e,
      (ps1[i]'h1) Δ e ↔ (ps2[i]'h2) Δ e) ∧
    idxs1.length = idxs2.length ∧
    (∀ (j : Nat) (h1 : j < idxs1.length) (h2 : j < idxs2.length) Δ e,
      (idxs1[j]'h1) Δ e ↔ (idxs2[j]'h2) Δ e) := by
  have hPay : gIndTagPayload H I1 us1 ps1 idxs1 = gIndTagPayload H I2 us2 ps2 idxs2 :=
    (H.pair_inj h).2
  have hIff : ∀ n, gIndTagPred I1 us1 ps1 idxs1 n ↔ gIndTagPred I2 us2 ps2 idxs2 n := fun n => by
    rw [← mem_gIndTagPayload_iff H, hPay, mem_gIndTagPayload_iff H]
  have hTagEq : ∀ {t1 t2 a1 a2 : Nat}, natPair t1 a1 = natPair t2 a2 → t1 = t2 ∧ a1 = a2 :=
    natPair_inj
  have hName : I1 = I2 := by
    have h0 := (hIff (natPair 0 (natOfVName I1))).mp (Or.inl rfl)
    rcases h0 with h1 | ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩
      | h1 | h1 | h1
    · exact natOfVName_inj (hTagEq h1).2
    all_goals exact False.elim (by have := (hTagEq h1).1; omega)
  have huLen : us1.length = us2.length := by
    have h4 := (hIff (natPair 4 us1.length)).mp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    rcases h4 with h1 | ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩
      | h1 | h1 | h1
    · exact False.elim (by have := (hTagEq h1).1; omega)
    · exact False.elim (by have := (hTagEq h1).1; omega)
    · exact False.elim (by have := (hTagEq h1).1; omega)
    · exact False.elim (by have := (hTagEq h1).1; omega)
    · exact (hTagEq h1).2
    · exact False.elim (by have := (hTagEq h1).1; omega)
    · exact False.elim (by have := (hTagEq h1).1; omega)
  have hpLen : ps1.length = ps2.length := by
    have h5 := (hIff (natPair 5 ps1.length)).mp
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    rcases h5 with h1 | ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩
      | h1 | h1 | h1
    · exact False.elim (by have := (hTagEq h1).1; omega)
    · exact False.elim (by have := (hTagEq h1).1; omega)
    · exact False.elim (by have := (hTagEq h1).1; omega)
    · exact False.elim (by have := (hTagEq h1).1; omega)
    · exact False.elim (by have := (hTagEq h1).1; omega)
    · exact (hTagEq h1).2
    · exact False.elim (by have := (hTagEq h1).1; omega)
  have hiLen : idxs1.length = idxs2.length := by
    have h6 := (hIff (natPair 6 idxs1.length)).mp
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
    rcases h6 with h1 | ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩
      | h1 | h1 | h1
    · exact False.elim (by have := (hTagEq h1).1; omega)
    · exact False.elim (by have := (hTagEq h1).1; omega)
    · exact False.elim (by have := (hTagEq h1).1; omega)
    · exact False.elim (by have := (hTagEq h1).1; omega)
    · exact False.elim (by have := (hTagEq h1).1; omega)
    · exact False.elim (by have := (hTagEq h1).1; omega)
    · exact (hTagEq h1).2
  have huEq : VLevel.ListEquiv us1 us2 := by
    refine listEquiv_iff_getElem.mpr ⟨huLen, fun i h1 h2 => ?_⟩
    have hm := (hIff (natPair 1 (natPair i (natOfVLevel (us1[i]'h1))))).mp
      (Or.inr (Or.inl ⟨i, h1, us1[i]'h1, rfl, VLevel.equiv_refl _⟩))
    rcases hm with hx | ⟨i', hi', l', hx, heq⟩ | ⟨_, _, _, _, hx, _⟩ | ⟨_, _, _, _, hx, _⟩
      | hx | hx | hx
    · exact False.elim (by have := (hTagEq hx).1; omega)
    · obtain ⟨hiEq, hlEq⟩ := natPair_inj (hTagEq hx).2
      subst hiEq; have := natOfVLevel_inj hlEq; subst this
      exact VLevel.equiv_symm heq
    all_goals exact False.elim (by have := (hTagEq hx).1; omega)
  have hpEq : ∀ (i : Nat) (h1 : i < ps1.length) (h2 : i < ps2.length) Δ e,
      (ps1[i]'h1) Δ e ↔ (ps2[i]'h2) Δ e := fun i h1 h2 Δ e => by
    constructor
    · intro hp
      have hm := (hIff (natPair 2 (natPair i (natOfCtxExpr Δ e)))).mp
        (Or.inr (Or.inr (Or.inl ⟨i, h1, Δ, e, rfl, hp⟩)))
      rcases hm with hx | ⟨_, _, _, hx, _⟩ | ⟨i', hi', Δ', e', hx, hp'⟩ | ⟨_, _, _, _, hx, _⟩
        | hx | hx | hx
      · exact False.elim (by have := (hTagEq hx).1; omega)
      · exact False.elim (by have := (hTagEq hx).1; omega)
      · obtain ⟨hiEq, hce⟩ := natPair_inj (hTagEq hx).2
        obtain ⟨hΔ, he⟩ := natOfCtxExpr_inj hce
        subst hiEq; subst hΔ; subst he; exact hp'
      all_goals exact False.elim (by have := (hTagEq hx).1; omega)
    · intro hp
      have hm := (hIff (natPair 2 (natPair i (natOfCtxExpr Δ e)))).mpr
        (Or.inr (Or.inr (Or.inl ⟨i, h2, Δ, e, rfl, hp⟩)))
      rcases hm with hx | ⟨_, _, _, hx, _⟩ | ⟨i', hi', Δ', e', hx, hp'⟩ | ⟨_, _, _, _, hx, _⟩
        | hx | hx | hx
      · exact False.elim (by have := (hTagEq hx).1; omega)
      · exact False.elim (by have := (hTagEq hx).1; omega)
      · obtain ⟨hiEq, hce⟩ := natPair_inj (hTagEq hx).2
        obtain ⟨hΔ, he⟩ := natOfCtxExpr_inj hce
        subst hiEq; subst hΔ; subst he; exact hp'
      all_goals exact False.elim (by have := (hTagEq hx).1; omega)
  have hiEq : ∀ (j : Nat) (h1 : j < idxs1.length) (h2 : j < idxs2.length) Δ e,
      (idxs1[j]'h1) Δ e ↔ (idxs2[j]'h2) Δ e := fun j h1 h2 Δ e => by
    constructor
    · intro hp
      have hm := (hIff (natPair 3 (natPair j (natOfCtxExpr Δ e)))).mp
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, h1, Δ, e, rfl, hp⟩))))
      rcases hm with hx | ⟨_, _, _, hx, _⟩ | ⟨_, _, _, _, hx, _⟩ | ⟨j', hj', Δ', e', hx, hp'⟩
        | hx | hx | hx
      · exact False.elim (by have := (hTagEq hx).1; omega)
      · exact False.elim (by have := (hTagEq hx).1; omega)
      · exact False.elim (by have := (hTagEq hx).1; omega)
      · obtain ⟨hjEq, hce⟩ := natPair_inj (hTagEq hx).2
        obtain ⟨hΔ, he⟩ := natOfCtxExpr_inj hce
        subst hjEq; subst hΔ; subst he; exact hp'
      all_goals exact False.elim (by have := (hTagEq hx).1; omega)
    · intro hp
      have hm := (hIff (natPair 3 (natPair j (natOfCtxExpr Δ e)))).mpr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, h2, Δ, e, rfl, hp⟩))))
      rcases hm with hx | ⟨_, _, _, hx, _⟩ | ⟨_, _, _, _, hx, _⟩ | ⟨j', hj', Δ', e', hx, hp'⟩
        | hx | hx | hx
      · exact False.elim (by have := (hTagEq hx).1; omega)
      · exact False.elim (by have := (hTagEq hx).1; omega)
      · exact False.elim (by have := (hTagEq hx).1; omega)
      · obtain ⟨hjEq, hce⟩ := natPair_inj (hTagEq hx).2
        obtain ⟨hΔ, he⟩ := natOfCtxExpr_inj hce
        subst hjEq; subst hΔ; subst he; exact hp'
      all_goals exact False.elim (by have := (hTagEq hx).1; omega)
  exact ⟨hName, huEq, hpLen, hpEq, hiLen, hiEq⟩

theorem gPi_ne_of_gTag_tag3 {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {S : H.Val} {F : H.Val → H.Val} {T payload : H.Val}
    (hTag : gTag H T = H.pair (H.natVal 3) payload) :
    gPi H bud env U v S F ≠ T := by
  intro h
  have h1 : gTag H (gPi H bud env U v S F) = H.pair (H.natVal 3) payload := by rw [h, hTag]
  unfold gPi at h1; dsimp only at h1
  split at h1 <;>
  · rw [gTag_gType] at h1
    exact (by decide : (1 : Nat) ≠ 3) (H.natVal_inj (H.pair_inj h1).1)

theorem gSort_ne_of_gTag_tag3 {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {l : VLevel} {T payload : H.Val}
    (hTag : gTag H T = H.pair (H.natVal 3) payload) :
    gSort H bud env U v l ≠ T := by
  intro h
  have h1 : gTag H (gSort H bud env U v l) = H.pair (H.natVal 3) payload := by rw [h, hTag]
  unfold gSort at h1; dsimp only at h1
  rw [gTag_gType] at h1
  exact (by decide : (0 : Nat) ≠ 3) (H.natVal_inj (H.pair_inj h1).1)

end GIndTagSec

/-! ## 3. Uniform `pi_ind_disj`, `sort_ind_disj`, & `ind_inj` from `gIndTag` -/

section UniformCRSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound)

/-- Uniform `pi_ind_disj` whenever the glued model assigns tag-3 `gTag` to the inductive
application `VExpr.apps (.const I ls) args`! -/
theorem pi_ind_disj_of_gTag3 {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hM : GEnvModel H bud env U v M) (hSyn : DefEqsSynInvB InBound bud env)
    {Γ : List VExpr} {e A B : VExpr} {I : VName} {ls : List VLevel} {args : List VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (hTag : ∀ ρ, GEnvRel H bud env U v M Γ ρ →
      ∃ payload, gTag H (gEval H bud env U v M ρ (VExpr.apps (.const I ls) args)) =
        H.pair (H.natVal 3) payload)
    (hPi : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e (.forallE A B))
    (hI : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e
      (VExpr.apps (.const I ls) args)) : False := by
  have hwfB := ctxWfCastB_to_ctxWfB H bud env U v hcl hvPos hM hSyn hwf
  obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwfB
  obtain ⟨T1, h1, hS1⟩ :=
    (isDefEqCastB_to_isDefEqTopB H bud env U v hcl hvPos hM hSyn hwf hPi).hasTypeB_l
  obtain ⟨T2, h2, hS2⟩ :=
    (isDefEqCastB_to_isDefEqTopB H bud env U v hcl hvPos hM hSyn hwf hI).hasTypeB_l
  have hS12 := isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM hSyn hwfB h1 h2
  have hSPiI := (hS1.symm InBound bud env U v hcl).trans_wf H bud env U v hcl hvPos hM hSyn hwfB
    (hS12.trans_wf H bud env U v hcl hvPos hM hSyn hwfB hS2)
  have hEv := hSPiI.gEval_eq H bud env U v hcl hvPos hM hS0.to_envRel
  obtain ⟨payload, hT3⟩ := hTag ρ0 hS0.to_envRel
  simp only [gEval] at hEv
  exact gPi_ne_of_gTag_tag3 H hT3 hEv

/-- Uniform `sort_ind_disj` whenever the glued model assigns tag-3 `gTag` to the inductive
application `VExpr.apps (.const I ls) args`! -/
theorem sort_ind_disj_of_gTag3 {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hM : GEnvModel H bud env U v M) (hSyn : DefEqsSynInvB InBound bud env)
    {Γ : List VExpr} {u' : VLevel} {I : VName} {ls : List VLevel} {args : List VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (hTag : ∀ ρ, GEnvRel H bud env U v M Γ ρ →
      ∃ payload, gTag H (gEval H bud env U v M ρ (VExpr.apps (.const I ls) args)) =
        H.pair (H.natVal 3) payload)
    (hI : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (.sort u')
      (VExpr.apps (.const I ls) args)) : False := by
  have hwfB := ctxWfCastB_to_ctxWfB H bud env U v hcl hvPos hM hSyn hwf
  obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwfB
  obtain ⟨T1, h1, hS1⟩ :=
    (isDefEqCastB_to_isDefEqTopB H bud env U v hcl hvPos hM hSyn hwf hI).hasTypeB_l
  have hEv1 := (isDefEqB_sem_type_inv H bud env U v hcl hvPos hM hSyn h1 hS0.to_envRel).1.2.1 u' rfl
  have hEv2 := hS1.gEval_eq H bud env U v hcl hvPos hM hS0.to_envRel
  obtain ⟨payload, hT3⟩ := hTag ρ0 hS0.to_envRel
  have hEq := hEv1.symm.trans hEv2
  exact gSort_ne_of_gTag_tag3 H hT3 hEq

/-- Helper: extract `IsDefEqB Δ e1 e2 A` from shared `gEffRel` membership on a glued type! -/
theorem isDefEqB_of_gEffRel_both {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {T x : H.Val} {l : VLevel} {Δ : List VExpr} {e1 e2 A : VExpr}
    (hBl : InBound (l.eval v))
    (hT : H.mem T (gSortCar H bud env U v l))
    (hx : H.mem x (gEffCar H bud env U v T))
    (hA : decKSet H (gSyn H T) Δ A)
    (h1 : gEffRel H bud env U v T x Δ e1)
    (h2 : gEffRel H bud env U v T x Δ e2) :
    IsDefEqB InBound bud env U v Δ e1 e2 A := by
  have hGT := mem_gSortCar_isGTypeAt H bud env U v hT
  have hIsT := isGType_of_mem_gSortCar H bud env U v hBl hT
  obtain ⟨_, _, _, synT, carT, relT, _, _, hTeq, _, _, _, _, _, _, hrelT, _⟩ := hGT
  have hcar : gEffCar H bud env U v T = carT := by
    rw [gEffCar_of_isGType H bud env U v hIsT, hTeq, gCar_gType]
  rw [gEffRel_of_isGType H bud env U v hIsT, hTeq, gRelMap_gType] at h1 h2
  rw [hTeq, gSyn_gType] at hA
  exact (hrelT x (hcar ▸ hx)).2.2.2.2.1 Δ e1 e2 h1 h2 A hA

/-- Same as `isDefEqB_of_gEffRel_both`, working on `gSort l` even at the `Sort 8` ceiling! -/
theorem isDefEqB_of_gEffRel_gSort_both {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {l : VLevel} {T : H.Val} {Δ : List VExpr} {A1 A2 : VExpr}
    (hwl : l.WF U) (hBl : InBound (l.eval v))
    (hT : H.mem T (gSortCar H bud env U v l))
    (h1 : gEffRel H bud env U v (gSort H bud env U v l) T Δ A1)
    (h2 : gEffRel H bud env U v (gSort H bud env U v l) T Δ A2) :
    TyEqGen InBound bud env U v l Δ A1 A2 := by
  rw [gEffRel_gSort H bud env U v hwl hBl hT] at h1 h2
  have hGT := mem_gSortCar_isGTypeAt H bud env U v hT
  obtain ⟨_, _, _, synT, _, _, _, _, hTeq, _, _, hTyT, _⟩ := hGT
  rw [hTeq, gSyn_gType] at h1 h2
  exact hTyT.2.2.2.1 Δ A1 A2 h1 h2

end UniformCRSec

/-! ## 4. Curried `GlueModel` Telescopes (`foldGApps`, `curriedGLam`, `curriedGPi`, `gTeleSet`) -/

section GluedTeleSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) (env : Spec.VEnv)
variable (U : Nat) (v : Nat → Nat)

/-- Left-associated glued application `gApp`. -/
@[expose] noncomputable def foldGApps (f : H.Val) (args : List H.Val) : H.Val :=
  args.foldl (gApp H) f

theorem foldGApps_nil (f : H.Val) : foldGApps H f [] = f := rfl

theorem foldGApps_cons (f a : H.Val) (as : List H.Val) :
    foldGApps H f (a :: as) = foldGApps H (gApp H f a) as := rfl

theorem foldGApps_append (f : H.Val) (as bs : List H.Val) :
    foldGApps H f (as ++ bs) = foldGApps H (foldGApps H f as) bs := by
  simp [foldGApps, List.foldl_append]

theorem gEval_apps_eq_foldGApps (M : VName → List VLevel → H.Val) (ρ : List H.Val)
    (f : VExpr) (args : List VExpr) :
    gEval H bud env U v M ρ (VExpr.apps f args) =
      foldGApps H (gEval H bud env U v M ρ f) (args.map (gEval H bud env U v M ρ)) := by
  induction args generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.app f a)

/-- Curried glued lambda over telescope `tele`. -/
@[expose] noncomputable def curriedGLam (M : VName → List VLevel → H.Val) :
    List H.Val → List VExpr → (List H.Val → H.Val) → H.Val
  | ρ, [], body => body ρ
  | ρ, A :: rest, body =>
    gLam H bud env U v (gEval H bud env U v M ρ A) fun x =>
      curriedGLam M (x :: ρ) rest body

/-- Curried glued Pi over telescope `tele`. -/
@[expose] noncomputable def curriedGPi (M : VName → List VLevel → H.Val) :
    List H.Val → List VExpr → (List H.Val → H.Val) → H.Val
  | ρ, [], body => body ρ
  | ρ, A :: rest, body =>
    gPi H bud env U v (gEval H bud env U v M ρ A) fun x =>
      curriedGPi M (x :: ρ) rest body

theorem gEval_foralls_eq_curriedGPi (M : VName → List VLevel → H.Val) :
    ∀ (ρ : List H.Val) (tele : List VExpr) (ret : VExpr),
      gEval H bud env U v M ρ (VExpr.foralls tele ret) =
        curriedGPi H bud env U v M ρ tele (fun ρ' => gEval H bud env U v M ρ' ret)
  | _, [], _ => rfl
  | ρ, A :: rest, ret => by
    simp only [VExpr.foralls, List.foldr_cons, gEval, curriedGPi]
    congr 1; funext x; exact gEval_foralls_eq_curriedGPi M (x :: ρ) rest ret

theorem gEval_lams_eq_curriedGLam (M : VName → List VLevel → H.Val) :
    ∀ (ρ : List H.Val) (tele : List VExpr) (body : VExpr),
      gEval H bud env U v M ρ (VExpr.lams tele body) =
        curriedGLam H bud env U v M ρ tele (fun ρ' => gEval H bud env U v M ρ' body)
  | _, [], _ => rfl
  | ρ, A :: rest, body => by
    simp only [VExpr.lams, List.foldr_cons, gEval, curriedGLam]
    congr 1; funext x; exact gEval_lams_eq_curriedGLam M (x :: ρ) rest body

/-- Semantic telescope membership `GTeleMem M ρ tele xs`: `xs[k] ∈ gEffCar (gEval ρ_k tele[k])`. -/
inductive GTeleMem (M : VName → List VLevel → H.Val) :
    List H.Val → List VExpr → List H.Val → Prop where
  | nil {ρ : List H.Val} : GTeleMem M ρ [] []
  | cons {ρ : List H.Val} {A : VExpr} {rest : List VExpr} {x : H.Val} {xs : List H.Val} :
      H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A)) →
      GTeleMem M (x :: ρ) rest xs →
      GTeleMem M ρ (A :: rest) (x :: xs)

theorem GTeleMem.length_eq {M ρ tele xs} (h : GTeleMem H bud env U v M ρ tele xs) :
    xs.length = tele.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem GTeleMem.append {M ρ t1 t2 xs1 xs2}
    (h1 : GTeleMem H bud env U v M ρ t1 xs1)
    (h2 : GTeleMem H bud env U v M (xs1.reverse ++ ρ) t2 xs2) :
    GTeleMem H bud env U v M ρ (t1 ++ t2) (xs1 ++ xs2) := by
  induction h1 with
  | nil => simpa using h2
  | cons hx _ ih =>
    refine .cons hx (ih ?_)
    simpa [List.reverse_cons, List.append_assoc] using h2

theorem GTeleMem.split_append {M ρ t1 t2 xs}
    (h : GTeleMem H bud env U v M ρ (t1 ++ t2) xs) :
    ∃ xs1 xs2, xs = xs1 ++ xs2 ∧
      GTeleMem H bud env U v M ρ t1 xs1 ∧
      GTeleMem H bud env U v M (xs1.reverse ++ ρ) t2 xs2 := by
  induction t1 generalizing ρ xs with
  | nil => exact ⟨[], xs, rfl, .nil, h⟩
  | cons A rs ih =>
    cases h with | cons hx htl =>
    obtain ⟨xs1, xs2, rfl, h1, h2⟩ := ih htl
    refine ⟨_ :: xs1, xs2, rfl, .cons hx h1, ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using h2

theorem foldGApps_curriedGLam {M ρ tele xs} {body : List H.Val → H.Val}
    (h : GTeleMem H bud env U v M ρ tele xs) :
    foldGApps H (curriedGLam H bud env U v M ρ tele body) xs = body (xs.reverse ++ ρ) := by
  induction h with
  | nil => rfl
  | cons hx _ ih =>
    rw [foldGApps_cons, curriedGLam, gApp_gLam H bud env U v hx, ih]
    simp [List.reverse_cons, List.append_assoc]

theorem curriedGLam_congr {M : VName → List VLevel → H.Val} :
    ∀ {ρ : List H.Val} {tele : List VExpr} {b1 b2 : List H.Val → H.Val},
      (∀ xs, GTeleMem H bud env U v M ρ tele xs → b1 (xs.reverse ++ ρ) = b2 (xs.reverse ++ ρ)) →
      curriedGLam H bud env U v M ρ tele b1 = curriedGLam H bud env U v M ρ tele b2
  | ρ, [], _, _, h => by simpa [curriedGLam] using h [] .nil
  | ρ, A :: rest, b1, b2, h => by
    simp only [curriedGLam]
    refine gLam_congr H bud env U v fun x hx => curriedGLam_congr fun xs hxs => ?_
    have h1 := h (x :: xs) (.cons hx hxs)
    simpa [List.reverse_cons, List.append_assoc] using h1

/-- Kripke semantic-syntactic telescope relation `GTeleRel M ρ tele xs Δ es`. -/
inductive GTeleRel (M : VName → List VLevel → H.Val) :
    List H.Val → List VExpr → List H.Val → List VExpr → List VExpr → Prop where
  | nil {ρ : List H.Val} {Δ : List VExpr} : GTeleRel M ρ [] [] Δ []
  | cons {ρ : List H.Val} {A : VExpr} {rest : List VExpr} {x : H.Val} {xs : List H.Val}
      {Δ : List VExpr} {ea : VExpr} {es : List VExpr} :
      H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A)) →
      gEffRel H bud env U v (gEval H bud env U v M ρ A) x Δ ea →
      GTeleRel M (x :: ρ) rest xs Δ es →
      GTeleRel M ρ (A :: rest) (x :: xs) Δ (ea :: es)

theorem GTeleRel.to_mem {M ρ tele xs Δ es} (h : GTeleRel H bud env U v M ρ tele xs Δ es) :
    GTeleMem H bud env U v M ρ tele xs := by
  induction h with
  | nil => exact .nil
  | cons hx _ _ ih => exact .cons hx ih

theorem GTeleRel.length_eq {M ρ tele xs Δ es} (h : GTeleRel H bud env U v M ρ tele xs Δ es) :
    xs.length = tele.length ∧ es.length = tele.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ ih => exact ⟨by simp [ih.1], by simp [ih.2]⟩

theorem GTeleRel.append {M ρ t1 t2 xs1 xs2 Δ es1 es2}
    (h1 : GTeleRel H bud env U v M ρ t1 xs1 Δ es1)
    (h2 : GTeleRel H bud env U v M (xs1.reverse ++ ρ) t2 xs2 Δ es2) :
    GTeleRel H bud env U v M ρ (t1 ++ t2) (xs1 ++ xs2) Δ (es1 ++ es2) := by
  induction h1 with
  | nil => simpa using h2
  | cons hx hr _ ih =>
    refine .cons hx hr (ih ?_)
    simpa [List.reverse_cons, List.append_assoc] using h2

/-- Set of encoded telescope tuples `encodeList H xs` for `GTeleMem M ρ tele xs`! -/
@[expose] noncomputable def gTeleSet (M : VName → List VLevel → H.Val) :
    List H.Val → List VExpr → H.Val
  | _, [] => H.singleton H.empty
  | ρ, A :: rest =>
    H.sUnion (H.image (fun x =>
      H.image (fun tl => H.pair x tl) (gTeleSet M (x :: ρ) rest))
      (gEffCar H bud env U v (gEval H bud env U v M ρ A)))

theorem mem_gTeleSet_iff {M : VName → List VLevel → H.Val} :
    ∀ {ρ : List H.Val} {tele : List VExpr} {e : H.Val},
      H.mem e (gTeleSet H bud env U v M ρ tele) ↔
        ∃ xs, GTeleMem H bud env U v M ρ tele xs ∧ e = encodeList H xs
  | _, [], e => by
    simp only [gTeleSet, H.mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], .nil, rfl⟩
    · rintro ⟨xs, hxs, rfl⟩; cases hxs; rfl
  | ρ, A :: rest, e => by
    unfold gTeleSet
    rw [H.mem_sUnion]
    constructor
    · rintro ⟨s, hs, hes⟩
      obtain ⟨x, hx, rfl⟩ := H.mem_image.mp hs
      obtain ⟨tl, htl, rfl⟩ := H.mem_image.mp hes
      obtain ⟨xs, hxs, rfl⟩ := (mem_gTeleSet_iff (ρ := x :: ρ) (tele := rest)).mp htl
      exact ⟨x :: xs, .cons hx hxs, rfl⟩
    · rintro ⟨xs, hxs, rfl⟩
      cases hxs with | cons hx htl =>
      refine ⟨H.image (fun tl => H.pair _ tl) (gTeleSet H bud env U v M (_ :: ρ) rest),
        H.mem_image.mpr ⟨_, hx, rfl⟩,
        H.mem_image.mpr ⟨encodeList H _,
          (mem_gTeleSet_iff (ρ := _ :: ρ) (tele := rest)).mpr ⟨_, htl, rfl⟩, rfl⟩⟩

theorem gTeleSet_mem_U {M : VName → List VLevel → H.Val} {k : Nat} {hk : 1 ≤ k} {hb : InBound k} :
    ∀ {ρ : List H.Val} {tele : List VExpr},
      (∀ (i : Nat) (hi : i < tele.length) (xs : List H.Val),
        GTeleMem H bud env U v M ρ (tele.take i) xs →
        H.mem (gEffCar H bud env U v (gEval H bud env U v M (xs.reverse ++ ρ) (tele[i]'hi)))
          (H.U k hk hb)) →
      H.mem (gTeleSet H bud env U v M ρ tele) (H.U k hk hb)
  | _, [], _ =>
    (H.groth_U k hk hb).singleton_mem (H.groth_U k hk hb).2.1
  | ρ, A :: rest, hU => by
    have hG := H.groth_U k hk hb
    have hA : H.mem (gEffCar H bud env U v (gEval H bud env U v M ρ A)) (H.U k hk hb) :=
      hU 0 (Nat.zero_lt_succ _) [] .nil
    unfold gTeleSet
    refine hG.2.2.2.1 _ (hG.2.2.2.2.2.2 _ _ hA fun x hx => ?_)
    have hxU : H.mem x (H.U k hk hb) := hG.1 _ _ hx hA
    have hSub : H.mem (gTeleSet H bud env U v M (x :: ρ) rest) (H.U k hk hb) := by
      apply gTeleSet_mem_U
      intro i hi xs hxs
      have h1 := hU (i + 1) (Nat.succ_lt_succ hi) (x :: xs) (.cons hx hxs)
      simpa [List.reverse_cons, List.append_assoc] using h1
    exact hG.2.2.2.2.2.2 _ _ hSub fun tl htl => hG.pair_mem hxU (hG.1 _ _ htl hSub)

end GluedTeleSec

/-! ## 5. Clean W-Type Packaging (`gWSet`) Around `H.wtype_exists` -/

section GWSetSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound)

/-- Raw W-type set `W ∈ Uset` for shape set `S ∈ Uset` and branching family `B : Val → Val`
obtained directly from `H.wtype_exists`! -/
@[expose] noncomputable def gWSet (Uset : H.Val)
    (hU : Uset = H.UTop ∨ ∃ k hk hb, Uset = H.U k hk hb)
    (S : H.Val) (B : H.Val → H.Val)
    (hS : H.mem S Uset) (hB : ∀ s, H.mem s S → H.mem (B s) Uset) : H.Val :=
  Classical.choose (H.wtype_exists Uset hU S B hS hB)

theorem gWSet_mem {Uset : H.Val} (hU : Uset = H.UTop ∨ ∃ k hk hb, Uset = H.U k hk hb)
    {S : H.Val} {B : H.Val → H.Val}
    (hS : H.mem S Uset) (hB : ∀ s, H.mem s S → H.mem (B s) Uset) :
    H.mem (gWSet H Uset hU S B hS hB) Uset :=
  (Classical.choose_spec (H.wtype_exists Uset hU S B hS hB)).1

theorem gWSet_intro {Uset : H.Val} (hU : Uset = H.UTop ∨ ∃ k hk hb, Uset = H.U k hk hb)
    {S : H.Val} {B : H.Val → H.Val}
    (hS : H.mem S Uset) (hB : ∀ s, H.mem s S → H.mem (B s) Uset)
    {s : H.Val} {f : H.Val → H.Val}
    (hs : H.mem s S)
    (hf : ∀ b, H.mem b (B s) → H.mem (f b) (gWSet H Uset hU S B hS hB)) :
    H.mem (H.pair s (H.rawLam (B s) f)) (gWSet H Uset hU S B hS hB) := by
  have hSpec := (Classical.choose_spec (H.wtype_exists Uset hU S B hS hB)).2.1
  have hPairEq : ∀ a b, H.insert (H.insert a H.empty) (H.insert (H.insert a (H.insert b H.empty))
      H.empty) = H.pair a b := fun _ _ => rfl
  have hAppEq : ∀ b, H.sep (fun z => H.mem (H.pair b z) (H.rawLam (B s) f))
      (H.sUnion (H.sUnion (H.rawLam (B s) f))) = H.rawApp (H.rawLam (B s) f) b := fun _ => rfl
  apply hSpec s (H.rawLam (B s) f) hs
  · intro p hp
    obtain ⟨b, hb, z, hz, rfl⟩ := H.mem_rawLam.mp hp
    exact ⟨b, hb, z, H.mem_sUnion.mpr ⟨f b, hf b hb, hz⟩, rfl⟩
  · intro b hb
    change H.mem (H.rawApp (H.rawLam (B s) f) b) (gWSet H Uset hU S B hS hB)
    rw [H.rawApp_rawLam hb]; exact hf b hb

theorem gWSet_ind {Uset : H.Val} (hU : Uset = H.UTop ∨ ∃ k hk hb, Uset = H.U k hk hb)
    {S : H.Val} {B : H.Val → H.Val}
    (hS : H.mem S Uset) (hB : ∀ s, H.mem s S → H.mem (B s) Uset)
    {P : H.Val → Prop}
    (hstep : ∀ s f, H.mem s S →
      (∀ p, H.mem p f → ∃ b, H.mem b (B s) ∧ ∃ z,
        H.mem z (H.sUnion (gWSet H Uset hU S B hS hB)) ∧ p = H.pair b z) →
      (∀ b, H.mem b (B s) → H.mem (H.rawApp f b) (gWSet H Uset hU S B hS hB)) →
      (∀ b, H.mem b (B s) → P (H.rawApp f b)) →
      P (H.pair s f)) :
    ∀ w, H.mem w (gWSet H Uset hU S B hS hB) → P w :=
  (Classical.choose_spec (H.wtype_exists Uset hU S B hS hB)).2.2 P hstep

end GWSetSec

/-! ## 6. General Multi-Binder Glued Telescope Intro, `gSpineSyn`, & Multi-`β` Reduction -/

section CurriedGluedSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) (env : Spec.VEnv)
variable (U : Nat) (v : Nat → Nat)

/-- Right-nested `imax` over a telescope's universe levels ending in return level `w`. -/
@[expose] def vLevelImaxList : List VLevel → VLevel → VLevel
  | [], w => w
  | u :: us, w => .imax u (vLevelImaxList us w)

theorem vLevelImaxList_wf {us : List VLevel} {w : VLevel}
    (hus : ∀ u ∈ us, u.WF U) (hw : w.WF U) : (vLevelImaxList us w).WF U := by
  induction us with
  | nil => exact hw
  | cons u rs ih =>
    exact ⟨hus u List.mem_cons_self, ih fun a ha => hus a (List.mem_cons_of_mem u ha)⟩

include H in
theorem vLevelImaxList_inBound {us : List VLevel} {w : VLevel}
    (hus : ∀ u ∈ us, InBound (u.eval v)) (hw : InBound (w.eval v)) :
    InBound ((vLevelImaxList us w).eval v) := by
  induction us with
  | nil => exact hw
  | cons u rs ih =>
    exact inBound_imax H (hus u List.mem_cons_self)
      (ih fun a ha => hus a (List.mem_cons_of_mem u ha))

/-- Shared `gEffRel` closure under `IsDefEqB` on any `gSortCar l` type. -/
theorem gEffRel_closed_isDefEqB {T x : H.Val} {l : VLevel} {Δ : List VExpr} {e1 e2 A : VExpr}
    (hBl : InBound (l.eval v))
    (hT : H.mem T (gSortCar H bud env U v l))
    (hx : H.mem x (gEffCar H bud env U v T))
    (h1 : gEffRel H bud env U v T x Δ e1)
    (hA : decKSet H (gSyn H T) Δ A)
    (h12 : IsDefEqB InBound bud env U v Δ e1 e2 A) :
    gEffRel H bud env U v T x Δ e2 := by
  have hGT := mem_gSortCar_isGTypeAt H bud env U v hT
  have hIsT := isGType_of_mem_gSortCar H bud env U v hBl hT
  obtain ⟨_, _, _, synT, carT, relT, _, _, hTeq, _, _, _, _, _, _, hrelT, _⟩ := hGT
  have hcar : gEffCar H bud env U v T = carT := by
    rw [gEffCar_of_isGType H bud env U v hIsT, hTeq, gCar_gType]
  rw [gEffRel_of_isGType H bud env U v hIsT, hTeq, gRelMap_gType] at h1 ⊢
  rw [hTeq, gSyn_gType] at hA
  exact (hrelT x (hcar ▸ hx)).2.2.2.2.2 Δ e1 e2 h1 ⟨A, hA, h12⟩

/-- Shared `gEffRel` weakening + `CtxConvB` transport on any `gSortCar l` type. -/
theorem gEffRel_weaken_ctxConv {T x : H.Val} {l : VLevel} {Δ pre Δ' : List VExpr} {e : VExpr}
    (hBl : InBound (l.eval v))
    (hT : H.mem T (gSortCar H bud env U v l))
    (hx : H.mem x (gEffCar H bud env U v T))
    (hcc : CtxConvB InBound bud env U v (pre ++ Δ) Δ')
    (hR : gEffRel H bud env U v T x Δ e) :
    gEffRel H bud env U v T x Δ' (e.liftN pre.length 0) := by
  have hGT := mem_gSortCar_isGTypeAt H bud env U v hT
  have hIsT := isGType_of_mem_gSortCar H bud env U v hBl hT
  obtain ⟨_, _, _, _, carT, relT, _, _, hTeq, _, _, _, _, _, _, hrelT, _⟩ := hGT
  have hcar : gEffCar H bud env U v T = carT := by
    rw [gEffCar_of_isGType H bud env U v hIsT, hTeq, gCar_gType]
  rw [gEffRel_of_isGType H bud env U v hIsT, hTeq, gRelMap_gType] at hR ⊢
  exact (hrelT x (hcar ▸ hx)).2.2.2.1 _ _ _ hcc ((hrelT x (hcar ▸ hx)).2.2.1 Δ pre e hR)

/-- `GTeleRel` weakening + `CtxConvB` transport for a telescope whose binders live in `gSortCar`. -/
theorem GTeleRel.weaken_ctxConv {M : VName → List VLevel → H.Val} :
    ∀ {ρ : List H.Val} {tele : List VExpr} {us : List VLevel} {xs : List H.Val}
      {Δ pre Δ' : List VExpr} {es : List VExpr}
      (hlen : tele.length = us.length),
      (∀ u ∈ us, InBound (u.eval v)) →
      (∀ (i : Nat) (hi : i < tele.length) (ys : List H.Val),
        GTeleMem H bud env U v M ρ (tele.take i) ys →
        H.mem (gEval H bud env U v M (ys.reverse ++ ρ) (tele[i]'hi))
          (gSortCar H bud env U v (us[i]'(by omega)))) →
      CtxConvB InBound bud env U v (pre ++ Δ) Δ' →
      GTeleRel H bud env U v M ρ tele xs Δ es →
      GTeleRel H bud env U v M ρ tele xs Δ' (es.map (·.liftN pre.length 0))
  | _, [], [], _, _, _, _, _, _, _, _, _, .nil => .nil
  | ρ, A :: rest, u :: us', _, Δ, pre, Δ', _, hlen, hBus, hSort, hcc, .cons hx hrx htl => by
    have hA : H.mem (gEval H bud env U v M ρ A) (gSortCar H bud env U v u) :=
      hSort 0 (Nat.zero_lt_succ _) [] .nil
    refine .cons hx
      (gEffRel_weaken_ctxConv H bud env U v (hBus u List.mem_cons_self) hA hx hcc hrx) ?_
    refine GTeleRel.weaken_ctxConv (by simpa using hlen)
      (fun a ha => hBus a (List.mem_cons_of_mem u ha)) ?_ hcc htl
    intro i hi ys hys
    have h1 := hSort (i + 1) (Nat.succ_lt_succ hi) (_ :: ys) (.cons hx hys)
    simpa [List.reverse_cons, List.append_assoc] using h1

/-- Telescopic substitution identity: substituting `σ` into `VExpr.foralls tele ret`. -/
theorem vExprInstSub_foralls : ∀ (σ : List VExpr) (k : Nat) (tele : List VExpr) (ret : VExpr),
    vExprInstSub σ k (VExpr.foralls tele ret) =
      VExpr.foralls (tele.mapIdx fun i A => vExprInstSub σ (k + i) A)
        (vExprInstSub σ (k + tele.length) ret)
  | _, _, [], _ => rfl
  | σ, k, A :: rest, ret => by
    have ih := vExprInstSub_foralls σ (k + 1) rest ret
    simp only [VExpr.foralls, List.foldr_cons, vExprInstSub, List.mapIdx_cons, Nat.add_zero,
      List.length_cons] at ih ⊢
    congr 1
    rw [ih]
    congr 1
    · congr 1; omega
    · refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      simp only [List.getElem_mapIdx]; congr 1; omega

include H in
/-- Helper: `HasTypeB Δ (VExpr.foralls tele ret) (.sort (vLevelImaxList us w))` from binder + body
typings. -/
theorem hasTypeB_foralls_of_tele {us : List VLevel} {w : VLevel} :
    ∀ {Δ tele : List VExpr} {ret : VExpr}
      (hlen : tele.length = us.length),
      (∀ u ∈ us, InBound (u.eval v)) → InBound (w.eval v) →
      (∀ (i : Nat) (hi : i < tele.length),
        HasTypeB InBound bud env U v ((tele.take i).reverse ++ Δ) (tele[i]'hi)
          (.sort (us[i]'(by omega)))) →
      HasTypeB InBound bud env U v (tele.reverse ++ Δ) ret (.sort w) →
      HasTypeB InBound bud env U v Δ (VExpr.foralls tele ret) (.sort (vLevelImaxList us w))
  | Δ, [], ret, hlen, _, _, _, hret => by
    cases us with
    | nil => simpa [VExpr.foralls, vLevelImaxList] using hret
    | cons _ _ => cases hlen
  | Δ, A :: rest, ret, hlen, hus, hw, htele, hret => by
    cases us with
    | nil => cases hlen
    | cons u us' =>
      have hA : HasTypeB InBound bud env U v Δ A (.sort u) := by
        simpa using htele 0 (Nat.zero_lt_succ _)
      have hRest : HasTypeB InBound bud env U v (A :: Δ) (VExpr.foralls rest ret)
          (.sort (vLevelImaxList us' w)) := by
        refine hasTypeB_foralls_of_tele (us := us') (w := w) (by simpa using hlen)
          (fun a ha => hus a (List.mem_cons_of_mem u ha)) hw ?_ ?_
        · intro i hi
          have h1 := htele (i + 1) (Nat.succ_lt_succ hi)
          simpa [List.take_succ_cons, List.reverse_cons, List.append_assoc] using h1
        · simpa [List.reverse_cons, List.append_assoc] using hret
      exact .forallEDF (hus u List.mem_cons_self)
        (vLevelImaxList_inBound H v (fun a ha => hus a (List.mem_cons_of_mem u ha)) hw) hA hRest

/-- Pure `curriedGPi` membership in `gSortCar (vLevelImaxList us w)`! -/
theorem curriedGPi_mem_gSortCar (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    {M : VName → List VLevel → H.Val} :
    ∀ {ρ : List H.Val} {tele : List VExpr} {us : List VLevel}
      {retFn : List H.Val → H.Val} {w : VLevel}
      (hlen : tele.length = us.length),
      (∀ u ∈ us, u.WF U ∧ InBound (u.eval v)) → w.WF U → InBound (w.eval v) →
      (∀ (i : Nat) (hi : i < tele.length) (xs : List H.Val),
        GTeleMem H bud env U v M ρ (tele.take i) xs →
        H.mem (gEval H bud env U v M (xs.reverse ++ ρ) (tele[i]'hi))
          (gSortCar H bud env U v (us[i]'(by omega)))) →
      (∀ (xs : List H.Val), GTeleMem H bud env U v M ρ tele xs →
        H.mem (retFn (xs.reverse ++ ρ)) (gSortCar H bud env U v w)) →
      H.mem (curriedGPi H bud env U v M ρ tele retFn)
        (gSortCar H bud env U v (vLevelImaxList us w))
  | ρ, [], [], retFn, w, _, _, _, _, _, hRet => by
    simpa [curriedGPi, vLevelImaxList] using hRet [] .nil
  | ρ, A :: rest, u :: us', retFn, w, hlen, hus, hww, hBw, hSort, hRet => by
    have hu := hus u List.mem_cons_self
    have hA : H.mem (gEval H bud env U v M ρ A) (gSortCar H bud env U v u) :=
      hSort 0 (Nat.zero_lt_succ _) [] .nil
    have hW := vLevelImaxList_wf U (fun a ha => (hus a (List.mem_cons_of_mem u ha)).1) hww
    have hB := vLevelImaxList_inBound H v (fun a ha => (hus a (List.mem_cons_of_mem u ha)).2) hBw
    refine (gPi_mem_gSortCar_imax H bud env U v hcl hvPos hu.1 hW hu.2 hB hA fun x hx => ?_).2
    refine curriedGPi_mem_gSortCar hcl hvPos (by simpa using hlen)
      (fun a ha => hus a (List.mem_cons_of_mem u ha)) hww hBw
      (fun i hi xs hxs => by
        have h1 := hSort (i + 1) (Nat.succ_lt_succ hi) (x :: xs) (.cons hx hxs)
        simpa [List.reverse_cons, List.append_assoc] using h1)
      (fun xs hxs => by
        have h1 := hRet (x :: xs) (.cons hx hxs)
        simpa [List.reverse_cons, List.append_assoc] using h1)

/-- `GTypeSem` for `VExpr.foralls tele ret`! -/
theorem curriedGPi_gTypeSem {M : VName → List VLevel → H.Val} :
    ∀ {ρ : List H.Val} {tele : List VExpr} {us : List VLevel} {ret : VExpr}
      (hlen : tele.length = us.length),
      (∀ u ∈ us, u.WF U ∧ InBound (u.eval v)) →
      (∀ (i : Nat) (hi : i < tele.length) (xs : List H.Val),
        GTeleMem H bud env U v M ρ (tele.take i) xs →
        H.mem (gEval H bud env U v M (xs.reverse ++ ρ) (tele[i]'hi))
          (gSortCar H bud env U v (us[i]'(by omega)))) →
      (∀ (xs : List H.Val), GTeleMem H bud env U v M ρ tele xs →
        GTypeSem H bud env U v M (xs.reverse ++ ρ) ret) →
      GTypeSem H bud env U v M ρ (VExpr.foralls tele ret)
  | ρ, [], [], ret, _, _, _, hRet => by simpa [VExpr.foralls] using hRet [] .nil
  | ρ, A :: rest, u :: us', ret, hlen, hus, hSort, hRet => by
    have hu := hus u List.mem_cons_self
    have hA : H.mem (gEval H bud env U v M ρ A) (gSortCar H bud env U v u) :=
      hSort 0 (Nat.zero_lt_succ _) [] .nil
    refine ⟨u, hu.1, hu.2, hA, fun x hx => ?_⟩
    refine curriedGPi_gTypeSem (by simpa using hlen)
      (fun a ha => hus a (List.mem_cons_of_mem u ha))
      (fun i hi xs hxs => by
        have h1 := hSort (i + 1) (Nat.succ_lt_succ hi) (x :: xs) (.cons hx hxs)
        simpa [List.reverse_cons, List.append_assoc] using h1)
      (fun xs hxs => by
        have h1 := hRet (x :: xs) (.cons hx hxs)
        simpa [List.reverse_cons, List.append_assoc] using h1)

/-- `curriedGLam` semantic membership in `curriedGPi`! -/
theorem curriedGLam_mem_curriedGPi (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    {M : VName → List VLevel → H.Val} :
    ∀ {ρ : List H.Val} {tele : List VExpr} {us : List VLevel}
      {retFn body : List H.Val → H.Val} {w : VLevel}
      (hlen : tele.length = us.length),
      (∀ u ∈ us, u.WF U ∧ InBound (u.eval v)) → w.WF U → InBound (w.eval v) →
      (∀ (i : Nat) (hi : i < tele.length) (xs : List H.Val),
        GTeleMem H bud env U v M ρ (tele.take i) xs →
        H.mem (gEval H bud env U v M (xs.reverse ++ ρ) (tele[i]'hi))
          (gSortCar H bud env U v (us[i]'(by omega)))) →
      (∀ (xs : List H.Val), GTeleMem H bud env U v M ρ tele xs →
        H.mem (retFn (xs.reverse ++ ρ)) (gSortCar H bud env U v w) ∧
        H.mem (body (xs.reverse ++ ρ)) (gEffCar H bud env U v (retFn (xs.reverse ++ ρ)))) →
      H.mem (curriedGPi H bud env U v M ρ tele retFn)
        (gSortCar H bud env U v (vLevelImaxList us w)) ∧
      H.mem (curriedGLam H bud env U v M ρ tele body)
        (gEffCar H bud env U v (curriedGPi H bud env U v M ρ tele retFn))
  | ρ, [], [], retFn, body, w, _, _, _, _, _, hRet => by
    simpa [curriedGPi, curriedGLam, vLevelImaxList] using hRet [] .nil
  | ρ, A :: rest, u :: us', retFn, body, w, hlen, hus, hww, hBw, hSort, hRet => by
    have hu := hus u List.mem_cons_self
    have hA : H.mem (gEval H bud env U v M ρ A) (gSortCar H bud env U v u) :=
      hSort 0 (Nat.zero_lt_succ _) [] .nil
    have hRest : ∀ x, H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A)) →
        H.mem (curriedGPi H bud env U v M (x :: ρ) rest retFn)
          (gSortCar H bud env U v (vLevelImaxList us' w)) ∧
        H.mem (curriedGLam H bud env U v M (x :: ρ) rest body)
          (gEffCar H bud env U v (curriedGPi H bud env U v M (x :: ρ) rest retFn)) := fun x hx => by
      refine curriedGLam_mem_curriedGPi hcl hvPos (by simpa using hlen)
        (fun a ha => hus a (List.mem_cons_of_mem u ha)) hww hBw
        (fun i hi xs hxs => by
          have h1 := hSort (i + 1) (Nat.succ_lt_succ hi) (x :: xs) (.cons hx hxs)
          simpa [List.reverse_cons, List.append_assoc] using h1)
        (fun xs hxs => by
          have h1 := hRet (x :: xs) (.cons hx hxs)
          simpa [List.reverse_cons, List.append_assoc] using h1)
    have hW := vLevelImaxList_wf U (fun a ha => (hus a (List.mem_cons_of_mem u ha)).1) hww
    have hB := vLevelImaxList_inBound H v (fun a ha => (hus a (List.mem_cons_of_mem u ha)).2) hBw
    exact ⟨(gPi_mem_gSortCar_imax H bud env U v hcl hvPos hu.1 hW hu.2 hB hA
        fun x hx => (hRest x hx).1).2,
      gLam_mem_gPi H bud env U v hcl hvPos hu.1 hW hu.2 hB hA
        (fun x hx => (hRest x hx).1) (fun x hx => (hRest x hx).2)⟩

private theorem instSub_liftN_cons_step {σ : List VExpr} {n : Nat} {ea B : VExpr}
    (hcl : B.ClosedN (σ.length + 1)) :
    ((vExprInstSub σ 1 B).liftN n 1).inst ea 0 =
      vExprInstSub (ea :: σ.map (·.liftN n 0)) 0 B := by
  have h1 : (vExprInstSub σ 1 B).liftN n 1 =
      vExprInstSub (σ.map (·.liftN n 0)) 1 B := by
    have h := instSub_liftN_map (σ := σ) (n := n) (k := 1) (e := B)
      (by simpa [Nat.add_comm] using hcl)
    exact h.symm
  rw [h1]
  have h2 := instSub_cons (σ := σ.map (·.liftN n 0)) (a := ea) (k := 0) (e := B)
    (by simp [hcl])
  simpa using h2.symm

/-- Multi-binder `gSpineSyn` + `gSyn` for `VExpr.foralls tele ret`! -/
theorem curriedGPi_gSpineSyn (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    {M : VName → List VLevel → H.Val} :
    ∀ {ρ : List H.Val} {tele : List VExpr} {us : List VLevel} {ret : VExpr} {w : VLevel}
      {Δ σ : List VExpr}
      (hlen : tele.length = us.length), σ.length = ρ.length →
      (∀ u ∈ us, u.WF U ∧ InBound (u.eval v)) → w.WF U → InBound (w.eval v) →
      (∀ (i : Nat) (hi : i < tele.length), (tele[i]'hi).ClosedN (ρ.length + i)) →
      ret.ClosedN (ρ.length + tele.length) →
      (∀ (i : Nat) (hi : i < tele.length) (xs : List H.Val),
        GTeleMem H bud env U v M ρ (tele.take i) xs →
        H.mem (gEval H bud env U v M (xs.reverse ++ ρ) (tele[i]'hi))
          (gSortCar H bud env U v (us[i]'(by omega)))) →
      (∀ (xs : List H.Val), GTeleMem H bud env U v M ρ tele xs →
        H.mem (gEval H bud env U v M (xs.reverse ++ ρ) ret) (gSortCar H bud env U v w)) →
      (∀ (pre Δ' : List VExpr) (i : Nat) (hi : i < tele.length)
          (xs : List H.Val) (es : List VExpr),
        CtxConvB InBound bud env U v (pre ++ Δ) Δ' →
        GTeleRel H bud env U v M ρ (tele.take i) xs Δ' es →
        decKSet H (gSyn H (gEval H bud env U v M (xs.reverse ++ ρ) (tele[i]'hi))) Δ'
          (vExprInstSub (es.reverse ++ σ.map (·.liftN pre.length 0)) 0 (tele[i]'hi))) →
      (∀ (pre Δ' : List VExpr) (xs : List H.Val) (es : List VExpr),
        CtxConvB InBound bud env U v (pre ++ Δ) Δ' →
        GTeleRel H bud env U v M ρ tele xs Δ' es →
        gSpineSyn H bud env U v M (xs.reverse ++ ρ) ret Δ'
          (es.reverse ++ σ.map (·.liftN pre.length 0))) →
      (∀ (pre Δ' : List VExpr) (k : Nat), k ≤ tele.length →
          ∀ (xs : List H.Val) (es : List VExpr),
        CtxConvB InBound bud env U v (pre ++ Δ) Δ' →
        GTeleRel H bud env U v M ρ (tele.take k) xs Δ' es →
        HasTypeB InBound bud env U v Δ'
          (vExprInstSub (es.reverse ++ σ.map (·.liftN pre.length 0)) 0
            (VExpr.foralls (tele.drop k) ret))
          (.sort (vLevelImaxList (us.drop k) w))) →
      gSpineSyn H bud env U v M ρ (VExpr.foralls tele ret) Δ σ ∧
      decKSet H (gSyn H (gEval H bud env U v M ρ (VExpr.foralls tele ret))) Δ
        (vExprInstSub σ 0 (VExpr.foralls tele ret))
  | ρ, [], [], ret, w, Δ, σ, _, _, _, _, hBw, _, _, _, hRetM, _, hRetSyn, _ => by
    have hSp : gSpineSyn H bud env U v M ρ ret Δ σ := by
      have h1 := hRetSyn [] Δ [] [] (.refl _) .nil
      have hMap : σ.map (·.liftN 0 0) = σ := by simp [VExpr.liftN_zero]
      simpa [hMap] using h1
    have hG := isGType_of_mem_gSortCar H bud env U v hBw (hRetM [] .nil)
    exact ⟨hSp, gSpineSyn_of_isGType H bud env U v M hG hSp⟩
  | ρ, A :: rest, u :: us', ret, w, Δ, σ, hlen, hσ, hus, hww, hBw, hclT, hclR, hSort, hRetM,
      hSynT, hRetSyn, hTyDrop => by
    have hu := hus u List.mem_cons_self
    have hA : H.mem (gEval H bud env U v M ρ A) (gSortCar H bud env U v u) :=
      hSort 0 (Nat.zero_lt_succ _) [] .nil
    have hW := vLevelImaxList_wf U (fun a ha => (hus a (List.mem_cons_of_mem u ha)).1) hww
    have hB := vLevelImaxList_inBound H v (fun a ha => (hus a (List.mem_cons_of_mem u ha)).2) hBw
    have hclB : (VExpr.foralls rest ret).ClosedN (ρ.length + 1) := by
      have hAll : ∀ (ts : List VExpr) (b : VExpr) (k : Nat),
          (∀ (i : Nat) (hi : i < ts.length), (ts[i]'hi).ClosedN (k + i)) →
          b.ClosedN (k + ts.length) → (VExpr.foralls ts b).ClosedN k := by
        intro ts b; induction ts with
        | nil => intro k _ hb; exact hb
        | cons D ds ih =>
          intro k hds hb
          exact ⟨by simpa using hds 0 (Nat.zero_lt_succ _),
            ih (k + 1) (fun i hi => by
              have h1 := hds (i + 1) (Nat.succ_lt_succ hi)
              simpa [Nat.add_assoc, Nat.add_comm 1] using h1)
              (by simpa [Nat.add_assoc, Nat.add_comm 1] using hb)⟩
      exact hAll rest ret (ρ.length + 1)
        (fun i hi => by
          have h1 := hclT (i + 1) (Nat.succ_lt_succ hi)
          simpa [Nat.add_assoc, Nat.add_comm 1] using h1)
        (by simpa [Nat.add_assoc, Nat.add_comm 1] using hclR)
    have hMap0 : σ.map (·.liftN 0 0) = σ := by simp [VExpr.liftN_zero]
    have hASyn : decKSet H (gSyn H (gEval H bud env U v M ρ A)) Δ (vExprInstSub σ 0 A) := by
      have h1 := hSynT [] Δ 0 (Nat.zero_lt_succ _) [] [] (.refl _) .nil
      simpa [hMap0] using h1
    have hRestMem : ∀ x, H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A)) →
        H.mem (gEval H bud env U v M (x :: ρ) (VExpr.foralls rest ret))
          (gSortCar H bud env U v (vLevelImaxList us' w)) := fun x hx => by
      rw [gEval_foralls_eq_curriedGPi]
      exact curriedGPi_mem_gSortCar H bud env U v hcl hvPos (by simpa using hlen)
        (fun a ha => hus a (List.mem_cons_of_mem u ha)) hww hBw
        (fun i hi xs hxs => by
          have h1 := hSort (i + 1) (Nat.succ_lt_succ hi) (x :: xs) (.cons hx hxs)
          simpa [List.reverse_cons, List.append_assoc] using h1)
        (fun xs hxs => by
          have h1 := hRetM (x :: xs) (.cons hx hxs)
          simpa [List.reverse_cons, List.append_assoc] using h1)
    have hChild : ∀ (pre Δ' : List VExpr) (x : H.Val) (ea : VExpr),
        CtxConvB InBound bud env U v (pre ++ Δ) Δ' →
        H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A)) →
        gEffRel H bud env U v (gEval H bud env U v M ρ A) x Δ' ea →
        gSpineSyn H bud env U v M (x :: ρ) (VExpr.foralls rest ret) Δ'
            (ea :: σ.map (·.liftN pre.length 0)) ∧
          decKSet H (gSyn H (gEval H bud env U v M (x :: ρ) (VExpr.foralls rest ret))) Δ'
            (vExprInstSub (ea :: σ.map (·.liftN pre.length 0)) 0 (VExpr.foralls rest ret)) := by
      intro pre Δ' x ea hcc hx hea
      refine curriedGPi_gSpineSyn hcl hvPos (by simpa using hlen) (by simp [hσ])
        (fun a ha => hus a (List.mem_cons_of_mem u ha)) hww hBw
        (fun i hi => by
          have h1 := hclT (i + 1) (Nat.succ_lt_succ hi)
          simpa [Nat.add_assoc, Nat.add_comm 1] using h1)
        (by simpa [Nat.add_assoc, Nat.add_comm 1] using hclR)
        (fun i hi xs hxs => by
          have h1 := hSort (i + 1) (Nat.succ_lt_succ hi) (x :: xs) (.cons hx hxs)
          simpa [List.reverse_cons, List.append_assoc] using h1)
        (fun xs hxs => by
          have h1 := hRetM (x :: xs) (.cons hx hxs)
          simpa [List.reverse_cons, List.append_assoc] using h1)
        (fun pre2 Δ2 i hi xs es hcc2 hrel2 => by
          have hcc' : CtxConvB InBound bud env U v ((pre2 ++ pre) ++ Δ) Δ2 :=
            .trans (by simpa [List.append_assoc] using hcc.append_left pre2) hcc2
          have hea2 := gEffRel_weaken_ctxConv H bud env U v hu.2 hA hx hcc2 hea
          have h1 := hSynT (pre2 ++ pre) Δ2 (i + 1) (Nat.succ_lt_succ hi) (x :: xs)
            (ea.liftN pre2.length 0 :: es) hcc' (.cons hx hea2 hrel2)
          have hMapL : (σ.map (·.liftN pre.length 0)).map (·.liftN pre2.length 0) =
              σ.map (·.liftN (pre2 ++ pre).length 0) := by
            rw [List.map_map]; apply List.map_congr_left; intro e _
            simp only [Function.comp_apply, VExpr.liftN_liftN_same,
              List.length_append, Nat.add_comm]
          simpa [List.reverse_cons, List.append_assoc, hMapL] using h1)
        (fun pre2 Δ2 xs es hcc2 hrel2 => by
          have hcc' : CtxConvB InBound bud env U v ((pre2 ++ pre) ++ Δ) Δ2 :=
            .trans (by simpa [List.append_assoc] using hcc.append_left pre2) hcc2
          have hea2 := gEffRel_weaken_ctxConv H bud env U v hu.2 hA hx hcc2 hea
          have h1 := hRetSyn (pre2 ++ pre) Δ2 (x :: xs) (ea.liftN pre2.length 0 :: es) hcc'
            (.cons hx hea2 hrel2)
          have hMapL : (σ.map (·.liftN pre.length 0)).map (·.liftN pre2.length 0) =
              σ.map (·.liftN (pre2 ++ pre).length 0) := by
            rw [List.map_map]; apply List.map_congr_left; intro e _
            simp only [Function.comp_apply, VExpr.liftN_liftN_same,
              List.length_append, Nat.add_comm]
          simpa [List.reverse_cons, List.append_assoc, hMapL] using h1)
        (fun pre2 Δ2 k hk xs es hcc2 hrel2 => by
          have hcc' : CtxConvB InBound bud env U v ((pre2 ++ pre) ++ Δ) Δ2 :=
            .trans (by simpa [List.append_assoc] using hcc.append_left pre2) hcc2
          have hea2 := gEffRel_weaken_ctxConv H bud env U v hu.2 hA hx hcc2 hea
          have h1 := hTyDrop (pre2 ++ pre) Δ2 (k + 1) (Nat.succ_le_succ hk) (x :: xs)
            (ea.liftN pre2.length 0 :: es) hcc' (.cons hx hea2 hrel2)
          have hMapL : (σ.map (·.liftN pre.length 0)).map (·.liftN pre2.length 0) =
              σ.map (·.liftN (pre2 ++ pre).length 0) := by
            rw [List.map_map]; apply List.map_congr_left; intro e _
            simp only [Function.comp_apply, VExpr.liftN_liftN_same,
              List.length_append, Nat.add_comm]
          simpa [List.reverse_cons, List.append_assoc, hMapL] using h1)
    have hTopSyn : decKSet H (gSyn H (gEval H bud env U v M ρ (VExpr.foralls (A :: rest) ret))) Δ
        (vExprInstSub σ 0 (VExpr.foralls (A :: rest) ret)) := by
      simp only [VExpr.foralls, List.foldr_cons, gEval, vExprInstSub]
      rw [gSyn_gPi]; unfold gPiSyn; rw [decKSet_encKSet]
      refine ⟨vExprInstSub σ 0 A, vExprInstSub σ 1 (VExpr.foralls rest ret),
        .imax u (vLevelImaxList us' w), hASyn, ?_, ?_, ?_⟩
      · unfold gPiBodySyn; rw [decKSet_encKSet]
        intro pre Δ' x ea hcc hx hea
        rw [instSub_liftN_cons_step (hσ.symm ▸ hclB)]
        exact (hChild pre Δ' x ea hcc hx hea).2
      · unfold gPiLvl; rw [decLvlSet_encLvlSet]
        refine ⟨u, vLevelImaxList us' w, ?_, fun x hx => ?_, VLevel.equiv_refl _⟩
        · obtain ⟨_, _, _, _, _, _, _, _, hEq, _⟩ := mem_gSortCar_isGTypeAt H bud env U v hA
          rw [hEq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
        · obtain ⟨_, _, _, _, _, _, _, _, hEq, _⟩ :=
            mem_gSortCar_isGTypeAt H bud env U v (hRestMem x hx)
          dsimp only; simp only [VExpr.foralls] at hEq
          rw [hEq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
      · have hTy0 := hTyDrop [] Δ 0 (Nat.zero_le _) [] [] (.refl _) .nil
        simp only [List.length_nil, List.drop_zero, List.reverse_nil,
          List.nil_append, hMap0] at hTy0
        exact .base ⟨.imax u (vLevelImaxList us' w), ⟨hu.1, hW⟩, VLevel.equiv_refl _, hTy0⟩
    exact ⟨⟨fun _ => hTopSyn, hASyn, fun pre Δ' x ea hcc hx hea =>
      (hChild pre Δ' x ea hcc hx hea).1⟩, hTopSyn⟩

/-- Multi-binder `gEffRel` introduction for ANY `curriedGPi` function `f`! -/
theorem gEffRel_curriedGPi_intro (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    {M : VName → List VLevel → H.Val} :
    ∀ {ρ : List H.Val} {tele : List VExpr} {us : List VLevel} {ret : VExpr} {w : VLevel}
      {f : H.Val} {Δ σ : List VExpr} {ef : VExpr}
      (hlen : tele.length = us.length), σ.length = ρ.length →
      (∀ u ∈ us, u.WF U ∧ InBound (u.eval v)) → w.WF U → InBound (w.eval v) →
      (∀ (i : Nat) (hi : i < tele.length), (tele[i]'hi).ClosedN (ρ.length + i)) →
      ret.ClosedN (ρ.length + tele.length) →
      (∀ (i : Nat) (hi : i < tele.length) (xs : List H.Val),
        GTeleMem H bud env U v M ρ (tele.take i) xs →
        H.mem (gEval H bud env U v M (xs.reverse ++ ρ) (tele[i]'hi))
          (gSortCar H bud env U v (us[i]'(by omega)))) →
      (∀ (xs : List H.Val), GTeleMem H bud env U v M ρ tele xs →
        H.mem (gEval H bud env U v M (xs.reverse ++ ρ) ret) (gSortCar H bud env U v w)) →
      H.mem f (gEffCar H bud env U v (gEval H bud env U v M ρ (VExpr.foralls tele ret))) →
      gSpineSyn H bud env U v M ρ (VExpr.foralls tele ret) Δ σ →
      HasTypeB InBound bud env U v Δ ef (vExprInstSub σ 0 (VExpr.foralls tele ret)) →
      (∀ (pre Δ' : List VExpr) (xs : List H.Val) (es : List VExpr),
        CtxConvB InBound bud env U v (pre ++ Δ) Δ' →
        GTeleRel H bud env U v M ρ tele xs Δ' es →
        gEffRel H bud env U v (gEval H bud env U v M (xs.reverse ++ ρ) ret) (foldGApps H f xs) Δ'
          (VExpr.apps (ef.liftN pre.length 0) es)) →
      gEffRel H bud env U v (gEval H bud env U v M ρ (VExpr.foralls tele ret)) f Δ ef
  | ρ, [], [], ret, w, f, Δ, σ, ef, _, _, _, _, _, _, _, _, _, _, _, _, hApp => by
    have h1 := hApp [] Δ [] [] (.refl _) .nil
    simpa [VExpr.foralls, foldGApps, VExpr.apps, VExpr.liftN_zero] using h1
  | ρ, A :: rest, u :: us', ret, w, f, Δ, σ, ef, hlen, hσ, hus, hww, hBw, hclT, hclR, hSort, hRetM,
      hf, hSp, hefTy, hApp => by
    have hu := hus u List.mem_cons_self
    have hA : H.mem (gEval H bud env U v M ρ A) (gSortCar H bud env U v u) :=
      hSort 0 (Nat.zero_lt_succ _) [] .nil
    have hW := vLevelImaxList_wf U (fun a ha => (hus a (List.mem_cons_of_mem u ha)).1) hww
    have hB := vLevelImaxList_inBound H v (fun a ha => (hus a (List.mem_cons_of_mem u ha)).2) hBw
    have hBtop : InBound ((VLevel.imax u (vLevelImaxList us' w)).eval v) := inBound_imax H hu.2 hB
    have hclB : (VExpr.foralls rest ret).ClosedN (ρ.length + 1) := by
      have hAll : ∀ (ts : List VExpr) (b : VExpr) (k : Nat),
          (∀ (i : Nat) (hi : i < ts.length), (ts[i]'hi).ClosedN (k + i)) →
          b.ClosedN (k + ts.length) → (VExpr.foralls ts b).ClosedN k := by
        intro ts b; induction ts with
        | nil => intro k _ hb; exact hb
        | cons D ds ih =>
          intro k hds hb
          exact ⟨by simpa using hds 0 (Nat.zero_lt_succ _),
            ih (k + 1) (fun i hi => by
              have h1 := hds (i + 1) (Nat.succ_lt_succ hi)
              simpa [Nat.add_assoc, Nat.add_comm 1] using h1)
              (by simpa [Nat.add_assoc, Nat.add_comm 1] using hb)⟩
      exact hAll rest ret (ρ.length + 1)
        (fun i hi => by
          have h1 := hclT (i + 1) (Nat.succ_lt_succ hi)
          simpa [Nat.add_assoc, Nat.add_comm 1] using h1)
        (by simpa [Nat.add_assoc, Nat.add_comm 1] using hclR)
    have hRestMem : ∀ x, H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A)) →
        H.mem (gEval H bud env U v M (x :: ρ) (VExpr.foralls rest ret))
          (gSortCar H bud env U v (vLevelImaxList us' w)) := fun x hx => by
      rw [gEval_foralls_eq_curriedGPi]
      exact curriedGPi_mem_gSortCar H bud env U v hcl hvPos (by simpa using hlen)
        (fun a ha => hus a (List.mem_cons_of_mem u ha)) hww hBw
        (fun i hi xs hxs => by
          have h1 := hSort (i + 1) (Nat.succ_lt_succ hi) (x :: xs) (.cons hx hxs)
          simpa [List.reverse_cons, List.append_assoc] using h1)
        (fun xs hxs => by
          have h1 := hRetM (x :: xs) (.cons hx hxs)
          simpa [List.reverse_cons, List.append_assoc] using h1)
    have hPiMem := (gPi_mem_gSortCar_imax H bud env U v hcl hvPos hu.1 hW hu.2 hB hA hRestMem).2
    have hIsG := isGType_of_mem_gSortCar H bud env U v hBtop hPiMem
    simp only [VExpr.foralls, List.foldr_cons, gEval] at hf hSp ⊢
    refine gEffRel_gPi_intro H bud env U v hcl hvPos hu.1 hW hu.2 hB hA hRestMem hf
      ⟨vExprInstSub σ 0 (.forallE A (VExpr.foralls rest ret)),
        by rw [← gSyn_gPi]; exact hSp.1 hIsG, hefTy⟩ ?_
    intro pre Δ' x ea hcc hx hea
    have hfxMem : H.mem (gApp H f x)
        (gEffCar H bud env U v (gEval H bud env U v M (x :: ρ) (VExpr.foralls rest ret))) :=
      gApp_mem_gPi H bud env U v hcl hvPos hu.1 hW hu.2 hB hA hRestMem hf hx
    have hSpRest := hSp.2.2 pre Δ' x ea hcc hx hea
    have hefLift : HasTypeB InBound bud env U v Δ' (ef.liftN pre.length 0)
        (.forallE (vExprInstSub (σ.map (·.liftN pre.length 0)) 0 A)
          ((vExprInstSub σ 1 (VExpr.foralls rest ret)).liftN pre.length 1)) := by
      have hW1 := isDefEqB_ctxConvB hcl hcc (IsDefEqB.weakenN (Δ := pre) hcl hefTy)
      have hclA : A.ClosedN σ.length := by rw [hσ]; simpa using hclT 0 (Nat.zero_lt_succ _)
      have hLA : (vExprInstSub σ 0 A).liftN pre.length 0 =
          vExprInstSub (σ.map (·.liftN pre.length 0)) 0 A :=
        (instSub_liftN_map (k := 0) (by simpa using hclA)).symm
      change HasTypeB InBound bud env U v Δ' (ef.liftN pre.length 0)
        (.forallE ((vExprInstSub σ 0 A).liftN pre.length 0)
          ((vExprInstSub σ 1 (VExpr.foralls rest ret)).liftN pre.length 1)) at hW1
      rwa [hLA] at hW1
    have hASyn' : decKSet H (gSyn H (gEval H bud env U v M ρ A)) Δ'
        (vExprInstSub (σ.map (·.liftN pre.length 0)) 0 A) := by
      have hGT := mem_gSortCar_isGTypeAt H bud env U v hA
      obtain ⟨_, _, _, synA, _, _, _, _, hAeq, _, _, hTyA, _⟩ := hGT
      have hclA : A.ClosedN σ.length := by rw [hσ]; simpa using hclT 0 (Nat.zero_lt_succ _)
      have hLA : (vExprInstSub σ 0 A).liftN pre.length 0 =
          vExprInstSub (σ.map (·.liftN pre.length 0)) 0 A :=
        (instSub_liftN_map (k := 0) (by simpa using hclA)).symm
      have hSpA := hSp.2.1
      rw [hAeq, gSyn_gType] at hSpA
      rw [hAeq, gSyn_gType, ← hLA]
      exact hTyA.2.2.1 _ _ _ hcc (hTyA.2.1 Δ pre _ hSpA)
    have heaTy : HasTypeB InBound bud env U v Δ' ea
        (vExprInstSub (σ.map (·.liftN pre.length 0)) 0 A) :=
      isDefEqB_of_gEffRel_both H hu.2 hA hx hASyn' hea hea
    have hAppTy : HasTypeB InBound bud env U v Δ' (.app (ef.liftN pre.length 0) ea)
        (vExprInstSub (ea :: σ.map (·.liftN pre.length 0)) 0 (VExpr.foralls rest ret)) := by
      have h := IsDefEqB.appDF hefLift heaTy
      rwa [instSub_liftN_cons_step (hσ.symm ▸ hclB)] at h
    refine gEffRel_curriedGPi_intro hcl hvPos (by simpa using hlen) (by simp [hσ])
      (fun a ha => hus a (List.mem_cons_of_mem u ha)) hww hBw
      (fun i hi => by
        have h1 := hclT (i + 1) (Nat.succ_lt_succ hi)
        simpa [Nat.add_assoc, Nat.add_comm 1] using h1)
      (by simpa [Nat.add_assoc, Nat.add_comm 1] using hclR)
      (fun i hi xs hxs => by
        have h1 := hSort (i + 1) (Nat.succ_lt_succ hi) (x :: xs) (.cons hx hxs)
        simpa [List.reverse_cons, List.append_assoc] using h1)
      (fun xs hxs => by
        have h1 := hRetM (x :: xs) (.cons hx hxs)
        simpa [List.reverse_cons, List.append_assoc] using h1)
      hfxMem hSpRest hAppTy ?_
    intro pre2 Δ2 xs es hcc2 hrel2
    have hcc' : CtxConvB InBound bud env U v ((pre2 ++ pre) ++ Δ) Δ2 :=
      .trans (by simpa [List.append_assoc] using hcc.append_left pre2) hcc2
    have hea2 := gEffRel_weaken_ctxConv H bud env U v hu.2 hA hx hcc2 hea
    have h1 := hApp (pre2 ++ pre) Δ2 (x :: xs) (ea.liftN pre2.length 0 :: es) hcc'
      (.cons hx hea2 hrel2)
    have hLiftEf : (ef.liftN pre.length 0).liftN pre2.length 0 =
        ef.liftN (pre2 ++ pre).length 0 := by
      rw [VExpr.liftN_liftN_same]; simp [List.length_append, Nat.add_comm]
    simpa [foldGApps_cons, VExpr.apps, List.foldl_cons, VExpr.liftN, hLiftEf,
      List.reverse_cons, List.append_assoc] using h1

/-- Any element of `gEffCar (gPi S F)` is NEVER in `gSortCar l'` (discharges `defeq_ok`'s
vacuous `H.mem lhs (gSortCar l') → ...` obligation for every Pi-typed `VDefEq` in 1 line!). -/
theorem not_mem_gSortCar_of_mem_gPi {u w l' : VLevel} {S f : H.Val} {F : H.Val → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hwu : u.WF U) (hww : w.WF U) (hBu : InBound (u.eval v)) (hBw : InBound (w.eval v))
    (hS : H.mem S (gSortCar H bud env U v u))
    (hF : ∀ x, H.mem x (gEffCar H bud env U v S) → H.mem (F x) (gSortCar H bud env U v w))
    (hf : H.mem f (gEffCar H bud env U v (gPi H bud env U v S F)))
    (hSort : H.mem f (gSortCar H bud env U v l')) : False := by
  have hGT := mem_gSortCar_isGTypeAt H bud env U v hSort
  obtain ⟨_, isP, tag, syn, car, rel, reflFn, pt, hEqG, _⟩ := hGT
  have hPiMem := (gPi_mem_gSortCar_imax H bud env U v hcl hvPos hwu hww hBu hBw hS hF).2
  have hBim := inBound_imax H hBu hBw
  rw [gEffCar_of_isGType H bud env U v (isGType_of_mem_gSortCar H bud env U v hBim hPiMem)] at hf
  unfold gPi at hf; dsimp only at hf
  split at hf
  · rw [gCar_gType, H.mem_singleton, hEqG] at hf
    exact gType_ne_empty H _ _ _ _ _ _ _ _ hf
  · rw [gCar_gType, hEqG] at hf
    unfold gType at hf
    let body := H.pair (H.natVal 0)
      (H.pair (H.pair (if isP then H.natVal 1 else H.natVal 0)
          (H.pair tag (encLvlSet H fun l1 => l'.Equiv l1)))
        (H.pair (H.pair syn car) (H.pair rel (H.pair reflFn pt))))
    obtain ⟨hPairs, _⟩ := H.mem_rawPi.mp hf
    have hm2 : H.mem (H.insert H.empty (H.singleton body)) (H.pair H.empty body) :=
      H.mem_insert.mpr (Or.inr (H.mem_singleton.mpr rfl))
    obtain ⟨x, _, y, _, hPairEq⟩ := hPairs _ hm2
    have hmE : H.mem H.empty (H.pair x y) := by
      rw [← hPairEq]; exact H.mem_insert.mpr (Or.inl rfl)
    rcases H.mem_insert.mp hmE with h1 | h2
    · exact H.not_mem_empty x (by rw [h1]; exact H.mem_singleton.mpr rfl)
    · exact H.not_mem_empty x (by rw [H.mem_singleton.mp h2]; exact H.mem_insert.mpr (Or.inl rfl))

/-- `vExprInstSub σ k` cancels `liftN σ.length k` on any expression. -/
theorem vExprInstSub_liftN_cancel (σ : List VExpr) :
    ∀ (k : Nat) (e : VExpr), vExprInstSub σ k (e.liftN σ.length k) = e
  | k, .bvar i => by
    simp only [VExpr.liftN]
    by_cases h : k ≤ i
    · have hnot : ¬ (i + σ.length < k) := by omega
      have hge : σ.length ≤ i + σ.length - k := by omega
      simp only [h, ↓reduceIte, vExprInstSub, hnot, List.getElem?_eq_none hge, Nat.add_sub_cancel]
    · simp only [h, ↓reduceIte, vExprInstSub, show i < k by omega]
  | _, .sort _ | _, .const _ _ => rfl
  | k, .app f a => by
    simp only [VExpr.liftN, vExprInstSub, vExprInstSub_liftN_cancel σ k f,
      vExprInstSub_liftN_cancel σ k a]
  | k, .lam A b => by
    simp only [VExpr.liftN, vExprInstSub, vExprInstSub_liftN_cancel σ k A,
      vExprInstSub_liftN_cancel σ (k + 1) b]
  | k, .forallE A B => by
    simp only [VExpr.liftN, vExprInstSub, vExprInstSub_liftN_cancel σ k A,
      vExprInstSub_liftN_cancel σ (k + 1) B]

/-- Snoc-instantiation: `vExprInstSub (σ ++ [a]) k e = vExprInstSub σ k (e.inst a (k + σ.length))`.
-/
theorem vExprInstSub_snoc (σ : List VExpr) (a : VExpr) :
    ∀ (k : Nat) (e : VExpr),
      vExprInstSub (σ ++ [a]) k e = vExprInstSub σ k (e.inst a (k + σ.length))
  | k, .bvar i => by
    simp only [VExpr.inst]
    by_cases hlt : i < k
    · simp only [vExprInstSub, hlt, ↓reduceIte, show i < k + σ.length by omega]
    · by_cases hmid : i < k + σ.length
      · have hi : i - k < σ.length := by omega
        simp only [vExprInstSub, hlt, hmid, ↓reduceIte, List.getElem?_append_left hi,
          List.getElem?_eq_getElem hi]
      · by_cases heq : i = k + σ.length
        · subst heq
          have hsub : k + σ.length - k = σ.length := by omega
          simp only [vExprInstSub, hlt, hmid, ↓reduceIte, hsub,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
          have hL : a.liftN (k + σ.length) 0 = (a.liftN k 0).liftN σ.length k := by
            rw [Nat.add_comm k σ.length, ← VExpr.liftN_liftN_same]
            simpa using (VExpr.liftN_liftN_comm a k σ.length 0 0 (Nat.zero_le 0)).symm
          rw [hL, vExprInstSub_liftN_cancel]
        · have hnot1 : ¬ (i - 1 < k) := by omega
          have hge1 : σ.length ≤ i - 1 - k := by omega
          have hge2 : (σ ++ [a]).length ≤ i - k := by simp; omega
          simp only [vExprInstSub, hlt, hmid, heq, hnot1, ↓reduceIte, List.getElem?_eq_none hge1,
            List.getElem?_eq_none hge2, List.length_append, List.length_singleton]
          congr 1; omega
  | _, .sort _ | _, .const _ _ => rfl
  | k, .app f x => by
    simp only [VExpr.inst, vExprInstSub, vExprInstSub_snoc σ a k f, vExprInstSub_snoc σ a k x]
  | k, .lam A b => by
    simp only [VExpr.inst, vExprInstSub, vExprInstSub_snoc σ a k A]
    have h1 := vExprInstSub_snoc σ a (k + 1) b
    rw [show k + 1 + σ.length = k + σ.length + 1 by omega] at h1
    rw [h1]
  | k, .forallE A B => by
    simp only [VExpr.inst, vExprInstSub, vExprInstSub_snoc σ a k A]
    have h1 := vExprInstSub_snoc σ a (k + 1) B
    rw [show k + 1 + σ.length = k + σ.length + 1 by omega] at h1
    rw [h1]

/-- Instantiating a `VExpr.lams` telescope pushes `inst` through each binder and into the body. -/
theorem vExpr_inst_lams (e0 : VExpr) :
    ∀ (k : Nat) (tele : List VExpr) (body : VExpr),
      (VExpr.lams tele body).inst e0 k =
        VExpr.lams (tele.mapIdx fun i T => T.inst e0 (k + i)) (body.inst e0 (k + tele.length))
  | _, [], _ => rfl
  | k, A :: rest, body => by
    have ih := vExpr_inst_lams e0 (k + 1) rest body
    simp only [VExpr.lams, List.foldr_cons, VExpr.inst, List.mapIdx_cons, Nat.add_zero,
      List.length_cons] at ih ⊢
    congr 1; rw [ih]; congr 1
    · congr 1; omega
    · refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      simp only [List.getElem_mapIdx]; congr 1; omega

/-- Instantiating a `VExpr.foralls` telescope pushes `inst` through each binder and into the return
type. -/
theorem vExpr_inst_foralls (e0 : VExpr) :
    ∀ (k : Nat) (tele : List VExpr) (ret : VExpr),
      (VExpr.foralls tele ret).inst e0 k =
        VExpr.foralls (tele.mapIdx fun i T => T.inst e0 (k + i)) (ret.inst e0 (k + tele.length))
  | _, [], _ => rfl
  | k, A :: rest, ret => by
    have ih := vExpr_inst_foralls e0 (k + 1) rest ret
    simp only [VExpr.foralls, List.foldr_cons, VExpr.inst, List.mapIdx_cons, Nat.add_zero,
      List.length_cons] at ih ⊢
    congr 1; rw [ih]; congr 1
    · congr 1; omega
    · refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      simp only [List.getElem_mapIdx]; congr 1; omega

/-- Telescopic `CtxSubstB` lifting a substitution `e0 : A0` across a reversed telescope `rest`. -/
theorem ctxSubstB_tele {Δ : List VExpr} {e0 A0 : VExpr}
    (ha : HasTypeB InBound bud env U v Δ e0 A0) :
    ∀ (rest : List VExpr),
      CtxSubstB InBound bud env U v e0 A0 rest.length
        (rest.reverse ++ A0 :: Δ)
        ((rest.mapIdx fun i T => T.inst e0 i).reverse ++ Δ) := by
  have haux : ∀ (rev : List VExpr),
      CtxSubstB InBound bud env U v e0 A0 rev.length
        (rev ++ A0 :: Δ)
        ((rev.reverse.mapIdx fun i T => T.inst e0 i).reverse ++ Δ) := by
    intro rev; induction rev with
    | nil => simpa using CtxSubstB.zero ha
    | cons B rs ih =>
      simpa [List.reverse_cons, List.mapIdx_append, List.length_reverse] using
        CtxSubstB.succ (A := B) ih
  intro rest
  simpa [List.length_reverse, List.reverse_reverse] using haux rest.reverse

/-- Multi-binder lambda typing `HasTypeB Δ (VExpr.lams tele body) (VExpr.foralls tele ret)`. -/
theorem hasTypeB_lams_of_tele {us : List VLevel} :
    ∀ {Δ tele : List VExpr} {body ret : VExpr}
      (hlen : tele.length = us.length),
      (∀ u ∈ us, InBound (u.eval v)) →
      (∀ (i : Nat) (hi : i < tele.length),
        HasTypeB InBound bud env U v ((tele.take i).reverse ++ Δ) (tele[i]'hi)
          (.sort (us[i]'(by omega)))) →
      HasTypeB InBound bud env U v (tele.reverse ++ Δ) body ret →
      HasTypeB InBound bud env U v Δ (VExpr.lams tele body) (VExpr.foralls tele ret)
  | _, [], _, _, hlen, _, _, hbody => by
    cases us with
    | nil => simpa [VExpr.lams, VExpr.foralls] using hbody
    | cons _ _ => cases hlen
  | Δ, A :: rest, body, ret, hlen, hus, htele, hbody => by
    cases us with
    | nil => cases hlen
    | cons u us' =>
      have hA : HasTypeB InBound bud env U v Δ A (.sort u) := by
        simpa using htele 0 (Nat.zero_lt_succ _)
      have hRest := hasTypeB_lams_of_tele (us := us') (Δ := A :: Δ) (by simpa using hlen)
        (fun a ha => hus a (List.mem_cons_of_mem u ha))
        (fun i hi => by
          have h1 := htele (i + 1) (Nat.succ_lt_succ hi)
          simpa [List.take_succ_cons, List.reverse_cons, List.append_assoc] using h1)
        (by simpa [List.reverse_cons, List.append_assoc] using hbody)
      exact .lamDF (hus u List.mem_cons_self) hA hRest

/-- Peel `n` lambda layers from a definitional equality between two multi-binder lambdas via
`IsDefEqB.app_lam_congr` + `IsDefEqB.subst`! -/
theorem isDefEqB_peel_lams (hcl : env.Closed) :
    ∀ {Δ tele : List VExpr} {us : List VLevel} {lhs rhs ret : VExpr} {es : List VExpr}
      (hlen : tele.length = us.length) (helen : es.length = tele.length),
      (∀ u ∈ us, InBound (u.eval v)) →
      IsDefEqB InBound bud env U v Δ (VExpr.lams tele lhs) (VExpr.lams tele rhs)
        (VExpr.foralls tele ret) →
      (∀ (i : Nat) (hi : i < tele.length),
        HasTypeB InBound bud env U v ((tele.take i).reverse ++ Δ) (tele[i]'hi)
          (.sort (us[i]'(by omega)))) →
      HasTypeB InBound bud env U v (tele.reverse ++ Δ) lhs ret →
      HasTypeB InBound bud env U v (tele.reverse ++ Δ) rhs ret →
      (∀ (i : Nat) (hi : i < tele.length),
        HasTypeB InBound bud env U v Δ (es[i]'(by omega))
          (vExprInstSub (es.take i).reverse 0 (tele[i]'hi))) →
      IsDefEqB InBound bud env U v Δ
        (vExprInstSub es.reverse 0 lhs) (vExprInstSub es.reverse 0 rhs)
        (vExprInstSub es.reverse 0 ret)
  | _, [], [], _, _, _, [], _, _, _, hEq, _, _, _, _ => by
    have hId : ∀ e, vExprInstSub [] 0 e = e := fun e => by
      simpa [VExpr.liftN_zero] using vExprInstSub_liftN_cancel [] 0 e
    simpa [VExpr.lams, VExpr.foralls, hId] using hEq
  | Δ, A :: rest, u :: us', lhs, rhs, ret, a :: es', hlen, helen, hus, hEq, htele, hlhs,
      hrhs, hes => by
    have hA : HasTypeB InBound bud env U v Δ A (.sort u) := by
      simpa using htele 0 (Nat.zero_lt_succ _)
    have ha : HasTypeB InBound bud env U v Δ a A := by
      have h0 := hes 0 (Nat.zero_lt_succ _)
      have hId : vExprInstSub [] 0 A = A := by
        simpa [VExpr.liftN_zero] using vExprInstSub_liftN_cancel [] 0 A
      simpa [hId] using h0
    have hLhsRest := hasTypeB_lams_of_tele bud env U v (us := us') (Δ := A :: Δ)
      (by simpa using hlen) (fun x hx => hus x (List.mem_cons_of_mem u hx))
      (fun i hi => by
        have h1 := htele (i + 1) (Nat.succ_lt_succ hi)
        simpa [List.take_succ_cons, List.reverse_cons, List.append_assoc] using h1)
      (by simpa [List.reverse_cons, List.append_assoc] using hlhs)
    have hRhsRest := hasTypeB_lams_of_tele bud env U v (us := us') (Δ := A :: Δ)
      (by simpa using hlen) (fun x hx => hus x (List.mem_cons_of_mem u hx))
      (fun i hi => by
        have h1 := htele (i + 1) (Nat.succ_lt_succ hi)
        simpa [List.take_succ_cons, List.reverse_cons, List.append_assoc] using h1)
      (by simpa [List.reverse_cons, List.append_assoc] using hrhs)
    have hStep := IsDefEqB.app_lam_congr (hus u List.mem_cons_self) hEq hA hLhsRest hRhsRest ha
    change IsDefEqB InBound bud env U v Δ
      ((VExpr.lams rest lhs).inst a 0) ((VExpr.lams rest rhs).inst a 0)
      ((VExpr.foralls rest ret).inst a 0) at hStep
    rw [vExpr_inst_lams, vExpr_inst_lams, vExpr_inst_foralls] at hStep
    simp only [Nat.zero_add] at hStep
    let rest' := rest.mapIdx fun i T => T.inst a i
    have hRestLen : rest'.length = us'.length := by simp [rest'] at hlen ⊢; omega
    have hEsLen : es'.length = rest'.length := by simp [rest'] at helen ⊢; omega
    have hTele' : ∀ (i : Nat) (hi : i < rest'.length),
        HasTypeB InBound bud env U v ((rest'.take i).reverse ++ Δ) (rest'[i]'hi)
          (.sort (us'[i]'(by omega))) := by
      intro i hi
      have hi0 : i < rest.length := by simpa [rest'] using hi
      have hOrig := htele (i + 1) (Nat.succ_lt_succ hi0)
      simp only [List.take_succ_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.getElem_cons_succ] at hOrig
      have hSub := IsDefEqB.subst hcl (ctxSubstB_tele bud env U v ha (rest.take i)) hOrig
      have hTk : (rest.take i).mapIdx (fun j T => T.inst a j) = rest'.take i := by
        refine List.ext_getElem (by simp [rest']) fun j h1 h2 => ?_
        simp [rest', List.getElem_take]
      have hLenTk : (rest.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi0)
      simpa [HasTypeB, rest', hTk, hLenTk, VExpr.inst] using hSub
    have hLhs' : HasTypeB InBound bud env U v (rest'.reverse ++ Δ)
        (lhs.inst a rest.length) (ret.inst a rest.length) := by
      have h1 : HasTypeB InBound bud env U v (rest.reverse ++ A :: Δ) lhs ret := by
        simpa [List.reverse_cons, List.append_assoc] using hlhs
      exact IsDefEqB.subst hcl (ctxSubstB_tele bud env U v ha rest) h1
    have hRhs' : HasTypeB InBound bud env U v (rest'.reverse ++ Δ)
        (rhs.inst a rest.length) (ret.inst a rest.length) := by
      have h1 : HasTypeB InBound bud env U v (rest.reverse ++ A :: Δ) rhs ret := by
        simpa [List.reverse_cons, List.append_assoc] using hrhs
      exact IsDefEqB.subst hcl (ctxSubstB_tele bud env U v ha rest) h1
    have hEs' : ∀ (i : Nat) (hi : i < rest'.length),
        HasTypeB InBound bud env U v Δ (es'[i]'(by omega))
          (vExprInstSub (es'.take i).reverse 0 (rest'[i]'hi)) := by
      intro i hi
      have hi0 : i < rest.length := by simpa [rest'] using hi
      have h1 := hes (i + 1) (Nat.succ_lt_succ hi0)
      simp only [List.take_succ_cons, List.reverse_cons, List.getElem_cons_succ] at h1
      have hLenE : (es'.take i).reverse.length = i := by
        rw [List.length_reverse, List.length_take_of_le]; omega
      have hSnoc := vExprInstSub_snoc (es'.take i).reverse a 0 (rest[i]'hi0)
      rw [Nat.zero_add, hLenE] at hSnoc
      simpa [rest', hSnoc] using h1
    have hIH := isDefEqB_peel_lams hcl hRestLen hEsLen
      (fun x hx => hus x (List.mem_cons_of_mem u hx)) hStep hTele' hLhs' hRhs' hEs'
    have hLenEs : es'.reverse.length = rest.length := by
      rw [List.length_reverse]; simp at helen; omega
    have hS1 := vExprInstSub_snoc es'.reverse a 0 lhs
    have hS2 := vExprInstSub_snoc es'.reverse a 0 rhs
    have hS3 := vExprInstSub_snoc es'.reverse a 0 ret
    rw [Nat.zero_add, hLenEs] at hS1 hS2 hS3
    simpa [List.reverse_cons, hS1, hS2, hS3] using hIH

/-- Multi-binder $\beta$-reduction: `VExpr.apps (VExpr.lams tele body) es` reduces to
`vExprInstSub es.reverse 0 body`! -/
theorem isDefEqB_beta_lams (hcl : env.Closed) :
    ∀ {Δ tele : List VExpr} {us : List VLevel} {body ret : VExpr} {es : List VExpr}
      (hlen : tele.length = us.length) (helen : es.length = tele.length),
      (∀ u ∈ us, InBound (u.eval v)) →
      (∀ (i : Nat) (hi : i < tele.length),
        HasTypeB InBound bud env U v ((tele.take i).reverse ++ Δ) (tele[i]'hi)
          (.sort (us[i]'(by omega)))) →
      HasTypeB InBound bud env U v (tele.reverse ++ Δ) body ret →
      (∀ (i : Nat) (hi : i < tele.length),
        HasTypeB InBound bud env U v Δ (es[i]'(by omega))
          (vExprInstSub (es.take i).reverse 0 (tele[i]'hi))) →
      IsDefEqB InBound bud env U v Δ
        (VExpr.apps (VExpr.lams tele body) es) (vExprInstSub es.reverse 0 body)
        (vExprInstSub es.reverse 0 ret)
  | Δ, [], [], body, ret, [], _, _, _, _, hbody, _ => by
    have hId : ∀ e, vExprInstSub [] 0 e = e := fun e => by
      simpa [VExpr.liftN_zero] using vExprInstSub_liftN_cancel [] 0 e
    simpa [HasTypeB, VExpr.apps, VExpr.lams, hId] using hbody
  | Δ, A :: rest, u :: us', body, ret, a :: es', hlen, helen, hus, htele, hbody, hes => by
    have hA : HasTypeB InBound bud env U v Δ A (.sort u) := by
      simpa using htele 0 (Nat.zero_lt_succ _)
    have ha : HasTypeB InBound bud env U v Δ a A := by
      have h0 := hes 0 (Nat.zero_lt_succ _)
      have hId : vExprInstSub [] 0 A = A := by
        simpa [VExpr.liftN_zero] using vExprInstSub_liftN_cancel [] 0 A
      simpa [hId] using h0
    have hRest := hasTypeB_lams_of_tele bud env U v (us := us') (Δ := A :: Δ)
      (by simpa using hlen) (fun x hx => hus x (List.mem_cons_of_mem u hx))
      (fun i hi => by
        have h1 := htele (i + 1) (Nat.succ_lt_succ hi)
        simpa [List.take_succ_cons, List.reverse_cons, List.append_assoc] using h1)
      (by simpa [List.reverse_cons, List.append_assoc] using hbody)
    have hBeta1 := IsDefEqB.beta (hus u List.mem_cons_self) hA hRest ha
    change IsDefEqB InBound bud env U v Δ (.app (.lam A (VExpr.lams rest body)) a)
      ((VExpr.lams rest body).inst a 0) ((VExpr.foralls rest ret).inst a 0) at hBeta1
    rw [vExpr_inst_lams, vExpr_inst_foralls] at hBeta1
    simp only [Nat.zero_add] at hBeta1
    let rest' := rest.mapIdx fun i T => T.inst a i
    have hRestLen : rest'.length = us'.length := by simp [rest'] at hlen ⊢; omega
    have hEsLen : es'.length = rest'.length := by simp [rest'] at helen ⊢; omega
    have hTele' : ∀ (i : Nat) (hi : i < rest'.length),
        HasTypeB InBound bud env U v ((rest'.take i).reverse ++ Δ) (rest'[i]'hi)
          (.sort (us'[i]'(by omega))) := by
      intro i hi
      have hi0 : i < rest.length := by simpa [rest'] using hi
      have hOrig := htele (i + 1) (Nat.succ_lt_succ hi0)
      simp only [List.take_succ_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.getElem_cons_succ] at hOrig
      have hSub := IsDefEqB.subst hcl (ctxSubstB_tele bud env U v ha (rest.take i)) hOrig
      have hTk : (rest.take i).mapIdx (fun j T => T.inst a j) = rest'.take i := by
        refine List.ext_getElem (by simp [rest']) fun j h1 h2 => ?_
        simp [rest', List.getElem_take]
      have hLenTk : (rest.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi0)
      simpa [HasTypeB, rest', hTk, hLenTk, VExpr.inst] using hSub
    have hBody' : HasTypeB InBound bud env U v (rest'.reverse ++ Δ)
        (body.inst a rest.length) (ret.inst a rest.length) := by
      have h1 : HasTypeB InBound bud env U v (rest.reverse ++ A :: Δ) body ret := by
        simpa [List.reverse_cons, List.append_assoc] using hbody
      exact IsDefEqB.subst hcl (ctxSubstB_tele bud env U v ha rest) h1
    have hEs' : ∀ (i : Nat) (hi : i < rest'.length),
        HasTypeB InBound bud env U v Δ (es'[i]'(by omega))
          (vExprInstSub (es'.take i).reverse 0 (rest'[i]'hi)) := by
      intro i hi
      have hi0 : i < rest.length := by simpa [rest'] using hi
      have h1 := hes (i + 1) (Nat.succ_lt_succ hi0)
      simp only [List.take_succ_cons, List.reverse_cons, List.getElem_cons_succ] at h1
      have hLenE : (es'.take i).reverse.length = i := by
        rw [List.length_reverse, List.length_take_of_le]; omega
      have hSnoc := vExprInstSub_snoc (es'.take i).reverse a 0 (rest[i]'hi0)
      rw [Nat.zero_add, hLenE] at hSnoc
      simpa [rest', hSnoc] using h1
    -- Lift `hBeta1` through `VExpr.apps _ es'` (structural induction on `xs`)!
    have hAppsEq : ∀ {xs : List VExpr} {f g : VExpr} {ts : List VExpr} {r : VExpr}
        (hl : xs.length = ts.length),
        IsDefEqB InBound bud env U v Δ f g (VExpr.foralls ts r) →
        (∀ (i : Nat) (hi : i < ts.length),
          HasTypeB InBound bud env U v Δ (xs[i]'(by omega))
            (vExprInstSub (xs.take i).reverse 0 (ts[i]'hi))) →
        IsDefEqB InBound bud env U v Δ (VExpr.apps f xs) (VExpr.apps g xs)
          (vExprInstSub xs.reverse 0 r) := by
      intro xs; induction xs with
      | nil =>
        intro f g ts r hl hfg _
        cases ts with
        | nil =>
          have hId : vExprInstSub [] 0 r = r := by
            simpa [VExpr.liftN_zero] using vExprInstSub_liftN_cancel [] 0 r
          simpa [VExpr.apps, VExpr.foralls, hId] using hfg
        | cons _ _ => cases hl
      | cons x xs' ih =>
        intro f g ts r hl hfg hxs
        cases ts with
        | nil => cases hl
        | cons B bs =>
          have hx : HasTypeB InBound bud env U v Δ x B := by
            have h0 := hxs 0 (Nat.zero_lt_succ _)
            have hId : vExprInstSub [] 0 B = B := by
              simpa [VExpr.liftN_zero] using vExprInstSub_liftN_cancel [] 0 B
            simpa [hId] using h0
          have hStep := IsDefEqB.appDF hfg hx
          change IsDefEqB InBound bud env U v Δ (.app f x) (.app g x)
            ((VExpr.foralls bs r).inst x 0) at hStep
          rw [vExpr_inst_foralls] at hStep; simp only [Nat.zero_add] at hStep
          have hRec := ih (ts := bs.mapIdx fun i T => T.inst x i) (r := r.inst x bs.length)
            (by simp at hl ⊢; omega) hStep fun i hi => by
              have hi0 : i < bs.length := by simpa using hi
              have h1 := hxs (i + 1) (Nat.succ_lt_succ hi0)
              simp only [List.take_succ_cons, List.reverse_cons, List.getElem_cons_succ] at h1
              have hLenE : (xs'.take i).reverse.length = i := by
                rw [List.length_reverse, List.length_take_of_le]; simp at hl; omega
              have hSnoc := vExprInstSub_snoc (xs'.take i).reverse x 0 (bs[i]'hi0)
              rw [Nat.zero_add, hLenE] at hSnoc
              simpa [hSnoc] using h1
          have hLenX : xs'.reverse.length = bs.length := by
            rw [List.length_reverse]; simp at hl; omega
          have hSr := vExprInstSub_snoc xs'.reverse x 0 r
          rw [Nat.zero_add, hLenX] at hSr
          simpa [VExpr.apps, List.foldl_cons, List.reverse_cons, hSr] using hRec
    have hLift := hAppsEq hEsLen hBeta1 hEs'
    have hIH := isDefEqB_beta_lams hcl hRestLen hEsLen
      (fun x hx => hus x (List.mem_cons_of_mem u hx)) hTele' hBody' hEs'
    have hLenEs : es'.reverse.length = rest.length := by
      rw [List.length_reverse]; simp at helen; omega
    have hS1 := vExprInstSub_snoc es'.reverse a 0 body
    have hS2 := vExprInstSub_snoc es'.reverse a 0 ret
    rw [Nat.zero_add, hLenEs] at hS1 hS2
    simpa [VExpr.apps, List.foldl_cons, VExpr.lams, List.foldr_cons,
      List.reverse_cons, hS1, hS2] using hLift.trans hIH

end CurriedGluedSec

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 GEnvModelOn
#assert_std3 GEnvModelOn.to_gEnvModel
#assert_std3 GEnvModelOn.of_gEnvModel
#assert_std3 gEnvModelOn_empty
#assert_std3 GEnvModelOn.mono_bud
#assert_std3 gEval_congr_hasConst
#assert_std3 gTypeSem_congr_hasConst
#assert_std3 gSpineSyn_congr_hasConst
#assert_std3 GEnvModelOn.extend_fresh
#assert_std3 isDefEqB_lift_env
#assert_std3 gIndTagPred
#assert_std3 gIndTagPayload
#assert_std3 gIndTag
#assert_std3 gIndTagPayload_mem_powerset
#assert_std3 gIndTag_mem_gTagPool0
#assert_std3 gIndTag_mem_U1
#assert_std3 mem_gIndTagPayload_iff
#assert_std3 gIndTag_congr
#assert_std3 gIndTag_inj
#assert_std3 gPi_ne_of_gTag_tag3
#assert_std3 gSort_ne_of_gTag_tag3
#assert_std3 pi_ind_disj_of_gTag3
#assert_std3 sort_ind_disj_of_gTag3
#assert_std3 isDefEqB_of_gEffRel_both
#assert_std3 isDefEqB_of_gEffRel_gSort_both
#assert_std3 foldGApps
#assert_std3 foldGApps_nil
#assert_std3 foldGApps_cons
#assert_std3 foldGApps_append
#assert_std3 gEval_apps_eq_foldGApps
#assert_std3 curriedGLam
#assert_std3 curriedGPi
#assert_std3 gEval_foralls_eq_curriedGPi
#assert_std3 gEval_lams_eq_curriedGLam
#assert_std3 GTeleMem
#assert_std3 GTeleMem.length_eq
#assert_std3 GTeleMem.append
#assert_std3 GTeleMem.split_append
#assert_std3 foldGApps_curriedGLam
#assert_std3 curriedGLam_congr
#assert_std3 GTeleRel
#assert_std3 GTeleRel.to_mem
#assert_std3 GTeleRel.length_eq
#assert_std3 GTeleRel.append
#assert_std3 gTeleSet
#assert_std3 mem_gTeleSet_iff
#assert_std3 gTeleSet_mem_U
#assert_std3 gWSet
#assert_std3 gWSet_mem
#assert_std3 gWSet_intro
#assert_std3 gWSet_ind
#assert_std3 vLevelImaxList
#assert_std3 vLevelImaxList_wf
#assert_std3 vLevelImaxList_inBound
#assert_std3 gEffRel_closed_isDefEqB
#assert_std3 gEffRel_weaken_ctxConv
#assert_std3 GTeleRel.weaken_ctxConv
#assert_std3 vExprInstSub_foralls
#assert_std3 hasTypeB_foralls_of_tele
#assert_std3 curriedGPi_mem_gSortCar
#assert_std3 curriedGPi_gTypeSem
#assert_std3 curriedGLam_mem_curriedGPi
#assert_std3 curriedGPi_gSpineSyn
#assert_std3 gEffRel_curriedGPi_intro
#assert_std3 not_mem_gSortCar_of_mem_gPi
#assert_std3 vExprInstSub_liftN_cancel
#assert_std3 vExprInstSub_snoc
#assert_std3 vExpr_inst_lams
#assert_std3 vExpr_inst_foralls
#assert_std3 ctxSubstB_tele
#assert_std3 hasTypeB_lams_of_tele
#assert_std3 isDefEqB_peel_lams
#assert_std3 isDefEqB_beta_lams

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvRecIndCore
