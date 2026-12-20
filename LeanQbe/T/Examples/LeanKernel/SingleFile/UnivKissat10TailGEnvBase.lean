/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBool
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 `bs_kissat` Tail Universal `Prop`-Inductive Glued Core & Spine Combinators
(`SingleFile/UnivKissat10TailGEnvBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) shared core for Decls 6–10 of
`bs_kissat` inside ANY `SemHierarchy InBound`:

1. **`encNatSet` & `gPropInd`**: universal `Prop`-inductive glued type with injective tag
   `H.pair (H.natVal 3) payload ∈ gTagPool0 H` (disjoint from `gSort` tag `0`, `gPi` tag `1`,
   `gNeut` tag `2`), full `IsGTypeAt`, `gEffCar`, `gEffRel`, and `gPropInd_inj_payload`.
2. **`gPi_step_spec` & `gDefEq_all10_of_pi_core`**: one-step Π-spine `GTypeSem`/`gSpineSyn`
   builder and 10-conjunct `GEnvModel.defeq_ok` factoring helper.
3. **Arity Pinning & Tag-Separation Combinators**: `hasTypeB_const_exact`,
   `apps_const_args_len_eq_of_hasTypeCastB`, `pi_ind_disj_of_eval_ne_gPi`,
   `sort_ind_disj_of_eval_ne_gSort`, `gEval_eq_of_hasTypeCastB_pair`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvBase

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBool
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissat10TailGEnvBase leaked arch imports: {arch.toList}"

public section

section PropIndCore

variable {InBound : Nat → Prop} (H : SemHierarchy InBound)

/-- Injective encoding of any `Nat → Prop` into `H.powerset (encBaseW H)` (for injective tags). -/
@[expose] noncomputable def encNatSet (Q : Nat → Prop) : H.Val :=
  H.sep (fun w => ∃ n, w = dWOfNat H n ∧ Q n) (encBaseW H)

theorem encNatSet_mem_powerset (Q : Nat → Prop) :
    H.mem (encNatSet H Q) (H.powerset (encBaseW H)) :=
  H.mem_powerset.mpr fun _ hw => (H.mem_sep.mp hw).1

theorem mem_encNatSet_iff {Q : Nat → Prop} {n : Nat} :
    H.mem (dWOfNat H n) (encNatSet H Q) ↔ Q n := by
  unfold encNatSet; rw [H.mem_sep]
  constructor
  · rintro ⟨_, m, hEq, hq⟩; exact (dWOfNat_inj H hEq) ▸ hq
  · intro hq; exact ⟨dWOfNat_mem_encBaseW H n, n, rfl, hq⟩

theorem encNatSet_ext {Q1 Q2 : Nat → Prop} (h : ∀ n, Q1 n ↔ Q2 n) :
    encNatSet H Q1 = encNatSet H Q2 := by
  apply H.ext; intro w; unfold encNatSet; simp only [H.mem_sep]
  constructor
  · rintro ⟨hw, n, rfl, hq⟩; exact ⟨hw, n, rfl, (h n).mp hq⟩
  · rintro ⟨hw, n, rfl, hq⟩; exact ⟨hw, n, rfl, (h n).mpr hq⟩

theorem encNatSet_inj {Q1 Q2 : Nat → Prop} (h : encNatSet H Q1 = encNatSet H Q2) :
    ∀ n, Q1 n ↔ Q2 n := fun n => by
  rw [← mem_encNatSet_iff H (Q := Q1), h, mem_encNatSet_iff H]

variable (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)

/-- Universal Kripke-glued `Prop` inductive type with injective tag `H.pair (H.natVal 3) payload`
(disjoint from `gSort` tag `0`, `gPi` tag `1`, and `gNeut` tag `2`). -/
@[expose] noncomputable def gPropInd (payload syn : H.Val) : H.Val :=
  gType H true (H.pair (H.natVal 3) payload) (encLvlSet H fun l' => VLevel.zero.Equiv l')
    syn (H.singleton H.empty)
    (H.rawLam (H.singleton H.empty) fun _ =>
      encKSet H fun Δ e => ∃ P, decKSet H syn Δ P ∧ HasTypeB InBound bud env U v Δ e P)
    (H.rawLam (H.powerset (encBaseW H)) fun _ => H.empty)
    H.empty

theorem gSyn_gPropInd (payload syn : H.Val) :
    gSyn H (gPropInd H bud env U v payload syn) = syn :=
  gSyn_gType H _ _ _ _ _ _ _ _

theorem gPropInd_ne_gPi (payload syn S : H.Val) (F : H.Val → H.Val) :
    gPropInd H bud env U v payload syn ≠ gPi H bud env U v S F := fun h => by
  have ht := congrArg (gTag H) h
  unfold gPropInd gPi at ht; dsimp only at ht
  by_cases hp : ∀ x, H.mem x (gEffCar H bud env U v S) → gEffIsProp H bud env U v (F x)
  · rw [ite_eq_left hp, gTag_gType, gTag_gType] at ht
    exact absurd (H.natVal_inj (H.pair_inj ht).1) (by decide)
  · rw [ite_eq_right hp, gTag_gType, gTag_gType] at ht
    exact absurd (H.natVal_inj (H.pair_inj ht).1) (by decide)

theorem gPropInd_ne_gSort (payload syn : H.Val) (l : VLevel) :
    gPropInd H bud env U v payload syn ≠ gSort H bud env U v l := fun h => by
  have ht := congrArg (gTag H) h
  unfold gPropInd gSort at ht; dsimp only at ht
  rw [gTag_gType, gTag_gType] at ht
  exact absurd (H.natVal_inj (H.pair_inj ht).1) (by decide)

theorem gPropInd_inj_payload {p1 s1 p2 s2 : H.Val}
    (h : gPropInd H bud env U v p1 s1 = gPropInd H bud env U v p2 s2) :
    p1 = p2 ∧ s1 = s2 := by
  have ht := congrArg (gTag H) h
  have hs := congrArg (gSyn H) h
  unfold gPropInd at ht hs
  rw [gTag_gType, gTag_gType] at ht
  rw [gSyn_gType, gSyn_gType] at hs
  exact ⟨(H.pair_inj ht).2, hs⟩

theorem isGTypeAt_gPropInd (hcl : env.Closed) {payload syn : H.Val}
    (hpay : H.mem payload (H.powerset (encBaseW H)))
    (hsyn : H.mem syn (H.powerset (encBaseW H)))
    (hTy : IsTySyn InBound bud env U v .zero (decKSet H syn)) :
    IsGTypeAt H bud env U v .zero (gPropInd H bud env U v payload syn) ∧
    H.mem (gPropInd H bud env U v payload syn) (gSortCar H bud env U v .zero) := by
  have hG1 := H.groth_U 1 (Nat.le_refl 1) H.inBound_one
  have htag0 : H.mem (H.pair (H.natVal 3) payload) (gTagPool0 H) := by
    refine (mem_gUnion_iff H).mpr (Or.inr ((mem_gUnion_iff H).mpr (Or.inr ?_)))
    exact H.mem_image.mpr ⟨payload, hpay, rfl⟩
  have htag1 : H.mem (H.pair (H.natVal 3) payload) (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
    hG1.1 _ _ htag0 (gTagPool0_mem_U1 H)
  let Q := fun Δ e => ∃ P, decKSet H syn Δ P ∧ HasTypeB InBound bud env U v Δ e P
  have hQ : IsTmSyn InBound bud env U v (decKSet H syn) Q := by
    refine ⟨fun _ _ h => h,
      fun Δ pre e ⟨P, hP, he⟩ =>
        ⟨P.liftN pre.length 0, hTy.2.1 Δ pre P hP, IsDefEqB.weakenN hcl he⟩,
      fun _ _ _ hcc ⟨P, hP, he⟩ => ⟨P, hTy.2.2.1 _ _ _ hcc hP, isDefEqB_ctxConvB hcl hcc he⟩,
      fun Δ e1 e2 ⟨P1, hP1, h1⟩ ⟨P2, hP2, h2⟩ P hP => by
        have h1' := (hTy.2.2.2.1 _ _ _ hP1 hP).transfer_isDefEqB H.inBound_zero h1
        have h2' := (hTy.2.2.2.1 _ _ _ hP2 hP).transfer_isDefEqB H.inBound_zero h2
        obtain ⟨l', hwf', heq', hPT⟩ := (hTy.1 _ _ hP).hasType_l
        have hl'0 : l'.Equiv .zero := VLevel.equiv_symm heq'
        have hBs' : InBound ((VLevel.succ l').eval v) := by
          change InBound (l'.eval v + 1); rw [hl'0 v]; exact H.inBound_one
        have hP0 : HasTypeB InBound bud env U v Δ P (.sort .zero) :=
          .defeq hBs' (.sortDF hwf' trivial hl'0 hBs') hPT
        exact .proofIrrel hP0 h1' h2',
      fun _ _ _ _ ⟨P, hP, h12⟩ => ⟨P, hP, IsDefEqB.refl_r h12⟩⟩
  have hGt : IsGTypeAt H bud env U v .zero (gPropInd H bud env U v payload syn) := by
    refine ⟨trivial, true, H.pair (H.natVal 3) payload, syn, H.singleton H.empty,
      H.rawLam (H.singleton H.empty) (fun _ => encKSet H Q),
      H.rawLam (H.powerset (encBaseW H)) (fun _ => H.empty), H.empty,
      rfl, htag1, hsyn, hTy, H.mem_singleton.mpr rfl, ?_, ?_, ?_, ?_⟩
    · intro _; refine ⟨rfl, htag0, rfl, ?_, rfl, rfl⟩
      exact H.rawLam_congr fun _ _ =>
        (H.rawApp_rawLam (f := fun _ => encKSet H Q) (H.mem_singleton.mpr rfl)).symm
    · intro hf; cases hf
    · intro x hx; rw [H.rawApp_rawLam hx]
      refine ⟨encKSet_mem_powerset H Q, ?_⟩
      have hEq : decKSet H (encKSet H Q) = Q := by
        funext Δ e; exact propext (decKSet_encKSet H Q Δ e)
      rw [hEq]; exact hQ
    · intro φ hφ; rw [H.rawApp_rawLam hφ]
      refine ⟨H.mem_singleton.mpr rfl, fun hTm Δ e he => ?_⟩
      rw [H.rawApp_rawLam (H.mem_singleton.mpr rfl), decKSet_encKSet]
      exact hTm.1 Δ e he
  exact ⟨hGt, (mem_gSortCar_zero_iff H bud env U v rfl).mpr hGt⟩

theorem gEffCar_gPropInd (hcl : env.Closed) {payload syn : H.Val}
    (hpay : H.mem payload (H.powerset (encBaseW H)))
    (hsyn : H.mem syn (H.powerset (encBaseW H)))
    (hTy : IsTySyn InBound bud env U v .zero (decKSet H syn)) :
    gEffCar H bud env U v (gPropInd H bud env U v payload syn) = H.singleton H.empty := by
  have hG : IsGType H bud env U v (gPropInd H bud env U v payload syn) :=
    Or.inl ⟨.zero, H.inBound_zero, (isGTypeAt_gPropInd H bud env U v hcl hpay hsyn hTy).1⟩
  rw [gEffCar_of_isGType H bud env U v hG]; exact gCar_gType H ..

theorem gEffRel_gPropInd_iff (hcl : env.Closed) {payload syn : H.Val}
    (hpay : H.mem payload (H.powerset (encBaseW H)))
    (hsyn : H.mem syn (H.powerset (encBaseW H)))
    (hTy : IsTySyn InBound bud env U v .zero (decKSet H syn)) {Δ e} :
    gEffRel H bud env U v (gPropInd H bud env U v payload syn) H.empty Δ e ↔
      ∃ P, decKSet H syn Δ P ∧ HasTypeB InBound bud env U v Δ e P := by
  have hG : IsGType H bud env U v (gPropInd H bud env U v payload syn) :=
    Or.inl ⟨.zero, H.inBound_zero, (isGTypeAt_gPropInd H bud env U v hcl hpay hsyn hTy).1⟩
  rw [gEffRel_of_isGType H bud env U v hG]
  unfold gPropInd
  rw [gRelMap_gType, H.rawApp_rawLam (H.mem_singleton.mpr rfl), decKSet_encKSet]

theorem gSyn_weaken_ctxConv {A : H.Val} {l : VLevel}
    (hA : H.mem A (gSortCar H bud env U v l)) {Δ pre Δ' : List VExpr} {E : VExpr}
    (hcc : CtxConvB InBound bud env U v (pre ++ Δ) Δ')
    (hE : decKSet H (gSyn H A) Δ E) :
    decKSet H (gSyn H A) Δ' (E.liftN pre.length 0) := by
  obtain ⟨_, _, _, synA, _, _, _, _, hAeq, _, _, hTyA, _⟩ :=
    mem_gSortCar_isGTypeAt H bud env U v hA
  rw [hAeq, gSyn_gType] at hE ⊢
  exact hTyA.2.2.1 _ _ _ hcc (hTyA.2.1 Δ pre E hE)

theorem gEffRel_eq_isDefEqB {A x : H.Val} {l : VLevel} {Δ : List VExpr} {e1 e2 E : VExpr}
    (hBl : InBound (l.eval v))
    (hA : H.mem A (gSortCar H bud env U v l)) (hx : H.mem x (gEffCar H bud env U v A))
    (h1 : gEffRel H bud env U v A x Δ e1) (h2 : gEffRel H bud env U v A x Δ e2)
    (hE : decKSet H (gSyn H A) Δ E) :
    IsDefEqB InBound bud env U v Δ e1 e2 E := by
  obtain ⟨_, _, _, synA, carA, relA, _, _, hAeq, _, _, _, _, _, _, hrelA, _⟩ :=
    mem_gSortCar_isGTypeAt H bud env U v hA
  have hIsA := isGType_of_mem_gSortCar H bud env U v hBl hA
  have hcarA : gEffCar H bud env U v A = carA := by
    rw [gEffCar_of_isGType H bud env U v hIsA, hAeq, gCar_gType]
  rw [gEffRel_of_isGType H bud env U v hIsA, hAeq, gRelMap_gType] at h1 h2
  rw [hAeq, gSyn_gType] at hE
  exact (hrelA x (hcarA ▸ hx)).2.2.2.2.1 Δ e1 e2 h1 h2 E hE

theorem gSyn_eq_tyEqGen {A : H.Val} {l : VLevel} {Δ : List VExpr} {E1 E2 : VExpr}
    (hA : H.mem A (gSortCar H bud env U v l))
    (h1 : decKSet H (gSyn H A) Δ E1) (h2 : decKSet H (gSyn H A) Δ E2) :
    TyEqGen InBound bud env U v l Δ E1 E2 := by
  obtain ⟨_, _, _, synA, _, _, _, _, hAeq, _, _, hTyA, _⟩ :=
    mem_gSortCar_isGTypeAt H bud env U v hA
  rw [hAeq, gSyn_gType] at h1 h2
  exact hTyA.2.2.2.1 Δ E1 E2 h1 h2

theorem gSyn_closed_tyEqGen {A : H.Val} {l : VLevel} {Δ : List VExpr} {E1 E2 : VExpr}
    (hA : H.mem A (gSortCar H bud env U v l))
    (h1 : decKSet H (gSyn H A) Δ E1) (h12 : TyEqGen InBound bud env U v l Δ E1 E2) :
    decKSet H (gSyn H A) Δ E2 := by
  obtain ⟨_, _, _, synA, _, _, _, _, hAeq, _, _, hTyA, _⟩ :=
    mem_gSortCar_isGTypeAt H bud env U v hA
  rw [hAeq, gSyn_gType] at h1 ⊢
  exact hTyA.2.2.2.2 Δ E1 E2 h1 h12

/-- Generic fresh-variable witness for any `A ∈ gSortCar u` and `E ∈ decKSet (gSyn A) Δ`. -/
theorem gGenVar_of_gSortCar (hcl : env.Closed) {u : VLevel} {A : H.Val} {Δ : List VExpr}
    {E : VExpr} (hBu : InBound (u.eval v))
    (hA : H.mem A (gSortCar H bud env U v u)) (hE : decKSet H (gSyn H A) Δ E) :
    ∃ x0, H.mem x0 (gEffCar H bud env U v A) ∧ gEffRel H bud env U v A x0 (E :: Δ) (.bvar 0) := by
  obtain ⟨_, _, _, synA, carA, relA, reflA, _, hAeq, _, _, hTyA, _, _, _, _, hreflA⟩ :=
    mem_gSortCar_isGTypeAt H bud env U v hA
  have hIsA := isGType_of_mem_gSortCar H bud env U v hBu hA
  have hcarA : gEffCar H bud env U v A = carA := by
    rw [gEffCar_of_isGType H bud env U v hIsA, hAeq, gCar_gType]
  rw [hAeq, gSyn_gType] at hE
  let φ0 := encKSet H (bvar0TmSyn InBound bud env U v Δ (decKSet H synA))
  have hφ0P := encKSet_mem_powerset H (bvar0TmSyn InBound bud env U v Δ (decKSet H synA))
  have hTm0 : IsTmSyn InBound bud env U v (decKSet H synA) (decKSet H φ0) := by
    have hEq : decKSet H φ0 = bvar0TmSyn InBound bud env U v Δ (decKSet H synA) := by
      funext Δ' e'; exact propext (decKSet_encKSet H _ Δ' e')
    rw [hEq]; exact isTmSyn_bvar0 InBound bud env U v hcl hBu hTyA
  refine ⟨H.rawApp reflA φ0, hcarA ▸ (hreflA φ0 hφ0P).1, ?_⟩
  rw [gEffRel_of_isGType H bud env U v hIsA, hAeq, gRelMap_gType]
  exact (hreflA φ0 hφ0P).2 hTm0 (E :: Δ) (.bvar 0)
    ((decKSet_encKSet H _ _ _).mpr (bvar0TmSyn_self InBound bud env U v hE))

/-- One-step Π-spine builder: derives `gSortCar (.imax u w)`, `GTypeSem`, and `gSpineSyn` for
`.forallE A B` directly from its domain and codomain without manual `TyEqGen` boilerplate! -/
theorem gPi_step_spec {M : VName → List VLevel → H.Val} (hcl : env.Closed)
    (hvPos : ∀ i < U, 1 ≤ v i) {u w : VLevel} {ρ : List H.Val} {A B : VExpr}
    (hwu : u.WF U) (hww : w.WF U) (hBu : InBound (u.eval v)) (hBw : InBound (w.eval v))
    (hA : H.mem (gEval H bud env U v M ρ A) (gSortCar H bud env U v u))
    (hB : ∀ x, H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A)) →
      H.mem (gEval H bud env U v M (x :: ρ) B) (gSortCar H bud env U v w))
    (hGTB : ∀ x, H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A)) →
      GTypeSem H bud env U v M (x :: ρ) B) :
    H.mem (gEval H bud env U v M ρ (.forallE A B)) (gSortCar H bud env U v (.imax u w)) ∧
    GTypeSem H bud env U v M ρ (.forallE A B) ∧
    (∀ (Δ σ : List VExpr), B.ClosedN (1 + σ.length) →
      decKSet H (gSyn H (gEval H bud env U v M ρ A)) Δ (vExprInstSub σ 0 A) →
      (∀ (pre Δ' : List VExpr) (x : H.Val) (ea : VExpr),
        CtxConvB InBound bud env U v (pre ++ Δ) Δ' →
        H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A)) →
        gEffRel H bud env U v (gEval H bud env U v M ρ A) x Δ' ea →
        gSpineSyn H bud env U v M (x :: ρ) B Δ' (ea :: σ.map (·.liftN pre.length 0))) →
      gSpineSyn H bud env U v M ρ (.forallE A B) Δ σ) := by
  have hPi := gPi_mem_gSortCar_imax H bud env U v hcl hvPos hwu hww hBu hBw hA hB
  refine ⟨hPi.2, ⟨u, hwu, hBu, hA, hGTB⟩, fun Δ σ hclB hSynA hSynB => ?_⟩
  refine ⟨fun _ => ?_, hSynA, hSynB⟩
  simp only [gEval, vExprInstSub]
  rw [gSyn_gPi]; unfold gPiSyn; rw [decKSet_encKSet]
  let S := gEval H bud env U v M ρ A
  let F := fun x => gEval H bud env U v M (x :: ρ) B
  let A' := vExprInstSub σ 0 A
  let B' := vExprInstSub σ 1 B
  have hBody : decKSet H (gPiBodySyn H bud env U v S F) Δ B' := by
    unfold gPiBodySyn; rw [decKSet_encKSet]
    intro pre Δ' x ea hcc hx hea
    have hSp := hSynB pre Δ' x ea hcc hx hea
    have hIsF := isGType_of_mem_gSortCar H bud env U v hBw (hB x hx)
    have hDec := gSpineSyn_of_isGType H bud env U v M hIsF hSp
    have hSub : (B'.liftN pre.length 1).inst ea 0 =
        vExprInstSub (ea :: σ.map (·.liftN pre.length 0)) 0 B := by
      have hL : B'.liftN pre.length 1 = vExprInstSub (σ.map (·.liftN pre.length 0)) 1 B :=
        (instSub_liftN_map (σ := σ) (n := pre.length) (k := 1) hclB).symm
      rw [hL]
      exact (instSub_cons (σ := σ.map (·.liftN pre.length 0)) (a := ea) (k := 0)
        (by simpa [List.length_map, Nat.zero_add, Nat.add_comm] using hclB)).symm
    rwa [hSub]
  have hLvl : decLvlSet H (gPiLvl H bud env U v S F) (.imax u w) := by
    unfold gPiLvl; rw [decLvlSet_encLvlSet]
    refine ⟨u, w, ?_, fun x hx => ?_, VLevel.equiv_refl _⟩
    · obtain ⟨_, _, _, _, _, _, _, _, hEq, _⟩ := mem_gSortCar_isGTypeAt H bud env U v hA
      dsimp only [S]; rw [hEq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
    · obtain ⟨_, _, _, _, _, _, _, _, hEq, _⟩ := mem_gSortCar_isGTypeAt H bud env U v (hB x hx)
      dsimp only [F]; rw [hEq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
  obtain ⟨x0, hx0, hbv0⟩ := gGenVar_of_gSortCar H bud env U v hcl hBu hA hSynA
  have hB0 : decKSet H (gSyn H (F x0)) (A' :: Δ) ((B'.liftN [A'].length 1).inst (.bvar 0) 0) :=
    ((decKSet_encKSet H _ Δ B').mp hBody) [A'] (A' :: Δ) x0 (.bvar 0) (.refl _) hx0 hbv0
  simp only [List.length_singleton, vExpr_liftN_1_1_inst_bvar0] at hB0
  have hTyA := gSyn_eq_tyEqGen H bud env U v hA hSynA hSynA
  have hTyB := gSyn_eq_tyEqGen H bud env U v (hB x0 hx0) hB0 hB0
  exact ⟨A', B', .imax u w, hSynA, hBody, hLvl, TyEqGen.forallE_congr hcl hBu hBw hTyA hTyB⟩

/-- Factors the 10-conjunct `GEnvModel.defeq_ok` obligation whenever `df.lhs`/`df.rhs` are NOT
`.forallE` and `df.type` evaluates to a `gPi`. -/
theorem gDefEq_all10_of_pi_core {M : VName → List VLevel → H.Val}
    {df : VDefEq} {ls : List VLevel} {u : VLevel} {S : H.Val} {F : H.Val → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hd : env.defeqs df) (hlen : ls.length = df.uvars) (hwf : ∀ l ∈ ls, l.WF U)
    (hok : bud.okDefEq df (ls.map (VLevel.eval v)))
    (hwu : u.WF U) (hBu : InBound (u.eval v))
    (hTyPi : gEval H bud env U v M [] (df.type.instL ls) = gPi H bud env U v S F)
    (hTyMem : H.mem (gEval H bud env U v M [] (df.type.instL ls)) (gSortCar H bud env U v u))
    (hTyGT : GTypeSem H bud env U v M [] (df.type.instL ls))
    (hTySp : ∀ Δ, gSpineSyn H bud env U v M [] (df.type.instL ls) Δ [])
    (hEq : gEval H bud env U v M [] (df.lhs.instL ls) =
      gEval H bud env U v M [] (df.rhs.instL ls))
    (hMem : H.mem (gEval H bud env U v M [] (df.rhs.instL ls))
      (gEffCar H bud env U v (gEval H bud env U v M [] (df.type.instL ls))))
    (hRelR : ∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] (df.type.instL ls))
      (gEval H bud env U v M [] (df.rhs.instL ls)) Δ (df.rhs.instL ls))
    (hNoL : ∀ A B, df.lhs.instL ls ≠ .forallE A B)
    (hNoR : ∀ A B, df.rhs.instL ls ≠ .forallE A B) :
    gEval H bud env U v M [] (df.lhs.instL ls) = gEval H bud env U v M [] (df.rhs.instL ls) ∧
    (∃ u', u'.WF U ∧ InBound (u'.eval v) ∧
      H.mem (gEval H bud env U v M [] (df.type.instL ls)) (gSortCar H bud env U v u')) ∧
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
      (gEval H bud env U v M [] (df.rhs.instL ls)) Δ (df.rhs.instL ls)) := by
  have _ := hcl; have _ := hvPos
  refine ⟨hEq, ⟨u, hwu, hBu, hTyMem⟩, hTyGT, hEq.symm ▸ hMem, ?_,
    fun A B h => absurd h (hNoL A B), fun A B h => absurd h (hNoR A B), hTySp, ?_, hRelR⟩
  · intro l _ _ hInSort
    exfalso
    have hGt := mem_gSortCar_isGTypeAt H bud env U v hInSort
    have hMemPi : H.mem (gEval H bud env U v M [] (df.lhs.instL ls))
        (gEffCar H bud env U v (gPi H bud env U v S F)) := by
      rw [← hTyPi, hEq]; exact hMem
    have hIsPi : IsGType H bud env U v (gPi H bud env U v S F) :=
      isGType_of_mem_gSortCar H bud env U v hBu (hTyPi ▸ hTyMem)
    rw [gEffCar_of_isGType H bud env U v hIsPi] at hMemPi
    unfold gPi at hMemPi; dsimp only at hMemPi
    by_cases hp : ∀ x, H.mem x (gEffCar H bud env U v S) → gEffIsProp H bud env U v (F x)
    · rw [ite_eq_left hp, gCar_gType, H.mem_singleton] at hMemPi
      exact hGt.ne_empty H bud env U v hMemPi
    · rw [ite_eq_right hp, gCar_gType] at hMemPi
      obtain ⟨_, isP, tag, syn, car, rel, reflFn, pt, hEqT, _⟩ := hGt
      rw [hEqT] at hMemPi
      have hm : H.mem (H.singleton H.empty) (gType H isP tag (encLvlSet H fun l' => l.Equiv l')
          syn car rel reflFn pt) := H.mem_insert.mpr (Or.inl rfl)
      obtain ⟨a, _, _, _, hPair⟩ := (H.mem_rawPi.mp hMemPi).1 _ hm
      have ha : H.mem (H.singleton a) (H.singleton H.empty) := by
        rw [hPair]; exact H.mem_insert.mpr (Or.inl rfl)
      have hs : H.singleton a = H.empty := H.mem_singleton.mp ha
      exact H.not_mem_empty a (hs ▸ H.mem_singleton.mpr rfl)
  · intro Δ
    have hIsTy := isGType_of_mem_gSortCar H bud env U v hBu hTyMem
    have hTySyn : decKSet H (gSyn H (gEval H bud env U v M [] (df.type.instL ls))) Δ
        (df.type.instL ls) := by
      have h1 := gSpineSyn_of_isGType H bud env U v M hIsTy (hTySp Δ)
      simpa only [instSub_closed (VExpr.closedN_instL (hcl.2 df hd).2.2.2)] using h1
    have hDF : IsDefEqB InBound bud env U v Δ (df.rhs.instL ls) (df.lhs.instL ls)
        (df.type.instL ls) := .symm (.extra hd hlen hwf hok)
    rw [hEq]
    exact gBool_rel_closed_isDefEqB_aux H bud env U v hBu hTyMem hMem (hRelR Δ) hTySyn hDF

/-- Direct constant-typing recovery from `IsDefEqB` using `DefEqsSynInvB`. -/
theorem hasTypeB_const_exact {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (_hM : GEnvModel H bud env U v M) (hSyn : DefEqsSynInvB InBound bud env)
    {Γ : List VExpr} {I : VName} {ci : VConstant} {ls : List VLevel}
    (hc : env.constants I = some ci) :
    ∀ {e1 e2 T : VExpr}, IsDefEqB InBound bud env U v Γ e1 e2 T →
      (e1 = .const I ls → HasTypeB InBound bud env U v Γ (.const I ls) (ci.type.instL ls) ∧
        ls.length = ci.uvars ∧ ∀ l ∈ ls, l.WF U) ∧
      (e2 = .const I ls → HasTypeB InBound bud env U v Γ (.const I ls) (ci.type.instL ls) ∧
        ls.length = ci.uvars ∧ ∀ l ∈ ls, l.WF U) := by
  have _ := hcl; have _ := hvPos
  intro e1 e2 T h; induction h with
  | bvar _ => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | sortDF _ _ _ _ => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | @constDF Γ0 c ci0 ls1 ls2 hc' hl1 hl2 hw1 hw2 hleq hok =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · injection h with h1 h2; subst h1; subst h2
      rw [hc] at hc'; injection hc' with hci; subst hci
      exact ⟨.constDF hc hl1 hl1 hw1 hw1 (VLevel.listEquiv_refl _) hok, hl1, hw1⟩
    · injection h with h1 h2; subst h1; subst h2
      rw [hc] at hc'; injection hc' with hci; subst hci
      obtain ⟨u, hBu, hTyEq⟩ := hSyn.const_ty_equiv hc hl1 hl2 hw1 hw2 hleq hok
      have hTyEqΓ : IsDefEqB InBound bud env U v Γ0 (ci.type.instL ls1) (ci.type.instL ls2)
          (.sort u) := by
        simpa [VExpr.liftN, VExpr.liftN_closed (VExpr.closedN_instL (hcl.1 c ci hc).2)] using
          IsDefEqB.weakenN (Δ := Γ0) hcl hTyEq
      have h12 : IsDefEqB InBound bud env U v Γ0 (.const c ls1) (.const c ls2)
          (ci.type.instL ls1) := .constDF hc hl1 hl2 hw1 hw2 hleq hok
      exact ⟨IsDefEqB.refl_r (.defeq hBu hTyEqΓ h12), hl2, hw2⟩
  | appDF _ _ _ _ => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | lamDF _ _ _ _ _ => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | forallEDF _ _ _ _ _ _ => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | defeq _ _ _ _ ih => exact ih
  | @beta Γ0 A b a B u _ _ _ ha _ ihb iha =>
    refine ⟨(fun h => nomatch h), fun h => ?_⟩
    cases b with
    | bvar j =>
      cases j with
      | zero => simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte,
          VExpr.liftN_zero] at h; exact iha.1 h
      | succ k => simp [VExpr.inst] at h
    | const c' ls' =>
      simp only [VExpr.inst] at h
      obtain ⟨hT, hlen, hwf⟩ := ihb.1 h
      have hT' := IsDefEqB.subst0 hcl ha hT
      have hclCi : (ci.type.instL ls).ClosedN 0 := VExpr.closedN_instL (hcl.1 I ci hc).2
      simpa [HasTypeB, VExpr.inst, VExpr.inst_closed hclCi] using And.intro hT' (And.intro hlen hwf)
    | _ => simp [VExpr.inst] at h
  | eta _ _ _ ih _ => exact ⟨(fun h => nomatch h), ih.1⟩
  | proofIrrel _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
  | @extra Γ0 df ls0 hdf hlen hwfL hok =>
    have hCT := hSyn.const_ty df (ls0.map (VLevel.eval v)) hdf (by simp [hlen]) hok
    have hLvlInstWf : ∀ {l0 : VLevel}, l0.WF df.uvars → (l0.inst ls0).WF U := by
      intro l0; induction l0 with
      | zero => intro _; trivial
      | succ l ih => intro hw; exact ih hw
      | max a b iha ihb => intro hw; exact ⟨iha hw.1, ihb hw.2⟩
      | imax a b iha ihb => intro hw; exact ⟨iha hw.1, ihb hw.2⟩
      | param i =>
        intro hi
        have hi' : i < ls0.length := by rw [hlen]; exact hi
        simp only [VLevel.inst, List.getD, List.getElem?_eq_getElem hi', Option.getD_some]
        exact hwfL _ (List.getElem_mem hi')
    have hSide : ∀ {e0 : VExpr}, e0.instL ls0 = .const I ls →
        (∀ c ls', e0 = .const c ls' → ∃ ci', env.constants c = some ci' ∧ ls'.length = ci'.uvars ∧
          (∀ l ∈ ls', l.WF df.uvars) ∧ df.type = ci'.type.instL ls') →
        HasTypeB InBound bud env U v Γ0 (.const I ls) (df.type.instL ls0) →
        HasTypeB InBound bud env U v Γ0 (.const I ls) (ci.type.instL ls) ∧
          ls.length = ci.uvars ∧ ∀ l ∈ ls, l.WF U := by
      intro e0 hEq hC hTy
      cases e0 with
      | const c ls' =>
        simp only [VExpr.instL] at hEq
        injection hEq with hcEq hlsEq; subst hcEq; subst hlsEq
        obtain ⟨ci', hci', hlen', hwf', hdfTy⟩ := hC c ls' rfl
        rw [hc] at hci'; injection hci' with hciEq; subst hciEq
        have hTyEq : df.type.instL ls0 = ci.type.instL (ls'.map (VLevel.inst ls0)) := by
          rw [hdfTy, VExpr.instL_instL]
        rw [hTyEq] at hTy
        refine ⟨hTy, by simp [hlen'], fun l hl => ?_⟩
        obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
        exact hLvlInstWf (hwf' l0 hl0)
      | _ => cases hEq
    have hEx : IsDefEqB InBound bud env U v Γ0 (df.lhs.instL ls0) (df.rhs.instL ls0)
        (df.type.instL ls0) := .extra hdf hlen hwfL hok
    exact ⟨fun h => hSide h hCT.1 (h ▸ IsDefEqB.refl_l hEx),
      fun h => hSide h hCT.2 (h ▸ IsDefEqB.refl_r hEx)⟩

/-- General arity pinning for `hPiInd`/`hSortInd`/`hIndInj`: any well-typed type-level application
`VExpr.apps (.const I ls) args` of a constant whose type is `VExpr.foralls doms (.sort w)` MUST be
fully saturated (`args.length = doms.length`) and universe-matched (`ls.length = uv`)! -/
theorem apps_const_args_len_eq_of_hasTypeCastB {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hM : GEnvModel H bud env U v M) (hSyn : DefEqsSynInvB InBound bud env)
    {Γ : List VExpr} {e : VExpr} {I : VName} {uv : Nat} {doms : List VExpr} {w : VLevel}
    {ls : List VLevel} {args : List VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (hc : env.constants I = some ⟨uv, VExpr.foralls doms (.sort w)⟩)
    (hT : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e
      (VExpr.apps (.const I ls) args)) :
    args.length = doms.length ∧ ls.length = uv ∧
    (∀ l ∈ ls, l.WF U) ∧
    ∃ u, HasTypeB InBound bud env U v Γ (VExpr.apps (.const I ls) args) (.sort u) := by
  have hwfB := ctxWfCastB_to_ctxWfB H bud env U v hcl hvPos hM hSyn hwf
  obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwfB
  obtain ⟨_, _, hS⟩ :=
    (isDefEqCastB_to_isDefEqTopB H bud env U v hcl hvPos hM hSyn hwf hT).hasTypeB_l
  have hAppShape : ∀ (hd : VExpr) (xs : List VExpr) (y : VExpr),
      ∃ f x, VExpr.apps hd (y :: xs) = .app f x := by
    intro hd xs; induction xs generalizing hd with
    | nil => intro y; exact ⟨hd, y, rfl⟩
    | cons z zs ih => intro y; exact ih (.app hd y) z
  have hNotSort : ∀ u', VExpr.apps (.const I ls) args ≠ .sort u' := fun u' hEq => by
    cases args with
    | nil => cases hEq
    | cons a as => obtain ⟨_, _, hE⟩ := hAppShape _ as a; rw [hE] at hEq; cases hEq
  have hNotForall : ∀ A B, VExpr.apps (.const I ls) args ≠ .forallE A B := fun A B hEq => by
    cases args with
    | nil => cases hEq
    | cons a as => obtain ⟨_, _, hE⟩ := hAppShape _ as a; rw [hE] at hEq; cases hEq
  have hAppTy : ∃ u, HasTypeB InBound bud env U v Γ (VExpr.apps (.const I ls) args) (.sort u) := by
    generalize hX : VExpr.apps (.const I ls) args = X at hS hNotSort hNotForall
    cases hS with
    | ofTy _ ht => obtain ⟨u, _, _, h1⟩ := ht.symm.hasType_l; exact ⟨u, h1⟩
    | sort _ _ _ _ => exact absurd rfl (hNotSort _)
    | forallE _ _ _ => exact absurd rfl (hNotForall _ _)
  obtain ⟨u, hTyApp⟩ := hAppTy
  have hHead : ∀ (xs : List VExpr) (hd : VExpr) (T : VExpr),
      HasTypeB InBound bud env U v Γ (VExpr.apps hd xs) T →
      ∃ T0, HasTypeB InBound bud env U v Γ hd T0 := by
    intro xs; induction xs with
    | nil => intro hd T h; exact ⟨T, h⟩
    | cons a as ih =>
      intro hd T h
      obtain ⟨T1, h1⟩ := ih (.app hd a) T h
      obtain ⟨A, B, hf, _, _⟩ :=
        (isDefEqB_sem_type_inv H bud env U v hcl hvPos hM hSyn h1 hS0.to_envRel).1.2.2.2.1 _ _ rfl
      exact ⟨.forallE A B, hf⟩
  obtain ⟨Thd, hHd⟩ := hHead args (.const I ls) (.sort u) hTyApp
  obtain ⟨hHdExact, hlsLen, hlsWf⟩ :=
    (hasTypeB_const_exact H bud env U v hcl hvPos hM hSyn hc hHd).1 rfl
  have hForallsInstL : ∀ (ds : List VExpr) (body : VExpr),
      (VExpr.foralls ds body).instL ls = VExpr.foralls (ds.map (·.instL ls)) (body.instL ls) := by
    intro ds body; induction ds with
    | nil => rfl
    | cons d ds ih =>
      unfold VExpr.foralls at ih ⊢
      simp only [List.foldr_cons, List.map_cons, VExpr.instL, ih]
  rw [hForallsInstL] at hHdExact
  have hForallsInst : ∀ (ds : List VExpr) (body a : VExpr) (k : Nat),
      (VExpr.foralls ds body).inst a k =
        VExpr.foralls (ds.mapIdx fun i d => d.inst a (k + i)) (body.inst a (k + ds.length)) := by
    intro ds; induction ds with
    | nil => intro body a k; simp [VExpr.foralls]
    | cons d ds ih =>
      intro body a k
      unfold VExpr.foralls at ih ⊢
      simp only [List.foldr_cons, VExpr.inst, List.mapIdx_cons, Nat.add_zero, List.length_cons]
      congr 1
      have h1 := ih body a (k + 1)
      have h2 : (List.mapIdx (fun i d' => d'.inst a (k + 1 + i)) ds) =
          (List.mapIdx (fun i d' => d'.inst a (k + (i + 1))) ds) := by
        refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
        simp only [List.getElem_mapIdx]; congr 1; omega
      have h3 : k + 1 + ds.length = k + (ds.length + 1) := by omega
      rw [h1, h2, h3]
  have hPeel : ∀ (xs ds : List VExpr) (hd : VExpr) (w0 : VLevel),
      HasTypeB InBound bud env U v Γ hd (VExpr.foralls ds (.sort w0)) →
      HasTypeB InBound bud env U v Γ (VExpr.apps hd xs) (.sort u) →
      xs.length = ds.length := by
    intro xs; induction xs with
    | nil =>
      intro ds hd w0 h1 h2
      cases ds with
      | nil => rfl
      | cons d ds' =>
        exfalso
        simp only [VExpr.foralls] at h1
        simp only [VExpr.apps, List.foldl_nil] at h2
        have hUniq := isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM hSyn hwfB h1 h2
        have hEv := hUniq.gEval_eq H bud env U v hcl hvPos hM hS0.to_envRel
        exact gPi_ne_gSort H bud env U v _ _ _ hEv
    | cons a as ih =>
      intro ds hd w0 h1 h2
      obtain ⟨T1, hApp1⟩ := hHead as (.app hd a) (.sort u) h2
      obtain ⟨A, B, hf, ha, _⟩ :=
        (isDefEqB_sem_type_inv H bud env U v hcl hvPos hM hSyn hApp1 hS0.to_envRel).1.2.2.2.1
          _ _ rfl
      cases ds with
      | nil =>
        exfalso
        simp only [VExpr.foralls] at h1
        have hUniq := isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM hSyn hwfB hf h1
        have hEv := hUniq.gEval_eq H bud env U v hcl hvPos hM hS0.to_envRel
        exact gPi_ne_gSort H bud env U v _ _ _ hEv
      | cons d ds' =>
        simp only [VExpr.foralls] at h1
        have hUniq := isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM hSyn hwfB hf h1
        have ha' : HasTypeB InBound bud env U v Γ a d := by
          cases hUniq with
          | ofTy _ hPiEq =>
            obtain ⟨_, _, _, _, hBuA, _, hAEq, _⟩ :=
              isDefEqB_pi_inj_wf H bud env U v hcl hvPos hM hSyn.pi_inv hwfB hPiEq
            exact hAEq.transfer_isDefEqB hBuA ha
          | forallE hBuA hAEq _ => exact hAEq.transfer_isDefEqB hBuA ha
        have hStep : HasTypeB InBound bud env U v Γ (.app hd a)
            ((VExpr.foralls ds' (.sort w0)).inst a 0) := IsDefEqB.appDF h1 ha'
        rw [hForallsInst] at hStep
        simp only [VExpr.inst] at hStep
        have hRec := ih _ (.app hd a) w0 hStep h2
        simp only [List.length_cons, List.length_mapIdx] at hRec ⊢
        omega
  have hLen := hPeel args (doms.map (·.instL ls)) (.const I ls) (w.inst ls) hHdExact hTyApp
  rw [List.length_map] at hLen
  exact ⟨hLen, hlsLen, hlsWf, u, hTyApp⟩

/-- Generic semantic-equality extraction from two `HasTypeCastB` derivations of the same term! -/
theorem gEval_eq_of_hasTypeCastB_pair {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hM : GEnvModel H bud env U v M) (hSyn : DefEqsSynInvB InBound bud env)
    {Γ : List VExpr} {e T1 T2 : VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (h1 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e T1)
    (h2 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e T2) :
    ∃ ρ0, GSubRel H bud env U v M Γ Γ (idSub Γ.length) ρ0 ∧
      gEval H bud env U v M ρ0 T1 = gEval H bud env U v M ρ0 T2 := by
  have hwfB := ctxWfCastB_to_ctxWfB H bud env U v hcl hvPos hM hSyn hwf
  obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwfB
  obtain ⟨A1, ha1, hS1⟩ :=
    (isDefEqCastB_to_isDefEqTopB H bud env U v hcl hvPos hM hSyn hwf h1).hasTypeB_l
  obtain ⟨A2, ha2, hS2⟩ :=
    (isDefEqCastB_to_isDefEqTopB H bud env U v hcl hvPos hM hSyn hwf h2).hasTypeB_l
  have h12 := isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM hSyn hwfB ha1 ha2
  have hT := (hS1.symm InBound bud env U v hcl).trans_wf H bud env U v hcl hvPos hM hSyn hwfB
    (h12.trans_wf H bud env U v hcl hvPos hM hSyn hwfB hS2)
  exact ⟨ρ0, hS0, hT.gEval_eq H bud env U v hcl hvPos hM hS0.to_envRel⟩

/-- Generic `hPiInd` discharge from semantic tag separation `gEval M ρ0 T ≠ gPi ...`. -/
theorem pi_ind_disj_of_eval_ne_gPi {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hM : GEnvModel H bud env U v M) (hSyn : DefEqsSynInvB InBound bud env)
    {Γ : List VExpr} {e A B T : VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (hPi : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e (.forallE A B))
    (hT : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e T)
    (hne : ∀ ρ0, GSubRel H bud env U v M Γ Γ (idSub Γ.length) ρ0 →
      gEval H bud env U v M ρ0 T ≠
        gPi H bud env U v (gEval H bud env U v M ρ0 A)
          (fun x => gEval H bud env U v M (x :: ρ0) B)) : False := by
  obtain ⟨ρ0, hS0, hEv⟩ := gEval_eq_of_hasTypeCastB_pair H bud env U v hcl hvPos hM hSyn hwf hT hPi
  exact hne ρ0 hS0 hEv

/-- Generic `hSortInd` discharge from semantic tag separation `gEval M ρ0 T ≠ gSort ...`. -/
theorem sort_ind_disj_of_eval_ne_gSort {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hM : GEnvModel H bud env U v M) (hSyn : DefEqsSynInvB InBound bud env)
    {Γ : List VExpr} {u' : VLevel} {T : VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (hT : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (.sort u') T)
    (hne : ∀ ρ0, GSubRel H bud env U v M Γ Γ (idSub Γ.length) ρ0 →
      gEval H bud env U v M ρ0 T ≠ gSort H bud env U v (.succ u')) : False := by
  have hwfB := ctxWfCastB_to_ctxWfB H bud env U v hcl hvPos hM hSyn hwf
  obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwfB
  obtain ⟨T1, h1, hS1⟩ :=
    (isDefEqCastB_to_isDefEqTopB H bud env U v hcl hvPos hM hSyn hwf hT).hasTypeB_l
  have hEv1 := (isDefEqB_sem_type_inv H bud env U v hcl hvPos hM hSyn h1 hS0.to_envRel).1.2.1 u' rfl
  have hEv2 := hS1.gEval_eq H bud env U v hcl hvPos hM hS0.to_envRel
  exact hne ρ0 hS0 (hEv2.symm.trans hEv1)

end PropIndCore

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 encNatSet
#assert_std3 encNatSet_mem_powerset
#assert_std3 mem_encNatSet_iff
#assert_std3 encNatSet_ext
#assert_std3 encNatSet_inj
#assert_std3 gPropInd
#assert_std3 gSyn_gPropInd
#assert_std3 gPropInd_ne_gPi
#assert_std3 gPropInd_ne_gSort
#assert_std3 gPropInd_inj_payload
#assert_std3 isGTypeAt_gPropInd
#assert_std3 gEffCar_gPropInd
#assert_std3 gEffRel_gPropInd_iff
#assert_std3 gSyn_weaken_ctxConv
#assert_std3 gEffRel_eq_isDefEqB
#assert_std3 gSyn_eq_tyEqGen
#assert_std3 gSyn_closed_tyEqGen
#assert_std3 gGenVar_of_gSortCar
#assert_std3 gPi_step_spec
#assert_std3 gDefEq_all10_of_pi_core
#assert_std3 hasTypeB_const_exact
#assert_std3 apps_const_args_len_eq_of_hasTypeCastB
#assert_std3 gEval_eq_of_hasTypeCastB_pair
#assert_std3 pi_ind_disj_of_eval_ne_gPi
#assert_std3 sort_ind_disj_of_eval_ne_gSort

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvBase
