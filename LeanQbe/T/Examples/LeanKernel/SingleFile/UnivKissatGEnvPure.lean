/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvTrEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBool
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Pure-Typing `GlueModel` Engine (`HasTypeBPure`), `gPropType`, & Glued `False`
(`SingleFile/UnivKissatGEnvPure`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) shared foundation for all Kissat
`GEnvModel` shards:

1. **`gEffRel` / `gEffRefl` / `gPropType` Universal Builders**:
   - `gPropType` (tag-3 Prop inductive builder in `gPropPool .zero`), reused identically across
     `False`, `Eq.{u} α a b`, and 4-index `NativeBinWp s b0 b1 w` with `gPropType_mem_gSortCar`,
     `gEffCar_gPropType`, `gEffRel_gPropType_iff`, `gPropType_ne_gSort`, `gPropType_ne_gPi`,
     and `gPropType_tag_inj`!
2. **Pure-Typing `GlueModel` Engine (`HasTypeBPure`, `hasTypeBPure_sound_sem`,
   `hasTypeBPure_sound_rel`):**
   - 7-constructor pure typing judgment (`bvar, sort, const, app, lam, forallE, castEq`) assuming
     ONLY `GConstOkAt` on `Pconst` (ZERO `defeq_ok` circularity!),
   - **`gDefEq_ok_of_pure`**: discharges ALL 10 conjuncts of `GDefEqOkAt` from `gEval lhs = gEval
     rhs` + `HasTypeBPure` derivations,
   - **`gConst_ty_ok_of_pure`** & **`gDefn_const_ok_of_pure`**: 1-shot `GConstOkAt` builders!
3. **Glued `False` & `False.rec.{l}` (`vFalseDecl`):**
   - `gFalseType`, `gFalseRecVal`, `gFalse_const_ok`, `gFalseRecVal_congr`, `gFalseRec_const_ok`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvPure

open scoped LeanQbe.T.BvHom
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBool (gEffRel_weaken_ctxConv_aux)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvTrEnv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissatGEnvPure leaked arch imports: {arch.toList}"

public section

/-! ## 1. Core `gEffRel` / `gEffRefl` / `gPropType` Universal Helpers -/

section HelpersSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) (env : Spec.VEnv)
variable (U : Nat) (v : Nat → Nat)

theorem gTag3_mem_gTagPool0 (P : List VExpr → VExpr → Prop) :
    H.mem (H.pair (H.natVal 3) (encKSet H P)) (gTagPool0 H) := by
  unfold gTagPool0
  rw [mem_gUnion_iff, mem_gUnion_iff]
  exact Or.inr (Or.inr (H.mem_image.mpr ⟨encKSet H P, encKSet_mem_powerset H P, rfl⟩))

theorem gEffRel_hasType_of_mem {l : VLevel} {A x : H.Val} {Δ : List VExpr} {e E : VExpr}
    (hBl : InBound (l.eval v))
    (hA : H.mem A (gSortCar H bud env U v l))
    (hx : H.mem x (gEffCar H bud env U v A))
    (hR : gEffRel H bud env U v A x Δ e)
    (hE : decKSet H (gSyn H A) Δ E) :
    HasTypeB InBound bud env U v Δ e E := by
  have hGt := mem_gSortCar_isGTypeAt H bud env U v hA
  obtain ⟨_, _, _, synA, carA, relA, _, _, hAeq, _, _, hTyA, _, _, _, hrelA, _⟩ := hGt
  have hIsA := isGType_of_mem_gSortCar H bud env U v hBl hA
  have hcarA : gEffCar H bud env U v A = carA := by
    rw [gEffCar_of_isGType H bud env U v hIsA, hAeq, gCar_gType]
  rw [gEffRel_of_isGType H bud env U v hIsA, hAeq, gRelMap_gType] at hR
  rw [hAeq, gSyn_gType] at hE
  exact isTmSyn_hasType_all InBound bud env U v hBl hTyA (hrelA x (hcarA ▸ hx)).2 hR hE

theorem gEffRel_defeq_of_mem {l : VLevel} {A x : H.Val} {Δ : List VExpr} {e1 e2 E : VExpr}
    (hBl : InBound (l.eval v))
    (hA : H.mem A (gSortCar H bud env U v l))
    (hx : H.mem x (gEffCar H bud env U v A))
    (h1 : gEffRel H bud env U v A x Δ e1)
    (h2 : gEffRel H bud env U v A x Δ e2)
    (hE : decKSet H (gSyn H A) Δ E) :
    IsDefEqB InBound bud env U v Δ e1 e2 E := by
  have hGt := mem_gSortCar_isGTypeAt H bud env U v hA
  obtain ⟨_, _, _, synA, carA, relA, _, _, hAeq, _, _, _, _, _, _, hrelA, _⟩ := hGt
  have hIsA := isGType_of_mem_gSortCar H bud env U v hBl hA
  have hcarA : gEffCar H bud env U v A = carA := by
    rw [gEffCar_of_isGType H bud env U v hIsA, hAeq, gCar_gType]
  rw [gEffRel_of_isGType H bud env U v hIsA, hAeq, gRelMap_gType] at h1 h2
  rw [hAeq, gSyn_gType] at hE
  exact (hrelA x (hcarA ▸ hx)).2.2.2.2.1 Δ e1 e2 h1 h2 E hE

theorem gEffRel_of_defeq_of_mem {l : VLevel} {A x : H.Val} {Δ : List VExpr} {e1 e2 E : VExpr}
    (hBl : InBound (l.eval v))
    (hA : H.mem A (gSortCar H bud env U v l))
    (hx : H.mem x (gEffCar H bud env U v A))
    (h1 : gEffRel H bud env U v A x Δ e1)
    (hE : decKSet H (gSyn H A) Δ E)
    (h12 : IsDefEqB InBound bud env U v Δ e1 e2 E) :
    gEffRel H bud env U v A x Δ e2 := by
  have hGt := mem_gSortCar_isGTypeAt H bud env U v hA
  obtain ⟨_, _, _, synA, carA, relA, _, _, hAeq, _, _, _, _, _, _, hrelA, _⟩ := hGt
  have hIsA := isGType_of_mem_gSortCar H bud env U v hBl hA
  have hcarA : gEffCar H bud env U v A = carA := by
    rw [gEffCar_of_isGType H bud env U v hIsA, hAeq, gCar_gType]
  rw [gEffRel_of_isGType H bud env U v hIsA, hAeq, gRelMap_gType] at h1 ⊢
  rw [hAeq, gSyn_gType] at hE
  exact (hrelA x (hcarA ▸ hx)).2.2.2.2.2 Δ e1 e2 h1 ⟨E, hE, h12⟩

theorem gEffRefl_rel_of_mem {l : VLevel} {A : H.Val} {P : List VExpr → VExpr → Prop}
    {Δ : List VExpr} {e : VExpr}
    (hBl : InBound (l.eval v))
    (hA : H.mem A (gSortCar H bud env U v l))
    (hTm : IsTmSyn InBound bud env U v (decKSet H (gSyn H A)) P)
    (hP : P Δ e) :
    gEffRel H bud env U v A (gEffRefl H bud env U v A (encKSet H P)) Δ e := by
  have hGt := mem_gSortCar_isGTypeAt H bud env U v hA
  obtain ⟨_, _, _, synA, carA, relA, reflA, _, hAeq, _, _, _, _, _, _, _, hreflA⟩ := hGt
  have hIsA := isGType_of_mem_gSortCar H bud env U v hBl hA
  rw [gEffRel_of_isGType H bud env U v hIsA, gEffRefl_of_isGType H bud env U v hIsA,
    hAeq, gRelMap_gType, gReflMap_gType]
  have hTm' : IsTmSyn InBound bud env U v (decKSet H synA) (decKSet H (encKSet H P)) := by
    have hEqSyn : gSyn H A = synA := by rw [hAeq, gSyn_gType]
    have hEqP : decKSet H (encKSet H P) = P := by
      funext Δ' e'; exact propext (decKSet_encKSet H P Δ' e')
    rw [hEqP, ← hEqSyn]; exact hTm
  exact (hreflA (encKSet H P) (encKSet_mem_powerset H P)).2 hTm' Δ e
    ((decKSet_encKSet H P Δ e).mpr hP)

theorem gSyn_tyEqGen_of_mem {l : VLevel} {A : H.Val} {Δ : List VExpr} {T1 T2 : VExpr}
    (hA : H.mem A (gSortCar H bud env U v l))
    (h1 : decKSet H (gSyn H A) Δ T1) (h2 : decKSet H (gSyn H A) Δ T2) :
    TyEqGen InBound bud env U v l Δ T1 T2 := by
  have hGt := mem_gSortCar_isGTypeAt H bud env U v hA
  obtain ⟨_, _, _, synA, _, _, _, _, hAeq, _, _, hTyA, _⟩ := hGt
  rw [hAeq, gSyn_gType] at h1 h2
  exact hTyA.2.2.2.1 Δ T1 T2 h1 h2

/-- Universal tag-3 Prop inductive type builder (reused across `False`, `Eq`, `NativeBinWp`!). -/
@[expose] noncomputable def gPropType (tagP synP : List VExpr → VExpr → Prop) : H.Val :=
  let syn := encKSet H synP
  gType H true (H.pair (H.natVal 3) (encKSet H tagP))
    (encLvlSet H fun l' => VLevel.zero.Equiv l')
    syn (H.singleton H.empty)
    (H.rawLam (H.singleton H.empty) fun _ =>
      encKSet H fun Δ e => ∃ P, decKSet H syn Δ P ∧ HasTypeB InBound bud env U v Δ e P)
    (H.rawLam (H.powerset (encBaseW H)) fun _ => H.empty)
    H.empty

theorem gPropType_ne_gSort (tagP synP : List VExpr → VExpr → Prop) (l : VLevel) :
    gPropType H bud env U v tagP synP ≠ gSort H bud env U v l := fun h => by
  have h1 := congrArg (gTag H) h
  unfold gPropType gSort at h1; dsimp only at h1
  rw [gTag_gType, gTag_gType] at h1
  exact (by decide : (3 : Nat) ≠ 0) (H.natVal_inj (H.pair_inj h1).1)

theorem gPropType_ne_gPi (tagP synP : List VExpr → VExpr → Prop) (S : H.Val) (F : H.Val → H.Val) :
    gPropType H bud env U v tagP synP ≠ gPi H bud env U v S F := fun h => by
  have h1 := congrArg (gTag H) h
  unfold gPropType gPi at h1; dsimp only at h1
  rw [gTag_gType] at h1
  split at h1 <;>
    (rw [gTag_gType] at h1; exact (by decide : (3 : Nat) ≠ 1) (H.natVal_inj (H.pair_inj h1).1))

theorem gPropType_tag_inj {tag1 syn1 tag2 syn2 : List VExpr → VExpr → Prop}
    (h : gPropType H bud env U v tag1 syn1 = gPropType H bud env U v tag2 syn2) :
    ∀ Δ e, tag1 Δ e ↔ tag2 Δ e := by
  have h1 := congrArg (gTag H) h
  unfold gPropType at h1; dsimp only at h1
  rw [gTag_gType, gTag_gType] at h1
  exact encKSet_inj H (H.pair_inj h1).2

theorem gPropType_ext {tag1 syn1 tag2 syn2 : List VExpr → VExpr → Prop}
    (ht : ∀ Δ e, tag1 Δ e ↔ tag2 Δ e) (hs : ∀ Δ e, syn1 Δ e ↔ syn2 Δ e) :
    gPropType H bud env U v tag1 syn1 = gPropType H bud env U v tag2 syn2 := by
  unfold gPropType; dsimp only
  rw [encKSet_ext H ht, encKSet_ext H hs]

theorem gPropType_mem_gSortCar {tagP synP : List VExpr → VExpr → Prop}
    (hcl : env.Closed) (hTy : IsTySyn InBound bud env U v .zero synP) :
    IsGTypeAt H bud env U v .zero (gPropType H bud env U v tagP synP) ∧
    H.mem (gPropType H bud env U v tagP synP) (gSortCar H bud env U v .zero) := by
  have hG1 := H.groth_U 1 (Nat.le_refl 1) H.inBound_one
  have hTag0 : H.mem (H.pair (H.natVal 3) (encKSet H tagP)) (gTagPool0 H) :=
    gTag3_mem_gTagPool0 H tagP
  have hTagU1 :
      H.mem (H.pair (H.natVal 3) (encKSet H tagP)) (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
    hG1.1 _ _ hTag0 (gTagPool0_mem_U1 H)
  have hEqSyn : decKSet H (encKSet H synP) = synP := by
    funext Δ T; exact propext (decKSet_encKSet H synP Δ T)
  have hTyEnc : IsTySyn InBound bud env U v .zero (decKSet H (encKSet H synP)) :=
    hEqSyn.symm ▸ hTy
  let rel0 := H.rawLam (H.singleton H.empty) fun _ =>
    encKSet H fun Δ e =>
      ∃ P, decKSet H (encKSet H synP) Δ P ∧ HasTypeB InBound bud env U v Δ e P
  have hRelEmpty : H.rawApp rel0 H.empty =
      encKSet H fun Δ e =>
        ∃ P, decKSet H (encKSet H synP) Δ P ∧ HasTypeB InBound bud env U v Δ e P :=
    H.rawApp_rawLam (H.mem_singleton.mpr rfl)
  have hTm : IsTmSyn InBound bud env U v (decKSet H (encKSet H synP))
      (decKSet H (H.rawApp rel0 H.empty)) := by
    rw [hRelEmpty]
    have hiff : ∀ Δ e, decKSet H (encKSet H fun Δ e =>
        ∃ P, decKSet H (encKSet H synP) Δ P ∧ HasTypeB InBound bud env U v Δ e P) Δ e ↔
        ∃ P, decKSet H (encKSet H synP) Δ P ∧ HasTypeB InBound bud env U v Δ e P :=
      fun Δ e => decKSet_encKSet H _ Δ e
    refine ⟨fun Δ e h => (hiff Δ e).mp h,
      fun Δ pre e h => by
        obtain ⟨P, hP, he⟩ := (hiff Δ e).mp h
        exact (hiff _ _).mpr ⟨P.liftN pre.length 0, hTyEnc.2.1 Δ pre P hP,
          IsDefEqB.weakenN (Δ := pre) hcl he⟩,
      fun Δ1 Δ2 e hcc h => by
        obtain ⟨P, hP, he⟩ := (hiff Δ1 e).mp h
        exact (hiff _ _).mpr ⟨P, hTyEnc.2.2.1 Δ1 Δ2 P hcc hP, isDefEqB_ctxConvB hcl hcc he⟩,
      fun Δ e1 e2 h1 h2 A hA => by
        obtain ⟨P1, hP1, he1⟩ := (hiff Δ e1).mp h1
        obtain ⟨P2, hP2, he2⟩ := (hiff Δ e2).mp h2
        have he1A := (hTyEnc.2.2.2.1 Δ P1 A hP1 hA).transfer_isDefEqB H.inBound_zero he1
        have he2A := (hTyEnc.2.2.2.1 Δ P2 A hP2 hA).transfer_isDefEqB H.inBound_zero he2
        have hA0 : HasTypeB InBound bud env U v Δ A (.sort .zero) :=
          (hTyEnc.1 Δ A hA).to_isDefEqB trivial H.inBound_one
        exact .proofIrrel hA0 he1A he2A,
      fun Δ e1 e2 _ ⟨A, hA, h12⟩ => (hiff Δ e2).mpr ⟨A, hA, IsDefEqB.refl_r h12⟩⟩
  have hGT : IsGTypeAt H bud env U v .zero (gPropType H bud env U v tagP synP) := by
    refine ⟨trivial, true, H.pair (H.natVal 3) (encKSet H tagP), encKSet H synP,
      H.singleton H.empty, rel0, H.rawLam (H.powerset (encBaseW H)) (fun _ => H.empty), H.empty,
      rfl, hTagU1, encKSet_mem_powerset H _, hTyEnc, H.mem_singleton.mpr rfl,
      (fun _ => ⟨rfl, hTag0, rfl, by rw [hRelEmpty], rfl, rfl⟩),
      (fun h => by cases h),
      (fun x hx => by
        rw [H.mem_singleton] at hx; subst hx
        exact ⟨hRelEmpty ▸ encKSet_mem_powerset H _, hTm⟩),
      (fun φ hφ => by
        rw [H.rawApp_rawLam hφ]
        refine ⟨H.mem_singleton.mpr rfl, fun hTmφ Δ e hφe => ?_⟩
        rw [hRelEmpty, decKSet_encKSet]; exact hTmφ.1 Δ e hφe)⟩
  exact ⟨hGT, (mem_gSortCar_zero_iff H bud env U v rfl).mpr hGT⟩

theorem gEffCar_gPropType {tagP synP : List VExpr → VExpr → Prop}
    (hcl : env.Closed) (hTy : IsTySyn InBound bud env U v .zero synP) :
    gEffCar H bud env U v (gPropType H bud env U v tagP synP) = H.singleton H.empty := by
  have hP := (gPropType_mem_gSortCar H bud env U v (tagP := tagP) hcl hTy).2
  rw [gEffCar_of_isGType H bud env U v
    (isGType_of_mem_gSortCar H bud env U v (l := .zero) H.inBound_zero hP)]
  unfold gPropType; dsimp only; exact gCar_gType H ..

theorem gEffRel_gPropType_iff {tagP synP : List VExpr → VExpr → Prop}
    (hcl : env.Closed) (hTy : IsTySyn InBound bud env U v .zero synP) {Δ e} :
    gEffRel H bud env U v (gPropType H bud env U v tagP synP) H.empty Δ e ↔
      ∃ P, synP Δ P ∧ HasTypeB InBound bud env U v Δ e P := by
  have hP := (gPropType_mem_gSortCar H bud env U v (tagP := tagP) hcl hTy).2
  rw [gEffRel_of_isGType H bud env U v
    (isGType_of_mem_gSortCar H bud env U v (l := .zero) H.inBound_zero hP)]
  unfold gPropType; dsimp only
  rw [gRelMap_gType, H.rawApp_rawLam (H.mem_singleton.mpr rfl), decKSet_encKSet]
  constructor
  · rintro ⟨P, hP', he⟩; exact ⟨P, (decKSet_encKSet H synP Δ P).mp hP', he⟩
  · rintro ⟨P, hP', he⟩; exact ⟨P, (decKSet_encKSet H synP Δ P).mpr hP', he⟩

/-- Single-constant `GEnvModel.const_ok` obligation for `(c, ci, ls)`. -/
@[expose] def GConstOkAt (M : VName → List VLevel → H.Val) (c : VName) (ci : VConstant)
    (ls : List VLevel) : Prop :=
  (∃ u, u.WF U ∧ InBound (u.eval v) ∧
    H.mem (gEval H bud env U v M [] (ci.type.instL ls)) (gSortCar H bud env U v u)) ∧
  GTypeSem H bud env U v M [] (ci.type.instL ls) ∧
  H.mem (M c ls) (gEffCar H bud env U v (gEval H bud env U v M [] (ci.type.instL ls))) ∧
  (∀ Δ, gSpineSyn H bud env U v M [] (ci.type.instL ls) Δ []) ∧
  (∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] (ci.type.instL ls)) (M c ls) Δ
    (.const c ls))

/-- Single-defeq `GEnvModel.defeq_ok` obligation for `(df, ls)`. -/
@[expose] def GDefEqOkAt (M : VName → List VLevel → H.Val) (df : VDefEq)
    (ls : List VLevel) : Prop :=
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

/-! ## 2. Pure-Typing `GlueModel` Soundness Engine (`HasTypeBPure`) -/

inductive HasTypeBPure (M : VName → List VLevel → H.Val)
    (Pconst : VName → List VLevel → Prop) : List VExpr → VExpr → VExpr → Prop where
  | bvar {Γ i A} : VLookup Γ i A → HasTypeBPure M Pconst Γ (.bvar i) A
  | sort {Γ l} : l.WF U → InBound (l.eval v + 1) →
      HasTypeBPure M Pconst Γ (.sort l) (.sort (.succ l))
  | const {Γ c ci ls} :
      env.constants c = some ci →
      ls.length = ci.uvars →
      (∀ l ∈ ls, l.WF U) →
      bud.okConst c (ls.map (VLevel.eval v)) →
      Pconst c ls →
      HasTypeBPure M Pconst Γ (.const c ls) (ci.type.instL ls)
  | app {Γ f a A B} :
      HasTypeBPure M Pconst Γ f (.forallE A B) →
      HasTypeBPure M Pconst Γ a A →
      HasTypeBPure M Pconst Γ (.app f a) (B.inst a 0)
  | lam {Γ A b B u w} :
      u.WF U → w.WF U → InBound (u.eval v) → InBound (w.eval v) →
      HasTypeBPure M Pconst Γ A (.sort u) →
      HasTypeBPure M Pconst (A :: Γ) B (.sort w) →
      HasTypeBPure M Pconst (A :: Γ) b B →
      HasTypeBPure M Pconst Γ (.lam A b) (.forallE A B)
  | forallE {Γ A B u w} :
      u.WF U → w.WF U → InBound (u.eval v) → InBound (w.eval v) →
      HasTypeBPure M Pconst Γ A (.sort u) →
      HasTypeBPure M Pconst (A :: Γ) B (.sort w) →
      HasTypeBPure M Pconst Γ (.forallE A B) (.sort (.imax u w))
  | castEq {Γ e A B u} :
      u.WF U → InBound (u.eval v) →
      HasTypeBPure M Pconst Γ A (.sort u) →
      HasTypeBPure M Pconst Γ B (.sort u) →
      (∀ Δ σ, IsDefEqB InBound bud env U v Δ (vExprInstSub σ 0 A) (vExprInstSub σ 0 B) (.sort u)) →
      (∀ ρ, GEnvRel H bud env U v M Γ ρ →
        gEval H bud env U v M ρ A = gEval H bud env U v M ρ B) →
      HasTypeBPure M Pconst Γ e A →
      HasTypeBPure M Pconst Γ e B

theorem HasTypeBPure.to_hasTypeB {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {M : VName → List VLevel → H.Val} {Pconst : VName → List VLevel → Prop}
    {Γ : List VExpr} {e T : VExpr}
    (h : HasTypeBPure H bud env U v M Pconst Γ e T) (hcl : env.Closed) :
    HasTypeB InBound bud env U v Γ e T := by
  induction h with
  | bvar hl => exact .bvar hl
  | sort hw hBs => exact .sortDF hw hw (VLevel.equiv_refl _) hBs
  | const hc hl hwf hok _ => exact .constDF hc hl hl hwf hwf (VLevel.listEquiv_refl _) hok
  | app _ _ ihf iha => exact .appDF ihf iha
  | lam _ _ hBu _ _ _ _ ihA _ ihb => exact .lamDF hBu ihA ihb
  | forallE _ _ hBu hBw _ _ ihA ihB => exact .forallEDF hBu hBw ihA ihB
  | @castEq Γ0 _ A B u _ hBu _ _ hEq _ _ ihA ihB ihe =>
    have hId := hEq Γ0 (idSub Γ0.length)
    have hclA : A.ClosedN (0 + Γ0.length) := by simpa using (IsDefEqB.closedN hcl ihA).1
    have hclB : B.ClosedN (0 + Γ0.length) := by simpa using (IsDefEqB.closedN hcl ihB).1
    rw [instSub_idSub hclA, instSub_idSub hclB] at hId
    exact .defeq hBu hId ihe

theorem hasTypeBPure_sound_sem {M : VName → List VLevel → H.Val}
    {Pconst : VName → List VLevel → Prop}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hOk : ∀ {c ci ls}, env.constants c = some ci → ls.length = ci.uvars →
      (∀ l ∈ ls, l.WF U) → bud.okConst c (ls.map (VLevel.eval v)) → Pconst c ls →
      GConstOkAt H bud env U v M c ci ls)
    {Γ : List VExpr} {e T : VExpr} (h : HasTypeBPure H bud env U v M Pconst Γ e T) :
    ∀ {ρ : List H.Val}, GEnvRel H bud env U v M Γ ρ →
      IsGType H bud env U v (gEval H bud env U v M ρ T) ∧
      GTypeSem H bud env U v M ρ T ∧
      H.mem (gEval H bud env U v M ρ e) (gEffCar H bud env U v (gEval H bud env U v M ρ T)) ∧
      (∀ l, l.WF U → InBound (l.eval v) →
        H.mem (gEval H bud env U v M ρ e) (gSortCar H bud env U v l) →
        GTypeSem H bud env U v M ρ e) := by
  induction h with
  | bvar hl =>
    intro ρ hG
    obtain ⟨⟨u, _, hBu, hAu⟩, h2, h3⟩ := hG.lookup H bud env U v hl
    exact ⟨isGType_of_mem_gSortCar H bud env U v hBu hAu, h2, h3,
      fun l hwl hBl hm => ⟨l, hwl, hBl, hm⟩⟩
  | @sort Γ0 l hw hBs =>
    intro ρ _
    have hBl : InBound (l.eval v) := H.inBound_down (Nat.le_succ _) hBs
    refine ⟨isGType_gSort H bud env U v (l := .succ l) hw hBs, ⟨hw, hBs⟩, ?_,
      fun _ _ _ _ => ⟨hw, hBl⟩⟩
    simp only [gEval, gEffCar_gSort H bud env U v (l := .succ l) hw hBs]
    exact (isGTypeAt_gSort H bud env U v hcl hvPos hw hBs).2
  | @const Γ0 c ci ls hc hl hwf hok hp =>
    intro ρ _
    obtain ⟨⟨u, _, hBu, hTu⟩, hGT, hm, _, _⟩ := hOk hc hl hwf hok hp
    have hclT : (ci.type.instL ls).ClosedN 0 := VExpr.closedN_instL (hcl.1 c ci hc).2
    have hEq := gEval_closed0 H bud env U v M hclT ρ
    refine ⟨hEq ▸ isGType_of_mem_gSortCar H bud env U v hBu hTu,
      (gTypeSem_closedN H bud env U v M (pre := []) (suf := ρ) hclT).mpr hGT,
      hEq ▸ hm, fun l hwl hBl hml => ⟨l, hwl, hBl, hml⟩⟩
  | @app Γ0 f a A B hf ha ihf iha =>
    intro ρ hG
    obtain ⟨hIsPi, hGTf, hmf, _⟩ := ihf hG
    obtain ⟨_, _, hma, hTya⟩ := iha hG
    obtain ⟨uA, wB, hwuA, hwwB, hBuA, hBwB, hAu, hF⟩ :=
      gTypeSem_forallE_of_isGType H bud env U v M hcl hvPos hGTf hIsPi
    obtain ⟨_, _, _, _, hBGT⟩ := hGTf
    have hBiMem : H.mem (gEval H bud env U v M ρ (B.inst a 0)) (gSortCar H bud env U v wB) := by
      rw [gEval_inst0]; exact hF _ hma
    have hBiGT : GTypeSem H bud env U v M ρ (B.inst a 0) :=
      gTypeSem_inst_mp H bud env U v M (pre := [])
        (fun ⟨l, hwl, hBl, hm⟩ => hTya l hwl hBl hm) B (hBGT _ hma)
    have hAppM : H.mem (gApp H (gEval H bud env U v M ρ f) (gEval H bud env U v M ρ a))
        (gEffCar H bud env U v (gEval H bud env U v M ρ (B.inst a 0))) := by
      rw [gEval_inst0]
      exact gApp_mem_gPi H bud env U v hcl hvPos hwuA hwwB hBuA hBwB hAu hF hmf hma
    exact ⟨isGType_of_mem_gSortCar H bud env U v hBwB hBiMem, hBiGT, hAppM,
      fun l hwl hBl hm => ⟨l, hwl, hBl, hm⟩⟩
  | @lam Γ0 A b B u w hwu hww hBu hBw hA hB hb ihA ihB ihb =>
    intro ρ hG
    have hclA := (IsDefEqB.closedN hcl (hA.to_hasTypeB hcl)).1
    have hlwA := (isDefEqB_levelWF hcl (hA.to_hasTypeB hcl)).1
    obtain ⟨_, _, hmA, hGT_A⟩ := ihA hG
    rw [gEval, gEffCar_gSort H bud env U v hwu hBu] at hmA
    have hGTA := hGT_A u hwu hBu hmA
    have hF : ∀ x, H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A)) →
        H.mem (gEval H bud env U v M (x :: ρ) B) (gSortCar H bud env U v w) := fun x hx => by
      have hmB := (ihB (.cons hG hclA hlwA hwu hBu hmA hGTA hx)).2.2.1
      rwa [gEval, gEffCar_gSort H bud env U v hww hBw] at hmB
    have hBGT : ∀ x, H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A)) →
        GTypeSem H bud env U v M (x :: ρ) B := fun x hx =>
      (ihB (.cons hG hclA hlwA hwu hBu hmA hGTA hx)).2.2.2 w hww hBw (hF x hx)
    have hPiMem := (gPi_mem_gSortCar_imax H bud env U v hcl hvPos hwu hww hBu hBw hmA hF).2
    have hLamM := gLam_mem_gPi H bud env U v hcl hvPos hwu hww hBu hBw hmA hF fun x hx =>
      (ihb (.cons hG hclA hlwA hwu hBu hmA hGTA hx)).2.2.1
    refine ⟨isGType_of_mem_gSortCar H bud env U v (inBound_imax H hBu hBw) hPiMem,
      ⟨u, hwu, hBu, hmA, hBGT⟩, hLamM, fun l hwl hBl hm => ⟨l, hwl, hBl, hm⟩⟩
  | @forallE Γ0 A B u w hwu hww hBu hBw hA hB ihA ihB =>
    intro ρ hG
    have hclA := (IsDefEqB.closedN hcl (hA.to_hasTypeB hcl)).1
    have hlwA := (isDefEqB_levelWF hcl (hA.to_hasTypeB hcl)).1
    obtain ⟨_, _, hmA, hGT_A⟩ := ihA hG
    rw [gEval, gEffCar_gSort H bud env U v hwu hBu] at hmA
    have hGTA := hGT_A u hwu hBu hmA
    have hF : ∀ x, H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A)) →
        H.mem (gEval H bud env U v M (x :: ρ) B) (gSortCar H bud env U v w) := fun x hx => by
      have hmB := (ihB (.cons hG hclA hlwA hwu hBu hmA hGTA hx)).2.2.1
      rwa [gEval, gEffCar_gSort H bud env U v hww hBw] at hmB
    have hBGT : ∀ x, H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A)) →
        GTypeSem H bud env U v M (x :: ρ) B := fun x hx =>
      (ihB (.cons hG hclA hlwA hwu hBu hmA hGTA hx)).2.2.2 w hww hBw (hF x hx)
    have hBim : InBound ((VLevel.imax u w).eval v) := inBound_imax H hBu hBw
    have hPiMem := (gPi_mem_gSortCar_imax H bud env U v hcl hvPos hwu hww hBu hBw hmA hF).2
    refine ⟨isGType_gSort H bud env U v (l := .imax u w) ⟨hwu, hww⟩ hBim,
      ⟨⟨hwu, hww⟩, hBim⟩, ?_, fun _ _ _ _ => ⟨u, hwu, hBu, hmA, hBGT⟩⟩
    simp only [gEval, gEffCar_gSort H bud env U v (l := .imax u w) ⟨hwu, hww⟩ hBim]; exact hPiMem
  | @castEq Γ0 e A B u hwu hBu hA hB _ hEvEq he _ ihB ihe =>
    intro ρ hG
    obtain ⟨_, _, hmB, hGT_B⟩ := ihB hG
    rw [gEval, gEffCar_gSort H bud env U v hwu hBu] at hmB
    obtain ⟨_, _, hme, hTye⟩ := ihe hG
    exact ⟨isGType_of_mem_gSortCar H bud env U v hBu hmB, hGT_B u hwu hBu hmB,
      hEvEq ρ hG ▸ hme, hTye⟩

private theorem vLookup_lt_length_p : ∀ {Γ : List VExpr} {i : Nat} {A : VExpr},
    VLookup Γ i A → i < Γ.length
  | _, _, _, .zero => Nat.zero_lt_succ _
  | _, _, _, .succ h => Nat.succ_lt_succ (vLookup_lt_length_p h)

private theorem instSub_cons_liftN1_p (a : VExpr) (σ : List VExpr) :
    ∀ (e : VExpr) (k : Nat),
      vExprInstSub (a :: σ) k (e.liftN 1 k) = vExprInstSub σ k e
  | .bvar i, k => by
    simp only [VExpr.liftN]
    by_cases hle : k ≤ i
    · have hnot1 : ¬ (i + 1 < k) := by omega
      have hnot2 : ¬ (i < k) := by omega
      have hsub : i + 1 - k = (i - k) + 1 := by omega
      simp only [hle, ↓reduceIte, vExprInstSub, hnot1, hnot2, hsub, List.getElem?_cons_succ,
        List.length_cons]
      cases hq : σ[i - k]? with
      | some s => rfl
      | none => simp only [Nat.succ_sub_succ]
    · have hlt : i < k := by omega
      simp only [hle, ↓reduceIte, vExprInstSub, hlt]
  | .sort _, _ | .const _ _, _ => rfl
  | .app f x, k => by
    simp only [VExpr.liftN, vExprInstSub, instSub_cons_liftN1_p a σ f k,
      instSub_cons_liftN1_p a σ x k]
  | .lam A b, k => by
    simp only [VExpr.liftN, vExprInstSub, instSub_cons_liftN1_p a σ A k,
      instSub_cons_liftN1_p a σ b (k + 1)]
  | .forallE A B, k => by
    simp only [VExpr.liftN, vExprInstSub, instSub_cons_liftN1_p a σ A k,
      instSub_cons_liftN1_p a σ B (k + 1)]

theorem hasTypeBPure_sound_rel {M : VName → List VLevel → H.Val}
    {Pconst : VName → List VLevel → Prop}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hOk : ∀ {c ci ls}, env.constants c = some ci → ls.length = ci.uvars →
      (∀ l ∈ ls, l.WF U) → bud.okConst c (ls.map (VLevel.eval v)) → Pconst c ls →
      GConstOkAt H bud env U v M c ci ls)
    {Γ : List VExpr} {e T : VExpr} (h : HasTypeBPure H bud env U v M Pconst Γ e T) :
    ∀ {Δ σ : List VExpr} {ρ : List H.Val}, GSubRel H bud env U v M Δ Γ σ ρ →
      gSpineSyn H bud env U v M ρ T Δ σ ∧
      gEffRel H bud env U v (gEval H bud env U v M ρ T) (gEval H bud env U v M ρ e) Δ
        (vExprInstSub σ 0 e) ∧
      (∀ A0 B0, e = .forallE A0 B0 → gSpineSyn H bud env U v M ρ e Δ σ) := by
  induction h with
  | bvar hl =>
    intro Δ σ ρ hS
    obtain ⟨_, _, hSyn, _, hea⟩ := hS.lookup H bud env U v hl
    exact ⟨hSyn, hea, fun _ _ hc => nomatch hc⟩
  | @sort Γ0 l hw hBs =>
    intro Δ σ ρ _
    have hMem := (isGTypeAt_gSort H bud env U v hcl hvPos hw hBs).2
    refine ⟨?_, ?_, fun _ _ hc => nomatch hc⟩
    · simp only [gSpineSyn, gEval, vExprInstSub]; unfold gSort; dsimp only
      rw [gSyn_gType, decKSet_encKSet]
      exact gSortSyn_self InBound bud env U v (l := .succ l) hw Δ
    · simp only [gEval, vExprInstSub, gEffRel_gSort H bud env U v (l := .succ l) hw hBs hMem]
      unfold gSort; dsimp only; rw [gSyn_gType, decKSet_encKSet]
      exact gSortSyn_self InBound bud env U v hw Δ
  | @const Γ0 c ci ls hc hl hwf hok hp =>
    intro Δ σ ρ hS
    obtain ⟨_, _, _, hSyn0, hRel0⟩ := hOk hc hl hwf hok hp
    have hclT : (ci.type.instL ls).ClosedN 0 := VExpr.closedN_instL (hcl.1 c ci hc).2
    have hEq := gEval_closed0 H bud env U v M hclT ρ
    have hLift := (gSpineSyn_liftN H bud env U v M (ci.type.instL ls) [] ρ [] Δ [] σ []
      rfl (hS.length_eq.2.symm.trans hS.length_eq.1)).mpr (hSyn0 Δ)
    simp only [List.nil_append, List.append_nil, List.length_nil,
      VExpr.liftN_closed hclT] at hLift
    refine ⟨hLift, ?_, fun _ _ hc' => nomatch hc'⟩
    simp only [gEval, vExprInstSub, hEq]; exact hRel0 Δ
  | @app Γ0 f a A B hf ha ihf iha =>
    intro Δ σ ρ hS
    have hG := hS.to_envRel
    obtain ⟨hIsPi, hGTf, hmf, _⟩ := hasTypeBPure_sound_sem H bud env U v hcl hvPos hOk hf hG
    obtain ⟨_, _, hma, hTya⟩ := hasTypeBPure_sound_sem H bud env U v hcl hvPos hOk ha hG
    obtain ⟨hSynF, hRelF, _⟩ := ihf hS
    obtain ⟨_, hRelA, hForallA⟩ := iha hS
    obtain ⟨uA, wB, hwuA, hwwB, hBuA, hBwB, hAu, hF⟩ :=
      gTypeSem_forallE_of_isGType H bud env U v M hcl hvPos hGTf hIsPi
    have hSynPi := hSynF.2.2 [] Δ (gEval H bud env U v M ρ a) (vExprInstSub σ 0 a) (.refl _)
      hma hRelA
    have hcl_a : a.ClosedN σ.length :=
      hS.length_eq.1 ▸ (IsDefEqB.closedN hcl (ha.to_hasTypeB hcl)).1
    have hlw_a : a.LevelWF U := (isDefEqB_levelWF hcl (ha.to_hasTypeB hcl)).1
    obtain ⟨_, _, _, _, hBGT⟩ := hGTf
    have hSynInst : gSpineSyn H bud env U v M ρ (B.inst a 0) Δ σ := by
      have h1 := gSpineSyn_inst_mp H bud env U v M hcl hvPos hcl_a hlw_a
        (fun ⟨l, hwl, hBl, hm⟩ A0 B0 hEq => ⟨hTya l hwl hBl hm, hForallA A0 B0 hEq⟩)
        B [] [] Δ [] rfl (.refl _) (hBGT _ hma) (by simpa [VExpr.liftN_zero] using hSynPi)
      simpa [VExpr.liftN_zero] using h1
    have hRelApp : gEffRel H bud env U v (gEval H bud env U v M ρ (B.inst a 0))
        (gApp H (gEval H bud env U v M ρ f) (gEval H bud env U v M ρ a)) Δ
        (.app (vExprInstSub σ 0 f) (vExprInstSub σ 0 a)) := by
      rw [gEval_inst0]
      exact gEffRel_gPi_elim H bud env U v hcl hvPos hwuA hwwB hBuA hBwB hAu hF hmf hma hRelF hRelA
    exact ⟨hSynInst, hRelApp, fun _ _ hc => nomatch hc⟩
  | @lam Γ0 A b B u w hwu hww hBu hBw hA hB hb ihA ihB ihb =>
    intro Δ σ ρ hS
    have hG := hS.to_envRel
    have hclA := (IsDefEqB.closedN hcl (hA.to_hasTypeB hcl)).1
    have hlwA := (isDefEqB_levelWF hcl (hA.to_hasTypeB hcl)).1
    obtain ⟨_, _, hmA, hGT_A⟩ := hasTypeBPure_sound_sem H bud env U v hcl hvPos hOk hA hG
    rw [gEval, gEffCar_gSort H bud env U v hwu hBu] at hmA
    have hGTA := hGT_A u hwu hBu hmA
    have hF : ∀ x, H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A)) →
        H.mem (gEval H bud env U v M (x :: ρ) B) (gSortCar H bud env U v w) := fun x hx => by
      have hmB := (hasTypeBPure_sound_sem H bud env U v hcl hvPos hOk hB
        (.cons hG hclA hlwA hwu hBu hmA hGTA hx)).2.2.1
      rwa [gEval, gEffCar_gSort H bud env U v hww hBw] at hmB
    have hLamM := gLam_mem_gPi H bud env U v hcl hvPos hwu hww hBu hBw hmA hF fun x hx =>
      (hasTypeBPure_sound_sem H bud env U v hcl hvPos hOk hb
        (.cons hG hclA hlwA hwu hBu hmA hGTA hx)).2.2.1
    obtain ⟨_, hRelA, hForallA⟩ := ihA hS
    rw [gEval, gEffRel_gSort H bud env U v hwu hBu hmA] at hRelA
    have hclB : B.ClosedN (1 + σ.length) := by
      have h1 := (IsDefEqB.closedN hcl (hB.to_hasTypeB hcl)).1
      simpa [hS.length_eq.1, Nat.add_comm] using h1
    have hclb : b.ClosedN (1 + σ.length) := by
      have h1 := (IsDefEqB.closedN hcl (hb.to_hasTypeB hcl)).1
      simpa [hS.length_eq.1, Nat.add_comm] using h1
    have hSynA : gSpineSyn H bud env U v M ρ A Δ σ := by
      cases hA_eq : A with
      | forallE A0 B0 => subst hA_eq; exact hForallA A0 B0 rfl
      | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ =>
        simp only [gSpineSyn, ← hA_eq]; exact hRelA
    have hSynBody : ∀ (pre Δ' : List VExpr) (x : H.Val) (ea : VExpr),
        CtxConvB InBound bud env U v (pre ++ Δ) Δ' →
        H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A)) →
        gEffRel H bud env U v (gEval H bud env U v M ρ A) x Δ' ea →
        decKSet H (gSyn H (gEval H bud env U v M (x :: ρ) B)) Δ'
          (((vExprInstSub σ 1 B).liftN pre.length 1).inst ea 0) := by
      intro pre Δ' x ea hcc hx hea
      have hS' : GSubRel H bud env U v M Δ' (A :: Γ0) (ea :: σ.map (·.liftN pre.length 0))
          (x :: ρ) :=
        .cons (hS.weaken_ctxConv H bud env U v hcl hvPos hcc) hclA hlwA hwu hBu hmA hGTA
          (gSpineSyn_weaken_ctxConv H bud env U v M hcl hvPos (hS.length_eq.1 ▸ hclA) hGTA hcc
            hSynA)
          hx hea
      have hRelB := (ihB hS').2.1
      rw [gEval, gEffRel_gSort H bud env U v hww hBw (hF x hx)] at hRelB
      have hclB' : B.ClosedN (0 + (σ.map (·.liftN pre.length 0)).length + 1) := by
        simpa [Nat.add_comm] using hclB
      have hSubEq : ((vExprInstSub σ 1 B).liftN pre.length 1).inst ea 0 =
          vExprInstSub (ea :: σ.map (·.liftN pre.length 0)) 0 B := by
        rw [← instSub_liftN_map hclB, ← instSub_cons hclB']
      rwa [hSubEq]
    have hPiSynSelf : decKSet H (gPiSyn H bud env U v (gEval H bud env U v M ρ A)
        (fun x => gEval H bud env U v M (x :: ρ) B)) Δ (vExprInstSub σ 0 (.forallE A B)) := by
      unfold gPiSyn; rw [decKSet_encKSet]
      have hSubTy := isDefEqB_instSub_of_gSubRel H bud env U v hcl hS
        (IsDefEqB.forallEDF hBu hBw (hA.to_hasTypeB hcl) (hB.to_hasTypeB hcl))
      refine ⟨vExprInstSub σ 0 A, vExprInstSub σ 1 B, .imax u w, hRelA, ?_, ?_,
        .base ⟨.imax u w, ⟨hwu, hww⟩, VLevel.equiv_refl _,
          by simpa only [vExprInstSub] using hSubTy⟩⟩
      · unfold gPiBodySyn; rw [decKSet_encKSet]
        exact fun pre Δ' x ea hcc hx hea => hSynBody pre Δ' x ea hcc hx hea
      · unfold gPiLvl; rw [decLvlSet_encLvlSet]
        refine ⟨u, w, ?_, fun x hx => ?_, VLevel.equiv_refl _⟩
        · obtain ⟨_, _, _, _, _, _, _, _, hEq, _⟩ := mem_gSortCar_isGTypeAt H bud env U v hmA
          rw [hEq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
        · obtain ⟨_, _, _, _, _, _, _, _, hEq, _⟩ := mem_gSortCar_isGTypeAt H bud env U v (hF x hx)
          dsimp only; rw [hEq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
    have hSpinePi : gSpineSyn H bud env U v M ρ (.forallE A B) Δ σ := by
      refine ⟨fun _ => by simpa [gEval, gSyn_gPi] using hPiSynSelf, hRelA,
        fun pre Δ' x ea hcc hx hea => ?_⟩
      have hS' : GSubRel H bud env U v M Δ' (A :: Γ0) (ea :: σ.map (·.liftN pre.length 0))
          (x :: ρ) :=
        .cons (hS.weaken_ctxConv H bud env U v hcl hvPos hcc) hclA hlwA hwu hBu hmA hGTA
          (gSpineSyn_weaken_ctxConv H bud env U v M hcl hvPos (hS.length_eq.1 ▸ hclA) hGTA hcc
            hSynA)
          hx hea
      have hRelB := (ihB hS').2.1
      have hForallB := (ihB hS').2.2
      rw [gEval, gEffRel_gSort H bud env U v hww hBw (hF x hx)] at hRelB
      cases hB_eq : B with
      | forallE A0 B0 => subst hB_eq; exact hForallB A0 B0 rfl
      | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ =>
        simp only [gSpineSyn, ← hB_eq]; exact hRelB
    refine ⟨hSpinePi, ?_, fun _ _ hc => nomatch hc⟩
    have hSubLam := isDefEqB_instSub_of_gSubRel H bud env U v hcl hS
      (IsDefEqB.lamDF hBu (hA.to_hasTypeB hcl) (hb.to_hasTypeB hcl))
    refine gEffRel_gPi_intro H bud env U v hcl hvPos hwu hww hBu hBw hmA hF hLamM
      ⟨_, hPiSynSelf, hSubLam⟩ fun pre Δ' x ea hcc hx hea => ?_
    have hS0' := hS.weaken_ctxConv H bud env U v hcl hvPos hcc
    have hS' : GSubRel H bud env U v M Δ' (A :: Γ0) (ea :: σ.map (·.liftN pre.length 0))
        (x :: ρ) :=
      .cons hS0' hclA hlwA hwu hBu hmA hGTA
        (gSpineSyn_weaken_ctxConv H bud env U v M hcl hvPos (hS.length_eq.1 ▸ hclA) hGTA hcc hSynA)
        hx hea
    have hRelb := (ihb hS').2.1
    simp only [gEval]; rw [gApp_gLam H bud env U v hx]
    let σ' := σ.map (·.liftN pre.length 0)
    have hclA0 : A.ClosedN (0 + σ.length) := by simpa [hS.length_eq.1] using hclA
    have hclB' : B.ClosedN (1 + σ'.length) := by simpa [σ'] using hclB
    have hclb' : b.ClosedN (1 + σ'.length) := by simpa [σ'] using hclb
    have hA' : HasTypeB InBound bud env U v Δ' (vExprInstSub σ' 0 A) (.sort u) := by
      simpa only [HasTypeB, vExprInstSub] using isDefEqB_instSub_of_gSubRel H bud env U v hcl hS0'
        (hA.to_hasTypeB hcl)
    have hSubb :
        HasTypeB InBound bud env U v (vExprInstSub σ' 0 A :: Δ')
          (vExprInstSub σ' 1 b) (vExprInstSub σ' 1 B) := by
      have hLiftB := isDefEqB_instSub_at InBound bud env U v hcl (hb.to_hasTypeB hcl)
        (Δ := vExprInstSub σ' 0 A :: Δ') (σ := .bvar 0 :: σ'.map (·.liftN 1 0))
        (fun i T0 hl0 => by
          cases hl0 with
          | zero =>
            have hclA' : A.ClosedN (0 + σ'.length) := by simpa [σ'] using hclA0
            rw [instSub_cons_liftN1_p, instSub_liftN_map hclA']
            exact .bvar .zero
          | @succ _ _ T1 i1 hl1 =>
            have hSubPrev := hS0'.lookup H bud env U v hl1
            obtain ⟨⟨u1, _, hBu1, hA1⟩, _, hSyn1, hx1, hea1⟩ := hSubPrev
            have hTy1 : HasTypeB InBound bud env U v Δ' (vExprInstSub σ' 0 (.bvar i1))
                (vExprInstSub σ' 0 T1) :=
              gEffRel_hasType_of_mem H bud env U v hBu1 hA1 hx1 hea1
                (gSpineSyn_of_isGType H bud env U v M
                  (isGType_of_mem_gSortCar H bud env U v hBu1 hA1) hSyn1)
            have hW1 := IsDefEqB.weakenN (Δ := [vExprInstSub σ' 0 A]) hcl hTy1
            have hclT1 : T1.ClosedN (0 + σ'.length) := by
              have := ctxClosed_lookup hG.ctxClosed hl1
              simpa [σ', hS.length_eq.1] using this
            have hclB1 : (VExpr.bvar i1).ClosedN (0 + σ'.length) := by
              simpa [VExpr.ClosedN, σ', hS.length_eq.1] using vLookup_lt_length_p hl1
            rw [instSub_cons_liftN1_p, instSub_liftN_map hclT1,
              show VExpr.bvar (i1 + 1) = (VExpr.bvar i1).liftN 1 0 from rfl,
              instSub_cons_liftN1_p, instSub_liftN_map hclB1]
            exact hW1)
      have hbEq : vExprInstSub (.bvar 0 :: σ'.map (·.liftN 1 0)) 0 b = vExprInstSub σ' 1 b := by
        have hcl' : b.ClosedN (0 + (σ'.map (·.liftN 1 0)).length + 1) := by
          simpa [Nat.add_comm] using hclb'
        rw [instSub_cons hcl', instSub_liftN_map hclb', vExpr_liftN_1_1_inst_bvar0]
      have hBEq : vExprInstSub (.bvar 0 :: σ'.map (·.liftN 1 0)) 0 B = vExprInstSub σ' 1 B := by
        have hcl' : B.ClosedN (0 + (σ'.map (·.liftN 1 0)).length + 1) := by
          simpa [Nat.add_comm] using hclB'
        rw [instSub_cons hcl', instSub_liftN_map hclB', vExpr_liftN_1_1_inst_bvar0]
      rwa [hbEq, hBEq] at hLiftB
    have heaTy : HasTypeB InBound bud env U v Δ' ea (vExprInstSub σ' 0 A) :=
      gEffRel_hasType_of_mem H bud env U v hBu hmA hx hea
        (gSpineSyn_of_isGType H bud env U v M (isGType_of_mem_gSortCar H bud env U v hBu hmA)
          (gSpineSyn_weaken_ctxConv H bud env U v M hcl hvPos (hS.length_eq.1 ▸ hclA) hGTA hcc
            hSynA))
    have hBeta := IsDefEqB.beta hBu hA' hSubb heaTy
    have hLamLift : (vExprInstSub σ 0 (.lam A b)).liftN pre.length 0 =
        .lam (vExprInstSub σ' 0 A) (vExprInstSub σ' 1 b) := by
      simp only [vExprInstSub, VExpr.liftN]
      rw [← instSub_liftN_map hclA0, ← instSub_liftN_map hclb]
    have hbSub : (vExprInstSub σ' 1 b).inst ea 0 = vExprInstSub (ea :: σ') 0 b :=
      (instSub_cons (by simpa [Nat.add_comm] using hclb')).symm
    have hBSub : (vExprInstSub σ' 1 B).inst ea 0 = vExprInstSub (ea :: σ') 0 B :=
      (instSub_cons (by simpa [Nat.add_comm] using hclB')).symm
    rw [hbSub, hBSub] at hBeta
    rw [hLamLift]
    have hBSyn : decKSet H (gSyn H (gEval H bud env U v M (x :: ρ) B)) Δ'
        (vExprInstSub (ea :: σ') 0 B) := by
      have h1 := hSynBody pre Δ' x ea hcc hx hea
      rwa [← instSub_liftN_map hclB, ← instSub_cons (by simpa [σ', Nat.add_comm] using hclB')] at h1
    exact gEffRel_of_defeq_of_mem H bud env U v hBw (hF x hx)
      (hasTypeBPure_sound_sem H bud env U v hcl hvPos hOk hb hS'.to_envRel).2.2.1
      hRelb hBSyn (.symm hBeta)
  | @forallE Γ0 A B u w hwu hww hBu hBw hA hB ihA ihB =>
    intro Δ σ ρ hS
    have hG := hS.to_envRel
    have hclA := (IsDefEqB.closedN hcl (hA.to_hasTypeB hcl)).1
    have hlwA := (isDefEqB_levelWF hcl (hA.to_hasTypeB hcl)).1
    have hclB : B.ClosedN (1 + σ.length) := by
      have h1 := (IsDefEqB.closedN hcl (hB.to_hasTypeB hcl)).1
      simpa [hS.length_eq.1, Nat.add_comm] using h1
    obtain ⟨_, _, hmA, hGT_A⟩ := hasTypeBPure_sound_sem H bud env U v hcl hvPos hOk hA hG
    rw [gEval, gEffCar_gSort H bud env U v hwu hBu] at hmA
    have hGTA := hGT_A u hwu hBu hmA
    have hF : ∀ x, H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A)) →
        H.mem (gEval H bud env U v M (x :: ρ) B) (gSortCar H bud env U v w) := fun x hx => by
      have hmB := (hasTypeBPure_sound_sem H bud env U v hcl hvPos hOk hB
        (.cons hG hclA hlwA hwu hBu hmA hGTA hx)).2.2.1
      rwa [gEval, gEffCar_gSort H bud env U v hww hBw] at hmB
    have hBim : InBound ((VLevel.imax u w).eval v) := inBound_imax H hBu hBw
    have hPiMem := (gPi_mem_gSortCar_imax H bud env U v hcl hvPos hwu hww hBu hBw hmA hF).2
    obtain ⟨_, hRelA, hForallA⟩ := ihA hS
    rw [gEval, gEffRel_gSort H bud env U v hwu hBu hmA] at hRelA
    have hSynA : gSpineSyn H bud env U v M ρ A Δ σ := by
      cases hA_eq : A with
      | forallE A0 B0 => subst hA_eq; exact hForallA A0 B0 rfl
      | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ =>
        simp only [gSpineSyn, ← hA_eq]; exact hRelA
    have hPiSynSelf : decKSet H (gPiSyn H bud env U v (gEval H bud env U v M ρ A)
        (fun x => gEval H bud env U v M (x :: ρ) B)) Δ (vExprInstSub σ 0 (.forallE A B)) := by
      unfold gPiSyn; rw [decKSet_encKSet]
      have hSubTy := isDefEqB_instSub_of_gSubRel H bud env U v hcl hS
        (IsDefEqB.forallEDF hBu hBw (hA.to_hasTypeB hcl) (hB.to_hasTypeB hcl))
      refine ⟨vExprInstSub σ 0 A, vExprInstSub σ 1 B, .imax u w, hRelA, ?_, ?_,
        .base ⟨.imax u w, ⟨hwu, hww⟩, VLevel.equiv_refl _,
          by simpa only [vExprInstSub] using hSubTy⟩⟩
      · unfold gPiBodySyn; rw [decKSet_encKSet]
        intro pre Δ' x ea hcc hx hea
        have hS' : GSubRel H bud env U v M Δ' (A :: Γ0) (ea :: σ.map (·.liftN pre.length 0))
            (x :: ρ) :=
          .cons (hS.weaken_ctxConv H bud env U v hcl hvPos hcc) hclA hlwA hwu hBu hmA hGTA
            (gSpineSyn_weaken_ctxConv H bud env U v M hcl hvPos (hS.length_eq.1 ▸ hclA) hGTA hcc
              hSynA)
            hx hea
        have hRelB := (ihB hS').2.1
        rw [gEval, gEffRel_gSort H bud env U v hww hBw (hF x hx)] at hRelB
        have hclB' : B.ClosedN (0 + (σ.map (·.liftN pre.length 0)).length + 1) := by
          simpa [Nat.add_comm] using hclB
        rwa [← instSub_liftN_map hclB, ← instSub_cons hclB']
      · unfold gPiLvl; rw [decLvlSet_encLvlSet]
        refine ⟨u, w, ?_, fun x hx => ?_, VLevel.equiv_refl _⟩
        · obtain ⟨_, _, _, _, _, _, _, _, hEq, _⟩ := mem_gSortCar_isGTypeAt H bud env U v hmA
          rw [hEq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
        · obtain ⟨_, _, _, _, _, _, _, _, hEq, _⟩ := mem_gSortCar_isGTypeAt H bud env U v (hF x hx)
          dsimp only; rw [hEq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
    have hSpinePi : gSpineSyn H bud env U v M ρ (.forallE A B) Δ σ := by
      refine ⟨fun _ => by simpa [gEval, gSyn_gPi] using hPiSynSelf, hRelA,
        fun pre Δ' x ea hcc hx hea => ?_⟩
      have hS' : GSubRel H bud env U v M Δ' (A :: Γ0) (ea :: σ.map (·.liftN pre.length 0))
          (x :: ρ) :=
        .cons (hS.weaken_ctxConv H bud env U v hcl hvPos hcc) hclA hlwA hwu hBu hmA hGTA
          (gSpineSyn_weaken_ctxConv H bud env U v M hcl hvPos (hS.length_eq.1 ▸ hclA) hGTA hcc
            hSynA)
          hx hea
      have hRelB := (ihB hS').2.1
      have hForallB := (ihB hS').2.2
      rw [gEval, gEffRel_gSort H bud env U v hww hBw (hF x hx)] at hRelB
      cases hB_eq : B with
      | forallE A0 B0 => subst hB_eq; exact hForallB A0 B0 rfl
      | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ =>
        simp only [gSpineSyn, ← hB_eq]; exact hRelB
    refine ⟨?_, ?_, fun A0 B0 hEq => by cases hEq; exact hSpinePi⟩
    · simp only [gSpineSyn, gEval, vExprInstSub]; unfold gSort; dsimp only
      rw [gSyn_gType, decKSet_encKSet]
      exact gSortSyn_self InBound bud env U v (l := .imax u w) ⟨hwu, hww⟩ Δ
    · simp only [gEval, gEffRel_gSort H bud env U v (l := .imax u w) ⟨hwu, hww⟩ hBim hPiMem]
      rwa [gSyn_gPi]
  | @castEq Γ0 e A B u hwu hBu hA hB _ hEvEq he _ ihB ihe =>
    intro Δ σ ρ hS
    have hG := hS.to_envRel
    obtain ⟨_, _, hmB, _⟩ := hasTypeBPure_sound_sem H bud env U v hcl hvPos hOk hB hG
    rw [gEval, gEffCar_gSort H bud env U v hwu hBu] at hmB
    obtain ⟨_, hRelB, hForallB⟩ := ihB hS
    rw [gEval, gEffRel_gSort H bud env U v hwu hBu hmB] at hRelB
    have hSynB : gSpineSyn H bud env U v M ρ B Δ σ := by
      cases hB_eq : B with
      | forallE A0 B0 => subst hB_eq; exact hForallB A0 B0 rfl
      | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ =>
        simp only [gSpineSyn, ← hB_eq]; exact hRelB
    obtain ⟨_, hRelE, hForallE⟩ := ihe hS
    exact ⟨hSynB, hEvEq ρ hG ▸ hRelE, hForallE⟩

/-- 1-shot discharge of ALL 10 conjuncts of `GDefEqOkAt` from `HasTypeBPure` on `type`, `lhs`,
`rhs`, PLUS semantic equality `gEval lhs = gEval rhs`! -/
theorem gDefEq_ok_of_pure {M : VName → List VLevel → H.Val}
    {Pconst : VName → List VLevel → Prop} {df : VDefEq} {ls : List VLevel} {uT : VLevel}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hOk : ∀ {c ci ls'}, env.constants c = some ci → ls'.length = ci.uvars →
      (∀ l ∈ ls', l.WF U) → bud.okConst c (ls'.map (VLevel.eval v)) → Pconst c ls' →
      GConstOkAt H bud env U v M c ci ls')
    (hwuT : uT.WF U) (hBuT : InBound (uT.eval v))
    (hTy : HasTypeBPure H bud env U v M Pconst [] (df.type.instL ls) (.sort uT))
    (hLhs : HasTypeBPure H bud env U v M Pconst [] (df.lhs.instL ls) (df.type.instL ls))
    (hRhs : HasTypeBPure H bud env U v M Pconst [] (df.rhs.instL ls) (df.type.instL ls))
    (hEvEq : gEval H bud env U v M [] (df.lhs.instL ls) =
      gEval H bud env U v M [] (df.rhs.instL ls)) :
    GDefEqOkAt H bud env U v M df ls := by
  obtain ⟨_, _, hTyMem, _⟩ := hasTypeBPure_sound_sem H bud env U v hcl hvPos hOk hTy .nil
  rw [gEval, gEffCar_gSort H bud env U v hwuT hBuT] at hTyMem
  obtain ⟨_, hGTTy, hLhsMem, hLhsGT⟩ := hasTypeBPure_sound_sem H bud env U v hcl hvPos hOk hLhs .nil
  obtain ⟨_, _, _, hRhsGT⟩ := hasTypeBPure_sound_sem H bud env U v hcl hvPos hOk hRhs .nil
  have hclL : (df.lhs.instL ls).ClosedN 0 := (IsDefEqB.closedN hcl (hLhs.to_hasTypeB hcl)).1
  have hclR : (df.rhs.instL ls).ClosedN 0 := (IsDefEqB.closedN hcl (hRhs.to_hasTypeB hcl)).1
  have hRelL : ∀ Δ, gSpineSyn H bud env U v M [] (df.type.instL ls) Δ [] ∧
      gEffRel H bud env U v (gEval H bud env U v M [] (df.type.instL ls))
        (gEval H bud env U v M [] (df.lhs.instL ls)) Δ (df.lhs.instL ls) ∧
      (∀ A0 B0, df.lhs.instL ls = .forallE A0 B0 →
        gSpineSyn H bud env U v M [] (df.lhs.instL ls) Δ []) := fun Δ => by
    have h1 := hasTypeBPure_sound_rel H bud env U v hcl hvPos hOk hLhs (Δ := Δ) .nil
    simpa [instSub_closed hclL] using h1
  have hRelR : ∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] (df.type.instL ls))
        (gEval H bud env U v M [] (df.rhs.instL ls)) Δ (df.rhs.instL ls) ∧
      (∀ A0 B0, df.rhs.instL ls = .forallE A0 B0 →
        gSpineSyn H bud env U v M [] (df.rhs.instL ls) Δ []) := fun Δ => by
    have h1 := hasTypeBPure_sound_rel H bud env U v hcl hvPos hOk hRhs (Δ := Δ) .nil
    exact ⟨by simpa [instSub_closed hclR] using h1.2.1, h1.2.2⟩
  exact ⟨hEvEq, ⟨uT, hwuT, hBuT, hTyMem⟩, hGTTy, hLhsMem,
    fun l hwl hBl hm => ⟨hLhsGT l hwl hBl hm, hRhsGT l hwl hBl (hEvEq ▸ hm)⟩,
    fun A B heq Δ => (hRelL Δ).2.2 A B heq,
    fun A B heq Δ => (hRelR Δ).2 A B heq,
    fun Δ => (hRelL Δ).1,
    fun Δ => (hRelL Δ).2.1,
    fun Δ => hEvEq ▸ (hRelR Δ).1⟩

/-- 1-shot discharge of type conjuncts `(1, 2, 4)` of `GConstOkAt` from `HasTypeBPure` on
`ty : .sort uT`. -/
theorem gConst_ty_ok_of_pure {M : VName → List VLevel → H.Val}
    {Pconst : VName → List VLevel → Prop} {ty : VExpr} {uT : VLevel}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hOk : ∀ {c ci ls'}, env.constants c = some ci → ls'.length = ci.uvars →
      (∀ l ∈ ls', l.WF U) → bud.okConst c (ls'.map (VLevel.eval v)) → Pconst c ls' →
      GConstOkAt H bud env U v M c ci ls')
    (hwuT : uT.WF U) (hBuT : InBound (uT.eval v))
    (hTy : HasTypeBPure H bud env U v M Pconst [] ty (.sort uT)) :
    (∃ u, u.WF U ∧ InBound (u.eval v) ∧
      H.mem (gEval H bud env U v M [] ty) (gSortCar H bud env U v u)) ∧
    GTypeSem H bud env U v M [] ty ∧
    (∀ Δ, gSpineSyn H bud env U v M [] ty Δ []) := by
  obtain ⟨_, _, hTyMem, hTyGT⟩ := hasTypeBPure_sound_sem H bud env U v hcl hvPos hOk hTy .nil
  rw [gEval, gEffCar_gSort H bud env U v hwuT hBuT] at hTyMem
  refine ⟨⟨uT, hwuT, hBuT, hTyMem⟩, hTyGT uT hwuT hBuT hTyMem, fun Δ => ?_⟩
  have hclTy : ty.ClosedN 0 := (IsDefEqB.closedN hcl (hTy.to_hasTypeB hcl)).1
  obtain ⟨_, hRel, hForall⟩ := hasTypeBPure_sound_rel H bud env U v hcl hvPos hOk hTy (Δ := Δ) .nil
  rw [gEval, gEffRel_gSort H bud env U v hwuT hBuT hTyMem] at hRel
  cases hEq : ty with
  | forallE A0 B0 => subst hEq; exact hForall A0 B0 rfl
  | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ =>
    simp only [gSpineSyn, ← hEq]; exact hRel

/-- 1-shot `GConstOkAt` for a non-recursive monomorphic definition `def c : ty := val`! -/
theorem gDefn_const_ok_of_pure {M : VName → List VLevel → H.Val}
    {Pconst : VName → List VLevel → Prop} {c : VName} {ty val : VExpr} {uT : VLevel}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hOk : ∀ {c' ci ls'}, env.constants c' = some ci → ls'.length = ci.uvars →
      (∀ l ∈ ls', l.WF U) → bud.okConst c' (ls'.map (VLevel.eval v)) → Pconst c' ls' →
      GConstOkAt H bud env U v M c' ci ls')
    (hwuT : uT.WF U) (hBuT : InBound (uT.eval v))
    (hInstTy : ty.instL [] = ty) (hInstVal : val.instL [] = val)
    (hTy : HasTypeBPure H bud env U v M Pconst [] ty (.sort uT))
    (hVal : HasTypeBPure H bud env U v M Pconst [] val ty)
    (hMc : M c [] = gEval H bud env U v M [] val)
    (hDf : env.defeqs ⟨0, .const c [], val, ty⟩)
    (hokDf : bud.okDefEq ⟨0, .const c [], val, ty⟩ []) :
    GConstOkAt H bud env U v M c ⟨0, ty⟩ [] := by
  have hclTy : ty.ClosedN 0 := (IsDefEqB.closedN hcl (hTy.to_hasTypeB hcl)).1
  have hclVal : val.ClosedN 0 := (IsDefEqB.closedN hcl (hVal.to_hasTypeB hcl)).1
  obtain ⟨⟨u, hwu, hBu, hTyMem⟩, hGTTy, hSpTy⟩ :=
    gConst_ty_ok_of_pure H bud env U v hcl hvPos hOk hwuT hBuT hTy
  obtain ⟨_, _, hValMem, _⟩ := hasTypeBPure_sound_sem H bud env U v hcl hvPos hOk hVal .nil
  refine ⟨⟨u, hwu, hBu, hInstTy.symm ▸ hTyMem⟩, hInstTy.symm ▸ hGTTy,
    by rw [hInstTy, hMc]; exact hValMem, fun Δ => by rw [hInstTy]; exact hSpTy Δ, fun Δ => ?_⟩
  rw [hInstTy, hMc]
  have hRelVal := (hasTypeBPure_sound_rel H bud env U v hcl hvPos hOk hVal (Δ := Δ) .nil).2.1
  rw [instSub_closed hclVal] at hRelVal
  have hSynTy := gSpineSyn_of_isGType H bud env U v M
    (isGType_of_mem_gSortCar H bud env U v hBu hTyMem) (hSpTy Δ)
  rw [instSub_closed hclTy] at hSynTy
  have hExtra : IsDefEqB InBound bud env U v Δ (.const c []) val ty := by
    simpa [VExpr.instL, hInstVal, hInstTy] using
      IsDefEqB.extra (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v) (Γ := Δ)
        (ls := []) hDf rfl (fun _ h => nomatch h) hokDf
  exact gEffRel_of_defeq_of_mem H bud env U v hBu hTyMem hValMem hRelVal hSynTy (.symm hExtra)

end HelpersSec

/-! ## 3. Glued `False` & `False.rec.{l}` (`vFalseDecl`) -/

@[expose] def gFalseTagP : List VExpr → VExpr → Prop :=
  fun Δ e => Δ = [] ∧ e = .const vNameFalse []

@[expose] def gFalseSynP (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv) (U : Nat)
    (v : Nat → Nat) : List VExpr → VExpr → Prop :=
  fun Δ T => TyEqGen InBound bud env U v .zero Δ T (.const vNameFalse [])

section GFalseSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) (env : Spec.VEnv)
variable (U : Nat) (v : Nat → Nat)

/-- Glued semantic `False : Prop` in `gSortCar .zero` (inside `gPropPool .zero ∈ H.U 1`). -/
@[expose] noncomputable def gFalseType : H.Val :=
  gPropType H bud env U v gFalseTagP (gFalseSynP InBound bud env U v)

theorem gFalseSynP_isTySyn (hcl : env.Closed) :
    IsTySyn InBound bud env U v .zero (gFalseSynP InBound bud env U v) :=
  ⟨fun _ _ h => h.refl_l,
   fun _ _ _ h => by simpa [gFalseSynP, VExpr.liftN] using h.weakenN hcl,
   fun _ _ _ hcc h => h.ctxConvB hcl hcc,
   fun _ _ _ h1 h2 => .trans h1 h2.symm,
   fun _ _ _ h1 h12 => .trans h12.symm h1⟩

theorem gFalseSynP_self (hcF : env.constants vNameFalse = some ⟨0, .sort .zero⟩)
    (hokF : bud.okConst vNameFalse []) (Δ : List VExpr) :
    gFalseSynP InBound bud env U v Δ (.const vNameFalse []) :=
  .base ⟨.zero, trivial, VLevel.equiv_refl _,
    .constDF hcF rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokF⟩

theorem gFalseType_mem_gSortCar (hcl : env.Closed) :
    IsGTypeAt H bud env U v .zero (gFalseType H bud env U v) ∧
    H.mem (gFalseType H bud env U v) (gSortCar H bud env U v .zero) :=
  gPropType_mem_gSortCar H bud env U v hcl (gFalseSynP_isTySyn bud env U v hcl)

theorem gFalse_const_ok {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcF : env.constants vNameFalse = some ⟨0, .sort .zero⟩)
    (hokF : bud.okConst vNameFalse [])
    (hMF : M vNameFalse [] = gFalseType H bud env U v) :
    GConstOkAt H bud env U v M vNameFalse ⟨0, .sort .zero⟩ [] := by
  have hFMem := (gFalseType_mem_gSortCar H bud env U v hcl).2
  have hS1 := (isGTypeAt_gSort H bud env U v hcl hvPos (l := .zero) trivial H.inBound_one).2
  refine ⟨⟨.succ .zero, trivial, H.inBound_one,
      by simpa [VExpr.instL, VLevel.inst, gEval] using hS1⟩,
    ⟨trivial, H.inBound_zero⟩, ?_, fun Δ => ?_, fun Δ => ?_⟩
  · simp only [VExpr.instL, VLevel.inst, gEval, hMF,
      gEffCar_gSort H bud env U v (l := .zero) trivial H.inBound_zero]
    exact hFMem
  · simp only [VExpr.instL, VLevel.inst, gSpineSyn, gEval, vExprInstSub]
    unfold gSort; dsimp only; rw [gSyn_gType, decKSet_encKSet]
    exact gSortSyn_self InBound bud env U v (l := .zero) trivial Δ
  · simp only [VExpr.instL, VLevel.inst, gEval, hMF,
      gEffRel_gSort H bud env U v (l := .zero) trivial H.inBound_zero hFMem]
    unfold gFalseType gPropType; dsimp only; rw [gSyn_gType, decKSet_encKSet]
    exact gFalseSynP_self bud env U v hcF hokF Δ

/-- Neutral syntactic term set for `False.rec.{l} em et`. -/
@[expose] def falseRecNeutSyn (l : VLevel) (mot t : H.Val) (Δ : List VExpr) (e : VExpr) : Prop :=
  let F := gFalseType H bud env U v
  let S0 := gPi H bud env U v F (fun _ => gSort H bud env U v l)
  ∃ em et T,
    gEffRel H bud env U v S0 mot Δ em ∧
    gEffRel H bud env U v F t Δ et ∧
    decKSet H (gSyn H (gApp H mot t)) Δ T ∧
    IsDefEqB InBound bud env U v Δ e (.app (.app (.const vNameFalse.mkRec [l]) em) et) T

/-- Glued semantic `False.rec.{l}` via neutral reflection `gEffRefl`. -/
@[expose] noncomputable def gFalseRecVal (l : VLevel) : H.Val :=
  let F := gFalseType H bud env U v
  let S0 := gPi H bud env U v F (fun _ => gSort H bud env U v l)
  gLam H bud env U v S0 fun mot =>
    gLam H bud env U v F fun t =>
      gEffRefl H bud env U v (gApp H mot t)
        (encKSet H (falseRecNeutSyn H bud env U v l mot t))

private theorem gFalse_mot_aux (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcF : env.constants vNameFalse = some ⟨0, .sort .zero⟩)
    (hokF : bud.okConst vNameFalse [])
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1)) :
    let F := gFalseType H bud env U v
    let S0 := gPi H bud env U v F (fun _ => gSort H bud env U v l)
    H.mem S0 (gSortCar H bud env U v (.imax .zero (.succ l))) ∧
    (∀ Δ, decKSet H (gSyn H S0) Δ (.forallE (.const vNameFalse []) (.sort l))) ∧
    (∀ {mot t}, H.mem mot (gEffCar H bud env U v S0) → H.mem t (gEffCar H bud env U v F) →
      H.mem (gApp H mot t) (gSortCar H bud env U v l)) ∧
    (∀ {mot Δ em}, H.mem mot (gEffCar H bud env U v S0) →
      gEffRel H bud env U v S0 mot Δ em →
      HasTypeB InBound bud env U v Δ em (.forallE (.const vNameFalse []) (.sort l)) ∧
      (∀ {em2}, gEffRel H bud env U v S0 mot Δ em2 →
        IsDefEqB InBound bud env U v Δ em em2 (.forallE (.const vNameFalse []) (.sort l))) ∧
      (∀ {t et}, H.mem t (gEffCar H bud env U v F) → gEffRel H bud env U v F t Δ et →
        decKSet H (gSyn H (gApp H mot t)) Δ (.app em et))) := by
  intro F S0
  have hBl := H.inBound_down (Nat.le_succ _) hBs
  have hBim0 : InBound ((VLevel.imax .zero (.succ l)).eval v) :=
    inBound_imax H (u := .zero) H.inBound_zero hBs
  have hFM := (gFalseType_mem_gSortCar H bud env U v hcl).2
  have hSM := (isGTypeAt_gSort H bud env U v hcl hvPos hwl hBs).2
  have hS0M := (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .zero) (w := .succ l)
    trivial hwl H.inBound_zero hBs hFM (fun _ _ => hSM)).2
  have hS0Syn : ∀ Δ, decKSet H (gSyn H S0) Δ (.forallE (.const vNameFalse []) (.sort l)) := by
    intro Δ; rw [gSyn_gPi]; unfold gPiSyn; rw [decKSet_encKSet]
    refine ⟨.const vNameFalse [], .sort l, .imax .zero (.succ l), ?_, ?_, ?_,
      .base ⟨.imax .zero (.succ l), ⟨trivial, hwl⟩, VLevel.equiv_refl _,
        .forallEDF H.inBound_zero hBs
          (.constDF hcF rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokF)
          (.sortDF hwl hwl (VLevel.equiv_refl l) hBs)⟩⟩
    · unfold F gFalseType gPropType; dsimp only; rw [gSyn_gType, decKSet_encKSet]
      exact gFalseSynP_self bud env U v hcF hokF Δ
    · unfold gPiBodySyn; rw [decKSet_encKSet]
      intro _ Δ' _ _ _ _ _; unfold gSort; dsimp only; rw [gSyn_gType, decKSet_encKSet]
      exact gSortSyn_self InBound bud env U v hwl Δ'
    · unfold gPiLvl; rw [decLvlSet_encLvlSet]
      refine ⟨.zero, .succ l, ?_, fun _ _ => ?_, VLevel.equiv_refl _⟩
      · unfold F gFalseType gPropType; dsimp only; rw [gLvl_gType, decLvlSet_encLvlSet]
        exact VLevel.equiv_refl _
      · unfold gSort; dsimp only; rw [gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
  have hAppM : ∀ {mot t}, H.mem mot (gEffCar H bud env U v S0) → H.mem t (gEffCar H bud env U v F) →
      H.mem (gApp H mot t) (gSortCar H bud env U v l) := fun {mot t} hm ht => by
    have h1 := gApp_mem_gPi H bud env U v hcl hvPos (u := .zero) (w := .succ l)
      trivial hwl H.inBound_zero hBs hFM (fun _ _ => hSM) hm ht
    rwa [gEffCar_gSort H bud env U v hwl hBl] at h1
  refine ⟨hS0M, hS0Syn, fun hm ht => hAppM hm ht, fun {mot Δ em} hm hRm =>
    ⟨gEffRel_hasType_of_mem H bud env U v hBim0 hS0M hm hRm (hS0Syn Δ),
     fun hRm2 => gEffRel_defeq_of_mem H bud env U v hBim0 hS0M hm hRm hRm2 (hS0Syn Δ),
     fun {t et} ht hRt => by
       have hEl := gEffRel_gPi_elim H bud env U v hcl hvPos (u := .zero) (w := .succ l)
         trivial hwl H.inBound_zero hBs hFM (fun _ _ => hSM) hm ht hRm hRt
       rwa [gEffRel_gSort H bud env U v hwl hBl (hAppM hm ht)] at hEl⟩⟩

private theorem gFalseRec_app_isDefEqB (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcF : env.constants vNameFalse = some ⟨0, .sort .zero⟩)
    (hcR : env.constants vNameFalse.mkRec = some ⟨1, falseRecTyK⟩)
    (hokF : bud.okConst vNameFalse [])
    {l1 l2 : VLevel} (hw1 : l1.WF U) (hw2 : l2.WF U) (heq : l1.Equiv l2)
    (hBs : InBound (l1.eval v + 1)) (hokR : bud.okConst vNameFalse.mkRec [l1.eval v])
    {mot t : H.Val} {Δ : List VExpr} {em1 em2 et1 et2 T : VExpr}
    (hmot : H.mem mot (gEffCar H bud env U v
      (gPi H bud env U v (gFalseType H bud env U v) fun _ => gSort H bud env U v l1)))
    (ht : H.mem t (gEffCar H bud env U v (gFalseType H bud env U v)))
    (hRm1 : gEffRel H bud env U v
      (gPi H bud env U v (gFalseType H bud env U v) fun _ => gSort H bud env U v l1) mot Δ em1)
    (hRm2 : gEffRel H bud env U v
      (gPi H bud env U v (gFalseType H bud env U v) fun _ => gSort H bud env U v l1) mot Δ em2)
    (hRt1 : gEffRel H bud env U v (gFalseType H bud env U v) t Δ et1)
    (hRt2 : gEffRel H bud env U v (gFalseType H bud env U v) t Δ et2)
    (hTS : decKSet H (gSyn H (gApp H mot t)) Δ T) :
    IsDefEqB InBound bud env U v Δ
      (.app (.app (.const vNameFalse.mkRec [l1]) em1) et1)
      (.app (.app (.const vNameFalse.mkRec [l2]) em2) et2) T := by
  have hBl1 := H.inBound_down (Nat.le_succ _) hBs
  have hFM := (gFalseType_mem_gSortCar H bud env U v hcl).2
  have hFSyn : decKSet H (gSyn H (gFalseType H bud env U v)) Δ (.const vNameFalse []) := by
    unfold gFalseType gPropType; dsimp only; rw [gSyn_gType, decKSet_encKSet]
    exact gFalseSynP_self bud env U v hcF hokF Δ
  obtain ⟨_, _, hAppM, hMot⟩ := gFalse_mot_aux H bud env U v hcl hvPos hcF hokF hw1 hBs
  have hEm12 := (hMot hmot hRm1).2.1 hRm2
  have hEt12 :=
    gEffRel_defeq_of_mem H bud env U v (l := .zero) H.inBound_zero hFM ht hRt1 hRt2 hFSyn
  have hRecDF : IsDefEqB InBound bud env U v Δ
      (.const vNameFalse.mkRec [l1]) (.const vNameFalse.mkRec [l2]) (falseRecTyK.instL [l1]) :=
    .constDF hcR rfl rfl (fun _ h => by simp at h; exact h ▸ hw1)
      (fun _ h => by simp at h; exact h ▸ hw2) (.cons heq .nil) (by simpa using hokR)
  have hTyEq : falseRecTyK.instL [l1] =
      .forallE (.forallE (.const vNameFalse []) (.sort l1))
        (.forallE (.const vNameFalse []) (.app (.bvar 1) (.bvar 0))) := by
    simp [falseRecTyK, VExpr.instL, VLevel.inst]
  rw [hTyEq] at hRecDF
  have hA1 := IsDefEqB.appDF hRecDF hEm12
  simp [VExpr.inst] at hA1
  have hA2 := IsDefEqB.appDF hA1 hEt12
  simp [VExpr.inst, VExpr.liftN_zero, VExpr.inst_liftN] at hA2
  exact (gSyn_tyEqGen_of_mem H bud env U v (hAppM hmot ht)
    ((hMot hmot hRm1).2.2 ht hRt1) hTS).transfer_isDefEqB hBl1 hA2

theorem gFalseRecVal_congr (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcF : env.constants vNameFalse = some ⟨0, .sort .zero⟩)
    (hcR : env.constants vNameFalse.mkRec = some ⟨1, falseRecTyK⟩)
    (hokF : bud.okConst vNameFalse [])
    {l1 l2 : VLevel} (hw1 : l1.WF U) (hw2 : l2.WF U) (heq : l1.Equiv l2)
    (hBs : InBound (l1.eval v + 1)) (hokR : bud.okConst vNameFalse.mkRec [l1.eval v]) :
    gFalseRecVal H bud env U v l1 = gFalseRecVal H bud env U v l2 := by
  have hBl1 := H.inBound_down (Nat.le_succ _) hBs
  have hS_eq := gSort_congr_lvl H bud env U v hw1 hw2 heq hBl1
  unfold gFalseRecVal; simp only [hS_eq]
  refine gLam_congr H bud env U v fun mot hmot => gLam_congr H bud env U v fun t ht => ?_
  congr 1; apply encKSet_ext; intro Δ e
  have hmot1 : H.mem mot (gEffCar H bud env U v
      (gPi H bud env U v (gFalseType H bud env U v) fun _ => gSort H bud env U v l1)) := by
    simpa only [hS_eq] using hmot
  constructor
  · rintro ⟨em, et, T, hm, hrt, hT, he⟩
    exact ⟨em, et, T, by simpa only [hS_eq] using hm, hrt, hT,
      .trans he (gFalseRec_app_isDefEqB H bud env U v hcl hvPos hcF hcR hokF hw1 hw2 heq hBs hokR
        hmot1 ht hm hm hrt hrt hT)⟩
  · rintro ⟨em, et, T, hm, hrt, hT, he⟩
    have hm1 : gEffRel H bud env U v
        (gPi H bud env U v (gFalseType H bud env U v) fun _ => gSort H bud env U v l1)
        mot Δ em := by simpa only [hS_eq] using hm
    exact ⟨em, et, T, hm1, hrt, hT,
      .trans he (.symm (gFalseRec_app_isDefEqB H bud env U v hcl hvPos hcF hcR hokF hw1 hw2 heq
        hBs hokR hmot1 ht hm1 hm1 hrt hrt hT))⟩

theorem gFalseRec_const_ok {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcF : env.constants vNameFalse = some ⟨0, .sort .zero⟩)
    (hcR : env.constants vNameFalse.mkRec = some ⟨1, falseRecTyK⟩)
    (hokF : bud.okConst vNameFalse [])
    (hMF : M vNameFalse [] = gFalseType H bud env U v)
    {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1))
    (hokR : bud.okConst vNameFalse.mkRec [l.eval v])
    (hMR : M vNameFalse.mkRec [l] = gFalseRecVal H bud env U v l) :
    GConstOkAt H bud env U v M vNameFalse.mkRec ⟨1, falseRecTyK⟩ [l] := by
  have hBl := H.inBound_down (Nat.le_succ _) hBs
  have hBim0 : InBound ((VLevel.imax .zero (.succ l)).eval v) :=
    inBound_imax H (u := .zero) H.inBound_zero hBs
  have hBim1 : InBound ((VLevel.imax .zero l).eval v) :=
    inBound_imax H (u := .zero) H.inBound_zero hBl
  have hBim2 : InBound ((VLevel.imax (.imax .zero (.succ l)) (.imax .zero l)).eval v) :=
    inBound_imax H hBim0 hBim1
  have hTyEq : falseRecTyK.instL [l] =
      .forallE (.forallE (.const vNameFalse []) (.sort l))
        (.forallE (.const vNameFalse []) (.app (.bvar 1) (.bvar 0))) := by
    simp [falseRecTyK, VExpr.instL, VLevel.inst]
  have hPureTy : HasTypeBPure H bud env U v M (fun c ls => c = vNameFalse ∧ ls = []) []
      (falseRecTyK.instL [l]) (.sort (.imax (.imax .zero (.succ l)) (.imax .zero l))) := by
    rw [hTyEq]
    have hF : ∀ Γ, HasTypeBPure H bud env U v M (fun c ls => c = vNameFalse ∧ ls = []) Γ
        (.const vNameFalse []) (.sort .zero) := fun _ =>
      .const hcF rfl (fun _ h => nomatch h) hokF ⟨rfl, rfl⟩
    refine .forallE (u := .imax .zero (.succ l)) (w := .imax .zero l)
      ⟨trivial, hwl⟩ ⟨trivial, hwl⟩ hBim0 hBim1
      (.forallE (u := .zero) (w := .succ l) trivial hwl H.inBound_zero hBs (hF _) (.sort hwl hBs))
      (.forallE (u := .zero) (w := l) trivial hwl H.inBound_zero hBl (hF _)
        (by
          have hApp : HasTypeBPure H bud env U v M (fun c ls => c = vNameFalse ∧ ls = [])
              [.const vNameFalse [], .forallE (.const vNameFalse []) (.sort l)]
              (.app (.bvar 1) (.bvar 0)) ((VExpr.sort l).inst (.bvar 0) 0) :=
            .app (.bvar (.succ .zero)) (.bvar .zero)
          simpa [VExpr.inst] using hApp))
  have hOkF : ∀ {c ci ls'}, env.constants c = some ci → ls'.length = ci.uvars →
      (∀ l' ∈ ls', l'.WF U) → bud.okConst c (ls'.map (VLevel.eval v)) →
      (c = vNameFalse ∧ ls' = []) → GConstOkAt H bud env U v M c ci ls' := by
    rintro c ci ls' hc _ _ _ ⟨rfl, rfl⟩
    rw [hcF] at hc; injection hc with hci; subst hci
    exact gFalse_const_ok H bud env U v hcl hvPos hcF hokF hMF
  obtain ⟨hTySort, hGTTy, hSpTy⟩ := gConst_ty_ok_of_pure H bud env U v
    (uT := .imax (.imax .zero (.succ l)) (.imax .zero l)) hcl hvPos hOkF
    ⟨⟨trivial, hwl⟩, ⟨trivial, hwl⟩⟩ hBim2 hPureTy
  have hFM := (gFalseType_mem_gSortCar H bud env U v hcl).2
  obtain ⟨hS0M, hS0Syn, hAppM, hMot⟩ := gFalse_mot_aux H bud env U v hcl hvPos hcF hokF hwl hBs
  have hEvTy : gEval H bud env U v M [] (falseRecTyK.instL [l]) =
      gPi H bud env U v
        (gPi H bud env U v (gFalseType H bud env U v) fun _ => gSort H bud env U v l)
        fun mot => gPi H bud env U v (gFalseType H bud env U v) fun t => gApp H mot t := by
    rw [hTyEq]; simp [gEval, hMF]
  have hPi1M : ∀ mot, H.mem mot (gEffCar H bud env U v
      (gPi H bud env U v (gFalseType H bud env U v) fun _ => gSort H bud env U v l)) →
      H.mem (gPi H bud env U v (gFalseType H bud env U v) fun t => gApp H mot t)
        (gSortCar H bud env U v (.imax .zero l)) := fun mot hmot =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .zero) (w := l) trivial hwl
      H.inBound_zero hBl hFM (fun t ht => hAppM hmot ht)).2
  have hRecMem : H.mem (gFalseRecVal H bud env U v l)
      (gEffCar H bud env U v (gEval H bud env U v M [] (falseRecTyK.instL [l]))) := by
    rw [hEvTy]
    exact gLam_mem_gPi H bud env U v hcl hvPos (u := .imax .zero (.succ l)) (w := .imax .zero l)
      ⟨trivial, hwl⟩ ⟨trivial, hwl⟩ hBim0 hBim1 hS0M hPi1M fun mot hmot =>
        gLam_mem_gPi H bud env U v hcl hvPos (u := .zero) (w := l) trivial hwl H.inBound_zero hBl
          hFM (fun t ht => hAppM hmot ht) fun t _ =>
            gEffRefl_mem H bud env U v hcl hvPos (encKSet_mem_powerset H _)
  refine ⟨hTySort, hGTTy, hMR.symm ▸ hRecMem, hSpTy, fun Δ => ?_⟩
  rw [hMR, hEvTy]
  have hSyn0 : decKSet H (gPiSyn H bud env U v
      (gPi H bud env U v (gFalseType H bud env U v) fun _ => gSort H bud env U v l)
      fun mot => gPi H bud env U v (gFalseType H bud env U v) fun t => gApp H mot t) Δ
      (falseRecTyK.instL [l]) := by
    have h1 := gSpineSyn_of_isGType H bud env U v M
      (isGType_of_mem_gSortCar H bud env U v hTySort.choose_spec.2.1 hTySort.choose_spec.2.2)
      (hSpTy Δ)
    have hclTy : (falseRecTyK.instL [l]).ClosedN 0 :=
      (IsDefEqB.closedN hcl (hPureTy.to_hasTypeB hcl)).1
    rw [instSub_closed hclTy, hEvTy, gSyn_gPi] at h1; exact h1
  have hRecTy0 : ∀ Γ', HasTypeB InBound bud env U v Γ' (.const vNameFalse.mkRec [l])
      (falseRecTyK.instL [l]) := fun _ =>
    .constDF hcR rfl rfl (fun _ h => by simp at h; exact h ▸ hwl)
      (fun _ h => by simp at h; exact h ▸ hwl) (.cons (VLevel.equiv_refl _) .nil)
      (by simpa using hokR)
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .imax .zero (.succ l))
    (w := .imax .zero l) ⟨trivial, hwl⟩ ⟨trivial, hwl⟩ hBim0 hBim1
    hS0M hPi1M (hEvTy ▸ hRecMem) ⟨_, hSyn0, hRecTy0 Δ⟩ fun pre1 Δ1 mot em hcc1 hmot hRm => ?_
  have hApp1 : gApp H (gFalseRecVal H bud env U v l) mot =
      gLam H bud env U v (gFalseType H bud env U v) fun t =>
        gEffRefl H bud env U v (gApp H mot t) (encKSet H (falseRecNeutSyn H bud env U v l mot t)) :=
    gApp_gLam H bud env U v hmot
  rw [hApp1]
  have hSyn1 : decKSet H (gPiSyn H bud env U v (gFalseType H bud env U v) fun t => gApp H mot t)
      Δ1 (.forallE (.const vNameFalse []) (.app (em.liftN 1 0) (.bvar 0))) := by
    have hSp0 := hSpTy Δ1
    rw [hTyEq] at hSp0
    have hSp1 := hSp0.2.2 [] Δ1 mot em (.refl _) (by simpa [gEval, hMF] using hmot)
      (by simpa [gEval, hMF] using hRm)
    have hSp1' := gSpineSyn_of_isGType H bud env U v M
      (by
        simpa [gEval, hMF] using
          isGType_of_mem_gSortCar H bud env U v hBim1 (hPi1M mot hmot))
      hSp1
    simpa [gEval, hMF, gSyn_gPi, vExprInstSub] using hSp1'
  have hRecEm : HasTypeB InBound bud env U v Δ1 (.app (.const vNameFalse.mkRec [l]) em)
      (.forallE (.const vNameFalse []) (.app (em.liftN 1 0) (.bvar 0))) := by
    have h1 := IsDefEqB.appDF (hTyEq ▸ hRecTy0 Δ1) (hMot hmot hRm).1
    simpa [HasTypeB, VExpr.inst] using h1
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .zero) (w := l) trivial hwl
    H.inBound_zero hBl hFM (fun t ht => hAppM hmot ht)
    (gLam_mem_gPi H bud env U v hcl hvPos (u := .zero) (w := l) trivial hwl H.inBound_zero hBl hFM
      (fun t ht => hAppM hmot ht) fun t _ =>
        gEffRefl_mem H bud env U v hcl hvPos (encKSet_mem_powerset H _))
    ⟨_, hSyn1, by simpa [VExpr.liftN] using hRecEm⟩ fun pre2 Δ2 t et hcc2 ht hRt => ?_
  rw [gApp_gLam H bud env U v ht]
  have hRm2 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBim0 hS0M hmot hcc2 hRm
  have hTm : IsTmSyn InBound bud env U v (decKSet H (gSyn H (gApp H mot t)))
      (falseRecNeutSyn H bud env U v l mot t) := by
    obtain ⟨_, _, _, synM, _, _, _, _, hMeq, _, _, hTyM, _⟩ :=
      mem_gSortCar_isGTypeAt H bud env U v (hAppM hmot ht)
    have hSynEq : gSyn H (gApp H mot t) = synM := by rw [hMeq, gSyn_gType]
    refine ⟨fun Δ' e' ⟨_, _, T, _, _, hT, he⟩ => ⟨T, hT, IsDefEqB.refl_l he⟩,
      fun Δ' pre' e' ⟨em', et', T, hm', hrt', hT, he⟩ =>
        ⟨em'.liftN pre'.length 0, et'.liftN pre'.length 0, T.liftN pre'.length 0,
         gEffRel_weaken_ctxConv_aux H bud env U v hcl hBim0 hS0M hmot (.refl _) hm',
         gEffRel_weaken_ctxConv_aux H bud env U v hcl (l := .zero) H.inBound_zero hFM ht
           (.refl _) hrt',
         by rw [hSynEq] at hT ⊢; exact hTyM.2.1 Δ' pre' T hT,
         by simpa only [VExpr.liftN] using IsDefEqB.weakenN (Δ := pre') hcl he⟩,
      fun Δ1' Δ2' e' hcc' ⟨em', et', T, hm', hrt', hT, he⟩ =>
        ⟨em', et', T,
         by simpa [VExpr.liftN_zero] using
           gEffRel_weaken_ctxConv_aux H bud env U v hcl hBim0 hS0M hmot (pre := []) hcc' hm',
         by simpa [VExpr.liftN_zero] using
           gEffRel_weaken_ctxConv_aux H bud env U v hcl (l := .zero) H.inBound_zero hFM ht
             (pre := []) hcc' hrt',
         by rw [hSynEq] at hT ⊢; exact hTyM.2.2.1 Δ1' Δ2' T hcc' hT,
         isDefEqB_ctxConvB hcl hcc' he⟩,
      fun Δ' e1 e2 ⟨em1, et1, T1, hm1, hrt1, hT1, he1⟩ ⟨em2, et2, T2, hm2, hrt2, hT2, he2⟩
          A hA =>
        .trans
          ((gSyn_tyEqGen_of_mem H bud env U v (hAppM hmot ht) hT1 hA).transfer_isDefEqB hBl he1)
          (.trans (gFalseRec_app_isDefEqB H bud env U v hcl hvPos hcF hcR hokF hwl hwl
            (VLevel.equiv_refl _) hBs hokR hmot ht hm1 hm2 hrt1 hrt2 hA)
            (.symm ((gSyn_tyEqGen_of_mem H bud env U v (hAppM hmot ht) hT2 hA).transfer_isDefEqB
              hBl he2))),
      fun Δ' e1 e2 ⟨em', et', T, hm', hrt', hT, he1⟩ ⟨A, hA, h12⟩ =>
        ⟨em', et', T, hm', hrt', hT,
         .trans (.symm ((gSyn_tyEqGen_of_mem H bud env U v (hAppM hmot ht) hA hT).transfer_isDefEqB
           hBl h12)) he1⟩⟩
  have hP : falseRecNeutSyn H bud env U v l mot t Δ2
      (VExpr.app ((VExpr.app (.const vNameFalse.mkRec [l]) em).liftN pre2.length 0) et) := by
    refine ⟨em.liftN pre2.length 0, et, VExpr.app (em.liftN pre2.length 0) et, hRm2, hRt,
      (hMot hmot hRm2).2.2 ht hRt, ?_⟩
    simpa [VExpr.liftN] using gFalseRec_app_isDefEqB H bud env U v hcl hvPos hcF hcR hokF hwl hwl
      (VLevel.equiv_refl _) hBs hokR hmot ht hRm2 hRm2 hRt hRt ((hMot hmot hRm2).2.2 ht hRt)
  simpa [VExpr.liftN] using
    gEffRefl_rel_of_mem H bud env U v hBl (hAppM hmot ht) hTm hP

end GFalseSec

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 gTag3_mem_gTagPool0
#assert_std3 gEffRel_hasType_of_mem
#assert_std3 gEffRel_defeq_of_mem
#assert_std3 gEffRel_of_defeq_of_mem
#assert_std3 gEffRefl_rel_of_mem
#assert_std3 gSyn_tyEqGen_of_mem
#assert_std3 gPropType
#assert_std3 gPropType_ne_gSort
#assert_std3 gPropType_ne_gPi
#assert_std3 gPropType_tag_inj
#assert_std3 gPropType_ext
#assert_std3 gPropType_mem_gSortCar
#assert_std3 gEffCar_gPropType
#assert_std3 gEffRel_gPropType_iff
#assert_std3 GConstOkAt
#assert_std3 GDefEqOkAt
#assert_std3 HasTypeBPure
#assert_std3 HasTypeBPure.to_hasTypeB
#assert_std3 hasTypeBPure_sound_sem
#assert_std3 hasTypeBPure_sound_rel
#assert_std3 gDefEq_ok_of_pure
#assert_std3 gConst_ty_ok_of_pure
#assert_std3 gDefn_const_ok_of_pure
#assert_std3 gFalseTagP
#assert_std3 gFalseSynP
#assert_std3 gFalseType
#assert_std3 gFalseSynP_isTySyn
#assert_std3 gFalseSynP_self
#assert_std3 gFalseType_mem_gSortCar
#assert_std3 gFalse_const_ok
#assert_std3 falseRecNeutSyn
#assert_std3 gFalseRecVal
#assert_std3 gFalseRecVal_congr
#assert_std3 gFalseRec_const_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvPure
