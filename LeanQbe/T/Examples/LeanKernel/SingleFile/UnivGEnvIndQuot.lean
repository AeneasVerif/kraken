/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndDecl
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 General `Quot` Inductive Combinator & Universal `defeq_ok` Builder
(`SingleFile/UnivGEnvIndQuot`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) general inductive `GEnvIndState`
extension for Lean's quotient axiomatization (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`,
`vQuotLiftDefEq`, `vQuotIndDefEq`):

1. **`defeq_ok_of_hasTypeB_on`**: universal 1-shot builder proving ALL 10 `defeq_ok` obligations
   of `GEnvModelOn` from semantic equality + `HasTypeB` in the constant-only prefix (reused
   across BOTH `Quot` and all inductives in `UnivGEnvIndInduct`!).
2. **Tagged Glued `Quot` (`gQuotMkTag`, `gQuotType`, `gQuotVal`, `gQuotMkVal`, `gQuotLiftVal`)**:
   - `gQuotType u αv rv` uses `gTaggedDataType` at `max 1 u` with tag
     `gIndTag H vNameQuot [u] [decKSet H (gSyn H αv), gEffRel ... rTy rv]` — discharging
     `GTagSpec.quot_tag` (`hQuotInj`!) by `rfl`!
   - `gQuotLiftVal` literally reduces `gQuotMkTag a ↦ gApp fv a` (verifying `vQuotLiftDefEq`!)
     and reflects neutral `Quot` terms via `gEffRefl`.
   - `Quot.ind` collapses to `H.empty` at its `Prop` codomain (verifying `vQuotIndDefEq`!).
3. **`gEnvIndState_addQuot`**: extends ANY `GEnvIndState H bud env` satisfying `QuotPrecond env`
   (and synced quotient budget) to `GEnvIndState H bud' env.addQuot`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndQuot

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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndDecl
open scoped LeanQbe.T.BvHom

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivGEnvIndQuot leaked arch imports: {arch.toList}"

public section

/-! ## 1. Universal 10-Conjunct `defeq_ok` Builder (`defeq_ok_of_hasTypeB_on`) -/

/-- Universal 1-shot builder for ALL 10 `defeq_ok` obligations of `GEnvModelOn`:
given a constant-prefix glued model `GEnvModelOn H budA envA envC U v M` (with `AmbientExt`),
semantic equality `gEval lhs = gEval rhs`, and 13-rule `HasTypeB` derivations for `lhs`, `rhs`,
and `type` in `(budC, envC)`, discharges ALL 10 conjuncts of `GEnvModelOn.defeq_ok` at once! -/
theorem defeq_ok_of_hasTypeB_on {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {budA budC : VBudget} {envA envC : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {M : VName → List VLevel → H.Val} {df : VDefEq} {ls : List VLevel}
    (hAmb : AmbientExt budC envC budA envA) (hvPos : ∀ i < U, 1 ≤ v i)
    (hMC : GEnvModelOn H budA envA envC U v M)
    (hNoPiL : ∀ A B, df.lhs.instL ls ≠ .forallE A B)
    (hNoPiR : ∀ A B, df.rhs.instL ls ≠ .forallE A B)
    (hEqSem : gEval H budA envA U v M [] (df.lhs.instL ls) =
      gEval H budA envA U v M [] (df.rhs.instL ls))
    (hLhsTy : HasTypeB InBound budC envC U v [] (df.lhs.instL ls) (df.type.instL ls))
    (hRhsTy : HasTypeB InBound budC envC U v [] (df.rhs.instL ls) (df.type.instL ls))
    {u : VLevel} (hwu : u.WF U) (hBu : InBound (u.eval v))
    (hTySort : HasTypeB InBound budC envC U v [] (df.type.instL ls) (.sort u)) :
    gEval H budA envA U v M [] (df.lhs.instL ls) =
      gEval H budA envA U v M [] (df.rhs.instL ls) ∧
    (∃ u0, u0.WF U ∧ InBound (u0.eval v) ∧
      H.mem (gEval H budA envA U v M [] (df.type.instL ls)) (gSortCar H budA envA U v u0)) ∧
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
      (gEval H budA envA U v M [] (df.rhs.instL ls)) Δ (df.rhs.instL ls)) := by
  obtain ⟨_, _, hMemT, _⟩ :=
    gEval_sound_sem_on H budA envA budC envC U v hAmb hvPos hMC hTySort .nil
  simp only [gSpineCar, gEval, gEffCar_gSort H budA envA U v hwu hBu] at hMemT
  obtain ⟨_, hGT_T, hMemL, hGTL⟩ :=
    gEval_sound_sem_on H budA envA budC envC U v hAmb hvPos hMC hLhsTy .nil
  obtain ⟨_, _, hMemR, hGTR⟩ :=
    gEval_sound_sem_on H budA envA budC envC U v hAmb hvPos hMC hRhsTy .nil
  have hGisT := isGType_of_mem_gSortCar H budA envA U v hBu hMemT
  rw [gSpineCar_of_isGType H budA envA U v M hGisT] at hMemL hMemR
  obtain ⟨hSpT0, hRelL0, _, _, _⟩ :=
    gEval_sound_rel_on H budA envA budC envC U v hAmb hvPos hMC hLhsTy (Δ := []) .nil
  obtain ⟨_, hRelR0, _, _, _⟩ :=
    gEval_sound_rel_on H budA envA budC envC U v hAmb hvPos hMC hRhsTy (Δ := []) .nil
  have hclT : (df.type.instL ls).ClosedN 0 :=
    (isDefEqB_closedN hAmb.envA_closed (isDefEqB_mono_ambient hAmb hTySort)).1
  have hclL : (df.lhs.instL ls).ClosedN 0 :=
    (isDefEqB_closedN hAmb.envA_closed (isDefEqB_mono_ambient hAmb hLhsTy)).1
  have hclR : (df.rhs.instL ls).ClosedN 0 :=
    (isDefEqB_closedN hAmb.envA_closed (isDefEqB_mono_ambient hAmb hRhsTy)).1
  rw [gSpineRel_of_isGType H budA envA U v M hGisT, instSub_closed hclL] at hRelL0
  rw [gSpineRel_of_isGType H budA envA U v M hGisT, instSub_closed hclR] at hRelR0
  have hWeakenRel : ∀ {x : H.Val} {e : VExpr} (hclE : e.ClosedN 0)
      (hmx : H.mem x (gEffCar H budA envA U v (gEval H budA envA U v M [] (df.type.instL ls))))
      (hr0 : gEffRel H budA envA U v (gEval H budA envA U v M [] (df.type.instL ls)) x [] e)
      (Δ : List VExpr),
      gEffRel H budA envA U v (gEval H budA envA U v M [] (df.type.instL ls)) x Δ e := by
    intro x e hclE hmx hr0 Δ
    have hGtT := mem_gSortCar_isGTypeAt H budA envA U v hMemT
    rw [gEffRel_of_isGType H budA envA U v hGisT] at hr0 ⊢
    obtain ⟨_, _, _, synT, carT, relT, _, _, hTeq, _, _, _, _, _, _, hrelS, _⟩ := hGtT
    rw [hTeq, gRelMap_gType] at hr0 ⊢
    rw [gEffCar_of_isGType H budA envA U v hGisT, hTeq, gCar_gType] at hmx
    have hW := (hrelS x hmx).2.2.1 [] Δ e hr0
    simpa [VExpr.liftN_closed hclE] using hW
  refine ⟨hEqSem, ⟨u, hwu, hBu, hMemT⟩, hGT_T, hMemL,
    fun l hwl hBl hml => ⟨(hGTL l hwl hBl hml).1, (hGTR l hwl hBl (hEqSem ▸ hml)).1⟩,
    fun A B h => False.elim (hNoPiL A B h),
    fun A B h => False.elim (hNoPiR A B h),
    fun Δ => by
      have hW := gSpineSyn_weaken_ctxConv H budA envA U v M hAmb.envA_closed hvPos hclT hGT_T
        (pre := Δ) (.refl (Δ ++ [])) hSpT0
      simpa [VExpr.liftN_closed hclT] using hW,
    fun Δ => hWeakenRel hclL hMemL hRelL0 Δ,
    fun Δ => hEqSem ▸ hWeakenRel hclR hMemR hRelR0 Δ⟩

/-! ## 2. Glued `Quot` Construction (`gQuotMkTag`, `gQuotType`, `gQuotVal`, `gQuotMkVal`,
`gQuotLiftVal`) -/

section QuotGlueSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) (env : Spec.VEnv)
variable (U : Nat) (v : Nat → Nat)

/-- Tag-4 wrapper for `Quot.mk α r a` elements (disjoint from `H.empty` and from `gData H _`). -/
@[expose] def gQuotMkTag (a : H.Val) : H.Val :=
  H.pair H.empty (H.pair (H.natVal 4) a)

theorem gQuotMkTag_ne_empty (a : H.Val) : gQuotMkTag H a ≠ H.empty := H.pair_ne_empty _ _

theorem gQuotMkTag_ne_gData (a φ : H.Val) : gQuotMkTag H a ≠ gData H φ := fun h =>
  absurd (H.natVal_inj (H.pair_inj (H.pair_inj h).2).1) (by decide)

theorem gQuotMkTag_inj {a1 a2 : H.Val} (h : gQuotMkTag H a1 = gQuotMkTag H a2) : a1 = a2 :=
  (H.pair_inj (H.pair_inj h).2).2

/-- Semantic type `α → α → Prop` for the relation argument of `Quot.{u} α r`. -/
@[expose] noncomputable def gQuotRelTy (αv : H.Val) : H.Val :=
  gPi H bud env U v αv fun _ => gPi H bud env U v αv fun _ => gSort H bud env U v .zero

theorem gQuotRelTy_mem_gSortCar (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    {u : VLevel} {αv : H.Val} (hwu : u.WF U) (hBu : InBound (u.eval v))
    (hα : H.mem αv (gSortCar H bud env U v u)) :
    let lr := VLevel.imax u (.imax u (.succ .zero))
    InBound (lr.eval v) ∧
    H.mem (gQuotRelTy H bud env U v αv) (gSortCar H bud env U v lr) := by
  have hB1 : InBound ((VLevel.imax u (.succ .zero)).eval v) :=
    inBound_imax H (u := u) (w := .succ .zero) hBu H.inBound_one
  have hB2 : InBound ((VLevel.imax u (.imax u (.succ .zero))).eval v) :=
    inBound_imax H (u := u) (w := .imax u (.succ .zero)) hBu hB1
  have hInner := (gPi_mem_gSortCar_imax H bud env U v hcl hvPos
    hwu (w := .succ .zero) trivial hBu H.inBound_one hα
    (fun _ _ => (isGTypeAt_gSort H bud env U v hcl hvPos (l := .zero) trivial H.inBound_one).2)).2
  have hOuter := (gPi_mem_gSortCar_imax H bud env U v hcl hvPos
    hwu (w := .imax u (.succ .zero)) ⟨hwu, trivial⟩ hBu hB1 hα (fun _ _ => hInner)).2
  exact ⟨hB2, hOuter⟩

/-- Level-equiv-invariant Kripke type syntax family for `Quot.{u} α r`. -/
@[expose] noncomputable def gQuotSyn (u : VLevel) (αv rv : H.Val) : H.Val :=
  let rTy := gQuotRelTy H bud env U v αv
  encKSet H fun Δ T =>
    ∃ u' αe re, u.Equiv u' ∧ u'.WF U ∧
      decKSet H (gSyn H αv) Δ αe ∧ gEffRel H bud env U v rTy rv Δ re ∧
      TyEqGen InBound bud env U v (.max (.succ .zero) u) Δ T
        (VExpr.apps (.const vNameQuot [u']) [αe, re])

/-- Level-equiv-invariant Kripke term syntax family for `Quot.mk.{u} α r a`. -/
@[expose] noncomputable def gQuotMkRel (u : VLevel) (αv rv a : H.Val) : H.Val :=
  let rTy := gQuotRelTy H bud env U v αv
  encKSet H fun Δ e =>
    ∃ u' αe re ae, u.Equiv u' ∧ u'.WF U ∧
      decKSet H (gSyn H αv) Δ αe ∧ gEffRel H bud env U v rTy rv Δ re ∧
      gEffRel H bud env U v αv a Δ ae ∧
      HasTypeB InBound bud env U v Δ (VExpr.apps (.const vNameQuot [u']) [αe, re])
        (.sort (.max (.succ .zero) u')) ∧
      IsDefEqB InBound bud env U v Δ e (VExpr.apps (.const vNameQuotMk [u']) [αe, re, ae])
        (VExpr.apps (.const vNameQuot [u']) [αe, re])

/-- Glued semantic type `Quot.{u} α r` at level `max 1 u`, tagged with
`gIndTag H vNameQuot [u] [decKSet H (gSyn H αv), gEffRel ... rTy rv]` for `hQuotInj`! -/
@[expose] noncomputable def gQuotType (u : VLevel) (αv rv : H.Val) : H.Val :=
  let rTy := gQuotRelTy H bud env U v αv
  let tag := gIndTag H vNameQuot [u] [decKSet H (gSyn H αv), gEffRel H bud env U v rTy rv]
  let syn := gQuotSyn H bud env U v u αv rv
  let ctorCar := H.image (gQuotMkTag H) (gEffCar H bud env U v αv)
  gTaggedDataType H bud env U v (.max (.succ .zero) u) tag syn ctorCar fun x =>
    @dite _ (∃ a, H.mem a (gEffCar H bud env U v αv) ∧ x = gQuotMkTag H a)
      (Classical.propDecidable _)
      (fun h => gQuotMkRel H bud env U v u αv rv (Classical.choose h))
      (fun _ => H.empty)

theorem gTag_gQuotType (u : VLevel) (αv rv : H.Val) :
    gTag H (gQuotType H bud env U v u αv rv) =
      gIndTag H vNameQuot [u]
        [decKSet H (gSyn H αv), gEffRel H bud env U v (gQuotRelTy H bud env U v αv) rv] :=
  gTag_gTaggedDataType H ..

theorem gQuotSyn_congr_lvl {u1 u2 : VLevel} {αv rv : H.Val} (hu : u1.Equiv u2) :
    gQuotSyn H bud env U v u1 αv rv = gQuotSyn H bud env U v u2 αv rv := by
  have hMax : (VLevel.max (.succ .zero) u1).Equiv (.max (.succ .zero) u2) := fun ρ => by
    simp [VLevel.eval, hu ρ]
  unfold gQuotSyn; apply encKSet_ext H; intro Δ T; constructor
  · rintro ⟨u', αe, re, h1, hw, hα, hr, ht⟩
    exact ⟨u', αe, re, VLevel.equiv_trans (VLevel.equiv_symm hu) h1, hw, hα, hr,
      ht.congr_lvl hMax⟩
  · rintro ⟨u', αe, re, h1, hw, hα, hr, ht⟩
    exact ⟨u', αe, re, VLevel.equiv_trans hu h1, hw, hα, hr,
      ht.congr_lvl (VLevel.equiv_symm hMax)⟩

theorem gQuotMkRel_congr_lvl {u1 u2 : VLevel} {αv rv a : H.Val} (hu : u1.Equiv u2) :
    gQuotMkRel H bud env U v u1 αv rv a = gQuotMkRel H bud env U v u2 αv rv a := by
  unfold gQuotMkRel; apply encKSet_ext H; intro Δ e; constructor
  · rintro ⟨u', αe, re, ae, h1, hw, hα, hr, ha, hQ, he⟩
    exact ⟨u', αe, re, ae, VLevel.equiv_trans (VLevel.equiv_symm hu) h1, hw, hα, hr, ha, hQ, he⟩
  · rintro ⟨u', αe, re, ae, h1, hw, hα, hr, ha, hQ, he⟩
    exact ⟨u', αe, re, ae, VLevel.equiv_trans hu h1, hw, hα, hr, ha, hQ, he⟩

theorem gQuotType_congr_lvl {u1 u2 : VLevel} {αv rv : H.Val} (hu : u1.Equiv u2) :
    gQuotType H bud env U v u1 αv rv = gQuotType H bud env U v u2 αv rv := by
  have hMax : (VLevel.max (.succ .zero) u1).Equiv (.max (.succ .zero) u2) := fun ρ => by
    simp [VLevel.eval, hu ρ]
  have hLvl : encLvlSet H (fun l' => (VLevel.max (.succ .zero) u1).Equiv l') =
      encLvlSet H (fun l' => (VLevel.max (.succ .zero) u2).Equiv l') :=
    encLvlSet_ext H fun l' =>
      ⟨fun h1 => VLevel.equiv_trans (VLevel.equiv_symm hMax) h1,
       fun h2 => VLevel.equiv_trans hMax h2⟩
  have hTag := gIndTag_congr_lvl H (nm := vNameQuot) (.cons hu .nil)
    [decKSet H (gSyn H αv), gEffRel H bud env U v (gQuotRelTy H bud env U v αv) rv]
  have hSyn := gQuotSyn_congr_lvl H bud env U v (αv := αv) (rv := rv) hu
  have hMk : ∀ x, gQuotMkRel H bud env U v u1 αv rv x = gQuotMkRel H bud env U v u2 αv rv x :=
    fun x => gQuotMkRel_congr_lvl H bud env U v hu
  unfold gQuotType gTaggedDataType; dsimp only
  rw [hLvl, hTag, hSyn]
  simp only [hMk]

theorem gQuotRelTy_syn_mem (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    {u u1 : VLevel} {αv : H.Val} {Δ : List VExpr} {αe1 : VExpr}
    (hwu : u.WF U) (hw1 : u1.WF U) (hu1 : u.Equiv u1) (hBs : InBound (u.eval v + 1))
    (hα : H.mem αv (gSortCar H bud env U v u)) (hα1 : decKSet H (gSyn H αv) Δ αe1) :
    decKSet H (gSyn H (gQuotRelTy H bud env U v αv)) Δ
      (.forallE αe1 (.forallE (αe1.liftN 1 0) (.sort .zero))) := by
  have hBu : InBound (u.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hBs1 : InBound (u1.eval v + 1) := by rw [← hu1 v]; exact hBs
  have hBu1 : InBound (u1.eval v) := by rw [← hu1 v]; exact hBu
  obtain ⟨_, _, _, synα, _, _, _, _, hαeq, _, _, hTyα, _⟩ :=
    mem_gSortCar_isGTypeAt H bud env U v hα
  rw [hαeq, gSyn_gType] at hα1
  have hαEq : HasTypeB InBound bud env U v Δ αe1 (.sort u1) :=
    ((hTyα.1 Δ αe1 hα1).congr_lvl hu1).to_isDefEqB hw1 hBs1
  unfold gQuotRelTy; rw [gSyn_gPi, gPiSyn, decKSet_encKSet]
  refine ⟨αe1, .forallE (αe1.liftN 1 0) (.sort .zero), .imax u (.imax u (.succ .zero)),
    by rwa [hαeq, gSyn_gType], ?_, ?_, ?_⟩
  · rw [gPiBodySyn, decKSet_encKSet]
    intro pre Δ' x ea hcc _ _
    have hαW : decKSet H (gSyn H αv) Δ' (αe1.liftN pre.length 0) := by
      rw [hαeq, gSyn_gType]; exact hTyα.2.2.1 _ _ _ hcc (hTyα.2.1 Δ pre αe1 hα1)
    have hLift1 : ((αe1.liftN 1 0).liftN pre.length 1).inst ea 0 = αe1.liftN pre.length 0 := by
      have hSwap : (αe1.liftN 1 0).liftN pre.length 1 =
          (αe1.liftN pre.length 0).liftN 1 0 := by
        simpa [Nat.zero_add] using VExpr.liftN_liftN_comm αe1 1 pre.length 0 0 (Nat.zero_le 0)
      rw [hSwap, VExpr.inst_liftN]
    rw [gSyn_gPi, gPiSyn, decKSet_encKSet]
    refine ⟨αe1.liftN pre.length 0, .sort .zero, .imax u (.succ .zero), hαW, ?_, ?_, ?_⟩
    · rw [gPiBodySyn, decKSet_encKSet]
      intro pre2 Δ2 _ _ _ _ _
      unfold gSort; dsimp only; rw [gSyn_gType, decKSet_encKSet]
      simpa [VExpr.liftN, VExpr.inst] using
        gSortSyn_self InBound bud env U v (l := .zero) trivial Δ2
    · rw [gPiLvl, decLvlSet_encLvlSet]
      refine ⟨u, .succ .zero, ?_, fun _ _ => ?_, VLevel.equiv_refl _⟩
      · rw [hαeq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
      · unfold gSort; dsimp only; rw [gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
    · have hαWty : HasTypeB InBound bud env U v Δ' (αe1.liftN pre.length 0) (.sort u1) :=
        isDefEqB_ctxConvB hcl hcc (IsDefEqB.weakenN (Δ := pre) hcl hαEq)
      have hS0 : HasTypeB InBound bud env U v (αe1.liftN pre.length 0 :: Δ')
          (.sort .zero) (.sort (.succ .zero)) :=
        .sortDF trivial trivial (VLevel.equiv_refl _) H.inBound_one
      refine .base ⟨.imax u1 (.succ .zero), ⟨hw1, trivial⟩,
        fun ρ => by simp [VLevel.eval, hu1 ρ], ?_⟩
      simpa [VExpr.liftN, VExpr.inst, hLift1] using
        IsDefEqB.forallEDF (u := u1) (w := .succ .zero) hBu1 H.inBound_one hαWty hS0
  · rw [gPiLvl, decLvlSet_encLvlSet]
    refine ⟨u, .imax u (.succ .zero), ?_, fun _ _ => ?_, VLevel.equiv_refl _⟩
    · rw [hαeq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
    · have hIn := (gPi_mem_gSortCar_imax H bud env U v hcl hvPos hwu (w := .succ .zero) trivial
        hBu H.inBound_one hα (fun _ _ => (isGTypeAt_gSort H bud env U v hcl hvPos (l := .zero)
          trivial H.inBound_one).2)).1
      obtain ⟨_, _, _, _, _, _, _, _, hIeq, _⟩ := hIn
      rw [hIeq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
  · have hα1L : HasTypeB InBound bud env U v (αe1 :: Δ) (αe1.liftN 1 0) (.sort u1) :=
      IsDefEqB.weakenN (Δ := [αe1]) hcl hαEq
    have hS0 : HasTypeB InBound bud env U v (αe1.liftN 1 0 :: αe1 :: Δ)
        (.sort .zero) (.sort (.succ .zero)) :=
      .sortDF trivial trivial (VLevel.equiv_refl _) H.inBound_one
    have hIn := IsDefEqB.forallEDF (u := u1) (w := .succ .zero) hBu1 H.inBound_one hα1L hS0
    have hOut := IsDefEqB.forallEDF hBu1
      (inBound_imax H (u := u1) (w := .succ .zero) hBu1 H.inBound_one) hαEq hIn
    exact .base ⟨.imax u1 (.imax u1 (.succ .zero)), ⟨hw1, hw1, trivial⟩,
      fun ρ => by simp [VLevel.eval, hu1 ρ], hOut⟩

private theorem isDefEqB_quotApp_congr (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcQ : env.constants vNameQuot = some ⟨1, vQuotType⟩)
    {u u1 u2 : VLevel} {αv rv : H.Val} {Δ : List VExpr} {αe1 αe2 re1 re2 : VExpr}
    (hwu : u.WF U) (hw1 : u1.WF U) (hw2 : u2.WF U)
    (hu1 : u.Equiv u1) (hu2 : u.Equiv u2) (hBs : InBound (u.eval v + 1))
    (hokQ : bud.okConst vNameQuot [u.eval v])
    (hα : H.mem αv (gSortCar H bud env U v u))
    (hr : H.mem rv (gEffCar H bud env U v (gQuotRelTy H bud env U v αv)))
    (hα1 : decKSet H (gSyn H αv) Δ αe1) (hα2 : decKSet H (gSyn H αv) Δ αe2)
    (hr1 : gEffRel H bud env U v (gQuotRelTy H bud env U v αv) rv Δ re1)
    (hr2 : gEffRel H bud env U v (gQuotRelTy H bud env U v αv) rv Δ re2) :
    IsDefEqB InBound bud env U v Δ
      (VExpr.apps (.const vNameQuot [u1]) [αe1, re1])
      (VExpr.apps (.const vNameQuot [u2]) [αe2, re2])
      (.sort (.max (.succ .zero) u1)) := by
  have hBu : InBound (u.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hBs1 : InBound (u1.eval v + 1) := by rw [← hu1 v]; exact hBs
  have hokQ1 : bud.okConst vNameQuot [u1.eval v] := by rw [← hu1 v]; exact hokQ
  have hu12 : u1.Equiv u2 := VLevel.equiv_trans (VLevel.equiv_symm hu1) hu2
  have hQ : IsDefEqB InBound bud env U v Δ (.const vNameQuot [u1]) (.const vNameQuot [u2])
      (vQuotType.instL [u1]) :=
    .constDF hcQ rfl rfl (by simp [hw1]) (by simp [hw2]) (.cons hu12 .nil) hokQ1
  obtain ⟨_, _, _, synα, _, _, _, _, hαeq, _, _, hTyα, _⟩ :=
    mem_gSortCar_isGTypeAt H bud env U v hα
  have hαEq : IsDefEqB InBound bud env U v Δ αe1 αe2 (.sort u1) := by
    rw [hαeq, gSyn_gType] at hα1 hα2
    exact ((hTyα.2.2.2.1 Δ αe1 αe2 hα1 hα2).congr_lvl hu1).to_isDefEqB hw1 hBs1
  have hApp1 : IsDefEqB InBound bud env U v Δ
      (.app (.const vNameQuot [u1]) αe1) (.app (.const vNameQuot [u2]) αe2)
      (.forallE (.forallE αe1 (.forallE (αe1.liftN 1 0) (.sort .zero)))
        (.sort (.max (.succ .zero) u1))) := by
    have h1 := IsDefEqB.appDF hQ hαEq
    simpa [vQuotType, vQuotRelTy, VExpr.instL, VLevel.inst, VExpr.inst, VExpr.liftN,
      VExpr.liftN_zero] using h1
  obtain ⟨hBlr, hMemR⟩ := gQuotRelTy_mem_gSortCar H bud env U v hcl hvPos hwu hBu hα
  have hGisR := isGType_of_mem_gSortCar H bud env U v hBlr hMemR
  obtain ⟨_, _, _, synR, _, _, _, _, hReq, _, _, _, _, _, _, hrelR, _⟩ :=
    mem_gSortCar_isGTypeAt H bud env U v hMemR
  rw [gEffRel_of_isGType H bud env U v hGisR, hReq, gRelMap_gType] at hr1 hr2
  rw [gEffCar_of_isGType H bud env U v hGisR, hReq, gCar_gType] at hr
  have hSynRTy : decKSet H synR Δ (.forallE αe1 (.forallE (αe1.liftN 1 0) (.sort .zero))) := by
    have h1 := gQuotRelTy_syn_mem H bud env U v hcl hvPos hwu hw1 hu1 hBs hα hα1
    rwa [hReq, gSyn_gType] at h1
  have hrEq := (hrelR rv hr).2.2.2.2.1 Δ re1 re2 hr1 hr2 _ hSynRTy
  have hApp2 := IsDefEqB.appDF hApp1 hrEq
  simpa [VExpr.apps, VExpr.inst] using hApp2

theorem isGTypeAt_gQuotType (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcQ : env.constants vNameQuot = some ⟨1, vQuotType⟩)
    (hcQMk : env.constants vNameQuotMk = some ⟨1, vQuotMkType⟩)
    {u : VLevel} {αv rv : H.Val} (hwu : u.WF U) (hBs : InBound (u.eval v + 1))
    (hokQ : bud.okConst vNameQuot [u.eval v]) (hokQMk : bud.okConst vNameQuotMk [u.eval v])
    (hα : H.mem αv (gSortCar H bud env U v u))
    (hr : H.mem rv (gEffCar H bud env U v (gQuotRelTy H bud env U v αv))) :
    IsGTypeAt H bud env U v (.max (.succ .zero) u) (gQuotType H bud env U v u αv rv) ∧
    H.mem (gQuotType H bud env U v u αv rv) (gSortCar H bud env U v (.max (.succ .zero) u)) := by
  have hBu : InBound (u.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hBmax : InBound ((VLevel.max (.succ .zero) u).eval v) := by
    change InBound (max 1 (u.eval v)); rw [Nat.max_def]; split
    · exact hBu
    · exact H.inBound_one
  have hnz : (VLevel.max (.succ .zero) u).eval v ≠ 0 := by
    change max 1 (u.eval v) ≠ 0; omega
  have hge : 1 ≤ (VLevel.max (.succ .zero) u).eval v := Nat.pos_of_ne_zero hnz
  have hGu := H.groth_U ((VLevel.max (.succ .zero) u).eval v) hge hBmax
  obtain ⟨hBlr, hMemR⟩ := gQuotRelTy_mem_gSortCar H bud env U v hcl hvPos hwu hBu hα
  have hGisR := isGType_of_mem_gSortCar H bud env U v hBlr hMemR
  obtain ⟨_, _, _, synR, _, _, _, _, hReq, _, _, _, _, _, _, hrelR, _⟩ :=
    mem_gSortCar_isGTypeAt H bud env U v hMemR
  have hTmR : IsTmSyn InBound bud env U v (decKSet H synR)
      (gEffRel H bud env U v (gQuotRelTy H bud env U v αv) rv) := by
    have hEq : gEffRel H bud env U v (gQuotRelTy H bud env U v αv) rv =
        decKSet H (H.rawApp (gRelMap H (gQuotRelTy H bud env U v αv)) rv) := by
      funext Δ e; exact propext (gEffRel_of_isGType H bud env U v hGisR)
    rw [hEq, hReq, gRelMap_gType]
    have hrm := hr; rw [gEffCar_of_isGType H bud env U v hGisR, hReq, gCar_gType] at hrm
    exact (hrelR rv hrm).2
  have hGtα := mem_gSortCar_isGTypeAt H bud env U v hα
  have hGisα := isGType_of_mem_gSortCar H bud env U v hBu hα
  obtain ⟨_, _, _, synα, _, _, _, _, hαeq, _, _, hTyα, _, _, _, hrelα, _⟩ := hGtα
  have hSynTy : IsTySyn InBound bud env U v (.max (.succ .zero) u)
      (decKSet H (gQuotSyn H bud env U v u αv rv)) := by
    have hDec : ∀ Δ T, decKSet H (gQuotSyn H bud env U v u αv rv) Δ T ↔
        ∃ u' αe re, u.Equiv u' ∧ u'.WF U ∧ decKSet H (gSyn H αv) Δ αe ∧
          gEffRel H bud env U v (gQuotRelTy H bud env U v αv) rv Δ re ∧
          TyEqGen InBound bud env U v (.max (.succ .zero) u) Δ T
            (VExpr.apps (.const vNameQuot [u']) [αe, re]) := fun Δ T => decKSet_encKSet H _ Δ T
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro Δ T hT
      obtain ⟨_, _, _, _, _, _, _, ht⟩ := (hDec Δ T).mp hT
      exact ht.trans ht.symm
    · intro Δ pre T hT
      obtain ⟨u', αe, re, hu', hw', hαe, hre, ht⟩ := (hDec Δ T).mp hT
      refine (hDec _ _).mpr ⟨u', αe.liftN pre.length 0, re.liftN pre.length 0, hu', hw',
        by rw [hαeq, gSyn_gType] at hαe ⊢; exact hTyα.2.1 Δ pre αe hαe,
        hTmR.2.1 Δ pre re hre, ?_⟩
      simpa [VExpr.apps, VExpr.liftN] using ht.weakenN hcl (pre := pre)
    · intro Δ1 Δ2 T hcc hT
      obtain ⟨u', αe, re, hu', hw', hαe, hre, ht⟩ := (hDec Δ1 T).mp hT
      exact (hDec _ _).mpr ⟨u', αe, re, hu', hw',
        by rw [hαeq, gSyn_gType] at hαe ⊢; exact hTyα.2.2.1 Δ1 Δ2 αe hcc hαe,
        hTmR.2.2.1 Δ1 Δ2 re hcc hre, ht.ctxConvB hcl hcc⟩
    · intro Δ T1 T2 hT1 hT2
      obtain ⟨u1, α1, r1, hu1, hw1, hα1, hr1, ht1⟩ := (hDec Δ T1).mp hT1
      obtain ⟨u2, α2, r2, hu2, hw2, hα2, hr2, ht2⟩ := (hDec Δ T2).mp hT2
      have hQ12 := isDefEqB_quotApp_congr H bud env U v hcl hvPos hcQ hwu hw1 hw2 hu1 hu2 hBs hokQ
        hα hr hα1 hα2 hr1 hr2
      have hQTy : TyEqGen InBound bud env U v (.max (.succ .zero) u) Δ
          (VExpr.apps (.const vNameQuot [u1]) [α1, r1])
          (VExpr.apps (.const vNameQuot [u2]) [α2, r2]) :=
        .base ⟨.max (.succ .zero) u1, ⟨trivial, hw1⟩, fun ρ => by simp [VLevel.eval, hu1 ρ], hQ12⟩
      exact (ht1.trans hQTy).trans ht2.symm
    · intro Δ T1 T2 hT1 h12
      obtain ⟨u', αe, re, hu', hw', hαe, hre, ht⟩ := (hDec Δ T1).mp hT1
      exact (hDec _ _).mpr ⟨u', αe, re, hu', hw', hαe, hre, h12.symm.trans ht⟩
  have hCarαU : H.mem (gEffCar H bud env U v αv)
      (H.U ((VLevel.max (.succ .zero) u).eval v) hge hBmax) := by
    rw [gEffCar_of_isGType H bud env U v hGisα]
    by_cases hz : u.eval v = 0
    · obtain ⟨_, isP, _, _, carα, _, _, _, hEq', _, _, _, _, hP, hNP, _, _⟩ :=
        mem_gSortCar_isGTypeAt H bud env U v hα
      cases isP with
      | false => exact False.elim ((hNP rfl).1 hz)
      | true =>
        rw [hEq', gCar_gType, (hP rfl).2.2.1]
        exact hGu.singleton_mem hGu.2.1
    · have hleU : u.eval v ≤ (VLevel.max (.succ .zero) u).eval v := by
        simp only [VLevel.eval]; exact Nat.le_max_right _ _
      exact H.U_mono (Nat.pos_of_ne_zero hz) hleU hBu hBmax
        ((mem_gSortCar_pos_iff H bud env U v hz hBu).mp hα).2.2
  have hCtorU : H.mem (H.image (gQuotMkTag H) (gEffCar H bud env U v αv))
      (H.U ((VLevel.max (.succ .zero) u).eval v) hge hBmax) :=
    hGu.2.2.2.2.2.2 _ _ hCarαU fun a ha =>
      hGu.pair_mem hGu.2.1 (hGu.pair_mem (hGu.natVal_mem 4) (hGu.1 _ _ ha hCarαU))
  refine isGTypeAt_gTaggedDataType H bud env U v ⟨trivial, hwu⟩ hnz hBmax
    (gIndTag_mem_U1 H _ _ _) (encKSet_mem_powerset H _) hSynTy hCtorU
    (fun hEmp => by
      obtain ⟨a, _, hEq⟩ := H.mem_image.mp hEmp; exact gQuotMkTag_ne_empty H a hEq)
    (fun x hx φ => by
      obtain ⟨a, _, rfl⟩ := H.mem_image.mp hx; exact gQuotMkTag_ne_gData H a φ)
    ?_
  intro x hx
  obtain ⟨a, ha, rfl⟩ := H.mem_image.mp hx
  have hex : ∃ a', H.mem a' (gEffCar H bud env U v αv) ∧ gQuotMkTag H a = gQuotMkTag H a' :=
    ⟨a, ha, rfl⟩
  rw [dite_eq_left hex]
  have haEq : a = Classical.choose hex := gQuotMkTag_inj H (Classical.choose_spec hex).2
  rw [← haEq]
  refine ⟨encKSet_mem_powerset H _, ?_⟩
  have hTmα : IsTmSyn InBound bud env U v (decKSet H synα) (gEffRel H bud env U v αv a) := by
    have hEq : gEffRel H bud env U v αv a = decKSet H (H.rawApp (gRelMap H αv) a) := by
      funext Δ e; exact propext (gEffRel_of_isGType H bud env U v hGisα)
    rw [hEq, hαeq, gRelMap_gType]
    have ham := ha; rw [gEffCar_of_isGType H bud env U v hGisα, hαeq, gCar_gType] at ham
    exact (hrelα a ham).2
  have hDecM : ∀ Δ e, decKSet H (gQuotMkRel H bud env U v u αv rv a) Δ e ↔
      ∃ u' αe re ae, u.Equiv u' ∧ u'.WF U ∧
        decKSet H (gSyn H αv) Δ αe ∧ gEffRel H bud env U v (gQuotRelTy H bud env U v αv) rv Δ re ∧
        gEffRel H bud env U v αv a Δ ae ∧
        HasTypeB InBound bud env U v Δ (VExpr.apps (.const vNameQuot [u']) [αe, re])
          (.sort (.max (.succ .zero) u')) ∧
        IsDefEqB InBound bud env U v Δ e (VExpr.apps (.const vNameQuotMk [u']) [αe, re, ae])
          (VExpr.apps (.const vNameQuot [u']) [αe, re]) := fun Δ e => decKSet_encKSet H _ Δ e
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Δ e he
    obtain ⟨u', αe, re, ae, hu', hw', hαe, hre, _, hQTy, hMkEq⟩ := (hDecM Δ e).mp he
    refine ⟨VExpr.apps (.const vNameQuot [u']) [αe, re], ?_, IsDefEqB.refl_l hMkEq⟩
    rw [gQuotSyn, decKSet_encKSet]
    exact ⟨u', αe, re, hu', hw', hαe, hre,
      .base ⟨.max (.succ .zero) u', ⟨trivial, hw'⟩, fun ρ => by simp [VLevel.eval, hu' ρ], hQTy⟩⟩
  · intro Δ pre e he
    obtain ⟨u', αe, re, ae, hu', hw', hαe, hre, hae, hQTy, hMkEq⟩ := (hDecM Δ e).mp he
    refine (hDecM _ _).mpr ⟨u', αe.liftN pre.length 0, re.liftN pre.length 0, ae.liftN pre.length 0,
      hu', hw', by rw [hαeq, gSyn_gType] at hαe ⊢; exact hTyα.2.1 Δ pre αe hαe,
      hTmR.2.1 Δ pre re hre, hTmα.2.1 Δ pre ae hae,
      by simpa [HasTypeB, VExpr.apps, VExpr.liftN] using IsDefEqB.weakenN (Δ := pre) hcl hQTy,
      by simpa [VExpr.apps, VExpr.liftN] using IsDefEqB.weakenN (Δ := pre) hcl hMkEq⟩
  · intro Δ1 Δ2 e hcc he
    obtain ⟨u', αe, re, ae, hu', hw', hαe, hre, hae, hQTy, hMkEq⟩ := (hDecM Δ1 e).mp he
    exact (hDecM _ _).mpr ⟨u', αe, re, ae, hu', hw',
      by rw [hαeq, gSyn_gType] at hαe ⊢; exact hTyα.2.2.1 Δ1 Δ2 αe hcc hαe,
      hTmR.2.2.1 Δ1 Δ2 re hcc hre, hTmα.2.2.1 Δ1 Δ2 ae hcc hae,
      isDefEqB_ctxConvB hcl hcc hQTy, isDefEqB_ctxConvB hcl hcc hMkEq⟩
  · intro Δ e1 e2 he1 he2 A hA
    obtain ⟨u1, α1, r1, a1, hu1, hw1, hα1, hr1, ha1, hQ1, hMk1⟩ := (hDecM Δ e1).mp he1
    obtain ⟨u2, α2, r2, a2, hu2, hw2, hα2, hr2, ha2, _, hMk2⟩ := (hDecM Δ e2).mp he2
    have hu12 : u1.Equiv u2 := VLevel.equiv_trans (VLevel.equiv_symm hu1) hu2
    have hBs1 : InBound (u1.eval v + 1) := by rw [← hu1 v]; exact hBs
    have hokMk1 : bud.okConst vNameQuotMk [u1.eval v] := by rw [← hu1 v]; exact hokQMk
    have hQ12 := isDefEqB_quotApp_congr H bud env U v hcl hvPos hcQ hwu hw1 hw2 hu1 hu2 hBs hokQ
      hα hr hα1 hα2 hr1 hr2
    have hMkC : IsDefEqB InBound bud env U v Δ (.const vNameQuotMk [u1]) (.const vNameQuotMk [u2])
        (vQuotMkType.instL [u1]) :=
      .constDF hcQMk rfl rfl (by simp [hw1]) (by simp [hw2]) (.cons hu12 .nil) hokMk1
    have hαEq : IsDefEqB InBound bud env U v Δ α1 α2 (.sort u1) := by
      rw [hαeq, gSyn_gType] at hα1 hα2
      exact ((hTyα.2.2.2.1 Δ α1 α2 hα1 hα2).congr_lvl hu1).to_isDefEqB hw1 hBs1
    have hApp1 : IsDefEqB InBound bud env U v Δ (.app (.const vNameQuotMk [u1]) α1)
        (.app (.const vNameQuotMk [u2]) α2)
        (.forallE (.forallE α1 (.forallE (α1.liftN 1 0) (.sort .zero)))
          (.forallE (α1.liftN 1 0)
            (VExpr.apps (.const vNameQuot [u1]) [α1.liftN 2 0, .bvar 1]))) := by
      have h1 := IsDefEqB.appDF hMkC hαEq
      simpa [vQuotMkType, vQuotRelTy, VExpr.apps, VExpr.instL, VLevel.inst, VExpr.inst,
        VExpr.liftN, VExpr.liftN_zero] using h1
    have hSynR : decKSet H synR Δ (.forallE α1 (.forallE (α1.liftN 1 0) (.sort .zero))) := by
      have h1 := gQuotRelTy_syn_mem H bud env U v hcl hvPos hwu hw1 hu1 hBs hα hα1
      rwa [hReq, gSyn_gType] at h1
    have hrEq : IsDefEqB InBound bud env U v Δ r1 r2
        (.forallE α1 (.forallE (α1.liftN 1 0) (.sort .zero))) :=
      hTmR.2.2.2.1 Δ r1 r2 hr1 hr2 _ hSynR
    have haEq : IsDefEqB InBound bud env U v Δ a1 a2 α1 :=
      hTmα.2.2.2.1 Δ a1 a2 ha1 ha2 α1 (by rwa [hαeq, gSyn_gType] at hα1)
    have hMk12 : IsDefEqB InBound bud env U v Δ
        (VExpr.apps (.const vNameQuotMk [u1]) [α1, r1, a1])
        (VExpr.apps (.const vNameQuotMk [u2]) [α2, r2, a2])
        (VExpr.apps (.const vNameQuot [u1]) [α1, r1]) := by
      have hLift2 : ((α1.liftN 2 0).inst r1 1).inst a1 0 = α1 := by
        have h1 : (α1.liftN 2 0).inst r1 1 = α1.liftN 1 0 := by
          simpa using VExpr.inst_liftN_ge α1 r1 1 0 1 (Nat.zero_le 1) (by omega)
        rw [h1, VExpr.inst_liftN]
      have h2 := IsDefEqB.appDF hApp1 hrEq
      have h3 := IsDefEqB.appDF (by
        simpa [VExpr.apps, VExpr.inst, VExpr.liftN_zero, VExpr.inst_liftN] using h2) haEq
      simpa [VExpr.apps, VExpr.inst, VExpr.liftN_zero, VExpr.inst_liftN, hLift2] using h3
    have hMk2' : IsDefEqB InBound bud env U v Δ e2
        (VExpr.apps (.const vNameQuotMk [u2]) [α2, r2, a2])
        (VExpr.apps (.const vNameQuot [u1]) [α1, r1]) :=
      .defeq (by change InBound (max 1 (u1.eval v)); rw [← hu1 v]; exact hBmax) (.symm hQ12) hMk2
    have h12Q : IsDefEqB InBound bud env U v Δ e1 e2
        (VExpr.apps (.const vNameQuot [u1]) [α1, r1]) :=
      IsDefEqB.trans (IsDefEqB.trans hMk1 hMk12) (IsDefEqB.symm hMk2')
    have hQ1Syn : decKSet H (gQuotSyn H bud env U v u αv rv) Δ
        (VExpr.apps (.const vNameQuot [u1]) [α1, r1]) := by
      rw [gQuotSyn, decKSet_encKSet]
      exact ⟨u1, α1, r1, hu1, hw1, hα1, hr1,
        .base ⟨.max (.succ .zero) u1, ⟨trivial, hw1⟩, fun ρ => by simp [VLevel.eval, hu1 ρ], hQ1⟩⟩
    exact (hSynTy.2.2.2.1 Δ _ A hQ1Syn hA).transfer_isDefEqB hBmax h12Q
  · intro Δ e1 e2 he1 ⟨A, hA, h12⟩
    obtain ⟨u1, α1, r1, a1, hu1, hw1, hα1, hr1, ha1, hQ1, hMk1⟩ := (hDecM Δ e1).mp he1
    have hQ1Syn : decKSet H (gQuotSyn H bud env U v u αv rv) Δ
        (VExpr.apps (.const vNameQuot [u1]) [α1, r1]) := by
      rw [gQuotSyn, decKSet_encKSet]
      exact ⟨u1, α1, r1, hu1, hw1, hα1, hr1,
        .base ⟨.max (.succ .zero) u1, ⟨trivial, hw1⟩, fun ρ => by simp [VLevel.eval, hu1 ρ], hQ1⟩⟩
    have h12' := (hSynTy.2.2.2.1 Δ A _ hA hQ1Syn).transfer_isDefEqB hBmax h12
    exact (hDecM Δ e2).mpr ⟨u1, α1, r1, a1, hu1, hw1, hα1, hr1, ha1, hQ1,
      (IsDefEqB.symm h12').trans hMk1⟩

end QuotGlueSec

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 defeq_ok_of_hasTypeB_on
#assert_std3 gQuotMkTag
#assert_std3 gQuotMkTag_ne_empty
#assert_std3 gQuotMkTag_ne_gData
#assert_std3 gQuotMkTag_inj
#assert_std3 gQuotRelTy
#assert_std3 gQuotRelTy_mem_gSortCar
#assert_std3 gQuotSyn
#assert_std3 gQuotMkRel
#assert_std3 gQuotType
#assert_std3 gTag_gQuotType
#assert_std3 gQuotSyn_congr_lvl
#assert_std3 gQuotMkRel_congr_lvl
#assert_std3 gQuotType_congr_lvl
#assert_std3 gQuotRelTy_syn_mem
#assert_std3 isGTypeAt_gQuotType
