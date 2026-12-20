/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelStruct
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Glued `Eq.{l}` Type, `Eq`, `Eq.refl`, & `Eq.rec` Value
(`SingleFile/UnivKissatGEnvModelEq`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) glued semantic foundation for `vEqDecl`:

1. **`gEqType` via `gPropType`**: encodes `(vNameEq, l, gSyn A, gEffRel A a, gEffRel A b)` in
   `gEqTagP`, yielding `gEqType_tag_inj` (for `ind_inj` on `Eq`) and pairwise disjointness!
2. **`gEqVal`, `gEq_const_ok`, `gEqReflVal`, `gEqRefl_const_ok`**: complete `GConstOkAt` for `Eq`
   and `Eq.refl`.
3. **`gEq_mot_aux`, `gEqRec_app_isDefEqB`, `gEqRecVal`, `gEqRecVal_congr`**: glued dependent
   eliminator returning `minor` when `b = a` and neutral reflection via `gEffRefl` when `b ≠ a`
   (companion `UnivKissatGEnvModelEqRec` proves `eqK_apply`, `gEqRec_const_ok`, `gEq_iota_defeq_ok`,
   and `gEq_k_defeq_ok`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelEq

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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvTrEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvPure
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelNat
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelStruct

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissatGEnvModelEq leaked arch imports: {arch.toList}"

public section

/-- Bundled environment declarations for `vEqDecl`. -/
structure GEqEnv (env : Spec.VEnv) : Prop where
  hcEq : env.constants vNameEq = some ⟨1, eqIndTyK⟩
  hcRefl : env.constants vNameEqRefl = some ⟨1, eqReflTyK⟩
  hcRec : env.constants vNameEq.mkRec = some ⟨2, eqRecTyK⟩
  hdIota : env.defeqs eqIotaDfK
  hdK : env.defeqs eqKDfK

section GEqSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) (env : Spec.VEnv)
variable (U : Nat) (v : Nat → Nat)

/-! ## 1. Glued `Eq.{l} A a b` Type (`gEqType`) & Injectivity / Disjointness -/

@[expose] def gEqTagP (l : VLevel) (A a b : H.Val) (Δ : List VExpr) (e : VExpr) : Prop :=
  (Δ = [] ∧ e = .const vNameEq []) ∨
  (Δ = [] ∧ ∃ l', e = .sort l' ∧ l.Equiv l') ∨
  (∃ Δ0, Δ = .bvar 0 :: Δ0 ∧ decKSet H (gSyn H A) Δ0 e) ∨
  (∃ Δ0, Δ = .bvar 1 :: Δ0 ∧ gEffRel H bud env U v A a Δ0 e) ∨
  (∃ Δ0, Δ = .bvar 2 :: Δ0 ∧ gEffRel H bud env U v A b Δ0 e)

@[expose] def gEqSynP (l : VLevel) (A a b : H.Val) (Δ : List VExpr) (T : VExpr) : Prop :=
  ∃ l' eA ea eb, l'.WF U ∧ l.Equiv l' ∧
    decKSet H (gSyn H A) Δ eA ∧
    gEffRel H bud env U v A a Δ ea ∧
    gEffRel H bud env U v A b Δ eb ∧
    TyEqGen InBound bud env U v .zero Δ T (VExpr.apps (.const vNameEq [l']) [eA, ea, eb])

@[expose] noncomputable def gEqType (l : VLevel) (A a b : H.Val) : H.Val :=
  gPropType H bud env U v (gEqTagP H bud env U v l A a b) (gEqSynP H bud env U v l A a b)

theorem gEqType_congr {l1 l2 : VLevel} (heq : l1.Equiv l2) (A a b : H.Val) :
    gEqType H bud env U v l1 A a b = gEqType H bud env U v l2 A a b := by
  refine gPropType_ext H bud env U v (fun Δ e => ?_) (fun Δ T => ?_)
  · simp only [gEqTagP]
    constructor
    · rintro (h | ⟨h0, l', h1, h2⟩ | h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h0, l', h1, VLevel.equiv_trans (VLevel.equiv_symm heq) h2⟩)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · rintro (h | ⟨h0, l', h1, h2⟩ | h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h0, l', h1, VLevel.equiv_trans heq h2⟩)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · constructor
    · rintro ⟨l', eA, ea, eb, hw, hle, hA, ha, hb, ht⟩
      exact ⟨l', eA, ea, eb, hw, VLevel.equiv_trans (VLevel.equiv_symm heq) hle, hA, ha, hb, ht⟩
    · rintro ⟨l', eA, ea, eb, hw, hle, hA, ha, hb, ht⟩
      exact ⟨l', eA, ea, eb, hw, VLevel.equiv_trans heq hle, hA, ha, hb, ht⟩

theorem gEqType_ne_gFalseType (l : VLevel) (A a b : H.Val) :
    gEqType H bud env U v l A a b ≠ gFalseType H bud env U v := fun h => by
  have h1 := (gPropType_tag_inj H bud env U v h [] (.const vNameEq [])).mp (Or.inl ⟨rfl, rfl⟩)
  injection h1.2 with hNm _
  injection hNm with _ h''
  exact (by decide : "Eq" ≠ "False") (String.toUTF8_toList_inj h'')

theorem gEqType_tag_inj {l1 l2 : VLevel} {A1 a1 b1 A2 a2 b2 : H.Val}
    (h : gEqType H bud env U v l1 A1 a1 b1 = gEqType H bud env U v l2 A2 a2 b2) :
    l1.Equiv l2 ∧
    (∀ Δ e, decKSet H (gSyn H A1) Δ e ↔ decKSet H (gSyn H A2) Δ e) ∧
    (∀ Δ e, gEffRel H bud env U v A1 a1 Δ e ↔ gEffRel H bud env U v A2 a2 Δ e) ∧
    (∀ Δ e, gEffRel H bud env U v A1 b1 Δ e ↔ gEffRel H bud env U v A2 b2 Δ e) := by
  have hT := gPropType_tag_inj H bud env U v h
  refine ⟨?_, fun Δ e => ?_, fun Δ e => ?_, fun Δ e => ?_⟩
  · have h1 := (hT [] (.sort l1)).mp (Or.inr (Or.inl ⟨rfl, l1, rfl, VLevel.equiv_refl _⟩))
    rcases h1 with ⟨_, hC⟩ | ⟨_, l', hS, heq⟩ | ⟨_, hN, _⟩ | ⟨_, hN, _⟩ | ⟨_, hN, _⟩
    · cases hC
    · injection hS with hS'; subst hS'; exact VLevel.equiv_symm heq
    · cases hN
    · cases hN
    · cases hN
  · constructor <;> intro hA
    · rcases (hT (.bvar 0 :: Δ) e).mp (Or.inr (Or.inr (Or.inl ⟨Δ, rfl, hA⟩))) with
        ⟨hN, _⟩ | ⟨hN, _⟩ | ⟨_, hC, h2⟩ | ⟨_, hC, _⟩ | ⟨_, hC, _⟩
      · cases hN
      · cases hN
      · injection hC with _ hD; subst hD; exact h2
      · injection hC with h0; cases h0
      · injection hC with h0; cases h0
    · rcases (hT (.bvar 0 :: Δ) e).mpr (Or.inr (Or.inr (Or.inl ⟨Δ, rfl, hA⟩))) with
        ⟨hN, _⟩ | ⟨hN, _⟩ | ⟨_, hC, h2⟩ | ⟨_, hC, _⟩ | ⟨_, hC, _⟩
      · cases hN
      · cases hN
      · injection hC with _ hD; subst hD; exact h2
      · injection hC with h0; cases h0
      · injection hC with h0; cases h0
  · constructor <;> intro ha
    · rcases (hT (.bvar 1 :: Δ) e).mp (Or.inr (Or.inr (Or.inr (Or.inl ⟨Δ, rfl, ha⟩)))) with
        ⟨hN, _⟩ | ⟨hN, _⟩ | ⟨_, hC, _⟩ | ⟨_, hC, h2⟩ | ⟨_, hC, _⟩
      · cases hN
      · cases hN
      · injection hC with h0; cases h0
      · injection hC with _ hD; subst hD; exact h2
      · injection hC with h0; cases h0
    · rcases (hT (.bvar 1 :: Δ) e).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Δ, rfl, ha⟩)))) with
        ⟨hN, _⟩ | ⟨hN, _⟩ | ⟨_, hC, _⟩ | ⟨_, hC, h2⟩ | ⟨_, hC, _⟩
      · cases hN
      · cases hN
      · injection hC with h0; cases h0
      · injection hC with _ hD; subst hD; exact h2
      · injection hC with h0; cases h0
  · constructor <;> intro hb
    · rcases (hT (.bvar 2 :: Δ) e).mp (Or.inr (Or.inr (Or.inr (Or.inr ⟨Δ, rfl, hb⟩)))) with
        ⟨hN, _⟩ | ⟨hN, _⟩ | ⟨_, hC, _⟩ | ⟨_, hC, _⟩ | ⟨_, hC, h2⟩
      · cases hN
      · cases hN
      · injection hC with h0; cases h0
      · injection hC with h0; cases h0
      · injection hC with _ hD; subst hD; exact h2
    · rcases (hT (.bvar 2 :: Δ) e).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Δ, rfl, hb⟩)))) with
        ⟨hN, _⟩ | ⟨hN, _⟩ | ⟨_, hC, _⟩ | ⟨_, hC, _⟩ | ⟨_, hC, h2⟩
      · cases hN
      · cases hN
      · injection hC with h0; cases h0
      · injection hC with h0; cases h0
      · injection hC with _ hD; subst hD; exact h2

theorem gEq_app_isDefEqB (hE : GEqEnv env) {l1 l2 : VLevel} (hw1 : l1.WF U) (hw2 : l2.WF U)
    (heq : l1.Equiv l2) (hBs : InBound (l1.eval v + 1)) (hokEq : bud.okConst vNameEq [l1.eval v])
    {A a b : H.Val} (hAM : H.mem A (gSortCar H bud env U v l1))
    (ha : H.mem a (gEffCar H bud env U v A)) (hb : H.mem b (gEffCar H bud env U v A))
    {Δ : List VExpr} {eA1 eA2 ea1 ea2 eb1 eb2 : VExpr}
    (hSA1 : decKSet H (gSyn H A) Δ eA1) (hSA2 : decKSet H (gSyn H A) Δ eA2)
    (hRa1 : gEffRel H bud env U v A a Δ ea1) (hRa2 : gEffRel H bud env U v A a Δ ea2)
    (hRb1 : gEffRel H bud env U v A b Δ eb1) (hRb2 : gEffRel H bud env U v A b Δ eb2) :
    IsDefEqB InBound bud env U v Δ
      (VExpr.apps (.const vNameEq [l1]) [eA1, ea1, eb1])
      (VExpr.apps (.const vNameEq [l2]) [eA2, ea2, eb2]) (.sort .zero) := by
  have hBl := H.inBound_down (Nat.le_succ _) hBs
  have hC : IsDefEqB InBound bud env U v Δ (.const vNameEq [l1]) (.const vNameEq [l2])
      (eqIndTyK.instL [l1]) :=
    .constDF hE.hcEq rfl rfl (fun _ h => by simp at h; exact h ▸ hw1)
      (fun _ h => by simp at h; exact h ▸ hw2) (.cons heq .nil) (by simpa using hokEq)
  simp only [eqIndTyK, VExpr.instL, VLevel.inst, List.getD_cons_zero] at hC
  have hA12 : IsDefEqB InBound bud env U v Δ eA1 eA2 (.sort l1) :=
    (gSyn_tyEqGen_of_mem H bud env U v hAM hSA1 hSA2).to_isDefEqB hw1 hBs
  have ha12 : IsDefEqB InBound bud env U v Δ ea1 ea2 eA1 :=
    gEffRel_defeq_of_mem H bud env U v hBl hAM ha hRa1 hRa2 hSA1
  have hb12 : IsDefEqB InBound bud env U v Δ eb1 eb2 eA1 :=
    gEffRel_defeq_of_mem H bud env U v hBl hAM hb hRb1 hRb2 hSA1
  have h1 := IsDefEqB.appDF hC hA12
  simp [VExpr.inst, VExpr.liftN_zero] at h1
  have h2 := IsDefEqB.appDF h1 ha12
  simp [VExpr.inst, VExpr.inst_liftN] at h2
  simpa [VExpr.apps, VExpr.inst] using IsDefEqB.appDF h2 hb12

theorem gEqSynP_isTySyn (hcl : env.Closed) (hE : GEqEnv env) {l : VLevel} (hwl : l.WF U)
    (hBs : InBound (l.eval v + 1)) (hokEq : bud.okConst vNameEq [l.eval v])
    {A a b : H.Val} (hAM : H.mem A (gSortCar H bud env U v l))
    (ha : H.mem a (gEffCar H bud env U v A)) (hb : H.mem b (gEffCar H bud env U v A)) :
    IsTySyn InBound bud env U v .zero (gEqSynP H bud env U v l A a b) := by
  have hBl := H.inBound_down (Nat.le_succ _) hBs
  obtain ⟨_, _, _, synA, _, _, _, _, hAeq, _, _, hTyA, _⟩ :=
    mem_gSortCar_isGTypeAt H bud env U v hAM
  have hSynEq : gSyn H A = synA := by rw [hAeq, gSyn_gType]
  exact ⟨fun Δ T ⟨_, _, _, _, _, _, _, _, _, ht⟩ => ht.refl_l,
    fun Δ pre T ⟨l', eA, ea, eb, hw', hle, hA, hRa, hRb, ht⟩ =>
      ⟨l', eA.liftN pre.length 0, ea.liftN pre.length 0, eb.liftN pre.length 0, hw', hle,
       by rw [hSynEq] at hA ⊢; exact hTyA.2.1 Δ pre eA hA,
       gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl hAM ha (.refl _) hRa,
       gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl hAM hb (.refl _) hRb,
       by simpa [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using ht.weakenN hcl⟩,
    fun Δ1 Δ2 T hcc ⟨l', eA, ea, eb, hw', hle, hA, hRa, hRb, ht⟩ =>
      ⟨l', eA, ea, eb, hw', hle,
       by rw [hSynEq] at hA ⊢; exact hTyA.2.2.1 Δ1 Δ2 eA hcc hA,
       by simpa [VExpr.liftN_zero] using
         gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl hAM ha (pre := []) hcc hRa,
       by simpa [VExpr.liftN_zero] using
         gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl hAM hb (pre := []) hcc hRb,
       ht.ctxConvB hcl hcc⟩,
    fun Δ T1 T2 ⟨l1, eA1, ea1, eb1, hw1, hle1, hA1, hRa1, hRb1, ht1⟩
        ⟨l2, eA2, ea2, eb2, hw2, hle2, hA2, hRa2, hRb2, ht2⟩ => by
      have hAM1 : H.mem A (gSortCar H bud env U v l1) := by
        rwa [← gSortCar_congr_lvl H bud env U v hwl hw1 hle1 hBl]
      have h12 := gEq_app_isDefEqB H bud env U v hE hw1 hw2
        (VLevel.equiv_trans (VLevel.equiv_symm hle1) hle2)
        (by rw [← hle1 v]; exact hBs) (by rw [← hle1 v]; exact hokEq)
        hAM1 ha hb hA1 hA2 hRa1 hRa2 hRb1 hRb2
      exact ht1.trans ((TyEqGen.base ⟨.zero, trivial, VLevel.equiv_refl _, h12⟩).trans ht2.symm),
    fun Δ T1 T2 ⟨l', eA, ea, eb, hw', hle, hA, hRa, hRb, ht1⟩ h12 =>
      ⟨l', eA, ea, eb, hw', hle, hA, hRa, hRb, h12.symm.trans ht1⟩⟩

theorem gEqType_mem_gSortCar (hcl : env.Closed) (hE : GEqEnv env) {l : VLevel} (hwl : l.WF U)
    (hBs : InBound (l.eval v + 1)) (hokEq : bud.okConst vNameEq [l.eval v])
    {A a b : H.Val} (hAM : H.mem A (gSortCar H bud env U v l))
    (ha : H.mem a (gEffCar H bud env U v A)) (hb : H.mem b (gEffCar H bud env U v A)) :
    IsGTypeAt H bud env U v .zero (gEqType H bud env U v l A a b) ∧
    H.mem (gEqType H bud env U v l A a b) (gSortCar H bud env U v .zero) :=
  gPropType_mem_gSortCar H bud env U v hcl
    (gEqSynP_isTySyn H bud env U v hcl hE hwl hBs hokEq hAM ha hb)

theorem gEqSynP_self (hE : GEqEnv env) {l : VLevel} (hwl : l.WF U)
    (hBs : InBound (l.eval v + 1)) (hokEq : bud.okConst vNameEq [l.eval v])
    {A a b : H.Val} (hAM : H.mem A (gSortCar H bud env U v l))
    (ha : H.mem a (gEffCar H bud env U v A)) (hb : H.mem b (gEffCar H bud env U v A))
    {Δ : List VExpr} {eA ea eb : VExpr}
    (hSA : decKSet H (gSyn H A) Δ eA)
    (hRa : gEffRel H bud env U v A a Δ ea) (hRb : gEffRel H bud env U v A b Δ eb) :
    gEqSynP H bud env U v l A a b Δ (VExpr.apps (.const vNameEq [l]) [eA, ea, eb]) :=
  ⟨l, eA, ea, eb, hwl, VLevel.equiv_refl _, hSA, hRa, hRb,
    .base ⟨.zero, trivial, VLevel.equiv_refl _,
      gEq_app_isDefEqB H bud env U v hE hwl hwl (VLevel.equiv_refl _) hBs hokEq
        hAM ha hb hSA hSA hRa hRa hRb hRb⟩⟩

theorem gEqType_syn_self (hE : GEqEnv env) {l : VLevel} (hwl : l.WF U)
    (hBs : InBound (l.eval v + 1)) (hokEq : bud.okConst vNameEq [l.eval v])
    {A a b : H.Val} (hAM : H.mem A (gSortCar H bud env U v l))
    (ha : H.mem a (gEffCar H bud env U v A)) (hb : H.mem b (gEffCar H bud env U v A))
    {Δ : List VExpr} {eA ea eb : VExpr}
    (hSA : decKSet H (gSyn H A) Δ eA)
    (hRa : gEffRel H bud env U v A a Δ ea) (hRb : gEffRel H bud env U v A b Δ eb) :
    decKSet H (gSyn H (gEqType H bud env U v l A a b)) Δ
      (VExpr.apps (.const vNameEq [l]) [eA, ea, eb]) := by
  unfold gEqType gPropType; dsimp only; rw [gSyn_gType, decKSet_encKSet]
  exact gEqSynP_self H bud env U v hE hwl hBs hokEq hAM ha hb hSA hRa hRb

/-! ## 2. Glued `Eq.{l}` (`gEqVal`) & `Eq.refl.{l}` (`gEqReflVal`) -/

@[expose] noncomputable def gEqVal (l : VLevel) : H.Val :=
  gLam H bud env U v (gSort H bud env U v l) fun A =>
    gLam H bud env U v A fun a => gLam H bud env U v A fun b => gEqType H bud env U v l A a b

theorem gEqVal_congr {l1 l2 : VLevel} (hw1 : l1.WF U) (hw2 : l2.WF U) (heq : l1.Equiv l2)
    (hBl1 : InBound (l1.eval v)) :
    gEqVal H bud env U v l1 = gEqVal H bud env U v l2 := by
  unfold gEqVal; rw [gSort_congr_lvl H bud env U v hw1 hw2 heq hBl1]
  refine gLam_congr H bud env U v fun A _ =>
    gLam_congr H bud env U v fun a _ => gLam_congr H bud env U v fun b _ =>
      gEqType_congr H bud env U v heq A a b

theorem gEq_const_ok {M : VName → List VLevel → H.Val} (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hE : GEqEnv env) {l : VLevel} (hwl : l.WF U) (hBs : InBound (l.eval v + 1))
    (hokEq : bud.okConst vNameEq [l.eval v])
    (hMEq : M vNameEq [l] = gEqVal H bud env U v l) :
    GConstOkAt H bud env U v M vNameEq ⟨1, eqIndTyK⟩ [l] := by
  have hBl := H.inBound_down (Nat.le_succ _) hBs
  have hB1 : InBound ((VLevel.imax l (.succ .zero)).eval v) := inBound_imax H hBl H.inBound_one
  have hB2 : InBound ((VLevel.imax l (.imax l (.succ .zero))).eval v) := inBound_imax H hBl hB1
  have hBtot : InBound ((VLevel.imax (.succ l) (.imax l (.imax l (.succ .zero)))).eval v) :=
    inBound_imax H hBs hB2
  have hSlM := (isGTypeAt_gSort H bud env U v hcl hvPos hwl hBs).2
  have hS0M := (isGTypeAt_gSort H bud env U v hcl hvPos (l := .zero) trivial H.inBound_one).2
  have hCarSl := gEffCar_gSort H bud env U v hwl hBl
  have hF2M : ∀ {A}, H.mem A (gSortCar H bud env U v l) →
      H.mem (gPi H bud env U v A fun _ => gSort H bud env U v .zero)
        (gSortCar H bud env U v (.imax l (.succ .zero))) := fun hA =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := l) (w := .succ .zero) hwl trivial hBl
      H.inBound_one hA (fun _ _ => hS0M)).2
  have hF1M : ∀ {A}, H.mem A (gSortCar H bud env U v l) →
      H.mem (gPi H bud env U v A fun _ => gPi H bud env U v A fun _ => gSort H bud env U v .zero)
        (gSortCar H bud env U v (.imax l (.imax l (.succ .zero)))) := fun hA =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := l) (w := .imax l (.succ .zero)) hwl
      ⟨hwl, trivial⟩ hBl hB1 hA (fun _ _ => hF2M hA)).2
  have hStotM := (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ l)
    (w := .imax l (.imax l (.succ .zero))) hwl ⟨hwl, ⟨hwl, trivial⟩⟩ hBs hB2 hSlM
    (fun _ hA => hF1M (hCarSl ▸ hA))).2
  let P : VName → List VLevel → Prop := fun _ _ => False
  have hOk : ∀ {c ci ls'}, env.constants c = some ci → ls'.length = ci.uvars →
      (∀ l' ∈ ls', l'.WF U) → bud.okConst c (ls'.map (VLevel.eval v)) → P c ls' →
      GConstOkAt H bud env U v M c ci ls' := fun _ _ _ _ h => False.elim h
  have hTyEq : eqIndTyK.instL [l] =
      .forallE (.sort l) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) := by
    simp [eqIndTyK, VExpr.instL, VLevel.inst]
  let uTot : VLevel := .imax (.succ l) (.imax l (.imax l (.succ .zero)))
  have hTyP : HasTypeBPure H bud env U v M P [] (eqIndTyK.instL [l]) (.sort uTot) := by
    rw [hTyEq]
    have hb1 : HasTypeBPure H bud env U v M P [.bvar 0, .sort l] (.bvar 1) (.sort l) := by
      simpa [VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U)
        (v := v) (M := M) (Pconst := P) (Γ := [.bvar 0, .sort l]) (.succ .zero)
    exact .forallE (u := .succ l) (w := .imax l (.imax l (.succ .zero))) hwl ⟨hwl, ⟨hwl, trivial⟩⟩
      hBs hB2 (.sort hwl hBs)
      (.forallE (u := l) (w := .imax l (.succ .zero)) hwl ⟨hwl, trivial⟩ hBl hB1 (.bvar .zero)
        (.forallE (u := l) (w := .succ .zero) hwl trivial hBl H.inBound_one hb1
          (.sort trivial H.inBound_one)))
  obtain ⟨hU, hGT, hSp⟩ := gConst_ty_ok_of_pure H bud env U v hcl hvPos hOk (uT := uTot)
    ⟨hwl, ⟨hwl, ⟨hwl, trivial⟩⟩⟩ hBtot hTyP
  let Stot := gPi H bud env U v (gSort H bud env U v l) fun A =>
    gPi H bud env U v A fun _ => gPi H bud env U v A fun _ => gSort H bud env U v .zero
  have hEvTot : gEval H bud env U v M [] (eqIndTyK.instL [l]) = Stot := by
    rw [hTyEq]; simp [Stot, gEval]
  have hMem : H.mem (gEqVal H bud env U v l) (gEffCar H bud env U v Stot) :=
    gLam_mem_gPi H bud env U v hcl hvPos (u := .succ l) (w := .imax l (.imax l (.succ .zero)))
      hwl ⟨hwl, ⟨hwl, trivial⟩⟩ hBs hB2 hSlM (fun _ hA => hF1M (hCarSl ▸ hA)) fun A hA =>
      gLam_mem_gPi H bud env U v hcl hvPos (u := l) (w := .imax l (.succ .zero)) hwl
        ⟨hwl, trivial⟩ hBl hB1 (hCarSl ▸ hA) (fun _ _ => hF2M (hCarSl ▸ hA)) fun a ha =>
        gLam_mem_gPi H bud env U v hcl hvPos (u := l) (w := .succ .zero) hwl trivial hBl
          H.inBound_one (hCarSl ▸ hA) (fun _ _ => hS0M) fun b hb => by
            rw [gEffCar_gSort H bud env U v (l := .zero) trivial H.inBound_zero]
            exact (gEqType_mem_gSortCar H bud env U v hcl hE hwl hBs hokEq (hCarSl ▸ hA) ha hb).2
  refine ⟨hU, hGT, by rw [hEvTot, hMEq]; exact hMem, hSp, fun Δ => ?_⟩
  rw [hEvTot, hMEq]
  have hC0 : ∀ Δ', HasTypeB InBound bud env U v Δ' (.const vNameEq [l]) (eqIndTyK.instL [l]) :=
    fun _ => .constDF hE.hcEq rfl rfl (fun _ h => by simp at h; exact h ▸ hwl)
      (fun _ h => by simp at h; exact h ▸ hwl) (.cons (VLevel.equiv_refl _) .nil)
      (by simpa using hokEq)
  have hclTy : (eqIndTyK.instL [l]).ClosedN 0 := (IsDefEqB.closedN hcl (hTyP.to_hasTypeB hcl)).1
  have hSyn0 : decKSet H (gPiSyn H bud env U v (gSort H bud env U v l) fun A =>
      gPi H bud env U v A fun _ => gPi H bud env U v A fun _ => gSort H bud env U v .zero)
      Δ (eqIndTyK.instL [l]) := by
    have h1 := gSpineSyn_of_isGType H bud env U v M
      (hEvTot.symm ▸ isGType_of_mem_gSortCar H bud env U v hBtot hStotM) (hSp Δ)
    rw [instSub_closed hclTy, hEvTot, gSyn_gPi] at h1; exact h1
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ l)
    (w := .imax l (.imax l (.succ .zero))) hwl ⟨hwl, ⟨hwl, trivial⟩⟩ hBs hB2 hSlM
    (fun _ hA => hF1M (hCarSl ▸ hA)) hMem ⟨_, hSyn0, hC0 Δ⟩ fun pre1 Δ1 A eA _ hA hRA => ?_
  have hAM : H.mem A (gSortCar H bud env U v l) := hCarSl ▸ hA
  have hSA1 : decKSet H (gSyn H A) Δ1 eA := by rwa [gEffRel_gSort H bud env U v hwl hBl hAM] at hRA
  have hSp1 := (hTyEq ▸ hSp Δ1).2.2 [] Δ1 A eA (.refl _) (by simpa [gEval] using hA)
    (by simpa [gEval] using hRA)
  have hEv1 : gEval H bud env U v M [A] (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) =
      gPi H bud env U v A fun _ => gPi H bud env U v A fun _ => gSort H bud env U v .zero := by
    simp [gEval]
  have hSyn1 : decKSet H (gPiSyn H bud env U v A fun _ =>
      gPi H bud env U v A fun _ => gSort H bud env U v .zero) Δ1
      (.forallE eA (.forallE (eA.liftN 1 0) (.sort .zero))) := by
    have h1 := gSpineSyn_of_isGType H bud env U v M
      (hEv1.symm ▸ isGType_of_mem_gSortCar H bud env U v hB2 (hF1M hAM)) hSp1
    rw [hEv1, gSyn_gPi] at h1; simpa [vExprInstSub, VExpr.liftN_zero] using h1
  have heATy1 : HasTypeB InBound bud env U v Δ1 eA (.sort l) :=
    (gSyn_tyEqGen_of_mem H bud env U v hAM hSA1 hSA1).to_isDefEqB hwl hBs
  have hApp1 : HasTypeB InBound bud env U v Δ1 (.app (.const vNameEq [l]) eA)
      (.forallE eA (.forallE (eA.liftN 1 0) (.sort .zero))) := by
    have h0 := IsDefEqB.appDF (hTyEq ▸ hC0 Δ1) heATy1
    simp [VExpr.inst, VExpr.liftN_zero] at h0; exact h0
  have hMem1 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ l)
    (w := .imax l (.imax l (.succ .zero))) hwl ⟨hwl, ⟨hwl, trivial⟩⟩ hBs hB2 hSlM
    (fun _ hA' => hF1M (hCarSl ▸ hA')) hMem hA
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := l) (w := .imax l (.succ .zero)) hwl
    ⟨hwl, trivial⟩ hBl hB1 hAM (fun _ _ => hF2M hAM) hMem1
    ⟨_, hSyn1, by simpa [VExpr.liftN] using hApp1⟩ fun pre2 Δ2 a ea hcc2 ha hRa => ?_
  have hSp2 := hSp1.2.2 pre2 Δ2 a ea hcc2 (by simpa [gEval] using ha) (by simpa [gEval] using hRa)
  have hEv2 : gEval H bud env U v M [a, A] (.forallE (.bvar 1) (.sort .zero)) =
      gPi H bud env U v A fun _ => gSort H bud env U v .zero := by simp [gEval]
  have hSyn2 : decKSet H (gPiSyn H bud env U v A fun _ => gSort H bud env U v .zero) Δ2
      (.forallE (eA.liftN pre2.length 0) (.sort .zero)) := by
    have h1 := gSpineSyn_of_isGType H bud env U v M
      (hEv2.symm ▸ isGType_of_mem_gSortCar H bud env U v hB1 (hF2M hAM)) hSp2
    rw [hEv2, gSyn_gPi] at h1; simpa [vExprInstSub, VExpr.liftN_zero] using h1
  have hRA2 : gEffRel H bud env U v (gSort H bud env U v l) A Δ2 (eA.liftN pre2.length 0) :=
    gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ l) hcl hBs hSlM hA hcc2 hRA
  have hSA2 : decKSet H (gSyn H A) Δ2 (eA.liftN pre2.length 0) := by
    rwa [gEffRel_gSort H bud env U v hwl hBl hAM] at hRA2
  have heATy2 : HasTypeB InBound bud env U v Δ2 (eA.liftN pre2.length 0) (.sort l) :=
    (gSyn_tyEqGen_of_mem H bud env U v hAM hSA2 hSA2).to_isDefEqB hwl hBs
  have heaTy2 : HasTypeB InBound bud env U v Δ2 ea (eA.liftN pre2.length 0) :=
    gEffRel_hasType_of_mem H bud env U v hBl hAM ha hRa hSA2
  have hApp2 : HasTypeB InBound bud env U v Δ2
      (.app (.app (.const vNameEq [l]) (eA.liftN pre2.length 0)) ea)
      (.forallE (eA.liftN pre2.length 0) (.sort .zero)) := by
    have h0 := IsDefEqB.appDF (hTyEq ▸ hC0 Δ2) heATy2
    simp [VExpr.inst, VExpr.liftN_zero] at h0
    have h1 := IsDefEqB.appDF h0 heaTy2
    simp [VExpr.inst, VExpr.inst_liftN] at h1; exact h1
  have hMem2 := gApp_mem_gPi H bud env U v hcl hvPos (u := l) (w := .imax l (.succ .zero)) hwl
    ⟨hwl, trivial⟩ hBl hB1 hAM (fun _ _ => hF2M hAM) hMem1 ha
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := l) (w := .succ .zero) hwl trivial hBl
    H.inBound_one hAM (fun _ _ => hS0M) hMem2 ⟨_, hSyn2, by simpa [VExpr.liftN] using hApp2⟩
    fun pre3 Δ3 b eb hcc3 hb hRb => ?_
  have hApp3 : gApp H (gApp H (gApp H (gEqVal H bud env U v l) A) a) b =
      gEqType H bud env U v l A a b := by
    unfold gEqVal
    rw [gApp_gLam H bud env U v hA, gApp_gLam H bud env U v ha, gApp_gLam H bud env U v hb]
  rw [hApp3, gEffRel_gSort H bud env U v (l := .zero) trivial H.inBound_zero
    (gEqType_mem_gSortCar H bud env U v hcl hE hwl hBs hokEq hAM ha hb).2]
  have hRA3 := gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ l) hcl hBs hSlM hA hcc3 hRA2
  have hSA3 : decKSet H (gSyn H A) Δ3 ((eA.liftN pre2.length 0).liftN pre3.length 0) := by
    rwa [gEffRel_gSort H bud env U v hwl hBl hAM] at hRA3
  have hRa3 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl hAM ha hcc3 hRa
  simpa [VExpr.apps, VExpr.liftN] using
    gEqType_syn_self H bud env U v hE hwl hBs hokEq hAM ha hb hSA3 hRa3 hRb

@[expose] noncomputable def gEqReflVal (l : VLevel) : H.Val :=
  gLam H bud env U v (gSort H bud env U v l) fun A => gLam H bud env U v A fun _ => H.empty

theorem gEqReflVal_congr {l1 l2 : VLevel} (hw1 : l1.WF U) (hw2 : l2.WF U) (heq : l1.Equiv l2)
    (hBl1 : InBound (l1.eval v)) :
    gEqReflVal H bud env U v l1 = gEqReflVal H bud env U v l2 := by
  unfold gEqReflVal; rw [gSort_congr_lvl H bud env U v hw1 hw2 heq hBl1]

theorem gEqRefl_const_ok {M : VName → List VLevel → H.Val} (hcl : env.Closed)
    (hvPos : ∀ i < U, 1 ≤ v i) (hE : GEqEnv env) {l : VLevel} (hwl : l.WF U)
    (hBs : InBound (l.eval v + 1)) (hokEq : bud.okConst vNameEq [l.eval v])
    (hokRefl : bud.okConst vNameEqRefl [l.eval v])
    (hMEq : M vNameEq [l] = gEqVal H bud env U v l)
    (hMRefl : M vNameEqRefl [l] = gEqReflVal H bud env U v l) :
    GConstOkAt H bud env U v M vNameEqRefl ⟨1, eqReflTyK⟩ [l] := by
  have hBl := H.inBound_down (Nat.le_succ _) hBs
  have hB1 : InBound ((VLevel.imax l .zero).eval v) := inBound_imax H hBl H.inBound_zero
  have hBtot : InBound ((VLevel.imax (.succ l) (.imax l .zero)).eval v) := inBound_imax H hBs hB1
  have hSlM := (isGTypeAt_gSort H bud env U v hcl hvPos hwl hBs).2
  have hCarSl := gEffCar_gSort H bud env U v hwl hBl
  have hF1M : ∀ {A}, H.mem A (gSortCar H bud env U v l) →
      H.mem (gPi H bud env U v A fun a => gEqType H bud env U v l A a a)
        (gSortCar H bud env U v (.imax l .zero)) := fun hA =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := l) (w := .zero) hwl trivial hBl
      H.inBound_zero hA
      (fun _ ha => (gEqType_mem_gSortCar H bud env U v hcl hE hwl hBs hokEq hA ha ha).2)).2
  have hStotM := (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ l)
    (w := .imax l .zero) hwl ⟨hwl, trivial⟩ hBs hB1 hSlM (fun _ hA => hF1M (hCarSl ▸ hA))).2
  let P : VName → List VLevel → Prop := fun c ls => c = vNameEq ∧ ls = [l]
  have hOk : ∀ {c ci ls'}, env.constants c = some ci → ls'.length = ci.uvars →
      (∀ l' ∈ ls', l'.WF U) → bud.okConst c (ls'.map (VLevel.eval v)) → P c ls' →
      GConstOkAt H bud env U v M c ci ls' := by
    rintro c ci ls' hc _ _ _ ⟨rfl, rfl⟩
    rw [hE.hcEq] at hc; injection hc with hci; subst hci
    exact gEq_const_ok H bud env U v hcl hvPos hE hwl hBs hokEq hMEq
  have hTyEq : eqReflTyK.instL [l] =
      .forallE (.sort l) (.forallE (.bvar 0)
        (VExpr.apps (.const vNameEq [l]) [.bvar 1, .bvar 0, .bvar 0])) := by
    simp [eqReflTyK, VExpr.apps, VExpr.instL, VLevel.inst]
  have hTyP : HasTypeBPure H bud env U v M P [] (eqReflTyK.instL [l])
      (.sort (.imax (.succ l) (.imax l .zero))) := by
    rw [hTyEq]
    have hEqC : HasTypeBPure H bud env U v M P [.bvar 0, .sort l] (.const vNameEq [l])
        (eqIndTyK.instL [l]) :=
      .const hE.hcEq rfl (fun _ h => by simp at h; exact h ▸ hwl) (by simpa using hokEq) ⟨rfl, rfl⟩
    simp only [eqIndTyK, VExpr.instL, VLevel.inst, List.getD_cons_zero] at hEqC
    have hb1 : HasTypeBPure H bud env U v M P [.bvar 0, .sort l] (.bvar 1) (.sort l) := by
      simpa [VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U)
        (v := v) (M := M) (Pconst := P) (Γ := [.bvar 0, .sort l]) (.succ .zero)
    have hb0 : HasTypeBPure H bud env U v M P [.bvar 0, .sort l] (.bvar 0) (.bvar 1) := by
      simpa [VExpr.liftN] using HasTypeBPure.bvar (H := H) (bud := bud) (env := env) (U := U)
        (v := v) (M := M) (Pconst := P) (Γ := [.bvar 0, .sort l]) .zero
    have h1 := HasTypeBPure.app hEqC hb1
    simp [VExpr.inst, VExpr.liftN_zero] at h1
    have h2 := HasTypeBPure.app h1 hb0
    simp [VExpr.inst, VExpr.liftN] at h2
    have h3 : HasTypeBPure H bud env U v M P [.bvar 0, .sort l]
        (VExpr.apps (.const vNameEq [l]) [.bvar 1, .bvar 0, .bvar 0]) (.sort .zero) := by
      simpa [VExpr.apps, VExpr.inst] using HasTypeBPure.app h2 hb0
    exact .forallE (u := .succ l) (w := .imax l .zero) hwl ⟨hwl, trivial⟩ hBs hB1 (.sort hwl hBs)
      (.forallE (u := l) (w := .zero) hwl trivial hBl H.inBound_zero (.bvar .zero) h3)
  obtain ⟨hU, hGT, hSp⟩ := gConst_ty_ok_of_pure H bud env U v hcl hvPos hOk
    (uT := .imax (.succ l) (.imax l .zero)) ⟨hwl, ⟨hwl, trivial⟩⟩ hBtot hTyP
  let Stot := gPi H bud env U v (gSort H bud env U v l) fun A =>
    gPi H bud env U v A fun a => gEqType H bud env U v l A a a
  have hEvTot : gEval H bud env U v M [] (eqReflTyK.instL [l]) = Stot := by
    rw [hTyEq]
    simp only [Stot, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, hMEq,
      List.getD_cons_zero, List.getD_cons_succ]
    refine gPi_congr H bud env U v fun A hA => gPi_congr H bud env U v fun a ha => ?_
    unfold gEqVal
    rw [gApp_gLam H bud env U v hA, gApp_gLam H bud env U v ha, gApp_gLam H bud env U v ha]
  have hMem : H.mem (gEqReflVal H bud env U v l) (gEffCar H bud env U v Stot) :=
    gLam_mem_gPi H bud env U v hcl hvPos (u := .succ l) (w := .imax l .zero) hwl ⟨hwl, trivial⟩
      hBs hB1 hSlM (fun _ hA => hF1M (hCarSl ▸ hA)) fun A hA =>
      gLam_mem_gPi H bud env U v hcl hvPos (u := l) (w := .zero) hwl trivial hBl H.inBound_zero
        (hCarSl ▸ hA)
        (fun _ ha =>
          (gEqType_mem_gSortCar H bud env U v hcl hE hwl hBs hokEq (hCarSl ▸ hA) ha ha).2)
        fun a ha => by
          unfold gEqType
          rw [gEffCar_gPropType H bud env U v hcl
            (gEqSynP_isTySyn H bud env U v hcl hE hwl hBs hokEq (hCarSl ▸ hA) ha ha)]
          exact H.mem_singleton.mpr rfl
  refine ⟨hU, hGT, by rw [hEvTot, hMRefl]; exact hMem, hSp, fun Δ => ?_⟩
  rw [hEvTot, hMRefl]
  have hC0 : ∀ Δ', HasTypeB InBound bud env U v Δ' (.const vNameEqRefl [l]) (eqReflTyK.instL [l]) :=
    fun _ => .constDF hE.hcRefl rfl rfl (fun _ h => by simp at h; exact h ▸ hwl)
      (fun _ h => by simp at h; exact h ▸ hwl) (.cons (VLevel.equiv_refl _) .nil)
      (by simpa using hokRefl)
  have hclTy : (eqReflTyK.instL [l]).ClosedN 0 := (IsDefEqB.closedN hcl (hTyP.to_hasTypeB hcl)).1
  have hSyn0 : decKSet H (gPiSyn H bud env U v (gSort H bud env U v l) fun A =>
      gPi H bud env U v A fun a => gEqType H bud env U v l A a a) Δ (eqReflTyK.instL [l]) := by
    have h1 := gSpineSyn_of_isGType H bud env U v M
      (hEvTot.symm ▸ isGType_of_mem_gSortCar H bud env U v hBtot hStotM) (hSp Δ)
    rw [instSub_closed hclTy, hEvTot, gSyn_gPi] at h1; exact h1
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ l) (w := .imax l .zero) hwl
    ⟨hwl, trivial⟩ hBs hB1 hSlM (fun _ hA => hF1M (hCarSl ▸ hA)) hMem ⟨_, hSyn0, hC0 Δ⟩
    fun pre1 Δ1 A eA _ hA hRA => ?_
  have hAM : H.mem A (gSortCar H bud env U v l) := hCarSl ▸ hA
  have hSA1 : decKSet H (gSyn H A) Δ1 eA := by rwa [gEffRel_gSort H bud env U v hwl hBl hAM] at hRA
  have hSp1 := (hTyEq ▸ hSp Δ1).2.2 [] Δ1 A eA (.refl _) (by simpa [gEval] using hA)
    (by simpa [gEval] using hRA)
  have hEv1 : gEval H bud env U v M [A]
      (.forallE (.bvar 0) (VExpr.apps (.const vNameEq [l]) [.bvar 1, .bvar 0, .bvar 0])) =
      gPi H bud env U v A fun a => gEqType H bud env U v l A a a := by
    simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, hMEq,
      List.getD_cons_zero, List.getD_cons_succ]
    refine gPi_congr H bud env U v fun a ha => ?_
    unfold gEqVal
    rw [gApp_gLam H bud env U v hA, gApp_gLam H bud env U v ha, gApp_gLam H bud env U v ha]
  have hSyn1 : decKSet H (gPiSyn H bud env U v A fun a => gEqType H bud env U v l A a a) Δ1
      (.forallE eA (VExpr.apps (.const vNameEq [l]) [eA.liftN 1 0, .bvar 0, .bvar 0])) := by
    have h1 := gSpineSyn_of_isGType H bud env U v M
      (hEv1.symm ▸ isGType_of_mem_gSortCar H bud env U v hB1 (hF1M hAM)) hSp1
    rw [hEv1, gSyn_gPi] at h1; simpa [VExpr.apps, vExprInstSub, VExpr.liftN_zero] using h1
  have heATy1 : HasTypeB InBound bud env U v Δ1 eA (.sort l) :=
    (gSyn_tyEqGen_of_mem H bud env U v hAM hSA1 hSA1).to_isDefEqB hwl hBs
  have hApp1 : HasTypeB InBound bud env U v Δ1 (.app (.const vNameEqRefl [l]) eA)
      (.forallE eA (VExpr.apps (.const vNameEq [l]) [eA.liftN 1 0, .bvar 0, .bvar 0])) := by
    have h0 := IsDefEqB.appDF (hTyEq ▸ hC0 Δ1) heATy1
    simp [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, VExpr.liftN_zero] at h0
    exact h0
  have hMem1 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ l) (w := .imax l .zero) hwl
    ⟨hwl, trivial⟩ hBs hB1 hSlM (fun _ hA' => hF1M (hCarSl ▸ hA')) hMem hA
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := l) (w := .zero) hwl trivial hBl
    H.inBound_zero hAM
    (fun _ ha => (gEqType_mem_gSortCar H bud env U v hcl hE hwl hBs hokEq hAM ha ha).2) hMem1
    ⟨_, hSyn1, by simpa [VExpr.liftN] using hApp1⟩ fun pre2 Δ2 a ea hcc2 ha hRa => ?_
  have hApp2 : gApp H (gApp H (gEqReflVal H bud env U v l) A) a = H.empty := by
    unfold gEqReflVal; rw [gApp_gLam H bud env U v hA, gApp_gLam H bud env U v ha]
  rw [hApp2]; unfold gEqType
  rw [gEffRel_gPropType_iff H bud env U v hcl
    (gEqSynP_isTySyn H bud env U v hcl hE hwl hBs hokEq hAM ha ha)]
  have hRA2 := gEffRel_weaken_ctxConv_aux H bud env U v (l := .succ l) hcl hBs hSlM hA hcc2 hRA
  have hSA2 : decKSet H (gSyn H A) Δ2 (eA.liftN pre2.length 0) := by
    rwa [gEffRel_gSort H bud env U v hwl hBl hAM] at hRA2
  have heATy2 : HasTypeB InBound bud env U v Δ2 (eA.liftN pre2.length 0) (.sort l) :=
    (gSyn_tyEqGen_of_mem H bud env U v hAM hSA2 hSA2).to_isDefEqB hwl hBs
  have heaTy2 : HasTypeB InBound bud env U v Δ2 ea (eA.liftN pre2.length 0) :=
    gEffRel_hasType_of_mem H bud env U v hBl hAM ha hRa hSA2
  have hReflTy : HasTypeB InBound bud env U v Δ2
      (VExpr.apps (.const vNameEqRefl [l]) [eA.liftN pre2.length 0, ea])
      (VExpr.apps (.const vNameEq [l]) [eA.liftN pre2.length 0, ea, ea]) := by
    have h0 := IsDefEqB.appDF (hTyEq ▸ hC0 Δ2) heATy2
    simp [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, VExpr.liftN_zero] at h0
    have h1 := IsDefEqB.appDF h0 heaTy2
    simp [VExpr.inst, VExpr.inst_liftN, VExpr.liftN_zero] at h1
    exact h1
  refine ⟨VExpr.apps (.const vNameEq [l]) [eA.liftN pre2.length 0, ea, ea], ?_, ?_⟩
  · exact gEqSynP_self H bud env U v hE hwl hBs hokEq hAM ha ha hSA2 hRa hRa
  · simpa [VExpr.apps, VExpr.liftN] using hReflTy

/-! ## 3. `Eq.rec.{u, l}` Motive Helper, Congruence, & Glued Eliminator Value -/

theorem gEq_mot_aux (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hE : GEqEnv env)
    {u l : VLevel} (hwu : u.WF U) (hwl : l.WF U)
    (hBuS : InBound (u.eval v + 1)) (hBlS : InBound (l.eval v + 1))
    (hokEq : bud.okConst vNameEq [l.eval v])
    {A a : H.Val} (hAM : H.mem A (gSortCar H bud env U v l))
    (ha : H.mem a (gEffCar H bud env U v A)) :
    let Smot := gPi H bud env U v A fun b =>
      gPi H bud env U v (gEqType H bud env U v l A a b) fun _ => gSort H bud env U v u
    H.mem Smot (gSortCar H bud env U v (.imax l (.imax .zero (.succ u)))) ∧
    (∀ {mot b h}, H.mem mot (gEffCar H bud env U v Smot) →
      H.mem b (gEffCar H bud env U v A) →
      H.mem h (gEffCar H bud env U v (gEqType H bud env U v l A a b)) →
      H.mem (gApp H (gApp H mot b) h) (gSortCar H bud env U v u)) ∧
    (∀ {Δ : List VExpr} {eA ea : VExpr},
      decKSet H (gSyn H A) Δ eA → gEffRel H bud env U v A a Δ ea →
      decKSet H (gSyn H Smot) Δ
        (.forallE eA
          (.forallE (VExpr.apps (.const vNameEq [l]) [eA.liftN 1 0, ea.liftN 1 0, .bvar 0])
            (.sort u)))) ∧
    (∀ {mot : H.Val} {Δ : List VExpr} {em : VExpr} {b : H.Val} {eb : VExpr}
        {h : H.Val} {eh : VExpr},
      H.mem mot (gEffCar H bud env U v Smot) → gEffRel H bud env U v Smot mot Δ em →
      H.mem b (gEffCar H bud env U v A) → gEffRel H bud env U v A b Δ eb →
      H.mem h (gEffCar H bud env U v (gEqType H bud env U v l A a b)) →
      gEffRel H bud env U v (gEqType H bud env U v l A a b) h Δ eh →
      decKSet H (gSyn H (gApp H (gApp H mot b) h)) Δ (.app (.app em eb) eh)) := by
  intro Smot
  have hBu := H.inBound_down (Nat.le_succ _) hBuS
  have hBl := H.inBound_down (Nat.le_succ _) hBlS
  have hB0u : InBound ((VLevel.imax .zero (.succ u)).eval v) := inBound_imax H H.inBound_zero hBuS
  have hSuM := (isGTypeAt_gSort H bud env U v hcl hvPos hwu hBuS).2
  have hF1M : ∀ b, H.mem b (gEffCar H bud env U v A) →
      H.mem (gPi H bud env U v (gEqType H bud env U v l A a b) fun _ => gSort H bud env U v u)
        (gSortCar H bud env U v (.imax .zero (.succ u))) := fun b hb =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .zero) (w := .succ u) trivial hwu
      H.inBound_zero hBuS (gEqType_mem_gSortCar H bud env U v hcl hE hwl hBlS hokEq hAM ha hb).2
      (fun _ _ => hSuM)).2
  have hSmotM := (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := l)
    (w := .imax .zero (.succ u))
    hwl ⟨trivial, hwu⟩ hBl hB0u hAM hF1M).2
  have hAppM : ∀ {mot b h}, H.mem mot (gEffCar H bud env U v Smot) →
      H.mem b (gEffCar H bud env U v A) →
      H.mem h (gEffCar H bud env U v (gEqType H bud env U v l A a b)) →
      H.mem (gApp H (gApp H mot b) h) (gSortCar H bud env U v u) := fun {mot b h} hm hb hh => by
    have h1 := gApp_mem_gPi H bud env U v hcl hvPos (u := l) (w := .imax .zero (.succ u))
      hwl ⟨trivial, hwu⟩ hBl hB0u hAM hF1M hm hb
    have h2 := gApp_mem_gPi H bud env U v hcl hvPos (u := .zero) (w := .succ u) trivial hwu
      H.inBound_zero hBuS (gEqType_mem_gSortCar H bud env U v hcl hE hwl hBlS hokEq hAM ha hb).2
      (fun _ _ => hSuM) h1 hh
    rwa [gEffCar_gSort H bud env U v hwu hBu] at h2
  obtain ⟨_, _, _, synA, _, _, _, _, hAeq, _, _, hTyA, _⟩ :=
    mem_gSortCar_isGTypeAt H bud env U v hAM
  have hSynEq : gSyn H A = synA := by rw [hAeq, gSyn_gType]
  refine ⟨hSmotM, fun hm hb hh => hAppM hm hb hh, fun {Δ eA ea} hSA hRa => ?_,
    fun {mot Δ em b eb h eh} hm hRm hb hRb hh hRh => ?_⟩
  · have heATy : HasTypeB InBound bud env U v Δ eA (.sort l) :=
      (gSyn_tyEqGen_of_mem H bud env U v hAM hSA hSA).to_isDefEqB hwl hBlS
    have hSA1 : decKSet H (gSyn H A) (eA :: Δ) (eA.liftN 1 0) := by
      rw [hSynEq] at hSA ⊢; exact hTyA.2.1 Δ [eA] eA hSA
    have hRa1 : gEffRel H bud env U v A a (eA :: Δ) (ea.liftN 1 0) :=
      gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl hAM ha (pre := [eA]) (.refl _) hRa
    have heaTy1 : HasTypeB InBound bud env U v (eA :: Δ) (ea.liftN 1 0) (eA.liftN 1 0) :=
      gEffRel_hasType_of_mem H bud env U v hBl hAM ha hRa1 hSA1
    have hEqTy1 : HasTypeB InBound bud env U v (eA :: Δ)
        (VExpr.apps (.const vNameEq [l]) [eA.liftN 1 0, ea.liftN 1 0, .bvar 0]) (.sort .zero) := by
      have hC : HasTypeB InBound bud env U v (eA :: Δ) (.const vNameEq [l]) (eqIndTyK.instL [l]) :=
        .constDF hE.hcEq rfl rfl (fun _ h => by simp at h; exact h ▸ hwl)
          (fun _ h => by simp at h; exact h ▸ hwl) (.cons (VLevel.equiv_refl _) .nil)
          (by simpa using hokEq)
      simp only [eqIndTyK, VExpr.instL, VLevel.inst, List.getD_cons_zero] at hC
      have h1 := IsDefEqB.appDF hC
        ((gSyn_tyEqGen_of_mem H bud env U v hAM hSA1 hSA1).to_isDefEqB hwl hBlS)
      simp [VExpr.inst, VExpr.liftN_zero] at h1
      have h2 := IsDefEqB.appDF h1 heaTy1
      simp [VExpr.inst, VExpr.inst_liftN] at h2
      simpa [HasTypeB, VExpr.apps, VExpr.inst] using IsDefEqB.appDF h2 (.bvar .zero)
    rw [gSyn_gPi]; unfold gPiSyn; rw [decKSet_encKSet]
    refine ⟨eA, .forallE (VExpr.apps (.const vNameEq [l]) [eA.liftN 1 0, ea.liftN 1 0, .bvar 0])
      (.sort u), .imax l (.imax .zero (.succ u)), hSA, ?_, ?_,
      .base ⟨.imax l (.imax .zero (.succ u)), ⟨hwl, ⟨trivial, hwu⟩⟩, VLevel.equiv_refl _,
        .forallEDF hBl hB0u heATy
          (.forallEDF H.inBound_zero hBuS hEqTy1 (.sortDF hwu hwu (VLevel.equiv_refl _) hBuS))⟩⟩
    · unfold gPiBodySyn; rw [decKSet_encKSet]
      intro pre' Δ' b eb hcc' hb hRb
      have hSA' : decKSet H (gSyn H A) Δ' (eA.liftN pre'.length 0) := by
        rw [hSynEq] at hSA ⊢; exact hTyA.2.2.1 _ _ _ hcc' (hTyA.2.1 Δ pre' eA hSA)
      have hRa' : gEffRel H bud env U v A a Δ' (ea.liftN pre'.length 0) :=
        gEffRel_weaken_ctxConv_aux H bud env U v hcl hBl hAM ha hcc' hRa
      have hEqTy' := gEq_app_isDefEqB H bud env U v hE hwl hwl (VLevel.equiv_refl _) hBlS hokEq
        hAM ha hb hSA' hSA' hRa' hRa' hRb hRb
      rw [gSyn_gPi]; unfold gPiSyn; rw [decKSet_encKSet]
      have hL1 : ∀ (e : VExpr), ((e.liftN 1 0).liftN pre'.length 1).inst eb 0 =
          e.liftN pre'.length 0 := fun e => by
        rw [VExpr.liftN_liftN_comm e 1 pre'.length 0 0 (Nat.zero_le _)]
        exact VExpr.inst_liftN _ _ 0
      have hInstEq : ((VExpr.forallE (VExpr.apps (.const vNameEq [l])
          [eA.liftN 1 0, ea.liftN 1 0, .bvar 0]) (.sort u)).liftN pre'.length 1).inst eb 0 =
          .forallE (VExpr.apps (.const vNameEq [l])
            [eA.liftN pre'.length 0, ea.liftN pre'.length 0, eb]) (.sort u) := by
        simp [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN, VExpr.inst,
          VExpr.liftN_zero, hL1]
      rw [hInstEq]
      refine ⟨VExpr.apps (.const vNameEq [l]) [eA.liftN pre'.length 0, ea.liftN pre'.length 0, eb],
        .sort u, .imax .zero (.succ u),
        gEqType_syn_self H bud env U v hE hwl hBlS hokEq hAM ha hb hSA' hRa' hRb, ?_, ?_,
        .base ⟨.imax .zero (.succ u), ⟨trivial, hwu⟩, VLevel.equiv_refl _,
          .forallEDF H.inBound_zero hBuS hEqTy' (.sortDF hwu hwu (VLevel.equiv_refl _) hBuS)⟩⟩
      · unfold gPiBodySyn; rw [decKSet_encKSet]
        intro _ Δ'' _ _ _ _ _; unfold gSort; dsimp only; rw [gSyn_gType, decKSet_encKSet]
        exact gSortSyn_self InBound bud env U v hwu Δ''
      · unfold gPiLvl; rw [decLvlSet_encLvlSet]
        refine ⟨.zero, .succ u, ?_, fun _ _ => ?_, VLevel.equiv_refl _⟩
        · unfold gEqType gPropType; dsimp only; rw [gLvl_gType, decLvlSet_encLvlSet]
          exact VLevel.equiv_refl _
        · unfold gSort; dsimp only; rw [gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
    · unfold gPiLvl; rw [decLvlSet_encLvlSet]
      refine ⟨l, .imax .zero (.succ u), ?_, fun b hb => ?_, VLevel.equiv_refl _⟩
      · obtain ⟨_, _, _, _, _, _, _, _, hEqA, _⟩ := mem_gSortCar_isGTypeAt H bud env U v hAM
        rw [hEqA, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
      · obtain ⟨_, _, _, _, _, _, _, _, hEqF, _⟩ := mem_gSortCar_isGTypeAt H bud env U v (hF1M b hb)
        dsimp only; rw [hEqF, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
  · have hEl1 := gEffRel_gPi_elim H bud env U v hcl hvPos (u := l) (w := .imax .zero (.succ u))
      hwl ⟨trivial, hwu⟩ hBl hB0u hAM hF1M hm hb hRm hRb
    have hM1 := gApp_mem_gPi H bud env U v hcl hvPos (u := l) (w := .imax .zero (.succ u))
      hwl ⟨trivial, hwu⟩ hBl hB0u hAM hF1M hm hb
    have hEl2 := gEffRel_gPi_elim H bud env U v hcl hvPos (u := .zero) (w := .succ u) trivial hwu
      H.inBound_zero hBuS (gEqType_mem_gSortCar H bud env U v hcl hE hwl hBlS hokEq hAM ha hb).2
      (fun _ _ => hSuM) hM1 hh hEl1 hRh
    rwa [gEffRel_gSort H bud env U v hwu hBu (hAppM hm hb hh)] at hEl2

theorem gEqRec_app_isDefEqB (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hE : GEqEnv env)
    {u1 u2 l1 l2 : VLevel} (hwu1 : u1.WF U) (hwu2 : u2.WF U) (hequ : u1.Equiv u2)
    (hwl1 : l1.WF U) (hwl2 : l2.WF U) (heql : l1.Equiv l2)
    (hBuS : InBound (u1.eval v + 1)) (hBlS : InBound (l1.eval v + 1))
    (hokEq : bud.okConst vNameEq [l1.eval v])
    (hokRefl : bud.okConst vNameEqRefl [l1.eval v])
    (hokRec : bud.okConst vNameEq.mkRec [u1.eval v, l1.eval v])
    {A a mot minor b h : H.Val} (hAM : H.mem A (gSortCar H bud env U v l1))
    (ha : H.mem a (gEffCar H bud env U v A))
    (hmot : H.mem mot (gEffCar H bud env U v (gPi H bud env U v A fun x =>
      gPi H bud env U v (gEqType H bud env U v l1 A a x) fun _ => gSort H bud env U v u1)))
    (hmin : H.mem minor (gEffCar H bud env U v (gApp H (gApp H mot a) H.empty)))
    (hb : H.mem b (gEffCar H bud env U v A))
    (hh : H.mem h (gEffCar H bud env U v (gEqType H bud env U v l1 A a b)))
    {Δ : List VExpr} {eA1 eA2 ea1 ea2 em1 em2 emin1 emin2 eb1 eb2 eh1 eh2 T : VExpr}
    (hSA1 : decKSet H (gSyn H A) Δ eA1) (hSA2 : decKSet H (gSyn H A) Δ eA2)
    (hRa1 : gEffRel H bud env U v A a Δ ea1) (hRa2 : gEffRel H bud env U v A a Δ ea2)
    (hRm1 : gEffRel H bud env U v (gPi H bud env U v A fun x =>
      gPi H bud env U v (gEqType H bud env U v l1 A a x) fun _ => gSort H bud env U v u1)
      mot Δ em1)
    (hRm2 : gEffRel H bud env U v (gPi H bud env U v A fun x =>
      gPi H bud env U v (gEqType H bud env U v l1 A a x) fun _ => gSort H bud env U v u1)
      mot Δ em2)
    (hRmin1 : gEffRel H bud env U v (gApp H (gApp H mot a) H.empty) minor Δ emin1)
    (hRmin2 : gEffRel H bud env U v (gApp H (gApp H mot a) H.empty) minor Δ emin2)
    (hRb1 : gEffRel H bud env U v A b Δ eb1) (hRb2 : gEffRel H bud env U v A b Δ eb2)
    (hRh1 : gEffRel H bud env U v (gEqType H bud env U v l1 A a b) h Δ eh1)
    (hRh2 : gEffRel H bud env U v (gEqType H bud env U v l1 A a b) h Δ eh2)
    (hTS : decKSet H (gSyn H (gApp H (gApp H mot b) h)) Δ T) :
    IsDefEqB InBound bud env U v Δ
      (VExpr.apps (.const vNameEq.mkRec [u1, l1]) [eA1, ea1, em1, emin1, eb1, eh1])
      (VExpr.apps (.const vNameEq.mkRec [u2, l2]) [eA2, ea2, em2, emin2, eb2, eh2]) T := by
  have hBu := H.inBound_down (Nat.le_succ _) hBuS
  have hBl := H.inBound_down (Nat.le_succ _) hBlS
  have hBmot : InBound ((VLevel.imax l1 (.imax .zero (.succ u1))).eval v) :=
    inBound_imax H hBl (inBound_imax H H.inBound_zero hBuS)
  obtain ⟨hSmotM, hAppM, hSmotSyn, hAppSyn⟩ :=
    gEq_mot_aux H bud env U v hcl hvPos hE hwu1 hwl1 hBuS hBlS hokEq hAM ha
  have hReflM : H.mem H.empty (gEffCar H bud env U v (gEqType H bud env U v l1 A a a)) := by
    unfold gEqType
    rw [gEffCar_gPropType H bud env U v hcl
      (gEqSynP_isTySyn H bud env U v hcl hE hwl1 hBlS hokEq hAM ha ha)]
    exact H.mem_singleton.mpr rfl
  have hA12 : IsDefEqB InBound bud env U v Δ eA1 eA2 (.sort l1) :=
    (gSyn_tyEqGen_of_mem H bud env U v hAM hSA1 hSA2).to_isDefEqB hwl1 hBlS
  have ha12 : IsDefEqB InBound bud env U v Δ ea1 ea2 eA1 :=
    gEffRel_defeq_of_mem H bud env U v hBl hAM ha hRa1 hRa2 hSA1
  have hm12 := gEffRel_defeq_of_mem H bud env U v hBmot hSmotM hmot hRm1 hRm2 (hSmotSyn hSA1 hRa1)
  have hReflRel : gEffRel H bud env U v (gEqType H bud env U v l1 A a a) H.empty Δ
      (VExpr.apps (.const vNameEqRefl [l1]) [eA1, ea1]) := by
    unfold gEqType
    rw [gEffRel_gPropType_iff H bud env U v hcl
      (gEqSynP_isTySyn H bud env U v hcl hE hwl1 hBlS hokEq hAM ha ha)]
    have hCR : HasTypeB InBound bud env U v Δ (.const vNameEqRefl [l1]) (eqReflTyK.instL [l1]) :=
      .constDF hE.hcRefl rfl rfl (fun _ h => by simp at h; exact h ▸ hwl1)
        (fun _ h => by simp at h; exact h ▸ hwl1) (.cons (VLevel.equiv_refl _) .nil)
        (by simpa using hokRefl)
    simp only [eqReflTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, VLevel.inst,
      List.map_cons, List.map_nil, List.getD_cons_zero] at hCR
    have h1 := IsDefEqB.appDF hCR (IsDefEqB.refl_l hA12)
    simp [VExpr.inst, VExpr.liftN_zero] at h1
    have h2 : HasTypeB InBound bud env U v Δ
        (VExpr.apps (.const vNameEqRefl [l1]) [eA1, ea1])
        (VExpr.apps (.const vNameEq [l1]) [eA1, ea1, ea1]) := by
      have h2' := IsDefEqB.appDF h1 (IsDefEqB.refl_l ha12)
      simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, VExpr.inst_liftN,
        VExpr.liftN_zero] using h2'
    exact ⟨_, gEqSynP_self H bud env U v hE hwl1 hBlS hokEq hAM ha ha hSA1 hRa1 hRa1, h2⟩
  have hmin12 : IsDefEqB InBound bud env U v Δ emin1 emin2
      (.app (.app em1 ea1) (VExpr.apps (.const vNameEqRefl [l1]) [eA1, ea1])) :=
    gEffRel_defeq_of_mem H bud env U v hBu (hAppM hmot ha hReflM) hmin hRmin1 hRmin2
      (hAppSyn hmot hRm1 ha hRa1 hReflM hReflRel)
  have hb12 : IsDefEqB InBound bud env U v Δ eb1 eb2 eA1 :=
    gEffRel_defeq_of_mem H bud env U v hBl hAM hb hRb1 hRb2 hSA1
  have hh12 : IsDefEqB InBound bud env U v Δ eh1 eh2
      (VExpr.apps (.const vNameEq [l1]) [eA1, ea1, eb1]) :=
    gEffRel_defeq_of_mem H bud env U v (l := .zero) H.inBound_zero
      (gEqType_mem_gSortCar H bud env U v hcl hE hwl1 hBlS hokEq hAM ha hb).2 hh hRh1 hRh2
      (gEqType_syn_self H bud env U v hE hwl1 hBlS hokEq hAM ha hb hSA1 hRa1 hRb1)
  have hRecDF : IsDefEqB InBound bud env U v Δ (.const vNameEq.mkRec [u1, l1])
      (.const vNameEq.mkRec [u2, l2]) (eqRecTyK.instL [u1, l1]) :=
    .constDF hE.hcRec rfl rfl
      (fun _ h => by simp at h; rcases h with rfl | rfl; exact hwu1; exact hwl1)
      (fun _ h => by simp at h; rcases h with rfl | rfl; exact hwu2; exact hwl2)
      (.cons hequ (.cons heql .nil)) (by simpa using hokRec)
  simp only [eqRecTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, VLevel.inst,
    List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at hRecDF
  have hL : ∀ (e a : VExpr) (n : Nat), (e.liftN (n + 1) 0).inst a n = e.liftN n 0 :=
    fun e a n => VExpr.inst_liftN_ge e a n 0 n (Nat.zero_le _) (by omega)
  have h1 := IsDefEqB.appDF hRecDF hA12
  simp [VExpr.inst, VExpr.liftN_zero] at h1
  have h2 := IsDefEqB.appDF h1 ha12
  simp [VExpr.inst, hL, VExpr.liftN_zero] at h2
  have h3 := IsDefEqB.appDF h2 (by simpa [VExpr.apps, List.foldl_cons, List.foldl_nil] using hm12)
  simp [VExpr.inst, hL, VExpr.liftN_zero] at h3
  have h4 := IsDefEqB.appDF h3 (by simpa [VExpr.apps, List.foldl_cons, List.foldl_nil] using hmin12)
  simp [VExpr.inst, hL, VExpr.liftN_zero] at h4
  have h5 := IsDefEqB.appDF h4 hb12
  simp [VExpr.inst, hL, VExpr.liftN_zero] at h5
  have h6 : IsDefEqB InBound bud env U v Δ
      (VExpr.apps (.const vNameEq.mkRec [u1, l1]) [eA1, ea1, em1, emin1, eb1, eh1])
      (VExpr.apps (.const vNameEq.mkRec [u2, l2]) [eA2, ea2, em2, emin2, eb2, eh2])
      (.app (.app em1 eb1) eh1) := by
    have h6' := IsDefEqB.appDF h5
      (by simpa [VExpr.apps, List.foldl_cons, List.foldl_nil] using hh12)
    simpa [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, VExpr.inst_liftN,
      VExpr.liftN_zero] using h6'
  exact (gSyn_tyEqGen_of_mem H bud env U v (hAppM hmot hb hh)
    (hAppSyn hmot hRm1 hb hRb1 hh hRh1) hTS).transfer_isDefEqB hBu h6

@[expose] def eqRecNeutSyn (u l : VLevel) (A a mot minor b h : H.Val)
    (Δ : List VExpr) (e : VExpr) : Prop :=
  let Smot := gPi H bud env U v A fun x =>
    gPi H bud env U v (gEqType H bud env U v l A a x) fun _ => gSort H bud env U v u
  ∃ eA ea em emin eb eh T,
    decKSet H (gSyn H A) Δ eA ∧
    gEffRel H bud env U v A a Δ ea ∧
    gEffRel H bud env U v Smot mot Δ em ∧
    gEffRel H bud env U v (gApp H (gApp H mot a) H.empty) minor Δ emin ∧
    gEffRel H bud env U v A b Δ eb ∧
    gEffRel H bud env U v (gEqType H bud env U v l A a b) h Δ eh ∧
    decKSet H (gSyn H (gApp H (gApp H mot b) h)) Δ T ∧
    IsDefEqB InBound bud env U v Δ e
      (VExpr.apps (.const vNameEq.mkRec [u, l]) [eA, ea, em, emin, eb, eh]) T

@[expose] noncomputable def gEqRecVal (u l : VLevel) : H.Val :=
  gLam H bud env U v (gSort H bud env U v l) fun A =>
    gLam H bud env U v A fun a =>
      gLam H bud env U v
        (gPi H bud env U v A fun x =>
          gPi H bud env U v (gEqType H bud env U v l A a x) fun _ => gSort H bud env U v u)
        fun mot =>
          gLam H bud env U v (gApp H (gApp H mot a) H.empty) fun minor =>
            gLam H bud env U v A fun b =>
              gLam H bud env U v (gEqType H bud env U v l A a b) fun h =>
                @ite _ (b = a) (Classical.propDecidable _) minor
                  (gEffRefl H bud env U v (gApp H (gApp H mot b) h)
                    (encKSet H (eqRecNeutSyn H bud env U v u l A a mot minor b h)))

theorem gEqRecVal_congr (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hE : GEqEnv env)
    {u1 u2 l1 l2 : VLevel} (hwu1 : u1.WF U) (hwu2 : u2.WF U) (hequ : u1.Equiv u2)
    (hwl1 : l1.WF U) (hwl2 : l2.WF U) (heql : l1.Equiv l2)
    (hBuS : InBound (u1.eval v + 1)) (hBlS : InBound (l1.eval v + 1))
    (hokEq : bud.okConst vNameEq [l1.eval v])
    (hokRefl : bud.okConst vNameEqRefl [l1.eval v])
    (hokRec : bud.okConst vNameEq.mkRec [u1.eval v, l1.eval v]) :
    gEqRecVal H bud env U v u1 l1 = gEqRecVal H bud env U v u2 l2 := by
  have hBu := H.inBound_down (Nat.le_succ _) hBuS
  have hBl := H.inBound_down (Nat.le_succ _) hBlS
  have hSl := gSort_congr_lvl H bud env U v hwl1 hwl2 heql hBl
  have hSu := gSort_congr_lvl H bud env U v hwu1 hwu2 hequ hBu
  have hEqC : ∀ A a b, gEqType H bud env U v l1 A a b = gEqType H bud env U v l2 A a b :=
    fun A a b => gEqType_congr H bud env U v heql A a b
  unfold gEqRecVal; simp only [hSl, hSu, hEqC]
  refine gLam_congr H bud env U v fun A hA => gLam_congr H bud env U v fun a ha =>
    gLam_congr H bud env U v fun mot hmot => gLam_congr H bud env U v fun minor hmin =>
    gLam_congr H bud env U v fun b hb => gLam_congr H bud env U v fun h hh => ?_
  by_cases hba : b = a
  · simp [hba]
  · simp only [ite_eq_right hba]; congr 1; apply encKSet_ext; intro Δ e
    have hAM : H.mem A (gSortCar H bud env U v l1) := by
      rwa [← hSl, gEffCar_gSort H bud env U v hwl1 hBl] at hA
    have hmot1 : H.mem mot (gEffCar H bud env U v (gPi H bud env U v A fun x =>
        gPi H bud env U v (gEqType H bud env U v l1 A a x) fun _ => gSort H bud env U v u1)) := by
      simpa only [hSu, hEqC] using hmot
    have hh1 : H.mem h (gEffCar H bud env U v (gEqType H bud env U v l1 A a b)) := by
      simpa only [hEqC] using hh
    constructor
    · rintro ⟨eA, ea, em, emin, eb, eh, T, hSA, hRa, hRm, hRmin, hRb, hRh, hT, he⟩
      refine ⟨eA, ea, em, emin, eb, eh, T, hSA, hRa, by simpa only [hSu, hEqC] using hRm, hRmin,
        hRb, by simpa only [hEqC] using hRh, hT, .trans he ?_⟩
      exact gEqRec_app_isDefEqB H bud env U v hcl hvPos hE hwu1 hwu2 hequ hwl1 hwl2 heql hBuS hBlS
        hokEq hokRefl hokRec hAM ha hmot1 hmin hb hh1 hSA hSA hRa hRa hRm hRm hRmin hRmin hRb hRb
        hRh hRh hT
    · rintro ⟨eA, ea, em, emin, eb, eh, T, hSA, hRa, hRm, hRmin, hRb, hRh, hT, he⟩
      have hRm1 : gEffRel H bud env U v (gPi H bud env U v A fun x =>
          gPi H bud env U v (gEqType H bud env U v l1 A a x) fun _ => gSort H bud env U v u1)
          mot Δ em := by simpa only [hSu, hEqC] using hRm
      have hRh1 : gEffRel H bud env U v (gEqType H bud env U v l1 A a b) h Δ eh := by
        simpa only [hEqC] using hRh
      refine ⟨eA, ea, em, emin, eb, eh, T, hSA, hRa, hRm1, hRmin, hRb, hRh1, hT,
        .trans he (.symm ?_)⟩
      exact gEqRec_app_isDefEqB H bud env U v hcl hvPos hE hwu1 hwu2 hequ hwl1 hwl2 heql hBuS hBlS
        hokEq hokRefl hokRec hAM ha hmot1 hmin hb hh1 hSA hSA hRa hRa hRm1 hRm1 hRmin hRmin hRb hRb
        hRh1 hRh1 hT

end GEqSec

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 GEqEnv
#assert_std3 gEqTagP
#assert_std3 gEqSynP
#assert_std3 gEqType
#assert_std3 gEqType_congr
#assert_std3 gEqType_ne_gFalseType
#assert_std3 gEqType_tag_inj
#assert_std3 gEq_app_isDefEqB
#assert_std3 gEqSynP_isTySyn
#assert_std3 gEqType_mem_gSortCar
#assert_std3 gEqSynP_self
#assert_std3 gEqType_syn_self
#assert_std3 gEqVal
#assert_std3 gEqVal_congr
#assert_std3 gEq_const_ok
#assert_std3 gEqReflVal
#assert_std3 gEqReflVal_congr
#assert_std3 gEqRefl_const_ok
#assert_std3 gEq_mot_aux
#assert_std3 gEqRec_app_isDefEqB
#assert_std3 eqRecNeutSyn
#assert_std3 gEqRecVal
#assert_std3 gEqRecVal_congr

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelEq
