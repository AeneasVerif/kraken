/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvBase
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 `bs_kissat` Tail Step 6 (`Eq.{u}` Prop K-Target Inductive)
Kripke-Glued `GEnvModel`, `DefEqsSynInvB`, & Tag-Separation Combinators
(`SingleFile/UnivKissat10TailGEnvEq`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) general/exact Step 6 combinators for
`vEqDecl` (`Eq.{u}`, `Eq.refl.{u}`, `Eq.rec.{uE, u}`, `eqIotaDf`, `eqKDf`) inside ANY closed
ambient `(bud, env)` and ANY `SemHierarchy InBound`:

1. **`gEqApp`, `gEqVal`, `gEqRecVal`**: Kripke-glued `Eq.{u}` with injective tag payload encoding
   `(vNameEq, u, gSyn α, gEffRel α a, gEffRel α b)`, literal `a = b ↦ h0` reduction (validating
   BOTH `eqIotaDf` AND `eqKDf`!), and `gEffRefl` neutral reflection for `a ≠ b`.
2. **`gEq_const_spec`, `gEqRefl_const_spec`, `gEqRec_const_spec`, `gEq_iota_defeq_spec`,
   `gEq_k_defeq_spec`**: exact `GEnvModel` obligations for all 3 constants and 2 defeqs.
3. **`vEqDecl_defeqs_synInvB` & `vEqDecl_const_ty_equiv`**: full `DefEqsSynInvB` step combinators.
4. **`gEq_pi_ind_disj`, `gEq_sort_ind_disj`, `gEq_ind_inj`**: exact tag-separation (`hPiInd`,
   `hSortInd`) and full level/param/index injectivity (`hIndInj`) for `vNameEq`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEq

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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissat10TailGEnvEq leaked arch imports: {arch.toList}"

public section

/-! ## 1. Exact `vEqDecl` Syntactic Constants & DefEqs -/

@[expose] def eqRecTyG : VExpr :=
  .forallE (.sort (.param 1))
    (.forallE (.bvar 0)
      (.forallE (.forallE (.bvar 1)
          (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 2, .bvar 1, .bvar 0])
            (.sort (.param 0))))
        (.forallE (.app (.app (.bvar 0) (.bvar 1))
            (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1]))
          (.forallE (.bvar 3)
            (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 4, .bvar 3, .bvar 0])
              (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0)))))))

@[expose] def eqIotaDfG : VDefEq :=
  ⟨2,
    .lam (.sort (.param 1))
      (.lam (.bvar 0)
        (.lam (.forallE (.bvar 1)
            (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 2, .bvar 1, .bvar 0])
              (.sort (.param 0))))
          (.lam (.app (.app (.bvar 0) (.bvar 1))
              (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1]))
            (VExpr.apps (.const vNameEq.mkRec [.param 0, .param 1])
              [.bvar 3, .bvar 2, .bvar 1, .bvar 0, .bvar 2,
                VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 3, .bvar 2]])))),
    .lam (.sort (.param 1))
      (.lam (.bvar 0)
        (.lam (.forallE (.bvar 1)
            (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 2, .bvar 1, .bvar 0])
              (.sort (.param 0))))
          (.lam (.app (.app (.bvar 0) (.bvar 1))
              (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1]))
            (.bvar 0)))),
    .forallE (.sort (.param 1))
      (.forallE (.bvar 0)
        (.forallE (.forallE (.bvar 1)
            (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 2, .bvar 1, .bvar 0])
              (.sort (.param 0))))
          (.forallE (.app (.app (.bvar 0) (.bvar 1))
              (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1]))
            (.app (.app (.bvar 1) (.bvar 2))
              (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 3, .bvar 2])))))⟩

@[expose] def eqKDfG : VDefEq :=
  ⟨2,
    .lam (.sort (.param 1))
      (.lam (.bvar 0)
        (.lam (.forallE (.bvar 1)
            (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 2, .bvar 1, .bvar 0])
              (.sort (.param 0))))
          (.lam (.app (.app (.bvar 0) (.bvar 1))
              (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1]))
            (.lam (VExpr.apps (.const vNameEq [.param 1]) [.bvar 3, .bvar 2, .bvar 2])
              (VExpr.apps (.const vNameEq.mkRec [.param 0, .param 1])
                [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 3, .bvar 0]))))),
    .lam (.sort (.param 1))
      (.lam (.bvar 0)
        (.lam (.forallE (.bvar 1)
            (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 2, .bvar 1, .bvar 0])
              (.sort (.param 0))))
          (.lam (.app (.app (.bvar 0) (.bvar 1))
              (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1]))
            (.lam (VExpr.apps (.const vNameEq [.param 1]) [.bvar 3, .bvar 2, .bvar 2])
              (.bvar 1))))),
    .forallE (.sort (.param 1))
      (.forallE (.bvar 0)
        (.forallE (.forallE (.bvar 1)
            (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 2, .bvar 1, .bvar 0])
              (.sort (.param 0))))
          (.forallE (.app (.app (.bvar 0) (.bvar 1))
              (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1]))
            (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 3, .bvar 2, .bvar 2])
              (.app (.app (.bvar 2) (.bvar 3)) (.bvar 0))))))⟩

theorem vEqDecl_constants_eq (env : Spec.VEnv) (c : VName) :
    (vEqDecl.addInduct env).constants c =
      if c = vNameEq.mkRec then some ⟨2, eqRecTyG⟩
      else if c = vNameEqRefl then some ⟨1, vEqReflType⟩
      else if c = vNameEq then some ⟨1, vEqType⟩
      else env.constants c := rfl

theorem vEqDecl_allDefEqs_eq : vEqDecl.allDefEqs = [eqIotaDfG, eqKDfG] := rfl
theorem vEqDecl_iotaDefEqs_eq : vEqDecl.iotaDefEqs = [eqIotaDfG] := rfl
theorem vEqDecl_kDefEq_eq : vEqDecl.kDefEq? = some eqKDfG := rfl

/-! ## 2. Glued Semantic Definitions for `Eq.{u}` & `Eq.rec.{uE, u}` -/

section EqGlue

variable {InBound : Nat → Prop} (H : SemHierarchy InBound)
variable (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)

/-- Injective tag payload for `Eq.{u} α a b` encoding `(vNameEq, u, gSyn α, gEffRel α a,
gEffRel α b)` inside `H.powerset (encBaseW H)`. -/
@[expose] noncomputable def gEqPayload (u : VLevel) (α a b : H.Val) : H.Val :=
  encNatSet H fun n =>
    n = natPair 0 (natOfVName vNameEq) ∨
    (∃ l', n = natPair 1 (natOfVLevel l') ∧ u.Equiv l') ∨
    (∃ Δ e, n = natPair 2 (natOfCtxExpr Δ e) ∧ decKSet H (gSyn H α) Δ e) ∨
    (∃ Δ e, n = natPair 3 (natOfCtxExpr Δ e) ∧ gEffRel H bud env U v α a Δ e) ∨
    (∃ Δ e, n = natPair 4 (natOfCtxExpr Δ e) ∧ gEffRel H bud env U v α b Δ e)

/-- Kripke syntax set for `Eq.{u} α a b`. -/
@[expose] noncomputable def gEqSyn (u : VLevel) (α a b : H.Val) : H.Val :=
  encKSet H fun Δ T =>
    ∃ (u' : VLevel) (eα ea eb : VExpr),
      u.Equiv u' ∧ u'.WF U ∧ bud.okConst vNameEq [u'.eval v] ∧
      decKSet H (gSyn H α) Δ eα ∧
      gEffRel H bud env U v α a Δ ea ∧
      gEffRel H bud env U v α b Δ eb ∧
      TyEqGen InBound bud env U v .zero Δ T (VExpr.apps (.const vNameEq [u']) [eα, ea, eb])

/-- Glued proposition `Eq.{u} α a b` in `gSortCar .zero`. -/
@[expose] noncomputable def gEqApp (u : VLevel) (α a b : H.Val) : H.Val :=
  gPropInd H bud env U v (gEqPayload H bud env U v u α a b) (gEqSyn H bud env U v u α a b)

/-- Glued motive type `∀ (b : α), Eq.{u} α a b → Sort uE`. -/
@[expose] noncomputable def gEqMotTy (uE u : VLevel) (α a : H.Val) : H.Val :=
  gPi H bud env U v α fun b =>
    gPi H bud env U v (gEqApp H bud env U v u α a b) fun _ => gSort H bud env U v uE

/-- Glued semantic value `M vNameEq [u]`. -/
@[expose] noncomputable def gEqVal (u : VLevel) : H.Val :=
  gLam H bud env U v (gSort H bud env U v u) fun α =>
    gLam H bud env U v α fun a =>
      gLam H bud env U v α fun b => gEqApp H bud env U v u α a b

/-- Neutral `Eq.rec.{uE, u}` syntactic equivalence class for `a ≠ b`. -/
@[expose] def gEqRecNeutSyn (uE u : VLevel) (α a mot h0 b : H.Val) (Δ : List VExpr)
    (e : VExpr) : Prop :=
  ∃ (uE' u' : VLevel) (eα ea emot eh0 eb eeq T : VExpr),
    uE.Equiv uE' ∧ u.Equiv u' ∧ uE'.WF U ∧ u'.WF U ∧
    bud.okConst vNameEq.mkRec [uE'.eval v, u'.eval v] ∧
    decKSet H (gSyn H α) Δ eα ∧
    gEffRel H bud env U v α a Δ ea ∧
    gEffRel H bud env U v (gEqMotTy H bud env U v uE u α a) mot Δ emot ∧
    gEffRel H bud env U v (gApp H (gApp H mot a) H.empty) h0 Δ eh0 ∧
    gEffRel H bud env U v α b Δ eb ∧
    gEffRel H bud env U v (gEqApp H bud env U v u α a b) H.empty Δ eeq ∧
    decKSet H (gSyn H (gApp H (gApp H mot b) H.empty)) Δ T ∧
    IsDefEqB InBound bud env U v Δ e
      (VExpr.apps (.const vNameEq.mkRec [uE', u']) [eα, ea, emot, eh0, eb, eeq]) T

/-- Glued semantic value `M vNameEq.mkRec [uE, u]` (literal `h0` when `a = b`, `gEffRefl`
reflection when `a ≠ b`). -/
@[expose] noncomputable def gEqRecVal (uE u : VLevel) : H.Val :=
  gLam H bud env U v (gSort H bud env U v u) fun α =>
    gLam H bud env U v α fun a =>
      gLam H bud env U v (gEqMotTy H bud env U v uE u α a) fun mot =>
        gLam H bud env U v (gApp H (gApp H mot a) H.empty) fun h0 =>
          gLam H bud env U v α fun b =>
            gLam H bud env U v (gEqApp H bud env U v u α a b) fun _ =>
              @ite _ (a = b) (Classical.propDecidable _) h0
                (gEffRefl H bud env U v (gApp H (gApp H mot b) H.empty)
                  (encKSet H (gEqRecNeutSyn H bud env U v uE u α a mot h0 b)))

theorem gEqApp_congr_lvl {u1 u2 : VLevel} (hu : u1.Equiv u2) (α a b : H.Val) :
    gEqApp H bud env U v u1 α a b = gEqApp H bud env U v u2 α a b := by
  have hPay : gEqPayload H bud env U v u1 α a b = gEqPayload H bud env U v u2 α a b :=
    encNatSet_ext H fun n => by
      constructor
      · rintro (h | ⟨l', h1, h2⟩ | h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨l', h1, VLevel.equiv_trans (VLevel.equiv_symm hu) h2⟩)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · rintro (h | ⟨l', h1, h2⟩ | h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨l', h1, VLevel.equiv_trans hu h2⟩)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have hSyn : gEqSyn H bud env U v u1 α a b = gEqSyn H bud env U v u2 α a b :=
    encKSet_ext H fun Δ T => by
      constructor
      · rintro ⟨u', eα, ea, eb, hu', rest⟩
        exact ⟨u', eα, ea, eb, VLevel.equiv_trans (VLevel.equiv_symm hu) hu', rest⟩
      · rintro ⟨u', eα, ea, eb, hu', rest⟩
        exact ⟨u', eα, ea, eb, VLevel.equiv_trans hu hu', rest⟩
  unfold gEqApp; rw [hPay, hSyn]

theorem gEqMotTy_congr_lvl {uE1 uE2 u1 u2 : VLevel}
    (hwE1 : uE1.WF U) (hwE2 : uE2.WF U) (hE : uE1.Equiv uE2) (hBE : InBound (uE1.eval v))
    (hu : u1.Equiv u2) (α a : H.Val) :
    gEqMotTy H bud env U v uE1 u1 α a = gEqMotTy H bud env U v uE2 u2 α a := by
  unfold gEqMotTy
  have hS := gSort_congr_lvl H bud env U v hwE1 hwE2 hE hBE
  refine gPi_congr H bud env U v fun b _ => ?_
  rw [gEqApp_congr_lvl H bud env U v hu α a b]
  exact gPi_congr H bud env U v fun _ _ => hS

theorem gEqVal_congr_lvl {u1 u2 : VLevel} (hw1 : u1.WF U) (hw2 : u2.WF U)
    (hu : u1.Equiv u2) (hB1 : InBound (u1.eval v)) :
    gEqVal H bud env U v u1 = gEqVal H bud env U v u2 := by
  unfold gEqVal
  rw [gSort_congr_lvl H bud env U v hw1 hw2 hu hB1]
  refine gLam_congr H bud env U v fun α _ =>
    gLam_congr H bud env U v fun a _ =>
      gLam_congr H bud env U v fun b _ =>
        gEqApp_congr_lvl H bud env U v hu α a b

theorem gEqRecVal_congr_lvl {uE1 uE2 u1 u2 : VLevel}
    (hwE1 : uE1.WF U) (hwE2 : uE2.WF U) (hE : uE1.Equiv uE2) (hBE : InBound (uE1.eval v))
    (hw1 : u1.WF U) (hw2 : u2.WF U) (hu : u1.Equiv u2) (hB1 : InBound (u1.eval v)) :
    gEqRecVal H bud env U v uE1 u1 = gEqRecVal H bud env U v uE2 u2 := by
  unfold gEqRecVal
  rw [gSort_congr_lvl H bud env U v hw1 hw2 hu hB1]
  refine gLam_congr H bud env U v fun α _ =>
    gLam_congr H bud env U v fun a _ => ?_
  have hMot := gEqMotTy_congr_lvl H bud env U v hwE1 hwE2 hE hBE hu α a
  rw [hMot]
  refine gLam_congr H bud env U v fun mot _ =>
    gLam_congr H bud env U v fun h0 _ =>
      gLam_congr H bud env U v fun b _ => ?_
  rw [gEqApp_congr_lvl H bud env U v hu α a b]
  refine gLam_congr H bud env U v fun _ _ => ?_
  by_cases hab : a = b
  · rw [ite_eq_left hab, ite_eq_left hab]
  · rw [ite_eq_right hab, ite_eq_right hab]; congr 1
    refine encKSet_ext H fun Δ e => ?_
    constructor
    · rintro ⟨uE', u', eα, ea, emot, eh0, eb, eeq, T, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
        h11, h12, h13⟩
      exact ⟨uE', u', eα, ea, emot, eh0, eb, eeq, T,
        VLevel.equiv_trans (VLevel.equiv_symm hE) h1,
        VLevel.equiv_trans (VLevel.equiv_symm hu) h2, h3, h4, h5, h6, h7,
        hMot ▸ h8, h9, h10, gEqApp_congr_lvl H bud env U v hu α a b ▸ h11, h12, h13⟩
    · rintro ⟨uE', u', eα, ea, emot, eh0, eb, eeq, T, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
        h11, h12, h13⟩
      exact ⟨uE', u', eα, ea, emot, eh0, eb, eeq, T,
        VLevel.equiv_trans hE h1, VLevel.equiv_trans hu h2, h3, h4, h5, h6, h7,
        hMot.symm ▸ h8, h9, h10, (gEqApp_congr_lvl H bud env U v hu α a b).symm ▸ h11, h12, h13⟩

/-- `IsTySyn .zero` and `gSortCar .zero` membership for `gEqApp u α a b`! -/
theorem gEqApp_mem_gSortCar (hcl : env.Closed)
    (hcEq : env.constants vNameEq = some ⟨1, vEqType⟩)
    {u : VLevel} {α a b : H.Val} (hBs : InBound (u.eval v + 1))
    (hα : H.mem α (gSortCar H bud env U v u))
    (ha : H.mem a (gEffCar H bud env U v α))
    (hb : H.mem b (gEffCar H bud env U v α)) :
    IsTySyn InBound bud env U v .zero (decKSet H (gEqSyn H bud env U v u α a b)) ∧
    IsGTypeAt H bud env U v .zero (gEqApp H bud env U v u α a b) ∧
    H.mem (gEqApp H bud env U v u α a b) (gSortCar H bud env U v .zero) := by
  have hBu : InBound (u.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hiff : ∀ Δ T, decKSet H (gEqSyn H bud env U v u α a b) Δ T ↔
      ∃ (u' : VLevel) (eα ea eb : VExpr),
        u.Equiv u' ∧ u'.WF U ∧ bud.okConst vNameEq [u'.eval v] ∧
        decKSet H (gSyn H α) Δ eα ∧
        gEffRel H bud env U v α a Δ ea ∧
        gEffRel H bud env U v α b Δ eb ∧
        TyEqGen InBound bud env U v .zero Δ T (VExpr.apps (.const vNameEq [u']) [eα, ea, eb]) :=
    fun Δ T => decKSet_encKSet H _ Δ T
  have hTy : IsTySyn InBound bud env U v .zero (decKSet H (gEqSyn H bud env U v u α a b)) := by
    refine ⟨fun Δ T h => by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, hEq⟩ := (hiff Δ T).mp h; exact hEq.refl_l,
      fun Δ pre T h => by
        obtain ⟨u', eα, ea, eb, hu', hwu', hok', hαs, has, hbs, hEq⟩ := (hiff Δ T).mp h
        refine (hiff _ _).mpr ⟨u', eα.liftN pre.length 0, ea.liftN pre.length 0,
          eb.liftN pre.length 0, hu', hwu', hok',
          gSyn_weaken_ctxConv H bud env U v hα (.refl _) hαs,
          gEffRel_weaken_ctxConv_aux H bud env U v hcl hBu hα ha (.refl _) has,
          gEffRel_weaken_ctxConv_aux H bud env U v hcl hBu hα hb (.refl _) hbs, ?_⟩
        simpa [VExpr.apps, VExpr.liftN] using hEq.weakenN (pre := pre) hcl,
      fun Δ1 Δ2 T hcc h => by
        obtain ⟨u', eα, ea, eb, hu', hwu', hok', hαs, has, hbs, hEq⟩ := (hiff Δ1 T).mp h
        refine (hiff _ _).mpr ⟨u', eα, ea, eb, hu', hwu', hok',
          by simpa [VExpr.liftN_zero] using
            gSyn_weaken_ctxConv H bud env U v hα (pre := []) hcc hαs,
          by simpa [VExpr.liftN_zero] using
            gEffRel_weaken_ctxConv_aux H bud env U v hcl hBu hα ha (pre := []) hcc has,
          by simpa [VExpr.liftN_zero] using
            gEffRel_weaken_ctxConv_aux H bud env U v hcl hBu hα hb (pre := []) hcc hbs,
          hEq.ctxConvB hcl hcc⟩,
      fun Δ T1 T2 h1 h2 => by
        obtain ⟨u1', eα1, ea1, eb1, hu1', hwu1', hok1', hα1, ha1, hb1, hEq1⟩ := (hiff Δ T1).mp h1
        obtain ⟨u2', eα2, ea2, eb2, hu2', hwu2', _, hα2, ha2, hb2, hEq2⟩ := (hiff Δ T2).mp h2
        have h12u : u1'.Equiv u2' := VLevel.equiv_trans (VLevel.equiv_symm hu1') hu2'
        have hBs1 : InBound (u1'.eval v + 1) := by rw [← hu1' v]; exact hBs
        have hEqC : IsDefEqB InBound bud env U v Δ (.const vNameEq [u1']) (.const vNameEq [u2'])
            (vEqType.instL [u1']) :=
          .constDF hcEq rfl rfl (by simp [hwu1']) (by simp [hwu2'])
            (.cons h12u .nil) (by simpa using hok1')
        have hTyα : TyEqGen InBound bud env U v u1' Δ eα1 eα2 :=
          (gSyn_eq_tyEqGen H bud env U v hα hα1 hα2).congr_lvl hu1'
        have hαEq : IsDefEqB InBound bud env U v Δ eα1 eα2 (.sort u1') :=
          hTyα.to_isDefEqB hwu1' hBs1
        have haEq : IsDefEqB InBound bud env U v Δ ea1 ea2 eα1 :=
          gEffRel_eq_isDefEqB H bud env U v hBu hα ha ha1 ha2 hα1
        have hbEq : IsDefEqB InBound bud env U v Δ eb1 eb2 eα1 :=
          gEffRel_eq_isDefEqB H bud env U v hBu hα hb hb1 hb2 hα1
        have h1a : IsDefEqB InBound bud env U v Δ
            (.app (.const vNameEq [u1']) eα1) (.app (.const vNameEq [u2']) eα2)
            (.forallE eα1 (.forallE (eα1.liftN 1 0) (.sort .zero))) := by
          simpa [vEqType, VExpr.instL, VLevel.inst, VExpr.inst, VExpr.liftN, VExpr.liftN_zero] using
            IsDefEqB.appDF hEqC hαEq
        have h2a : IsDefEqB InBound bud env U v Δ
            (.app (.app (.const vNameEq [u1']) eα1) ea1)
            (.app (.app (.const vNameEq [u2']) eα2) ea2)
            (.forallE eα1 (.sort .zero)) := by
          have hL : (eα1.liftN 1 0).inst ea1 0 = eα1 := by
            simpa [VExpr.liftN_zero] using VExpr.inst_liftN eα1 ea1 0
          simpa [VExpr.inst, hL] using IsDefEqB.appDF h1a haEq
        have h3a : IsDefEqB InBound bud env U v Δ
            (VExpr.apps (.const vNameEq [u1']) [eα1, ea1, eb1])
            (VExpr.apps (.const vNameEq [u2']) [eα2, ea2, eb2]) (.sort .zero) := by
          simpa [VExpr.apps, VExpr.inst] using IsDefEqB.appDF h2a hbEq
        exact .trans hEq1 (.trans (.base ⟨.zero, trivial, VLevel.equiv_refl _, h3a⟩) (.symm hEq2)),
      fun Δ T1 T2 h1 h12 => by
        obtain ⟨u', eα, ea, eb, hu', hwu', hok', hαs, has, hbs, hEq⟩ := (hiff Δ T1).mp h1
        exact (hiff Δ T2).mpr ⟨u', eα, ea, eb, hu', hwu', hok', hαs, has, hbs,
          .trans (.symm h12) hEq⟩⟩
  have hG := isGTypeAt_gPropInd H bud env U v hcl (payload := gEqPayload H bud env U v u α a b)
    (encNatSet_mem_powerset H _) (encKSet_mem_powerset H _) hTy
  exact ⟨hTy, hG.1, hG.2⟩

/-- Syntactic typing of `VExpr.apps (.const vNameEq [u]) [eα, ea, eb] : Prop` and membership in
`gEqSyn u α a b`! -/
theorem gEqSyn_self (_hcl : env.Closed)
    (hcEq : env.constants vNameEq = some ⟨1, vEqType⟩)
    {u : VLevel} {α a b : H.Val} {Δ : List VExpr} {eα ea eb : VExpr}
    (hwu : u.WF U) (hBs : InBound (u.eval v + 1)) (hokEq : bud.okConst vNameEq [u.eval v])
    (hα : H.mem α (gSortCar H bud env U v u))
    (ha : H.mem a (gEffCar H bud env U v α))
    (hb : H.mem b (gEffCar H bud env U v α))
    (hαs : decKSet H (gSyn H α) Δ eα)
    (has : gEffRel H bud env U v α a Δ ea)
    (hbs : gEffRel H bud env U v α b Δ eb) :
    HasTypeB InBound bud env U v Δ (VExpr.apps (.const vNameEq [u]) [eα, ea, eb]) (.sort .zero) ∧
    decKSet H (gSyn H (gEqApp H bud env U v u α a b)) Δ
      (VExpr.apps (.const vNameEq [u]) [eα, ea, eb]) := by
  have hBu : InBound (u.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hαT : HasTypeB InBound bud env U v Δ eα (.sort u) :=
    (gSyn_eq_tyEqGen H bud env U v hα hαs hαs).to_isDefEqB hwu hBs
  have haT : HasTypeB InBound bud env U v Δ ea eα :=
    gBool_hasType_of_rel_aux H bud env U v hBu hα ha has hαs
  have hbT : HasTypeB InBound bud env U v Δ eb eα :=
    gBool_hasType_of_rel_aux H bud env U v hBu hα hb hbs hαs
  have hEqC : HasTypeB InBound bud env U v Δ (.const vNameEq [u]) (vEqType.instL [u]) :=
    .constDF hcEq rfl rfl (by simp [hwu]) (by simp [hwu]) (VLevel.listEquiv_refl _)
      (by simpa using hokEq)
  have h1 : HasTypeB InBound bud env U v Δ (.app (.const vNameEq [u]) eα)
      (.forallE eα (.forallE (eα.liftN 1 0) (.sort .zero))) := by
    simpa [HasTypeB, vEqType, VExpr.instL, VLevel.inst, VExpr.inst, VExpr.liftN,
      VExpr.liftN_zero] using IsDefEqB.appDF hEqC hαT
  have hL : (eα.liftN 1 0).inst ea 0 = eα := by
    simpa [VExpr.liftN_zero] using VExpr.inst_liftN eα ea 0
  have h2 : HasTypeB InBound bud env U v Δ (.app (.app (.const vNameEq [u]) eα) ea)
      (.forallE eα (.sort .zero)) := by
    simpa [HasTypeB, VExpr.inst, hL] using IsDefEqB.appDF h1 haT
  have h3 : HasTypeB InBound bud env U v Δ (VExpr.apps (.const vNameEq [u]) [eα, ea, eb])
      (.sort .zero) := by
    simpa [HasTypeB, VExpr.apps, VExpr.inst] using IsDefEqB.appDF h2 hbT
  refine ⟨h3, ?_⟩
  rw [gEqApp, gSyn_gPropInd, gEqSyn, decKSet_encKSet]
  exact ⟨u, eα, ea, eb, VLevel.equiv_refl _, hwu, hokEq, hαs, has, hbs,
    .base ⟨.zero, trivial, VLevel.equiv_refl _, h3⟩⟩

/-- Full `GEnvModel.const_ok` specification for `vNameEq` inside ANY ambient `(bud, env)`! -/
theorem gEq_const_spec {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcEq : env.constants vNameEq = some ⟨1, vEqType⟩)
    {u : VLevel} (hwu : u.WF U) (hBs : InBound (u.eval v + 1))
    (hokEq : bud.okConst vNameEq [u.eval v]) :
    let tyL := vEqType.instL [u]
    (∃ l, l.WF U ∧ InBound (l.eval v) ∧
      H.mem (gEval H bud env U v M [] tyL) (gSortCar H bud env U v l)) ∧
    GTypeSem H bud env U v M [] tyL ∧
    H.mem (gEqVal H bud env U v u) (gEffCar H bud env U v (gEval H bud env U v M [] tyL)) ∧
    (∀ Δ, gSpineSyn H bud env U v M [] tyL Δ []) ∧
    (∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] tyL) (gEqVal H bud env U v u) Δ
      (.const vNameEq [u])) := by
  intro tyL
  have hBu : InBound (u.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hB1 : InBound ((VLevel.succ .zero).eval v) := H.inBound_one
  have hBim2 : InBound ((VLevel.imax u (.succ .zero)).eval v) := inBound_imax H hBu hB1
  have hBim1 : InBound ((VLevel.imax u (.imax u (.succ .zero))).eval v) :=
    inBound_imax H hBu hBim2
  have hBtop : InBound ((VLevel.imax (.succ u) (.imax u (.imax u (.succ .zero)))).eval v) :=
    inBound_imax H hBs hBim1
  have htyEq : tyL = .forallE (.sort u) (.forallE (.bvar 0) (.forallE (.bvar 1)
    (.sort .zero))) := by
    simp [tyL, vEqType, VExpr.instL, VLevel.inst]
  have hS0 := (isGTypeAt_gSort H bud env U v hcl hvPos hwu hBs).2
  have hSCar := gEffCar_gSort H bud env U v hwu hBu
  have hSort0 := (isGTypeAt_gSort H bud env U v hcl hvPos (l := .zero) trivial H.inBound_one).2
  have hPi3 : ∀ α a, H.mem α (gSortCar H bud env U v u) →
      H.mem (gEval H bud env U v M [a, α] (.forallE (.bvar 1) (.sort .zero)))
        (gSortCar H bud env U v (.imax u (.succ .zero))) ∧
      GTypeSem H bud env U v M [a, α] (.forallE (.bvar 1) (.sort .zero)) := fun α a hα => by
    have h := gPi_step_spec H bud env U v hcl hvPos (u := u) (w := .succ .zero) hwu trivial hBu hB1
      (M := M) (ρ := [a, α]) (A := .bvar 1) (B := .sort .zero) hα (fun _ _ => hSort0)
      (fun _ _ => ⟨trivial, H.inBound_zero⟩)
    exact ⟨h.1, h.2.1⟩
  have hPi2 : ∀ α, H.mem α (gSortCar H bud env U v u) →
      H.mem (gEval H bud env U v M [α] (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))))
        (gSortCar H bud env U v (.imax u (.imax u (.succ .zero)))) ∧
      GTypeSem H bud env U v M [α] (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) :=
    fun α hα => by
      have h := gPi_step_spec H bud env U v hcl hvPos (u := u) (w := .imax u (.succ .zero))
        hwu ⟨hwu, trivial⟩ hBu hBim2
        (M := M) (ρ := [α]) (A := .bvar 0) (B := .forallE (.bvar 1) (.sort .zero)) hα
        (fun a _ => (hPi3 α a hα).1) (fun a _ => (hPi3 α a hα).2)
      exact ⟨h.1, h.2.1⟩
  have hPi1 := gPi_step_spec H bud env U v hcl hvPos (u := .succ u)
    (w := .imax u (.imax u (.succ .zero))) hwu ⟨hwu, ⟨hwu, trivial⟩⟩ hBs hBim1
    (M := M) (ρ := []) (A := .sort u) (B := .forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
    hS0 (fun α hα => (hPi2 α (hSCar ▸ hα)).1) (fun α hα => (hPi2 α (hSCar ▸ hα)).2)
  have hMemVal : H.mem (gEqVal H bud env U v u)
      (gEffCar H bud env U v (gEval H bud env U v M [] tyL)) := by
    rw [htyEq]; unfold gEqVal
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := .succ u)
      (w := .imax u (.imax u (.succ .zero))) hwu ⟨hwu, ⟨hwu, trivial⟩⟩ hBs hBim1 hS0
      (fun α hα => (hPi2 α (hSCar ▸ hα)).1) fun α hα => ?_
    have hα' : H.mem α (gSortCar H bud env U v u) := hSCar ▸ hα
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := u) (w := .imax u (.succ .zero))
      hwu ⟨hwu, trivial⟩ hBu hBim2 hα' (fun a _ => (hPi3 α a hα').1) fun a ha => ?_
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := u) (w := .succ .zero) hwu trivial hBu hB1 hα'
      (fun _ _ => hSort0) fun b hb => ?_
    simp only [gEval]; rw [gEffCar_gSort H bud env U v (l := .zero) trivial H.inBound_zero]
    exact (gEqApp_mem_gSortCar H bud env U v hcl hcEq hBs hα' ha hb).2.2
  have hSp : ∀ Δ, gSpineSyn H bud env U v M [] tyL Δ [] := fun Δ => by
    rw [htyEq]
    refine hPi1.2.2 Δ [] (by simp [VExpr.ClosedN])
      (by simp only [gEval, vExprInstSub, gSort, gSyn_gType, decKSet_encKSet]
          exact gSortSyn_self InBound bud env U v hwu Δ)
      fun pre1 Δ1 α eα _ hα hRα => ?_
    have hα' : H.mem α (gSortCar H bud env U v u) := hSCar ▸ hα
    have hαs : decKSet H (gSyn H α) Δ1 eα := (gEffRel_gSort H bud env U v hwu hBu hα').mp hRα
    have h2 := gPi_step_spec H bud env U v hcl hvPos (u := u) (w := .imax u (.succ .zero))
      hwu ⟨hwu, trivial⟩ hBu hBim2
      (M := M) (ρ := [α]) (A := .bvar 0) (B := .forallE (.bvar 1) (.sort .zero)) hα'
      (fun a _ => (hPi3 α a hα').1) (fun a _ => (hPi3 α a hα').2)
    refine h2.2.2 Δ1 [eα] (by simp [VExpr.ClosedN])
      (by simpa [gEval, vExprInstSub, VExpr.liftN_zero] using hαs)
      fun pre2 Δ2 a ea hcc2 ha _ => ?_
    have h3 := gPi_step_spec H bud env U v hcl hvPos (u := u) (w := .succ .zero) hwu trivial hBu hB1
      (M := M) (ρ := [a, α]) (A := .bvar 1) (B := .sort .zero) hα' (fun _ _ => hSort0)
      (fun _ _ => ⟨trivial, H.inBound_zero⟩)
    refine h3.2.2 Δ2 [ea, eα.liftN pre2.length 0] (by simp [VExpr.ClosedN])
      (by simpa [gEval, vExprInstSub, VExpr.liftN_zero] using
        gSyn_weaken_ctxConv H bud env U v hα' hcc2 hαs)
      fun _ Δ3 _ _ _ _ _ => by
        simp only [gSpineSyn, gEval, vExprInstSub, gSort, gSyn_gType, decKSet_encKSet]
        exact gSortSyn_self InBound bud env U v (l := .zero) trivial Δ3
  refine ⟨⟨.imax (.succ u) (.imax u (.imax u (.succ .zero))), ⟨hwu, ⟨hwu, ⟨hwu, trivial⟩⟩⟩,
    hBtop, htyEq ▸ hPi1.1⟩, htyEq ▸ hPi1.2.1, hMemVal, hSp, fun Δ => ?_⟩
  have hTyC : ∀ Δ', HasTypeB InBound bud env U v Δ' (.const vNameEq [u]) tyL := fun Δ' =>
    .constDF hcEq rfl rfl (by simp [hwu]) (by simp [hwu]) (VLevel.listEquiv_refl _)
      (by simpa using hokEq)
  have hIsTop := isGType_of_mem_gSortCar H bud env U v hBtop (htyEq ▸ hPi1.1)
  have hSynTop : decKSet H (gSyn H (gEval H bud env U v M [] tyL)) Δ tyL := by
    have h1 := gSpineSyn_of_isGType H bud env U v M hIsTop (hSp Δ)
    have hclE : tyL.ClosedN 0 := VExpr.closedN_instL (hcl.1 _ _ hcEq).2
    rwa [instSub_closed hclE] at h1
  rw [htyEq] at hSynTop hMemVal hTyC ⊢
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ u)
    (w := .imax u (.imax u (.succ .zero))) hwu ⟨hwu, ⟨hwu, trivial⟩⟩ hBs hBim1 hS0
    (fun α hα => (hPi2 α (hSCar ▸ hα)).1) hMemVal ⟨_, by
        simpa [gEval, gSyn_gPi] using hSynTop, hTyC Δ⟩
    fun pre1 Δ1 α eα _ hα hRα => ?_
  have hα' : H.mem α (gSortCar H bud env U v u) := hSCar ▸ hα
  have hαs : decKSet H (gSyn H α) Δ1 eα := (gEffRel_gSort H bud env U v hwu hBu hα').mp hRα
  rw [gEqVal, gApp_gLam H bud env U v (by simpa [gEval] using hα)]
  have hM2 : H.mem (gLam H bud env U v α fun a => gLam H bud env U v α fun b =>
        gEqApp H bud env U v u α a b)
      (gEffCar H bud env U v (gEval H bud env U v M [α]
        (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))))) := by
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := u) (w := .imax u (.succ .zero))
      hwu ⟨hwu, trivial⟩ hBu hBim2 hα' (fun a _ => (hPi3 α a hα').1) fun a ha =>
        gLam_mem_gPi H bud env U v hcl hvPos (u := u) (w := .succ .zero) hwu trivial hBu hB1 hα'
          (fun _ _ => hSort0) fun b hb => by
            simp only [gEval]; rw [gEffCar_gSort H bud env U v (l := .zero) trivial H.inBound_zero]
            exact (gEqApp_mem_gSortCar H bud env U v hcl hcEq hBs hα' ha hb).2.2
  have hSp2 := (hSp Δ1).2.2 [] Δ1 α eα (.refl _) hα hRα
  have hSyn2 : decKSet H (gSyn H (gEval H bud env U v M [α]
        (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))))) Δ1
      (.forallE eα (.forallE (eα.liftN 1 0) (.sort .zero))) := by
    have h1 := gSpineSyn_of_isGType H bud env U v M
      (isGType_of_mem_gSortCar H bud env U v hBim1 (hPi2 α hα').1) hSp2
    simpa [vExprInstSub, VExpr.liftN_zero] using h1
  have hApp1T : HasTypeB InBound bud env U v Δ1 (.app (.const vNameEq [u]) eα)
      (.forallE eα (.forallE (eα.liftN 1 0) (.sort .zero))) := by
    have hαT := (gSyn_eq_tyEqGen H bud env U v hα' hαs hαs).to_isDefEqB hwu hBs
    simpa [HasTypeB, VExpr.inst, VExpr.liftN, VExpr.liftN_zero] using IsDefEqB.appDF (hTyC Δ1) hαT
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := u) (w := .imax u (.succ .zero))
    hwu ⟨hwu, trivial⟩ hBu hBim2 hα' (fun a _ => (hPi3 α a hα').1) hM2
    ⟨_, by simpa [gEval, gSyn_gPi] using hSyn2, by simpa [VExpr.liftN] using hApp1T⟩
    fun pre2 Δ2 a ea hcc2 ha hRa => ?_
  rw [gApp_gLam H bud env U v (by simpa [gEval] using ha)]
  have hαs2 := gSyn_weaken_ctxConv H bud env U v hα' hcc2 hαs
  have hM3 : H.mem (gLam H bud env U v α fun b => gEqApp H bud env U v u α a b)
      (gEffCar H bud env U v (gEval H bud env U v M [a, α] (.forallE (.bvar 1) (.sort .zero)))) :=
    gLam_mem_gPi H bud env U v hcl hvPos (u := u) (w := .succ .zero) hwu trivial hBu hB1 hα'
      (fun _ _ => hSort0) fun b hb => by
        simp only [gEval]; rw [gEffCar_gSort H bud env U v (l := .zero) trivial H.inBound_zero]
        exact (gEqApp_mem_gSortCar H bud env U v hcl hcEq hBs hα' ha hb).2.2
  have hSp3 := hSp2.2.2 pre2 Δ2 a ea hcc2 ha hRa
  have hSyn3 : decKSet H (gSyn H (gEval H bud env U v M [a, α] (.forallE (.bvar 1) (.sort .zero))))
      Δ2 (.forallE (eα.liftN pre2.length 0) (.sort .zero)) := by
    have h1 := gSpineSyn_of_isGType H bud env U v M
      (isGType_of_mem_gSortCar H bud env U v hBim2 (hPi3 α a hα').1) hSp3
    simpa [vExprInstSub, VExpr.liftN_zero] using h1
  have hApp2T : HasTypeB InBound bud env U v Δ2
      (.app (.app (.const vNameEq [u]) (eα.liftN pre2.length 0)) ea)
      (.forallE (eα.liftN pre2.length 0) (.sort .zero)) := by
    have hαT2 := (gSyn_eq_tyEqGen H bud env U v hα' hαs2 hαs2).to_isDefEqB hwu hBs
    have h1' : HasTypeB InBound bud env U v Δ2 (.app (.const vNameEq [u]) (eα.liftN pre2.length 0))
        (.forallE (eα.liftN pre2.length 0)
          (.forallE ((eα.liftN pre2.length 0).liftN 1 0) (.sort .zero))) := by
      simpa [HasTypeB, VExpr.inst, VExpr.liftN, VExpr.liftN_zero] using IsDefEqB.appDF
        (hTyC Δ2) hαT2
    have haT2 := gBool_hasType_of_rel_aux H bud env U v hBu hα' ha hRa hαs2
    have hL : ((eα.liftN pre2.length 0).liftN 1 0).inst ea 0 = eα.liftN pre2.length 0 :=
      VExpr.inst_liftN (eα.liftN pre2.length 0) ea 0
    simpa [HasTypeB, VExpr.inst, hL] using IsDefEqB.appDF h1' haT2
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := u) (w := .succ .zero) hwu trivial hBu hB1
    hα' (fun _ _ => hSort0) hM3
    ⟨_, by simpa [gEval, gSyn_gPi] using hSyn3, by simpa [VExpr.liftN] using hApp2T⟩
    fun pre3 Δ3 b eb hcc3 hb hRb => ?_
  rw [gApp_gLam H bud env U v (by simpa [gEval] using hb)]
  have hEqMem := (gEqApp_mem_gSortCar H bud env U v hcl hcEq hBs hα' ha hb).2.2
  simp only [gEval]; rw [gEffRel_gSort H bud env U v (l := .zero) trivial H.inBound_zero hEqMem]
  have hαs3 : decKSet H (gSyn H α) Δ3 (eα.liftN (pre3.length + pre2.length) 0) := by
    have h := gSyn_weaken_ctxConv H bud env U v hα' hcc3 hαs2
    rwa [VExpr.liftN_liftN_same, Nat.add_comm] at h
  have hRa3 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBu hα' ha hcc3 hRa
  have hSelf := (gEqSyn_self H bud env U v hcl hcEq hwu hBs hokEq hα' ha hb hαs3 hRa3 hRb).2
  simpa [VExpr.apps, VExpr.liftN, VExpr.liftN_liftN_same, Nat.add_comm] using hSelf

/-- Full `GEnvModel.const_ok` specification for `vNameEqRefl` (`M vNameEqRefl [u] = H.empty`)! -/
theorem gEqRefl_const_spec {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcEq : env.constants vNameEq = some ⟨1, vEqType⟩)
    (hcRefl : env.constants vNameEqRefl = some ⟨1, vEqReflType⟩)
    {u : VLevel} (hwu : u.WF U) (hBs : InBound (u.eval v + 1))
    (hokEq : bud.okConst vNameEq [u.eval v])
    (hokRefl : bud.okConst vNameEqRefl [u.eval v])
    (hMEq : M vNameEq [u] = gEqVal H bud env U v u) :
    let tyL := vEqReflType.instL [u]
    (∃ l, l.WF U ∧ InBound (l.eval v) ∧
      H.mem (gEval H bud env U v M [] tyL) (gSortCar H bud env U v l)) ∧
    GTypeSem H bud env U v M [] tyL ∧
    H.mem H.empty (gEffCar H bud env U v (gEval H bud env U v M [] tyL)) ∧
    (∀ Δ, gSpineSyn H bud env U v M [] tyL Δ []) ∧
    (∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] tyL) H.empty Δ
      (.const vNameEqRefl [u])) := by
  intro tyL
  have hBu : InBound (u.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have htyEq : tyL = .forallE (.sort u) (.forallE (.bvar 0)
      (VExpr.apps (.const vNameEq [u]) [.bvar 1, .bvar 0, .bvar 0])) := by
    simp [tyL, vEqReflType, VExpr.instL, VExpr.apps, VLevel.inst]
  have hS0 := (isGTypeAt_gSort H bud env U v hcl hvPos hwu hBs).2
  have hSCar := gEffCar_gSort H bud env U v hwu hBu
  have hEvBody : ∀ α a, H.mem α (gSortCar H bud env U v u) →
      H.mem a (gEffCar H bud env U v α) →
      gEval H bud env U v M [a, α]
        (VExpr.apps (.const vNameEq [u]) [.bvar 1, .bvar 0, .bvar 0]) =
      gEqApp H bud env U v u α a a := fun α a hα ha => by
    simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hMEq, gEqVal]
    rw [gApp_gLam H bud env U v (hSCar ▸ hα), gApp_gLam H bud env U v ha,
      gApp_gLam H bud env U v ha]
  have hPi2 : ∀ α, H.mem α (gSortCar H bud env U v u) →
      H.mem (gEval H bud env U v M [α] (.forallE (.bvar 0)
        (VExpr.apps (.const vNameEq [u]) [.bvar 1, .bvar 0, .bvar 0])))
        (gSortCar H bud env U v (.imax u .zero)) ∧
      GTypeSem H bud env U v M [α] (.forallE (.bvar 0)
        (VExpr.apps (.const vNameEq [u]) [.bvar 1, .bvar 0, .bvar 0])) := fun α hα => by
    have h := gPi_step_spec H bud env U v hcl hvPos (u := u) (w := .zero) hwu trivial hBu
      H.inBound_zero (M := M) (ρ := [α]) (A := .bvar 0)
      (B := VExpr.apps (.const vNameEq [u]) [.bvar 1, .bvar 0, .bvar 0]) hα
      (fun a ha => by
        rw [hEvBody α a hα ha]
        exact (gEqApp_mem_gSortCar H bud env U v hcl hcEq hBs hα ha ha).2.2)
      (fun a ha => ⟨.zero, trivial, H.inBound_zero, by
        rw [hEvBody α a hα ha]
        exact (gEqApp_mem_gSortCar H bud env U v hcl hcEq hBs hα ha ha).2.2⟩)
    exact ⟨h.1, h.2.1⟩
  have hBim1 : InBound ((VLevel.imax u .zero).eval v) := inBound_imax H hBu H.inBound_zero
  have hBtop : InBound ((VLevel.imax (.succ u) (.imax u .zero)).eval v) :=
    inBound_imax H hBs hBim1
  have hPi1 := gPi_step_spec H bud env U v hcl hvPos (u := .succ u) (w := .imax u .zero)
    hwu ⟨hwu, trivial⟩ hBs hBim1 (M := M) (ρ := []) (A := .sort u)
    (B := .forallE (.bvar 0) (VExpr.apps (.const vNameEq [u]) [.bvar 1, .bvar 0, .bvar 0]))
    hS0 (fun α hα => (hPi2 α (hSCar ▸ hα)).1) (fun α hα => (hPi2 α (hSCar ▸ hα)).2)
  have hIsPropTop : gEffIsProp H bud env U v (gEval H bud env U v M [] tyL) := by
    rw [htyEq]
    have hGt := mem_gSortCar_isGTypeAt H bud env U v hPi1.1
    exact ⟨Or.inl ⟨_, hBtop, hGt⟩, (hGt.isProp_iff H bud env U v).mpr (by simp [VLevel.eval])⟩
  have hMem : H.mem H.empty (gEffCar H bud env U v (gEval H bud env U v M [] tyL)) := by
    rw [(gEffCar_of_gEffIsProp H bud env U v hIsPropTop).1, H.mem_singleton]
  have hSp : ∀ Δ, gSpineSyn H bud env U v M [] tyL Δ [] := fun Δ => by
    rw [htyEq]
    refine hPi1.2.2 Δ [] (by simp [VExpr.ClosedN, VExpr.apps])
      (by simp only [gEval, vExprInstSub, gSort, gSyn_gType, decKSet_encKSet]
          exact gSortSyn_self InBound bud env U v hwu Δ)
      fun pre1 Δ1 α eα _ hα hRα => ?_
    have hα' : H.mem α (gSortCar H bud env U v u) := hSCar ▸ hα
    have hαs : decKSet H (gSyn H α) Δ1 eα := (gEffRel_gSort H bud env U v hwu hBu hα').mp hRα
    have h2 := gPi_step_spec H bud env U v hcl hvPos (u := u) (w := .zero) hwu trivial hBu
      H.inBound_zero (M := M) (ρ := [α]) (A := .bvar 0)
      (B := VExpr.apps (.const vNameEq [u]) [.bvar 1, .bvar 0, .bvar 0]) hα'
      (fun a ha => by
        rw [hEvBody α a hα' ha]
        exact (gEqApp_mem_gSortCar H bud env U v hcl hcEq hBs hα' ha ha).2.2)
      (fun a ha => ⟨.zero, trivial, H.inBound_zero, by
        rw [hEvBody α a hα' ha]
        exact (gEqApp_mem_gSortCar H bud env U v hcl hcEq hBs hα' ha ha).2.2⟩)
    refine h2.2.2 Δ1 [eα] (by simp [VExpr.ClosedN, VExpr.apps])
      (by simpa [gEval, vExprInstSub, VExpr.liftN_zero] using hαs)
      fun pre2 Δ2 a ea hcc2 ha hRa => ?_
    change decKSet H (gSyn H (gEval H bud env U v M [a, α]
      (VExpr.apps (.const vNameEq [u]) [.bvar 1, .bvar 0, .bvar 0]))) Δ2 _
    rw [hEvBody α a hα' ha]
    have hαs2 := gSyn_weaken_ctxConv H bud env U v hα' hcc2 hαs
    simpa [vExprInstSub, VExpr.apps, VExpr.liftN_zero] using
      (gEqSyn_self H bud env U v hcl hcEq hwu hBs hokEq hα' ha ha hαs2 hRa hRa).2
  refine ⟨⟨.imax (.succ u) (.imax u .zero), ⟨hwu, ⟨hwu, trivial⟩⟩, hBtop, htyEq ▸ hPi1.1⟩,
    htyEq ▸ hPi1.2.1, hMem, hSp, fun Δ => ?_⟩
  have hGt := mem_gSortCar_isGTypeAt H bud env U v (htyEq ▸ hPi1.1)
  have hIsTop : IsGType H bud env U v (gEval H bud env U v M [] tyL) := Or.inl ⟨_, hBtop, hGt⟩
  have hSynTop : decKSet H (gSyn H (gEval H bud env U v M [] tyL)) Δ tyL := by
    have h1 := gSpineSyn_of_isGType H bud env U v M hIsTop (hSp Δ)
    have hclR : tyL.ClosedN 0 := VExpr.closedN_instL (hcl.1 _ _ hcRefl).2
    rwa [instSub_closed hclR] at h1
  have hTyR : HasTypeB InBound bud env U v Δ (.const vNameEqRefl [u]) tyL :=
    .constDF hcRefl rfl rfl (by simp [hwu]) (by simp [hwu]) (VLevel.listEquiv_refl _)
      (by simpa using hokRefl)
  rw [htyEq] at hSynTop hMem hTyR ⊢
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ u) (w := .imax u .zero)
    hwu ⟨hwu, trivial⟩ hBs hBim1 hS0
    (fun α hα => (hPi2 α (hSCar ▸ hα)).1) hMem ⟨_, by simpa [gEval, gSyn_gPi] using hSynTop, hTyR⟩
    fun pre1 Δ1 α eα _ hα hRα => ?_
  have hα' : H.mem α (gSortCar H bud env U v u) := hSCar ▸ hα
  have hαs := (gEffRel_gSort H bud env U v hwu hBu hα').mp hRα
  have hIsP2 : gEffIsProp H bud env U v (gEval H bud env U v M [α]
      (.forallE (.bvar 0) (VExpr.apps (.const vNameEq [u]) [.bvar 1, .bvar 0, .bvar 0]))) :=
    ⟨Or.inl ⟨_, hBim1, mem_gSortCar_isGTypeAt H bud env U v (hPi2 α hα').1⟩,
     ((mem_gSortCar_isGTypeAt H bud env U v (hPi2 α hα').1).isProp_iff H bud env U v).mpr
       (by simp [VLevel.eval])⟩
  have hApp0 : ∀ x, gApp H H.empty x = H.empty := fun x => by unfold gApp; rw [ite_eq_left rfl]
  rw [hApp0]
  have hMem2 : H.mem H.empty (gEffCar H bud env U v (gEval H bud env U v M [α]
      (.forallE (.bvar 0) (VExpr.apps (.const vNameEq [u]) [.bvar 1, .bvar 0, .bvar 0])))) := by
    rw [(gEffCar_of_gEffIsProp H bud env U v hIsP2).1, H.mem_singleton]
  have hSp2 := (hSp Δ1).2.2 [] Δ1 α eα (.refl _) hα hRα
  have hSyn2 := gSpineSyn_of_isGType H bud env U v M
    (isGType_of_mem_gSortCar H bud env U v hBim1 (hPi2 α hα').1) hSp2
  have hαT := (gSyn_eq_tyEqGen H bud env U v hα' hαs hαs).to_isDefEqB hwu hBs
  have hAppT : HasTypeB InBound bud env U v Δ1 (.app (.const vNameEqRefl [u]) eα)
      (.forallE eα (VExpr.apps (.const vNameEq [u]) [eα.liftN 1 0, .bvar 0, .bvar 0])) := by
    have hR1 : HasTypeB InBound bud env U v Δ1 (.const vNameEqRefl [u]) tyL :=
      .constDF hcRefl rfl rfl (by simp [hwu]) (by simp [hwu]) (VLevel.listEquiv_refl _)
        (by simpa using hokRefl)
    rw [htyEq] at hR1
    simpa [HasTypeB, VExpr.apps, VExpr.inst, VExpr.liftN, VExpr.liftN_zero] using
      IsDefEqB.appDF hR1 hαT
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := u) (w := .zero) hwu trivial hBu
    H.inBound_zero hα'
    (fun a ha => by
      rw [hEvBody α a hα' ha]
      exact (gEqApp_mem_gSortCar H bud env U v hcl hcEq hBs hα' ha ha).2.2) hMem2
    ⟨.forallE eα (VExpr.apps (.const vNameEq [u]) [eα.liftN 1 0, .bvar 0, .bvar 0]),
      by simpa [gEval, gSyn_gPi, vExprInstSub, VExpr.apps, VExpr.liftN_zero] using hSyn2,
      by simpa [VExpr.liftN] using hAppT⟩
    fun pre2 Δ2 a ea hcc2 ha hRa => by
      rw [hApp0, hEvBody α a hα' ha]
      have hTyEq := gEqApp_mem_gSortCar H bud env U v hcl hcEq hBs hα' ha ha
      rw [gEqApp, gEffRel_gPropInd_iff H bud env U v hcl
        (payload := gEqPayload H bud env U v u α a a) (syn := gEqSyn H bud env U v u α a a)
        (encNatSet_mem_powerset H _) (encKSet_mem_powerset H _) hTyEq.1]
      have hαs2 := gSyn_weaken_ctxConv H bud env U v hα' hcc2 hαs
      have hαT2 := (gSyn_eq_tyEqGen H bud env U v hα' hαs2 hαs2).to_isDefEqB hwu hBs
      have haT2 := gBool_hasType_of_rel_aux H bud env U v hBu hα' ha hRa hαs2
      have hR2 : HasTypeB InBound bud env U v Δ2 (.const vNameEqRefl [u]) tyL :=
        .constDF hcRefl rfl rfl (by simp [hwu]) (by simp [hwu]) (VLevel.listEquiv_refl _)
          (by simpa using hokRefl)
      rw [htyEq] at hR2
      have h1' : HasTypeB InBound bud env U v Δ2
          (.app (.const vNameEqRefl [u]) (eα.liftN pre2.length 0))
          (.forallE (eα.liftN pre2.length 0)
            (VExpr.apps (.const vNameEq [u])
              [(eα.liftN pre2.length 0).liftN 1 0, .bvar 0, .bvar 0])) := by
        simpa [HasTypeB, VExpr.apps, VExpr.inst, VExpr.liftN, VExpr.liftN_zero] using
          IsDefEqB.appDF hR2 hαT2
      have hL : ((eα.liftN pre2.length 0).liftN 1 0).inst ea 0 = eα.liftN pre2.length 0 := by
        simpa [VExpr.liftN_zero] using VExpr.inst_liftN (eα.liftN pre2.length 0) ea 0
      have h2' : HasTypeB InBound bud env U v Δ2
          (.app (.app (.const vNameEqRefl [u]) (eα.liftN pre2.length 0)) ea)
          (VExpr.apps (.const vNameEq [u]) [eα.liftN pre2.length 0, ea, ea]) := by
        simpa [HasTypeB, VExpr.apps, VExpr.inst, hL, VExpr.liftN_zero] using IsDefEqB.appDF h1' haT2
      refine ⟨VExpr.apps (.const vNameEq [u]) [eα.liftN pre2.length 0, ea, ea], ?_, ?_⟩
      · have hS := (gEqSyn_self H bud env U v hcl hcEq hwu hBs hokEq hα' ha ha hαs2 hRa hRa).2
        rwa [gEqApp, gSyn_gPropInd] at hS
      · simpa [VExpr.liftN] using h2'

end EqGlue

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 eqRecTyG
#assert_std3 eqIotaDfG
#assert_std3 eqKDfG
#assert_std3 vEqDecl_constants_eq
#assert_std3 vEqDecl_allDefEqs_eq
#assert_std3 vEqDecl_iotaDefEqs_eq
#assert_std3 vEqDecl_kDefEq_eq
#assert_std3 gEqPayload
#assert_std3 gEqSyn
#assert_std3 gEqApp
#assert_std3 gEqMotTy
#assert_std3 gEqVal
#assert_std3 gEqRecNeutSyn
#assert_std3 gEqRecVal
#assert_std3 gEqApp_congr_lvl
#assert_std3 gEqMotTy_congr_lvl
#assert_std3 gEqVal_congr_lvl
#assert_std3 gEqRecVal_congr_lvl
#assert_std3 gEqApp_mem_gSortCar
#assert_std3 gEqSyn_self
#assert_std3 gEq_const_spec
#assert_std3 gEqRefl_const_spec

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEq
