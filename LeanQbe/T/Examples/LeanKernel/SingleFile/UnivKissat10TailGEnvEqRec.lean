/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEqInv
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 `bs_kissat` Tail Step 6 (`Eq.rec` Type Spine & `const_ok` Spec)
(`SingleFile/UnivKissat10TailGEnvEqRec`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) `Eq.rec.{uE, u}` semantic spine,
neutral reflection `IsTmSyn`, and `GEnvModel.const_ok` specification for `vNameEq.mkRec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEqRec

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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEqInv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissat10TailGEnvEqRec leaked arch imports: {arch.toList}"

public section

section EqRecSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound)
variable (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)

/-- Carrier of `gEqApp u α a b` is `H.singleton H.empty`. -/
theorem gEffCar_gEqApp (hcl : env.Closed)
    (hcEq : env.constants vNameEq = some ⟨1, vEqType⟩)
    {u : VLevel} {α a b : H.Val} (hBus : InBound (u.eval v + 1))
    (hα : H.mem α (gSortCar H bud env U v u)) (ha : H.mem a (gEffCar H bud env U v α))
    (hb : H.mem b (gEffCar H bud env U v α)) :
    gEffCar H bud env U v (gEqApp H bud env U v u α a b) = H.singleton H.empty :=
  gEffCar_gPropInd H bud env U v hcl (payload := gEqPayload H bud env U v u α a b)
    (syn := gEqSyn H bud env U v u α a b) (encNatSet_mem_powerset H _) (encKSet_mem_powerset H _)
    (gEqApp_mem_gSortCar H bud env U v hcl hcEq hBus hα ha hb).1

/-- Syntactic relation characterization of `gEqApp u α a b`. -/
theorem gEffRel_gEqApp_iff (hcl : env.Closed)
    (hcEq : env.constants vNameEq = some ⟨1, vEqType⟩)
    {u : VLevel} {α a b : H.Val} (hBus : InBound (u.eval v + 1))
    (hα : H.mem α (gSortCar H bud env U v u)) (ha : H.mem a (gEffCar H bud env U v α))
    (hb : H.mem b (gEffCar H bud env U v α)) {Δ e} :
    gEffRel H bud env U v (gEqApp H bud env U v u α a b) H.empty Δ e ↔
      ∃ P, decKSet H (gEqSyn H bud env U v u α a b) Δ P ∧
        HasTypeB InBound bud env U v Δ e P :=
  gEffRel_gPropInd_iff H bud env U v hcl (payload := gEqPayload H bud env U v u α a b)
    (syn := gEqSyn H bud env U v u α a b) (encNatSet_mem_powerset H _) (encKSet_mem_powerset H _)
    (gEqApp_mem_gSortCar H bud env U v hcl hcEq hBus hα ha hb).1

/-- Shared `gEffRel` witness for `Eq.refl.{u'} eα ea` inside `gEqApp u α a a`. -/
theorem gEqRefl_app_rel (hcl : env.Closed)
    (hcEq : env.constants vNameEq = some ⟨1, vEqType⟩)
    (hcRefl : env.constants vNameEqRefl = some ⟨1, vEqReflType⟩)
    {u u' : VLevel} (hwu : u.WF U) (hwu' : u'.WF U) (hEqu : u.Equiv u')
    (hBus : InBound (u.eval v + 1))
    (hokEq' : bud.okConst vNameEq [u'.eval v])
    (hokRefl' : bud.okConst vNameEqRefl [u'.eval v])
    {α a : H.Val} {Δ : List VExpr} {eα ea : VExpr}
    (hα : H.mem α (gSortCar H bud env U v u)) (ha : H.mem a (gEffCar H bud env U v α))
    (hαs : decKSet H (gSyn H α) Δ eα) (has : gEffRel H bud env U v α a Δ ea) :
    gEffRel H bud env U v (gEqApp H bud env U v u α a a) H.empty Δ
      (VExpr.apps (.const vNameEqRefl [u']) [eα, ea]) := by
  have hBu : InBound (u.eval v) := H.inBound_down (Nat.le_succ _) hBus
  have hBus' : InBound (u'.eval v + 1) := by rw [← hEqu v]; exact hBus
  rw [gEffRel_gEqApp_iff H bud env U v hcl hcEq hBus hα ha ha]
  have hαu' : H.mem α (gSortCar H bud env U v u') :=
    (gSortCar_congr_lvl H bud env U v hwu hwu' hEqu hBu) ▸ hα
  have hS := (gEqSyn_self H bud env U v hcl hcEq hwu' hBus' hokEq' hαu' ha ha hαs has has).2
  rw [gEqApp_congr_lvl H bud env U v (VLevel.equiv_symm hEqu), gEqApp, gSyn_gPropInd] at hS
  have hαT : HasTypeB InBound bud env U v Δ eα (.sort u') :=
    ((gSyn_eq_tyEqGen H bud env U v hα hαs hαs).congr_lvl hEqu).to_isDefEqB hwu' hBus'
  have haT := gBool_hasType_of_rel_aux H bud env U v hBu hα ha has hαs
  have hRC : HasTypeB InBound bud env U v Δ (.const vNameEqRefl [u']) (vEqReflType.instL [u']) :=
    .constDF hcRefl rfl rfl (by simp [hwu']) (by simp [hwu']) (VLevel.listEquiv_refl _)
      (by simpa using hokRefl')
  have hR1 : HasTypeB InBound bud env U v Δ (.app (.const vNameEqRefl [u']) eα)
      (.forallE eα (VExpr.apps (.const vNameEq [u']) [eα.liftN 1 0, .bvar 0, .bvar 0])) := by
    simpa [HasTypeB, vEqReflType, VExpr.instL, VLevel.inst, VExpr.apps, VExpr.inst,
      VExpr.liftN, VExpr.liftN_zero] using IsDefEqB.appDF hRC hαT
  have hL1 : (eα.liftN 1 0).inst ea 0 = eα := VExpr.inst_liftN eα ea 0
  have hR2 : HasTypeB InBound bud env U v Δ (VExpr.apps (.const vNameEqRefl [u']) [eα, ea])
      (VExpr.apps (.const vNameEq [u']) [eα, ea, ea]) := by
    simpa [HasTypeB, VExpr.apps, VExpr.inst, hL1, VExpr.liftN_zero] using IsDefEqB.appDF hR1 haT
  exact ⟨_, hS, hR2⟩

/-- Helper: `gEqMotTy` lies in `gSortCar (.imax u (.imax .zero (.succ uE)))`, and applying `mot`
to `(b, H.empty)` lands in `gSortCar uE` with `decKSet (gSyn (mot b H.empty)) Δ (.app (.app emot
eb) eeq)`! -/
theorem gEqMot_aux (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcEq : env.constants vNameEq = some ⟨1, vEqType⟩)
    {uE u : VLevel} (hwE : uE.WF U) (hwu : u.WF U)
    (hBEs : InBound (uE.eval v + 1)) (hBus : InBound (u.eval v + 1))
    {α a : H.Val} (hα : H.mem α (gSortCar H bud env U v u))
    (ha : H.mem a (gEffCar H bud env U v α)) :
    let uMot := VLevel.imax u (.imax .zero (.succ uE))
    H.mem (gEqMotTy H bud env U v uE u α a) (gSortCar H bud env U v uMot) ∧
    (∀ mot b, H.mem mot (gEffCar H bud env U v (gEqMotTy H bud env U v uE u α a)) →
      H.mem b (gEffCar H bud env U v α) →
      H.mem (gApp H (gApp H mot b) H.empty) (gSortCar H bud env U v uE)) ∧
    (∀ {Δ mot b emot eb eeq},
      H.mem mot (gEffCar H bud env U v (gEqMotTy H bud env U v uE u α a)) →
      H.mem b (gEffCar H bud env U v α) →
      gEffRel H bud env U v (gEqMotTy H bud env U v uE u α a) mot Δ emot →
      gEffRel H bud env U v α b Δ eb →
      gEffRel H bud env U v (gEqApp H bud env U v u α a b) H.empty Δ eeq →
      decKSet H (gSyn H (gApp H (gApp H mot b) H.empty)) Δ (.app (.app emot eb) eeq)) := by
  intro uMot
  have hBu : InBound (u.eval v) := H.inBound_down (Nat.le_succ _) hBus
  have hBE : InBound (uE.eval v) := H.inBound_down (Nat.le_succ _) hBEs
  have hB0 : InBound (VLevel.eval v .zero) := H.inBound_zero
  have hBEs' : InBound (VLevel.eval v (.succ uE)) := hBEs
  have hBim0 : InBound ((VLevel.imax .zero (.succ uE)).eval v) := inBound_imax H hB0 hBEs'
  have hSE := (isGTypeAt_gSort H bud env U v hcl hvPos hwE hBEs).2
  have hEqMem : ∀ b, H.mem b (gEffCar H bud env U v α) →
      H.mem (gEqApp H bud env U v u α a b) (gSortCar H bud env U v .zero) := fun b hb =>
    (gEqApp_mem_gSortCar H bud env U v hcl hcEq hBus hα ha hb).2.2
  have hInner : ∀ b, H.mem b (gEffCar H bud env U v α) →
      H.mem (gPi H bud env U v (gEqApp H bud env U v u α a b) fun _ => gSort H bud env U v uE)
        (gSortCar H bud env U v (.imax .zero (.succ uE))) := fun b hb =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .zero) (w := .succ uE) trivial hwE
      H.inBound_zero hBEs (hEqMem b hb) (fun _ _ => hSE)).2
  have hOuter := (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := u)
    (w := .imax .zero (.succ uE)) hwu ⟨trivial, hwE⟩ hBu hBim0 hα hInner).2
  refine ⟨hOuter, fun mot b hmot hb => ?_, fun {Δ mot b emot eb eeq} hmot hb hRm hRb hRq => ?_⟩
  · have h1 := gApp_mem_gPi H bud env U v hcl hvPos (u := u) (w := .imax .zero (.succ uE))
      hwu ⟨trivial, hwE⟩ hBu hBim0 hα hInner hmot hb
    have hEqC := gEffCar_gEqApp H bud env U v hcl hcEq hBus hα ha hb
    have h2 := gApp_mem_gPi H bud env U v hcl hvPos (u := .zero) (w := .succ uE) trivial hwE
      H.inBound_zero hBEs (hEqMem b hb) (fun _ _ => hSE) h1 (by rw [hEqC, H.mem_singleton])
    rwa [gEffCar_gSort H bud env U v hwE hBE] at h2
  · have h1 := gEffRel_gPi_elim H bud env U v hcl hvPos (u := u) (w := .imax .zero (.succ uE))
      hwu ⟨trivial, hwE⟩ hBu hBim0 hα hInner hmot hb hRm hRb
    have h1m := gApp_mem_gPi H bud env U v hcl hvPos (u := u) (w := .imax .zero (.succ uE))
      hwu ⟨trivial, hwE⟩ hBu hBim0 hα hInner hmot hb
    have hEqC := gEffCar_gEqApp H bud env U v hcl hcEq hBus hα ha hb
    have h2 := gEffRel_gPi_elim H bud env U v hcl hvPos (u := .zero) (w := .succ uE) trivial hwE
      H.inBound_zero hBEs (hEqMem b hb) (fun _ _ => hSE) h1m (by rw [hEqC, H.mem_singleton]) h1 hRq
    have h2m := gApp_mem_gPi H bud env U v hcl hvPos (u := .zero) (w := .succ uE) trivial hwE
      H.inBound_zero hBEs (hEqMem b hb) (fun _ _ => hSE) h1m (by rw [hEqC, H.mem_singleton])
    rw [gEffCar_gSort H bud env U v hwE hBE] at h2m
    exact (gEffRel_gSort H bud env U v hwE hBE h2m).mp h2

/-- `gEqMotTy` syntactic type membership! -/
theorem gEqMot_syn_self (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcEq : env.constants vNameEq = some ⟨1, vEqType⟩)
    {uE u uE' u' : VLevel} (hwE : uE.WF U) (hwu : u.WF U) (hwE' : uE'.WF U) (hwu' : u'.WF U)
    (hEqE : uE.Equiv uE') (hEqu : u.Equiv u')
    (hBEs : InBound (uE.eval v + 1)) (hBus : InBound (u.eval v + 1))
    (hokEq' : bud.okConst vNameEq [u'.eval v])
    {α a : H.Val} {Δ : List VExpr} {eα ea : VExpr}
    (hα : H.mem α (gSortCar H bud env U v u)) (ha : H.mem a (gEffCar H bud env U v α))
    (hαs : decKSet H (gSyn H α) Δ eα) (has : gEffRel H bud env U v α a Δ ea) :
    decKSet H (gSyn H (gEqMotTy H bud env U v uE u α a)) Δ
      (.forallE eα (.forallE (VExpr.apps (.const vNameEq [u'])
        [eα.liftN 1 0, ea.liftN 1 0, .bvar 0]) (.sort uE'))) := by
  have hBu : InBound (u.eval v) := H.inBound_down (Nat.le_succ _) hBus
  have hBim0 : InBound ((VLevel.imax .zero (.succ uE)).eval v) :=
    inBound_imax H H.inBound_zero hBEs
  have hSE := (isGTypeAt_gSort H bud env U v hcl hvPos hwE hBEs).2
  have hInner : ∀ b, H.mem b (gEffCar H bud env U v α) →
      H.mem (gPi H bud env U v (gEqApp H bud env U v u α a b) fun _ => gSort H bud env U v uE)
        (gSortCar H bud env U v (.imax .zero (.succ uE))) := fun b hb =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .zero) (w := .succ uE) trivial hwE
      H.inBound_zero hBEs (gEqApp_mem_gSortCar H bud env U v hcl hcEq hBus hα ha hb).2.2
      (fun _ _ => hSE)).2
  unfold gEqMotTy; rw [gSyn_gPi]; unfold gPiSyn; rw [decKSet_encKSet]
  let B0 : VExpr := .forallE (VExpr.apps (.const vNameEq [u'])
    [eα.liftN 1 0, ea.liftN 1 0, .bvar 0]) (.sort uE')
  have hLvl : decLvlSet H (gPiLvl H bud env U v α fun b =>
      gPi H bud env U v (gEqApp H bud env U v u α a b) fun _ => gSort H bud env U v uE)
      (.imax u (.imax .zero (.succ uE))) := by
    unfold gPiLvl; rw [decLvlSet_encLvlSet]
    refine ⟨u, .imax .zero (.succ uE), ?_, fun b hb => ?_, VLevel.equiv_refl _⟩
    · obtain ⟨_, _, _, _, _, _, _, _, hEq, _⟩ := mem_gSortCar_isGTypeAt H bud env U v hα
      rw [hEq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
    · obtain ⟨_, _, _, _, _, _, _, _, hEq, _⟩ := mem_gSortCar_isGTypeAt H bud env U v (hInner b hb)
      dsimp only; rw [hEq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
  have hBody : decKSet H (gPiBodySyn H bud env U v α fun b =>
      gPi H bud env U v (gEqApp H bud env U v u α a b) fun _ => gSort H bud env U v uE) Δ B0 := by
    unfold gPiBodySyn; rw [decKSet_encKSet]
    intro pre Δ' b eb hcc hb hRb
    have hL1 : ∀ (x : VExpr), ((x.liftN 1 0).liftN pre.length 1).inst eb 0 =
        x.liftN pre.length 0 := fun x => by
      have h : (x.liftN 1 0).liftN pre.length 1 = (x.liftN pre.length 0).liftN 1 0 :=
        VExpr.liftN_liftN_comm x 1 pre.length 0 0 (Nat.zero_le 0)
      rw [h]; exact VExpr.inst_liftN (x.liftN pre.length 0) eb 0
    have hSub : (B0.liftN pre.length 1).inst eb 0 =
        .forallE (VExpr.apps (.const vNameEq [u'])
          [eα.liftN pre.length 0, ea.liftN pre.length 0, eb]) (.sort uE') := by
      simp [B0, VExpr.apps, VExpr.liftN, VExpr.inst, hL1, VExpr.liftN_zero]
    rw [hSub, gSyn_gPi]; unfold gPiSyn; rw [decKSet_encKSet]
    have hα' := gSyn_weaken_ctxConv H bud env U v hα hcc hαs
    have ha' := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBu hα ha hcc has
    have hEqS' : decKSet H (gSyn H (gEqApp H bud env U v u α a b)) Δ'
        (VExpr.apps (.const vNameEq [u']) [eα.liftN pre.length 0, ea.liftN pre.length 0, eb]) := by
      have hαu' : H.mem α (gSortCar H bud env U v u') :=
        (gSortCar_congr_lvl H bud env U v hwu hwu' hEqu hBu) ▸ hα
      have hBus' : InBound (u'.eval v + 1) := by rw [← hEqu v]; exact hBus
      have h1 := (gEqSyn_self H bud env U v hcl hcEq hwu' hBus' hokEq' hαu' ha hb hα' ha' hRb).2
      rwa [gEqApp_congr_lvl H bud env U v (VLevel.equiv_symm hEqu)] at h1
    have hSortSyn : ∀ Δ'', decKSet H (gSyn H (gSort H bud env U v uE)) Δ'' (.sort uE') :=
      fun Δ'' => by
        unfold gSort; rw [gSyn_gType, decKSet_encKSet]
        exact (gSortSyn_congr_lvl InBound bud env U v hEqE ▸
          gSortSyn_self InBound bud env U v hwE' Δ'')
    have hInnerBody : decKSet H (gPiBodySyn H bud env U v (gEqApp H bud env U v u α a b)
        fun _ => gSort H bud env U v uE) Δ' (.sort uE') := by
      unfold gPiBodySyn; rw [decKSet_encKSet]
      intro _ Δ'' _ _ _ _ _; simpa [VExpr.liftN, VExpr.inst] using hSortSyn Δ''
    have hInnerLvl : decLvlSet H (gPiLvl H bud env U v (gEqApp H bud env U v u α a b)
        fun _ => gSort H bud env U v uE) (.imax .zero (.succ uE)) := by
      unfold gPiLvl; rw [decLvlSet_encLvlSet]
      refine ⟨.zero, .succ uE, ?_, fun _ _ => ?_, VLevel.equiv_refl _⟩
      · unfold gEqApp gPropInd; rw [gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
      · unfold gSort; rw [gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
    have hEqMem := (gEqApp_mem_gSortCar H bud env U v hcl hcEq hBus hα ha hb).2.2
    have hTyDom := gSyn_eq_tyEqGen H bud env U v hEqMem hEqS' hEqS'
    have hTyCod := gSyn_eq_tyEqGen H bud env U v hSE
      (hSortSyn (VExpr.apps (.const vNameEq [u'])
        [eα.liftN pre.length 0, ea.liftN pre.length 0, eb] :: Δ'))
      (hSortSyn (VExpr.apps (.const vNameEq [u'])
        [eα.liftN pre.length 0, ea.liftN pre.length 0, eb] :: Δ'))
    exact ⟨_, .sort uE', .imax .zero (.succ uE), hEqS', hInnerBody, hInnerLvl,
      TyEqGen.forallE_congr hcl H.inBound_zero hBEs hTyDom hTyCod⟩
  obtain ⟨x0, hx0, hbv0⟩ := gGenVar_of_gSortCar H bud env U v hcl hBu hα hαs
  have hB0 : decKSet H (gSyn H (gPi H bud env U v (gEqApp H bud env U v u α a x0)
      fun _ => gSort H bud env U v uE)) (eα :: Δ) ((B0.liftN [eα].length 1).inst (.bvar 0) 0) :=
    ((decKSet_encKSet H _ Δ B0).mp hBody) [eα] (eα :: Δ) x0 (.bvar 0) (.refl _) hx0 hbv0
  simp only [List.length_singleton, vExpr_liftN_1_1_inst_bvar0] at hB0
  have hTyα := gSyn_eq_tyEqGen H bud env U v hα hαs hαs
  have hTyB := gSyn_eq_tyEqGen H bud env U v (hInner x0 hx0) hB0 hB0
  exact ⟨eα, B0, .imax u (.imax .zero (.succ uE)), hαs, hBody, hLvl,
    TyEqGen.forallE_congr hcl hBu hBim0 hTyα hTyB⟩

/-- Full `IsTmSyn` proof for neutral `gEqRecNeutSyn` (`a ≠ b`)! -/
theorem gEqRecNeutSyn_isTmSyn (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcEq : env.constants vNameEq = some ⟨1, vEqType⟩)
    (hcRefl : env.constants vNameEqRefl = some ⟨1, vEqReflType⟩)
    (hcRec : env.constants vNameEq.mkRec = some ⟨2, eqRecTyG⟩)
    {uE u : VLevel} (hwE : uE.WF U) (hwu : u.WF U)
    (hBEs : InBound (uE.eval v + 1)) (hBus : InBound (u.eval v + 1))
    (hOkRecImplies : ∀ kE k, bud.okConst vNameEq.mkRec [kE, k] →
      bud.okConst vNameEq [k] ∧ bud.okConst vNameEqRefl [k])
    {α a mot h0 b : H.Val}
    (hα : H.mem α (gSortCar H bud env U v u))
    (ha : H.mem a (gEffCar H bud env U v α))
    (hmot : H.mem mot (gEffCar H bud env U v (gEqMotTy H bud env U v uE u α a)))
    (hh0 : H.mem h0 (gEffCar H bud env U v (gApp H (gApp H mot a) H.empty)))
    (hb : H.mem b (gEffCar H bud env U v α)) :
    IsTmSyn InBound bud env U v (decKSet H (gSyn H (gApp H (gApp H mot b) H.empty)))
      (gEqRecNeutSyn H bud env U v uE u α a mot h0 b) := by
  have hB0 : InBound (VLevel.eval v .zero) := H.inBound_zero
  have hBu : InBound (u.eval v) := H.inBound_down (Nat.le_succ _) hBus
  have hBE : InBound (uE.eval v) := H.inBound_down (Nat.le_succ _) hBEs
  have hBEs' : InBound (VLevel.eval v (.succ uE)) := hBEs
  have hBimM : InBound ((VLevel.imax u (.imax .zero (.succ uE))).eval v) :=
    inBound_imax H hBu (inBound_imax H hB0 hBEs')
  obtain ⟨hMotM, hAppM, hMotAppSyn⟩ := gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus
    hα ha
  have hTargetM := hAppM mot b hmot hb
  have hH0M := hAppM mot a hmot ha
  have hEqMb := (gEqApp_mem_gSortCar H bud env U v hcl hcEq hBus hα ha hb).2.2
  have hEqCb := gEffCar_gEqApp H bud env U v hcl hcEq hBus hα ha hb
  have hL1 : ∀ (x y : VExpr), (x.liftN 1 0).inst y 0 = x := fun x y => VExpr.inst_liftN x y 0
  have hL2 : ∀ (x y : VExpr), (x.liftN 2 0).inst y 1 = x.liftN 1 0 := fun x y =>
    VExpr.inst_liftN_ge x y 1 0 1 (Nat.zero_le 1) (Nat.le_refl 1)
  have hL3 : ∀ (x y : VExpr), (x.liftN 3 0).inst y 2 = x.liftN 2 0 := fun x y =>
    VExpr.inst_liftN_ge x y 2 0 2 (Nat.zero_le 2) (Nat.le_refl 2)
  have hL4 : ∀ (x y : VExpr), (x.liftN 4 0).inst y 3 = x.liftN 3 0 := fun x y =>
    VExpr.inst_liftN_ge x y 3 0 3 (Nat.zero_le 3) (Nat.le_refl 3)
  have hL1' : ∀ (x : VExpr), (x.liftN 1 0).liftN 1 0 = x.liftN 2 0 := fun x =>
    VExpr.liftN_liftN_same x 1 1 0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro Δ e ⟨_, _, _, _, _, _, _, _, T, _, _, _, _, _, _, _, _, _, _, _, hT, he⟩
    exact ⟨T, hT, IsDefEqB.refl_l he⟩
  · rintro Δ pre e ⟨uE', u', eα, ea, emot, eh0, eb, eeq, T, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      h10, h11, h12, h13⟩
    exact ⟨uE', u', eα.liftN pre.length 0, ea.liftN pre.length 0, emot.liftN pre.length 0,
      eh0.liftN pre.length 0, eb.liftN pre.length 0, eeq.liftN pre.length 0,
      T.liftN pre.length 0, h1, h2, h3, h4, h5,
      gSyn_weaken_ctxConv H bud env U v hα (.refl _) h6,
      gEffRel_weaken_ctxConv_aux H bud env U v hcl hBu hα ha (.refl _) h7,
      gEffRel_weaken_ctxConv_aux H bud env U v hcl hBimM hMotM hmot (.refl _) h8,
      gEffRel_weaken_ctxConv_aux H bud env U v hcl hBE hH0M hh0 (.refl _) h9,
      gEffRel_weaken_ctxConv_aux H bud env U v hcl hBu hα hb (.refl _) h10,
      gEffRel_weaken_ctxConv_aux H bud env U v hcl hB0 hEqMb
        (by rw [hEqCb, H.mem_singleton]) (.refl _) h11,
      gSyn_weaken_ctxConv H bud env U v hTargetM (.refl _) h12,
      by simpa [VExpr.apps, VExpr.liftN] using IsDefEqB.weakenN (Δ := pre) hcl h13⟩
  · rintro Δ1 Δ2 e hcc ⟨uE', u', eα, ea, emot, eh0, eb, eeq, T, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      h10, h11, h12, h13⟩
    exact ⟨uE', u', eα, ea, emot, eh0, eb, eeq, T, h1, h2, h3, h4, h5,
      by simpa [VExpr.liftN_zero] using gSyn_weaken_ctxConv H bud env U v hα (pre := []) hcc h6,
      by simpa [VExpr.liftN_zero] using
        gEffRel_weaken_ctxConv_aux H bud env U v hcl hBu hα ha (pre := []) hcc h7,
      by simpa [VExpr.liftN_zero] using
        gEffRel_weaken_ctxConv_aux H bud env U v hcl hBimM hMotM hmot (pre := []) hcc h8,
      by simpa [VExpr.liftN_zero] using
        gEffRel_weaken_ctxConv_aux H bud env U v hcl hBE hH0M hh0 (pre := []) hcc h9,
      by simpa [VExpr.liftN_zero] using
        gEffRel_weaken_ctxConv_aux H bud env U v hcl hBu hα hb (pre := []) hcc h10,
      by simpa [VExpr.liftN_zero] using
        gEffRel_weaken_ctxConv_aux H bud env U v hcl hB0 hEqMb
          (by rw [hEqCb, H.mem_singleton]) (pre := []) hcc h11,
      by simpa [VExpr.liftN_zero] using
        gSyn_weaken_ctxConv H bud env U v hTargetM (pre := []) hcc h12,
      isDefEqB_ctxConvB hcl hcc h13⟩
  · rintro Δ e1 e2 ⟨uE1, u1, eα1, ea1, em1, eh1, eb1, eq1, T1, hE1, hu1, hwE1, hwu1, hok1, hα1, ha1,
      hm1, hh1, hb1, hq1, hT1, he1⟩ ⟨uE2, u2, eα2, ea2, em2, eh2, eb2, eq2, T2, hE2, hu2, hwE2,
      hwu2, _, hα2, ha2, hm2, hh2, hb2, hq2, hT2, he2⟩ T hT
    obtain ⟨hokEq1, hokRefl1⟩ := hOkRecImplies (uE1.eval v) (u1.eval v) hok1
    have hE12 := VLevel.equiv_trans (VLevel.equiv_symm hE1) hE2
    have hu12 := VLevel.equiv_trans (VLevel.equiv_symm hu1) hu2
    have hBus1 : InBound (u1.eval v + 1) := by rw [← hu1 v]; exact hBus
    have hC : IsDefEqB InBound bud env U v Δ
        (.const vNameEq.mkRec [uE1, u1]) (.const vNameEq.mkRec [uE2, u2])
        (eqRecTyG.instL [uE1, u1]) :=
      .constDF hcRec rfl rfl (by simp [hwE1, hwu1]) (by simp [hwE2, hwu2])
        (.cons hE12 (.cons hu12 .nil)) (by simpa using hok1)
    have hαEq : IsDefEqB InBound bud env U v Δ eα1 eα2 (.sort u1) :=
      ((gSyn_eq_tyEqGen H bud env U v hα hα1 hα2).congr_lvl hu1).to_isDefEqB hwu1 hBus1
    have haEq := gEffRel_eq_isDefEqB H bud env U v hBu hα ha ha1 ha2 hα1
    have hMotS1 := gEqMot_syn_self H bud env U v hcl hvPos hcEq hwE hwu hwE1 hwu1 hE1 hu1
      hBEs hBus hokEq1 hα ha hα1 ha1
    have hmEq := gEffRel_eq_isDefEqB H bud env U v hBimM hMotM hmot hm1 hm2 hMotS1
    have hReflRel := gEqRefl_app_rel H bud env U v hcl hcEq hcRefl hwu hwu1 hu1 hBus
      hokEq1 hokRefl1 hα ha hα1 ha1
    have hhEq := gEffRel_eq_isDefEqB H bud env U v hBE hH0M hh0 hh1 hh2
      (hMotAppSyn hmot ha hm1 ha1 hReflRel)
    have hbEq := gEffRel_eq_isDefEqB H bud env U v hBu hα hb hb1 hb2 hα1
    have hEqS1 : decKSet H (gSyn H (gEqApp H bud env U v u α a b)) Δ
        (VExpr.apps (.const vNameEq [u1]) [eα1, ea1, eb1]) := by
      have hαu1 : H.mem α (gSortCar H bud env U v u1) :=
        (gSortCar_congr_lvl H bud env U v hwu hwu1 hu1 hBu) ▸ hα
      have hS := (gEqSyn_self H bud env U v hcl hcEq hwu1 hBus1 hokEq1 hαu1 ha hb hα1 ha1 hb1).2
      rwa [gEqApp_congr_lvl H bud env U v (VLevel.equiv_symm hu1)] at hS
    have hqEq := gEffRel_eq_isDefEqB H bud env U v hB0 hEqMb
      (by rw [hEqCb, H.mem_singleton]) hq1 hq2 hEqS1
    have hA1 := IsDefEqB.appDF hC hαEq
    simp [VExpr.instL, VLevel.inst, VExpr.apps, VExpr.inst, VExpr.liftN_zero] at hA1
    have hA2 := IsDefEqB.appDF hA1 haEq
    simp [VExpr.inst, hL1, hL2, hL3, hL4] at hA2
    have hA3 := IsDefEqB.appDF hA2 (by simpa [VExpr.apps] using hmEq)
    simp [VExpr.inst, VExpr.liftN_zero, hL1, hL2, hL3] at hA3
    have hA4 := IsDefEqB.appDF hA3 (by simpa [VExpr.apps] using hhEq)
    simp [VExpr.inst, hL1, hL2, hL3] at hA4
    have hA5 := IsDefEqB.appDF hA4 hbEq
    simp [VExpr.inst, VExpr.liftN_zero, hL1, hL2] at hA5
    have hA6 := IsDefEqB.appDF hA5 (by simpa [VExpr.apps] using hqEq)
    simp [VExpr.inst, VExpr.liftN_zero, hL1] at hA6
    have he1' := (gSyn_eq_tyEqGen H bud env U v hTargetM hT1 hT).transfer_isDefEqB hBE he1
    have he2' := (gSyn_eq_tyEqGen H bud env U v hTargetM hT2 hT).transfer_isDefEqB hBE he2
    have hA6' := (gSyn_eq_tyEqGen H bud env U v hTargetM (hMotAppSyn hmot hb hm1 hb1 hq1)
      hT).transfer_isDefEqB hBE (by simpa [VExpr.apps] using hA6)
    exact .trans he1' (.trans hA6' (.symm he2'))
  · rintro Δ e1 e2 ⟨uE', u', eα, ea, emot, eh0, eb, eeq, T1, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      h10, h11, h12, h13⟩ ⟨T2, hT2, h12Eq⟩
    have h12' := (gSyn_eq_tyEqGen H bud env U v hTargetM hT2 h12).transfer_isDefEqB hBE h12Eq
    exact ⟨uE', u', eα, ea, emot, eh0, eb, eeq, T1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      h12, .trans (.symm h12') h13⟩

/-- Type-spine specification for `eqRecTyG.instL [uE, u]` (`gSortCar`, `GTypeSem`, `gEffCar`
membership of `gEqRecVal`, and `gSpineSyn`)! -/
theorem gEqRec_ty_spec {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcEq : env.constants vNameEq = some ⟨1, vEqType⟩)
    (hcRefl : env.constants vNameEqRefl = some ⟨1, vEqReflType⟩)
    {uE u : VLevel} (hwE : uE.WF U) (hwu : u.WF U)
    (hBEs : InBound (uE.eval v + 1)) (hBus : InBound (u.eval v + 1))
    (hokEq : bud.okConst vNameEq [u.eval v])
    (hokRefl : bud.okConst vNameEqRefl [u.eval v])
    (hMEq : M vNameEq [u] = gEqVal H bud env U v u)
    (hMRefl : M vNameEqRefl [u] = H.empty) :
    let tyL := eqRecTyG.instL [uE, u]
    let uTop := VLevel.imax (.succ u) (.imax u (.imax (.imax u (.imax .zero (.succ uE)))
      (.imax uE (.imax u (.imax .zero uE)))))
    let eMot : VExpr := .forallE (.bvar 1)
      (.forallE (VExpr.apps (.const vNameEq [u]) [.bvar 2, .bvar 1, .bvar 0]) (.sort uE))
    let eH0 : VExpr := .app (.app (.bvar 0) (.bvar 1))
      (VExpr.apps (.const vNameEqRefl [u]) [.bvar 2, .bvar 1])
    let eT6 : VExpr := .forallE (VExpr.apps (.const vNameEq [u]) [.bvar 4, .bvar 3, .bvar 0])
      (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0))
    let eT5 : VExpr := .forallE (.bvar 3) eT6
    let eT4 : VExpr := .forallE eH0 eT5
    let eT3 : VExpr := .forallE eMot eT4
    let eT2 : VExpr := .forallE (.bvar 0) eT3
    uTop.WF U ∧ InBound (uTop.eval v) ∧
    H.mem (gEval H bud env U v M [] tyL) (gSortCar H bud env U v uTop) ∧
    GTypeSem H bud env U v M [] tyL ∧
    H.mem (gEqRecVal H bud env U v uE u)
      (gEffCar H bud env U v (gEval H bud env U v M [] tyL)) ∧
    (∀ Δ, gSpineSyn H bud env U v M [] tyL Δ []) ∧
    (∀ α, H.mem α (gSortCar H bud env U v u) →
      H.mem (gEval H bud env U v M [α] eT2)
        (gSortCar H bud env U v (.imax u (.imax (.imax u (.imax .zero (.succ uE)))
          (.imax uE (.imax u (.imax .zero uE))))))) ∧
    (∀ α a, H.mem α (gSortCar H bud env U v u) → H.mem a (gEffCar H bud env U v α) →
      H.mem (gEval H bud env U v M [a, α] eT3)
        (gSortCar H bud env U v (.imax (.imax u (.imax .zero (.succ uE)))
          (.imax uE (.imax u (.imax .zero uE)))))) ∧
    (∀ α a mot, H.mem α (gSortCar H bud env U v u) → H.mem a (gEffCar H bud env U v α) →
      H.mem mot (gEffCar H bud env U v (gEqMotTy H bud env U v uE u α a)) →
      H.mem (gEval H bud env U v M [mot, a, α] eT4)
        (gSortCar H bud env U v (.imax uE (.imax u (.imax .zero uE))))) ∧
    (∀ α a mot h0, H.mem α (gSortCar H bud env U v u) → H.mem a (gEffCar H bud env U v α) →
      H.mem mot (gEffCar H bud env U v (gEqMotTy H bud env U v uE u α a)) →
      H.mem (gEval H bud env U v M [h0, mot, a, α] eT5)
        (gSortCar H bud env U v (.imax u (.imax .zero uE)))) ∧
    (∀ α a mot h0 b, H.mem α (gSortCar H bud env U v u) → H.mem a (gEffCar H bud env U v α) →
      H.mem mot (gEffCar H bud env U v (gEqMotTy H bud env U v uE u α a)) →
      H.mem b (gEffCar H bud env U v α) →
      H.mem (gEval H bud env U v M [b, h0, mot, a, α] eT6)
        (gSortCar H bud env U v (.imax .zero uE))) := by
  intro tyL uTop eMot eH0 eT6 eT5 eT4 eT3 eT2
  have hB0 : InBound (VLevel.eval v .zero) := H.inBound_zero
  have hBEs' : InBound (VLevel.eval v (.succ uE)) := hBEs
  have hBus' : InBound (VLevel.eval v (.succ u)) := hBus
  have hBu : InBound (u.eval v) := H.inBound_down (Nat.le_succ _) hBus
  have hBE : InBound (uE.eval v) := H.inBound_down (Nat.le_succ _) hBEs
  have hBim0 := inBound_imax H hB0 hBEs'
  have hBimM := inBound_imax H hBu hBim0
  have hBim5 := inBound_imax H hB0 hBE
  have hBim4 := inBound_imax H hBu hBim5
  have hBim3 := inBound_imax H hBE hBim4
  have hBim2 := inBound_imax H hBimM hBim3
  have hBim1 := inBound_imax H hBu hBim2
  have hBtop := inBound_imax H hBus' hBim1
  have hS0 := (isGTypeAt_gSort H bud env U v hcl hvPos hwu hBus).2
  have hSCar := gEffCar_gSort H bud env U v hwu hBu
  have hEvEq : ∀ α a b, H.mem α (gSortCar H bud env U v u) →
      H.mem a (gEffCar H bud env U v α) → H.mem b (gEffCar H bud env U v α) →
      gApp H (gApp H (gApp H (M vNameEq [u]) α) a) b = gEqApp H bud env U v u α a b :=
    fun α a b hα ha hb => by
      rw [hMEq, gEqVal, gApp_gLam H bud env U v (hSCar ▸ hα),
        gApp_gLam H bud env U v ha, gApp_gLam H bud env U v hb]
  have hApp0 : ∀ x, gApp H H.empty x = H.empty := fun x => by unfold gApp; rw [ite_eq_left rfl]
  have htyEq : tyL = .forallE (.sort u) eT2 := by
    simp [tyL, eqRecTyG, eT2, eT3, eT4, eT5, eT6, eH0, eMot, VExpr.instL, VLevel.inst, VExpr.apps]
  have hEvMot : ∀ α a, H.mem α (gSortCar H bud env U v u) →
      H.mem a (gEffCar H bud env U v α) →
      gEval H bud env U v M [a, α] eMot = gEqMotTy H bud env U v uE u α a := fun α a hα ha => by
    simp only [eMot, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    exact gPi_congr H bud env U v fun b hb => by rw [hEvEq α a b hα ha hb]
  have hEvH0 : ∀ α a mot, gEval H bud env U v M [mot, a, α] eH0 =
      gApp H (gApp H mot a) H.empty := fun α a mot => by
    simp [eH0, VExpr.apps, gEval, hMRefl, hApp0]
  have hP6 : ∀ α a mot h0 b, H.mem α (gSortCar H bud env U v u) →
      H.mem a (gEffCar H bud env U v α) →
      H.mem mot (gEffCar H bud env U v (gEqMotTy H bud env U v uE u α a)) →
      H.mem b (gEffCar H bud env U v α) →
      H.mem (gEval H bud env U v M [b, h0, mot, a, α] eT6)
        (gSortCar H bud env U v (.imax .zero uE)) ∧
      GTypeSem H bud env U v M [b, h0, mot, a, α] eT6 := fun α a mot h0 b hα ha hm hb => by
    have hA : gEval H bud env U v M [b, h0, mot, a, α]
        (VExpr.apps (.const vNameEq [u]) [.bvar 4, .bvar 3, .bvar 0]) =
        gEqApp H bud env U v u α a b := by simpa [VExpr.apps, gEval] using hEvEq α a b hα ha hb
    have hEqM := (gEqApp_mem_gSortCar H bud env U v hcl hcEq hBus hα ha hb).2.2
    have hEqC := gEffCar_gEqApp H bud env U v hcl hcEq hBus hα ha hb
    have hAppM := (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα ha).2.1 mot b hm hb
    have h := gPi_step_spec H bud env U v hcl hvPos (u := .zero) (w := uE) trivial hwE hB0 hBE
      (M := M) (ρ := [b, h0, mot, a, α])
      (A := VExpr.apps (.const vNameEq [u]) [.bvar 4, .bvar 3, .bvar 0])
      (B := .app (.app (.bvar 3) (.bvar 1)) (.bvar 0)) (by rw [hA]; exact hEqM)
      (fun q hq => by rw [hA, hEqC, H.mem_singleton] at hq; subst hq; simpa [gEval] using hAppM)
      (fun q hq => by
        rw [hA, hEqC, H.mem_singleton] at hq; subst hq
        exact ⟨uE, hwE, hBE, by simpa [gEval] using hAppM⟩)
    exact ⟨h.1, h.2.1⟩
  have hP5 : ∀ α a mot h0, H.mem α (gSortCar H bud env U v u) →
      H.mem a (gEffCar H bud env U v α) →
      H.mem mot (gEffCar H bud env U v (gEqMotTy H bud env U v uE u α a)) →
      H.mem (gEval H bud env U v M [h0, mot, a, α] eT5)
        (gSortCar H bud env U v (.imax u (.imax .zero uE))) ∧
      GTypeSem H bud env U v M [h0, mot, a, α] eT5 := fun α a mot h0 hα ha hm => by
    have h := gPi_step_spec H bud env U v hcl hvPos (u := u) (w := .imax .zero uE)
      hwu ⟨trivial, hwE⟩ hBu hBim5 (M := M) (ρ := [h0, mot, a, α]) (A := .bvar 3) (B := eT6) hα
      (fun b hb => (hP6 α a mot h0 b hα ha hm hb).1) (fun b hb => (hP6 α a mot h0 b hα ha hm hb).2)
    exact ⟨h.1, h.2.1⟩
  have hP4 : ∀ α a mot, H.mem α (gSortCar H bud env U v u) →
      H.mem a (gEffCar H bud env U v α) →
      H.mem mot (gEffCar H bud env U v (gEqMotTy H bud env U v uE u α a)) →
      H.mem (gEval H bud env U v M [mot, a, α] eT4)
        (gSortCar H bud env U v (.imax uE (.imax u (.imax .zero uE)))) ∧
      GTypeSem H bud env U v M [mot, a, α] eT4 := fun α a mot hα ha hm => by
    have hA : H.mem (gEval H bud env U v M [mot, a, α] eH0) (gSortCar H bud env U v uE) := by
      rw [hEvH0]; exact (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα ha).2.1
        mot a hm ha
    have h := gPi_step_spec H bud env U v hcl hvPos (u := uE) (w := .imax u (.imax .zero uE))
      hwE ⟨hwu, ⟨trivial, hwE⟩⟩ hBE hBim4 (M := M) (ρ := [mot, a, α]) (A := eH0) (B := eT5) hA
      (fun h0 _ => (hP5 α a mot h0 hα ha hm).1) (fun h0 _ => (hP5 α a mot h0 hα ha hm).2)
    exact ⟨h.1, h.2.1⟩
  have hP3 : ∀ α a, H.mem α (gSortCar H bud env U v u) →
      H.mem a (gEffCar H bud env U v α) →
      H.mem (gEval H bud env U v M [a, α] eT3)
        (gSortCar H bud env U v (.imax (.imax u (.imax .zero (.succ uE)))
          (.imax uE (.imax u (.imax .zero uE))))) ∧
      GTypeSem H bud env U v M [a, α] eT3 := fun α a hα ha => by
    have hA := (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα ha).1
    have h := gPi_step_spec H bud env U v hcl hvPos (u := .imax u (.imax .zero (.succ uE)))
      (w := .imax uE (.imax u (.imax .zero uE))) ⟨hwu, ⟨trivial, hwE⟩⟩
      ⟨hwE, ⟨hwu, ⟨trivial, hwE⟩⟩⟩ hBimM hBim3 (M := M) (ρ := [a, α]) (A := eMot) (B := eT4)
      (by rw [hEvMot α a hα ha]; exact hA)
      (fun mot hm => by rw [hEvMot α a hα ha] at hm; exact (hP4 α a mot hα ha hm).1)
      (fun mot hm => by rw [hEvMot α a hα ha] at hm; exact (hP4 α a mot hα ha hm).2)
    exact ⟨h.1, h.2.1⟩
  have hP2 : ∀ α, H.mem α (gSortCar H bud env U v u) →
      H.mem (gEval H bud env U v M [α] eT2)
        (gSortCar H bud env U v (.imax u (.imax (.imax u (.imax .zero (.succ uE)))
          (.imax uE (.imax u (.imax .zero uE)))))) ∧
      GTypeSem H bud env U v M [α] eT2 := fun α hα => by
    have h := gPi_step_spec H bud env U v hcl hvPos (u := u)
      (w := .imax (.imax u (.imax .zero (.succ uE))) (.imax uE (.imax u (.imax .zero uE)))) hwu
      ⟨⟨hwu, ⟨trivial, hwE⟩⟩, ⟨hwE, ⟨hwu, ⟨trivial, hwE⟩⟩⟩⟩ hBu hBim2
      (M := M) (ρ := [α]) (A := .bvar 0) (B := eT3) hα
      (fun a ha => (hP3 α a hα ha).1) (fun a ha => (hP3 α a hα ha).2)
    exact ⟨h.1, h.2.1⟩
  have hP1 := gPi_step_spec H bud env U v hcl hvPos (u := .succ u)
    (w := .imax u (.imax (.imax u (.imax .zero (.succ uE)))
      (.imax uE (.imax u (.imax .zero uE))))) hwu
    ⟨hwu, ⟨⟨hwu, ⟨trivial, hwE⟩⟩, ⟨hwE, ⟨hwu, ⟨trivial, hwE⟩⟩⟩⟩⟩ hBus' hBim1
    (M := M) (ρ := []) (A := .sort u) (B := eT2) hS0
    (fun α hα => (hP2 α (hSCar ▸ hα)).1) (fun α hα => (hP2 α (hSCar ▸ hα)).2)
  have hMem : H.mem (gEqRecVal H bud env U v uE u)
      (gEffCar H bud env U v (gEval H bud env U v M [] tyL)) := by
    rw [htyEq]; unfold gEqRecVal
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := .succ u)
      (w := .imax u (.imax (.imax u (.imax .zero (.succ uE)))
        (.imax uE (.imax u (.imax .zero uE))))) hwu
      ⟨hwu, ⟨⟨hwu, ⟨trivial, hwE⟩⟩, ⟨hwE, ⟨hwu, ⟨trivial, hwE⟩⟩⟩⟩⟩ hBus' hBim1 hS0
      (fun α hα => (hP2 α (hSCar ▸ hα)).1) fun α hα => ?_
    have hα' : H.mem α (gSortCar H bud env U v u) := hSCar ▸ hα
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := u)
      (w := .imax (.imax u (.imax .zero (.succ uE))) (.imax uE (.imax u (.imax .zero uE)))) hwu
      ⟨⟨hwu, ⟨trivial, hwE⟩⟩, ⟨hwE, ⟨hwu, ⟨trivial, hwE⟩⟩⟩⟩ hBu hBim2 hα'
      (fun a ha => (hP3 α a hα' ha).1) fun a ha => ?_
    have hMotM := (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).1
    have hEqP3 : gEval H bud env U v M [a, α] eT3 =
        gPi H bud env U v (gEqMotTy H bud env U v uE u α a)
          (fun mot => gEval H bud env U v M [mot, a, α] eT4) := by
      simp [eT3, gEval, hEvMot α a hα' ha]
    rw [hEqP3]
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := .imax u (.imax .zero (.succ uE)))
      (w := .imax uE (.imax u (.imax .zero uE))) ⟨hwu, ⟨trivial, hwE⟩⟩
      ⟨hwE, ⟨hwu, ⟨trivial, hwE⟩⟩⟩ hBimM hBim3 hMotM
      (fun mot hm => (hP4 α a mot hα' ha hm).1) fun mot hm => ?_
    have hH0M := (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).2.1 mot a hm ha
    have hEqP4 : gEval H bud env U v M [mot, a, α] eT4 =
        gPi H bud env U v (gApp H (gApp H mot a) H.empty)
          (fun h0 => gEval H bud env U v M [h0, mot, a, α] eT5) := by
      simp [eT4, gEval, hEvH0 α a mot]
    rw [hEqP4]
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := uE) (w := .imax u (.imax .zero uE))
      hwE ⟨hwu, ⟨trivial, hwE⟩⟩ hBE hBim4 hH0M (fun h0 _ => (hP5 α a mot h0 hα' ha hm).1)
      fun h0 hh0 => ?_
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := u) (w := .imax .zero uE)
      hwu ⟨trivial, hwE⟩ hBu hBim5 hα' (fun b hb => (hP6 α a mot h0 b hα' ha hm hb).1)
      fun b hb => ?_
    have hEqM := (gEqApp_mem_gSortCar H bud env U v hcl hcEq hBus hα' ha hb).2.2
    have hEqC := gEffCar_gEqApp H bud env U v hcl hcEq hBus hα' ha hb
    have hEqP6 : gEval H bud env U v M [b, h0, mot, a, α] eT6 =
        gPi H bud env U v (gEqApp H bud env U v u α a b)
          (fun q => gApp H (gApp H mot b) q) := by
      simp only [eT6, gEval, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some]
      congr 1; simpa [VExpr.apps, gEval] using hEvEq α a b hα' ha hb
    rw [hEqP6]
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := .zero) (w := uE) trivial hwE hB0 hBE hEqM
      (fun q hq => by
        rw [hEqC, H.mem_singleton] at hq; subst hq
        exact (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).2.1 mot b hm hb)
      fun q hq => by
        rw [hEqC, H.mem_singleton] at hq; subst hq
        by_cases hab : a = b
        · rw [ite_eq_left hab]; subst hab; exact hh0
        · rw [ite_eq_right hab]
          exact gEffRefl_mem H bud env U v hcl hvPos (encKSet_mem_powerset H _)
  have hSp : ∀ Δ, gSpineSyn H bud env U v M [] tyL Δ [] := fun Δ => by
    rw [htyEq]
    refine hP1.2.2 Δ [] (by simp [eT2, eT3, eT4, eT5, eT6, eH0, eMot, VExpr.ClosedN, VExpr.apps])
      (by simp only [gEval, vExprInstSub, gSort, gSyn_gType, decKSet_encKSet]
          exact gSortSyn_self InBound bud env U v hwu Δ)
      fun pre1 Δ1 α eα _ hα hRα => ?_
    have hα' : H.mem α (gSortCar H bud env U v u) := hSCar ▸ hα
    have hαs1 := (gEffRel_gSort H bud env U v hwu hBu hα').mp hRα
    have hS2 := gPi_step_spec H bud env U v hcl hvPos (u := u)
      (w := .imax (.imax u (.imax .zero (.succ uE))) (.imax uE (.imax u (.imax .zero uE)))) hwu
      ⟨⟨hwu, ⟨trivial, hwE⟩⟩, ⟨hwE, ⟨hwu, ⟨trivial, hwE⟩⟩⟩⟩ hBu hBim2
      (M := M) (ρ := [α]) (A := .bvar 0) (B := eT3) hα'
      (fun a ha => (hP3 α a hα' ha).1) (fun a ha => (hP3 α a hα' ha).2)
    refine hS2.2.2 Δ1 [eα] (by simp [eT3, eT4, eT5, eT6, eH0, eMot, VExpr.ClosedN, VExpr.apps])
      (by simpa [gEval, vExprInstSub, VExpr.liftN_zero] using hαs1)
      fun pre2 Δ2 a ea hcc2 ha hRa2 => ?_
    have hαs2 := gSyn_weaken_ctxConv H bud env U v hα' hcc2 hαs1
    have hMotM := (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).1
    have hS3 := gPi_step_spec H bud env U v hcl hvPos (u := .imax u (.imax .zero (.succ uE)))
      (w := .imax uE (.imax u (.imax .zero uE))) ⟨hwu, ⟨trivial, hwE⟩⟩
      ⟨hwE, ⟨hwu, ⟨trivial, hwE⟩⟩⟩ hBimM hBim3
      (M := M) (ρ := [a, α]) (A := eMot) (B := eT4) (by rw [hEvMot α a hα' ha]; exact hMotM)
      (fun mot hm => by rw [hEvMot α a hα' ha] at hm; exact (hP4 α a mot hα' ha hm).1)
      (fun mot hm => by rw [hEvMot α a hα' ha] at hm; exact (hP4 α a mot hα' ha hm).2)
    refine hS3.2.2 Δ2 [ea, eα.liftN pre2.length 0]
      (by simp [eT4, eT5, eT6, eH0, VExpr.ClosedN, VExpr.apps]) ?_
      fun pre3 Δ3 mot em hcc3 hm hRm3 => ?_
    · rw [hEvMot α a hα' ha]
      simpa [eMot, vExprInstSub, VExpr.apps, VExpr.liftN_zero] using
        gEqMot_syn_self H bud env U v hcl hvPos hcEq hwE hwu hwE hwu
          (VLevel.equiv_refl _) (VLevel.equiv_refl _) hBEs hBus hokEq hα' ha hαs2 hRa2
    · rw [hEvMot α a hα' ha] at hm hRm3
      have hαs3 := gSyn_weaken_ctxConv H bud env U v hα' hcc3 hαs2
      have hRa3 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBu hα' ha hcc3 hRa2
      have hH0M := (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).2.1 mot a hm
        ha
      have hS4 := gPi_step_spec H bud env U v hcl hvPos (u := uE) (w := .imax u (.imax .zero uE))
        hwE ⟨hwu, ⟨trivial, hwE⟩⟩ hBE hBim4
        (M := M) (ρ := [mot, a, α]) (A := eH0) (B := eT5) (by rw [hEvH0]; exact hH0M)
        (fun h0 _ => (hP5 α a mot h0 hα' ha hm).1) (fun h0 _ => (hP5 α a mot h0 hα' ha hm).2)
      refine hS4.2.2 Δ3 [em, ea.liftN pre3.length 0, (eα.liftN pre2.length 0).liftN pre3.length 0]
        (by simp [eT5, eT6, VExpr.ClosedN, VExpr.apps]) ?_ fun pre4 Δ4 h0 eh0 hcc4 hh0 _ => ?_
      · rw [hEvH0]
        have hReflRel := gEqRefl_app_rel H bud env U v hcl hcEq hcRefl hwu hwu
          (VLevel.equiv_refl _) hBus hokEq hokRefl hα' ha hαs3 hRa3
        simpa [eH0, vExprInstSub, VExpr.apps, VExpr.liftN_zero] using
          (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).2.2
            hm ha hRm3 hRa3 hReflRel
      · have hαs4 := gSyn_weaken_ctxConv H bud env U v hα' hcc4 hαs3
        have hRa4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBu hα' ha hcc4 hRa3
        have hRm4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBimM hMotM hm hcc4 hRm3
        have hS5 := gPi_step_spec H bud env U v hcl hvPos (u := u) (w := .imax .zero uE)
          hwu ⟨trivial, hwE⟩ hBu hBim5 (M := M) (ρ := [h0, mot, a, α]) (A := .bvar 3) (B := eT6) hα'
          (fun b hb => (hP6 α a mot h0 b hα' ha hm hb).1)
          (fun b hb => (hP6 α a mot h0 b hα' ha hm hb).2)
        refine hS5.2.2 Δ4 [eh0, em.liftN pre4.length 0,
            (ea.liftN pre3.length 0).liftN pre4.length 0,
            ((eα.liftN pre2.length 0).liftN pre3.length 0).liftN pre4.length 0]
          (by simp [eT6, VExpr.ClosedN, VExpr.apps])
          (by simpa [gEval, vExprInstSub, VExpr.liftN_zero] using hαs4)
          fun pre5 Δ5 b eb hcc5 hb hRb5 => ?_
        have hαs5 := gSyn_weaken_ctxConv H bud env U v hα' hcc5 hαs4
        have hRa5 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBu hα' ha hcc5 hRa4
        have hRm5 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBimM hMotM hm hcc5 hRm4
        have hEqM := (gEqApp_mem_gSortCar H bud env U v hcl hcEq hBus hα' ha hb).2.2
        have hEqC := gEffCar_gEqApp H bud env U v hcl hcEq hBus hα' ha hb
        have hEvA : gEval H bud env U v M [b, h0, mot, a, α]
            (VExpr.apps (.const vNameEq [u]) [.bvar 4, .bvar 3, .bvar 0]) =
            gEqApp H bud env U v u α a b := by
          simpa [VExpr.apps, gEval] using hEvEq α a b hα' ha hb
        have hS6 := gPi_step_spec H bud env U v hcl hvPos (u := .zero) (w := uE) trivial hwE
          hB0 hBE (M := M) (ρ := [b, h0, mot, a, α])
          (A := VExpr.apps (.const vNameEq [u]) [.bvar 4, .bvar 3, .bvar 0])
          (B := .app (.app (.bvar 3) (.bvar 1)) (.bvar 0)) (by rw [hEvA]; exact hEqM)
          (fun q hq => by
            rw [hEvA, hEqC, H.mem_singleton] at hq; subst hq
            simpa [gEval] using
              (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).2.1 mot b hm hb)
          (fun q hq => by
            rw [hEvA, hEqC, H.mem_singleton] at hq; subst hq
            exact ⟨uE, hwE, hBE, by
              simpa [gEval] using
                (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).2.1 mot b hm hb⟩)
        refine hS6.2.2 Δ5 [eb, eh0.liftN pre5.length 0,
            (em.liftN pre4.length 0).liftN pre5.length 0,
            ((ea.liftN pre3.length 0).liftN pre4.length 0).liftN pre5.length 0,
            (((eα.liftN pre2.length 0).liftN pre3.length 0).liftN pre4.length 0).liftN pre5.length
              0]
          (by simp [VExpr.ClosedN]) ?_ fun pre6 Δ6 q eeq hcc6 hq hRq6 => ?_
        · rw [hEvA]
          simpa [vExprInstSub, VExpr.apps, VExpr.liftN_zero] using
            (gEqSyn_self H bud env U v hcl hcEq hwu hBus hokEq hα' ha hb hαs5 hRa5 hRb5).2
        · rw [hEvA, hEqC, H.mem_singleton] at hq; subst hq
          rw [hEvA] at hRq6
          have hRm6 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBimM hMotM hm hcc6 hRm5
          have hRb6 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBu hα' hb hcc6 hRb5
          simpa [gSpineSyn, gEval, vExprInstSub, VExpr.liftN_zero] using
            (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).2.2
              hm hb hRm6 hRb6 hRq6
  exact ⟨⟨hwu, hwu, ⟨hwu, trivial, hwE⟩, hwE, hwu, trivial, hwE⟩, hBtop, htyEq ▸ hP1.1,
    htyEq ▸ hP1.2.1, hMem, hSp,
    fun α hα => (hP2 α hα).1, fun α a hα ha => (hP3 α a hα ha).1,
    fun α a mot hα ha hm => (hP4 α a mot hα ha hm).1,
    fun α a mot h0 hα ha hm => (hP5 α a mot h0 hα ha hm).1,
    fun α a mot h0 b hα ha hm hb => (hP6 α a mot h0 b hα ha hm hb).1⟩

/-- Full `GEnvModel.const_ok` specification for `vNameEq.mkRec`! -/
theorem gEqRec_const_spec {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcEq : env.constants vNameEq = some ⟨1, vEqType⟩)
    (hcRefl : env.constants vNameEqRefl = some ⟨1, vEqReflType⟩)
    (hcRec : env.constants vNameEq.mkRec = some ⟨2, eqRecTyG⟩)
    (hdK : env.defeqs eqKDfG)
    {uE u : VLevel} (hwE : uE.WF U) (hwu : u.WF U)
    (hBEs : InBound (uE.eval v + 1)) (hBus : InBound (u.eval v + 1))
    (hokEq : bud.okConst vNameEq [u.eval v])
    (hokRefl : bud.okConst vNameEqRefl [u.eval v])
    (hokRec : bud.okConst vNameEq.mkRec [uE.eval v, u.eval v])
    (hokK : bud.okDefEq eqKDfG [uE.eval v, u.eval v])
    (hOkRecImplies : ∀ kE k, bud.okConst vNameEq.mkRec [kE, k] →
      bud.okConst vNameEq [k] ∧ bud.okConst vNameEqRefl [k])
    (hMEq : M vNameEq [u] = gEqVal H bud env U v u)
    (hMRefl : M vNameEqRefl [u] = H.empty) :
    let tyL := eqRecTyG.instL [uE, u]
    (∃ l, l.WF U ∧ InBound (l.eval v) ∧
      H.mem (gEval H bud env U v M [] tyL) (gSortCar H bud env U v l)) ∧
    GTypeSem H bud env U v M [] tyL ∧
    H.mem (gEqRecVal H bud env U v uE u)
      (gEffCar H bud env U v (gEval H bud env U v M [] tyL)) ∧
    (∀ Δ, gSpineSyn H bud env U v M [] tyL Δ []) ∧
    (∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] tyL)
      (gEqRecVal H bud env U v uE u) Δ (.const vNameEq.mkRec [uE, u])) := by
  intro tyL
  obtain ⟨hwTop, hBtop, hTyM, hTyGT, hMem, hSp, hP2, hP3, hP4, hP5, hP6⟩ :=
    gEqRec_ty_spec H bud env U v hcl hvPos hcEq hcRefl hwE hwu hBEs hBus hokEq hokRefl hMEq hMRefl
  refine ⟨⟨_, hwTop, hBtop, hTyM⟩, hTyGT, hMem, hSp, fun Δ => ?_⟩
  have hB0 : InBound (VLevel.eval v .zero) := H.inBound_zero
  have hBEs' : InBound (VLevel.eval v (.succ uE)) := hBEs
  have hBus' : InBound (VLevel.eval v (.succ u)) := hBus
  have hBu : InBound (u.eval v) := H.inBound_down (Nat.le_succ _) hBus
  have hBE : InBound (uE.eval v) := H.inBound_down (Nat.le_succ _) hBEs
  have hBim0 := inBound_imax H hB0 hBEs'
  have hBimM := inBound_imax H hBu hBim0
  have hBim5 := inBound_imax H hB0 hBE
  have hBim4 := inBound_imax H hBu hBim5
  have hBim3 := inBound_imax H hBE hBim4
  have hBim2 := inBound_imax H hBimM hBim3
  have hBim1 := inBound_imax H hBu hBim2
  have hS0 := (isGTypeAt_gSort H bud env U v hcl hvPos hwu hBus).2
  have hSCar := gEffCar_gSort H bud env U v hwu hBu
  have hApp0 : ∀ x, gApp H H.empty x = H.empty := fun x => by unfold gApp; rw [ite_eq_left rfl]
  have hEvEq : ∀ α a b, H.mem α (gSortCar H bud env U v u) →
      H.mem a (gEffCar H bud env U v α) → H.mem b (gEffCar H bud env U v α) →
      gApp H (gApp H (gApp H (M vNameEq [u]) α) a) b = gEqApp H bud env U v u α a b :=
    fun α a b hα ha hb => by
      rw [hMEq, gEqVal, gApp_gLam H bud env U v (hSCar ▸ hα),
        gApp_gLam H bud env U v ha, gApp_gLam H bud env U v hb]
  let eMot : VExpr := .forallE (.bvar 1)
    (.forallE (VExpr.apps (.const vNameEq [u]) [.bvar 2, .bvar 1, .bvar 0]) (.sort uE))
  let eH0 : VExpr := .app (.app (.bvar 0) (.bvar 1))
    (VExpr.apps (.const vNameEqRefl [u]) [.bvar 2, .bvar 1])
  let eT6 : VExpr := .forallE (VExpr.apps (.const vNameEq [u]) [.bvar 4, .bvar 3, .bvar 0])
    (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0))
  let eT5 : VExpr := .forallE (.bvar 3) eT6
  let eT4 : VExpr := .forallE eH0 eT5
  let eT3 : VExpr := .forallE eMot eT4
  let eT2 : VExpr := .forallE (.bvar 0) eT3
  have htyEq : tyL = .forallE (.sort u) eT2 := by
    simp [tyL, eqRecTyG, eT2, eT3, eT4, eT5, eT6, eH0, eMot, VExpr.instL, VLevel.inst, VExpr.apps]
  have hEvMot : ∀ α a, H.mem α (gSortCar H bud env U v u) →
      H.mem a (gEffCar H bud env U v α) →
      gEval H bud env U v M [a, α] eMot = gEqMotTy H bud env U v uE u α a := fun α a hα ha => by
    simp only [eMot, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    exact gPi_congr H bud env U v fun b hb => by rw [hEvEq α a b hα ha hb]
  have hEvH0 : ∀ α a mot, gEval H bud env U v M [mot, a, α] eH0 =
      gApp H (gApp H mot a) H.empty := fun α a mot => by
    simp [eH0, VExpr.apps, gEval, hMRefl, hApp0]
  have hL1 : ∀ (x y : VExpr), (x.liftN 1 0).inst y 0 = x := fun x y => VExpr.inst_liftN x y 0
  have hL2 : ∀ (x y : VExpr), (x.liftN 2 0).inst y 1 = x.liftN 1 0 := fun x y =>
    VExpr.inst_liftN_ge x y 1 0 1 (Nat.zero_le 1) (Nat.le_refl 1)
  have hL3 : ∀ (x y : VExpr), (x.liftN 3 0).inst y 2 = x.liftN 2 0 := fun x y =>
    VExpr.inst_liftN_ge x y 2 0 2 (Nat.zero_le 2) (Nat.le_refl 2)
  have hL4 : ∀ (x y : VExpr), (x.liftN 4 0).inst y 3 = x.liftN 3 0 := fun x y =>
    VExpr.inst_liftN_ge x y 3 0 3 (Nat.zero_le 3) (Nat.le_refl 3)
  have hL1' : ∀ (x : VExpr), (x.liftN 1 0).liftN 1 0 = x.liftN 2 0 := fun x =>
    VExpr.liftN_liftN_same x 1 1 0
  have hTyRec : ∀ Δ', HasTypeB InBound bud env U v Δ' (.const vNameEq.mkRec [uE, u]) tyL :=
    fun Δ' => .constDF hcRec rfl rfl (by simp [hwE, hwu]) (by simp [hwE, hwu])
      (VLevel.listEquiv_refl _) (by simpa using hokRec)
  have hSynTop : decKSet H (gSyn H (gEval H bud env U v M [] tyL)) Δ tyL := by
    have h1 := gSpineSyn_of_isGType H bud env U v M
      (isGType_of_mem_gSortCar H bud env U v hBtop hTyM) (hSp Δ)
    have hclR : tyL.ClosedN 0 := VExpr.closedN_instL (hcl.1 _ _ hcRec).2
    rwa [instSub_closed hclR] at h1
  dsimp only [tyL] at htyEq hSynTop hTyRec ⊢
  rw [htyEq] at hSynTop hMem hTyRec ⊢
  have hMkA1 : ∀ {Δ' eα'}, HasTypeB InBound bud env U v Δ' eα' (.sort u) →
      HasTypeB InBound bud env U v Δ' (.app (.const vNameEq.mkRec [uE, u]) eα')
        (eT2.inst eα' 0) := fun hα' => IsDefEqB.appDF (hTyRec _) hα'
  have hMkA2 : ∀ {Δ' eα' ea'}, HasTypeB InBound bud env U v Δ' eα' (.sort u) →
      HasTypeB InBound bud env U v Δ' ea' eα' →
      HasTypeB InBound bud env U v Δ' (.app (.app (.const vNameEq.mkRec [uE, u]) eα') ea')
        (.forallE (.forallE eα' (.forallE (VExpr.apps (.const vNameEq [u])
            [eα'.liftN 1 0, ea'.liftN 1 0, .bvar 0]) (.sort uE)))
          (.forallE (.app (.app (.bvar 0) (ea'.liftN 1 0))
              (VExpr.apps (.const vNameEqRefl [u]) [eα'.liftN 1 0, ea'.liftN 1 0]))
            (.forallE (eα'.liftN 2 0)
              (.forallE (VExpr.apps (.const vNameEq [u]) [eα'.liftN 3 0, ea'.liftN 3 0, .bvar 0])
                (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0)))))) := fun hα' ha' => by
    have h1 := hMkA1 hα'
    simp [eT2, eT3, eT4, eT5, eT6, eH0, eMot, VExpr.apps, VExpr.inst, VExpr.liftN_zero] at h1
    have h2 := IsDefEqB.appDF h1 ha'
    simpa [HasTypeB, VExpr.apps, VExpr.inst, hL1, hL2, hL3, hL4] using h2
  have hMkA3 : ∀ {Δ' eα' ea' em'}, HasTypeB InBound bud env U v Δ' eα' (.sort u) →
      HasTypeB InBound bud env U v Δ' ea' eα' →
      HasTypeB InBound bud env U v Δ' em' (.forallE eα' (.forallE (VExpr.apps (.const vNameEq [u])
        [eα'.liftN 1 0, ea'.liftN 1 0, .bvar 0]) (.sort uE))) →
      HasTypeB InBound bud env U v Δ'
        (.app (.app (.app (.const vNameEq.mkRec [uE, u]) eα') ea') em')
        (.forallE (.app (.app em' ea') (VExpr.apps (.const vNameEqRefl [u]) [eα', ea']))
          (.forallE (eα'.liftN 1 0)
            (.forallE (VExpr.apps (.const vNameEq [u]) [eα'.liftN 2 0, ea'.liftN 2 0, .bvar 0])
              (.app (.app (em'.liftN 3 0) (.bvar 1)) (.bvar 0))))) := fun hα' ha' hm' => by
    have h3 := IsDefEqB.appDF (hMkA2 hα' ha') hm'
    simpa [HasTypeB, VExpr.apps, VExpr.inst, VExpr.liftN_zero, hL1, hL2, hL3] using h3
  have hMkA4 : ∀ {Δ' eα' ea' em' eh'}, HasTypeB InBound bud env U v Δ' eα' (.sort u) →
      HasTypeB InBound bud env U v Δ' ea' eα' →
      HasTypeB InBound bud env U v Δ' em' (.forallE eα' (.forallE (VExpr.apps (.const vNameEq [u])
        [eα'.liftN 1 0, ea'.liftN 1 0, .bvar 0]) (.sort uE))) →
      HasTypeB InBound bud env U v Δ' eh'
        (.app (.app em' ea') (VExpr.apps (.const vNameEqRefl [u]) [eα', ea'])) →
      HasTypeB InBound bud env U v Δ'
        (.app (.app (.app (.app (.const vNameEq.mkRec [uE, u]) eα') ea') em') eh')
        (.forallE eα' (.forallE (VExpr.apps (.const vNameEq [u])
            [eα'.liftN 1 0, ea'.liftN 1 0, .bvar 0])
          (.app (.app (em'.liftN 2 0) (.bvar 1)) (.bvar 0)))) := fun hα' ha' hm' hh' => by
    have h4 := IsDefEqB.appDF (hMkA3 hα' ha' hm') hh'
    simpa [HasTypeB, VExpr.apps, VExpr.inst, VExpr.liftN_zero, hL1, hL2, hL3] using h4
  have hSp' : ∀ Δ', gSpineSyn H bud env U v M [] (.forallE (.sort u) eT2) Δ' [] :=
    fun Δ' => htyEq ▸ hSp Δ'
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ u)
    (w := .imax u (.imax (.imax u (.imax .zero (.succ uE))) (.imax uE (.imax u (.imax .zero uE)))))
    hwu ⟨hwu, ⟨⟨hwu, ⟨trivial, hwE⟩⟩, ⟨hwE, ⟨hwu, ⟨trivial, hwE⟩⟩⟩⟩⟩ hBus' hBim1 hS0
    (fun α hα => hP2 α (hSCar ▸ hα)) hMem ⟨_, by simpa [gEval, gSyn_gPi] using hSynTop, hTyRec Δ⟩
    fun pre1 Δ1 α eα _ hα hRα => ?_
  have hα' : H.mem α (gSortCar H bud env U v u) := hSCar ▸ hα
  have hαs1 := (gEffRel_gSort H bud env U v hwu hBu hα').mp hRα
  have hM2 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ u)
    (w := .imax u (.imax (.imax u (.imax .zero (.succ uE))) (.imax uE (.imax u (.imax .zero uE)))))
    hwu ⟨hwu, ⟨⟨hwu, ⟨trivial, hwE⟩⟩, ⟨hwE, ⟨hwu, ⟨trivial, hwE⟩⟩⟩⟩⟩ hBus' hBim1 hS0
    (fun α0 hα0 => hP2 α0 (hSCar ▸ hα0)) hMem hα
  rw [gEqRecVal, gApp_gLam H bud env U v (by simpa [gEval] using hα)] at hM2 ⊢
  have hSp2 := (hSp' Δ1).2.2 [] Δ1 α eα (.refl _) hα hRα
  have hSyn2 := gSpineSyn_of_isGType H bud env U v M
    (isGType_of_mem_gSortCar H bud env U v hBim1 (hP2 α hα')) hSp2
  have hαT1 := (gSyn_eq_tyEqGen H bud env U v hα' hαs1 hαs1).to_isDefEqB hwu hBus
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := u)
    (w := .imax (.imax u (.imax .zero (.succ uE))) (.imax uE (.imax u (.imax .zero uE))))
    hwu ⟨⟨hwu, ⟨trivial, hwE⟩⟩, ⟨hwE, ⟨hwu, ⟨trivial, hwE⟩⟩⟩⟩ hBu hBim2 hα'
    (fun a ha => hP3 α a hα' ha) hM2
    ⟨eT2.inst eα 0,
      by simpa [gEval, gSyn_gPi, eT2, eT3, eT4, eT5, eT6, eH0, eMot, vExprInstSub, VExpr.apps,
          VExpr.inst, VExpr.liftN_zero] using hSyn2,
      by simpa [VExpr.liftN] using hMkA1 hαT1⟩
    fun pre2 Δ2 a ea hcc2 ha hRa2 => ?_
  have hM3 := gApp_mem_gPi H bud env U v hcl hvPos (u := u)
    (w := .imax (.imax u (.imax .zero (.succ uE))) (.imax uE (.imax u (.imax .zero uE))))
    hwu ⟨⟨hwu, ⟨trivial, hwE⟩⟩, ⟨hwE, ⟨hwu, ⟨trivial, hwE⟩⟩⟩⟩ hBu hBim2 hα'
    (fun a0 ha0 => hP3 α a0 hα' ha0) hM2 ha
  rw [gApp_gLam H bud env U v (by simpa [gEval] using ha)] at hM3 ⊢
  have hαs2 := gSyn_weaken_ctxConv H bud env U v hα' hcc2 hαs1
  have hSp3 := hSp2.2.2 pre2 Δ2 a ea hcc2 ha hRa2
  have hSyn3 := gSpineSyn_of_isGType H bud env U v M
    (isGType_of_mem_gSortCar H bud env U v hBim2 (hP3 α a hα' ha)) hSp3
  have hαT2 := (gSyn_eq_tyEqGen H bud env U v hα' hαs2 hαs2).to_isDefEqB hwu hBus
  have haT2 := gBool_hasType_of_rel_aux H bud env U v hBu hα' ha hRa2 hαs2
  have hMotM := (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).1
  have hEqP3 : gEval H bud env U v M [a, α] eT3 =
      gPi H bud env U v (gEqMotTy H bud env U v uE u α a)
        (fun mot => gEval H bud env U v M [mot, a, α] eT4) := by
    simp [eT3, gEval, hEvMot α a hα' ha]
  rw [hEqP3] at hM3 hSyn3 ⊢
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .imax u (.imax .zero (.succ uE)))
    (w := .imax uE (.imax u (.imax .zero uE))) ⟨hwu, ⟨trivial, hwE⟩⟩
    ⟨hwE, ⟨hwu, ⟨trivial, hwE⟩⟩⟩ hBimM hBim3 hMotM
    (fun mot hm => hP4 α a mot hα' ha hm) hM3
    ⟨_, by simpa [gEval, gSyn_gPi, eT3, eT4, eT5, eT6, eH0, eMot, vExprInstSub, VExpr.apps,
          VExpr.liftN_zero] using hSyn3,
      by simpa [HasTypeB, VExpr.apps, VExpr.liftN] using hMkA2 hαT2 haT2⟩
    fun pre3 Δ3 mot em hcc3 hm hRm3 => ?_
  have hM4 := gApp_mem_gPi H bud env U v hcl hvPos (u := .imax u (.imax .zero (.succ uE)))
    (w := .imax uE (.imax u (.imax .zero uE))) ⟨hwu, ⟨trivial, hwE⟩⟩
    ⟨hwE, ⟨hwu, ⟨trivial, hwE⟩⟩⟩ hBimM hBim3 hMotM
    (fun mot0 hm0 => hP4 α a mot0 hα' ha hm0) hM3 hm
  rw [gApp_gLam H bud env U v hm] at hM4 ⊢
  have hαs3 := gSyn_weaken_ctxConv H bud env U v hα' hcc3 hαs2
  have hRa3 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBu hα' ha hcc3 hRa2
  have hSp4 := hSp3.2.2 pre3 Δ3 mot em hcc3 (by rw [hEvMot α a hα' ha]; exact hm)
    (by rw [hEvMot α a hα' ha]; exact hRm3)
  have hSyn4 := gSpineSyn_of_isGType H bud env U v M
    (isGType_of_mem_gSortCar H bud env U v hBim3 (hP4 α a mot hα' ha hm)) hSp4
  have hαT3 := (gSyn_eq_tyEqGen H bud env U v hα' hαs3 hαs3).to_isDefEqB hwu hBus
  have haT3 := gBool_hasType_of_rel_aux H bud env U v hBu hα' ha hRa3 hαs3
  have hmT3 := gBool_hasType_of_rel_aux H bud env U v hBimM hMotM hm hRm3
    (gEqMot_syn_self H bud env U v hcl hvPos hcEq hwE hwu hwE hwu
      (VLevel.equiv_refl _) (VLevel.equiv_refl _) hBEs hBus hokEq hα' ha hαs3 hRa3)
  have hH0M := (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).2.1 mot a hm ha
  have hEqP4 : gEval H bud env U v M [mot, a, α] eT4 =
      gPi H bud env U v (gApp H (gApp H mot a) H.empty)
        (fun h0 => gEval H bud env U v M [h0, mot, a, α] eT5) := by
    simp [eT4, gEval, hEvH0 α a mot]
  rw [hEqP4] at hM4 hSyn4 ⊢
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := uE) (w := .imax u (.imax .zero uE))
    hwE ⟨hwu, ⟨trivial, hwE⟩⟩ hBE hBim4 hH0M
    (fun h0 _ => hP5 α a mot h0 hα' ha hm) hM4
    ⟨_, by simpa [gEval, gSyn_gPi, eT4, eT5, eT6, eH0, vExprInstSub, VExpr.apps,
          VExpr.liftN_zero] using hSyn4,
      by simpa [HasTypeB, VExpr.apps, VExpr.liftN] using hMkA3 hαT3 haT3 hmT3⟩
    fun pre4 Δ4 h0 eh0 hcc4 hh0 hRh4 => ?_
  have hM5 := gApp_mem_gPi H bud env U v hcl hvPos (u := uE) (w := .imax u (.imax .zero uE))
    hwE ⟨hwu, ⟨trivial, hwE⟩⟩ hBE hBim4 hH0M
    (fun h0' _ => hP5 α a mot h0' hα' ha hm) hM4 hh0
  rw [gApp_gLam H bud env U v hh0] at hM5 ⊢
  have hαs4 := gSyn_weaken_ctxConv H bud env U v hα' hcc4 hαs3
  have hRa4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBu hα' ha hcc4 hRa3
  have hRm4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBimM hMotM hm hcc4 hRm3
  have hSp5 := hSp4.2.2 pre4 Δ4 h0 eh0 hcc4 (by rw [hEvH0]; exact hh0) (by rw [hEvH0]; exact hRh4)
  have hSyn5 := gSpineSyn_of_isGType H bud env U v M
    (isGType_of_mem_gSortCar H bud env U v hBim4 (hP5 α a mot h0 hα' ha hm)) hSp5
  have hαT4 := (gSyn_eq_tyEqGen H bud env U v hα' hαs4 hαs4).to_isDefEqB hwu hBus
  have haT4 := gBool_hasType_of_rel_aux H bud env U v hBu hα' ha hRa4 hαs4
  have hmT4 := gBool_hasType_of_rel_aux H bud env U v hBimM hMotM hm hRm4
    (gEqMot_syn_self H bud env U v hcl hvPos hcEq hwE hwu hwE hwu
      (VLevel.equiv_refl _) (VLevel.equiv_refl _) hBEs hBus hokEq hα' ha hαs4 hRa4)
  have hhT4 := gBool_hasType_of_rel_aux H bud env U v hBE hH0M hh0 hRh4
    ((gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).2.2
      hm ha hRm4 hRa4 (gEqRefl_app_rel H bud env U v hcl hcEq hcRefl hwu hwu
        (VLevel.equiv_refl _) hBus hokEq hokRefl hα' ha hαs4 hRa4))
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := u) (w := .imax .zero uE)
    hwu ⟨trivial, hwE⟩ hBu hBim5 hα'
    (fun b hb => hP6 α a mot h0 b hα' ha hm hb) hM5
    ⟨_, by simpa [gEval, gSyn_gPi, eT5, eT6, vExprInstSub, VExpr.apps,
          VExpr.liftN_zero] using hSyn5,
      by simpa [HasTypeB, VExpr.apps, VExpr.liftN] using hMkA4 hαT4 haT4 hmT4 hhT4⟩
    fun pre5 Δ5 b eb hcc5 hb hRb5 => ?_
  have hM6 := gApp_mem_gPi H bud env U v hcl hvPos (u := u) (w := .imax .zero uE)
    hwu ⟨trivial, hwE⟩ hBu hBim5 hα'
    (fun b0 hb0 => hP6 α a mot h0 b0 hα' ha hm hb0) hM5 hb
  rw [gApp_gLam H bud env U v (by simpa [gEval] using hb)] at hM6 ⊢
  have hαs5 := gSyn_weaken_ctxConv H bud env U v hα' hcc5 hαs4
  have hRa5 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBu hα' ha hcc5 hRa4
  have hRm5 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBimM hMotM hm hcc5 hRm4
  have hRh5 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBE hH0M hh0 hcc5 hRh4
  have hSp6 := hSp5.2.2 pre5 Δ5 b eb hcc5 hb hRb5
  have hSyn6 := gSpineSyn_of_isGType H bud env U v M
    (isGType_of_mem_gSortCar H bud env U v hBim5 (hP6 α a mot h0 b hα' ha hm hb)) hSp6
  have hαT5 := (gSyn_eq_tyEqGen H bud env U v hα' hαs5 hαs5).to_isDefEqB hwu hBus
  have haT5 := gBool_hasType_of_rel_aux H bud env U v hBu hα' ha hRa5 hαs5
  have hmT5 := gBool_hasType_of_rel_aux H bud env U v hBimM hMotM hm hRm5
    (gEqMot_syn_self H bud env U v hcl hvPos hcEq hwE hwu hwE hwu
      (VLevel.equiv_refl _) (VLevel.equiv_refl _) hBEs hBus hokEq hα' ha hαs5 hRa5)
  have hhT5 := gBool_hasType_of_rel_aux H bud env U v hBE hH0M hh0 hRh5
    ((gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).2.2
      hm ha hRm5 hRa5 (gEqRefl_app_rel H bud env U v hcl hcEq hcRefl hwu hwu
        (VLevel.equiv_refl _) hBus hokEq hokRefl hα' ha hαs5 hRa5))
  have hbT5 := gBool_hasType_of_rel_aux H bud env U v hBu hα' hb hRb5 hαs5
  have hApp5 := IsDefEqB.appDF (hMkA4 hαT5 haT5 hmT5 hhT5) hbT5
  simp [VExpr.apps, VExpr.inst, VExpr.liftN_zero, hL1, hL2] at hApp5
  have hEqM := (gEqApp_mem_gSortCar H bud env U v hcl hcEq hBus hα' ha hb).2.2
  have hEqC := gEffCar_gEqApp H bud env U v hcl hcEq hBus hα' ha hb
  have hEqP6 : gEval H bud env U v M [b, h0, mot, a, α] eT6 =
      gPi H bud env U v (gEqApp H bud env U v u α a b) (fun q => gApp H (gApp H mot b) q) := by
    simp only [eT6, gEval, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some]
    congr 1; simpa [VExpr.apps, gEval] using hEvEq α a b hα' ha hb
  rw [hEqP6] at hM6 hSyn6 ⊢
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .zero) (w := uE) trivial hwE hB0 hBE hEqM
    (fun q hq => by
      rw [hEqC, H.mem_singleton] at hq; subst hq
      exact (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).2.1 mot b hm hb)
    hM6 ⟨_, by simpa [gEval, gSyn_gPi, eT6, vExprInstSub, VExpr.apps, VExpr.liftN_zero] using hSyn6,
      by simpa [HasTypeB, VExpr.apps, VExpr.liftN] using hApp5⟩
    fun pre6 Δ6 q eeq hcc6 hq hRq6 => ?_
  rw [gApp_gLam H bud env U v hq]
  rw [hEqC, H.mem_singleton] at hq; subst hq
  have hαs6 := gSyn_weaken_ctxConv H bud env U v hα' hcc6 hαs5
  have hRa6 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBu hα' ha hcc6 hRa5
  have hRm6 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBimM hMotM hm hcc6 hRm5
  have hRh6 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBE hH0M hh0 hcc6 hRh5
  have hRb6 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hBu hα' hb hcc6 hRb5
  have hαT6 := (gSyn_eq_tyEqGen H bud env U v hα' hαs6 hαs6).to_isDefEqB hwu hBus
  have haT6 := gBool_hasType_of_rel_aux H bud env U v hBu hα' ha hRa6 hαs6
  have hmT6 := gBool_hasType_of_rel_aux H bud env U v hBimM hMotM hm hRm6
    (gEqMot_syn_self H bud env U v hcl hvPos hcEq hwE hwu hwE hwu
      (VLevel.equiv_refl _) (VLevel.equiv_refl _) hBEs hBus hokEq hα' ha hαs6 hRa6)
  have hhT6 := gBool_hasType_of_rel_aux H bud env U v hBE hH0M hh0 hRh6
    ((gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).2.2
      hm ha hRm6 hRa6 (gEqRefl_app_rel H bud env U v hcl hcEq hcRefl hwu hwu
        (VLevel.equiv_refl _) hBus hokEq hokRefl hα' ha hαs6 hRa6))
  have hbT6 := gBool_hasType_of_rel_aux H bud env U v hBu hα' hb hRb6 hαs6
  have hqT6 := gBool_hasType_of_rel_aux H bud env U v hB0 hEqM
    (by rw [hEqC, H.mem_singleton]) hRq6
    (gEqSyn_self H bud env U v hcl hcEq hwu hBus hokEq hα' ha hb hαs6 hRa6 hRb6).2
  by_cases hab : a = b
  · rw [ite_eq_left hab]; subst hab
    have hbaEq := gEffRel_eq_isDefEqB H bud env U v hBu hα' ha hRb6 hRa6 hαs6
    have hEqC' : HasTypeB InBound bud env U v Δ6 (.const vNameEq [u]) (vEqType.instL [u]) :=
      .constDF hcEq rfl rfl (by simp [hwu]) (by simp [hwu]) (VLevel.listEquiv_refl _)
        (by simpa using hokEq)
    have hEq1a := IsDefEqB.appDF hEqC' hαT6
    simp [VExpr.instL, VLevel.inst, VExpr.inst, VExpr.liftN_zero] at hEq1a
    have hEq1b := IsDefEqB.appDF hEq1a haT6
    simp [VExpr.inst, hL1] at hEq1b
    have hEqTyEq := IsDefEqB.appDF hEq1b hbaEq
    simp [VExpr.inst] at hEqTyEq
    have hqAA := IsDefEqB.defeq hB0 hEqTyEq (by simpa [HasTypeB, VExpr.apps] using hqT6)
    have hRedK := vEqDecl_eqK_beta_red H bud env U v hcl hcEq hcRefl hcRec hdK hwE hwu hBEs hBus
      hokEq hokRefl hokRec hokK hαT6 haT6 hmT6 hhT6 (by simpa [HasTypeB, VExpr.apps] using hqAA)
    have hCong5 := IsDefEqB.appDF (hMkA4 hαT6 haT6 hmT6 hhT6) hbaEq
    simp [VExpr.apps, VExpr.inst, VExpr.liftN_zero, hL1, hL2] at hCong5
    have hCong6 := IsDefEqB.appDF hCong5 (by simpa [HasTypeB, VExpr.apps] using hqT6)
    simp [VExpr.inst, VExpr.liftN_zero, hL1] at hCong6
    have hMotCong1 := IsDefEqB.appDF hmT6 hbaEq
    simp [VExpr.apps, VExpr.inst, VExpr.liftN_zero, hL1] at hMotCong1
    have hMotCong := IsDefEqB.appDF hMotCong1 (by simpa [HasTypeB, VExpr.apps] using hqT6)
    simp [VExpr.inst] at hMotCong
    have hFull := IsDefEqB.symm
      (.trans (by simpa [VExpr.apps] using IsDefEqB.defeq hBE hMotCong hCong6) hRedK)
    have hSynTarget := (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).2.2
      hm ha hRm6 hRa6 (by
        rw [gEffRel_gEqApp_iff H bud env U v hcl hcEq hBus hα' ha ha]
        have hS := (gEqSyn_self H bud env U v hcl hcEq hwu hBus hokEq hα' ha ha hαs6 hRa6 hRa6).2
        rw [gEqApp, gSyn_gPropInd] at hS
        exact ⟨_, hS, by simpa [HasTypeB, VExpr.apps] using hqAA⟩)
    have hRel := gBool_rel_closed_isDefEqB_aux H bud env U v hBE hH0M hh0 hRh6 hSynTarget hFull
    simpa [VExpr.apps, VExpr.liftN] using hRel
  · rw [ite_eq_right hab]
    have hTargetM := (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).2.1
      mot b hm hb
    have hIsT := isGType_of_mem_gSortCar H bud env U v hBE hTargetM
    obtain ⟨_, _, _, synT, _, _, reflT, _, hTeq, _, _, _, _, _, _, _, hreflT⟩ :=
      mem_gSortCar_isGTypeAt H bud env U v hTargetM
    rw [gEffRefl_of_isGType H bud env U v hIsT, gEffRel_of_isGType H bud env U v hIsT, hTeq,
      gReflMap_gType, gRelMap_gType]
    have hTm := gEqRecNeutSyn_isTmSyn H bud env U v hcl hvPos hcEq hcRefl hcRec hwE hwu hBEs hBus
      hOkRecImplies hα' ha hm hh0 hb
    rw [hTeq, gSyn_gType] at hTm
    have hTmDec : IsTmSyn InBound bud env U v (decKSet H synT)
        (decKSet H (encKSet H (gEqRecNeutSyn H bud env U v uE u α a mot h0 b))) := by
      have hEq : decKSet H (encKSet H (gEqRecNeutSyn H bud env U v uE u α a mot h0 b)) =
          gEqRecNeutSyn H bud env U v uE u α a mot h0 b := by
        funext Δ' e'; exact propext (decKSet_encKSet H _ Δ' e')
      rw [hEq]; exact hTm
    refine (hreflT _ (encKSet_mem_powerset H _)).2 hTmDec Δ6 _ ((decKSet_encKSet H _ _ _).mpr ?_)
    have hResSyn := (gEqMot_aux H bud env U v hcl hvPos hcEq hwE hwu hBEs hBus hα' ha).2.2
      hm hb hRm6 hRb6 hRq6
    have h5 := IsDefEqB.appDF (hMkA4 hαT6 haT6 hmT6 hhT6) hbT6
    simp [VExpr.apps, VExpr.inst, VExpr.liftN_zero, hL1, hL2] at h5
    have hApp6 := IsDefEqB.appDF h5 (by simpa [HasTypeB, VExpr.apps] using hqT6)
    simp [VExpr.inst, VExpr.liftN_zero, hL1] at hApp6
    exact ⟨uE, u, _, _, _, _, _, _, _, VLevel.equiv_refl _, VLevel.equiv_refl _, hwE, hwu, hokRec,
      hαs6, hRa6, hRm6, hRh6, hRb6, hRq6, hResSyn, by simpa [VExpr.apps, VExpr.liftN] using hApp6⟩

end EqRecSec

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 gEffCar_gEqApp
#assert_std3 gEffRel_gEqApp_iff
#assert_std3 gEqRefl_app_rel
#assert_std3 gEqMot_aux
#assert_std3 gEqMot_syn_self
#assert_std3 gEqRecNeutSyn_isTmSyn
#assert_std3 gEqRec_ty_spec
#assert_std3 gEqRec_const_spec

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEqRec
