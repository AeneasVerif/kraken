/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndQuotFinal
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 General `Quot` Extension Combinator (`gEnvIndState_addQuot`)
(`SingleFile/UnivGEnvIndQuotTop`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) completion of the general inductive
`Quot` combinator:

1. **`gPi_app_hasType_of_syn`**: universal 1-step typing-propagation lemma across
  `gEffRel_gPi_intro`
   spines (eliminates all manual intermediate `liftN`/`inst` typing boilerplate for arbitrary-arity
   glued eliminators like `Quot.lift`, `Eq.rec`, `Enum.rec`, and `Struct.rec`!).
2. **`gQuotLift_const_ok`**: full glued `const_ok` proof for `Quot.lift.{u, w}`.
3. **`gEnvIndState_addQuot`**: extends ANY `GEnvIndState H bud env` satisfying `QuotPrecond env`
   and `QuotBudOk InBound bud bud' env` to `GEnvIndState H bud' env.addQuot` (`Quot`, `Quot.mk`,
   `Quot.lift`, `Quot.ind`, `vQuotLiftDefEq`, `vQuotIndDefEq`, plus `GTagSpec.quot_tag` discharging
   `hQuotInj`!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndQuotTop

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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndQuot
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndQuotStep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndQuotAdd
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndQuotFinal
open scoped LeanQbe.T.BvHom

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivGEnvIndQuotTop leaked arch imports: {arch.toList}"

public section

/-! ## 1. Universal `gPi` Application Typing-Propagation Lemma -/

/-- Universal 1-step typing-propagation helper for nested `gEffRel_gPi_intro` proofs:
given `ef` typed at some `E ∈ gPiSyn S F Δ` and a Kripke-glued argument `(x, ea)` in `Δ'`,
automatically produces `B_x ∈ decKSet (gSyn (F x)) Δ'` with
`HasTypeB Δ' (.app (ef.liftN pre.length 0) ea) B_x`! -/
theorem gPi_app_hasType_of_syn {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    {u w : VLevel} {S x : H.Val} {F : H.Val → H.Val} {Δ pre Δ' : List VExpr} {ef ea : VExpr}
    (hwu : u.WF U) (hww : w.WF U) (hBu : InBound (u.eval v)) (hBw : InBound (w.eval v))
    (hS : H.mem S (gSortCar H bud env U v u))
    (hF : ∀ y, H.mem y (gEffCar H bud env U v S) → H.mem (F y) (gSortCar H bud env U v w))
    (hTy : ∃ E, decKSet H (gPiSyn H bud env U v S F) Δ E ∧ HasTypeB InBound bud env U v Δ ef E)
    (hcc : CtxConvB InBound bud env U v (pre ++ Δ) Δ')
    (hx : H.mem x (gEffCar H bud env U v S))
    (hRelx : gEffRel H bud env U v S x Δ' ea) :
    ∃ B_x, decKSet H (gSyn H (F x)) Δ' B_x ∧
      HasTypeB InBound bud env U v Δ' (.app (ef.liftN pre.length 0) ea) B_x := by
  obtain ⟨E, hE, hef⟩ := hTy
  have hBim := inBound_imax H hBu hBw
  have ⟨hGPi, _⟩ := gPi_mem_gSortCar_imax H bud env U v hcl hvPos hwu hww hBu hBw hS hF
  obtain ⟨_, _, _, synP, _, _, _, _, hPeq, _, _, hTyP, _⟩ := hGPi
  have hSynEq : synP = gPiSyn H bud env U v S F := by
    have h1 := congrArg (gSyn H) hPeq; rw [gSyn_gType, gSyn_gPi] at h1; exact h1.symm
  have hE' : decKSet H (gPiSyn H bud env U v S F) Δ' (E.liftN pre.length 0) := by
    rw [← hSynEq] at hE ⊢; exact hTyP.2.2.1 _ _ _ hcc (hTyP.2.1 Δ pre E hE)
  have hef' : HasTypeB InBound bud env U v Δ' (ef.liftN pre.length 0) (E.liftN pre.length 0) :=
    isDefEqB_ctxConvB hcl hcc (IsDefEqB.weakenN (Δ := pre) hcl hef)
  rw [gPiSyn, decKSet_encKSet] at hE'
  obtain ⟨A, B, l', hA, hB, hl', hEqE⟩ := hE'
  have hBl' : InBound (l'.eval v) := by
    rw [gPiLvl, decLvlSet_encLvlSet] at hl'
    obtain ⟨u', w', hu', hw', heq⟩ := hl'
    obtain ⟨_, _, _, _, _, _, _, _, hSeq, _⟩ := mem_gSortCar_isGTypeAt H bud env U v hS
    rw [hSeq, gLvl_gType, decLvlSet_encLvlSet] at hu'
    have hwx := hw' x hx
    obtain ⟨_, _, _, _, _, _, _, _, hFxeq, _⟩ := mem_gSortCar_isGTypeAt H bud env U v (hF x hx)
    rw [hFxeq, gLvl_gType, decLvlSet_encLvlSet] at hwx
    have : l'.eval v = (VLevel.imax u w).eval v := by rw [heq v]; simp [VLevel.eval, hu' v, hwx v]
    rw [this]; exact hBim
  have hefPi : HasTypeB InBound bud env U v Δ' (ef.liftN pre.length 0) (.forallE A B) :=
    hEqE.transfer_isDefEqB hBl' hef'
  have heaA : HasTypeB InBound bud env U v Δ' ea A :=
    isTmSyn_hasType_of_gEffRel H hBu hS hx hRelx hA
  rw [gPiBodySyn, decKSet_encKSet] at hB
  have hBx := hB [] Δ' x ea (.refl Δ') hx hRelx
  simp only [List.length_nil, VExpr.liftN_zero] at hBx
  exact ⟨B.inst ea 0, hBx, .appDF hefPi heaA⟩

/-- Lifting `gEffRel T x Δ0 e` across `CtxConvB (pre ++ Δ0) Δ1` on any `T ∈ gSortCar l`. -/
theorem gEffRel_weaken_ctxConv {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat} {l : VLevel} {T x : H.Val}
    {Δ0 pre Δ1 : List VExpr} {e : VExpr}
    (hBl : InBound (l.eval v)) (hT : H.mem T (gSortCar H bud env U v l))
    (hx : H.mem x (gEffCar H bud env U v T))
    (hcc : CtxConvB InBound bud env U v (pre ++ Δ0) Δ1)
    (hRel : gEffRel H bud env U v T x Δ0 e) :
    gEffRel H bud env U v T x Δ1 (e.liftN pre.length 0) :=
  let hTm := isTmSyn_of_gEffRel H hBl hT hx
  hTm.2.2.1 _ _ _ hcc (hTm.2.1 Δ0 pre e hRel)

/-- Lifting `decKSet (gSyn T) Δ0 A` across `CtxConvB (pre ++ Δ0) Δ1` on any `T ∈ gSortCar l`. -/
theorem gSyn_weaken_ctxConv {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat} {l : VLevel} {T : H.Val}
    {Δ0 pre Δ1 : List VExpr} {A : VExpr}
    (hT : H.mem T (gSortCar H bud env U v l))
    (hcc : CtxConvB InBound bud env U v (pre ++ Δ0) Δ1)
    (hSyn : decKSet H (gSyn H T) Δ0 A) :
    decKSet H (gSyn H T) Δ1 (A.liftN pre.length 0) := by
  obtain ⟨_, _, _, synT, _, _, _, _, hTeq, _, _, hTyT, _⟩ := mem_gSortCar_isGTypeAt H bud env U v hT
  rw [hTeq, gSyn_gType] at hSyn ⊢
  exact hTyT.2.2.1 _ _ _ hcc (hTyT.2.1 Δ0 pre A hSyn)

/-! ## 2. `gQuotLift_const_ok` -/

open Classical in
theorem gQuotLift_const_ok_body {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {budA : VBudget} {envA : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {M : VName → List VLevel → H.Val}
    (hclA : envA.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcEqA : envA.constants vNameEq = some ⟨1, vEqType⟩)
    (hcQA : envA.constants vNameQuot = some ⟨1, vQuotType⟩)
    (hcQMkA : envA.constants vNameQuotMk = some ⟨1, vQuotMkType⟩)
    (hcQLA : envA.constants vNameQuotLift = some ⟨2, vQuotLiftType⟩)
    (hdQLA : envA.defeqs vQuotLiftDefEq)
    {u w : VLevel} (hwu : u.WF U) (hww : w.WF U)
    (hB1us : InBound (max 1 (u.eval v) + 1)) (hBws : InBound (w.eval v + 1))
    (hokEqA : budA.okConst vNameEq [w.eval v]) (hokQA : budA.okConst vNameQuot [u.eval v])
    (hokQMkA : budA.okConst vNameQuotMk [u.eval v])
    (hokQLA : budA.okConst vNameQuotLift [u.eval v, w.eval v])
    (hokDfA : budA.okDefEq vQuotLiftDefEq [u.eval v, w.eval v])
    {αv rv βv fv qv : H.Val} {Δ6 : List VExpr} {α6 r6 β6 f6 h6 qe : VExpr}
    (hαv' : H.mem αv (gSortCar H budA envA U v u))
    (hrv : H.mem rv (gEffCar H budA envA U v (gQuotRelTy H budA envA U v αv)))
    (hβv' : H.mem βv (gSortCar H budA envA U v w))
    (hfv : H.mem fv (gEffCar H budA envA U v (gPi H budA envA U v αv fun _ => βv)))
    (hMemSan : H.mem (gEval H budA envA U v M [fv, βv, rv, αv] (vQuotLiftSanity.instL [u, w]))
      (gSortCar H budA envA U v .zero))
    (hSanSyn : ∀ Δ u' w' αe re βe fe,
      u.Equiv u' → u'.WF U → w.Equiv w' → w'.WF U →
      decKSet H (gSyn H αv) Δ αe →
      gEffRel H budA envA U v (gQuotRelTy H budA envA U v αv) rv Δ re →
      decKSet H (gSyn H βv) Δ βe →
      gEffRel H budA envA U v (gPi H budA envA U v αv fun _ => βv) fv Δ fe →
      decKSet H (gSyn H (gEval H budA envA U v M [fv, βv, rv, αv] (vQuotLiftSanity.instL [u, w])))
        Δ (vExprInstSub [fe, βe, re, αe] 0 (vQuotLiftSanity.instL [u', w'])))
    (hqv : H.mem qv (gEffCar H budA envA U v (gQuotType H budA envA U v u αv rv)))
    (hα6 : decKSet H (gSyn H αv) Δ6 α6)
    (hr6 : gEffRel H budA envA U v (gQuotRelTy H budA envA U v αv) rv Δ6 r6)
    (hβ6 : decKSet H (gSyn H βv) Δ6 β6)
    (hf6 : gEffRel H budA envA U v (gPi H budA envA U v αv fun _ => βv) fv Δ6 f6)
    (hh6 : gEffRel H budA envA U v
      (gEval H budA envA U v M [fv, βv, rv, αv] (vQuotLiftSanity.instL [u, w])) H.empty Δ6 h6)
    (hRelq : gEffRel H budA envA U v (gQuotType H budA envA U v u αv rv) qv Δ6 qe)
    (hApp6 : HasTypeB InBound budA envA U v Δ6
      (VExpr.apps (.const vNameQuotLift [u, w]) [α6, r6, β6, f6, h6, qe]) β6) :
    gEffRel H budA envA U v βv
      (if h : ∃ a, H.mem a (gEffCar H budA envA U v αv) ∧ qv = gQuotMkTag H a then
          gApp H fv (Classical.choose h)
        else
          gEffRefl H budA envA U v βv
            (encKSet H (gQuotLiftNeutSyn H budA envA U v u w αv rv βv fv
              (gEval H budA envA U v M [fv, βv, rv, αv] (vQuotLiftSanity.instL [u, w])) qv)))
      Δ6 (VExpr.apps (.const vNameQuotLift [u, w]) [α6, r6, β6, f6, h6, qe]) := by
  have hBs : InBound (u.eval v + 1) := H.inBound_down (by omega) hB1us
  have hBu : InBound (u.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hBw : InBound (w.eval v) := H.inBound_down (Nat.le_succ _) hBws
  have hBmax : InBound ((VLevel.max (.succ .zero) u).eval v) := by
    change InBound (max 1 (u.eval v)); exact H.inBound_down (Nat.le_succ _) hB1us
  let lr : VLevel := .imax u (.imax u (.succ .zero))
  have hBlr : InBound (lr.eval v) :=
    inBound_imax H hBu (inBound_imax H hBu
      (H.inBound_down (by change 1 ≤ max 1 (u.eval v) + 1; omega) hB1us))
  have hBfw : InBound ((VLevel.imax u w).eval v) := inBound_imax H hBu hBw
  have hwfUW : ∀ l ∈ ([u, w] : List VLevel), l.WF U := by simp [hwu, hww]
  have hMemR := (gQuotRelTy_mem_gSortCar H budA envA U v hclA hvPos hwu hBu hαv').2
  have hMemF := (gPi_mem_gSortCar_imax H budA envA U v hclA hvPos hwu hww hBu hBw
    hαv' fun _ _ => hβv').2
  have hMemQ := (isGTypeAt_gQuotType H budA envA U v hclA hvPos hcQA hcQMkA hwu hBs
    hokQA hokQMkA hαv' hrv).2
  by_cases hCtor : ∃ a, H.mem a (gEffCar H budA envA U v αv) ∧ qv = gQuotMkTag H a
  · rw [dite_eq_left hCtor]
    obtain ⟨ha, hqvEq⟩ := Classical.choose_spec hCtor
    let a := Classical.choose hCtor
    have hGtQ := (isGTypeAt_gQuotType H budA envA U v hclA hvPos hcQA hcQMkA hwu hBs
      hokQA hokQMkA hαv' hrv).1
    have hTagMem : H.mem (gQuotMkTag H a) (H.image (gQuotMkTag H) (gEffCar H budA envA U v αv)) :=
      H.mem_image.mpr ⟨a, ha, rfl⟩
    have hRelq' := hRelq; rw [hqvEq] at hRelq'
    rw [gQuotType, gEffRel_gTaggedDataType_ctor H budA envA U v hGtQ hBmax hTagMem
      (gQuotMkTag_ne_gData H a)] at hRelq'
    have hex : ∃ a', H.mem a' (gEffCar H budA envA U v αv) ∧ gQuotMkTag H a = gQuotMkTag H a' :=
      ⟨a, ha, rfl⟩
    rw [dite_eq_left hex, ← gQuotMkTag_inj H (Classical.choose_spec hex).2, gQuotMkRel,
      decKSet_encKSet] at hRelq'
    obtain ⟨u', αe', re', ae', hu', hwu', hαe', hre', hae', hQTy', hqeMk⟩ := hRelq'
    have hα6T : HasTypeB InBound budA envA U v Δ6 α6 (.sort u) := by
      obtain ⟨_, _, _, synα, _, _, _, _, hαeq, _, _, hTyα, _⟩ :=
        mem_gSortCar_isGTypeAt H budA envA U v hαv'
      rw [hαeq, gSyn_gType] at hα6; exact (hTyα.1 Δ6 α6 hα6).to_isDefEqB hwu hBs
    have hβ6T : HasTypeB InBound budA envA U v Δ6 β6 (.sort w) := by
      obtain ⟨_, _, _, synβ, _, _, _, _, hβeq, _, _, hTyβ, _⟩ :=
        mem_gSortCar_isGTypeAt H budA envA U v hβv'
      rw [hβeq, gSyn_gType] at hβ6; exact (hTyβ.1 Δ6 β6 hβ6).to_isDefEqB hww hBws
    have hr6T : HasTypeB InBound budA envA U v Δ6 r6
        (.forallE α6 (.forallE (α6.liftN 1 0) (.sort .zero))) :=
      isTmSyn_hasType_of_gEffRel H hBlr hMemR hrv hr6
        (gQuotRelTy_syn_mem H budA envA U v hclA hvPos hwu hwu (VLevel.equiv_refl _)
          hBs hαv' hα6)
    have hf6T : HasTypeB InBound budA envA U v Δ6 f6 (.forallE α6 (β6.liftN 1 0)) := by
      have hSynF6 : decKSet H (gSyn H (gPi H budA envA U v αv fun _ => βv)) Δ6
          (.forallE α6 (β6.liftN 1 0)) := by
        obtain ⟨_, _, _, synα, _, _, _, _, hαeq, _, _, _, _⟩ :=
          mem_gSortCar_isGTypeAt H budA envA U v hαv'
        obtain ⟨_, _, _, synβ, _, _, _, _, hβeq, _, _, hTyβ, _⟩ :=
          mem_gSortCar_isGTypeAt H budA envA U v hβv'
        rw [gSyn_gPi, gPiSyn, decKSet_encKSet]
        refine ⟨α6, β6.liftN 1 0, .imax u w, hα6, ?_, ?_,
          .base ⟨.imax u w, ⟨hwu, hww⟩, VLevel.equiv_refl _,
            .forallEDF hBu hBw hα6T (IsDefEqB.weakenN (Δ := [α6]) hclA hβ6T)⟩⟩
        · rw [gPiBodySyn, decKSet_encKSet]; intro pre Δ' _ ea hcc _ _
          have hSw : ((β6.liftN 1 0).liftN pre.length 1).inst ea 0 = β6.liftN pre.length 0 := by
            have hs := VExpr.liftN_liftN_comm β6 1 pre.length 0 0 (Nat.zero_le 0)
            simp only [Nat.zero_add] at hs; rw [hs, VExpr.inst_liftN]
          rw [hSw, hβeq, gSyn_gType]; rw [hβeq, gSyn_gType] at hβ6
          exact hTyβ.2.2.1 _ _ _ hcc (hTyβ.2.1 Δ6 pre β6 hβ6)
        · rw [gPiLvl, decLvlSet_encLvlSet]
          refine ⟨u, w, ?_, fun _ _ => ?_, VLevel.equiv_refl _⟩
          · rw [hαeq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
          · rw [hβeq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
      exact isTmSyn_hasType_of_gEffRel H hBfw hMemF hfv hf6 hSynF6
    have hh6T : HasTypeB InBound budA envA U v Δ6 h6
        (vExprInstSub [f6, β6, r6, α6] 0 (vQuotLiftSanity.instL [u, w])) :=
      isTmSyn_hasType_of_gEffRel H (l := .zero) H.inBound_zero hMemSan
        (mem_empty_gEffCar_prop H hMemSan).2 hh6
        (hSanSyn Δ6 u w α6 r6 β6 f6 (VLevel.equiv_refl _) hwu (VLevel.equiv_refl _) hww
          hα6 hr6 hβ6 hf6)
    have hae'T : HasTypeB InBound budA envA U v Δ6 ae' α6 :=
      isTmSyn_hasType_of_gEffRel H hBu hαv' ha hae' hα6
    have hqeEq : IsDefEqB InBound budA envA U v Δ6 qe
        (VExpr.apps (.const vNameQuotMk [u]) [α6, r6, ae'])
        (VExpr.apps (.const vNameQuot [u]) [α6, r6]) := by
      have hQ6T : HasTypeB InBound budA envA U v Δ6 (VExpr.apps (.const vNameQuot [u]) [α6, r6])
          (.sort (.max (.succ .zero) u)) := by
        have hQC6 : HasTypeB InBound budA envA U v Δ6 (.const vNameQuot [u]) (vQuotType.instL [u])
          :=
          .constDF hcQA rfl rfl (by simp [hwu]) (by simp [hwu]) (VLevel.listEquiv_refl _) hokQA
        have h1 := IsDefEqB.appDF hQC6 hα6T
        have h2 := IsDefEqB.appDF (by
          simpa [vQuotType, vQuotRelTy, VExpr.instL, VLevel.inst, VExpr.inst, VExpr.liftN,
            VExpr.liftN_zero] using h1) hr6T
        simpa [HasTypeB, VExpr.apps, VExpr.inst] using h2
      have hMk6T : HasTypeB InBound budA envA U v Δ6
          (VExpr.apps (.const vNameQuotMk [u]) [α6, r6, ae'])
          (VExpr.apps (.const vNameQuot [u]) [α6, r6]) := by
        have hMkC : HasTypeB InBound budA envA U v Δ6 (.const vNameQuotMk [u])
            (vQuotMkType.instL [u]) :=
          .constDF hcQMkA rfl rfl (by simp [hwu]) (by simp [hwu]) (VLevel.listEquiv_refl _) hokQMkA
        have h1 := IsDefEqB.appDF hMkC hα6T
        have h2 := IsDefEqB.appDF (by
          simpa [vQuotMkType, vQuotRelTy, VExpr.apps, VExpr.instL, VLevel.inst, VExpr.inst,
            VExpr.liftN, VExpr.liftN_zero] using h1) hr6T
        have hL2 : ((α6.liftN 2 0).inst r6 1).inst ae' 0 = α6 := by
          have h' : (α6.liftN 2 0).inst r6 1 = α6.liftN 1 0 := by
            simpa using VExpr.inst_liftN_ge α6 r6 1 0 1 (Nat.zero_le 1) (by omega)
          rw [h', VExpr.inst_liftN]
        have h3 := IsDefEqB.appDF (by
          simpa [VExpr.apps, VExpr.inst, VExpr.liftN_zero, VExpr.inst_liftN] using h2) hae'T
        simpa [HasTypeB, VExpr.apps, VExpr.inst, VExpr.liftN_zero, VExpr.inst_liftN, hL2] using h3
      have hMk6Rel : gEffRel H budA envA U v (gQuotType H budA envA U v u αv rv) qv Δ6
          (VExpr.apps (.const vNameQuotMk [u]) [α6, r6, ae']) := by
        rw [hqvEq, gQuotType, gEffRel_gTaggedDataType_ctor H budA envA U v hGtQ hBmax hTagMem
          (gQuotMkTag_ne_gData H a), dite_eq_left hex,
          ← gQuotMkTag_inj H (Classical.choose_spec hex).2, gQuotMkRel, decKSet_encKSet]
        exact ⟨u, α6, r6, ae', VLevel.equiv_refl u, hwu, hα6, hr6, hae', hQ6T, hMk6T⟩
      have hSynQ6 : decKSet H (gSyn H (gQuotType H budA envA U v u αv rv)) Δ6
          (VExpr.apps (.const vNameQuot [u]) [α6, r6]) := by
        rw [gQuotType, gSyn_gTaggedDataType, gQuotSyn, decKSet_encKSet]
        exact ⟨u, α6, r6, VLevel.equiv_refl u, hwu, hα6, hr6,
          .base ⟨.max (.succ .zero) u, ⟨trivial, hwu⟩, VLevel.equiv_refl _, hQ6T⟩⟩
      exact (isTmSyn_of_gEffRel H hBmax hMemQ hqv).2.2.2.1 Δ6 qe _ hRelq hMk6Rel _ hSynQ6
    have hLiftBeta := isDefEqB_quotLift_beta H hclA hcEqA hcQA hcQMkA hcQLA hdQLA
      hwu hww hB1us hBws hokEqA hokQA hokQMkA hokQLA hokDfA hα6T hr6T hβ6T hf6T hh6T hae'T
    have hLiftPrefix : HasTypeB InBound budA envA U v Δ6
        (VExpr.apps (.const vNameQuotLift [u, w]) [α6, r6, β6, f6, h6])
        (.forallE (VExpr.apps (.const vNameQuot [u]) [α6, r6]) (β6.liftN 1 0)) := by
      have hQLC : HasTypeB InBound budA envA U v Δ6 (.const vNameQuotLift [u, w])
          (vQuotLiftType.instL [u, w]) :=
        .constDF hcQLA rfl rfl hwfUW hwfUW (VLevel.listEquiv_refl _) hokQLA
      have hLiftInst : ∀ (e x1 x2 : VExpr), ((e.liftN 2 0).inst x1 1).inst x2 0 = e := fun e x1 x2
        => by
        have h' : (e.liftN 2 0).inst x1 1 = e.liftN 1 0 := by
          simpa using VExpr.inst_liftN_ge e x1 1 0 1 (Nat.zero_le 1) (by omega)
        rw [h', VExpr.inst_liftN]
      have hLift3 : ∀ (e x1 x2 x3 : VExpr), (((e.liftN 3 0).inst x1 2).inst x2 1).inst x3 0 = e :=
        fun e x1 x2 x3 => by
          have h' : (e.liftN 3 0).inst x1 2 = e.liftN 2 0 := by
            simpa using VExpr.inst_liftN_ge e x1 2 0 2 (Nat.zero_le 2) (by omega)
          rw [h', hLiftInst]
      have hLift4 : ∀ (e x1 x2 x3 x4 : VExpr),
          ((((e.liftN 4 0).inst x1 3).inst x2 2).inst x3 1).inst x4 0 = e := fun e x1 x2 x3 x4 => by
        have h' : (e.liftN 4 0).inst x1 3 = e.liftN 3 0 := by
          simpa using VExpr.inst_liftN_ge e x1 3 0 3 (Nat.zero_le 3) (by omega)
        rw [h', hLift3]
      have hSanSub : ((((vQuotLiftSanity.instL [u, w]).inst α6 3).inst r6 2).inst β6 1).inst f6 0 =
          vExprInstSub [f6, β6, r6, α6] 0 (vQuotLiftSanity.instL [u, w]) := by
        have hclS : (vQuotLiftSanity.instL [u, w]).ClosedN 4 := by
          simp [vQuotLiftSanity, VExpr.apps, VExpr.instL, VExpr.ClosedN]
        rw [instSub_cons (a := f6) (σ := [β6, r6, α6]) (k := 0) (by simpa using hclS),
            instSub_cons (a := β6) (σ := [r6, α6]) (k := 1) (by simpa using hclS),
            instSub_cons (a := r6) (σ := [α6]) (k := 2) (by simpa using hclS),
            instSub_cons (a := α6) (σ := []) (k := 3) (by simpa using hclS),
            instSub_closed (k := 4) hclS]
      have h1 := IsDefEqB.appDF hQLC hα6T
      have h2 := IsDefEqB.appDF (by
        simpa [vQuotLiftType, vQuotRelTy, VExpr.instL, VLevel.inst, VExpr.inst, VExpr.liftN,
          VExpr.liftN_zero] using h1) hr6T
      have h3 := IsDefEqB.appDF (by simpa [VExpr.inst, VExpr.liftN, VExpr.liftN_zero] using h2) hβ6T
      have h4 := IsDefEqB.appDF (by
        simpa [VExpr.inst, VExpr.liftN, VExpr.liftN_zero, VExpr.inst_liftN, hLiftInst] using h3)
          hf6T
      have h5 := IsDefEqB.appDF (by
        simpa [VExpr.inst, VExpr.liftN, VExpr.liftN_zero, VExpr.inst_liftN, hLiftInst,
          hLift3, hLift4, hSanSub] using h4) hh6T
      have hL3β : (((β6.liftN 3 0).inst f6 2).inst h6 1) = β6.liftN 1 0 := by
        have ha1 : (β6.liftN 3 0).inst f6 2 = β6.liftN 2 0 := by
          simpa using VExpr.inst_liftN_ge β6 f6 2 0 2 (Nat.zero_le 2) (by omega)
        have ha2 : (β6.liftN 2 0).inst h6 1 = β6.liftN 1 0 := by
          simpa using VExpr.inst_liftN_ge β6 h6 1 0 1 (Nat.zero_le 1) (by omega)
        rw [ha1, ha2]
      simpa [HasTypeB, VExpr.apps, VExpr.instL, VLevel.inst, VExpr.inst, VExpr.liftN,
        VExpr.liftN_zero, VExpr.inst_liftN, hLiftInst, hLift3, hLift4, hL3β] using h5
    have hLiftCongr : IsDefEqB InBound budA envA U v Δ6
        (VExpr.apps (.const vNameQuotLift [u, w]) [α6, r6, β6, f6, h6, qe])
        (VExpr.apps (.const vNameQuotLift [u, w])
          [α6, r6, β6, f6, h6, VExpr.apps (.const vNameQuotMk [u]) [α6, r6, ae']]) β6 := by
      simpa [VExpr.apps, VExpr.inst_liftN] using IsDefEqB.appDF hLiftPrefix hqeEq
    have hToApp : IsDefEqB InBound budA envA U v Δ6
        (.app f6 ae') (VExpr.apps (.const vNameQuotLift [u, w]) [α6, r6, β6, f6, h6, qe]) β6 :=
      IsDefEqB.symm (IsDefEqB.trans hLiftCongr hLiftBeta)
    have hRelApp : gEffRel H budA envA U v βv (gApp H fv a) Δ6 (.app f6 ae') :=
      gEffRel_gPi_elim H budA envA U v hclA hvPos hwu hww hBu hBw hαv'
        (fun _ _ => hβv') hfv ha hf6 hae'
    exact (isTmSyn_of_gEffRel H hBw hβv' (gApp_mem_gPi H budA envA U v hclA hvPos
      hwu hww hBu hBw hαv' (fun _ _ => hβv') hfv ha)).2.2.2.2 Δ6 _ _ hRelApp ⟨β6, hβ6, hToApp⟩
  · rw [dite_eq_right hCtor]
    have hGisβ := isGType_of_mem_gSortCar H budA envA U v hBw hβv'
    obtain ⟨_, _, _, synβ, _, relβ, reflβ, _, hβeq, _, _, _, _, _, _, _, hreflβ⟩ :=
      mem_gSortCar_isGTypeAt H budA envA U v hβv'
    have hSynβ : gSyn H βv = synβ := by rw [hβeq, gSyn_gType]
    have hRelβ : gRelMap H βv = relβ := by rw [hβeq, gRelMap_gType]
    have hReflβ : gReflMap H βv = reflβ := by rw [hβeq, gReflMap_gType]
    let QN := gQuotLiftNeutSyn H budA envA U v u w αv rv βv fv
      (gEval H budA envA U v M [fv, βv, rv, αv] (vQuotLiftSanity.instL [u, w])) qv
    have hQN_tm : IsTmSyn InBound budA envA U v (decKSet H synβ) (decKSet H (encKSet H QN)) := by
      have hEqQ : decKSet H (encKSet H QN) = QN := by
        funext Δ' e'; exact propext (decKSet_encKSet H QN Δ' e')
      have hBase := gQuotLift_neut_isTmSyn H hclA hvPos hcQA hcQMkA hcQLA hwu hww
        hB1us hBws hokQA hokQMkA hokQLA hαv' hrv hβv' hfv hMemSan hqv hSanSyn
      rw [hSynβ] at hBase
      rwa [hEqQ]
    rw [gEffRel_of_isGType H budA envA U v hGisβ, gEffRefl_of_isGType H budA envA U v hGisβ,
      hRelβ, hReflβ]
    exact (hreflβ (encKSet H QN) (encKSet_mem_powerset H QN)).2 hQN_tm Δ6 _
      ((decKSet_encKSet H QN Δ6 _).mpr
        ⟨u, w, α6, r6, β6, f6, h6, qe, VLevel.equiv_refl _, hwu, VLevel.equiv_refl _, hww,
          hα6, hr6, hβ6, hf6, hh6, hRelq, hApp6⟩)

theorem gQuotLift_const_ok {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {budA bud0 bud1 : VBudget} {envA env0 env1 : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {M M' : VName → List VLevel → H.Val}
    (hAmb0 : AmbientExt bud0 env0 budA envA) (hAmb1 : AmbientExt bud1 env1 budA envA)
    (hvPos : ∀ i < U, 1 ≤ v i)
    (hM0 : GEnvModelOn H budA envA env0 U v M) (hM1 : GEnvModelOn H budA envA env1 U v M')
    (hCon0 : ∀ {c : VName} {ls1 ls2 : List VLevel},
      (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) → VLevel.ListEquiv ls1 ls2 → M c ls1 = M c ls2)
    (hEqM : M' vNameEq = M vNameEq)
    (hcEq0 : env0.constants vNameEq = some ⟨1, vEqType⟩)
    (hcEq1 : env1.constants vNameEq = some ⟨1, vEqType⟩)
    (hcQ1 : env1.constants vNameQuot = some ⟨1, vQuotType⟩)
    (hcEqA : envA.constants vNameEq = some ⟨1, vEqType⟩)
    (hcQA : envA.constants vNameQuot = some ⟨1, vQuotType⟩)
    (hcQMkA : envA.constants vNameQuotMk = some ⟨1, vQuotMkType⟩)
    (hcQLA : envA.constants vNameQuotLift = some ⟨2, vQuotLiftType⟩)
    (hdQLA : envA.defeqs vQuotLiftDefEq)
    {u w : VLevel} (hwu : u.WF U) (hww : w.WF U)
    (hB1us : InBound (max 1 (u.eval v) + 1)) (hBws : InBound (w.eval v + 1))
    (hokEq0 : bud0.okConst vNameEq [w.eval v])
    (hokEq1 : bud1.okConst vNameEq [w.eval v]) (hokQ1 : bud1.okConst vNameQuot [u.eval v])
    (hokEqA : budA.okConst vNameEq [w.eval v]) (hokQA : budA.okConst vNameQuot [u.eval v])
    (hokQMkA : budA.okConst vNameQuotMk [u.eval v])
    (hokQLA : budA.okConst vNameQuotLift [u.eval v, w.eval v])
    (hokDfA : budA.okDefEq vQuotLiftDefEq [u.eval v, w.eval v])
    (hMQ : M' vNameQuot [u] = gQuotVal H budA envA U v u)
    (hML : M' vNameQuotLift [u, w] = gQuotLiftVal H budA envA U v M u w) :
    (∃ u0, u0.WF U ∧ InBound (u0.eval v) ∧
      H.mem (gEval H budA envA U v M' [] (vQuotLiftType.instL [u, w]))
        (gSortCar H budA envA U v u0)) ∧
    GTypeSem H budA envA U v M' [] (vQuotLiftType.instL [u, w]) ∧
    H.mem (M' vNameQuotLift [u, w])
      (gEffCar H budA envA U v (gEval H budA envA U v M' [] (vQuotLiftType.instL [u, w]))) ∧
    (∀ Δ, gSpineSyn H budA envA U v M' [] (vQuotLiftType.instL [u, w]) Δ []) ∧
    (∀ Δ, gEffRel H budA envA U v (gEval H budA envA U v M' [] (vQuotLiftType.instL [u, w]))
      (M' vNameQuotLift [u, w]) Δ (.const vNameQuotLift [u, w])) := by
  have hBs : InBound (u.eval v + 1) := H.inBound_down (by omega) hB1us
  have hBu : InBound (u.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hBw : InBound (w.eval v) := H.inBound_down (Nat.le_succ _) hBws
  have hBmax : InBound ((VLevel.max (.succ .zero) u).eval v) := by
    change InBound (max 1 (u.eval v)); exact H.inBound_down (Nat.le_succ _) hB1us
  let lr := VLevel.imax u (.imax u (.succ .zero))
  have hBlr : InBound (lr.eval v) :=
    inBound_imax H hBu (inBound_imax H (w := .succ .zero) hBu H.inBound_one)
  have hBfw : InBound ((VLevel.imax u w).eval v) := inBound_imax H hBu hBw
  let l6 := VLevel.imax (.max (.succ .zero) u) w
  let l5 := VLevel.imax .zero l6
  let l4 := VLevel.imax (.imax u w) l5
  let l3 := VLevel.imax (.succ w) l4
  let l2 := VLevel.imax lr l3
  have hB6 : InBound (l6.eval v) := inBound_imax H hBmax hBw
  have hB5 : InBound (l5.eval v) := inBound_imax H (u := .zero) H.inBound_zero hB6
  have hB4 : InBound (l4.eval v) := inBound_imax H hBfw hB5
  have hB3 : InBound (l3.eval v) := inBound_imax H hBws hB4
  have hB2 : InBound (l2.eval v) := inBound_imax H hBlr hB3
  have hwfUW : ∀ l ∈ ([u, w] : List VLevel), l.WF U := by simp [hwu, hww]
  obtain ⟨ltop, _, hBltop, hTyS⟩ := vQuotLiftType_hasTypeSynB H hcEq1 hcQ1 hokEq1 hokQ1 hB1us hBws
  have hTyB := isDefEqB_instL (U' := U) (ls := [u, w]) hwfUW hTyS.to_hasTypeB
  have hclL : (vQuotLiftType.instL [u, w]).ClosedN 0 := by
    simp [vQuotLiftType, vQuotRelTy, vQuotLiftSanity, VExpr.apps, VExpr.instL, VExpr.ClosedN]
  obtain ⟨hSort, hGT, hSp⟩ := const_ty_ok_of_hasTypeB_on H hAmb1 hvPos hM1 hclL
    (VLevel.inst_wf _ hwfUW) (by rw [vLevel_eval_inst_d]; exact hBltop)
    (by simpa [HasTypeB, VExpr.instL] using hTyB)
  have hSanM' : ∀ fv βv rv αv,
      gEval H budA envA U v M' [fv, βv, rv, αv] (vQuotLiftSanity.instL [u, w]) =
        gEval H budA envA U v M [fv, βv, rv, αv] (vQuotLiftSanity.instL [u, w]) := by
    intro fv βv rv αv
    refine gEval_congr_M H budA envA U v (p := fun c => !(c == vNameEq)) (fun c ls hc => ?_)
      (vQuotLiftSanity.instL [u, w]) [fv, βv, rv, αv]
      (by simp [vQuotLiftSanity, VExpr.apps, VExpr.instL, VExpr.hasConst])
    have heq : c = vNameEq := by simpa using hc
    subst heq; exact congrFun hEqM ls
  have hEvL : gEval H budA envA U v M' [] (vQuotLiftType.instL [u, w]) =
      gPi H budA envA U v (gSort H budA envA U v u) fun αv =>
      gPi H budA envA U v (gQuotRelTy H budA envA U v αv) fun rv =>
      gPi H budA envA U v (gSort H budA envA U v w) fun βv =>
      gPi H budA envA U v (gPi H budA envA U v αv fun _ => βv) fun fv =>
      gPi H budA envA U v (gEval H budA envA U v M [fv, βv, rv, αv] (vQuotLiftSanity.instL [u, w]))
        fun _ => gPi H budA envA U v (gQuotType H budA envA U v u αv rv) fun _ => βv := by
    simp only [vQuotLiftType, vQuotRelTy, VExpr.instL, VLevel.inst, List.getD_cons_zero,
      List.getD_cons_succ, gEval, gQuotRelTy]
    refine gPi_congr H budA envA U v fun αv hαv => gPi_congr H budA envA U v fun rv hrv =>
      gPi_congr H budA envA U v fun βv _ => gPi_congr H budA envA U v fun fv _ => ?_
    have hSanEq := hSanM' fv βv rv αv
    rw [hSanEq]
    refine gPi_congr H budA envA U v fun hv _ => ?_
    have hQEq : gEval H budA envA U v M' [hv, fv, βv, rv, αv]
        ((VExpr.apps (.const vNameQuot [.param 0]) [.bvar 4, .bvar 3]).instL [u, w]) =
        gQuotType H budA envA U v u αv rv := by
      simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, List.map_cons,
        List.map_nil, VLevel.inst, List.getD_cons_zero, List.getD_cons_succ, gEval, hMQ]
      have hrv' : H.mem rv (gEffCar H budA envA U v (gQuotRelTy H budA envA U v αv)) := hrv
      unfold gQuotVal; rw [gApp_gLam H budA envA U v hαv, gApp_gLam H budA envA U v hrv']
    rw [hQEq]
  -- Establish `gSortCar` membership for every nested `gPi` level cleanly:
  have hMemS0 := (isGTypeAt_gSort H budA envA U v hAmb0.envA_closed hvPos hwu hBs).2
  have hMemS1 := (isGTypeAt_gSort H budA envA U v hAmb0.envA_closed hvPos hww hBws).2
  have hF6 : ∀ αv, H.mem αv (gSortCar H budA envA U v u) →
      ∀ rv, H.mem rv (gEffCar H budA envA U v (gQuotRelTy H budA envA U v αv)) →
      ∀ βv, H.mem βv (gSortCar H budA envA U v w) →
      H.mem (gPi H budA envA U v (gQuotType H budA envA U v u αv rv) fun _ => βv)
        (gSortCar H budA envA U v l6) := fun αv hαv rv hrv βv hβv =>
    (gPi_mem_gSortCar_imax H budA envA U v hAmb0.envA_closed hvPos (u := .max (.succ .zero) u)
      (w := w) ⟨trivial, hwu⟩ hww hBmax hBw
      (isGTypeAt_gQuotType H budA envA U v hAmb0.envA_closed hvPos hcQA hcQMkA hwu hBs
        hokQA hokQMkA hαv hrv).2 (fun _ _ => hβv)).2
  have hF5 : ∀ αv, H.mem αv (gSortCar H budA envA U v u) →
      ∀ rv, H.mem rv (gEffCar H budA envA U v (gQuotRelTy H budA envA U v αv)) →
      ∀ βv, H.mem βv (gSortCar H budA envA U v w) →
      ∀ fv, H.mem fv (gEffCar H budA envA U v (gPi H budA envA U v αv fun _ => βv)) →
      H.mem (gPi H budA envA U v
          (gEval H budA envA U v M [fv, βv, rv, αv] (vQuotLiftSanity.instL [u, w])) fun _ =>
          gPi H budA envA U v (gQuotType H budA envA U v u αv rv) fun _ => βv)
        (gSortCar H budA envA U v l5) := fun αv hαv rv hrv βv hβv fv hfv =>
    (gPi_mem_gSortCar_imax H budA envA U v hAmb0.envA_closed hvPos (u := .zero) (w := l6)
      trivial ⟨⟨trivial, hwu⟩, hww⟩ H.inBound_zero hB6
      (gQuotLiftSanity_sem_rel H hAmb0 hvPos hM0 hCon0 hcEq0 hwu hww hBs hBws hokEq0
        hαv hrv hβv hfv).1 (fun _ _ => hF6 αv hαv rv hrv βv hβv)).2
  have hF4 : ∀ αv, H.mem αv (gSortCar H budA envA U v u) →
      ∀ rv, H.mem rv (gEffCar H budA envA U v (gQuotRelTy H budA envA U v αv)) →
      ∀ βv, H.mem βv (gSortCar H budA envA U v w) →
      H.mem (gPi H budA envA U v (gPi H budA envA U v αv fun _ => βv) fun fv =>
          gPi H budA envA U v
            (gEval H budA envA U v M [fv, βv, rv, αv] (vQuotLiftSanity.instL [u, w])) fun _ =>
            gPi H budA envA U v (gQuotType H budA envA U v u αv rv) fun _ => βv)
        (gSortCar H budA envA U v l4) := fun αv hαv rv hrv βv hβv =>
    (gPi_mem_gSortCar_imax H budA envA U v hAmb0.envA_closed hvPos (u := .imax u w) (w := l5)
      ⟨hwu, hww⟩ ⟨trivial, ⟨trivial, hwu⟩, hww⟩ hBfw hB5
      (gPi_mem_gSortCar_imax H budA envA U v hAmb0.envA_closed hvPos hwu hww hBu hBw hαv
        fun _ _ => hβv).2 (hF5 αv hαv rv hrv βv hβv)).2
  have hF3 : ∀ αv, H.mem αv (gSortCar H budA envA U v u) →
      ∀ rv, H.mem rv (gEffCar H budA envA U v (gQuotRelTy H budA envA U v αv)) →
      H.mem (gPi H budA envA U v (gSort H budA envA U v w) fun βv =>
          gPi H budA envA U v (gPi H budA envA U v αv fun _ => βv) fun fv =>
          gPi H budA envA U v
            (gEval H budA envA U v M [fv, βv, rv, αv] (vQuotLiftSanity.instL [u, w])) fun _ =>
            gPi H budA envA U v (gQuotType H budA envA U v u αv rv) fun _ => βv)
        (gSortCar H budA envA U v l3) := fun αv hαv rv hrv =>
    (gPi_mem_gSortCar_imax H budA envA U v hAmb0.envA_closed hvPos (u := .succ w) (w := l4)
      hww ⟨⟨hwu, hww⟩, trivial, ⟨trivial, hwu⟩, hww⟩ hBws hB4 hMemS1
      fun βv hβv => hF4 αv hαv rv hrv βv (by rwa [gEffCar_gSort H budA envA U v hww hBw] at hβv)).2
  have hF2 : ∀ αv, H.mem αv (gSortCar H budA envA U v u) →
      H.mem (gPi H budA envA U v (gQuotRelTy H budA envA U v αv) fun rv =>
          gPi H budA envA U v (gSort H budA envA U v w) fun βv =>
          gPi H budA envA U v (gPi H budA envA U v αv fun _ => βv) fun fv =>
          gPi H budA envA U v
            (gEval H budA envA U v M [fv, βv, rv, αv] (vQuotLiftSanity.instL [u, w])) fun _ =>
            gPi H budA envA U v (gQuotType H budA envA U v u αv rv) fun _ => βv)
        (gSortCar H budA envA U v l2) := fun αv hαv =>
    (gPi_mem_gSortCar_imax H budA envA U v hAmb0.envA_closed hvPos (u := lr) (w := l3)
      ⟨hwu, hwu, trivial⟩ ⟨hww, ⟨hwu, hww⟩, trivial, ⟨trivial, hwu⟩, hww⟩ hBlr hB3
      (gQuotRelTy_mem_gSortCar H budA envA U v hAmb0.envA_closed hvPos hwu hBu hαv).2
      (hF3 αv hαv)).2
  -- Membership of each nested `gLam` level:
  have hLam6 : ∀ αv (hαv : H.mem αv (gSortCar H budA envA U v u))
      rv (hrv : H.mem rv (gEffCar H budA envA U v (gQuotRelTy H budA envA U v αv)))
      βv (hβv : H.mem βv (gSortCar H budA envA U v w))
      fv (hfv : H.mem fv (gEffCar H budA envA U v (gPi H budA envA U v αv fun _ => βv))),
      H.mem (gLam H budA envA U v (gQuotType H budA envA U v u αv rv) fun qv =>
          @dite _ (∃ a, H.mem a (gEffCar H budA envA U v αv) ∧ qv = gQuotMkTag H a)
            (Classical.propDecidable _) (fun h => gApp H fv (Classical.choose h))
            (fun _ => gEffRefl H budA envA U v βv
              (encKSet H (gQuotLiftNeutSyn H budA envA U v u w αv rv βv fv
                (gEval H budA envA U v M [fv, βv, rv, αv] (vQuotLiftSanity.instL [u, w])) qv))))
        (gEffCar H budA envA U v
          (gPi H budA envA U v (gQuotType H budA envA U v u αv rv) fun _ => βv)) := by
    intro αv hαv rv hrv βv hβv fv hfv
    refine gLam_mem_gPi H budA envA U v hAmb0.envA_closed hvPos (u := .max (.succ .zero) u) (w := w)
      ⟨trivial, hwu⟩ hww hBmax hBw
      (isGTypeAt_gQuotType H budA envA U v hAmb0.envA_closed hvPos hcQA hcQMkA hwu hBs
        hokQA hokQMkA hαv hrv).2 (fun _ _ => hβv) fun qv _ => ?_
    by_cases hq : ∃ a, H.mem a (gEffCar H budA envA U v αv) ∧ qv = gQuotMkTag H a
    · rw [dite_eq_left hq]
      exact gApp_mem_gPi H budA envA U v hAmb0.envA_closed hvPos hwu hww hBu hBw hαv
        (fun _ _ => hβv) hfv (Classical.choose_spec hq).1
    · rw [dite_eq_right hq]
      exact gEffRefl_mem H budA envA U v hAmb0.envA_closed hvPos (encKSet_mem_powerset H _)
  have hLam5 : ∀ αv (hαv : H.mem αv (gSortCar H budA envA U v u))
      rv (hrv : H.mem rv (gEffCar H budA envA U v (gQuotRelTy H budA envA U v αv)))
      βv (hβv : H.mem βv (gSortCar H budA envA U v w))
      fv (hfv : H.mem fv (gEffCar H budA envA U v (gPi H budA envA U v αv fun _ => βv))),
      H.mem (gLam H budA envA U v
          (gEval H budA envA U v M [fv, βv, rv, αv] (vQuotLiftSanity.instL [u, w])) fun _ => _)
        (gEffCar H budA envA U v (gPi H budA envA U v
          (gEval H budA envA U v M [fv, βv, rv, αv] (vQuotLiftSanity.instL [u, w])) fun _ =>
          gPi H budA envA U v (gQuotType H budA envA U v u αv rv) fun _ => βv)) :=
    fun αv hαv rv hrv βv hβv fv hfv =>
      gLam_mem_gPi H budA envA U v hAmb0.envA_closed hvPos (u := .zero) (w := l6)
        trivial ⟨⟨trivial, hwu⟩, hww⟩ H.inBound_zero hB6
        (gQuotLiftSanity_sem_rel H hAmb0 hvPos hM0 hCon0 hcEq0 hwu hww hBs hBws hokEq0
          hαv hrv hβv hfv).1 (fun _ _ => hF6 αv hαv rv hrv βv hβv)
        (fun _ _ => hLam6 αv hαv rv hrv βv hβv fv hfv)
  have hLam4 : ∀ αv (hαv : H.mem αv (gSortCar H budA envA U v u))
      rv (hrv : H.mem rv (gEffCar H budA envA U v (gQuotRelTy H budA envA U v αv)))
      βv (hβv : H.mem βv (gSortCar H budA envA U v w)),
      H.mem (gLam H budA envA U v (gPi H budA envA U v αv fun _ => βv) fun fv => _)
        (gEffCar H budA envA U v (gPi H budA envA U v (gPi H budA envA U v αv fun _ => βv) fun fv =>
          gPi H budA envA U v
            (gEval H budA envA U v M [fv, βv, rv, αv] (vQuotLiftSanity.instL [u, w])) fun _ =>
            gPi H budA envA U v (gQuotType H budA envA U v u αv rv) fun _ => βv)) :=
    fun αv hαv rv hrv βv hβv =>
      gLam_mem_gPi H budA envA U v hAmb0.envA_closed hvPos (u := .imax u w) (w := l5)
        ⟨hwu, hww⟩ ⟨trivial, ⟨trivial, hwu⟩, hww⟩ hBfw hB5
        (gPi_mem_gSortCar_imax H budA envA U v hAmb0.envA_closed hvPos hwu hww hBu hBw hαv
          fun _ _ => hβv).2 (hF5 αv hαv rv hrv βv hβv) (hLam5 αv hαv rv hrv βv hβv)
  have hLam3 : ∀ αv (hαv : H.mem αv (gSortCar H budA envA U v u))
      rv (hrv : H.mem rv (gEffCar H budA envA U v (gQuotRelTy H budA envA U v αv))),
      H.mem (gLam H budA envA U v (gSort H budA envA U v w) fun βv => _)
        (gEffCar H budA envA U v (gPi H budA envA U v (gSort H budA envA U v w) fun βv =>
          gPi H budA envA U v (gPi H budA envA U v αv fun _ => βv) fun fv =>
          gPi H budA envA U v
            (gEval H budA envA U v M [fv, βv, rv, αv] (vQuotLiftSanity.instL [u, w])) fun _ =>
            gPi H budA envA U v (gQuotType H budA envA U v u αv rv) fun _ => βv)) :=
    fun αv hαv rv hrv =>
      gLam_mem_gPi H budA envA U v hAmb0.envA_closed hvPos (u := .succ w) (w := l4)
        hww ⟨⟨hwu, hww⟩, trivial, ⟨trivial, hwu⟩, hww⟩ hBws hB4 hMemS1
        (fun βv hβv => hF4 αv hαv rv hrv βv (by rwa [gEffCar_gSort H budA envA U v hww hBw] at hβv))
        (fun βv hβv => hLam4 αv hαv rv hrv βv (by rwa [gEffCar_gSort H budA envA U v hww hBw] at
          hβv))
  have hLam2 : ∀ αv (hαv : H.mem αv (gSortCar H budA envA U v u)),
      H.mem (gLam H budA envA U v (gQuotRelTy H budA envA U v αv) fun rv => _)
        (gEffCar H budA envA U v (gPi H budA envA U v (gQuotRelTy H budA envA U v αv) fun rv =>
          gPi H budA envA U v (gSort H budA envA U v w) fun βv =>
          gPi H budA envA U v (gPi H budA envA U v αv fun _ => βv) fun fv =>
          gPi H budA envA U v
            (gEval H budA envA U v M [fv, βv, rv, αv] (vQuotLiftSanity.instL [u, w])) fun _ =>
            gPi H budA envA U v (gQuotType H budA envA U v u αv rv) fun _ => βv)) :=
    fun αv hαv =>
      gLam_mem_gPi H budA envA U v hAmb0.envA_closed hvPos (u := lr) (w := l3)
        ⟨hwu, hwu, trivial⟩ ⟨hww, ⟨hwu, hww⟩, trivial, ⟨trivial, hwu⟩, hww⟩ hBlr hB3
        (gQuotRelTy_mem_gSortCar H budA envA U v hAmb0.envA_closed hvPos hwu hBu hαv).2
        (hF3 αv hαv) (hLam3 αv hαv)
  have hValMem : H.mem (gQuotLiftVal H budA envA U v M u w)
      (gEffCar H budA envA U v (gEval H budA envA U v M' [] (vQuotLiftType.instL [u, w]))) := by
    rw [hEvL]; unfold gQuotLiftVal
    exact gLam_mem_gPi H budA envA U v hAmb0.envA_closed hvPos (u := .succ u) (w := l2)
      hwu ⟨⟨hwu, hwu, trivial⟩, hww, ⟨hwu, hww⟩, trivial, ⟨trivial, hwu⟩, hww⟩ hBs hB2 hMemS0
      (fun αv hαv => hF2 αv (by rwa [gEffCar_gSort H budA envA U v hwu hBu] at hαv))
      (fun αv hαv => hLam2 αv (by rwa [gEffCar_gSort H budA envA U v hwu hBu] at hαv))
  refine ⟨hSort, hGT, hML ▸ hValMem, hSp, fun Δ => ?_⟩
  rw [hML, hEvL]
  have hTy0 : ∃ E, decKSet H (gPiSyn H budA envA U v (gSort H budA envA U v u) fun αv =>
      gPi H budA envA U v (gQuotRelTy H budA envA U v αv) fun rv =>
      gPi H budA envA U v (gSort H budA envA U v w) fun βv =>
      gPi H budA envA U v (gPi H budA envA U v αv fun _ => βv) fun fv =>
      gPi H budA envA U v (gEval H budA envA U v M [fv, βv, rv, αv] (vQuotLiftSanity.instL [u, w]))
        fun _ => gPi H budA envA U v (gQuotType H budA envA U v u αv rv) fun _ => βv) Δ E ∧
      HasTypeB InBound budA envA U v Δ (.const vNameQuotLift [u, w]) E := by
    have hSp1 := (hSp Δ).1 (by
      obtain ⟨u0, _, hBu0, hm0⟩ := hSort; exact isGType_of_mem_gSortCar H budA envA U v hBu0 hm0)
    change decKSet H (gSyn H (gEval H budA envA U v M' [] (vQuotLiftType.instL [u, w]))) Δ
      (vExprInstSub [] 0 (vQuotLiftType.instL [u, w])) at hSp1
    rw [hEvL, instSub_closed hclL, gSyn_gPi] at hSp1
    exact ⟨vQuotLiftType.instL [u, w], hSp1,
      .constDF hcQLA rfl rfl hwfUW hwfUW (VLevel.listEquiv_refl _) hokQLA⟩
  -- 6-step `gEffRel_gPi_intro` using `gPi_app_hasType_of_syn` at every step (ZERO manual liftN)!
  refine gEffRel_gPi_intro H budA envA U v hAmb0.envA_closed hvPos (u := .succ u) (w := l2)
    hwu ⟨⟨hwu, hwu, trivial⟩, hww, ⟨hwu, hww⟩, trivial, ⟨trivial, hwu⟩, hww⟩ hBs hB2 hMemS0
    (fun αv hαv => hF2 αv (by rwa [gEffCar_gSort H budA envA U v hwu hBu] at hαv))
    (by rwa [← hEvL]) hTy0 ?_
  intro p1 Δ1 αv αe hcc1 hαv hRelα
  have hTy1 := gPi_app_hasType_of_syn H hAmb0.envA_closed hvPos (u := .succ u) (w := l2)
    hwu ⟨⟨hwu, hwu, trivial⟩, hww, ⟨hwu, hww⟩, trivial, ⟨trivial, hwu⟩, hww⟩ hBs hB2 hMemS0
    (fun αv hαv => hF2 αv (by rwa [gEffCar_gSort H budA envA U v hwu hBu] at hαv)) hTy0 hcc1 hαv
      hRelα
  rw [gSyn_gPi] at hTy1
  have hαv' : H.mem αv (gSortCar H budA envA U v u) := by
    rwa [gEffCar_gSort H budA envA U v hwu hBu] at hαv
  rw [gEffRel_gSort H budA envA U v hwu hBu hαv'] at hRelα
  rw [show gApp H (gQuotLiftVal H budA envA U v M u w) αv = _ from by
    unfold gQuotLiftVal; exact gApp_gLam H budA envA U v hαv]
  have hMemR := (gQuotRelTy_mem_gSortCar H budA envA U v hAmb0.envA_closed hvPos hwu hBu hαv').2
  refine gEffRel_gPi_intro H budA envA U v hAmb0.envA_closed hvPos (u := lr) (w := l3)
    ⟨hwu, hwu, trivial⟩ ⟨hww, ⟨hwu, hww⟩, trivial, ⟨trivial, hwu⟩, hww⟩ hBlr hB3 hMemR
    (hF3 αv hαv') (hLam2 αv hαv') hTy1 ?_
  intro p2 Δ2 rv re hcc2 hrv hRelr
  have hTy2 := gPi_app_hasType_of_syn H hAmb0.envA_closed hvPos (u := lr) (w := l3)
    ⟨hwu, hwu, trivial⟩ ⟨hww, ⟨hwu, hww⟩, trivial, ⟨trivial, hwu⟩, hww⟩ hBlr hB3 hMemR
    (hF3 αv hαv') hTy1 hcc2 hrv hRelr
  rw [gSyn_gPi] at hTy2; rw [gApp_gLam H budA envA U v hrv]
  refine gEffRel_gPi_intro H budA envA U v hAmb0.envA_closed hvPos (u := .succ w) (w := l4)
    hww ⟨⟨hwu, hww⟩, trivial, ⟨trivial, hwu⟩, hww⟩ hBws hB4 hMemS1
    (fun βv hβv => hF4 αv hαv' rv hrv βv (by rwa [gEffCar_gSort H budA envA U v hww hBw] at hβv))
    (hLam3 αv hαv' rv hrv) hTy2 ?_
  intro p3 Δ3 βv βe hcc3 hβv hRelβ
  have hTy3 := gPi_app_hasType_of_syn H hAmb0.envA_closed hvPos (u := .succ w) (w := l4)
    hww ⟨⟨hwu, hww⟩, trivial, ⟨trivial, hwu⟩, hww⟩ hBws hB4 hMemS1
    (fun βv hβv => hF4 αv hαv' rv hrv βv (by rwa [gEffCar_gSort H budA envA U v hww hBw] at hβv))
    hTy2 hcc3 hβv hRelβ
  rw [gSyn_gPi] at hTy3
  have hβv' : H.mem βv (gSortCar H budA envA U v w) := by
    rwa [gEffCar_gSort H budA envA U v hww hBw] at hβv
  rw [gEffRel_gSort H budA envA U v hww hBw hβv'] at hRelβ
  rw [gApp_gLam H budA envA U v hβv]
  have hMemF := (gPi_mem_gSortCar_imax H budA envA U v hAmb0.envA_closed hvPos hwu hww hBu hBw
    hαv' fun _ _ => hβv').2
  refine gEffRel_gPi_intro H budA envA U v hAmb0.envA_closed hvPos (u := .imax u w) (w := l5)
    ⟨hwu, hww⟩ ⟨trivial, ⟨trivial, hwu⟩, hww⟩ hBfw hB5 hMemF (hF5 αv hαv' rv hrv βv hβv')
    (hLam4 αv hαv' rv hrv βv hβv') hTy3 ?_
  intro p4 Δ4 fv fe hcc4 hfv hRelf
  have hTy4 := gPi_app_hasType_of_syn H hAmb0.envA_closed hvPos (u := .imax u w) (w := l5)
    ⟨hwu, hww⟩ ⟨trivial, ⟨trivial, hwu⟩, hww⟩ hBfw hB5 hMemF (hF5 αv hαv' rv hrv βv hβv')
    hTy3 hcc4 hfv hRelf
  rw [gSyn_gPi] at hTy4; rw [gApp_gLam H budA envA U v hfv]
  obtain ⟨hMemSan, hSanSyn⟩ := gQuotLiftSanity_sem_rel H hAmb0 hvPos hM0 hCon0 hcEq0 hwu hww
    hBs hBws hokEq0 hαv' hrv hβv' hfv
  refine gEffRel_gPi_intro H budA envA U v hAmb0.envA_closed hvPos (u := .zero) (w := l6)
    trivial ⟨⟨trivial, hwu⟩, hww⟩ H.inBound_zero hB6 hMemSan (fun _ _ => hF6 αv hαv' rv hrv βv hβv')
    (hLam5 αv hαv' rv hrv βv hβv' fv hfv) hTy4 ?_
  intro p5 Δ5 hv he hcc5 hhv hRelh
  have hTy5 := gPi_app_hasType_of_syn H hAmb0.envA_closed hvPos (u := .zero) (w := l6)
    trivial ⟨⟨trivial, hwu⟩, hww⟩ H.inBound_zero hB6 hMemSan (fun _ _ => hF6 αv hαv' rv hrv βv hβv')
    hTy4 hcc5 hhv hRelh
  rw [gSyn_gPi] at hTy5; rw [gApp_gLam H budA envA U v hhv]
  have hMemQ := (isGTypeAt_gQuotType H budA envA U v hAmb0.envA_closed hvPos hcQA hcQMkA hwu hBs
    hokQA hokQMkA hαv' hrv).2
  refine gEffRel_gPi_intro H budA envA U v hAmb0.envA_closed hvPos (u := .max (.succ .zero) u)
    (w := w) ⟨trivial, hwu⟩ hww hBmax hBw hMemQ (fun _ _ => hβv')
    (hLam6 αv hαv' rv hrv βv hβv' fv hfv) hTy5 ?_
  intro p6 Δ6 qv qe hcc6 hqv hRelq
  have hTy6 := gPi_app_hasType_of_syn H hAmb0.envA_closed hvPos (u := .max (.succ .zero) u) (w := w)
    ⟨trivial, hwu⟩ hww hBmax hBw hMemQ (fun _ _ => hβv') hTy5 hcc6 hqv hRelq
  rw [gApp_gLam H budA envA U v hqv]
  -- Lift all 5 earlier syntactic arguments into `Δ6` cleanly!
  let α6 := (((((αe.liftN p2.length 0).liftN p3.length 0).liftN p4.length 0).liftN p5.length
    0).liftN
    p6.length 0)
  let r6 := ((((re.liftN p3.length 0).liftN p4.length 0).liftN p5.length 0).liftN p6.length 0)
  let β6 := (((βe.liftN p4.length 0).liftN p5.length 0).liftN p6.length 0)
  let f6 := ((fe.liftN p5.length 0).liftN p6.length 0)
  let h6 := he.liftN p6.length 0
  have hα6 : decKSet H (gSyn H αv) Δ6 α6 :=
    gSyn_weaken_ctxConv H hαv' hcc6 (gSyn_weaken_ctxConv H hαv' hcc5
      (gSyn_weaken_ctxConv H hαv' hcc4 (gSyn_weaken_ctxConv H hαv' hcc3
        (gSyn_weaken_ctxConv H hαv' hcc2 hRelα))))
  have hr6 : gEffRel H budA envA U v (gQuotRelTy H budA envA U v αv) rv Δ6 r6 :=
    gEffRel_weaken_ctxConv H hBlr hMemR hrv hcc6 (gEffRel_weaken_ctxConv H hBlr hMemR hrv hcc5
      (gEffRel_weaken_ctxConv H hBlr hMemR hrv hcc4 (gEffRel_weaken_ctxConv H hBlr hMemR hrv hcc3
        hRelr)))
  have hβ6 : decKSet H (gSyn H βv) Δ6 β6 :=
    gSyn_weaken_ctxConv H hβv' hcc6 (gSyn_weaken_ctxConv H hβv' hcc5
      (gSyn_weaken_ctxConv H hβv' hcc4 hRelβ))
  have hf6 : gEffRel H budA envA U v (gPi H budA envA U v αv fun _ => βv) fv Δ6 f6 :=
    gEffRel_weaken_ctxConv H hBfw hMemF hfv hcc6 (gEffRel_weaken_ctxConv H hBfw hMemF hfv hcc5
      hRelf)
  have hhvEmp : hv = H.empty := H.mem_singleton.mp ((mem_empty_gEffCar_prop H hMemSan).1 ▸ hhv)
  have hh6 : gEffRel H budA envA U v
      (gEval H budA envA U v M [fv, βv, rv, αv] (vQuotLiftSanity.instL [u, w])) H.empty Δ6 h6 :=
    gEffRel_weaken_ctxConv H (l := .zero) H.inBound_zero hMemSan (mem_empty_gEffCar_prop H
      hMemSan).2
      hcc6 (hhvEmp ▸ hRelh)
  have hExprEq : VExpr.app ((((((((VExpr.const vNameQuotLift [u, w]).liftN p1.length 0).app
    αe).liftN
      p2.length 0).app re).liftN p3.length 0).app βe).liftN p4.length 0 |>.app fe |>.liftN
        p5.length 0
      |>.app he |>.liftN p6.length 0) qe =
      VExpr.apps (.const vNameQuotLift [u, w]) [α6, r6, β6, f6, h6, qe] := by
    simp [α6, r6, β6, f6, h6, VExpr.apps, VExpr.liftN]
  obtain ⟨B6, hB6Syn, hApp6B⟩ := hTy6
  have hApp6 : HasTypeB InBound budA envA U v Δ6
      (VExpr.apps (.const vNameQuotLift [u, w]) [α6, r6, β6, f6, h6, qe]) β6 := by
    obtain ⟨_, _, _, synβ, _, _, _, _, hβeq, _, _, hTyβ, _⟩ :=
      mem_gSortCar_isGTypeAt H budA envA U v hβv'
    rw [hExprEq] at hApp6B
    rw [hβeq, gSyn_gType] at hB6Syn hβ6
    exact (hTyβ.2.2.2.1 Δ6 B6 β6 hB6Syn hβ6).transfer_isDefEqB hBw hApp6B
  rw [hExprEq]
  exact gQuotLift_const_ok_body H hAmb0.envA_closed hvPos hcEqA hcQA hcQMkA hcQLA hdQLA
    hwu hww hB1us hBws hokEqA hokQA hokQMkA hokQLA hokDfA
    hαv' hrv hβv' hfv hMemSan hSanSyn hqv hα6 hr6 hβ6 hf6 hh6 hRelq hApp6

/-! ## 3. General `Quot` Extension Combinator (`gEnvIndState_addQuot`) -/

theorem gTagSpec_addQuot {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {budA : VBudget} {envA env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {M' : VName → List VLevel → H.Val}
    (hTag0' : GTagSpec H budA envA env U v M')
    (hMQ : ∀ ls, M' vNameQuot ls =
      match ls with | [u] => gQuotVal H budA envA U v u | _ => H.empty) :
    GTagSpec H budA envA env.addQuot U v M' := by
  refine ⟨hTag0'.const_congr_all, ?_, ?_, ?_⟩
  · -- `GTagSpec.ind_head_ne`:
    intro decl d hd ls argVals w hc hww hBw hmem
    simp only [Spec.VEnv.addQuot, Spec.VEnv.addDefEqList, Spec.VEnv.addConstRaw] at hc
    split at hc
    · injection hc with hci; exact False.elim (addQuot_not_indTy_aux.2.2 (VConstant.mk.inj hci).2)
    · split at hc
      · injection hc with hci; exact False.elim (addQuot_not_indTy_aux.2.1 (VConstant.mk.inj hci).2)
      · split at hc
        · injection hc with hci; exact False.elim (addQuot_not_indTy_aux.1 (VConstant.mk.inj hci).2)
        · split at hc
          · rename_i hNm; rw [hNm, hMQ] at hmem ⊢
            rcases ls with _ | ⟨u, _ | _⟩
            · rw [gApps_empty] at hmem; exact False.elim (not_mem_empty_gSortCar H _ _ _ _ _ hmem)
            · rcases argVals with _ | ⟨αv, _ | ⟨rv, _ | ⟨z, rest⟩⟩⟩
              · exact False.elim (gLam_not_mem_gSortCar H _ _ _ _ _ _ _ hmem)
              · by_cases hα : H.mem αv (gEffCar H budA envA U v (gSort H budA envA U v u))
                · simp only [gApps_cons, gApps_nil] at hmem
                  rw [show gApp H (gQuotVal H budA envA U v u) αv = _ from by
                    unfold gQuotVal; exact gApp_gLam H budA envA U v hα] at hmem
                  exact False.elim (gLam_not_mem_gSortCar H _ _ _ _ _ _ _ hmem)
                · simp only [gApps_cons, gApps_nil] at hmem
                  rw [show gApp H (gQuotVal H budA envA U v u) αv = H.empty from by
                    unfold gQuotVal; exact gApp_gLam_not_mem H budA envA U v hα] at hmem
                  exact False.elim (not_mem_empty_gSortCar H _ _ _ _ _ hmem)
              · by_cases hα : H.mem αv (gEffCar H budA envA U v (gSort H budA envA U v u))
                · by_cases hr : H.mem rv (gEffCar H budA envA U v (gQuotRelTy H budA envA U v αv))
                  · have hEq : gApps H (gQuotVal H budA envA U v u) [αv, rv] =
                        gQuotType H budA envA U v u αv rv := by
                      simp only [gApps_cons, gApps_nil]; unfold gQuotVal
                      rw [gApp_gLam H budA envA U v hα, gApp_gLam H budA envA U v hr]
                    rw [hEq, gTag_gQuotType, gIndTag_fst]
                    exact ⟨fun h => absurd (H.natVal_inj h) (by decide),
                           fun h => absurd (H.natVal_inj h) (by decide)⟩
                  · simp only [gApps_cons, gApps_nil] at hmem; unfold gQuotVal at hmem
                    rw [gApp_gLam H budA envA U v hα, gApp_gLam_not_mem H budA envA U v hr] at hmem
                    exact False.elim (not_mem_empty_gSortCar H _ _ _ _ _ hmem)
                · simp only [gApps_cons, gApps_nil] at hmem; unfold gQuotVal at hmem
                  rw [gApp_gLam_not_mem H budA envA U v hα, gApp_empty] at hmem
                  exact False.elim (not_mem_empty_gSortCar H _ _ _ _ _ hmem)
              · exfalso; simp only [gApps_cons] at hmem; unfold gQuotVal at hmem
                by_cases hα : H.mem αv (gEffCar H budA envA U v (gSort H budA envA U v u))
                · rw [gApp_gLam H budA envA U v hα] at hmem
                  by_cases hr : H.mem rv (gEffCar H budA envA U v (gQuotRelTy H budA envA U v αv))
                  · rw [gApp_gLam H budA envA U v hr, gQuotType, gTaggedDataType, gApp_gType,
                      gApps_empty] at hmem
                    exact not_mem_empty_gSortCar H _ _ _ _ _ hmem
                  · rw [gApp_gLam_not_mem H budA envA U v hr, gApp_empty, gApps_empty] at hmem
                    exact not_mem_empty_gSortCar H _ _ _ _ _ hmem
                · rw [gApp_gLam_not_mem H budA envA U v hα, gApp_empty, gApp_empty, gApps_empty]
                    at hmem
                  exact not_mem_empty_gSortCar H _ _ _ _ _ hmem
            · rw [gApps_empty] at hmem; exact False.elim (not_mem_empty_gSortCar H _ _ _ _ _ hmem)
          · exact hTag0'.ind_head_ne hc hww hBw hmem
  · -- `GTagSpec.quot_tag` (`hQuotInj`!):
    intro u αv rv _ hwu hBu hα hr
    rw [hMQ [u]]; unfold gQuotVal
    have hr' : H.mem rv (gEffCar H budA envA U v (gQuotRelTy H budA envA U v αv)) := hr
    rw [gApp_gLam H budA envA U v (by rwa [gEffCar_gSort H budA envA U v hwu hBu]),
      gApp_gLam H budA envA U v hr']
    exact gTag_gQuotType H budA envA U v u αv rv
  · -- `GTagSpec.ind_inj_sem`:
    intro decl d hd us1 us2 args1 args2 w1 w2 hc hw1 hw2 hww1 hBw1 hww2 hBw2 hm1 hm2 ha1 ha2 hEv
    simp only [Spec.VEnv.addQuot, Spec.VEnv.addDefEqList, Spec.VEnv.addConstRaw] at hc
    split at hc
    · injection hc with hci; exact False.elim (addQuot_not_indTy_aux.2.2 (VConstant.mk.inj hci).2)
    · split at hc
      · injection hc with hci; exact False.elim (addQuot_not_indTy_aux.2.1 (VConstant.mk.inj hci).2)
      · split at hc
        · injection hc with hci; exact False.elim (addQuot_not_indTy_aux.1 (VConstant.mk.inj hci).2)
        · split at hc
          · rename_i hNm; injection hc with hci
            have hTeleEq : decl.params ++ (decl.types[d]'hd).indices =
                [.sort (.param 0), vQuotRelTy] := by
              have hT := (VConstant.mk.inj hci).2
              dsimp only [VInductDecl.indTypeExpr] at hT
              cases hL : decl.params ++ (decl.types[d]'hd).indices with
              | nil => rw [hL] at hT; simp [VExpr.foralls, vQuotType] at hT
              | cons a r1 =>
                cases r1 with
                | nil => rw [hL] at hT; simp [VExpr.foralls, vQuotType] at hT
                | cons b r2 =>
                  cases r2 with
                  | nil =>
                    rw [hL] at hT; simp only [VExpr.foralls, vQuotType] at hT
                    injection hT with ha hT2; injection hT2 with hb _; subst ha; subst hb; rfl
                  | cons _ _ =>
                    rw [hL] at hT; simp [VExpr.foralls, vQuotType] at hT
            have hLen2 : decl.numParams + (decl.types[d]'hd).indices.length = 2 := by
              have := congrArg List.length hTeleEq; simpa [VInductDecl.numParams] using this
            rw [hLen2] at ha1 ha2
            rcases args1 with _ | ⟨α1, _ | ⟨r1, _ | _⟩⟩ <;> simp at ha1
            rcases args2 with _ | ⟨α2, _ | ⟨r2, _ | _⟩⟩ <;> simp at ha2
            rw [hNm] at hm1 hm2 hEv; simp only [hMQ] at hm1 hm2 hEv
            rcases us1 with _ | ⟨u1, _ | _⟩
            · rw [gApps_empty] at hm1; exact False.elim (not_mem_empty_gSortCar H _ _ _ _ _ hm1)
            · rcases us2 with _ | ⟨u2, _ | _⟩
              · rw [gApps_empty] at hm2; exact False.elim (not_mem_empty_gSortCar H _ _ _ _ _ hm2)
              · have hUnpack : ∀ (u : VLevel) (αv rv : H.Val) (w : VLevel),
                    H.mem (gApps H (gQuotVal H budA envA U v u) [αv, rv])
                      (gSortCar H budA envA U v w) →
                    H.mem αv (gEffCar H budA envA U v (gSort H budA envA U v u)) ∧
                    H.mem rv (gEffCar H budA envA U v (gQuotRelTy H budA envA U v αv)) ∧
                    gApps H (gQuotVal H budA envA U v u) [αv, rv] =
                      gQuotType H budA envA U v u αv rv := by
                  intro u αv rv w hm
                  by_cases hα : H.mem αv (gEffCar H budA envA U v (gSort H budA envA U v u))
                  · by_cases hr : H.mem rv (gEffCar H budA envA U v (gQuotRelTy H budA envA U v αv))
                    · exact ⟨hα, hr, (by
                        simp only [gApps_cons, gApps_nil]; unfold gQuotVal
                        rw [gApp_gLam H budA envA U v hα, gApp_gLam H budA envA U v hr])⟩
                    · exfalso; simp only [gApps_cons, gApps_nil] at hm; unfold gQuotVal at hm
                      rw [gApp_gLam H budA envA U v hα, gApp_gLam_not_mem H budA envA U v hr] at hm
                      exact not_mem_empty_gSortCar H _ _ _ _ _ hm
                  · exfalso; simp only [gApps_cons, gApps_nil] at hm; unfold gQuotVal at hm
                    rw [gApp_gLam_not_mem H budA envA U v hα, gApp_empty] at hm
                    exact not_mem_empty_gSortCar H _ _ _ _ _ hm
                obtain ⟨hα1, hr1, hEq1⟩ := hUnpack u1 α1 r1 w1 hm1
                obtain ⟨hα2, hr2, hEq2⟩ := hUnpack u2 α2 r2 w2 hm2
                rw [hEq1, hEq2] at hEv
                have hTagEq := (gTag_gQuotType H budA envA U v u1 α1 r1).symm.trans
                  ((congrArg (gTag H) hEv).trans (gTag_gQuotType H budA envA U v u2 α2 r2))
                obtain ⟨_, hUsEq, hSlots⟩ := gIndTag_inj H hTagEq
                have hu1 : u1.WF U := hw1 u1 (by simp)
                have hu2 : u2.WF U := hw2 u2 (by simp)
                have hBu1 : InBound (u1.eval v) := by
                  have hGtQ := mem_gSortCar_isGTypeAt H budA envA U v (hEq1 ▸ hm1)
                  obtain ⟨_, _, _, _, _, _, _, _, hQeq, _⟩ := hGtQ
                  have hLvl := congrArg (gLvl H) hQeq
                  rw [gQuotType, gTaggedDataType, gLvl_gType, gLvl_gType] at hLvl
                  have hM : decLvlSet H (encLvlSet H fun l' => w1.Equiv l') w1 :=
                    (decLvlSet_encLvlSet H _ _).mpr (VLevel.equiv_refl _)
                  rw [← hLvl, decLvlSet_encLvlSet] at hM
                  have hle : u1.eval v ≤ w1.eval v := by
                    have := hM v; change max 1 (u1.eval v) = w1.eval v at this; omega
                  exact H.inBound_down hle hBw1
                have hBu2 : InBound (u2.eval v) := by
                  cases hUsEq with | cons hu12 _ => rw [← hu12 v]; exact hBu1
                have hα1' : H.mem α1 (gSortCar H budA envA U v u1) := by
                  rwa [gEffCar_gSort H budA envA U v hu1 hBu1] at hα1
                have hα2' : H.mem α2 (gSortCar H budA envA U v u2) := by
                  rwa [gEffCar_gSort H budA envA U v hu2 hBu2] at hα2
                refine ⟨hUsEq, fun k hk1 hk2 => ?_⟩
                dsimp only
                have hGet : ∀ (k : Nat) (hk : k < (decl.params ++
                  (decl.types[d]'hd).indices).length),
                    (decl.params ++ (decl.types[d]'hd).indices)[k]'hk =
                      ([.sort (.param 0), vQuotRelTy] : List VExpr)[k]'(hTeleEq ▸ hk) := by
                  intro k hk; simp [hTeleEq]
                rw [hGet k _]
                match k with
                | 0 =>
                  simp only [List.getElem_cons_zero, VExpr.instL, VLevel.inst, List.getD_cons_zero,
                    gEval]
                  funext Δ' e'; apply propext
                  rw [gEffRel_gSort H budA envA U v hu1 hBu1 hα1',
                    gEffRel_gSort H budA envA U v hu2 hBu2 hα2']
                  exact Iff.of_eq (congrFun (congrFun (hSlots 0 (by simp) (by simp)) Δ') e')
                | 1 =>
                  simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
                    List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
                    vQuotRelTy, VExpr.instL, gEval]
                  exact hSlots 1 (by simp) (by simp)
                | k + 2 => omega
              · rw [gApps_empty] at hm2; exact False.elim (not_mem_empty_gSortCar H _ _ _ _ _ hm2)
            · rw [gApps_empty] at hm1; exact False.elim (not_mem_empty_gSortCar H _ _ _ _ _ hm1)
          · exact hTag0'.ind_inj_sem hc hw1 hw2 hww1 hBw1 hww2 hBw2 hm1 hm2 ha1 ha2 hEv

/-- **General `Quot` Extension Combinator (`gEnvIndState_addQuot`)**:
extends ANY `GEnvIndState H bud env` satisfying `QuotPrecond env` and `QuotBudOk InBound bud bud'
env` to `GEnvIndState H bud' env.addQuot` (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`,
`vQuotLiftDefEq`, `vQuotIndDefEq`, plus `GTagSpec.quot_tag` discharging `hQuotInj`!). -/
theorem gEnvIndState_addQuot {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud bud' : VBudget} {env : Spec.VEnv} (S : GEnvIndState H bud env)
    (hp : QuotPrecond env) (hBud : QuotBudOk InBound bud bud' env) :
    GEnvIndState H bud' env.addQuot := by
  have hle : env.LE env.addQuot := Spec.VEnv.le_addQuot hp
  have hCl' : env.addQuot.Closed := Spec.VEnv.closed_addQuot S.closed
  have hUses' : EnvUsesOnlyDeclared env.addQuot := envUsesOnlyDeclared_addQuot hp S.uses_only
  have hSyn' := defEqsSynInvB_addQuot H S.closed hp hBud S.syn_inv
  have hLam' := defEqsLamInvCastB_addQuot H S.closed hp hBud S.syn_inv S.lam_inv_cast
  have hQI : QuotInitialized env.addQuot := Spec.VEnv.quotInitialized_addQuot env
  refine ⟨hCl', hUses', hSyn', hLam', ?_⟩
  intro budA envA hAmbQA U v hvPos
  have hAmb0A : AmbientExt bud env budA envA := hAmbQA.trans hle hBud.old_const hBud.old_defeq
  obtain ⟨M, hM, hTag⟩ := S.ambient_model budA envA hAmb0A U v hvPos
  let M' : VName → List VLevel → H.Val := fun c ls =>
    if c = vNameQuot then
      match ls with | [u] => gQuotVal H budA envA U v u | _ => H.empty
    else if c = vNameQuotMk then
      match ls with | [u] => gQuotMkVal H budA envA U v u | _ => H.empty
    else if c = vNameQuotLift then
      match ls with | [u, w] => gQuotLiftVal H budA envA U v M u w | _ => H.empty
    else if c = vNameQuotInd then H.empty
    else M c ls
  obtain ⟨hneQM, hneQL, hneQI, hneML, hneMI, hneLI⟩ := quotNames_ne
  have hAgree : ∀ c ci, env.constants c = some ci → ∀ ls, M' c ls = M c ls := by
    intro c ci hc ls
    have h1 : c ≠ vNameQuot := fun h => by subst h; rw [hp.2.2.1] at hc; cases hc
    have h2 : c ≠ vNameQuotMk := fun h => by subst h; rw [hp.2.2.2.1] at hc; cases hc
    have h3 : c ≠ vNameQuotLift := fun h => by subst h; rw [hp.2.2.2.2.1] at hc; cases hc
    have h4 : c ≠ vNameQuotInd := fun h => by subst h; rw [hp.2.2.2.2.2] at hc; cases hc
    simp [M', h1, h2, h3, h4]
  have hConM' : ∀ {c : VName} {ls1 ls2 : List VLevel},
      (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) → VLevel.ListEquiv ls1 ls2 →
      M' c ls1 = M' c ls2 := by
    intro c ls1 ls2 hw1 hw2 heq
    by_cases h1 : c = vNameQuot
    · subst h1; simp only [M', ↓reduceIte]
      cases heq with
      | nil => rfl
      | cons hu0 ht =>
        cases ht with
        | nil => exact gQuotVal_congr_lvl H budA envA U v (hw1 _ (by simp)) (hw2 _ (by simp)) hu0
        | cons _ _ => rfl
    · by_cases h2 : c = vNameQuotMk
      · subst h2; simp only [M', hneQM.symm, ↓reduceIte]
        cases heq with
        | nil => rfl
        | cons hu0 ht =>
          cases ht with
          | nil =>
            exact gQuotMkVal_congr_lvl H budA envA U v (hw1 _ (by simp)) (hw2 _ (by simp)) hu0
          | cons _ _ => rfl
      · by_cases h3 : c = vNameQuotLift
        · subst h3; simp only [M', hneQL.symm, hneML.symm, ↓reduceIte]
          cases heq with
          | nil => rfl
          | cons hu0 ht =>
            cases ht with
            | nil => rfl
            | cons hw0 ht2 =>
              cases ht2 with
              | nil =>
                exact gQuotLiftVal_congr_lvl H budA envA U v hTag.const_congr_all
                  (hw1 _ (by simp)) (hw2 _ (by simp)) (hw1 _ (by simp)) (hw2 _ (by simp)) hu0 hw0
              | cons _ _ => rfl
        · by_cases h4 : c = vNameQuotInd
          · subst h4; simp [M', hneQI.symm, hneMI.symm, hneLI.symm]
          · simp only [M', h1, h2, h3, h4, ↓reduceIte]; exact hTag.const_congr_all hw1 hw2 heq
  have hM0' := hM.update_fresh S.uses_only hAgree
  have hTag0' := hTag.update_fresh H S.uses_only hAgree hConM'
  have hcEqA : envA.constants vNameEq = some ⟨1, vEqType⟩ := hAmb0A.env_le.1 _ _ hp.1
  have hcQA : envA.constants vNameQuot = some ⟨1, vQuotType⟩ := hAmbQA.env_le.1 _ _ hQI.1
  have hcQMkA : envA.constants vNameQuotMk = some ⟨1, vQuotMkType⟩ := hAmbQA.env_le.1 _ _ hQI.2.1
  have hcQLA : envA.constants vNameQuotLift = some ⟨2, vQuotLiftType⟩ :=
    hAmbQA.env_le.1 _ _ hQI.2.2.1
  have hcQIA : envA.constants vNameQuotInd = some ⟨1, vQuotIndType⟩ :=
    hAmbQA.env_le.1 _ _ hQI.2.2.2.1
  have hdQLA : envA.defeqs vQuotLiftDefEq := hAmbQA.env_le.2 _ hQI.2.2.2.2.1
  let env1 := env.addConstRaw vNameQuot ⟨1, vQuotType⟩
  let env2 := env1.addConstRaw vNameQuotMk ⟨1, vQuotMkType⟩
  let env3 := env2.addConstRaw vNameQuotLift ⟨2, vQuotLiftType⟩
  let env4 := env3.addConstRaw vNameQuotInd ⟨1, vQuotIndType⟩
  have hle1Q : env1.LE env.addQuot := ⟨fun c ci hc => by
    simp only [env1, Spec.VEnv.addConstRaw] at hc; split at hc
    · rename_i h; subst h; injection hc with hci; subst hci; exact hQI.1
    · exact hle.1 c ci hc, fun _ hd => Or.inl hd⟩
  have hle2Q : env2.LE env.addQuot := ⟨fun c ci hc => by
    simp only [env2, Spec.VEnv.addConstRaw] at hc; split at hc
    · rename_i h; subst h; injection hc with hci; subst hci; exact hQI.2.1
    · exact hle1Q.1 c ci hc, fun _ hd => Or.inl hd⟩
  have hle4Q : env4.LE env.addQuot := ⟨fun c ci hc => by
    simp only [env4, env3, Spec.VEnv.addConstRaw] at hc; split at hc
    · rename_i h; subst h; injection hc with hci; subst hci; exact hQI.2.2.2.1
    · split at hc
      · rename_i h; subst h; injection hc with hci; subst hci; exact hQI.2.2.1
      · exact hle2Q.1 c ci hc, fun _ hd => Or.inl hd⟩
  have hAmb1A : AmbientExt bud' env1 budA envA :=
    hAmbQA.trans hle1Q (fun _ _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
  have hAmb2A : AmbientExt bud' env2 budA envA :=
    hAmbQA.trans hle2Q (fun _ _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
  have hAmb4A : AmbientExt bud' env4 budA envA :=
    hAmbQA.trans hle4Q (fun _ _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
  have hM1 : GEnvModelOn H budA envA env1 U v M' :=
    ⟨fun _ _ _ hw1 hw2 heq _ => hConM' hw1 hw2 heq,
     fun {c ci ls} hc hlen hwf hokA => by
       simp only [env1, Spec.VEnv.addConstRaw] at hc; split at hc
       · rename_i hC; rcases hC.symm with rfl; injection hc with hci; subst hci
         rcases ls with _ | ⟨u, _ | _⟩ <;> simp at hlen
         have hok1 : bud'.okConst vNameQuot [u.eval v] := (hAmbQA.const_iff _ _ _ hQI.1).mp hokA
         have hokMkA : budA.okConst vNameQuotMk [u.eval v] :=
           (hAmbQA.const_iff _ _ _ hQI.2.1).mpr ((hBud.quot_sync (u.eval v)).mp hok1)
         exact gQuot_const_ok H hAmb0A hvPos hM0' hcQA hcQMkA (hwf u (by simp))
           (hBud.quot_bound (u.eval v) (Or.inl hok1)) hokA hokMkA (by simp [M'])
       · exact hM0'.const_ok hc hlen hwf hokA,
     hM0'.defeq_ok⟩
  have hM2 : GEnvModelOn H budA envA env2 U v M' :=
    ⟨fun _ _ _ hw1 hw2 heq _ => hConM' hw1 hw2 heq,
     fun {c ci ls} hc hlen hwf hokA => by
       simp only [env2, Spec.VEnv.addConstRaw] at hc; split at hc
       · rename_i hC; rcases hC.symm with rfl; injection hc with hci; subst hci
         rcases ls with _ | ⟨u, _ | _⟩ <;> simp at hlen
         have hokMk1 : bud'.okConst vNameQuotMk [u.eval v] :=
           (hAmbQA.const_iff _ _ _ hQI.2.1).mp hokA
         have hokQ1 : bud'.okConst vNameQuot [u.eval v] := (hBud.quot_sync (u.eval v)).mpr hokMk1
         have hokQA : budA.okConst vNameQuot [u.eval v] :=
           (hAmbQA.const_iff _ _ _ hQI.1).mpr hokQ1
         exact gQuotMk_const_ok H hAmb1A hvPos hM1 (by simp [env1, Spec.VEnv.addConstRaw]) hcQA
           hcQMkA (hwf u (by simp)) (hBud.quot_bound (u.eval v) (Or.inr (Or.inl hokMk1)))
           hokQ1 hokQA hokA (by simp [M']) (by simp [M', hneQM.symm])
       · exact hM1.const_ok hc hlen hwf hokA,
     hM1.defeq_ok⟩
  have hM4 : GEnvModelOn H budA envA env4 U v M' :=
    ⟨fun _ _ _ hw1 hw2 heq _ => hConM' hw1 hw2 heq,
     fun {c ci ls} hc hlen hwf hokA => by
       simp only [env4, env3, Spec.VEnv.addConstRaw] at hc; split at hc
       · rename_i hC; rcases hC.symm with rfl; injection hc with hci; subst hci
         rcases ls with _ | ⟨u, _ | _⟩ <;> simp at hlen
         have hokI1 : bud'.okConst vNameQuotInd [u.eval v] :=
           (hAmbQA.const_iff _ _ _ hQI.2.2.2.1).mp hokA
         obtain ⟨hokQ1, hokMk1, _, _⟩ := hBud.ind_sync (u.eval v) (Or.inl hokI1)
         exact gQuotInd_const_ok H hAmb2A hvPos hM2
           (by simp [env2, env1, Spec.VEnv.addConstRaw, hneQM])
           (by simp [env2, Spec.VEnv.addConstRaw]) hcQIA (hwf u (by simp))
           (hBud.quot_bound (u.eval v) (Or.inr (Or.inr (Or.inl hokI1))))
           hokQ1 hokMk1 hokA (by simp [M', hneQI.symm, hneMI.symm, hneLI.symm])
       · split at hc
         · rename_i hC; rcases hC.symm with rfl; injection hc with hci; subst hci
           rcases ls with _ | ⟨u, _ | ⟨w, _ | _⟩⟩ <;> simp at hlen
           have hokL1 : bud'.okConst vNameQuotLift [u.eval v, w.eval v] :=
             (hAmbQA.const_iff _ _ _ hQI.2.2.1).mp hokA
           obtain ⟨hB1us, hBws⟩ := hBud.lift_bound (u.eval v) (w.eval v) (Or.inl hokL1)
           obtain ⟨hokEq1, hokQ1, hokMk1, _, hokDf1⟩ :=
             hBud.lift_sync (u.eval v) (w.eval v) (Or.inl hokL1)
           have hokEq0 : bud.okConst vNameEq [w.eval v] :=
             (hBud.old_const vNameEq _ _ hp.1).mp hokEq1
           have hokEqA : budA.okConst vNameEq [w.eval v] :=
             (hAmbQA.const_iff _ _ _ (hle.1 _ _ hp.1)).mpr hokEq1
           have hokQA : budA.okConst vNameQuot [u.eval v] :=
             (hAmbQA.const_iff _ _ _ hQI.1).mpr hokQ1
           have hokMkA : budA.okConst vNameQuotMk [u.eval v] :=
             (hAmbQA.const_iff _ _ _ hQI.2.1).mpr hokMk1
           have hokDfA : budA.okDefEq vQuotLiftDefEq [u.eval v, w.eval v] :=
             (hAmbQA.defeq_iff _ _ hQI.2.2.2.2.1).mpr hokDf1
           have hcEq1 : env1.constants vNameEq = some ⟨1, vEqType⟩ := by
             have hne : vNameEq ≠ vNameQuot := fun h => by
               have h1 := hp.1; rw [h, hp.2.2.1] at h1; cases h1
             simp [env1, Spec.VEnv.addConstRaw, hne, hp.1]
           exact gQuotLift_const_ok H hAmb0A hAmb1A hvPos hM hM1 hTag.const_congr_all
             (funext fun ls' => hAgree vNameEq ⟨1, vEqType⟩ hp.1 ls') hp.1 hcEq1
             (by simp [env1, Spec.VEnv.addConstRaw]) hcEqA hcQA hcQMkA hcQLA hdQLA
             (hwf u (by simp)) (hwf w (by simp)) hB1us hBws hokEq0 hokEq1 hokQ1 hokEqA hokQA
             hokMkA hokA hokDfA (by simp [M']) (by simp [M', hneQL.symm, hneML.symm])
         · exact hM2.const_ok hc hlen hwf hokA,
     hM2.defeq_ok⟩
  have hConstEq4 : env.addQuot.constants = env4.constants := rfl
  refine ⟨M', ⟨fun _ _ _ hw1 hw2 heq _ => hConM' hw1 hw2 heq,
    fun hc => hM4.const_ok (hConstEq4 ▸ hc), ?_⟩,
    gTagSpec_addQuot H hTag0' (fun ls => by
      simp only [M', ↓reduceIte]; rcases ls with _ | ⟨_, _ | _⟩ <;> rfl)⟩
  · -- `defeq_ok` for `env.addQuot` via `defeq_ok_of_hasTypeB_on`!
    intro df ls hd hlen hwf hokA
    simp only [Spec.VEnv.addQuot, Spec.VEnv.addDefEqList, Spec.VEnv.addConstRaw,
      List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with hd0 | rfl | rfl
    · exact hM4.defeq_ok hd0 hlen hwf hokA
    · rcases ls with _ | ⟨u, _ | ⟨w, _ | _⟩⟩ <;> simp [vQuotLiftDefEq] at hlen
      have hwu : u.WF U := hwf u (by simp)
      have hww : w.WF U := hwf w (by simp)
      have hok1 : bud'.okDefEq vQuotLiftDefEq [u.eval v, w.eval v] :=
        (hAmbQA.defeq_iff _ _ hQI.2.2.2.2.1).mp hokA
      obtain ⟨hB1us, hBws⟩ := hBud.lift_bound (u.eval v) (w.eval v) (Or.inr hok1)
      obtain ⟨hokEq1, hokQ1, hokMk1, hokL1, _⟩ := hBud.lift_sync (u.eval v) (w.eval v) (Or.inr hok1)
      have hcEq4 : env4.constants vNameEq = some ⟨1, vEqType⟩ := hConstEq4 ▸ hle.1 _ _ hp.1
      have hcQ4 : env4.constants vNameQuot = some ⟨1, vQuotType⟩ := hConstEq4 ▸ hQI.1
      have hcMk4 : env4.constants vNameQuotMk = some ⟨1, vQuotMkType⟩ := hConstEq4 ▸ hQI.2.1
      have hcL4 : env4.constants vNameQuotLift = some ⟨2, vQuotLiftType⟩ := hConstEq4 ▸ hQI.2.2.1
      obtain ⟨_, _, hLhs0, hRhs0, ltop, _, hBltop, hTy0⟩ :=
        vQuotLiftDefEq_typing_13 H hcEq4 hcQ4 hcMk4 hcL4 hokEq1 hokQ1 hokMk1 hokL1 hB1us hBws
      have hLhsB := isDefEqB_instL (U' := U) hwf hLhs0
      have hRhsB := isDefEqB_instL (U' := U) hwf hRhs0
      have hTyB := isDefEqB_instL (U' := U) hwf hTy0
      have hEqSem : gEval H budA envA U v M' [] (vQuotLiftDefEq.lhs.instL [u, w]) =
          gEval H budA envA U v M' [] (vQuotLiftDefEq.rhs.instL [u, w]) := by
        have hSanM' : ∀ fv βv rv αv,
            gEval H budA envA U v M' [fv, βv, rv, αv] (vQuotLiftSanity.instL [u, w]) =
              gEval H budA envA U v M [fv, βv, rv, αv] (vQuotLiftSanity.instL [u, w]) := by
          intro fv βv rv αv
          refine gEval_congr_M H budA envA U v (p := fun c => !(c == vNameEq)) (fun c ls' hc => ?_)
            (vQuotLiftSanity.instL [u, w]) [fv, βv, rv, αv]
            (by simp [vQuotLiftSanity, VExpr.apps, VExpr.instL, VExpr.hasConst])
          have heq : c = vNameEq := by simpa using hc
          subst heq; exact hAgree vNameEq ⟨1, vEqType⟩ hp.1 ls'
        simp only [vQuotLiftDefEq, VExpr.lams, List.foldr_cons, List.foldr_nil, vQuotRelTy,
          VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, VLevel.inst,
          List.getD_cons_zero, List.getD_cons_succ, gEval]
        refine gLam_congr H budA envA U v fun αv hαv => gLam_congr H budA envA U v fun rv hrv =>
          gLam_congr H budA envA U v fun βv hβv => gLam_congr H budA envA U v fun fv hfv =>
          gLam_congr H budA envA U v fun hv hhv => gLam_congr H budA envA U v fun a ha => ?_
        simp only [List.map_cons, List.map_nil, VLevel.inst, List.getD_cons_zero,
          List.getD_cons_succ, M', hneQM.symm, hneQL.symm, hneML.symm, ↓reduceIte]
        have hrv' : H.mem rv (gEffCar H budA envA U v (gQuotRelTy H budA envA U v αv)) := hrv
        have hhv' : H.mem hv (gEffCar H budA envA U v
            (gEval H budA envA U v M [fv, βv, rv, αv] (vQuotLiftSanity.instL [u, w]))) := by
          have h1 := hSanM' fv βv rv αv; rwa [← h1]
        have hMkApp : gApp H (gApp H (gApp H (gQuotMkVal H budA envA U v u) αv) rv) a =
            gQuotMkTag H a := by
          unfold gQuotMkVal
          rw [gApp_gLam H budA envA U v hαv, gApp_gLam H budA envA U v hrv',
            gApp_gLam H budA envA U v ha]
        rw [hMkApp]
        have hBs : InBound (u.eval v + 1) := H.inBound_down (by omega) hB1us
        have hBu : InBound (u.eval v) := H.inBound_down (Nat.le_succ _) hBs
        have hBmax : InBound ((VLevel.max (.succ .zero) u).eval v) := by
          change InBound (max 1 (u.eval v)); exact H.inBound_down (Nat.le_succ _) hB1us
        have hαv' : H.mem αv (gSortCar H budA envA U v u) := by
          rwa [gEffCar_gSort H budA envA U v hwu hBu] at hαv
        have hokQA : budA.okConst vNameQuot [u.eval v] := (hAmbQA.const_iff _ _ _ hQI.1).mpr hokQ1
        have hokMkA : budA.okConst vNameQuotMk [u.eval v] :=
          (hAmbQA.const_iff _ _ _ hQI.2.1).mpr hokMk1
        have hGtQ := (isGTypeAt_gQuotType H budA envA U v hAmbQA.envA_closed hvPos hcQA hcQMkA hwu
          hBs hokQA hokMkA hαv' hrv').1
        have hTagQ : H.mem (gQuotMkTag H a)
            (gEffCar H budA envA U v (gQuotType H budA envA U v u αv rv)) := by
          rw [gQuotType, gEffCar_gTaggedDataType H budA envA U v hGtQ hBmax]
          exact (mem_gUnion_iff H).mpr (Or.inl (H.mem_image.mpr ⟨a, ha, rfl⟩))
        unfold gQuotLiftVal
        rw [gApp_gLam H budA envA U v hαv, gApp_gLam H budA envA U v hrv',
          gApp_gLam H budA envA U v hβv, gApp_gLam H budA envA U v hfv,
          gApp_gLam H budA envA U v hhv', gApp_gLam H budA envA U v hTagQ]
        have hex : ∃ a', H.mem a' (gEffCar H budA envA U v αv) ∧ gQuotMkTag H a = gQuotMkTag H a' :=
          ⟨a, ha, rfl⟩
        rw [dite_eq_left hex, ← gQuotMkTag_inj H (Classical.choose_spec hex).2]
      exact defeq_ok_of_hasTypeB_on H hAmb4A hvPos hM4
        (fun _ _ h => by simp [vQuotLiftDefEq, VExpr.lams, VExpr.instL] at h)
        (fun _ _ h => by simp [vQuotLiftDefEq, VExpr.lams, VExpr.instL] at h)
        hEqSem hLhsB hRhsB (VLevel.inst_wf _ hwf) (by rw [vLevel_eval_inst_d]; exact hBltop)
        (by simpa [HasTypeB, VExpr.instL] using hTyB)
    · rcases ls with _ | ⟨u, _ | _⟩ <;> simp [vQuotIndDefEq] at hlen
      have hok1 : bud'.okDefEq vQuotIndDefEq [u.eval v] :=
        (hAmbQA.defeq_iff _ _ hQI.2.2.2.2.2).mp hokA
      have hB1us := hBud.quot_bound (u.eval v) (Or.inr (Or.inr (Or.inr hok1)))
      obtain ⟨hokQ1, hokMk1, hokI1, _⟩ := hBud.ind_sync (u.eval v) (Or.inr hok1)
      have hcQ4 : env4.constants vNameQuot = some ⟨1, vQuotType⟩ := hConstEq4 ▸ hQI.1
      have hcMk4 : env4.constants vNameQuotMk = some ⟨1, vQuotMkType⟩ := hConstEq4 ▸ hQI.2.1
      have hcI4 : env4.constants vNameQuotInd = some ⟨1, vQuotIndType⟩ := hConstEq4 ▸ hQI.2.2.2.1
      obtain ⟨_, _, hLhs0, hRhs0, ltop, _, hltop0, hBltop, hTy0⟩ :=
        vQuotIndDefEq_typing_13 H hcQ4 hcMk4 hcI4 hokQ1 hokMk1 hokI1 hB1us
      have hLhsB := isDefEqB_instL (U' := U) hwf hLhs0
      have hRhsB := isDefEqB_instL (U' := U) hwf hRhs0
      have hTyB := isDefEqB_instL (U' := U) hwf hTy0
      have hEqSem : gEval H budA envA U v M' [] (vQuotIndDefEq.lhs.instL [u]) =
          gEval H budA envA U v M' [] (vQuotIndDefEq.rhs.instL [u]) := by
        have hl0 : (ltop.inst [u]).eval v = 0 := by
          rw [vLevel_eval_inst_d]; exact hltop0 _
        have hMemT : H.mem (gEval H budA envA U v M' [] (vQuotIndDefEq.type.instL [u]))
            (gSortCar H budA envA U v .zero) := by
          have h1 := (gEval_sound_sem_on H budA envA bud' env4 U v hAmb4A hvPos hM4
            (by simpa [HasTypeB, VExpr.instL] using hTyB) .nil).2.2.1
          simp only [gSpineCar, gEval, gEffCar_gSort H budA envA U v (VLevel.inst_wf _ hwf)
            (by rw [vLevel_eval_inst_d]; exact hBltop)] at h1
          have hGt := (mem_gSortCar_zero_iff H budA envA U v hl0).mp h1
          exact (mem_gSortCar_zero_iff H budA envA U v rfl).mpr
            (hGt.congr_lvl H budA envA U v trivial
              ((vLevel_eval_eq_zero_iff_equiv_zero hvPos (VLevel.inst_wf _ hwf)).mp hl0))
        have hCar0 := (mem_empty_gEffCar_prop H hMemT).1
        have hGis0 := isGType_of_mem_gSortCar H budA envA U v (l := .zero) H.inBound_zero hMemT
        have hMLhs := (gEval_sound_sem_on H budA envA bud' env4 U v hAmb4A hvPos hM4 hLhsB
          .nil).2.2.1
        have hMRhs := (gEval_sound_sem_on H budA envA bud' env4 U v hAmb4A hvPos hM4 hRhsB
          .nil).2.2.1
        rw [gSpineCar_of_isGType H budA envA U v M' hGis0, hCar0, H.mem_singleton] at hMLhs hMRhs
        exact hMLhs.trans hMRhs.symm
      exact defeq_ok_of_hasTypeB_on H hAmb4A hvPos hM4
        (fun _ _ h => by simp [vQuotIndDefEq, VExpr.lams, VExpr.instL] at h)
        (fun _ _ h => by simp [vQuotIndDefEq, VExpr.lams, VExpr.instL] at h)
        hEqSem hLhsB hRhsB (VLevel.inst_wf _ hwf) (by rw [vLevel_eval_inst_d]; exact hBltop)
        (by simpa [HasTypeB, VExpr.instL] using hTyB)

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 gPi_app_hasType_of_syn
#assert_std3 gEffRel_weaken_ctxConv
#assert_std3 gSyn_weaken_ctxConv
#assert_std3 gQuotLift_const_ok_body
#assert_std3 gQuotLift_const_ok
#assert_std3 gTagSpec_addQuot
#assert_std3 gEnvIndState_addQuot
