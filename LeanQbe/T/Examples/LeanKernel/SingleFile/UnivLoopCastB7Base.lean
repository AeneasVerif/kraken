/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpAll
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStep
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormModels
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 `WFStd3CastB7` + Inductive `ExtraInv` & Prefix-Guided Loop Core
(`SingleFile/UnivLoopCastB7Base`)

Strictly architecture-free (`0` X64 / Amd64 / Arm64 / AArch64 imports `#eval` guard, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`)
inductive loop-invariant upgrade generalizing `SF-E2c`'s `SfDeclLoopInvCastB` to carry:
1. Headroom-7 **`WFStd3CastB7`** (`elimUniv ≤ 7`, `<= std3`, `0` `OmegaInaccessible`) +
   **`TrEnvCastB7`** + **`EnvFreshAligned`**, AND
2. Any caller-supplied inductive extra environment invariant
   `ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv →
   Spec.VEnv → Prop` (e.g., `SfMetaIndState7 ∧ GEnvModel`, or a prefix-indexed `PrefixInv idx` for
   concrete streams like `bs_kissat`'s 10 declarations!),
while transparently maintaining shadow `CastB8` budgets internally so every checked step consumes
non-vacuous `SfStreamPolicyOnCastB` and loop exit projects automatically into `SfStreamSoundCastB8`
/ `sfUnivStepNativePostCastB` via `wfStd3CastB7_to_wfStd3CastB8` + `wfStd3CastB7_consistent`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Base

open LeanQbe.T hiding VEnv
open LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeSpec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCanonAxiomsWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCanonAxiomsWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileDeclLoop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTopWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormModels
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

/-! ## 0. Arch-Free `#eval` Guard -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivLoopCastB7Base leaked arch imports: {arch.toList}"

private theorem ul7_isDefEqB_mono_inBound {IB1 IB2 : Nat → Prop} (hIB : ∀ k, IB1 k → IB2 k)
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 T : VExpr}
    (h : IsDefEqB IB1 bud env U v Γ e1 e2 T) : IsDefEqB IB2 bud env U v Γ e1 e2 T := by
  induction h with
  | bvar hl => exact .bvar hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 heq hB => exact .sortDF h1 h2 heq (hIB _ hB)
  | constDF hc h1 h2 w1 w2 heq hok => exact .constDF hc h1 h2 w1 w2 heq hok
  | appDF _ _ ih1 ih2 => exact .appDF ih1 ih2
  | lamDF hB _ _ ih1 ih2 => exact .lamDF (hIB _ hB) ih1 ih2
  | forallEDF hB1 hB2 _ _ ih1 ih2 => exact .forallEDF (hIB _ hB1) (hIB _ hB2) ih1 ih2
  | defeq hB _ _ ih1 ih2 => exact .defeq (hIB _ hB) ih1 ih2
  | beta hB _ _ _ ih1 ih2 ih3 => exact .beta (hIB _ hB) ih1 ih2 ih3
  | eta hB _ _ ih1 ih2 => exact .eta (hIB _ hB) ih1 ih2
  | proofIrrel _ _ _ ih1 ih2 ih3 => exact .proofIrrel ih1 ih2 ih3
  | extra hd hl hw hok => exact .extra hd hl hw hok

private theorem ul7_inductWFB_mono_inBound_bud {IB1 IB2 : Nat → Prop} (hIB : ∀ k, IB1 k → IB2 k)
    {bud1 bud2 : VBudget} {env : Spec.VEnv} {decl : VInductDecl} {okInd : List Nat → Prop}
    (hble : bud1.LE bud2) (hwfb : InductWFB IB1 bud1 env decl okInd) :
    InductWFB IB2 bud2 env decl okInd := by
  have hTele : ∀ {U v Γ tele}, VTelescopeWFB IB1 bud1 env U v Γ tele →
      VTelescopeWFB IB2 bud2 env U v Γ tele := by
    intro U v Γ tele h; induction h with
    | nil => exact .nil
    | cons hb hA _ ih =>
      exact .cons (hIB _ hb) (ul7_isDefEqB_mono_inBound hIB
        (hA.mono_env hble (Spec.VEnv.le_refl _))) ih
  have hIndLE : (addIndTypesBudget bud1 decl okInd).LE (addIndTypesBudget bud2 decl okInd) := by
    refine ⟨fun c us h => ?_, hble.2⟩
    simp only [addIndTypesBudget] at h ⊢
    by_cases hm : c ∈ decl.indNames
    · simpa [hm] using h
    · simpa [hm] using hble.1 c us (by simpa [hm] using h)
  have hFields : ∀ {v fi Γ fs ss},
      VCtorFieldsWFB IB1 (addIndTypesBudget bud1 decl okInd) decl (decl.addIndTypes env)
        v fi Γ fs ss →
      VCtorFieldsWFB IB2 (addIndTypesBudget bud2 decl okInd) decl (decl.addIndTypes env)
        v fi Γ fs ss := by
    intro v fi Γ fs ss h; induction h with
    | nil => exact .nil
    | cons h1 h2 hb hF hpos _ ih =>
      exact .cons h1 h2 (hIB _ hb)
        (ul7_isDefEqB_mono_inBound hIB (hF.mono_env hIndLE (Spec.VEnv.le_refl _))) hpos ih
  have hIdx : ∀ {U P F v Γ prev args Js},
      VIndexArgsWFB IB1 (addIndTypesBudget bud1 decl okInd) (decl.addIndTypes env)
        U P F v Γ prev args Js →
      VIndexArgsWFB IB2 (addIndTypesBudget bud2 decl okInd) (decl.addIndTypes env)
        U P F v Γ prev args Js := by
    intro U P F v Γ prev args Js h; induction h with
    | nil => exact .nil
    | cons ha _ ih =>
      exact .cons (ul7_isDefEqB_mono_inBound hIB (ha.mono_env hIndLE (Spec.VEnv.le_refl _))) ih
  refine ⟨hwfb.wf, fun us hlen hok => ?_⟩
  obtain ⟨hL, hP, hI, hCts⟩ := hwfb.ok_valid us hlen hok
  exact ⟨hIB _ hL, hTele hP, fun it hit => hTele (hI it hit),
    fun it hit c hc => let ⟨hf, hi⟩ := hCts it hit c hc; ⟨hFields hf, hIdx hi⟩⟩

private theorem ul7_addInductBudget_le_mono {IB1 IB2 : Nat → Prop} (hIB : ∀ k, IB1 k → IB2 k)
    {bud1 bud2 : VBudget} (hble : bud1.LE bud2) (decl : VInductDecl) (okInd : List Nat → Prop) :
    (addInductBudget (InBound := IB1) bud1 decl okInd).LE
      (addInductBudget (InBound := IB2) bud2 decl okInd) := by
  refine ⟨fun c us h => ?_, fun df us h => ?_⟩
  · simp only [addInductBudget] at h ⊢
    split at h
    · next h1 => simp only [h1]; exact h
    · next h1 =>
      simp only [h1]; split at h
      · next h2 => simp only [h2]; exact ⟨h.1, hIB _ h.2⟩
      · next h2 => simp only [h2]; exact hble.1 c us h
  · simp only [addInductBudget] at h ⊢
    split at h
    · next h1 => simp only [h1]; exact ⟨h.1, hIB _ h.2⟩
    · next h1 =>
      simp only [h1]; split at h
      · next h2 => simp only [h2]; exact h
      · next h2 => simp only [h2]; exact hble.2 df us h

public section

/-! ## 1. `ocExtend`, `TrEnvCastB7`, & `DeclAddOutcomeCastB7` -/

/-- Standard one-step update of the one-constructor field projection predicate `oc` matching
`WFStd3CastB.decl` and `WFStd3CastB7.decl`. -/
@[expose] def ocExtend (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (d : VDecl) :
    VName → Nat → Nat → Nat → Nat → Nat → Prop :=
  fun I np ni nf nrecs curIdx =>
    oc I np ni nf nrecs curIdx ∨ DeclOneCtorField d I np ni nf nrecs curIdx

theorem ocExtend_eq_of_not_induct (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (d : VDecl) (hni : ∀ vd, d ≠ .induct vd) : ocExtend oc d = oc := by
  funext I np ni nf nrecs curIdx
  cases d with
  | induct vd => exact absurd rfl (hni vd)
  | ax _ _ _ | defn _ _ _ _ | thm _ _ _ _ | opaq _ _ _ _ | quot =>
    simp [ocExtend, DeclOneCtorField]

/-- Environment-translation invariant for Regime A headroom-7 `WFStd3CastB7` (`Sort 0..8`,
`<= std3`, `0` `OmegaInaccessible`): exact `CastB7` twin of `TrEnvCastB`. -/
structure TrEnvCastB7 (budSub bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) : Prop where
  wf7 : WFStd3CastB7 budSub bud env oc
  consts_tr :
    ∀ (nm : LkName) (ci : LkConstInfo),
      lkenv.find? nm = some ci →
      ∃ vc : VConstant,
        env.constants (lkNameToVName nm) = some vc ∧
        ci.toConstantVal.levelParams.Nodup ∧
        vc.uvars = ci.toConstantVal.levelParams.length ∧
        TrExprS env lkenv ci.toConstantVal.levelParams .empty ci.toConstantVal.type vc.type
  quot_tr :
    lkenv.quotInit = true → QuotInitialized env
  defns_tr :
    ∀ (nm : LkName) (dv : LkDefinitionVal),
      lkenv.findDefn? nm = some dv →
      dv.safety = .safeDef →
      ∃ (vc : VConstant) (val' : VExpr),
        env.constants (lkNameToVName nm) = some vc ∧
        TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.value val' ∧
        env.defeqs ⟨vc.uvars, .const (lkNameToVName nm) (VLevel.params vc.uvars), val', vc.type⟩

theorem trEnvCastB7_empty {budSub bud : VBudget}
    (hC : budSub.okConst = bud.okConst)
    (hD : ∀ df us, budSub.okDefEq df us → bud.okDefEq df us) :
    TrEnvCastB7 budSub bud Spec.VEnv.empty (fun _ _ _ _ _ _ => False) {} where
  wf7 := .empty hC hD
  consts_tr := fun _ _ hf => by simp [LkEnv.find?] at hf
  quot_tr := fun h => by simp at h
  defns_tr := fun _ _ hf => by simp [LkEnv.findDefn?, LkEnv.find?] at hf

/-- Direct 1-line projection from `SF-E5-MetaInd`'s `SfMetaIndState7` into `TrEnvCastB7`. -/
theorem sfMetaIndState7_to_trEnvCastB7 {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {Msem : VName → List Nat → boundedHierarchy8.Val}
    (S : SfMetaIndState7 budSub bud env oc lkenv Msem) :
    TrEnvCastB7 budSub bud env oc lkenv :=
  ⟨S.wf7, S.hConstsTr, S.hQuotTr, S.hDefnsTr⟩

/-- Transport `TrEnvCastB7` onto any `WFStd3CastB (· ≤ 8)` budget pair `(budSub8, bud8)`! -/
theorem TrEnvCastB7.to_trEnvCastB8 {budSub7 bud7 budSub8 bud8 : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    (htr : TrEnvCastB7 budSub7 bud7 env oc lkenv)
    (hwf8 : WFStd3CastB (fun k => k ≤ 8) budSub8 bud8 env oc) :
    TrEnvCastB (fun k => k ≤ 8) budSub8 bud8 env oc lkenv :=
  ⟨hwf8, htr.consts_tr, htr.quot_tr, htr.defns_tr⟩

/-- Headroom-7 (`AddDeclCastB7` / `WFStd3CastB7`) semantic outcome of a single checked
declaration step: exact `CastB7` twin of `DeclAddOutcomeCastB` (including `oc'` alignment so
1-step shadow lifting into `DeclAddOutcomeCastB` / `SfStreamPolicyOnCastB` is unconditional!). -/
@[expose] def DeclAddOutcomeCastB7 (budSub bud : VBudget) (lkenv : LkEnv) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (decl : LkDecl)
    (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
    (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop) : Prop :=
  WFStd3CastB7 budSub' bud' env' oc' ∧
  TrEnvCastB7 budSub' bud' env' oc' lkenv' ∧
  EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
  match decl with
  | .axDecl av =>
      oc' = oc ∧ av.isUnsafe = false ∧ av.toConstantVal.levelParams.Nodup ∧
      lkenv.addConst (.axInfo av) = some lkenv' ∧
      ∃ ty', TrExprS env lkenv av.toConstantVal.levelParams .empty av.toConstantVal.type ty' ∧
        AddDeclCastB7 budSub bud env oc
          (.ax (lkNameToVName av.toConstantVal.name) av.toConstantVal.levelParams.length ty')
          budSub' bud' env'
  | .defnDecl dv =>
      oc' = oc ∧ dv.safety = .safeDef ∧ dv.toConstantVal.levelParams.Nodup ∧
      lkenv.addConst (.defnInfo dv) = some lkenv' ∧
      ∃ ty' val',
        TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.toConstantVal.type ty' ∧
        TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.value val' ∧
        AddDeclCastB7 budSub bud env oc
          (.defn (lkNameToVName dv.toConstantVal.name) dv.toConstantVal.levelParams.length ty' val')
          budSub' bud' env'
  | .thmDecl tv =>
      oc' = oc ∧ tv.toConstantVal.levelParams.Nodup ∧
      lkenv.addConst (.thmInfo tv) = some lkenv' ∧
      ∃ ty' val',
        TrExprS env lkenv tv.toConstantVal.levelParams .empty tv.toConstantVal.type ty' ∧
        TrExprS env lkenv tv.toConstantVal.levelParams .empty tv.value val' ∧
        AddDeclCastB7 budSub bud env oc
          (.thm (lkNameToVName tv.toConstantVal.name) tv.toConstantVal.levelParams.length ty' val')
          budSub' bud' env'
  | .opaqueDecl ov =>
      oc' = oc ∧ ov.isUnsafe = false ∧ ov.toConstantVal.levelParams.Nodup ∧
      lkenv.addConst (.opaqueInfo ov) = some lkenv' ∧
      ∃ ty' val',
        TrExprS env lkenv ov.toConstantVal.levelParams .empty ov.toConstantVal.type ty' ∧
        TrExprS env lkenv ov.toConstantVal.levelParams .empty ov.value val' ∧
        AddDeclCastB7 budSub bud env oc
          (.defn (lkNameToVName ov.toConstantVal.name) ov.toConstantVal.levelParams.length ty' val')
          budSub' bud' env'
  | .quotDecl =>
      (lkenv.quotInit = true ∧ lkenv' = lkenv ∧ env' = env ∧
        budSub' = budSub ∧ bud' = bud ∧ oc' = oc) ∨
      (lkenv.quotInit = false ∧ oc' = oc ∧ AddQuot lkenv env lkenv' env' ∧
        AddDeclCastB7 budSub bud env oc .quot budSub' bud' env')
  | .mutualDefnDecl _ => False
  | .inductDecl lps np tys _ =>
      ∃ vd : VInductDecl,
        oc' = ocExtend oc (.induct vd) ∧
        AddInduct lkenv env lps np tys false lkenv' env' ∧
        AddDeclCastB7 budSub bud env oc (.induct vd) budSub' bud' env'

/-! ## 2. One-Step Shadow Lifting `AddDeclCastB7` / `DeclAddOutcomeCastB7` → `CastB8` -/

/-- **One-Step Monotone Budget Lifting (`addDeclCastB7_to_castB8`):**
lifts any single `AddDeclCastB7` step at `(budSub7, bud7)` along `budSub7 ≤ budSub8`, `bud7 ≤ bud8`
to a valid `AddDeclCastB (· ≤ 8)` step at `(budSub8, bud8)` producing `(budSub8', bud8')` with
`budSub7' ≤ budSub8'` and `bud7' ≤ bud8'`! -/
theorem addDeclCastB7_to_castB8 {budSub7 bud7 budSub7' bud7' budSub8 bud8 : VBudget}
    {env env' : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {d : VDecl}
    (hSubD8 : ∀ df us, budSub8.okDefEq df us → bud8.okDefEq df us)
    (hSubLE : budSub7.LE budSub8) (hBudLE : bud7.LE bud8)
    (hadd : AddDeclCastB7 budSub7 bud7 env oc d budSub7' bud7' env') :
    ∃ budSub8' bud8' : VBudget,
      budSub7'.LE budSub8' ∧ bud7'.LE bud8' ∧
      AddDeclCastB (fun k => k ≤ 8) budSub8 bud8 env oc d budSub8' bud8' env' := by
  cases hadd with
  | axPropext hf hEq hIff hC1 _ hbc hbd hbds =>
    let b8' : VBudget :=
      { okConst := fun c us => if c = vNamePropext then bud7'.okConst c us else bud8.okConst c us
      , okDefEq := bud8.okDefEq }
    let bs8' : VBudget := { okConst := b8'.okConst, okDefEq := budSub8.okDefEq }
    refine ⟨bs8', b8', ⟨fun c us h => ?_, fun df us h => hSubLE.2 df us (hbds df us h)⟩,
      ⟨fun c us h => ?_, fun df us h => hBudLE.2 df us (hbd df us h)⟩,
      .axPropext hf hEq hIff rfl hSubD8 (fun c us hc h => by simpa [b8', hc] using h)
        (fun _ _ h => h) (fun _ _ h => h)⟩
    · rw [hC1] at h; by_cases hc : c = vNamePropext
      · subst hc; simp [bs8', b8', h]
      · simp [bs8', b8', hc, hBudLE.1 c us (hbc c us hc h)]
    · by_cases hc : c = vNamePropext
      · subst hc; simp [b8', h]
      · simp [b8', hc, hBudLE.1 c us (hbc c us hc h)]
  | axQuotSound hf hEq hQ hQMk hC1 _ hbc hbd hbds hIn7 =>
    let b8' : VBudget :=
      { okConst := fun c us => if c = vNameQuotSound then bud7'.okConst c us else bud8.okConst c us
      , okDefEq := bud8.okDefEq }
    let bs8' : VBudget := { okConst := b8'.okConst, okDefEq := budSub8.okDefEq }
    refine ⟨bs8', b8', ⟨fun c us h => ?_, fun df us h => hSubLE.2 df us (hbds df us h)⟩,
      ⟨fun c us h => ?_, fun df us h => hBudLE.2 df us (hbd df us h)⟩,
      .axQuotSound hf hEq hQ hQMk rfl hSubD8 (fun c us hc h => by simpa [b8', hc] using h)
        (fun _ _ h => h) (fun _ _ h => h)
        (fun u h => inBound7_to_inBound8 (hIn7 u (by simpa [b8'] using h)))⟩
    · rw [hC1] at h; by_cases hc : c = vNameQuotSound
      · subst hc; simp [bs8', b8', h]
      · simp [bs8', b8', hc, hBudLE.1 c us (hbc c us hc h)]
    · by_cases hc : c = vNameQuotSound
      · subst hc; simp [b8', h]
      · simp [b8', hc, hBudLE.1 c us (hbc c us hc h)]
  | axClassicalChoice hf hNE hC1 _ hbc hbd hbds hIn7 =>
    let b8' : VBudget :=
      { okConst := fun c us =>
          if c = vNameClassicalChoice then bud7'.okConst c us else bud8.okConst c us
      , okDefEq := bud8.okDefEq }
    let bs8' : VBudget := { okConst := b8'.okConst, okDefEq := budSub8.okDefEq }
    refine ⟨bs8', b8', ⟨fun c us h => ?_, fun df us h => hSubLE.2 df us (hbds df us h)⟩,
      ⟨fun c us h => ?_, fun df us h => hBudLE.2 df us (hbd df us h)⟩,
      .axClassicalChoice hf hNE rfl hSubD8 (fun c us hc h => by simpa [b8', hc] using h)
        (fun _ _ h => h) (fun _ _ h => h)
        (fun u h => inBound7_to_inBound8 (hIn7 u (by simpa [b8'] using h)))⟩
    · rw [hC1] at h; by_cases hc : c = vNameClassicalChoice
      · subst hc; simp [bs8', b8', h]
      · simp [bs8', b8', hc, hBudLE.1 c us (hbc c us hc h)]
    · by_cases hc : c = vNameClassicalChoice
      · subst hc; simp [b8', h]
      · simp [b8', hc, hBudLE.1 c us (hbc c us hc h)]
  | defn hf hstd htwf hvwf htyU hvalU hC1 hD1 hbc hbd hbds hvalTy hvalSub =>
    rename_i name uvars ty val
    let dfNew : VDefEq := ⟨uvars, .const name (VLevel.params uvars), val, ty⟩
    let b8' : VBudget :=
      { okConst := fun c us => if c = name then bud7'.okConst c us else bud8.okConst c us
      , okDefEq := fun df us => if df = dfNew then bud7'.okDefEq df us else bud8.okDefEq df us }
    let bs8' : VBudget :=
      { okConst := b8'.okConst
      , okDefEq := fun df us =>
          if df = dfNew then budSub7'.okDefEq df us else budSub8.okDefEq df us }
    have hSubD' : ∀ df us, bs8'.okDefEq df us → b8'.okDefEq df us := fun df us h => by
      by_cases hd : df = dfNew
      · subst hd; simp only [bs8', b8', ↓reduceIte] at h ⊢; exact hD1 dfNew us h
      · simp only [bs8', b8', hd, ↓reduceIte] at h ⊢; exact hSubD8 df us h
    refine ⟨bs8', b8', ⟨fun c us h => ?_, fun df us h => ?_⟩,
      ⟨fun c us h => ?_, fun df us h => ?_⟩,
      .defn hf hstd htwf hvwf htyU hvalU rfl hSubD'
        (fun c us hc h => by simpa [b8', hc] using h)
        (fun df us hd h => by simpa [b8', show df ≠ dfNew from hd] using h)
        (fun df us hd h => by simpa [bs8', show df ≠ dfNew from hd] using h)
        (fun us hl hor =>
          isDefEqCastB_mono_env (Spec.VEnv.le_refl _) (fun c vs _ ho => hBudLE.1 c vs ho)
            (fun df vs _ ho => hBudLE.2 df vs ho) (fun x => x)
            (hvalTy us hl (hor.elim (fun h => Or.inl (by simpa [b8'] using h))
              (fun h => Or.inr (by simpa [b8', dfNew] using h)))))
        (fun us hl hok =>
          ul7_isDefEqB_mono_inBound (fun _ => inBound7_to_inBound8)
            ((hvalSub us hl (by simpa [bs8', dfNew] using hok)).mono_env hSubLE
              (Spec.VEnv.le_refl _)))⟩
    · rw [hC1] at h; by_cases hc : c = name
      · subst hc; simp [bs8', b8', h]
      · simp [bs8', b8', hc, hBudLE.1 c us (hbc c us hc h)]
    · by_cases hd : df = dfNew
      · subst hd; simp [bs8', h]
      · simp [bs8', hd, hSubLE.2 df us (hbds df us hd h)]
    · by_cases hc : c = name
      · subst hc; simp [b8', h]
      · simp [b8', hc, hBudLE.1 c us (hbc c us hc h)]
    · by_cases hd : df = dfNew
      · subst hd; simp [b8', h]
      · simp [b8', hd, hBudLE.2 df us (hbd df us hd h)]
  | @thm _ _ _ _ name uvars ty val hf hstd htwf hvwf htyU hvalU hC1 _ hbc hbd hbds hvalTy =>
    let b8' : VBudget :=
      { okConst := fun c us => if c = name then bud7'.okConst c us else bud8.okConst c us
      , okDefEq := bud8.okDefEq }
    let bs8' : VBudget := { okConst := b8'.okConst, okDefEq := budSub8.okDefEq }
    refine ⟨bs8', b8', ⟨fun c us h => ?_, fun df us h => hSubLE.2 df us (hbds df us h)⟩,
      ⟨fun c us h => ?_, fun df us h => hBudLE.2 df us (hbd df us h)⟩,
      .thm hf hstd htwf hvwf htyU hvalU rfl hSubD8
        (fun c us hc h => by simpa [b8', hc] using h) (fun _ _ h => h) (fun _ _ h => h)
        (fun us hl hok =>
          isDefEqCastB_mono_env (Spec.VEnv.le_refl _) (fun c vs _ ho => hBudLE.1 c vs ho)
            (fun df vs _ ho => hBudLE.2 df vs ho) (fun x => x)
            (hvalTy us hl (by simpa [b8'] using hok)))⟩
    · rw [hC1] at h; by_cases hc : c = name
      · subst hc; simp [bs8', b8', h]
      · simp [bs8', b8', hc, hBudLE.1 c us (hbc c us hc h)]
    · by_cases hc : c = name
      · subst hc; simp [b8', h]
      · simp [b8', hc, hBudLE.1 c us (hbc c us hc h)]
  | quot hp hC1 hD1 hbc hbd hbds hInQ hInL _ _ =>
    let isQC (c : VName) : Bool :=
      c == vNameQuot || c == vNameQuotMk || c == vNameQuotLift || c == vNameQuotInd
    let isQD (df : VDefEq) : Prop := df = vQuotLiftDefEq ∨ df = vQuotIndDefEq
    let b8' : VBudget :=
      { okConst := fun c us => if isQC c then bud7'.okConst c us else bud8.okConst c us
      , okDefEq := fun df us =>
          @ite _ (isQD df) (Classical.propDecidable _) (bud7'.okDefEq df us) (bud8.okDefEq df us) }
    let bs8' : VBudget :=
      { okConst := b8'.okConst
      , okDefEq := fun df us =>
          @ite _ (isQD df) (Classical.propDecidable _) (budSub7'.okDefEq df us)
            (budSub8.okDefEq df us) }
    have hSubD' : ∀ df us, bs8'.okDefEq df us → b8'.okDefEq df us := fun df us h => by
      by_cases hd : isQD df
      · simp only [bs8', b8', hd, ↓reduceIte] at h ⊢; exact hD1 df us h
      · simp only [bs8', b8', hd, ↓reduceIte] at h ⊢; exact hSubD8 df us h
    refine ⟨bs8', b8', ⟨fun c us h => ?_, fun df us h => ?_⟩,
      ⟨fun c us h => ?_, fun df us h => ?_⟩,
      .quot hp rfl hSubD'
        (fun c us h1 h2 h3 h4 h => by
          have hnf : isQC c = false := by simp [isQC, h1, h2, h3, h4]
          simpa [b8', hnf] using h)
        (fun df us h1 h2 h => by
          have hnq : ¬ isQD df := fun hx => hx.elim h1 h2
          simpa [b8', hnq] using h)
        (fun df us h1 h2 h => by
          have hnq : ¬ isQD df := fun hx => hx.elim h1 h2
          simpa [bs8', hnq] using h)
        (fun u hor => inBound7_to_inBound8 (hInQ u (by
          rcases hor with h | h | h | h
          · exact Or.inl (by simpa [b8', isQC] using h)
          · exact Or.inr (Or.inl (by simpa [b8', isQC] using h))
          · exact Or.inr (Or.inr (Or.inl (by simpa [b8', isQC] using h)))
          · have hq : isQD vQuotIndDefEq := Or.inr rfl
            exact Or.inr (Or.inr (Or.inr (by simpa [b8', hq] using h))))))
        (fun u w hor =>
          let h7 := hInL u w (hor.elim
            (fun h => Or.inl (by simpa [b8', isQC] using h))
            (fun h => have hq : isQD vQuotLiftDefEq := Or.inl rfl
              Or.inr (by simpa [b8', hq] using h)))
          ⟨inBound7_to_inBound8 h7.1, inBound7_to_inBound8 h7.2⟩)⟩
    · rw [hC1] at h; by_cases hc : isQC c = true
      · simp [bs8', b8', hc, h]
      · simp only [isQC, Bool.or_eq_true, beq_iff_eq, not_or] at hc
        have hnf : isQC c = false := by simp [isQC, hc.1.1.1, hc.1.1.2, hc.1.2, hc.2]
        simp [bs8', b8', hnf, hBudLE.1 c us (hbc c us hc.1.1.1 hc.1.1.2 hc.1.2 hc.2 h)]
    · by_cases hd : isQD df
      · simp [bs8', hd, h]
      · simp only [isQD, not_or] at hd
        have hnq : ¬ isQD df := fun hx => hx.elim hd.1 hd.2
        simp [bs8', hnq, hSubLE.2 df us (hbds df us hd.1 hd.2 h)]
    · by_cases hc : isQC c = true
      · simp [b8', hc, h]
      · simp only [isQC, Bool.or_eq_true, beq_iff_eq, not_or] at hc
        have hnf : isQC c = false := by simp [isQC, hc.1.1.1, hc.1.1.2, hc.1.2, hc.2]
        simp [b8', hnf, hBudLE.1 c us (hbc c us hc.1.1.1 hc.1.1.2 hc.1.2 hc.2 h)]
    · by_cases hd : isQD df
      · simp [b8', hd, h]
      · simp only [isQD, not_or] at hd
        have hnq : ¬ isQD df := fun hx => hx.elim hd.1 hd.2
        simp [b8', hnq, hBudLE.2 df us (hbd df us hd.1 hd.2 h)]
  | induct hwfb hstd =>
    rename_i decl okInd
    exact ⟨addInductBudget (InBound := fun k => k ≤ 8) budSub8 decl okInd,
      addInductBudget (InBound := fun k => k ≤ 8) bud8 decl okInd,
      ul7_addInductBudget_le_mono (fun _ => inBound7_to_inBound8) hSubLE decl okInd,
      ul7_addInductBudget_le_mono (fun _ => inBound7_to_inBound8) hBudLE decl okInd,
      .induct (ul7_inductWFB_mono_inBound_bud (fun _ => inBound7_to_inBound8) hSubLE hwfb) hstd⟩

/-- **One-Step Shadow Outcome Lifting (`declAddOutcomeCastB7_to_castB8`):**
lifts `DeclAddOutcomeCastB7` along `WFStd3CastB (· ≤ 8) budSub8 bud8 env oc` and
`budSub7 ≤ budSub8, bud7 ≤ bud8` into `DeclAddOutcomeCastB`, advancing `SfStreamPolicyOnCastB`
transparently without forcing step proofs to mention `CastB8` budgets! -/
theorem declAddOutcomeCastB7_to_castB8
    {budSub7 bud7 budSub7' bud7' budSub8 bud8 : VBudget}
    {lkenv lkenv' : LkEnv} {env env' : Spec.VEnv}
    {oc oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop} {decl : LkDecl}
    (hwf8 : WFStd3CastB (fun k => k ≤ 8) budSub8 bud8 env oc)
    (hSubLE : budSub7.LE budSub8) (hBudLE : bud7.LE bud8)
    (hOut7 : DeclAddOutcomeCastB7 budSub7 bud7 lkenv env oc decl budSub7' bud7' lkenv' env' oc') :
    ∃ budSub8' bud8' : VBudget,
      budSub7'.LE budSub8' ∧ bud7'.LE bud8' ∧
      DeclAddOutcomeCastB budSub8 bud8 lkenv env oc decl budSub8' bud8' lkenv' env' oc' := by
  obtain ⟨_, htr7', hFresh', hEnvLe', hCase⟩ := hOut7
  obtain ⟨_, hSubD8⟩ := hwf8.sub_le
  cases decl with
  | axDecl av =>
    obtain ⟨hOc, hnu, hnd, hlk, ty', htrTy, hadd7⟩ := hCase
    subst oc'
    obtain ⟨bs8', b8', hS', hB', hadd8⟩ := addDeclCastB7_to_castB8 hSubD8 hSubLE hBudLE hadd7
    have hwf8' : WFStd3CastB (fun k => k ≤ 8) bs8' b8' env' oc :=
      (ocExtend_eq_of_not_induct oc (.ax _ _ _) (fun _ h => by cases h)) ▸ .decl hwf8 hadd8
    exact ⟨bs8', b8', hS', hB', hwf8', htr7'.to_trEnvCastB8 hwf8', hFresh', hEnvLe',
      hnu, hnd, hlk, ty', htrTy, hadd8⟩
  | defnDecl dv =>
    obtain ⟨hOc, hsf, hnd, hlk, ty', val', htrTy, htrVal, hadd7⟩ := hCase
    subst oc'
    obtain ⟨bs8', b8', hS', hB', hadd8⟩ := addDeclCastB7_to_castB8 hSubD8 hSubLE hBudLE hadd7
    have hwf8' : WFStd3CastB (fun k => k ≤ 8) bs8' b8' env' oc :=
      (ocExtend_eq_of_not_induct oc (.defn _ _ _ _) (fun _ h => by cases h)) ▸ .decl hwf8 hadd8
    exact ⟨bs8', b8', hS', hB', hwf8', htr7'.to_trEnvCastB8 hwf8', hFresh', hEnvLe',
      hsf, hnd, hlk, ty', val', htrTy, htrVal, hadd8⟩
  | thmDecl tv =>
    obtain ⟨hOc, hnd, hlk, ty', val', htrTy, htrVal, hadd7⟩ := hCase
    subst oc'
    obtain ⟨bs8', b8', hS', hB', hadd8⟩ := addDeclCastB7_to_castB8 hSubD8 hSubLE hBudLE hadd7
    have hwf8' : WFStd3CastB (fun k => k ≤ 8) bs8' b8' env' oc :=
      (ocExtend_eq_of_not_induct oc (.thm _ _ _ _) (fun _ h => by cases h)) ▸ .decl hwf8 hadd8
    exact ⟨bs8', b8', hS', hB', hwf8', htr7'.to_trEnvCastB8 hwf8', hFresh', hEnvLe',
      hnd, hlk, ty', val', htrTy, htrVal, hadd8⟩
  | opaqueDecl ov =>
    obtain ⟨hOc, hnu, hnd, hlk, ty', val', htrTy, htrVal, hadd7⟩ := hCase
    subst oc'
    obtain ⟨bs8', b8', hS', hB', hadd8⟩ := addDeclCastB7_to_castB8 hSubD8 hSubLE hBudLE hadd7
    have hwf8' : WFStd3CastB (fun k => k ≤ 8) bs8' b8' env' oc :=
      (ocExtend_eq_of_not_induct oc (.defn _ _ _ _) (fun _ h => by cases h)) ▸ .decl hwf8 hadd8
    exact ⟨bs8', b8', hS', hB', hwf8', htr7'.to_trEnvCastB8 hwf8', hFresh', hEnvLe',
      hnu, hnd, hlk, ty', val', htrTy, htrVal, hadd8⟩
  | quotDecl =>
    rcases hCase with ⟨hqi, rfl, rfl, rfl, rfl, hOc⟩ | ⟨hqi, hOc, hAQ, hadd7⟩
    · subst oc'
      exact ⟨budSub8, bud8, hSubLE, hBudLE, hwf8, htr7'.to_trEnvCastB8 hwf8, hFresh', hEnvLe',
        Or.inl ⟨hqi, rfl, rfl⟩⟩
    · subst oc'
      obtain ⟨bs8', b8', hS', hB', hadd8⟩ := addDeclCastB7_to_castB8 hSubD8 hSubLE hBudLE hadd7
      have hwf8' : WFStd3CastB (fun k => k ≤ 8) bs8' b8' env' oc :=
        (ocExtend_eq_of_not_induct oc .quot (fun _ h => by cases h)) ▸ .decl hwf8 hadd8
      exact ⟨bs8', b8', hS', hB', hwf8', htr7'.to_trEnvCastB8 hwf8', hFresh', hEnvLe',
        Or.inr ⟨hqi, hAQ, hadd8⟩⟩
  | mutualDefnDecl _ => exact False.elim hCase
  | inductDecl lps np tys _ =>
    obtain ⟨vd, hOc, hAddInd, hadd7⟩ := hCase
    subst oc'
    obtain ⟨bs8', b8', hS', hB', hadd8⟩ := addDeclCastB7_to_castB8 hSubD8 hSubLE hBudLE hadd7
    have hwf8' : WFStd3CastB (fun k => k ≤ 8) bs8' b8' env' (ocExtend oc (.induct vd)) :=
      .decl hwf8 hadd8
    exact ⟨bs8', b8', hS', hB', hwf8', htr7'.to_trEnvCastB8 hwf8', hFresh', hEnvLe',
      vd, hAddInd, hadd8⟩

/-! ## 3. `SfDeclLoopInvExt`, Soundness Projections, & Wave-E5/E6 `ExtraInv` Presets -/

/-- **Upgraded Inductive Loop Invariant (`SfDeclLoopInvExt`):**
generalizes `SfDeclLoopInvCastB` to carry headroom-7 `WFStd3CastB7`, `TrEnvCastB7`,
`EnvFreshAligned`, `Spec.VEnv.empty.LE`, concrete `LkLiveHeapInv` + `SfLiveEnvMem`, AND any
inductive extra invariant `ExtraInv budSub bud oc lkenv env` (e.g., `SfMetaIndState7 ∧ GEnvModel`,
or a prefix-indexed invariant `PrefixInv idx`!). -/
@[expose] def SfDeclLoopInvExt
    (ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop)
    (rt envPtr : BitVec 64)
    (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (env : Spec.VEnv) (H : LkHeapMap) (m : Mem 64) : Prop :=
  WFStd3CastB7 budSub bud env oc ∧
  TrEnvCastB7 budSub bud env oc lkenv ∧
  EnvFreshAligned lkenv env ∧
  Spec.VEnv.empty.LE env ∧
  LkLiveHeapInv rt H m ∧
  SfLiveEnvMem (lkConcreteHeapDen rt) H envPtr lkenv m ∧
  ExtraInv budSub bud oc lkenv env

theorem sfDeclLoopInvExt_empty
    {ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {rt envPtr : BitVec 64} {H : LkHeapMap} {F : Mem 64 → Prop} {m0 : Mem 64}
    (hExtra0 : ExtraInv VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty)
    (hm0 : (LkLiveHeapInvCore rt H ⋆ lkEnvLiveMem H envPtr {} ⋆ F) m0) :
    SfDeclLoopInvExt ExtraInv rt envPtr VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False)
      {} Spec.VEnv.empty H m0 := by
  have hlive : SfLiveEnvMem (lkConcreteHeapDen rt) H envPtr {} m0 := ⟨F, hm0⟩
  have htr0 : TrEnvCastB7 VBudget.empty VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) {} := trEnvCastB7_empty rfl (fun _ _ h => h)
  exact ⟨htr0.wf7, htr0, envFreshAligned_empty, Spec.VEnv.le_refl _,
    sfLiveEnvMem_to_heapInv hlive, hlive, hExtra0⟩

/-- Unconditional headroom-7 logical consistency directly from `SfDeclLoopInvExt` (`<= std3`,
`0` `OmegaInaccessible`, via `wfStd3CastB7_consistent`)! -/
theorem sfDeclLoopInvExt_consistent_bounded7
    {ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {rt envPtr : BitVec 64} {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H : LkHeapMap} {m : Mem 64}
    (h : SfDeclLoopInvExt ExtraInv rt envPtr budSub bud oc lkenv env H m)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    ¬ ∃ t, HasTypeCastB InBound8 bud env oc 0 (fun _ => 0) [] t (.const stdFalseName []) :=
  wfStd3CastB7_consistent h.1 hFalse

/-- Automatic projection of `SfDeclLoopInvExt` into `SF-E2c`'s `SfDeclLoopInvCastB` (`Sort 0..8`)
via `wfStd3CastB7_to_wfStd3CastB8`! -/
theorem sfDeclLoopInvExt_to_castB8
    {ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {rt envPtr : BitVec 64} {budSub7 bud7 : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H : LkHeapMap} {m : Mem 64}
    (h : SfDeclLoopInvExt ExtraInv rt envPtr budSub7 bud7 oc lkenv env H m) :
    ∃ budSub8 bud8 : VBudget,
      budSub7.LE budSub8 ∧ bud7.LE bud8 ∧
      SfDeclLoopInvCastB rt envPtr budSub8 bud8 oc lkenv env H m := by
  obtain ⟨budSub8, bud8, hSubLE, hBudLE, hwf8⟩ := wfStd3CastB7_to_wfStd3CastB8 h.1
  exact ⟨budSub8, bud8, hSubLE, hBudLE, hwf8, h.2.1.to_trEnvCastB8 hwf8,
    h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- Upgraded stream-level soundness postcondition retaining `WFStd3CastB7`, `TrEnvCastB7`,
`EnvFreshAligned`, `Spec.VEnv.empty.LE`, `ExtraInv`, AND `wfStd3CastB7_consistent`! -/
@[expose] def SfStreamSoundCastB7Ext
    (ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop) : Prop :=
  ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv' : LkEnv) (env' : Spec.VEnv),
    WFStd3CastB7 budSub' bud' env' oc' ∧
    TrEnvCastB7 budSub' bud' env' oc' lkenv' ∧
    EnvFreshAligned lkenv' env' ∧
    Spec.VEnv.empty.LE env' ∧
    ExtraInv budSub' bud' oc' lkenv' env' ∧
    (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
      ¬ ∃ t, HasTypeCastB InBound8 bud' env' oc' 0 (fun _ => 0) [] t (.const stdFalseName []))

theorem sfDeclLoopInvExt_to_streamSoundCastB7Ext
    {ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {rt envPtr : BitVec 64} {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H : LkHeapMap} {m : Mem 64}
    (h : SfDeclLoopInvExt ExtraInv rt envPtr budSub bud oc lkenv env H m) :
    SfStreamSoundCastB7Ext ExtraInv :=
  ⟨budSub, bud, oc, lkenv, env, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2,
    fun hF => sfDeclLoopInvExt_consistent_bounded7 h hF⟩

/-- Automatic loop-exit projection from `SfStreamSoundCastB7Ext ExtraInv` into `SF-E2c`'s
`SfStreamSoundCastB8` (via `wfStd3CastB7_to_wfStd3CastB8` + `wfStd3CastB_consistent_bounded`)! -/
theorem sfStreamSoundCastB7Ext_to_castB8
    {ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    (h : SfStreamSoundCastB7Ext ExtraInv) : SfStreamSoundCastB8 := by
  obtain ⟨budSub7, bud7, oc, lkenv, env, hwf7, htr7, hFresh, hLe, _, _⟩ := h
  obtain ⟨budSub8, bud8, _, _, hwf8⟩ := wfStd3CastB7_to_wfStd3CastB8 hwf7
  exact ⟨budSub8, bud8, oc, lkenv, env, hwf8, htr7.to_trEnvCastB8 hwf8, hFresh, hLe,
    fun hF => wfStd3CastB_consistent_bounded hwf8 hF⟩

/-- Byte-level `CastB7 + ExtraInv` soundness postcondition (`sfDecodeFilePure bs = some ds ∧ ...`).
-/
@[expose] def SfBytesSoundCastB7Ext
    (ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop)
    (bs : List UInt8) : Prop :=
  ∃ ds, sfDecodeFilePure bs = some ds ∧ SfStreamSoundCastB7Ext ExtraInv

theorem sfBytesSoundCastB7Ext_to_castB8
    {ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop} {bs : List UInt8}
    (h : SfBytesSoundCastB7Ext ExtraInv bs) : SfBytesSoundCastB8 bs :=
  let ⟨ds, hDec, hS⟩ := h; ⟨ds, hDec, sfStreamSoundCastB7Ext_to_castB8 hS⟩

/-- Standard Wave-E5 `SfMetaIndState7` `ExtraInv` preset (`∃ Msem, SfMetaIndState7 ...`). -/
@[expose] def SfMetaInd7ExtraInv
    (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (env : Spec.VEnv) : Prop :=
  ∃ Msem : VName → List Nat → boundedHierarchy8.Val,
    SfMetaIndState7 budSub bud env oc lkenv Msem

theorem sfMetaInd7ExtraInv_empty :
    SfMetaInd7ExtraInv VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty :=
  ⟨fun _ _ => dDefault boundedHierarchy8, sfMetaIndState7_empty⟩

/-- Standard Wave-E5 `GEnvModel` `ExtraInv` preset (universal across all `U` and `v` with
`∀ i < U, 1 ≤ v i`, matching `UnivMetaCrNormTop.castBTypeTo13Wf_of_gEnvModel`!). -/
@[expose] def SfGEnvModelExtraInv
    (_budSub bud : VBudget) (_oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (_lkenv : LkEnv) (env : Spec.VEnv) : Prop :=
  ∀ (U : Nat) (v : Nat → Nat), (∀ i < U, 1 ≤ v i) →
    ∃ M : VName → List VLevel → boundedHierarchy8.Val,
      GEnvModel boundedHierarchy8 bud env U v M

theorem sfGEnvModelExtraInv_empty :
    SfGEnvModelExtraInv VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {}
      Spec.VEnv.empty :=
  fun U v _ => ⟨fun _ _ => boundedHierarchy8.empty, gEnvModel_empty boundedHierarchy8 _ U v⟩

/-- Combined Wave-E5/E6 `SfMetaIndState7 ∧ GEnvInv` `ExtraInv` combinator. -/
@[expose] def SfMetaInd7GEnvExtraInv
    (GEnvInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop)
    (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (env : Spec.VEnv) : Prop :=
  SfMetaInd7ExtraInv budSub bud oc lkenv env ∧ GEnvInv budSub bud oc lkenv env

theorem sfMetaInd7GEnvExtraInv_empty
    {GEnvInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    (hG0 : GEnvInv VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty) :
    SfMetaInd7GEnvExtraInv GEnvInv VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False)
      {} Spec.VEnv.empty :=
  ⟨sfMetaInd7ExtraInv_empty, hG0⟩

/-! ## 4. `SfLoopStepSoundCastB7Step` & `SfLoopStepSoundPrefixGuided` -/

/-- **Upgraded Step-Indexed CastB7 + `ExtraInv` Loop-Step Transformer
(`SfLoopStepSoundCastB7Step`):**
generalizes `SfLoopStepSoundCastBStep` so each checked declaration step receives and preserves
`SfDeclLoopInvExt ExtraInv` (i.e., `WFStd3CastB7 ∧ TrEnvCastB7 ∧ EnvFreshAligned ∧ ExtraInv`) and
produces `DeclAddOutcomeCastB7`! -/
@[expose] def SfLoopStepSoundCastB7Step (CanonAxOk : LkAxiomVal → Prop)
    (ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop)
    (StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (KeepFrame KeepMeta : Mem 64 → Prop)
    (S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32])
    (rt pool st envPtr declsPtr hooks : BitVec 64) : Prop :=
  ∀ (idx : Nat) (p : BitVec 64) (ps : List (BitVec 64)) (d : LkDecl) (ds : List LkDecl)
    (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (env : Spec.VEnv) (H : LkHeapMap)
    (F_used : Mem 64 → Prop) (m : Mem 64) (Q : Post [i32]),
    SfDeclLoopInvExt ExtraInv rt envPtr budSub bud oc lkenv env H m →
    SfSupportedDecl d →
    SfDeclPolicyOn CanonAxOk env lkenv d →
    SfDeclsLiveIn (p :: ps) (d :: ds) H →
    KeepMeta m →
    (SfLiveEnvCore (lkConcreteHeapDen rt) H envPtr lkenv ⋆
     StInitMem st rt pool envPtr ⋆
     SfDeclsArrayMem declsPtr idx (p :: ps) ⋆
     KeepFrame ⋆ F_used) m →
    lkCps S_declIn (rt, pool, st, p, 1#32, hooks, ()) Q m →
    lkCps S_declOut (rt, pool, st, p, 1#32, hooks, ()) (fun (rc, ()) m' =>
      Q (rc, ()) m' ∧
      (rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap) (F_used' : Mem 64 → Prop),
          SfDeclLoopInvExt ExtraInv rt envPtr budSub' bud' oc' lkenv' env' H' m' ∧
          KeepMeta m' ∧
          env.LE env' ∧
          DeclAddOutcomeCastB7 budSub bud lkenv env oc d budSub' bud' lkenv' env' oc' ∧
          SfDeclsLiveIn ps ds H' ∧
          (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
           StInitMem st rt pool envPtr ⋆
           SfDeclsArrayMem declsPtr (idx + 1) ps ⋆
           KeepFrame ⋆ F_used') m')) m

/-- **Prefix-Guided Step-Indexed CastB7 Loop-Step Transformer (`SfLoopStepSoundPrefixGuided`):**
tracks the exact prefix index `idx < dsAll.length` (with `dsAll.drop idx = d :: ds` and
`dsAll[idx]? = some d`) and advances `PrefixInv idx ↦ PrefixInv (idx + 1)` across a concrete known
declaration stream `dsAll` (such as `bs_kissat_decls`'s 10 declarations!). -/
@[expose] def SfLoopStepSoundPrefixGuided (CanonAxOk : LkAxiomVal → Prop)
    (dsAll : List LkDecl)
    (PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop)
    (StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (KeepFrame KeepMeta : Mem 64 → Prop)
    (S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32])
    (rt pool st envPtr declsPtr hooks : BitVec 64) : Prop :=
  ∀ (idx : Nat) (p : BitVec 64) (ps : List (BitVec 64)) (d : LkDecl) (ds : List LkDecl)
    (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (env : Spec.VEnv) (H : LkHeapMap)
    (F_used : Mem 64 → Prop) (m : Mem 64) (Q : Post [i32]),
    idx < dsAll.length →
    dsAll.drop idx = d :: ds →
    dsAll[idx]? = some d →
    SfDeclLoopInvExt (PrefixInv idx) rt envPtr budSub bud oc lkenv env H m →
    SfSupportedDecl d →
    SfDeclPolicyOn CanonAxOk env lkenv d →
    SfDeclsLiveIn (p :: ps) (d :: ds) H →
    KeepMeta m →
    (SfLiveEnvCore (lkConcreteHeapDen rt) H envPtr lkenv ⋆
     StInitMem st rt pool envPtr ⋆
     SfDeclsArrayMem declsPtr idx (p :: ps) ⋆
     KeepFrame ⋆ F_used) m →
    lkCps S_declIn (rt, pool, st, p, 1#32, hooks, ()) Q m →
    lkCps S_declOut (rt, pool, st, p, 1#32, hooks, ()) (fun (rc, ()) m' =>
      Q (rc, ()) m' ∧
      (rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap) (F_used' : Mem 64 → Prop),
          SfDeclLoopInvExt (PrefixInv (idx + 1)) rt envPtr budSub' bud' oc' lkenv' env' H' m' ∧
          KeepMeta m' ∧
          env.LE env' ∧
          DeclAddOutcomeCastB7 budSub bud lkenv env oc d budSub' bud' lkenv' env' oc' ∧
          SfDeclsLiveIn ps ds H' ∧
          (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
           StInitMem st rt pool envPtr ⋆
           SfDeclsArrayMem declsPtr (idx + 1) ps ⋆
           KeepFrame ⋆ F_used') m')) m

theorem sfLoopStepSoundCastB7Step_to_prefixGuided {CanonAxOk : LkAxiomVal → Prop}
    {dsAll : List LkDecl}
    {ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {KeepFrame KeepMeta : Mem 64 → Prop}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {rt pool st envPtr declsPtr hooks : BitVec 64}
    (hStep : SfLoopStepSoundCastB7Step CanonAxOk ExtraInv StInitMem KeepFrame KeepMeta
      S_declIn S_declOut rt pool st envPtr declsPtr hooks) :
    SfLoopStepSoundPrefixGuided CanonAxOk dsAll (fun _ => ExtraInv) StInitMem KeepFrame KeepMeta
      S_declIn S_declOut rt pool st envPtr declsPtr hooks :=
  fun idx p ps d ds budSub bud oc lkenv env H F_used m Q _ _ _ hInv hSup hPol hLive hKm hMem hP =>
    hStep idx p ps d ds budSub bud oc lkenv env H F_used m Q hInv hSup hPol hLive hKm hMem hP

/-! ## 5. Master Inductive Loop Soundness (`sfDeclLoop_prefixGuided_sound`,
`sfDeclLoop_castB7_ext_sound`) -/

/-- **Master Prefix-Guided CastB7 Declaration-Loop Soundness (`sfDeclLoop_prefixGuided_sound`):**
threads `SfDeclLoopInvExt (PrefixInv idx)` + shadow `CastB8` budgets + non-vacuous
`SfStreamPolicyOnCastB` across `dsAll.drop idx`, delivering at loop exit:
- `SfDeclLoopInvExt (PrefixInv dsAll.length)` (exact terminal prefix index `dsAll.length`!),
- `WFStd3CastB7` consistency (`wfStd3CastB7_consistent`), AND
- automatic `CastB8` projection `SfStreamSoundCastB8` (via `wfStd3CastB7_to_wfStd3CastB8`)! -/
theorem sfDeclLoop_prefixGuided_sound {CanonAxOk : LkAxiomVal → Prop}
    {dsAll : List LkDecl}
    {PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {KeepFrame KeepMeta : Mem 64 → Prop}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut)
    {rt pool st envPtr declsPtr hooks : BitVec 64}
    (hStep : SfLoopStepSoundPrefixGuided CanonAxOk dsAll PrefixInv StInitMem KeepFrame KeepMeta
      S_declIn S_declOut rt pool st envPtr declsPtr hooks) :
    ∀ (idx : Nat) (dsP ptrs : List (BitVec 64)) (ds : List LkDecl)
      (budSub7 bud7 budSub8 bud8 : VBudget)
      (oc0 : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (lkenv0 : LkEnv) (env0 : Spec.VEnv) (H0 : LkHeapMap)
      (F_used : Mem 64 → Prop) (m : Mem 64) (Q : Post [i32]),
      idx ≤ dsAll.length →
      dsAll.drop idx = ds →
      dsP.length = ds.length →
      (∀ d ∈ ds, SfSupportedDecl d) →
      budSub7.LE budSub8 →
      bud7.LE bud8 →
      WFStd3CastB (fun k => k ≤ 8) budSub8 bud8 env0 oc0 →
      SfStreamPolicyOnCastB CanonAxOk budSub8 bud8 oc0 lkenv0 env0 ds →
      SfDeclLoopInvExt (PrefixInv idx) rt envPtr budSub7 bud7 oc0 lkenv0 env0 H0 m →
      SfDeclsLiveIn ptrs ds H0 →
      KeepMeta m →
      (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv0 ⋆
       StInitMem st rt pool envPtr ⋆
       SfDeclsArrayMem declsPtr idx ptrs ⋆
       KeepFrame ⋆ F_used) m →
      lkSfDeclLoopSpec S_declIn rt pool st declsPtr hooks idx dsP m Q →
      lkSfDeclLoopSpec S_declOut rt pool st declsPtr hooks idx dsP m
        (fun (rc, ()) m' =>
          Q (rc, ()) m' ∧
          (rc = 0#32 →
            ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
              (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap) (F_end : Mem 64 → Prop),
              SfDeclLoopInvExt (PrefixInv dsAll.length) rt envPtr budSub' bud' oc' lkenv' env'
                H' m' ∧
              KeepMeta m' ∧
              (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
               StInitMem st rt pool envPtr ⋆ KeepFrame ⋆ F_end) m' ∧
              env0.LE env' ∧
              (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
                ¬ ∃ t, HasTypeCastB InBound8 bud' env' oc' 0 (fun _ => 0) [] t
                  (.const stdFalseName [])) ∧
              SfStreamSoundCastB8))
  | idx, [], ptrs, ds, budSub7, bud7, _, _, oc0, lkenv0, env0, H0, F_used, m, Q,
      hIdxLe, hDrop, hlen, _, _, _, _, _, hInv, hLive, hMeta, hMem, hPre => by
    cases ds with
    | cons _ _ => simp at hlen
    | nil =>
      cases ptrs with
      | cons _ _ => exact absurd hLive.1 (by simp)
      | nil =>
        have hIdxEq : idx = dsAll.length := by
          have hge : dsAll.length ≤ idx := by
            have := congrArg List.length hDrop; simp at this; omega
          omega
        subst hIdxEq
        dsimp only [lkSfDeclLoopSpec] at hPre ⊢
        refine ⟨hPre, fun _ => ⟨budSub7, bud7, oc0, lkenv0, env0, H0,
          SfDeclsArrayMem declsPtr dsAll.length [] ⋆ F_used, hInv, hMeta, by fperm hMem,
          Spec.VEnv.le_refl _, fun hF => sfDeclLoopInvExt_consistent_bounded7 hInv hF,
          sfStreamSoundCastB7Ext_to_castB8 (sfDeclLoopInvExt_to_streamSoundCastB7Ext hInv)⟩⟩
  | idx, p0 :: restP, ptrs, ds, budSub7, bud7, budSub8, bud8, oc0, lkenv0, env0, H0, F_used, m, Q,
      hIdxLe, hDrop, hlen, hSup, hSubLE, hBudLE, hwf8, hPol, hInv, hLive, hMeta, hMem, hPre => by
    cases ds with
    | nil => simp at hlen
    | cons d restD =>
      cases ptrs with
      | nil => exact absurd hLive.1 (by simp)
      | cons p restPtr =>
        dsimp only [lkSfDeclLoopSpec] at hPre ⊢
        rcases hPre with ⟨⟨Rp, hmCell⟩, hStepPre⟩
        have hEqP : p0 = p := by
          have t1 : (SfDeclsArrayMem declsPtr idx (p :: restPtr) ⋆
              (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv0 ⋆
               StInitMem st rt pool envPtr ⋆ KeepFrame ⋆ F_used)) m := by fperm hMem
          have t2 := sep_mono (P' := cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆
              SfDeclsArrayMem declsPtr (idx + 1) restPtr)
            (fun _ ha => sfDeclsArrayMem_cons_split ha) t1
          have h1 := loadVal_cell64 hmCell
          have h2 := loadVal_cell64 (by fperm t2 : (cell64 (declsPtr + BitVec.ofNat 64 (idx * 8))
            p ⋆ _) m)
          rw [h1] at h2; exact Option.some.inj h2
        subst hEqP
        have hIdxLt : idx < dsAll.length := by
          have := congrArg List.length hDrop; simp at this; omega
        have hGetIdx : dsAll[idx]? = some d := by
          have h1 := List.drop_eq_getElem_cons hIdxLt
          rw [hDrop] at h1; injection h1 with hdEq _
          rw [List.getElem?_eq_getElem hIdxLt, hdEq]
        have hDropNext : dsAll.drop (idx + 1) = restD := by
          have h1 := List.drop_eq_getElem_cons hIdxLt
          rw [hDrop] at h1; injection h1 with _ htail; exact htail.symm
        refine ⟨⟨Rp, hmCell⟩, ?_⟩
        have hPolD := hPol.1 hwf8 (hInv.2.1.to_trEnvCastB8 hwf8) hInv.2.2.1
        have hStepOut := hStep idx p0 restPtr d restD budSub7 bud7 oc0 lkenv0 env0 H0 F_used m _
          hIdxLt hDrop hGetIdx hInv (hSup d List.mem_cons_self) hPolD hLive hMeta hMem hStepPre
        refine hOutM _ _ _ _ _ _ hStepOut fun ⟨rc, ⟨⟩⟩ m1 ⟨hNext, hRes1⟩ => ?_
        dsimp only at hNext ⊢
        by_cases hrc : rc ≠ 0#32
        · rw [ite_eq_left hrc] at hNext ⊢; exact ⟨hNext, fun h0 => absurd h0 hrc⟩
        · rw [ite_eq_right hrc] at hNext ⊢
          have hrc0 : rc = 0#32 := Decidable.of_not_not hrc
          obtain ⟨budSub7', bud7', oc1, lkenv1, env1, H1, F1, hInv1, hMeta1, hLe1, hOut7, hLive1,
            hMem1⟩ := hRes1 hrc0
          obtain ⟨budSub8', bud8', hSubLE', hBudLE', hOut8⟩ :=
            declAddOutcomeCastB7_to_castB8 hwf8 hSubLE hBudLE hOut7
          have hih := sfDeclLoop_prefixGuided_sound hOutM hStep (idx + 1) restP restPtr restD
            budSub7' bud7' budSub8' bud8' oc1 lkenv1 env1 H1 F1 m1 Q
            hIdxLt hDropNext (by simpa using hlen)
            (fun x hx => hSup x (List.mem_cons_of_mem _ hx))
            hSubLE' hBudLE' hOut8.1
            (hPol.2 budSub8' bud8' oc1 lkenv1 env1 hOut8)
            hInv1 hLive1 hMeta1 hMem1 hNext
          refine lkSfDeclLoopSpec_mono hOutM hih fun ⟨rcF, ⟨⟩⟩ mF ⟨hqF, hResF⟩ =>
            ⟨hqF, fun hrcF => ?_⟩
          obtain ⟨budSubF, budF, ocF, lkenvF, envF, HF, F_end, hInvF, hMetaF, hCoreF, hLeF,
            hConsF, hSound8⟩ := hResF hrcF
          exact ⟨budSubF, budF, ocF, lkenvF, envF, HF, F_end, hInvF, hMetaF, hCoreF,
            Spec.VEnv.le_trans hLe1 hLeF, hConsF, hSound8⟩

/-- **Master Universal CastB7 + `ExtraInv` Declaration-Loop Soundness
(`sfDeclLoop_castB7_ext_sound`):**
threads ANY `ExtraInv` (e.g., `SfMetaIndState7 ∧ GEnvModel`) inductively across an arbitrary
declaration list `ds` starting at any index `idx`, projecting at loop exit into BOTH
`SfDeclLoopInvExt ExtraInv` (with `WFStd3CastB7` consistency) AND `SfStreamSoundCastB8`! -/
theorem sfDeclLoop_castB7_ext_sound {CanonAxOk : LkAxiomVal → Prop}
    {ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {KeepFrame KeepMeta : Mem 64 → Prop}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut)
    {rt pool st envPtr declsPtr hooks : BitVec 64}
    (hStep : SfLoopStepSoundCastB7Step CanonAxOk ExtraInv StInitMem KeepFrame KeepMeta
      S_declIn S_declOut rt pool st envPtr declsPtr hooks)
    {idx : Nat} {dsP ptrs : List (BitVec 64)} {ds : List LkDecl}
    {budSub7 bud7 budSub8 bud8 : VBudget}
    {oc0 : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv0 : LkEnv} {env0 : Spec.VEnv} {H0 : LkHeapMap}
    {F_used : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hlen : dsP.length = ds.length)
    (hSup : ∀ d ∈ ds, SfSupportedDecl d)
    (hSubLE : budSub7.LE budSub8)
    (hBudLE : bud7.LE bud8)
    (hwf8 : WFStd3CastB (fun k => k ≤ 8) budSub8 bud8 env0 oc0)
    (hPol : SfStreamPolicyOnCastB CanonAxOk budSub8 bud8 oc0 lkenv0 env0 ds)
    (hInv : SfDeclLoopInvExt ExtraInv rt envPtr budSub7 bud7 oc0 lkenv0 env0 H0 m)
    (hLive : SfDeclsLiveIn ptrs ds H0)
    (hMeta : KeepMeta m)
    (hMem : (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv0 ⋆
      StInitMem st rt pool envPtr ⋆
      SfDeclsArrayMem declsPtr idx ptrs ⋆
      KeepFrame ⋆ F_used) m)
    (hPre : lkSfDeclLoopSpec S_declIn rt pool st declsPtr hooks idx dsP m Q) :
    lkSfDeclLoopSpec S_declOut rt pool st declsPtr hooks idx dsP m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap) (F_end : Mem 64 → Prop),
            SfDeclLoopInvExt ExtraInv rt envPtr budSub' bud' oc' lkenv' env' H' m' ∧
            KeepMeta m' ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
             StInitMem st rt pool envPtr ⋆ KeepFrame ⋆ F_end) m' ∧
            env0.LE env' ∧
            (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
              ¬ ∃ t, HasTypeCastB InBound8 bud' env' oc' 0 (fun _ => 0) [] t
                (.const stdFalseName [])) ∧
            SfStreamSoundCastB8)) :=
  let dsAll : List LkDecl := List.replicate idx .quotDecl ++ ds
  sfDeclLoop_prefixGuided_sound (dsAll := dsAll) (PrefixInv := fun _ => ExtraInv) hOutM
    (sfLoopStepSoundCastB7Step_to_prefixGuided hStep) idx dsP ptrs ds budSub7 bud7 budSub8 bud8
    oc0 lkenv0 env0 H0 F_used m Q (by simp [dsAll]) (by simp [dsAll]) hlen hSup hSubLE hBudLE
    hwf8 hPol hInv hLive hMeta hMem hPre

/-! ## 6. Canonical `SfDeclLoopInvCastB7` (`SfMetaIndState7 ∧ GEnvInv`) & NativePost Projections -/

/-- **Canonical Wave-E6 Rich Loop Invariant (`SfDeclLoopInvCastB7`):**
carries `WFStd3CastB7 ∧ TrEnvCastB7 ∧ EnvFreshAligned ∧ Spec.VEnv.empty.LE ∧ LkLiveHeapInv ∧
SfLiveEnvMem ∧ SfMetaIndState7 ∧ GEnvInv` parameterized cleanly over an arbitrary inductive
`GEnvInv` step invariant! -/
@[expose] def SfDeclLoopInvCastB7
    (GEnvInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop)
    (rt envPtr : BitVec 64)
    (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (env : Spec.VEnv) (H : LkHeapMap) (m : Mem 64) : Prop :=
  SfDeclLoopInvExt (SfMetaInd7GEnvExtraInv GEnvInv) rt envPtr budSub bud oc lkenv env H m

theorem sfDeclLoopInvCastB7_empty
    {GEnvInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {rt envPtr : BitVec 64} {H : LkHeapMap} {F : Mem 64 → Prop} {m0 : Mem 64}
    (hG0 : GEnvInv VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty)
    (hm0 : (LkLiveHeapInvCore rt H ⋆ lkEnvLiveMem H envPtr {} ⋆ F) m0) :
    SfDeclLoopInvCastB7 GEnvInv rt envPtr VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False)
      {} Spec.VEnv.empty H m0 :=
  sfDeclLoopInvExt_empty (sfMetaInd7GEnvExtraInv_empty hG0) hm0

theorem sfDeclLoopInvCastB7_to_castB8
    {GEnvInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {rt envPtr : BitVec 64} {budSub7 bud7 : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H : LkHeapMap} {m : Mem 64}
    (h : SfDeclLoopInvCastB7 GEnvInv rt envPtr budSub7 bud7 oc lkenv env H m) :
    ∃ budSub8 bud8 : VBudget,
      budSub7.LE budSub8 ∧ bud7.LE bud8 ∧
      SfDeclLoopInvCastB rt envPtr budSub8 bud8 oc lkenv env H m :=
  sfDeclLoopInvExt_to_castB8 h

theorem sfDeclLoopInvCastB7_to_metaIndState7
    {GEnvInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {rt envPtr : BitVec 64} {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H : LkHeapMap} {m : Mem 64}
    (h : SfDeclLoopInvCastB7 GEnvInv rt envPtr budSub bud oc lkenv env H m) :
    ∃ Msem : VName → List Nat → boundedHierarchy8.Val,
      SfMetaIndState7 budSub bud env oc lkenv Msem :=
  h.2.2.2.2.2.2.1

theorem sfDeclLoopInvCastB7_to_gEnvInv
    {GEnvInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {rt envPtr : BitVec 64} {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H : LkHeapMap} {m : Mem 64}
    (h : SfDeclLoopInvCastB7 GEnvInv rt envPtr budSub bud oc lkenv env H m) :
    GEnvInv budSub bud oc lkenv env :=
  h.2.2.2.2.2.2.2

/-- Stateless stream policy unconditionally implies step-indexed `SfStreamPolicyOnCastB`. -/
theorem sfStreamPolicyOnCastB_of_stateless {CanonAxOk : LkAxiomVal → Prop} :
    ∀ {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
      {lkenv : LkEnv} {env : Spec.VEnv} {ds : List LkDecl},
      (∀ d ∈ ds, ∀ env1 lkenv1, SfDeclPolicyOn CanonAxOk env1 lkenv1 d) →
      SfStreamPolicyOnCastB CanonAxOk budSub bud oc lkenv env ds
  | _, _, _, _, _, [], _ => trivial
  | _, _, _, _, _, d :: _, h =>
    ⟨fun _ _ _ => h d List.mem_cons_self _ _,
     fun _ _ _ _ _ _ =>
       sfStreamPolicyOnCastB_of_stateless (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

theorem sfUnivStepStreamPolicyOk_of_stateless {CanonAxOk : LkAxiomVal → Prop} {bs : List UInt8}
    (h : sfUnivStreamPolicyOk CanonAxOk bs) : sfUnivStepStreamPolicyOk CanonAxOk bs :=
  fun ds hDec => sfStreamPolicyOnCastB_of_stateless (h ds hDec)

/-- Non-vacuous `sfUnivStepNativePostCastB` unconditionally implies `sfUnivNativePostCastB`. -/
theorem sfUnivStepNativePostCastB_to_sfUnivNativePostCastB {CanonAxOk : LkAxiomVal → Prop}
    {ins : NativeInputs} {obs : NativeObs}
    (h : sfUnivStepNativePostCastB CanonAxOk ins obs) :
    sfUnivNativePostCastB CanonAxOk ins obs := by
  unfold sfUnivStepNativePostCastB at h
  unfold sfUnivNativePostCastB
  cases hget : ins[0]? with
  | none => trivial
  | some bs =>
    rw [hget] at h
    exact fun hStateless hrc0 => h (sfUnivStepStreamPolicyOk_of_stateless hStateless) hrc0

/-- Direct projection from `SfBytesSoundCastB7Ext` into `sfUnivStepNativePostCastB`. -/
theorem sfBytesSoundCastB7Ext_to_sfUnivStepNativePostCastB {CanonAxOk : LkAxiomVal → Prop}
    {ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {ins : NativeInputs} {obs : NativeObs}
    (h : ∀ bs, ins[0]? = some bs → sfUnivStepStreamPolicyOk CanonAxOk bs → obs.rc = 0#64 →
      SfBytesSoundCastB7Ext ExtraInv bs) :
    sfUnivStepNativePostCastB CanonAxOk ins obs := by
  unfold sfUnivStepNativePostCastB
  cases hget : ins[0]? with
  | none => trivial
  | some bs =>
    intro hPol hrc0
    obtain ⟨ds, hPure, budSub', bud', oc', lkenv', env', h1, h2, h3, h4, h5⟩ :=
      sfBytesSoundCastB7Ext_to_castB8 (h bs hget hPol hrc0)
    exact ⟨ds, budSub', bud', oc', lkenv', env', hPure, h1, h2, h3, h4, h5⟩

/-- Direct projection from `SfBytesSoundCastB7Ext` into `sfUnivNativePostCastB`. -/
theorem sfBytesSoundCastB7Ext_to_sfUnivNativePostCastB {CanonAxOk : LkAxiomVal → Prop}
    {ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {ins : NativeInputs} {obs : NativeObs}
    (h : ∀ bs, ins[0]? = some bs → sfUnivStepStreamPolicyOk CanonAxOk bs → obs.rc = 0#64 →
      SfBytesSoundCastB7Ext ExtraInv bs) :
    sfUnivNativePostCastB CanonAxOk ins obs :=
  sfUnivStepNativePostCastB_to_sfUnivNativePostCastB
    (sfBytesSoundCastB7Ext_to_sfUnivStepNativePostCastB h)

end

/-! ## 7. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 ocExtend
#assert_std3 ocExtend_eq_of_not_induct
#assert_std3 TrEnvCastB7
#assert_std3 trEnvCastB7_empty
#assert_std3 sfMetaIndState7_to_trEnvCastB7
#assert_std3 TrEnvCastB7.to_trEnvCastB8
#assert_std3 DeclAddOutcomeCastB7
#assert_std3 addDeclCastB7_to_castB8
#assert_std3 declAddOutcomeCastB7_to_castB8
#assert_std3 SfDeclLoopInvExt
#assert_std3 sfDeclLoopInvExt_empty
#assert_std3 sfDeclLoopInvExt_consistent_bounded7
#assert_std3 sfDeclLoopInvExt_to_castB8
#assert_std3 SfStreamSoundCastB7Ext
#assert_std3 sfDeclLoopInvExt_to_streamSoundCastB7Ext
#assert_std3 sfStreamSoundCastB7Ext_to_castB8
#assert_std3 SfBytesSoundCastB7Ext
#assert_std3 sfBytesSoundCastB7Ext_to_castB8
#assert_std3 SfMetaInd7ExtraInv
#assert_std3 sfMetaInd7ExtraInv_empty
#assert_std3 SfGEnvModelExtraInv
#assert_std3 sfGEnvModelExtraInv_empty
#assert_std3 SfMetaInd7GEnvExtraInv
#assert_std3 sfMetaInd7GEnvExtraInv_empty
#assert_std3 SfLoopStepSoundCastB7Step
#assert_std3 SfLoopStepSoundPrefixGuided
#assert_std3 sfLoopStepSoundCastB7Step_to_prefixGuided
#assert_std3 sfDeclLoop_prefixGuided_sound
#assert_std3 sfDeclLoop_castB7_ext_sound
#assert_std3 SfDeclLoopInvCastB7
#assert_std3 sfDeclLoopInvCastB7_empty
#assert_std3 sfDeclLoopInvCastB7_to_castB8
#assert_std3 sfDeclLoopInvCastB7_to_metaIndState7
#assert_std3 sfDeclLoopInvCastB7_to_gEnvInv
#assert_std3 sfStreamPolicyOnCastB_of_stateless
#assert_std3 sfUnivStepStreamPolicyOk_of_stateless
#assert_std3 sfUnivStepNativePostCastB_to_sfUnivNativePostCastB
#assert_std3 sfBytesSoundCastB7Ext_to_sfUnivStepNativePostCastB
#assert_std3 sfBytesSoundCastB7Ext_to_sfUnivNativePostCastB

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Base
