/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngCore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage13SemTc
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage13SemProps
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargeL1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs TC Engine Closure — Shard 2: Stage-3 Non-Inductive Environment Lifting & Sort-6 Bridge
  (`SingleFile/UnivV2IndObsTcEngEnv`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **`v2IndTcEng_empty_envOk`:** unconditional `v2IndTcEngEnvOk VBudget.empty Spec.VEnv.empty {}`
   for empty starting environments!
2. **`v2IndTcEng_trExprS_to_trExprCastB_noLet`:** converts any `.letE`-free, `.proj`-free `TrExprS`
   derivation straight into 19-rule `TrExprCastB (fun k => k ≤ 8)`!
3. **`v2IndTcEng_stage3_envOk`:** unconditionally lifts `v2IndTcEngEnvOk budSub env lkenv` onto
   Stage 3's temporary environment `(addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps'),
   vd0.addIndTypes env, lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps', lkIt.type⟩, false⟩))` via
   `v2ni_addAx` + `v2Obs_tcCastMeta_stage3_of_gEnvIndState`!
4. **`v2IndTcEng_sort6_of_levelsBound`:** derives `v2Sort6Bound lps v eE` (and `v2Sort7Type` /
   `v2Sort7OrBareSort`) directly from `LkExprLevelsBound` + `HasTypeCastB` + `hBud3Const`!
-/

set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsTcEngEnv leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngEnv

open Core.Spec Core.Expr Core.Name Core.Level
open Env.Spec Env.Decl Env.InductiveCicBridge Env.DeclCicBridge
open _root_.LeanQbe.T.Examples.LeanKernel.Spec
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.Model
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open UnivTcFullCicBase
open UnivTcInferCastBWpBase (TrExprCastB)
open UnivGEnvIndBase (GEnvIndState gEnvIndState_empty)
open UnivMetaCrNormEnc (isDefEqB_levelWF isDefEqB_closedN)
open UnivMetaCrNormSoundBase (CtxLevelWF isDefEqB_levelWF_type)
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivV2SimpleIndExtractTop (v2Stage1CheckOk)
open UnivV2IndObsStage13SemTc (v2Obs_tcCastMeta_of_gEnvIndState
  v2Obs_tcCastMeta_stage3_of_gEnvIndState)
open UnivV2IndObsStage13SemProps (v2Obs_okInd1 v2Obs_noStructProj
  v2Obs_not_trProj_of_noStructProj)
open UnivV2IndObsFieldBridgeWhnfCore (v2ObsExprNoLet)
open UnivV2IndObsWireBase (v2ObsWire_envNoLet_setConst_ax)
open UnivV2TcTriadCloseInv (tcBound8Expr tcOkVal3 v2TcEnvNoKernelHookShadow
  v2TcLkEnvNonIndBound8 v2TcKernelHookRoots SfBudAll3DefEqOk vNameRootStr)
open UnivV2Tc4DischargeMeta (hasTypeCastB_usesOnlyDeclared)
open UnivV2Tc4DischargeMetaCr (V2NonIndGEnvState v2ni_empty v2ni_addAx)
open UnivV2Tc4Part2Meta (v2Sort6Bound v2Tc4_ctx_usesOnlyDeclared)
open UnivV2IndObsTcEngCore (v2IndTcEngEnvOk)

/-! ## 1. Pure Environment, Translation, & Sort-6 Helpers -/

private theorem env_lkenv_setConst_self {lkenv : LkEnv} {ci : LkConstInfo} :
    (lkenv.setConst ci).find? ci.name = some ci := by
  unfold LkEnv.find? LkEnv.setConst; simp

private theorem env_lkenv_setConst_ne {lkenv : LkEnv} {ci : LkConstInfo} {nm : LkName}
    (hne : nm ≠ ci.name) : (lkenv.setConst ci).find? nm = lkenv.find? nm := by
  unfold LkEnv.find? LkEnv.setConst
  simp only [List.find?_cons]
  have hbeq : (ci.name == nm) = false := beq_eq_false_iff_ne.mpr hne.symm
  simp only [hbeq]; congr 1
  generalize lkenv.constants = xs
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    by_cases hp : p.1 == ci.name
    · have hpeq : p.1 = ci.name := eq_of_beq hp
      have hne' : (p.1 == nm) = false := by rw [beq_eq_false_iff_ne, hpeq]; exact hne.symm
      simp only [List.filter_cons, List.find?_cons, bne, hp, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, hne']; exact ih
    · have hne' : (p.1 != ci.name) = true := by simp [bne, hp]
      simp only [List.filter_cons, hne', ↓reduceIte, List.find?_cons]
      by_cases hpm : p.1 == nm <;> simp [hpm, ih]

private theorem env_foralls_hasTypeB {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {resLvl : VLevel} (hCl : env.Closed) (hResWf : resLvl.WF U) (hRes8 : resLvl.eval v + 1 ≤ 8) :
    ∀ {Γ : List VExpr} {tele : List VExpr},
      CtxLevelWF U Γ →
      VTelescopeWFB (fun k => k ≤ 8) bud env U v Γ tele →
      ∃ u, u.WF U ∧ u.eval v ≤ 8 ∧
        HasTypeB (fun k => k ≤ 8) bud env U v Γ (VExpr.foralls tele (.sort resLvl)) (.sort u)
  | Γ, [], _, .nil =>
    ⟨.succ resLvl, hResWf, hRes8,
      .sortDF hResWf hResWf (VLevel.equiv_refl _) hRes8⟩
  | Γ, A :: rest, hΓWf, .cons (u := uA) hBuA hATy hRest => by
    have hAWf : A.LevelWF U := (isDefEqB_levelWF hCl hATy).1
    obtain ⟨uB, huBWf, huB8, hBTy⟩ := env_foralls_hasTypeB hCl hResWf hRes8 (.cons hΓWf hAWf) hRest
    have huAWf : uA.WF U := isDefEqB_levelWF_type (fun k => k ≤ 8) bud env U v hCl hΓWf hATy
    have hImaxLe : (VLevel.imax uA uB).eval v ≤ 8 := by
      simp only [VLevel.eval]
      split
      · exact Nat.zero_le 8
      · exact Nat.max_le.mpr ⟨hBuA, huB8⟩
    exact ⟨.imax uA uB, ⟨huAWf, huBWf⟩, hImaxLe,
      .forallEDF hBuA huB8 hATy hBTy⟩

private theorem env_teleWFB_to_WF {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat} :
    ∀ {Γ tele : List VExpr},
      VTelescopeWFB (fun k => k ≤ 8) bud env U v Γ tele → VTelescopeWF env U Γ tele
  | _, _, .nil => .nil
  | _, _, .cons _ hA hR => .cons (IsDefEqB.toIsDefEq hA) (env_teleWFB_to_WF hR)

private theorem env_foralls_exprWF {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {resLvl : VLevel} (hCl : env.Closed) (hResWf : resLvl.WF U) :
    ∀ {Γ tele : List VExpr},
      VTelescopeWFB (fun k => k ≤ 8) bud env U v Γ tele →
      (VExpr.foralls tele (.sort resLvl)).WF U Γ.length
  | _, [], .nil => ⟨hResWf, trivial⟩
  | Γ, A :: rest, .cons _ hA hRest => by
    have hA1 := (isDefEqB_levelWF hCl hA).1
    have hAc := (isDefEqB_closedN hCl hA).1
    have hR := env_foralls_exprWF hCl hResWf hRest
    exact ⟨⟨hA1, hR.1⟩, ⟨hAc, hR.2⟩⟩

private theorem env_trExprS_noProj_lift {env env' : Spec.VEnv} {lkenv lkenv' : LkEnv}
    {lps : List LkName} (hNo : v2Obs_noStructProj lkenv) :
    ∀ {Δ e e'}, v2ObsExprNoLet e = true → TrExprS env lkenv lps Δ e e' →
      TrExprS env' lkenv' lps Δ e e' := by
  intro Δ e e' hNl h; induction h with
  | bvar h1 => exact .bvar h1
  | fvar h1 => exact .fvar h1
  | sort h1 => exact .sort h1
  | const h1 => exact .const h1
  | lit => exact .lit
  | app _ _ ih1 ih2 =>
    simp only [v2ObsExprNoLet, Bool.and_eq_true] at hNl; exact .app (ih1 hNl.1) (ih2 hNl.2)
  | lam _ _ ih1 ih2 =>
    simp only [v2ObsExprNoLet, Bool.and_eq_true] at hNl; exact .lam (ih1 hNl.1) (ih2 hNl.2)
  | forallE _ _ ih1 ih2 =>
    simp only [v2ObsExprNoLet, Bool.and_eq_true] at hNl; exact .forallE (ih1 hNl.1) (ih2 hNl.2)
  | letE _ _ _ _ _ _ _ _ => cases hNl
  | mdata _ ih => exact .mdata (ih hNl)
  | proj _ _ hp => exact False.elim (v2Obs_not_trProj_of_noStructProj hNo hp)

private theorem env_foralls_usesOnly {env : Spec.VEnv} {resLvl : VLevel} :
    ∀ (tele : List VExpr),
      (∀ A ∈ tele, A.hasConst (fun n => (env.constants n).isNone) = false) →
      (VExpr.foralls tele (.sort resLvl)).hasConst (fun n => (env.constants n).isNone) = false
  | [], _ => rfl
  | A :: rest, hall => by
    simp only [VExpr.foralls, List.foldr_cons, VExpr.hasConst, Bool.or_eq_false_iff]
    exact ⟨hall A List.mem_cons_self,
      env_foralls_usesOnly rest fun B hB => hall B (List.mem_cons_of_mem A hB)⟩

public section

/-- **Empty Environment `v2IndTcEngEnvOk` (`v2IndTcEng_empty_envOk`):**
unconditionally inhabits `v2IndTcEngEnvOk` on `(VBudget.empty, Spec.VEnv.empty, {})`! -/
theorem v2IndTcEng_empty_envOk :
    v2IndTcEngEnvOk VBudget.empty Spec.VEnv.empty ({} : LkEnv) := by
  have hS0 := gEnvIndState_empty boundedHierarchy8 VBudget.empty
  have hConst0 : DefEqsConstInvB VBudget.empty Spec.VEnv.empty := fun _ _ hd => False.elim hd
  refine ⟨fun _ _ hf => by simp [LkEnv.find?] at hf,
    fun _ _ hf => by simp [LkEnv.findDefn?, LkEnv.find?] at hf,
    v2Obs_tcCastMeta_of_gEnvIndState hS0 hConst0, hConst0,
    v2ni_empty boundedHierarchy8 VBudget.empty,
    ⟨fun _ hd => False.elim hd, fun _ _ _ _ _ hd => False.elim hd,
     fun hd => False.elim hd, fun hd => False.elim hd⟩,
    fun _ _ h => False.elim h, fun _ _ h => False.elim h,
    ⟨fun _ _ hc => by simp [Spec.VEnv.empty] at hc, fun _ hd => False.elim hd⟩,
    ⟨fun _ h => absurd rfl h, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩,
    fun _ _ hf => by simp [LkEnv.find?] at hf, rfl,
    fun _ _ hf => by simp [LkEnv.find?] at hf⟩

/-- Any `.letE`-free, `.proj`-free `TrExprS` derivation upgrades directly into 19-rule
`TrExprCastB (fun k => k ≤ 8)`! -/
theorem v2IndTcEng_trExprS_to_trExprCastB_noLet {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} (hNo : v2Obs_noStructProj lkenv) :
    ∀ {Δ : VLCtx} {e : LkExpr} {e' : VExpr},
      v2ObsExprNoLet e = true →
      TrExprS env lkenv lps Δ e e' →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ e e' := by
  intro Δ e e' hNl hTr
  induction hTr with
  | bvar h => exact .bvar h
  | fvar h => exact .fvar h
  | sort h => exact .sort h
  | const h => exact .const h
  | lit => exact .lit
  | app _ _ ihf iha =>
    simp only [v2ObsExprNoLet, Bool.and_eq_true] at hNl
    exact .app (ihf hNl.1) (iha hNl.2)
  | lam _ _ ihd ihb =>
    simp only [v2ObsExprNoLet, Bool.and_eq_true] at hNl
    exact .lam (ihd hNl.1) (ihb hNl.2)
  | forallE _ _ ihd ihb =>
    simp only [v2ObsExprNoLet, Bool.and_eq_true] at hNl
    exact .forallE (ihd hNl.1) (ihb hNl.2)
  | letE _ _ _ _ _ _ _ _ => cases hNl
  | mdata _ ih => exact .mdata (ih hNl)
  | proj _ _ hp => exact False.elim (v2Obs_not_trProj_of_noStructProj hNo hp)

/-- **Stage-3 Temporary Non-Inductive Environment Lift (`v2IndTcEng_stage3_envOk`):**
unconditionally lifts `v2IndTcEngEnvOk budSub env lkenv` onto Stage 3's temporary environment
`(addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps'), vd0.addIndTypes env,
lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps', lkIt.type⟩, false⟩))` via `v2ni_addAx` +
`v2Obs_tcCastMeta_stage3_of_gEnvIndState`! -/
theorem v2IndTcEng_stage3_envOk {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr}
    {resLvl : VLevel} {isKB hasLEB : Bool}
    (hEnv : v2IndTcEngEnvOk budSub env lkenv)
    (S : GEnvIndState boundedHierarchy8 budSub env)
    (hFresh : EnvFreshAligned lkenv env)
    (hNoShInd :
      (match vNameRootStr (lkNameToVName lkIt.name) with
       | none => True | some r => r ∉ v2TcKernelHookRoots) ∧
      lkNameToVName lkIt.name ≠ vNameQuot ∧ lkNameToVName lkIt.name ≠ vNameQuotMk ∧
      lkNameToVName lkIt.name ≠ vNameQuotLift ∧ lkNameToVName lkIt.name ≠ vNameQuotInd)
    (hLpsNd : lps.Nodup)
    (h1 : v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl
      (v2Obs_okInd1 lps))
    (hTrIt : TrExprS env lkenv lps .empty lkIt.type
      (VExpr.foralls (params ++ indices) (.sort resLvl)))
    (hB8It : tcBound8Expr lkIt.type = true ∧ lkExprLC lkIt.type ∧ v2ObsExprNoLet lkIt.type = true)
    (hRes8 : ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      resLvl.eval (fun i => us.getD i 0) + 1 ≤ 8) :
    let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
    let vd0 : VInductDecl :=
      { uvars := lps.length, params := params, types := [vIt0], level := resLvl
      , largeElim := hasLEB, isK := isKB }
    v2IndTcEngEnvOk (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps))
      (vd0.addIndTypes env) (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) := by
  intro vIt0 vd0
  let envInd := vd0.addIndTypes env
  let budInd := addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)
  let axCi : LkConstInfo := .axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩
  let lkenvTmp := lkenv.setConst axCi
  obtain ⟨hConstsTr, hDefnsTr, _, hConst, hSt, hBudDe, hBud3C, hBud3D, hUses, hNoSh, hLkNi,
    hQi0, hEnvNl⟩ := hEnv
  have hNoStruct : v2Obs_noStructProj lkenv := fun nm iv hf =>
    False.elim (hLkNi nm (.inductInfo iv) hf)
  have hNoStructTmp : v2Obs_noStructProj lkenvTmp := by
    intro nm iv hf
    by_cases hEq : nm = lkIt.name
    · rw [hEq] at hf; change (lkenv.setConst axCi).find? axCi.name = _ at hf
      rw [env_lkenv_setConst_self] at hf; dsimp only [axCi] at hf; cases hf
    · rw [env_lkenv_setConst_ne hEq] at hf; exact hNoStruct nm iv hf
  have hEnvFresh : env.constants (lkNameToVName lkIt.name) = none := hFresh lkIt.name h1.2.2.1
  have hEnvIndEq : envInd =
      env.addConstRaw (lkNameToVName lkIt.name)
        ⟨lps.length, VExpr.foralls (params ++ indices) (.sort resLvl)⟩ := rfl
  have hEnvLe : env.LE envInd := hEnvIndEq ▸ Spec.VEnv.le_addConstRaw hEnvFresh
  have hNoProj : ∀ {Δ e e'}, v2ObsExprNoLet e = true → TrExprS env lkenv lps Δ e e' →
      TrExprS envInd lkenvTmp lps Δ e e' := fun hNl h =>
    env_trExprS_noProj_lift hNoStruct hNl h
  have hNoProjAny : ∀ {ps Δ e e'}, v2ObsExprNoLet e = true → TrExprS env lkenv ps Δ e e' →
      TrExprS envInd lkenvTmp ps Δ e e' := fun hNl h =>
    env_trExprS_noProj_lift hNoStruct hNl h
  have hBudOldC : ∀ c ci us, env.constants c = some ci →
      (budInd.okConst c us ↔ budSub.okConst c us) := fun c ci us hc => by
    have hne : c ≠ lkNameToVName lkIt.name := fun h => by rw [h, hEnvFresh] at hc; cases hc
    simp [budInd, addIndTypesBudget, vd0, vIt0, VInductDecl.indNames, hne]
  have hBudOldD : ∀ df us, env.defeqs df →
      (budInd.okDefEq df us ↔ budSub.okDefEq df us) := fun _ _ _ => Iff.rfl
  have h1_ := h1
  obtain ⟨⟨us0, hus0L, hus0Ok⟩, hResWf, _, _, _, hTeleAll⟩ := h1_
  obtain ⟨_, hParWF0, hIdxWF0⟩ := hTeleAll us0 hus0L hus0Ok
  have hFullTele0 := vTelescopeWFB_append hParWF0 (by simpa using hIdxWF0)
  have hTyWF : (VExpr.foralls (params ++ indices) (.sort resLvl)).WF lps.length 0 :=
    env_foralls_exprWF hSt.1 hResWf hFullTele0
  have hTyUses : (VExpr.foralls (params ++ indices) (.sort resLvl)).hasConst
      (fun n => (env.constants n).isNone) = false :=
    env_foralls_usesOnly (params ++ indices)
      (vTelescopeWF_usesOnlyDeclared hUses (fun _ h => by cases h) (env_teleWFB_to_WF hFullTele0))
  have hStInd : V2NonIndGEnvState boundedHierarchy8 budInd envInd := by
    rw [hEnvIndEq]
    refine v2ni_addAx boundedHierarchy8 hSt hEnvFresh hTyWF hTyUses hBudOldC hBudOldD
      fun us hlen hok => ?_
    have hok1 : v2Obs_okInd1 lps us := by
      simpa [budInd, addIndTypesBudget, vd0, vIt0, VInductDecl.indNames] using hok
    obtain ⟨_, hPar, hIdx⟩ := hTeleAll us hlen hok1
    exact env_foralls_hasTypeB hSt.1 hResWf (hRes8 us hlen hok1) .nil
      (vTelescopeWFB_append hPar (by simpa using hIdx))
  have hMeta3 := v2Obs_tcCastMeta_stage3_of_gEnvIndState (lkenv := lkenv) (lps := lps)
    (lkIt := lkIt) (params := params) (indices := indices) (resLvl := resLvl)
    (okInd := v2Obs_okInd1 lps) (isKB := isKB) (hasLEB := hasLEB) S hConst hFresh h1
  have hDefEqSame : ∀ df, envInd.defeqs df → env.defeqs df := fun _ hd => hd
  have hConstInd : DefEqsConstInvB budInd envInd := by
    intro df us hd hlen hok
    have h0 := hConst df us (hDefEqSame df hd) hlen hok
    have hLift : ∀ {c : VName} {ls0 : List VLevel},
        (∃ ci, env.constants c = some ci ∧ ls0.length = ci.uvars ∧
          budSub.okConst c (ls0.map (VLevel.eval (fun i => us.getD i 0)))) →
        ∃ ci, envInd.constants c = some ci ∧ ls0.length = ci.uvars ∧
          budInd.okConst c (ls0.map (VLevel.eval (fun i => us.getD i 0))) := by
      rintro c ls0 ⟨ci, hc, hls, hokc⟩
      have hne : c ≠ lkNameToVName lkIt.name := fun h => by rw [h, hEnvFresh] at hc; cases hc
      exact ⟨ci, by simpa [envInd, hEnvIndEq, Spec.VEnv.addConstRaw, hne] using hc, hls,
        (hBudOldC c ci _ hc).mpr hokc⟩
    exact ⟨fun c ls0 hl => hLift (h0.1 c ls0 hl), fun c ls0 hr => hLift (h0.2 c ls0 hr)⟩
  have hConstsTrInd : ∀ nm ci, lkenvTmp.find? nm = some ci →
      ∃ vc : VConstant, envInd.constants (lkNameToVName nm) = some vc ∧
        ci.toConstantVal.levelParams.Nodup ∧
        vc.uvars = ci.toConstantVal.levelParams.length ∧
        TrExprS envInd lkenvTmp ci.toConstantVal.levelParams .empty ci.toConstantVal.type vc.type ∧
        ∀ v : Nat → Nat, (∀ i, v i ≤ 3) →
          TrExprCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp
            ci.toConstantVal.levelParams v .empty ci.toConstantVal.type vc.type := by
    intro nm ci hf
    by_cases hEq : nm = lkIt.name
    · subst hEq; change (lkenv.setConst axCi).find? axCi.name = some ci at hf
      rw [env_lkenv_setConst_self] at hf; injection hf with hci; subst hci
      have hTrTmp := hNoProj hB8It.2.2 hTrIt
      exact ⟨⟨lps.length, VExpr.foralls (params ++ indices) (.sort resLvl)⟩,
        by simp [envInd, hEnvIndEq, Spec.VEnv.addConstRaw], hLpsNd, rfl, hTrTmp,
        fun v _ => v2IndTcEng_trExprS_to_trExprCastB_noLet hNoStructTmp hB8It.2.2 hTrTmp⟩
    · rw [env_lkenv_setConst_ne hEq] at hf
      obtain ⟨vc, hvc, hnd, huv, htrS, _⟩ := hConstsTr nm ci hf
      have hNlCi : v2ObsExprNoLet ci.toConstantVal.type = true := by
        have h0 := hEnvNl nm ci hf
        cases ci with
        | axInfo _ | quotInfo _ | inductInfo _ | ctorInfo _ => exact h0
        | defnInfo _ | thmInfo _ | opaqueInfo _ | recInfo _ =>
          simp only [UnivV2IndObsWireBase.v2ObsConstInfoNoLet, Bool.and_eq_true] at h0; exact h0.1
      have hTrTmp := hNoProjAny hNlCi htrS
      exact ⟨vc, hEnvLe.1 _ _ hvc, hnd, huv, hTrTmp,
        fun v _ => v2IndTcEng_trExprS_to_trExprCastB_noLet hNoStructTmp hNlCi hTrTmp⟩
  have hDefnsTrInd : ∀ nm dv, lkenvTmp.findDefn? nm = some dv → dv.safety = .safeDef →
      ∃ (vc : VConstant) (val' : VExpr),
        envInd.constants (lkNameToVName nm) = some vc ∧
        TrExprS envInd lkenvTmp dv.toConstantVal.levelParams .empty dv.value val' ∧
        envInd.defeqs ⟨vc.uvars, .const (lkNameToVName nm) (VLevel.params vc.uvars),
          val', vc.type⟩ ∧
        ∀ v : Nat → Nat, (∀ i, v i ≤ 3) →
          TrExprCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp
            dv.toConstantVal.levelParams v .empty dv.value val' := by
    intro nm dv hfd hsafe
    unfold LkEnv.findDefn? at hfd
    cases hEqFind : lkenvTmp.find? nm with
    | none => rw [hEqFind] at hfd; cases hfd
    | some ci =>
      rw [hEqFind] at hfd
      cases ci with
      | defnInfo dv0 =>
        injection hfd with hdv; subst hdv
        have hne : nm ≠ lkIt.name := fun h => by
          subst h; change (lkenv.setConst axCi).find? axCi.name = _ at hEqFind
          rw [env_lkenv_setConst_self] at hEqFind; dsimp only [axCi] at hEqFind; cases hEqFind
        rw [env_lkenv_setConst_ne hne] at hEqFind
        have hfd0 : lkenv.findDefn? nm = some dv0 := by simp [LkEnv.findDefn?, hEqFind]
        obtain ⟨vc, val', hvc, htrVal, hdefeq, _⟩ := hDefnsTr nm dv0 hfd0 hsafe
        have hNlVal : v2ObsExprNoLet dv0.value = true := by
          have h0 := hEnvNl nm (.defnInfo dv0) hEqFind
          simp only [UnivV2IndObsWireBase.v2ObsConstInfoNoLet, Bool.and_eq_true] at h0; exact h0.2
        have hTrValTmp := hNoProjAny hNlVal htrVal
        exact ⟨vc, val', hEnvLe.1 _ _ hvc, hTrValTmp, hdefeq,
          fun v _ => v2IndTcEng_trExprS_to_trExprCastB_noLet hNoStructTmp hNlVal hTrValTmp⟩
      | axInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | ctorInfo _ | recInfo _ =>
        cases hfd
  have hBudDeInd : SfBudAll3DefEqOk budInd envInd := by
    refine ⟨fun df hd us hl h3 => hBudDe.1 df hd us hl h3,
      fun nm uv val ty us hd hok => ?_,
      fun hd u w hu hw => hBudDe.2.2.1 hd u w hu hw,
      fun hd u hu => hBudDe.2.2.2 hd u hu⟩
    have hLhsUse := (hUses.2 _ hd).1
    have hNe : nm ≠ lkNameToVName lkIt.name := fun hEq => by
      subst hEq; simp [VExpr.hasConst, hEnvFresh] at hLhsUse
    have hok0 : budSub.okConst nm us := by
      simpa [budInd, addIndTypesBudget, vd0, vIt0, VInductDecl.indNames, hNe] using hok
    exact hBudDe.2.1 nm uv val ty us hd hok0
  have hBud3CInd : ∀ c ws, budInd.okConst c ws → tcOkVal3 ws := by
    intro c ws hok
    by_cases hEq : c = lkNameToVName lkIt.name
    · subst hEq
      have h1' : v2Obs_okInd1 lps ws := by
        simpa [budInd, addIndTypesBudget, vd0, vIt0, VInductDecl.indNames] using hok
      intro x hx; rw [h1', List.mem_replicate] at hx; rw [hx.2]; decide
    · exact hBud3C c ws (by
        simpa [budInd, addIndTypesBudget, vd0, vIt0, VInductDecl.indNames, hEq] using hok)
  have hNoShTmp : v2TcEnvNoKernelHookShadow lkenvTmp envInd := by
    have hNeC : ∀ q, q ≠ lkNameToVName lkIt.name → envInd.constants q = env.constants q :=
      fun q hq => by simp [envInd, hEnvIndEq, Spec.VEnv.addConstRaw, hq]
    have hQ0 : env.constants vNameQuot = none :=
      hNoSh.2.1.resolve_right fun h => by rw [hQi0] at h; cases h.1
    have hQ1 : env.constants vNameQuotMk = none :=
      hNoSh.2.2.1.resolve_right fun h => by rw [hQi0] at h; cases h.1
    have hQ2 : env.constants vNameQuotLift = none :=
      hNoSh.2.2.2.1.resolve_right fun h => by rw [hQi0] at h; cases h.1
    have hQ3 : env.constants vNameQuotInd = none :=
      hNoSh.2.2.2.2.resolve_right fun h => by rw [hQi0] at h; cases h.1
    refine ⟨fun nm hne => ?_,
      Or.inl (by rw [hNeC vNameQuot hNoShInd.2.1.symm]; exact hQ0),
      Or.inl (by rw [hNeC vNameQuotMk hNoShInd.2.2.1.symm]; exact hQ1),
      Or.inl (by rw [hNeC vNameQuotLift hNoShInd.2.2.2.1.symm]; exact hQ2),
      Or.inl (by rw [hNeC vNameQuotInd hNoShInd.2.2.2.2.symm]; exact hQ3)⟩
    by_cases hEq : nm = lkNameToVName lkIt.name
    · subst hEq; exact hNoShInd.1
    · rw [hNeC nm hEq] at hne; exact hNoSh.1 nm hne
  have hLkNiTmp : v2TcLkEnvNonIndBound8 lkenvTmp := by
    intro nm ci hf
    by_cases hEq : nm = lkIt.name
    · subst hEq; change (lkenv.setConst axCi).find? axCi.name = some ci at hf
      rw [env_lkenv_setConst_self] at hf; injection hf with hci; subst hci
      exact ⟨hB8It.1, hB8It.2.1⟩
    · rw [env_lkenv_setConst_ne hEq] at hf; exact hLkNi nm ci hf
  exact ⟨hConstsTrInd, hDefnsTrInd, hMeta3, hConstInd, hStInd, hBudDeInd, hBud3CInd, hBud3D,
    hStInd.2.1, hNoShTmp, hLkNiTmp, hQi0,
    v2ObsWire_envNoLet_setConst_ax (av := ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩) hEnvNl hB8It.2.2⟩

/-- Derives `v2Sort6Bound lps v eE` directly from `LkExprLevelsBound` + `HasTypeCastB` +
`hBud3Const` (automatically discharging `v2Sort6Bound` / `v2Sort7Type` / `v2Sort7OrBareSort` on
well-typed Stage-3 terms!). -/
theorem v2IndTcEng_sort6_of_levelsBound {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {eE : LkExpr} {e' T : VExpr}
    (hBud3Const : ∀ c ws, bud.okConst c ws → tcOkVal3 ws)
    (hUses : EnvUsesOnlyDeclared env)
    (hwf : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx)
    (hNo : v2Obs_noStructProj lkenv) (hNl : v2ObsExprNoLet eE = true)
    (hTr : TrExprS env lkenv lps Δ eE e')
    (hT : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      Δ.toVCtx e' T)
    (hLB : LkExprLevelsBound (fun k => k ≤ 8) bud env lps v eE) :
    v2Sort6Bound lps v eE := by
  have hDecl := hasTypeCastB_usesOnlyDeclared hUses (v2Tc4_ctx_usesOnlyDeclared hUses hwf) hT
  have go : ∀ {Δ0 : VLCtx} {x : LkExpr} {x' : VExpr},
      v2ObsExprNoLet x = true →
      TrExprS env lkenv lps Δ0 x x' →
      x'.hasConst (fun n => (env.constants n).isNone) = false →
      LkExprLevelsBound (fun k => k ≤ 8) bud env lps v x →
      v2Sort6Bound lps v x := by
    intro Δ0 x x' hnl htr; induction htr with
    | bvar _ | fvar _ | lit => intro _ _; trivial
    | sort _ =>
      intro _ hlb u' hu'; have h := hlb u' hu'; omega
    | @const _ nm us us' hus =>
      intro hd hlb l hl l' hl'
      have hne : env.constants (lkNameToVName nm) ≠ none := by
        intro h0; simp [VExpr.hasConst, h0] at hd
      have hok := hlb us' hus hne
      have h3 := hBud3Const (lkNameToVName nm) (us'.map (VLevel.eval v)) hok
      have hIn : l' ∈ us' := by
        have hgo : ∀ {ls : List LkLevel} {ls' : List VLevel},
            lkLevelsToVLevels lps ls = some ls' → l ∈ ls → lkLevelToVLevel lps l = some l' →
            l' ∈ ls' := by
          intro ls; induction ls with
          | nil => intro _ _ h; cases h
          | cons a as ih =>
            intro ls' hlu hm hl1
            simp only [lkLevelsToVLevels] at hlu
            cases ha : lkLevelToVLevel lps a with
            | none => rw [ha] at hlu; cases hlu
            | some a' =>
              cases has : lkLevelsToVLevels lps as with
              | none => rw [ha, has] at hlu; cases hlu
              | some as' =>
                rw [ha, has] at hlu; injection hlu with hEq; subst hEq
                rcases List.mem_cons.mp hm with rfl | htl
                · rw [ha] at hl1; injection hl1 with hEq'; subst hEq'; exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (ih has htl hl1)
        exact hgo hus hl hl'
      exact h3 (l'.eval v) (List.mem_map_of_mem hIn)
    | app _ _ ihf iha =>
      intro hd hlb
      simp only [v2ObsExprNoLet, Bool.and_eq_true] at hnl
      simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hd
      exact ⟨ihf hnl.1 hd.1 hlb.1, iha hnl.2 hd.2 hlb.2⟩
    | lam _ _ ihd ihb | forallE _ _ ihd ihb =>
      intro hd hlb
      simp only [v2ObsExprNoLet, Bool.and_eq_true] at hnl
      simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hd
      exact ⟨ihd hnl.1 hd.1 hlb.1, ihb hnl.2 hd.2 hlb.2⟩
    | letE _ _ _ _ _ _ _ _ => cases hnl
    | mdata _ ih => intro hd hlb; exact ih hnl hd hlb
    | proj _ _ hp => exact False.elim (v2Obs_not_trProj_of_noStructProj hNo hp)
  exact go hNl hTr hDecl hLB

end

#assert_std3 v2IndTcEng_empty_envOk
#assert_std3 v2IndTcEng_trExprS_to_trExprCastB_noLet
#assert_std3 v2IndTcEng_stage3_envOk
#assert_std3 v2IndTcEng_sort6_of_levelsBound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngEnv
