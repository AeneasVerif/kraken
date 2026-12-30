/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2WireAdapters
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2TcTriadCloseWalk
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZone
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpCleanCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWp
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepGates
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeHelpers
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundPlainAddDecl
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseAddDeclBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Wiring Shard 2a: 19-Rule `CastB` Env Invariant & Check Walkers
(`SingleFile/UnivV2Tc4Part2WireInv`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **`v2Part2EnvInv budSub bud lkenv env`**: bundles `v2TrEnvCastB`,
`DefEqs{Pi,App,Const,Sort}InvCastB`,
   `V2NonIndGEnvState boundedHierarchy8`, `SfBudDownClosed`, `tcOkVal3` budget caps, and
   `lkenv.quotInit = false`, yielding `v2Part2EnvInv_empty` and direct `TcCastMeta` construction
   (`v2Part2EnvInv_tcCastMeta`) without mutating `bud` via `wfStd3CastB_to_cum_full`.
2. **`v2Part2_addConst_fullCic_step`**: preserves `WFStd3CastB`, `SfBudAll3ArityOk`,
   `SfBudAll3DefEqOk`, `SfQuotUvarsOk`, `v2TcEnvNoKernelHookShadow`, `v2TcLkEnvNonIndBound8`,
   `EnvFreshAligned`, `env.LE`, `LkEnvContainsDecl`, `VEnvContainsDecl`, `SfEnvLiveCore`, AND
   **`v2Part2EnvInv`** across `.axDecl`, `.defnDecl`, and `.thmDecl`.
3. **`v2Part2_checkConstantVal_sound`** & **`v2Part2_checkValHasType_sound`**: real-driver check
   walkers over `v2Tc4CastBEntrySoundLe` (`UnivV2Tc4Part2WireAdapters`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2WireInv

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.ProofsEnvMut Env.AddDecl Env.AddDeclProofs
  Env.InductiveCicBridge Env.DeclCicBridge
open Env.QuotProofs (lkCps)
open TypeChecker.Spec
open TypeChecker.EngineWpState (lkTcEnvVerTag LkExprMapSlot LkExprPsetSlot)
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
  Spec.TcEnvMetaCastInv Spec.TcEnvMetaSound
open Kernel KernelV2 Wp Wp2 KissatWitness FullWpCanon FullWpL2Api NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp
open UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase (sfSafeTcInv sfSafeExprMapInv sfSafeExprPsetInv)
open UnivDeclStepTotalSafeDec (heapReach_mono_roots)
open UnivAddDeclOwned UnivAddDeclCoreWpBase UnivAddDeclCoreWp UnivAddDeclCoreWpEnv
open UnivArenaSnapWpBase (sfCheckNameLocalSpec)
open UnivArenaSnapWpCleanCore (sfRealC0AddDeclCoreExtEnvGen sfRealC0AddDeclCoreExtEnvGen_compat)
open UnivArenaSnapWpZone (sfDecRealSpec)
open UnivArenaSnapWpZoneOps (sfLeanCheckConstantValRealSpec sfLeanCheckValHasTypeRealSpec)
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivTcWhnfDeepWpBase (rcSupp rcAdd1)
open UnivTcFullCicBase UnivTcFullCicCastEnv UnivTcFullCicSound
open UnivTcInferCastBWpBase (TrExprCastB)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken)
open UnivV2DriverWpDeclStep (lkSfV2AdOpsRoMatch)
open UnivV2IndObsBase (v2ObsCodeSpecAll)
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv LkDeclStd3GateOk)
open UnivV2LoopAlignDriverLoopStepBase (v2MvBlkMem)
open UnivV2LoopAlignPostLeavesNonInd (v2AdAlignRunMem)
open UnivV2CapstoneSoundStepGates (lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook)
open UnivV2SoundStepLeafCloseAddDeclBase (ad_addDeclCastB_defn8 ad_checkName_to_local)
open UnivV2QuotAndNonIndSoundPlainAddDecl (sfV2Plain_lkCheckNameSpec_of_align
  sfV2Plain_sfDecRealSpec_of_align)
open UnivV2QuotAndNonIndSoundDeclContains (LkEnvContainsDecl VEnvContainsDecl
  lkEnvContainsDecl_ax_of_addConst lkEnvContainsDecl_defn_of_addConst
  lkEnvContainsDecl_thm_of_addConst lkEnvContainsDecl_to_vEnv)
open UnivV2NonIndTcBridgeHelpers (v2NonInd_liveCtor_fieldGet v2NonInd_checkDupUnivParams_nodup
  v2NonInd_checkNoMf v2NonInd_checkNoLb_lc)
open UnivV2GfNonIndCloseWalk
open UnivV2TcTriadCloseInv
open UnivV2TcTriadCloseWalk
open UnivV2Tc4DischargeMeta
open UnivV2Tc4DischargeMetaCr
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2BridgeB
open UnivV2Tc4Part2WireAdapters
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfV2AdTcEnv UnivArenaSnapWpBase.sfL1WpEnv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2WireInv leaked arch imports: {arch.toList}"

/-! ## 1. 19-Rule `CastB` Environment Invariant Bundle (`v2Part2EnvInv`) -/

public section

/-- Bundled extra non-inductive `CastB` environment invariant threaded alongside
`SfDeclLoopInvCastB` through `WireStep` / `WireHooks` / `WireLoop`! -/
@[expose] def v2Part2EnvInv (budSub bud : VBudget) (lkenv : LkEnv) (env : Spec.VEnv) : Prop :=
  v2TrEnvCastB budSub bud env lkenv ∧
  DefEqsPiInvCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) ∧
  DefEqsAppInvCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) ∧
  DefEqsConstInvB bud env ∧
  DefEqsSortInvCastB (fun k => k ≤ 8) bud env ∧
  V2NonIndGEnvState boundedHierarchy8 bud env ∧
  SfBudDownClosed bud ∧
  (∀ c ws, bud.okConst c ws → tcOkVal3 ws) ∧
  (∀ df ws, bud.okDefEq df ws → tcOkVal3 ws) ∧
  lkenv.quotInit = false

theorem v2Part2EnvInv_empty :
    v2Part2EnvInv VBudget.empty VBudget.empty {} Spec.VEnv.empty :=
  ⟨⟨trEnvCastB_empty rfl (fun _ _ h => h),
    (fun _ _ _ h => by cases h), (fun _ _ _ _ h => by simp [LkEnv.findDefn?, LkEnv.find?] at h)⟩,
   (fun _ _ h => False.elim h),
   (fun _ _ h => False.elim h),
   (fun _ _ h => False.elim h),
   (fun _ _ h => False.elim h),
   v2ni_empty boundedHierarchy8 VBudget.empty,
   sfBudDownClosed_empty,
   (fun _ _ h => False.elim h),
   (fun _ _ h => False.elim h),
   rfl⟩

theorem v2Part2EnvInv_tcCastMeta {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv}
    (hwf : WFStd3CastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False))
    (hInv : v2Part2EnvInv budSub bud lkenv env) :
    TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv :=
  ⟨inBoundWf_le8,
   tcEnvMetaCastB_of_wfStd3CastB_exact hwf hInv.2.1 hInv.2.2.1 hInv.2.2.2.1,
   fun h => False.elim h,
   fun h => isDefEqCastB_sort_inv hInv.2.2.2.2.1 h⟩

theorem v2Part2_tdClearedOrStale_to_cacheSoundB {envRaw : BitVec 64} {ed : LkDecodeEnvData}
    {H : LkHeapMap} {ext : AllocMap} {stRaw : BitVec 64} {td : LkDecodeTcStateData}
    {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat}
    (hEnvNe : envRaw ≠ 0#64) (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hStale : v2TdClearedOrStale envRaw ed td) :
    v2ModeVTcCacheSoundB bud env lkenv lps v envRaw ed H td := by
  rcases hStale with hEmp | ⟨ver0, hlt, hVerEq⟩
  · obtain ⟨pfxNm, _, hPfx⟩ := hTc.2.2.1
    exact Or.inr ⟨pfxNm, hPfx, v2ModeVTcCacheEmpty_to_cachesValidB hTc hEmp⟩
  · exact Or.inl (by
      intro hEq; rw [hVerEq] at hEq
      simp only [lkTcEnvVerTag, ite_eq_right hEnvNe] at hEq
      have h1 := congrArg (· ^^^ (envRaw * 11400714819323198485#64)) hEq
      simp only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at h1
      have h2 := congrArg BitVec.toNat h1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt ed.ver.isLt)] at h2
      omega)

end

/-! ## 2. Private Helpers for Constant Addition & Cache Monotonicity -/

private theorem wi_trExprS_of_noProj_mono {env1 env2 : Spec.VEnv} {lkenv1 lkenv2 : LkEnv}
    {lps : List LkName} {Δ : VLCtx} {e : LkExpr} {e' : VExpr}
    (hLe : env1.LE env2) (hnp : lkExprNoProj e) (h : TrExprS env1 lkenv1 lps Δ e e') :
    TrExprS env2 lkenv2 lps Δ e e' := by
  induction h with
  | bvar h => exact .bvar h
  | fvar h => exact .fvar h
  | sort h => exact .sort h
  | const h => exact .const h
  | app _ _ ih1 ih2 => exact .app (ih1 hnp.1) (ih2 hnp.2)
  | lam _ _ ih1 ih2 => exact .lam (ih1 hnp.1) (ih2 hnp.2)
  | forallE _ _ ih1 ih2 => exact .forallE (ih1 hnp.1) (ih2 hnp.2)
  | letE _ _ hty hval _ ih1 ih2 ih3 =>
    exact .letE (ih1 hnp.1) (ih2 hnp.2.1) (VEnv.HasType.mono_env hLe hty)
      (VEnv.HasType.mono_env hLe hval) (ih3 hnp.2.2)
  | lit => exact .lit
  | mdata _ ih => exact .mdata (ih hnp)
  | proj _ _ _ => exact False.elim hnp

private theorem wi_trExprCastB_mono_env_lk {bud bud' : VBudget} {env env' : Spec.VEnv}
    {lkenv lkenv' : LkEnv} {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {e : LkExpr}
    {e' : VExpr}
    (hEnvLe : env.LE env')
    (hBudC : ∀ c us, bud.okConst c us → bud'.okConst c us)
    (hBudD : ∀ df us, bud.okDefEq df us → bud'.okDefEq df us)
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (h : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ e e') :
    TrExprCastB (fun k => k ≤ 8) bud' env' (fun _ _ _ _ _ _ => False) lkenv' lps v Δ e e' := by
  induction h with
  | bvar h => exact .bvar h
  | fvar h => exact .fvar h
  | sort h => exact .sort h
  | const h => exact .const h
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | lam _ _ ih1 ih2 => exact .lam ih1 ih2
  | forallE _ _ ih1 ih2 => exact .forallE ih1 ih2
  | letE _ _ hBu htyS hvalT _ ih1 ih2 ih3 =>
    exact .letE ih1 ih2 hBu
      (isDefEqCastB_mono_env hEnvLe (fun c us _ ho => hBudC c us ho)
        (fun df us _ ho => hBudD df us ho) id htyS)
      (isDefEqCastB_mono_env hEnvLe (fun c us _ ho => hBudC c us ho)
        (fun df us _ ho => hBudD df us ho) id hvalT) ih3
  | lit => exact .lit
  | mdata _ ih => exact .mdata ih
  | proj _ _ hpr =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hInd, _⟩ := hpr
    exact False.elim (hLkNi _ _ hInd)

private theorem wi_addConst_find? {lkenv lkenv' : LkEnv} {ci : LkConstInfo}
    (hAdd : lkenv.addConst ci = some lkenv') (nm : LkName) :
    lkenv'.find? nm = if nm == ci.name then some ci else lkenv.find? nm := by
  unfold LkEnv.addConst at hAdd
  by_cases hc : lkenv.contains ci.name
  · rw [ite_eq_left hc] at hAdd; cases hAdd
  · rw [ite_eq_right hc] at hAdd; injection hAdd with hEq; subst hEq
    dsimp only [LkEnv.find?]; rw [List.find?_cons]
    by_cases he : nm = ci.name
    · subst he; simp
    · have h1 : (ci.name == nm) = false := beq_eq_false_iff_ne.mpr (Ne.symm he)
      have h2 : (nm == ci.name) = false := beq_eq_false_iff_ne.mpr he
      simp [h1, h2]

private theorem wi_vLevel_params_map_eval (uv : Nat) (us : List Nat) (hlen : us.length = uv) :
    (VLevel.params uv).map (VLevel.eval (fun i => us.getD i 0)) = us := by
  apply List.ext_getElem
  · simp [VLevel.params, hlen]
  · intro i hi1 hi2
    simp only [VLevel.params, List.getElem_map, List.getElem_range, VLevel.eval, List.getD,
      List.getElem?_eq_getElem hi2, Option.getD_some]

private theorem wi_budAll3Arity_addConstRaw {bud : VBudget} {env : Spec.VEnv} {nm : VName}
    {uv : Nat} {ty : VExpr}
    (hBud : SfBudAll3ArityOk bud env) :
    SfBudAll3ArityOk (budThm8 bud nm tcOkVal3) (env.addConstRaw nm ⟨uv, ty⟩) := by
  intro c hne us h3 h1 h2
  dsimp only [budThm8]
  by_cases hc : c = nm
  · rw [ite_eq_left hc]; exact h3
  · rw [ite_eq_right hc]
    exact hBud c (by simpa [Spec.VEnv.addConstRaw, hc] using hne) us h3 h1 h2

private theorem wi_budAll3DefEq_addConstRaw {bud : VBudget} {env : Spec.VEnv} {nm : VName}
    {uv : Nat} {ty : VExpr} (hUses : EnvUsesOnlyDeclared env)
    (hFresh : env.constants nm = none) (hBudDe : SfBudAll3DefEqOk bud env) :
    SfBudAll3DefEqOk (budThm8 bud nm tcOkVal3) (env.addConstRaw nm ⟨uv, ty⟩) := by
  refine ⟨fun df hdf us hlen h3 => hBudDe.1 df hdf us hlen h3, fun c uv0 val0 ty0 us hdf hok => ?_,
    fun hq u w hu hw => hBudDe.2.2.1 hq u w hu hw, fun hq u hu => hBudDe.2.2.2 hq u hu⟩
  have hne : c ≠ nm := fun hx => by
    have hl := (hUses.2 _ hdf).1; simp [VExpr.hasConst, hx, hFresh] at hl
  dsimp only [budThm8] at hok; rw [ite_eq_right hne] at hok
  exact hBudDe.2.1 c uv0 val0 ty0 us hdf hok

private theorem wi_budAll3Arity_addDefn {bud : VBudget} {env : Spec.VEnv} {nm : VName}
    {uv : Nat} {ty val : VExpr} (hBud : SfBudAll3ArityOk bud env) :
    SfBudAll3ArityOk (budDefn8 bud nm uv ty val tcOkVal3)
      ((env.addConstRaw nm ⟨uv, ty⟩).addDefEq ⟨uv, .const nm (VLevel.params uv), val, ty⟩) := by
  intro c hne us h3 h1 h2
  dsimp only [budDefn8]
  by_cases hc : c = nm
  · rw [ite_eq_left hc]; exact h3
  · rw [ite_eq_right hc]
    exact hBud c (by simpa [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hc] using hne) us h3 h1 h2

private theorem wi_budAll3DefEq_addDefn {bud : VBudget} {env : Spec.VEnv} {nm : VName}
    {uv : Nat} {ty val : VExpr} (hUses : EnvUsesOnlyDeclared env)
    (hFresh : env.constants nm = none) (hBudDe : SfBudAll3DefEqOk bud env) :
    SfBudAll3DefEqOk (budDefn8 bud nm uv ty val tcOkVal3)
      ((env.addConstRaw nm ⟨uv, ty⟩).addDefEq ⟨uv, .const nm (VLevel.params uv), val, ty⟩) := by
  let dfNew : VDefEq := ⟨uv, .const nm (VLevel.params uv), val, ty⟩
  refine ⟨fun df hdf us hlen h3 => ?_, fun c uv0 val0 ty0 us hdf hok => ?_,
    fun hq u w hu hw => ?_, fun hq u hu => ?_⟩
  · dsimp only [budDefn8]
    by_cases hEq : df = dfNew
    · rw [ite_eq_left hEq]; exact h3
    · rw [ite_eq_right hEq]
      have hOld : env.defeqs df := by
        simp only [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw] at hdf
        exact hdf.elim id (fun he => absurd he hEq)
      exact hBudDe.1 df hOld us hlen h3
  · dsimp only [budDefn8] at hok ⊢
    rcases hdf with hOld | hEq
    · have hne : c ≠ nm := fun hx => by
        have hl := (hUses.2 _ hOld).1; simp [VExpr.hasConst, hx, hFresh] at hl
      have hDfNe : (⟨uv0, .const c (VLevel.params uv0), val0, ty0⟩ : VDefEq) ≠ dfNew := fun hx => by
        injection hx with _ hL; injection hL with hc _; exact hne hc
      rw [ite_eq_right hne] at hok; rw [ite_eq_right hDfNe]
      exact hBudDe.2.1 c uv0 val0 ty0 us hOld hok
    · have hEq' : (⟨uv0, .const c (VLevel.params uv0), val0, ty0⟩ : VDefEq) = dfNew := hEq
      have hc : c = nm := (VExpr.const.inj (VDefEq.mk.inj hEq').2.1).1
      rw [ite_eq_left hc] at hok; rw [ite_eq_left hEq']; exact hok
  · have hNe : vQuotLiftDefEq ≠ dfNew := fun hx => by injection hx with _ hL; cases hL
    dsimp only [budDefn8]; rw [ite_eq_right hNe]
    exact hBudDe.2.2.1 (hq.elim id (fun he => absurd he hNe)) u w hu hw
  · have hNe : vQuotIndDefEq ≠ dfNew := fun hx => by injection hx with _ hL; cases hL
    dsimp only [budDefn8]; rw [ite_eq_right hNe]
    exact hBudDe.2.2.2 (hq.elim id (fun he => absurd he hNe)) u hu

private theorem wi_quotUvarsOk_addConstRaw {env : Spec.VEnv} {nm : VName} {ci : VConstant}
    (h : SfQuotUvarsOk env)
    (h1 : nm ≠ vNameQuot) (h2 : nm ≠ vNameQuotMk)
    (h3 : nm ≠ vNameQuotLift) (h4 : nm ≠ vNameQuotInd) :
    SfQuotUvarsOk (env.addConstRaw nm ci) :=
  ⟨by simpa [Spec.VEnv.addConstRaw, h1.symm] using h.1,
   by simpa [Spec.VEnv.addConstRaw, h2.symm] using h.2.1,
   by simpa [Spec.VEnv.addConstRaw, h3.symm] using h.2.2.1,
   by simpa [Spec.VEnv.addConstRaw, h4.symm] using h.2.2.2⟩

private theorem wi_noKernelHookShadow_addConstRaw {lkenv lkenv' : LkEnv} {env : Spec.VEnv}
    {nm : VName} {ci : VConstant} (hQi : lkenv'.quotInit = lkenv.quotInit)
    (h : v2TcEnvNoKernelHookShadow lkenv env)
    (hRoot : match vNameRootStr nm with | none => True | some r => r ∉ v2TcKernelHookRoots)
    (h1 : nm ≠ vNameQuot) (h2 : nm ≠ vNameQuotMk)
    (h3 : nm ≠ vNameQuotLift) (h4 : nm ≠ vNameQuotInd) :
    v2TcEnvNoKernelHookShadow lkenv' (env.addConstRaw nm ci) :=
  ⟨fun n hn => by
     by_cases he : n = nm
     · subst he; exact hRoot
     · exact h.1 n (by simpa [Spec.VEnv.addConstRaw, he] using hn),
   by rw [hQi]; simpa [Spec.VEnv.addConstRaw, h1.symm] using h.2.1,
   by rw [hQi]; simpa [Spec.VEnv.addConstRaw, h2.symm] using h.2.2.1,
   by rw [hQi]; simpa [Spec.VEnv.addConstRaw, h3.symm] using h.2.2.2.1,
   by rw [hQi]; simpa [Spec.VEnv.addConstRaw, h4.symm] using h.2.2.2.2⟩

private theorem wi_lkEnvNonIndBound8_addConst {lkenv lkenv' : LkEnv} {ci : LkConstInfo}
    (h : v2TcLkEnvNonIndBound8 lkenv) (hAdd : lkenv.addConst ci = some lkenv')
    (hCi : match ci with
      | .axInfo av => tcBound8Expr av.toConstantVal.type = true ∧ lkExprLC av.toConstantVal.type
      | .defnInfo dv => dv.safety = .safeDef ∧
          tcBound8Expr dv.toConstantVal.type = true ∧ lkExprLC dv.toConstantVal.type ∧
          tcBound8Expr dv.value = true ∧ lkExprLC dv.value
      | .thmInfo tv => tcBound8Expr tv.toConstantVal.type = true ∧ lkExprLC tv.toConstantVal.type ∧
          tcBound8Expr tv.value = true ∧ lkExprLC tv.value
      | .quotInfo qv => lkenv'.quotInit = true ∧
          tcBound8Expr qv.toConstantVal.type = true ∧ lkExprLC qv.toConstantVal.type
      | .inductInfo _ | .ctorInfo _ | .recInfo _ | .opaqueInfo _ => False) :
    v2TcLkEnvNonIndBound8 lkenv' := by
  intro nm c hf
  rw [wi_addConst_find? hAdd] at hf
  by_cases he : nm == ci.name
  · rw [ite_eq_left he] at hf; injection hf with hEq; subst hEq; cases ci <;> exact hCi
  · rw [ite_eq_right he] at hf
    have hQi : lkenv'.quotInit = lkenv.quotInit := by
      unfold LkEnv.addConst at hAdd
      by_cases hc : lkenv.contains ci.name
      · rw [ite_eq_left hc] at hAdd; cases hAdd
      · rw [ite_eq_right hc] at hAdd; injection hAdd with hEq; subst hEq; rfl
    have hOld := h nm c hf
    cases c <;> simp only [hQi] at hOld ⊢ <;> exact hOld

private theorem wi_lkNameToVName_inj {a b : LkName} (h : lkNameToVName a = lkNameToVName b) :
    a = b := by
  induction a generalizing b with
  | anonymous => cases b with | anonymous => rfl | str _ _ => cases h | num _ _ => cases h
  | str p s ih =>
    cases b with
    | anonymous => cases h | num _ _ => cases h
    | str p2 s2 =>
      injection h with hp hs
      rw [ih hp, hs]
  | num p n ih =>
    cases b with
    | anonymous => cases h | str _ _ => cases h
    | num p2 n2 =>
      injection h with hp hn; rw [ih hp, hn]

private theorem wi_root_not_in_hooks_of_bool {nm : LkName}
    (h : tcNameNoKernelHookShadow nm = true) :
    match vNameRootStr (lkNameToVName nm) with
    | none => True | some r => r ∉ v2TcKernelHookRoots := by
  rw [vNameRootStr_lkNameToVName]; unfold tcNameNoKernelHookShadow at h
  cases hr : lkNameRootStr nm with
  | none => trivial
  | some r =>
    rw [hr] at h; simp only [Bool.not_eq_true'] at h
    intro hmem; exact absurd (List.contains_iff_mem.mpr hmem) (by rw [h]; decide)

private theorem wi_str_not_mem_hookRoots {s : String}
    (hne : s ≠ "Nat" ∧ s ≠ "Bool" ∧ s ≠ "String" ∧ s ≠ "Char" ∧ s ≠ "List" ∧
      s ≠ "eagerReduce" ∧ s ≠ "dontcare") :
    s.toUTF8.toList ∉ v2TcKernelHookRoots := by
  intro hm
  simp only [v2TcKernelHookRoots, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hm
  obtain ⟨t, ht, hEq⟩ := hm
  have hst : t = s := String.toUTF8_toList_inj hEq
  subst hst
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hne.1 rfl
  · exact hne.2.1 rfl
  · exact hne.2.2.1 rfl
  · exact hne.2.2.2.1 rfl
  · exact hne.2.2.2.2.1 rfl
  · exact hne.2.2.2.2.2.1 rfl
  · exact hne.2.2.2.2.2.2 rfl

private theorem wi_exprMap_bag_pos {ss : List LkExprMapSlot} {s : LkExprMapSlot}
    (hs : s ∈ ss) (hst : s.st = 1#32) :
    0 < bagOfExprMapSlots ss s.key ∧ 0 < bagOfExprMapSlots ss s.val := by
  induction ss with
  | nil => cases hs
  | cons a as ih =>
    unfold bagOfExprMapSlots
    rcases List.mem_cons.mp hs with rfl | htl
    · rw [ite_eq_left hst]; dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega
    · obtain ⟨h1, h2⟩ := ih htl
      by_cases ha : a.st = 1#32
      · rw [ite_eq_left ha]; dsimp only [bagAdd]; omega
      · rw [ite_eq_right ha]; exact ⟨h1, h2⟩

private theorem wi_exprPset_bag_pos {ss : List LkExprPsetSlot} {s : LkExprPsetSlot}
    (hs : s ∈ ss) (hst : s.st = 1#64) :
    0 < bagOfExprPsetSlots ss s.a ∧ 0 < bagOfExprPsetSlots ss s.b := by
  induction ss with
  | nil => cases hs
  | cons a as ih =>
    unfold bagOfExprPsetSlots
    rcases List.mem_cons.mp hs with rfl | htl
    · rw [ite_eq_left hst]; dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega
    · obtain ⟨h1, h2⟩ := ih htl
      by_cases ha : a.st = 1#64
      · rw [ite_eq_left ha]; dsimp only [bagAdd]; omega
      · rw [ite_eq_right ha]; exact ⟨h1, h2⟩

private theorem wi_cacheSoundB_mono_on {bud env lkenv lps v envRaw ed H H' ext stRaw td}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td) (hwf' : LkHeapWf H')
    (hle : LkHeapLeOn (HeapReach H (rcSupp td.bag)) H H')
    (hS : v2ModeVTcCacheSoundB bud env lkenv lps v envRaw ed H td) :
    v2ModeVTcCacheSoundB bud env lkenv lps v envRaw ed H' td := by
  rcases hS with hNe | ⟨pfxNm, hPfx, hVal⟩
  · exact Or.inl hNe
  · refine Or.inr ⟨pfxNm, liveNameIn_mono_on hle (heapClosed_reach _ _) (TwoZoneReach.root (by
      unfold rcSupp LkDecodeTcStateData.bag bagAdd bagSingle; simp only [↓reduceIte]; omega)) hPfx,
      ?_⟩
    have hMapOne : ∀ {mp : LkDecodeExprMapData}, sfSafeExprMapInv (H, ext) mp →
        (∀ q, 0 < mp.bag q → 0 < td.bag q) →
        ∀ e ∈ (UnivSafeSnapTcTotalBase.lkDecodeMapToSfMap mp).es, e.state ≠ 0#32 →
          (∀ kE, LiveExprIn H' e.key kE → LiveExprIn H e.key kE) ∧
          (∀ vE, LiveExprIn H' e.val vE → LiveExprIn H e.val vE) ∧
          (∀ vE, LiveExprIn H e.val vE → LiveExprIn H' e.val vE) := by
      intro mp hM hSub e he hst
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
      have hes : mp.es ≠ 0#64 := fun h0 => by rw [(hM.1 h0).2.2.1] at hs; cases hs
      have hs1 : s.st = 1#32 := ((hM.2 hes).2.2.2.2.2.2.2.2.2.1 s hs).resolve_left hst
      obtain ⟨⟨k0, hk0⟩, ⟨v0, hv0⟩⟩ := (hM.2 hes).2.2.2.2.2.2.2.2.2.2 s hs hs1
      have hpos := wi_exprMap_bag_pos hs hs1
      have hRk : HeapReach H (rcSupp td.bag) s.key := TwoZoneReach.root (hSub s.key hpos.1)
      have hRv : HeapReach H (rcSupp td.bag) s.val := TwoZoneReach.root (hSub s.val hpos.2)
      have hk0' := liveExprIn_mono_on hle (heapClosed_reach _ _) hRk hk0
      have hv0' := liveExprIn_mono_on hle (heapClosed_reach _ _) hRv hv0
      exact ⟨fun kE hk' => (liveExprIn_func hwf' hk' hk0') ▸ hk0,
        fun vE hv' => (liveExprIn_func hwf' hv' hv0') ▸ hv0,
        fun vE hv => liveExprIn_mono_on hle (heapClosed_reach _ _) hRv hv⟩
    have hPsetOne : ∀ {sp : LkDecodeExprPsetData}, sfSafeExprPsetInv (H, ext) sp →
        (∀ q, 0 < sp.bag q → 0 < td.bag q) →
        ∀ e ∈ (UnivSafeSnapTcTotalBase.lkDecodePsetToSfPset sp).es, e.state ≠ 0#64 →
          (∀ aE, LiveExprIn H' e.a aE → LiveExprIn H e.a aE) ∧
          (∀ bE, LiveExprIn H' e.b bE → LiveExprIn H e.b bE) := by
      intro sp hP hSub e he hst
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
      have hes : sp.es ≠ 0#64 := fun h0 => by rw [(hP.1 h0).2.2.1] at hs; cases hs
      have hs1 : s.st = 1#64 := ((hP.2 hes).2.2.2.2.2.2.2.2.2.1 s hs).resolve_left hst
      obtain ⟨⟨a0, ha0⟩, ⟨b0, hb0⟩⟩ := (hP.2 hes).2.2.2.2.2.2.2.2.2.2 s hs hs1
      have hpos := wi_exprPset_bag_pos hs hs1
      have hRa : HeapReach H (rcSupp td.bag) s.a := TwoZoneReach.root (hSub s.a hpos.1)
      have hRb : HeapReach H (rcSupp td.bag) s.b := TwoZoneReach.root (hSub s.b hpos.2)
      have ha0' := liveExprIn_mono_on hle (heapClosed_reach _ _) hRa ha0
      have hb0' := liveExprIn_mono_on hle (heapClosed_reach _ _) hRb hb0
      exact ⟨fun aE ha' => (liveExprIn_func hwf' ha' ha0') ▸ ha0,
        fun bE hb' => (liveExprIn_func hwf' hb' hb0') ▸ hb0⟩
    refine v2ModeVTcCachesValidB_transfer (fun e he hst => ?_) (fun e he hst => ?_) hVal
    · simp only [UnivSafeSnapTcTotalBase.lkDecodeTcToSfCaches, List.mem_append] at he
      rcases he with (((h | h) | h) | h) | h
      · exact hMapOne hTc.2.2.2.1
          (fun q hq => by unfold LkDecodeTcStateData.bag bagAdd; omega) e h hst
      · exact hMapOne hTc.2.2.2.2.1
          (fun q hq => by unfold LkDecodeTcStateData.bag bagAdd; omega) e h hst
      · exact hMapOne hTc.2.2.2.2.2.1
          (fun q hq => by unfold LkDecodeTcStateData.bag bagAdd; omega) e h hst
      · exact hMapOne hTc.2.2.2.2.2.2.1
          (fun q hq => by unfold LkDecodeTcStateData.bag bagAdd; omega) e h hst
      · exact hMapOne hTc.2.2.2.2.2.2.2.1
          (fun q hq => by unfold LkDecodeTcStateData.bag bagAdd; omega) e h hst
    · simp only [UnivSafeSnapTcTotalBase.lkDecodeTcToSfCaches, List.mem_append] at he
      rcases he with h | h
      · exact hPsetOne hTc.2.2.2.2.2.2.2.2.1
          (fun q hq => by unfold LkDecodeTcStateData.bag bagAdd; omega) e h hst
      · exact hPsetOne hTc.2.2.2.2.2.2.2.2.2
          (fun q hq => by unfold LkDecodeTcStateData.bag bagAdd; omega) e h hst

private theorem wi_checkName_local_sound {rt hooks envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
    cvalPtr nmPtr : BitVec 64} {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv} {cv : LkConstantVal}
    {H2 : LkHeapMap} {ext : AllocMap} {ex hBag rest : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {Roots : BitVec 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hOpsAl : opsRaw.toNat % 8 = 0)
    (hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw)
    (hRootsSub : ∀ q, Roots q → 0 < rest q)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H2 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H2 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H2 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H2 ent.cinfo ci)
    (hcv : cv.Realizes H2 LkPersistMap.empty cvalPtr) (hRcv : HeapReach H2 Roots cvalPtr)
    (hnm : LiveNameIn H2 nmPtr cv.name) (hRnm : HeapReach H2 (fun q => 0 < rest q) nmPtr)
    (hRun : v2AdAlignRunMem rt hooks envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest
      F_out H2 ext ex hBag ed td 0#32 0#32 m)
    (hQ : ∀ rc : BitVec 32, (rc = 0#32 → lkenv.find? cv.name = none) → Q (rc, ()) m) :
    sfCheckNameLocalSpec (0#64, envPtr, nmPtr, ()) m Q (fun _ _ _ _ => False) := by
  have hKmF : KeepMetaOnFrame rt emp (fun _ => True) := keepMetaOnFrame_true rt emp
  have hWf := gfNi_run_to_wf (Roots := Roots) hAddrs hRootsSub (LkHeapLeOn.refl _ H2) rfl
    hQi hTl hSnd0 hCmp0 hRun
  have hfh := sfOpsDen_cvalHeapFaithful (Γext := sfRealC0AddDeclCoreExtEnvGen)
    (Ψ := fun _ => fun _ _ _ _ _ _ _ => False) (ro := RoState.empty) (pool := 0#64)
    (envPtr := envPtr) (addrs := addrs) (env := env) (lkenv := lkenv)
    sfRealC0AddDeclCoreExtEnvGen_compat hKmF hOpsAl hcv hRcv
  rcases hRun with ⟨_, _, _, _, hEnv, _, hV2, mH, _, _, hm⟩
  have hPersistEmp : LkPersistMem LkPersistMap.empty = emp := by
    funext mx; apply propext
    exact ⟨fun ⟨a, _, hdA, _, hE⟩ => by
        cases a with
        | nil => exact hE
        | cons x _ => exact (by simpa [LkPersistMap.empty] using (hdA x).mpr List.mem_cons_self),
      fun h => ⟨[], List.nodup_nil, (fun _ => by simp [LkPersistMap.empty]),
        (fun _ _ h0 => by cases h0), h⟩⟩
  have hDenNm : (sfOpsLkHeapDenFramedWf rt addrs opsRaw H2 Roots emp (fun _ => True) env lkenv
      cv.levelParams false).denName m nmPtr cv.name := by
    refine ⟨H2, ?_, hnm⟩
    obtain ⟨mZ, mRest, huZ, hdZ, ⟨_, hZ0⟩, hRest⟩ := sep_iff.mp
      (by fperm hm : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ _) m)
    rw [hPersistEmp, sep_emp] at hZ0
    rcases hZ0 with ⟨regs, live, rm, addrsH, dsRest, dsCapBytes, hndH, _, _, hdomH, _, _, _, _, _,
      _, _, _, hobjWf, _, hmZ⟩
    have hCore : (LkLiveHeapInvCore rt H2 ⋆ (cell (t := i32) (opsRaw + 48#64) 0#32 ⋆
        (lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
         td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆ ed.mem (H2, ext) envPtr ⋆ Eq mH ⋆
         lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 0#32 0#32 ⋆
         cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
         cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
         cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out))) m := by
      have t := sep_iff.mpr ⟨mZ, mRest, huZ, hdZ, hmZ, hRest⟩
      unfold lkAddDeclTcOpsMem at t
      refine sep_mono (P := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H2 addrsH)
        (P' := LkLiveHeapInvCore rt H2)
        (fun _ hx => ⟨regs, live, rm, addrsH, hndH, hdomH, fun p o hp => by
          have hw := hobjWf p o (Or.inl hp)
          exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
            hV2.1.2.2.2.2.2.1 p o hp, hw.2.2.2.2.2.2⟩, hx⟩) (by fperm t)
    dsimp only [lkConcreteHeapDen]; exact ⟨0#32, _, by fperm hCore⟩
  have hRaw : lkCheckNameSpec (0#64, envPtr, nmPtr, ()) m (fun _ m' => m' = m)
      (fun _ _ _ _ => False) :=
    sfV2Plain_lkCheckNameSpec_of_align hEnv.1 hnm
      (heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, bagAdd]; omega) hRnm)
      (v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hV2)
      (by fperm hm) fun _ => rfl
  have hUp0 : envPtr ≠ 0#64 → ∃ R0, (cell64 (envPtr + 48#64) 0#64 ⋆ R0) m := fun _ =>
    ed.upEnv_zero (st := (H2, ext))
      (R := LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
        td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆ Eq mH ⋆
        lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 0#32 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_out)
      (by fperm hm)
  have hFaith := hfh.check_name_faithful hWf hDenNm hRaw
  refine ad_checkName_to_local hUp0
    (lkCheckNameSpec_mono_cic _ _ _ _ _ _ hFaith fun ⟨rc, ⟨⟩⟩ m' ⟨hmEq, hOk⟩ => ?_)
  subst hmEq; exact hQ rc fun h0 => (hOk h0).1

/-! ## 3. Public `v2ModeVTcCacheSoundB` Dec Step, `addConst` Step, & Check Walkers -/

public section

theorem v2Part2_run_dec_stepB {ro : RoState}
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI x : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {rest : Bag} {F_out : Mem 64 → Prop}
    {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i32]}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hHkMv : ∀ st hB mH, HookInv st hB mH →
      ∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        univDecodeModeVBlobPure mv_kissat = some mvM ∧
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          st hB mH)
    (hHkM : ∀ {HA HB extA hB mH},
      LkHeapLeOn (HeapReach HA (rcSupp hB)) HA HB →
      HookInv (HA, extA) hB mH → HookInv (HB, extA) hB mH)
    (hTdC : ∀ us, us.length = lps.length → tcOkValPos3 us →
      v2ModeVTcCacheSoundB bud env lkenv lps (fun i => us.getD i 0) envRaw ed H td)
    (hMvC : ∀ us, us.length = lps.length → tcOkValPos3 us →
      v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv lps (fun i => us.getD i 0)
        envRaw blk rt ed H ext m)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv (bagAdd (bagSingle x) rest) F_out H ext ex hBag ed td le errSlot m)
    (hQ : ∀ rc H1 m1, LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H1 →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H1 ext ex hBag ed td le errSlot m1 →
      (∀ us, us.length = lps.length → tcOkValPos3 us →
        v2ModeVTcCacheSoundB bud env lkenv lps (fun i => us.getD i 0) envRaw ed H1 td) →
      (∀ us, us.length = lps.length → tcOkValPos3 us →
        v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv lps (fun i => us.getD i 0)
          envRaw blk rt ed H1 ext m1) →
      Q (rc, ()) m1) :
    lkCps sfDecRealSpec (rt, x, ()) Q m := by
  have _ := hnd
  have hInv0 := gfNi_run_liveHeapInv hRun
  rcases hRun with ⟨h1, h2, h3, h4, hE, hT, hI, mH, hHk, hSp, hm⟩
  obtain ⟨pCb, pExec, nbTbl, pins, np, rsl, ev, csH, blkCap, pinCap, pes, mvM, ext_out, mOut,
    _, _, _, _, _, _, _, hBlk⟩ := hHkMv _ _ _ hHk
  have hmH_m : (Eq mH ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ ed.mem (H, ext) envRaw ⋆
      td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out)) m := by fperm hm
  have hMvH : ∀ us, us.length = lps.length → tcOkValPos3 us →
      v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv lps (fun i => us.getD i 0)
        envRaw blk rt ed H ext mH :=
    fun us hus hok => tc_mvBlkCacheAt_to_mH hInv0 hmH_m
      ⟨pCb, pExec, nbTbl, pins, np, rsl, ev, csH, blkCap, pinCap, pes, mvM, ext_out, mOut, hBlk⟩
      (hMvC us hus hok)
  let R0 : Bag := bagAdd ex (bagAdd ed.bag (bagAdd td.bag (bagAdd hBag rest)))
  let F0 : Mem 64 → Prop :=
    ed.mem (H, ext) envRaw ⋆ td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ Eq mH ⋆
    lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
    lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out
  have hV2' : v2HeapInv H (rcAdd1 R0 x) :=
    v2HeapInv_weaken (fun q => by
      dsimp only [R0, rcAdd1, bagAdd, bagSingle]
      by_cases hq : q = x <;> simp only [hq, ↓reduceIte] <;> omega) hI
  have hFr0 : LkExtFramed ext F0 := by
    intro q c hqc mx hmx
    rcases hSp q c hqc with rfl | rfl | ⟨hes, rfl⟩ | hBuf | hInH | rfl | rfl | hInF
    · exact sep_mem_of_left (by dsimp only [F0] at hmx; fperm hmx :
        (td.mem (H, ext) q rt 0#64 envRaw ⋆ _) mx)
        fun _ hT0 => UnivV2LoopAlignDriverLoopStepBase.dl_tc_mem_base hT0
    · exact sep_mem_of_left (by dsimp only [F0] at hmx; fperm hmx : (ed.mem (H, ext) q ⋆ _) mx)
        fun _ hE0 => UnivV2LoopAlignDriverLoopStepBase.dl_env_mem_base hE0
    · exact sep_mem_of_left (by dsimp only [F0] at hmx; fperm hmx :
        (ed.mem (H, ext) envRaw ⋆ _) mx) fun mE hE0 => by
          unfold LkDecodeEnvData.mem at hE0; rw [ite_eq_right hes] at hE0
          cases htk : ed.tokEs with
          | none => rw [htk] at hE0; exact False.elim hE0
          | some aSz =>
            rw [htk] at hE0; rcases hE0 with ⟨hslen, hlv, hsp⟩
            have hS : ((lkEnvSlots ed.es ed.slots ⋆
                lkDecodeModel.rawSlack ed.es (ed.cap.toNat * 32) aSz) ⋆
                lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64
                  ed.upGen) mE := by fperm hsp
            exact sep_mem_of_left hS fun _ hA =>
              lkDecodeRawLive_region_mem_base hlv (sep_mono (P := lkEnvSlots ed.es ed.slots)
                (fun _ hs => by
                  have hle := hlv.2.2.1; have hnw := hlv.2.2.2.2
                  have hr := lkEnvSlots_to_region ed.es ed.slots (by omega) hs
                  rwa [hslen] at hr) hA)
    · exact sep_mem_of_left (by dsimp only [F0] at hmx; fperm hmx :
        (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ _) mx)
        fun _ hT0 => UnivV2LoopAlignDriverLoopStepBase.dl_tc_cacheBufs_mem hT.1 hBuf hT0
    · exact sep_mem_of_left (by dsimp only [F0] at hmx; fperm hmx : (Eq mH ⋆ _) mx)
        fun _ heq => heq ▸ hInH
    · exact sep_mem_of_left (by dsimp only [F0] at hmx; unfold lkSfCtxMem at hmx; fperm hmx :
        (cell64 q stRaw ⋆ _) mx) fun _ hc => UnivV2LoopAlignDriverLoopStepBase.dl_cell64_base hc
    · exact sep_mem_of_left (by dsimp only [F0] at hmx; unfold lkAddDeclTcOpsMem at hmx; fperm hmx :
        (cell64 q pChk ⋆ _) mx) fun _ hc => UnivV2LoopAlignDriverLoopStepBase.dl_cell64_base hc
    · exact sep_mem_of_left (by dsimp only [F0] at hmx; fperm hmx : (F_out ⋆ _) mx) hInF
  refine tc_spec_to_lkCps (S := sfDecRealSpec)
    (sfV2Plain_sfDecRealSpec_of_align hnd hV2' hFr0 (by dsimp only [F0]; fperm hm)
      fun rc H1 m1 hle hV2_1 hm1 => ?_)
  have hAlg1 := hV2_1.1
  have hEdMemEq : ed.mem (H, ext) envRaw = ed.mem (H1, ext) envRaw := by
    funext mx; unfold LkDecodeEnvData.mem; split; · rfl
    · cases ed.tokEs <;> rfl
  have hTdMemEq : td.mem (H, ext) stRaw rt 0#64 envRaw = td.mem (H1, ext) stRaw rt 0#64 envRaw := by
    funext mx; simp only [LkDecodeTcStateData.mem, LkDecodeExprMapData.mem,
      LkDecodeExprPsetData.mem, lkDecodeModel, lkDecodeRawLive]
  have hleEd : LkHeapLeOn (HeapReach H (rcSupp ed.bag)) H H1 := hle.anti fun _ =>
    heapReach_mono_roots fun q hq => by dsimp only [rcSupp, R0, bagAdd] at hq ⊢; omega
  have hleTd : LkHeapLeOn (HeapReach H (rcSupp td.bag)) H H1 := hle.anti fun _ =>
    heapReach_mono_roots fun q hq => by dsimp only [rcSupp, R0, bagAdd] at hq ⊢; omega
  have hleHb : LkHeapLeOn (HeapReach H (rcSupp hBag)) H H1 := hle.anti fun _ =>
    heapReach_mono_roots fun q hq => by dsimp only [rcSupp, R0, bagAdd] at hq ⊢; omega
  have hleER : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H1 := hle.anti fun _ =>
    heapReach_mono_roots fun q hq => by dsimp only [rcSupp, R0, bagAdd] at hq ⊢; omega
  have hRun1 : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H1 ext ex hBag ed td le errSlot m1 :=
    ⟨h1, h2, h3, h4,
     UnivV2LoopInvAlignState.v2AlignEnvInv_mono hE hV2_1.1.1 hleEd,
     UnivV2LoopAlignDriverLoopStepBase.dl_alignTc_heap_mono hleTd hT,
     v2HeapInv_weaken (fun q => by dsimp only [R0, bagAdd]; omega) hV2_1,
     mH, hHkM hleHb hHk, hSp,
     by dsimp only [F0] at hm1; rw [hEdMemEq, hTdMemEq] at hm1; fperm hm1⟩
  have hMv1 : ∀ us, us.length = lps.length → tcOkValPos3 us →
      v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv lps (fun i => us.getD i 0)
        envRaw blk rt ed H1 ext m1 := by
    intro us hus hok
    rcases hBlk with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      mvEnv0, mvTc0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      rfl, hMvTc0, hmH0⟩
    obtain ⟨mvEnv1, mvTc1, Rmv1, hTc1, hmH1, hS1⟩ := hMvH us hus hok
    have hleMv : LkHeapLeOn (HeapReach H (rcSupp mvTc0.bag)) H H1 :=
      hleHb.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd] at hq ⊢; omega
    have hMvTc1 : sfSafeTcInv (H1, ext) blk mvEnv0 mvTc0 :=
      (UnivV2LoopAlignDriverLoopStepBase.dl_alignTc_heap_mono hleMv hMvTc0).1
    have hMemEq : mvTc0.mem (H, ext) blk rt 0#64 mvEnv0 =
        mvTc0.mem (H1, ext) blk rt 0#64 mvEnv0 := by
      funext mx; simp only [LkDecodeTcStateData.mem, LkDecodeExprMapData.mem,
        LkDecodeExprPsetData.mem, lkDecodeModel, lkDecodeRawLive]
    have hmH_m1 : ∃ Rm1, (Eq mH ⋆ Rm1) m1 := ⟨_, by dsimp only [F0] at hm1; fperm hm1⟩
    obtain ⟨Rm1, hmH_m1⟩ := hmH_m1
    have hm1Mv : ∃ Rmv, (mvTc0.mem (H1, ext) blk rt 0#64 mvEnv0 ⋆ Rmv) m1 := by
      have h0 := sep_mono (P := Eq mH) (fun _ he => he ▸ hmH0) hmH_m1
      exact ⟨_, by rw [← hMemEq]; fperm h0⟩
    obtain ⟨Rmv, hm1Mv⟩ := hm1Mv
    have hmMv1_0 : ∃ R1, (mvTc1.mem (H, ext) blk rt 0#64 mvEnv1 ⋆ R1) m := by
      have h0 := sep_mono (P := Eq mH) (fun _ he => he ▸ hmH1) hmH_m; exact ⟨_, by fperm h0⟩
    have hmMv0_0 : ∃ R0, (mvTc0.mem (H, ext) blk rt 0#64 mvEnv0 ⋆ R0) m := by
      have h0 := sep_mono (P := Eq mH) (fun _ he => he ▸ hmH0) hmH_m; exact ⟨_, by fperm h0⟩
    obtain ⟨_, hmMv1_0⟩ := hmMv1_0; obtain ⟨_, hmMv0_0⟩ := hmMv0_0
    obtain ⟨hEnvEq, hVerEq, hEmpTr, hValTr⟩ :=
      tc_sameMem_tcState_transfer hInv0 hInv0 hTc1 hMvTc0.1 hmMv1_0 hmMv0_0
    refine ⟨mvEnv0, mvTc0, Rmv, hMvTc1, hm1Mv, ?_⟩
    rcases hS1 with hNe | hSt | ⟨hVeq, mvPfx, hPfx, hVal⟩
    · exact Or.inl (hEnvEq ▸ hNe)
    · right; left
      rcases hSt with hE0 | ⟨v0, hv0, hEq⟩
      · exact Or.inl (hEmpTr hE0)
      · exact Or.inr ⟨v0, hv0, hVerEq.symm.trans hEq⟩
    · right; right
      obtain ⟨hPfx0, hVal0⟩ := hValTr bud env (fun _ _ _ _ _ _ => False) lkenv lps
        (fun i => us.getD i 0) mvPfx hPfx hVal
      have hPfx' : LiveNameIn H1 mvTc0.ngPfx mvPfx := liveNameIn_mono_on hleMv (heapClosed_reach _
        _)
        (TwoZoneReach.root (by
          unfold rcSupp LkDecodeTcStateData.bag bagAdd bagSingle; simp only [↓reduceIte]; omega))
        hPfx0
      exact ⟨hVerEq.symm.trans hVeq, mvPfx, hPfx',
        tc_cachesValid_mono_on hMvTc0.1 hAlg1.1 hleMv hVal0⟩
  exact hQ rc H1 m1 hleER hRun1
    (fun us hus hok => wi_cacheSoundB_mono_on hT.1 hAlg1.1 hleTd (hTdC us hus hok)) hMv1

private theorem wi_addConst_defn_step
    {rt envPtr : BitVec 64}
    {budSub bud : VBudget} {lkenv lkenv' : LkEnv} {env : Spec.VEnv}
    {H2 H4 : LkHeapMap} {ed : LkDecodeEnvData} {dv : LkDefinitionVal}
    {ty' val' : VExpr} {F_core : Mem 64 → Prop} {m4 : Mem 64}
    (hwf : WFStd3CastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False))
    (hInv : v2Part2EnvInv budSub bud lkenv env)
    (hBud : SfBudAll3ArityOk bud env) (hBudDe : SfBudAll3DefEqOk bud env) (hQUv : SfQuotUvarsOk env)
    (hNoSh : v2TcEnvNoKernelHookShadow lkenv env) (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hal : EnvFreshAligned lkenv env) (hGate : LkDeclStd3GateOk H2 ed (.defnDecl dv))
    (hRef : LkEnvDataReflectsLkEnv H2 ed lkenv)
    (hFresh : lkenv.find? dv.toConstantVal.name = none)
    (hAdd : lkenv.addConst (.defnInfo dv) = some lkenv')
    (hQiEq : lkenv'.quotInit = lkenv.quotInit)
    (hCoreS : (SfEnvLiveCore rt H4 envPtr lkenv' ⋆ F_core) m4)
    (hNmSh : tcNameNoKernelHookShadow dv.toConstantVal.name = true)
    (hTyB8 : tcBound8Expr dv.toConstantVal.type = true) (hLcTy : lkExprLC dv.toConstantVal.type)
    (hValB8 : tcBound8Expr dv.value = true) (hLcVal : lkExprLC dv.value)
    (hnd : dv.toConstantVal.levelParams.Nodup)
    (htrTy : TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.toConstantVal.type ty')
    (htrVal : TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.value val')
    (hTrTyCB : ∀ v : Nat → Nat, (∀ i, v i ≤ 3) →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv
        dv.toConstantVal.levelParams v .empty dv.toConstantVal.type ty')
    (hTrValCB : ∀ v : Nat → Nat, (∀ i, v i ≤ 3) →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv
        dv.toConstantVal.levelParams v .empty dv.value val')
    (hTyWf : ty'.WF dv.toConstantVal.levelParams.length 0)
    (hValWf : val'.WF dv.toConstantVal.levelParams.length 0)
    (hTyUses : ty'.hasConst (fun n => (env.constants n).isNone) = false)
    (hValUses : val'.hasConst (fun n => (env.constants n).isNone) = false)
    (hHasVal : ∀ us, us.length = dv.toConstantVal.levelParams.length → tcOkVal3 us →
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
        dv.toConstantVal.levelParams.length (fun i => us.getD i 0) [] val' ty')
    (hHasValB : ∀ us, us.length = dv.toConstantVal.levelParams.length → tcOkVal3 us →
      HasTypeB (fun k => k ≤ 8) bud env dv.toConstantVal.levelParams.length
        (fun i => us.getD i 0) [] val' ty')
    (hTySortB : ∀ us, us.length = dv.toConstantVal.levelParams.length → tcOkVal3 us →
      ∃ u, u.WF dv.toConstantVal.levelParams.length ∧
        u.eval (fun i => us.getD i 0) ≤ 8 ∧
        HasTypeB (fun k => k ≤ 8) bud env dv.toConstantVal.levelParams.length
          (fun i => us.getD i 0) [] ty' (.sort u)) :
    ∃ (budSub' bud' : VBudget) (lkenv'' : LkEnv) (env' : Spec.VEnv)
      (H4' : LkHeapMap) (F4 : Mem 64 → Prop),
      WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' (fun _ _ _ _ _ _ => False) ∧
      v2Part2EnvInv budSub' bud' lkenv'' env' ∧
      SfBudAll3ArityOk bud' env' ∧ SfBudAll3DefEqOk bud' env' ∧ SfQuotUvarsOk env' ∧
      v2TcEnvNoKernelHookShadow lkenv'' env' ∧ v2TcLkEnvNonIndBound8 lkenv'' ∧
      TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' (fun _ _ _ _ _ _ => False) lkenv'' ∧
      EnvFreshAligned lkenv'' env' ∧ env.LE env' ∧
      LkEnvContainsDecl lkenv'' (.defnDecl dv) ∧ VEnvContainsDecl env' (.defnDecl dv) ∧
      (SfEnvLiveCore rt H4' envPtr lkenv'' ⋆ F4) m4 := by
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  obtain ⟨hTrB, hPi, hApp, hConst, hSort, hNi, hDown, hBud3C, hBud3D, hQi0⟩ := hInv
  have htr := hTrB.1; have hSubLE := hwf.sub_le; have hUses := hNi.2.1
  let nm := lkNameToVName dv.toConstantVal.name
  let uv := dv.toConstantVal.levelParams.length
  let dfNew : VDefEq := ⟨uv, .const nm (VLevel.params uv), val', ty'⟩
  let budSub' := budDefn8Sub budSub nm uv ty' val' tcOkVal3
  let bud' := budDefn8 bud nm uv ty' val' tcOkVal3
  let env' := (env.addConstRaw nm ⟨uv, ty'⟩).addDefEq dfNew
  have hpol : Std3DeclPolicy env lkenv (.defnDecl dv) :=
    lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook hGate hRef (fun _ _ h => by cases h)
  have hFreshV : env.constants nm = none := hal _ hFresh
  have hHk := hpol.2 ty' val'
  have hNotQ : nm ≠ vNameQuot ∧ nm ≠ vNameQuotMk ∧ nm ≠ vNameQuotLift ∧ nm ≠ vNameQuotInd :=
    ⟨fun h => hGate.2.1.1 (wi_lkNameToVName_inj (by rwa [lkNameToVName_lkStrName1])),
     fun h => hGate.2.1.2.1 (wi_lkNameToVName_inj (by rwa [lkNameToVName_lkStrName2])),
     fun h => hGate.2.1.2.2.1 (wi_lkNameToVName_inj (by rwa [lkNameToVName_lkStrName2])),
     fun h => hGate.2.1.2.2.2 (wi_lkNameToVName_inj (by rwa [lkNameToVName_lkStrName2]))⟩
  have hstepCast := ad_addDeclCastB_defn8 (budSub := budSub) (bud := bud) (env := env) (oc := oc)
    (nm := nm) (uv := uv) (ty' := ty') (val' := val') (okVal := tcOkVal3) hSubLE hFreshV hHk
    hTyWf hValWf hTyUses hValUses hHasVal
  have hOcEq : (fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.defn nm uv ty' val') I np ni nf nrecs curIdx) =
      (fun _ _ _ _ _ _ => False) := by
    funext I np ni nf nrecs curIdx; simp [DeclOneCtorField]
  have hwf' : WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' (fun _ _ _ _ _ _ => False) := by
    have h0 := WFStd3CastB.decl hwf hstepCast; rwa [hOcEq] at h0
  have hle := hstepCast.le
  have htr' := trEnvCastB_addConst_cic htr hwf' hle hAdd hnd htrTy
    (by simp [env', Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, LkConstInfo.name,
      LkConstInfo.toConstantVal, nm, uv])
    (fun dv0 hci _ => by injection hci with hEq; subst hEq; exact ⟨val', htrVal, Or.inr rfl⟩)
  have hLeC : ∀ c us, bud.okConst c us → bud'.okConst c us := fun c us h => by
    dsimp only [bud', budDefn8]; by_cases hc : c = nm
    · rw [ite_eq_left hc]; exact hBud3C c us h
    · rw [ite_eq_right hc]; exact h
  have hLeD : ∀ df us, bud.okDefEq df us → bud'.okDefEq df us := fun df us h => by
    dsimp only [bud', budDefn8]; by_cases hd : df = dfNew
    · rw [ite_eq_left hd]; exact hBud3D df us h
    · rw [ite_eq_right hd]; exact h
  have hOldNeDf : ∀ df, env.defeqs df → df ≠ dfNew := fun df hdf hEq => by
    subst hEq; have hU := hUses.2 _ hdf; simp [dfNew, VExpr.hasConst, hFreshV] at hU
  have hLift := fun {U v Γ a b T} (h : IsDefEqCastB (fun k => k ≤ 8) bud env oc U v Γ a b T) =>
    isDefEqCastB_mono_env hle (fun c us _ ho => hLeC c us ho) (fun df us _ ho => hLeD df us ho)
      id h
  have hTrB' : v2TrEnvCastB budSub' bud' env' lkenv' := by
    refine ⟨htr', fun nm0 ci0 vc0 hf0 hc0 v hv3 => ?_, fun nm0 dv0 vc0 v0 hf0 hs0 hc0 hts0 v hv3 =>
      ?_⟩
    · rw [wi_addConst_find? hAdd] at hf0
      by_cases he : nm0 = dv.toConstantVal.name
      · subst he
        simp only [LkConstInfo.name, LkConstInfo.toConstantVal, beq_self_eq_true, ↓reduceIte,
          Option.some.injEq] at hf0; subst hf0
        simp only [env', Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, nm, ↓reduceIte] at hc0
        injection hc0 with hvc; subst hvc
        exact wi_trExprCastB_mono_env_lk hle hLeC hLeD hLkNi (hTrTyCB v hv3)
      · have hbf : (nm0 == dv.toConstantVal.name) = false := beq_eq_false_iff_ne.mpr he
        simp only [LkConstInfo.name, LkConstInfo.toConstantVal, hbf, Bool.false_eq_true,
          ↓reduceIte] at hf0
        have hneV : lkNameToVName nm0 ≠ nm := fun h => he (wi_lkNameToVName_inj h)
        simp only [env', Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hneV, ↓reduceIte] at hc0
        exact wi_trExprCastB_mono_env_lk hle hLeC hLeD hLkNi (hTrB.2.1 nm0 ci0 vc0 hf0 hc0 v hv3)
    · unfold LkEnv.findDefn? at hf0; rw [wi_addConst_find? hAdd] at hf0
      by_cases he : nm0 = dv.toConstantVal.name
      · subst he
        simp only [LkConstInfo.name, LkConstInfo.toConstantVal, beq_self_eq_true, ↓reduceIte,
          Option.some.injEq] at hf0; subst hf0
        have hEqV : v0 = val' := trExprS_eq_of_noProj (tc_bound8Expr_noProj hValB8) hts0
          (wi_trExprS_of_noProj_mono hle (tc_bound8Expr_noProj hValB8) htrVal)
        subst hEqV
        exact wi_trExprCastB_mono_env_lk hle hLeC hLeD hLkNi (hTrValCB v hv3)
      · have hbf : (nm0 == dv.toConstantVal.name) = false := beq_eq_false_iff_ne.mpr he
        simp only [LkConstInfo.name, LkConstInfo.toConstantVal, hbf, Bool.false_eq_true,
          ↓reduceIte] at hf0
        cases hfd : lkenv.find? nm0 with
        | none => rw [hfd] at hf0; cases hf0
        | some ci0 =>
          rw [hfd] at hf0; cases ci0 with
          | defnInfo dv1 =>
            injection hf0 with hEq; subst hEq
            have hneV : lkNameToVName nm0 ≠ nm := fun h => he (wi_lkNameToVName_inj h)
            simp only [env', Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hneV, ↓reduceIte] at hc0
            have hB80 := (hLkNi nm0 (.defnInfo dv1) hfd).2.2.2.1
            obtain ⟨_, val0', _, htsOld0, _⟩ := htr.defns_tr nm0 dv1
              (by simp [LkEnv.findDefn?, hfd]) hs0
            have hEqV : v0 = val0' := trExprS_eq_of_noProj (tc_bound8Expr_noProj hB80) hts0
              (wi_trExprS_of_noProj_mono hle (tc_bound8Expr_noProj hB80) htsOld0)
            subst hEqV
            exact wi_trExprCastB_mono_env_lk hle hLeC hLeD hLkNi
              (hTrB.2.2 nm0 dv1 vc0 v0 (by simp [LkEnv.findDefn?, hfd]) hs0 hc0 htsOld0 v hv3)
          | axInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _
          | inductInfo _ | ctorInfo _ | recInfo _ => cases hf0
  have hPi' : DefEqsPiInvCastB (fun k => k ≤ 8) bud' env' oc := by
    intro df us hdf hl hok
    rcases hdf with hOld | rfl
    · have hok0 : bud.okDefEq df us := by
        dsimp only [bud', budDefn8] at hok; rwa [ite_eq_right (hOldNeDf df hOld)] at hok
      have h0 := hPi df us hOld hl hok0
      exact ⟨fun A B hL => let ⟨uA, uB, h1, h2, h3, h4⟩ := h0.1 A B hL
          ⟨uA, uB, h1, h2, hLift h3, hLift h4⟩,
        fun A B hR => let ⟨uA, uB, h1, h2, h3, h4⟩ := h0.2 A B hR
          ⟨uA, uB, h1, h2, hLift h3, hLift h4⟩⟩
    · dsimp only [bud', budDefn8] at hok; rw [ite_eq_left rfl] at hok
      refine ⟨(fun _ _ hL => by cases hL), fun A B hR => ?_⟩
      obtain ⟨uA, uB, h1, h2, h3, h4⟩ :=
        (isDefEqCastB_pi_inv_both hwf.closed hPi (fun h => False.elim h) (hHasVal us hl hok)).1
          A B hR
      exact ⟨uA, uB, h1, h2, hLift h3, hLift h4⟩
  have hApp' : DefEqsAppInvCastB (fun k => k ≤ 8) bud' env' oc := by
    intro df us hdf hl hok
    rcases hdf with hOld | rfl
    · have hok0 : bud.okDefEq df us := by
        dsimp only [bud', budDefn8] at hok; rwa [ite_eq_right (hOldNeDf df hOld)] at hok
      have h0 := hApp df us hOld hl hok0
      exact ⟨fun f a hL => let ⟨A, B, h1, h2⟩ := h0.1 f a hL; ⟨A, B, hLift h1, hLift h2⟩,
        fun f a hR => let ⟨A, B, h1, h2⟩ := h0.2 f a hR; ⟨A, B, hLift h1, hLift h2⟩⟩
    · dsimp only [bud', budDefn8] at hok; rw [ite_eq_left rfl] at hok
      refine ⟨(fun _ _ hL => by cases hL), fun f a hR => ?_⟩
      obtain ⟨A, B, h1, h2⟩ :=
        (isDefEqCastB_app_inv_both hwf.closed hApp (fun h => False.elim h) (hHasVal us hl hok)).1
          f a hR
      exact ⟨A, B, hLift h1, hLift h2⟩
  have hConst' : DefEqsConstInvB bud' env' := by
    intro df us hdf hl hok
    rcases hdf with hOld | rfl
    · have hok0 : bud.okDefEq df us := by
        dsimp only [bud', budDefn8] at hok; rwa [ite_eq_right (hOldNeDf df hOld)] at hok
      have h0 := hConst df us hOld hl hok0
      exact ⟨fun c ls hL => let ⟨ci0, hc0, h1, h2⟩ := h0.1 c ls hL
          ⟨ci0, hle.1 c ci0 hc0, h1, hLeC c _ h2⟩,
        fun c ls hR => let ⟨ci0, hc0, h1, h2⟩ := h0.2 c ls hR
          ⟨ci0, hle.1 c ci0 hc0, h1, hLeC c _ h2⟩⟩
    · dsimp only [bud', budDefn8] at hok; rw [ite_eq_left rfl] at hok
      refine ⟨fun c ls hL => ?_, fun c ls hR => ?_⟩
      · injection hL with hc hls; subst hc; subst hls
        refine ⟨⟨uv, ty'⟩, by simp [env', Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw],
          by simp [VLevel.params], ?_⟩
        rw [wi_vLevel_params_map_eval uv us hl]
        dsimp only [bud', budDefn8]; rw [ite_eq_left rfl]; exact hok
      · obtain ⟨ci0, hc0, h1, h2⟩ :=
          (isDefEqCastB_const_inv_both hConst (hHasVal us hl hok)).1 c ls hR
        exact ⟨ci0, hle.1 c ci0 hc0, h1, hLeC c _ h2⟩
  have hSort' : DefEqsSortInvCastB (fun k => k ≤ 8) bud' env' := by
    intro df us hdf hl hok
    rcases hdf with hOld | rfl
    · have hok0 : bud.okDefEq df us := by
        dsimp only [bud', budDefn8] at hok; rwa [ite_eq_right (hOldNeDf df hOld)] at hok
      exact hSort df us hOld hl hok0
    · dsimp only [bud', budDefn8] at hok; rw [ite_eq_left rfl] at hok
      exact ⟨(fun _ hL => by cases hL),
        fun u hR => (isDefEqCastB_sort_inv_both hSort (hHasVal us hl hok)).1 u hR⟩
  have hNi' : V2NonIndGEnvState boundedHierarchy8 bud' env' :=
    v2ni_addDefn boundedHierarchy8 hNi hFreshV hTyWf hValWf hTyUses hValUses
      (fun c ci0 us hc => by
        have hne : c ≠ nm := fun h => by subst h; rw [hFreshV] at hc; cases hc
        simp [bud', budDefn8, hne])
      (fun df us hdf => by
        have hne := hOldNeDf df hdf; dsimp only [bud', budDefn8]; rw [ite_eq_right hne])
      (fun us _ hok => by
        dsimp only [bud', budDefn8] at hok ⊢; rw [ite_eq_left rfl] at hok ⊢; exact hok)
      (fun us hl hok => hHasValB us hl (by
        rcases hok with h1 | h2
        · dsimp only [bud', budDefn8] at h1; rwa [ite_eq_left rfl] at h1
        · dsimp only [bud', budDefn8] at h2; rwa [ite_eq_left rfl] at h2))
      (fun us hl hok => hTySortB us hl (by
        rcases hok with h1 | h2
        · dsimp only [bud', budDefn8] at h1; rwa [ite_eq_left rfl] at h1
        · dsimp only [bud', budDefn8] at h2; rwa [ite_eq_left rfl] at h2))
  have hContLk := lkEnvContainsDecl_defn_of_addConst hAdd
  exact ⟨budSub', bud', lkenv', env', H4, _, hwf',
    ⟨hTrB', hPi', hApp', hConst', hSort', hNi', sfBudDownClosed_budDefn8 hDown nm uv ty' val',
     (fun c ws hok => by
       dsimp only [bud', budDefn8] at hok; by_cases hc : c = nm
       · rw [ite_eq_left hc] at hok; exact hok
       · rw [ite_eq_right hc] at hok; exact hBud3C c ws hok),
     (fun df ws hok => by
       dsimp only [bud', budDefn8] at hok; by_cases hd : df = dfNew
       · rw [ite_eq_left hd] at hok; exact hok
       · rw [ite_eq_right hd] at hok; exact hBud3D df ws hok),
     hQiEq.trans hQi0⟩,
    wi_budAll3Arity_addDefn hBud, wi_budAll3DefEq_addDefn hUses hFreshV hBudDe,
    wi_quotUvarsOk_addConstRaw hQUv hNotQ.1 hNotQ.2.1 hNotQ.2.2.1 hNotQ.2.2.2,
    wi_noKernelHookShadow_addConstRaw hQiEq hNoSh (wi_root_not_in_hooks_of_bool hNmSh)
      hNotQ.1 hNotQ.2.1 hNotQ.2.2.1 hNotQ.2.2.2,
    wi_lkEnvNonIndBound8_addConst hLkNi hAdd ⟨hGate.1, hTyB8, hLcTy, hValB8, hLcVal⟩,
    htr', envFreshAligned_addDefn hal hAdd, hle,
    hContLk, lkEnvContainsDecl_to_vEnv htr' hContLk, hCoreS⟩

theorem v2Part2_addConst_fullCic_step
    {rt envPtr opsRaw : BitVec 64} {addrs : LkTcCallbackAddrs}
    {budSub bud : VBudget} {lkenv lkenv' : LkEnv} {env : Spec.VEnv}
    {H2 : LkHeapMap} {ed : LkDecodeEnvData} {decl : LkDecl} {ci : LkConstInfo}
    {Roots : BitVec 64 → Prop} {m4 : Mem 64}
    (hwf : WFStd3CastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False))
    (hInv : v2Part2EnvInv budSub bud lkenv env)
    (hBud : SfBudAll3ArityOk bud env) (hBudDe : SfBudAll3DefEqOk bud env) (hQUv : SfQuotUvarsOk env)
    (hNoSh : v2TcEnvNoKernelHookShadow lkenv env) (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hal : EnvFreshAligned lkenv env) (hGate : LkDeclStd3GateOk H2 ed decl)
    (hRef : LkEnvDataReflectsLkEnv H2 ed lkenv) (hFresh : lkenv.find? ci.name = none)
    (hAdd : lkenv.addConst ci = some lkenv')
    (hDen' :
      sfOpsDenEnvFramedWf rt addrs opsRaw H2 Roots emp (fun _ => True) false m4 envPtr lkenv')
    (hKind :
      (∃ av ty', decl = .axDecl av ∧ ci = .axInfo av ∧
        av.toConstantVal.levelParams.Nodup ∧ lkExprLC av.toConstantVal.type ∧
        TrExprS env lkenv av.toConstantVal.levelParams .empty av.toConstantVal.type ty' ∧
        (∀ v : Nat → Nat, (∀ i, v i ≤ 3) →
          TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv
            av.toConstantVal.levelParams v .empty av.toConstantVal.type ty') ∧
        ty'.WF av.toConstantVal.levelParams.length 0 ∧
        ty'.hasConst (fun n => (env.constants n).isNone) = false ∧
        (∀ us, us.length = av.toConstantVal.levelParams.length → tcOkVal3 us →
          ∃ u, u.WF av.toConstantVal.levelParams.length ∧
            u.eval (fun i => us.getD i 0) ≤ 8 ∧
            HasTypeB (fun k => k ≤ 8) bud env av.toConstantVal.levelParams.length
              (fun i => us.getD i 0) [] ty' (.sort u)) ∧
        Std3DeclPolicy env lkenv (.axDecl av)) ∨
      (∃ dv ty' val', decl = .defnDecl dv ∧ ci = .defnInfo dv ∧
        tcNameNoKernelHookShadow dv.toConstantVal.name = true ∧
        tcBound8Expr dv.toConstantVal.type = true ∧ lkExprLC dv.toConstantVal.type ∧
        tcBound8Expr dv.value = true ∧ lkExprLC dv.value ∧
        dv.toConstantVal.levelParams.Nodup ∧
        TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.toConstantVal.type ty' ∧
        TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.value val' ∧
        (∀ v : Nat → Nat, (∀ i, v i ≤ 3) →
          TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv
            dv.toConstantVal.levelParams v .empty dv.toConstantVal.type ty') ∧
        (∀ v : Nat → Nat, (∀ i, v i ≤ 3) →
          TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv
            dv.toConstantVal.levelParams v .empty dv.value val') ∧
        ty'.WF dv.toConstantVal.levelParams.length 0 ∧
        val'.WF dv.toConstantVal.levelParams.length 0 ∧
        ty'.hasConst (fun n => (env.constants n).isNone) = false ∧
        val'.hasConst (fun n => (env.constants n).isNone) = false ∧
        (∀ us, us.length = dv.toConstantVal.levelParams.length → tcOkVal3 us →
          HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
            dv.toConstantVal.levelParams.length (fun i => us.getD i 0) [] val' ty') ∧
        (∀ us, us.length = dv.toConstantVal.levelParams.length → tcOkVal3 us →
          HasTypeB (fun k => k ≤ 8) bud env dv.toConstantVal.levelParams.length
            (fun i => us.getD i 0) [] val' ty') ∧
        (∀ us, us.length = dv.toConstantVal.levelParams.length → tcOkVal3 us →
          ∃ u, u.WF dv.toConstantVal.levelParams.length ∧
            u.eval (fun i => us.getD i 0) ≤ 8 ∧
            HasTypeB (fun k => k ≤ 8) bud env dv.toConstantVal.levelParams.length
              (fun i => us.getD i 0) [] ty' (.sort u))) ∨
      (∃ tv ty' val', decl = .thmDecl tv ∧ ci = .thmInfo tv ∧
        tcNameNoKernelHookShadow tv.toConstantVal.name = true ∧
        tcBound8Expr tv.toConstantVal.type = true ∧ lkExprLC tv.toConstantVal.type ∧
        tcBound8Expr tv.value = true ∧ lkExprLC tv.value ∧
        tv.toConstantVal.levelParams.Nodup ∧
        TrExprS env lkenv tv.toConstantVal.levelParams .empty tv.toConstantVal.type ty' ∧
        TrExprS env lkenv tv.toConstantVal.levelParams .empty tv.value val' ∧
        (∀ v : Nat → Nat, (∀ i, v i ≤ 3) →
          TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv
            tv.toConstantVal.levelParams v .empty tv.toConstantVal.type ty') ∧
        ty'.WF tv.toConstantVal.levelParams.length 0 ∧
        val'.WF tv.toConstantVal.levelParams.length 0 ∧
        ty'.hasConst (fun n => (env.constants n).isNone) = false ∧
        val'.hasConst (fun n => (env.constants n).isNone) = false ∧
        (∀ us, us.length = tv.toConstantVal.levelParams.length → tcOkVal3 us →
          HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
            tv.toConstantVal.levelParams.length (fun i => us.getD i 0) [] val' ty') ∧
        (∀ us, us.length = tv.toConstantVal.levelParams.length → tcOkVal3 us →
          ∃ u, u.WF tv.toConstantVal.levelParams.length ∧
            u.eval (fun i => us.getD i 0) ≤ 8 ∧
            HasTypeB (fun k => k ≤ 8) bud env tv.toConstantVal.levelParams.length
              (fun i => us.getD i 0) [] ty' (.sort u)))) :
    ∃ (budSub' bud' : VBudget) (lkenv'' : LkEnv) (env' : Spec.VEnv)
      (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
      WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' (fun _ _ _ _ _ _ => False) ∧
      v2Part2EnvInv budSub' bud' lkenv'' env' ∧
      SfBudAll3ArityOk bud' env' ∧ SfBudAll3DefEqOk bud' env' ∧ SfQuotUvarsOk env' ∧
      v2TcEnvNoKernelHookShadow lkenv'' env' ∧ v2TcLkEnvNonIndBound8 lkenv'' ∧
      TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' (fun _ _ _ _ _ _ => False) lkenv'' ∧
      EnvFreshAligned lkenv'' env' ∧ env.LE env' ∧
      LkEnvContainsDecl lkenv'' decl ∧ VEnvContainsDecl env' decl ∧
      (SfEnvLiveCore rt H4 envPtr lkenv'' ⋆ F4) m4 := by
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  obtain ⟨hTrB, hPi, hApp, hConst, hSort, hNi, hDown, hBud3C, hBud3D, hQi0⟩ := hInv
  have htr := hTrB.1
  have hSubLE := hwf.sub_le
  have hUses := hNi.2.1
  have hQiEq : lkenv'.quotInit = lkenv.quotInit := by
    unfold LkEnv.addConst at hAdd
    by_cases hc : lkenv.contains ci.name
    · rw [ite_eq_left hc] at hAdd; cases hAdd
    · rw [ite_eq_right hc] at hAdd; injection hAdd with hEq; subst hEq; rfl
  rcases hDen' with ⟨H4, _, _, F4, es4, cap4, len4, tomb4, ver4, up4, qi4, tl4, sl4, _, _, hC4, _⟩
  have hCoreS : (SfEnvLiveCore rt H4 envPtr lkenv' ⋆
      (lkAddDeclTcOpsMem opsRaw addrs.checkFn addrs.ensureSortFn addrs.isPropFn addrs.isDefEqFn
        addrs.addIndFn addrs.tcCtx _ _ ⋆ emp ⋆ F4)) m4 :=
    sep_mono (P := SfEnvLiveCoreAt rt H4 envPtr lkenv' es4 cap4 len4 tomb4 ver4 up4 qi4 tl4 sl4)
      (fun _ hx => ⟨es4, cap4, len4, tomb4, ver4, up4, qi4, tl4, sl4, hx⟩) (by fperm hC4)
  -- Shared preservation of `DefEqs{Pi,App,Const,Sort}InvCastB` for pure `addConstRaw` (`ax`/`thm`).
  have hAddConstDefEqs : ∀ {nm : VName} {uv : Nat} {ty' : VExpr},
      env.constants nm = none →
      let bud' := budThm8 bud nm tcOkVal3
      let env' := env.addConstRaw nm ⟨uv, ty'⟩
      DefEqsPiInvCastB (fun k => k ≤ 8) bud' env' oc ∧
      DefEqsAppInvCastB (fun k => k ≤ 8) bud' env' oc ∧
      DefEqsConstInvB bud' env' ∧
      DefEqsSortInvCastB (fun k => k ≤ 8) bud' env' := by
    intro nm uv ty' hFrV
    have hLeE : env.LE (env.addConstRaw nm ⟨uv, ty'⟩) := Spec.VEnv.le_addConstRaw hFrV
    have hLeC : ∀ c us, bud.okConst c us → (budThm8 bud nm tcOkVal3).okConst c us := fun c us h =>
      by
      dsimp only [budThm8]; by_cases hc : c = nm
      · rw [ite_eq_left hc]; exact hBud3C c us h
      · rw [ite_eq_right hc]; exact h
    have hLift := fun {U v Γ a b T} (h : IsDefEqCastB (fun k => k ≤ 8) bud env oc U v Γ a b T) =>
      isDefEqCastB_mono_env hLeE (fun c us _ ho => hLeC c us ho) (fun _ _ _ ho => ho) id h
    refine ⟨fun df us hdf hl hok => ?_, fun df us hdf hl hok => ?_,
      fun df us hdf hl hok => ?_, fun df us hdf hl hok => hSort df us hdf hl hok⟩
    · have h0 := hPi df us hdf hl hok
      exact ⟨fun A B hL => let ⟨uA, uB, h1, h2, h3, h4⟩ := h0.1 A B hL
          ⟨uA, uB, h1, h2, hLift h3, hLift h4⟩,
        fun A B hR => let ⟨uA, uB, h1, h2, h3, h4⟩ := h0.2 A B hR
          ⟨uA, uB, h1, h2, hLift h3, hLift h4⟩⟩
    · have h0 := hApp df us hdf hl hok
      exact ⟨fun f a hL => let ⟨A, B, h1, h2⟩ := h0.1 f a hL; ⟨A, B, hLift h1, hLift h2⟩,
        fun f a hR => let ⟨A, B, h1, h2⟩ := h0.2 f a hR; ⟨A, B, hLift h1, hLift h2⟩⟩
    · have h0 := hConst df us hdf hl hok
      exact ⟨fun c ls hL => let ⟨ci0, hc0, h1, h2⟩ := h0.1 c ls hL
          ⟨ci0, hLeE.1 c ci0 hc0, h1, hLeC c _ h2⟩,
        fun c ls hR => let ⟨ci0, hc0, h1, h2⟩ := h0.2 c ls hR
          ⟨ci0, hLeE.1 c ci0 hc0, h1, hLeC c _ h2⟩⟩
  rcases hKind with
    ⟨av, ty', rfl, rfl, hnd, hLcTy, htrTy, hTrTyCB, hTyWf, hTyUses, hTySortB, hPolAx⟩ |
    ⟨dv, ty', val', rfl, rfl, hNmSh, hTyB8, hLcTy, hValB8, hLcVal, hnd, htrTy, htrVal,
      hTrTyCB, hTrValCB, hTyWf, hValWf, hTyUses, hValUses, hHasVal, hHasValB, hTySortB⟩ |
    ⟨tv, ty', val', rfl, rfl, hNmSh, hTyB8, hLcTy, hValB8, hLcVal, hnd, htrTy, htrVal,
      hTrTyCB, hTyWf, hValWf, hTyUses, hValUses, hHasVal, hTySortB⟩
  · -- Case 1: `.axDecl av` (using `budThm8 ... tcOkVal3`!)
    let nm := lkNameToVName av.toConstantVal.name
    let uv := av.toConstantVal.levelParams.length
    have hFreshV : env.constants nm = none := hal _ hFresh
    have hSafe3 := hPolAx.2 ty' htrTy
    have hRootAx : match vNameRootStr nm with
        | none => True | some r => r ∉ v2TcKernelHookRoots := by
      simp only [VDecl.IsStd3Safe] at hSafe3
      rcases hSafe3 with ⟨hnm, _, _⟩ | ⟨hnm, _, _⟩ | ⟨hnm, _, _⟩ <;> rw [show nm = _ from hnm] <;>
        exact wi_str_not_mem_hookRoots ⟨by decide, by decide, by decide, by decide, by decide,
          by decide, by decide⟩
    have hNotQ : nm ≠ vNameQuot ∧ nm ≠ vNameQuotMk ∧ nm ≠ vNameQuotLift ∧ nm ≠ vNameQuotInd := by
      simp only [VDecl.IsStd3Safe] at hSafe3
      rcases hSafe3 with ⟨hnm, _, _⟩ | ⟨hnm, _, _⟩ | ⟨hnm, _, _⟩ <;> rw [show nm = _ from hnm]
      · exact ⟨fun h => by
            simp [vNamePropext, vNameQuot, VName.mkStr1] at h
            exact absurd (String.toUTF8_toList_inj h) (by decide),
          fun h => by simp [vNamePropext, vNameQuotMk, VName.mkStr1, VName.mkStr2] at h,
          fun h => by simp [vNamePropext, vNameQuotLift, VName.mkStr1, VName.mkStr2] at h,
          fun h => by simp [vNamePropext, vNameQuotInd, VName.mkStr1, VName.mkStr2] at h⟩
      · exact ⟨fun h => by simp [vNameQuotSound, vNameQuot, VName.mkStr1, VName.mkStr2] at h,
          fun h => by
            simp [vNameQuotSound, vNameQuotMk, VName.mkStr1, VName.mkStr2] at h
            exact absurd (String.toUTF8_toList_inj h) (by decide),
          fun h => by
            simp [vNameQuotSound, vNameQuotLift, VName.mkStr1, VName.mkStr2] at h
            exact absurd (String.toUTF8_toList_inj h) (by decide),
          fun h => by
            simp [vNameQuotSound, vNameQuotInd, VName.mkStr1, VName.mkStr2] at h
            exact absurd (String.toUTF8_toList_inj h) (by decide)⟩
      · exact ⟨fun h => by simp [vNameClassicalChoice, vNameQuot, VName.mkStr1, VName.mkStr2] at h,
          fun h => by
            simp [vNameClassicalChoice, vNameQuotMk, VName.mkStr1, VName.mkStr2] at h
            exact absurd (String.toUTF8_toList_inj h.1) (by decide),
          fun h => by
            simp [vNameClassicalChoice, vNameQuotLift, VName.mkStr1, VName.mkStr2] at h
            exact absurd (String.toUTF8_toList_inj h.1) (by decide),
          fun h => by
            simp [vNameClassicalChoice, vNameQuotInd, VName.mkStr1, VName.mkStr2] at h
            exact absurd (String.toUTF8_toList_inj h.1) (by decide)⟩
    have hstepCast : AddDeclCastB (fun k => k ≤ 8) budSub bud env oc (.ax nm uv ty')
        (budThm8 budSub nm tcOkVal3) (budThm8 bud nm tcOkVal3) (env.addConstRaw nm ⟨uv, ty'⟩) := by
      simp only [VDecl.IsStd3Safe] at hSafe3
      rcases hSafe3 with ⟨hnm, huv, hty⟩ | ⟨hnm, huv, hty⟩ | ⟨hnm, huv, hty⟩
      · rw [show nm = vNamePropext from hnm] at hFreshV ⊢
        rw [hty] at hTyUses ⊢; rw [show uv = 0 from huv]
        exact .axPropext hFreshV
          (fun h0 => by simp [vPropextType, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
          (fun h0 => by simp [vPropextType, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
          (by funext c us; simp only [budThm8, hSubLE.1]) hSubLE.2
          (fun c us hne hok => by dsimp only [budThm8] at hok; rwa [ite_eq_right hne] at hok)
          (fun _ _ h => h) (fun _ _ h => h)
      · rw [show nm = vNameQuotSound from hnm] at hFreshV ⊢
        rw [hty] at hTyUses ⊢; rw [show uv = 1 from huv]
        exact .axQuotSound hFreshV
          (fun h0 => by
            simp [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
          (fun h0 => by
            simp [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
          (fun h0 => by
            simp [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
          (by funext c us; simp only [budThm8, hSubLE.1]) hSubLE.2
          (fun c us hne hok => by dsimp only [budThm8] at hok; rwa [ite_eq_right hne] at hok)
          (fun _ _ h => h) (fun _ _ h => h)
          (fun u hok => by
            dsimp only [budThm8] at hok; rw [ite_eq_left rfl] at hok
            have h3 := hok u List.mem_cons_self; omega)
      · rw [show nm = vNameClassicalChoice from hnm] at hFreshV ⊢
        rw [hty] at hTyUses ⊢; rw [show uv = 1 from huv]
        exact .axClassicalChoice hFreshV
          (fun h0 => by simp [vClassicalChoiceType, VExpr.hasConst, h0] at hTyUses)
          (by funext c us; simp only [budThm8, hSubLE.1]) hSubLE.2
          (fun c us hne hok => by dsimp only [budThm8] at hok; rwa [ite_eq_right hne] at hok)
          (fun _ _ h => h) (fun _ _ h => h)
          (fun u hok => by
            dsimp only [budThm8] at hok; rw [ite_eq_left rfl] at hok
            have h3 := hok u List.mem_cons_self; omega)
    have hOcEq : (fun I np ni nf nrecs curIdx =>
        False ∨ DeclOneCtorField (.ax nm uv ty') I np ni nf nrecs curIdx) =
        (fun _ _ _ _ _ _ => False) := by
      funext I np ni nf nrecs curIdx; simp [DeclOneCtorField]
    have hwf' : WFStd3CastB (fun k => k ≤ 8) (budThm8 budSub nm tcOkVal3)
        (budThm8 bud nm tcOkVal3) (env.addConstRaw nm ⟨uv, ty'⟩) (fun _ _ _ _ _ _ => False) := by
      have h0 := WFStd3CastB.decl hwf hstepCast; rwa [hOcEq] at h0
    have hle := hstepCast.le
    have htr' := trEnvCastB_addConst_cic htr hwf' hle hAdd hnd htrTy
      (by simp [Spec.VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal, nm, uv])
      (fun _ hc => by cases hc)
    have hLeC : ∀ c us, bud.okConst c us → (budThm8 bud nm tcOkVal3).okConst c us := fun c us h =>
      by
      dsimp only [budThm8]; by_cases hc : c = nm
      · rw [ite_eq_left hc]; exact hBud3C c us h
      · rw [ite_eq_right hc]; exact h
    have hTrB' : v2TrEnvCastB (budThm8 budSub nm tcOkVal3) (budThm8 bud nm tcOkVal3)
        (env.addConstRaw nm ⟨uv, ty'⟩) lkenv' := by
      refine ⟨htr', fun nm0 ci0 vc0 hf0 hc0 v hv3 => ?_,
        fun nm0 dv0 vc0 v0 hf0 hs0 hc0 hts0 v hv3 => ?_⟩
      · rw [wi_addConst_find? hAdd] at hf0
        by_cases he : nm0 = av.toConstantVal.name
        · subst he
          simp only [LkConstInfo.name, LkConstInfo.toConstantVal, beq_self_eq_true, ↓reduceIte,
            Option.some.injEq] at hf0; subst hf0
          simp only [Spec.VEnv.addConstRaw, nm, ↓reduceIte] at hc0
          injection hc0 with hvc; subst hvc
          exact wi_trExprCastB_mono_env_lk hle hLeC (fun _ _ h => h) hLkNi (hTrTyCB v hv3)
        · have hbf : (nm0 == av.toConstantVal.name) = false := beq_eq_false_iff_ne.mpr he
          simp only [LkConstInfo.name, LkConstInfo.toConstantVal, hbf, Bool.false_eq_true,
            ↓reduceIte] at hf0
          have hneV : lkNameToVName nm0 ≠ nm := fun h => he (wi_lkNameToVName_inj h)
          simp only [Spec.VEnv.addConstRaw, hneV, ↓reduceIte] at hc0
          exact wi_trExprCastB_mono_env_lk hle hLeC (fun _ _ h => h) hLkNi
            (hTrB.2.1 nm0 ci0 vc0 hf0 hc0 v hv3)
      · unfold LkEnv.findDefn? at hf0; rw [wi_addConst_find? hAdd] at hf0
        by_cases he : nm0 = av.toConstantVal.name
        · subst he
          simp only [LkConstInfo.name, LkConstInfo.toConstantVal, beq_self_eq_true,
            ↓reduceIte] at hf0; cases hf0
        · have hbf : (nm0 == av.toConstantVal.name) = false := beq_eq_false_iff_ne.mpr he
          simp only [LkConstInfo.name, LkConstInfo.toConstantVal, hbf, Bool.false_eq_true,
            ↓reduceIte] at hf0
          cases hfd : lkenv.find? nm0 with
          | none => rw [hfd] at hf0; cases hf0
          | some ci0 =>
            rw [hfd] at hf0; cases ci0 with
            | defnInfo dv1 =>
              injection hf0 with hEq; subst hEq
              have hneV : lkNameToVName nm0 ≠ nm := fun h => he (wi_lkNameToVName_inj h)
              simp only [Spec.VEnv.addConstRaw, hneV, ↓reduceIte] at hc0
              have hB80 := (hLkNi nm0 (.defnInfo dv1) hfd).2.2.2.1
              obtain ⟨_, val0', _, htsOld0, _⟩ := htr.defns_tr nm0 dv1
                (by simp [LkEnv.findDefn?, hfd]) hs0
              have hEqV : v0 = val0' := trExprS_eq_of_noProj (tc_bound8Expr_noProj hB80) hts0
                (wi_trExprS_of_noProj_mono hle (tc_bound8Expr_noProj hB80) htsOld0)
              subst hEqV
              exact wi_trExprCastB_mono_env_lk hle hLeC (fun _ _ h => h) hLkNi
                (hTrB.2.2 nm0 dv1 vc0 v0 (by simp [LkEnv.findDefn?, hfd]) hs0 hc0 htsOld0 v hv3)
            | axInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _
            | inductInfo _ | ctorInfo _ | recInfo _ => cases hf0
    have ⟨hPi', hApp', hConst', hSort'⟩ := hAddConstDefEqs (uv := uv) (ty' := ty') hFreshV
    have hNi' : V2NonIndGEnvState boundedHierarchy8 (budThm8 bud nm tcOkVal3)
        (env.addConstRaw nm ⟨uv, ty'⟩) :=
      v2ni_addAx boundedHierarchy8 hNi hFreshV hTyWf hTyUses
        (fun c ci0 us hc => by
          have hne : c ≠ nm := fun h => by subst h; rw [hFreshV] at hc; cases hc
          simp [budThm8, hne])
        (fun _ _ _ => Iff.rfl)
        (fun us hl hok => by
          dsimp only [budThm8] at hok; rw [ite_eq_left rfl] at hok
          exact hTySortB us hl hok)
    have hContLk := lkEnvContainsDecl_ax_of_addConst hAdd
    exact ⟨_, _, lkenv', _, H4, _, hwf',
      ⟨hTrB', hPi', hApp', hConst', hSort', hNi', sfBudDownClosed_budThm8 hDown nm,
       (fun c ws hok => by
         dsimp only [budThm8] at hok; by_cases hc : c = nm
         · rw [ite_eq_left hc] at hok; exact hok
         · rw [ite_eq_right hc] at hok; exact hBud3C c ws hok),
       hBud3D, hQiEq.trans hQi0⟩,
      wi_budAll3Arity_addConstRaw hBud, wi_budAll3DefEq_addConstRaw hUses hFreshV hBudDe,
      wi_quotUvarsOk_addConstRaw hQUv hNotQ.1 hNotQ.2.1 hNotQ.2.2.1 hNotQ.2.2.2,
      wi_noKernelHookShadow_addConstRaw hQiEq hNoSh hRootAx hNotQ.1 hNotQ.2.1 hNotQ.2.2.1
        hNotQ.2.2.2,
      wi_lkEnvNonIndBound8_addConst hLkNi hAdd ⟨tc_bound8Expr_of_canonStd3Ax hGate, hLcTy⟩,
      htr', envFreshAligned_addConstRaw hal hAdd, hle,
      hContLk, lkEnvContainsDecl_to_vEnv htr' hContLk, hCoreS⟩
  · -- Case 2: `.defnDecl dv`
    exact wi_addConst_defn_step hwf ⟨hTrB, hPi, hApp, hConst, hSort, hNi, hDown, hBud3C, hBud3D,
      hQi0⟩ hBud hBudDe hQUv hNoSh hLkNi hal hGate hRef hFresh hAdd hQiEq hCoreS hNmSh hTyB8
      hLcTy hValB8 hLcVal hnd htrTy htrVal hTrTyCB hTrValCB hTyWf hValWf hTyUses hValUses
      hHasVal hHasValB hTySortB
  · -- Case 3: `.thmDecl tv`
    let nm := lkNameToVName tv.toConstantVal.name
    let uv := tv.toConstantVal.levelParams.length
    have hpol : Std3DeclPolicy env lkenv (.thmDecl tv) :=
      lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook hGate hRef (fun _ _ h => by cases h)
    have hFreshV : env.constants nm = none := hal _ hFresh
    have hNotQ : nm ≠ vNameQuot ∧ nm ≠ vNameQuotMk ∧ nm ≠ vNameQuotLift ∧ nm ≠ vNameQuotInd :=
      ⟨fun h => hGate.1.1 (wi_lkNameToVName_inj (by rwa [lkNameToVName_lkStrName1])),
       fun h => hGate.1.2.1 (wi_lkNameToVName_inj (by rwa [lkNameToVName_lkStrName2])),
       fun h => hGate.1.2.2.1 (wi_lkNameToVName_inj (by rwa [lkNameToVName_lkStrName2])),
       fun h => hGate.1.2.2.2 (wi_lkNameToVName_inj (by rwa [lkNameToVName_lkStrName2]))⟩
    have hstepCast : AddDeclCastB (fun k => k ≤ 8) budSub bud env oc (.thm nm uv ty' val')
        (budThm8 budSub nm tcOkVal3) (budThm8 bud nm tcOkVal3) (env.addConstRaw nm ⟨uv, ty'⟩) :=
      .thm hFreshV (hpol ty' val') hTyWf hValWf hTyUses hValUses
        (by funext c us; simp only [budThm8, hSubLE.1]) hSubLE.2
        (fun c us hne hok => by dsimp only [budThm8] at hok; rwa [ite_eq_right hne] at hok)
        (fun _ _ h => h) (fun _ _ h => h)
        (fun us hl hok => by
          dsimp only [budThm8] at hok; rw [ite_eq_left rfl] at hok; exact hHasVal us hl hok)
    have hOcEq : (fun I np ni nf nrecs curIdx =>
        False ∨ DeclOneCtorField (.thm nm uv ty' val') I np ni nf nrecs curIdx) =
        (fun _ _ _ _ _ _ => False) := by
      funext I np ni nf nrecs curIdx; simp [DeclOneCtorField]
    have hwf' : WFStd3CastB (fun k => k ≤ 8) (budThm8 budSub nm tcOkVal3)
        (budThm8 bud nm tcOkVal3) (env.addConstRaw nm ⟨uv, ty'⟩) (fun _ _ _ _ _ _ => False) := by
      have h0 := WFStd3CastB.decl hwf hstepCast; rwa [hOcEq] at h0
    have hle := hstepCast.le
    have htr' := trEnvCastB_addConst_cic htr hwf' hle hAdd hnd htrTy
      (by simp [Spec.VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal, nm, uv])
      (fun _ hc => by cases hc)
    have hLeC : ∀ c us, bud.okConst c us → (budThm8 bud nm tcOkVal3).okConst c us := fun c us h =>
      by
      dsimp only [budThm8]; by_cases hc : c = nm
      · rw [ite_eq_left hc]; exact hBud3C c us h
      · rw [ite_eq_right hc]; exact h
    have hTrB' : v2TrEnvCastB (budThm8 budSub nm tcOkVal3) (budThm8 bud nm tcOkVal3)
        (env.addConstRaw nm ⟨uv, ty'⟩) lkenv' := by
      refine ⟨htr', fun nm0 ci0 vc0 hf0 hc0 v hv3 => ?_,
        fun nm0 dv0 vc0 v0 hf0 hs0 hc0 hts0 v hv3 => ?_⟩
      · rw [wi_addConst_find? hAdd] at hf0
        by_cases he : nm0 = tv.toConstantVal.name
        · subst he
          simp only [LkConstInfo.name, LkConstInfo.toConstantVal, beq_self_eq_true, ↓reduceIte,
            Option.some.injEq] at hf0; subst hf0
          simp only [Spec.VEnv.addConstRaw, nm, ↓reduceIte] at hc0
          injection hc0 with hvc; subst hvc
          exact wi_trExprCastB_mono_env_lk hle hLeC (fun _ _ h => h) hLkNi (hTrTyCB v hv3)
        · have hbf : (nm0 == tv.toConstantVal.name) = false := beq_eq_false_iff_ne.mpr he
          simp only [LkConstInfo.name, LkConstInfo.toConstantVal, hbf, Bool.false_eq_true,
            ↓reduceIte] at hf0
          have hneV : lkNameToVName nm0 ≠ nm := fun h => he (wi_lkNameToVName_inj h)
          simp only [Spec.VEnv.addConstRaw, hneV, ↓reduceIte] at hc0
          exact wi_trExprCastB_mono_env_lk hle hLeC (fun _ _ h => h) hLkNi
            (hTrB.2.1 nm0 ci0 vc0 hf0 hc0 v hv3)
      · unfold LkEnv.findDefn? at hf0; rw [wi_addConst_find? hAdd] at hf0
        by_cases he : nm0 = tv.toConstantVal.name
        · subst he
          simp only [LkConstInfo.name, LkConstInfo.toConstantVal, beq_self_eq_true,
            ↓reduceIte] at hf0; cases hf0
        · have hbf : (nm0 == tv.toConstantVal.name) = false := beq_eq_false_iff_ne.mpr he
          simp only [LkConstInfo.name, LkConstInfo.toConstantVal, hbf, Bool.false_eq_true,
            ↓reduceIte] at hf0
          cases hfd : lkenv.find? nm0 with
          | none => rw [hfd] at hf0; cases hf0
          | some ci0 =>
            rw [hfd] at hf0; cases ci0 with
            | defnInfo dv1 =>
              injection hf0 with hEq; subst hEq
              have hneV : lkNameToVName nm0 ≠ nm := fun h => he (wi_lkNameToVName_inj h)
              simp only [Spec.VEnv.addConstRaw, hneV, ↓reduceIte] at hc0
              have hB80 := (hLkNi nm0 (.defnInfo dv1) hfd).2.2.2.1
              obtain ⟨_, val0', _, htsOld0, _⟩ := htr.defns_tr nm0 dv1
                (by simp [LkEnv.findDefn?, hfd]) hs0
              have hEqV : v0 = val0' := trExprS_eq_of_noProj (tc_bound8Expr_noProj hB80) hts0
                (wi_trExprS_of_noProj_mono hle (tc_bound8Expr_noProj hB80) htsOld0)
              subst hEqV
              exact wi_trExprCastB_mono_env_lk hle hLeC (fun _ _ h => h) hLkNi
                (hTrB.2.2 nm0 dv1 vc0 v0 (by simp [LkEnv.findDefn?, hfd]) hs0 hc0 htsOld0 v hv3)
            | axInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _
            | inductInfo _ | ctorInfo _ | recInfo _ => cases hf0
    have ⟨hPi', hApp', hConst', hSort'⟩ := hAddConstDefEqs (uv := uv) (ty' := ty') hFreshV
    have hNi' : V2NonIndGEnvState boundedHierarchy8 (budThm8 bud nm tcOkVal3)
        (env.addConstRaw nm ⟨uv, ty'⟩) :=
      v2ni_addThm boundedHierarchy8 hNi hFreshV hTyWf hTyUses
        (fun c ci0 us hc => by
          have hne : c ≠ nm := fun h => by subst h; rw [hFreshV] at hc; cases hc
          simp [budThm8, hne])
        (fun _ _ _ => Iff.rfl)
        (fun us hl hok => by
          dsimp only [budThm8] at hok; rw [ite_eq_left rfl] at hok
          exact hTySortB us hl hok)
    have hContLk := lkEnvContainsDecl_thm_of_addConst hAdd
    exact ⟨_, _, lkenv', _, H4, _, hwf',
      ⟨hTrB', hPi', hApp', hConst', hSort', hNi', sfBudDownClosed_budThm8 hDown nm,
       (fun c ws hok => by
         dsimp only [budThm8] at hok; by_cases hc : c = nm
         · rw [ite_eq_left hc] at hok; exact hok
         · rw [ite_eq_right hc] at hok; exact hBud3C c ws hok),
       hBud3D, hQiEq.trans hQi0⟩,
      wi_budAll3Arity_addConstRaw hBud, wi_budAll3DefEq_addConstRaw hUses hFreshV hBudDe,
      wi_quotUvarsOk_addConstRaw hQUv hNotQ.1 hNotQ.2.1 hNotQ.2.2.1 hNotQ.2.2.2,
      wi_noKernelHookShadow_addConstRaw hQiEq hNoSh (wi_root_not_in_hooks_of_bool hNmSh)
        hNotQ.1 hNotQ.2.1 hNotQ.2.2.1 hNotQ.2.2.2,
      wi_lkEnvNonIndBound8_addConst hLkNi hAdd ⟨hTyB8, hLcTy, hValB8, hLcVal⟩,
      htr', envFreshAligned_addConstRaw hal hAdd, hle,
      hContLk, lkEnvContainsDecl_to_vEnv htr' hContLk, hCoreS⟩

theorem v2Part2_checkConstantVal_sound
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hPresL2 : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoL2 : ∀ g a b xs m P Q E,
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m Q E)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI cvalPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {addrs : LkTcCallbackAddrs} {budSub bud : VBudget}
    {lkenv : LkEnv} {env : Spec.VEnv} {cv : LkConstantVal}
    {H2 : LkHeapMap} {ext : AllocMap} {ex hBag rest : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {Roots : BitVec 64 → Prop}
    {m : Mem 64} {Q : Post [.bool, i32]}
    (h2step : minFloor + 2 * stepCost ≤ maxB)
    (hRoMatch : lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hHkMv : ∀ st hB mH, HookInv st hB mH →
      ∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        univDecodeModeVBlobPure mv_kissat = some mvM ∧
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          st hB mH)
    (hHkM : ∀ {HA HB extA hB mH},
      LkHeapLeOn (HeapReach HA (rcSupp hB)) HA HB →
      HookInv (HA, extA) hB mH → HookInv (HB, extA) hB mH)
    (hSafeChk : ∀ {restA : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA e eV → HeapReach HA (fun q => 0 < restA q) e →
      LiveLpsIn HA lp lpsV → HeapReach HA (fun q => 0 < restA q) lp →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' →
        QA (r, ()) m') →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hSafeES : ∀ {restA : Bag} {se oe : BitVec 64} {seV : LkExpr}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA se seV → HeapReach HA (fun q => 0 < restA q) se →
      (oe = 0#64 ∨ (∃ oeV, LiveExprIn HA oe oeV) ∧ HeapReach HA (fun q => 0 < restA q) oe) →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' →
        QA (r, ()) m') →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, se, oe, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hopsNe : opsRaw ≠ 0#64) (hOpsAl : opsRaw.toNat % 8 = 0)
    (hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw)
    (hRootsSub : ∀ q, Roots q → 0 < rest q)
    (hwfC : WFStd3CastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False))
    (hEnvInv : v2Part2EnvInv budSub bud lkenv env)
    (hBud : SfBudAll3ArityOk bud env) (hBudDe : SfBudAll3DefEqOk bud env)
    (hAl : EnvFreshAligned lkenv env) (hNoSh : v2TcEnvNoKernelHookShadow lkenv env)
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hRef : LkEnvDataReflectsLkEnv H2 ed lkenv)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H2 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H2 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H2 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H2 ent.cinfo ci)
    (hTdCache : ∀ us, us.length = cv.levelParams.length → tcOkValPos3 us →
      v2ModeVTcCacheSoundB bud env lkenv cv.levelParams (fun i => us.getD i 0) envRaw ed H2 td)
    (hMvCache : ∀ us, us.length = cv.levelParams.length → tcOkValPos3 us →
      v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv cv.levelParams (fun i => us.getD i 0)
        envRaw blk rt ed H2 ext m)
    (hTc4 : v2Tc4CastBEntrySoundLe ro
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)))
    (hTyB8 : tcBound8Expr cv.type = true)
    (hcv : cv.Realizes H2 LkPersistMap.empty cvalPtr)
    (hRcvR : HeapReach H2 Roots cvalPtr)
    (hRcv : HeapReach H2 (fun q => 0 < rest q) cvalPtr)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H2 ext ex hBag ed td 0#32 0#32 m)
    (hErr : ∀ e m', e ≠ 0#32 → Q (false, e, ()) m')
    (hOk : ∀ (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag) (ed' : LkDecodeEnvData)
        (td' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64)
        (ty' : VExpr) (u : VLevel),
      (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
       ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) →
      LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed.bag rest))) H2 H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H' ext' ex' hBag' ed' td' 0#32 errOut m' →
      td'.envVer = lkTcEnvVerTag envRaw ed'.ver →
      (∀ us, us.length = cv.levelParams.length → tcOkValPos3 us →
        v2ModeVTcCacheSoundB bud env lkenv cv.levelParams (fun i => us.getD i 0) envRaw ed' H'
          td') →
      (∀ us, us.length = cv.levelParams.length → tcOkValPos3 us →
        v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv cv.levelParams
          (fun i => us.getD i 0) envRaw blk rt ed' H' ext' m') →
      lkenv.find? cv.name = none → cv.levelParams.Nodup → lkExprLC cv.type →
      TrExprS env lkenv cv.levelParams .empty cv.type ty' →
      (∀ us, us.length = cv.levelParams.length → tcOkValPos3 us →
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv cv.levelParams
          (fun i => us.getD i 0) .empty cv.type ty') →
      ty'.WF cv.levelParams.length 0 →
      ty'.hasConst (fun n => (env.constants n).isNone) = false →
      (∀ us, us.length = cv.levelParams.length → tcOkValPos3 us →
        u.eval (fun i => us.getD i 0) ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) cv.levelParams.length
          (fun i => us.getD i 0) [] ty' (.sort u)) →
      Q (true, 0#32, ()) m') :
    sfLeanCheckConstantValRealSpec
      (fun p a b xs mx Qx Xx => mx.inter ro.mem = ∅ → Ψ_ad p a b xs mx Qx Xx)
      sfCheckNameLocalSpec (rt, 0#64, envRaw, cvalPtr, 1#32, opsRaw, ()) m Q
      (fun _ _ _ _ => False) := by
  have hmE := v2Part2EnvInv_tcCastMeta hwfC hEnvInv
  obtain ⟨hTrB, _, _, hConst, _, hNi, hDown, hBud3C, hBud3D, hQi0⟩ := hEnvInv
  have hUses := hNi.2.1
  rcases cv with ⟨nm, lps, ty⟩
  rcases hcv with ⟨np0, lp, tp, hcvC, hnm, hlps, hty⟩
  have hRnp : HeapReach H2 (fun q => 0 < rest q) np0 :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp, tp], [], hcvC, List.mem_cons_self⟩)
  have hRlp : HeapReach H2 (fun q => 0 < rest q) lp :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp, tp], [], hcvC,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have hRtp : HeapReach H2 (fun q => 0 < rest q) tp :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp, tp], [], hcvC,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
  have hinv0 := gfNi_run_liveHeapInv hRun
  dsimp only [sfLeanCheckConstantValRealSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.2.1.1.1,
    not_or.mpr ⟨hcvC.1, by rw [hcvC.2.1]; decide⟩⟩⟩), ite_eq_right hopsNe]
  obtain ⟨Rops0, hmOps0, _⟩ := gfNi_run_ops_cells hRun
  refine ⟨pChk, pES, _, by unfold lkAddDeclTcOpsMem at hmOps0; fperm hmOps0, ?_⟩
  by_cases hfn0 : pChk = 0#64 ∨ pES = 0#64
  · rw [ite_eq_left hfn0]; exact hErr 13#32 m (by decide)
  rw [ite_eq_right hfn0]
  refine tc_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hcvC 0 (by simp) ?_)
  refine tc_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hcvC 1 (by simp) ?_)
  refine tc_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hcvC 2 (by simp) ?_)
  refine tc_spec_to_lkCps (wi_checkName_local_sound (cv := ⟨nm, lps, ty⟩) (env := env) hOpsAl
    hAddrs hRootsSub hQi hTl hSnd0 hCmp0 ⟨np0, lp, tp, hcvC, hnm, hlps, hty⟩ hRcvR hnm hRnp
    hRun fun e1 hFreshFn => ?_)
  refine tc_expectOk_enter (fun he1 => hErr e1 m he1) fun h10 => ?_
  have hFresh := hFreshFn h10
  refine tc_spec_to_lkCps (v2NonInd_checkDupUnivParams_nodup hRun.2.2.2.2.2.2.1 hinv0
    (heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, bagAdd]; omega) hRlp) hlps
    fun e2 hNdFn => ?_)
  refine tc_expectOk_enter (fun he2 => hErr e2 m he2) fun h20 => ?_
  have hNd := hNdFn h20
  refine tc_spec_to_lkCps (tc_run_checkStruct hHkMv hMvCache hty hRun fun e0s m1 hRun1 hMvC1 => ?_)
  have hinv1 := gfNi_run_liveHeapInv hRun1
  refine tc_expectOk_enter (fun he0s => hErr e0s m1 he0s) fun _ => ?_
  refine tc_spec_to_lkCps (v2NonInd_checkNoMf hinv1 hty fun e0 => ?_)
  refine tc_expectOk_enter (fun he0 => hErr e0 m1 he0) fun _ => ?_
  refine tc_spec_to_lkCps (v2NonInd_checkNoLb_lc hinv1 hty fun e1b hLcFn => ?_)
  refine tc_expectOk_enter (fun he1b => hErr e1b m1 he1b) fun h1b0 => ?_
  have hLcTy := hLcFn h1b0
  obtain ⟨Rops1, hmOps1, hSet1⟩ := tc_run_ops_cells_pres hHkMv hMvC1 hRun1
  refine tc_expVal_enter ?_
  refine ⟨pChk, ctxRaw, 0#32, _,
    by unfold lkAddDeclTcOpsMem at hmOps1; rw [BitVec.add_zero]; fperm hmOps1, fun mw1 hmw1 => ?_⟩
  obtain ⟨hRun1w, hMvC1w⟩ := hSet1 mw1 0#32
    (by unfold lkAddDeclTcOpsMem; rw [BitVec.add_zero] at hmw1; fperm hmw1)
  intro hDisj1
  refine v2Part2_adCheck_cic_sound api Ψ_tc Ψ1b ro Ψ_ad hΨm hΨA hPresL2 hMonoL2 h2step hRoMatch
    (fun h => hΨAd (Or.inl ⟨rfl, rfl⟩) h) hHkMv
    (fun hCont => hSafeChk hty hRtp hlps hRlp hRun1w hCont) hwfC hTrB hConst hNi hDown hBud hBudDe
    hBud3C hBud3D hAl hUses hNoSh hLkNi hQi0 hmE hRef hQi hTl hSnd0 hCmp0 hTdCache hMvC1w hTc4
    hDisj1 hty hRtp hlps hRlp hNd hTyB8 hLcTy
    (fun us _ hok =>
      tc_bound8Expr_levelsBound hBud (tc_okVal3_getD (tcOkValPos3_to_tcOkVal3 hok)) hTyB8)
    hRun1w fun tyOfTy H1 ext1 ex1 hBag1 ed1 td1 err1 m2 hEd1 hle1 hRun2 hChkPost => ?_
  obtain ⟨Rops2, hmOps2, _⟩ := gfNi_run_ops_cells hRun2
  refine ⟨err1, _, by unfold lkAddDeclTcOpsMem at hmOps2; fperm hmOps2, ?_⟩
  by_cases hb1 : err1 ≠ 0#32 ∨ tyOfTy = 0#64
  · rw [ite_eq_left hb1]
    have hecNe : (if err1 ≠ 0#32 then err1 else 13#32) ≠ 0#32 := by
      by_cases he : err1 ≠ 0#32
      · rwa [ite_eq_left he]
      · rw [ite_eq_right he]; decide
    by_cases ht1 : tyOfTy ≠ 0#64
    · rw [ite_eq_left ht1]; rw [ite_eq_right ht1] at hRun2
      exact tc_run_dec_step_err hnd hHkM hRun2 fun _ _ m3 _ _ => by
        simp only [↓reduceIte]; exact hErr _ m3 hecNe
    · rw [ite_eq_right ht1]; simp only [↓reduceIte]; exact hErr _ m2 hecNe
  rw [ite_eq_right hb1]; simp only [Bool.true_eq_false, ↓reduceIte]
  have htNe : tyOfTy ≠ 0#64 := fun h => hb1 (Or.inr h)
  rw [ite_eq_right htNe] at hRun2
  obtain ⟨_, hTdC2, hMvC2, rE, ty', sTy', hrE, hNoR, hNoMdR, hlcR, htrTy, htrR, hwfTy, huseTy,
    hChkAll⟩ := hChkPost htNe
  have hRtyOf : HeapReach H1 (fun q => 0 < bagAdd (bagSingle tyOfTy) rest q) tyOfTy :=
    TwoZoneReach.root (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega)
  have hleR1 : LkHeapLeOn (HeapReach H2 (fun q => 0 < rest q)) H2 H1 :=
    hle1.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
  have hRtp1 : HeapReach H1 (fun q => 0 < bagAdd (bagSingle tyOfTy) rest q) tp :=
    heapReach_mono_roots (fun q hq => by dsimp only [bagAdd]; omega)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR1
        (fun _ hq => TwoZoneReach.root hq) tp hRtp)
  have hty1 : LiveExprIn H1 tp ty := liveExprIn_mono_on hleR1 (heapClosed_reach _ _) hRtp hty
  obtain ⟨Rops2b, hmOps2b, hSet2b⟩ := tc_run_ops_cells_pres hHkMv hMvC2 hRun2
  refine tc_expVal_enter ?_
  refine ⟨pES, ctxRaw, err1, _, by unfold lkAddDeclTcOpsMem at hmOps2b; fperm hmOps2b,
    fun mw2 hmw2 => ?_⟩
  obtain ⟨hRun2w, hMvC2w⟩ := hSet2b mw2 0#32 (by unfold lkAddDeclTcOpsMem; fperm hmw2)
  have ⟨hRef1, hQi1, hTl1, hSnd1, hCmp1⟩ :=
    gfNi_ed_reflect_mono hRun2w.2.2.2.2.2.2.1.1.1 hEd1 hle1 hRef hQi hTl hSnd0 hCmp0
  intro hDisj2
  refine v2Part2_adEnsureSort_cic_sound api Ψ_tc Ψ1b ro Ψ_ad hΨm hΨA hPresL2 hMonoL2 h2step
    hRoMatch (fun h => hΨAd (Or.inr ⟨rfl, rfl⟩) h) hHkMv
    (fun hCont => hSafeES hrE hRtyOf (Or.inr ⟨⟨ty, hty1⟩, hRtp1⟩) hRun2w
      fun r H' ext' ex' hB' ed' td' errOut m' hEd hle hRes hRun' =>
        hCont r H' ext' ex' hB' ed' td' errOut m' hEd hle
          (fun hr0 => let ⟨uE, huE⟩ := hRes hr0; ⟨.sort uE, huE⟩) hRun')
    hwfC hTrB hConst hNi hDown hBud hBudDe hBud3C hBud3D hAl hUses hNoSh hLkNi hQi0 hmE
    hRef1 hQi1 hTl1 hSnd1 hCmp1 hTdC2 hMvC2w hTc4 hDisj2
    hRtyOf (Or.inr ⟨⟨ty, hty1⟩, hRtp1⟩) hrE hNoR hlcR hNd htrR
    (fun us hus hok =>
      let ⟨w, hS7R, _, hcbR, htyR, _, hBw, hRw⟩ := hChkAll us hus hok
      ⟨w, hS7R, hcbR, hBw, htyR, hRw⟩)
    hRun2w fun sortRes H3 ext3 ex3 hBag3 ed3 td3 err3 m3 hEd3 hle3 hRun3 hEsPost => ?_
  have hEd13 : ed3.bag = ed.bag ∧ ed3.es = ed.es ∧ ed3.slots = ed.slots ∧ ed3.tl = ed.tl ∧
      ed3.ver = ed.ver ∧ (ed3.qi &&& 1#32) = (ed.qi &&& 1#32) :=
    ⟨hEd3.1.trans hEd1.1, hEd3.2.1.trans hEd1.2.1, hEd3.2.2.1.trans hEd1.2.2.1,
     hEd3.2.2.2.1.trans hEd1.2.2.2.1, hEd3.2.2.2.2.1.trans hEd1.2.2.2.2.1,
     hEd3.2.2.2.2.2.trans hEd1.2.2.2.2.2⟩
  have hle03 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed.bag rest))) H2 H3 :=
    tc_le_trans_add1 hle1 (hEd1.1 ▸ hle3)
  obtain ⟨Rops3, hmOps3, _⟩ := gfNi_run_ops_cells hRun3
  refine ⟨err3, _, by unfold lkAddDeclTcOpsMem at hmOps3; fperm hmOps3, ?_⟩
  by_cases hb2 : err3 ≠ 0#32 ∨ sortRes = 0#64
  · rw [ite_eq_left hb2]
    have hecNe : (if err3 ≠ 0#32 then err3 else 7#32) ≠ 0#32 := by
      by_cases he : err3 ≠ 0#32
      · rwa [ite_eq_left he]
      · rw [ite_eq_right he]; decide
    by_cases hs1 : sortRes ≠ 0#64
    · rw [ite_eq_left hs1]; rw [ite_eq_right hs1] at hRun3
      obtain ⟨_, hTdC3, hMvC3, _⟩ := hEsPost hs1
      refine v2Part2_run_dec_stepB hnd hHkMv hHkM hTdC3 hMvC3 hRun3
        fun _ _ m4 _ hRun4 hTdC4 hMvC4 => ?_
      simp only [↓reduceIte]
      exact v2Part2_run_dec_stepB hnd hHkMv hHkM hTdC4 hMvC4 hRun4 fun _ _ m5 _ _ _ _ =>
        hErr _ m5 hecNe
    · rw [ite_eq_right hs1]; simp only [↓reduceIte]
      have hs0 : sortRes = 0#64 := Classical.not_not.mp hs1
      rw [ite_eq_left hs0] at hRun3
      exact tc_run_dec_step_err hnd hHkM hRun3 fun _ _ m4 _ _ => hErr _ m4 hecNe
  rw [ite_eq_right hb2]; simp only [Bool.true_eq_false, ↓reduceIte]
  have hsNe : sortRes ≠ 0#64 := fun h => hb2 (Or.inr h)
  rw [ite_eq_right hsNe] at hRun3
  obtain ⟨hVer3, hTdC3, hMvC3, _, u, _, _, _, hHasTy⟩ := hEsPost hsNe
  refine v2Part2_run_dec_stepB hnd hHkMv hHkM hTdC3 hMvC3 hRun3
    fun _ H4 m4 hle34 hRun4 hTdC4 hMvC4 => ?_
  refine v2Part2_run_dec_stepB hnd hHkMv hHkM hTdC4 hMvC4 hRun4
    fun _ H5 m5 hle45 hRun5 hTdC5 hMvC5 => ?_
  have hle05 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed.bag rest))) H2 H5 :=
    gfNi_le_trans (tc_le_trans_add1 hle03 (hEd13.1 ▸ hle34)) (hEd13.1 ▸ hle45)
  exact hOk H5 ext3 ex3 hBag3 ed3 td3 err3 m5 ty' u hEd13 hle05 hRun5 hVer3 hTdC5 hMvC5
    hFresh hNd hLcTy htrTy
    (fun us hus hok => (hChkAll us hus hok).choose_spec.2.1)
    hwfTy huseTy hHasTy

theorem v2Part2_checkValHasType_sound
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hPresL2 : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoL2 : ∀ g a b xs m P Q E,
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m Q E)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI cvalPtr valPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv}
    {cv : LkConstantVal} {valE : LkExpr} {ty' : VExpr} {u : VLevel}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag rest : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {errSlot : BitVec 32}
    {m : Mem 64} {Q : Post [.bool, i32]}
    (h2step : minFloor + 2 * stepCost ≤ maxB)
    (hRoMatch : lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hHkMv : ∀ st hB mH, HookInv st hB mH →
      ∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        univDecodeModeVBlobPure mv_kissat = some mvM ∧
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          st hB mH)
    (hHkM : ∀ {HA HB extA hB mH},
      LkHeapLeOn (HeapReach HA (rcSupp hB)) HA HB →
      HookInv (HA, extA) hB mH → HookInv (HB, extA) hB mH)
    (hSafeChk : ∀ {restA : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA e eV → HeapReach HA (fun q => 0 < restA q) e →
      LiveLpsIn HA lp lpsV → HeapReach HA (fun q => 0 < restA q) lp →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' →
        QA (r, ()) m') →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hSafeDE : ∀ {restA : Bag} {t s : BitVec 64} {tV sV : LkExpr}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i32]},
      LiveExprIn HA t tV → HeapReach HA (fun q => 0 < restA q) t →
      LiveExprIn HA s sV → HeapReach HA (fun q => 0 < restA q) s →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ res H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv restA F_out H' ext' ex' hB' ed' td' le errOut m' →
        QA (res, ()) m') →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envRaw, safety, t, s, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hopsNe : opsRaw ≠ 0#64)
    (hwfC : WFStd3CastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False))
    (hEnvInv : v2Part2EnvInv budSub bud lkenv env)
    (hBud : SfBudAll3ArityOk bud env) (hBudDe : SfBudAll3DefEqOk bud env)
    (hAl : EnvFreshAligned lkenv env) (hNoSh : v2TcEnvNoKernelHookShadow lkenv env)
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hRef : LkEnvDataReflectsLkEnv H ed lkenv)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci)
    (hTdCache : ∀ us, us.length = cv.levelParams.length → tcOkValPos3 us →
      v2ModeVTcCacheSoundB bud env lkenv cv.levelParams (fun i => us.getD i 0) envRaw ed H td)
    (hMvCache : ∀ us, us.length = cv.levelParams.length → tcOkValPos3 us →
      v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv cv.levelParams (fun i => us.getD i 0)
        envRaw blk rt ed H ext m)
    (hNd : cv.levelParams.Nodup) (hTyB8 : tcBound8Expr cv.type = true)
    (hValB8 : tcBound8Expr valE = true) (hlcTy : lkExprLC cv.type)
    (htrTy : TrExprS env lkenv cv.levelParams .empty cv.type ty')
    (hcbTy : ∀ us, us.length = cv.levelParams.length → tcOkValPos3 us →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv cv.levelParams
        (fun i => us.getD i 0) .empty cv.type ty')
    (hTySort : ∀ us, us.length = cv.levelParams.length → tcOkValPos3 us →
      u.eval (fun i => us.getD i 0) ≤ 8 ∧
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) cv.levelParams.length
        (fun i => us.getD i 0) [] ty' (.sort u))
    (hTc4 : v2Tc4CastBEntrySoundLe ro
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)))
    (hcv : cv.Realizes H LkPersistMap.empty cvalPtr)
    (hRcv : HeapReach H (fun q => 0 < rest q) cvalPtr)
    (hval : LiveExprIn H valPtr valE) (hRval : HeapReach H (fun q => 0 < rest q) valPtr)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H ext ex hBag ed td 0#32 errSlot m)
    (hErr : ∀ e m', e ≠ 0#32 → Q (false, e, ()) m')
    (hOk : ∀ (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag) (ed' : LkDecodeEnvData)
        (td' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64) (val' : VExpr),
      (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
       ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H' ext' ex' hBag' ed' td' 0#32 errOut m' →
      td'.envVer = lkTcEnvVerTag envRaw ed'.ver →
      (∀ us, us.length = cv.levelParams.length → tcOkValPos3 us →
        v2ModeVTcCacheSoundB bud env lkenv cv.levelParams (fun i => us.getD i 0) envRaw ed' H'
          td') →
      (∀ us, us.length = cv.levelParams.length → tcOkValPos3 us →
        v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv cv.levelParams
          (fun i => us.getD i 0) envRaw blk rt ed' H' ext' m') →
      lkExprLC valE →
      TrExprS env lkenv cv.levelParams .empty valE val' →
      (∀ us, us.length = cv.levelParams.length → tcOkValPos3 us →
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv cv.levelParams
          (fun i => us.getD i 0) .empty valE val') →
      val'.WF cv.levelParams.length 0 →
      val'.hasConst (fun n => (env.constants n).isNone) = false →
      (∀ us, us.length = cv.levelParams.length → tcOkValPos3 us →
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) cv.levelParams.length
          (fun i => us.getD i 0) [] val' ty') →
      Q (true, 0#32, ()) m') :
    sfLeanCheckValHasTypeRealSpec
      (fun p a b xs mx Qx Xx => mx.inter ro.mem = ∅ → Ψ_ad p a b xs mx Qx Xx)
      (rt, envRaw, cvalPtr, valPtr, 1#32, opsRaw, ()) m Q (fun _ _ _ _ => False) := by
  have hmE := v2Part2EnvInv_tcCastMeta hwfC hEnvInv
  obtain ⟨hTrB, _, _, hConst, _, hNi, hDown, hBud3C, hBud3D, hQi0⟩ := hEnvInv
  have hUses := hNi.2.1
  rcases cv with ⟨nm, lps, ty⟩
  rcases hcv with ⟨np0, lp, tp, hcvC, _, hlps, hty⟩
  have hRlp : HeapReach H (fun q => 0 < rest q) lp :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp, tp], [], hcvC,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have hRtp : HeapReach H (fun q => 0 < rest q) tp :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp, tp], [], hcvC,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
  have hinv0 := gfNi_run_liveHeapInv hRun
  dsimp only [sfLeanCheckValHasTypeRealSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.2.1.1.1,
    not_or.mpr ⟨hcvC.1, by rw [hcvC.2.1]; decide⟩⟩⟩), ite_eq_right hopsNe]
  obtain ⟨Rops0, hmOps0, _⟩ := gfNi_run_ops_cells hRun
  refine ⟨pChk, pDE, _, by unfold lkAddDeclTcOpsMem at hmOps0; fperm hmOps0, ?_⟩
  by_cases hfn0 : pChk = 0#64 ∨ pDE = 0#64
  · rw [ite_eq_left hfn0]; exact hErr 13#32 m (by decide)
  rw [ite_eq_right hfn0]
  refine tc_spec_to_lkCps (tc_run_checkStruct hHkMv hMvCache hval hRun fun e0s m1 hRun1 hMvC1 => ?_)
  have hinv1 := gfNi_run_liveHeapInv hRun1
  refine tc_expectOk_enter (fun he0s => hErr e0s m1 he0s) fun _ => ?_
  refine tc_spec_to_lkCps (v2NonInd_checkNoMf hinv1 hval fun e0 => ?_)
  refine tc_expectOk_enter (fun he0 => hErr e0 m1 he0) fun _ => ?_
  refine tc_spec_to_lkCps (v2NonInd_checkNoLb_lc hinv1 hval fun e1b hLcFn => ?_)
  refine tc_expectOk_enter (fun he1b => hErr e1b m1 he1b) fun h1b0 => ?_
  have hLcVal := hLcFn h1b0
  refine tc_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv1 hcvC 1 (by simp) ?_)
  refine tc_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv1 hcvC 2 (by simp) ?_)
  obtain ⟨Rops1, hmOps1, hSet1⟩ := tc_run_ops_cells_pres hHkMv hMvC1 hRun1
  refine tc_expVal_enter ?_
  refine ⟨pChk, ctxRaw, errSlot, _,
    by unfold lkAddDeclTcOpsMem at hmOps1; rw [BitVec.add_zero]; fperm hmOps1, fun mw1 hmw1 => ?_⟩
  obtain ⟨hRun1w, hMvC1w⟩ := hSet1 mw1 0#32
    (by unfold lkAddDeclTcOpsMem; rw [BitVec.add_zero] at hmw1; fperm hmw1)
  intro hDisj1
  refine v2Part2_adCheck_cic_sound api Ψ_tc Ψ1b ro Ψ_ad hΨm hΨA hPresL2 hMonoL2 h2step hRoMatch
    (fun h => hΨAd (Or.inl ⟨rfl, rfl⟩) h) hHkMv
    (fun hCont => hSafeChk hval hRval hlps hRlp hRun1w hCont) hwfC hTrB hConst hNi hDown hBud hBudDe
    hBud3C hBud3D hAl hUses hNoSh hLkNi hQi0 hmE hRef hQi hTl hSnd0 hCmp0 hTdCache hMvC1w hTc4
    hDisj1 hval hRval hlps hRlp hNd hValB8 hLcVal
    (fun us _ hok =>
      tc_bound8Expr_levelsBound hBud (tc_okVal3_getD (tcOkValPos3_to_tcOkVal3 hok)) hValB8)
    hRun1w fun valTy H1 ext1 ex1 hBag1 ed1 td1 err1 m2 hEd1 hle1 hRun2 hChkPost => ?_
  obtain ⟨Rops2, hmOps2, _⟩ := gfNi_run_ops_cells hRun2
  refine ⟨err1, _, by unfold lkAddDeclTcOpsMem at hmOps2; fperm hmOps2, ?_⟩
  by_cases hb1 : err1 ≠ 0#32 ∨ valTy = 0#64
  · rw [ite_eq_left hb1]
    have hecNe : (if err1 ≠ 0#32 then err1 else 13#32) ≠ 0#32 := by
      by_cases he : err1 ≠ 0#32
      · rwa [ite_eq_left he]
      · rw [ite_eq_right he]; decide
    by_cases hv1 : valTy ≠ 0#64
    · rw [ite_eq_left hv1]; rw [ite_eq_right hv1] at hRun2
      exact tc_run_dec_step_err hnd hHkM hRun2 fun _ _ m3 _ _ => by
        simp only [↓reduceIte]; exact hErr _ m3 hecNe
    · rw [ite_eq_right hv1]; simp only [↓reduceIte]; exact hErr _ m2 hecNe
  rw [ite_eq_right hb1]; simp only [Bool.true_eq_false, ↓reduceIte]
  have hvNe : valTy ≠ 0#64 := fun h => hb1 (Or.inr h)
  rw [ite_eq_right hvNe] at hRun2
  obtain ⟨_, hTdC2, hMvC2, vTyE, val', valTy', hvTyE, hNoVT, _, hlcVT, htrVal, htrVT, hwfVal,
    huseVal, hValAll⟩ := hChkPost hvNe
  have hRvt : HeapReach H1 (fun q => 0 < bagAdd (bagSingle valTy) rest q) valTy :=
    TwoZoneReach.root (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega)
  have hleR1 : LkHeapLeOn (HeapReach H (fun q => 0 < rest q)) H H1 :=
    hle1.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
  have hRtp1 : HeapReach H1 (fun q => 0 < bagAdd (bagSingle valTy) rest q) tp :=
    heapReach_mono_roots (fun q hq => by dsimp only [bagAdd]; omega)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR1
        (fun _ hq => TwoZoneReach.root hq) tp hRtp)
  have hty1 : LiveExprIn H1 tp ty := liveExprIn_mono_on hleR1 (heapClosed_reach _ _) hRtp hty
  obtain ⟨Rops2b, hmOps2b, hSet2b⟩ := tc_run_ops_cells_pres hHkMv hMvC2 hRun2
  refine tc_expBool_enter ?_
  refine ⟨pDE, ctxRaw, err1, _, by unfold lkAddDeclTcOpsMem at hmOps2b; fperm hmOps2b,
    fun mw2 hmw2 => ?_⟩
  obtain ⟨hRun2w, hMvC2w⟩ := hSet2b mw2 0#32 (by unfold lkAddDeclTcOpsMem; fperm hmw2)
  have ⟨hRef1, hQi1, hTl1, hSnd1, hCmp1⟩ :=
    gfNi_ed_reflect_mono hRun2w.2.2.2.2.2.2.1.1.1 hEd1 hle1 hRef hQi hTl hSnd0 hCmp0
  intro hDisj2
  refine v2Part2_adIsDefEq_cic_sound api Ψ_tc Ψ1b ro Ψ_ad hΨm hΨA hPresL2 hMonoL2 h2step
    hRoMatch (fun h => hΨAd (Or.inr ⟨rfl, rfl⟩) h) hHkMv
    (fun hCont => hSafeDE hvTyE hRvt hty1 hRtp1 hRun2w hCont) hwfC hTrB hConst hNi hDown hBud
    hBudDe hBud3C hBud3D hAl hUses hNoSh hLkNi hQi0 hmE hRef1 hQi1 hTl1 hSnd1 hCmp1 hTdC2 hMvC2w
    hTc4 hDisj2 hvTyE hRvt hty1 hRtp1 hNoVT (tc_bound8Expr_noLitProjMData hTyB8) hlcVT hlcTy hNd
    htrVT htrTy
    (fun us hus hok =>
      let ⟨w, hS7VT, _, hcbVT, _, _, hBw, hVT_w⟩ := hValAll us hus hok
      ⟨w, u, hS7VT,
       v2Sort6Bound_to_sort7Type
         (v2Sort6Bound_of_tcBound8 (tc_okVal3_getD (tcOkValPos3_to_tcOkVal3 hok)) hTyB8),
       hcbVT, hcbTy us hus hok, hBw, hVT_w, (hTySort us hus hok).2⟩)
    hRun2w fun deqRes H3 ext3 ex3 hBag3 ed3 td3 err3 m3 hEd3 hle3 hRun3 hDeqPost => ?_
  have hEd13 : ed3.bag = ed.bag ∧ ed3.es = ed.es ∧ ed3.slots = ed.slots ∧ ed3.tl = ed.tl ∧
      ed3.ver = ed.ver ∧ (ed3.qi &&& 1#32) = (ed.qi &&& 1#32) :=
    ⟨hEd3.1.trans hEd1.1, hEd3.2.1.trans hEd1.2.1, hEd3.2.2.1.trans hEd1.2.2.1,
     hEd3.2.2.2.1.trans hEd1.2.2.2.1, hEd3.2.2.2.2.1.trans hEd1.2.2.2.2.1,
     hEd3.2.2.2.2.2.trans hEd1.2.2.2.2.2⟩
  have hle03 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H3 :=
    tc_le_trans_add1 hle1 (hEd1.1 ▸ hle3)
  obtain ⟨Rops3, hmOps3, _⟩ := gfNi_run_ops_cells hRun3
  refine ⟨err3, _, by unfold lkAddDeclTcOpsMem at hmOps3; fperm hmOps3, ?_⟩
  by_cases herr3 : err3 ≠ 0#32
  · rw [ite_eq_left herr3]; simp only [↓reduceIte]
    exact tc_run_dec_step_err hnd hHkM hRun3 fun _ _ m4 _ _ => hErr err3 m4 herr3
  rw [ite_eq_right herr3]; simp only [Bool.true_eq_false, ↓reduceIte]
  by_cases hne0 : deqRes ≠ 0#32
  · obtain ⟨hVer3, hTdC3, hMvC3, hDeqAll⟩ := hDeqPost hne0
    refine v2Part2_run_dec_stepB hnd hHkMv hHkM hTdC3 hMvC3 hRun3
      fun _ H4 m4 hle34 hRun4 hTdC4 hMvC4 => ?_
    have hle04 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H4 :=
      gfNi_le_trans hle03 (hEd13.1 ▸ hle34)
    rw [decide_eq_true hne0]; simp only [Bool.true_eq_false, ↓reduceIte]
    refine hOk H4 ext3 ex3 hBag3 ed3 td3 err3 m4 val' hEd13 hle04 hRun4 hVer3 hTdC4 hMvC4
      hLcVal htrVal (fun us hus hok => (hValAll us hus hok).choose_spec.2.1)
      hwfVal huseVal fun us hus hok => ?_
    obtain ⟨u', hBu', hDeq⟩ := hDeqAll us hus hok
    exact .defeq hBu' hDeq (hValAll us hus hok).choose_spec.2.2.2.1
  · refine tc_run_dec_step_err hnd hHkM hRun3 fun _ _ m4 _ _ => ?_
    rw [decide_eq_false hne0]; simp only [↓reduceIte]; exact hErr 3#32 m4 (by decide)

end

#assert_std3 v2Part2EnvInv
#assert_std3 v2Part2EnvInv_empty
#assert_std3 v2Part2EnvInv_tcCastMeta
#assert_std3 v2Part2_tdClearedOrStale_to_cacheSoundB
#assert_std3 v2Part2_run_dec_stepB
#assert_std3 v2Part2_addConst_fullCic_step
#assert_std3 v2Part2_checkConstantVal_sound
#assert_std3 v2Part2_checkValHasType_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2WireInv
