/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Top
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseSafe
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs TC Engine Closure — Shard 1a: Plain `hooks = 0#64` Compiled `v2SemCutAt` Engine
  (`SingleFile/UnivV2IndObsTcEngCore`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `set_option framecalc.check true`, `XPost := False`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **NameGen Rotation Invariant (`v2IndTcEngNgenOk`):**
   strengthens `tdPfxNm ≠ pfxNm` with `lkNameGenFresh pfxNm 0 → lkNameGenFresh tdPfxNm tdNgIdx`
   and `∀ k, lkNameGenFresh tdPfxNm tdNgIdx (.num pfxNm k)` (inhabited by
   `.num lkKernelFreshName 0xFFFFFFFF`), enabling open local contexts `Δ ≠ .empty` in
   `v2TcSemInvB` and self-preserving across every compiled `v2SemCutAt` call via a `2^32`
   sentinel entry in `fvSt`!
2. **Non-Inductive Bound-8 Environment Package (`v2IndTcEngEnvOk`):**
   pure `Prop` covering BOTH Stage-1 environments AND Stage-3's temporary `vd0.addIndTypes env`!
3. **Plain `hooks = 0#64` 128-Fuel Compiled `v2SemCutAt` Engine (`v2IndTcEng_plain_mkCut`) &
   Direct `sfV2IndCanonPreEnv` Lifter (`v2IndTcEng_lift_fullRec_to_canon`):**
   runs MR 207 Part 2's full 128-fuel compiled C0 TypeChecker engine (`lkSfTcEngineSccMod`) at
   `RoState.empty` (`m.inter RoState.empty.mem = ∅` automatic, `cfg.hooks = 0#64` so `hAccelB` is
   vacuous!) and lifts directly into `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` via
   `RoState.CodeExtends` + `api.hmono` + `api.hsem` under `hB128` (`3347 ≤ 3354`)!
-/

set_option autoImplicit false
set_option framecalc.check true

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsTcEngCore leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngCore

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.DeclCicBridge
open TypeChecker.Spec TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq TypeChecker.Engine
open TypeChecker.EngineProofs
open TypeChecker.EngineWpCore TypeChecker.EngineWpCore2
open TypeChecker.EngineWpWhnf TypeChecker.EngineWpDefEq3
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open Spec.TcEnvMetaCastInv Spec.TcEnvMetaSound
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp
open UnivArenaTotalSafetyWpBase (lkKernelFreshName)
open UnivDeclStepTotalSafeDec (lkHeapLeOn_reach_trans)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivTcDefEqDeltaWpBase (LkHeapExt)
open UnivTcTotalTermBase (SfTcMemSafeCfg MsStep msStep_of_heapExt RcReachMs)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC lkTcFullRecEnv_le_semAt
  lkTcFullRecMod_fns_sub_l2)
open UnivTcFullCicBase
open UnivTcInferCastBWpBase (TrExprCastB TrProjCastBInstLSafe trExprCastB_levelsValid
  trExprCastB_instantiateLParamsRaw)
open UnivTcInferCastBWpMeta (trExprCastB_of_levelEquiv)
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivV2SimpleIndSoundTop (sfV2IndPreFns sfV2IndPreEnv)
open UnivV2IndObsBase (sfV2IndCanonPreEnv)
open UnivV2IndObsCalleesCloseSafe (v2Obs_preEnv_wired86_le_canon)
open UnivV2IndObsWireBase (v2ObsEnvNoLet)
open UnivV2TcTriadCloseInv
open UnivV2Tc4DischargeMeta
open UnivV2Tc4DischargeMetaCr
open UnivV2Tc4DischargeInv
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2Lower1
open UnivV2Tc4Part2Lower2
open UnivV2Tc4Part2PolyRel
open UnivV2Tc4Part2PolyInst
open UnivV2Tc4Part2Bind
open UnivV2Tc4Part2DeltaMeta
open UnivV2Tc4Part2Unfold
open UnivV2Tc4Part2Core
open UnivV2Tc4Part2Comb
open UnivV2Tc4Part2WhnfCut
open UnivV2Tc4Part2DefEqCut
open UnivV2Tc4Part2InferCut
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv
  lkSfRtLiveMod

local macro "mfn" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

/-! ## 1. `v2IndTcEngNgenOk`, `v2IndTcEngEnvOk`, & Plain `SfTcMemSafeCfg` -/

private theorem eng_notUnder_kf_num (root : LkName) (k : Nat) :
    lkNameNotUnder (.num root 0xFFFFFFFF) (.num lkKernelFreshName k) := by
  have h1 : lkKernelFreshName ≠ .num root 0xFFFFFFFF := fun h => by
    unfold lkKernelFreshName at h; cases h
  have h2 : LkName.anonymous ≠ .num root 0xFFFFFFFF := fun h => by cases h
  exact ⟨h1, by unfold lkKernelFreshName lkNameNotUnder; exact ⟨h2, trivial⟩⟩

public section

/-- Rotation-compatible `LkTcState.ngen` prefix invariant relative to an outer Stage-1/3 prefix
`pfxNm` (e.g. `lkKernelFreshName`): implies `tdPfxNm ≠ pfxNm`, enables entering `v2TcSemInvB`
with arbitrary open Stage-3 local contexts `Δ` (at `pfxNm0 := pfxNm, ngIdx0 := 0`), and is
self-preserving across every compiled `v2SemCutAt` call via a `2^32` sentinel in `fvSt`! -/
@[expose] def v2IndTcEngNgenOk (pfxNm tdPfxNm : LkName) (tdNgIdx : Nat) : Prop :=
  tdPfxNm ≠ pfxNm ∧
  (∀ id, lkNameGenFresh pfxNm 0 id → lkNameGenFresh tdPfxNm tdNgIdx id) ∧
  (∀ k : Nat, lkNameGenFresh tdPfxNm tdNgIdx (.num pfxNm k))

theorem v2IndTcEngNgenOk_ne {pfxNm tdPfxNm : LkName} {tdNgIdx : Nat}
    (h : v2IndTcEngNgenOk pfxNm tdPfxNm tdNgIdx) : tdPfxNm ≠ pfxNm := h.1

theorem v2IndTcEngNgenOk_rot1 (idx : Nat) :
    v2IndTcEngNgenOk lkKernelFreshName (.num lkKernelFreshName 0xFFFFFFFF) idx := by
  have hNe : LkName.num lkKernelFreshName 0xFFFFFFFF ≠ lkKernelFreshName := fun h => by
    unfold lkKernelFreshName at h; cases h
  have hFresh0 : ∀ id, lkNameGenFresh lkKernelFreshName 0 id →
      lkNameGenFresh (.num lkKernelFreshName 0xFFFFFFFF) idx id := fun id h0 => by
    have h1 := lkNameGenFresh_rotate h0
    induction idx with
    | zero => exact h1
    | succ n ih => exact lkNameGenFresh_succ ih
  exact ⟨hNe, hFresh0, fun k => ⟨fun j hj => by injection hj with hp _; exact absurd hp.symm hNe,
    eng_notUnder_kf_num _ k⟩⟩

theorem v2IndTcEngNgenOk_of_exit {tdPfxNm' : LkName} {tdNgIdx' : Nat}
    (hLe : tdNgIdx' ≤ 0xFFFFFFFF)
    (hImp : ∀ id, lkNameGenFresh lkKernelFreshName 0 id → lkNameGenFresh tdPfxNm' tdNgIdx' id)
    (hSent : lkNameGenFresh tdPfxNm' tdNgIdx' (.num lkKernelFreshName (2 ^ 32))) :
    v2IndTcEngNgenOk lkKernelFreshName tdPfxNm' tdNgIdx' := by
  have hNe : tdPfxNm' ≠ lkKernelFreshName := fun hEq => by
    subst hEq
    have hlt := hSent.1 (2 ^ 32) rfl
    omega
  exact ⟨hNe, hImp, fun k => ⟨fun j hj => by injection hj with hp _; exact absurd hp.symm hNe,
    eng_notUnder_kf_num _ k⟩⟩

/-- Pure-`Prop` non-inductive bound-8 environment package for Plain compiled `v2SemCutAt`
(covers BOTH Stage-1 environments AND Stage-3's temporary `vd0.addIndTypes env`!). -/
@[expose] def v2IndTcEngEnvOk (bud : VBudget) (env : Spec.VEnv) (lkenv : LkEnv) : Prop :=
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  (∀ nm ci, lkenv.find? nm = some ci →
    ∃ vc : VConstant, env.constants (lkNameToVName nm) = some vc ∧
      ci.toConstantVal.levelParams.Nodup ∧
      vc.uvars = ci.toConstantVal.levelParams.length ∧
      TrExprS env lkenv ci.toConstantVal.levelParams .empty ci.toConstantVal.type vc.type ∧
      ∀ v : Nat → Nat, (∀ i, v i ≤ 3) →
        TrExprCastB (fun k => k ≤ 8) bud env oc lkenv ci.toConstantVal.levelParams v .empty
          ci.toConstantVal.type vc.type) ∧
  (∀ nm dv, lkenv.findDefn? nm = some dv → dv.safety = .safeDef →
    ∃ (vc : VConstant) (val' : VExpr),
      env.constants (lkNameToVName nm) = some vc ∧
      TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.value val' ∧
      env.defeqs ⟨vc.uvars, .const (lkNameToVName nm) (VLevel.params vc.uvars), val', vc.type⟩ ∧
      ∀ v : Nat → Nat, (∀ i, v i ≤ 3) →
        TrExprCastB (fun k => k ≤ 8) bud env oc lkenv dv.toConstantVal.levelParams v .empty
          dv.value val') ∧
  TcCastMeta (fun k => k ≤ 8) bud env oc lkenv ∧
  DefEqsConstInvB bud env ∧
  V2NonIndGEnvState boundedHierarchy8 bud env ∧
  SfBudAll3DefEqOk bud env ∧
  (∀ c ws, bud.okConst c ws → tcOkVal3 ws) ∧
  (∀ df ws, bud.okDefEq df ws → tcOkVal3 ws) ∧
  EnvUsesOnlyDeclared env ∧
  v2TcEnvNoKernelHookShadow lkenv env ∧
  v2TcLkEnvNonIndBound8 lkenv ∧
  lkenv.quotInit = false ∧
  v2ObsEnvNoLet lkenv

/-- Plain-mode (`hooks = 0#64`, arbitrary `pool`) `SfTcMemSafeCfg` for IndObs TC wrappers. -/
@[expose] def v2IndTcEngMkCfg (rt pool envRaw envVer stRaw tc : BitVec 64)
    (lkenv : LkEnv) (R_env : Bag) (H1 : LkHeapMap) (mEnv0 : Mem 64)
    (htc8 : tc + 8#64 ≠ 0#64) (hrtNe : rt ≠ 0#64) (henvNe : envRaw ≠ 0#64)
    (hNonInd : v2TcLkEnvNonIndBound8 lkenv) : SfTcMemSafeCfg :=
  { M := 0
    rt := rt
    pool := pool
    envP := envRaw
    envVer := envVer
    st := stRaw
    tc := tc
    hooks := 0#64
    defSafety := 1#32
    natMax := 134217728#64
    lkenv := lkenv
    R_env := R_env
    tc8Ne := htc8
    rtNe := hrtNe
    envPNe := henvNe
    mGe := Or.inl rfl
    natMaxLt := by unfold lkMaxMpzLimbs; decide
    recArityLt := fun nm rv hf => False.elim (hNonInd nm (.recInfo rv) hf)
    envMemPin := Eq mEnv0
    heapEnvPin := fun Hx => LkHeapLeOn (HeapReach H1 (rcSupp R_env)) H1 Hx
    heapEnvPin_mono := fun hle h0 => lkHeapLeOn_reach_trans h0 hle }

/-- Pure-memory `extInv` for Plain IndObs TC wrappers (heap-independent!). -/
@[expose] def v2IndTcEngExtInv (A_ext0 : AllocMap) (mExt0 : Mem 64) :
    LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop :=
  fun _ R_ext A_ext mExt =>
    R_ext = bagEmpty ∧ A_ext = A_ext0 ∧ mExt = mExt0 ∧ LkExtFramed A_ext0 (Eq mExt0)

end

/-! ## 2. Private Plain `RoState.empty` `v2SemCutAt` & Canon Lift Helpers -/

private theorem eng_tcOkVal3_getD {ws : List Nat} (h : tcOkVal3 ws) (i : Nat) :
    ws.getD i 0 ≤ 3 := by
  dsimp only [List.getD]
  cases hg : ws[i]? with
  | none => exact Nat.zero_le 3
  | some w => exact h w (List.mem_of_getElem? hg)

private theorem eng_hDefnCast {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    (hEnv : v2IndTcEngEnvOk bud env lkenv) :
    ∀ nm dv, lkenv.find? nm = some (.defnInfo dv) →
      ∃ (vc : VConstant) (val' : VExpr),
        env.constants (lkNameToVName nm) = some vc ∧
        vc.uvars = dv.toConstantVal.levelParams.length ∧
        env.defeqs ⟨vc.uvars, .const (lkNameToVName nm) (VLevel.params vc.uvars), val', vc.type⟩ ∧
        ∀ ws, ws.length = vc.uvars →
          bud.okDefEq ⟨vc.uvars, .const (lkNameToVName nm) (VLevel.params vc.uvars),
            val', vc.type⟩ ws →
          TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv
            dv.toConstantVal.levelParams (fun i => ws.getD i 0) .empty dv.value val' := by
  obtain ⟨hConstsTr, hDefnsTr, _, _, _, _, _, hBud3Def, _, _, hLkNi, _, _⟩ := hEnv
  intro nm dv hfind
  have hdvSafe : dv.safety = .safeDef := (hLkNi nm (.defnInfo dv) hfind).1
  have hfd : lkenv.findDefn? nm = some dv := by simp [LkEnv.findDefn?, hfind]
  obtain ⟨vc, val', hc, _, hdefeq, hcbVal⟩ := hDefnsTr nm dv hfd hdvSafe
  obtain ⟨vc0, hc0, _, huv, _, _⟩ := hConstsTr nm (.defnInfo dv) hfind
  have hvcEq : vc = vc0 := Option.some.inj (hc.symm.trans hc0); subst hvcEq
  exact ⟨vc, val', hc, huv, hdefeq, fun ws _ hokD =>
    hcbVal (fun i => ws.getD i 0) (eng_tcOkVal3_getD (hBud3Def _ ws hokD))⟩

private theorem eng_hConstInv {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat}
    (hEnv : v2IndTcEngEnvOk bud env lkenv) (hvPos : ∀ i < lps.length, 1 ≤ v i) :
    ∀ nm ci, lkenv.find? nm = some ci →
      ∃ vc : VConstant, env.constants (lkNameToVName nm) = some vc ∧
        vc.uvars = ci.levelParams.length ∧
        ∀ (us : List LkLevel) (us' : List VLevel),
          lkLevelsToVLevels lps us = some us' → us.length = vc.uvars →
          (∀ l ∈ us', l.WF lps.length) →
          bud.okConst (lkNameToVName nm) (us'.map (VLevel.eval v)) →
          ∀ (rE : LkExpr), v2ExprInstRel ci.levelParams us ci.type rE →
            ∃ (ty' : VExpr) (u : VLevel), u.WF lps.length ∧ u.eval v ≤ 8 ∧
              TrExprS env lkenv lps .empty rE ty' ∧
              TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
                .empty rE ty' ∧
              HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v []
                ty' (.sort u) ∧
              IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v []
                (vc.type.instL us') ty' (.sort u) := by
  obtain ⟨hConstsTr, _, hmE, hConst, hSt, _, hBud3Const, _, _, _, hLkNi, _, _⟩ := hEnv
  intro nm ci hfind
  obtain ⟨vc, hvc, _, huv, _, hcbTy⟩ := hConstsTr nm ci hfind
  refine ⟨vc, hvc, huv, fun us us' hus hlen hUsWf hOkC rE hRel => ?_⟩
  have hUsLen : us'.length = vc.uvars := by have hl := (lkLevelsToVLevels_wf hus).1; omega
  have h3 : ∀ i, (us'.map (VLevel.eval v)).getD i 0 ≤ 3 :=
    eng_tcOkVal3_getD (hBud3Const _ _ hOkC)
  have hTrTy0 := hcbTy (fun i => (us'.map (VLevel.eval v)).getD i 0) h3
  have hProjSafe : TrProjCastBInstLSafe (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      lkenv ci.toConstantVal.levelParams.length lps.length v us' := fun hPr => by
    obtain ⟨_, _, _, _, _, _, _, _, _, hInd, _⟩ := hPr; exact False.elim (hLkNi _ _ hInd)
  have hTrRaw : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v .empty
      (UnivTcInferCoreWpBase.lkExprInstantiateLParamsRaw ci.toConstantVal.type
        ci.toConstantVal.levelParams us) (vc.type.instL us') :=
    trExprCastB_instantiateLParamsRaw (by omega) hus hProjSafe hTrTy0
  obtain ⟨u0, hBu0, hTyEq0⟩ := hSt.2.2.2.2.1 hvPos hvc hUsLen hUsLen hUsWf hUsWf
    (VLevel.listEquiv_refl us') hOkC
  obtain ⟨u, huWf, huEqv, hTyRawB⟩ := hTyEq0.hasType_l
  have hTyRaw : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v []
      (vc.type.instL us') (.sort u) := hmE.metaCast.embed_isDefEqB hTyRawB
  have hEqv := v2ExprInstRel_levelEquiv_raw (by omega) hus (trExprCastB_levelsValid hTrTy0) hRel
  obtain ⟨ty', hcbTy', hDefTy⟩ :=
    trExprCastB_of_levelEquiv (v2Tc4_tcInferCastBMeta hmE hSt hConst hLkNi) hEqv hTrRaw hTyRaw
  have hTySort' := IsDefEqCastB.refl_r hDefTy
  exact ⟨ty', u, huWf, (huEqv v).symm ▸ hBu0,
    v2Tc4_trExprCastB_to_trExprS hmE hSt hLkNi hvPos .nil hcbTy' hTySort', hcbTy', hTySort', hDefTy⟩

private theorem eng_v2SemCutAt_zero {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0) :
    v2SemCutAt ro cfg rawBase extInv bud env lps v pfx0 ng0 Γext 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro fvSt dyn H R A F Δ k e io eE m Q hk hm hFv _ he _ hlc _ _ _ hQ
    have hk0 : k = 0 := Nat.le_zero.mp hk; subst hk0
    have hFn : lean__tc_infer_type_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
    have hB : kBudget 0 0 0 0 = 0 + 1 := rfl
    rw [hB]; refine lkTcFullRecEnv_core_intro hFn ?_
    dsimp only [lkTcCoreStepEnv, leanTcInferTypeCoreSpec, cCall1]
    have hHasLB : Extern.mk "lk_expr_has_loose_bvars" t1 [i32] ∈ lkTcFullRecMod.externs := by
      dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mfn
    refine v2_cCall_clean (ex := Extern.mk "lk_expr_has_loose_bvars" t1 [i32])
      hClean hHasLB (by decide) (by decide) (v2Sem_to_roDisj hm)
      (v2Sem_hasLooseBvars_ok hm he fun b _ _ => ?_)
    dsimp only
    by_cases hbNe : b ≠ 0#32
    · rw [ite_eq_left hbNe]
      exact v2_mTcFail (extInv := extInv) hClean extMono hm (by decide)
        (UnivTcDefEqDeltaWpBase.liveExprIn_liveObjAtH he) (Or.inl rfl) (Or.inl rfl)
        fun ec H1 m1 dyn1 hext1 hdy1 hm1 =>
          hQ false 0#64 ec fvSt dyn1 H1 m1
            ⟨fun _ _ h => h, fun _ _ h _ => h, msStep_of_heapExt hext1,
             hdy1.1, hdy1.2.1, hdy1.2.2.2.1, hdy1.2.2.2.2.1, hdy1.2.2.2.2.2.1⟩ hFv hm1
            fun h => by cases h
    · rw [ite_eq_right hbNe]
      refine v2_scopedRecDepthEnter (extInv := extInv) (n := 0) hClean extMono hm
        (fun H1 m1 dyn1 hext1 hdy1 hm1 =>
          v2_mTcErrCode (extInv := extInv) hClean extMono hm1 (by decide)
            fun ec H2 m2 dyn2 hext2 hdy2 hm2 =>
              hQ false 0#64 ec fvSt dyn2 H2 m2
                ⟨fun _ _ h => h, fun _ _ h _ => h,
                 msStep_of_heapExt (LkHeapExt.trans hext1 hext2),
                 hdy2.1.trans hdy1.1, hdy2.2.1.trans hdy1.2.1,
                 hdy2.2.2.2.1.trans hdy1.2.2.2.1, hdy2.2.2.2.2.1.trans hdy1.2.2.2.2.1,
                 hdy2.2.2.2.2.2.1.trans hdy1.2.2.2.2.2.1⟩ hFv hm2 fun h => by cases h)
        (fun _ _ hk1Lt _ => by omega)
  · intro fvSt dyn H R A F Δ k e cr cp cache eE m Q hk hm hFv _ _ _ _ _ _ _ hQ
    have hk0 : k = 0 := Nat.le_zero.mp hk; subst hk0
    have hFn : lean__tc_whnf_core_cached ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mfn
    have hB : kBudget 0 0 0 0 = 0 + 1 := rfl
    rw [hB]; refine lkTcFullRecEnv_whnfRem_intro hFn ?_
    dsimp only [lkTcWhnfRemStepEnv, leanTcWhnfCoreCachedSpec]
    refine v2_scopedRecDepthEnter (extInv := extInv) (n := 0) hClean extMono hm
      (fun H1 m1 dyn1 hext1 hdy1 hm1 =>
        v2_mTcErrCode (extInv := extInv) hClean extMono hm1 (by decide)
          fun ec H2 m2 dyn2 hext2 hdy2 hm2 =>
            hQ false 0#64 ec fvSt dyn2 H2 m2
              ⟨fun _ _ h => h, fun _ _ h _ => h,
               msStep_of_heapExt (LkHeapExt.trans hext1 hext2),
               hdy2.1.trans hdy1.1, hdy2.2.1.trans hdy1.2.1,
               hdy2.2.2.2.1.trans hdy1.2.2.2.1, hdy2.2.2.2.2.1.trans hdy1.2.2.2.2.1,
               hdy2.2.2.2.2.2.1.trans hdy1.2.2.2.2.2.1⟩ hFv hm2 fun h => by cases h)
      (fun _ _ hk1Lt _ => by omega)
  · intro fvSt dyn H R A F Δ k t s tE sE m Q hk hm hFv _ _ _ _ _ _ _ _ _ _ _ hQ
    have hk0 : k = 0 := Nat.le_zero.mp hk; subst hk0
    have hFn : lean__tc_is_def_eq_core ∈ lkTcDefEqExtFns := by dsimp only [lkTcDefEqExtFns]; mfn
    have hB : kBudget 0 0 0 0 = 0 + 1 := rfl
    rw [hB]; refine lkTcFullRecEnv_defEqExt_intro hFn ?_
    dsimp only [lkTcDefEqExtStepEnv, leanTcIsDefEqCoreSpec, cCall0]
    refine v2_scopedRecDepthEnter (extInv := extInv) (n := 0) hClean extMono hm
      (fun H1 m1 dyn1 hext1 hdy1 hm1 =>
        v2_mTcErrCode (extInv := extInv) hClean extMono hm1 (by decide)
          fun ec H2 m2 dyn2 hext2 hdy2 hm2 =>
            hQ false false ec fvSt dyn2 H2 m2
              ⟨fun _ _ h => h, fun _ _ h _ => h,
               msStep_of_heapExt (LkHeapExt.trans hext1 hext2),
               hdy2.1.trans hdy1.1, hdy2.2.1.trans hdy1.2.1,
               hdy2.2.2.2.1.trans hdy1.2.2.2.1, hdy2.2.2.2.2.1.trans hdy1.2.2.2.2.1,
               hdy2.2.2.2.2.2.1.trans hdy1.2.2.2.2.2.1⟩ hFv hm2 fun h => by cases h)
      (fun _ _ hk1Lt _ => by omega)

private theorem eng_inter_empty (m : Mem 64) : m.inter RoState.empty.mem = ∅ := by
  apply ExtHashMap.ext_getElem?; intro k
  simp [RoState.empty, ExtHashMap.inter_eq]

private theorem eng_codeExtends_empty (ro : RoState) : RoState.CodeExtends RoState.empty ro where
  addr_mono _ _ h := by simp [RoState.empty] at h
  mem_mono _ _ h := by simp [RoState.empty] at h
  codeAddr_mono _ _ h := by simp [RoState.empty] at h

private theorem eng_foldFnEnv_roEmpty_le (ro : RoState) :
    ∀ (fs : List Fn) {Γ₁ Γ₂ : Env}, Env.le Γ₁ Γ₂ →
      Env.le (foldFnEnv RoState.empty sfBotCodeSpec Γ₁ fs) (foldFnEnv ro sfBotCodeSpec Γ₂ fs)
  | [], _, _, h => fun g a b xs m Q _ hg => by
      dsimp only [foldFnEnv] at hg ⊢; exact h g a b xs m Q _ hg
  | f :: fs, _, _, h =>
    eng_foldFnEnv_roEmpty_le ro fs fun g a b xs m Q X hg => by
      dsimp only [extendFnEnv] at hg ⊢
      by_cases hnm : g = f.name
      · rw [ite_eq_left hnm] at hg ⊢
        obtain ⟨ha, hb, hwp⟩ := hg
        exact ⟨ha, hb, wpRoInd_conseq (eng_codeExtends_empty ro) h
          (fun _ _ _ _ _ _ _ hx => hx) (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ _ hwp⟩
      · rw [ite_eq_right hnm] at hg ⊢; exact h g a b xs m Q _ hg

private theorem eng_hB128_to_kBud {minFloor stepCost maxB : Nat}
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    minFloor + (6 + kBudget 0 128 6 0) * stepCost ≤ maxB := by
  have hLe : 6 + kBudget 0 128 6 0 ≤ sfTcSoundBudgetC 0 * (128 + 1) := by
    unfold kBudget sfTcSoundBudgetC; decide
  have := Nat.mul_le_mul_right stepCost hLe
  omega

public section

/-- **Plain `hooks = 0#64` 128-Fuel Compiled `v2SemCutAt` Engine (`v2IndTcEng_plain_mkCut`):**
constructs `hClean`, `hUnfoldB`, and `v2SemCutAt RoState.empty ... 128` directly from MR 207
Part 2's cut theorems (`v2Cut_inferTypeCore`, `v2Cut_whnfCoreCached`, `v2Cut_isDefEqCore`) with
**ZERO `m.inter ro.mem = ∅` and ZERO Mode-V callbacks**! -/
theorem v2IndTcEng_plain_mkCut
    {semL2Plain : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hMonoSemAt : ∀ {k'}, k' ≤ maxB → ∀ g a b xs m P Q E,
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m Q E)
    {rt pool envRaw envVer stRaw tc : BitVec 64}
    {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat}
    {R_env : Bag} {H1 : LkHeapMap} {mEnv0 mExt0 : Mem 64} {rawBase A_ext0 : AllocMap}
    {pfx0 : LkName} {ng0 : Nat}
    (htc8 : tc + 8#64 ≠ 0#64) (hrtNe : rt ≠ 0#64) (henvNe : envRaw ≠ 0#64)
    (hEnv : v2IndTcEngEnvOk bud env lkenv)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hv3 : ∀ i, v i ≤ 3) :
    let Γ1b := foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
      lkSfAccHookMod.fns
    let B_ext := minFloor + 6 * stepCost
    let Γext := semAt Γ1b B_ext
    let cfg := v2IndTcEngMkCfg rt pool envRaw envVer stRaw tc lkenv R_env H1 mEnv0
      htc8 hrtNe henvNe hEnv.2.2.2.2.2.2.2.2.2.2.1
    let extInv := v2IndTcEngExtInv A_ext0 mExt0
    (∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter RoState.empty.mem = ∅ →
        sfMpzBoundLeCompiledEnv sfBotCodeSpec e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter RoState.empty.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False)) ∧
    (∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE m0} {Q0 : Post [i64]},
      v2TcSemInvB RoState.empty cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0
        H0 R0 A0 F0 Δ0 k0 m0 →
      LiveExprIn H0 x xE → RcReachMs cfg.R_env R0 H0 x →
      lkExprLC xE → tcNoLitProjMData xE = true →
      (∀ r H' m' dyn', MsStep cfg.R_env R0 H0 H' →
        dyn'.head = dyn0.head ∧ dyn'.numIdx = dyn0.numIdx ∧ dyn'.er = dyn0.er ∧
        dyn'.lpP = dyn0.lpP ∧ dyn'.recD = dyn0.recD ∧ dyn'.maxRecD = dyn0.maxRecD ∧
        dyn'.fl = dyn0.fl ∧ dyn'.pad = dyn0.pad →
        v2TcSemInvB RoState.empty cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn'
          H' (if r = 0#64 then R0 else rcAdd1 R0 r) A0 F0 Δ0 k0 m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧
          (∀ id, v2LkExprHasFVar id rE → v2LkExprHasFVar id xE) ∧
          (∀ u, xE = .sort u → False) ∧
          (v2Sort7Type lps v xE → v2Sort7Type lps v rE) ∧
          (v2Sort6Bound lps v xE → v2Sort6Bound lps v rE) ∧
          ∀ (Δ1 : VLCtx) (e1' T1 : VExpr),
            CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ1.toVCtx →
            TrExprS env cfg.lkenv lps Δ1 xE e1' →
            TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
              Δ1 xE e1' →
            HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
              Δ1.toVCtx e1' T1 →
            ∃ r', lkExprLC rE ∧ tcNoLitProjMData rE = true ∧
              TrExprS env cfg.lkenv lps Δ1 rE r' ∧
              TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
                Δ1 rE r' ∧
              IsDefEqCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
                Δ1.toVCtx e1' r' T1) →
        Q0 (r, ()) m') →
      Γext "lk_tc_unfold_definition" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0 (fun _ _ _ _ =>
        False)) ∧
    v2SemCutAt RoState.empty cfg rawBase extInv bud env lps v pfx0 ng0 Γext 128 := by
  let Γ1b := foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
    lkSfAccHookMod.fns
  let B_ext := minFloor + 6 * stepCost
  let Γext := semAt Γ1b B_ext
  let cfg := v2IndTcEngMkCfg rt pool envRaw envVer stRaw tc lkenv R_env H1 mEnv0
    htc8 hrtNe henvNe hEnv.2.2.2.2.2.2.2.2.2.2.1
  let extInv := v2IndTcEngExtInv A_ext0 mExt0
  have hBudFit := eng_hB128_to_kBud hB128
  have hBextMax : B_ext ≤ maxB := by
    dsimp only [B_ext]; rw [Nat.add_mul] at hBudFit; omega
  have hPresSemAt : ∀ {k'}, k' ≤ maxB → ∀ g a b xs m P E, m.inter RoState.empty.mem = ∅ →
      semAt Γ1b k' g a b xs m P E →
      semAt Γ1b k' g a b xs m (fun r m' => m'.inter RoState.empty.mem = ∅ ∧ P r m') E :=
    fun hk' g a b xs m P E _ h => hMonoSemAt hk' g a b xs m P _ E h fun _ m' hp =>
      ⟨eng_inter_empty m', hp⟩
  have hBotM : ∀ p as bs, Env.QuotProofs.SpecMono (sfBotCodeSpec p as bs) :=
    fun _ _ _ _ _ _ _ _ _ h _ => False.elim h
  have hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter RoState.empty.mem = ∅ →
        sfMpzBoundLeCompiledEnv sfBotCodeSpec e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter RoState.empty.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {e0} he0 hneU hneQ {xs m0 Q0} hD h =>
      v2Sem_lift_clean_roDisj api RoState.empty hBotM (fun _ _ _ _ _ _ _ h0 => h0) (k := B_ext)
        (by dsimp only [B_ext]; omega) hBextMax
        (hPresSemAt hBextMax) (hMonoSemAt hBextMax) he0 hneU hneQ hD h
  have hExtMono : ∀ {H0 H2 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H2 →
      extInv H0 R0 A0 m0 → extInv H2 R0 A0 m0 := fun _ h => h
  have hExtFr : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0) :=
    fun ⟨_, hA, hm0, hFr⟩ => by subst hA; subst hm0; exact hFr
  have hDefnCast := eng_hDefnCast hEnv
  have hConstInv := eng_hConstInv hEnv hvPos
  obtain ⟨_, _, hmE, hConst, hSt, hBudDe, _, _, hUses, hNoSh, hLkNi, hQi0, _⟩ := hEnv
  have hcl : env.Closed := hSt.1
  have hAccelB : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE m0} {Q0 : Post [i64]},
      cfg.hooks ≠ 0#64 →
      v2TcSemInvB RoState.empty cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0
        H0 R0 A0 F0 Δ0 k0 m0 →
      LiveExprIn H0 x xE → tcNoLitProjMData xE = true →
      (∀ m' dyn',
        dyn'.head = dyn0.head → dyn'.numIdx = dyn0.numIdx → dyn'.er = dyn0.er →
        dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
        dyn'.fl = dyn0.fl → dyn'.pad = dyn0.pad →
        v2TcSemInvB RoState.empty cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn'
          H0 R0 A0 F0 Δ0 k0 m' → Q0 (0#64, ()) m') →
      Γext "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0 (fun _ _ _ _ => False) :=
    fun hHkNe => absurd rfl hHkNe
  have hUnfoldB : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE m0} {Q0 : Post [i64]},
      v2TcSemInvB RoState.empty cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0
        H0 R0 A0 F0 Δ0 k0 m0 →
      LiveExprIn H0 x xE → RcReachMs cfg.R_env R0 H0 x →
      lkExprLC xE → tcNoLitProjMData xE = true →
      (∀ r H' m' dyn', MsStep cfg.R_env R0 H0 H' →
        dyn'.head = dyn0.head ∧ dyn'.numIdx = dyn0.numIdx ∧ dyn'.er = dyn0.er ∧
        dyn'.lpP = dyn0.lpP ∧ dyn'.recD = dyn0.recD ∧ dyn'.maxRecD = dyn0.maxRecD ∧
        dyn'.fl = dyn0.fl ∧ dyn'.pad = dyn0.pad →
        v2TcSemInvB RoState.empty cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn'
          H' (if r = 0#64 then R0 else rcAdd1 R0 r) A0 F0 Δ0 k0 m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧
          (∀ id, v2LkExprHasFVar id rE → v2LkExprHasFVar id xE) ∧
          (∀ u, xE = .sort u → False) ∧
          (v2Sort7Type lps v xE → v2Sort7Type lps v rE) ∧
          (v2Sort6Bound lps v xE → v2Sort6Bound lps v rE) ∧
          ∀ (Δ1 : VLCtx) (e1' T1 : VExpr),
            CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ1.toVCtx →
            TrExprS env cfg.lkenv lps Δ1 xE e1' →
            TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
              Δ1 xE e1' →
            HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
              Δ1.toVCtx e1' T1 →
            ∃ r', lkExprLC rE ∧ tcNoLitProjMData rE = true ∧
              TrExprS env cfg.lkenv lps Δ1 rE r' ∧
              TrExprCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v
                Δ1 rE r' ∧
              IsDefEqCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
                Δ1.toVCtx e1' r' T1) →
        Q0 (r, ()) m') →
      Γext "lk_tc_unfold_definition" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0 (fun _ _ _ _ =>
        False) :=
    fun hm0 hx hRx hlc hNo hQ0 =>
      v2Sem_unfoldDef_semAt_ok api RoState.empty hBotM (fun _ _ _ _ _ _ _ h => h) (k := B_ext)
        (Nat.le_refl _) hBextMax hPresSemAt hMonoSemAt hm0 hExtMono hExtFr
        hmE hSt hConst hBudDe hUses hNoSh hLkNi hvPos hv3 hDefnCast (fun h => absurd rfl h)
        hx hRx hlc hNo fun r H' m' dyn' hst hdy hm' hr =>
          hQ0 r H' m' dyn' hst hdy hm' fun hr0 =>
            let ⟨rE, hrL, _, hFv, hNotS, hS7, hS6, hSem⟩ := hr hr0
            ⟨rE, hrL, hFv, hNotS, hS7, hS6, hSem⟩
  have hQiB : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0} {Q0 : Post [i32]},
      v2TcSemInvB RoState.empty cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0
        H0 R0 A0 F0 Δ0 k0 m0 →
      (∃ R4, (cell64 (cfg.st + 16#64) cfg.envP ⋆ R4) m0) → Q0 (0#32, ()) m0 →
      Γext "lk_env_is_quot_init" [i64] [i32] (cfg.envP, ()) m0 Q0 (fun _ _ _ _ => False) :=
    fun hm0 henvP hQ0 => v2Sem_isQuotInit_false_ok api RoState.empty hQi0 hm0 henvP hQ0
  have hInstB : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE ps psL vs vsL m0} {Q0 : Post [i64]},
      v2TcSemInvB RoState.empty cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0
        H0 R0 A0 F0 Δ0 k0 m0 →
      LiveExprIn H0 x xE →
      LiveLpsIn H0 ps psL → UnivTcWhnfDeepWpBase.LiveLvlsIn H0 vs vsL →
      (∀ l ∈ vsL, l.DepthBounded) →
      (∀ r H' m', MsStep cfg.R_env R0 H0 H' →
        v2TcSemInvB RoState.empty cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0
          H' (if r = 0#64 then R0 else rcAdd1 R0 r) A0 F0 Δ0 k0 m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧ v2ExprInstRel psL vsL xE rE) → Q0 (r, ()) m') →
      Γext "lk_expr_instantiate_lparams" [i64, i64, i64, i64, i64] [i64]
        (cfg.rt, cfg.pool, x, ps, vs, ()) m0 Q0 (fun _ _ _ _ => False) :=
    fun hm0 hx hps hvs hvDb hQ0 =>
      v2Sem_instLParams_semAt_ok api RoState.empty (hPresSemAt hBextMax) (hMonoSemAt hBextMax)
        hm0 hExtMono hExtFr hx hps hvs hvDb hQ0
  have hMkPiB : ∀ {fvSt1 dyn1 H1' R1 A_b F_b A1 F1 Δ1 k1 d1 s1 c1 cB1 ps1} {fids1 : List LkName}
      {bp1 bE1 remD m1} {Q1 : Post [i64]},
      UnivTcTotalTermBase.ObjVecTok A_b F_b d1 s1 c1 cB1 ps1 A1 F1 →
      v2TcSemInvB RoState.empty cfg rawBase extInv bud env lps v pfx0 ng0 fvSt1 dyn1
        H1' R1 A1 F1 Δ1 k1 m1 →
      LiveExprIn H1' bp1 bE1 → ∀ (hPlen : ps1.length = fids1.length),
      (∀ (i : Nat) (hi : i < ps1.length),
        LiveExprIn H1' ps1[i] (.fvar (fids1[i]'(hPlen ▸ hi))) ∧ RcReachMs cfg.R_env R1 H1' ps1[i]) →
      (∀ (i : Nat) (hi : i < fids1.length), ∃ vd, (some fids1[i], vd) ∈ Δ1.entries) →
      (∀ r H' m', MsStep cfg.R_env R1 H1' H' →
        ((r = 0#64 ∧
            v2TcSemInvB RoState.empty cfg rawBase extInv bud env lps v pfx0 ng0 fvSt1 dyn1
              H' R1 A1 F1 Δ1 k1 m') ∨
         (r ≠ 0#64 ∧ ∃ (ds : List UnivAlgLctxWpBind.LkBindingDecl) (hds : ds.length = fids1.length),
           (∀ (i : Nat) (hi : i < fids1.length),
             match fvSt1 fids1[i], ds[i]'(hds.symm ▸ hi) with
             | some (.cdecl tyE), .cdecl _ ty' _ => ty' = tyE
             | some (.ldecl tyE valE), .ldecl _ ty' val' => ty' = tyE ∧ val' = valE
             | _, _ => False) ∧
           LiveExprIn H' r (UnivAlgLctxWpBind.lkLctxMkBindingFold false (decide (remD ≠ 0#32))
             (fids1.map LkExpr.fvar) ds (bE1.abstractPure 0 (fids1.map LkExpr.fvar))) ∧
           v2TcSemInvB RoState.empty cfg rawBase extInv bud env lps v pfx0 ng0 fvSt1 dyn1
             H' (rcAdd1 R1 r) A1 F1 Δ1 k1 m')) → Q1 (r, ()) m') →
      Γext "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] [i64]
        (cfg.rt, cfg.tc + 8#64, s1, d1, bp1, remD, ()) m1 Q1 (fun _ _ _ _ => False) :=
    fun htok hm1 hbp hPlen hrel hmemΔ hQ1 =>
      v2Sem_lctxMkPi_semAt_ok api RoState.empty htok hm1 hExtMono hExtFr hbp hPlen hrel hmemΔ
        fun r H' m' hst hOr => hQ1 r H' m' hst
          (hOr.imp (fun ⟨hr0, hm'⟩ => ⟨hr0, hm' (eng_inter_empty m')⟩)
            (fun ⟨hrNe, ds, hds, hmt, hrL, hm'⟩ =>
              ⟨hrNe, ds, hds, hmt, hrL, hm' (eng_inter_empty m')⟩))
  have hCut128 : v2SemCutAt RoState.empty cfg rawBase extInv bud env lps v pfx0 ng0 Γext 128 :=
    Nat.rec (motive := v2SemCutAt RoState.empty cfg rawBase extInv bud env lps v pfx0 ng0 Γext)
      (eng_v2SemCutAt_zero (extInv := extInv) hClean hExtMono)
      (fun _ ih =>
        ⟨v2Cut_inferTypeCore (extInv := extInv) hSt hmE hConst hUses hvPos hv3 hcl hLkNi hNoSh
           rfl hConstInv hClean hAccelB hUnfoldB hInstB hMkPiB hExtMono hExtFr ih,
         v2Cut_whnfCoreCached (extInv := extInv) (Hsem := boundedHierarchy8) hSt hmE hvPos hcl
           hLkNi hNoSh rfl hClean hQiB hExtMono hExtFr ih,
         v2Cut_isDefEqCore (extInv := extInv) hSt hmE hConst hvPos hcl hUses hLkNi hNoSh rfl
           hClean hAccelB hUnfoldB hExtMono hExtFr ih⟩) 128
  exact ⟨hClean, hUnfoldB, hCut128⟩

/-- Lifts ANY `lkTcFullRecEnv` derivation at `RoState.empty` (rank `rk ≤ 6`) straight into
`sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` via `api.hmono` (`RoState.CodeExtends`)
and `api.hsem`! -/
theorem v2IndTcEng_lift_fullRec_to_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {rk : Nat} (hrk : rk ≤ 6)
    (fn : Fn) (hfn : fn ∈ lkTcFullRecMod.fns)
    {nm : Sym} {as rs : List Ty} (hNm : fn.name = nm) (hAs : fn.as = as) (hRs : fn.rs = rs)
    (hNotPre : nm ∉ sfV2IndPreFns.map Fn.name)
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs}
    (hrec : lkTcFullRecEnv
      (semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) (minFloor + 6 * stepCost))
      (kBudget 0 128 rk 0) nm as rs xs m Q (fun _ _ _ _ => False)) :
    sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro nm as rs xs m Q
      (fun _ _ _ _ => False) := by
  subst hNm; subst hAs; subst hRs
  let Γ1b0 := foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
    lkSfAccHookMod.fns
  let Γ1bR := foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let B_ext := minFloor + 6 * stepCost
  have hBudFit := eng_hB128_to_kBud hB128
  have hB : B_ext + kBudget 0 128 6 0 * stepCost ≤ maxB := by
    dsimp only [B_ext]; rw [Nat.add_mul] at hBudFit; omega
  have hfnL2 : fn ∈ lkSfTcEngineSccMod.fns := lkTcFullRecMod_fns_sub_l2 fn hfn
  have hfnNm : fn.name ∈ lkSfTcEngineSccMod.fns.map Fn.name := List.mem_map_of_mem hfnL2
  have hKLe : kBudget 0 128 rk 0 ≤ kBudget 0 128 6 0 := by unfold kBudget; omega
  have hpos : 0 < kBudget 0 128 rk 0 := by unfold kBudget; omega
  have hB' : B_ext + kBudget 0 128 rk 0 * stepCost ≤ maxB := by
    have := Nat.mul_le_mul_right stepCost hKLe; omega
  have hKeq : kBudget 0 128 rk 0 = (kBudget 0 128 rk 0 - 1) + 1 := by omega
  have hSub : B_ext + kBudget 0 128 rk 0 * stepCost - stepCost =
      B_ext + (kBudget 0 128 rk 0 - 1) * stepCost := by
    have : kBudget 0 128 rk 0 * stepCost = (kBudget 0 128 rk 0 - 1) * stepCost + stepCost :=
      (congrArg (· * stepCost) hKeq).trans (Nat.succ_mul _ _)
    omega
  have hSc : stepCost ≤ B_ext + kBudget 0 128 rk 0 * stepCost := by
    have := Nat.mul_le_mul_right stepCost hpos; omega
  have hSemAt0 : semAt Γ1b0 maxB fn.name fn.as fn.rs xs m Q (fun _ _ _ _ => False) := by
    refine api.hbmono Γ1b0 _ maxB hB' _ _ _ xs m Q _ (api.step hfnL2 (by omega) hSc hB' ?_)
    rw [hSub]
    refine wp_mono (fun _ _ h => h) (fun _ _ _ _ hf => hf.elim) _ m (lkTcFullRecMod_step_wp
      (semAt Γ1b0 (B_ext + (kBudget 0 128 rk 0 - 1) * stepCost))
      (lkTcFullStepPrev (semAt Γ1b0 B_ext) (kBudget 0 128 rk 0 - 1)) ?_ fn hfn xs m Q _
      (hKeq ▸ hrec))
    intro g as bs ys m0 P0 E0 hprev; rcases hprev with ⟨hsig, hbelow⟩ | ⟨hsig, he⟩
    · obtain ⟨f', hf', hE⟩ := List.mem_map.mp hsig
      have h1 : f'.name = g := congrArg Prod.fst hE
      have h2 : f'.as = as := congrArg (fun t => t.2.1) hE
      have h3 : f'.rs = bs := congrArg (fun t => t.2.2) hE; subst h1 h2 h3
      obtain ⟨i, hiLt, hiRec⟩ := (lkTcFullRecBelow_iff (semAt Γ1b0 B_ext) _ _ _ _ _ _ _ _).mp hbelow
      have hiMul := Nat.mul_le_mul_right stepCost (Nat.lt_succ_iff.mp hiLt)
      have hj1 := Nat.mul_le_mul_right stepCost (Nat.sub_le (kBudget 0 128 rk 0) 1)
      exact api.hbmono Γ1b0 (B_ext + i * stepCost) _ (by omega) _ _ _ ys m0 P0 E0
        (lkTcFullRecEnv_le_semAt api (Nat.le_add_right _ _) (fun _ _ _ _ _ _ h => h) i
          (by omega) f' hf' _ _ _ _ hiRec)
    · exact api.hbmono Γ1b0 B_ext _ (Nat.le_add_right _ _) _ _ _ ys m0 P0 E0 he
  have hL1EmptyLe : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
      (sfCanonΓL1 lkSfRtLiveMod ro) := by
    unfold sfCanonΓL1
    exact eng_foldFnEnv_roEmpty_le ro lkSfRtLiveMod.fns
      (Γ₁ := fun _ _ _ _ _ _ _ => False) (Γ₂ := fun _ _ _ _ _ _ _ => False)
      fun _ _ _ _ _ _ _ h => h
  have hΓ1bLe : Env.le Γ1b0 Γ1bR := eng_foldFnEnv_roEmpty_le ro lkSfAccHookMod.fns hL1EmptyLe
  have hSemR : semL2Plain Γ1bR fn.name fn.as fn.rs xs m Q (fun _ _ _ _ => False) :=
    api.hsem Γ1bR _ _ _ xs m Q _ (api.hmono Γ1b0 Γ1bR maxB hΓ1bLe _ _ _ xs m Q _ hSemAt0)
  have hLe := v2Obs_preEnv_wired86_le_canon deps hL2Sub ro hL1Le
  apply hLe; unfold sfV2IndPreEnv
  rw [foldFnEnv_eq_of_not_mem hNotPre]; unfold extendSemEnv
  rw [ite_eq_left (by simp [hfnNm])]
  exact hSemR

end

#assert_std3 v2IndTcEngNgenOk
#assert_std3 v2IndTcEngNgenOk_ne
#assert_std3 v2IndTcEngNgenOk_rot1
#assert_std3 v2IndTcEngNgenOk_of_exit
#assert_std3 v2IndTcEngEnvOk
#assert_std3 v2IndTcEngMkCfg
#assert_std3 v2IndTcEngExtInv
#assert_std3 v2IndTcEng_plain_mkCut
#assert_std3 v2IndTcEng_lift_fullRec_to_canon

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngCore
