/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2BridgeB
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Accel
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Unfold
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2WhnfCut
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2DefEqCut
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferCut
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Bind
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpMeta
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Top: Unconditional Discharge of `v2Tc4CastBEntrySoundLe`
(`SingleFile/UnivV2Tc4Part2Top`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Discharges the **4-entry TypeChecker leaf contract `v2Tc4CastBEntrySoundLe ro Γ2`**
UNCONDITIONALLY from the real compiled C0 `lkSfTcEngineSccMod`
(`Γ2 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b`) + live Kissat Mode-V
(`v2SemB_accelDispatch_semAt_ok`) + `v2TcSemInvB` + `V2NonIndGEnvState`:

1. **`top_hDefnCast_of_env` & `top_hConstInv_of_env`**: derive `hDefnCast` and `hConstInv`
   unconditionally from `v2TrEnvCastB`, `V2NonIndGEnvState`, `DefEqsConstInvB`,
   `v2TcLkEnvNonIndBound8`, and `(∀ c ws, bud.okConst c ws → tcOkVal3 ws)` /
   `(∀ df ws, bud.okDefEq df ws → tcOkVal3 ws)` with ZERO `lkExprLevelsReduced`!
2. **`top_mkAll` (`hCut128`)**: closes the 3-way cyclic mutual induction
   (`lean__tc_infer_type_core`, `lean__tc_whnf_core_cached`, `lean__tc_is_def_eq_core`) over
   `0..128` via `Nat.rec` from `top_v2SemCutAt_zero` directly in
   `lkTcFullRecEnv (semAt Γ1b B_ext)` (`B_ext := minFloor + 6 * stepCost`).
3. **`v2Tc4Part2_entrySoundLe_discharged`**: sandwiches `v2TcSemInvB_enter` →
   `v2Rank_lk{Check,EnsureSort,IsProp,IsDefEq}` → `lkTcFullRecEnv_le_semAt` / `api.hsem` →
   `v2TcSemInvB_exit` under `minFloor + (6 + kBudget 0 128 6 0) * stepCost ≤ maxB` (`3347 ≤ 3354`,
   fitting directly inside `lkSfV2TcX64_budget_fl128_ok`!) to prove
   `v2Tc4CastBEntrySoundLe ro (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b)`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Top

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec (AllocMap)
open Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec Env.QuotProofs
open TypeChecker.Spec TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq TypeChecker.Engine
open TypeChecker.EngineProofs
open TypeChecker.EngineWpCore TypeChecker.EngineWpCore2 TypeChecker.EngineWpWhnf
open TypeChecker.EngineWpDefEq2 TypeChecker.EngineWpDefEq3 TypeChecker.EngineWpInfer
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open Spec.TcEnvMetaCastInv Spec.TcEnvMetaSound
open Kernel FullWpCanon FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp (Bag bagEmpty)
open UnivArenaTotalSafetyWpBase (LkDecodeEnvData)
open UnivTcFullCicBase
open UnivTcInferCoreWpBase (lkExprInstantiateLParamsRaw)
open UnivTcInferCastBWpBase (TrExprCastB TrProjCastBInstLSafe trExprCastB_levelsValid
  trExprCastB_instantiateLParamsRaw)
open UnivTcInferCastBWpMeta (trExprCastB_of_levelEquiv)
open UnivTcCicEnvWpBase (SfFVarStore)
open UnivTcWhnfDeepWpBase (rcAdd1 rcFull rcSupp heapReach_mono_root heapReach_of_heapLeOn)
open UnivTcDefEqDeltaWpBase (LkHeapExt LkLiveObjAtH liveExprIn_liveObjAtH LiveFootprint)
open UnivTcTotalTermBase (MsStep msStep_of_heapExt RcReachMs)
open UnivMpzBoundLeReach (lkHeapMaskTwoZone)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivTcBudgetStepSoundBase (lkTcFullRecEnv_le_semAt lkTcFullRecMod_fns_sub_l2)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2TcTriadCloseInv
open UnivV2Tc4DischargeMeta
open UnivV2Tc4DischargeMetaCr
open UnivV2Tc4DischargeInv
open UnivV2Tc4DischargeBridge
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2Lower1
open UnivV2Tc4Part2Lower2
open UnivV2Tc4Part2Lower3
open UnivV2Tc4Part2PolyRel
open UnivV2Tc4Part2PolyInst
open UnivV2Tc4Part2Bind
open UnivV2Tc4Part2DeltaMeta
open UnivV2Tc4Part2Unfold
open UnivV2Tc4Part2Accel
open UnivV2Tc4Part2Core
open UnivV2Tc4Part2Comb
open UnivV2Tc4Part2WhnfMeta (v2Tc4_noFVar_of_trExprS_empty)
open UnivV2Tc4Part2Infer1
open UnivV2Tc4Part2WhnfCut
open UnivV2Tc4Part2DefEqCut
open UnivV2Tc4Part2InferCut
open UnivV2Tc4Part2BridgeB
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2Top leaked arch imports: {arch.toList}"

local macro "mfn" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

/-! ## 1. Pure Environment & Bound-8 Helpers (`hDefnCast`, `hConstInv`, Reachability) -/

private theorem top_tcBound8Expr_noFVar :
    ∀ {e : LkExpr}, tcBound8Expr e = true → lkExprNoFVar e = true
  | .bvar _, _ | .sort _, _ | .const _ _, _ => rfl
  | .app f a, h => by
    simp only [tcBound8Expr, Bool.and_eq_true] at h
    simp [lkExprNoFVar, top_tcBound8Expr_noFVar h.1, top_tcBound8Expr_noFVar h.2]
  | .lam _ d b _, h | .forallE _ d b _, h => by
    simp only [tcBound8Expr, Bool.and_eq_true] at h
    simp [lkExprNoFVar, top_tcBound8Expr_noFVar h.1, top_tcBound8Expr_noFVar h.2]
  | .letE _ t v b _, h => by
    simp only [tcBound8Expr, Bool.and_eq_true] at h
    simp [lkExprNoFVar, top_tcBound8Expr_noFVar h.1.1, top_tcBound8Expr_noFVar h.1.2,
      top_tcBound8Expr_noFVar h.2]
  | .fvar _, h | .mvar _, h | .lit _, h | .mdata _ _, h | .proj _ _ _, h => by
    simp [tcBound8Expr] at h

private theorem top_tcOkVal3_getD {ws : List Nat} (h : tcOkVal3 ws) (i : Nat) :
    ws.getD i 0 ≤ 3 := by
  dsimp only [List.getD]
  cases hg : ws[i]? with
  | none => exact Nat.zero_le 3
  | some w => exact h w (List.mem_of_getElem? hg)

private theorem top_hDefnCast_of_env {budSub bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    (hTrEnv : v2TrEnvCastB budSub bud env lkenv)
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hBud3Def : ∀ df ws, bud.okDefEq df ws → tcOkVal3 ws) :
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
  intro nm dv hfind
  have hdvSafe : dv.safety = .safeDef := (hLkNi nm (.defnInfo dv) hfind).1
  have hfd : lkenv.findDefn? nm = some dv := by simp [LkEnv.findDefn?, hfind]
  obtain ⟨vc, val', hc, htrValS, hdefeq⟩ := hTrEnv.1.defns_tr nm dv hfd hdvSafe
  obtain ⟨vc0, hc0, _, huv, _⟩ := hTrEnv.1.consts_tr nm (.defnInfo dv) hfind
  have hvcEq : vc = vc0 := Option.some.inj (hc.symm.trans hc0)
  subst hvcEq
  exact ⟨vc, val', hc, huv, hdefeq, fun ws _ hokD =>
    hTrEnv.2.2 nm dv vc val' hfd hdvSafe hc htrValS (fun i => ws.getD i 0)
      (top_tcOkVal3_getD (hBud3Def _ ws hokD))⟩

private theorem top_hConstInv_of_env {budSub bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat}
    (hTrEnv : v2TrEnvCastB budSub bud env lkenv)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hSt : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hConst : DefEqsConstInvB bud env)
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hBud3Const : ∀ c ws, bud.okConst c ws → tcOkVal3 ws)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) :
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
  intro nm ci hfind
  obtain ⟨vc, hvc, _, huv, _⟩ := hTrEnv.1.consts_tr nm ci hfind
  refine ⟨vc, hvc, huv, fun us us' hus hlen hUsWf hOkC rE hRel => ?_⟩
  have hUsLen : us'.length = vc.uvars := by
    have hl := (lkLevelsToVLevels_wf hus).1; omega
  have h3 : ∀ i, (us'.map (VLevel.eval v)).getD i 0 ≤ 3 :=
    top_tcOkVal3_getD (hBud3Const _ _ hOkC)
  have hTrTy0 := hTrEnv.2.1 nm ci vc hfind hvc (fun i => (us'.map (VLevel.eval v)).getD i 0) h3
  have hProjSafe : TrProjCastBInstLSafe (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      lkenv ci.toConstantVal.levelParams.length lps.length v us' := fun hPr => by
    obtain ⟨_, _, _, _, _, _, _, _, _, hInd, _⟩ := hPr
    exact False.elim (hLkNi _ _ hInd)
  have hTrRaw : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v .empty
      (lkExprInstantiateLParamsRaw ci.toConstantVal.type ci.toConstantVal.levelParams us)
      (vc.type.instL us') :=
    trExprCastB_instantiateLParamsRaw (by omega) hus hProjSafe hTrTy0
  obtain ⟨u0, hBu0, hTyEq0⟩ := hSt.2.2.2.2.1 hvPos hvc hUsLen hUsLen hUsWf hUsWf
    (VLevel.listEquiv_refl us') hOkC
  obtain ⟨u, huWf, huEqv, hTyRawB⟩ := hTyEq0.hasType_l
  have huLe : u.eval v ≤ 8 := (huEqv v).symm ▸ hBu0
  have hTyRaw : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v []
      (vc.type.instL us') (.sort u) :=
    hmE.metaCast.embed_isDefEqB hTyRawB
  have hEqv := v2ExprInstRel_levelEquiv_raw (by omega) hus (trExprCastB_levelsValid hTrTy0) hRel
  have hmI := v2Tc4_tcInferCastBMeta hmE hSt hConst hLkNi
  obtain ⟨ty', hcbTy', hDefTy⟩ := trExprCastB_of_levelEquiv hmI hEqv hTrRaw hTyRaw
  have hTySort' : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v []
      ty' (.sort u) := IsDefEqCastB.refl_r hDefTy
  have htrTyS' := v2Tc4_trExprCastB_to_trExprS hmE hSt hLkNi hvPos .nil hcbTy' hTySort'
  exact ⟨ty', u, huWf, huLe, htrTyS', hcbTy', hTySort', hDefTy⟩

private theorem top_reach_to_sem {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H R A F Δ k m H1}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hlePin : ∀ H_r, cfg.heapEnvPin H_r → LkHeapLeOn (HeapReach H1 (rcSupp cfg.R_env)) H1 H_r)
    (hFp : LiveFootprint H1 (HeapReach H1 (rcSupp cfg.R_env)))
    {p : BitVec 64} (hp : HeapReach H1 (rcSupp cfg.R_env) p) :
    HeapReach H (rcSupp cfg.R_env) p := by
  rcases hm with ⟨H_sub, _, _, _, H_real, _, _, _, _, _, _, _, _, hH, _, _, _, _, _,
    ⟨_, _, hPin⟩, _, hSub, _, _, _, _, _, hnd, _, _, _, _, _, hLive, _⟩
  have hrReal : HeapReach H_real (rcSupp cfg.R_env) p :=
    heapReach_of_heapLeOn ⟨hFp.2, hFp.1⟩ (hlePin H_real hPin)
      (fun _ h => TwoZoneReach.root h) p hp
  have hFpReal : UnivTcWhnfDeepWpBase.LiveFootprint H_real (HeapReach H_real (rcSupp cfg.R_env)) :=
    UnivTcWhnfDeepWpBase.liveFootprint_reach hnd fun q hq =>
      hLive q (by unfold rcSupp at hq ⊢; dsimp only; unfold rcFull; omega)
  have hLeSub : LkHeapLeOn (HeapReach H_real (rcSupp cfg.R_env)) H_real H_sub := fun x o hr hx =>
    ⟨o, hSub.2.2.2 x o (heapReach_mono_root (fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only; unfold rcFull; omega) x hr) hx, rfl, rfl, rfl, rfl⟩
  have hrSub : HeapReach H_sub (rcSupp cfg.R_env) p :=
    heapReach_of_heapLeOn hFpReal hLeSub (fun _ h => TwoZoneReach.root h) p hrReal
  rw [hH]; exact UnivMpzBoundLeReach.heapReach_mask_iff.mpr hrSub

private theorem top_rcReach_of_reach {R_env R : BitVec 64 → Nat} {H : LkHeapMap} {p : BitVec 64}
    (h : HeapReach H (rcSupp R_env) p) : RcReachMs R_env R H p :=
  heapReach_mono_root (fun q hq => by unfold rcSupp at hq ⊢; unfold rcFull; omega) p h

private theorem top_fvStSort7_empty {lps : List LkName} {v : Nat → Nat} :
    v2FvStSort7 lps v SfFVarStore.empty :=
  ⟨(fun _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩

private theorem top_ctxCompat_of_empty {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {fvSt : SfFVarStore} :
    v2CtxCompatCastB bud env lkenv lps v fvSt .empty :=
  ⟨UnivTcCicUnifiedWpBase.sfCtxCompatCastB_empty, fun _ _ _ _ hlu => by cases hlu⟩

private theorem top_ctxCompat_empty {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} :
    v2CtxCompatCastB bud env lkenv lps v SfFVarStore.empty .empty :=
  top_ctxCompat_of_empty

private def topExtInv (extInv0 : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop) :
    LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop :=
  fun H R A m =>
    ∃ H0, UnivTcWhnfDeepWpBase.LiveFootprint H0 (HeapReach H0 (rcSupp R)) ∧
      LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H ∧ extInv0 H0 R A m

private theorem topExtInv_mono {extInv0 : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {H0 H1 R A m} (hle : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H1)
    (h : topExtInv extInv0 H0 R A m) : topExtInv extInv0 H1 R A m := by
  obtain ⟨H_init, hFp, hle0, hExt0⟩ := h
  exact ⟨H_init, hFp,
    hle0.trans (hle.anti (heapReach_of_heapLeOn hFp hle0 (fun _ hr => TwoZoneReach.root hr))),
    hExt0⟩

private theorem topExtInv_framed
    {extInv0 : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    (hFr : ∀ {H R A m}, extInv0 H R A m → LkExtFramed A (Eq m))
    {H R A m} (h : topExtInv extInv0 H R A m) : LkExtFramed A (Eq m) :=
  let ⟨_, _, _, h0⟩ := h; hFr h0

private theorem top_semInv_enter_extInv {ro cfg rawBase extInv0 bud env lps v pfx0 ng0 fvSt dyn
    H R A F Δ k m}
    (h : v2TcSemInvB ro cfg rawBase extInv0 bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    v2TcSemInvB ro cfg rawBase (topExtInv extInv0) bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m
      := by
  rcases h with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hH, h0, h1, h2, h3, hExt0, h5, h6, h7, h8, h9, h10, h11, h12, hnd, h14, h15, h16,
    h17, h18, hLive, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, hm, hsem⟩
  have hFp : UnivTcWhnfDeepWpBase.LiveFootprint H_real (HeapReach H_real (rcSupp R_ext)) :=
    UnivTcWhnfDeepWpBase.liveFootprint_reach hnd fun q hq =>
      hLive q (by unfold rcSupp at hq ⊢; dsimp only; omega)
  exact ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hH, h0, h1, h2, h3, ⟨H_real, hFp, LkHeapLeOn.refl _ _, hExt0⟩, h5, h6, h7, h8,
    h9, h10, h11, h12, hnd, h14, h15, h16, h17, h18, hLive, h20, h21, h22, h23, h24, h25, h26,
    h27, h28, h29, h30, hm, hsem⟩

private theorem top_semInv_exit_extInv {ro cfg rawBase extInv0 bud env lps v pfx0 ng0 fvSt dyn
    H R A F Δ k m}
    (hMonoWf : ∀ {H0 H1 R0 A0 m0}, LkHeapWf H1 →
      LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 → extInv0 H0 R0 A0 m0 → extInv0 H1 R0 A0 m0)
    (h : v2TcSemInvB ro cfg rawBase (topExtInv extInv0) bud env lps v pfx0 ng0 fvSt dyn
      H R A F Δ k m) :
    v2TcSemInvB ro cfg rawBase extInv0 bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m := by
  rcases h with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hH, h0, h1, h2, h3, ⟨H_init, _, hle, hExt0⟩, h5, h6, h7, h8, h9, h10, h11, hwf,
    hnd, h14, h15, h16, h17, h18, hLive, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30,
    hm, hsem⟩
  exact ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hH, h0, h1, h2, h3, hMonoWf hwf hle hExt0, h5, h6, h7, h8, h9, h10, h11, hwf,
    hnd, h14, h15, h16, h17, h18, hLive, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30,
    hm, hsem⟩

section CutInduction

attribute [local irreducible] v2TcSemInvB v2SemInferRel v2SemWhnfRel v2SemDefEqRel

/-! ## 2. Fuel-0 Base Case & Full Induction on `v2SemCutAt` -/

private theorem top_v2SemCutAt_zero {ro Ψ cfg rawBase extInv bud env lps v pfx0 ng0 Γext}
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
      dsimp only [lkTcFullRecMod, lkTcFullRecExterns]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
    refine v2_cCall_clean (ex := Extern.mk "lk_expr_has_loose_bvars" t1 [i32])
      hClean hHasLB (by decide) (by decide) (v2Sem_to_roDisj hm)
      (v2Sem_hasLooseBvars_ok hm he fun b _ _ => ?_)
    dsimp only
    by_cases hbNe : b ≠ 0#32
    · rw [ite_eq_left hbNe]
      exact v2_mTcFail (extInv := extInv) hClean extMono hm (by decide)
        (liveExprIn_liveObjAtH he) (Or.inl rfl) (Or.inl rfl)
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

end CutInduction

/-! ## 3. Direct Lift of `lkTcFullRecEnv (semAt Γ1b B_ext)` into `extendSemEnv ... semL2 Γ1b` -/

private theorem top_lift_lkTcFullRecEnv_to_Γ2
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {Γ1b : Env} {B_ext rk : Nat}
    (hFloor : minFloor ≤ B_ext)
    (hrk : rk ≤ 6)
    (hB : B_ext + kBudget 0 128 6 0 * stepCost ≤ maxB)
    (fn : Fn) (hfn : fn ∈ lkTcFullRecMod.fns)
    {nm : Sym} {as rs : List Ty} (hNm : fn.name = nm) (hAs : fn.as = as) (hRs : fn.rs = rs)
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs}
    (hrec : lkTcFullRecEnv (semAt Γ1b B_ext) (kBudget 0 128 rk 0)
      nm as rs xs m Q (fun _ _ _ _ => False)) :
    extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b
      nm as rs xs m Q (fun _ _ _ _ => False) := by
  subst hNm; subst hAs; subst hRs
  have hfnL2 : fn ∈ lkSfTcEngineSccMod.fns := lkTcFullRecMod_fns_sub_l2 fn hfn
  have hfnNm : fn.name ∈ lkSfTcEngineSccMod.fns.map Fn.name :=
    List.mem_map.mpr ⟨fn, hfnL2, rfl⟩
  unfold extendSemEnv; rw [ite_eq_left hfnNm]
  have hKLe : kBudget 0 128 rk 0 ≤ kBudget 0 128 6 0 := by
    unfold kBudget; omega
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
  refine api.hsem Γ1b _ _ _ xs m Q _ (api.hbmono Γ1b _ maxB hB' _ _ _ xs m Q _
    (api.step hfnL2 (by omega) hSc hB' ?_))
  rw [hSub]
  refine wp_mono (fun _ _ h => h) (fun _ _ _ _ hf => hf.elim) _ m (lkTcFullRecMod_step_wp
    (semAt Γ1b (B_ext + (kBudget 0 128 rk 0 - 1) * stepCost))
    (lkTcFullStepPrev (semAt Γ1b B_ext) (kBudget 0 128 rk 0 - 1)) ?_ fn hfn xs m Q _ (hKeq ▸ hrec))
  intro g as bs ys m0 P0 E0 hprev; rcases hprev with ⟨hsig, hbelow⟩ | ⟨hsig, he⟩
  · obtain ⟨f', hf', hE⟩ := List.mem_map.mp hsig
    have h1 : f'.name = g := congrArg Prod.fst hE
    have h2 : f'.as = as := congrArg (fun t => t.2.1) hE
    have h3 : f'.rs = bs := congrArg (fun t => t.2.2) hE; subst h1 h2 h3
    obtain ⟨i, hiLt, hiRec⟩ := (lkTcFullRecBelow_iff (semAt Γ1b B_ext) _ _ _ _ _ _ _ _).mp hbelow
    have hiMul := Nat.mul_le_mul_right stepCost (Nat.lt_succ_iff.mp hiLt)
    have hj1 := Nat.mul_le_mul_right stepCost (Nat.sub_le (kBudget 0 128 rk 0) 1)
    exact api.hbmono Γ1b (B_ext + i * stepCost) _ (by omega) _ _ _ ys m0 P0 E0
      (lkTcFullRecEnv_le_semAt api hFloor (fun _ _ _ _ _ _ h => h) i (by omega) f' hf'
        _ _ _ _ hiRec)
  · exact api.hbmono Γ1b B_ext _ (Nat.le_add_right _ _) _ _ _ ys m0 P0 E0 he

private theorem top_accEx_mem :
    Extern.mk "lk_tc_accel_dispatch" [i64, i64] [i64] ∈ lkTcFullRecMod.externs := by
  dsimp only [lkTcFullRecMod, lkTcFullRecExterns]
  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)

/-! ## 4. Main Unconditional Discharge Theorem (`v2Tc4Part2_entrySoundLe_discharged`) -/

section MainDischarge

attribute [local irreducible] lkTcFullRecEnv kBudget

private theorem top_mkAll
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {semL2P : Env → Env} {stepCostP minFloorP maxBP : Nat} {semAtP : Env → Nat → Env}
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) {Ψ_inner Ψ Ψ1b : CodeSpecEnv}
    (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΨM_tc : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (h2stepP : minFloorP + 2 * stepCostP ≤ maxBP)
    (hBextMax : minFloor + 6 * stepCost ≤ maxB)
    (hPresPlain : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro g a b xs m P E →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoPlain : ∀ g a b xs m P Q E,
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro g a b xs m Q E)
    (hPresΨ : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_inner p a b xs m P E →
      Ψ_inner p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hPresSemAt : ∀ {k'}, k' ≤ maxB → ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k'
        g a b xs m P E →
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k'
        g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoSemAt : ∀ {k'}, k' ≤ maxB → ∀ g a b xs m P Q E,
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k'
        g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k'
        g a b xs m Q E)
    (hCb : ∀ pCb0 xs m0 Q0 X0,
      ro.codeAddr "lk_sf_v2_accel_cb" = some pCb0 → pCb0 ≠ 0#64 ∧
      ((m0.inter ro.mem = ∅ →
        sfV2AccelCbEnv ro Ψ_inner (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
          "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0) →
       Ψ pCb0 [i64, i64, i64, i64] [i64] xs m0 Q0 X0))
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc : BitVec 64}
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv} {v : Nat → Nat}
    {R_keep : Bag} {F_out0 : Mem 64 → Prop}
    (hrtNe : rt ≠ 0#64) (htc8 : tc + 8#64 ≠ 0#64)
    (hcl : env.Closed) (hTrEnv : v2TrEnvCastB budSub bud env lkenv)
    (hmE : TcCastMeta (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hSt : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hBudDe : SfBudAll3DefEqOk bud env)
    (hBud3Const : ∀ c ws, bud.okConst c ws → tcOkVal3 ws)
    (hBud3Def : ∀ df ws, bud.okDefEq df ws → tcOkVal3 ws)
    (hUses : EnvUsesOnlyDeclared env) (hNoSh : v2TcEnvNoKernelHookShadow lkenv env)
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv) (hQi0 : lkenv.quotInit = false)
    (hv3 : ∀ i, v i ≤ 3)
    {lps : List LkName} {H1 : LkHeapMap}
    {henvNe : envRaw ≠ 0#64} {tcCap : Nat} {le0 err0 : BitVec 32}
    {ed : LkDecodeEnvData} {hBag0 : Bag} {mEnv0 mSlack0 : Mem 64}
    {rawBase : AllocMap} {pfxNm0 : LkName} {ngIdx0 : Nat}
    (hvPos : ∀ i < lps.length, 1 ≤ v i) :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    let B_ext := minFloor + 6 * stepCost
    let Γext := semAt Γ1b B_ext
    let cfg := v2Tc4MkCfg rt envRaw ed.ver stRaw tc blk lkenv R_keep H1 mEnv0
      htc8 hrtNe henvNe hLkNi
    let extInv := topExtInv (v2TcSemExtInv ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE
      pAI tc tcCap le0 err0 bud env lkenv lps v ed hBag0 H1 mSlack0 F_out0)
    (∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE m0} {Q0 : Post [i64]},
      cfg.hooks ≠ 0#64 →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 fvSt0 dyn0
        H0 R0 A0 F0 Δ0 k0 m0 →
      LiveExprIn H0 x xE → tcNoLitProjMData xE = true →
      (∀ m' dyn',
        dyn'.head = dyn0.head → dyn'.numIdx = dyn0.numIdx → dyn'.er = dyn0.er →
        dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
        dyn'.fl = dyn0.fl → dyn'.pad = dyn0.pad →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 fvSt0 dyn'
          H0 R0 A0 F0 Δ0 k0 m' → Q0 (0#64, ()) m') →
      Γext "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0 (fun _ _ _ _ => False)) ∧
    (∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE m0} {Q0 : Post [i64]},
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 fvSt0 dyn0
        H0 R0 A0 F0 Δ0 k0 m0 →
      LiveExprIn H0 x xE → RcReachMs cfg.R_env R0 H0 x →
      lkExprLC xE → tcNoLitProjMData xE = true →
      (∀ r H' m' dyn', MsStep cfg.R_env R0 H0 H' →
        dyn'.head = dyn0.head ∧ dyn'.numIdx = dyn0.numIdx ∧ dyn'.er = dyn0.er ∧
        dyn'.lpP = dyn0.lpP ∧ dyn'.recD = dyn0.recD ∧ dyn'.maxRecD = dyn0.maxRecD ∧
        dyn'.fl = dyn0.fl ∧ dyn'.pad = dyn0.pad →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 fvSt0 dyn'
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
    v2SemCutAt ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 Γext 128 := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let B_ext := minFloor + 6 * stepCost
  let Γext := semAt Γ1b B_ext
  have hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {e0} he0 hneU hneQ {xs m0 Q0} hD h =>
      v2Sem_lift_clean_roDisj api ro hΨM_tc hΨLe (k := B_ext)
        (by dsimp only [B_ext]; omega) hBextMax
        (hPresSemAt hBextMax) (hMonoSemAt hBextMax) he0 hneU hneQ hD h
  have hDefnCast := top_hDefnCast_of_env hTrEnv hLkNi hBud3Def
  let cfg := v2Tc4MkCfg rt envRaw ed.ver stRaw tc blk lkenv R_keep H1 mEnv0
    htc8 hrtNe henvNe hLkNi
  let extInv0 := v2TcSemExtInv ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc
    tcCap le0 err0 bud env lkenv lps v ed hBag0 H1 mSlack0 F_out0
  let extInv := topExtInv extInv0
  have hExtMono : ∀ {H0 H2 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H2 →
      extInv H0 R0 A0 m0 → extInv H2 R0 A0 m0 :=
    fun hle h => topExtInv_mono hle h
  have hExtFr : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0) :=
    fun h => topExtInv_framed (fun h0 => v2TcSemExtInv_framed h0) h
  have hAccEx : Extern.mk "lk_tc_accel_dispatch" [i64, i64] [i64] ∈ lkTcFullRecMod.externs :=
    top_accEx_mem
  have hAccelAt : ∀ {k'}, minFloor + 3 * stepCost ≤ k' → k' ≤ maxB →
      ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE m0} {Q0 : Post [i64]},
        cfg.hooks ≠ 0#64 →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 fvSt0 dyn0
          H0 R0 A0 F0 Δ0 k0 m0 →
        LiveExprIn H0 x xE → tcNoLitProjMData xE = true →
        (∀ m' dyn',
          dyn'.head = dyn0.head → dyn'.numIdx = dyn0.numIdx → dyn'.er = dyn0.er →
          dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
          dyn'.fl = dyn0.fl → dyn'.pad = dyn0.pad →
          v2TcSemInvB ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 fvSt0 dyn'
            H0 R0 A0 F0 Δ0 k0 m' → Q0 (0#64, ()) m') →
        semAt Γ1b k' "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0
          (fun _ _ _ _ => False) := by
    intro k' hk3 hkb fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE m0 Q0 hHkNe hm0 hx hNo hQ0
    have hDisj0 := v2Sem_to_roDisj hm0
    have hm0Raw := top_semInv_exit_extInv (extInv0 := extInv0)
      (fun hwf hle h => v2TcSemExtInv_mono hwf hle h) hm0
    have hDisp := v2SemB_accelDispatch_live_miss_ok apiP ro Ψ_inner Ψ hΨM hCkM hDqM h2stepP
      hPresPlain hMonoPlain hPresΨ htc8 hrtNe henvNe hHkNe hLkNi hCb hm0Raw hx hNo
      (Q := fun r m2 => m2.inter ro.mem = ∅ → Q0 r m2)
      fun m2 hm2 hD2 => by
        obtain ⟨dyn', h1, h2, h3, h4, h5, h6, h7, h8, hm2'⟩ := hm2 hD2
        exact hQ0 m2 dyn' h1 h2 h3 h4 h5 h6 h7 h8 (top_semInv_enter_extInv hm2')
    exact v2Sem_lift_clean_roDisj api ro hΨM_tc hΨLe hk3 hkb
      (hPresSemAt hkb) (hMonoSemAt hkb) hAccEx (by decide) (by decide) hDisj0 hDisp
  have hAccelB : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE m0} {Q0 : Post [i64]},
      cfg.hooks ≠ 0#64 →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 fvSt0 dyn0
        H0 R0 A0 F0 Δ0 k0 m0 →
      LiveExprIn H0 x xE → tcNoLitProjMData xE = true →
      (∀ m' dyn',
        dyn'.head = dyn0.head → dyn'.numIdx = dyn0.numIdx → dyn'.er = dyn0.er →
        dyn'.lpP = dyn0.lpP → dyn'.recD = dyn0.recD → dyn'.maxRecD = dyn0.maxRecD →
        dyn'.fl = dyn0.fl → dyn'.pad = dyn0.pad →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 fvSt0 dyn'
          H0 R0 A0 F0 Δ0 k0 m' → Q0 (0#64, ()) m') →
      Γext "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.tc, x, ()) m0 Q0 (fun _ _ _ _ => False) :=
    fun hHkNe hm0 hx hNo hQ0 =>
      hAccelAt (by omega) hBextMax hHkNe hm0 hx hNo hQ0
  have hUnfoldB : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE m0} {Q0 : Post [i64]},
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 fvSt0 dyn0
        H0 R0 A0 F0 Δ0 k0 m0 →
      LiveExprIn H0 x xE → RcReachMs cfg.R_env R0 H0 x →
      lkExprLC xE → tcNoLitProjMData xE = true →
      (∀ r H' m' dyn', MsStep cfg.R_env R0 H0 H' →
        dyn'.head = dyn0.head ∧ dyn'.numIdx = dyn0.numIdx ∧ dyn'.er = dyn0.er ∧
        dyn'.lpP = dyn0.lpP ∧ dyn'.recD = dyn0.recD ∧ dyn'.maxRecD = dyn0.maxRecD ∧
        dyn'.fl = dyn0.fl ∧ dyn'.pad = dyn0.pad →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 fvSt0 dyn'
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
      v2Sem_unfoldDef_semAt_ok api ro hΨM_tc hΨLe (k := B_ext)
        (Nat.le_refl _) hBextMax hPresSemAt hMonoSemAt hm0 hExtMono hExtFr
        hmE hSt hConst hBudDe hUses hNoSh hLkNi hvPos hv3 hDefnCast
        (fun hHkNe {Q1} hQ1 =>
          hAccelAt (by omega) (by omega) hHkNe hm0 hx hNo hQ1)
        hx hRx hlc hNo fun r H' m' dyn' hst hdy hm' hr =>
          hQ0 r H' m' dyn' hst hdy hm' fun hr0 =>
            let ⟨rE, hrL, _, hFv, hNotS, hS7, hS6, hSem⟩ := hr hr0
            ⟨rE, hrL, hFv, hNotS, hS7, hS6, hSem⟩
  have hQiB : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0} {Q0 : Post [i32]},
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 fvSt0 dyn0
        H0 R0 A0 F0 Δ0 k0 m0 →
      (∃ R4, (cell64 (cfg.st + 16#64) cfg.envP ⋆ R4) m0) → Q0 (0#32, ()) m0 →
      Γext "lk_env_is_quot_init" [i64] [i32] (cfg.envP, ()) m0 Q0 (fun _ _ _ _ => False) :=
    fun hm0 henvP hQ0 => v2Sem_isQuotInit_false_ok api ro hQi0 hm0 henvP hQ0
  have hInstB : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 x xE ps psL vs vsL m0} {Q0 : Post [i64]},
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 fvSt0 dyn0
        H0 R0 A0 F0 Δ0 k0 m0 →
      LiveExprIn H0 x xE →
      LiveLpsIn H0 ps psL → UnivTcWhnfDeepWpBase.LiveLvlsIn H0 vs vsL →
      (∀ l ∈ vsL, l.DepthBounded) →
      (∀ r H' m', MsStep cfg.R_env R0 H0 H' →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 fvSt0 dyn0
          H' (if r = 0#64 then R0 else rcAdd1 R0 r) A0 F0 Δ0 k0 m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧ v2ExprInstRel psL vsL xE rE) → Q0 (r, ()) m') →
      Γext "lk_expr_instantiate_lparams" [i64, i64, i64, i64, i64] [i64]
        (cfg.rt, cfg.pool, x, ps, vs, ()) m0 Q0 (fun _ _ _ _ => False) :=
    fun hm0 hx hps hvs hvDb hQ0 =>
      v2Sem_instLParams_semAt_ok api ro (hPresSemAt hBextMax) (hMonoSemAt hBextMax)
        hm0 hExtMono hExtFr hx hps hvs hvDb hQ0
  have hMkPiB : ∀ {fvSt1 dyn1 H1' R1 A_b F_b A1 F1 Δ1 k1 d1 s1 c1 cB1 ps1} {fids1 : List LkName}
      {bp1 bE1 remD m1} {Q1 : Post [i64]},
      UnivTcTotalTermBase.ObjVecTok A_b F_b d1 s1 c1 cB1 ps1 A1 F1 →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 fvSt1 dyn1
        H1' R1 A1 F1 Δ1 k1 m1 →
      LiveExprIn H1' bp1 bE1 → ∀ (hPlen : ps1.length = fids1.length),
      (∀ (i : Nat) (hi : i < ps1.length),
        LiveExprIn H1' ps1[i] (.fvar (fids1[i]'(hPlen ▸ hi))) ∧ RcReachMs cfg.R_env R1 H1' ps1[i]) →
      (∀ (i : Nat) (hi : i < fids1.length), ∃ vd, (some fids1[i], vd) ∈ Δ1.entries) →
      (∀ r H' m', MsStep cfg.R_env R1 H1' H' →
        ((r = 0#64 ∧
            v2TcSemInvB ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 fvSt1 dyn1
              H' R1 A1 F1 Δ1 k1 m') ∨
         (r ≠ 0#64 ∧ ∃ (ds : List UnivAlgLctxWpBind.LkBindingDecl) (hds : ds.length = fids1.length),
           (∀ (i : Nat) (hi : i < fids1.length),
             match fvSt1 fids1[i], ds[i]'(hds.symm ▸ hi) with
             | some (.cdecl tyE), .cdecl _ ty' _ => ty' = tyE
             | some (.ldecl tyE valE), .ldecl _ ty' val' => ty' = tyE ∧ val' = valE
             | _, _ => False) ∧
           LiveExprIn H' r (UnivAlgLctxWpBind.lkLctxMkBindingFold false (decide (remD ≠ 0#32))
             (fids1.map LkExpr.fvar) ds (bE1.abstractPure 0 (fids1.map LkExpr.fvar))) ∧
           v2TcSemInvB ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 fvSt1 dyn1
             H' (rcAdd1 R1 r) A1 F1 Δ1 k1 m')) → Q1 (r, ()) m') →
      Γext "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] [i64]
        (cfg.rt, cfg.tc + 8#64, s1, d1, bp1, remD, ()) m1 Q1 (fun _ _ _ _ => False) :=
    fun {fvSt1 dyn1 H1' R1 A_b F_b A1 F1 Δ1 k1 d1 s1 c1 cB1 ps1 fids1 bp1 bE1 remD m1 Q1}
        htok hm1 hbp hPlen hrel hmemΔ hQ1 => by
      refine hMonoSemAt hBextMax _ _ _ _ _ _ _ _
        (hPresSemAt hBextMax _ _ _ _ _ (fun r m' => m'.inter ro.mem = ∅ → Q1 r m') _
          (v2Sem_to_roDisj hm1)
          (v2Sem_lctxMkPi_semAt_ok api ro htok hm1 hExtMono hExtFr hbp hPlen hrel hmemΔ
            fun r H' m' hst hOr hD' => hQ1 r H' m' hst
              (hOr.imp (fun ⟨hr0, hm'⟩ => ⟨hr0, hm' hD'⟩)
                (fun ⟨hrNe, ds, hds, hmt, hrL, hm'⟩ => ⟨hrNe, ds, hds, hmt, hrL, hm' hD'⟩))))
        (fun r m' ⟨hD', hq⟩ => hq hD')
  have hConstInv := top_hConstInv_of_env hTrEnv hmE hSt hConst hLkNi hBud3Const hvPos
  have hCut128 : v2SemCutAt ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 Γext 128 :=
    Nat.rec (motive := v2SemCutAt ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 Γext)
      (top_v2SemCutAt_zero (extInv := extInv) hClean hExtMono)
      (fun _ ih =>
        ⟨v2Cut_inferTypeCore (extInv := extInv) hSt hmE hConst hUses hvPos hv3 hcl hLkNi hNoSh
           rfl hConstInv hClean hAccelB hUnfoldB hInstB hMkPiB hExtMono hExtFr ih,
         v2Cut_whnfCoreCached (extInv := extInv) (Hsem := boundedHierarchy8) hSt hmE hvPos hcl
           hLkNi hNoSh rfl hClean hQiB hExtMono hExtFr ih,
         v2Cut_isDefEqCore (extInv := extInv) hSt hmE hConst hvPos hcl hUses hLkNi hNoSh rfl
           hClean hAccelB hUnfoldB hExtMono hExtFr ih⟩) 128
  exact ⟨hAccelB, hUnfoldB, hCut128⟩

public section

/-- **UNCONDITIONAL DISCHARGE OF `v2Tc4CastBEntrySoundLe` (`0` TC / Semantic Assumptions!):**
directly discharges all `4` compiled TypeChecker entry points (`lk_tc_check`, `lk_tc_ensure_sort`,
`lk_tc_is_prop`, `lk_tc_is_def_eq`) on `Γ2 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name)
semL2 Γ1b` with real live Kissat Mode-V (`v2SemB_accelDispatch_semAt_ok`) under
`minFloor + (6 + kBudget 0 128 6 0) * stepCost ≤ maxB`! -/
theorem v2Tc4Part2_entrySoundLe_discharged
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {semL2P : Env → Env} {stepCostP minFloorP maxBP : Nat} {semAtP : Env → Nat → Env}
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) {Ψ_inner Ψ Ψ1b : CodeSpecEnv}
    (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΨM_tc : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (h2stepP : minFloorP + 2 * stepCostP ≤ maxBP)
    (hBudFit : minFloor + (6 + kBudget 0 128 6 0) * stepCost ≤ maxB)
    (hPresPlain : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro g a b xs m P E →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoPlain : ∀ g a b xs m P Q E,
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro g a b xs m Q E)
    (hPresΨ : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_inner p a b xs m P E →
      Ψ_inner p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hPresSemAt : ∀ {k'}, k' ≤ maxB → ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k'
        g a b xs m P E →
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k'
        g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoSemAt : ∀ {k'}, k' ≤ maxB → ∀ g a b xs m P Q E,
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k'
        g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k'
        g a b xs m Q E)
    (hCb : ∀ pCb0 xs m0 Q0 X0,
      ro.codeAddr "lk_sf_v2_accel_cb" = some pCb0 → pCb0 ≠ 0#64 ∧
      ((m0.inter ro.mem = ∅ →
        sfV2AccelCbEnv ro Ψ_inner (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
          "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0) →
       Ψ pCb0 [i64, i64, i64, i64] [i64] xs m0 Q0 X0)) :
    v2Tc4CastBEntrySoundLe ro
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let B_ext := minFloor + 6 * stepCost
  let Γext := semAt Γ1b B_ext
  have hBextLe : B_ext + kBudget 0 128 6 0 * stepCost ≤ maxB := by
    dsimp only [B_ext]; rw [Nat.add_mul] at hBudFit; omega
  have hBextMax : B_ext ≤ maxB := by omega
  have hFloorB : minFloor ≤ B_ext := Nat.le_add_right _ _
  have hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {e0} he0 hneU hneQ {xs m0 Q0} hD h =>
      v2Sem_lift_clean_roDisj api ro hΨM_tc hΨLe (k := B_ext)
        (by dsimp only [B_ext]; omega) hBextMax
        (hPresSemAt hBextMax) (hMonoSemAt hBextMax) he0 hneU hneQ hD h
  unfold v2Tc4CastBEntrySoundLe
  intro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc
    budSub bud lkenv env v R_keep F_out0
  dsimp only
  intro hrtNe _ _ _ _ htc8 _ hWfEnv hTrEnv hmE hConst hSt _ _ hBudDe
    hBud3Const hBud3Def _ hUses hNoSh hLkNi hQi0 hv3
  have hcl : env.Closed := hWfEnv.closed
  -- Helper packaging all externs + `v2SemCutAt ... 128` for a given `lps` & `v2TcSemInvB_enter`
  let mkAll := fun {lps : List LkName} {H1 : LkHeapMap}
      {henvNe : envRaw ≠ 0#64} {tcCap : Nat} {le0 err0 : BitVec 32}
      {ed : LkDecodeEnvData} {hBag0 : Bag} {mEnv0 mSlack0 : Mem 64}
      {rawBase : AllocMap} {pfxNm0 : LkName} {ngIdx0 : Nat}
      (hvPos : ∀ i < lps.length, 1 ≤ v i) =>
    top_mkAll api apiP ro hΨM hΨM_tc hΨLe hCkM hDqM h2stepP hBextMax hPresPlain hMonoPlain
      hPresΨ hPresSemAt hMonoSemAt hCb (blk := blk) (stRaw := stRaw) (ctxRaw := ctxRaw)
      (opsRaw := opsRaw) (pChk := pChk) (pES := pES) (pIP := pIP) (pDE := pDE) (pAI := pAI)
      (R_keep := R_keep) (F_out0 := F_out0) hrtNe htc8 hcl hTrEnv hmE hConst hSt hBudDe hBud3Const
      hBud3Def hUses hNoSh hLkNi hQi0 hv3 (lps := lps) (H1 := H1) (henvNe := henvNe)
      (tcCap := tcCap) (le0 := le0) (err0 := err0) (ed := ed) (hBag0 := hBag0) (mEnv0 := mEnv0)
      (mSlack0 := mSlack0) (rawBase := rawBase) (pfxNm0 := pfxNm0) (ngIdx0 := ngIdx0) hvPos
  refine ⟨?_, ?_, ?_, ?_⟩
  -- =========================================================================
  -- Entry 1: `lk_tc_check`
  -- =========================================================================
  · intro H1 lps ePtr lpPtr eE m1 hvPos hInv hFp hRe he hRlp hlp _ hB8 hlc hLvlB
    obtain ⟨henvNe, tcCap, le0, err0, ed, hBag0, mEnv0, mSlack0, rawBase, pfxNm0, ngIdx0,
      dyn0, H_sub, hstNe, h120, hfitTc, hRawTc, hRawRest, hBagSub, hEnvAl, hRef, hQi, hTl, hSnd,
      hCmp, hExprSub, hLpsSub, hNum0, hEr0, hLp0, hRd0, hMrd0, hdES, hmEF, hSem1⟩ :=
      v2TcSemInvB_enter hrtNe htc8 hLkNi hInv
    obtain ⟨_, _, hCut⟩ := mkAll (H1 := H1) (henvNe := henvNe) (tcCap := tcCap) (le0 := le0)
      (err0 := err0) (ed := ed) (hBag0 := hBag0) (mEnv0 := mEnv0) (mSlack0 := mSlack0)
      (rawBase := rawBase) (pfxNm0 := pfxNm0) (ngIdx0 := ngIdx0) hvPos
    have hFn : lk_tc_check ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
    have hNf : lkExprNoFVar eE = true := top_tcBound8Expr_noFVar hB8
    have hNo : tcNoLitProjMData eE = true := tc_bound8Expr_noLitProjMData hB8
    have hS6 : v2Sort6Bound lps v eE := v2Sort6Bound_of_tcBound8 hv3 hB8
    have hSem1' := top_semInv_enter_extInv hSem1
    refine top_lift_lkTcFullRecEnv_to_Γ2 api hFloorB (rk := 2) (by omega) hBextLe
      lk_tc_check hFn rfl rfl rfl ?_
    refine v2Rank_lkCheck (extInv := topExtInv (v2TcSemExtInv ro rt blk envRaw stRaw ctxRaw
        opsRaw pChk pES pIP pDE pAI tc tcCap le0 err0 bud env lkenv lps v ed hBag0 H1 mSlack0
        F_out0)) hClean (fun hle h => topExtInv_mono hle h) hCut (Nat.le_refl 128)
      hSem1' top_fvStSort7_empty top_ctxCompat_empty hS6
      (hExprSub ePtr eE he hRe) (top_rcReach_of_reach (top_reach_to_sem hSem1 (fun _ h =>
        h) hFp hRe))
      (hLpsSub lpPtr lps hlp hRlp) (top_reach_to_sem hSem1 (fun _ h => h) hFp hRlp) hlc hNo hLvlB
      (fun id hid => False.elim (v2LkExprHasFVar_noFVar_false hNf hid))
      fun r fvSt' dyn' H' m2 hst _ hSem2 hOk => ?_
    have hExit := v2TcSemInvB_exit (r_out := r) hrtNe henvNe hstNe htc8 hLkNi h120 hfitTc
      hRawTc hRawRest hBagSub hEnvAl hRef hQi hTl hSnd hCmp hdES hmEF (Nat.le_refl 128)
      (hst.2.2.2.2.1.trans hNum0) (hst.2.2.2.2.2.1.trans hLp0)
      (hst.2.2.2.2.2.2.1.trans hRd0) (hst.2.2.2.2.2.2.2.trans hMrd0)
      (top_semInv_exit_extInv (extInv0 := v2TcSemExtInv ro rt blk envRaw stRaw ctxRaw opsRaw
        pChk pES pIP pDE pAI tc tcCap le0 err0 bud env lkenv lps v ed hBag0 H1 mSlack0 F_out0)
        (fun hwf hle h => v2TcSemExtInv_mono hwf hle h) hSem2)
    obtain ⟨H_real', hleKeep, _, hExprReal, _, hInvOut⟩ := hExit
    refine ⟨H_real', hleKeep, hInvOut, fun hr0 => ?_⟩
    obtain ⟨tyE, htyL, hRel⟩ := hOk hr0
    obtain ⟨hS7Ty, hTrEEx, _, hOpen⟩ := hRel.2.2.2.2.2.1 rfl
    obtain ⟨e', hTrE, hCbE⟩ := hTrEEx hNf
    obtain ⟨_, r', u, hTrR, hCbR, huWf, huLe, hET, hTS⟩ :=
      hOpen .empty e' .nil (fun h => by rw [hNf] at h; cases h) hTrE
    exact ⟨tyE, e', r', u, hExprReal r tyE htyL, hRel.1, v2Tc4_noFVar_of_trExprS_empty hTrR,
      hRel.2.1, tc_noLitProjMData_noMData hRel.1, hS7Ty, hTrE, hTrR, hCbE, hCbR, huWf, huLe,
      hET, hTS⟩
  -- =========================================================================
  -- Entry 2: `lk_tc_ensure_sort`
  -- =========================================================================
  · intro H1 lps sortEPtr tyPtr sE x' sortE' w m1 hvPos hInv hFp hRs hTyPtr hs hNo hlc hS7 _
      hTrS hCbS hwLe hXTy hSortTy
    obtain ⟨henvNe, tcCap, le0, err0, ed, hBag0, mEnv0, mSlack0, rawBase, pfxNm0, ngIdx0,
      dyn0, H_sub, hstNe, h120, hfitTc, hRawTc, hRawRest, hBagSub, hEnvAl, hRef, hQi, hTl, hSnd,
      hCmp, hExprSub, _, hNum0, hEr0, hLp0, hRd0, hMrd0, hdES, hmEF, hSem1⟩ :=
      v2TcSemInvB_enter hrtNe htc8 hLkNi hInv
    obtain ⟨hAccelB, hUnfoldB, hCut⟩ := mkAll (H1 := H1) (henvNe := henvNe) (tcCap := tcCap)
      (le0 := le0) (err0 := err0) (ed := ed) (hBag0 := hBag0) (mEnv0 := mEnv0)
      (mSlack0 := mSlack0) (rawBase := rawBase) (pfxNm0 := pfxNm0) (ngIdx0 := ngIdx0) hvPos
    have hFn : lk_tc_ensure_sort ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
    have hTyLive : LkLiveObjAtH (lkHeapMaskTwoZone H_sub) tyPtr := by
      rcases hTyPtr with rfl | ⟨⟨tyE, htyE⟩, hRty⟩
      · exact Or.inl rfl
      · exact liveExprIn_liveObjAtH (hExprSub tyPtr tyE htyE hRty)
    have hTyReach : tyPtr = 0#64 ∨
        RcReachMs R_keep bagEmpty (lkHeapMaskTwoZone H_sub) tyPtr :=
      hTyPtr.imp id fun ⟨_, hRty⟩ => top_rcReach_of_reach (top_reach_to_sem hSem1 (fun _ h =>
        h) hFp hRty)
    have hSem1' := top_semInv_enter_extInv hSem1
    refine top_lift_lkTcFullRecEnv_to_Γ2 api hFloorB (rk := 5) (by omega) hBextLe
      lk_tc_ensure_sort hFn rfl rfl rfl ?_
    refine v2Rank_lkEnsureSort (extInv := topExtInv (v2TcSemExtInv ro rt blk envRaw stRaw ctxRaw
        opsRaw pChk pES pIP pDE pAI tc tcCap le0 err0 bud env lkenv lps v ed hBag0 H1 mSlack0
        F_out0)) hSt hvPos hcl hLkNi hNoSh hClean hAccelB hUnfoldB
      (fun hle h => topExtInv_mono hle h)
      (fun h => topExtInv_framed (fun h0 => v2TcSemExtInv_framed h0) h)
      hCut (Nat.le_refl 128) hSem1' top_fvStSort7_empty top_ctxCompat_empty
      (v2Sort7OrBareSort_of_sort7 hS7) (hExprSub sortEPtr sE hs hRs)
      (top_rcReach_of_reach (top_reach_to_sem hSem1 (fun _ h =>
        h) hFp hRs)) hTyLive hTyReach hlc hNo
      (fun _ => ⟨sortE', .sort w, hTrS, hCbS, hSortTy⟩)
      fun r fvSt' dyn' H' m2 hst _ hSem2 hOk => ?_
    have hExit := v2TcSemInvB_exit (r_out := r) hrtNe henvNe hstNe htc8 hLkNi h120 hfitTc
      hRawTc hRawRest hBagSub hEnvAl hRef hQi hTl hSnd hCmp hdES hmEF (Nat.le_refl 128)
      (hst.2.2.2.2.1.trans hNum0) (hst.2.2.2.2.2.1.trans hLp0)
      (hst.2.2.2.2.2.2.1.trans hRd0) (hst.2.2.2.2.2.2.2.trans hMrd0)
      (top_semInv_exit_extInv (extInv0 := v2TcSemExtInv ro rt blk envRaw stRaw ctxRaw opsRaw
        pChk pES pIP pDE pAI tc tcCap le0 err0 bud env lkenv lps v ed hBag0 H1 mSlack0 F_out0)
        (fun hwf hle h => v2TcSemExtInv_mono hwf hle h) hSem2)
    obtain ⟨H_real', hleKeep, _, hExprReal, _, hInvOut⟩ := hExit
    refine ⟨H_real', hleKeep, hInvOut, fun hr0 => ?_⟩
    obtain ⟨uE, hrL, hRel⟩ := hOk hr0
    obtain ⟨r', hTrR, _, hDef⟩ :=
      hRel.2.2.2.2.2.2 .empty sortE' (.sort w) .nil (fun _ => top_ctxCompat_of_empty) hTrS hCbS
        hSortTy
    obtain ⟨u', hu', rfl⟩ : ∃ u', lkLevelToVLevel lps uE = some u' ∧ r' = .sort u' := by
      cases hTrR with | sort h => exact ⟨_, h, rfl⟩
    have huWf : u'.WF lps.length := lkLevelToVLevel_wf hu'
    have huLe : u'.eval v ≤ 8 := by
      have h1 := hmE.sort_inv (IsDefEqCastB.refl_r hDef); omega
    exact ⟨uE, u', huWf, hExprReal r (.sort uE) hrL, hu', huLe, .defeq hwLe hDef hXTy⟩
  -- =========================================================================
  -- Entry 3: `lk_tc_is_prop`
  -- =========================================================================
  · intro H1 lps tyPtr tyE ty' u m1 hvPos hInv hFp hRt ht hB8 _ hlc _ hTrTy hCbTy hTySort
    obtain ⟨henvNe, tcCap, le0, err0, ed, hBag0, mEnv0, mSlack0, rawBase, pfxNm0, ngIdx0,
      dyn0, H_sub, hstNe, h120, hfitTc, hRawTc, hRawRest, hBagSub, hEnvAl, hRef, hQi, hTl, hSnd,
      hCmp, hExprSub, _, hNum0, hEr0, hLp0, hRd0, hMrd0, hdES, hmEF, hSem1⟩ :=
      v2TcSemInvB_enter hrtNe htc8 hLkNi hInv
    obtain ⟨hAccelB, hUnfoldB, hCut⟩ := mkAll (H1 := H1) (henvNe := henvNe) (tcCap := tcCap)
      (le0 := le0) (err0 := err0) (ed := ed) (hBag0 := hBag0) (mEnv0 := mEnv0)
      (mSlack0 := mSlack0) (rawBase := rawBase) (pfxNm0 := pfxNm0) (ngIdx0 := ngIdx0) hvPos
    have hFn : lk_tc_is_prop ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
    have hNo : tcNoLitProjMData tyE = true := tc_bound8Expr_noLitProjMData hB8
    have hS7 : v2Sort7OrBareSort lps v tyE :=
      v2Sort7OrBareSort_of_sort6 (v2Sort6Bound_of_tcBound8 hv3 hB8)
    have hSem1' := top_semInv_enter_extInv hSem1
    refine top_lift_lkTcFullRecEnv_to_Γ2 api hFloorB (rk := 6) (by omega) hBextLe
      lk_tc_is_prop hFn rfl rfl rfl ?_
    refine v2Rank_lkIsProp (extInv := topExtInv (v2TcSemExtInv ro rt blk envRaw stRaw ctxRaw
        opsRaw pChk pES pIP pDE pAI tc tcCap le0 err0 bud env lkenv lps v ed hBag0 H1 mSlack0
        F_out0)) hSt hmE hConst hvPos hcl hLkNi hNoSh hClean hAccelB hUnfoldB
      (fun hle h => topExtInv_mono hle h)
      (fun h => topExtInv_framed (fun h0 => v2TcSemExtInv_framed h0) h)
      hCut (Nat.le_refl 128) hSem1' top_fvStSort7_empty top_ctxCompat_empty hS7
      (hExprSub tyPtr tyE ht hRt) (top_rcReach_of_reach (top_reach_to_sem hSem1 (fun _ h =>
        h) hFp hRt))
      hlc hNo (Or.inl ⟨ty', u, hTrTy, hCbTy, hTySort⟩)
      fun res fvSt' dyn' H' m2 hst _ hSem2 hOk => ?_
    have hSem2Raw := top_semInv_exit_extInv (extInv0 := v2TcSemExtInv ro rt blk envRaw stRaw ctxRaw
        opsRaw pChk pES pIP pDE pAI tc tcCap le0 err0 bud env lkenv lps v ed hBag0 H1 mSlack0
        F_out0) (fun hwf hle h => v2TcSemExtInv_mono hwf hle h) hSem2
    have hExit := v2TcSemInvB_exit (r_out := 0#64) hrtNe henvNe hstNe htc8 hLkNi h120 hfitTc
      hRawTc hRawRest hBagSub hEnvAl hRef hQi hTl hSnd hCmp hdES hmEF (Nat.le_refl 128)
      (hst.2.2.2.2.1.trans hNum0) (hst.2.2.2.2.2.1.trans hLp0)
      (hst.2.2.2.2.2.2.1.trans hRd0) (hst.2.2.2.2.2.2.2.trans hMrd0)
      (by simpa only [↓reduceIte] using hSem2Raw)
    obtain ⟨H_real', hleKeep, _, _, _, hInvOut⟩ := hExit
    refine ⟨H_real', hleKeep, hInvOut, fun hres1 => ?_⟩
    obtain ⟨e0', hTr0, h0P⟩ := hOk hres1
    have hDef := hmE.metaCast.tr_defeq_noProj (p := 0#64) trivial
      (tc_noLitProjMData_noProj hNo) hTr0 hTrTy h0P
    exact IsDefEqCastB.refl_r hDef
  -- =========================================================================
  -- Entry 4: `lk_tc_is_def_eq`
  -- =========================================================================
  · intro H1 lps tPtr sPtr tE sE t' s' w u m1 hvPos hInv hFp hRt hRs ht hs hNoT hNoS
      hlcT hlcS hS7T hS7S _ hTrT hTrS hCbT hCbS _ hTT hTS
    obtain ⟨henvNe, tcCap, le0, err0, ed, hBag0, mEnv0, mSlack0, rawBase, pfxNm0, ngIdx0,
      dyn0, H_sub, hstNe, h120, hfitTc, hRawTc, hRawRest, hBagSub, hEnvAl, hRef, hQi, hTl, hSnd,
      hCmp, hExprSub, _, hNum0, hEr0, hLp0, hRd0, hMrd0, hdES, hmEF, hSem1⟩ :=
      v2TcSemInvB_enter hrtNe htc8 hLkNi hInv
    obtain ⟨_, _, hCut⟩ := mkAll (H1 := H1) (henvNe := henvNe) (tcCap := tcCap) (le0 := le0)
      (err0 := err0) (ed := ed) (hBag0 := hBag0) (mEnv0 := mEnv0) (mSlack0 := mSlack0)
      (rawBase := rawBase) (pfxNm0 := pfxNm0) (ngIdx0 := ngIdx0) hvPos
    have hFn : lk_tc_is_def_eq ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
    have hSem1' := top_semInv_enter_extInv hSem1
    refine top_lift_lkTcFullRecEnv_to_Γ2 api hFloorB (rk := 2) (by omega) hBextLe
      lk_tc_is_def_eq hFn rfl rfl rfl ?_
    refine v2Rank_lkIsDefEq (extInv := topExtInv (v2TcSemExtInv ro rt blk envRaw stRaw ctxRaw
        opsRaw pChk pES pIP pDE pAI tc tcCap le0 err0 bud env lkenv lps v ed hBag0 H1 mSlack0
        F_out0)) hClean (fun hle h => topExtInv_mono hle h) hCut (Nat.le_refl 128)
      hSem1' top_fvStSort7_empty top_ctxCompat_empty
      (Or.inl ⟨v2Sort7OrBareSort_of_sort7 hS7T, v2Sort7OrBareSort_of_sort7 hS7S⟩)
      (hExprSub tPtr tE ht hRt) (top_rcReach_of_reach (top_reach_to_sem hSem1 (fun _ h =>
        h) hFp hRt))
      (hExprSub sPtr sE hs hRs) (top_rcReach_of_reach (top_reach_to_sem hSem1 (fun _ h =>
        h) hFp hRs))
      hlcT hlcS hNoT hNoS (Or.inr (Or.inl ⟨t', s', w, u, hTrT, hTrS, hCbT, hCbS, hTT, hTS⟩))
      fun res fvSt' dyn' H' m2 hst _ hSem2 hOk => ?_
    have hSem2Raw := top_semInv_exit_extInv (extInv0 := v2TcSemExtInv ro rt blk envRaw stRaw ctxRaw
        opsRaw pChk pES pIP pDE pAI tc tcCap le0 err0 bud env lkenv lps v ed hBag0 H1 mSlack0
        F_out0) (fun hwf hle h => v2TcSemExtInv_mono hwf hle h) hSem2
    have hExit := v2TcSemInvB_exit (r_out := 0#64) hrtNe henvNe hstNe htc8 hLkNi h120 hfitTc
      hRawTc hRawRest hBagSub hEnvAl hRef hQi hTl hSnd hCmp hdES hmEF (Nat.le_refl 128)
      (hst.2.2.2.2.1.trans hNum0) (hst.2.2.2.2.2.1.trans hLp0)
      (hst.2.2.2.2.2.2.1.trans hRd0) (hst.2.2.2.2.2.2.2.trans hMrd0)
      (by simpa only [↓reduceIte] using hSem2Raw)
    obtain ⟨H_real', hleKeep, _, _, _, hInvOut⟩ := hExit
    refine ⟨H_real', hleKeep, hInvOut, fun hres1 => ?_⟩
    exact ((hOk hres1).2 .empty t' s' .nil (fun _ => top_ctxCompat_of_empty) hTrT hTrS hCbT hCbS
      (.sort w) (.sort u) hTT hTS).1

end

end MainDischarge

#assert_std3 v2Tc4Part2_entrySoundLe_discharged

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Top
