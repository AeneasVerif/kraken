/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcPlan
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngStage1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Infer1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseSafe
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Full `0`-TC-Hyp Closure — Shard 10b: Compiled Stage-1 `lk_v2_ind_tc_check` Preserving
  `v2IndTcEngNgenOk` (`SingleFile/UnivV2IndObsFull0TcS1Check`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `set_option framecalc.check true`, `XPost := False`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Proves **`f0_s1_tcCheck_ngenOk_of_engine`**, discharging compiled Stage-1
`lk_v2_ind_tc_check(st, origTy, lparams)` directly from `v2Rank_lkCheck` (`0` TC hypotheses!)
while preserving full `v2IndTcEngNgenOk lkKernelFreshName` on `td'` (even across `ngPfx`
rotations via `hImpNg2`).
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
    throwError "SingleFile.UnivV2IndObsFull0TcS1Check leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcS1Check

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.ProofsTwoZone
open Env.Spec Env.Decl
open TypeChecker.Infer TypeChecker.Engine TypeChecker.EngineWpState
open TypeChecker.EngineWpFullRec (lkTcFullRecMod lkTcFullRecMod_mem_core)
open Spec Spec.Model
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL2Plain
open FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase (sfSafeTcInv sfSafeEnvInv)
open UnivDeclStepTotalSafeDec (LkDecodePreservesReach heapReach_mono_roots)
open UnivTcCicEnvWpBase (SfFVarStore)
open UnivTcCicEnvWpInv (SfTcDyn)
open UnivTcCicUnifiedWpBase (sfCtxCompatCastB_empty)
open UnivTcWhnfDeepWpBase (rcSupp rcFull)
open UnivTcTotalTermBase (LiveLctxChainMemSafe RcReachMs)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcFullCicBase (LkExprLevelsBound lkExprLC)
open UnivV2SimpleIndSoundBase (v2Call1)
open UnivV2SimpleIndSoundHelpers (v2IndTcCheckSpec)
open UnivV2SimpleIndSafeState (v2HeapInv v2BagOfOptPtr v2BagOfTcTmp v2EnvRecArityOk)
open UnivV2SimpleIndSafeSpecs (v2ExtFramedSplit)
open UnivV2SimpleIndSafeTcAdapters (v2IndTcPre v2IndTcPost v2IndTcSliceMem v2IndTcOuterMem)
open UnivV2IndObsBase (V2IndObsEnvTableAligned sfV2IndCanonPreEnv)
open UnivV2IndObsStage1 (v2Obs_envTableAligned_of_leOn)
open UnivV2IndObsCalleesCloseSafe (v2Obs_canon_has_sound_preFns)
open UnivV2IndObsFieldBridgeBase (v2ObsEnvSlotsMatch)
open UnivV2IndObsStage13SemProps (v2Obs_okInd1)
open UnivV2IndObsWireBase (v2ObsEnvMetaMatch)
open UnivV2TcTriadCloseInv (tcBound8Expr lkExprNoFVar lkNameGenFresh)
open UnivV2Tc4DischargeMeta (tc_bound8Expr_noLitProjMData)
open UnivV2Tc4Part2Meta (v2TcSemCachesValidB_of_empty v2TcSemCachesValidB_reset_fvars
  v2Sort6Bound_of_tcBound8 v2LkExprHasFVar_noFVar_false)
open UnivV2Tc4Part2Infer1 (v2Rank_lkCheck)
open UnivV2Tc4Part2BridgeB (v2ModeVTcCachesValidB)
open UnivV2IndObsTcEngCore
open UnivV2IndObsTcEngBridge
open UnivV2IndObsTcEngStage1 (v2IndTcEngS1CacheReady v2IndTcEng_cachesValidB_monoOn
  v2IndTcEng_exprWrap_any)
open UnivV2IndObsFull0TcPlan (pl_ngenOk_any_idx)
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv
  UnivV2Tc4Part2Meta.v2TcSemInvB UnivV2Tc4Part2Core.v2SemCutAt
  TypeChecker.EngineWpFullRec.lkTcFullRecEnv
  lkSfRtLiveMod lkSfAccHookMod lkTcFullRecMod

private theorem s1c_tcBound8_noFVar :
    ∀ {e : LkExpr}, tcBound8Expr e = true → lkExprNoFVar e = true
  | .bvar _, _ | .sort _, _ | .const _ _, _ => rfl
  | .fvar _, h => by simp [tcBound8Expr] at h
  | .mvar _, h => by simp [tcBound8Expr] at h
  | .lit _, h => by simp [tcBound8Expr] at h
  | .mdata _ _, h => by simp [tcBound8Expr] at h
  | .proj _ _ _, h => by simp [tcBound8Expr] at h
  | .app f a, h => by
    simp only [tcBound8Expr, Bool.and_eq_true] at h
    simp only [lkExprNoFVar, s1c_tcBound8_noFVar h.1, s1c_tcBound8_noFVar h.2]; rfl
  | .lam _ d b _, h | .forallE _ d b _, h => by
    simp only [tcBound8Expr, Bool.and_eq_true] at h
    simp only [lkExprNoFVar, s1c_tcBound8_noFVar h.1, s1c_tcBound8_noFVar h.2]; rfl
  | .letE _ t v b _, h => by
    simp only [tcBound8Expr, Bool.and_eq_true] at h
    simp only [lkExprNoFVar, s1c_tcBound8_noFVar h.1.1, s1c_tcBound8_noFVar h.1.2,
      s1c_tcBound8_noFVar h.2]; rfl

private theorem s1c_ngenOk_of_imp {pfx0 pfx1 : LkName} {n0 n1 : Nat}
    (h0 : v2IndTcEngNgenOk lkKernelFreshName pfx0 n0)
    (hImp : ∀ id, lkNameGenFresh pfx0 n0 id → lkNameGenFresh pfx1 n1 id) :
    v2IndTcEngNgenOk lkKernelFreshName pfx1 n1 := by
  have h22 : ∀ k : Nat, lkNameGenFresh pfx1 n1 (.num lkKernelFreshName k) :=
    fun k => hImp _ (h0.2.2 k)
  refine ⟨fun hEq => ?_, fun id h => hImp id (h0.2.1 id h), h22⟩
  have h := h22 n1; rw [hEq] at h; have := h.1 n1 rfl; omega

/-- **0-TC-Hyp Compiled Stage-1 `lk_v2_ind_tc_check` Preserving `v2IndTcEngNgenOk`:**
identical compiled discharge to `v2IndTcEng_s1_tcCheck_of_engine` (`0` TC hyps!), additionally
preserving full `v2IndTcEngNgenOk lkKernelFreshName` on `td'` across `lk_tc_check`! -/
public theorem f0_s1_tcCheck_ngenOk_of_engine
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hMonoSemAt : ∀ {k'}, k' ≤ maxB → ∀ g a b xs m P Q E,
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m Q E)
    {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {origTyE : LkExpr}
    (hEnv : v2IndTcEngEnvOk budSub env lkenv)
    {st envRaw stRaw origTy lparams : BitVec 64} {tmpErr : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (hPre : v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 tmpErr H ext ed td [] rest F m)
    (hAl : V2IndObsEnvTableAligned m ed lkenv)
    (hSlot : v2ObsEnvSlotsMatch H ed lkenv) (hMeta : v2ObsEnvMetaMatch ed lkenv)
    (hOrigL : LiveExprIn H origTy origTyE) (hOrigB8 : tcBound8Expr origTyE = true)
    (hOrigLc : lkExprLC origTyE)
    (hOrigR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr 1#64) rest))) origTy)
    (hLpsL : LiveLpsIn H lparams lps)
    (hLpsR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr 1#64) rest))) lparams)
    (hLvlB : ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      LkExprLevelsBound (fun k => k ≤ 8) budSub env lps (fun i => us.getD i 0) origTyE)
    (hNgOk : ∃ tdPfxNm, LiveNameIn H td.ngPfx tdPfxNm ∧
      v2IndTcEngNgenOk lkKernelFreshName tdPfxNm td.ngIdx.toNat)
    (hCache : v2IndTcEngS1CacheReady budSub env lkenv lps envRaw ed H td) :
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_v2_ind_tc_check" [i64, i64, i64] i64 (st, origTy, lparams, ())
      (fun chk m' =>
        ∃ tmpErr' H' ext' td',
          v2IndTcPost st rt pool envRaw stRaw 1#64 0#64 chk tmpErr' H H' ext ext' ed td'
            [] rest F m' ∧
          (chk = 0#64 → tmpErr' ≠ 0#32) ∧
          (chk ≠ 0#64 → tmpErr' = 0#32 ∧
            ∃ tdPfxNm', LiveNameIn H' td'.ngPfx tdPfxNm' ∧
              v2IndTcEngNgenOk lkKernelFreshName tdPfxNm' td'.ngIdx.toNat)) m := by
  let us1 : List Nat := List.replicate lps.length 1
  let v1 : Nat → Nat := fun i => us1.getD i 0
  have hUs1L : us1.length = lps.length := List.length_replicate
  have hUs1Ok : v2Obs_okInd1 lps us1 := rfl
  have hvPos : ∀ i < lps.length, 1 ≤ v1 i := fun i hi => by
    dsimp only [v1, us1, List.getD]; simp [hi]
  have hv3 : ∀ i, v1 i ≤ 3 := fun i => by
    dsimp only [v1, us1, List.getD]
    by_cases hi : i < lps.length <;> simp [hi]
  have hChkSound := (v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro).2.2.1
  let P : LkHeapMap → LkDecodeTcStateData → Prop := fun Hx tdx =>
    ∃ tdPfxNm : LkName, LiveNameIn Hx tdx.ngPfx tdPfxNm ∧
      v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdx.ngIdx.toNat ∧
      v2ModeVTcCachesValidB budSub env lkenv lps v1 tdPfxNm Hx tdx
  have hPcl : ∀ (H1 : LkHeapMap) (td1 : LkDecodeTcStateData),
      td1.ngPfx = td.ngPfx → LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H H1 →
      (∀ s ∈ td1.c0.slots, s.st = 0#32) → (∀ s ∈ td1.c1.slots, s.st = 0#32) →
      (∀ s ∈ td1.c2.slots, s.st = 0#32) → (∀ s ∈ td1.c3.slots, s.st = 0#32) →
      (∀ s ∈ td1.c4.slots, s.st = 0#32) → (∀ s ∈ td1.s0.slots, s.st = 0#64) →
      (∀ s ∈ td1.s1.slots, s.st = 0#64) → P H1 td1 := by
    intro H1 td1 hNgEq hLeNg hc0 hc1 hc2 hc3 hc4 hs0 hs1
    obtain ⟨pfx0, hPfx0, hOk0⟩ := hNgOk
    have hPfx1 : LiveNameIn H1 td1.ngPfx pfx0 :=
      hNgEq ▸ liveNameIn_mono_on hLeNg (heapClosed_reach H _)
        (TwoZoneReach.root (by simp only [rcSupp, bagSingle, ↓reduceIte]; omega)) hPfx0
    have hEmp : v2ModeVTcCachesValidB budSub env lkenv lps v1 pfx0 H1 td1 :=
      v2TcSemCachesValidB_of_empty
        (fun e he => let ⟨s, hs, hEq⟩ := List.mem_map.mp he; hEq ▸ hc0 s hs)
        (fun e he => let ⟨s, hs, hEq⟩ := List.mem_map.mp he; hEq ▸ hc1 s hs)
        (fun e he => let ⟨s, hs, hEq⟩ := List.mem_map.mp he; hEq ▸ hc2 s hs)
        (fun e he => let ⟨s, hs, hEq⟩ := List.mem_map.mp he; hEq ▸ hc3 s hs)
        (fun e he => let ⟨s, hs, hEq⟩ := List.mem_map.mp he; hEq ▸ hc4 s hs)
        (fun e he => let ⟨s, hs, hEq⟩ := List.mem_map.mp he; hEq ▸ hs0 s hs)
        (fun e he => let ⟨s, hs, hEq⟩ := List.mem_map.mp he; hEq ▸ hs1 s hs)
    exact ⟨pfx0, hPfx1, pl_ngenOk_any_idx hOk0, hEmp⟩
  have hPmono : ∀ {H1 H2 : LkHeapMap} {ext1 : AllocMap} {td1 : LkDecodeTcStateData} {R1 : Bag},
      sfSafeTcInv (H1, ext1) stRaw envRaw td1 → LiveLctxChainMemSafe H1 [] 1#64 → LkHeapWf H2 →
      LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr 1#64) R1))))) H1 H2 → P H1 td1 → P H2 td1 := by
    intro H1 H2 ext1 td1 R1 hTc1 _ hWf2 hle ⟨pfx, hPfx, hOk, hVal⟩
    have hleTd : LkHeapLeOn (HeapReach H1 (rcSupp td1.bag)) H1 H2 :=
      hle.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega
    have hPfx2 : LiveNameIn H2 td1.ngPfx pfx :=
      liveNameIn_mono_on hleTd (heapClosed_reach H1 _)
        (TwoZoneReach.root (by
          simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle, ↓reduceIte]; omega)) hPfx
    exact ⟨pfx, hPfx2, hOk, v2IndTcEng_cachesValidB_monoOn hTc1 hWf2 hleTd hVal⟩
  have hReady : td.envVer ≠ lkTcEnvVerTag envRaw ed.ver ∨ P H td := by
    rcases hCache with hStale | ⟨pfx, hPfx, hAll⟩
    · exact Or.inl hStale
    · obtain ⟨pfx0, hPfx0, hOk0⟩ := hNgOk
      have hEq : pfx = pfx0 := liveNameIn_func hPre.2.2.2.2.2.2.2.2.1.1.1 hPfx hPfx0
      subst hEq
      exact Or.inr ⟨pfx, hPfx, hOk0, hAll us1 hUs1L hUs1Ok⟩
  refine ⟨_, hChkSound (st, origTy, lparams, ()) m _ _ ?_, fun _ _ h => h⟩
  dsimp only [v2IndTcCheckSpec]
  have hEnv0 := hPre.2.2.2.1; have hInv0 := hPre.2.2.2.2.2.2.2.2.1
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2; have hrtNe : rt ≠ 0#64 := hPre.1
  refine v2IndTcEng_exprWrap_any (P := P) deps api hL2Sub ro rt pool hL1Le hB128 (by decide)
    hPre hReady hPcl (fun hTc1 hLc1 hWf2 hle hPx => hPmono hTc1 hLc1 hWf2 hle hPx)
    (fun tcRaw tcCap H1 td1 m1 htcNe htc8 hcap120 htcFit hextNone hle01 hEnv1 hTc1 hVer1 hAr1 hNg1
        hLc1 hP1 hInv1 hSplit1 hm1 => ?_)
    (fun H1 td1 m1 hPost1 _ => ⟨15#32, H1, ext, td1, hPost1, fun _ => by decide,
      fun h => absurd rfl h⟩)
  obtain ⟨tdPfxNm, hPfx1, hNgOk1, hVal1⟩ := hP1
  have hAl1 : V2IndObsEnvTableAligned m1 ed lkenv := by
    have hSw : ∀ a b c : Bag, bagAdd a (bagAdd b c) = bagAdd b (bagAdd a c) := fun a b c => by
      funext q; simp only [bagAdd]; omega
    have hSw2 : ∀ a b c d : Bag, bagAdd a (bagAdd b (bagAdd c d)) =
        bagAdd c (bagAdd a (bagAdd b d)) := fun a b c d => by
      funext q; simp only [bagAdd]; omega
    exact v2Obs_envTableAligned_of_leOn hEnv0
      (hle01.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (hSw _ _ _ ▸ hInv0) (hSw2 _ _ _ _ ▸ hInv1)
      (by unfold v2IndTcSliceMem at hm0; fperm hm0) (by fperm hm1) hAl
  have hSlot1 : v2ObsEnvSlotsMatch H1 ed lkenv :=
    UnivV2IndObsFieldBridgeBase.v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr 1#64) rest)
      hEnv0 hInv1.1.1 hle01 hSlot
  obtain ⟨henvNe, mEnv0, mSlack, mRest0, rawBase, A_ext0, H_sub, hstNe, hRawTc, hRawRest,
    hExtToRaw, hAextSub, hFToAext, _, hdSlRest, hmEF0, hmRest0, hExprSub, hLpsSub, hReachSub,
    hSem1⟩ :=
    v2IndTcEng_tcSem_enter (bud := budSub) (env := env) (lkenv := lkenv) (lps := lps) (v := v1)
      (pfx0 := tdPfxNm) (pfxNm := tdPfxNm) (ng0 := td1.ngIdx.toNat) (fvSt := SfFVarStore.empty)
      (Δ := .empty) hrtNe htc8 hEnv.2.2.2.2.2.2.2.2.2.2.1 hEnv1 hTc1 hVer1 hNg1 hLc1 hInv1
      hSplit1 hAl1 hSlot1 hMeta hPfx1 rfl (fun _ h => h)
      (fun _ _ h => by cases h) trivial .nil rfl sfCtxCompatCastB_empty hVal1 rfl hm1
  obtain ⟨hClean, _, hCut128⟩ :=
    v2IndTcEng_plain_mkCut api hB128 hMonoSemAt htc8 hrtNe henvNe hEnv hvPos hv3 (rt := rt)
      (pool := pool) (envRaw := envRaw) (envVer := ed.ver) (stRaw := stRaw) (tc := tcRaw)
      (R_env := bagAdd ed.bag (bagAdd (v2BagOfOptPtr 1#64) rest)) (H1 := H1) (mEnv0 := mEnv0)
      (rawBase := rawBase) (A_ext0 := A_ext0) (mExt0 := mSlack.union mRest0)
      (pfx0 := tdPfxNm) (ng0 := td1.ngIdx.toNat)
  have hOrig1 : LiveExprIn H1 origTy origTyE :=
    liveExprIn_mono_on hle01 (heapClosed_reach H _) hOrigR hOrigL
  have hOrigR1 : HeapReach H1 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr 1#64) rest)))
      origTy :=
    UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach H _) hle01
      (fun _ hx => TwoZoneReach.root hx) origTy hOrigR
  have hLps1 : LiveLpsIn H1 lparams lps :=
    liveLpsIn_mono_on hle01 (heapClosed_reach H _) hLpsR hLpsL
  have hLpsR1 : HeapReach H1 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr 1#64) rest)))
      lparams :=
    UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach H _) hle01
      (fun _ hx => TwoZoneReach.root hx) lparams hLpsR
  have hFn : lk_tc_check ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core
      (by dsimp only [TypeChecker.EngineWpCore2.lkTcCoreRecFns]
          repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hNotPre : "lk_tc_check" ∉ UnivV2SimpleIndSoundTop.sfV2IndPreFns.map Fn.name := by decide
  refine v2IndTcEng_lift_fullRec_to_canon deps api hL2Sub ro hL1Le hB128 (rk := 2) (by decide)
    lk_tc_check hFn rfl rfl rfl hNotPre ?_
  have hNf : lkExprNoFVar origTyE = true := s1c_tcBound8_noFVar hOrigB8
  have hNo : UnivV2Tc4DischargeMeta.tcNoLitProjMData origTyE = true :=
    tc_bound8Expr_noLitProjMData hOrigB8
  have hS6 := v2Sort6Bound_of_tcBound8 (lps := lps) hv3 hOrigB8
  have hOrigRc : RcReachMs (bagAdd ed.bag (bagAdd (v2BagOfOptPtr 1#64) rest)) bagEmpty
      (UnivMpzBoundLeReach.lkHeapMaskTwoZone H_sub) origTy :=
    UnivTcWhnfDeepWpBase.heapReach_mono_root (fun q hq => by
      dsimp only [rcSupp] at hq ⊢; unfold rcFull; omega) origTy (hReachSub origTy hOrigR1)
  have hChkRec := v2Rank_lkCheck (ro := RoState.empty) (Ψ := sfBotCodeSpec)
    (cfg := v2IndTcEngMkCfg rt pool envRaw ed.ver stRaw tcRaw lkenv
      (bagAdd ed.bag (bagAdd (v2BagOfOptPtr 1#64) rest)) H1 mEnv0 htc8 hrtNe henvNe
      hEnv.2.2.2.2.2.2.2.2.2.2.1)
    (rawBase := rawBase) (extInv := v2IndTcEngExtInv A_ext0 (mSlack.union mRest0))
    (bud := budSub) (env := env) (lps := lps) (v := v1) (pfx0 := tdPfxNm) (ng0 := td1.ngIdx.toNat)
    hClean (fun _ h => h) hCut128 (Nat.le_refl 128) hSem1
    ⟨(fun _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
    ⟨sfCtxCompatCastB_empty, fun _ _ _ _ h => by cases h⟩
    hS6 (hExprSub origTy origTyE hOrig1 hOrigR1) hOrigRc
    (hLpsSub lparams lps hLps1 hLpsR1) (hReachSub lparams hLpsR1) hOrigLc hNo
    (hLvlB us1 hUs1L hUs1Ok) (fun id hid => False.elim (v2LkExprHasFVar_noFVar_false hNf hid))
    (Q := fun r m2 => ∃ (H2 : LkHeapMap) (ext2 : AllocMap) (td2 : LkDecodeTcStateData)
        (dyn' : SfTcDyn),
      LkDecodePreservesReach (H1, AllocMap.insert ext tcRaw tcCap) (H2, ext2)
        (bagAdd ed.bag (bagAdd (v2BagOfOptPtr 1#64) rest))
        (fun q => q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
          ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 0#32 F mF → q ∈ mF) ∧
      v2ExtFramedSplit ext2 tcRaw stRaw envRaw ed td2
        (v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 0#32 F) ∧
      sfSafeEnvInv (H2, ext2) envRaw ed ∧ sfSafeTcInv (H2, ext2) stRaw envRaw td2 ∧
      v2EnvRecArityOk (H2, ext2) ed ∧ td2.ngIdx.toNat ≤ 0xFFFFFFFF ∧ P H2 td2 ∧
      v2HeapInv H2 (bagAdd (v2BagOfOptPtr r.1) (bagAdd (v2BagOfTcTmp dyn'.head dyn'.d1
        dyn'.d2 dyn'.dn) (bagAdd td2.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr 1#64) rest))))) ∧
      LkExtFramed ext2
        (sfTcMem tcRaw stRaw dyn'.head dyn'.numIdx pool 1#32 dyn'.er dyn'.lpP dyn'.recD
           dyn'.maxRecD dyn'.fl dyn'.err dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn 0#64 134217728#64 ⋆
         td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ ed.mem (H2, ext2) envRaw ⋆
         region (tcRaw + 120#64) (tcCap - 120) ⋆
         v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 0#32 F) ∧
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆
        sfTcMem tcRaw stRaw dyn'.head dyn'.numIdx pool 1#32 dyn'.er dyn'.lpP dyn'.recD
          dyn'.maxRecD dyn'.fl dyn'.err dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn 0#64 134217728#64 ⋆
        td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ ed.mem (H2, ext2) envRaw ⋆
        region (tcRaw + 120#64) (tcCap - 120) ⋆
        v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 0#32 F) m2 ∧
      (r.1 ≠ 0#64 → ∀ (H3 : LkHeapMap),
        LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr r.1)
          (bagAdd td2.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr 1#64) rest)))))) H2 H3 →
        v2IndTcPost st rt pool envRaw stRaw 1#64 0#64 r.1 0#32 H H3 ext
          (AllocMap.erase ext2 tcRaw) ed td2 [] rest F m2 → False → False) ∧
      (∀ (rOut : BitVec 64) (teOut : BitVec 32) (H3 : LkHeapMap) (m3 : Mem 64),
        v2IndTcPost st rt pool envRaw stRaw 1#64 0#64 rOut teOut H H3 ext
          (AllocMap.erase ext2 tcRaw) ed td2 [] rest F m3 →
        P H3 td2 →
        (rOut = 0#64 → teOut ≠ 0#32) →
        (rOut ≠ 0#64 → rOut = r.1 ∧ teOut = 0#32 ∧
          LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr r.1)
            (bagAdd td2.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr 1#64) rest)))))) H2 H3) →
        ∃ tmpErr' H' ext' td',
          v2IndTcPost st rt pool envRaw stRaw 1#64 0#64 rOut tmpErr' H H' ext ext' ed td'
            [] rest F m3 ∧
          (rOut = 0#64 → tmpErr' ≠ 0#32) ∧
          (rOut ≠ 0#64 → tmpErr' = 0#32 ∧
            ∃ tdPfxNm', LiveNameIn H' td'.ngPfx tdPfxNm' ∧
              v2IndTcEngNgenOk lkKernelFreshName tdPfxNm' td'.ngIdx.toNat)))
    (fun r _ dyn' _ m2 _ _ hSem2 _ => ?_)
  · exact hChkRec
  obtain ⟨H2, ext2, td2, pfxNm', _, hPres12, hSplit2, hEnv2, hTc2, hVer2, hAr2, hNg2, hPfx2,
    hImpNg2, _, hCaches2, _, hInv2, hFr2, hm2⟩ :=
    v2IndTcEng_tcSem_exit hrtNe henvNe hstNe htcNe htc8 hEnv.2.2.2.2.2.2.2.2.2.2.1 hEnv1 hAr1
      hRawTc hRawRest hExtToRaw hAextSub hFToAext hdSlRest hmEF0 hmRest0 hSem2
  have hNgOk2 : v2IndTcEngNgenOk lkKernelFreshName pfxNm' td2.ngIdx.toNat :=
    s1c_ngenOk_of_imp hNgOk1 hImpNg2
  have hVal2 : v2ModeVTcCachesValidB budSub env lkenv lps v1 pfxNm' H2 td2 :=
    v2TcSemCachesValidB_reset_fvars hCaches2
  refine ⟨H2, ext2, td2, dyn', hPres12, hSplit2, hEnv2, hTc2, hAr2, hNg2,
    ⟨pfxNm', hPfx2, hNgOk2, hVal2⟩, hInv2, hFr2, hm2, fun _ _ _ _ h => h, ?_⟩
  intro rOut teOut H3 m3 hPost3 hP3 h0 hne
  refine ⟨teOut, H3, AllocMap.erase ext2 tcRaw, td2, hPost3, h0, fun hrNe => ?_⟩
  obtain ⟨_, rfl, _⟩ := hne hrNe
  obtain ⟨pfx3, hPfx3, hOk3, _⟩ := hP3
  exact ⟨rfl, pfx3, hPfx3, hOk3⟩

#assert_std3 f0_s1_tcCheck_ngenOk_of_engine

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcS1Check
