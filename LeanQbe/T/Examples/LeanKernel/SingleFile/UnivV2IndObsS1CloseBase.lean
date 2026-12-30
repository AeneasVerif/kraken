/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireTcVer
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage1Loop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage13SemProps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseSafe
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeC1
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Stage-1 Direct-Engine Discharge — Shard 1: Minimal Premise & Direct Tail/Step Helpers
  (`SingleFile/UnivV2IndObsS1CloseBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Minimal Obstruction-Free Direct-Engine Stage-1 Premise (`v2IndSemS1CheckOnly`):**
   isolates the ONLY remaining Stage-1 semantic obligation on `lk_v2_ind_check_type` — the SINGLE
   compiled `lk_v2_ind_tc_check` call on `lkIt.type` at empty local context `lctxN = []` plus
   `LkExprLevelsBound` on `lkIt.type` — completely eliminating `V2IndObsStage1Callees`,
   `V2IndObsTcFamily`, `TcLower*InvH`, `sfTcCompiledExtEnv`, abstract `Frame`/`invH`/`lctxOk`,
   `lk_v2_ind_mk_local_for` semantic hyps, and alloc/free TC bridges!
2. **Direct-Engine Stage-1 Step Helpers (`0` TC hyps!):**
   - `v2IndSem_s1_mkLocalFor_direct`: steps `lk_v2_ind_mk_local_for` directly via
     `v2Obs_mkLocalForExact_of_canon` + `v2ObsLctxFvarOk`, proving `vLCtxFreshFVar Δ fid`,
     `v2ObsLctxFvarOk`, `v2IndSemS1LctxInv`, and `v2ObsTdNgenFresh`.
   - `v2IndSem_s1_loop_open_whnf_direct`: steps `lk_ctor_get(cur, 2)` → `lk_expr_instantiate1` →
     optional `lk_dec(fv)` → `lk_dec(cur)` → `lk_v2_ind_tc_whnf` (via
     `v2ObsWire_whnfEasy_ngPfx_of_canon`!) → `lk_dec(inst)`.
   - `v2IndSem_s1_checkTypeTail_direct`: steps `v2IndCheckTypeTail` (`lk_v2_ind_tc_ensure_sort`
     via `v2ObsWire_tcEnsureSort_ver_of_canon` + `v2ObsWire_ensureSortEasy_ngPfx_of_canon` +
     `TcCastMeta.sort_inv`, `lk_level_is_never_zero`, `lctx` restore, `v2IndCheckTypeFinish`),
     delivering BOTH `v2Stage1CheckOkCastB` AND full `V2IndObsWireSt1` in a single pass!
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
    throwError "SingleFile.UnivV2IndObsS1CloseBase leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsS1CloseBase

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Core.ProofsCoreAlgLevel (lkLevelIsNeverZeroSpec)
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge
open TypeChecker.EngineWpState
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn liveLevelsIn_mono_on)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcDefEqStructWpBase (vLCtxFreshFVar trExprS_open_fvar lc_of_open_fvar)
open UnivTcFullCicBase (TcCastMeta LkExprLevelsBound lkExprLC)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundChecks
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase
open UnivV2SimpleIndSafeChecks1
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage1Loop
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeWhnfCore
open UnivV2IndObsFieldBridgeClean (v2ObsCtorFieldsClean)
open UnivV2IndObsFieldBridgeC1 (v2Obs_mkLocalForExact_of_canon)
open UnivV2IndObsStage13SemProps (v2Obs_okInd1 v2Obs_okInd1_nonempty v2ObsLctxFvarOk)
open UnivV2IndObsWireBase UnivV2IndObsWireTcVer
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Minimal Direct-Engine Stage-1 Premise (`v2IndSemS1CheckOnly`) & Target Post -/

public section

/-- **Minimal Direct-Engine Stage-1 Premise (`v2IndSemS1CheckOnly`):**
replaces the obstructed `v2ObsIndStage1Sem` (`TcLower*InvH` over `sfTcCompiledExtEnv`,
`Frame`/`invH`/`lctxOk`/`hMkLoc`/`hAllocBr`) with ONLY:
1. `LkExprLevelsBound` on `lkIt.type` across `v2Obs_okInd1 lps'`, and
2. The SINGLE compiled `lk_v2_ind_tc_check(st, origTy, lparams)` call on `lkIt.type` at empty
   local context `lctxN = []`, preserving `v2IndTcPost` and `td'.ngPfx ≠ lkKernelFreshName` and
   producing `TrExprS env lkenv lps' .empty lkIt.type origTyV` + `HasTypeCastB` across
   `v2Obs_okInd1 lps'`.
Genuinely inhabitable with **ZERO TC hypotheses** for `.sort uE` inductives (`Nat`, `Bool`, etc.)
via `UnivV2IndObsS1CloseSortCheck.v2IndSem_s1CheckOnly_sort_of_canon`! -/
@[expose] def v2IndSemS1CheckOnly (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (ro : RoState) (rt pool : BitVec 64) (budSub : VBudget) (env : Spec.VEnv) (lkenv : LkEnv)
    (declV : LkDecl) : Prop :=
  ∀ (lps' : List LkName) (lkIt : LkInductiveType),
    (∃ np', declV = .inductDecl lps' np' [lkIt] false) →
    (∀ us, us.length = lps'.length → v2Obs_okInd1 lps' us →
      LkExprLevelsBound (fun k => k ≤ 8) budSub env lps' (fun i => us.getD i 0) lkIt.type) ∧
    ∀ {st envRaw stRaw origTy lparams : BitVec 64} {tmpErr : BitVec 32}
      {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
      {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64},
      v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 tmpErr H ext ed td [] rest F m →
      V2IndObsEnvTableAligned m ed lkenv →
      v2ObsEnvSlotsMatch H ed lkenv → v2ObsEnvMetaMatch ed lkenv →
      v2ObsEnvNoLet lkenv →
      LiveExprIn H origTy lkIt.type → v2ObsIsPiSort lkIt.type = true →
      v2ObsExprNoLet lkIt.type = true → v2ObsExprNoLit lkIt.type = true →
      lkExprLC lkIt.type → lkIt.type.structHasFVar = false →
      lkIt.type.structHasExprMVar = false → lkIt.type.structHasLevelMVar = false →
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr 1#64) rest))) origTy →
      LiveLpsIn H lparams lps' →
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr 1#64) rest))) lparams →
      (∀ tdPfxNm, LiveNameIn H td.ngPfx tdPfxNm → tdPfxNm ≠ lkKernelFreshName) →
      v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
        "lk_v2_ind_tc_check" [i64, i64, i64] i64 (st, origTy, lparams, ())
        (fun chk m' =>
          ∃ tmpErr' H' ext' td',
            v2IndTcPost st rt pool envRaw stRaw 1#64 0#64 chk tmpErr' H H' ext ext' ed td'
              [] rest F m' ∧
            (chk = 0#64 → tmpErr' ≠ 0#32) ∧
            (chk ≠ 0#64 → tmpErr' = 0#32 ∧ (∃ rE, LiveExprIn H' chk rE) ∧
              (∀ tdPfxNm', LiveNameIn H' td'.ngPfx tdPfxNm' → tdPfxNm' ≠ lkKernelFreshName) ∧
              ∃ origTyV : VExpr,
                TrExprS env lkenv lps' .empty lkIt.type origTyV ∧
                ∀ us, us.length = lps'.length → v2Obs_okInd1 lps' us →
                  let v := fun i => us.getD i 0
                  ∃ ty0, HasTypeCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False)
                    lps'.length v [] origTyV ty0)) m

/-- Direct-engine Stage-1 target postcondition delivering BOTH `v2Stage1CheckOkCastB` AND full
`V2IndObsWireSt1` in a single pass! -/
@[expose] def v2IndSemS1DirectPost (budSub : VBudget) (env : Spec.VEnv) (lkenv : LkEnv)
    (rt pool st : BitVec 64) (lps : List LkName) (lkIt : LkInductiveType) : Post [i32] :=
  fun r m1 => r.1 = 0#32 →
    ∃ params indices resLvl,
      v2Stage1CheckOkCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps lkIt
        params indices resLvl (v2Obs_okInd1 lps) ∧
      V2IndObsWireSt1 env lkenv rt pool st lps lkIt params indices resLvl (v2Obs_okInd1 lps) m1

/-- Combined syntactic invariant on the current cursor `curE` during Stage-1 Pi-peeling. -/
@[expose] def v2IndSemS1CurInv (itTy curE : LkExpr) : Prop :=
  v2ObsIsPiSort curE = true ∧ v2ObsExprNoLet curE = true ∧
  curE.structLooseBVarRange = 0 ∧ v2ObsExprNoLit curE = true ∧
  (∀ e, (∃ fids, v2ObsIsForallDomAt fids curE e) → ∃ fids, v2ObsIsForallDomAt fids itTy e)

/-- Combined local-context syntactic invariant (`cdecl`, no-let, LC, no-lit, forall-dom). -/
@[expose] def v2IndSemS1LctxInv (itTy : LkExpr) (H : LkHeapMap)
    (lctxN : List (BitVec 64)) : Prop :=
  v2ObsLctxAllCdeclNoLet H lctxN ∧ v2ObsLctxAllForallDom itTy H lctxN

theorem v2IndSem_s1_lctxInv_mono {itTy : LkExpr} {H H' : LkHeapMap} {S : BitVec 64 → Prop}
    {lctxN : List (BitVec 64)} {lh : BitVec 64}
    (hle : LkHeapLeOn (HeapReach H S) H H') (hLc : LiveLctxChainMemSafe H lctxN lh)
    (hR : lh ≠ 1#64 → HeapReach H S lh) (h : v2IndSemS1LctxInv itTy H lctxN) :
    v2IndSemS1LctxInv itTy H' lctxN :=
  ⟨v2Obs_lctxAllCdeclNoLet_mono hle hLc hR h.1, v2Obs_lctxAllForallDom_mono hle hLc hR h.2⟩

theorem v2IndSem_s1_curInv_step {itTy : LkExpr} {unE : LkName} {domE bdE : LkExpr}
    {biE : LkBinderInfo} {fid : LkName} (h : v2IndSemS1CurInv itTy (.forallE unE domE bdE biE)) :
    v2ObsExprNoLet domE = true ∧ domE.structLooseBVarRange = 0 ∧ v2ObsExprNoLit domE = true ∧
    (∃ fids, v2ObsIsForallDomAt fids itTy domE) ∧
    v2IndSemS1CurInv itTy (bdE.instantiatePure 0 [.fvar fid] false) := by
  have hLc := h.2.2.1; simp [LkExpr.structLooseBVarRange] at hLc
  exact ⟨(Bool.and_eq_true _ _ ▸ h.2.1).1, hLc.1, (Bool.and_eq_true _ _ ▸ h.2.2.2.1).1,
    h.2.2.2.2 domE ⟨[], rfl⟩, v2Obs_isPiSort_instPure h.1,
    v2Obs_exprNoLet_inst1_fvar _ bdE 0 (Bool.and_eq_true _ _ ▸ h.2.1).2,
    Nat.le_zero.mp (lc_of_open_fvar (off := 0) (by omega)),
    v2ObsWire_exprNoLit_instFvar bdE 0 (Bool.and_eq_true _ _ ▸ h.2.2.2.1).2,
    fun e ⟨fids, hf⟩ => h.2.2.2.2 e ⟨fid :: fids, hf⟩⟩

end

/-! ## 2. Private Heap & Memory Helpers -/

private theorem s1c_lctx_lh_reach {H : LkHeapMap} {lh : BitVec 64} {lctxN : List (BitVec 64)}
    (hLctx : LiveLctxChainMemSafe H lctxN lh) (hne : lh ≠ 1#64) :
    HeapReach H (rcSupp (v2BagOfOptPtr lh)) lh := by
  cases hLctx with
  | nil => exact absurd rfl hne
  | cons _ hc _ _ =>
    exact TwoZoneReach.root (by
      simp only [rcSupp, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
      simp only [bagSingle, ↓reduceIte]; omega)

private theorem s1c_leOn_trans {H1 H2 H3 : LkHeapMap} {R1 R2 R3 : Bag}
    (h12 : LkHeapLeOn (HeapReach H1 (rcSupp R1)) H1 H2)
    (h23 : LkHeapLeOn (HeapReach H2 (rcSupp R2)) H2 H3)
    (hSub1 : ∀ q, R3 q ≤ R1 q) (hSub2 : ∀ q, R3 q ≤ R2 q) :
    LkHeapLeOn (HeapReach H1 (rcSupp R3)) H1 H3 :=
  LkHeapLeOn.trans (h12.anti fun _ => heapReach_mono_roots fun q hq => by
    have := hSub1 q; simp only [rcSupp] at hq ⊢; omega)
    (h23.anti fun p hp => heapReach_mono_roots
      (fun q hq => by have := hSub2 q; simp only [rcSupp] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H1 _)
        (h12.anti fun _ => heapReach_mono_roots fun q hq => by
          have := hSub1 q; simp only [rcSupp] at hq ⊢; omega)
        (fun _ hq => TwoZoneReach.root hq) p hp))

private theorem s1c_lctxInv_of_mkLocalFor {itTy : LkExpr} {H H1 : LkHeapMap}
    {pfxNm : LkName} {ngIdx lh lh1 : BitVec 64} {lctxN lctxN1 : List (BitVec 64)}
    {domE : LkExpr} {S : BitVec 64 → Prop}
    (hLe : LkHeapLeOn (HeapReach H S) H H1) (hWf1 : LkHeapWf H1)
    (hLctx0 : LiveLctxChainMemSafe H lctxN lh)
    (hLhR0 : lh ≠ 1#64 → HeapReach H S lh)
    (hFrL : v2ObsLctxFreshAt pfxNm ngIdx H lctxN)
    (hCd : v2IndSemS1LctxInv itTy H lctxN)
    (hDomNl : v2ObsExprNoLet domE = true) (hDomLc : domE.structLooseBVarRange = 0)
    (hDomNlit : v2ObsExprNoLit domE = true)
    (hDomFd : ∃ fids, v2ObsIsForallDomAt fids itTy domE)
    (hPush : lctxN1 = lh1 :: lctxN)
    (hTy : v2ObsLctxFvarTy H1 lctxN1 (.num pfxNm ngIdx.toNat) domE) :
    v2IndSemS1LctxInv itTy H1 lctxN1 := by
  subst hPush
  have hCdTail := v2IndSem_s1_lctxInv_mono hLe hLctx0 hLhR0 hCd
  have hFrTail := v2ObsLctxFreshAt_mono hLe hWf1 hLctx0 hLhR0 (Nat.le_refl _) hFrL
  obtain ⟨q, dp, np, ip, fp, up, tp, idx, un, bi, hq, hc, hcD, hi, hf, hu, ht⟩ := hTy
  rcases List.mem_cons.mp hq with rfl | htl
  · exact ⟨v2Obs_lctxAllCdeclNoLet_push
      ⟨dp, np, _, hc, ip, fp, up, tp, _, domE, hcD, ht, hDomNl, hDomLc, hDomNlit⟩ hCdTail.1,
     v2Obs_lctxAllForallDom_push ⟨dp, np, _, hc, ip, fp, up, tp, _, domE, hcD, ht, hDomFd⟩
      hCdTail.2⟩
  · have hlt := hFrTail q htl dp np _ (.num pfxNm ngIdx.toNat) hc
      (Or.inl ⟨ip, fp, up, tp, idx, un, domE, bi, hcD, hi, hf, hu, ht⟩) ngIdx.toNat rfl
    omega

/-! ## 3. Direct `lk_v2_ind_mk_local_for` Step (`0` TC Hyps, Concrete `v2ObsLctxFvarOk`) -/

public section

/-- **Direct-Engine `lk_v2_ind_mk_local_for` Step (`v2IndSem_s1_mkLocalFor_direct`, `0` TC hyps):**
steps real compiled `lk_v2_ind_mk_local_for` via `v2Obs_mkLocalForExact_of_canon` +
`v2ObsLctxFvarOk`, proving `vLCtxFreshFVar Δ fid`, `v2ObsLctxFvarOk`, `v2IndSemS1LctxInv`,
`v2ObsLctxFreshAt`, `v2ObsLctxNoDup`, and `v2ObsTdNgenFresh` with ZERO `V2IndObsStage1Callees`! -/
theorem v2IndSem_s1_mkLocalFor_direct
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {rt pool st envRaw stRaw lh ln ngPfx ngIdx cur : BitVec 64} {te : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {pfxNm un : LkName} {itTy domE bdE : LkExpr}
    {bi : LkBinderInfo} {rest : Bag} {Δ : VLCtx} {A : VExpr}
    {Fbody : Mem 64 → Prop} {m : Mem 64}
    (hst192 : st + 192#64 ≠ 0#64) (hngLe : ngIdx.toNat < 0xFFFFFFFF)
    (hPfx : LiveNameIn H ngPfx pfxNm) (hPi : LiveExprIn H cur (.forallE un domE bdE bi))
    (hPiR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag rest))) cur)
    (hLctxOk : v2ObsLctxFvarOk H lctxN lh Δ)
    (hFrAt : v2ObsLctxFreshAt pfxNm ngIdx H lctxN) (hNdLctx : v2ObsLctxNoDup H lctxN)
    (hCd : v2IndSemS1LctxInv itTy H lctxN)
    (hDomNl : v2ObsExprNoLet domE = true) (hDomLc : domE.structLooseBVarRange = 0)
    (hDomNlit : v2ObsExprNoLit domE = true)
    (hDomFd : ∃ fids, v2ObsIsForallDomAt fids itTy domE)
    (hTdNg : v2ObsTdNgenFresh pfxNm H lctxN td)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN
      (bagAdd (v2BagOfOptPtr ngPfx) rest) (sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ Fbody) m) :
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, cur, ())
      (fun fv m' =>
        ∃ (H' : LkHeapMap) (lh' ln' ngIdx' : BitVec 64) (lctxN' : List (BitVec 64)),
          LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
            (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H H' ∧
          (ngIdx' = ngIdx ∨ ngIdx' = ngIdx + 1#64) ∧
          v2ObsLctxFreshAt pfxNm ngIdx' H' lctxN' ∧ v2ObsLctxNoDup H' lctxN' ∧
          v2IndTcPre st rt pool envRaw stRaw lh' ln' te H' ext envData td lctxN'
            (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) rest))
            (sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆ Fbody) m' ∧
          (fv = 0#64 → lh' = lh ∧ lctxN' = lctxN) ∧
          (fv ≠ 0#64 →
            let fid := LkName.num pfxNm ngIdx.toNat
            ngIdx' = ngIdx + 1#64 ∧
            LiveExprIn H' fv (.fvar fid) ∧ lctxN' = lh' :: lctxN ∧
            v2FvarInLctx H' lctxN' fid ∧ v2ObsLctxFvarTy H' lctxN' fid domE ∧
            (∀ fid' ty', v2ObsLctxFvarTy H lctxN fid' ty' → fid' ≠ fid) ∧
            vLCtxFreshFVar Δ fid ∧ v2ObsLctxFvarOk H' lctxN' lh' (Δ.pushLam (some fid) A) ∧
            v2IndSemS1LctxInv itTy H' lctxN' ∧ v2ObsTdNgenFresh pfxNm H' lctxN' td)) m := by
  have hMk := v2Obs_mkLocalForExact_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  obtain ⟨hrtNe, hCtxNe, hLctxNe, hEnv, hTc, hAr, hNg, hLctxC, hInv, hSp, hFr, hm⟩ := hPre
  let Rbody := bagAdd td.bag (bagAdd envData.bag rest)
  have hInvEq : bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rbody) =
      bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) := by
    funext q; simp only [Rbody, bagAdd]; omega
  let Frest := td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw ⋆
    cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ Fbody
  have hFr' : LkExtFramed ext (cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
      sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ Frest) := fun q c hq mx hmx =>
    hFr q c hq mx (by unfold v2IndTcSliceMem v2IndTcOuterMem; dsimp only [Frest] at hmx; fperm hmx)
  have hm' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
      sfLocalCtxMem (st + 168#64) lh ln pool ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆
      Frest) m := by
    unfold v2IndTcSliceMem v2IndTcOuterMem at hm; dsimp only [Frest]; fperm hm
  refine v2Obs_call1_of_has hMk ⟨rt, lh, ln, pool, ngPfx, ngIdx, H, ext, Rbody, lctxN, pfxNm, un,
    domE, bdE, bi, Frest, hLctxNe, hst192, hngLe, hLctxC, hPfx, hFrAt, hNdLctx, hPi, hPiR,
    hInvEq ▸ hInv, hFr', hm',
    fun fv lh' ln' ngIdx' H' lctxN' m' hle hng' hLctxC' hFrAt' hNdLctx' hInv2 hfv0 hfvNe hm2 => ?_⟩
  have hle' : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H H' := hInvEq ▸ hle
  have hInv2' : v2HeapInv H' (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) := by
    have hEq : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh')
        (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) rest)))) =
        bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr lh')
          (bagAdd (v2BagOfOptPtr ngPfx) Rbody)) := by
      funext q; simp only [Rbody, bagAdd]; omega
    exact hEq ▸ hInv2
  have hEnv' : sfSafeEnvInv (H', ext) envRaw envData :=
    sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
      (lkDecodePreservesOn_of_heapLeOn
        (hle'.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
        fun _ _ _ h => h) hInv2'.1.1
  have hTc' : sfSafeTcInv (H', ext) stRaw envRaw td :=
    sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc
      (lkDecodePreservesOn_of_heapLeOn
        (hle'.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
        fun _ _ _ h => h)
  have hAr' : v2EnvRecArityOk (H', ext) envData :=
    v2_pos_envRecArityOk_mono (R := bagEmpty) hEnv hAr hInv2'.1.1
      (hle'.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega) hp)
  have hSp' : v2ExtFramedSplit ext 0#64 stRaw envRaw envData td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' te
        (sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆ Fbody)) :=
    v2Obs_extSplit_dom_eq hSp fun q mx hmx h1 =>
      v2Obs_cell64_dom_eq (st + 168#64) lh lh'
        (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
          cell64 (st + 176#64) ln' ⋆ cell64 (st + 184#64) pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
          sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆ Fbody) mx
        (by unfold v2IndTcOuterMem sfLocalCtxMem at hmx
            rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
              show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
              show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hmx; fperm hmx)
        fun mA hmA =>
        v2Obs_cell64_dom_eq (st + 176#64) ln ln'
          (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
            cell64 (st + 168#64) lh ⋆ cell64 (st + 184#64) pool ⋆
            sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
            sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆ Fbody) mA (by fperm hmA) fun mB hmB =>
          v2Obs_cell64_dom_eq (st + 200#64) ngIdx ngIdx'
            (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
              cell64 (st + 168#64) lh ⋆ cell64 (st + 176#64) ln ⋆ cell64 (st + 184#64) pool ⋆
              sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
              cell64 (st + 192#64) ngPfx ⋆ Fbody) mB
            (by unfold sfNameGenMem at hmB
                rw [BitVec.add_assoc st 192#64 8#64,
                  show (192#64 : BitVec 64) + 8#64 = 200#64 by decide] at hmB; fperm hmB)
            fun mC hmC => h1 mC (by
              unfold v2IndTcOuterMem sfLocalCtxMem sfNameGenMem
              rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                BitVec.add_assoc st 192#64 8#64,
                show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                show (168#64 : BitVec 64) + 16#64 = 184#64 by decide,
                show (192#64 : BitVec 64) + 8#64 = 200#64 by decide]; fperm hmC)
  have hm2' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh' ln' te H' ext envData td
        (sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆ Fbody)) m' := by
    have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H) (HB := H'))
      (by dsimp only [Frest] at hm2; fperm hm2 : (td.mem (H, ext) stRaw rt pool envRaw ⋆ _) m')
    have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H) (HB := H'))
      (by fperm h1 : (envData.mem (H, ext) envRaw ⋆ _) m')
    unfold v2IndTcSliceMem v2IndTcOuterMem; fperm h2
  have hPre' : v2IndTcPre st rt pool envRaw stRaw lh' ln' te H' ext envData td lctxN'
      (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) rest))
      (sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆ Fbody) m' :=
    ⟨hrtNe, hCtxNe, hLctxNe, hEnv', hTc', hAr', hNg, hLctxC', hInv2', hSp',
     fun q c hq mx hmx => v2ExtFramed_of_split (H := H') (rt := rt) (pool := pool)
       hSp' q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm2'⟩
  refine ⟨H', lh', ln', ngIdx', lctxN', hle', hng', hFrAt', hNdLctx', hPre', hfv0, fun hne => ?_⟩
  obtain ⟨hNgEq, hfvL, hlctxEq, hFvMem, hTyDom, hFreshDom⟩ := hfvNe hne
  let fid := LkName.num pfxNm ngIdx.toNat
  have hLhR : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) lh := fun hne1 =>
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (s1c_lctx_lh_reach hLctxC hne1)
  have hFreshΔ : vLCtxFreshFVar Δ fid := fun entry hMem hEq => by
    obtain ⟨tyE, hOldTy⟩ := hLctxOk.2 entry hMem fid hEq
    exact hFreshDom fid tyE hOldTy rfl
  have hOk' : v2ObsLctxFvarOk H' lctxN' lh' (Δ.pushLam (some fid) A) := by
    refine ⟨hLctxC', fun entry hMem fid0 hEq => ?_⟩
    rcases List.mem_cons.mp hMem with rfl | htl
    · dsimp only at hEq; injection hEq with hEq'; subst hEq'; exact ⟨domE, hTyDom⟩
    · obtain ⟨ty0, hOldTy0⟩ := hLctxOk.2 entry htl fid0 hEq
      have hTyOld' := v2ObsLctxFvarTy_mono hle' hLctxC hLhR hOldTy0
      rcases hTyOld' with ⟨p, dp, np, ip, fp, up, tp, idx, un0, bi0, hpM, h1, h2, h3, h4, h5, h6⟩
      exact ⟨ty0, p, dp, np, ip, fp, up, tp, idx, un0, bi0,
        hlctxEq ▸ List.mem_cons_of_mem _ hpM, h1, h2, h3, h4, h5, h6⟩
  have hCd' := s1c_lctxInv_of_mkLocalFor hle' hInv2'.1.1 hLctxC hLhR hFrAt hCd hDomNl hDomLc
    hDomNlit hDomFd hlctxEq hTyDom
  have hTdNg' : v2ObsTdNgenFresh pfxNm H' lctxN' td :=
    v2ObsWire_tdNgenFresh_push (R := bagAdd envData.bag (bagAdd (v2BagOfOptPtr ngPfx) rest))
      hLctxC hInv2'.1.1 hFrAt hlctxEq hTyDom
      (hle'.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega) hTdNg
  exact ⟨hNgEq, hfvL, hlctxEq, hFvMem, hTyDom, hFreshDom, hFreshΔ, hOk', hCd', hTdNg'⟩

/-! ## 4. Direct Open + Easy-WHNF Step (`0` TC Hyps, Preserving `v2ObsTdNgenFresh`) -/

/-- **Direct-Engine Pi-Body Open + WHNF Step (`v2IndSem_s1_loop_open_whnf_direct`, `0` TC hyps):**
steps `lk_ctor_get(cur, 2)` → `lk_expr_instantiate1(rt, bd, fv)` → optional `lk_dec(rt, fv)` →
`lk_dec(rt, cur)` → `lk_v2_ind_tc_whnf(st, inst)` (via `v2ObsWire_whnfEasy_ngPfx_of_canon`!) →
`lk_dec(rt, inst)`, threading BOTH CIC typing AND `v2ObsTdNgenFresh`! -/
theorem v2IndSem_s1_loop_open_whnf_direct
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st envRaw stRaw lh ln cur fv : BitVec 64} {te : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {pfxNm un fid : LkName} {domE bdE : LkExpr} {bi : LkBinderInfo}
    {Rrest : Bag} {lps : List LkName} {Δ : VLCtx} {domV bdV : VExpr}
    {F : Mem 64 → Prop} {m : Mem 64} (decFv : Bool)
    {kErr15 : Mem 64 → Prop} {kErrTe : BitVec 32 → Mem 64 → Prop}
    {kNext : BitVec 64 → Mem 64 → Prop}
    (hGet : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_ctor_get" lkCtorGetSpec)
    (hInst1 : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_expr_instantiate1" v2ExprInst1Spec)
    (hDec : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_dec" lkDecExtCoreSpec)
    (hPi : LiveExprIn H cur (.forallE un domE bdE bi))
    (hPiSort : v2ObsIsPiSort (.forallE un domE bdE bi) = true)
    (hCurLc : lkExprLC (.forallE un domE bdE bi)) (hCurNe : cur ≠ 0#64)
    (hTrBd : TrExprS env lkenv lps (Δ.pushLam none domV) bdE bdV)
    (hBdTy : ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      let v := fun j => us.getD j 0
      ∃ uB, HasTypeCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lps.length v
        (domV :: Δ.toVCtx) bdV (.sort uB))
    (hFvLive : LiveExprIn H fv (.fvar fid)) (hFvNe : fv ≠ 0#64)
    (hFvR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr cur)
        (if decFv then bagAdd (v2BagOfOptPtr fv) Rrest else Rrest)))))) fv)
    (hFresh : vLCtxFreshFVar Δ fid)
    (hTdNg : v2ObsTdNgenFresh pfxNm H lctxN td)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN
      (bagAdd (v2BagOfOptPtr cur) (if decFv then bagAdd (v2BagOfOptPtr fv) Rrest else Rrest))
      F m)
    (hOnErr15 : ∀ H3 m3,
      v2IndTcPre st rt pool envRaw stRaw lh ln te H3 ext envData td lctxN Rrest F m3 → kErr15 m3)
    (hOnErrTe : ∀ te' H5 ext4 td4 m5, te' ≠ 0#32 →
      v2IndTcPre st rt pool envRaw stRaw lh ln te' H5 ext4 envData td4 lctxN Rrest F m5 →
      kErrTe te' m5)
    (hOnOk : ∀ cur' te' H5 ext4 td4 m5,
      cur' ≠ 0#64 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) Rrest))))
        H H5 →
      LiveExprIn H5 cur' (bdE.instantiatePure 0 [.fvar fid] false) →
      lkExprLC (bdE.instantiatePure 0 [.fvar fid] false) →
      v2ObsIsPiSort (bdE.instantiatePure 0 [.fvar fid] false) = true →
      TrExprS env lkenv lps (Δ.pushLam (some fid) domV)
        (bdE.instantiatePure 0 [.fvar fid] false) bdV →
      (∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
        let v := fun j => us.getD j 0
        ∃ ty', HasTypeCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lps.length v
          (domV :: Δ.toVCtx) bdV ty') →
      v2ObsTdNgenFresh pfxNm H5 lctxN td4 →
      v2IndTcPre st rt pool envRaw stRaw lh ln te' H5 ext4 envData td4 lctxN
        (bagAdd (v2BagOfOptPtr cur') Rrest) F m5 →
      kNext cur' m5) :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m6 =>
      v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, fv, ()) (fun inst m7 =>
        let afterDec := fun m8 =>
          if inst = 0#64 then kErr15 m8
          else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ()) (fun cur' m9 =>
            v2Call Γc "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m10 =>
              if cur' = 0#64 then v2Rd32 (st + 164#64) (fun te' => kErrTe te') m10
              else kNext cur' m10) m9) m8
        if decFv then
          v2Call Γc "lk_dec" [i64, i64] [i32] (rt, fv, ()) (fun _ m7a =>
            v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ => afterDec) m7a) m7
        else
          v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ => afterDec) m7) m6) m := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hPre_ := hPre
  obtain ⟨hrtNe, hCtxNe, hLctxNe, _, _, _, _, hLctxC0, hInv, _, hFr, hm⟩ := hPre_
  rcases hPi with ⟨unP, domP, bdP, hcPi, _, _, hBdLive⟩
  have hLh : LkLiveHeapInv rt H m :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm) hInv.1.2.2.2.2.2.1
  have ⟨eBd, _, _, hGetBd⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi (k := 2) (by simp) (by simp)
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun bd m6 => bd = bdP ∧ m6 = m) hGet
    (hGetBd (by decide) m hLh (fun r m' => r.1 = bdP ∧ m' = m)
      (fun _ _ _ _ => False) ⟨rfl, rfl⟩)) fun bd m6 ⟨hbdEq, hm6Eq⟩ => ?_
  cases hbdEq; cases hm6Eq
  let R0 := bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
    (bagAdd (v2BagOfOptPtr cur) (if decFv then bagAdd (v2BagOfOptPtr fv) Rrest else Rrest))))
  have hBdR : HeapReach H (rcSupp R0) bdP :=
    TwoZoneReach.step (TwoZoneReach.root (by
      simp only [R0, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
      simp only [bagSingle, ↓reduceIte]; omega)) eBd
  refine v2Call1_mono (v2Obs_call1_of_has
    (k := fun inst m7 => ∃ H1, H ⊆_heap H1 ∧
      v2HeapInv H1 (if inst = 0#64 then R0 else rcAdd1 R0 inst) ∧
      (inst ≠ 0#64 → LiveExprIn H1 inst (bdE.instantiatePure 0 [.fvar fid] false)) ∧
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
       v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext envData td F) m7)
    hInst1
    ⟨H, ext, R0, bdE, .fvar fid, _, hInv, hFr, hBdLive, hBdR, hFvLive, hFvR, hm,
      fun inst H1 m7 hSub1 hInv1 hInstL hm7 => ⟨H1, hSub1, hInv1, hInstL, hm7⟩⟩)
    fun inst m7 ⟨H1, hSub1, hInv1, hInstL, hm7⟩ => ?_
  have hLe01 : LkHeapLeOn (HeapReach H (rcSupp R0)) H H1 := hSub1.anti fun _ _ => trivial
  have hAfterDecs : ∀ (H3 : LkHeapMap) (m8 : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr lh) Rrest))))) H H3 →
      v2HeapInv H3 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr inst) Rrest)))) →
      (inst ≠ 0#64 → LiveExprIn H3 inst (bdE.instantiatePure 0 [.fvar fid] false)) →
      (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆
       v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext envData td F) m8 →
      (if inst = 0#64 then kErr15 m8
       else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ()) (fun cur' m9 =>
         v2Call Γc "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m10 =>
           if cur' = 0#64 then v2Rd32 (st + 164#64) (fun te' => kErrTe te') m10
           else kNext cur' m10) m9) m8) := by
    intro H3 m8 hLe03 hInv3 hInst3 hm8
    by_cases hinst0 : inst = 0#64
    · rw [ite_eq_left hinst0]
      have hInv3' : v2HeapInv H3 (bagAdd td.bag (bagAdd envData.bag
          (bagAdd (v2BagOfOptPtr lh) Rrest))) := by
        subst hinst0
        have hEq : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) Rrest)) =
            bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr 0#64) Rrest))) := by
          funext q; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
        exact hEq ▸ hInv3
      exact hOnErr15 H3 m8 (v2Obs_tcPre_of_heapStep_s1 hPre
        (hLe03.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hInv3' hm8)
    · rw [ite_eq_right hinst0]
      have hPre3 : v2IndTcPre st rt pool envRaw stRaw lh ln te H3 ext envData td lctxN
          (bagAdd (v2BagOfOptPtr inst) Rrest) F m8 :=
        v2Obs_tcPre_of_heapStep_s1 hPre
          (hLe03.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hInv3 hm8
      have hbv : bdE.structLooseBVarRange ≤ 1 := by
        unfold lkExprLC LkExpr.structLooseBVarRange at hCurLc
        simp only [Nat.max_def] at hCurLc; split at hCurLc <;> omega
      have hInstLc : lkExprLC (bdE.instantiatePure 0 [.fvar fid] false) :=
        Nat.le_zero.mp (lc_of_open_fvar (off := 0) hbv)
      have hInstPiSort : v2ObsIsPiSort (bdE.instantiatePure 0 [.fvar fid] false) = true :=
        v2Obs_isPiSort_instPure hPiSort
      have hInstTr : TrExprS env lkenv lps (Δ.pushLam (some fid) domV)
          (bdE.instantiatePure 0 [.fvar fid] false) bdV :=
        trExprS_open_fvar hFresh hbv hTrBd
      have hInstR : HeapReach H3 (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr inst) Rrest)))) inst :=
        TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hinst0]
          simp only [bagSingle, ↓reduceIte]; omega)
      have hInstTy : ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
          let v := fun j => us.getD j 0
          ∃ A, HasTypeCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lps.length v
            (domV :: Δ.toVCtx) bdV A := fun us hlen hok => by
        obtain ⟨uB, huB⟩ := hBdTy us hlen hok; exact ⟨.sort uB, huB⟩
      have hTdNg3 : v2ObsTdNgenFresh pfxNm H3 lctxN td :=
        v2ObsWire_tdNgenFresh_mono (R := bagAdd envData.bag Rrest) hLctxC0
          (hLe03.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega) hTdNg
      refine ⟨_, v2ObsWire_whnfEasy_ngPfx_of_canon deps api hL2Sub ro rt pool hL1Le hB128 hPre3
        (hInst3 hinst0) hInstPiSort hInstR
        (fun cur' te' H4 ext4 td4 m9 hPost4 hNgEq4 hLeNg4 hcur0 hcurNe => ?_),
        fun _ _ h => h⟩
      dsimp only
      have hPre4 := v2Obs_tcPost_to_tcPre hrtNe hCtxNe hLctxNe hPost4
      have hPre4_ := hPre4
      obtain ⟨_, _, _, _, _, _, _, _, hInv4, _, hFr4, hm4⟩ := hPre4_
      have hInv4D : v2HeapInv H4 (rcAdd1 (bagAdd td4.bag (bagAdd envData.bag
          (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur') Rrest)))) inst) := by
        have hEq : rcAdd1 (bagAdd td4.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr cur') Rrest)))) inst =
            bagAdd td4.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr cur') (bagAdd (v2BagOfOptPtr inst) Rrest)))) := by
          funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hinst0]
          simp only [bagSingle]; split <;> omega
        exact hEq ▸ hInv4
      refine ⟨_, hDec (rt, inst, ()) m9 _ _ (v2HeapInv_dec hFr4 hInv4D hm4
        fun _ H5 m5 hle45 _ hInv5 hm5 => ?_), fun _ _ h => h⟩
      have hPre5 : v2IndTcPre st rt pool envRaw stRaw lh ln te' H5 ext4 envData td4 lctxN
          (bagAdd (v2BagOfOptPtr cur') Rrest) F m5 :=
        v2Obs_tcPre_of_heapStep_s1 hPre4
          (hle45.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hInv5 hm5
      by_cases hc'0 : cur' = 0#64
      · rw [ite_eq_left hc'0]
        have hteNe : te' ≠ 0#32 := hcur0 hc'0
        have hPre5' : v2IndTcPre st rt pool envRaw stRaw lh ln te' H5 ext4 envData td4 lctxN
            Rrest F m5 := by
          subst hc'0
          have hEq : bagAdd (v2BagOfOptPtr 0#64) Rrest = Rrest := by
            funext q; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
          exact hEq ▸ hPre5
        have hmTe : (cell (t := i32) (st + 164#64) te' ⋆
            (LkTwoZoneExtInv rt H5 LkPersistMap.empty ext4 ⋆
             td4.mem (H5, ext4) stRaw rt pool envRaw ⋆ envData.mem (H5, ext4) envRaw ⋆
             cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
             sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)) m5 := by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hm5'⟩ := hPre5'
          unfold v2IndTcSliceMem v2IndTcOuterMem at hm5'; fperm hm5'
        exact ⟨te', _, hmTe, hOnErrTe te' H5 ext4 td4 m5 hteNe hPre5'⟩
      · rw [ite_eq_right hc'0]
        obtain ⟨_, _, hCur'L4⟩ := hcurNe hc'0
        have hCur'R4 : HeapReach H4 (rcSupp (bagAdd td4.bag (bagAdd envData.bag
            (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur') Rrest))))) cur' :=
          TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc'0]
            simp only [bagSingle, ↓reduceIte]; omega)
        have hCur'L5 : LiveExprIn H5 cur' (bdE.instantiatePure 0 [.fvar fid] false) :=
          liveExprIn_mono_on hle45 (heapClosed_reach H4 _) hCur'R4 hCur'L4
        have hLe04 := s1c_leOn_trans hLe03 hPost4.1.2
          (R3 := bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) Rrest))
          (fun q => by simp only [bagAdd]; omega) (fun q => by simp only [bagAdd]; omega)
        have hLe05 := s1c_leOn_trans hLe04 hle45
          (R3 := bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) Rrest))
          (fun _ => Nat.le_refl _) (fun q => by simp only [bagAdd]; omega)
        have hLhR3 : lh ≠ 1#64 → HeapReach H3 (rcSupp (bagAdd envData.bag
            (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr inst) Rrest)))) lh := fun hne1 =>
          heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
            (s1c_lctx_lh_reach hPre3.2.2.2.2.2.2.2.1 hne1)
        have hTdNg4 : v2ObsTdNgenFresh pfxNm H4 lctxN td4 := by
          obtain ⟨hNotNum, hAll3, nm3, hNm3, hNe3⟩ := hTdNg3
          exact ⟨hNotNum,
            v2ObsWire_lctxAllFvarPfx_mono hPost4.1.2 hPre3.2.2.2.2.2.2.2.1 hLhR3 hAll3, nm3,
            hNgEq4 ▸ liveNameIn_mono_on hLeNg4 (heapClosed_reach H3 _)
              (TwoZoneReach.root (by simp only [rcSupp, bagSingle, ↓reduceIte]; omega)) hNm3, hNe3⟩
        have hTdNg5 : v2ObsTdNgenFresh pfxNm H5 lctxN td4 :=
          v2ObsWire_tdNgenFresh_mono (R := bagAdd envData.bag (bagAdd (v2BagOfOptPtr cur') Rrest))
            hPre4.2.2.2.2.2.2.2.1
            (hle45.anti fun _ => heapReach_mono_roots fun q hq => by
              simp only [rcSupp, bagAdd] at hq ⊢; omega) hTdNg4
        exact hOnOk cur' te' H5 ext4 td4 m5 hc'0 hLe05 hCur'L5 hInstLc hInstPiSort hInstTr
          hInstTy hTdNg5 hPre5
  cases decFv
  · simp only [Bool.false_eq_true, ↓reduceIte] at R0 hLe01 hInv1 ⊢
    have hInv1D : v2HeapInv H1 (rcAdd1 (bagAdd td.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr inst) Rrest)))) cur) := by
      have hEq : rcAdd1 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr inst) Rrest)))) cur =
          if inst = 0#64 then R0 else rcAdd1 R0 inst := by
        funext q; by_cases hi0 : inst = 0#64
        · subst hi0
          simp only [R0, Bool.false_eq_true, ↓reduceIte, rcAdd1, bagAdd, v2BagOfOptPtr, bagEmpty]
          rw [ite_eq_right hCurNe]; simp only [bagSingle]; split <;> omega
        · rw [ite_eq_right hi0]
          simp only [R0, Bool.false_eq_true, ↓reduceIte, rcAdd1, bagAdd, v2BagOfOptPtr]
          rw [ite_eq_right hi0, ite_eq_right hCurNe]; simp only [bagSingle]
          by_cases hqc : q = cur <;> by_cases hqi : q = inst <;>
            simp only [hqc, hqi, ↓reduceIte] <;> omega
      exact hEq ▸ hInv1
    refine ⟨_, hDec (rt, cur, ()) m7 _ _ (v2HeapInv_dec hFr hInv1D hm7
      fun _ H3 m8 hle13 _ hInv3 hm8 => ?_), fun _ _ h => h⟩
    have hLe03 := s1c_leOn_trans hLe01 hle13
      (R3 := bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) Rrest)))
      (fun q => by simp only [R0, Bool.false_eq_true, ↓reduceIte, bagAdd]; omega)
      (fun q => by simp only [bagAdd]; omega)
    exact hAfterDecs H3 m8 hLe03 hInv3 (fun hne =>
      liveExprIn_mono_on hle13 (heapClosed_reach H1 _) (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle, ↓reduceIte]; omega))
        (hInstL hne)) hm8
  · simp only [↓reduceIte] at R0 hLe01 hInv1 ⊢
    have hInv1F : v2HeapInv H1 (rcAdd1 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr inst) Rrest))))) fv) := by
      have hEq : rcAdd1 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr inst) Rrest))))) fv =
          if inst = 0#64 then R0 else rcAdd1 R0 inst := by
        funext q; by_cases hi0 : inst = 0#64
        · subst hi0
          simp only [R0, ↓reduceIte, rcAdd1, bagAdd, v2BagOfOptPtr, bagEmpty]
          rw [ite_eq_right hFvNe]; simp only [bagSingle]; split <;> omega
        · rw [ite_eq_right hi0]
          simp only [R0, ↓reduceIte, rcAdd1, bagAdd, v2BagOfOptPtr]
          rw [ite_eq_right hi0, ite_eq_right hFvNe]; simp only [bagSingle]
          by_cases hqf : q = fv <;> by_cases hqi : q = inst <;>
            simp only [hqf, hqi, ↓reduceIte] <;> omega
      exact hEq ▸ hInv1
    refine ⟨_, hDec (rt, fv, ()) m7 _ _ (v2HeapInv_dec hFr hInv1F hm7
      fun _ H2 m7a hle12 _ hInv2 hm7a => ?_), fun _ _ h => h⟩
    have hInv2C : v2HeapInv H2 (rcAdd1 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr inst) Rrest)))) cur) := by
      have hEq : rcAdd1 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr inst) Rrest)))) cur =
          bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr inst) Rrest)))) := by
        funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle]
        split <;> omega
      exact hEq ▸ hInv2
    refine ⟨_, hDec (rt, cur, ()) m7a _ _ (v2HeapInv_dec hFr hInv2C hm7a
      fun _ H3 m8 hle23 _ hInv3 hm8 => ?_), fun _ _ h => h⟩
    have hLe02 := s1c_leOn_trans hLe01 hle12
      (R3 := bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) Rrest)))
      (fun q => by simp only [R0, ↓reduceIte, bagAdd]; omega)
      (fun q => by simp only [bagAdd]; omega)
    have hLe03 := s1c_leOn_trans hLe02 hle23
      (R3 := bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) Rrest)))
      (fun _ => Nat.le_refl _) (fun q => by simp only [bagAdd]; omega)
    have hInst2 : inst ≠ 0#64 → LiveExprIn H2 inst (bdE.instantiatePure 0 [.fvar fid] false) :=
      fun hne => liveExprIn_mono_on hle12 (heapClosed_reach H1 _) (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle, ↓reduceIte]; omega))
        (hInstL hne)
    exact hAfterDecs H3 m8 hLe03 hInv3 (fun hne =>
      liveExprIn_mono_on hle23 (heapClosed_reach H2 _) (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle, ↓reduceIte]; omega))
        (hInst2 hne)) hm8

end

/-! ## 5. Direct Stage-1 Tail & Finish (`v2Stage1CheckOkCastB ∧ V2IndObsWireSt1`) -/

private theorem s1c_wire_transfer_of_finish {rt pool st envRaw stRaw lhF : BitVec 64}
    {lkenv : LkEnv} {lkIt : LkInductiveType} {H14 : LkHeapMap} {ext2 : AllocMap}
    {envData : LkDecodeEnvData} {td2 : LkDecodeTcStateData} {lctxNSav : List (BitVec 64)}
    {ngPfx : BitVec 64} {R_own : Bag} {R_m : Mem 64 → Prop} {m15 : Mem 64}
    (hInv14 : v2HeapInv H14 (bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF)
      R_own))))
    (hEnv14 : sfSafeEnvInv (H14, ext2) envRaw envData)
    (hLctx14 : LiveLctxChainMemSafe H14 lctxNSav lhF)
    (hSlot14 : v2ObsEnvSlotsMatch H14 envData lkenv)
    (hMeta : v2ObsEnvMetaMatch envData lkenv)
    (hCd14 : v2IndSemS1LctxInv lkIt.type H14 lctxNSav)
    (hVer : td2.envVer = lkTcEnvVerTag envRaw envData.ver)
    (hPfxKf14 : LiveNameIn H14 ngPfx lkKernelFreshName)
    (hTdNg14 : v2ObsTdNgenFresh lkKernelFreshName H14 lctxNSav td2)
    (hm15 : (LkTwoZoneExtInv rt H14 LkPersistMap.empty ext2 ⋆
      td2.mem (H14, ext2) stRaw rt pool envRaw ⋆ envData.mem (H14, ext2) envRaw ⋆
      cell64 (st + 16#64) envRaw ⋆ cell64 (st + 168#64) lhF ⋆
      cell64 (st + 192#64) ngPfx ⋆ cell64 (st + 4912#64) stRaw ⋆ R_m) m15) :
    (∀ envRaw' stRaw' lh' H' ext' ed' (td' : LkDecodeTcStateData) lctxN' R_c R_e R_t,
      (cell64 (st + 16#64) envRaw' ⋆ cell64 (st + 168#64) lh' ⋆
       cell64 (st + 4912#64) stRaw' ⋆ R_c) m15 →
      LkLiveHeapInv rt H' m15 → sfSafeEnvInv (H', ext') envRaw' ed' →
      LiveLctxChainMemSafe H' lctxN' lh' →
      (ed'.mem (H', ext') envRaw' ⋆ R_e) m15 →
      (td'.mem (H', ext') stRaw' rt pool envRaw' ⋆ R_t) m15 →
      v2ObsEnvSlotsMatch H' ed' lkenv ∧ v2ObsLctxAllCdeclNoLet H' lctxN' ∧
      td'.envVer = lkTcEnvVerTag envRaw' ed'.ver ∧ v2ObsEnvMetaMatch ed' lkenv ∧
      v2ObsLctxAllForallDom lkIt.type H' lctxN') ∧
    (∀ envRaw' stRaw' lh' ngPfx' H' ext' td' lctxN' R_c R_t,
      (cell64 (st + 16#64) envRaw' ⋆ cell64 (st + 168#64) lh' ⋆
       cell64 (st + 192#64) ngPfx' ⋆ cell64 (st + 4912#64) stRaw' ⋆ R_c) m15 →
      LkLiveHeapInv rt H' m15 → sfSafeTcInv (H', ext') stRaw' envRaw' td' →
      LiveLctxChainMemSafe H' lctxN' lh' →
      (td'.mem (H', ext') stRaw' rt pool envRaw' ⋆ R_t) m15 →
      (∀ pfxNm, LiveNameIn H' ngPfx' pfxNm → pfxNm = lkKernelFreshName) ∧
      v2ObsTdNgenFresh lkKernelFreshName H' lctxN' td') := by
  have hLh14 : LkLiveHeapInv rt H14 m15 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm15) hInv14.1.2.2.2.2.2.1
  have hmEd14 : ∃ Re, (envData.mem (H14, ext2) envRaw ⋆ Re) m15 := ⟨_, by fperm hm15⟩
  have hmTd14 : ∃ Rt, (td2.mem (H14, ext2) stRaw rt pool envRaw ⋆ Rt) m15 := ⟨_, by fperm hm15⟩
  obtain ⟨_, hmEd14⟩ := hmEd14; obtain ⟨_, hmTd14⟩ := hmTd14
  refine ⟨?_, ?_⟩
  · intro envRaw' stRaw' lh' H' ext' ed' td' lctxN' R_c R_e R_t hCell hLh' hEnv' hLc' hEd' hTd'
    have hEqEnv : envRaw' = envRaw := Option.some.inj
      ((loadVal_cell64 (by fperm hCell)).symm.trans (loadVal_cell64 (by fperm hm15)))
    have hEqLh : lh' = lhF := Option.some.inj
      ((loadVal_cell64 (by fperm hCell)).symm.trans (loadVal_cell64 (by fperm hm15)))
    have hEqSt : stRaw' = stRaw := Option.some.inj
      ((loadVal_cell64 (by fperm hCell)).symm.trans (loadVal_cell64 (by fperm hm15)))
    subst envRaw'; subst lh'; subst stRaw'
    have hEdEq := v2ObsWire_mem_envData_eq hEnv14 hEnv' hmEd14 hEd'
    have ⟨hQi, hTl⟩ := v2ObsWire_mem_envMeta_eq hEnv14 hEnv' hmEd14 hEd'
    have hTdEq := v2ObsWire_mem_tdEnvVer_eq hmTd14 hTd'
    exact ⟨v2ObsWire_mem_envSlotsMatch_transfer hLh14 hLh' hEnv14 hEnv' hmEd14 hEd' hSlot14,
      (v2ObsWire_mem_lctxAllCdeclNoLet_transfer hLh14 hLh' hLctx14 hLc' hCd14.1).2,
      by rw [← hTdEq, ← hEdEq.2.2.1]; exact hVer,
      by unfold v2ObsEnvMetaMatch; rw [← hQi, ← hTl]; exact hMeta,
      (v2ObsWire_mem_lctxAllForallDom_transfer hLh14 hLh' hLctx14 hLc' hCd14.2).2⟩
  · intro envRaw' stRaw' lh' ngPfx' H' ext' td' lctxN' R_c R_t hCell hLh' hTc' hLc' hTd'
    have hEqEnv : envRaw' = envRaw := Option.some.inj
      ((loadVal_cell64 (by fperm hCell)).symm.trans (loadVal_cell64 (by fperm hm15)))
    have hEqLh : lh' = lhF := Option.some.inj
      ((loadVal_cell64 (by fperm hCell)).symm.trans (loadVal_cell64 (by fperm hm15)))
    have hEqNg : ngPfx' = ngPfx := Option.some.inj
      ((loadVal_cell64 (by fperm hCell)).symm.trans (loadVal_cell64 (by fperm hm15)))
    have hEqSt : stRaw' = stRaw := Option.some.inj
      ((loadVal_cell64 (by fperm hCell)).symm.trans (loadVal_cell64 (by fperm hm15)))
    subst envRaw'; subst lh'; subst ngPfx'; subst stRaw'
    exact ⟨fun pfxNm' hNm' => v2ObsWire_liveHeapInv_name_det hLh' hLh14 hNm' hPfxKf14,
      v2ObsWire_mem_tdNgenFresh_transfer hLh14 hLh' hTc' hLctx14 hLc' hmTd14 hTd' hTdNg14⟩

private theorem s1c_finish_wire_ok {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx ngIdx :
      BitVec 64}
    {lhF lnF lvls rnm rlP nidx : BitVec 64}
    {nz isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 te2 : BitVec 32}
    {par ta seen0 added0 idx0 min0 : List (BitVec 64)} {H H5 H10 : LkHeapMap} {ext2 : AllocMap}
    {envData : LkDecodeEnvData} {td2 : LkDecodeTcStateData} {lctxNSav : List (BitVec 64)}
    {parFids : List LkName} {Δpar : VLCtx}
    {rest : Bag} {lps : List LkName} {lkIt : LkInductiveType}
    {uE : LkLevel} {resLvl : VLevel} {params indices : List VExpr}
    {F : Mem 64 → Prop} {m m10 : Mem 64} {Γc : Env}
    (hInc : Γc.Has "lk_inc" lkIncSpec)
    (hMkConst : Γc.Has "lk_expr_mk_const" v2ExprMkConstSpec)
    (hLpsNd : lps.Nodup) (hPiSort : v2ObsIsPiSort lkIt.type = true)
    (hMetaSt0 : v2ObsCtorFieldsClean lkenv lkIt = true ∧ v2ObsEnvNoLet lkenv ∧
      v2ObsExprNoLet lkIt.type = true ∧
      (v2ObsExprNoLit lkIt.type = true ∧ ∀ c ∈ lkIt.ctors, v2ObsExprNoLit c.type = true))
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64)
    (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hncEq : nctors.toNat = lkIt.ctors.length)
    (hncLe : lkIt.ctors.length ≤ 64) (hniLe : nidx.toNat ≤ 16)
    (hparL : par.length = 16) (htaL : ta.length = 32)
    (hseenL : seen0.length = 64) (haddL : added0.length = 68)
    (hidxL : idx0.length = 16) (hminL : min0.length = 64)
    (hngLe : ngIdx.toNat + 5000000 ≤ 0xFFFFFFFF)
    (hFr1 : lkenv.find? lkIt.name = none)
    (hFr2 : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none)
    (hHook : V2IndObsHookGuard env lkenv lps nparams.toNat lkIt)
    (hParLen : nparams.toNat = params.length) (hIdxLen : nidx.toNat = indices.length)
    (hParFidsLen : parFids.length = nparams.toNat)
    (hΔparCtx : Δpar.toVCtx = params.reverse)
    (hΔparLu : ∀ k (_hk : k < nparams.toNat) (hkf : k < parFids.length),
      Δpar.lookupFVar (parFids[k]'hkf) = some (.bvar (nparams.toNat - 1 - k)))
    (hΔparLam : ∀ entry ∈ Δpar.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False)
    (hResWf : resLvl.WF lps.length) (hResTr : lkLevelToVLevel lps uE = some resLvl)
    (hResBAll : ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      resLvl.eval (fun j => us.getD j 0) ≤ 8)
    (hNzSound : nz ≠ 0#32 → resLvl.IsNotZero)
    (hIndTr : TrExprS env lkenv lps .empty lkIt.type
      (VExpr.foralls (params ++ indices) (.sort resLvl)))
    (hTeleAll : ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      let v := fun j => us.getD j 0
      V2IndObsTeleWFCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lps.length v []
        params ∧
      V2IndObsTeleWFCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lps.length v
        params.reverse indices)
    (hSavLctx : LiveLctxChainMemSafe H lctxNSav lhF)
    (hParFvars : ∀ k (_hk : k < nparams.toNat) (hkl : k < par.length) (hkf : k < parFids.length),
      LiveExprIn H (par[k]'hkl) (.fvar (parFids[k]'hkf)) ∧
      v2FvarInLctx H lctxNSav (parFids[k]'hkf))
    (hParLctx : V2IndObsParLctxOk env lkenv lps params H lctxNSav par)
    (hFreshAt : v2ObsLctxFreshAt lkKernelFreshName ngIdx H lctxNSav)
    (hLctxNd : v2ObsLctxNoDup H lctxNSav)
    (hLps : LiveLpsIn H lparams lps)
    (hIndT : LkInductiveType.Realizes H LkPersistMap.empty lkIt indType)
    (hIndNm : LiveNameIn H indName lkIt.name)
    (hOrig : LiveExprIn H origTy lkIt.type)
    (hCtors : LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty)
      lkIt.ctors ctors)
    (hPfx : LiveNameIn H ngPfx lkKernelFreshName)
    (hRnm : LiveNameIn H rnm (LkName.str lkIt.name "rec".toUTF8.toList)) (hRnmNe : rnm ≠ 0#64)
    (hLvls : LiveLevelsIn H lvls (lps.map LkLevel.param)) (hLvlsNe : lvls ≠ 0#64)
    (hRlLive5 : LiveLevelIn H5 rlP uE)
    (hRkeepReach : let Rk := bagAdd (v2BagOfOptPtr ngPfx) rest
      HeapReach H (rcSupp Rk) lparams ∧ HeapReach H (rcSupp Rk) indType ∧
      HeapReach H (rcSupp Rk) indName ∧ HeapReach H (rcSupp Rk) origTy ∧
      HeapReach H (rcSupp Rk) ctors)
    (hAlH : ∃ ext0 R0 F0, sfSafeEnvInv (H, ext0) envRaw envData ∧
      v2HeapInv H (bagAdd envData.bag R0) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext0 ⋆ envData.mem (H, ext0) envRaw ⋆ F0) m ∧
      V2IndObsEnvTableAligned m envData lkenv)
    (hSlot10 : v2ObsEnvSlotsMatch H10 envData lkenv) (hMeta : v2ObsEnvMetaMatch envData lkenv)
    (hCd10 : v2IndSemS1LctxInv lkIt.type H10 lctxNSav)
    (hVer : td2.envVer = lkTcEnvVerTag envRaw envData.ver)
    (hTdNg10 : v2ObsTdNgenFresh lkKernelFreshName H10 lctxNSav td2)
    (hLe010 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF)
        (bagAdd (v2BagOfArrPrefix nparams.toNat par)
          (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
            (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))) H H10)
    (hLe510 : LkHeapLeOn (HeapReach H5 (rcSupp (bagAdd (v2BagOfOptPtr rlP)
        (bagAdd (v2BagOfArrPrefix nparams.toNat par)
          (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
            (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) H5 H10)
    (hPre10 : v2IndTcPre st rt pool envRaw stRaw lhF lnF te2 H10 ext2 envData td2 lctxNSav
        (bagAdd (v2BagOfOptPtr rlP)
          (bagAdd (v2BagOfArrPrefix nparams.toNat par)
            (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
              (bagAdd (v2BagOfOptPtr ngPfx) rest)))))
        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
          (v2CtExtraMem st lparams origTy lvls rlP rnm nz nparams
            (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
             cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
             cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
             cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
             cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
             v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F)))
        m10) :
    v2IndCheckTypeFinish Γc st rt nidx 0#32
      (v2IndSemS1DirectPost budSub env lkenv rt pool st lps lkIt) m10 := by
  let Rown := bagAdd (v2BagOfArrPrefix nparams.toNat par)
    (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))
  let Frest := cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
    cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
    cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
    cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
    cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
    v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
  let Ftail (icV niV : BitVec 64) :=
    v2IndPosExtraMem st pool nparams indName icV ngPfx ngIdx niV par ta
      (v2CtExtraMem st lparams origTy lvls rlP rnm nz nparams Frest)
  obtain ⟨hrt10, hCtx10, hLctx10, hEnv10, hTc10, hAr10, hNg10, hLctxC10, hInv10, hSp10, hFr10,
    hm10⟩ := hPre10
  unfold v2IndCheckTypeFinish; rw [ite_eq_right (by decide : ¬ ((0#32 : BitVec 32) ≠ 0#32))]
  have hm10Ni : (cell64 (st + 216#64) 0#64 ⋆
      (LkTwoZoneExtInv rt H10 LkPersistMap.empty ext2 ⋆ td2.mem (H10, ext2) stRaw rt pool envRaw ⋆
       envData.mem (H10, ext2) envRaw ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
       cell (t := i32) (st + 164#64) te2 ⋆ sfLocalCtxMem (st + 168#64) lhF lnF pool ⋆
       sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
       cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
       sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ array64 (st + 272#64) par ⋆
       array64 (st + 2096#64) ta ⋆
       v2CtExtraMem st lparams origTy lvls rlP rnm nz nparams Frest)) m10 := by
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm10; fperm hm10
  refine ⟨0#64, _, hm10Ni, fun m11 hm11 => ?_⟩
  refine ⟨indName, _, by fperm hm11, ?_⟩
  dsimp only
  have hSp11 : v2ExtFramedSplit ext2 0#64 stRaw envRaw envData td2
      (v2IndTcOuterMem st rt pool envRaw stRaw lhF lnF te2 (Ftail 0#64 nidx)) :=
    v2Obs_extSplit_dom_eq hSp10 fun q mx hmx h1 =>
      v2Obs_cell64_dom_eq (st + 216#64) 0#64 nidx
        (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te2 ⋆
          sfLocalCtxMem (st + 168#64) lhF lnF pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
          cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
          sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ array64 (st + 272#64) par ⋆
          array64 (st + 2096#64) ta ⋆ v2CtExtraMem st lparams origTy lvls rlP rnm nz nparams Frest)
        mx (by unfold Ftail v2IndTcOuterMem v2IndPosExtraMem at hmx; fperm hmx)
        fun m0 hm0 => h1 m0 (by unfold v2IndTcOuterMem v2IndPosExtraMem; fperm hm0)
  have hFr11 : LkExtFramed ext2 (v2IndTcSliceMem st rt pool envRaw stRaw lhF lnF te2 H10
      ext2 envData td2 (Ftail 0#64 nidx)) :=
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H10) (rt := rt) (pool := pool)
      hSp11 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx)
  have hRkSub : ∀ p, HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) p →
      HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF) Rown))) p :=
    fun _ hp => heapReach_mono_roots
      (fun q hq => by simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega) hp
  have hInm10 : LiveNameIn H10 indName lkIt.name :=
    liveNameIn_mono_on hLe010 (heapClosed_reach H _) (hRkSub _ hRkeepReach.2.2.1) hIndNm
  have hLvls10 : LiveLevelsIn H10 lvls (lps.map LkLevel.param) :=
    v2Obs_listRealizes_monoOn_s1 (P := fun H p u => LiveLevelIn H u p)
      hLe010 (heapClosed_reach H _)
      (fun _ _ hS hl => liveLevelIn_mono_on hLe010 (heapClosed_reach H _) hS hl)
      (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLvlsNe]
        simp only [bagSingle, ↓reduceIte]; omega)) hLvls
  have hm11Tz : (LkTwoZoneExtInv rt H10 LkPersistMap.empty ext2 ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lhF lnF te2 H10 ext2 envData td2
        (Ftail 0#64 nidx)) m11 := by
    unfold Ftail v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; fperm hm11
  have hInmR10 : HeapReach H10 (rcSupp (bagAdd td2.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lhF) (bagAdd (v2BagOfOptPtr rlP) Rown))))) indName :=
    heapReach_mono_roots (fun q hq => by simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe010
        (fun _ hq => TwoZoneReach.root hq) indName (hRkSub _ hRkeepReach.2.2.1))
  refine v2Call_mono (v2Obs_call0_of_has hInc
    (v2HeapInv_inc hInv10 (v2_liveName_liveObj hInm10) (Or.inr (Or.inr hInmR10)) hm11Tz
      (fun m12 hle11 hInv12 hm12 => And.intro hle11 (And.intro hInv12 hm12))))
    fun _ m12 ⟨hle11, hInv12, hm12⟩ => ?_
  have hle11On : LkHeapLeOn (HeapReach H10 (rcSupp (bagAdd td2.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lhF) (bagAdd (v2BagOfOptPtr rlP) Rown))))))
      H10 (H10.incAtN indName 1) := hle11.anti fun _ _ => trivial
  refine ⟨lvls, _, by
    unfold Ftail v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm12
    fperm hm12, ?_⟩
  dsimp only
  have hLvls12 : LiveLevelsIn (H10.incAtN indName 1) lvls (lps.map LkLevel.param) :=
    v2Obs_listRealizes_monoOn_s1 (P := fun H p u => LiveLevelIn H u p)
      hle11On (heapClosed_reach H10 _)
      (fun _ _ hS hl => liveLevelIn_mono_on hle11On (heapClosed_reach H10 _) hS hl)
      (TwoZoneReach.root (by
        simp only [Rown, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLvlsNe]
        simp only [bagSingle, ↓reduceIte]; omega)) hLvls10
  have hLvlsR12 : HeapReach (H10.incAtN indName 1) (rcSupp (rcAdd1 (bagAdd td2.bag
      (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF) (bagAdd (v2BagOfOptPtr rlP) Rown))))
      indName)) lvls :=
    TwoZoneReach.root (by
      simp only [Rown, rcSupp, rcAdd1, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLvlsNe]
      simp only [bagSingle, ↓reduceIte]; split <;> omega)
  refine v2Call_mono (v2Obs_call0_of_has hInc
    (v2HeapInv_inc hInv12 (v2_liveLevels_liveObj hLvls12).2 (Or.inr (Or.inr hLvlsR12)) hm12
      (fun m13 hle12 hInv13 hm13 => And.intro hle12 (And.intro hInv13 hm13))))
    fun _ m13 ⟨hle12, hInv13, hm13⟩ => ?_
  have hle12On : LkHeapLeOn (HeapReach (H10.incAtN indName 1) (rcSupp (rcAdd1 (bagAdd td2.bag
      (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF) (bagAdd (v2BagOfOptPtr rlP) Rown))))
      indName))) (H10.incAtN indName 1) ((H10.incAtN indName 1).incAtN lvls 1) :=
    hle12.anti fun _ _ => trivial
  have hm13Sp : (cell64 (st + 64#64) indName ⋆ cell64 (st + 96#64) lvls ⋆
      (LkTwoZoneExtInv rt ((H10.incAtN indName 1).incAtN lvls 1) LkPersistMap.empty ext2 ⋆
       td2.mem (H10, ext2) stRaw rt pool envRaw ⋆ envData.mem (H10, ext2) envRaw ⋆
       cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te2 ⋆
       sfLocalCtxMem (st + 168#64) lhF lnF pool ⋆
       sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
       cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 104#64) 0#64 ⋆
       sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ cell64 (st + 216#64) nidx ⋆
       array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
       cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆
       cell64 (st + 112#64) rlP ⋆ cell64 (st + 128#64) rnm ⋆
       cell (t := i32) (st + 136#64) nz ⋆ cell64 (st + 208#64) nparams ⋆ Frest)) m13 := by
    unfold Ftail v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm13; fperm hm13
  refine ⟨indName, _, by fperm hm13Sp, ⟨lvls, _, by fperm hm13Sp, ?_⟩⟩
  dsimp only
  have hLe1013 := LkHeapLeOn.trans hle11On
    (hle12On.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, rcAdd1] at hq ⊢; split <;> omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H10 _) hle11On
        (fun _ hq => TwoZoneReach.root hq) p hp))
  have hInm13 : LiveNameIn ((H10.incAtN indName 1).incAtN lvls 1) indName lkIt.name :=
    liveNameIn_mono_on hLe1013 (heapClosed_reach H10 _) hInmR10 hInm10
  have hLvls13 : LiveLevelsIn ((H10.incAtN indName 1).incAtN lvls 1) lvls
      (lps.map LkLevel.param) :=
    v2Obs_listRealizes_monoOn_s1 (P := fun H p u => LiveLevelIn H u p)
      hLe1013 (heapClosed_reach H10 _)
      (fun _ _ hS hl => liveLevelIn_mono_on hLe1013 (heapClosed_reach H10 _) hS hl)
      (TwoZoneReach.root (by
        simp only [Rown, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLvlsNe]
        simp only [bagSingle, ↓reduceIte]; omega)) hLvls10
  have hDep : ∀ u ∈ lps.map LkLevel.param, u.DepthBounded := fun u hu => by
    rcases List.mem_map.mp hu with ⟨_, _, rfl⟩
    simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]
  refine v2Call1_mono (v2Obs_call1_of_has
    (k := fun ic m14 => ∃ H14,
      LkHeapLeOn (HeapReach ((H10.incAtN indName 1).incAtN lvls 1)
        (rcSupp (bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF)
          (bagAdd (v2BagOfOptPtr rlP) Rown))))))
        ((H10.incAtN indName 1).incAtN lvls 1) H14 ∧
      v2HeapInv H14 (if ic = 0#64 then
        bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF)
          (bagAdd (v2BagOfOptPtr rlP) Rown)))
        else rcAdd1 (bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF)
          (bagAdd (v2BagOfOptPtr rlP) Rown)))) ic) ∧
      (ic ≠ 0#64 → LiveExprIn H14 ic (.const lkIt.name (lps.map LkLevel.param))) ∧
      (LkTwoZoneExtInv rt H14 LkPersistMap.empty ext2 ⋆
       v2IndTcSliceMem st rt pool envRaw stRaw lhF lnF te2 H10 ext2 envData td2
         (Ftail 0#64 nidx)) m14)
    hMkConst
    ⟨_, ext2, _, lkIt.name, lps.map LkLevel.param, _, hInv13, hFr11, hInm13, hLvls13,
      hDep, hm13, fun ic H14 m14 hle13 hInv14 hicL hm14 =>
        ⟨H14, hle13, hInv14, hicL, hm14⟩⟩)
    fun ic m14 ⟨H14, hle13, hInv14, hicL, hm14⟩ => ?_
  by_cases hic0 : ic = 0#64
  · rw [ite_eq_left hic0]; intro h0; exact absurd h0 (by decide)
  · rw [ite_eq_right hic0]
    have hm14Wr : (cell64 (st + 104#64) 0#64 ⋆
        (LkTwoZoneExtInv rt H14 LkPersistMap.empty ext2 ⋆ td2.mem (H10, ext2) stRaw rt pool envRaw ⋆
         envData.mem (H10, ext2) envRaw ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
         cell (t := i32) (st + 164#64) te2 ⋆ sfLocalCtxMem (st + 168#64) lhF lnF pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
         cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
         sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ cell64 (st + 216#64) nidx ⋆
         array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
         v2CtExtraMem st lparams origTy lvls rlP rnm nz nparams Frest)) m14 := by
      unfold Ftail v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm14; fperm hm14
    refine ⟨0#64, _, hm14Wr, fun m15 hm15 _ => ?_⟩
    have hLe1014 := LkHeapLeOn.trans hLe1013 (hle13.anti fun p hp =>
      heapReach_mono_leOn_sub (heapClosed_reach H10 _) hLe1013 (fun _ => TwoZoneReach.root) p hp)
    have hLe014 := LkHeapLeOn.trans hLe010 (hLe1014.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe010 (fun _ => TwoZoneReach.root) p hp))
    have hLe514 := LkHeapLeOn.trans hLe510 (hLe1014.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H5 _) hLe510 (fun _ => TwoZoneReach.root) p hp))
    have hInv14' : v2HeapInv H14 (bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF)
        (bagAdd (v2CtOwnedBag par nparams rnm rlP ic lvls ngPfx) rest)))) := by
      rw [ite_eq_right hic0] at hInv14
      have hEq : rcAdd1 (bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF)
          (bagAdd (v2BagOfOptPtr rlP) Rown)))) ic = bagAdd td2.bag (bagAdd envData.bag
          (bagAdd (v2BagOfOptPtr lhF)
            (bagAdd (v2CtOwnedBag par nparams rnm rlP ic lvls ngPfx) rest))) := by
        funext q; unfold v2CtOwnedBag; simp only [Rown, rcAdd1, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hic0]; simp only [bagSingle]; split <;> omega
      exact hEq ▸ hInv14
    have hPre15 : v2IndTcPre st rt pool envRaw stRaw lhF lnF te2 H14 ext2 envData td2 lctxNSav
        (bagAdd (v2CtOwnedBag par nparams rnm rlP ic lvls ngPfx) rest) (Ftail ic nidx) m15 := by
      have hP11 : v2IndTcPre st rt pool envRaw stRaw lhF lnF te2 H10 ext2 envData td2
          lctxNSav (bagAdd (v2BagOfOptPtr rlP) Rown) (Ftail 0#64 nidx) m11 :=
        ⟨hrt10, hCtx10, hLctx10, hEnv10, hTc10, hAr10, hNg10, hLctxC10, hInv10, hSp11, hFr11,
         hm11Tz⟩
      have hP14 := v2Obs_tcPre_of_heapStep_s1 hP11
        (hLe1014.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hInv14' hm14
      obtain ⟨hrt14, hCtx14, hLctx14, hEnv14, hTc14, hAr14, hNg14, hLctxC14, _, hSp14, _, _⟩ := hP14
      have hSp15 : v2ExtFramedSplit ext2 0#64 stRaw envRaw envData td2
          (v2IndTcOuterMem st rt pool envRaw stRaw lhF lnF te2 (Ftail ic nidx)) :=
        v2Obs_extSplit_dom_eq hSp14 fun q mx hmx h1 =>
          v2Obs_cell64_dom_eq (st + 104#64) 0#64 ic
            (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te2 ⋆
              sfLocalCtxMem (st + 168#64) lhF lnF pool ⋆
              sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
              cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
              sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ cell64 (st + 216#64) nidx ⋆
              array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
              v2CtExtraMem st lparams origTy lvls rlP rnm nz nparams Frest) mx
            (by unfold Ftail v2IndTcOuterMem v2IndPosExtraMem at hmx; fperm hmx)
            fun m0 hm0 => h1 m0 (by unfold Ftail v2IndTcOuterMem v2IndPosExtraMem; fperm hm0)
      have hm15' : (LkTwoZoneExtInv rt H14 LkPersistMap.empty ext2 ⋆
          v2IndTcSliceMem st rt pool envRaw stRaw lhF lnF te2 H14 ext2 envData td2
            (Ftail ic nidx)) m15 := by
        have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H10) (HB := H14))
          (by fperm hm15 : (td2.mem (H10, ext2) stRaw rt pool envRaw ⋆ _) m15)
        have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H10) (HB := H14))
          (by fperm h1 : (envData.mem (H10, ext2) envRaw ⋆ _) m15)
        unfold Ftail v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; fperm h2
      exact ⟨hrt14, hCtx14, hLctx14, hEnv14, hTc14, hAr14, hNg14, hLctxC14, hInv14', hSp15,
        fun q c hq mx hmx => v2ExtFramed_of_split (H := H14) (rt := rt) (pool := pool)
          hSp15 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm15'⟩
    let Rk0 := bagAdd (v2BagOfOptPtr ngPfx) rest
    have hRlNe : rlP ≠ 0#64 := (v2_liveLevel_liveObj hRlLive5).1
    have hLeRk0 : LkHeapLeOn (HeapReach H (rcSupp Rk0)) H H14 := hLe014.anti fun _ hp => hRkSub _ hp
    have hAl15 : V2IndObsEnvTableAligned m15 envData lkenv := by
      obtain ⟨ext0, R0, F0, hEnvA, hInvA, hmA, hAlA⟩ := hAlH
      obtain ⟨_, _, _, _, _, _, _, _, hInv14a, _, _, hm15a⟩ := hPre15
      have hLeEd : LkHeapLeOn (HeapReach H (rcSupp envData.bag)) H H14 :=
        hLe014.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega
      have hInv14Sw : v2HeapInv H14 (bagAdd envData.bag (bagAdd td2.bag (bagAdd (v2BagOfOptPtr lhF)
          (bagAdd (v2CtOwnedBag par nparams rnm rlP ic lvls ngPfx) rest)))) := by
        have hEq : bagAdd envData.bag (bagAdd td2.bag (bagAdd (v2BagOfOptPtr lhF)
            (bagAdd (v2CtOwnedBag par nparams rnm rlP ic lvls ngPfx) rest))) = bagAdd td2.bag
            (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF)
              (bagAdd (v2CtOwnedBag par nparams rnm rlP ic lvls ngPfx) rest))) := by
          funext q; simp only [bagAdd]; omega
        exact hEq ▸ hInv14a
      exact v2Obs_envTableAligned_of_leOn hEnvA hLeEd hInvA hInv14Sw hmA
        (by unfold v2IndTcSliceMem at hm15a; fperm hm15a) hAlA
    have hRkeepSub : ∀ q, rcSupp Rk0 q →
        rcSupp (bagAdd (v2BagOfOptPtr lhF)
          (bagAdd (v2CtOwnedBag par nparams rnm rlP ic lvls ngPfx) rest)) q := fun q hq => by
      unfold v2CtOwnedBag; simp only [Rk0, rcSupp, bagAdd] at hq ⊢; omega
    have hLhR0 : lhF ≠ 1#64 → HeapReach H (rcSupp (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr lhF) Rown))) lhF := fun hne =>
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (s1c_lctx_lh_reach hSavLctx hne)
    have hParFvars14 : ∀ k (hk : k < nparams.toNat) (hkl : k < par.length)
        (hkf : k < parFids.length),
        LiveExprIn H14 (par[k]'hkl) (.fvar (parFids[k]'hkf)) ∧
        v2FvarInLctx H14 lctxNSav (parFids[k]'hkf) := by
      intro k hk hkl hkf
      obtain ⟨hfv, hmem⟩ := hParFvars k hk hkl hkf
      have hpkNe : par[k]'hkl ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hfv).1
      have hpkR : HeapReach H (rcSupp (bagAdd envData.bag
          (bagAdd (v2BagOfOptPtr lhF) Rown))) (par[k]'hkl) :=
        TwoZoneReach.root (by
          have hpos := v2Obs_bagOfArrPrefix_pos hk hkl hpkNe
          simp only [Rown, rcSupp, bagAdd]; omega)
      exact ⟨liveExprIn_mono_on hLe014 (heapClosed_reach H _) hpkR hfv,
        v2FvarInLctx_mono hLe014 hSavLctx hLhR0 hmem⟩
    have hParLctx14 : V2IndObsParLctxOk env lkenv lps params H14 lctxNSav par :=
      v2Obs_parLctxOk_mono hLe014 hSavLctx hLhR0 (fun k hk hkl => by
        obtain ⟨hfv, _⟩ := hParFvars k (by omega) hkl (by omega)
        exact TwoZoneReach.root (by
          have hpos := v2Obs_bagOfArrPrefix_pos (n := nparams.toNat) (by omega) hkl
            (v2Obs_liveExpr_ctor_s1 hfv).1
          simp only [rcSupp, bagAdd]; omega)) hParLctx
    have hWf14 : LkHeapWf H14 := hPre15.2.2.2.2.2.2.2.2.1.1.1
    have hPfx14 : LiveNameIn H14 ngPfx lkKernelFreshName :=
      liveNameIn_mono_on hLe014 (heapClosed_reach H _) (TwoZoneReach.root (by
        have hne := v2_pos_liveName_ne_zero hPfx
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle, ↓reduceIte]; omega))
        hPfx
    have hLhR10 : lhF ≠ 1#64 → HeapReach H10 (rcSupp (bagAdd td2.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr lhF) (bagAdd (v2BagOfOptPtr rlP) Rown))))) lhF := fun hne =>
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (s1c_lctx_lh_reach hLctxC10 hne)
    have hSlot14 := v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr lhF)
      (bagAdd (v2BagOfOptPtr rlP) Rown)) hEnv10 hWf14
      (hLe1014.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega) hSlot10
    have hCd14 := v2IndSem_s1_lctxInv_mono hLe1014 hLctxC10 hLhR10 hCd10
    have hTdNg14 := v2ObsWire_tdNgenFresh_mono (R := bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr rlP) Rown)) hLctxC10
      (hLe1014.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega) hTdNg10
    have hWire := s1c_wire_transfer_of_finish hPre15.2.2.2.2.2.2.2.2.1 hPre15.2.2.2.1
      hPre15.2.2.2.2.2.2.2.1 hSlot14 hMeta hCd14 hVer hPfx14 hTdNg14
      (by have hm := hPre15.2.2.2.2.2.2.2.2.2.2.2
          unfold Ftail v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem sfCtxMem v2IndPosExtraMem
            sfNameGenMem at hm; fperm hm)
    refine ⟨params, indices, resLvl,
      ⟨v2Obs_okInd1_nonempty lps, hResWf, hFr1, hFr2, ⟨hHook.1, hHook.2.1⟩, fun us hlen hok =>
        ⟨hResBAll us hlen hok, (hTeleAll us hlen hok).1, (hTeleAll us hlen hok).2⟩⟩,
      ⟨hLpsNd, hPiSort, envRaw, stRaw, lparams, nparams, indType, indName, origTy, ctors, nctors,
       ngPfx, ngIdx, lhF, lnF, ic, nidx, lvls, rlP, rnm,
       nz, isImp0, isK0, hasPrj0, hasEta0, hasLE0, isRec0, te2, par, ta, seen0, added0, idx0, min0,
       H14, ext2, envData, td2, lctxNSav, lkKernelFreshName, uE, parFids, Δpar, rest, F,
       hst192, hst2352, hst2480, hnpLe, hParLen, hncEq, hncLe, hIdxLen, hniLe, hparL, htaL,
       hseenL, haddL, hidxL, hminL, hngLe, hParFidsLen, hΔparCtx, hΔparLu, hΔparLam,
       liveLpsIn_mono_on hLeRk0 (heapClosed_reach H _) hRkeepReach.1 hLps,
       heapReach_mono_roots hRkeepSub (heapReach_mono_leOn_sub (heapClosed_reach H _) hLeRk0
         (fun _ hq => TwoZoneReach.root hq) lparams hRkeepReach.1),
       v2Obs_indType_realizes_monoOn_s1 hLeRk0 (heapClosed_reach H _) hRkeepReach.2.1 hIndT,
       heapReach_mono_roots hRkeepSub (heapReach_mono_leOn_sub (heapClosed_reach H _) hLeRk0
         (fun _ hq => TwoZoneReach.root hq) indType hRkeepReach.2.1),
       liveNameIn_mono_on hLeRk0 (heapClosed_reach H _) hRkeepReach.2.2.1 hIndNm,
       heapReach_mono_roots hRkeepSub (heapReach_mono_leOn_sub (heapClosed_reach H _) hLeRk0
         (fun _ hq => TwoZoneReach.root hq) indName hRkeepReach.2.2.1),
       liveExprIn_mono_on hLeRk0 (heapClosed_reach H _) hRkeepReach.2.2.2.1 hOrig,
       heapReach_mono_roots hRkeepSub (heapReach_mono_leOn_sub (heapClosed_reach H _) hLeRk0
         (fun _ hq => TwoZoneReach.root hq) origTy hRkeepReach.2.2.2.1),
       v2Obs_listRealizes_monoOn_s1 (P := fun H => LkConstructor.Realizes H LkPersistMap.empty)
         hLeRk0 (heapClosed_reach H _)
         (fun _ _ hq => v2Obs_ctor_realizes_monoOn_s1 hLeRk0 (heapClosed_reach H _) hq)
         hRkeepReach.2.2.2.2 hCtors,
       heapReach_mono_roots hRkeepSub (heapReach_mono_leOn_sub (heapClosed_reach H _) hLeRk0
         (fun _ hq => TwoZoneReach.root hq) ctors hRkeepReach.2.2.2.2),
       hPfx14, hRnmNe,
       liveNameIn_mono_on hLe014 (heapClosed_reach H _) (TwoZoneReach.root (by
         simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hRnmNe, bagSingle, ↓reduceIte]
         omega)) hRnm,
       hLvlsNe,
       v2Obs_listRealizes_monoOn_s1 (P := fun H p u => LiveLevelIn H u p)
         hLe014 (heapClosed_reach H _)
         (fun _ _ hS hl => liveLevelIn_mono_on hLe014 (heapClosed_reach H _) hS hl)
         (TwoZoneReach.root (by
           simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hLvlsNe, bagSingle, ↓reduceIte]
           omega)) hLvls,
       hRlNe,
       liveLevelIn_mono_on hLe514 (heapClosed_reach H5 _) (TwoZoneReach.root (by
         simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hRlNe, bagSingle, ↓reduceIte]
         omega)) hRlLive5,
       TwoZoneReach.root (by
         unfold v2CtOwnedBag
         simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hRlNe, bagSingle, ↓reduceIte]
         omega),
       hResTr, hic0, hicL hic0, hParFvars14, hParLctx14,
       v2ObsLctxFreshAt_mono hLe014 hWf14 hSavLctx hLhR0 (Nat.le_refl _) hFreshAt,
       v2ObsLctxNoDup_mono hLe014 hWf14 hSavLctx hLhR0 hLctxNd,
       hNzSound, hIndTr, hPre15, hAl15, hHook⟩,
      hMetaSt0, hWire.1, hWire.2⟩

private theorem s1c_tail_restore_and_finish {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st envRaw stRaw lparams i indType indName origTy ctors nctors ngPfx ngIdx : BitVec 64}
    {lh ln sh sn lvls rnm rlP cur nidx : BitVec 64}
    {hs nz isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 te2 : BitVec 32}
    {par ta seen0 added0 idx0 min0 : List (BitVec 64)} {H H5 H9 : LkHeapMap} {ext2 : AllocMap}
    {envData : LkDecodeEnvData} {td2 : LkDecodeTcStateData} {lctxN lctxNSav : List (BitVec 64)}
    {parFids : List LkName} {Δpar : VLCtx} {rest : Bag} {lps : List LkName} {lkIt : LkInductiveType}
    {u0 : LkLevel} {resLvl : VLevel} {params indices : List VExpr}
    {F : Mem 64 → Prop} {m m8 m9 : Mem 64} {Γc : Env}
    (hInc : Γc.Has "lk_inc" lkIncSpec) (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hMkConst : Γc.Has "lk_expr_mk_const" v2ExprMkConstSpec)
    (hLpsNd : lps.Nodup) (hPiSort : v2ObsIsPiSort lkIt.type = true)
    (hMetaSt0 : v2ObsCtorFieldsClean lkenv lkIt = true ∧ v2ObsEnvNoLet lkenv ∧
      v2ObsExprNoLet lkIt.type = true ∧
      (v2ObsExprNoLit lkIt.type = true ∧ ∀ c ∈ lkIt.ctors, v2ObsExprNoLit c.type = true))
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64) (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpLe : i.toNat ≤ 16) (hncEq : nctors.toNat = lkIt.ctors.length)
    (hncLe : lkIt.ctors.length ≤ 64) (hniLe : nidx.toNat ≤ 16)
    (hparL : par.length = 16) (htaL : ta.length = 32) (hseenL : seen0.length = 64)
    (haddL : added0.length = 68) (hidxL : idx0.length = 16) (hminL : min0.length = 64)
    (hngLe : ngIdx.toNat + 5000000 ≤ 0xFFFFFFFF)
    (hFr1 : lkenv.find? lkIt.name = none)
    (hFr2 : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none)
    (hHook : V2IndObsHookGuard env lkenv lps i.toNat lkIt)
    (hParLen : i.toNat = params.length) (hIdxLen : nidx.toNat = indices.length)
    (hParFidsLen : parFids.length = i.toNat) (hΔparCtx : Δpar.toVCtx = params.reverse)
    (hΔparLu : ∀ k (_hk : k < i.toNat) (hkf : k < parFids.length),
      Δpar.lookupFVar (parFids[k]'hkf) = some (.bvar (i.toNat - 1 - k)))
    (hΔparLam : ∀ entry ∈ Δpar.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False)
    (hResWf : resLvl.WF lps.length) (huL : lkLevelToVLevel lps u0 = some resLvl)
    (hResBAll : ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      resLvl.eval (fun j => us.getD j 0) ≤ 8)
    (hNzSound : nz ≠ 0#32 → resLvl.IsNotZero)
    (hCurV0 : TrExprS env lkenv lps .empty lkIt.type
      (VExpr.foralls (params ++ indices) (.sort resLvl)))
    (hTeleAll : ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      let v := fun j => us.getD j 0
      V2IndObsTeleWFCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lps.length v []
        params ∧
      V2IndObsTeleWFCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lps.length v
        params.reverse indices)
    (hSavLctx : LiveLctxChainMemSafe H lctxNSav (if hs ≠ 0#32 then sh else lh))
    (hParFvars : ∀ k (_hk : k < i.toNat) (hkl : k < par.length) (hkf : k < parFids.length),
      LiveExprIn H (par[k]'hkl) (.fvar (parFids[k]'hkf)) ∧
      v2FvarInLctx H lctxNSav (parFids[k]'hkf))
    (hParLctx : V2IndObsParLctxOk env lkenv lps params H lctxNSav par)
    (hFreshAt : v2ObsLctxFreshAt lkKernelFreshName ngIdx H lctxNSav)
    (hLctxNd : v2ObsLctxNoDup H lctxNSav)
    (hLps : LiveLpsIn H lparams lps)
    (hIndT : LkInductiveType.Realizes H LkPersistMap.empty lkIt indType)
    (hIndNm : LiveNameIn H indName lkIt.name) (hOrig : LiveExprIn H origTy lkIt.type)
    (hCtors : LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty)
      lkIt.ctors ctors)
    (hPfx : LiveNameIn H ngPfx lkKernelFreshName)
    (hRnm : LiveNameIn H rnm (LkName.str lkIt.name "rec".toUTF8.toList)) (hRnmNe : rnm ≠ 0#64)
    (hLvls : LiveLevelsIn H lvls (lps.map LkLevel.param)) (hLvlsNe : lvls ≠ 0#64)
    (hRlLive5 : LiveLevelIn H5 rlP u0)
    (hRkeepReach : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) lparams ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indType ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indName ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) origTy ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) ctors)
    (hAlH : ∃ ext0 R0 F0, sfSafeEnvInv (H, ext0) envRaw envData ∧
      v2HeapInv H (bagAdd envData.bag R0) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext0 ⋆ envData.mem (H, ext0) envRaw ⋆ F0) m ∧
      V2IndObsEnvTableAligned m envData lkenv)
    (hEnv0H : ∃ ext0, sfSafeEnvInv (H, ext0) envRaw envData)
    (hSlot : v2ObsEnvSlotsMatch H envData lkenv) (hMeta : v2ObsEnvMetaMatch envData lkenv)
    (hSavCd : v2IndSemS1LctxInv lkIt.type H lctxNSav)
    (hVer2 : td2.envVer = lkTcEnvVerTag envRaw envData.ver)
    (hTdNg9 : v2ObsTdNgenFresh lkKernelFreshName H9 lctxNSav td2)
    (hrt5 : rt ≠ 0#64) (hCtx5 : st + 4912#64 ≠ 0#64) (hLctx5 : st + 168#64 ≠ 0#64)
    (hEnv5 : sfSafeEnvInv (H5, ext2) envRaw envData)
    (hTc5 : sfSafeTcInv (H5, ext2) stRaw envRaw td2)
    (hAr5 : v2EnvRecArityOk (H5, ext2) envData) (hNg5 : td2.ngIdx.toNat ≤ 0xFFFFFFFF)
    (hLctxC5 : LiveLctxChainMemSafe H5 lctxN lh)
    (hInv5' : v2HeapInv H5 (bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr rlP) (bagAdd (v2BagOfOptPtr cur)
        (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
            (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
         else bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
            (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))))))
    (hInv9 : v2HeapInv H9 (bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr rlP)
        (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
            (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
         else bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
            (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))))
    (hLe05 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
          (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
       else bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
          (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))) H H5)
    (hLe09 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
          (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
       else bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
          (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))) H H9)
    (hle89 : LkHeapLeOn (HeapReach H5 (rcSupp (bagAdd td2.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr rlP)
        (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
            (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
         else bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
            (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))))) H5 H9)
    (hLhR0 : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
          (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
       else bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
          (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) lh)
    (hSp9 : v2ExtFramedSplit ext2 0#64 stRaw envRaw envData td2
      (v2IndTcOuterMem st rt pool envRaw stRaw lh ln te2
        (v2IndPosExtraMem st pool i indName 0#64 ngPfx ngIdx 0#64 par ta
          (v2CtExtraMem st lparams origTy lvls rlP rnm nz i
            (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
             cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
             cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
             cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
             cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
             v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F)))))
    (hFr8 : LkExtFramed ext2 (v2IndTcSliceMem st rt pool envRaw stRaw lh ln te2 H5 ext2
      envData td2 (v2IndPosExtraMem st pool i indName 0#64 ngPfx ngIdx 0#64 par ta
        (v2CtExtraMem st lparams origTy lvls rlP rnm nz i
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
           cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
           cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
           cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
           cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
           v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F)))))
    (hm8 : (LkTwoZoneExtInv rt H5 LkPersistMap.empty ext2 ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln te2 H5 ext2 envData td2
        (v2IndPosExtraMem st pool i indName 0#64 ngPfx ngIdx 0#64 par ta
          (v2CtExtraMem st lparams origTy lvls rlP rnm nz i
            (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
             cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
             cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
             cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
             cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
             v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F)))) m8)
    (hm9 : (LkTwoZoneExtInv rt H9 LkPersistMap.empty ext2 ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln te2 H5 ext2 envData td2
        (v2IndPosExtraMem st pool i indName 0#64 ngPfx ngIdx 0#64 par ta
          (v2CtExtraMem st lparams origTy lvls rlP rnm nz i
            (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
             cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
             cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
             cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
             cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
             v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F)))) m9) :
    if hs ≠ 0#32 then
      v2Rd64 (st + 168#64) (fun oldH =>
        v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
          (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ =>
            v2IndCheckTypeFinish Γc st rt nidx 0#32
              (v2IndSemS1DirectPost budSub env lkenv rt pool st lps lkIt))))) m9
    else
      v2IndCheckTypeFinish Γc st rt nidx 0#32
        (v2IndSemS1DirectPost budSub env lkenv rt pool st lps lkIt) m9 := by
  obtain ⟨_, hEnv00⟩ := hEnv0H
  let Rown := bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
    (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
  let Frest := cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
    cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
    cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
    cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
    cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
    v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
  let Ftail := v2IndPosExtraMem st pool i indName 0#64 ngPfx ngIdx 0#64 par ta
    (v2CtExtraMem st lparams origTy lvls rlP rnm nz i Frest)
  by_cases hhs : hs ≠ 0#32
  · rw [ite_eq_left hhs]
    rw [ite_eq_left hhs] at hInv9 hLe09 hle89
    have hm9Sp : (cell64 (st + 168#64) lh ⋆ cell64 (st + 176#64) ln ⋆
        (LkTwoZoneExtInv rt H9 LkPersistMap.empty ext2 ⋆
         td2.mem (H5, ext2) stRaw rt pool envRaw ⋆ envData.mem (H5, ext2) envRaw ⋆
         cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te2 ⋆
         cell64 (st + 184#64) pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ Ftail)) m9 := by
      unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm9
      rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
        show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
        show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hm9; fperm hm9
    refine ⟨lh, _, by fperm hm9Sp,
      ⟨lh, cell64 (st + 176#64) ln ⋆
        (LkTwoZoneExtInv rt H9 LkPersistMap.empty ext2 ⋆
         td2.mem (H5, ext2) stRaw rt pool envRaw ⋆ envData.mem (H5, ext2) envRaw ⋆
         cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te2 ⋆
         cell64 (st + 184#64) pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ Ftail),
        by fperm hm9Sp, fun m9a hm9a =>
      ⟨ln, cell64 (st + 168#64) sh ⋆
        (LkTwoZoneExtInv rt H9 LkPersistMap.empty ext2 ⋆
         td2.mem (H5, ext2) stRaw rt pool envRaw ⋆ envData.mem (H5, ext2) envRaw ⋆
         cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te2 ⋆
         cell64 (st + 184#64) pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ Ftail),
        by fperm hm9a, fun m9b hm9b => ?_⟩⟩⟩
    have hLhNe : lh ≠ 0#64 := by
      cases hLctxC5 with
      | nil => decide
      | cons _ hc _ _ => exact hc.1
    have hInv9D : v2HeapInv H9 (rcAdd1 (bagAdd td2.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr rlP) Rown)))) lh) := by
      have hEq : rcAdd1 (bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr rlP) Rown)))) lh = bagAdd td2.bag (bagAdd envData.bag
          (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr rlP)
            (bagAdd (v2BagOfOptPtr sh) Rown)))) := by
        funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, ite_eq_right hLhNe, bagSingle]
        split <;> omega
      exact hEq ▸ hInv9
    have hSp9b : v2ExtFramedSplit ext2 0#64 stRaw envRaw envData td2
        (v2IndTcOuterMem st rt pool envRaw stRaw sh sn te2 Ftail) :=
      v2Obs_extSplit_dom_eq hSp9 fun q mx hmx h1 =>
        v2Obs_cell64_dom_eq (st + 168#64) lh sh
          (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te2 ⋆
            cell64 (st + 176#64) sn ⋆ cell64 (st + 184#64) pool ⋆
            sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ Ftail) mx
          (by unfold v2IndTcOuterMem sfLocalCtxMem at hmx
              rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hmx; fperm hmx)
          fun mA hmA =>
          v2Obs_cell64_dom_eq (st + 176#64) ln sn
            (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te2 ⋆
              cell64 (st + 168#64) lh ⋆ cell64 (st + 184#64) pool ⋆
              sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ Ftail) mA
            (by fperm hmA) fun mB hmB => h1 mB (by
              unfold v2IndTcOuterMem sfLocalCtxMem
              rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                show (168#64 : BitVec 64) + 16#64 = 184#64 by decide]; fperm hmB)
    have hFr9b : LkExtFramed ext2 (v2IndTcSliceMem st rt pool envRaw stRaw sh sn te2 H5
        ext2 envData td2 Ftail) :=
      fun q c hq mx hmx => v2ExtFramed_of_split (H := H5) (rt := rt) (pool := pool)
        hSp9b q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx)
    have hm9bTz : (LkTwoZoneExtInv rt H9 LkPersistMap.empty ext2 ⋆
        v2IndTcSliceMem st rt pool envRaw stRaw sh sn te2 H5 ext2 envData td2 Ftail) m9b := by
      unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem
      rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
        show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
        show (168#64 : BitVec 64) + 16#64 = 184#64 by decide]; fperm hm9b
    refine ⟨_, hDec (rt, lh, ()) m9b _ _ (v2HeapInv_dec hFr9b hInv9D hm9bTz
      fun _ H10 m10 hle910 _ hInv10 hm10 => ?_), fun _ _ h => h⟩
    have hLe010 := s1c_leOn_trans hLe09 hle910
      (R3 := bagAdd envData.bag (bagAdd (v2BagOfOptPtr sh) Rown))
      (fun q => by simp only [Rown, bagAdd]; omega)
      (fun q => by simp only [Rown, bagAdd]; omega)
    have hLe510 := s1c_leOn_trans hle89 hle910
      (R3 := bagAdd (v2BagOfOptPtr rlP) Rown)
      (fun q => by simp only [Rown, bagAdd]; omega)
      (fun q => by simp only [Rown, bagAdd]; omega)
    have hSavSh : LiveLctxChainMemSafe H lctxNSav sh := by rwa [ite_eq_left hhs] at hSavLctx
    have hShR0 : sh ≠ 1#64 → HeapReach H (rcSupp (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr sh) Rown))) sh := fun hne =>
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (s1c_lctx_lh_reach hSavSh hne)
    have hSav10 : LiveLctxChainMemSafe H10 lctxNSav sh := by
      cases hSavSh with
      | nil => exact .nil
      | cons hnin hc hent htl =>
        exact liveLctxChainMemSafe_mono_on hLe010 (heapClosed_reach H _)
          (hShR0 (fun h1 => by rw [h1] at hc; exact absurd hc.2.1 (by decide)))
          (.cons hnin hc hent htl)
    have hSav9 : LiveLctxChainMemSafe H9 lctxNSav sh := by
      cases hSavSh with
      | nil => exact .nil
      | cons hnin hc hent htl =>
        exact liveLctxChainMemSafe_mono_on (hLe09.anti fun _ => heapReach_mono_roots
          fun q hq => by simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega)
          (heapClosed_reach H _)
          (hShR0 (fun h1 => by rw [h1] at hc; exact absurd hc.2.1 (by decide)))
          (.cons hnin hc hent htl)
    have hLe510All := s1c_leOn_trans hle89 hle910
      (R3 := bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr rlP) Rown))))
      (fun q => by simp only [Rown, bagAdd]; omega) (fun _ => Nat.le_refl _)
    have hPre10 : v2IndTcPre st rt pool envRaw stRaw sh sn te2 H10 ext2 envData td2
        lctxNSav (bagAdd (v2BagOfOptPtr rlP) Rown) Ftail m10 := by
      have hEnv10 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv5
        (lkDecodePreservesOn_of_heapLeOn
          (hLe510All.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega) fun _ _ _ h => h) hInv10.1.1
      have hTc10 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc5
        (lkDecodePreservesOn_of_heapLeOn
          (hLe510All.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega) fun _ _ _ h => h)
      have hAr10 := v2_pos_envRecArityOk_mono (R := bagEmpty) hEnv5 hAr5 hInv10.1.1
        (hLe510All.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega)
      have hm10' : (LkTwoZoneExtInv rt H10 LkPersistMap.empty ext2 ⋆
          v2IndTcSliceMem st rt pool envRaw stRaw sh sn te2 H10 ext2 envData td2 Ftail) m10 := by
        have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H5) (HB := H10))
          (by unfold v2IndTcSliceMem at hm10; fperm hm10)
        have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H5) (HB := H10)) (by fperm h1)
        unfold v2IndTcSliceMem; fperm h2
      exact ⟨hrt5, hCtx5, hLctx5, hEnv10, hTc10, hAr10, hNg5, hSav10, hInv10, hSp9b,
        fun q c hq mx hmx => v2ExtFramed_of_split (H := H10) (rt := rt) (pool := pool)
          hSp9b q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm10'⟩
    have hSlot10 := v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr sh) Rown)
      hEnv00 hInv10.1.1 hLe010 hSlot
    have hCd10 := v2IndSem_s1_lctxInv_mono hLe010 hSavSh hShR0 hSavCd
    have hTdNg10 := v2ObsWire_tdNgenFresh_mono
      (R := bagAdd envData.bag (bagAdd (v2BagOfOptPtr rlP) Rown)) hSav9
      (hle910.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega) hTdNg9
    exact s1c_finish_wire_ok hInc hMkConst hLpsNd hPiSort hMetaSt0 hst192 hst2352 hst2480
      hnpLe hncEq hncLe hniLe hparL htaL hseenL haddL hidxL hminL hngLe hFr1 hFr2 hHook
      hParLen hIdxLen hParFidsLen hΔparCtx hΔparLu hΔparLam hResWf huL hResBAll hNzSound
      hCurV0 hTeleAll hSavSh hParFvars hParLctx hFreshAt hLctxNd hLps hIndT hIndNm hOrig
      hCtors hPfx hRnm hRnmNe hLvls hLvlsNe hRlLive5 hRkeepReach hAlH hSlot10 hMeta hCd10
      hVer2 hTdNg10 hLe010 hLe510 hPre10
  · rw [ite_eq_right hhs]
    rw [ite_eq_right hhs] at hSavLctx hInv5' hInv9 hLe05 hLe09 hle89 hLhR0
    have hPre9 : v2IndTcPre st rt pool envRaw stRaw lh ln te2 H9 ext2 envData td2 lctxNSav
        (bagAdd (v2BagOfOptPtr rlP) Rown) Ftail m9 := by
      have hP5' : v2IndTcPre st rt pool envRaw stRaw lh ln te2 H5 ext2 envData td2 lctxNSav
          (bagAdd (v2BagOfOptPtr rlP) (bagAdd (v2BagOfOptPtr cur) Rown)) Ftail m8 := by
        have hSav5 : LiveLctxChainMemSafe H5 lctxNSav lh := by
          cases hSavLctx with
          | nil => exact .nil
          | cons hnin hc hent htl =>
            exact liveLctxChainMemSafe_mono_on hLe05 (heapClosed_reach H _)
              (hLhR0 fun h1 => by rw [h1] at hc; exact absurd hc.2.1 (by decide))
              (.cons hnin hc hent htl)
        exact ⟨hrt5, hCtx5, hLctx5, hEnv5, hTc5, hAr5, hNg5, hSav5, hInv5', hSp9, hFr8, hm8⟩
      exact v2Obs_tcPre_of_heapStep_s1 hP5'
        (hle89.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega) hInv9 hm9
    have hSlot9 := v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr lh) Rown)
      hEnv00 hInv9.1.1 hLe09 hSlot
    have hCd9 := v2IndSem_s1_lctxInv_mono hLe09 hSavLctx hLhR0 hSavCd
    exact s1c_finish_wire_ok hInc hMkConst hLpsNd hPiSort hMetaSt0 hst192 hst2352 hst2480
      hnpLe hncEq hncLe hniLe hparL htaL hseenL haddL hidxL hminL hngLe hFr1 hFr2 hHook
      hParLen hIdxLen hParFidsLen hΔparCtx hΔparLu hΔparLam hResWf huL hResBAll hNzSound
      hCurV0 hTeleAll hSavLctx hParFvars hParLctx hFreshAt hLctxNd hLps hIndT hIndNm hOrig
      hCtors hPfx hRnm hRnmNe hLvls hLvlsNe hRlLive5 hRkeepReach hAlH hSlot9 hMeta hCd9
      hVer2 hTdNg9 hLe09
      (hle89.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega) hPre9

private theorem s1c_tail_dom_ftail {st rt pool envRaw stRaw lh ln nparams indName ngPfx ngIdx
    lparams origTy lvls rnm i : BitVec 64} {te : BitVec 32} {par ta : List (BitVec 64)}
    {Frest : Mem 64 → Prop} (rl1 rl2 : BitVec 64) (nz1 nz2 : BitVec 32) {q : BitVec 64}
    {m2 : Mem 64}
    (hm2 : v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
        (v2CtExtraMem st lparams origTy lvls rl2 rnm nz2 i Frest)) m2)
    (h1 : ∀ m1, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
        (v2CtExtraMem st lparams origTy lvls rl1 rnm nz1 i Frest)) m1 → q ∈ m1) :
    q ∈ m2 :=
  v2Obs_cell64_dom_eq (st + 112#64) rl1 rl2
    (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
      sfLocalCtxMem (st + 168#64) lh ln pool ⋆
      sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
      cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
      sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ cell64 (st + 216#64) 0#64 ⋆
      array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆ cell64 (st + 40#64) lparams ⋆
      cell64 (st + 72#64) origTy ⋆ cell64 (st + 96#64) lvls ⋆ cell64 (st + 128#64) rnm ⋆
      cell (t := i32) (st + 136#64) nz2 ⋆ cell64 (st + 208#64) i ⋆ Frest) m2
    (by unfold v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm2; fperm hm2)
    fun mA hmA => v2Obs_cell_dom_eq (t := i32) (st + 136#64) nz1 nz2
      (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
        sfLocalCtxMem (st + 168#64) lh ln pool ⋆
        sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
        cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
        sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ cell64 (st + 216#64) 0#64 ⋆
        array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆ cell64 (st + 40#64) lparams ⋆
        cell64 (st + 72#64) origTy ⋆ cell64 (st + 96#64) lvls ⋆ cell64 (st + 112#64) rl1 ⋆
        cell64 (st + 128#64) rnm ⋆ cell64 (st + 208#64) i ⋆ Frest)
      mA (by fperm hmA) fun mB hmB =>
      h1 mB (by unfold v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm hmB)

public section

/-- **Direct-Engine Stage-1 Tail (`v2IndSem_s1_checkTypeTail_direct`, `0` TC hyps!):**
steps `v2IndCheckTypeTail` when `rc0 = 0#32`: runs compiled `lk_v2_ind_tc_ensure_sort` via
`v2ObsWire_tcEnsureSort_ver_of_canon` + `v2ObsWire_ensureSortEasy_ngPfx_of_canon` +
`TcCastMeta.sort_inv`, `lk_ctor_get`, `lk_inc`, `lk_dec`, `lk_level_is_never_zero`, `lctx`
restore, and `s1c_finish_wire_ok`, delivering `v2Stage1CheckOkCastB ∧ V2IndObsWireSt1`! -/
theorem v2IndSem_s1_checkTypeTail_direct
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    (hmE : TcCastMeta (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv)
    {rt pool st envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx ngIdx :
      BitVec 64}
    {lh ln lvls rnm cur i nidx sh sn : BitVec 64}
    {hs isNz0 isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 te : BitVec 32}
    {par ta seen0 added0 idx0 min0 : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxN lctxNSav : List (BitVec 64)}
    {parFids : List LkName} {Δpar : VLCtx}
    {rest : Bag} {lps : List LkName} {lkIt : LkInductiveType}
    {Δ : VLCtx} {u0 : LkLevel} {curV : VExpr} {params indices : List VExpr}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hGet : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_inc" lkIncSpec)
    (hDec : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_dec" lkDecExtCoreSpec)
    (hNZ : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_level_is_never_zero" lkLevelIsNeverZeroSpec)
    (hMkConst : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_expr_mk_const" v2ExprMkConstSpec)
    (hLpsNd : lps.Nodup) (hPiSort : v2ObsIsPiSort lkIt.type = true)
    (hMetaSt0 : v2ObsCtorFieldsClean lkenv lkIt = true ∧ v2ObsEnvNoLet lkenv ∧
      v2ObsExprNoLet lkIt.type = true ∧
      (v2ObsExprNoLit lkIt.type = true ∧ ∀ c ∈ lkIt.ctors, v2ObsExprNoLit c.type = true))
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64) (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hncEq : nctors.toNat = lkIt.ctors.length)
    (hncLe : lkIt.ctors.length ≤ 64) (hniLe : nidx.toNat ≤ 16)
    (hparL : par.length = 16) (htaL : ta.length = 32) (hseenL : seen0.length = 64)
    (haddL : added0.length = 68) (hidxL : idx0.length = 16) (hminL : min0.length = 64)
    (hngLe : ngIdx.toNat + 5000000 ≤ 0xFFFFFFFF) (hFr1 : lkenv.find? lkIt.name = none)
    (hFr2 : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none)
    (hHook : V2IndObsHookGuard env lkenv lps nparams.toNat lkIt)
    (hParLen : i.toNat = params.length) (hIdxLen : nidx.toNat = indices.length)
    (hParFidsLen : parFids.length = i.toNat) (hΔparCtx : Δpar.toVCtx = params.reverse)
    (hΔparLu : ∀ k (_hk : k < i.toNat) (hkf : k < parFids.length),
      Δpar.lookupFVar (parFids[k]'hkf) = some (.bvar (i.toNat - 1 - k)))
    (hΔparLam : ∀ entry ∈ Δpar.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False)
    (hCurLive : LiveExprIn H cur (.sort u0)) (hCurTr : TrExprS env lkenv lps Δ (.sort u0) curV)
    (hCurNe : cur ≠ 0#64)
    (hCurV0 : TrExprS env lkenv lps .empty lkIt.type (VExpr.foralls (params ++ indices) curV))
    (hCurTy : ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      let v := fun j => us.getD j 0
      ∃ A, HasTypeCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lps.length v
        Δ.toVCtx curV A)
    (hTeleAll : ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      let v := fun j => us.getD j 0
      V2IndObsTeleWFCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lps.length v []
        params ∧
      V2IndObsTeleWFCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lps.length v
        params.reverse indices)
    (hSavLctx : LiveLctxChainMemSafe H lctxNSav (if hs ≠ 0#32 then sh else lh))
    (hSavCd : v2IndSemS1LctxInv lkIt.type H lctxNSav) (hSavSub : ∀ p ∈ lctxNSav, p ∈ lctxN)
    (hParFvars : ∀ k (_hk : k < i.toNat) (hkl : k < par.length) (hkf : k < parFids.length),
      LiveExprIn H (par[k]'hkl) (.fvar (parFids[k]'hkf)) ∧
      v2FvarInLctx H lctxNSav (parFids[k]'hkf))
    (hParLctx : V2IndObsParLctxOk env lkenv lps params H lctxNSav par)
    (hFreshAt : v2ObsLctxFreshAt lkKernelFreshName ngIdx H lctxNSav)
    (hLctxNd : v2ObsLctxNoDup H lctxNSav) (hLps : LiveLpsIn H lparams lps)
    (hIndT : LkInductiveType.Realizes H LkPersistMap.empty lkIt indType)
    (hIndNm : LiveNameIn H indName lkIt.name) (hOrig : LiveExprIn H origTy lkIt.type)
    (hCtors : LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty)
      lkIt.ctors ctors)
    (hPfx : LiveNameIn H ngPfx lkKernelFreshName)
    (hRnm : LiveNameIn H rnm (LkName.str lkIt.name "rec".toUTF8.toList)) (hRnmNe : rnm ≠ 0#64)
    (hLvls : LiveLevelsIn H lvls (lps.map LkLevel.param)) (hLvlsNe : lvls ≠ 0#64)
    (hRkeepReach : let Rk := bagAdd (v2BagOfOptPtr ngPfx) rest
      HeapReach H (rcSupp Rk) lparams ∧ HeapReach H (rcSupp Rk) indType ∧
      HeapReach H (rcSupp Rk) indName ∧ HeapReach H (rcSupp Rk) origTy ∧
      HeapReach H (rcSupp Rk) ctors)
    (hAl : V2IndObsEnvTableAligned m envData lkenv) (hSlot : v2ObsEnvSlotsMatch H envData lkenv)
    (hMeta : v2ObsEnvMetaMatch envData lkenv)
    (hTdNg : v2ObsTdNgenFresh lkKernelFreshName H lctxN td)
    (hPre : let Rown := bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
        (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN (bagAdd (v2BagOfOptPtr cur)
        (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown))
        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
          (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i
            (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
             cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
             cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
             cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
             cell (t := i32) (st + 160#64) isRec0 ⋆
             v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F))) m) :
    v2IndCheckTypeTail (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt
      (v2IndSemS1DirectPost budSub env lkenv rt pool st lps lkIt)
      cur i nidx sh sn hs 0#32 m := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hConj : v2ObsEnvConj Γc :=
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA
  let Rown := bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
    (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
  let Frest := cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
    cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
    cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
    cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
    cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
    v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
  let Ftail (rlV : BitVec 64) (nzV : BitVec 32) :=
    v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
      (v2CtExtraMem st lparams origTy lvls rlV rnm nzV i Frest)
  have hDomFtail : ∀ rl1 rl2 nz1 nz2 q m2,
      v2IndTcOuterMem st rt pool envRaw stRaw lh ln te (Ftail rl2 nz2) m2 →
      (∀ m1, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te (Ftail rl1 nz1) m1 → q ∈ m1) →
      q ∈ m2 := fun rl1 rl2 nz1 nz2 _ _ hm2 h1 => s1c_tail_dom_ftail rl1 rl2 nz1 nz2 hm2 h1
  unfold v2IndCheckTypeTail; rw [ite_eq_left rfl]
  have hmNp : (cell64 (st + 48#64) nparams ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw ⋆
       cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
       sfLocalCtxMem (st + 168#64) lh ln pool ⋆
       sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
       cell64 (st + 8#64) pool ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
       sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ cell64 (st + 216#64) 0#64 ⋆
       array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
       v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i Frest)) m := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hm⟩ := hPre
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; fperm hm
  refine ⟨nparams, _, hmNp, ?_⟩
  dsimp only
  by_cases hiNp : i ≠ nparams
  · rw [ite_eq_left hiNp]
    have hErr := v2Obs_checkTypeTail_err
      (Q := v2IndSemS1DirectPost budSub env lkenv rt pool st lps lkIt)
      (i := i) (sn := sn) (nidx := nidx) hDec
      (by decide : (13#32 : BitVec 32) ≠ 0#32) (fun _ h0 => absurd h0 (by decide)) hPre
    unfold v2IndCheckTypeTail at hErr; dsimp only at hErr
    rw [ite_eq_right (by decide : (13#32 : BitVec 32) ≠ 0#32),
        ite_eq_right (by decide : (13#32 : BitVec 32) ≠ 0#32)] at hErr
    exact hErr
  · rw [ite_eq_right hiNp, ite_eq_left rfl]
    have hiEq : i = nparams := Classical.not_not.mp hiNp; subst hiEq
    cases hCurTr with
    | @sort _ _ resLvl huL =>
      have hResWf : resLvl.WF lps.length := lkLevelToVLevel_wf huL
      have hResBAll : ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
          resLvl.eval (fun j => us.getD j 0) ≤ 8 := fun us hlen hok => by
        obtain ⟨_, hA⟩ := hCurTy us hlen hok
        exact hmE.inBound_wf.2.2 (Nat.le_succ _) (hmE.sort_inv hA)
      let Rrest := if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown
      have hCurR : HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr cur) Rrest)))) cur :=
        TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle, ↓reduceIte]
          omega)
      have hEsVer := v2ObsWire_tcEnsureSort_ver_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM
        hSemA hPre hCurLive hCurR
      have hEsNg : v2Call1 Γc "lk_v2_ind_tc_ensure_sort" [i64, i64] i64 (st, cur, ())
          (fun se m2 => ∀ te2 H2 ext2 td2,
            v2IndTcPost st rt pool envRaw stRaw lh ln se te2 H H2 ext ext2 envData td2 lctxN
              (bagAdd (v2BagOfOptPtr cur) Rrest) (Ftail 0#64 isNz0) m2 →
            (se ≠ 0#64 → LiveExprIn H2 se (.sort u0)) ∧
            td2.ngPfx = td.ngPfx ∧
            ∃ tdPfxNm, LiveNameIn H2 td2.ngPfx tdPfxNm ∧ tdPfxNm ≠ lkKernelFreshName) m :=
        ⟨_, v2ObsWire_ensureSortEasy_ngPfx_of_canon deps api hL2Sub ro rt pool hL1Le hB128 hPre
          hCurLive hCurR (fun r _ H1a ext1a td1a m1 hPost1a hNgEq hLeNg _ hNe1a => by
            intro _ H1 ext1 td1 hPost1
            have hLh1a := lkTwoZoneExt_to_liveHeapInv (by fperm hPost1a.2.2.2.2.2.2.2.2.2)
              hPost1a.2.2.2.2.2.2.1.1.2.2.2.2.2.1
            have hLh1 := lkTwoZoneExt_to_liveHeapInv (by fperm hPost1.2.2.2.2.2.2.2.2.2)
              hPost1.2.2.2.2.2.2.1.1.2.2.2.2.2.1
            have hNgMemEq := v2ObsWire_mem_tdNgPfx_eq
              (by have hm := hPost1a.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm; fperm hm)
              (by have hm := hPost1.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm; fperm hm)
            obtain ⟨nm0, hNm0, hNe0⟩ := hTdNg.2.2
            have hNm1a : LiveNameIn H1a td1a.ngPfx nm0 :=
              hNgEq ▸ liveNameIn_mono_on hLeNg (heapClosed_reach H _)
                (TwoZoneReach.root (by simp only [rcSupp, bagSingle, ↓reduceIte]; omega)) hNm0
            obtain ⟨nm1, _, hNm1⟩ := hPost1.2.2.1.2.2.1
            have hEq := v2ObsWire_liveHeapInv_name_det hLh1 hLh1a hNm1 (hNgMemEq ▸ hNm1a)
            refine ⟨fun hse => ?_, hNgMemEq.symm.trans hNgEq, nm1, hNm1, hEq ▸ hNe0⟩
            have hEqE := hNe1a hse
            have hCur1 : LiveExprIn H1 cur (.sort u0) :=
              liveExprIn_mono_on hPost1.1.2 (heapClosed_reach H _) hCurR hCurLive
            exact hEqE.2.1.symm ▸ hCur1),
          fun _ _ h => h⟩
      refine v2Call1_mono (v2Obs_call1_conj hConj hEsVer hEsNg)
        fun se m2 ⟨⟨te2, H2, ext2, td2, hPost2, hse0, hseNe⟩, hNg2Of⟩ => ?_
      have ⟨hSeU0Of, _, hTdNg2Nm⟩ := hNg2Of te2 H2 ext2 td2 hPost2
      by_cases hse : se = 0#64
      · rw [ite_eq_left hse]
        have hteNe : te2 ≠ 0#32 := hse0 hse
        have hPre2 := v2Obs_tcPost_to_tcPre hPre.1 hPre.2.1 hPre.2.2.1 hPost2
        have hmTe2 : (cell (t := i32) (st + 164#64) te2 ⋆
            (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆
             td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ envData.mem (H2, ext2) envRaw ⋆
             cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
             sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
             Ftail 0#64 isNz0)) m2 := by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hm⟩ := hPre2
          unfold v2IndTcSliceMem v2IndTcOuterMem at hm; unfold Ftail; fperm hm
        refine ⟨te2, _, hmTe2, ?_⟩
        dsimp only; subst hse
        have hPre2' : v2IndTcPre st rt pool envRaw stRaw lh ln te2 H2 ext2 envData td2 lctxN
            (bagAdd (v2BagOfOptPtr cur) Rrest) (Ftail 0#64 isNz0) m2 := by
          have hEq : bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfOptPtr cur) Rrest) =
              bagAdd (v2BagOfOptPtr cur) Rrest := by
            funext q; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
          exact hEq ▸ hPre2
        have hErr := v2Obs_checkTypeTail_err
          (Q := v2IndSemS1DirectPost budSub env lkenv rt pool st lps lkIt)
          (i := i) (sn := sn) (nidx := nidx) hDec hteNe
          (fun _ h0 => absurd h0 hteNe) hPre2'
        unfold v2IndCheckTypeTail at hErr; dsimp only at hErr
        rw [ite_eq_right hteNe, ite_eq_right hteNe] at hErr; exact hErr
      · rw [ite_eq_right hse]
        obtain ⟨_, hVer2, _⟩ := hseNe hse
        have hSeLive : LiveExprIn H2 se (.sort u0) := hSeU0Of hse
        have hPre2 := v2Obs_tcPost_to_tcPre hPre.1 hPre.2.1 hPre.2.2.1 hPost2
        obtain ⟨hrt2, hCtx2, hLctx2, hEnv2, hTc2, hAr2, hNg2, hLctxC2, hInv2, hSp2, hFr2Ext, hm2⟩ :=
          hPre2
        have hLe02 := hPost2.1.2
        rcases hSeLive with ⟨rlP, hcSe, hRlLive2, _⟩
        have hLh2 : LkLiveHeapInv rt H2 m2 :=
          lkTwoZoneExt_to_liveHeapInv (by fperm hm2) hInv2.1.2.2.2.2.2.1
        have ⟨eRl, _, _, hGetRl⟩ := v2_ctor_obj_cell64 (rt := rt) hcSe (k := 0) (by simp) (by simp)
        refine v2Call1_mono (v2Obs_call1_of_has (k := fun rl m' => rl = rlP ∧ m' = m2) hGet
          (hGetRl (by decide) m2 hLh2 (fun r m' => r.1 = rlP ∧ m' = m2)
            (fun _ _ _ _ => False) ⟨rfl, rfl⟩))
          fun rl m3 ⟨hrlEq, hm3Eq⟩ => ?_
        cases hrlEq; cases hm3Eq
        have hRlNe2 : rlP ≠ 0#64 := (v2_liveLevel_liveObj hRlLive2).1
        have hRlObj2 : LkLiveObjAtH H2 rlP := (v2_liveLevel_liveObj hRlLive2).2
        have hRlR2 : HeapReach H2 (rcSupp (bagAdd td2.bag (bagAdd envData.bag
            (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr se) (bagAdd (v2BagOfOptPtr cur)
              Rrest)))))) rlP :=
          TwoZoneReach.step (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hse, bagSingle, ↓reduceIte]
            omega)) eRl
        refine v2Call_mono (v2Obs_call0_of_has hInc
          (v2HeapInv_inc hInv2 hRlObj2 (Or.inr (Or.inr hRlR2)) hm2
            (fun m4 hle34 hInv4 hm4 => And.intro hle34 (And.intro hInv4 hm4))))
          fun _ m4 ⟨hle34, hInv4, hm4⟩ => ?_
        have hle34On : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd td2.bag (bagAdd envData.bag
            (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr se) (bagAdd (v2BagOfOptPtr cur)
              Rrest))))))) H2 (H2.incAtN rlP 1) := hle34.anti fun _ _ => trivial
        let R4 := bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr rlP) (bagAdd (v2BagOfOptPtr cur) Rrest))))
        have hInv4' : v2HeapInv (H2.incAtN rlP 1) (rcAdd1 R4 se) := by
          have hEq : rcAdd1 R4 se =
              rcAdd1 (bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
                (bagAdd (v2BagOfOptPtr se) (bagAdd (v2BagOfOptPtr cur) Rrest))))) rlP := by
            funext q; simp only [R4, rcAdd1, bagAdd, v2BagOfOptPtr]
            rw [ite_eq_right hRlNe2, ite_eq_right hse]; simp only [bagSingle]; split <;> omega
          exact hEq ▸ hInv4
        refine ⟨_, hDec (rt, se, ()) m4 _ _ (v2HeapInv_dec hFr2Ext hInv4' hm4
          fun _ H5 m5 hle45 _ hInv5 hm5 => ?_), fun _ _ h => h⟩
        have hLe25 := s1c_leOn_trans hle34On hle45
          (R3 := bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr cur) Rrest))))
          (fun q => by simp only [bagAdd]; omega) (fun q => by simp only [R4, bagAdd]; omega)
        have hRlR2' : HeapReach (H2.incAtN rlP 1) (rcSupp R4) rlP :=
          TwoZoneReach.root (by
            simp only [R4, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hRlNe2, bagSingle,
              ↓reduceIte]; omega)
        have hRlLive5 : LiveLevelIn H5 rlP u0 :=
          liveLevelIn_mono_on hle45 (heapClosed_reach (H2.incAtN rlP 1) _) hRlR2'
            (liveLevelIn_mono_on hle34On (heapClosed_reach H2 _) hRlR2 hRlLive2)
        have hPre5 : v2IndTcPre st rt pool envRaw stRaw lh ln te2 H5 ext2 envData td2 lctxN
            (bagAdd (v2BagOfOptPtr rlP) (bagAdd (v2BagOfOptPtr cur) Rrest))
            (Ftail 0#64 isNz0) m5 :=
          v2Obs_tcPre_of_heapStep_s1
            ⟨hrt2, hCtx2, hLctx2, hEnv2, hTc2, hAr2, hNg2, hLctxC2, hInv2, hSp2, hFr2Ext, hm2⟩
            (hLe25.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hInv5 hm5
        obtain ⟨hrt5, hCtx5, hLctx5, hEnv5, hTc5, hAr5, hNg5, hLctxC5, hInv5', hSp5, _, hm5⟩ :=
          hPre5
        have hm5Wr : (cell64 (st + 112#64) 0#64 ⋆
            (LkTwoZoneExtInv rt H5 LkPersistMap.empty ext2 ⋆
             td2.mem (H5, ext2) stRaw rt pool envRaw ⋆ envData.mem (H5, ext2) envRaw ⋆
             cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te2 ⋆
             sfLocalCtxMem (st + 168#64) lh ln pool ⋆
             sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
             cell64 (st + 48#64) i ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
             sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ cell64 (st + 216#64) 0#64 ⋆
             array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆ cell64 (st + 40#64) lparams ⋆
             cell64 (st + 72#64) origTy ⋆ cell64 (st + 96#64) lvls ⋆ cell64 (st + 128#64) rnm ⋆
             cell (t := i32) (st + 136#64) isNz0 ⋆ cell64 (st + 208#64) i ⋆ Frest)) m5 := by
          unfold Ftail v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm5
          fperm hm5
        refine ⟨0#64, _, hm5Wr, fun m6 hm6 => ?_⟩
        refine v2Call1_mono (v2Obs_call1_of_has
          (k := fun nz m7 =>
            (LkTwoZoneExtInv rt H5 LkPersistMap.empty ext2 ⋆
             v2IndTcSliceMem st rt pool envRaw stRaw lh ln te2 H5 ext2 envData td2
               (Ftail rlP isNz0)) m7 ∧ (nz = (if u0.isNeverZero then 1#32 else 0#32) ∨ nz = 2#32))
          hNZ (v2Obs_twoZoneExt_level_is_never_zero
            (F := v2IndTcSliceMem st rt pool envRaw stRaw lh ln te2 H5 ext2 envData td2
              (Ftail rlP isNz0))
            (by unfold Ftail v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem
                fperm hm6)
            hRlLive5 (fun nz m7 hm7 hnz => ⟨hm7, hnz⟩))) fun nz m7 ⟨hm7, hnz⟩ => ?_
        have hSpOf : ∀ rlV nzV, v2ExtFramedSplit ext2 0#64 stRaw envRaw envData td2
            (v2IndTcOuterMem st rt pool envRaw stRaw lh ln te2 (Ftail rlV nzV)) := fun rlV nzV =>
          v2Obs_extSplit_dom_eq hSp5 fun q mx hmx h1 =>
            v2Obs_cell_dom_eq (t := i32) (st + 164#64) te te2
              (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
                sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ Ftail rlV nzV) mx
              (by unfold v2IndTcOuterMem at hmx; fperm hmx) fun mA hmA =>
              hDomFtail 0#64 rlV isNz0 nzV q mA (by unfold v2IndTcOuterMem; fperm hmA) fun mB hmB =>
                v2Obs_cell_dom_eq (t := i32) (st + 164#64) te2 te
                  (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
                    sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ Ftail 0#64 isNz0)
                  mB (by unfold v2IndTcOuterMem at hmB; fperm hmB) fun mC hmC =>
                  h1 mC (by unfold v2IndTcOuterMem; fperm hmC)
        by_cases hnz2 : nz = 2#32
        · rw [ite_eq_left hnz2]
          have hPre7Err : v2IndTcPre st rt pool envRaw stRaw lh ln te2 H5 ext2 envData td2 lctxN
              (bagAdd (v2BagOfOptPtr cur) (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh)
                (bagAdd (v2BagOfOptPtr rlP) Rown) else bagAdd (v2BagOfOptPtr rlP) Rown))
              (Ftail rlP isNz0) m7 := by
            have hEq : bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
                (bagAdd (v2BagOfOptPtr cur) (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh)
                  (bagAdd (v2BagOfOptPtr rlP) Rown) else bagAdd (v2BagOfOptPtr rlP) Rown)))) =
                bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
                  (bagAdd (v2BagOfOptPtr rlP) (bagAdd (v2BagOfOptPtr cur) Rrest)))) := by
              funext q; dsimp only [Rrest]; split <;> simp only [bagAdd] <;> omega
            exact ⟨hrt5, hCtx5, hLctx5, hEnv5, hTc5, hAr5, hNg5, hLctxC5, hEq ▸ hInv5',
              hSpOf rlP isNz0,
              fun q c hq mx hmx => v2ExtFramed_of_split (H := H5) (rt := rt) (pool := pool)
                (hSpOf rlP isNz0) q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm7⟩
          have hErr := v2Obs_checkTypeTail_err
            (Q := v2IndSemS1DirectPost budSub env lkenv rt pool st lps lkIt)
            (i := i) (sn := sn) (nidx := nidx) hDec
            (by decide : (15#32 : BitVec 32) ≠ 0#32) (fun _ h0 => absurd h0 (by decide)) hPre7Err
          unfold v2IndCheckTypeTail at hErr; dsimp only at hErr
          rw [ite_eq_right (by decide : (15#32 : BitVec 32) ≠ 0#32),
              ite_eq_right (by decide : (15#32 : BitVec 32) ≠ 0#32)] at hErr
          exact hErr
        · rw [ite_eq_right hnz2]
          have hNzSound : nz ≠ 0#32 → resLvl.IsNotZero := fun hne => by
            have h1 := hnz.resolve_right hnz2
            cases hiz : u0.isNeverZero with
            | false => rw [hiz] at h1; exact absurd h1 hne
            | true => exact lkLevel_isNeverZero_to_vLevel huL hiz
          have hm7Wr : (cell (t := i32) (st + 136#64) isNz0 ⋆
              (LkTwoZoneExtInv rt H5 LkPersistMap.empty ext2 ⋆
               td2.mem (H5, ext2) stRaw rt pool envRaw ⋆ envData.mem (H5, ext2) envRaw ⋆
               cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te2 ⋆
               sfLocalCtxMem (st + 168#64) lh ln pool ⋆
               sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
               cell64 (st + 48#64) i ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
               sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ cell64 (st + 216#64) 0#64 ⋆
               array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆ cell64 (st + 40#64) lparams ⋆
               cell64 (st + 72#64) origTy ⋆ cell64 (st + 96#64) lvls ⋆ cell64 (st + 112#64) rlP ⋆
               cell64 (st + 128#64) rnm ⋆ cell64 (st + 208#64) i ⋆ Frest)) m7 := by
            unfold Ftail v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm7
            fperm hm7
          refine ⟨isNz0, _, hm7Wr, fun m8 hm8 => ?_⟩
          dsimp only; rw [ite_eq_left hCurNe]
          have hInv8C : v2HeapInv H5 (rcAdd1 (bagAdd td2.bag (bagAdd envData.bag
              (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr rlP) Rrest)))) cur) := by
            have hEq : rcAdd1 (bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
                (bagAdd (v2BagOfOptPtr rlP) Rrest)))) cur = bagAdd td2.bag (bagAdd envData.bag
                (bagAdd (v2BagOfOptPtr lh)
                  (bagAdd (v2BagOfOptPtr rlP) (bagAdd (v2BagOfOptPtr cur) Rrest)))) := by
              funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle]
              split <;> omega
            exact hEq ▸ hInv5'
          have hFr8 : LkExtFramed ext2 (v2IndTcSliceMem st rt pool envRaw stRaw lh ln te2 H5 ext2
              envData td2 (Ftail rlP nz)) :=
            fun q c hq mx hmx => v2ExtFramed_of_split (H := H5) (rt := rt) (pool := pool)
              (hSpOf rlP nz) q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx)
          refine ⟨_, hDec (rt, cur, ()) m8 _ _ (v2HeapInv_dec hFr8 hInv8C
            (by unfold Ftail v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem
                fperm hm8)
            fun _ H9 m9 hle89 _ hInv9 hm9 => ?_), fun _ _ h => h⟩
          have hLe05 := s1c_leOn_trans hLe02 hLe25
            (R3 := bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) Rrest))
            (fun q => by dsimp only [Rrest, Rown]; split <;> simp only [bagAdd] <;> omega)
            (fun q => by simp only [bagAdd]; omega)
          have hLe09 := s1c_leOn_trans hLe05 hle89
            (R3 := bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) Rrest))
            (fun _ => Nat.le_refl _) (fun q => by simp only [bagAdd]; omega)
          have hLe29T : LkHeapLeOn (HeapReach H2 (rcSupp (bagSingle td2.ngPfx))) H2 H9 :=
            s1c_leOn_trans
              (hLe25.anti fun _ => heapReach_mono_roots fun q hq => by
                simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd] at hq ⊢; omega)
              (hle89.anti fun _ => heapReach_mono_roots fun q hq => by
                simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd] at hq ⊢; omega)
              (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)
          have hTdNg9Nm : ∃ tdPfxNm, LiveNameIn H9 td2.ngPfx tdPfxNm ∧
              tdPfxNm ≠ lkKernelFreshName :=
            let ⟨nm2, hNm2, hNe2⟩ := hTdNg2Nm
            ⟨nm2, liveNameIn_mono_on hLe29T (heapClosed_reach H2 _)
              (TwoZoneReach.root (by simp only [rcSupp, bagSingle, ↓reduceIte]; omega)) hNm2, hNe2⟩
          have hLhR0 : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd envData.bag
              (bagAdd (v2BagOfOptPtr lh) Rrest))) lh := fun hne =>
            heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
              (s1c_lctx_lh_reach hPre.2.2.2.2.2.2.2.1 hne)
          have hTdNg9 : v2ObsTdNgenFresh lkKernelFreshName H9 lctxNSav td2 :=
            ⟨v2ObsWire_lkKernelFreshName_ne_num, fun p hp =>
              v2ObsWire_lctxAllFvarPfx_mono hLe09 hPre.2.2.2.2.2.2.2.1 hLhR0 hTdNg.2.1 p
                (hSavSub p hp),
             hTdNg9Nm⟩
          have hAlH : ∃ ext0 R0 F0, sfSafeEnvInv (H, ext0) envRaw envData ∧
              v2HeapInv H (bagAdd envData.bag R0) ∧
              (LkTwoZoneExtInv rt H LkPersistMap.empty ext0 ⋆ envData.mem (H, ext0) envRaw ⋆ F0) m ∧
              V2IndObsEnvTableAligned m envData lkenv := by
            obtain ⟨_, _, _, hEnv0, _, _, _, _, hInv0, _, _, hm0⟩ := hPre
            refine ⟨ext, bagAdd td.bag (bagAdd (v2BagOfOptPtr lh)
                (bagAdd (v2BagOfOptPtr cur) Rrest)),
              td.mem (H, ext) stRaw rt pool envRaw ⋆
                v2IndTcOuterMem st rt pool envRaw stRaw lh ln te (Ftail 0#64 isNz0),
              hEnv0, ?_, by unfold v2IndTcSliceMem at hm0; fperm hm0, hAl⟩
            have hEq : bagAdd envData.bag (bagAdd td.bag (bagAdd (v2BagOfOptPtr lh)
                (bagAdd (v2BagOfOptPtr cur) Rrest))) = bagAdd td.bag (bagAdd envData.bag
                (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur) Rrest))) := by
              funext q; simp only [bagAdd]; omega
            exact hEq ▸ hInv0
          exact s1c_tail_restore_and_finish hInc hDec hMkConst hLpsNd hPiSort hMetaSt0 hst192
            hst2352 hst2480 hnpLe hncEq hncLe hniLe hparL htaL hseenL haddL hidxL hminL hngLe
            hFr1 hFr2 hHook hParLen hIdxLen hParFidsLen hΔparCtx hΔparLu hΔparLam hResWf huL
            hResBAll hNzSound hCurV0 hTeleAll hSavLctx hParFvars hParLctx hFreshAt hLctxNd
            hLps hIndT hIndNm hOrig hCtors hPfx hRnm hRnmNe hLvls hLvlsNe hRlLive5 hRkeepReach
            hAlH ⟨ext, hPre.2.2.2.1⟩ hSlot hMeta hSavCd hVer2 hTdNg9
            hrt5 hCtx5 hLctx5 hEnv5 hTc5 hAr5 hNg5 hLctxC5 hInv5' hInv9 hLe05 hLe09 hle89
            hLhR0 (hSpOf rlP nz) hFr8
            (by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem
                fperm hm8) hm9

end

#assert_std3 v2IndSemS1CheckOnly
#assert_std3 v2IndSemS1DirectPost
#assert_std3 v2IndSemS1CurInv
#assert_std3 v2IndSemS1LctxInv
#assert_std3 v2IndSem_s1_lctxInv_mono
#assert_std3 v2IndSem_s1_curInv_step
#assert_std3 v2IndSem_s1_mkLocalFor_direct
#assert_std3 v2IndSem_s1_loop_open_whnf_direct
#assert_std3 v2IndSem_s1_checkTypeTail_direct

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsS1CloseBase
