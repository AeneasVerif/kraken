/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4DischargeInv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapTcTotalBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCacheExitBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3a
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeDec
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndCloseWalk
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge — Shard 3: Closed `enter`/`exit`, Cache Bridges, & Live `accel_dispatch`
(`SingleFile/UnivV2Tc4DischargeBridge`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **7-Cache Decode ↔ Exact-RC Semantic Bridges:**
   - `v2TcSemCachesValid_of_decode`, `v2TcSemCachesValid_to_decode`, `v2TcSemCachesValid_transfer`.
2. **Live Mode-V Kissat External Resource Invariant (`v2TcSemExtInv`):**
   wraps `v2MvBlkMem` + `v2MvBlkCacheAt` + `SfNativeBinTableMem` + `mRest` (`ctxRaw`, `opsRaw`,
   `F_out0`, `tc` slack, `ed` slack), with `v2TcSemExtInv_framed` and `v2TcSemExtInv_mono`.
3. **100% Closed Exact-RC + Semantic Enter & Exit Round-Trip (`0` Hypotheses!):**
   - `v2TcSemInv_enter`: lifts `v2ModeVTcInvHLe ... true ... H1 0#64 m1` into `v2TcSemInv` with
     `cfg.R_env = R_keep`, `R = bagEmpty`, concrete `dyn0` (`numIdx = 0#64`, `er = 0#32`,
     `lpP = 0#64`, `recD = 0#64`, `maxRecD = 64#64`), `A = AllocMap.empty`, `F = emp`,
     `Δ = .empty`, `k = 128`.
   - `v2TcSemInv_exit`: projects ANY post-state `v2TcSemInv ... dyn' H' ... AllocMap.empty emp
     .empty k' m2` (with `dyn'.{numIdx,er,lpP,recD,maxRecD}` clean) back into
     `v2ModeVTcInvHLe ... false ... H_real' r_out m2` + `LkHeapLeOn (HeapReach H1 (rcSupp R_keep))
     H1 H_real'` + `LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd hBag0 R_keep))) H1 H_real'`.
4. **100% Closed Live Kissat Mode-V `lk_tc_accel_dispatch` Zero-Mutation Miss
   (`v2Tc4_accelDispatch_live_miss_ok`):**
   executes REAL compiled `lk_tc_accel_dispatch` inside `sfMpzBoundLeCompiledEnv Ψ` (calling REAL
   compiled `lk_sf_v2_accel_cb` on live `hooks = blk + 400#64 ≠ 0#64` via
   `v2Tc4_accelCb_live_miss_ok`!) on `v2TcSemInv` for ANY `tcNoLitProjMData eE = true` expression,
   returning `0#64` with **`H' = H`** and preserving `v2TcSemInv` and
   `dyn.{head,numIdx,er,lpP,recD,maxRecD,fl,pad}`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4DischargeBridge

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Core.ProofsCoreAlgExprMap (LkExprMapEntryVal LkExprPairEntryVal)
open Env.Spec Env.ProofsEnv Env.AddDeclProofs
open Env.QuotProofs (SpecMono)
open TypeChecker.Spec TypeChecker.EngineProofs
open TypeChecker.EngineWpState (lkTcEnvVerTag lkCps LkExprMapSlot LkExprPsetSlot)
open TypeChecker.LocalCtxProofs (lkNameGenMem)
open Accel.Hook.Spec
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open Kernel KernelV2 Wp Wp2 KissatWitness FullWpCanon FullWpL2Api NativeBinMulti NativeBinWpCore
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp UnivDecodeHelpersWp7
open UnivArenaTotalSafetyWpBase (LkDecodeEnvData LkDecodeTcStateData LkDecodeExprMapData
  LkDecodeExprPsetData bagOfEnvSlots)
open UnivDeclStepTotalSafeBase (sfSafeTcInv sfSafeEnvInv sfSafeExprMapInv sfSafeExprPsetInv)
open UnivDeclStepTotalSafeDec (lkHeapLeOn_reach_trans)
open UnivTcCicRuntimeWpBase (lkLiveHeapInv_extract_expr_data)
open UnivTcCicEnvWpBase (SfFVarStore liveCtor_sep liveCtor_field_cell64)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open UnivTcCicEnvWpInv (SfTcDyn SfTcCaches SfMapState)
open UnivTcCicUnifiedWpBase (rcUnit sfTcCachesMapRc lkEnvLiveMemVerCov sfCtxCompatCastB_empty)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LkLiveObjAtH)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcTotalTermBase (SfTcMemSafeCfg SfMemSafeCachesWf)
open UnivTcTotalTermEnv (msLocRc allocFramedIn_empty allocFramedIn_to_extFramed)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_compiledCalleeEnv)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivMpzBoundLeBase (LkHeapStrictSub lkHeapReachPart lkHeapStrictSub_le
  lkHeapStrictSub_to_mpzOnReach RawBaseFramedIn msTcFixedMem)
open UnivMpzBoundLeReach (lkHeapMaskTwoZone liveExprIn_mask_iff liveLpsIn_mask_iff)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_asm)
open UnivSafeSnapTcTotalBase (lkDecodeTcToSfCaches sfSafeTcInv_to_sfTcCaches)
open UnivTcCacheExitBase (sfCachesToLkDecodeTc sfMemSafeCachesWf_to_lkDecodeTc ce_ext_some_bounds)
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_strictSub v2HeapInv_weaken v2BagOfOptPtr
  v2BagOfTcTmp)
open UnivV2SimpleIndSafeSpecs (v2ExtFramedSplit v2TcCacheBufs)
open UnivV2LoopInvAlignState (v2AlignEnvInv)
open UnivV2LoopAlignDriverLoopStepBase (v2MvBlkMem dl_mvBlkMem_mono dl_cell64_base)
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv)
open UnivV2GfNonIndCloseWalk (gfNi_ed_reflect_mono)
open UnivV2TcTriadCloseInv
open UnivV2Tc4DischargeMeta
open UnivV2Tc4DischargeMetaCr
open UnivV2Tc4DischargeInv
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓ2Plain sfCanonΓ1bPlain sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4DischargeBridge leaked arch imports: {arch.toList}"

/-! ## 1. 7-Cache Decode ↔ Exact-RC Semantic Bridges -/

private theorem br_mapSlot_st1 {H : LkHeapMap} {ext : AllocMap} {d : LkDecodeExprMapData}
    (hInv : sfSafeExprMapInv (H, ext) d) {s : LkExprMapSlot} (hs : s ∈ d.slots)
    (hne : s.st ≠ 0#32) : s.st = 1#32 := by
  by_cases hes : d.es = 0#64
  · rw [(hInv.1 hes).2.2.1] at hs; cases hs
  · exact ((hInv.2 hes).2.2.2.2.2.2.2.2.2.1 s hs).resolve_left hne

private theorem br_psetSlot_st1 {H : LkHeapMap} {ext : AllocMap} {d : LkDecodeExprPsetData}
    (hInv : sfSafeExprPsetInv (H, ext) d) {s : LkExprPsetSlot} (hs : s ∈ d.slots)
    (hne : s.st ≠ 0#64) : s.st = 1#64 := by
  by_cases hes : d.es = 0#64
  · rw [(hInv.1 hes).2.2.1] at hs; cases hs
  · exact ((hInv.2 hes).2.2.2.2.2.2.2.2.2.1 s hs).resolve_left hne

public section

/-- Lift `v2ModeVTcCachesValid ... H td` at clean TC entry (`fvSt = fun _ => none`,
`pfxNm0 = pfxNm`, `ngIdx0 = td.ngIdx.toNat`) into `v2TcSemCachesValid` on
`lkDecodeTcToSfCaches td`! -/
theorem v2TcSemCachesValid_of_decode {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {pfxNm : LkName}
    {H : LkHeapMap} {ext : AllocMap} {stRaw envRaw : BitVec 64} {td : LkDecodeTcStateData}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hV : v2ModeVTcCachesValid bud env (fun _ _ _ _ _ _ => False) lkenv lps v pfxNm H td) :
    v2TcSemCachesValid bud env lkenv lps v pfxNm pfxNm td.ngIdx.toNat td.ngIdx.toNat
      (fun _ => none) H (lkDecodeTcToSfCaches td) := by
  have hWhnf : ∀ {d : LkDecodeExprMapData}, sfSafeExprMapInv (H, ext) d →
      v2ModeVTcWhnfMapValid bud env (fun _ _ _ _ _ _ => False) lkenv lps v pfxNm td.ngIdx.toNat
        H d →
      v2TcSemWhnfMapValid bud env lkenv lps v pfxNm pfxNm td.ngIdx.toNat td.ngIdx.toNat
        (fun _ => none) H (UnivSafeSnapTcTotalBase.lkDecodeMapToSfMap d).es := by
    intro d hInv hW e he hst kE vE hk hv
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
    have hs1 := br_mapSlot_st1 hInv hs hst
    obtain ⟨hf1, hf2, hm1, hm2, hcl⟩ := hW s hs hs1 kE vE hk hv
    exact ⟨hf1, hf2, hm1, hm2, hcl, fun _ => Or.inl hf1⟩
  refine ⟨?_, ?_, hWhnf hTc.2.2.2.2.2.1 hV.2.2.1, hWhnf hTc.2.2.2.2.2.2.1 hV.2.2.2.1,
    hWhnf hTc.2.2.2.2.2.2.2.1 hV.2.2.2.2.1, ?_, ?_⟩
  · intro e he hst kE vE hk hv
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
    have hs1 := br_mapSlot_st1 hTc.2.2.2.1 hs hst
    obtain ⟨hf1, hf2, hm1, hm2, hcl⟩ := hV.1 s hs hs1 kE vE hk hv
    exact ⟨hf1, hf2, hm1, hm2, hcl, fun _ => Or.inl hf1⟩
  · intro e he hst kE vE hk hv
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
    have hs1 := br_mapSlot_st1 hTc.2.2.2.2.1 hs hst
    obtain ⟨hf1, hf2, hm1, hm2, hso, hcl⟩ := hV.2.1 s hs hs1 kE vE hk hv
    exact ⟨hf1, hf2, hm1, hm2, hso, hcl, fun _ => Or.inl hf1⟩
  · intro e he hst aE bE ha hb
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
    have hs1 := br_psetSlot_st1 hTc.2.2.2.2.2.2.2.2.1 hs hst
    obtain ⟨hf1, hf2, hm1, hm2, hcl⟩ := hV.2.2.2.2.2.1 s hs hs1 aE bE ha hb
    exact ⟨hf1, hf2, hm1, hm2, hcl, fun _ => Or.inl ⟨hf1, hf2⟩⟩
  · intro e he hst aE bE ha hb
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
    have hs1 := br_psetSlot_st1 hTc.2.2.2.2.2.2.2.2.2 hs hst
    exact hV.2.2.2.2.2.2 s hs hs1 aE bE ha hb

/-- Project `v2TcSemCachesValid ... H cs` at TC exit directly back to
`v2ModeVTcCachesValid ... H (sfCachesToLkDecodeTc cs ngPfx ngIdx envVer)`! -/
theorem v2TcSemCachesValid_to_decode {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {pfxNm0 pfxNm : LkName} {ngIdx0 : Nat}
    {fvSt : SfFVarStore} {H : LkHeapMap} {cs : SfTcCaches} {ngPfx ngIdx envVer : BitVec 64}
    (hV : v2TcSemCachesValid bud env lkenv lps v pfxNm0 pfxNm ngIdx0 ngIdx.toNat fvSt H cs) :
    v2ModeVTcCachesValid bud env (fun _ _ _ _ _ _ => False) lkenv lps v pfxNm H
      (sfCachesToLkDecodeTc cs ngPfx ngIdx envVer) := by
  have hWhnf : ∀ {ms : SfMapState},
      v2TcSemWhnfMapValid bud env lkenv lps v pfxNm0 pfxNm ngIdx0 ngIdx.toNat fvSt H ms.es →
      v2ModeVTcWhnfMapValid bud env (fun _ _ _ _ _ _ => False) lkenv lps v pfxNm ngIdx.toNat H
        (UnivTcCacheExitBase.sfMapToLkDecodeMap ms) := by
    intro ms hW s hs hst kE vE hk hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
    obtain ⟨hf1, hf2, hm1, hm2, hcl, _⟩ :=
      hW e he (by dsimp only at hst; rw [hst]; decide) kE vE hk hv
    exact ⟨hf1, hf2, hm1, hm2, hcl⟩
  refine ⟨?_, ?_, hWhnf hV.2.2.1, hWhnf hV.2.2.2.1, hWhnf hV.2.2.2.2.1, ?_, ?_⟩
  · intro s hs hst kE vE hk hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
    obtain ⟨hf1, hf2, hm1, hm2, hcl, _⟩ :=
      hV.1 e he (by dsimp only at hst; rw [hst]; decide) kE vE hk hv
    exact ⟨hf1, hf2, hm1, hm2, hcl⟩
  · intro s hs hst kE vE hk hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
    obtain ⟨hf1, hf2, hm1, hm2, hso, hcl, _⟩ :=
      hV.2.1 e he (by dsimp only at hst; rw [hst]; decide) kE vE hk hv
    exact ⟨hf1, hf2, hm1, hm2, hso, hcl⟩
  · intro s hs hst aE bE ha hb
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
    obtain ⟨hf1, hf2, hm1, hm2, hcl, _⟩ :=
      hV.2.2.2.2.2.1 e he (by dsimp only at hst; rw [hst]; decide) aE bE ha hb
    exact ⟨hf1, hf2, hm1, hm2, hcl⟩
  · intro s hs hst aE bE ha hb
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
    exact hV.2.2.2.2.2.2 e he (by dsimp only at hst; rw [hst]; decide) aE bE ha hb

/-- Transfer `v2TcSemCachesValid` across any two heaps agreeing on all live cache entries. -/
theorem v2TcSemCachesValid_transfer {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {pfxNm0 pfxNm : LkName} {ngIdx0 ngIdx : Nat}
    {fvSt : SfFVarStore} {H1 H2 : LkHeapMap} {cs : SfTcCaches}
    (hMapBack : ∀ {es : List LkExprMapEntryVal},
      (es = cs.mInfer.es ∨ es = cs.mInferOnly.es ∨ es = cs.mWhnf.es ∨
       es = cs.mWhnfCore.es ∨ es = cs.mUnfold.es) →
      ∀ e ∈ es, e.state ≠ 0#32 → ∀ kE vE,
        LiveExprIn H2 e.key kE → LiveExprIn H2 e.val vE →
        LiveExprIn H1 e.key kE ∧ LiveExprIn H1 e.val vE ∧
        (∀ rE, LiveExprIn H1 e.val rE → LiveExprIn H2 e.val rE))
    (hPsetBack : ∀ {es : List LkExprPairEntryVal},
      (es = cs.pDefEq.es ∨ es = cs.pFail.es) →
      ∀ e ∈ es, e.state ≠ 0#64 → ∀ aE bE,
        LiveExprIn H2 e.a aE → LiveExprIn H2 e.b bE →
        LiveExprIn H1 e.a aE ∧ LiveExprIn H1 e.b bE)
    (hV : v2TcSemCachesValid bud env lkenv lps v pfxNm0 pfxNm ngIdx0 ngIdx fvSt H1 cs) :
    v2TcSemCachesValid bud env lkenv lps v pfxNm0 pfxNm ngIdx0 ngIdx fvSt H2 cs := by
  have hWhnf : ∀ {es : List LkExprMapEntryVal},
      (es = cs.mInfer.es ∨ es = cs.mInferOnly.es ∨ es = cs.mWhnf.es ∨
       es = cs.mWhnfCore.es ∨ es = cs.mUnfold.es) →
      v2TcSemWhnfMapValid bud env lkenv lps v pfxNm0 pfxNm ngIdx0 ngIdx fvSt H1 es →
      v2TcSemWhnfMapValid bud env lkenv lps v pfxNm0 pfxNm ngIdx0 ngIdx fvSt H2 es :=
    fun hEq hW e he hst kE vE hk2 hv2 =>
      let ⟨hk1, hv1, _⟩ := hMapBack hEq e he hst kE vE hk2 hv2
      hW e he hst kE vE hk1 hv1
  have hPost : ∀ {eE r}, (∀ rE, LiveExprIn H1 r rE → LiveExprIn H2 r rE) →
      v2ModeVTcInferPost bud env (fun _ _ _ _ _ _ => False) lkenv lps v H1 eE r →
      v2ModeVTcInferPost bud env (fun _ _ _ _ _ _ => False) lkenv lps v H2 eE r :=
    fun hF ⟨rE, e', r', u, hL, hnf, hlc, hnm, hcoh, htE, htR, huw, hub, hT, hS⟩ =>
      ⟨rE, e', r', u, hF rE hL, hnf, hlc, hnm, hcoh, htE, htR, huw, hub, hT, hS⟩
  refine ⟨?_, ?_, hWhnf (Or.inr (Or.inr (Or.inl rfl))) hV.2.2.1,
    hWhnf (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hV.2.2.2.1,
    hWhnf (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hV.2.2.2.2.1, ?_, ?_⟩
  · intro e he hst kE vE hk2 hv2
    obtain ⟨hk1, hv1, hF⟩ := hMapBack (Or.inl rfl) e he hst kE vE hk2 hv2
    obtain ⟨hf1, hf2, hm1, hm2, hcl, hop⟩ := hV.1 e he hst kE vE hk1 hv1
    exact ⟨hf1, hf2, hm1, hm2, fun hnf => ⟨hPost hF (hcl hnf).1, (hcl hnf).2⟩, hop⟩
  · intro e he hst kE vE hk2 hv2
    obtain ⟨hk1, hv1, hF⟩ := hMapBack (Or.inr (Or.inl rfl)) e he hst kE vE hk2 hv2
    obtain ⟨hf1, hf2, hm1, hm2, hso, hcl, hop⟩ := hV.2.1 e he hst kE vE hk1 hv1
    exact ⟨hf1, hf2, hm1, hm2, hso, fun hnf =>
      ⟨(hcl hnf).1, fun hwt => hPost hF ((hcl hnf).2.1 hwt), (hcl hnf).2.2⟩, hop⟩
  · intro e he hst aE bE ha2 hb2
    obtain ⟨ha1, hb1⟩ := hPsetBack (Or.inl rfl) e he hst aE bE ha2 hb2
    exact hV.2.2.2.2.2.1 e he hst aE bE ha1 hb1
  · intro e he hst aE bE ha2 hb2
    obtain ⟨ha1, hb1⟩ := hPsetBack (Or.inr rfl) e he hst aE bE ha2 hb2
    exact hV.2.2.2.2.2.2 e he hst aE bE ha1 hb1

/-! ## 2. Live Mode-V Kissat External Resource Invariant (`v2TcSemExtInv`) -/

/-- Exact Mode-V Kissat + caller-frame external resource invariant for `v2TcSemInv`. -/
@[expose] def v2TcSemExtInv (ro : RoState)
    (rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc : BitVec 64)
    (tcCap : Nat) (le0 err0 : BitVec 32)
    (bud : VBudget) (env : Spec.VEnv) (lkenv : LkEnv) (lps : List LkName) (v : Nat → Nat)
    (ed : LkDecodeEnvData) (hBag0 : Bag) (H1 : LkHeapMap) (mSlack0 : Mem 64)
    (F_out0 : Mem 64 → Prop)
    (H : LkHeapMap) (R_ext : BitVec 64 → Nat) (A_ext : AllocMap) (mExt : Mem 64) : Prop :=
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  R_ext = hBag0 ∧
  LkExtFramed A_ext (Eq mExt) ∧
  LkHeapLeOn (HeapReach H1 (rcSupp hBag0)) H1 H ∧
  ∃ (mH0 mRest0 : Mem 64)
    (pCb0 pExec0 nbTbl0 pins0 np0 rsl0 ev0 csH0 : BitVec 64)
    (blkCap0 pinCap0 : Nat) (pes0 : List PinEntryTuple) (mvM0 : UnivModeVBlob)
    (ext_out0 : AllocMap) (mOut0 mTbl0 : Mem 64),
    mRest0.inter mSlack0 = ∅ ∧ mH0.inter (mRest0.union mSlack0) = ∅ ∧
    mExt = mH0.union (mRest0.union mSlack0) ∧
    LkExtFramed A_ext
      (Eq mH0 ⋆ lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
       cell (t := i32) (opsRaw + 48#64) err0 ⋆
       cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
       cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
       cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0) ∧
    univDecodeModeVBlobPure mv_kissat = some mvM0 ∧
    ro.codeAddr "lk_sf_v2_accel_cb" = some pCb0 ∧
    ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec0 ∧
    ro.addr "lk_sf_native_bin_table" = some nbTbl0 ∧
    SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl0 mTbl0 ∧
    (∃ Rro, (Eq mTbl0 ⋆ Rro) ro.mem) ∧
    v2MvBlkMem rt blk pCb0 pExec0 nbTbl0 pins0 np0 rsl0 ev0 csH0 blkCap0 pinCap0 pes0
      mvM0 ext_out0 mOut0 (H, A_ext) hBag0 mH0 ∧
    v2MvBlkCacheAt bud env oc lkenv lps v envRaw blk rt ed H A_ext mH0 ∧
    (region (tc + 120#64) (tcCap - 120) ⋆
     lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
     cell (t := i32) (opsRaw + 48#64) err0 ⋆
     cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
     cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
     cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0) mRest0

theorem v2TcSemExtInv_framed {ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc
    tcCap le0 err0 bud env lkenv lps v ed hBag0 H1 mSlack0 F_out0 H R_ext A_ext mExt}
    (h : v2TcSemExtInv ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc
      tcCap le0 err0 bud env lkenv lps v ed hBag0 H1 mSlack0 F_out0 H R_ext A_ext mExt) :
    LkExtFramed A_ext (Eq mExt) := h.2.1

/-- Heap monotonicity of `v2TcSemExtInv` under `LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1`
(assuming `LkHeapWf H1`). -/
theorem v2TcSemExtInv_mono {ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc
    tcCap le0 err0 bud env lkenv lps v ed hBag0 Hinit mSlack0 F_out0 H0 H1 R_ext A_ext mExt}
    (hwf1 : LkHeapWf H1)
    (hle : LkHeapLeOn (HeapReach H0 (rcSupp R_ext)) H0 H1)
    (h : v2TcSemExtInv ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc
      tcCap le0 err0 bud env lkenv lps v ed hBag0 Hinit mSlack0 F_out0 H0 R_ext A_ext mExt) :
    v2TcSemExtInv ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc
      tcCap le0 err0 bud env lkenv lps v ed hBag0 Hinit mSlack0 F_out0 H1 R_ext A_ext mExt := by
  rcases h with ⟨rfl, hFr, hLeInit, mH0, mRest0, pCb0, pExec0, nbTbl0, pins0, np0, rsl0, ev0, csH0,
    blkCap0, pinCap0, pes0, mvM0, ext_out0, mOut0, mTbl0, hd1, hd2, hmEq, hAextSp, hKiss, hCb,
    hEx, hTblA, hTblM, hRo, hBlk, hMvC, hmRest0⟩
  have hBlk1 := dl_mvBlkMem_mono hle (fun _ _ _ hx => hx) hBlk
  have hMvC1 : v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv lps v envRaw blk rt
      ed H1 A_ext mH0 := by
    rcases hBlk with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      mvEnv, mvTc, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      rfl, hMvTc, hmH0⟩
    obtain ⟨mvEnv1, mvTc1, Rmv1, hTc1, hmH1, hS1⟩ := hMvC
    have hleMv : LkHeapLeOn (HeapReach H0 (rcSupp mvTc.bag)) H0 H1 :=
      hle.anti fun p hr => heapReach_mono_root (fun q hq => by
        dsimp only [rcSupp, bagAdd] at hq ⊢; omega) p hr
    have hMvTc1 : sfSafeTcInv (H1, A_ext) blk mvEnv mvTc :=
      (UnivV2LoopAlignDriverLoopStepBase.dl_alignTc_heap_mono hleMv hMvTc).1
    have hMemEq : mvTc.mem (H0, A_ext) blk rt 0#64 mvEnv =
        mvTc.mem (H1, A_ext) blk rt 0#64 mvEnv := by
      funext mx; simp only [LkDecodeTcStateData.mem, LkDecodeExprMapData.mem,
        LkDecodeExprPsetData.mem, lkDecodeModel, lkDecodeRawLive]
    -- Compare `(mvEnv1, mvTc1)` with `(mvEnv, mvTc)` via `cell64` loads on `mH0`!
    have hEnvEq : mvEnv1 = mvEnv := by
      have ⟨_, ha⟩ : ∃ R, (cell64 (blk + 16#64) mvEnv1 ⋆ R) mH0 :=
        ⟨_, by unfold LkDecodeTcStateData.mem at hmH1; fperm hmH1⟩
      have ⟨_, hb⟩ : ∃ R, (cell64 (blk + 16#64) mvEnv ⋆ R) mH0 :=
        ⟨_, by unfold LkDecodeTcStateData.mem at hmH0; fperm hmH0⟩
      exact Option.some.inj ((loadVal_cell64 ha).symm.trans (loadVal_cell64 hb))
    have hVerEq : mvTc1.envVer = mvTc.envVer := by
      have ⟨_, ha⟩ : ∃ R, (cell64 (blk + 208#64) mvTc1.envVer ⋆ R) mH0 :=
        ⟨_, by unfold LkDecodeTcStateData.mem at hmH1; fperm hmH1⟩
      have ⟨_, hb⟩ : ∃ R, (cell64 (blk + 208#64) mvTc.envVer ⋆ R) mH0 :=
        ⟨_, by unfold LkDecodeTcStateData.mem at hmH0; fperm hmH0⟩
      exact Option.some.inj ((loadVal_cell64 ha).symm.trans (loadVal_cell64 hb))
    have hPfxEq : mvTc1.ngPfx = mvTc.ngPfx := by
      have ⟨_, ha⟩ : ∃ R, (cell64 (blk + 24#64) mvTc1.ngPfx ⋆ R) mH0 :=
        ⟨_, by unfold LkDecodeTcStateData.mem lkNameGenMem at hmH1; fperm hmH1⟩
      have ⟨_, hb⟩ : ∃ R, (cell64 (blk + 24#64) mvTc.ngPfx ⋆ R) mH0 :=
        ⟨_, by unfold LkDecodeTcStateData.mem lkNameGenMem at hmH0; fperm hmH0⟩
      exact Option.some.inj ((loadVal_cell64 ha).symm.trans (loadVal_cell64 hb))
    have hIdxEq : mvTc1.ngIdx = mvTc.ngIdx := by
      have ⟨_, ha⟩ : ∃ R, (cell64 (blk + 24#64 + 8#64) mvTc1.ngIdx ⋆ R) mH0 :=
        ⟨_, by unfold LkDecodeTcStateData.mem lkNameGenMem at hmH1; fperm hmH1⟩
      have ⟨_, hb⟩ : ∃ R, (cell64 (blk + 24#64 + 8#64) mvTc.ngIdx ⋆ R) mH0 :=
        ⟨_, by unfold LkDecodeTcStateData.mem lkNameGenMem at hmH0; fperm hmH0⟩
      exact Option.some.inj ((loadVal_cell64 ha).symm.trans (loadVal_cell64 hb))
    have hMapSlotsEq : ∀ (mp1 mp2 : LkDecodeExprMapData) (off : BitVec 64)
        (P1 P2 : Mem 64 → Prop), sfSafeExprMapInv (H0, A_ext) mp1 →
        sfSafeExprMapInv (H0, A_ext) mp2 →
        (mp1.mem (H0, A_ext) off ⋆ P1) mH0 → (mp2.mem (H0, A_ext) off ⋆ P2) mH0 →
        mp1.slots = mp2.slots := by
      intro mp1 mp2 off P1 P2 h1 h2 ha hb
      have eq64 : ∀ {a v1 v2} {Q1 Q2 : Mem 64 → Prop},
          (cell64 a v1 ⋆ Q1) mH0 → (cell64 a v2 ⋆ Q2) mH0 → v1 = v2 := fun hx hy =>
        Option.some.inj ((loadVal_cell64 hx).symm.trans (loadVal_cell64 hy))
      have eq32 : ∀ {a v1 v2} {Q1 Q2 : Mem 64 → Prop},
          (cell (t := i32) a v1 ⋆ Q1) mH0 → (cell (t := i32) a v2 ⋆ Q2) mH0 → v1 = v2 :=
        fun hx hy => Option.some.inj
          ((loadVal_cell (by decide) hx).symm.trans (loadVal_cell (by decide) hy))
      have hdr : ∀ (mp : LkDecodeExprMapData) (P : Mem 64 → Prop),
          (mp.mem (H0, A_ext) off ⋆ P) mH0 →
          ∃ P', (TypeChecker.EngineWpState.lkExprMapMem off mp.es mp.cap mp.len ⋆
            (if mp.es = 0#64 then emp
             else UnivArenaTotalSafetyWpBase.lkExprMapSlotsMem mp.es mp.slots) ⋆ P') mH0 := by
        intro mp P hx; obtain ⟨mA, mB, hu, hd, hA, _⟩ := sep_iff.mp hx
        unfold LkDecodeExprMapData.mem at hA; by_cases hes : mp.es = 0#64
        · rw [ite_eq_left hes] at hA ⊢; rw [sep_emp, hes]
          exact ⟨Eq mB, sep_iff.mpr ⟨mA, mB, hu, hd, hA.2.2, rfl⟩⟩
        · rw [ite_eq_right hes] at hA ⊢; cases htk : mp.tokEs with
          | none => rw [htk] at hA; exact False.elim hA
          | some _ => rw [htk] at hA; have t := sep_iff.mpr ⟨mA, mB, hu, hd, hA.2.2.2, rfl⟩
                      exact ⟨_, by fperm t⟩
      obtain ⟨P1', h1'⟩ := hdr mp1 P1 ha; obtain ⟨P2', h2'⟩ := hdr mp2 P2 hb
      unfold TypeChecker.EngineWpState.lkExprMapMem at h1' h2'
      have hEs := eq64 (a := off) (by fperm h1') (by fperm h2')
      have hCap := eq64 (a := off + 8#64) (by fperm h1') (by fperm h2')
      by_cases hes : mp1.es = 0#64
      · rw [(h1.1 hes).2.2.1, (h2.1 (hEs.symm.trans hes)).2.2.1]
      · have hes2 : mp2.es ≠ 0#64 := fun h => hes (hEs.trans h)
        rw [ite_eq_right hes] at h1'; rw [ite_eq_right hes2, ← hEs] at h2'
        have hLen : mp1.slots.length = mp2.slots.length := by
          rw [(h1.2 hes).2.2.2.2.2.2.1, (h2.2 hes2).2.2.2.2.2.2.1, hCap]
        have aux : ∀ {base : BitVec 64} {s1 s2 : List LkExprMapSlot} {Q1 Q2 : Mem 64 → Prop},
            s1.length = s2.length →
            (UnivArenaTotalSafetyWpBase.lkExprMapSlotsMem base s1 ⋆ Q1) mH0 →
            (UnivArenaTotalSafetyWpBase.lkExprMapSlotsMem base s2 ⋆ Q2) mH0 → s1 = s2 := by
          intro base s1; induction s1 generalizing base with
          | nil => intro s2 _ _ hl _ _; cases s2 <;> simp at hl ⊢
          | cons a as ih =>
            intro s2 Q1 Q2 hl hx hy; cases s2 with
            | nil => simp at hl
            | cons b bs =>
              unfold UnivArenaTotalSafetyWpBase.lkExprMapSlotsMem at hx hy
              rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
              unfold LkExprMapSlot.atPtr at hx hy; dsimp only at hx hy
              have e0 := eq64 (a := base) (by fperm hx) (by fperm hy)
              have e1 := eq64 (a := base + 8#64) (by fperm hx) (by fperm hy)
              have e2 := eq32 (a := base + 16#64) (by fperm hx) (by fperm hy)
              have e3 := eq32 (a := base + 20#64) (by fperm hx) (by fperm hy)
              subst e0 e1 e2 e3; exact congrArg _ (ih (Nat.succ.inj hl) (by fperm hx) (by fperm hy))
        exact aux hLen (by fperm h1') (by fperm h2')
    have hPsetSlotsEq : ∀ (sp1 sp2 : LkDecodeExprPsetData) (off : BitVec 64)
        (P1 P2 : Mem 64 → Prop), sfSafeExprPsetInv (H0, A_ext) sp1 →
        sfSafeExprPsetInv (H0, A_ext) sp2 →
        (sp1.mem (H0, A_ext) off ⋆ P1) mH0 → (sp2.mem (H0, A_ext) off ⋆ P2) mH0 →
        sp1.slots = sp2.slots := by
      intro sp1 sp2 off P1 P2 h1 h2 ha hb
      have eq64 : ∀ {a v1 v2} {Q1 Q2 : Mem 64 → Prop},
          (cell64 a v1 ⋆ Q1) mH0 → (cell64 a v2 ⋆ Q2) mH0 → v1 = v2 := fun hx hy =>
        Option.some.inj ((loadVal_cell64 hx).symm.trans (loadVal_cell64 hy))
      have eq32 : ∀ {a v1 v2} {Q1 Q2 : Mem 64 → Prop},
          (cell (t := i32) a v1 ⋆ Q1) mH0 → (cell (t := i32) a v2 ⋆ Q2) mH0 → v1 = v2 :=
        fun hx hy => Option.some.inj
          ((loadVal_cell (by decide) hx).symm.trans (loadVal_cell (by decide) hy))
      have hdr : ∀ (sp : LkDecodeExprPsetData) (P : Mem 64 → Prop),
          (sp.mem (H0, A_ext) off ⋆ P) mH0 →
          ∃ P', (TypeChecker.EngineWpState.lkExprPsetMem off sp.es sp.cap sp.len ⋆
            (if sp.es = 0#64 then emp
             else UnivArenaTotalSafetyWpBase.lkExprPsetSlotsMem sp.es sp.slots) ⋆ P') mH0 := by
        intro sp P hx; obtain ⟨mA, mB, hu, hd, hA, _⟩ := sep_iff.mp hx
        unfold LkDecodeExprPsetData.mem at hA; by_cases hes : sp.es = 0#64
        · rw [ite_eq_left hes] at hA ⊢; rw [sep_emp, hes]
          exact ⟨Eq mB, sep_iff.mpr ⟨mA, mB, hu, hd, hA.2.2, rfl⟩⟩
        · rw [ite_eq_right hes] at hA ⊢; cases htk : sp.tokEs with
          | none => rw [htk] at hA; exact False.elim hA
          | some _ => rw [htk] at hA; have t := sep_iff.mpr ⟨mA, mB, hu, hd, hA.2.2.2, rfl⟩
                      exact ⟨_, by fperm t⟩
      obtain ⟨P1', h1'⟩ := hdr sp1 P1 ha; obtain ⟨P2', h2'⟩ := hdr sp2 P2 hb
      unfold TypeChecker.EngineWpState.lkExprPsetMem at h1' h2'
      have hEs := eq64 (a := off) (by fperm h1') (by fperm h2')
      have hCap := eq64 (a := off + 8#64) (by fperm h1') (by fperm h2')
      by_cases hes : sp1.es = 0#64
      · rw [(h1.1 hes).2.2.1, (h2.1 (hEs.symm.trans hes)).2.2.1]
      · have hes2 : sp2.es ≠ 0#64 := fun h => hes (hEs.trans h)
        rw [ite_eq_right hes] at h1'; rw [ite_eq_right hes2, ← hEs] at h2'
        have hLen : sp1.slots.length = sp2.slots.length := by
          rw [(h1.2 hes).2.2.2.2.2.2.1, (h2.2 hes2).2.2.2.2.2.2.1, hCap]
        have aux : ∀ {base : BitVec 64} {s1 s2 : List LkExprPsetSlot} {Q1 Q2 : Mem 64 → Prop},
            s1.length = s2.length →
            (UnivArenaTotalSafetyWpBase.lkExprPsetSlotsMem base s1 ⋆ Q1) mH0 →
            (UnivArenaTotalSafetyWpBase.lkExprPsetSlotsMem base s2 ⋆ Q2) mH0 → s1 = s2 := by
          intro base s1; induction s1 generalizing base with
          | nil => intro s2 _ _ hl _ _; cases s2 <;> simp at hl ⊢
          | cons a as ih =>
            intro s2 Q1 Q2 hl hx hy; cases s2 with
            | nil => simp at hl
            | cons b bs =>
              unfold UnivArenaTotalSafetyWpBase.lkExprPsetSlotsMem at hx hy
              rcases a with ⟨a0, a1, a2, a3, a4⟩; rcases b with ⟨b0, b1, b2, b3, b4⟩
              unfold LkExprPsetSlot.atPtr at hx hy; dsimp only at hx hy
              have e0 := eq64 (a := base) (by fperm hx) (by fperm hy)
              have e1 := eq64 (a := base + 8#64) (by fperm hx) (by fperm hy)
              have e2 := eq32 (a := base + 16#64) (by fperm hx) (by fperm hy)
              have e3 := eq32 (a := base + 20#64) (by fperm hx) (by fperm hy)
              have e4 := eq64 (a := base + 24#64) (by fperm hx) (by fperm hy)
              subst e0 e1 e2 e3 e4
              exact congrArg _ (ih (Nat.succ.inj hl) (by fperm hx) (by fperm hy))
        exact aux hLen (by fperm h1') (by fperm h2')
    have hc0 := hMapSlotsEq _ _ (blk + 40#64) _ _ hTc1.2.2.2.1 hMvTc.1.2.2.2.1
      (by unfold LkDecodeTcStateData.mem at hmH1; fperm hmH1)
      (by unfold LkDecodeTcStateData.mem at hmH0; fperm hmH0)
    have hc1 := hMapSlotsEq _ _ (blk + 64#64) _ _ hTc1.2.2.2.2.1 hMvTc.1.2.2.2.2.1
      (by unfold LkDecodeTcStateData.mem at hmH1; fperm hmH1)
      (by unfold LkDecodeTcStateData.mem at hmH0; fperm hmH0)
    have hc2 := hMapSlotsEq _ _ (blk + 88#64) _ _ hTc1.2.2.2.2.2.1 hMvTc.1.2.2.2.2.2.1
      (by unfold LkDecodeTcStateData.mem at hmH1; fperm hmH1)
      (by unfold LkDecodeTcStateData.mem at hmH0; fperm hmH0)
    have hc3 := hMapSlotsEq _ _ (blk + 112#64) _ _ hTc1.2.2.2.2.2.2.1 hMvTc.1.2.2.2.2.2.2.1
      (by unfold LkDecodeTcStateData.mem at hmH1; fperm hmH1)
      (by unfold LkDecodeTcStateData.mem at hmH0; fperm hmH0)
    have hc4 := hMapSlotsEq _ _ (blk + 136#64) _ _ hTc1.2.2.2.2.2.2.2.1 hMvTc.1.2.2.2.2.2.2.2.1
      (by unfold LkDecodeTcStateData.mem at hmH1; fperm hmH1)
      (by unfold LkDecodeTcStateData.mem at hmH0; fperm hmH0)
    have hs0 := hPsetSlotsEq _ _ (blk + 160#64) _ _ hTc1.2.2.2.2.2.2.2.2.1
      hMvTc.1.2.2.2.2.2.2.2.2.1 (by unfold LkDecodeTcStateData.mem at hmH1; fperm hmH1)
      (by unfold LkDecodeTcStateData.mem at hmH0; fperm hmH0)
    have hs1 := hPsetSlotsEq _ _ (blk + 184#64) _ _ hTc1.2.2.2.2.2.2.2.2.2
      hMvTc.1.2.2.2.2.2.2.2.2.2 (by unfold LkDecodeTcStateData.mem at hmH1; fperm hmH1)
      (by unfold LkDecodeTcStateData.mem at hmH0; fperm hmH0)
    refine ⟨mvEnv, mvTc, _, hMvTc1, by rw [← hMemEq]; fperm hmH0, ?_⟩
    rcases hS1 with hNe | hSt | ⟨hVeq, mvPfx, hPfx, hVal⟩
    · exact Or.inl (hEnvEq ▸ hNe)
    · right; left
      rcases hSt with hE | ⟨v0, hv0, hEq⟩
      · exact Or.inl ⟨hc0 ▸ hE.1, hc1 ▸ hE.2.1, hc2 ▸ hE.2.2.1, hc3 ▸ hE.2.2.2.1,
          hc4 ▸ hE.2.2.2.2.1, hs0 ▸ hE.2.2.2.2.2.1, hs1 ▸ hE.2.2.2.2.2.2⟩
      · exact Or.inr ⟨v0, hv0, hVerEq.symm.trans hEq⟩
    · right; right
      have hPfx1 : LiveNameIn H1 mvTc.ngPfx mvPfx := liveNameIn_mono_on hleMv (heapClosed_reach _ _)
        (TwoZoneReach.root (by
          unfold rcSupp LkDecodeTcStateData.bag bagAdd bagSingle; simp only [↓reduceIte]; omega))
        (hPfxEq ▸ hPfx)
      have hVal0 : v2ModeVTcCachesValid bud env (fun _ _ _ _ _ _ => False) lkenv lps v mvPfx
          H0 mvTc := by
        unfold v2ModeVTcCachesValid v2ModeVTcWhnfMapValid at hVal ⊢
        rw [← hc0, ← hc1, ← hc2, ← hc3, ← hc4, ← hs0, ← hs1, ← hIdxEq]; exact hVal
      exact ⟨hVerEq.symm.trans hVeq, mvPfx, hPfx1, tc_cachesValid_mono_on hMvTc.1 hwf1 hleMv hVal0⟩
  exact ⟨rfl, hFr, lkHeapLeOn_reach_trans hLeInit hle, mH0, mRest0, pCb0, pExec0, nbTbl0, pins0,
    np0, rsl0, ev0, csH0, blkCap0, pinCap0, pes0, mvM0, ext_out0, mOut0, mTbl0, hd1, hd2, hmEq,
    hAextSp, hKiss, hCb, hEx, hTblA, hTblM, hRo, hBlk1, hMvC1, hmRest0⟩

/-- Exact `SfTcMemSafeCfg` from a concrete `v2ModeVTcInvHLe` call state. -/
@[expose] def v2Tc4MkCfg (rt envRaw envVer stRaw tc blk : BitVec 64)
    (lkenv : LkEnv) (R_env : Bag) (H1 : LkHeapMap) (mEnv0 : Mem 64)
    (htc8 : tc + 8#64 ≠ 0#64) (hrtNe : rt ≠ 0#64) (henvNe : envRaw ≠ 0#64)
    (hNonInd : v2TcLkEnvNonIndBound8 lkenv) : SfTcMemSafeCfg :=
  { M := 0
    rt := rt
    pool := 0#64
    envP := envRaw
    envVer := envVer
    st := stRaw
    tc := tc
    hooks := blk + 400#64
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

end

/-! ## 3. Private Spatial, `AllocMap`, & Cache-Mask Transfer Helpers -/

private theorem br_ed_slots_eq_entries (base : BitVec 64) (ss : List LkEnvSlot) :
    lkEnvSlots base ss =
      lkEnvEntriesMem base (ss.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩) := by
  induction ss generalizing base with
  | nil => rfl
  | cons s tl ih =>
    simp only [List.map_cons, lkEnvSlots, lkEnvEntriesMem, LkEnvSlot.atPtr, LkEnvEntryVal.atPtr,
      ih (base + 32#64)]

private theorem br_ed_bag_pos {ss : List LkEnvSlot} {s : LkEnvSlot}
    (hs : s ∈ ss) (hu : (s.state &&& 3#64) = 1#64) :
    0 < bagOfEnvSlots ss s.name ∧ 0 < bagOfEnvSlots ss s.cinfo := by
  induction ss with
  | nil => cases hs
  | cons x xs ih =>
    dsimp only [bagOfEnvSlots]
    rcases List.mem_cons.mp hs with rfl | htl
    · rw [ite_eq_left hu]
      exact ⟨bagAdd_pos_left (bagSingle_pos _),
             bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))⟩
    · obtain ⟨h1, h2⟩ := ih htl
      by_cases hx : (x.state &&& 3#64) = 1#64
      · rw [ite_eq_left hx]
        exact ⟨bagAdd_pos_right (bagAdd_pos_right h1), bagAdd_pos_right (bagAdd_pos_right h2)⟩
      · rw [ite_eq_right hx]; exact ⟨h1, h2⟩

private theorem br_envData_to_cov {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {R_env : Bag} {lkenv : LkEnv} {m : Mem 64}
    (hInv : sfSafeEnvInv (H, ext) envRaw ed)
    (hSub : ∀ q, ed.bag q ≤ R_env q)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ nm ci, LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci)
    (hm : ed.mem (H, ext) envRaw m) :
    (lkEnvLiveMemVerCov H R_env envRaw ed.ver lkenv ⋆
      (if ed.es = 0#64 then emp
       else match ed.tokEs with
            | some allocSz => lkDecodeModel.rawSlack ed.es (ed.cap.toNat * 32) allocSz
            | none => fun _ => False)) m := by
  rcases hInv with ⟨hne, h0, h1⟩
  unfold LkDecodeEnvData.mem at hm
  by_cases hes : ed.es = 0#64
  · rw [ite_eq_left hes] at hm ⊢
    obtain ⟨hcap0, hlen0, _, hsl0, _⟩ := h0 hes
    have hm1 : (lkEnvStructMem envRaw 0#64 0#64 0#64 ed.tombs ed.qi ed.tl ⋆
        cell64 (envRaw + 40#64) ed.ver ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
        cell64 (envRaw + 56#64) ed.upGen ⋆ emp) m := by
      unfold lkEnvFullMem at hm; rw [hcap0, hlen0] at hm; rw [sep_emp]; fperm hm.2.2
    rw [sep_emp]
    refine ⟨⟨hne, 0#64, 0#64, 0#64, ed.tombs, ed.ver, ed.upGen, ed.qi, ed.tl, [],
      hQi, hTl, rfl, (fun h => absurd rfl h), (fun _ h => by cases h),
      (fun nm ci hf => by obtain ⟨ent, hent, _⟩ := hCmp nm ci hf; rw [hsl0] at hent; cases hent),
      (by simp only [↓reduceIte]; exact hm1)⟩,
      ⟨_, by unfold lkEnvStructMem at hm1; fperm hm1⟩, fun cap' Rc hRc hcapNe' => by
        have hEq := Option.some.inj
          ((loadVal_cell64 (by unfold lkEnvStructMem at hm1; fperm hm1)).symm.trans
            (loadVal_cell64 hRc))
        exact absurd hEq.symm hcapNe'⟩
  · rw [ite_eq_right hes] at hm ⊢
    obtain ⟨hcapPos, hpow, hcapLt, _, _, htok, hsl, _⟩ := h1 hes
    rw [htok] at hm ⊢
    rcases hm with ⟨_, _, hsp⟩
    have hcapNe : ed.cap ≠ 0#64 := fun h => by rw [h] at hcapPos; simp at hcapPos
    let sls := ed.slots.map fun s => (⟨s.name, s.hash, s.cinfo, s.state⟩ : LkEnvEntryVal)
    have hsp' : ((lkEnvStructMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ⋆
        cell64 (envRaw + 40#64) ed.ver ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
        cell64 (envRaw + 56#64) ed.upGen ⋆ lkEnvEntriesMem ed.es sls) ⋆
        lkDecodeModel.rawSlack ed.es (ed.cap.toNat * 32) (allocCap (ed.cap.toNat * 32))) m := by
      unfold lkEnvFullMem at hsp; rw [← br_ed_slots_eq_entries]; fperm hsp
    refine sep_mono (P' := lkEnvLiveMemVerCov H R_env envRaw ed.ver lkenv) (fun mE hmE => ?_) hsp'
    refine ⟨⟨hne, ed.es, ed.cap, ed.len, ed.tombs, ed.ver, ed.upGen, ed.qi, ed.tl, sls,
      hQi, hTl, by simp [sls, hsl], fun _ => hes, ?_, ?_,
      by rw [ite_eq_right hcapNe]; exact hmE⟩,
      ⟨_, by unfold lkEnvStructMem at hmE; fperm hmE⟩, fun cap' Rc hRc _ => ?_⟩
    · intro ent hent hst
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hent
      obtain ⟨hnPos, hcPos⟩ := br_ed_bag_pos hs hst
      exact ⟨TwoZoneReach.root (Nat.lt_of_lt_of_le hnPos (hSub _)),
        TwoZoneReach.root (Nat.lt_of_lt_of_le hcPos (hSub _)), hSnd s hs hst⟩
    · intro nm ci hf
      obtain ⟨s, hs, hst, hnm, hh, hci⟩ := hCmp nm ci hf
      exact ⟨⟨s.name, s.hash, s.cinfo, s.state⟩, List.mem_map_of_mem hs, hst, hnm, hh, hci⟩
    · have hEq := Option.some.inj
        ((loadVal_cell64 (by unfold lkEnvStructMem at hmE; fperm hmE)).symm.trans
          (loadVal_cell64 hRc))
      subst hEq; exact ⟨hpow, hcapLt⟩

private theorem br_ed_mem_heap_indep {HA HB : LkHeapMap} {extA extB : AllocMap}
    {envRaw : BitVec 64} {ed : LkDecodeEnvData} {m : Mem 64}
    (hEsKeep : ed.es ≠ 0#64 → ∀ c, extA ed.es = some c → extB ed.es = some c)
    (hm : ed.mem (HA, extA) envRaw m) : ed.mem (HB, extB) envRaw m := by
  unfold LkDecodeEnvData.mem at hm ⊢
  by_cases hes : ed.es = 0#64
  · rw [ite_eq_left hes] at hm ⊢; exact hm
  · rw [ite_eq_right hes] at hm ⊢
    cases htk : ed.tokEs with
    | none => simp [htk] at hm
    | some aSz =>
      simp only [htk] at hm ⊢
      rcases hm with ⟨h1, ⟨hExt, h2, h3, h4, h5⟩, hsp⟩
      exact ⟨h1, ⟨hEsKeep hes aSz hExt, h2, h3, h4, h5⟩, hsp⟩

private theorem br_disj_mem_not_in {m1 m2 : Mem 64} (hd : m1.inter m2 = ∅) {q : BitVec 64}
    (h1 : q ∈ m1) : q ∉ m2 := fun h2 => by
  have hin : q ∈ m1.inter m2 := ExtHashMap.mem_inter_iff.mpr ⟨h1, h2⟩
  rw [hd] at hin; simp at hin

private theorem br_union_disj {m1 m2 m3 : Mem 64}
    (h12 : m1.inter m2 = ∅) (h13 : m1.inter m3 = ∅) : m1.inter (m2.union m3) = ∅ := by
  apply ExtHashMap.ext_getElem?; intro k
  simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
  by_cases hk : k ∈ m2.union m3
  · rw [ite_eq_left hk]; refine ExtHashMap.getElem?_eq_none fun h1 => ?_
    rcases ExtHashMap.mem_union_iff.mp hk with h2 | h3
    · exact br_disj_mem_not_in h12 h1 h2
    · exact br_disj_mem_not_in h13 h1 h3
  · rw [ite_eq_right hk]

private theorem br_envData_es_mem_direct {envRaw es cap len tom ver up : BitVec 64}
    {qi tl : BitVec 32} {ss : List LkEnvSlot} {mE : Mem 64}
    (hpos : 0 < ss.length)
    (hm : (lkEnvStructMem envRaw es cap len tom qi tl ⋆
      cell64 (envRaw + 40#64) ver ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
      cell64 (envRaw + 56#64) up ⋆ lkEnvSlots es ss) mE) :
    es ∈ mE := by
  cases ss with
  | nil => simp at hpos
  | cons s _ =>
    exact sep_mem_of_left (by unfold lkEnvSlots LkEnvSlot.atPtr at hm; fperm hm :
      (cell64 es s.name ⋆ _) mE) fun _ hc => dl_cell64_base hc

private theorem br_union_assoc (m1 m2 m3 : Mem 64) :
    (m1.union m2).union m3 = m1.union (m2.union m3) := by
  apply ExtHashMap.ext_getElem?; intro k
  simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
  cases m1[k]? <;> cases m2[k]? <;> cases m3[k]? <;> rfl

private theorem br_sfCaches_bufLive_framed {H : LkHeapMap} {R_pin : BitVec 64 → Nat}
    {st : BitVec 64} {cs : SfTcCaches} (hcs : SfMemSafeCachesWf H R_pin cs) :
    LkExtFramed cs.bufLive (cs.mem st) :=
  UnivTcTotalTermBase.sfMemSafeCachesWf_extFramed hcs

private theorem br_tcCacheBufs_sub_ext {H : LkHeapMap} {ext : AllocMap}
    {stRaw rt pool envRaw : BitVec 64} {td : LkDecodeTcStateData} {m : Mem 64}
    (hm : td.mem (H, ext) stRaw rt pool envRaw m) {q : BitVec 64} {c : Nat}
    (hq : v2TcCacheBufs td q = some c) : ext q = some c := by
  have hIns : ∀ {A : AllocMap} {es : BitVec 64} {tok : Option Nat},
      (∀ q' c', A q' = some c' → ext q' = some c') →
      (es ≠ 0#64 → ∀ aSz, tok = some aSz → ext es = some aSz) →
      ∀ q' c', (if es = 0#64 then A else (match tok with
        | some k => AllocMap.insert A es k
        | none => A)) q' = some c' → ext q' = some c' := by
    intro A es tok hA hE q' c' h1
    by_cases h0 : es = 0#64
    · rw [ite_eq_left h0] at h1; exact hA q' c' h1
    · rw [ite_eq_right h0] at h1
      cases htk : tok with
      | none => rw [htk] at h1; exact hA q' c' h1
      | some aSz =>
        rw [htk] at h1; dsimp only at h1
        by_cases hqe : q' = es
        · subst hqe; rw [AllocMap.insert_self] at h1; injection h1 with hc; subst hc
          exact hE h0 aSz htk
        · rw [AllocMap.insert_ne _ hqe] at h1; exact hA q' c' h1
  have hM : ∀ {d : LkDecodeExprMapData} {off : BitVec 64} {R : Mem 64 → Prop},
      (d.mem (H, ext) off ⋆ R) m →
      d.es ≠ 0#64 → ∀ aSz, d.tokEs = some aSz → ext d.es = some aSz := by
    intro d off R hx hes aSz htk
    obtain ⟨m1, _, _, _, hm1, _⟩ := sep_iff.mp hx
    unfold LkDecodeExprMapData.mem at hm1; rw [ite_eq_right hes, htk] at hm1
    exact hm1.2.2.1.1
  have hP : ∀ {d : LkDecodeExprPsetData} {off : BitVec 64} {R : Mem 64 → Prop},
      (d.mem (H, ext) off ⋆ R) m →
      d.es ≠ 0#64 → ∀ aSz, d.tokEs = some aSz → ext d.es = some aSz := by
    intro d off R hx hes aSz htk
    obtain ⟨m1, _, _, _, hm1, _⟩ := sep_iff.mp hx
    unfold LkDecodeExprPsetData.mem at hm1; rw [ite_eq_right hes, htk] at hm1
    exact hm1.2.2.1.1
  unfold LkDecodeTcStateData.mem at hm
  exact hIns (hIns (hIns (hIns (hIns (hIns (hIns (fun _ _ h => by cases h)
    (hM (by fperm hm))) (hM (by fperm hm))) (hM (by fperm hm)))
    (hM (by fperm hm))) (hM (by fperm hm))) (hP (by fperm hm))) (hP (by fperm hm)) q c hq

private theorem br_caches_mask_transfer {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {pfxNm0 pfxNm : LkName} {ngIdx0 ngIdx : Nat}
    {fvSt : SfFVarStore} {H_sub H_real : LkHeapMap} {roots : BitVec 64 → Prop}
    {R_pin : BitVec 64 → Nat} {cs : SfTcCaches}
    (hSub : LkHeapStrictSub H_sub H_real roots)
    (hCsWf : SfMemSafeCachesWf H_real R_pin cs)
    (hRoots : ∀ q, 0 < sfTcCachesMapRc cs q + R_pin q → roots q) :
    (v2TcSemCachesValid bud env lkenv lps v pfxNm0 pfxNm ngIdx0 ngIdx fvSt H_real cs →
     v2TcSemCachesValid bud env lkenv lps v pfxNm0 pfxNm ngIdx0 ngIdx fvSt
       (lkHeapMaskTwoZone H_sub) cs) ∧
    (v2TcSemCachesValid bud env lkenv lps v pfxNm0 pfxNm ngIdx0 ngIdx fvSt
       (lkHeapMaskTwoZone H_sub) cs →
     v2TcSemCachesValid bud env lkenv lps v pfxNm0 pfxNm ngIdx0 ngIdx fvSt H_real cs) := by
  have hLeR : H_sub ⊆_heap H_real := lkHeapStrictSub_le hSub
  have hLeToSub : LkHeapLeOn (HeapReach H_real roots) H_real H_sub := fun p o hr hp =>
    ⟨o, hSub.2.2.2 p o hr hp, rfl, rfl, rfl, rfl⟩
  have hMaskToReal : ∀ p e, LiveExprIn (lkHeapMaskTwoZone H_sub) p e → LiveExprIn H_real p e :=
    fun p e h => liveExprIn_mono hLeR (liveExprIn_mask_iff.mp h)
  have hRealToMask : ∀ p e, HeapReach H_real roots p → LiveExprIn H_real p e →
      LiveExprIn (lkHeapMaskTwoZone H_sub) p e := fun p e hr h =>
    liveExprIn_mask_iff.mpr (liveExprIn_mono_on hLeToSub (heapClosed_reach _ _) hr h)
  have hMapReach : ∀ {es : List LkExprMapEntryVal},
      (es = cs.mInfer.es ∨ es = cs.mInferOnly.es ∨ es = cs.mWhnf.es ∨
       es = cs.mWhnfCore.es ∨ es = cs.mUnfold.es) →
      ∀ e ∈ es, e.state ≠ 0#32 →
        HeapReach H_real roots e.key ∧ HeapReach H_real roots e.val := by
    intro es hEq e he hst
    have hSlotPos : 0 < UnivTcCicUnifiedWpBase.sfMapSlotRc es e.key ∧
        0 < UnivTcCicUnifiedWpBase.sfMapSlotRc es e.val := by
      have aux : ∀ (xs : List LkExprMapEntryVal), e ∈ xs → e.state ≠ 0#32 →
          0 < UnivTcCicUnifiedWpBase.sfMapSlotRc xs e.key ∧
          0 < UnivTcCicUnifiedWpBase.sfMapSlotRc xs e.val := by
        intro xs; induction xs with
        | nil => intro h; cases h
        | cons x tl ih =>
          intro hm hs; rcases List.mem_cons.mp hm with rfl | htl
          · unfold UnivTcCicUnifiedWpBase.sfMapSlotRc
            rw [ite_eq_left hs, ite_eq_left hs]; dsimp only [rcUnit]; simp only [↓reduceIte]; omega
          · obtain ⟨h1, h2⟩ := ih htl hs
            unfold UnivTcCicUnifiedWpBase.sfMapSlotRc
            by_cases hx : x.state ≠ 0#32
            · rw [ite_eq_left hx]; omega
            · rw [ite_eq_right hx]; omega
      exact aux es he hst
    have hPos : ∀ q, 0 < UnivTcCicUnifiedWpBase.sfMapSlotRc es q → roots q := fun q hq => by
      refine hRoots q ?_
      unfold sfTcCachesMapRc
      rcases hEq with rfl | rfl | rfl | rfl | rfl <;> omega
    exact ⟨TwoZoneReach.root (hPos _ hSlotPos.1), TwoZoneReach.root (hPos _ hSlotPos.2)⟩
  have hPsetReach : ∀ {es : List LkExprPairEntryVal},
      (es = cs.pDefEq.es ∨ es = cs.pFail.es) →
      ∀ e ∈ es, e.state ≠ 0#64 →
        HeapReach H_real roots e.a ∧ HeapReach H_real roots e.b := by
    intro es hEq e he hst
    rcases hEq with rfl | rfl
    · obtain ⟨ha, hb⟩ := hCsWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e he hst
      exact ⟨heapReach_mono_root (fun q hq => hRoots q (by dsimp only [rcSupp] at hq; omega)) _ ha,
             heapReach_mono_root (fun q hq => hRoots q (by dsimp only [rcSupp] at hq; omega)) _ hb⟩
    · obtain ⟨ha, hb⟩ := hCsWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e he hst
      exact ⟨heapReach_mono_root (fun q hq => hRoots q (by dsimp only [rcSupp] at hq; omega)) _ ha,
             heapReach_mono_root (fun q hq => hRoots q (by dsimp only [rcSupp] at hq; omega)) _ hb⟩
  refine ⟨?_, ?_⟩
  · refine v2TcSemCachesValid_transfer
      (fun hEq e he hst kE vE hk hv =>
        let ⟨_, hRv⟩ := hMapReach hEq e he hst
        ⟨hMaskToReal _ _ hk, hMaskToReal _ _ hv, fun rE hr => hRealToMask _ _ hRv hr⟩)
      (fun _ e he hst aE bE ha hb => ⟨hMaskToReal _ _ ha, hMaskToReal _ _ hb⟩)
  · refine v2TcSemCachesValid_transfer
      (fun hEq e he hst kE vE hk hv =>
        let ⟨hRk, hRv⟩ := hMapReach hEq e he hst
        ⟨hRealToMask _ _ hRk hk, hRealToMask _ _ hRv hv, fun rE hr => hMaskToReal _ _ hr⟩)
      (fun hEq e he hst aE bE ha hb =>
        let ⟨hRa, hRb⟩ := hPsetReach hEq e he hst
        ⟨hRealToMask _ _ hRa ha, hRealToMask _ _ hRb hb⟩)

private theorem br_tcMem_ext_mono {H : LkHeapMap} {extA extB : AllocMap}
    {stRaw rt pool envRaw : BitVec 64} {td : LkDecodeTcStateData} {m : Mem 64}
    (hKeep : ∀ q c, q ∈ m → extA q = some c → extB q = some c)
    (hm : td.mem (H, extA) stRaw rt pool envRaw m) :
    td.mem (H, extB) stRaw rt pool envRaw m := by
  have hMap : ∀ {d : LkDecodeExprMapData} {off : BitVec 64} {mx : Mem 64},
      (∀ q c, q ∈ mx → extA q = some c → extB q = some c) →
      d.mem (H, extA) off mx → d.mem (H, extB) off mx := by
    intro d off mx hK hmx; unfold LkDecodeExprMapData.mem at hmx ⊢
    by_cases hes : d.es = 0#64
    · rw [ite_eq_left hes] at hmx ⊢; exact hmx
    · rw [ite_eq_right hes] at hmx ⊢
      cases htk : d.tokEs with
      | none => simp [htk] at hmx
      | some aSz =>
        simp only [htk] at hmx ⊢
        rcases hmx with ⟨h1, h2, ⟨hExt, h3, h4, h5, h6⟩, hsp⟩
        have hIn : d.es ∈ mx := by
          have hReg : (region d.es aSz ⋆
              TypeChecker.EngineWpState.lkExprMapMem off d.es d.cap d.len) mx := by
            have hS := sep_mono (P := UnivArenaTotalSafetyWpBase.lkExprMapSlotsMem d.es d.slots)
              (fun _ hs => by
                have hr := UnivTcCacheExitBase.ce_mapSlots_to_region d.slots (by rw [h1]; omega) hs
                rwa [h1] at hr)
              (by fperm hsp : (UnivArenaTotalSafetyWpBase.lkExprMapSlotsMem d.es d.slots ⋆
                (lkDecodeModel.rawSlack d.es (d.cap.toNat * 24) aSz ⋆
                 TypeChecker.EngineWpState.lkExprMapMem off d.es d.cap d.len)) mx)
            have hS2 : ((region d.es (d.cap.toNat * 24) ⋆
                region (d.es + BitVec.ofNat 64 (d.cap.toNat * 24)) (aSz - d.cap.toNat * 24)) ⋆
                TypeChecker.EngineWpState.lkExprMapMem off d.es d.cap d.len) mx := by
              dsimp only [lkDecodeModel, lkDecodeRawSlack] at hS; fperm hS
            rwa [region_merge_eq (a := d.es) (n1 := d.cap.toNat * 24)
              (n2 := aSz - d.cap.toNat * 24) (n := aSz) (by omega) (by omega)] at hS2
          exact sep_mem_of_left hReg (fun _ hr => mem_dom_of_region_pos (by omega) hr)
        exact ⟨h1, h2, ⟨hK d.es aSz hIn hExt, h3, h4, h5, h6⟩, hsp⟩
  have hPset : ∀ {d : LkDecodeExprPsetData} {off : BitVec 64} {mx : Mem 64},
      (∀ q c, q ∈ mx → extA q = some c → extB q = some c) →
      d.mem (H, extA) off mx → d.mem (H, extB) off mx := by
    intro d off mx hK hmx; unfold LkDecodeExprPsetData.mem at hmx ⊢
    by_cases hes : d.es = 0#64
    · rw [ite_eq_left hes] at hmx ⊢; exact hmx
    · rw [ite_eq_right hes] at hmx ⊢
      cases htk : d.tokEs with
      | none => simp [htk] at hmx
      | some aSz =>
        simp only [htk] at hmx ⊢
        rcases hmx with ⟨h1, h2, ⟨hExt, h3, h4, h5, h6⟩, hsp⟩
        have hIn : d.es ∈ mx := by
          have hReg : (region d.es aSz ⋆
              TypeChecker.EngineWpState.lkExprPsetMem off d.es d.cap d.len) mx := by
            have hS := sep_mono (P := UnivArenaTotalSafetyWpBase.lkExprPsetSlotsMem d.es d.slots)
              (fun _ hs => by
                have hr := UnivTcCacheExitBase.ce_psetSlots_to_region d.slots (by rw [h1]; omega) hs
                rwa [h1] at hr)
              (by fperm hsp : (UnivArenaTotalSafetyWpBase.lkExprPsetSlotsMem d.es d.slots ⋆
                (lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) aSz ⋆
                 TypeChecker.EngineWpState.lkExprPsetMem off d.es d.cap d.len)) mx)
            have hS2 : ((region d.es (d.cap.toNat * 32) ⋆
                region (d.es + BitVec.ofNat 64 (d.cap.toNat * 32)) (aSz - d.cap.toNat * 32)) ⋆
                TypeChecker.EngineWpState.lkExprPsetMem off d.es d.cap d.len) mx := by
              dsimp only [lkDecodeModel, lkDecodeRawSlack] at hS; fperm hS
            rwa [region_merge_eq (a := d.es) (n1 := d.cap.toNat * 32)
              (n2 := aSz - d.cap.toNat * 32) (n := aSz) (by omega) (by omega)] at hS2
          exact sep_mem_of_left hReg (fun _ hr => mem_dom_of_region_pos (by omega) hr)
        exact ⟨h1, h2, ⟨hK d.es aSz hIn hExt, h3, h4, h5, h6⟩, hsp⟩
  have hLift : ∀ {P1 P2 Q1 Q2 : Mem 64 → Prop} {mx : Mem 64},
      (∀ ma, (∀ q c, q ∈ ma → extA q = some c → extB q = some c) → P1 ma → P2 ma) →
      (∀ mb, (∀ q c, q ∈ mb → extA q = some c → extB q = some c) → Q1 mb → Q2 mb) →
      (∀ q c, q ∈ mx → extA q = some c → extB q = some c) →
      (P1 ⋆ Q1) mx → (P2 ⋆ Q2) mx := by
    intro P1 P2 Q1 Q2 mx hP hQ hK hmx
    obtain ⟨ma, mb, rfl, hd, hma, hmb⟩ := sep_iff.mp hmx
    exact sep_iff.mpr ⟨ma, mb, rfl, hd,
      hP ma (fun q c hq => hK q c (ExtHashMap.mem_union_iff.mpr (Or.inl hq))) hma,
      hQ mb (fun q c hq => hK q c (ExtHashMap.mem_union_iff.mpr (Or.inr hq))) hmb⟩
  unfold LkDecodeTcStateData.mem at hm ⊢
  exact hLift (fun _ => hLift (fun _ => hLift (fun _ => hLift (fun _ => hLift (fun _ =>
    hLift (fun _ => hLift (fun _ => hLift (fun _ => hLift (fun _ => hLift (fun _ =>
      hLift (fun _ _ h => h) (fun _ _ h => h)) (fun _ _ h => h)) (fun _ _ h => h))
      (fun _ hK h => hMap hK h)) (fun _ hK h => hMap hK h)) (fun _ hK h => hMap hK h))
      (fun _ hK h => hMap hK h)) (fun _ hK h => hMap hK h))
      (fun _ hK h => hPset hK h)) (fun _ hK h => hPset hK h)) (fun _ _ h => h) hKeep hm

/-! ## 4. 100% Closed Exact-RC + Semantic `enter` & `exit` Round-Trip -/

public section

/-- 100% closed exact-RC + semantic entry bridge (`v2ModeVTcInvHLe → v2TcSemInv`, `0` hyps). -/
theorem v2TcSemInv_enter {ro : RoState}
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc : BitVec 64}
    {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat}
    {R_keep : Bag} {F_out0 : Mem 64 → Prop} {H1 : LkHeapMap} {m1 : Mem 64}
    (hrtNe : rt ≠ 0#64) (htc8 : tc + 8#64 ≠ 0#64)
    (hNonInd : v2TcLkEnvNonIndBound8 lkenv)
    (hInv : v2ModeVTcInvHLe ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc
      bud env (fun _ _ _ _ _ _ => False) lkenv lps v true R_keep F_out0 H1 0#64 m1) :
    ∃ (henvNe : envRaw ≠ 0#64) (tcCap : Nat) (le0 err0 : BitVec 32)
      (ed : LkDecodeEnvData) (hBag0 : Bag) (mEnv0 mSlack0 : Mem 64)
      (rawBase : AllocMap) (pfxNm0 : LkName) (ngIdx0 : Nat) (dyn0 : SfTcDyn) (H_sub : LkHeapMap),
      let cfg := v2Tc4MkCfg rt envRaw ed.ver stRaw tc blk lkenv R_keep H1 mEnv0
        htc8 hrtNe henvNe hNonInd
      let extInv := v2TcSemExtInv ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc
        tcCap le0 err0 bud env lkenv lps v ed hBag0 H1 mSlack0 F_out0
      stRaw ≠ 0#64 ∧ 120 ≤ tcCap ∧ tc.toNat + tcCap < 2 ^ 64 ∧ rawBase tc = some tcCap ∧
      (∀ q c, q ≠ tc → rawBase q = some c →
        q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es)) ∧
      (∀ q, ed.bag q ≤ R_keep q) ∧
      v2AlignEnvInv (H1, rawBase) envRaw ed ∧
      LkEnvDataReflectsLkEnv H1 ed lkenv ∧
      ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit ∧ ed.tl.toNat = lkenv.trustLevel ∧
      (∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
        ∃ nm ci, LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧
          LiveCInfoIn H1 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) ∧
      (∀ nm ci, lkenv.find? nm = some ci →
        ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
          LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H1 ent.cinfo ci) ∧
      (∀ p e, LiveExprIn H1 p e → HeapReach H1 (rcSupp R_keep) p →
        LiveExprIn (lkHeapMaskTwoZone H_sub) p e) ∧
      (∀ p lp, LiveLpsIn H1 p lp → HeapReach H1 (rcSupp R_keep) p →
        LiveLpsIn (lkHeapMaskTwoZone H_sub) p lp) ∧
      dyn0.numIdx = 0#64 ∧ dyn0.er = 0#32 ∧ dyn0.lpP = 0#64 ∧
      dyn0.recD = 0#64 ∧ dyn0.maxRecD = 64#64 ∧
      mEnv0.inter mSlack0 = ∅ ∧ ed.mem (H1, rawBase) envRaw (mEnv0.union mSlack0) ∧
      v2TcSemInv ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 (fun _ => none) dyn0
        (lkHeapMaskTwoZone H_sub) bagEmpty AllocMap.empty emp .empty 128 m1 := by
  rcases hInv with ⟨fl, d1, d2, dn, te, pad, le0, err0, tcCap, ext0, td, ed, hBag0, mH0,
    h120, hfitTc, hextTc, hflLe, hClean, hTe0, hTcAl, hTdVer, ⟨pfxNm0, hPfx0, hCaches0⟩,
    hEnvAl, hRef, hQi, hTl, hSnd, hCmp,
    ⟨pCb0, pExec0, nbTbl0, pins0, np0, rsl0, ev0, csH0, blkCap0, pinCap0, pes0, mvM0,
      ext_out0, mOut0, mTbl0, hKiss, hCbA, hExA, hTblA, hTblM, hRoT, hBlk⟩,
    hMvC, hBagSub, hDisjRo, hV2, hSplit, hm1⟩
  obtain ⟨rfl, rfl⟩ := hClean rfl
  obtain ⟨rfl, rfl, rfl⟩ := hTe0 rfl
  have henvNe : envRaw ≠ 0#64 := hEnvAl.1.1
  have hstNe : stRaw ≠ 0#64 := hTcAl.1.1
  let Rest0 : Mem 64 → Prop :=
    region (tc + 120#64) (tcCap - 120) ⋆
    lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
    cell (t := i32) (opsRaw + 48#64) err0 ⋆
    cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
    cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
    cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0
  obtain ⟨mZ, m1a, huZ, hdZ, hmZ, hm1a⟩ := sep_iff.mp (by dsimp only [Rest0]; fperm hm1 :
    (LkTwoZoneExtInv rt H1 LkPersistMap.empty (ext0.insert tc tcCap) ⋆
      (lkTypeCheckerMem tc stRaw 1#64 0#64 0#64 1#32 0#32 0#64 0#64 64#64 128#64
        0#32 pad 0#64 0#64 0#64 (blk + 400#64) 134217728#64 ⋆
       (td.mem (H1, ext0) stRaw rt 0#64 envRaw ⋆
        (ed.mem (H1, ext0) envRaw ⋆ (Eq mH0 ⋆ Rest0))))) m1)
  obtain ⟨mTc, m1b, huTc, hdTc, hmTc, hm1b⟩ := sep_iff.mp hm1a
  obtain ⟨mTd, m1c, huTd, hdTd, hmTd, hm1c⟩ := sep_iff.mp hm1b
  obtain ⟨mEnvFull, m1d, huEF, hdEF, hmEF, hm1d⟩ := sep_iff.mp hm1c
  obtain ⟨mH0', mRest0, huH, hdH, hmH0Eq, hmRest0⟩ := sep_iff.mp hm1d
  subst hmH0Eq
  have hmEnvSp := br_envData_to_cov hEnvAl.1 hBagSub hQi hTl hSnd hCmp hmEF
  obtain ⟨mEnv0, mSlack, huES, hdES, hmEnv0, hmSlack⟩ := sep_iff.mp hmEnvSp
  obtain ⟨hCsWf, hBufEq, hRcCs, hmTdCs⟩ := sfSafeTcInv_to_sfTcCaches hTcAl.1 hmTd
  let cs := lkDecodeTcToSfCaches td
  let R_pin := bagAdd td.s0.bag td.s1.bag
  obtain ⟨mStFix, mCs, huTd2, hdTd2, hmStFix, hmCs⟩ := sep_iff.mp (by fperm hmTdCs :
    ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envRaw ⋆
      lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆ cell64 (stRaw + 208#64) td.envVer) ⋆
     cs.mem stRaw) mTd)
  have hdRestSl : mRest0.inter mSlack = ∅ := by
    apply ExtHashMap.ext_getElem?; intro k
    simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
    by_cases hk : k ∈ mSlack
    · rw [ite_eq_left hk]; refine ExtHashMap.getElem?_eq_none fun hkr => ?_
      exact br_disj_mem_not_in hdEF
        (by rw [← huES, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr hk)
        (by rw [← huH, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr hkr)
    · rw [ite_eq_right hk]
  have hdHRest : mH0.inter (mRest0.union mSlack) = ∅ := by
    apply ExtHashMap.ext_getElem?; intro k
    simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
    by_cases hk : k ∈ mRest0.union mSlack
    · rw [ite_eq_left hk]; refine ExtHashMap.getElem?_eq_none fun hkh => ?_
      rcases ExtHashMap.mem_union_iff.mp hk with hkr | hks
      · exact br_disj_mem_not_in hdH hkh hkr
      · exact br_disj_mem_not_in hdEF
          (by rw [← huES, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr hks)
          (by rw [← huH, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl hkh)
    · rw [ite_eq_right hk]
  let mExt := mH0.union (mRest0.union mSlack)
  let rawBase : AllocMap := fun q =>
    if q = tc then some tcCap
    else if q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) then ext0 q
    else none
  let A_ext : AllocMap := fun q => if q ∈ mExt then ext0 q else none
  -- Exact membership facts in the disjoint sub-memories
  have hTcInMTc : tc ∈ mTc :=
    sep_mem_of_left (by unfold lkTypeCheckerMem at hmTc; fperm hmTc : (cell64 tc stRaw ⋆ _) mTc)
      fun _ hc => dl_cell64_base hc
  have hStInMSt : stRaw ∈ mStFix :=
    sep_mem_of_left (by fperm hmStFix : (cell64 stRaw rt ⋆ _) mStFix) fun _ hc => dl_cell64_base hc
  have hEnvInMEnv0 : envRaw ∈ mEnv0 := by
    rcases hmEnv0.1 with ⟨_, es, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmE⟩
    exact sep_mem_of_left
      (by unfold lkEnvStructMem at hmE; fperm hmE : (cell64 envRaw es ⋆ _) mEnv0)
      fun _ hc => dl_cell64_base hc
  have hEsInMEnv0 : ed.es ≠ 0#64 → ed.es ∈ mEnv0 := fun hes => by
    obtain ⟨hcapPos, _, _, hleAc, hnwAc, htok, hsl, _⟩ := hEnvAl.1.2.2 hes
    unfold LkDecodeEnvData.mem at hmEF; rw [ite_eq_right hes, htok] at hmEF
    rcases hmEF with ⟨_, _, hsp⟩
    have hInFull : ed.es ∈ mEnvFull := by
      have hsp' : (lkEnvStructMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ⋆
          cell64 (envRaw + 40#64) ed.ver ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
          cell64 (envRaw + 56#64) ed.upGen ⋆ lkEnvSlots ed.es ed.slots ⋆
          lkDecodeModel.rawSlack ed.es (ed.cap.toNat * 32) (allocCap (ed.cap.toNat * 32)))
          mEnvFull := by unfold lkEnvFullMem at hsp; fperm hsp
      obtain ⟨ma, _, rfl, _, hma, _⟩ := sep_iff.mp (by fperm hsp' :
        ((lkEnvStructMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ⋆
          cell64 (envRaw + 40#64) ed.ver ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
          cell64 (envRaw + 56#64) ed.upGen ⋆ lkEnvSlots ed.es ed.slots) ⋆ _) mEnvFull)
      exact ExtHashMap.mem_union_iff.mpr (Or.inl (br_envData_es_mem_direct (by omega) hma))
    have hNotSl : ed.es ∉ mSlack := by
      rw [ite_eq_right hes, htok] at hmSlack
      dsimp only [lkDecodeModel, lkDecodeRawSlack] at hmSlack
      rcases hmSlack with ⟨bs, hbsLen, hAt⟩
      intro hmem
      rw [hAt, mem_At_iff, hbsLen] at hmem
      rcases hmem with ⟨i, hi, hEq⟩
      have h0 : BitVec.ofNat 64 (ed.cap.toNat * 32 + i) = 0#64 := by
        have h1 : ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32 + i) = ed.es := by
          rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact hEq.symm
        bv_omega
      have htn := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn; simp at htn; omega
    rw [← huES, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hInFull
    exact hInFull.resolve_right hNotSl
  have hBufInMCs : ∀ q c, cs.bufLive q = some c → q ∈ mCs := fun q c hq =>
    br_sfCaches_bufLive_framed hCsWf q c hq mCs hmCs
  have hBufSubExt0 : ∀ q c, cs.bufLive q = some c → ext0 q = some c := fun q c hq =>
    br_tcCacheBufs_sub_ext hmTd (by
      change UnivSafeSnapTcTotalBase.lkDecodeTcCacheBufs td q = some c
      rw [← hBufEq]; exact hq)
  -- Pairwise disjointness between `mTc`, `mStFix`, `mCs`, `mEnv0`, `mExt`
  have hExtIn1c : ∀ q, q ∈ mExt → q ∈ m1c := fun q hqe => by
    rcases ExtHashMap.mem_union_iff.mp hqe with hh | hrs
    · rw [← huEF, ← huH]; simp only [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
      exact Or.inr (Or.inl hh)
    · rcases ExtHashMap.mem_union_iff.mp hrs with hr | hs
      · rw [← huEF, ← huH]; simp only [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
        exact Or.inr (Or.inr hr)
      · rw [← huEF, ← huES]; simp only [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
        exact Or.inl (Or.inr hs)
  have hNotExtOfTc : ∀ q, q ∈ mTc → q ∉ mExt := fun q hq hqe =>
    br_disj_mem_not_in hdTc hq
      (by rw [← huTd]; exact ExtHashMap.mem_union_iff.mpr (Or.inr (hExtIn1c q hqe)))
  have hNotExtOfTd : ∀ q, q ∈ mTd → q ∉ mExt := fun q hq hqe =>
    br_disj_mem_not_in hdTd hq (hExtIn1c q hqe)
  have hNotExtOfEnv0 : ∀ q, q ∈ mEnv0 → q ∉ mExt := fun q hq hqe => by
    rcases ExtHashMap.mem_union_iff.mp hqe with hh | hrs
    · exact br_disj_mem_not_in hdEF (by rw [← huES]; exact ExtHashMap.mem_union_iff.mpr (Or.inl hq))
        (by rw [← huH]; exact ExtHashMap.mem_union_iff.mpr (Or.inl hh))
    · rcases ExtHashMap.mem_union_iff.mp hrs with hr | hs
      · exact br_disj_mem_not_in hdEF
          (by rw [← huES]; exact ExtHashMap.mem_union_iff.mpr (Or.inl hq))
          (by rw [← huH]; exact ExtHashMap.mem_union_iff.mpr (Or.inr hr))
      · exact br_disj_mem_not_in hdES hq hs
  have hNotCsOfTc : ∀ q, q ∈ mTc → q ∉ mCs := fun q hq hqc =>
    br_disj_mem_not_in hdTc hq (by rw [← huTd, ← huTd2]
                                   simp only [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
                                   exact Or.inl (Or.inr hqc))
  have hNotCsOfEnv0 : ∀ q, q ∈ mEnv0 → q ∉ mCs := fun q hq hqc =>
    br_disj_mem_not_in hdTd (by rw [← huTd2]; exact ExtHashMap.mem_union_iff.mpr (Or.inr hqc))
      (by rw [← huEF, ← huES]; simp only [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
          exact Or.inl (Or.inl hq))
  -- Prove the 4 `AllocMap` disjointness facts + exact union equality
  have hDisjRE : ∀ q, rawBase q = none ∨ A_ext q = none := fun q => by
    by_cases h1 : q = tc
    · right; dsimp only [A_ext]; rw [h1, ite_eq_right (hNotExtOfTc tc hTcInMTc)]
    · by_cases h2 : q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es)
      · right; dsimp only [A_ext]
        rcases h2 with hq | hq | ⟨hes, hq⟩
        · rw [hq, ite_eq_right (hNotExtOfTd stRaw
            (by rw [← huTd2]; exact ExtHashMap.mem_union_iff.mpr (Or.inl hStInMSt)))]
        · rw [hq, ite_eq_right (hNotExtOfEnv0 envRaw hEnvInMEnv0)]
        · rw [hq, ite_eq_right (hNotExtOfEnv0 ed.es (hEsInMEnv0 hes))]
      · left; dsimp only [rawBase]; rw [ite_eq_right h1, ite_eq_right h2]
  have hDisjRC : ∀ q, rawBase q = none ∨ cs.bufLive q = none := fun q => by
    by_cases h1 : q = tc
    · right; cases hc : cs.bufLive q with
      | none => rfl
      | some c => exact False.elim (hNotCsOfTc tc hTcInMTc (h1 ▸ hBufInMCs q c hc))
    · by_cases h2 : q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es)
      · right; cases hc : cs.bufLive q with
        | none => rfl
        | some c =>
          exfalso; have hqCs := hBufInMCs q c hc
          rcases h2 with hq | hq | ⟨hes, hq⟩
          · exact br_disj_mem_not_in hdTd2 hStInMSt (hq ▸ hqCs)
          · exact hNotCsOfEnv0 envRaw hEnvInMEnv0 (hq ▸ hqCs)
          · exact hNotCsOfEnv0 ed.es (hEsInMEnv0 hes) (hq ▸ hqCs)
      · left; dsimp only [rawBase]; rw [ite_eq_right h1, ite_eq_right h2]
  have hDisjEC : ∀ q, A_ext q = none ∨ cs.bufLive q = none := fun q => by
    cases hc : cs.bufLive q with
    | none => exact Or.inr rfl
    | some c =>
      left; dsimp only [A_ext]
      rw [ite_eq_right (hNotExtOfTd q
        (by rw [← huTd2]; exact ExtHashMap.mem_union_iff.mpr (Or.inr (hBufInMCs q c hc))))]
  have hExtUnionEq :
      allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) AllocMap.empty =
        ext0.insert tc tcCap := by
    funext q
    simp only [allocMapUnion, AllocMap.empty]
    by_cases hqt : q = tc
    · subst hqt; simp [rawBase, AllocMap.insert]
    · simp only [AllocMap.insert, hqt, ↓reduceIte]
      by_cases hR : q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es)
      · dsimp only [rawBase]; rw [ite_eq_right hqt, ite_eq_left hR]
        cases h0 : ext0 q with
        | some c => rfl
        | none =>
          have hA : A_ext q = none := by dsimp only [A_ext]; split; exact h0; rfl
          have hC : cs.bufLive q = none := by
            cases hc : cs.bufLive q with
            | none => rfl | some c => rw [hBufSubExt0 q c hc] at h0; cases h0
          simp [hA, hC]
      · dsimp only [rawBase]; rw [ite_eq_right hqt, ite_eq_right hR]
        cases h0 : ext0 q with
        | none =>
          have hA : A_ext q = none := by dsimp only [A_ext]; split; exact h0; rfl
          have hC : cs.bufLive q = none := by
            cases hc : cs.bufLive q with
            | none => rfl | some c => rw [hBufSubExt0 q c hc] at h0; cases h0
          simp [hA, hC]
        | some c =>
          rcases hSplit q c h0 with hBad | rfl | rfl | ⟨hes, rfl⟩ | hBuf | hInF
          · exact absurd rfl hBad.1
          · exact False.elim (hR (Or.inl rfl))
          · exact False.elim (hR (Or.inr (Or.inl rfl)))
          · exact False.elim (hR (Or.inr (Or.inr ⟨hes, rfl⟩)))
          · have hC : cs.bufLive q = some c := by rw [hBufEq]; exact hBuf
            have hA : A_ext q = none := (hDisjEC q).resolve_right (by rw [hC]; simp)
            simp [hA, hC]
          · have hInExt : q ∈ mExt := by
              obtain ⟨_, mRestNoTc, huT, _, _, hmNoTc⟩ := sep_iff.mp
                (by dsimp only [Rest0] at hmRest0; fperm hmRest0 :
                  (region (tc + 120#64) (tcCap - 120) ⋆
                   (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
                    cell (t := i32) (opsRaw + 48#64) err0 ⋆
                    cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆
                    cell64 (opsRaw + 16#64) pIP ⋆ cell64 (opsRaw + 24#64) pDE ⋆
                    cell64 (opsRaw + 32#64) pAI ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
                    cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0)) mRest0)
              have hdHN : mH0.inter mRestNoTc = ∅ := by
                apply ExtHashMap.ext_getElem?; intro k
                simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter,
                  ExtHashMap.getElem?_empty]
                by_cases hk : k ∈ mRestNoTc
                · rw [ite_eq_left hk]; refine ExtHashMap.getElem?_eq_none fun hh =>
                    br_disj_mem_not_in hdH hh
                      (by rw [← huT]; exact ExtHashMap.mem_union_iff.mpr (Or.inr hk))
                · rw [ite_eq_right hk]
              have hIn2 := hInF (mH0.union mRestNoTc)
                (by have h0 := sep_iff.mpr ⟨mH0, mRestNoTc, rfl, hdHN, rfl, hmNoTc⟩; fperm h0)
              rcases ExtHashMap.mem_union_iff.mp hIn2 with hh | hr
              · exact ExtHashMap.mem_union_iff.mpr (Or.inl hh)
              · exact ExtHashMap.mem_union_iff.mpr (Or.inr (ExtHashMap.mem_union_iff.mpr
                  (Or.inl (by rw [← huT]; exact ExtHashMap.mem_union_iff.mpr (Or.inr hr)))))
            simp [A_ext, hInExt, h0]
  -- Build exact `cfg`, `dyn`, `R_tot`, `H_sub`
  let cfg := v2Tc4MkCfg rt envRaw ed.ver stRaw tc blk lkenv R_keep H1 mEnv0
    htc8 hrtNe henvNe hNonInd
  let extInv := v2TcSemExtInv ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc
    tcCap le0 err0 bud env lkenv lps v ed hBag0 H1 mSlack F_out0
  let dyn : SfTcDyn :=
    { head := 1#64, numIdx := 0#64, er := 0#32, lpP := 0#64, recD := 0#64, maxRecD := 64#64,
      fl := 128#64, err := 0#32, pad := pad, d1 := 0#64, d2 := 0#64, dn := 0#64 }
  let R_tot : Bag := fun q => (msLocRc dyn cs R_pin td.ngPfx q + hBag0 q) +
    rcFull R_keep bagEmpty q
  have hRtotEq : ∀ q, R_tot q = bagAdd (v2BagOfTcTmp 1#64 0#64 0#64 0#64)
      (bagAdd (v2BagOfOptPtr 0#64) (bagAdd td.bag (bagAdd hBag0 R_keep))) q := fun q => by
    have h1 : sfTcCachesMapRc cs q + R_pin q + rcUnit td.ngPfx q = td.bag q := hRcCs q
    dsimp only [R_tot, msLocRc, UnivTcTotalTermBase.diagRc, UnivTcTotalTermBase.rcUnitOpt,
      dyn, rcFull, bagAdd, v2BagOfTcTmp, v2BagOfOptPtr, bagSingle, bagEmpty, rcUnit]
    by_cases hq1 : q = 1#64
    · subst hq1; simp only [bagSingle, bagEmpty, rcUnit, ↓reduceIte,
        show (1#64 : BitVec 64) ≠ 0#64 by decide] at h1 ⊢; omega
    · simp only [bagSingle, bagEmpty, rcUnit, hq1, ↓reduceIte,
        show (1#64 : BitVec 64) ≠ 0#64 by decide] at h1 ⊢; omega
  have hV2Tot : v2HeapInv H1 R_tot := v2HeapInv_weaken (fun q => Nat.le_of_eq (hRtotEq q)) hV2
  let H_sub := lkHeapReachPart H1 (rcSupp R_tot)
  have hSub := v2HeapInv_strictSub hV2Tot
  have hLeToSub : LkHeapLeOn (HeapReach H1 (rcSupp R_tot)) H1 H_sub := fun p o hr hp =>
    ⟨o, hSub.2.2.2 p o hr hp, rfl, rfl, rfl, rfl⟩
  -- Build `extInv H1 hBag0 A_ext mExt`
  have hAextFr : LkExtFramed A_ext
      (Eq mH0 ⋆ lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
       cell (t := i32) (opsRaw + 48#64) err0 ⋆
       cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
       cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
       cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0) := by
    intro q c hq mx hmx; dsimp only [A_ext] at hq
    by_cases hqm : q ∈ mExt
    · rw [ite_eq_left hqm] at hq
      rcases hSplit q c hq with hBad | hq1 | hq1 | ⟨hes, hq1⟩ | hBuf | hInF
      · exact absurd rfl hBad.1
      · exact False.elim (hNotExtOfTd stRaw
          (by rw [← huTd2]; exact ExtHashMap.mem_union_iff.mpr (Or.inl hStInMSt)) (hq1 ▸ hqm))
      · exact False.elim (hNotExtOfEnv0 envRaw hEnvInMEnv0 (hq1 ▸ hqm))
      · exact False.elim (hNotExtOfEnv0 ed.es (hEsInMEnv0 hes) (hq1 ▸ hqm))
      · have hC : cs.bufLive q = some c := by rw [hBufEq]; exact hBuf
        exact False.elim (hNotExtOfTd q
          (by rw [← huTd2]; exact ExtHashMap.mem_union_iff.mpr (Or.inr (hBufInMCs q c hC))) hqm)
      · exact hInF mx hmx
    · rw [ite_eq_right hqm] at hq; cases hq
  have hBlkAext : v2MvBlkMem rt blk pCb0 pExec0 nbTbl0 pins0 np0 rsl0 ev0 csH0 blkCap0 pinCap0
      pes0 mvM0 ext_out0 mOut0 (H1, A_ext) hBag0 mH0 :=
    dl_mvBlkMem_mono (LkHeapLeOn.refl _ _)
      (fun q c hq hm => by
        dsimp only [A_ext, mExt]
        rw [ite_eq_left
          (by rw [ExtHashMap.union_eq]; exact ExtHashMap.mem_union_iff.mpr (Or.inl hq))]
        exact hm) hBlk
  have hMvCAext : v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv lps v envRaw blk rt
      ed H1 A_ext mH0 := by
    obtain ⟨mvEnv, mvTc, Rmv, hTcM, hmM, hSndM⟩ := hMvC
    have hKeepMv : ∀ q c, q ∈ mH0 → ext0 q = some c → A_ext q = some c := fun q c hq hm => by
      dsimp only [A_ext, mExt]
      rw [ite_eq_left
        (by rw [ExtHashMap.union_eq]; exact ExtHashMap.mem_union_iff.mpr (Or.inl hq))]
      exact hm
    obtain ⟨mMv, mRmv, rfl, hdMv, hmMv, hRmv⟩ := sep_iff.mp hmM
    exact ⟨mvEnv, mvTc, Rmv, hTcM, sep_iff.mpr ⟨mMv, mRmv, rfl, hdMv,
      br_tcMem_ext_mono (fun q c hq => hKeepMv q c (ExtHashMap.mem_union_iff.mpr (Or.inl hq))) hmMv,
      hRmv⟩, hSndM⟩
  -- Build `RawBaseFramedIn cfg rawBase mEnv0`
  have hRawFr : RawBaseFramedIn cfg rawBase mEnv0 := by
    intro q c hq; dsimp only [rawBase] at hq
    by_cases h1 : q = tc
    · subst h1; left; intro dyn' ngP' ngI' m0 hm0
      unfold msTcFixedMem lkTypeCheckerMem at hm0
      exact sep_mem_of_left (by fperm hm0 : (cell64 q stRaw ⋆ _) m0) fun _ hc => dl_cell64_base hc
    · rw [ite_eq_right h1] at hq
      by_cases h2 : q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es)
      · rcases h2 with rfl | rfl | ⟨hes, rfl⟩
        · left; intro dyn' ngP' ngI' m0 hm0
          unfold msTcFixedMem at hm0
          exact sep_mem_of_left (by fperm hm0 : (cell64 q rt ⋆ _) m0) fun _ hc => dl_cell64_base hc
        · exact Or.inr hEnvInMEnv0
        · exact Or.inr (hEsInMEnv0 hes)
      · rw [ite_eq_right h2] at hq; cases hq
  -- Pack `m1` into `LkTwoZoneExtInv ... ⋆ (msTcFixedMem ⋆ cs.mem ⋆ Eq mEnv0 ⋆ Eq mExt ⋆ Eq ∅)`
  have hmPack : (LkTwoZoneExtInv cfg.rt H1 LkPersistMap.empty
      (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) AllocMap.empty) ⋆
      (msTcFixedMem cfg dyn td.ngPfx td.ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv0 ⋆ Eq mExt ⋆ Eq ∅)) m1 := by
    rw [hExtUnionEq]
    have hUnionRest : (Eq mH0 ⋆ (Eq mRest0 ⋆ Eq mSlack)) mExt := by
      have h1 : (Eq mRest0 ⋆ Eq mSlack) (mRest0.union mSlack) :=
        sep_iff.mpr ⟨mRest0, mSlack, rfl, hdRestSl, rfl, rfl⟩
      exact sep_iff.mpr ⟨mH0, mRest0.union mSlack, rfl, hdHRest, rfl, h1⟩
    have hm1' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty (ext0.insert tc tcCap) ⋆
        lkTypeCheckerMem tc stRaw 1#64 0#64 0#64 1#32 0#32 0#64 0#64 64#64 128#64
          0#32 pad 0#64 0#64 0#64 (blk + 400#64) 134217728#64 ⋆
        (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envRaw ⋆
         lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆ cell64 (stRaw + 208#64) td.envVer) ⋆
        cs.mem stRaw ⋆ Eq mEnv0 ⋆ Eq mSlack ⋆ Eq mH0 ⋆ Eq mRest0) m1 := by
      have hD := sep_iff.mpr ⟨mH0, mRest0, huH, hdH, rfl, rfl⟩
      have hE := sep_iff.mpr ⟨mEnv0, mSlack, huES, hdES, rfl, rfl⟩
      have hC := sep_iff.mpr ⟨mEnvFull, m1d, huEF, hdEF, hE, hD⟩
      have hT := sep_iff.mpr ⟨mStFix, mCs, huTd2, hdTd2, hmStFix, hmCs⟩
      have hB := sep_iff.mpr ⟨mTd, m1c, huTd, hdTd, hT, hC⟩
      have hA := sep_iff.mpr ⟨mTc, m1b, huTc, hdTc, hmTc, hB⟩
      have h0 := sep_iff.mpr ⟨mZ, m1a, huZ, hdZ, hmZ, hA⟩
      fperm h0
    have hEqExt : (Eq mH0 ⋆ (Eq mRest0 ⋆ Eq mSlack)) = Eq mExt := by
      funext mx; apply propext; constructor
      · intro h; obtain ⟨a, bc, hu1, _, ha, hbc⟩ := sep_iff.mp h
        obtain ⟨b, c, hu2, _, hb, hc⟩ := sep_iff.mp hbc
        cases ha; cases hb; cases hc; rw [← hu2] at hu1; exact hu1
      · intro h; cases h; exact hUnionRest
    have hm1'' : ((Eq mH0 ⋆ (Eq mRest0 ⋆ Eq mSlack)) ⋆
        LkTwoZoneExtInv cfg.rt H1 LkPersistMap.empty (ext0.insert tc tcCap) ⋆
        msTcFixedMem cfg dyn td.ngPfx td.ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv0) m1 := by
      unfold msTcFixedMem; dsimp only [cfg, v2Tc4MkCfg, dyn]; rw [← hTdVer]; fperm hm1'
    rw [hEqExt] at hm1''
    have hEmp : (Eq (∅ : Mem 64) ⋆ (LkTwoZoneExtInv cfg.rt H1 LkPersistMap.empty
        (ext0.insert tc tcCap) ⋆ msTcFixedMem cfg dyn td.ngPfx td.ngIdx ⋆ cs.mem cfg.st ⋆
        Eq mEnv0 ⋆ Eq mExt)) m1 := by
      rw [eq_empty_eq_emp, emp_sep]; fperm hm1''
    fperm hEmp
  -- Lift caches to `lkHeapMaskTwoZone H_sub`
  have hCachesSub := (br_caches_mask_transfer hSub hCsWf (fun q hq => by
    dsimp only [rcSupp, R_tot, msLocRc, cs, R_pin]; omega)).1
    (v2TcSemCachesValid_of_decode hTcAl.1 hCaches0)
  have hEsRaw : ed.es ≠ 0#64 → ∀ c, ext0 ed.es = some c → rawBase ed.es = some c :=
    fun hes c hc => by
      have hneTc : ed.es ≠ tc := fun h => by subst h; rw [hextTc] at hc; cases hc
      dsimp only [rawBase]
      rw [ite_eq_right hneTc, ite_eq_left (Or.inr (Or.inr ⟨hes, rfl⟩))]; exact hc
  refine ⟨henvNe, tcCap, le0, err0, ed, hBag0, mEnv0, mSlack, rawBase, pfxNm0,
    td.ngIdx.toNat, dyn, H_sub, hstNe, h120, hfitTc, by simp [rawBase],
    (fun q c hne hq => by
      dsimp only [rawBase] at hq; rw [ite_eq_right hne] at hq
      by_cases h2 : q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es)
      · exact h2
      · rw [ite_eq_right h2] at hq; cases hq),
    hBagSub, hEnvAl, hRef, hQi, hTl, hSnd, hCmp,
    (fun p e he hRp => liveExprIn_mask_iff.mpr (liveExprIn_mono_on hLeToSub (heapClosed_reach _ _)
      (heapReach_mono_root (fun q hq => by
        dsimp only [rcSupp] at hq ⊢; rw [hRtotEq q]; dsimp only [bagAdd]; omega) p hRp) he)),
    (fun p lp hlp hRp => liveLpsIn_mask_iff.mpr (liveLpsIn_mono_on hLeToSub (heapClosed_reach _ _)
      (heapReach_mono_root (fun q hq => by
        dsimp only [rcSupp] at hq ⊢; rw [hRtotEq q]; dsimp only [bagAdd]; omega) p hRp) hlp)),
    rfl, rfl, rfl, rfl, rfl, hdES, br_ed_mem_heap_indep hEsRaw (huES ▸ hmEF),
    ⟨H_sub, ∅, mExt, mEnv0, H1, cs, R_pin, hBag0, A_ext, td.ngPfx, td.ngIdx, pfxNm0, [],
      rfl, hDisjRo, (congrFun eq_empty_eq_emp ∅).mp rfl, allocFramedIn_empty ∅,
      allocFramedIn_to_extFramed (allocFramedIn_empty ∅),
      ⟨rfl, (fun q c hq mx hmx => by
        cases hmx; dsimp only [A_ext] at hq
        by_cases hqm : q ∈ mExt
        · exact hqm
        · rw [ite_eq_right hqm] at hq; cases hq),
        LkHeapLeOn.refl _ H1,
        mH0, mRest0, pCb0, pExec0, nbTbl0, pins0, np0, rsl0, ev0, csH0, blkCap0, pinCap0,
        pes0, mvM0, ext_out0, mOut0, mTbl0, hdRestSl, hdHRest, rfl, hAextFr, hKiss, hCbA, hExA,
        hTblA, hTblM, hRoT, hBlkAext, hMvCAext, hmRest0⟩,
      ⟨hmEnv0, rfl, LkHeapLeOn.refl _ _⟩, hRawFr, hSub, hDisjRE, hDisjRC, hDisjEC,
      (fun _ => Or.inr rfl), hV2Tot.1.1, hV2Tot.1.2.1, hV2Tot.1.2.2.1, hV2Tot.1.2.2.2.1,
      hV2Tot.1.2.2.2.2.1, hV2Tot.1.2.2.2.2.2.1, hV2Tot.1.2.2.2.2.2.2.1,
      hV2Tot.1.2.2.2.2.2.2.2, hCsWf, Nat.le_refl 128, fun _ => ⟨rfl, rfl, rfl⟩,
      Or.inl rfl, Or.inl rfl, Or.inl rfl, rfl, .nil, Or.inl rfl, hPfx0, hTcAl.2, hmPack,
      (fun _ h => h), (fun _ _ h => by cases h), trivial, .nil, rfl, sfCtxCompatCastB_empty,
      Or.inl rfl, hCachesSub⟩⟩

/-- 100% closed exact-RC + semantic exit bridge (`v2TcSemInv → v2ModeVTcInvHLe + LkHeapLeOn`,
`0` hyps). -/
theorem v2TcSemInv_exit {ro : RoState}
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc : BitVec 64}
    {tcCap : Nat} {le0 err0 : BitVec 32}
    {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat}
    {ed : LkDecodeEnvData} {hBag0 R_keep : Bag} {mEnv0 mSlack0 : Mem 64}
    {rawBase : AllocMap} {pfxNm0 : LkName} {ngIdx0 : Nat} {fvSt : SfFVarStore} {dyn' : SfTcDyn}
    {F_out0 : Mem 64 → Prop} {H1 H' : LkHeapMap} {r_out : BitVec 64} {k' : Nat} {m2 : Mem 64}
    (hrtNe : rt ≠ 0#64) (henvNe : envRaw ≠ 0#64) (hstNe : stRaw ≠ 0#64) (htc8 : tc + 8#64 ≠ 0#64)
    (hNonInd : v2TcLkEnvNonIndBound8 lkenv)
    (h120 : 120 ≤ tcCap) (hfitTc : tc.toNat + tcCap < 2 ^ 64)
    (hRawTc : rawBase tc = some tcCap)
    (hRawRest : ∀ q c, q ≠ tc → rawBase q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es))
    (hBagSub : ∀ q, ed.bag q ≤ R_keep q)
    (hEnvAl0 : v2AlignEnvInv (H1, rawBase) envRaw ed)
    (hRef0 : LkEnvDataReflectsLkEnv H1 ed lkenv)
    (hQi0 : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit)
    (hTl0 : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ nm ci, LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H1 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H1 ent.cinfo ci)
    (hdES0 : mEnv0.inter mSlack0 = ∅)
    (hmEF0 : ed.mem (H1, rawBase) envRaw (mEnv0.union mSlack0))
    (hkLe : k' ≤ 128)
    (hNum0 : dyn'.numIdx = 0#64) (hEr0 : dyn'.er = 0#32) (hLp0 : dyn'.lpP = 0#64)
    (hRd0 : dyn'.recD = 0#64) (hMrd0 : dyn'.maxRecD = 64#64)
    (hExit :
      v2TcSemInv ro
        (v2Tc4MkCfg rt envRaw ed.ver stRaw tc blk lkenv R_keep H1 mEnv0 htc8 hrtNe henvNe hNonInd)
        rawBase
        (v2TcSemExtInv ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc
          tcCap le0 err0 bud env lkenv lps v ed hBag0 H1 mSlack0 F_out0)
        bud env lps v pfxNm0 ngIdx0 fvSt dyn' H'
        (if r_out = 0#64 then bagEmpty else rcAdd1 bagEmpty r_out)
        AllocMap.empty emp .empty k' m2) :
    ∃ H_real' : LkHeapMap,
      LkHeapLeOn (HeapReach H1 (rcSupp R_keep)) H1 H_real' ∧
      LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd hBag0 R_keep))) H1 H_real' ∧
      (∀ p e, LiveExprIn H' p e → LiveExprIn H_real' p e) ∧
      (∀ p lp, LiveLpsIn H' p lp → LiveLpsIn H_real' p lp) ∧
      v2ModeVTcInvHLe ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc
        bud env (fun _ _ _ _ _ _ => False) lkenv lps v false R_keep F_out0 H_real' r_out m2 := by
  let cfg := v2Tc4MkCfg rt envRaw ed.ver stRaw tc blk lkenv R_keep H1 mEnv0
    htc8 hrtNe henvNe hNonInd
  let R_out : Bag := if r_out = 0#64 then bagEmpty else rcAdd1 bagEmpty r_out
  rcases hExit with ⟨H_sub', mF', mExt', mEnv', H_real', cs', R_pin', R_ext', A_ext',
    ngPfx', ngIdx', pfxNm', lctxNodes', hH', hDisjRo', hmF', _, _, hExt', hEnvPin', hRawFr',
    hSub', hDisjRE', hDisjRC', hDisjEC', _, hwf', hnd', hmd', hmpz', hmpzLe', hcsSz', hrc',
    hLive', hcsWf', hfl', herr0', _, _, _, hlen', hch', _, hng', hngIdx', hm',
    _, _, _, _, _, _, _, hCaches'⟩
  have hHead1 : dyn'.head = 1#64 := by
    cases lctxNodes' with
    | nil => exact match dyn'.head, hch' with | _, .nil => rfl
    | cons _ _ => cases hlen'
  have hmFEq : mF' = ∅ := ((congrFun eq_empty_eq_emp mF').mpr hmF').symm
  subst hmFEq
  rcases hEnvPin' with ⟨hmEnv', hMEnvEq, hleKeep⟩
  have hMEnvEq' : mEnv' = mEnv0 := by dsimp only [v2Tc4MkCfg] at hMEnvEq; exact hMEnvEq.symm
  subst mEnv'
  rcases hExt' with ⟨hRext', _, hleHb, mH0', mRest0', pCb0, pExec0, nbTbl0, pins0, np0, rsl0, ev0,
    csH0, blkCap0, pinCap0, pes0, mvM0, ext_out0, mOut0, mTbl0, hdRS', hdHR', hmExtEq, hAextFr',
    hKiss, hCbA, hExA, hTblA, hTblM, hRoT, hBlk', hMvC', hmRest0'⟩
  subst R_ext'
  have hleEd : LkHeapLeOn (HeapReach H1 (rcSupp ed.bag)) H1 H_real' :=
    hleKeep.anti fun _ => heapReach_mono_root (fun q hq => Nat.lt_of_lt_of_le hq (hBagSub q)) _
  have hleAll : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd hBag0 R_keep))) H1 H_real' := by
    have hsplit : ∀ {p}, HeapReach H1 (rcSupp (bagAdd hBag0 R_keep)) p →
        HeapReach H1 (rcSupp hBag0) p ∨ HeapReach H1 (rcSupp R_keep) p := by
      intro p hr; induction hr with
      | @root q hq =>
        dsimp only [rcSupp, bagAdd] at hq
        by_cases h0 : 0 < hBag0 q
        · exact Or.inl (TwoZoneReach.root h0)
        · exact Or.inr (TwoZoneReach.root (show 0 < R_keep q by omega))
      | step _ hedge ih => exact ih.imp (fun h => .step h hedge) (fun h => .step h hedge)
    intro p o hr hp
    exact (hsplit hr).elim (fun h => hleHb p o h hp) (fun h => hleKeep p o h hp)
  -- Define `ext0' := allocMapUnion (rawBase.erase tc) (allocMapUnion A_ext' cs'.bufLive)`
  let rawBase0 : AllocMap := rawBase.erase tc
  let ext0' : AllocMap := allocMapUnion rawBase0 (allocMapUnion A_ext' cs'.bufLive)
  have hExt0Tc : ext0' tc = none := by
    have hA : A_ext' tc = none := (hDisjRE' tc).resolve_left (by rw [hRawTc]; simp)
    have hC : cs'.bufLive tc = none := (hDisjRC' tc).resolve_left (by rw [hRawTc]; simp)
    simp [ext0', rawBase0, allocMapUnion, AllocMap.erase, hA, hC]
  have hInsEq : ext0'.insert tc tcCap =
      allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext' cs'.bufLive)) AllocMap.empty := by
    funext q; by_cases hqt : q = tc
    · subst hqt; simp [allocMapUnion, AllocMap.insert, hRawTc]
    · simp only [ext0', rawBase0, allocMapUnion, AllocMap.insert, AllocMap.erase, hqt, ↓reduceIte]
      cases hR : rawBase q <;> cases hA : A_ext' q <;> cases hC : cs'.bufLive q <;> rfl
  -- Unpack `hm'` into `mZ`, `mTc`, `mTd`, `mEnv0`, `mExt'`
  rw [eq_empty_eq_emp, sep_emp, ← hInsEq] at hm'
  obtain ⟨mZ', mR0', huZ', hdZ', hmZ', hmR0'⟩ := sep_iff.mp (by fperm hm' :
    (LkTwoZoneExtInv rt H_real' LkPersistMap.empty (ext0'.insert tc tcCap) ⋆
      (msTcFixedMem cfg dyn' ngPfx' ngIdx' ⋆ cs'.mem stRaw ⋆ Eq mEnv0 ⋆ Eq mExt')) m2)
  have hExtBnd : ∀ q c, ext0' q = some c → 16 ≤ c ∧ q.toNat + c < 2 ^ 64 := fun q c hq => by
    have hqIns : (ext0'.insert tc tcCap) q = some c := by
      have hne : q ≠ tc := fun h => by subst h; rw [hExt0Tc] at hq; cases hq
      rw [AllocMap.insert_ne _ hne]; exact hq
    exact ce_ext_some_bounds hmZ' hqIns
  have hBufSub : ∀ q c, cs'.bufLive q = some c → ext0' q = some c := fun q c hq => by
    have hA : A_ext' q = none := (hDisjEC' q).resolve_right (by rw [hq]; simp)
    have hR : rawBase q = none := (hDisjRC' q).resolve_right (by rw [hq]; simp)
    have hR0 : rawBase0 q = none := by
      unfold rawBase0 AllocMap.erase; split; rfl; exact hR
    simp [ext0', allocMapUnion, hR0, hA, hq]
  -- Extract `mTd'` from `msTcFixedMem ⋆ cs'.mem stRaw` and convert back to `td'`
  obtain ⟨mTc', mTd', huTcTd, hdTcTd, hmTc', hmTd'⟩ := sep_iff.mp (by
    unfold msTcFixedMem at hmR0'; dsimp only [cfg, v2Tc4MkCfg] at hmR0'
    fperm hmR0' :
    ((lkTypeCheckerMem tc stRaw dyn'.head dyn'.numIdx 0#64 1#32 dyn'.er dyn'.lpP dyn'.recD
        dyn'.maxRecD dyn'.fl dyn'.err dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn (blk + 400#64)
        134217728#64 ⋆ Eq mEnv0 ⋆ Eq mExt') ⋆
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envRaw ⋆
       lkNameGenMem (stRaw + 24#64) ngPfx' ngIdx' ⋆ cs'.mem stRaw ⋆
       cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed.ver))) mR0')
  obtain ⟨hTc', hBufEq', hBagTd', hmTdMem'⟩ :=
    sfMemSafeCachesWf_to_lkDecodeTc hstNe hng' hcsWf' hBufSub hExtBnd hmTd'
  let td' := sfCachesToLkDecodeTc cs' ngPfx' ngIdx' (lkTcEnvVerTag envRaw ed.ver)
  -- Convert `v2TcSemCachesValid` on `lkHeapMaskTwoZone H_sub'` → `H_real'` → `v2ModeVTcCachesValid`
  have hCachesReal' := (br_caches_mask_transfer hSub' hcsWf' (fun q hq => by
    dsimp only [rcSupp, msLocRc]; omega)).2 hCaches'
  have hCachesDec' := v2TcSemCachesValid_to_decode (ngPfx := ngPfx') (ngIdx := ngIdx')
    (envVer := lkTcEnvVerTag envRaw ed.ver) hCachesReal'
  -- Recombine `mEnv0 ∪ mSlack0` back into `ed.mem (H_real', ext0') envRaw`
  have hRaw0Sub : ∀ q c, q ≠ tc → rawBase q = some c → ext0' q = some c := fun q c hne hq => by
    simp [ext0', rawBase0, allocMapUnion, AllocMap.erase, hne, hq]
  have hEsSub : ed.es ≠ 0#64 → ∀ c, rawBase ed.es = some c → ext0' ed.es = some c :=
    fun hes c hc => hRaw0Sub ed.es c (fun h => by
      have hmEnvRest : (lkTypeCheckerMem tc stRaw dyn'.head dyn'.numIdx 0#64 1#32 dyn'.er
          dyn'.lpP dyn'.recD dyn'.maxRecD dyn'.fl dyn'.err dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn
          (blk + 400#64) 134217728#64 ⋆ (Eq mEnv0 ⋆ Eq mExt')) mTc' := by fperm hmTc'
      obtain ⟨mT1, mT2, _, hdT12, hmT1, hmT2⟩ := sep_iff.mp hmEnvRest
      have htcIn1 : tc ∈ mT1 := sep_mem_of_left
        (by unfold lkTypeCheckerMem at hmT1; fperm hmT1 : (cell64 tc stRaw ⋆ _) mT1)
        fun _ h0 => dl_cell64_base h0
      have htcIn2 : tc ∈ mT2 := by
        obtain ⟨mE1, mE2, rfl, _, hE1, hE2⟩ := sep_iff.mp hmT2
        cases hE1; cases hE2
        have hInEF : ed.es ∈ mEnv0.union mSlack0 := by
          unfold LkDecodeEnvData.mem at hmEF0; rw [ite_eq_right hes] at hmEF0
          cases htk : ed.tokEs with
          | none => rw [htk] at hmEF0; exact False.elim hmEF0
          | some aSz =>
            rw [htk] at hmEF0; rcases hmEF0 with ⟨hslen, hlv, hsp⟩
            have hS := sep_mono (P := lkEnvSlots ed.es ed.slots) (fun _ hs => by
              have hle := hlv.2.2.1; have hnw := hlv.2.2.2.2
              have hr := lkEnvSlots_to_region ed.es ed.slots (by omega) hs
              rwa [hslen] at hr)
              (by fperm hsp : (lkEnvSlots ed.es ed.slots ⋆ _) (mEnv0.union mSlack0))
            have hcapPos := (hEnvAl0.1.2.2 hes).1
            exact sep_mem_of_left hS fun _ hr => mem_dom_of_region_pos (by omega) hr
        rw [h] at hInEF
        rcases ExtHashMap.mem_union_iff.mp hInEF with h0 | h0
        · exact ExtHashMap.mem_union_iff.mpr (Or.inl h0)
        · exact ExtHashMap.mem_union_iff.mpr (Or.inr (by
            rw [hmExtEq]; exact ExtHashMap.mem_union_iff.mpr (Or.inr
              (ExtHashMap.mem_union_iff.mpr (Or.inr h0)))))
      exact br_disj_mem_not_in hdT12 htcIn1 htcIn2) hc
  have hmEF' : ed.mem (H_real', ext0') envRaw (mEnv0.union mSlack0) :=
    br_ed_mem_heap_indep hEsSub hmEF0
  -- Lift `v2AlignEnvInv`, `LkEnvDataReflectsLkEnv`, `v2MvBlkMem`, `v2MvBlkCacheAt`
  have hAextSub : ∀ q c, A_ext' q = some c → ext0' q = some c := fun q c hq => by
    have hR : rawBase q = none := (hDisjRE' q).resolve_right (by rw [hq]; simp)
    have hR0 : rawBase0 q = none := by unfold rawBase0 AllocMap.erase; split; rfl; exact hR
    simp [ext0', allocMapUnion, hR0, hq]
  have hEnvAl' : v2AlignEnvInv (H_real', ext0') envRaw ed :=
    UnivV2LoopInvAlignState.v2AlignEnvInv_mono hEnvAl0 hwf' hleEd
  have ⟨hRef', hQi', hTl', hSnd', hCmp'⟩ :=
    gfNi_ed_reflect_mono (rest := bagEmpty) hwf' ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      (hleEd.anti fun _ hr => heapReach_mono_root (fun q hq => by
        dsimp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega) _ hr) hRef0 hQi0 hTl0 hSnd0 hCmp0
  have hBlkOut' : v2MvBlkMem rt blk pCb0 pExec0 nbTbl0 pins0 np0 rsl0 ev0 csH0 blkCap0 pinCap0
      pes0 mvM0 ext_out0 mOut0 (H_real', ext0') hBag0 mH0' :=
    dl_mvBlkMem_mono (LkHeapLeOn.refl _ _) (fun q c _ hq => hAextSub q c hq) hBlk'
  have hMvCOut' : v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv lps v envRaw blk rt
      ed H_real' ext0' mH0' := by
    obtain ⟨mvEnv, mvTc, Rmv, hTcM, hmM, hSndM⟩ := hMvC'
    obtain ⟨mMv, mRmv, rfl, hdMv, hmMv, hRmv⟩ := sep_iff.mp hmM
    exact ⟨mvEnv, mvTc, Rmv, hTcM, sep_iff.mpr ⟨mMv, mRmv, rfl, hdMv,
      br_tcMem_ext_mono (fun q c _ hq => hAextSub q c hq) hmMv, hRmv⟩, hSndM⟩
  -- Prove `v2ExtFramedSplit ext0' ...`
  have hSplit' : v2ExtFramedSplit ext0' 0#64 stRaw envRaw ed td'
      (Eq mH0' ⋆ lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
       cell (t := i32) (opsRaw + 48#64) err0 ⋆
       cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
       cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
       cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0) := by
    intro q c hq; dsimp only [ext0', allocMapUnion] at hq
    cases hR0 : rawBase0 q with
    | some c0 =>
      rw [hR0] at hq; cases hq
      have hneTc : q ≠ tc := fun h => by subst h; simp [rawBase0] at hR0
      rw [show rawBase0 q = rawBase q by simp [rawBase0, hneTc]] at hR0
      rcases hRawRest q c hneTc hR0 with rfl | rfl | ⟨hes, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hes, rfl⟩)))
    | none =>
      rw [hR0] at hq
      cases hA0 : A_ext' q with
      | some c1 =>
        rw [hA0] at hq; cases hq
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hAextFr' q c hA0)))))
      | none =>
        rw [hA0] at hq
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hBufEq']; exact hq)))))
  -- Prove `v2HeapInv H_real' ...`
  have hV2Out : v2HeapInv H_real' (bagAdd (v2BagOfTcTmp 1#64 dyn'.d1 dyn'.d2 dyn'.dn)
      (bagAdd (v2BagOfOptPtr r_out) (bagAdd td'.bag (bagAdd hBag0 R_keep)))) := by
    have hV2Alg : v2HeapInv H_real'
        (fun q => (msLocRc dyn' cs' R_pin' ngPfx' q + hBag0 q) + rcFull R_keep R_out q) :=
      ⟨⟨hwf', hnd', hmd', hmpz', hmpzLe', hcsSz', hrc', hLive'⟩,
       lkHeapStrictSub_to_mpzOnReach hSub' hmpzLe'⟩
    refine v2HeapInv_weaken (fun q => ?_) hV2Alg
    have h1 : td'.bag q ≤ sfTcCachesMapRc cs' q + R_pin' q + rcUnit ngPfx' q := hBagTd' q
    dsimp only [R_out, msLocRc, UnivTcTotalTermBase.diagRc, UnivTcTotalTermBase.rcUnitOpt,
      rcFull, bagAdd, v2BagOfTcTmp, v2BagOfOptPtr, bagSingle, bagEmpty, rcUnit, rcAdd1] at h1 ⊢
    rw [hHead1]
    simp only [show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
    by_cases hr0 : r_out = 0#64 <;> by_cases hqr : q = r_out <;> by_cases hq1 : q = 1#64 <;>
      by_cases hd1 : dyn'.d1 = 0#64 <;> by_cases hd2 : dyn'.d2 = 0#64 <;>
      by_cases hdn : dyn'.dn = 0#64 <;>
      simp only [hr0, hqr, hq1, hd1, hd2, hdn, ↓reduceIte, bagSingle, bagEmpty,
        rcAdd1] at h1 ⊢ <;> omega
  -- Repack spatial memory `m2`
  have hm2Out : (LkTwoZoneExtInv rt H_real' LkPersistMap.empty (ext0'.insert tc tcCap) ⋆
      lkTypeCheckerMem tc stRaw 1#64 0#64 0#64 1#32 0#32 0#64 0#64 64#64 dyn'.fl dyn'.err dyn'.pad
        dyn'.d1 dyn'.d2 dyn'.dn (blk + 400#64) 134217728#64 ⋆
      td'.mem (H_real', ext0') stRaw rt 0#64 envRaw ⋆
      region (tc + 120#64) (tcCap - 120) ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
      cell (t := i32) (opsRaw + 48#64) err0 ⋆
      (ed.mem (H_real', ext0') envRaw ⋆ Eq mH0' ⋆
       cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
       cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
       cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0)) m2 := by
    have hEqExt : Eq mExt' = (Eq mH0' ⋆ (Eq mRest0' ⋆ Eq mSlack0)) := by
      funext mx; apply propext; constructor
      · intro h; cases h; rw [hmExtEq]
        exact sep_iff.mpr ⟨mH0', mRest0'.union mSlack0, rfl, hdHR', rfl,
          sep_iff.mpr ⟨mRest0', mSlack0, rfl, hdRS', rfl, rfl⟩⟩
      · intro h; obtain ⟨a, bc, hu1, _, ha, hbc⟩ := sep_iff.mp h
        obtain ⟨b, c, hu2, _, hb, hc⟩ := sep_iff.mp hbc
        cases ha; cases hb; cases hc; rw [← hu2, ← hmExtEq] at hu1; exact hu1
    have hEqEF : (Eq mEnv0 ⋆ Eq mSlack0) = Eq (mEnv0.union mSlack0) := by
      funext mx; apply propext; constructor
      · intro h; obtain ⟨a, b, hu, _, ha, hb⟩ := sep_iff.mp h; cases ha; cases hb; exact hu
      · intro h; cases h; exact sep_iff.mpr ⟨mEnv0, mSlack0, rfl, hdES0, rfl, rfl⟩
    have hTcM2 : (lkTypeCheckerMem tc stRaw dyn'.head dyn'.numIdx 0#64 1#32 dyn'.er dyn'.lpP
        dyn'.recD dyn'.maxRecD dyn'.fl dyn'.err dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn (blk + 400#64)
        134217728#64 ⋆ Eq mEnv0 ⋆ Eq mExt' ⋆ td'.mem (H_real', ext0') stRaw rt 0#64 envRaw ⋆
        LkTwoZoneExtInv rt H_real' LkPersistMap.empty (ext0'.insert tc tcCap)) m2 := by
      have h0 := sep_iff.mpr ⟨mZ', mR0', huZ', hdZ', hmZ',
        sep_iff.mpr ⟨mTc', mTd', huTcTd, hdTcTd, hmTc', hmTdMem'⟩⟩
      fperm h0
    rw [hHead1, hNum0, hEr0, hLp0, hRd0, hMrd0, hEqExt] at hTcM2
    have hTcM3 : ((Eq mEnv0 ⋆ Eq mSlack0) ⋆ Eq mRest0' ⋆
        LkTwoZoneExtInv rt H_real' LkPersistMap.empty (ext0'.insert tc tcCap) ⋆
        lkTypeCheckerMem tc stRaw 1#64 0#64 0#64 1#32 0#32 0#64 0#64 64#64 dyn'.fl dyn'.err
          dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn (blk + 400#64) 134217728#64 ⋆
        td'.mem (H_real', ext0') stRaw rt 0#64 envRaw ⋆ Eq mH0') m2 := by fperm hTcM2
    rw [hEqEF] at hTcM3
    have hTcM4 := sep_mono (P := Eq (mEnv0.union mSlack0))
      (P' := ed.mem (H_real', ext0') envRaw) (fun _ hx => hx ▸ hmEF')
      (by fperm hTcM3 : (Eq (mEnv0.union mSlack0) ⋆ _) m2)
    have hTcM5 := sep_mono (P := Eq mRest0') (fun _ hx => hx ▸ hmRest0')
      (by fperm hTcM4 : (Eq mRest0' ⋆ _) m2)
    fperm hTcM5
  refine ⟨H_real', hleKeep, hleAll,
    fun p e he => liveExprIn_mono (lkHeapStrictSub_le hSub') (liveExprIn_mask_iff.mp (hH' ▸ he)),
    fun p lp hlp => liveLpsIn_mono (lkHeapStrictSub_le hSub') (liveLpsIn_mask_iff.mp (hH' ▸ hlp)),
    dyn'.fl, dyn'.d1, dyn'.d2, dyn'.dn, dyn'.err, dyn'.pad, le0, err0, tcCap, ext0', td', ed,
    hBag0, mH0', h120, hfitTc, hExt0Tc, Nat.le_trans hfl' hkLe, (fun h => by cases h), herr0',
    ⟨hTc', hngIdx'⟩, rfl, ⟨pfxNm', hng', hCachesDec'⟩, hEnvAl', hRef', hQi', hTl', hSnd', hCmp',
    ⟨pCb0, pExec0, nbTbl0, pins0, np0, rsl0, ev0, csH0, blkCap0, pinCap0, pes0, mvM0, ext_out0,
      mOut0, mTbl0, hKiss, hCbA, hExA, hTblA, hTblM, hRoT, hBlkOut'⟩,
    hMvCOut', hBagSub, hDisjRo', hV2Out, hSplit', hm2Out⟩

end

/-! ## 5. 100% Closed Live Kissat Mode-V `lk_tc_accel_dispatch` Zero-Mutation Miss -/

private theorem br_accel_mExt_repack {mHk' mHkTail mRS mRestCore m' : Mem 64}
    {mRest mU : Mem 64}
    (hu' : mHk'.union mRest = m') (hd' : mHk'.inter mRest = ∅)
    (huT : mHkTail.union mU = mRest) (hdT : mHkTail.inter mU = ∅)
    (huU : mRS.union mRestCore = mU) (hdU : mRS.inter mRestCore = ∅) :
    mHk'.inter mHkTail = ∅ ∧
    (mHk'.union mHkTail).inter mRS = ∅ ∧
    ((mHk'.union mHkTail).union mRS).inter mRestCore = ∅ ∧
    ((mHk'.union mHkTail).union mRS).union mRestCore = m' := by
  have hd1' : mHk'.inter mHkTail = ∅ := by
    apply ExtHashMap.ext_getElem?; intro q
    simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
    by_cases hq : q ∈ mHkTail
    · rw [ite_eq_left hq]; refine ExtHashMap.getElem?_eq_none fun h1 =>
        br_disj_mem_not_in hd' h1 (by rw [← huT]; exact ExtHashMap.mem_union_iff.mpr (Or.inl hq))
    · rw [ite_eq_right hq]
  have hd2' : (mHk'.union mHkTail).inter mRS = ∅ := by
    apply ExtHashMap.ext_getElem?; intro q
    simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
    by_cases hq : q ∈ mRS
    · rw [ite_eq_left hq]; refine ExtHashMap.getElem?_eq_none fun h1 => by
        rcases ExtHashMap.mem_union_iff.mp h1 with ha | hb
        · exact br_disj_mem_not_in hd' ha (by
            rw [← huT, ← huU]
            exact ExtHashMap.mem_union_iff.mpr (Or.inr (ExtHashMap.mem_union_iff.mpr (Or.inl hq))))
        · exact br_disj_mem_not_in hdT hb
            (by rw [← huU]; exact ExtHashMap.mem_union_iff.mpr (Or.inl hq))
    · rw [ite_eq_right hq]
  have hdEM : ((mHk'.union mHkTail).union mRS).inter mRestCore = ∅ := by
    apply ExtHashMap.ext_getElem?; intro q
    simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
    by_cases hq : q ∈ mRestCore
    · rw [ite_eq_left hq]; refine ExtHashMap.getElem?_eq_none fun h1 => by
        rcases ExtHashMap.mem_union_iff.mp h1 with h1a | h1b
        · rcases ExtHashMap.mem_union_iff.mp h1a with ha | hb
          · exact br_disj_mem_not_in hd' ha (by
              rw [← huT, ← huU]
              exact ExtHashMap.mem_union_iff.mpr
                (Or.inr (ExtHashMap.mem_union_iff.mpr (Or.inr hq))))
          · exact br_disj_mem_not_in hdT hb
              (by rw [← huU]; exact ExtHashMap.mem_union_iff.mpr (Or.inr hq))
        · exact br_disj_mem_not_in hdU h1b hq
    · rw [ite_eq_right hq]
  exact ⟨hd1', hd2', hdEM, by rw [br_union_assoc, br_union_assoc, huU, huT, hu']⟩

private theorem br_accel_hk_dom {blk pCb0 : BitVec 64} {inH1 inH2 : BitVec 32}
    {hi1 mi1 rj1 hi2 mi2 rj2 : BitVec 64} {mHk1 mHk2 : Mem 64}
    (h1 : lkAccelHooksMem (blk + 400#64) pCb0 (blk + 608#64) inH1 1#32 hi1 mi1 rj1 mHk1)
    (h2 : lkAccelHooksMem (blk + 400#64) pCb0 (blk + 608#64) inH2 1#32 hi2 mi2 rj2 mHk2) :
    ∀ k, k ∈ mHk1 ↔ k ∈ mHk2 := by
  intro k
  have hc64 : ∀ {a v1 v2 : BitVec 64} {ma mb : Mem 64},
      cell64 a v1 ma → cell64 a v2 mb → ∀ q, q ∈ ma ↔ q ∈ mb := by
    intro a v1 v2 ma mb ha hb q
    have ha' : ma = (Int.toBytes 8 v1.toInt).At a := ha.symm
    have hb' : mb = (Int.toBytes 8 v2.toInt).At a := hb.symm
    rw [ha', hb', mem_At_iff, mem_At_iff, Int.toBytes_length, Int.toBytes_length]
  have hc32 : ∀ {a : BitVec 64} {v1 v2 : BitVec 32} {ma mb : Mem 64},
      cell (t := i32) a v1 ma → cell (t := i32) a v2 mb → ∀ q, q ∈ ma ↔ q ∈ mb := by
    intro a v1 v2 ma mb ha hb q
    have ha' : ma = (Int.toBytes 4 v1.toInt).At a := ha.symm
    have hb' : mb = (Int.toBytes 4 v2.toInt).At a := hb.symm
    rw [ha', hb', mem_At_iff, mem_At_iff, Int.toBytes_length, Int.toBytes_length]
  unfold lkAccelHooksMem at h1 h2
  obtain ⟨a1, b7, rfl, _, ha1, hb7⟩ := sep_iff.mp h1
  obtain ⟨a2, b6, rfl, _, ha2, hb6⟩ := sep_iff.mp ha1
  obtain ⟨a3, b5, rfl, _, ha3, hb5⟩ := sep_iff.mp ha2
  obtain ⟨a4, b4, rfl, _, ha4, hb4⟩ := sep_iff.mp ha3
  obtain ⟨a5, b3, rfl, _, ha5, hb3⟩ := sep_iff.mp ha4
  obtain ⟨b1, b2, rfl, _, hb1, hb2⟩ := sep_iff.mp ha5
  obtain ⟨c1, d7, rfl, _, hc1, hd7⟩ := sep_iff.mp h2
  obtain ⟨c2, d6, rfl, _, hc2, hd6⟩ := sep_iff.mp hc1
  obtain ⟨c3, d5, rfl, _, hc3, hd5⟩ := sep_iff.mp hc2
  obtain ⟨c4, d4, rfl, _, hc4, hd4⟩ := sep_iff.mp hc3
  obtain ⟨c5, d3, rfl, _, hc5, hd3⟩ := sep_iff.mp hc4
  obtain ⟨d1, d2, rfl, _, hd1, hd2⟩ := sep_iff.mp hc5
  simp only [ExtHashMap.union_eq, ExtHashMap.mem_union_iff,
    hc64 hb1 hd1 k, hc64 hb2 hd2 k, hc32 hb3 hd3 k, hc32 hb4 hd4 k,
    hc64 hb5 hd5 k, hc64 hb6 hd6 k, hc64 hb7 hd7 k]

private theorem br_accel_eqExt_split {mExt mHk0 mHkTail mRS : Mem 64}
    (hmExtEq : mExt = (mHk0.union mHkTail).union mRS)
    (hdHk : mHk0.inter mHkTail = ∅)
    (hdHR : (mHk0.union mHkTail).inter mRS = ∅) :
    Eq mExt = (Eq mHk0 ⋆ (Eq mHkTail ⋆ Eq mRS)) := by
  funext mx; apply propext; constructor
  · intro h; cases h; rw [hmExtEq]
    exact sep_iff.mpr ⟨mHk0, mHkTail.union mRS, (br_union_assoc _ _ _).symm,
      br_union_disj hdHk (by
        apply ExtHashMap.ext_getElem?; intro k
        simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
        by_cases hk : k ∈ mRS
        · rw [ite_eq_left hk]; refine ExtHashMap.getElem?_eq_none fun h1 =>
            br_disj_mem_not_in hdHR (ExtHashMap.mem_union_iff.mpr (Or.inl h1)) hk
        · rw [ite_eq_right hk]), rfl,
      sep_iff.mpr ⟨mHkTail, mRS, rfl, by
        apply ExtHashMap.ext_getElem?; intro k
        simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
        by_cases hk : k ∈ mRS
        · rw [ite_eq_left hk]; refine ExtHashMap.getElem?_eq_none fun h1 =>
            br_disj_mem_not_in hdHR (ExtHashMap.mem_union_iff.mpr (Or.inr h1)) hk
        · rw [ite_eq_right hk], rfl, rfl⟩⟩
  · intro h; obtain ⟨a, bc, hu1, _, ha, hbc⟩ := sep_iff.mp h
    obtain ⟨b, c, hu2, _, hb, hc⟩ := sep_iff.mp hbc
    cases ha; cases hb; cases hc
    rw [hmExtEq, br_union_assoc, hu2]; exact hu1

private theorem br_accel_cb_miss_step
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ_inner : CodeSpecEnv}
    (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hCkM : SpecMono
      (fun xs m Q _ => semL2 (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2 (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (h2step : minFloor + 2 * stepCost ≤ maxB)
    (hPresPlain : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro g a b xs m P E →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoPlain : ∀ g a b xs m P Q E,
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro g a b xs m Q E)
    (hPresΨ : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_inner p a b xs m P E →
      Ψ_inner p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    {rt blk envP envVer raw e pExec0 nbTbl0 pins0 np0 rsl0 ev0 csH0 : BitVec 64}
    {nbMrd nbFl nbRsv : BitVec 64}
    {t0 t1 : BitVec 32}
    {t2 t3 t4 t5 t6 u8 u9 u10 u11 u12 nb0 nb1 nb2 nb3 nb4 nb5 nb6 fl : BitVec 64}
    {H_real : LkHeapMap} {R_alg : Bag} {A_tot : AllocMap} {eE : LkExpr}
    {F_rest : Mem 64 → Prop} {Qcb : Post [i64]} {m2b : Mem 64}
    (hrtNe : rt ≠ 0#64) (hraw0 : raw ≠ 0#64) (heNe : e ≠ 0#64) (henvNe : envP ≠ 0#64)
    (hBlkNe : blk ≠ 0#64) (h216 : blk + 216#64 ≠ 0#64) (h296 : blk + 296#64 ≠ 0#64)
    (h448 : blk + 448#64 ≠ 0#64) (h504 : blk + 504#64 ≠ 0#64) (h608 : blk + 608#64 ≠ 0#64)
    (h624 : blk + 624#64 ≠ 0#64) (hPinsNe : pins0 ≠ 0#64) (hTblNe : nbTbl0 ≠ 0#64)
    (hNp1 : 1 ≤ np0.toNat) (hDisj2b : m2b.inter ro.mem = ∅)
    (hAlgR : LkAlgHeapInvLe 0 H_real R_alg)
    (heR : LiveExprIn H_real e eE) (hNoLit : tcNoLitProjMData eE = true)
    (hEvLive : ev0 ≠ 0#64 → ∃ evNm, LiveNameIn H_real ev0 evNm)
    (hm2bZ : (LkTwoZoneExtInv rt H_real LkPersistMap.empty A_tot ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem raw envP 0#64 0#64 0#64 0#64 0#64 0#64 fl
        0#32 0#32 1#32 1#32 envP envVer ⋆ F_rest) m2b)
    (hmCells : (Wp2.lkSfHookCfgMem (blk + 216#64) rsl0 ev0 pins0 np0 ⋆
      Wp2.lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        0#64 0#64 0#64 csH0 pExec0 u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem (blk + 504#64) blk pins0 np0 nbTbl0 1#64 (blk + 448#64) (blk + 624#64)
        0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
      UnivV2DriverWpLoop.lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
      (fun _ => True)) m2b)
    (hmRup0 : ∃ Rup0, (cell64 raw envP ⋆ cell64 (envP + 48#64) 0#64 ⋆ Rup0) m2b)
    (hQcb : Qcb (0#64, ()) m2b) :
    sfV2AccelCbEnv ro Ψ_inner (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro)
      "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] (rt, raw, e, blk + 608#64, ()) m2b
      Qcb (fun _ _ _ _ => False) := by
  obtain ⟨hxb, hIp, hTg, hGt, hGd, hNu, hSl, hSc, hNe, hS3, hPi, hFp, hClr, hMal, hFree, hInit,
    hTd, hChk, hDeq, hInc, hDec, hNat, hNil, hApp, hMc, hMkLit⟩ :=
    UnivV2LoopAlignDriverCbL1.sfCanonΓ2Plain_has_kissatCb_all25 api ro h2step
  apply UnivV2LoopAlignDriverCbL1.sfV2AccelCbEnv_has_accel_cb_kissat_safe ro Ψ_inner _ hxb hΨM
    hPresPlain hMonoPlain hPresΨ hCkM hDqM hIp hTg hGt hGd hNu hSl hSc hNe hS3 hPi hFp hClr
    hMal hFree hInit hTd hChk hDeq hInc hDec hNat hNil hApp hMc hMkLit
  obtain ⟨Rup0, hmR0⟩ := hmRup0
  have hAfterTier2 :
      (∃ werr2 Rw2, (cell (t := i32) (raw + 64#64) werr2 ⋆ Rw2) m2b ∧
        if (0#64 : BitVec 64) ≠ 0#64 ∨ werr2 ≠ 0#32 then Qcb (0#64, ()) m2b
        else ∃ mctxK RmK, (cell64 (blk + 608#64) mctxK ⋆ RmK) m2b ∧
          if mctxK = 0#64 then Qcb (0#64, ()) m2b
          else Wp2.lkSfModeVCbSpec (fun _ _ _ _ => False) (fun _ _ _ _ => False)
            (rt, raw, e, mctxK, ()) m2b Qcb (fun _ _ _ _ => False)) := by
    refine ⟨0#32, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm2bZ; fperm hm2bZ, ?_⟩
    rw [ite_eq_right (by decide : ¬ ((0#64 : BitVec 64) ≠ 0#64 ∨ (0#32 : BitVec 32) ≠ 0#32))]
    refine ⟨blk + 296#64, _,
      by unfold UnivV2DriverWpLoop.lkSfV2AccelCtxMem at hmCells; fperm hmCells, ?_⟩
    rw [ite_eq_right h296]
    dsimp only [Wp2.lkSfModeVCbSpec]
    rw [ite_eq_right (by
      rintro (h | h | h | h); exact hrtNe h; exact hraw0 h; exact h296 h; exact heNe h)]
    refine ⟨envP, 0#64, Rup0, by rw [ite_eq_right henvNe]; exact hmR0, ?_⟩
    rw [ite_eq_right (by rintro (h | h); exact henvNe h; exact h rfl)]
    refine ⟨blk, blk + 216#64, blk + 248#64, 0#64, 0#64, 0#64, csH0, pExec0,
      u8, u9, u10, u11, u12, _, by fperm hmCells, ?_⟩
    rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]
    exact hQcb
  dsimp only [UnivV2AccelTcSafeModeVWp.lkSfV2AccelCbSpec]
  rw [ite_eq_right (by
    rintro (h | h | h | h); exact hrtNe h; exact hraw0 h; exact h608 h; exact heNe h)]
  refine ⟨blk + 504#64, _,
    by unfold UnivV2DriverWpLoop.lkSfV2AccelCtxMem at hmCells; fperm hmCells, ?_⟩
  rw [ite_eq_right h504]
  dsimp only [lkCps, UnivV2AccelTcSafeNb5Wp.lkSfV2NativeBinCbSpec]
  rw [ite_eq_right (by
    rintro (h | h | h | h); exact hrtNe h; exact hraw0 h; exact h504 h; exact heNe h)]
  refine ⟨envP, 0#64, Rup0, by rw [ite_eq_right henvNe]; exact hmR0, ?_⟩
  rw [ite_eq_right (by rintro (h | h); exact henvNe h; exact h rfl)]
  refine ⟨blk, pins0, np0, nbTbl0, 1#64, blk + 448#64, blk + 624#64, 0#64, 0#64, 0#64,
    nbMrd, nbFl, nbRsv, _, by fperm hmCells, ?_⟩
  rw [ite_eq_left
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))]
  refine ⟨0#32, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm2bZ; fperm hm2bZ, ?_⟩
  rw [ite_eq_right (by decide : ¬ ((0#64 : BitVec 64) ≠ 0#64 ∨ (0#32 : BitVec 32) ≠ 0#32))]
  refine ⟨blk + 296#64, _,
    by unfold UnivV2DriverWpLoop.lkSfV2AccelCtxMem at hmCells; fperm hmCells, ?_⟩
  rw [ite_eq_right h296]
  refine ⟨blk + 216#64, _, by unfold lkSfModeVCtxMem at hmCells; fperm hmCells, ?_⟩
  rw [ite_eq_right h216]
  refine ⟨blk + 504#64, ev0, _,
    by unfold UnivV2DriverWpLoop.lkSfV2AccelCtxMem Wp2.lkSfHookCfgMem at hmCells; fperm hmCells, ?_⟩
  dsimp only [lkCps, UnivV2AccelTcSafeNb5Wp2.lkSfV2NativeBin5CbSpec]
  by_cases hev0 : ev0 = 0#64
  · rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr hev0))))]; exact hAfterTier2
  rw [ite_eq_right (by rintro (h | h | h | h | h); exact hrtNe h; exact hraw0 h; exact h504 h;
                        exact heNe h; exact hev0 h)]
  refine ⟨envP, 0#64, Rup0, by rw [ite_eq_right henvNe]; exact hmR0, ?_⟩
  rw [ite_eq_right (by rintro (h | h); exact henvNe h; exact h rfl)]
  refine ⟨blk, pins0, np0, nbTbl0, 1#64, blk + 448#64, blk + 624#64, _,
    by unfold lkSfNativeBinCtxMem at hmCells; fperm hmCells, ?_⟩
  have hnp0 : np0 ≠ 0#64 := fun h => by rw [h] at hNp1; exact absurd hNp1 (by decide)
  rw [ite_eq_right (by
    rintro (h | h | h | h | h | h | h | h)
    exact hBlkNe h; exact hPinsNe h; exact hnp0 h; exact hTblNe h
    exact absurd h (by decide); exact absurd h (by decide); exact h448 h; exact h624 h)]
  obtain ⟨evNm, hEvNm⟩ := hEvLive hev0
  refine ⟨hDisj2b, v2Tc4_nb5Recog_miss_of_noLit ro (A_tot := A_tot)
    (F := TypeChecker.LiveAccelWp.lkWhnfCtxMem raw envP 0#64 0#64 0#64 0#64 0#64 0#64 fl
      0#32 0#32 1#32 1#32 envP envVer ⋆ F_rest)
    hAlgR (by fperm hm2bZ) heR hNoLit (fun _ => hEvNm) fun _ => ?_⟩
  dsimp only; rw [ite_eq_left rfl]; exact hAfterTier2

private theorem br_accel_expr_ns {H_real : LkHeapMap} {p : BitVec 64} {eE : LkExpr}
    (he : LiveExprIn H_real p eE) : isTaggedScalar p = false := by
  cases eE with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases he with ⟨_, hc, _⟩; exact hc.2.1
  | const _ _ | app _ _ | mdata _ _ => rcases he with ⟨_, _, hc, _⟩; exact hc.2.1
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact hc.2.1
  | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _⟩; exact hc.2.1

private theorem br_accel_app_of_tag5 {rt e : BitVec 64} {H_real : LkHeapMap} {eE : LkExpr}
    {m : Mem 64} {eHdr : LeanObjHdr} {Re : Mem 64 → Prop}
    (hinv : LkLiveHeapInv rt H_real m) (he : LiveExprIn H_real e eE)
    (hmED : (LeanObjHdr.bytesRep.atPtr e eHdr ⋆ Re) m) (htag5 : eHdr.tag = 5#8) :
    ∃ fp ap f a, LkTwoZoneCtor H_real LkPersistMap.empty e 5 [fp, ap]
      (scalarToBytes i64 (LkExpr.app f a).data) ∧ LiveExprIn H_real ap a := by
  have hmED' : (cell64 e eHdr.toWord ⋆ Re) m := hmED
  have hTagNE : ∀ {t : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      t ≠ 5 → LkTwoZoneCtor H_real LkPersistMap.empty e t objs sc → False := by
    intro t objs sc ht hc
    obtain ⟨hdr', _, htg', _, _, hmH'⟩ := liveCtor_sep hinv hc
    have hmH'' : (cell64 e hdr'.toWord ⋆ array64 (e + 8#64) objs ⋆
        bytes (e + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆ _) m := hmH'
    have hW : hdr'.toWord = eHdr.toWord :=
      Option.some.inj ((loadVal_cell64 (by fperm hmH'')).symm.trans (loadVal_cell64 hmED'))
    have hF : ∀ h : LeanObjHdr, (h.toWord >>> (56 : Nat)).setWidth 8 = h.tag := fun h => by
      unfold LeanObjHdr.toWord; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
        BitVec.getLsbD_shiftLeft, hi, show i < 64 by omega, show 56 + i < 64 by omega,
        show ¬ (56 + i < 32) by omega, show ¬ (56 + i < 48) by omega,
        show ¬ (56 + i < 56) by omega, BitVec.getLsbD_of_ge h.rc (56 + i) (by omega),
        BitVec.getLsbD_of_ge h.csSz (56 + i - 32) (by omega),
        BitVec.getLsbD_of_ge h.other (56 + i - 48) (by omega),
        show 56 + i - 56 = i by omega, decide_true, decide_false, Bool.not_false,
        Bool.true_and, Bool.and_false, Bool.false_or]
    have hT : hdr'.tag = eHdr.tag := by
      have h1 := congrArg (fun w : BitVec 64 => (w >>> (56 : Nat)).setWidth 8) hW
      rw [hF, hF] at h1; exact h1
    rw [hT, htag5] at htg'; exact ht htg'.symm
  cases eE with
  | app f a => rcases he with ⟨fp, ap, hc, _, ha⟩; exact ⟨fp, ap, f, a, hc, ha⟩
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
    rcases he with ⟨_, hc, _⟩; exact False.elim (hTagNE (by decide) hc)
  | const _ _ | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩; exact False.elim (hTagNE (by decide) hc)
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; exact False.elim (hTagNE (by decide) hc)
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩; exact False.elim (hTagNE (by decide) hc)

private theorem br_accel_mvC_transfer {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {envRaw blk rt mvEnv : BitVec 64}
    {ed : LkDecodeEnvData} {H_real : LkHeapMap} {A_ext : AllocMap}
    {mvTc : LkDecodeTcStateData} {m mExt mH0 mRS mH0' : Mem 64}
    {Rext Rmv0 Rmv' : Mem 64 → Prop}
    (hInv : LkLiveHeapInv rt H_real m) (hmExtEq : mExt = mH0.union mRS)
    (hdHR : mH0.inter mRS = ∅) (hm : (Eq mExt ⋆ Rext) m)
    (hMvTc : sfSafeTcInv (H_real, A_ext) blk mvEnv mvTc)
    (hmH0 : (mvTc.mem (H_real, A_ext) blk rt 0#64 mvEnv ⋆ Rmv0) mH0)
    (hmH0' : (mvTc.mem (H_real, A_ext) blk rt 0#64 mvEnv ⋆ Rmv') mH0')
    (hMvC : v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv lps v envRaw blk rt
      ed H_real A_ext mH0) :
    v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv lps v envRaw blk rt
      ed H_real A_ext mH0' := by
  obtain ⟨mvE, mvT, Rmv, hTcM, hmM, hSM⟩ := hMvC
  obtain ⟨hE, hVer, hEmpTr, hValTr⟩ := UnivV2TcTriadCloseInv.tc_sameMem_tcState_transfer hInv hInv
    hTcM hMvTc
    (by have h1 := sep_mono (P := Eq mExt) (P' := (mvT.mem (H_real, A_ext) blk rt 0#64 mvE ⋆ Rmv) ⋆
          Eq mRS) (fun _ hx => by rw [← hx, hmExtEq]; exact sep_iff.mpr ⟨mH0, mRS, rfl, hdHR, hmM,
          rfl⟩) hm; fperm h1)
    (by have h1 := sep_mono (P := Eq mExt) (P' := (mvTc.mem (H_real, A_ext) blk rt 0#64 mvEnv ⋆
          Rmv0) ⋆ Eq mRS) (fun _ hx => by rw [← hx, hmExtEq]; exact sep_iff.mpr ⟨mH0, mRS, rfl,
          hdHR, hmH0, rfl⟩) hm; fperm h1)
  refine ⟨mvEnv, mvTc, Rmv', hMvTc, hmH0', ?_⟩
  rcases hSM with hNe | hSt | ⟨hVe, pfx, hpfx, hval⟩
  · exact Or.inl (hE ▸ hNe)
  · exact Or.inr (Or.inl (hSt.imp hEmpTr fun ⟨v0, hv0, heq⟩ => ⟨v0, hv0, hVer ▸ heq⟩))
  · obtain ⟨hpfx2, hval2⟩ := hValTr bud env (fun _ _ _ _ _ _ => False) lkenv lps v pfx hpfx hval
    exact Or.inr (Or.inr ⟨hVer ▸ hVe, pfx, hpfx2, hval2⟩)

private theorem br_accel_disj_ro_upd {roMem m m' mHk0' mHk' mNoHk : Mem 64}
    (hDisj : m.inter roMem = ∅) (hu0 : mHk0'.union mNoHk = m) (hu' : mHk'.union mNoHk = m')
    (hDom : ∀ q, q ∈ mHk' ↔ q ∈ mHk0') : m'.inter roMem = ∅ := by
  apply ExtHashMap.ext_getElem?; intro q
  have h0 := congrArg (·[q]?) hDisj
  simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty] at h0 ⊢
  by_cases hqr : q ∈ roMem
  · rw [ite_eq_left hqr] at h0 ⊢
    refine ExtHashMap.getElem?_eq_none fun hqm' => ?_
    have hqm : q ∈ m := by
      rw [← hu', ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hqm'
      rw [← hu0, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
      exact hqm'.imp (hDom q).mp id
    rw [ExtHashMap.getElem?_eq_some_getElem hqm] at h0; cases h0
  · rw [ite_eq_right hqr]

private theorem br_accel_oom_setErr {ro : RoState} {cfg : SfTcMemSafeCfg} {rawBase : AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {bud : VBudget} {env : Spec.VEnv} {lps : List LkName} {v : Nat → Nat}
    {pfxNm0 : LkName} {ngIdx0 : Nat} {fvSt : SfFVarStore} {H : LkHeapMap} {R : Bag}
    {A : AllocMap} {F : Mem 64 → Prop} {Δ : VLCtx} {k : Nat} {m1 : Mem 64} {Q : Post [i64]}
    {mF mExt mEnv : Mem 64} {H_real : LkHeapMap} {dyn : SfTcDyn} {cs : SfTcCaches} {R_pin : Bag}
    {A_ext : AllocMap} {ngPfx ngIdx : BitVec 64}
    (hBody : ∀ m' dyn',
      dyn'.head = dyn.head → dyn'.numIdx = dyn.numIdx → dyn'.er = dyn.er →
      dyn'.lpP = dyn.lpP → dyn'.recD = dyn.recD → dyn'.maxRecD = dyn.maxRecD →
      dyn'.fl = dyn.fl → dyn'.pad = dyn.pad →
      (dyn'.err = 0#32 → dyn'.d1 = 0#64 ∧ dyn'.d2 = 0#64 ∧ dyn'.dn = 0#64) →
      LkLiveObjAtH H_real dyn'.d1 → LkLiveObjAtH H_real dyn'.d2 → LkLiveObjAtH H_real dyn'.dn →
      msLocRc dyn' cs R_pin ngPfx = msLocRc dyn cs R_pin ngPfx →
      (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
        (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A) ⋆
       (msTcFixedMem cfg dyn' ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m' →
      m'.inter ro.mem = ∅ →
      v2TcSemInv ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 fvSt dyn' H R A F Δ k m')
    (herr0 : dyn.err = 0#32 → dyn.d1 = 0#64 ∧ dyn.d2 = 0#64 ∧ dyn.dn = 0#64)
    (hd1 : LkLiveObjAtH H_real dyn.d1) (hd2 : LkLiveObjAtH H_real dyn.d2)
    (hd3 : LkLiveObjAtH H_real dyn.dn)
    (hm1 : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
      (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A) ⋆
      (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m1)
    (hQ : ∀ m',
      (m'.inter ro.mem = ∅ →
        ∃ dyn', dyn'.head = dyn.head ∧ dyn'.numIdx = dyn.numIdx ∧ dyn'.er = dyn.er ∧
          dyn'.lpP = dyn.lpP ∧ dyn'.recD = dyn.recD ∧ dyn'.maxRecD = dyn.maxRecD ∧
          dyn'.fl = dyn.fl ∧ dyn'.pad = dyn.pad ∧
          v2TcSemInv ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 fvSt dyn' H R A F Δ k m') →
      Q (0#64, ()) m') :
    lkCps lkTcSetErrSpec (cfg.tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () m2 => Q (0#64, ()) m2)
      m1 := by
  dsimp only [lkCps, lkTcSetErrSpec]
  refine ⟨dyn.err, dyn.pad, dyn.d1, dyn.d2, dyn.dn, _,
    by unfold msTcFixedMem lkTypeCheckerMem at hm1; fperm hm1, ?_⟩
  by_cases herrNe : dyn.err ≠ 0#32
  · rw [ite_eq_left herrNe]
    exact hQ m1 fun hD1 => ⟨dyn, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      hBody m1 dyn rfl rfl rfl rfl rfl rfl rfl rfl herr0 hd1 hd2 hd3 rfl hm1 hD1⟩
  · rw [ite_eq_right herrNe]
    have herrZ : dyn.err = 0#32 := Classical.not_not.mp herrNe
    obtain ⟨hd1Z, hd2Z, hdnZ⟩ := herr0 herrZ
    intro m2 hm2
    rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64),
      ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64),
      ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
    let dynErr : SfTcDyn := { dyn with err := 15#32, d1 := 0#64, d2 := 0#64, dn := 0#64 }
    have hLocEq : msLocRc dynErr cs R_pin ngPfx = msLocRc dyn cs R_pin ngPfx := by
      funext p; dsimp only [msLocRc, UnivTcTotalTermBase.diagRc, dynErr]
      rw [hd1Z, hd2Z, hdnZ]
    exact hQ m2 fun hD2 => ⟨dynErr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      hBody m2 dynErr rfl rfl rfl rfl rfl rfl rfl rfl
        (fun h => by dsimp only [dynErr] at h; cases h) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        hLocEq (by rw [hd1Z, hd2Z, hdnZ] at hm2
                   unfold msTcFixedMem lkTypeCheckerMem; dsimp only [dynErr]; fperm hm2) hD2⟩

public section

/-- 100% closed live Kissat Mode-V `lk_tc_accel_dispatch` zero-mutation miss (`0` hyps). -/
theorem v2Tc4_accelDispatch_live_miss_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_inner Ψ : CodeSpecEnv)
    (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hCkM : SpecMono
      (fun xs m Q _ => semL2 (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2 (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (h2step : minFloor + 2 * stepCost ≤ maxB)
    (hPresPlain : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro g a b xs m P E →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoPlain : ∀ g a b xs m P Q E,
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro g a b xs m Q E)
    (hPresΨ : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_inner p a b xs m P E →
      Ψ_inner p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc : BitVec 64}
    {tcCap : Nat} {le0 err0 : BitVec 32}
    {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat}
    {ed : LkDecodeEnvData} {hBag0 R_keep : Bag} {mEnv0 mSlack0 : Mem 64} {F_out0 : Mem 64 → Prop}
    {rawBase : AllocMap} {pfxNm0 : LkName} {ngIdx0 : Nat} {fvSt : SfFVarStore} {dyn : SfTcDyn}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F : Mem 64 → Prop}
    {Δ : VLCtx} {k : Nat} {e : BitVec 64} {eE : LkExpr} {H1 : LkHeapMap} {m : Mem 64}
    {Q : Post [i64]}
    (htc8 : tc + 8#64 ≠ 0#64) (hrtNe : rt ≠ 0#64) (henvNe : envRaw ≠ 0#64)
    (hHkNe : blk + 400#64 ≠ 0#64)
    (hNonInd : v2TcLkEnvNonIndBound8 lkenv)
    (hCb : ∀ pCb0 xs m0 Q0 X0,
      ro.codeAddr "lk_sf_v2_accel_cb" = some pCb0 → pCb0 ≠ 0#64 ∧
      ((m0.inter ro.mem = ∅ →
        sfV2AccelCbEnv ro Ψ_inner (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2 ro)
          "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0) →
       Ψ pCb0 [i64, i64, i64, i64] [i64] xs m0 Q0 X0))
    (hInv :
      v2TcSemInv ro
        (v2Tc4MkCfg rt envRaw ed.ver stRaw tc blk lkenv R_keep H1 mEnv0 htc8 hrtNe henvNe hNonInd)
        rawBase
        (v2TcSemExtInv ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc
          tcCap le0 err0 bud env lkenv lps v ed hBag0 H1 mSlack0 F_out0)
        bud env lps v pfxNm0 ngIdx0 fvSt dyn H R A F Δ k m)
    (he : LiveExprIn H e eE) (hNoLit : tcNoLitProjMData eE = true)
    (hQ : ∀ m',
      (m'.inter ro.mem = ∅ →
        ∃ dyn', dyn'.head = dyn.head ∧ dyn'.numIdx = dyn.numIdx ∧ dyn'.er = dyn.er ∧
          dyn'.lpP = dyn.lpP ∧ dyn'.recD = dyn.recD ∧ dyn'.maxRecD = dyn.maxRecD ∧
          dyn'.fl = dyn.fl ∧ dyn'.pad = dyn.pad ∧
          v2TcSemInv ro
            (v2Tc4MkCfg rt envRaw ed.ver stRaw tc blk lkenv R_keep H1 mEnv0 htc8 hrtNe henvNe
              hNonInd)
            rawBase
            (v2TcSemExtInv ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc
              tcCap le0 err0 bud env lkenv lps v ed hBag0 H1 mSlack0 F_out0)
            bud env lps v pfxNm0 ngIdx0 fvSt dyn' H R A F Δ k m') →
      Q (0#64, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  let cfg := v2Tc4MkCfg rt envRaw ed.ver stRaw tc blk lkenv R_keep H1 mEnv0
    htc8 hrtNe henvNe hNonInd
  let extInv := v2TcSemExtInv ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc
    tcCap le0 err0 bud env lkenv lps v ed hBag0 H1 mSlack0 F_out0
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hAccel
  dsimp only [TypeChecker.LiveAccelWp.lkTcAccelDispatchSpec]
  rcases hInv with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, lctxNodes, hH, hDisjRo, hmF, hAF, hFrA, hExt, hEnvPin, hRawFr, hSub,
    hDisjRE, hDisjRC, hDisjEC, hDisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf,
    hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx, hm, hsem1, hsem2, hsem3, hsem4,
    hsem5, hsem6, hsem7, hsem8⟩
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  let A_tot := allocMapUnion A_base A
  have hExt0 := hExt
  rcases hExt with ⟨hRextEq, hFrAext, hLeHb, mH0, mRest0, pCb0, pExec0, nbTbl0, pins0, np0, rsl0,
    ev0, csH0, blkCap0, pinCap0, pes0, mvM0, ext_out0, mOut0, mTbl0, hdRS, hdHR, hmExtEq, hAextFr,
    hKiss, hCbA, hExA, hTblA, hTblM, hRoT, hBlk, hMvC, hmRest0⟩
  subst R_ext
  rcases hBlk with ⟨hBlkNe, h216, h248, h296, h448, h504, h608, h624, h632, hBlkFit, hBlkExt,
    hPinsNe, hNp1, hNpLe, hPesL, hPinSz, hPinFit, hPinExt, hTblNe, hOutExt, hClMv, hDenMv, hCsD,
    mvEnv, mvTc, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hBagEq, hMvTc, hmH0⟩
  have hEvLive : ev0 ≠ 0#64 → ∃ evNm, LiveNameIn H_real ev0 evNm := fun hevNe => by
    have h1 := hDenMv.2.1
    cases heq : mvM0.evalWpName with
    | none => rw [heq] at h1; exact absurd h1 hevNe
    | some a => rw [heq] at h1; exact ⟨a, h1.2.2⟩
  let HkTail : Mem 64 → Prop :=
    mvTc.mem (H_real, A_ext) blk rt 0#64 mvEnv ⋆
    Wp2.lkSfHookCfgMem (blk + 216#64) rsl0 ev0 pins0 np0 ⋆
    Wp2.lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
    lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64) 0#64 0#64 0#64 csH0 pExec0
      u8 u9 u10 u11 u12 ⋆ lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
    lkSfNativeBinCtxMem (blk + 504#64) blk pins0 np0 nbTbl0 1#64 (blk + 448#64) (blk + 624#64)
      0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
    UnivV2DriverWpLoop.lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
    array64 (blk + 624#64) [csH0] ⋆ region (blk + 632#64) (blkCap0 - 632) ⋆
    univPinArrayMem pins0 pes0 ⋆
    region (pins0 + BitVec.ofNat 64 (np0.toNat * 32)) (pinCap0 - np0.toNat * 32) ⋆ Eq mOut0
  obtain ⟨mHk0, mHkTail, huHk, hdHk, hmHk0, hmHkTail⟩ := sep_iff.mp
    (by dsimp only [HkTail]; fperm hmH0 :
      (lkAccelHooksMem (blk + 400#64) pCb0 (blk + 608#64) 0#32 1#32 hits misses rej ⋆ HkTail) mH0)
  have hExtBuild : ∀ (hi mi rj : BitVec 64) (mHk' : Mem 64),
      lkAccelHooksMem (blk + 400#64) pCb0 (blk + 608#64) 0#32 1#32 hi mi rj mHk' →
      mHk'.inter mHkTail = ∅ →
      (mHk'.union mHkTail).inter (mRest0.union mSlack0) = ∅ →
      extInv H_real hBag0 A_ext ((mHk'.union mHkTail).union (mRest0.union mSlack0)) := by
    intro hi mi rj mHk' hmHk' hd1' hd2'
    have hDom := br_accel_hk_dom hmHk' hmHk0
    have hH0Dom : ∀ q, q ∈ mHk'.union mHkTail ↔ q ∈ mH0 := fun q => by
      rw [← huHk]; simp only [ExtHashMap.union_eq, ExtHashMap.mem_union_iff, hDom q]
    have hExtDom : ∀ q, q ∈ (mHk'.union mHkTail).union (mRest0.union mSlack0) ↔ q ∈ mExt :=
      fun q => by
        rw [hmExtEq]; simp only [ExtHashMap.union_eq, ExtHashMap.mem_union_iff, ← hH0Dom q]
    have hmH0' : (lkAccelHooksMem (blk + 400#64) pCb0 (blk + 608#64) 0#32 1#32 hi mi rj ⋆ HkTail)
        (mHk'.union mHkTail) := sep_iff.mpr ⟨mHk', mHkTail, rfl, hd1', hmHk', hmHkTail⟩
    have hMvC' : v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv lps v envRaw blk rt
        ed H_real A_ext (mHk'.union mHkTail) :=
      br_accel_mvC_transfer
        (lkTwoZoneExt_to_liveHeapInv (by dsimp only [cfg, v2Tc4MkCfg] at hm; fperm hm) hcsSz)
        hmExtEq hdHR (by fperm hm) hMvTc.1 (by fperm hmH0)
        (by dsimp only [HkTail] at hmH0'; fperm hmH0') hMvC
    refine ⟨rfl, fun q c hq mx hmx => by cases hmx; exact (hExtDom q).mpr (hFrAext q c hq mExt rfl),
      hLeHb, mHk'.union mHkTail, mRest0, pCb0, pExec0, nbTbl0, pins0, np0, rsl0, ev0, csH0, blkCap0,
      pinCap0, pes0, mvM0, ext_out0, mOut0, mTbl0, hdRS, hd2', rfl,
      (fun q c hq mx hmx => by
        obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp
          (by fperm hmx : (Eq (mHk'.union mHkTail) ⋆
            (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
             cell (t := i32) (opsRaw + 48#64) err0 ⋆
             cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
             cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
             cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0)) mx)
        cases hA
        have hInOld : q ∈ mH0.union mB := hAextFr q c hq (mH0.union mB)
          (by have h0 := sep_iff.mpr ⟨mH0, mB, rfl,
                by apply ExtHashMap.ext_getElem?; intro k
                   simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter,
                     ExtHashMap.getElem?_empty]
                   by_cases hk : k ∈ mB
                   · rw [ite_eq_left hk]; refine ExtHashMap.getElem?_eq_none fun h1 =>
                       br_disj_mem_not_in hd ((hH0Dom k).mpr h1) hk
                   · rw [ite_eq_right hk], rfl, hB⟩
              fperm h0)
        rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
        rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hInOld
        exact hInOld.imp (hH0Dom q).mpr id),
      hKiss, hCbA, hExA, hTblA, hTblM, hRoT,
      ⟨hBlkNe, h216, h248, h296, h448, h504, h608, h624, h632, hBlkFit, hBlkExt,
       hPinsNe, hNp1, hNpLe, hPesL, hPinSz, hPinFit, hPinExt, hTblNe, hOutExt, hClMv, hDenMv, hCsD,
       mvEnv, mvTc, hi, mi, rj, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
       nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hBagEq, hMvTc,
       by dsimp only [HkTail] at hmH0'; fperm hmH0'⟩,
      hMvC', hmRest0⟩
  have hEqExt : Eq mExt = (Eq mHk0 ⋆ (Eq mHkTail ⋆ Eq (mRest0.union mSlack0))) :=
    br_accel_eqExt_split (huHk ▸ hmExtEq) hdHk (huHk ▸ hdHR)
  have hmSplit0 : (lkAccelHooksMem (blk + 400#64) pCb0 (blk + 608#64) 0#32 1#32 hits misses rej ⋆
      (Eq mHkTail ⋆ (Eq (mRest0.union mSlack0) ⋆
       (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty A_tot ⋆
        msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mF)))) m := by
    have h1 := hm; rw [hEqExt] at h1
    have h2 := sep_mono (P := Eq mHk0) (fun _ hx => hx ▸ hmHk0) (by fperm h1 : (Eq mHk0 ⋆ _) m)
    dsimp only [A_tot, A_base]; fperm h2
  obtain ⟨mHk0', mNoHk, huNoHk, hdNoHk, hmHk0', hmNoHk⟩ := sep_iff.mp hmSplit0
  have hRepackNoHk : ∀ (hi mi rj : BitVec 64) (m' : Mem 64),
      (lkAccelHooksMem (blk + 400#64) pCb0 (blk + 608#64) 0#32 1#32 hi mi rj ⋆ Eq mNoHk) m' →
      v2TcSemInv ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 fvSt dyn H R A F Δ k m' := by
    intro hi mi rj m' hm'
    obtain ⟨mHk', mNo', hu', hd', hmHk', hEqNo'⟩ := sep_iff.mp hm'
    cases hEqNo'
    have hDisjRo' := br_accel_disj_ro_upd hDisjRo huNoHk hu' (br_accel_hk_dom hmHk' hmHk0')
    obtain ⟨mT', mU', huT', hdT', hTeq, hmU'⟩ := sep_iff.mp hmNoHk
    cases hTeq
    obtain ⟨mRS', mRestCore, huU', hdU', hRSeq, hmRestCore⟩ := sep_iff.mp hmU'
    cases hRSeq
    obtain ⟨hd1', hd2', hDisjEM, hUeq⟩ := br_accel_mExt_repack hu' hd' huT' hdT' huU' hdU'
    let mExt' := (mHk'.union mHkTail).union (mRest0.union mSlack0)
    have hExt' := hExtBuild hi mi rj mHk' hmHk' hd1' hd2'
    have hmBack' : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty A_tot ⋆
        (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt' ⋆ Eq mF)) m' := by
      have hSep : (Eq mExt' ⋆ (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty A_tot ⋆
          msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mF)) m' :=
        sep_iff.mpr ⟨mExt', mRestCore, hUeq, hDisjEM, rfl, hmRestCore⟩
      fperm hSep
    exact ⟨H_sub, mF, mExt', mEnv, H_real, cs, R_pin, hBag0, A_ext, ngPfx, ngIdx, pfxNm,
      lctxNodes, hH, hDisjRo', hmF, hAF, hFrA, hExt', hEnvPin, hRawFr, hSub, hDisjRE, hDisjRC,
      hDisjEC, hDisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0,
      hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx, hmBack', hsem1, hsem2, hsem3, hsem4, hsem5,
      hsem6, hsem7, hsem8⟩
  refine ⟨blk + 400#64, _,
    by unfold msTcFixedMem lkTypeCheckerMem at hm; dsimp only [cfg, v2Tc4MkCfg] at hm; fperm hm, ?_⟩
  rw [ite_eq_right hHkNe]
  refine ⟨pCb0, blk + 608#64, 0#32, 1#32, hits, misses, rej, Eq mNoHk,
    sep_iff.mpr ⟨mHk0', mNoHk, huNoHk, hdNoHk, hmHk0', rfl⟩, ?_⟩
  have hCbNe : pCb0 ≠ 0#64 :=
    (hCb pCb0 (0#64, 0#64, 0#64, 0#64, ()) m (fun _ _ => True) (fun _ _ _ _ => False) hCbA).1
  rw [ite_eq_right (by rintro (h | h | h); exact hCbNe h; cases h; exact h rfl)]
  have hinv : LkLiveHeapInv rt H_real m :=
    lkTwoZoneExt_to_liveHeapInv (by dsimp only [cfg, v2Tc4MkCfg] at hm; fperm hm) hcsSz
  have heR : LiveExprIn H_real e eE :=
    liveExprIn_mono (lkHeapStrictSub_le hSub) (liveExprIn_mask_iff.mp (hH ▸ he))
  have heNe : e ≠ 0#64 := UnivTcTotalTermBase.liveExprIn_ne_zero heR
  obtain ⟨eHdr, Re, hmED⟩ := lkLiveHeapInv_extract_expr_data hinv heR
  have hnsE : isTaggedScalar e = false := br_accel_expr_ns heR
  rw [ite_eq_right (by rintro (h | h); exact heNe h; rw [hnsE] at h; cases h)]
  refine ⟨eHdr, _, by fperm hmED, ?_⟩
  by_cases htag5 : eHdr.tag ≠ 5#8
  · rw [ite_eq_left htag5]
    exact fun m' hm' => hQ m' fun _ => ⟨dyn, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      hRepackNoHk hits misses (rej + 1#64) m' hm'⟩
  rw [ite_eq_right htag5]; refine ⟨eE.data, ⟨Re, hmED⟩, ?_⟩
  by_cases hgnd : lkDataIsGround eE.data = false
  · rw [ite_eq_left hgnd]
    exact fun m' hm' => hQ m' fun _ => ⟨dyn, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      hRepackNoHk hits misses (rej + 1#64) m' hm'⟩
  rw [ite_eq_right hgnd]
  refine ⟨stRaw, rt, _,
    by unfold msTcFixedMem lkTypeCheckerMem at hm; dsimp only [cfg, v2Tc4MkCfg] at hm; fperm hm, ?_⟩
  refine UnivTcCicEnvWpZoneEx.lkTwoZoneExt_malloc_buf hm fun raw m1 hres => ?_
  rcases hres with ⟨rfl, hm1⟩ |
      ⟨capRaw, hraw0, _, h96le, _, _, _, hfitRaw, hrawExtNone, _, hm1⟩
  · rw [ite_eq_left rfl]
    refine br_accel_oom_setErr (fun m' dyn' h1 _ _ h4 _ _ h7 _ herr'
        hd1' hd2' hd3' hloc hm' hD' =>
        ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, hBag0, A_ext, ngPfx, ngIdx, pfxNm,
         lctxNodes, hH, hD', hmF, hAF, hFrA, hExt0, hEnvPin, hRawFr, hloc.symm ▸ hSub,
         hDisjRE, hDisjRC, hDisjEC, hDisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hloc.symm ▸ hrc,
         hloc.symm ▸ hLive, hcsWf, h7 ▸ hfl, herr', hd1', hd2', hd3', hlen, h1 ▸ hch, h4 ▸ hlp,
         hng, hngIdx, hm', hsem1, hsem2, hsem3, hsem4, h1 ▸ hsem5, hsem6, h4 ▸ hsem7, hsem8⟩)
      herr0 hd1 hd2 hd3 hm1 hQ
  · rw [ite_eq_right hraw0]
    have h96 : (96#64 : BitVec 64).toNat = 96 := rfl; rw [h96] at h96le
    have hspRaw := TypeChecker.EngineWpState.region_split_r (p := raw) (n1 := 96)
      (n2 := capRaw - 96) (n := capRaw) (by omega) (by omega)
      (by fperm hm1 : (region raw capRaw ⋆
        (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (A_tot.insert raw capRaw) ⋆
         msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m1)
    obtain ⟨⟨henvNe', _, _, _, _, ver, _, _, _, _, _, _, _, _, _, _, hmE⟩, hUpVer, _⟩ :=
      UnivTcCicUnifiedWpBase.lkEnvLiveMemVerCov_to_ver hEnvPin.1
    have hveq : ver = cfg.envVer :=
      Env.ProofsUpstreamBase.upCell64_det ⟨_, by fperm hmE⟩ hUpVer
    subst hveq
    obtain ⟨mVer, mEnvRest, huVer, hdVer, hmVer, _⟩ := sep_iff.mp
      (by fperm hmE : (cell64 (cfg.envP + 40#64) cfg.envVer ⋆ _) mEnv)
    have hComb := sep_mono (P := Eq mEnv)
      (fun _ hx => hx ▸ sep_iff.mpr ⟨mVer, mEnvRest, huVer, hdVer, hmVer, rfl⟩)
      (by fperm hspRaw : (Eq mEnv ⋆ _) m1)
    let R1 : Mem 64 → Prop :=
      TypeChecker.LocalCtxProofs.lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
      cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆ cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆
      cell64 (cfg.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.tc + 48#64) dyn.recD ⋆
      cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆
      lkKernelDiagMem (cfg.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
      cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
      cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
      lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.st ⋆
      cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆ Eq mEnvRest ⋆
      region (raw + 96#64) (capRaw - 96) ⋆
      LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (A_tot.insert raw capRaw) ⋆ Eq mExt ⋆ Eq mF
    refine ⟨cfg.envP, dyn.fl, R1, ?_⟩; rw [ite_eq_right henvNe']
    refine ⟨cfg.envVer, by
      dsimp only [R1]; unfold msTcFixedMem lkTypeCheckerMem at hComb; fperm hComb,
      fun m2 hm2 => ?_⟩
    have hm2Acc : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (A_tot.insert raw capRaw) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 dyn.fl
          0#32 0#32 1#32 1#32 cfg.envP cfg.envVer ⋆
        Eq mEnv ⋆ Eq mExt ⋆ region (raw + 96#64) (capRaw - 96) ⋆
        msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mF) m2 := by
      have h0 := sep_mono (P := cell64 (cfg.envP + 40#64) cfg.envVer ⋆ Eq mEnvRest)
        (P' := Eq mEnv) (fun mx hx => by
          obtain ⟨mv', mr', huv', _, hmv', hmr'⟩ := sep_iff.mp hx
          subst hmr'; exact (by rw [← huv', hmv'.symm.trans hmVer, huVer] : mx = mEnv).symm)
        (by dsimp only [R1] at hm2; fperm hm2)
      unfold msTcFixedMem lkTypeCheckerMem; fperm h0
    -- Helper to finish `lk_tc_accel_dispatch` after `lkCpp0TryReduceAccelGatedSpec` returns `0#64`
    -- with `mExt'` updated ONLY in `lkAccelHooksMem (hits/misses/rej)`!
    let F2Tail : Mem 64 → Prop :=
      Eq mHkTail ⋆ (Eq (mRest0.union mSlack0) ⋆
      (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (A_tot.insert raw capRaw) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 dyn.fl
         0#32 0#32 1#32 1#32 cfg.envP cfg.envVer ⋆
       Eq mEnv ⋆ region (raw + 96#64) (capRaw - 96) ⋆
       msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mF))
    have hm2Hk : (lkAccelHooksMem (blk + 400#64) pCb0 (blk + 608#64) 0#32 1#32 hits misses rej ⋆
        F2Tail) m2 := by
      have h1 := hm2Acc; rw [hEqExt] at h1
      have h2 := sep_mono (P := Eq mHk0) (fun _ hx => hx ▸ hmHk0) (by fperm h1 : (Eq mHk0 ⋆ _) m2)
      dsimp only [F2Tail]; fperm h2
    have hFinish0 : ∀ (hi mi rj : BitVec 64) (m3 : Mem 64),
        (lkAccelHooksMem (blk + 400#64) pCb0 (blk + 608#64) 0#32 1#32 hi mi rj ⋆ F2Tail) m3 →
        ∃ (flOld flNew : BitVec 64) (werr : BitVec 32) (e' wcE wcC wcL dcE dcC dcL cenv' cver' :
            BitVec 64) (uc' pi' cpi' : BitVec 32) (R3 : Mem 64 → Prop),
          (cell64 (tc + 64#64) flOld ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem raw e' wcE wcC wcL dcE dcC dcL flNew werr
             uc' pi' cpi' cenv' cver' ⋆ R3) m3 ∧
          ∀ m4, (cell64 (tc + 64#64) flNew ⋆ region raw 96 ⋆ R3) m4 →
            c0MheapFreeSpec (rt, raw, ()) m4 (fun () m5 =>
              if werr ≠ 0#32 then
                if (0#64 : BitVec 64) ≠ 0#64 then
                  lkDecCoreSpec (rt, 0#64, ()) m5 (fun _ m6 => lkTcSetErrSpec
                    (tc, TypeChecker.LiveAccelWp.lkWhnfErrToTcErr werr, 0#64, 0#64, 0#64, ()) m6
                    (fun () m7 => Q (0#64, ()) m7) (fun _ _ _ _ => False)) (fun _ _ _ _ => False)
                else lkTcSetErrSpec (tc, TypeChecker.LiveAccelWp.lkWhnfErrToTcErr werr,
                    0#64, 0#64, 0#64, ()) m5 (fun () m6 => Q (0#64, ()) m6) (fun _ _ _ _ => False)
              else Q (0#64, ()) m5) (fun _ _ _ _ => False) := by
      intro hi mi rj m3 hm3
      obtain ⟨mHk', mRest3, hu3, hd3', hmHk', hmRest3⟩ := sep_iff.mp hm3
      obtain ⟨mT3, mU3, huT3, hdT3, hTeq3, hmU3⟩ := sep_iff.mp hmRest3; cases hTeq3
      obtain ⟨mRS3, mCore3, huU3, hdU3, hRSeq3, hmCore3⟩ := sep_iff.mp hmU3; cases hRSeq3
      obtain ⟨hd1', hd2', hDisjEM, hUeq⟩ := br_accel_mExt_repack hu3 hd3' huT3 hdT3 huU3 hdU3
      let mExt' := (mHk'.union mHkTail).union (mRest0.union mSlack0)
      have hExt' := hExtBuild hi mi rj mHk' hmHk' hd1' hd2'
      have hm3Pack : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (A_tot.insert raw capRaw) ⋆
          TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 dyn.fl
            0#32 0#32 1#32 1#32 cfg.envP cfg.envVer ⋆
          Eq mEnv ⋆ Eq mExt' ⋆ region (raw + 96#64) (capRaw - 96) ⋆
          msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mF) m3 := by
        have hSep : (Eq mExt' ⋆ _) m3 := sep_iff.mpr ⟨mExt', mCore3, hUeq, hDisjEM, rfl, hmCore3⟩
        fperm hSep
      let R3 : Mem 64 → Prop :=
        LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (A_tot.insert raw capRaw) ⋆ Eq mExt' ⋆
        region (raw + 96#64) (capRaw - 96) ⋆ cell64 cfg.tc cfg.st ⋆
        TypeChecker.LocalCtxProofs.lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
        cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆ cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆
        cell64 (cfg.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.tc + 48#64) dyn.recD ⋆
        cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆
        lkKernelDiagMem (cfg.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
        cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
        cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
        lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.st ⋆
        cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆ Eq mEnv ⋆ Eq mF
      refine ⟨dyn.fl, dyn.fl, 0#32, cfg.envP, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, cfg.envP,
        cfg.envVer, 0#32, 1#32, 1#32, R3,
        by dsimp only [R3]; unfold msTcFixedMem lkTypeCheckerMem at hm3Pack; fperm hm3Pack,
        fun m4 hm4 => ?_⟩
      have hEraseEq : (A_tot.insert raw capRaw).erase raw = A_tot := by
        funext q; by_cases hq : q = raw
        · subst hq; simp only [AllocMap.erase, ↓reduceIte]; exact hrawExtNone.symm
        · simp [AllocMap.erase, AllocMap.insert, hq]
      have hm4Mrg : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (A_tot.insert raw capRaw) ⋆
          region raw capRaw ⋆
          (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt' ⋆ Eq mF)) m4 := by
        have hsp4 : ((region raw 96 ⋆ region (raw + 96#64) (capRaw - 96)) ⋆
            (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (A_tot.insert raw capRaw) ⋆
             (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt' ⋆ Eq mF)))
            m4 := by
          dsimp only [R3] at hm4; unfold msTcFixedMem lkTypeCheckerMem; fperm hm4
        rw [region_merge_eq (a := raw) (n1 := 96) (n2 := capRaw - 96) (n := capRaw)
          (by omega) (by omega)] at hsp4
        fperm hsp4
      have hExtFrAfter := UnivMpzBoundLeBase.msReachEx_extFramed (cfg := cfg) (H_real := H_real)
        (dyn := dyn) (ngPfx := ngPfx) (ngIdx := ngIdx) hRawFr (v2TcSemExtInv_framed hExt')
        hcsWf hFrA
      refine UnivTcCicEnvWpZoneEx.lkTwoZoneExt_free_buf hraw0 (by omega)
        (AllocMap.insert_self _ _ _) (hEraseEq.symm ▸ hExtFrAfter) hm4Mrg fun m5 hm5 => ?_
      rw [hEraseEq] at hm5
      rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
      exact hQ m5 fun hDisj5 =>
        ⟨dyn, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         H_sub, mF, mExt', mEnv, H_real, cs, R_pin, hBag0, A_ext, ngPfx, ngIdx, pfxNm,
         lctxNodes, hH, hDisj5, hmF, hAF, hFrA, hExt', hEnvPin, hRawFr, hSub, hDisjRE, hDisjRC,
         hDisjEC, hDisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0,
         hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx, hm5, hsem1, hsem2, hsem3, hsem4, hsem5,
         hsem6, hsem7, hsem8⟩
    -- Now step `lkCpp0TryReduceAccelGatedSpec Ψ`:
    dsimp only [lkCps, lkCpp0TryReduceAccelGatedSpec, lkCpp0TryReduceAccelGatedSpecGen,
      lkCpp0TryReduceAccelSpecGen]
    rw [ite_eq_right (by decide : ¬ ((1#32 &&& 1#32) = 0#32 ∨ (1#32 &&& 6#32) ≠ 0#32)),
      ite_eq_right hHkNe]
    refine ⟨pCb0, blk + 608#64, 0#32, 1#32, hits, misses, rej, F2Tail, hm2Hk, ?_⟩
    rw [ite_eq_right (by rintro (h | h | h); exact hCbNe h; cases h; exact h rfl)]
    rw [ite_eq_right (by rintro (h | h); exact heNe h; rw [hnsE] at h; cases h)]
    have hinv2 : LkLiveHeapInv rt H_real m2 :=
      lkTwoZoneExt_to_liveHeapInv (by dsimp only [cfg, v2Tc4MkCfg] at hm2Acc; fperm hm2Acc) hcsSz
    obtain ⟨eHdr2, Re2, hmED2⟩ := lkLiveHeapInv_extract_expr_data hinv2 heR
    refine ⟨eHdr2, _, by fperm hmED2, ?_⟩
    by_cases htag5' : eHdr2.tag ≠ 5#8
    · rw [ite_eq_left htag5']; exact hFinish0 hits misses (rej + 1#64)
    rw [ite_eq_right htag5']; refine ⟨eE.data, ⟨Re2, hmED2⟩, ?_⟩
    by_cases hgrE' : lkDataIsGround eE.data = false
    · rw [ite_eq_left hgrE']; exact hFinish0 hits misses (rej + 1#64)
    rw [ite_eq_right hgrE']
    obtain ⟨fp, ap, f, a, hcApp, ha⟩ :=
      br_accel_app_of_tag5 hinv2 heR (by fperm hmED2) (Classical.not_not.mp htag5')
    obtain ⟨Ra, hmAp⟩ := liveCtor_field_cell64 hinv2 hcApp (i := 1) (by simp)
    refine ⟨ap, Ra, hmAp, ?_⟩
    have haNe : ap ≠ 0#64 := UnivTcTotalTermBase.liveExprIn_ne_zero ha
    have haNs : isTaggedScalar ap = false := br_accel_expr_ns ha
    rw [ite_eq_right (by rintro (h | h); exact haNe h; rw [haNs] at h; cases h)]
    obtain ⟨aHdr, RaD, hmAD⟩ := lkLiveHeapInv_extract_expr_data hinv2 ha
    refine ⟨aHdr, a.data, ⟨RaD, hmAD⟩, ?_⟩
    by_cases hgrA : lkDataIsGround a.data = false
    · rw [ite_eq_left hgrA]; exact hFinish0 hits misses (rej + 1#64)
    rw [ite_eq_right hgrA]; intro m2b hm2b
    -- Now invoke REAL compiled `lk_sf_v2_accel_cb` via `hCb` + `v2Tc4_accelCb_live_miss_ok`!
    apply (hCb pCb0 _ m2b _ _ hCbA).2
    intro hDisj2b
    obtain ⟨mHk1, mRest2b, hu2b, hd2b, hmHk1, hmRest2b⟩ := sep_iff.mp hm2b
    obtain ⟨mT2b, mU2b, huT2b, hdT2b, hTeq2b, hmU2b⟩ := sep_iff.mp hmRest2b; cases hTeq2b
    obtain ⟨mRS2b, mCore2b, huU2b, hdU2b, hRSeq2b, hmCore2b⟩ := sep_iff.mp hmU2b; cases hRSeq2b
    have hAlgR : LkAlgHeapInvLe 0 H_real
        (fun p => (msLocRc dyn cs R_pin ngPfx p + hBag0 p) + rcFull cfg.R_env R p) :=
      ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
    have hm2bSep : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (A_tot.insert raw capRaw) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 dyn.fl
          0#32 0#32 1#32 1#32 cfg.envP cfg.envVer ⋆ (Eq mEnv ⋆ Eq mHkTail ⋆ Eq mHk1 ⋆
         Eq (mRest0.union mSlack0) ⋆ region (raw + 96#64) (capRaw - 96) ⋆
         msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mF)) m2b := by
      have h1 : (Eq mHk1 ⋆ (Eq mHkTail ⋆ (Eq (mRest0.union mSlack0) ⋆
          (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (A_tot.insert raw capRaw) ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 dyn.fl
             0#32 0#32 1#32 1#32 cfg.envP cfg.envVer ⋆ Eq mEnv ⋆
           region (raw + 96#64) (capRaw - 96) ⋆ msTcFixedMem cfg dyn ngPfx ngIdx ⋆
           cs.mem cfg.st ⋆ Eq mF)))) m2b :=
        sep_iff.mpr ⟨mHk1, mRest2b, hu2b, hd2b, rfl, sep_iff.mpr ⟨mHkTail, mU2b, huT2b, hdT2b, rfl,
          sep_iff.mpr ⟨mRest0.union mSlack0, mCore2b, huU2b, hdU2b, rfl, hmCore2b⟩⟩⟩
      fperm h1
    have hmCells := sep_mono (P := Eq mHkTail) (fun _ hx => hx ▸ hmHkTail)
      (by fperm hm2bSep : (Eq mHkTail ⋆ _) m2b)
    have hmUp0 : ∃ R0, (cell64 raw cfg.envP ⋆ cell64 (cfg.envP + 48#64) 0#64 ⋆ R0) m2b := by
      obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmE0⟩, _, _⟩ := hEnvPin.1
      unfold lkEnvStructMem at hmE0
      have h1 := sep_mono (P := Eq mEnv) (fun _ hx => hx ▸ hmE0)
        (by fperm hm2bSep : (Eq mEnv ⋆ _) m2b)
      unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at h1; exact ⟨_, by framecalc using h1⟩
    refine br_accel_cb_miss_step api ro hΨM hCkM hDqM h2step hPresPlain hMonoPlain hPresΨ
      hrtNe hraw0 heNe henvNe' hBlkNe h216 h296 h448 h504 h608 h624 hPinsNe hTblNe hNp1 hDisj2b
      hAlgR heR hNoLit hEvLive (by dsimp only [cfg, v2Tc4MkCfg] at hm2bSep; exact hm2bSep)
      (sep_mono_r (fun _ _ => trivial) (by dsimp only [HkTail] at hmCells; fperm hmCells))
      hmUp0 ?_
    refine ⟨pCb0, blk + 608#64, 1#32, 1#32, hits, misses, rej, F2Tail, hm2b, ?_⟩
    rw [ite_eq_left rfl, ite_eq_right hraw0]
    refine ⟨0#32, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm2bSep; fperm hm2bSep, ?_⟩
    rw [ite_eq_left rfl]; exact hFinish0 hits (misses + 1#64) rej

end

#assert_std3 v2TcSemCachesValid_of_decode
#assert_std3 v2TcSemCachesValid_to_decode
#assert_std3 v2TcSemCachesValid_transfer
#assert_std3 v2TcSemExtInv
#assert_std3 v2TcSemExtInv_framed
#assert_std3 v2TcSemExtInv_mono
#assert_std3 v2Tc4MkCfg
#assert_std3 v2TcSemInv_enter
#assert_std3 v2TcSemInv_exit
#assert_std3 v2Tc4_accelDispatch_live_miss_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4DischargeBridge
