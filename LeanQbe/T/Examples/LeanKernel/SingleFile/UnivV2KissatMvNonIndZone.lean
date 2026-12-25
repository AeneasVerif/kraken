/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatSoundCbLive
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopInvAlignKissatAd4
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundPlainZone
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundPlainAddDecl
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpTable
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneWalk
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapTcTotalBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Concrete Live-Hook (`hooks = blk + 400#64 ≠ 0#64`) Mode-V Kissat Zone,
`SfV2KissatLiveTcStateAt`, & `sfEnvAddDecl0Spec` (`ax`/`defn`/`thm`)
(`SingleFile/UnivV2KissatMvNonIndZone`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Constructively lifts the concrete aligned two-zone Mode-V Kissat state (`v2AdMvKissatRunMem`
with **REAL LIVE `hooks = blk + 400#64 ≠ 0#64`**, NO `hooks = 0#64` shortcut!) into:
1. **`sfV2KissatMv_align_to_opsDenEnvFramedZone`**: `opsRaw.toNat % 8 = 0` AND
   `sfOpsDenEnvFramedZone rt addrs opsRaw H2 Roots (SfDeclStepExtFrame ... (blk + 400#64) ...)
   [(40#64, ctxRaw), (216#64, stRaw)] m3 envPtr lkenv`.
2. **`sfV2KissatMv_align_to_liveTcStateAt`**: constructs MR 194's `SfV2KissatLiveTcStateAt`
   with **REAL LIVE `cfg.base.hooks = blk + 400#64 ≠ 0#64`** directly from the aligned Mode-V
   Kissat state (`mvTc.mem`, `td.mem`, `SfNativeBinTableExactMem`, `lkEnvCovPinsCacheSound`,
   `lkTypeCheckerMem`).
3. **`sfV2KissatMv_zoneEnvCore_to_storeConst0Spec`**: discharges `sfEnvStoreConst0Spec`
   (`sfEnvAddConst0Spec` + `sfEnvUpdateCleanSingleGenSpec`, both rehash and non-rehash) directly
   from `sfOpsDenEnvFramedZone` (ARBITRARY `hooks`!).
4. **`sfV2KissatMv_align_to_envAddDecl0Spec_axDefnThm`**: discharges `sfEnvAddDecl0Spec` for
   `axDecl`, `defnDecl`, and `thmDecl` directly from `v2AdMvKissatRunMem` +
   `v2AdMvKissat_4adapters_Γ1b_uncond` (REAL LIVE `hooks = blk + 400#64 ≠ 0#64`, ZERO `hJitExec`,
   ZERO `hCbMiss`, ZERO `hNb5Safe`, ZERO `hΓ1b`!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatMvNonIndZone

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Core.ProofsNameLevelCtors (lkStringMemAt)
open Env.Decl Env.Spec Env.Quot Env.ProofsEnv Env.ProofsEnvMut Env.ProofsUpstreamBase
open Env.AddDecl Env.AddDeclProofs Env.DeclCicBridge Env.InductiveCicBridge
open Env.QuotProofs (SpecMono lkCps lkCps_mono lkExpVoidCps lkExpValCps)
open Env.Std3CleanCacheWp (lkEnvConstProofFastpathSpec)
open TypeChecker.Spec TypeChecker.EngineProofs
open TypeChecker.LocalCtxProofs (lkNameGenMem)
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open TypeChecker.EngineWpState
  hiding lkCps lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open Accel.Hook.Spec
open Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpCanon FullWpL1Env FullWpL1Check FullWpL2Api
open NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase (DecodeSt lkDecodeModel LkDecodeZoneData RawMap)
open UnivArenaDriverWpBase (sfScratchOwn sfScratchPad sfTcStateInitMem)
open UnivArenaDriverWpModeV (lkSfVerifyEnvPinnedRealSpec)
open UnivArenaTotalSafetyWpBase
open UnivArenaTotalSafetyWpLoop (SfModeVRootsIn)
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeAddDeclBase
open UnivAddDeclLeafTotalSafeBase (lkHeapObj_hdr_sep)
open UnivAddDeclOwned (LkEnvProbeWf)
open UnivAddDeclCoreWp (lkDeclLevelParams)
open UnivAddDeclCoreWpBase (sep_tighten_r multiHeapInv_det_split)
open UnivAddDeclCoreWpTable (lkEnvRehashFold_props lkEnvFindInsertSlot_set_props)
open UnivAddDeclIndWpBase (SfScratchOwned lkSfCtxMem_to_region lkAddDeclTcOpsMem_to_region)
open UnivAddDeclIndWp (SfDeclStepExtFrame)
open UnivArenaSnapWpBase UnivArenaSnapWpExprBase UnivArenaSnapWpCleanCore
open UnivArenaSnapWpZone UnivArenaSnapWpZoneOps
open UnivArenaSnapWpZoneWalk (sfOpsDenZone_dec_preserves_env)
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_to_liveHeapInv)
open UnivTcCicEnvWpCtors
  (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec lkExprMkConstExtSpec)
open UnivTcCicUnifiedWpBase
  (SfUnifiedTcCfg rcUnit lkEnvLiveMemVerCov sfTcCachesMapRc)
open UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LiveFootprint BorrowStepH)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcBudgetStepSoundLift (sfTcCompiledExtEnv)
open UnivMpzBoundLeBase (LkHeapMpzBoundWfOnReach)
open UnivMpzBoundLeReach (lkHeapMaskTwoZone liveExprIn_mask_iff liveLpsIn_mask_iff
  liveNameIn_mask_iff heapReach_mask_iff)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivSafeSnapTcTotalBase (lkDecodeTcToSfCaches sfSafeTcInv_to_sfTcCaches)
open UnivSingleFileDeclLoop (SfDeclLoopInvCastB)
open UnivV2PinRoDecode (LkConstInfoNoMData)
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugRo3 UnivV2AccelTcPlugStd3
open UnivV2AccelTcSafeBase (lkSfV2AccelCtxMem)
open UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken v2HeapInv_add_scalar v2HeapInv_dec)
open UnivV2SimpleIndSafeSpecs (v2EnvExtSplit v2TcCacheBufs v2TcClearCachesSpec)
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv LkDeclStd3GateOk)
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignTcInv)
open UnivV2LoopInvAlignKissatAd4 (v2AdMvKissatRunMem v2AdMvKissat_4adapters_Γ1b_uncond)
open UnivV2KissatSoundCbRecog UnivV2KissatSoundCbExec UnivV2KissatSoundCb UnivV2KissatSoundCbLive
open UnivV2QuotAndNonIndSoundPlainZone (sfV2Plain_twoZoneExt_to_zoneCore)
open UnivV2QuotAndNonIndSoundPlainAddDecl
open scoped LeanQbe.T.FC

attribute [local irreducible] sfL1WpEnv sfV2AdTcEnv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2KissatMvNonIndZone leaked arch imports: {arch.toList}"

/-! ## 0. Private Memory, Mask-Lift, & Two-Zone Helpers -/

private theorem kmz_heapObj_mem_base {p : BitVec 64} {o : LkHeapObj} {m : Mem 64}
    (hm : o.atPtr p m) : p ∈ m := by
  obtain ⟨_, hFh⟩ := lkHeapObj_hdr_sep (F := emp) (by rwa [sep_emp])
  exact sep_mem_of_left hFh fun _ h => cell64_mem_base h

private theorem kmz_heapObj_mem_mpzBuf {p mpD : BitVec 64} {lcap : Nat} {o : LkHeapObj}
    {m : Mem 64} (hm : o.atPtr p m) (hmb : o.pay.mpzBuf? = some (mpD, lcap))
    (hwf : o.pay.Wf o.hdr o.cap) (hlpos : 0 < lcap) : mpD ∈ m := by
  cases hp : o.pay with
  | mpz ma ms md ls lc =>
    rw [hp] at hmb hwf; dsimp only [LkObjPayload.mpzBuf?] at hmb
    by_cases hmd : md = 0#64
    · rw [ite_eq_left hmd] at hmb; cases hmb
    · rw [ite_eq_right hmd] at hmb; injection hmb with hEq; injection hEq with h1 h2
      subst h1 h2
      dsimp only [LkHeapObj.atPtr] at hm; rw [hp] at hm
      dsimp only [LkObjPayload.atPtr] at hm; rw [ite_eq_right hmd] at hm
      dsimp only [LkObjPayload.Wf] at hwf
      have hfit := hwf.2.2.2.2 hmd
      have hArr : (array64 md ls ⋆ region (md + BitVec.ofNat 64 (ls.length * 8))
          (lc - ls.length * 8) ⋆
          (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ cell (t := i32) (p + 8#64) ma ⋆
           cell (t := i32) (p + 12#64) ms ⋆ cell64 (p + 16#64) md ⋆
           region (p + 24#64) (o.cap - 24))) m := by fperm hm
      have h1 := sep_mono (P := array64 md ls) (P' := region md (ls.length * 8))
        (fun _ ha => by
          have := array64_to_region (by omega : 8 * ls.length ≤ 2 ^ 64) ha
          rwa [Nat.mul_comm] at this) (by fperm hArr)
      have h2 := FullWpBadHdr.sf_region_merge (a := md) (n₁ := ls.length * 8)
        (n₂ := lc - ls.length * 8)
        (by omega) (by fperm h1)
      rw [show ls.length * 8 + (lc - ls.length * 8) = lc by omega] at h2
      exact sep_mem_of_left (by fperm h2 : (region md lc ⋆ _) m) fun _ hr =>
        region_mem_base hlpos hr
  | ctor _ _ | array _ | sarray _ _ | string _ _ _ _ | closure _ _ _ | thunk _ _ | task _ _
  | ref _ | external _ _ | promise _ => rw [hp] at hmb; cases hmb

private theorem kmz_tcCacheBufs_framed {H : LkHeapMap} {ext : AllocMap}
    {stRaw rt pool envRaw : BitVec 64} {td : LkDecodeTcStateData}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td) :
    LkExtFramed (v2TcCacheBufs td) (td.mem (H, ext) stRaw rt pool envRaw) := by
  intro q c hq mT hmT
  obtain ⟨hCsWf, hBufEq, _, hmCs⟩ := sfSafeTcInv_to_sfTcCaches hTc hmT
  have hq' : (lkDecodeTcToSfCaches td).bufLive q = some c := by rw [hBufEq]; exact hq
  exact sep_mem_of_left (by fperm hmCs : ((lkDecodeTcToSfCaches td).mem stRaw ⋆ _) mT)
    fun _ hC => UnivTcTotalTermBase.sfMemSafeCachesWf_extFramed (st := stRaw) hCsWf q c hq' _ hC

private theorem kmz_exprMapData_split {d : LkDecodeExprMapData} {st : DecodeSt} {mp : BitVec 64}
    {m : Mem 64} (hm : d.mem st mp m) :
    ∃ F : Mem 64 → Prop, (lkExprMapMem mp d.es d.cap d.len ⋆ F) m := by
  unfold LkDecodeExprMapData.mem at hm; by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hm; rw [hes]; exact ⟨emp, by rw [sep_emp]; exact hm.2.2⟩
  · rw [ite_eq_right hes] at hm; cases htk : d.tokEs with
    | none => rw [htk] at hm; exact False.elim hm
    | some _ => rw [htk] at hm; exact ⟨_, by fperm hm.2.2.2⟩

private theorem kmz_exprPsetData_split {d : LkDecodeExprPsetData} {st : DecodeSt} {sp : BitVec 64}
    {m : Mem 64} (hm : d.mem st sp m) :
    ∃ F : Mem 64 → Prop, (lkExprPsetMem sp d.es d.cap d.len ⋆ F) m := by
  unfold LkDecodeExprPsetData.mem at hm; by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hm; rw [hes]; exact ⟨emp, by rw [sep_emp]; exact hm.2.2⟩
  · rw [ite_eq_right hes] at hm; cases htk : d.tokEs with
    | none => rw [htk] at hm; exact False.elim hm
    | some _ => rw [htk] at hm; exact ⟨_, by fperm hm.2.2.2⟩

private theorem kmz_tcDataMem_to_initMem {td : LkDecodeTcStateData} {st : DecodeSt}
    {stRaw rt pool envPtr : BitVec 64} {m : Mem 64}
    (hm : td.mem st stRaw rt pool envPtr m) :
    ∃ F : Mem 64 → Prop, (sfTcStateInitMem stRaw rt pool envPtr ⋆ F) m := by
  unfold LkDecodeTcStateData.mem at hm
  obtain ⟨F0, hm0⟩ := sep_ex_l.mp (sep_mono (P := td.c0.mem st (stRaw + 40#64))
    (fun _ h => kmz_exprMapData_split h) (by fperm hm))
  obtain ⟨F1, hm1⟩ := sep_ex_l.mp (sep_mono (P := td.c1.mem st (stRaw + 64#64))
    (fun _ h => kmz_exprMapData_split h) (by fperm hm0))
  obtain ⟨F2, hm2⟩ := sep_ex_l.mp (sep_mono (P := td.c2.mem st (stRaw + 88#64))
    (fun _ h => kmz_exprMapData_split h) (by fperm hm1))
  obtain ⟨F3, hm3⟩ := sep_ex_l.mp (sep_mono (P := td.c3.mem st (stRaw + 112#64))
    (fun _ h => kmz_exprMapData_split h) (by fperm hm2))
  obtain ⟨F4, hm4⟩ := sep_ex_l.mp (sep_mono (P := td.c4.mem st (stRaw + 136#64))
    (fun _ h => kmz_exprMapData_split h) (by fperm hm3))
  obtain ⟨F5, hm5⟩ := sep_ex_l.mp (sep_mono (P := td.s0.mem st (stRaw + 160#64))
    (fun _ h => kmz_exprPsetData_split h) (by fperm hm4))
  obtain ⟨F6, hm6⟩ := sep_ex_l.mp (sep_mono (P := td.s1.mem st (stRaw + 184#64))
    (fun _ h => kmz_exprPsetData_split h) (by fperm hm5))
  refine ⟨F0 ⋆ F1 ⋆ F2 ⋆ F3 ⋆ F4 ⋆ F5 ⋆ F6, ?_⟩
  have hTc : (lkTcStateMem stRaw rt pool envPtr td.ngPfx td.ngIdx
      td.c0.es td.c0.cap td.c0.len td.c1.es td.c1.cap td.c1.len
      td.c2.es td.c2.cap td.c2.len td.c3.es td.c3.cap td.c3.len
      td.c4.es td.c4.cap td.c4.len td.s0.es td.s0.cap td.s0.len
      td.s1.es td.s1.cap td.s1.len td.envVer ⋆
      (F0 ⋆ F1 ⋆ F2 ⋆ F3 ⋆ F4 ⋆ F5 ⋆ F6)) m := by unfold lkTcStateMem; fperm hm6
  exact sep_mono (fun _ hm' => ⟨td.ngPfx, td.ngIdx, td.c0.es, td.c0.cap, td.c0.len,
    td.c1.es, td.c1.cap, td.c1.len, td.c2.es, td.c2.cap, td.c2.len,
    td.c3.es, td.c3.cap, td.c3.len, td.c4.es, td.c4.cap, td.c4.len,
    td.s0.es, td.s0.cap, td.s0.len, td.s1.es, td.s1.cap, td.s1.len, td.envVer,
    LkHeapMap.empty, [], List.nodup_nil,
    (fun _ => ⟨(fun ⟨_, h⟩ => nomatch h), (fun h => nomatch h)⟩),
    (fun _ _ h => nomatch h), by simp only [lkHeapObjsMem, sep_emp]; exact hm'⟩) hTc

private theorem kmz_scratchOwn_to_ext {rt p sz : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hZone : (SfZoneCore rt H ext ⋆ F) m) (hOwn : sfScratchOwn rt sz p m)
    (hpInF : ∀ mF, F mF → p ∈ mF) :
    ext p = some (allocCap sz.toNat) ∧ p.toNat % 16 = 0 := by
  obtain ⟨mZ, mF, hu0, hd0, ⟨w, hwmem⟩, hF⟩ := sep_iff.mp hZone
  obtain ⟨regsA, liveA, RA, hmA, hlvA⟩ := hOwn
  have hMhW : (MultiHeapInv rt w.regs w.live ⋆
      (lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
       lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mF)) m := by
    have t : (w.mem ⋆ Eq mF) m := sep_iff.mpr ⟨mZ, mF, hu0, hd0, hwmem, rfl⟩
    unfold LkDecodeZoneData.mem at t; fperm t
  obtain ⟨_, hMhW0, _⟩ := sep_tighten_r hMhW
  obtain ⟨_, hMhA0, _⟩ := sep_tighten_r hmA
  obtain ⟨_, hlvEq, _⟩ := multiHeapInv_det_split hMhW0 hMhA0
  have hlvW : w.live p = some (allocCap sz.toNat) := by rwa [hlvEq]
  obtain ⟨mMh, hmMh⟩ : ∃ mMh, MultiHeapInv rt w.regs w.live mMh := by
    obtain ⟨m1, _, _, _, h1, _⟩ := sep_iff.mp hMhW; exact ⟨m1, h1⟩
  have hAl16 := (multiHeapInv_live_bounds hmMh hlvW).2.1
  have hNotInZ : p ∉ mZ := fun hIn => by
    have hInter := mem_inter_iff.mpr ⟨hIn, hpInF mF hF⟩
    rw [← inter_eq, hd0] at hInter; exact Std.ExtHashMap.not_mem_empty hInter
  have hInExt : ∃ c, ext p = some c := by
    rcases (w.liveDom p).mp ⟨allocCap sz.toNat, hlvW⟩ with
      hInA | hInQ | ⟨hCapPos, hEqDs⟩ | hInRaw | ⟨_, hPop⟩ | ⟨q, o, lcap, hqo, hmb⟩
    · exfalso; obtain ⟨o, ho⟩ := (w.domH p).mpr hInA
      unfold LkDecodeZoneData.mem at hwmem
      exact hNotInZ (sep_mem_of_left (by fperm hwmem : (lkHeapObjsMem H w.addrs ⋆ _) mZ)
        fun _ hO => by
          rw [lkHeapObjsMem_split_mem H w.nd hInA ho] at hO
          exact sep_mem_of_left hO fun _ ha => kmz_heapObj_mem_base ha)
    · cases hInQ
    · exfalso; subst hEqDs
      obtain ⟨_, _, _, _, hLenEq⟩ := w.capPos hCapPos
      simp only [List.length_nil, Nat.zero_add] at hLenEq
      unfold LkDecodeZoneData.mem at hwmem
      exact hNotInZ (sep_mem_of_left (by fperm hwmem :
        (lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ _) mZ) fun _ hD => by
          unfold lkDelStackMem at hD; rw [ite_eq_right (by omega)] at hD
          simp only [List.nil_append] at hD
          exact sep_mem_of_left hD fun _ ha => array64_mem_base (by omega) ha)
    · exact hInRaw
    · cases hPop
    · exfalso; rcases hqo with hqH | hqQ
      · have hqA := (w.domH q).mp ⟨o, hqH⟩
        have hwfO := w.objWf q o (Or.inl hqH)
        have hlc16 := (multiHeapInv_live_bounds hmMh (hwfO.2.2.2.2.2.2.2 p lcap hmb).2.2).2.2.1
        unfold LkDecodeZoneData.mem at hwmem
        exact hNotInZ (sep_mem_of_left (by fperm hwmem : (lkHeapObjsMem H w.addrs ⋆ _) mZ)
          fun _ hO => by
            rw [lkHeapObjsMem_split_mem H w.nd hqA hqH] at hO
            exact sep_mem_of_left hO fun _ ha =>
              kmz_heapObj_mem_mpzBuf ha hmb hwfO.2.2.2.2.2.1 (by omega))
      · cases hqQ
  obtain ⟨c, hc⟩ := hInExt
  have hcEq : c = allocCap sz.toNat := Option.some.inj ((w.rawInLive p c hc).symm.trans hlvW)
  exact ⟨hcEq ▸ hc, hAl16⟩

private theorem kmz_run_extFramed {ro : RoState}
    {rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH : BitVec 64}
    {lkenv : LkEnv} {pes : List PinEntryTuple}
    {R_env : Bag} {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {mvEnv : BitVec 64}
    {td mvTc : LkDecodeTcStateData} {le errSlot : BitVec 32}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hMvTc : sfSafeTcInv (H, ext) blk mvEnv mvTc)
    (hFrO : LkExtFramed rawOuter F_outer)
    (hExtEq : ext = allocMapUnion rawBase (allocMapUnion (allocMapUnion (v2TcCacheBufs mvTc)
      rawOuter) (v2TcCacheBufs td)))
    (hRawOrig : ∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
      lkEnvLiveMemVerCov Hx R_env envRaw envVer lkenv mE → q ∈ mE)
    (hits misses rej : BitVec 64) (t0 t1 : BitVec 32)
    (t2 t3 t4 t5 t6 u8 u9 u10 u11 u12 : BitVec 64)
    (nb0 nb1 nb2 nb3 nb4 nb5 nb6 nbMrd nbFl nbRsv : BitVec 64) :
    LkExtFramed ext
      (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
       mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆
       lkEnvLiveMemVerCov H R_env envRaw envVer lkenv ⋆
       lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
       lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
       lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
       lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
         0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
       lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
       lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
         0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
       lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
       SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl ⋆
       array64 (blk + 624#64) [csH] ⋆
       univPinArrayMem pins pes ⋆
       lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆
       F_outer) := by
  intro q c hqc mAll hmAll
  rw [hExtEq] at hqc
  have hU : ∀ {A B : AllocMap}, allocMapUnion A B q = some c → A q = some c ∨ B q = some c := by
    intro A B h
    unfold allocMapUnion at h; cases hA : A q with
    | some ca => simp only [hA, Option.some.injEq] at h; exact Or.inl (by rw [h])
    | none => rw [hA] at h; exact Or.inr h
  rcases hU hqc with hBase | hRest1
  · rcases hRawOrig q c hBase with rfl | hInE
    · exact sep_mem_of_left (by fperm hmAll : (td.mem (H, ext) q rt 0#64 envRaw ⋆ _) mAll)
        fun _ hT => td.mem_base hT
    · exact sep_mem_of_left (by fperm hmAll :
        (lkEnvLiveMemVerCov H R_env envRaw envVer lkenv ⋆ _) mAll) fun _ hE => hInE H _ hE
  · rcases hU hRest1 with hMvOuter | hTdBuf
    · rcases hU hMvOuter with hMvBuf | hOut
      · exact sep_mem_of_left (by fperm hmAll :
          (mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆ _) mAll)
          fun _ hM => kmz_tcCacheBufs_framed hMvTc q c hMvBuf _ hM
      · exact sep_mem_of_left (by fperm hmAll : (F_outer ⋆ _) mAll) fun _ hO => hFrO q c hOut _ hO
    · exact sep_mem_of_left (by fperm hmAll : (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ _) mAll)
        fun _ hT => kmz_tcCacheBufs_framed hTc q c hTdBuf _ hT

private theorem kmz_slots_eq_entries {base : BitVec 64} {s1 : List LkEnvSlot}
    {s2 : List LkEnvEntryVal} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hl : s1.length = s2.length) (h1 : (lkEnvSlots base s1 ⋆ R1) m)
    (h2 : (lkEnvEntriesMem base s2 ⋆ R2) m) :
    s2 = s1.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩ := by
  induction s1 generalizing base s2 R1 R2 with
  | nil => cases s2 <;> simp at hl ⊢
  | cons a as ih =>
    cases s2 with
    | nil => simp at hl
    | cons b bs =>
      simp only [lkEnvSlots, lkEnvEntriesMem] at h1 h2
      rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
      unfold LkEnvSlot.atPtr at h1; unfold LkEnvEntryVal.atPtr at h2
      have e0 : b0 = a0 := Option.some.inj
        ((loadVal_cell64 (by fperm h2)).symm.trans (loadVal_cell64 (by fperm h1)))
      have e1 : b1 = a1 := Option.some.inj
        ((loadVal_cell64 (by fperm h2)).symm.trans (loadVal_cell64 (by fperm h1)))
      have e2 : b2 = a2 := Option.some.inj
        ((loadVal_cell64 (by fperm h2)).symm.trans (loadVal_cell64 (by fperm h1)))
      have e3 : b3 = a3 := Option.some.inj
        ((loadVal_cell64 (by fperm h2)).symm.trans (loadVal_cell64 (by fperm h1)))
      subst e0 e1 e2 e3
      exact congrArg _ (ih (Nat.succ.inj hl) (by fperm h1) (by fperm h2))

private theorem kmz_entries_to_slots :
    ∀ (base : BitVec 64) (s : List LkEnvSlot),
      lkEnvEntriesMem base (s.map fun x => ⟨x.name, x.hash, x.cinfo, x.state⟩) =
        lkEnvSlots base s
  | _, [] => rfl
  | base, a :: as => by
    simp only [List.map_cons, lkEnvEntriesMem, lkEnvSlots, LkEnvEntryVal.atPtr, LkEnvSlot.atPtr]
    rw [kmz_entries_to_slots (base + 32#64) as]

private theorem kmz_envFullMem_det {env es1 cap1 len1 tm1 ver1 up1 ug1
    es2 cap2 len2 tm2 ver2 up2 ug2 : BitVec 64} {qi1 tl1 qi2 tl2 : BitVec 32}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (lkEnvFullMem env es1 cap1 len1 tm1 qi1 tl1 ver1 up1 ug1 ⋆ R1) m)
    (h2 : (lkEnvFullMem env es2 cap2 len2 tm2 qi2 tl2 ver2 up2 ug2 ⋆ R2) m) :
    es1 = es2 ∧ cap1 = cap2 ∧ len1 = len2 ∧ tm1 = tm2 ∧ qi1 = qi2 ∧ tl1 = tl2 ∧
    ver1 = ver2 ∧ up1 = up2 ∧ ug1 = ug2 := by
  unfold lkEnvFullMem lkEnvStructMem at h1 h2
  have eq64 : ∀ {a v1 v2} {P1 P2 : Mem 64 → Prop},
      (cell64 a v1 ⋆ P1) m → (cell64 a v2 ⋆ P2) m → v1 = v2 := fun ha hb =>
    Option.some.inj ((loadVal_cell64 ha).symm.trans (loadVal_cell64 hb))
  have eq32 : ∀ {a v1 v2} {P1 P2 : Mem 64 → Prop},
      (cell (t := i32) a v1 ⋆ P1) m → (cell (t := i32) a v2 ⋆ P2) m → v1 = v2 := fun ha hb =>
    Option.some.inj ((loadVal_cell (by decide) ha).symm.trans (loadVal_cell (by decide) hb))
  exact ⟨eq64 (by fperm h1) (by fperm h2), eq64 (by fperm h1) (by fperm h2),
    eq64 (by fperm h1) (by fperm h2), eq64 (by fperm h1) (by fperm h2),
    eq32 (by fperm h1) (by fperm h2), eq32 (by fperm h1) (by fperm h2),
    eq64 (by fperm h1) (by fperm h2), eq64 (by fperm h1) (by fperm h2),
    eq64 (by fperm h1) (by fperm h2)⟩

/-! ## 1. Aligned Mode-V Kissat (`hooks = blk + 400#64`) → `sfOpsDenEnvFramedZone` -/

public section

/-- **Constructive Live-Hook (`hooks = blk + 400#64 ≠ 0#64`) Mode-V Kissat →
`sfOpsDenEnvFramedZone` + `opsRaw % 8 = 0` (`sfV2KissatMv_align_to_opsDenEnvFramedZone`):**
builds `opsRaw.toNat % 8 = 0` AND `sfOpsDenEnvFramedZone rt addrs opsRaw H2 Roots
(SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw (blk + 400#64) ctxRaw
opsRaw RoFrame) [(40#64, ctxRaw), (216#64, stRaw)] m3 envPtr lkenv` directly from
`v2AdMvKissatRunMem` + `v2AlignEnvInv` + `LkMpzAllocClosedOn` + `SfDeclLoopInvCastB` +
`SfScratchOwned` (**REAL LIVE `hooks = blk + 400#64 ≠ 0#64`!**)! -/
theorem sfV2KissatMv_align_to_opsDenEnvFramedZone
    {ro : RoState} {rt blk envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH : BitVec 64}
    {lkenv : LkEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env R_ad rest : Bag} {rawBase rawOuter : AllocMap}
    {H2 : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {ed : LkDecodeEnvData} {td mvTc : LkDecodeTcStateData}
    {Roots : BitVec 64 → Prop} {RoFrame F_extra : Mem 64 → Prop} {m3 : Mem 64}
    (addrs : LkTcCallbackAddrs)
    (hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw)
    (hEnv : v2AlignEnvInv (H2, ext) envPtr ed)
    (hRef : LkEnvDataReflectsLkEnv H2 ed lkenv)
    (hEdSlack : ed.es ≠ 0#64 → ext ed.es = some (allocCap (ed.cap.toNat * 32)))
    (hRun : v2AdMvKissatRunMem ro rt blk envPtr ed.ver stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter
      ((if ed.cap = 0#64 then emp
        else region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32))
          (allocCap (ed.cap.toNat * 32) - ed.cap.toNat * 32)) ⋆
        sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)
      H2 ext ex mvEnv td mvTc 0#32 0#32 m3)
    (hEdAtM : ∃ R_ed, (ed.mem (H2, ext) envPtr ⋆ R_ed) m3)
    (hMpzCl : LkMpzAllocClosedOn H2 (fun p => ∃ o, H2 p = some o))
    (hOwn3 : SfScratchOwned (sfScratchOwn rt)
      [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m3) :
    opsRaw.toNat % 8 = 0 ∧
    sfOpsDenEnvFramedZone rt addrs opsRaw H2 Roots
      (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw (blk + 400#64)
        ctxRaw opsRaw RoFrame)
      [(40#64, ctxRaw), (216#64, stRaw)] m3 envPtr lkenv := by
  rcases hRun with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hTc, hMvTc, _, _, _,
    hFrO, _, _, _, _, _, hV2, hExtEq, _, _, _, hRawOrig,
    hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hm3⟩
  have hFrAll := kmz_run_extFramed (ro := ro) (rt := rt) (pChk := pChk) (pES := pES) (pIP := pIP)
    (pDE := pDE) (pAI := pAI) (pCb := pCb) (pExec := pExec) (nbTbl := nbTbl) (pins := pins)
    (np := np) (rsl := rsl) (ev := ev) (csH := csH) (pes := pes) (le := 0#32)
    (errSlot := 0#32) (blk := blk) (ctxRaw := ctxRaw) (opsRaw := opsRaw)
    hTc hMvTc hFrO hExtEq hRawOrig
    hits misses rej t0 t1 t2 t3 t4 t5 t6 u8 u9 u10 u11 u12
    nb0 nb1 nb2 nb3 nb4 nb5 nb6 nbMrd nbFl nbRsv
  have hZone3 := sfV2Plain_twoZoneExt_to_zoneCore (by fperm hm3) hFrAll hV2 hMpzCl
  have hInR : ∀ {A B : Mem 64 → Prop} {mx : Mem 64} {q : BitVec 64},
      (A ⋆ B) mx → (∀ m2, B m2 → q ∈ m2) → q ∈ mx := fun {A B _ _} hm hB =>
    sep_mem_of_left (by fperm hm : (B ⋆ A) _) hB
  have hOpsAl : opsRaw.toNat % 8 = 0 := by
    have ⟨_, h16⟩ := kmz_scratchOwn_to_ext hZone3 (hOwn3 (56#64, opsRaw) List.mem_cons_self)
      fun _ hF => sep_mem_of_left hF fun _ h1 => hInR h1 fun _ ho =>
        region_mem_base (by decide) (lkAddDeclTcOpsMem_to_region ho)
    dsimp only at h16; omega
  have hExtCtx : ext ctxRaw = some (allocCap 40) :=
    (kmz_scratchOwn_to_ext hZone3
      (hOwn3 (40#64, ctxRaw) (List.mem_cons_of_mem _ List.mem_cons_self))
      fun _ hF => sep_mem_of_left hF fun _ h1 => sep_mem_of_left h1 fun _ h2 => hInR h2 fun _ hc =>
        region_mem_base (by decide) (lkSfCtxMem_to_region hc)).1
  have hExtSt : ext stRaw = some (allocCap 216) :=
    (kmz_scratchOwn_to_ext hZone3
      (hOwn3 (216#64, stRaw) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      fun _ hF => sep_mem_of_left hF fun _ h1 => sep_mem_of_left h1 fun _ h2 =>
        sep_mem_of_left h2 fun _ h3 => sep_mem_of_left h3 fun _ h4 =>
        sep_mem_of_left h4 fun _ h5 => sep_mem_of_left h5 fun _ h6 =>
        sep_mem_of_left h6 fun _ h7 => sep_mem_of_left h7 fun _ h8 =>
        sep_mem_of_left h8 fun _ h9 => sep_mem_of_left h9 fun _ h10 =>
        sep_mem_of_left h10 fun _ h11 => sep_mem_of_left h11 fun _ h12 =>
        sep_mem_of_left h12 fun _ h13 => sep_mem_of_left h13 fun _ h14 =>
        sep_mem_of_left h14 fun _ hT => td.mem_base hT).1
  -- Extract `ed`'s fields from `hEdAtM` and reconcile with `lkEnvLiveMemVerCov` inside `hm3`:
  obtain ⟨R_ed, hEdM⟩ := hEdAtM
  obtain ⟨mED, mRD, huD, hdD, hED, hRD⟩ := sep_iff.mp hEdM
  have hFullD : ∃ RF, (lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs ed.qi ed.tl
      ed.ver 0#64 ed.upGen ⋆
      (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆ RF) m3 := by
    unfold LkDecodeEnvData.mem at hED; by_cases hes : ed.es = 0#64
    · rw [ite_eq_left hes] at hED
      have hc0 : ed.cap = 0#64 := (hEnv.1.2.1 hes).1
      rw [ite_eq_left hc0, sep_emp, hes]
      exact ⟨_, sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, hRD⟩⟩
    · rw [ite_eq_right hes] at hED; cases htk : ed.tokEs with
      | none => rw [htk] at hED; exact False.elim hED
      | some _ =>
        rw [htk] at hED
        have hcne : ed.cap ≠ 0#64 := fun hc0 => by
          have := (hEnv.1.2.2 hes).1; rw [hc0] at this; simp at this
        rw [ite_eq_right hcne]
        have t := sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, hRD⟩
        exact ⟨_, by fperm t⟩
  obtain ⟨RF, hRF⟩ := hFullD
  obtain ⟨mEL, mPL, huL, hdL, ⟨⟨_, es', cap', len', tomb', ver', upGen', qi', tl', slots',
    hqi', htl', hsl', hcne', hsnd', hcmp', hmEL⟩, _, _⟩, hPL⟩ := sep_iff.mp (by fperm hZone3 :
      (lkEnvLiveMemVerCov H2 R_env envPtr ed.ver lkenv ⋆ _) m3)
  have hZAtR : (lkEnvFullMem envPtr es' cap' len' tomb' qi' tl' ver' 0#64 upGen' ⋆
      (if cap' = 0#64 then emp else lkEnvEntriesMem es' slots') ⋆ Eq mPL) m3 := by
    have t := sep_iff.mpr ⟨mEL, mPL, huL, hdL, hmEL, rfl⟩; unfold lkEnvFullMem; fperm t
  have hDet := kmz_envFullMem_det (by fperm hRF) (by fperm hZAtR)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl⟩ := hDet
  have hSlLen : ed.slots.length = ed.cap.toNat := by
    by_cases hes : ed.es = 0#64
    · rw [(hEnv.1.2.1 hes).1, (hEnv.1.2.1 hes).2.2.2.1]; rfl
    · exact (hEnv.1.2.2 hes).2.2.2.2.2.2.1
  have hSlEq : slots' = ed.slots.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩ := by
    by_cases hc0 : ed.cap = 0#64
    · have hes0 : ed.es = 0#64 := Classical.byContradiction fun hne => by
        have := (hEnv.1.2.2 hne).1; rw [hc0] at this; simp at this
      rw [List.eq_nil_of_length_eq_zero (l := slots') (by rw [hsl', hc0]; rfl),
        (hEnv.1.2.1 hes0).2.2.2.1]; rfl
    · rw [ite_eq_right hc0] at hRF hZAtR
      exact kmz_slots_eq_entries (by rw [hSlLen, hsl']) (by fperm hRF) (by fperm hZAtR)
  have hCapEq0 : ed.cap = 0#64 → ed.es = 0#64 ∧ ed.len = 0#64 := fun hc0 => by
    by_cases hes : ed.es = 0#64
    · exact ⟨hes, (hEnv.1.2.1 hes).2.1⟩
    · have hpos := (hEnv.1.2.2 hes).1; rw [hc0] at hpos; exact absurd hpos (by decide)
  have hCapNe0 : ed.cap ≠ 0#64 → ed.es ≠ 0#64 ∧ (ed.cap &&& (ed.cap - 1#64)) = 0#64 ∧
      ed.cap.toNat < 2 ^ 59 ∧ ed.cap.toNat * 32 ≤ allocCap (ed.cap.toNat * 32) ∧
      allocCap (ed.cap.toNat * 32) ≤ 2 ^ 64 ∧ ext ed.es = some (allocCap (ed.cap.toNat * 32)) := by
    intro hne
    have hes : ed.es ≠ 0#64 := fun h0 => hne (hEnv.1.2.1 h0).1
    have hE := hEnv.1.2.2 hes
    exact ⟨hes, hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2.1, hEdSlack hes⟩
  have hSnd : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H2 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H2 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci := by
    intro ent hent hu
    have hes : ed.es ≠ 0#64 := fun h0 => by rw [(hEnv.1.2.1 h0).2.2.2.1] at hent; cases hent
    obtain ⟨nm, ci, hnm, hh, hci, hcn⟩ := (hEnv.1.2.2 hes).2.2.2.2.2.2.2.2.2.2.1 ent hent hu
    exact ⟨nm, ci, hnm, hh, hci, hcn, hRef nm ci ⟨ent, hent, hu, hnm, hci, hcn⟩⟩
  have hCmp : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H2 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H2 ent.cinfo ci := by
    intro nm ci hf
    obtain ⟨ent, hent, hu, hnm, _, _⟩ := hcmp' nm ci hf
    rw [hSlEq] at hent; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hent
    obtain ⟨nm0, ci0, hnm0, hh0, hci0, _, hf0⟩ := hSnd s hs hu
    have hnmEq := liveNameIn_func hV2.1.1 hnm0 hnm; subst hnmEq
    have hciEq := Option.some.inj (hf0.symm.trans hf); subst hciEq
    exact ⟨s, hs, hu, hnm0, hh0, hci0⟩
  have hCntU : lkEnvCountUsed ed.slots = ed.len.toNat := by
    by_cases hes : ed.es = 0#64
    · rw [(hEnv.1.2.1 hes).2.1, (hEnv.1.2.1 hes).2.2.2.1]; rfl
    · exact (hEnv.1.2.2 hes).2.2.2.2.2.2.2.1
  have hPwf : LkEnvProbeWf ed.slots := by
    by_cases hes : ed.es = 0#64
    · rw [(hEnv.1.2.1 hes).2.2.2.1]; exact fun _ h => by simp at h
    · exact (hEnv.1.2.2 hes).2.2.2.2.2.2.2.2.2.1
  have hUnu : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) ≠ 1#64 → ent.name = 0#64 := by
    intro ent hent hu
    have hes : ed.es ≠ 0#64 := fun h0 => by rw [(hEnv.1.2.1 h0).2.2.2.1] at hent; cases hent
    exact (hEnv.1.2.2 hes).2.2.2.2.2.2.2.2.2.2.2.1 ent hent hu
  -- Rebuild `SfZoneEnvCoreAt` directly from `mEL` (whose slots equal `ed.slots`) + `mPL`:
  have hmEL' : (lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen ⋆
      (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots)) mEL := by
    rw [hSlEq] at hmEL
    by_cases hc0 : ed.cap = 0#64
    · rw [ite_eq_left hc0] at hmEL ⊢; unfold lkEnvFullMem; fperm hmEL
    · rw [ite_eq_right hc0] at hmEL ⊢; rw [kmz_entries_to_slots] at hmEL
      unfold lkEnvFullMem; fperm hmEL
  have hZoneRe := sep_iff.mpr ⟨mEL, mPL, huL, hdL, hmEL', hPL⟩
  obtain ⟨Ftc, hZoneTc⟩ := sep_ex_l.mp (sep_mono (P := td.mem (H2, ext) stRaw rt 0#64 envPtr)
    (fun _ h => kmz_tcDataMem_to_initMem h) (by fperm hZoneRe))
  let F_mv : Mem 64 → Prop :=
    mvTc.mem (H2, ext) blk rt 0#64 mvEnv ⋆
    lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
    lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
    lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
    lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
      0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
    lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
    lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
      0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
    lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
    SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl ⋆
    array64 (blk + 624#64) [csH] ⋆ univPinArrayMem pins pes
  have hEnvComb : ∀ m0,
      ((if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆
       (if ed.cap = 0#64 then emp
        else region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32))
          (allocCap (ed.cap.toNat * 32) - ed.cap.toNat * 32))) m0 →
      (if ed.cap = 0#64 then emp
       else lkEnvSlots ed.es ed.slots ⋆
            region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32))
              (allocCap (ed.cap.toNat * 32) - ed.cap.toNat * 32)) m0 := by
    intro m0 hm0; by_cases hc0 : ed.cap = 0#64
    · simp only [hc0, ↓reduceIte, sep_emp] at hm0 ⊢; exact hm0
    · simp only [hc0, ↓reduceIte] at hm0 ⊢; exact hm0
  have hZ1 := sep_mono hEnvComb (by fperm hZoneTc)
  have hZ2 := sep_mono
    (P := SfZoneCore rt H2 ext ⋆
      lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen ⋆
      (if ed.cap = 0#64 then emp
       else lkEnvSlots ed.es ed.slots ⋆
            region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32))
              (allocCap (ed.cap.toNat * 32) - ed.cap.toNat * 32)))
    (P' := SfZoneEnvCoreAt rt H2 ext envPtr lkenv ed.es ed.cap ed.len ed.tombs ed.ver ed.upGen
      ed.qi ed.tl ed.slots)
    (fun _ hx => ⟨hEnv.1.1, hqi', htl', hSlLen, hCapEq0, hCapNe0, hCntU, hPwf, hSnd, hCmp, hUnu,
      hx⟩) (by fperm hZ1)
  have hZ3 := sep_mono (P := lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32)
    (P' := fun mx => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) mR fu lE pC mx)
    (fun _ hc => ⟨64#64, 128#64, 0#32, 0#32, hc⟩) (by fperm hZ2)
  rcases hAddrs with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨hOpsAl, H2, ext, 0#32, 0#32, Ftc ⋆ F_mv ⋆ F_extra, ed.es, ed.cap, ed.len, ed.tombs,
    ed.ver, ed.upGen, ed.qi, ed.tl, ed.slots, LkHeapLeOn.refl _ H2, fun bp hbp => ?_, ?_⟩
  · rcases List.mem_cons.mp hbp with rfl | hbp1
    · exact hExtCtx
    · rcases List.mem_singleton.mp hbp1 with rfl; exact hExtSt
  · rw [h1, h2, h3, h4, h5, h6]; dsimp only [SfDeclStepExtFrame, F_mv]; fperm hZ3

/-! ## 2. Aligned Mode-V Kissat (`hooks = blk + 400#64 ≠ 0#64`) → `SfV2KissatLiveTcStateAt` -/

/-- **Constructive Live-Hook (`cfg.base.hooks = blk + 400#64 ≠ 0#64`) Mode-V Kissat →
`SfV2KissatLiveTcStateAt` (`sfV2KissatMv_align_to_liveTcStateAt`):**
directly packs the concrete aligned Mode-V Kissat two-zone state (`td.mem`, `mvTc.mem`,
`lkEnvLiveMemVerCov`, `SfNativeBinTableExactMem`, `lkEnvCovPinsCacheSound`, `lkTypeCheckerMem`
with **REAL LIVE `cfg.base.hooks = blk + 400#64 ≠ 0#64`**!) into MR 194's
`SfV2KissatLiveTcStateAt`! -/
theorem sfV2KissatMv_align_to_liveTcStateAt
    {bud : VBudget} {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {okV : List LkName → Prop}
    (ro : RoState) (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    {blk pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_ad rest : Bag} {rawBase rawOuter : AllocMap}
    {F_outer F_call : Mem 64 → Prop} {H : LkHeapMap} {ext : AllocMap} {ex : Bag}
    {mvEnv : BitVec 64} {td mvTc : LkDecodeTcStateData} {dyn : SfTcDyn} {m : Mem 64}
    (hPool0 : cfg.base.pool = 0#64)
    (hHooksEq : cfg.base.hooks = blk + 400#64)
    (hBlkNe : blk ≠ 0#64) (h216 : blk + 216#64 ≠ 0#64) (h248 : blk + 248#64 ≠ 0#64)
    (h296 : blk + 296#64 ≠ 0#64) (h448 : blk + 448#64 ≠ 0#64) (h504 : blk + 504#64 ≠ 0#64)
    (h608 : blk + 608#64 ≠ 0#64) (h624 : blk + 624#64 ≠ 0#64)
    (hPinsNe : pins ≠ 0#64) (hNp1 : 1 ≤ np.toNat) (hNpLe : np.toNat ≤ 256)
    (hPesL : pes.length = np.toNat) (hTblNe : nbTbl ≠ 0#64)
    (hTc : sfSafeTcInv (H, ext) cfg.base.st cfg.base.envP td)
    (hMvTc : sfSafeTcInv (H, ext) blk mvEnv mvTc)
    (hTdVer : td.envVer = lkTcEnvVerTag cfg.base.envP cfg.base.envVer)
    (hMvNg : mvTc.ngIdx.toNat ≤ 0xFFFFFFFF)
    (hFrO : LkExtFramed rawOuter F_outer)
    (hEnvSub : ∀ q, 0 < cfg.R_env q → 0 < rest q)
    (hAllocCl : LkMpzAllocClosedOn H (rcSupp rest))
    (hNoMd : ∀ p ∈ mvM.pins, LkConstInfoNoMData p.expected)
    (hDenMv : ModeVBlobDen lkDecodeModel (H, AllocMap.empty) rsl ev 0#64 0#64 0#64 csH pes mvM)
    (hCsD : csH ≠ 0#64 → ∃ shE : LkExpr, lkDecodeModel.den (H, AllocMap.empty) csH (.expr shE))
    (hRoots : SfModeVRootsIn rsl ev 0#64 0#64 0#64 csH pes rest)
    (hInv : v2HeapInv H (bagAdd (fun q => rcUnit dyn.head q + rcUnit 1#64 q)
      (bagAdd ex (bagAdd (bagAdd td.bag mvTc.bag) (bagAdd rest (rcFull cfg.R_env R_ad))))))
    (hExtEq : ext = allocMapUnion (v2TcCacheBufs td)
      (allocMapUnion (allocMapUnion (v2TcCacheBufs mvTc) rawOuter) rawBase))
    (hDisjCE : ∀ p, v2TcCacheBufs td p = none ∨
      allocMapUnion (v2TcCacheBufs mvTc) rawOuter p = none)
    (hDisjCR : ∀ p, v2TcCacheBufs td p = none ∨ rawBase p = none)
    (hDisjER : ∀ p, allocMapUnion (v2TcCacheBufs mvTc) rawOuter p = none ∨ rawBase p = none)
    (hRawIn : ∀ q c, rawBase q = some c →
      (∀ mE, lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv mE → q ∈ mE) ∨
      (∀ mF, F_call mF → q ∈ mF))
    (hCacheOf : ∀ mE, lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv mE →
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mE)
    (hits misses rej : BitVec 64) (t0 t1 : BitVec 32)
    (t2 t3 t4 t5 t6 u8 u9 u10 u11 u12 : BitVec 64)
    (nb0 nb1 nb2 nb3 nb4 nb5 nb6 nbMrd nbFl nbRsv : BitVec 64)
    (hm : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty ext ⋆
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
        cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
        dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
      td.mem (H, ext) cfg.base.st cfg.base.rt 0#64 cfg.base.envP ⋆
      mvTc.mem (H, ext) blk cfg.base.rt 0#64 mvEnv ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
      lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
      lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
        0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
      SfNativeBinTableExactMem ro [bvSolveVerifiedBin] nbTbl ⋆
      array64 (blk + 624#64) [csH] ⋆
      univPinArrayMem pins pes ⋆
      F_outer ⋆ F_call) m) :
    SfV2KissatLiveTcStateAt ro cfg pCb (blk + 608#64) blk (blk + 216#64) (blk + 248#64)
      (blk + 296#64) (blk + 448#64) (blk + 504#64) pins np nbTbl (blk + 624#64) rsl ev csH pExec
      pes mvM rest rawOuter F_outer H R_ad rawBase F_call m := by
  obtain ⟨mTd, mR0, hu0, hd0, hmTd, hmR0⟩ := sep_iff.mp (by fperm hm :
    (td.mem (H, ext) cfg.base.st cfg.base.rt 0#64 cfg.base.envP ⋆ _) m)
  obtain ⟨mMv, mR1, hu1, hd1, hmMv, hmR1⟩ := sep_iff.mp (by fperm hmR0 :
    (mvTc.mem (H, ext) blk cfg.base.rt 0#64 mvEnv ⋆ _) mR0)
  obtain ⟨mEnv, mR2, hu2, hd2, hmEnv, hmR2⟩ := sep_iff.mp (by fperm hmR1 :
    (lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆ _) mR1)
  let MvRest := lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
    lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
    lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
    lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
      0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
    lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
    lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
      0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
    lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
    SfNativeBinTableExactMem ro [bvSolveVerifiedBin] nbTbl ⋆
    array64 (blk + 624#64) [csH] ⋆ univPinArrayMem pins pes ⋆ F_outer
  obtain ⟨mMvRest, mR3, hu3, hd3, hmMvRest, hmR3⟩ := sep_iff.mp (by fperm hmR2 : (MvRest ⋆ _) mR2)
  obtain ⟨hCsWf, hBufEq, hRcCs, hmTdCs⟩ := sfSafeTcInv_to_sfTcCaches hTc hmTd
  obtain ⟨hMvCsWf, hMvBufEq, hMvRcCs, hmMvCs⟩ := sfSafeTcInv_to_sfTcCaches hMvTc hmMv
  obtain ⟨mvPfxNm, hMvPfxDen⟩ := hMvTc.2.2.1
  let cs := lkDecodeTcToSfCaches td
  let R_pin := bagAdd td.s0.bag td.s1.bag
  let tcCs := lkDecodeTcToSfCaches mvTc
  let R_pinMv := bagAdd mvTc.s0.bag mvTc.s1.bag
  let R_ext : BitVec 64 → Nat := bagAdd ex
    (bagAdd
      (fun p => rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pinMv p + rcUnit mvTc.ngPfx p) rest)
  let A_ext := allocMapUnion tcCs.bufLive rawOuter
  have hdMvRest : mMv.inter mMvRest = ∅ := by
    have hsep := sep_iff.mpr ⟨mMv, mR1, rfl, hd1, rfl,
      sep_iff.mpr ⟨mEnv, mR2, hu2, hd2, rfl, sep_iff.mpr ⟨mMvRest, mR3, hu3, hd3, rfl, rfl⟩⟩⟩
    obtain ⟨mA, mB, _, hdAB, hmA, hmB⟩ := sep_iff.mp
      (by fperm hsep : (Eq mMv ⋆ (Eq mMvRest ⋆ (Eq mEnv ⋆ Eq mR3))) (mMv.union mR1))
    obtain ⟨mC, _, huCD, _, hmC, _⟩ := sep_iff.mp hmB
    subst hmA hmC
    apply ExtHashMap.ext_getElem?; intro k
    have hk := congrArg (·[k]?) hdAB
    simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty] at hk ⊢
    cases hm1 : mMv[k]? with
    | none => simp
    | some _ =>
      rw [hm1] at hk
      cases hm2 : mMvRest[k]? with
      | none =>
        have hnm : k ∉ mMvRest := fun h => by
          have := ExtHashMap.mem_iff_isSome_getElem?.mp h; simp [hm2] at this
        simp [hnm]
      | some _ =>
        have hBmem : k ∈ mB := by
          rw [← huCD, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
          exact Or.inl (ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hm2]))
        rw [ite_eq_left hBmem] at hk; cases hk
  let mExt := mMv.union mMvRest
  have hInvTot : v2HeapInv H (fun q =>
      ((rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q + rcUnit td.ngPfx q) + R_ext q) +
        rcFull cfg.R_env R_ad q) := by
    refine v2HeapInv_weaken (fun q => ?_) hInv
    have h1 := hRcCs q; have h2 := hMvRcCs q
    dsimp only [R_ext, cs, R_pin, tcCs, R_pinMv, bagAdd] at h1 h2 ⊢; omega
  have hPlug : SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pCb (blk + 608#64)
      blk (blk + 216#64) (blk + 248#64) (blk + 296#64) (blk + 448#64) (blk + 504#64) pins np nbTbl
      (blk + 624#64) rsl ev csH pExec cfg.R_env pes mvM rest rawOuter F_outer 0#32 H R_ext A_ext
      mExt := by
    rw [hPool0, hHooksEq]
    refine ⟨hFrO, hEnvSub, hAllocCl, hNoMd, ex, hits, misses, rej, mvEnv, mvTc.envVer, tcCs,
      R_pinMv, mvTc.ngPfx, mvTc.ngIdx, mvPfxNm, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
      nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, rfl, rfl,
      h608, hBlkNe, h216, h248, h296, h448, h504, hPinsNe, hNp1, hNpLe, hPesL, hTblNe, h624,
      hMvCsWf, hMvPfxDen.2, hMvNg, hDenMv, hCsD, hRoots, ?_⟩
    have hmExtSep := sep_iff.mpr ⟨mMv, mMvRest, rfl, hdMvRest, hmMvCs, hmMvRest⟩
    dsimp only [MvRest] at hmExtSep; fperm hmExtSep
  have hExtEq' : ext = allocMapUnion cs.bufLive (allocMapUnion A_ext rawBase) := by
    rw [hExtEq]; dsimp only [A_ext]; rw [hBufEq, hMvBufEq]; rfl
  refine ⟨dyn, cs, R_pin, R_ext, td.ngPfx, td.ngIdx, A_ext, mEnv, mExt,
    (by dsimp only [A_ext]; rw [hBufEq, hMvBufEq]; exact hDisjCE),
    (by rw [hBufEq]; exact hDisjCR),
    (by dsimp only [A_ext]; rw [hMvBufEq]; exact hDisjER),
    UnivTcTotalTermBase.sfMemSafeCachesWf_extFramed (st := cfg.base.st) hCsWf,
    (fun q c hq => (hRawIn q c hq).imp (fun hE => hE mEnv hmEnv) id),
    hInvTot.1, hInvTot.2, hPlug, hmEnv, hCacheOf mEnv hmEnv, ?_⟩
  rw [← hExtEq', hPool0]
  have hExtEqM : (Eq mMv ⋆ Eq mMvRest) = Eq mExt := by
    funext mx; apply propext; constructor
    · intro hx; obtain ⟨a, b, hu, _, ha, hb⟩ := sep_iff.mp hx; rw [← ha, ← hb] at hu; exact hu
    · intro hx; exact sep_iff.mpr ⟨mMv, mMvRest, hx, hdMvRest, rfl, rfl⟩
  have h3 := sep_iff.mpr ⟨mMvRest, mR3, hu3, hd3, rfl, hmR3⟩
  have h2 := sep_iff.mpr ⟨mEnv, mR2, hu2, hd2, rfl, h3⟩
  have h1 := sep_iff.mpr ⟨mMv, mR1, hu1, hd1, rfl, h2⟩
  have h0 := sep_iff.mpr ⟨mTd, mR0, hu0, hd0, hTdVer ▸ hmTdCs, h1⟩
  have h0' : ((Eq mMv ⋆ Eq mMvRest) ⋆ (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty ext ⋆
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx 0#64
        cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
        dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) 0#64 ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) td.ngPfx td.ngIdx ⋆ cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      Eq mEnv ⋆ F_call)) m := by rw [hPool0] at h0; fperm h0
  rw [hExtEqM] at h0'; fperm h0'

/-! ## 3. Direct `sfOpsDenEnvFramedZone` → `sfEnvStoreConst0Spec` (`Q := True`) -/

private theorem kmz_zone_liveCInfo_parts {rt ciPtr : BitVec 64} {H : LkHeapMap} {ci : LkConstInfo}
    {m : Mem 64} (hinv : LkLiveHeapInv rt H m) (hci : LiveCInfoIn H ciPtr ci) :
    ciPtr ≠ 0#64 ∧ isTaggedScalar ciPtr = false ∧
    ∃ (kind : BitVec 32) (nmPtr : BitVec 64),
      kind.toNat ≤ 7 ∧ LiveNameIn H nmPtr ci.name ∧
      (∀ (Q1 : Post [i32]), Q1 (kind, ()) m → lkCinfoKindSpec (ciPtr, ()) m Q1
        (fun _ _ _ _ => False)) ∧
      (∀ (Q2 : Post [i64]), Q2 (nmPtr, ()) m → lkCinfoCValFieldSpec 0 (ciPtr, ()) m Q2
        (fun _ _ _ _ => False)) := by
  have go : ∀ {tag : Nat} {valP : BitVec 64} {cv : LkConstantVal},
      LkTwoZoneCtor H LkPersistMap.empty ciPtr tag [valP] [] → tag ≤ 7 →
      (∃ (cvP : BitVec 64) (vs : List (BitVec 64)) (sc : List UInt8),
        LkTwoZoneCtor H LkPersistMap.empty valP 0 (cvP :: vs) sc ∧
        cv.Realizes H LkPersistMap.empty cvP) →
      ciPtr ≠ 0#64 ∧ isTaggedScalar ciPtr = false ∧
      ∃ (kind : BitVec 32) (nmPtr : BitVec 64),
        kind.toNat ≤ 7 ∧ LiveNameIn H nmPtr cv.name ∧
        (∀ Q1, Q1 (kind, ()) m → lkCinfoKindSpec (ciPtr, ()) m Q1 (fun _ _ _ _ => False)) ∧
        (∀ Q2, Q2 (nmPtr, ()) m → lkCinfoCValFieldSpec 0 (ciPtr, ()) m Q2
          (fun _ _ _ _ => False)) := by
    intro tag valP cv hciC htagLe ⟨cvP, vs, sc, hvalC, hcvR⟩
    rcases cv with ⟨nm, lps, ty⟩; rcases hcvR with ⟨nmP, lpP, tyP, hcvC, hnmL, _, _⟩
    obtain ⟨hdrCi, _, htgCi, _, _, hmCi⟩ := liveCtor_sep hinv hciC
    obtain ⟨_, _, _, _, _, hmV⟩ := liveCtor_sep hinv hvalC
    obtain ⟨_, _, _, _, _, hmCv⟩ := liveCtor_sep hinv hcvC
    rw [array64_cons] at hmCi hmV hmCv
    have htk : hdrCi.tag.setWidth 32 = BitVec.ofNat 32 tag := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, htgCi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨hciC.1, hciC.2.1, hdrCi.tag.setWidth 32, nmP,
      by rw [htk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact htagLe, hnmL,
      fun Q1 hQ1 => ?_, fun Q2 hQ2 => ?_⟩
    · dsimp only [lkCinfoKindSpec, lkObjTagSpec]; rw [ite_eq_right (by rw [hciC.2.1]; decide)]
      exact ⟨hdrCi, _, by fperm hmCi, hQ1⟩
    · exact ⟨valP, cvP, nmP, _, _, _, by fperm hmCi, by fperm hmV, by fperm hmCv, hQ2⟩
  cases ci with
  | axInfo av =>
    rcases hci with ⟨vp, hc, cp, hvc, hcv⟩
    exact go hc (by decide) ⟨cp, [], _, hvc, hcv⟩
  | defnInfo dv =>
    rcases hci with ⟨vp, hc, cp, v1, h1, a1, hvc, hcv, _⟩
    exact go hc (by decide) ⟨cp, [v1, h1, a1], _, hvc, hcv⟩
  | thmInfo tv =>
    rcases hci with ⟨vp, hc, cp, v1, a1, hvc, hcv, _⟩
    exact go hc (by decide) ⟨cp, [v1, a1], _, hvc, hcv⟩
  | opaqueInfo ov =>
    rcases hci with ⟨vp, hc, cp, v1, a1, hvc, hcv, _⟩
    exact go hc (by decide) ⟨cp, [v1, a1], _, hvc, hcv⟩
  | quotInfo qv =>
    rcases hci with ⟨vp, hc, cp, hvc, hcv⟩
    exact go hc (by decide) ⟨cp, [], _, hvc, hcv⟩
  | inductInfo iv =>
    rcases hci with ⟨vp, hc, _, cp, n1, n2, a1, c1, n3, hvc, hcv, _⟩
    exact go hc (by decide) ⟨cp, [n1, n2, a1, c1, n3], _, hvc, hcv⟩
  | ctorInfo cv0 =>
    rcases hci with ⟨vp, hc, cp, i1, c1, n1, n2, hvc, hcv, _⟩
    exact go hc (by decide) ⟨cp, [i1, c1, n1, n2], _, hvc, hcv⟩
  | recInfo rv =>
    rcases hci with ⟨vp, hc, cp, a1, n1, n2, n3, n4, r1, hvc, hcv, _⟩
    exact go hc (by decide) ⟨cp, [a1, n1, n2, n3, n4, r1], _, hvc, hcv⟩

private theorem kmz_zone_liveName_to_upNameAt {rt p : BitVec 64} {H : LkHeapMap}
    {raw : RawMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (SfZoneCore rt H raw ⋆ F) m) :
    ∀ {nm : LkName}, LiveNameIn H p nm → UpNameAt m p nm := by
  obtain ⟨mZ, mF, hu, hd, ⟨w, hwmem⟩, hF⟩ := sep_iff.mp hm
  have hinv : LkLiveHeapInv rt H m := by
    unfold LkDecodeZoneData.mem at hwmem
    refine ⟨lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F, ?_⟩
    have hmAll : ((MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆ lkHeapObjsMem H w.addrs) ⋆
        (lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
          lkHeapObjsMem LkHeapMap.empty [] ⋆ F)) m := by
      have t := sep_iff.mpr ⟨mZ, mF, hu, hd, hwmem, hF⟩; fperm t
    exact sep_mono (fun _ hc => ⟨w.regs, w.live, w.rm, w.addrs, w.nd, w.domH,
      fun q o ho => w.objWf q o (Or.inl ho), hc⟩) hmAll
  intro nm; induction nm generalizing p with
  | anonymous => intro h; rw [LiveNameIn, LkName.Realizes] at h; subst h; simp [UpNameAt]
  | str pre bs ih =>
    intro ⟨pp, sp, hc, hpre, hbs⟩
    obtain ⟨hdr, _, htg, _, _, hmC⟩ := liveCtor_sep hinv hc
    have h0 := univ_array64_cell_at (xs := [pp, sp]) (i := 0) (by simp) (by simp) (by fperm hmC)
    have h1 := univ_array64_cell_at (xs := [pp, sp]) (i := 1) (by simp) (by simp) (by fperm hmC)
    have hhash : UpCell64 m (p + 24#64) (LkName.str pre bs).hash := by
      have hsb : scalarToBytes i64 (LkName.str pre bs).hash =
          Int.toBytes 8 (LkName.str pre bs).hash.toInt := by
        change Int.toBytes 8 (BitVec.setWidth 64 (LkName.str pre bs).hash).toInt = _
        rw [BitVec.setWidth_eq]
      have hcell : bytes (p + BitVec.ofNat 64 (8 + 2 * 8))
          (scalarToBytes i64 (LkName.str pre bs).hash) =
          cell64 (p + 24#64) (LkName.str pre bs).hash := by rw [hsb]; rfl
      rw [show ([pp, sp] : List (BitVec 64)).length = 2 from rfl, hcell] at hmC
      exact ⟨_, by fperm hmC⟩
    have hstr : lkStringMemAt sp bs m := by
      rcases hbs with ⟨_, _, hszLt, ⟨o, sz, arrCap, ulen, ho, _, hpay, rfl⟩ | ⟨_, _, _, _, hp, _⟩⟩
      · obtain ⟨_, hFs⟩ := lkLiveHeapInv_obj_sep hinv ho
        dsimp only [LkHeapObj.atPtr] at hFs; rw [hpay] at hFs;
          dsimp only [LkObjPayload.atPtr] at hFs
        have hspB := bytes_append_split (sp + 32#64) bs [0] bs.length rfl
          (by simp only [List.length_append, List.length_singleton]; omega)
        rw [hspB] at hFs; exact ⟨hszLt, _, by fperm hFs⟩
      · cases hp
    exact ⟨hc.1, hc.2.1, ⟨hdr, by apply BitVec.eq_of_toNat_eq; rw [htg]; rfl, _, by fperm hmC⟩,
      pp, sp, ⟨_, by simpa using h0⟩, ⟨_,
        by rw [show p + 16#64 = p + 8#64 + BitVec.ofNat 64 (1 * 8) by bv_omega]; exact h1⟩,
      hhash, ih hpre, hstr⟩
  | num pre k ih =>
    intro ⟨pp, kp, hc, hpre, hk⟩
    obtain ⟨hdr, _, htg, _, _, hmC⟩ := liveCtor_sep hinv hc
    have h0 := univ_array64_cell_at (xs := [pp, kp]) (i := 0) (by simp) (by simp) (by fperm hmC)
    have h1 := univ_array64_cell_at (xs := [pp, kp]) (i := 1) (by simp) (by simp) (by fperm hmC)
    have hhash : UpCell64 m (p + 24#64) (LkName.num pre k).hash := by
      have hsb : scalarToBytes i64 (LkName.num pre k).hash =
          Int.toBytes 8 (LkName.num pre k).hash.toInt := by
        change Int.toBytes 8 (BitVec.setWidth 64 (LkName.num pre k).hash).toInt = _
        rw [BitVec.setWidth_eq]
      have hcell : bytes (p + BitVec.ofNat 64 (8 + 2 * 8))
          (scalarToBytes i64 (LkName.num pre k).hash) =
          cell64 (p + 24#64) (LkName.num pre k).hash := by rw [hsb]; rfl
      rw [show ([pp, kp] : List (BitVec 64)).length = 2 from rfl, hcell] at hmC
      exact ⟨_, by fperm hmC⟩
    have hnat : UpNatAt m kp k := by
      unfold UpNatAt
      rcases hk with (⟨hle, rfl⟩ | ⟨hgt, eo, mpA, mpS, mpD, limbs, lcap, ho, _, hpay, hdNe,
          hszEq, hpos, htop, hval⟩) | ⟨_, _, _, _, hp, _⟩
      · rw [ite_eq_left hle]
      · rw [ite_eq_right (by omega)]
        have hwf := w.objWf kp eo (Or.inl ho)
        have hmpz := w.mpzWf kp eo mpA mpS mpD limbs lcap (Or.inl ho) hpay
        obtain ⟨_, hF⟩ := lkLiveHeapInv_obj_sep hinv ho
        dsimp only [LkHeapObj.atPtr] at hF; rw [hpay] at hF
        dsimp only [LkObjPayload.atPtr] at hF; rw [ite_eq_right hdNe] at hF
        have hlt : limbs.length < 2 ^ 31 := hmpz.1
        have hmpSEq : mpS = BitVec.ofNat 32 limbs.length := by
          apply BitVec.eq_of_toNat_eq; rw [hszEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [hmpSEq] at hF
        have hArr : ∀ (base : BitVec 64) (ls : List (BitVec 64)) (Fa : Mem 64 → Prop),
            (array64 base ls ⋆ Fa) m → ∀ i (hi : i < ls.length),
              UpCell64 m (base + BitVec.ofNat 64 (i * 8)) (ls[i]'hi) := by
          intro base ls; induction ls generalizing base with
          | nil => intro _ _ _ hi; exact absurd hi (Nat.not_lt_zero _)
          | cons x xs ihA =>
            intro Fa hma i hi; rw [array64_cons] at hma
            cases i with
            | zero => exact ⟨_, by simpa using (by fperm hma : (cell64 base x ⋆ _) m)⟩
            | succ i' =>
              have h1' := ihA (base + 8#64) (cell64 base x ⋆ Fa) (by fperm hma) i'
                (Nat.lt_of_succ_lt_succ hi)
              have hEq : base + BitVec.ofNat 64 ((i' + 1) * 8) =
                  base + 8#64 + BitVec.ofNat 64 (i' * 8) := by
                rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; wnf; omega
              rwa [hEq]
        refine ⟨hwf.1, hwf.2.1, limbs, mpD, hpos, hlt, htop, hval,
          ⟨_, by fperm hF⟩, ⟨_, by fperm hF⟩, hArr mpD limbs _ (by fperm hF)⟩
      · cases hp
    exact ⟨hc.1, hc.2.1, ⟨hdr, by apply BitVec.eq_of_toNat_eq; rw [htg]; rfl, _, by fperm hmC⟩,
      pp, kp, ⟨_, by simpa using h0⟩, ⟨_,
        by rw [show p + 16#64 = p + 8#64 + BitVec.ofNat 64 (1 * 8) by bv_omega]; exact h1⟩,
      hhash, ih hpre, hnat⟩

private theorem kmz_insert_slot_phase2
    {rt envPtr ciPtr nmPtr es1 cap1 len1 tm1 ver1 ug1 : BitVec 64} {qi1 tl1 : BitVec 32}
    {H : LkHeapMap} {raw : RawMap} {ci : LkConstInfo}
    {w : LkDecodeZoneData rt H LkHeapMap.empty [] raw 0 AllocMap.empty}
    {slots1 : List LkEnvSlot} {regs1 : List RegionEntry} {live1 : AllocMap}
    {Rmh1 : Mem 64 → Prop} {m1 : Mem 64}
    (hrtNe : rt ≠ 0#64) (henvNe : envPtr ≠ 0#64)
    (hCi : LiveCInfoIn H ciPtr ci) (hNmL : LiveNameIn H nmPtr ci.name)
    (hc1 : cap1 ≠ 0#64) (hes1 : es1 ≠ 0#64) (hpow1 : (cap1 &&& (cap1 - 1#64)) = 0#64)
    (hlt1 : cap1.toNat < 2 ^ 59) (hsl1 : slots1.length = cap1.toNat)
    (hpwf1 : LkEnvProbeWf slots1)
    (hKeys1 : ∀ ent ∈ slots1, (ent.state &&& 3#64) = 1#64 → ∃ nm0, LiveNameIn H ent.name nm0)
    (hLive1 : ∀ p o, H p = some o → live1 p = some o.cap ∧
      ∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) → live1 mpD = some lcap)
    (hmE1 : (lkEnvFullMem envPtr es1 cap1 len1 tm1 qi1 tl1 ver1 0#64 ug1 ⋆ lkEnvSlots es1 slots1 ⋆
      ((MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt w.rm ⋆ lkHeapObjsMem H w.addrs) ⋆
        Rmh1)) m1) :
    lkEnvInsertPhase2Spec envPtr ciPtr nmPtr ci.name.hash
      es1 cap1 len1 tm1 qi1 tl1 ver1 0#64 ug1 slots1
      ((MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt w.rm ⋆ lkHeapObjsMem H w.addrs) ⋆ Rmh1) m1
      (fun (rc, ()) m' => if rc ≠ 0#32 then True else if (1#32 : BitVec 32) ≠ 0#32 then
        lkCps sfEnvUpdateCleanSingleGenSpec (rt, 0#64, envPtr, ciPtr, ()) (fun _ _ => True) m'
        else True) := by
  refine ⟨hc1, hpow1, hlt1, hsl1, hmE1, ?_⟩
  cases hfi : lkEnvFindInsertSlot slots1 (cap1 - 1#64) (ci.name.hash &&& (cap1 - 1#64))
      cap1 cap1 cap1.toNat with
  | none => trivial
  | some pr =>
    rcases pr with ⟨dst, reusedTomb⟩
    obtain ⟨_, _, hsl2, _, _, hSlots2Iff⟩ :=
      lkEnvFindInsertSlot_set_props hc1 hpow1 hsl1 hpwf1 hfi
    intro m0 hm0
    have hm0Full : ((MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt w.rm ⋆
        lkHeapObjsMem H w.addrs) ⋆
        (lkEnvFullMem envPtr es1 cap1 len1 (if reusedTomb then tm1 - 1#64 else tm1) qi1 tl1 ver1
          0#64 ug1 ⋆ lkEnvSlots es1 slots1 ⋆ Rmh1)) m0 := by fperm hm0
    have hIncStep : ∀ {Ha : LkHeapMap} {p : BitVec 64} {ma : Mem 64} {Qinc : Post []}
        {Finc : Mem 64 → Prop},
        (∀ q o, Ha q = some o → ∃ o0, H q = some o0 ∧ o.pay = o0.pay ∧ o.cap = o0.cap) →
        (∀ q, (∃ o, Ha q = some o) ↔ q ∈ w.addrs) →
        (p = 0#64 ∨ isTaggedScalar p = true ∨ ∃ o, Ha p = some o) →
        ((MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt w.rm ⋆ lkHeapObjsMem Ha w.addrs) ⋆
          Finc) ma →
        (∀ mb, ((MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt w.rm ⋆
            lkHeapObjsMem (Ha.incAtN p 1) w.addrs) ⋆ Finc) mb → Qinc () mb) →
        lkIncSpec (p, ()) ma Qinc (fun _ _ _ _ => False) := by
      intro Ha p ma Qinc Finc hPayEq hDomA hpIn hma hK
      dsimp only [lkIncSpec]
      by_cases hsc : p = 0#64 ∨ isTaggedScalar p = true
      · rw [ite_eq_left hsc]
        have hEqA : Ha.incAtN p 1 = Ha := by
          unfold LkHeapMap.incAtN; cases hp : Ha p with
          | none => rfl
          | some o =>
            obtain ⟨o0, ho0, _, _⟩ := hPayEq p o hp
            have hw0 := w.objWf p o0 (Or.inl ho0)
            rcases hsc with rfl | hs; · exact absurd rfl hw0.1
            · rw [hs] at hw0; cases hw0.2.1
        exact hK ma (by rwa [hEqA])
      · rw [ite_eq_right hsc]
        rcases hpIn with h0 | hs | ⟨eo, hHp⟩
        · exact absurd (Or.inl h0) hsc
        · exact absurd (Or.inr hs) hsc
        have hpMem := (hDomA p).mp ⟨eo, hHp⟩
        have hsp : (LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆
            (eo.pay.atPtr p eo.cap ⋆ lkHeapObjsMem Ha (w.addrs.erase p) ⋆
             MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt w.rm ⋆ Finc)) ma := by
          rw [lkHeapObjsMem_split_mem Ha w.nd hpMem hHp] at hma
          dsimp only [LkHeapObj.atPtr] at hma; fperm hma
        refine ⟨eo.hdr, _, hsp, fun mb hmb => hK mb ?_⟩
        have hNewObj : ({ eo with hdr := lkIncRcN eo.hdr 1 } : LkHeapObj).atPtr p =
            (LeanObjHdr.bytesRep.atPtr p (lkIncRcN eo.hdr 1) ⋆ eo.pay.atPtr p eo.cap) := rfl
        have hDomInc : (Ha.incAtN p 1) p = some { eo with hdr := lkIncRcN eo.hdr 1 } := by
          unfold LkHeapMap.incAtN; rw [hHp]; simp [LkHeapMap.insert]
        have hEraseEq : lkHeapObjsMem (Ha.incAtN p 1) (w.addrs.erase p) =
            lkHeapObjsMem Ha (w.addrs.erase p) := by
          refine lkHeapObjsMem_congr (w.addrs.erase p) fun q hq => ?_
          have hne : q ≠ p := fun he => w.nd.not_mem_erase (by simpa [he] using hq)
          unfold LkHeapMap.incAtN; rw [hHp]; simp [LkHeapMap.insert, hne]
        have hComb : (lkHeapObjsMem (Ha.incAtN p 1) w.addrs ⋆
            MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt w.rm ⋆ Finc) mb := by
          rw [lkHeapObjsMem_split_mem (Ha.incAtN p 1) w.nd hpMem hDomInc, hEraseEq, hNewObj]
          fperm hmb
        fperm hComb
    have hNmInH : nmPtr = 0#64 ∨ isTaggedScalar nmPtr = true ∨ ∃ o, H nmPtr = some o := by
      cases hcn : ci.name with
      | anonymous => rw [hcn] at hNmL; rw [hNmL]; exact Or.inr (Or.inl (by decide))
      | str _ _ | num _ _ =>
        rw [hcn] at hNmL; rcases hNmL with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
        · exact Or.inr (Or.inr ⟨o, ho⟩)
        · cases hp
    have hCiInH : ∃ o, H ciPtr = some o := by
      cases ci <;>
        (rcases hCi with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩; exact ⟨o, ho⟩; cases hp)
    refine hIncStep (fun _ _ h => ⟨_, h, rfl, rfl⟩) w.domH hNmInH hm0Full fun m1a hm1a => ?_
    let H1 := H.incAtN nmPtr 1
    have hPay1 : ∀ q o, H1 q = some o →
        ∃ o0, H q = some o0 ∧ o.pay = o0.pay ∧ o.cap = o0.cap := by
      intro q o hq; unfold H1 LkHeapMap.incAtN at hq; cases hp : H nmPtr with
      | none => rw [hp] at hq; exact ⟨o, hq, rfl, rfl⟩
      | some ox =>
        rw [hp] at hq; by_cases hqn : q = nmPtr
        · subst hqn; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
          subst hq; exact ⟨ox, hp, rfl, rfl⟩
        · simp only [LkHeapMap.insert, hqn, ↓reduceIte] at hq; exact ⟨o, hq, rfl, rfl⟩
    have hDom1 : ∀ q, (∃ o, H1 q = some o) ↔ q ∈ w.addrs := fun q => by
      rw [← w.domH q]; constructor
      · rintro ⟨o, ho⟩; obtain ⟨o0, ho0, _, _⟩ := hPay1 q o ho; exact ⟨o0, ho0⟩
      · rintro ⟨o0, ho0⟩; unfold H1 LkHeapMap.incAtN; cases hp : H nmPtr with
        | none => exact ⟨o0, ho0⟩
        | some ox =>
          by_cases hqn : q = nmPtr
          · subst hqn
            exact ⟨{ ox with hdr := lkIncRcN ox.hdr 1 },
              by simp only [LkHeapMap.insert, ↓reduceIte]⟩
          · exact ⟨o0, by simp only [LkHeapMap.insert, hqn, ↓reduceIte]; exact ho0⟩
    have hCiIn1 : ciPtr = 0#64 ∨ isTaggedScalar ciPtr = true ∨ ∃ o, H1 ciPtr = some o := by
      obtain ⟨o0, ho0⟩ := hCiInH
      exact Or.inr (Or.inr ((hDom1 ciPtr).mpr ((w.domH ciPtr).mp ⟨o0, ho0⟩)))
    refine hIncStep hPay1 hDom1 hCiIn1 hm1a fun m2a hm2a => ?_
    let H2 := H1.incAtN ciPtr 1
    have hPay2 : ∀ q o, H2 q = some o →
        ∃ o0, H q = some o0 ∧ o.pay = o0.pay ∧ o.cap = o0.cap := by
      intro q o hq; unfold H2 LkHeapMap.incAtN at hq; cases hp : H1 ciPtr with
      | none => rw [hp] at hq; exact hPay1 q o hq
      | some ox =>
        rw [hp] at hq; by_cases hqc : q = ciPtr
        · subst hqc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
          subst hq; exact hPay1 _ ox hp
        · simp only [LkHeapMap.insert, hqc, ↓reduceIte] at hq; exact hPay1 q o hq
    have hDom2 : ∀ q, (∃ o, H2 q = some o) ↔ q ∈ w.addrs := fun q => by
      rw [← hDom1 q]; constructor
      · rintro ⟨o, ho⟩; obtain ⟨o0, ho0, _, _⟩ := hPay2 q o ho
        exact (hDom1 q).mpr ((w.domH q).mp ⟨o0, ho0⟩)
      · rintro ⟨o1, ho1⟩; unfold H2 LkHeapMap.incAtN; cases hp : H1 ciPtr with
        | none => exact ⟨o1, ho1⟩
        | some ox =>
          by_cases hqc : q = ciPtr
          · subst hqc
            exact ⟨{ ox with hdr := lkIncRcN ox.hdr 1 },
              by simp only [LkHeapMap.insert, ↓reduceIte]⟩
          · exact ⟨o1, by simp only [LkHeapMap.insert, hqc, ↓reduceIte]; exact ho1⟩
    refine ⟨(MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt w.rm ⋆ lkHeapObjsMem H2 w.addrs) ⋆ Rmh1,
      by fperm hm2a, fun m3a hm3a => ?_⟩
    simp only [ne_eq, not_true_eq_false, ↓reduceIte,
      show (1#32 : BitVec 32) ≠ 0#32 by decide]
    have hIncHdr : ∀ (hd : LeanObjHdr), (lkIncRcN hd 1).tag = hd.tag ∧
        (lkIncRcN hd 1).other = hd.other ∧ (lkIncRcN hd 1).csSz = hd.csSz := fun hd => by
      unfold lkIncRcN
      split
      · exact ⟨rfl, rfl, rfl⟩
      · split
        · split <;> exact ⟨rfl, rfl, rfl⟩
        · split
          · exact ⟨rfl, rfl, rfl⟩
          · split <;> exact ⟨rfl, rfl, rfl⟩
    have hIncMono : ∀ (Ha : LkHeapMap) (p : BitVec 64), Ha ⊆_heap Ha.incAtN p 1 := by
      intro Ha p q o _ hq; unfold LkHeapMap.incAtN; cases hp : Ha p with
      | none => exact ⟨o, hq, rfl, rfl, rfl, rfl⟩
      | some ox =>
        by_cases hqp : q = p
        · subst hqp; rw [hq] at hp; injection hp with he; subst he
          have hh := hIncHdr o.hdr
          exact ⟨{ o with hdr := lkIncRcN o.hdr 1 },
            by simp only [LkHeapMap.insert, ↓reduceIte], rfl, hh.1, hh.2.1, hh.2.2⟩
        · exact ⟨o, by simp only [LkHeapMap.insert, hqp, ↓reduceIte]; exact hq,
            rfl, rfl, rfl, rfl⟩
    have hSub02 : H ⊆_heap H2 := (hIncMono H nmPtr).trans (hIncMono H1 ciPtr)
    have hIncNe : ∀ {hd : LeanObjHdr}, hd.rc ≠ 0#32 → (lkIncRcN hd 1).rc ≠ 0#32 := by
      intro hd hne; unfold lkIncRcN
      split
      · exact hne
      · split
        · split
          · intro hz
            have h1 := congrArg BitVec.toNat hz
            simp only [BitVec.toNat_ofNat] at h1
            have hlt : hd.rc.toNat + 1 < 2 ^ 32 := by omega
            rw [Nat.mod_eq_of_lt hlt] at h1; omega
          · simp only [lkRcStuckSt]; decide
        · split
          · exact hne
          · split
            · intro hz
              have h1 := congrArg BitVec.toNat hz
              have hlt : hd.rc.toNat - 1 < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hd.rc.isLt
              have hst : 0 < lkRcSticky.toNat := by unfold lkRcSticky; decide
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1; omega
            · simp only [lkRcSticky]; decide
    have hRcPres : ∀ {Ha : LkHeapMap} {p q : BitVec 64} {o : LkHeapObj},
        (∀ o0, Ha q = some o0 → o0.hdr.rc ≠ 0#32) → (Ha.incAtN p 1) q = some o →
        o.hdr.rc ≠ 0#32 := by
      intro Ha p q o hA ho; unfold LkHeapMap.incAtN at ho; cases hp : Ha p with
      | none => rw [hp] at ho; exact hA o ho
      | some ox =>
        rw [hp] at ho; by_cases hqp : q = p
        · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho
          subst ho; exact hIncNe (hA ox hp)
        · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at ho; exact hA o ho
    have hInv2 : LkLiveHeapInv rt H2 m3a := by
      refine ⟨lkEnvFullMem envPtr es1 cap1 (len1 + 1#64) (if reusedTomb then tm1 - 1#64 else tm1)
          qi1 tl1 (ver1 + 1#64) 0#64 ug1 ⋆
        lkEnvSlots es1 (slots1.set dst.toNat ⟨nmPtr, ci.name.hash, ciPtr, 1#64⟩) ⋆ Rmh1, ?_⟩
      refine sep_mono
        (P := MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt w.rm ⋆ lkHeapObjsMem H2 w.addrs)
        (fun _ hc => ⟨regs1, live1, w.rm, w.addrs, w.nd, hDom2, fun q o ho => ?_, hc⟩)
        (by fperm hm3a)
      obtain ⟨o0, ho0, hpy, hcp⟩ := hPay2 q o ho
      have hw0 := w.objWf q o0 (Or.inl ho0)
      obtain ⟨hlvQ, hlvM⟩ := hLive1 q o0 ho0
      have hHdrRc : o.hdr.rc ≠ 0#32 ∧ o.hdr.tag = o0.hdr.tag ∧ o.hdr.other = o0.hdr.other ∧
          o.hdr.csSz = o0.hdr.csSz := by
        obtain ⟨o', ho', hp', ht', ho2', hcs'⟩ := hSub02 q o0 trivial ho0
        rw [ho] at ho'; injection ho' with hEq; subst hEq
        have hrcNe : o.hdr.rc ≠ 0#32 :=
          hRcPres (fun o1 h1 => hRcPres (fun o2 h2 => (w.objWf q o2 (Or.inl h2)).2.2.2.1) h1) ho
        exact ⟨hrcNe, ht', ho2', hcs'⟩
      have hPayWf : o.pay.Wf o.hdr o.cap := by
        rw [hpy, hcp]; have h0 := hw0.2.2.2.2.2.1
        cases hp0 : o0.pay <;> simp only [LkObjPayload.Wf, hp0] at h0 ⊢ <;>
          simp only [hHdrRc.2.1, hHdrRc.2.2.1] <;> exact h0
      have hCsWf : LkObjCsSzWf o := by
        unfold LkObjCsSzWf; rw [hpy, hcp, hHdrRc.2.2.2]; exact hw0.2.2.2.2.2.2.1
      exact ⟨hw0.1, hw0.2.1, hw0.2.2.1, hHdrRc.1, hcp ▸ hlvQ, hPayWf, hCsWf,
        fun mpD lcap hmb => by
          have hmb0 : o0.pay.mpzBuf? = some (mpD, lcap) := hpy ▸ hmb
          have h0 := hw0.2.2.2.2.2.2.2 mpD lcap hmb0
          exact ⟨h0.1, h0.2.1, hlvM mpD lcap hmb0⟩⟩
    let slots2 := slots1.set dst.toNat ⟨nmPtr, ci.name.hash, ciPtr, 1#64⟩
    obtain ⟨mR3, hmR3, _⟩ := sep_tighten_r (by
      fperm hm3a : ((MultiHeapInv rt regs1 live1 ⋆
        (lkEnvFullMem envPtr es1 cap1 (len1 + 1#64) (if reusedTomb then tm1 - 1#64 else tm1)
          qi1 tl1 (ver1 + 1#64) 0#64 ug1 ⋆ lkEnvSlots es1 slots2)) ⋆
        (lkRtMetaMem rt w.rm ⋆ lkHeapObjsMem H2 w.addrs ⋆ Rmh1)) m3a)
    refine ⟨hrtNe, henvNe, H2, ci, es1, cap1, len1 + 1#64,
      if reusedTomb then tm1 - 1#64 else tm1, ver1 + 1#64, ug1, qi1, tl1,
      slots2, regs1, live1, mR3,
      hInv2, liveCInfoIn_mono hSub02 hCi, by rw [hsl2, hsl1], fun _ => ⟨hes1, hpow1, hlt1⟩,
      fun ent hent hst => ?_, by rw [ite_eq_right hc1]; fperm hmR3,
      fun _ _ _ _ _ _ _ => trivial⟩
    rcases (hSlots2Iff ent).mp ⟨hent, hst⟩ with rfl | ⟨hOld, hstO⟩
    · exact ⟨ci.name, liveNameIn_mono hSub02 hNmL⟩
    · obtain ⟨nm0, hnm0⟩ := hKeys1 ent hOld hstO
      exact ⟨nm0, liveNameIn_mono hSub02 hnm0⟩

/-- **Direct `sfOpsDenEnvFramedZone` → `sfEnvStoreConst0Spec` (`Q := True`)
(`sfV2KissatMv_zoneEnvCore_to_storeConst0Spec`):**
discharges `sfEnvStoreConst0Spec (rt, 0#64, envPtr, ciPtr, 1#32, ()) m (fun _ _ => True)`
directly from `sfOpsDenEnvFramedZone` (works for BOTH rehash AND non-rehash, ARBITRARY `hooks`!). -/
theorem sfV2KissatMv_zoneEnvCore_to_storeConst0Spec
    {rt opsRaw envPtr ciPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {lkenv : LkEnv} {ci : LkConstInfo} {m : Mem 64}
    (hrtNe : rt ≠ 0#64) (hCi0 : LiveCInfoIn H0 ciPtr ci) (hRoot : Roots ciPtr)
    (hZone : sfOpsDenEnvFramedZone rt addrs opsRaw H0 Roots ExtFrame kept m envPtr lkenv) :
    sfEnvStoreConst0Spec (rt, 0#64, envPtr, ciPtr, 1#32, ()) m (fun _ _ => True)
      (fun _ _ _ _ => False) := by
  rcases hZone with ⟨H, raw, eb, pd, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hLe, _, hSep⟩
  obtain ⟨mEC, mRest, huEC, hdEC, ⟨henvNe, _, _, hsl, hc0, hcne, hcnt, hpwf, hsnd, _, _, hmZ0⟩,
    hRest⟩ := sep_iff.mp (by fperm hSep :
      (SfZoneEnvCoreAt rt H raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆ _) m)
  have hmZ : (SfZoneCore rt H raw ⋆
      (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
       (if cap = 0#64 then emp
        else lkEnvSlots es slots ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32))
               (allocCap (cap.toNat * 32) - cap.toNat * 32)) ⋆ Eq mRest)) m := by
    have t := sep_iff.mpr ⟨mEC, mRest, huEC, hdEC, hmZ0, rfl⟩; fperm t
  obtain ⟨mZC, mEnvRest, huZC, hdZC, ⟨w, hwmem⟩, hEnvRest⟩ := sep_iff.mp hmZ
  have hinv0 : LkLiveHeapInv rt H m := by
    unfold LkDecodeZoneData.mem at hwmem
    refine ⟨lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      Eq mEnvRest, ?_⟩
    have t := sep_iff.mpr ⟨mZC, mEnvRest, huZC, hdZC, hwmem, rfl⟩
    exact sep_mono
      (P := MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆ lkHeapObjsMem H w.addrs)
      (fun _ hc => ⟨w.regs, w.live, w.rm, w.addrs, w.nd, w.domH,
        fun q o ho => w.objWf q o (Or.inl ho), hc⟩) (by fperm t)
  have hCi : LiveCInfoIn H ciPtr ci :=
    liveCInfoIn_mono_on hLe (heapClosed_reach _ _) (TwoZoneReach.root hRoot) hCi0
  obtain ⟨hciNe, hciNs, kind, nmPtr, hkindLe, hNmL, hKindSpec, hNmSpec⟩ :=
    kmz_zone_liveCInfo_parts hinv0 hCi
  dsimp only [sfEnvStoreConst0Spec, lkEnvStoreConstSpec, lkCps]
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  have hUp0 : ∃ R0, (cell64 (envPtr + 48#64) 0#64 ⋆ R0) m := by
    unfold lkEnvFullMem lkEnvStructMem at hEnvRest
    have t := sep_iff.mpr ⟨mZC, mEnvRest, huZC, hdZC, rfl, hEnvRest⟩; exact ⟨_, by fperm t⟩
  refine ⟨hrtNe, henvNe, hUp0, ?_⟩
  dsimp only [lkEnvInsertCoreSpec]
  rw [ite_eq_right (not_or.mpr ⟨hciNe, by rw [hciNs]; decide⟩)]
  refine hKindSpec _ ?_; rw [ite_eq_right (by omega : ¬ kind.toNat > 7)]
  refine hNmSpec _ ?_
  have hUpNm := kmz_zone_liveName_to_upNameAt hmZ hNmL
  rw [ite_eq_right hUpNm.ne_zero]
  -- Build `R1` for current table & rehash helper!
  let Rmh0 : Mem 64 → Prop :=
    lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    (if cap = 0#64 then emp
     else region (es + BitVec.ofNat 64 (cap.toNat * 32))
       (allocCap (cap.toNat * 32) - cap.toNat * 32)) ⋆ Eq mRest
  let R1_0 : Mem 64 → Prop :=
    (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆ lkHeapObjsMem H w.addrs) ⋆ Rmh0
  have hmFull0 : (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
      (if cap ≠ 0#64 ∧ es ≠ 0#64 then lkEnvSlots es slots else emp) ⋆ R1_0) m := by
    have t := sep_iff.mpr ⟨mZC, mEnvRest, huZC, hdZC, hwmem, hEnvRest⟩
    unfold LkDecodeZoneData.mem at t
    by_cases hc : cap = 0#64
    · rw [ite_eq_left hc] at t; rw [ite_eq_right (fun h => h.1 hc)]
      dsimp only [R1_0, Rmh0]; rw [ite_eq_left hc]; fperm t
    · have hes : es ≠ 0#64 := (hcne hc).1
      rw [ite_eq_right hc] at t; rw [ite_eq_left ⟨hc, hes⟩]
      dsimp only [R1_0, Rmh0]; rw [ite_eq_right hc]; fperm t
  have hAfter : lkEnvInsertAfterLocalSpec rt envPtr ciPtr nmPtr ci.name.hash 0#32
      es cap len tomb qi tl ver 0#64 upGen slots R1_0 m
      (fun (rc, ()) m' => if rc ≠ 0#32 then True else if (1#32 : BitVec 32) ≠ 0#32 then
        lkCps sfEnvUpdateCleanSingleGenSpec (rt, 0#64, envPtr, ciPtr, ()) (fun _ _ => True) m'
        else True) := by
    have hReh : ∀ (newCap : BitVec 64),
        lkCps lkEnvRehashSpec (rt, envPtr, newCap, ())
          (fun (ok, ()) m2 =>
            if ok = 0#64 then True
            else ∃ (es1 cap1 len1 tm1 : BitVec 64) (qi1 tl1 : BitVec 32)
              (ver1 up1 ug1 : BitVec 64) (s1 : List LkEnvSlot) (R1' : Mem 64 → Prop),
              lkEnvInsertSlotWrap envPtr ciPtr nmPtr ci.name.hash 0#32
                es1 cap1 len1 tm1 qi1 tl1 ver1 up1 ug1 s1 R1' m2
                (fun (rc, ()) m' => if rc ≠ 0#32 then True else if (1#32 : BitVec 32) ≠ 0#32 then
                  lkCps sfEnvUpdateCleanSingleGenSpec (rt, 0#64, envPtr, ciPtr, ())
                    (fun _ _ => True) m' else True)) m := by
      intro newCap
      let Rreh : Mem 64 → Prop :=
        lkRtMetaMem rt w.rm ⋆ lkHeapObjsMem H w.addrs ⋆
        lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mRest
      by_cases hbad : newCap = 0#64 ∨ (newCap &&& (newCap - 1#64)) ≠ 0#64 ∨
          0x04000000 < newCap.toNat ∨ newCap.toNat ≤ len.toNat
      · refine ⟨es, cap, len, tomb, qi, tl, ver, 0#64, upGen,
          MultiHeapInv rt w.regs w.live ⋆
            (if cap = 0#64 then emp
             else lkEnvSlots es slots ⋆
                  region (es + BitVec.ofNat 64 (cap.toNat * 32))
                    (allocCap (cap.toNat * 32) - cap.toNat * 32)) ⋆
            cell64 envPtr es ⋆ cell64 (envPtr + 8#64) cap ⋆ cell64 (envPtr + 24#64) tomb ⋆
            cell (t := i32) (envPtr + 32#64) qi ⋆ cell (t := i32) (envPtr + 36#64) tl ⋆
            cell64 (envPtr + 40#64) ver ⋆ cell64 (envPtr + 48#64) 0#64 ⋆
            cell64 (envPtr + 56#64) upGen ⋆ Rreh, ?_⟩
        rw [ite_eq_left hbad]; refine ⟨?_, by simp⟩
        have t := sep_iff.mpr ⟨mZC, mEnvRest, huZC, hdZC, hwmem, hEnvRest⟩
        unfold LkDecodeZoneData.mem lkEnvFullMem lkEnvStructMem at t; dsimp only [Rreh]; fperm t
      · refine ⟨es, cap, len, tomb, qi, tl, ver, 0#64, upGen, Rreh, ?_⟩
        rw [ite_eq_right hbad]
        have hnc0 : newCap ≠ 0#64 := fun h => hbad (Or.inl h)
        have hncPow : (newCap &&& (newCap - 1#64)) = 0#64 :=
          Classical.not_not.mp fun h => hbad (Or.inr (Or.inl h))
        have hUsedLt : lkEnvCountUsed slots < newCap.toNat := by
          rw [hcnt]; exact Nat.lt_of_not_le fun h => hbad (Or.inr (Or.inr (Or.inr h)))
        have hOldOk : es = 0#64 ∨ (slots.length = cap.toNat ∧
            cap.toNat * 32 ≤ allocCap (cap.toNat * 32) ∧
            allocCap (cap.toNat * 32) ≤ 2 ^ 64 ∧ lkEnvCountUsed slots ≤ len.toNat ∧
            w.live es = some (allocCap (cap.toNat * 32))) := by
          by_cases hc : cap = 0#64
          · exact Or.inl (hc0 hc).1
          · obtain ⟨_, _, _, h4, h5, h6⟩ := hcne hc
            exact Or.inr ⟨hsl, h4, h5, by rw [hcnt]; exact Nat.le_refl _, w.rawInLive es _ h6⟩
        refine ⟨w.regs, w.live, slots, allocCap (cap.toNat * 32), hOldOk, ?_, fun _ _ _ => by simp,
          fun ne regs' na m1 h1 h2 h3 h4 h5 h6 h7 hm1 => ?_⟩
        · have t := sep_iff.mpr ⟨mZC, mEnvRest, huZC, hdZC, hwmem, hEnvRest⟩
          unfold LkDecodeZoneData.mem at t
          by_cases hc : cap = 0#64
          · have hes0 := (hc0 hc).1
            rw [ite_eq_left hc] at t; rw [ite_eq_left hes0]
            dsimp only [Rreh]; fperm t
          · have hes := (hcne hc).1
            rw [ite_eq_right hc] at t; rw [ite_eq_right hes]
            dsimp only [Rreh]; fperm t
        · simp only [ne_eq, show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
          let finalSlots :=
            if es = 0#64 then List.replicate newCap.toNat LkEnvSlot.empty
            else lkEnvRehashFold newCap (List.replicate newCap.toNat LkEnvSlot.empty) slots
          let live1 :=
            if es = 0#64 then w.live.insert ne na
            else (w.live.insert ne na).erase es
          have hFin : finalSlots.length = newCap.toNat ∧ LkEnvProbeWf finalSlots ∧
              (∀ ent, (ent ∈ finalSlots ∧ (ent.state &&& 3#64) = 1#64) ↔
                (ent ∈ slots ∧ (ent.state &&& 3#64) = 1#64)) := by
            by_cases hes : es = 0#64
            · have hc0' : cap = 0#64 := Classical.byContradiction fun hc => (hcne hc).1 hes
              have hsl0 : slots = [] := List.eq_nil_of_length_eq_zero (by rw [hsl, hc0']; rfl)
              dsimp only [finalSlots]; rw [ite_eq_left hes, hsl0]
              refine ⟨List.length_replicate, fun _ hi hst _ _ => by
                simp only [List.getElem_replicate] at hst; exact absurd hst (by decide),
                fun ent => ⟨fun ⟨hm, hst⟩ => by
                  rw [(List.mem_replicate.mp hm).2] at hst; exact absurd hst (by decide),
                  fun ⟨hm, _⟩ => nomatch hm⟩⟩
            · dsimp only [finalSlots]; rw [ite_eq_right hes]
              have ⟨hslF, _, hpwfF, hSameF⟩ := lkEnvRehashFold_props hnc0 hncPow hUsedLt
              exact ⟨hslF, hpwfF, hSameF⟩
          let Rmh1 : Mem 64 → Prop :=
            lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
            region (ne + BitVec.ofNat 64 (newCap.toNat * 32)) (na - newCap.toNat * 32) ⋆ Eq mRest
          let R1' : Mem 64 → Prop :=
            (MultiHeapInv rt regs' live1 ⋆ lkRtMetaMem rt w.rm ⋆ lkHeapObjsMem H w.addrs) ⋆ Rmh1
          refine ⟨ne, newCap, len, 0#64, qi, tl, ver + 1#64, 0#64, upGen, finalSlots, R1', ?_⟩
          dsimp only [lkEnvInsertSlotWrap]; rw [ite_eq_left rfl]
          refine kmz_insert_slot_phase2 (w := w) (regs1 := regs') (live1 := live1) (Rmh1 := Rmh1)
            hrtNe henvNe hCi hNmL hnc0 h2 hncPow (by omega) hFin.1 hFin.2.1
            (fun ent hent hst => by
              obtain ⟨hOld, hstO⟩ := (hFin.2.2 ent).mp ⟨hent, hst⟩
              obtain ⟨nm0, _, hnm0, _, _, _, _⟩ := hsnd ent hOld hstO
              exact ⟨nm0, hnm0⟩)
            (fun p o hp => by
              have hw0 := w.objWf p o (Or.inl hp)
              have hNotNe : p ≠ ne := fun h => by
                subst h; rw [hw0.2.2.2.2.1] at h7; cases h7
              have hLiveP : live1 p = some o.cap := by
                dsimp only [live1]; by_cases hes : es = 0#64
                · rw [ite_eq_left hes]; simp only [AllocMap.insert, hNotNe, ↓reduceIte]
                  exact hw0.2.2.2.2.1
                · rw [ite_eq_right hes]
                  have hcNe : cap ≠ 0#64 := fun hc0' => hes (hc0 hc0').1
                  have hEsNe : p ≠ es := fun he => by
                    subst he
                    have hDisj := (w.rawDisj p _ (hcne hcNe).2.2.2.2.2).1
                    rw [hp] at hDisj; cases hDisj
                  simp only [AllocMap.erase, AllocMap.insert, hEsNe, hNotNe, ↓reduceIte]
                  exact hw0.2.2.2.2.1
              refine ⟨hLiveP, fun mpD lcap hmb => ?_⟩
              have hM0 := hw0.2.2.2.2.2.2.2 mpD lcap hmb
              have hMNotNe : mpD ≠ ne := fun h => by
                subst h; rw [hM0.2.2] at h7; cases h7
              dsimp only [live1]; by_cases hes : es = 0#64
              · rw [ite_eq_left hes]; simp only [AllocMap.insert, hMNotNe, ↓reduceIte]
                exact hM0.2.2
              · rw [ite_eq_right hes]
                have hcNe : cap ≠ 0#64 := fun hc0' => hes (hc0 hc0').1
                have hMEsNe : mpD ≠ es := fun he => by
                  subst he
                  exact (w.rawDisj mpD _ (hcne hcNe).2.2.2.2.2).2.2.2 p o lcap (Or.inl hp) hmb
                simp only [AllocMap.erase, AllocMap.insert, hMEsNe, hMNotNe, ↓reduceIte]
                exact hM0.2.2)
            (by dsimp only [Rmh1, Rreh, live1, finalSlots] at hm1 ⊢; fperm hm1)
    dsimp only [lkEnvInsertAfterLocalSpec, lkEnvInsertAfterUpSpec]
    rw [ite_eq_right (by simp : ¬ (0#32 = 0#32 ∧ (0#64 : BitVec 64) ≠ 0#64))]
    by_cases hc : cap = 0#64
    · rw [ite_eq_left hc]; exact hReh _
    · rw [ite_eq_right hc]
      by_cases hg : (cap * 3#64).ult ((len + tomb + 1#64) * 4#64) = true
      · rw [ite_eq_left hg]; exact hReh _
      · rw [ite_eq_right hg]; dsimp only [lkEnvInsertSlotWrap]; rw [ite_eq_left rfl]
        have ⟨hes, hpow, hlt, _, _, _⟩ := hcne hc
        rw [ite_eq_left ⟨hc, hes⟩] at hmFull0
        exact kmz_insert_slot_phase2 (w := w) (regs1 := w.regs) (live1 := w.live) (Rmh1 := Rmh0)
          hrtNe henvNe hCi hNmL hc hes hpow hlt hsl hpwf
          (fun ent hent hst => let ⟨nm0, _, hnm0, _⟩ := hsnd ent hent hst; ⟨nm0, hnm0⟩)
          (fun p o hp => ⟨(w.objWf p o (Or.inl hp)).2.2.2.2.1,
            fun mpD lcap hmb => (w.objWf p o (Or.inl hp)).2.2.2.2.2.2.2 mpD lcap hmb |>.2.2⟩)
          hmFull0
  refine ⟨ci.name, es, cap, len, tomb, qi, tl, ver, 0#64, upGen, slots, R1_0, hUpNm, hmFull0, ?_⟩
  by_cases hce : cap ≠ 0#64 ∧ es ≠ 0#64
  · rw [ite_eq_left hce]
    have ⟨_, hpow, hlt, _, _, _⟩ := hcne hce.1
    classical
    let kns : Nat → Option LkName := fun i =>
      if hi : i < slots.length then
        if hst : ((slots[i]'hi).state &&& 3#64) = 1#64 then
          some (Classical.choose (hsnd _ (List.getElem_mem hi) hst))
        else none
      else none
    have hMeta : LkEnvSlotsMeta m slots kns := fun i hi => by
      dsimp only [kns]; rw [dite_eq_left hi]
      by_cases hst : ((slots[i]'hi).state &&& 3#64) = 1#64
      · rw [dite_eq_left hst]
        obtain ⟨_, hnm0, _, _, _, _⟩ := Classical.choose_spec (hsnd _ (List.getElem_mem hi) hst)
        have hne0 : (slots[i]'hi).name ≠ 0#64 := by
          cases hqn : Classical.choose (hsnd _ (List.getElem_mem hi) hst) with
          | anonymous => rw [hqn] at hnm0; rw [hnm0]; decide
          | str _ _ | num _ _ => rw [hqn] at hnm0; rcases hnm0 with ⟨_, _, hc', _⟩; exact hc'.1
        exact fun _ => ⟨_, rfl, hne0, kmz_zone_liveName_to_upNameAt hmZ hnm0⟩
      · rw [dite_eq_right hst]; exact fun h => absurd h hst
    refine ⟨kns, hpow, hlt, hsl, hMeta, ?_⟩
    cases lkEnvFindSlot slots kns ci.name.hash ci.name (cap - 1#64)
        (ci.name.hash &&& (cap - 1#64)) cap.toNat with
    | some j => dsimp only; rw [ite_eq_left rfl]; simp only [ne_eq,
        show (2#32 : BitVec 32) ≠ 0#32 by decide, not_false_eq_true, ↓reduceIte]
    | none => exact hAfter
  · rw [ite_eq_right hce]; exact hAfter

end

#assert_std3 sfV2KissatMv_align_to_opsDenEnvFramedZone
#assert_std3 sfV2KissatMv_align_to_liveTcStateAt
#assert_std3 sfV2KissatMv_zoneEnvCore_to_storeConst0Spec

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatMvNonIndZone
