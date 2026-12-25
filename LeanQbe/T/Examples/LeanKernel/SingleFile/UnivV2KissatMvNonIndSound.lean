/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatMvNonIndAddDecl
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatMvNonIndZone
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatMvNonIndQuotInit
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundDeclContains
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneWalk
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafePos
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Live-Hook (`hooks = blk + 400#64 ≠ 0#64`) Mode-V Kissat Aligned Non-Inductive `hAdSound`
(`SingleFile/UnivV2KissatMvNonIndSound`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Fuses MR 194 (`UnivV2KissatSoundCbLive`), MR 195 (`UnivV2QuotAndNonIndSoundDeclContains`), our
unconditional `quotInit = false` `.quotDecl` soundness (`UnivV2KissatMvNonIndQuotInit`), and our
live Mode-V Kissat two-zone lifting (`UnivV2KissatMvNonIndZone`) to prove:
1. **`sfV2KissatMv_align_to_envAddDecl0Spec_axDefnThm`**: constructively discharges
   `sfEnvAddDecl0Spec` for `axDecl`, `defnDecl`, and `thmDecl` directly from `v2AdMvKissatRunMem`
   + `v2AdMvKissat_4adapters_Γ1b_uncond` + `TcSoundOpsBCast` +
   `sfV2KissatMv_zoneEnvCore_to_storeConst0Spec` with **REAL LIVE `hooks = blk + 400#64 ≠ 0#64`**!
2. **`sfV2KissatMv_hAdSound_nonInd_discharged`**: discharges ALL `4` non-inductive declaration
   kinds (`axDecl`, `defnDecl`, `thmDecl`, AND `quotDecl` for BOTH `quotInit = false` AND
   `quotInit = true`!) with **REAL LIVE `hooks = blk + 400#64 ≠ 0#64`**, **ZERO `hCb`**,
   **ZERO `hJitExec`**, **ZERO `hQuotInitFalse`**, **ZERO global pin assumptions**, full
   **declaration containment** (`LkEnvContainsDecl ∧ VEnvContainsDecl`), AND live 12-pin
   `mv_kissat_cic` `lk_tc_accel_dispatch` soundness!
3. **`sfV2KissatMv_hAdSound_nonInd_discharged_std3`**: clean projection matching
   `sfV2Leaf_addDecl_nonInd_sound`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatMvNonIndSound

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
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open TypeChecker.EngineWpState
  hiding lkCps SpecMono lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open Accel.Hook.Spec
open Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpCanon FullWpL1Env FullWpL1Check FullWpL2Api
open NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti KissatWitness
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase (DecodeSt lkDecodeModel)
open UnivArenaDriverWpBase (sfScratchOwn sfScratchPad sfTcStateInitMem)
open UnivArenaDriverWpModeV (lkSfVerifyEnvPinnedRealSpec)
open UnivArenaTotalSafetyWpBase
open UnivArenaTotalSafetyWpLoop (SfModeVRootsIn)
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeAddDeclBase
open UnivAddDeclLeafTotalSafeStructBase (lkExprCheckStructuralSafeSpec)
open UnivLeafUpdQuotSafeUpd (lkEnvUpdateCleanSingleSafeSpec)
open UnivLeafQuotSafeCore (lkEnvAddQuotSafeSpec)
open UnivAddDeclCoreWp (lkDeclLevelParams)
open UnivAddDeclIndWpBase (SfScratchOwned SfLiveEnvCore lkSfCtxMem_to_region
  lkAddDeclTcOpsMem_to_region)
open UnivAddDeclIndWp (SfSupportedDecl SfDeclStepExtFrame)
open UnivArenaSnapWpBase UnivArenaSnapWpExprBase UnivArenaSnapWpCleanCore
open UnivArenaSnapWpZone UnivArenaSnapWpZoneOps
open UnivArenaSnapWpZoneWalk (sfLeanCheckConstantValRealSpec_castB_sound_zone
  sfLeanCheckValHasTypeRealSpec_castB_sound_zone)
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_to_liveHeapInv)
open UnivTcCicEnvWpCtors
  (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec lkExprMkConstExtSpec)
open UnivTcCicUnifiedWpBase (SfUnifiedTcCfg lkEnvLiveMemVerCov)
open UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LiveFootprint BorrowStepH)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcZeroAlgBase (sfFullCompiledTcEnv)
open UnivTcCbUnifiedBase (sfMasterTcCbClosedEnv)
open UnivTcBudgetStepSoundLift (sfTcCompiledExtEnv)
open UnivTcEnvBridgeBase (CodeSpecLe)
open UnivMpzBoundLeReach (lkHeapMaskTwoZone liveExprIn_mask_iff liveLpsIn_mask_iff
  liveNameIn_mask_iff heapReach_mask_iff)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcFullCicBase UnivTcFullCicCic UnivTcFullCicCic2 UnivTcFullCicCic3 UnivTcFullCicCastEnv
open UnivSingleFileDeclLoop (SfDeclLoopInvCastB)
open UnivV2AccelSoundL2Lift (sfV2CanonΨ1b)
open UnivV2AccelSoundTop (SfV2AdOpsRoMatch sfV2BudgetStep_all7_and_all4_ad_cic_sound_M0_fl128)
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugRo3 UnivV2AccelTcPlugStd3
open UnivV2AccelTcSafeBase (lkSfV2AccelCtxMem)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken)
open UnivV2SimpleIndSafeSpecs (v2TcCacheBufs v2EnvExtSplit v2TcClearCachesSpec)
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignTcInv)
open UnivV2LoopInvAlignKissatAd4 (v2AdMvKissatRunMem v2AdMvKissat_4adapters_Γ1b_uncond)
open UnivV2Std3GateWpBase UnivV2Std3GateWpTop
open UnivV2IndObsBase (v2ObsCodeSpecMono v2ObsCodeSpecAll v2ObsEnvPostMono v2ObsEnvAll)
open UnivV2CapstoneSoundStepBase (lkSfV2AdPostPreDeclHooks)
open UnivV2CapstoneSoundStepCore (sfV2Capstone_keepMetaOnFrame_ctxSt)
open UnivV2DriverBodyCloseSound (v2Sound_tcSoundOpsBCast_of_v2PinFullLink_M0_fl128)
open UnivV2PinRoDecode UnivV2PinDynSem UnivV2PinDynCb UnivV2PinDynTop UnivV2PinDynKissat
open UnivV2PinFullLink (kwPinSpecs_noMData_and_not_refl lkEnvPinsMatch_to_lkSfEnvPassesPins)
open UnivV2KissatSoundCbRecog UnivV2KissatSoundCbExec UnivV2KissatSoundCb
open UnivV2KissatSoundCbLive (SfV2KissatLiveTcStateAt sfV2Kissat_tcAccelDispatch_live_sound)
open UnivV2QuotAndNonIndSoundDeclContains (LkEnvContainsDecl VEnvContainsDecl
  sfV2Leaf_addDecl_nonInd_sound_declContains)
open UnivV2QuotAndNonIndSoundPlainAddDecl (sfV2Plain_lkCheckNameSpec_of_align
  sfV2Plain_sfExprCheckStructuralGenSpec_of_align sfV2Plain_sfDecRealSpec_of_align)
open UnivV2KissatMvNonIndQuotInit (sfV2Align_addDecl_quot_sound_uncond)
open UnivV2KissatMvNonIndZone
open UnivV2KissatMvNonIndAddDecl
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfL1WpEnv sfV2AdTcEnv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2KissatMvNonIndSound leaked arch imports: {arch.toList}"

/-! ## 1. Low-Level Two-Zone Mode-V Helpers (`v2AdMvKissatRunMem` Preservation & Dec) -/

private theorem kms_sep_mem_of_left {P Q : Mem 64 → Prop} {m : Mem 64} {q : BitVec 64}
    (hm : (P ⋆ Q) m) (hP : ∀ m1, P m1 → q ∈ m1) : q ∈ m := by
  obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp hm
  rw [← hu, union_eq, mem_union_iff]; exact Or.inl (hP m1 h1)

private theorem kms_scratchOwn_to_ext {rt p sz : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hZone : (SfZoneCore rt H ext ⋆ F) m) (hOwn : sfScratchOwn rt sz p m)
    (hpInF : ∀ mF, F mF → p ∈ mF) : ext p = some (allocCap sz.toNat) := by
  obtain ⟨mZ, mF, hu0, hd0, ⟨w, hwmem⟩, hF⟩ := sep_iff.mp hZone
  obtain ⟨regsA, liveA, RA, hmA, hlvA⟩ := hOwn
  have hMhW : (MultiHeapInv rt w.regs w.live ⋆
      (lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
       lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mF)) m := by
    have t : (w.mem ⋆ Eq mF) m := sep_iff.mpr ⟨mZ, mF, hu0, hd0, hwmem, rfl⟩
    unfold UnivDecodeBridgeWpBase.LkDecodeZoneData.mem at t; fperm t
  obtain ⟨_, hMhW0, _⟩ := UnivAddDeclCoreWpBase.sep_tighten_r hMhW
  obtain ⟨_, hMhA0, _⟩ := UnivAddDeclCoreWpBase.sep_tighten_r hmA
  obtain ⟨_, hlvEq, _⟩ := UnivAddDeclCoreWpBase.multiHeapInv_det_split hMhW0 hMhA0
  have hlvW : w.live p = some (allocCap sz.toNat) := by rwa [hlvEq]
  have hNotZ : p ∉ mZ := fun hIn => by
    have hI := mem_inter_iff.mpr ⟨hIn, hpInF mF hF⟩
    rw [← inter_eq, hd0] at hI; exact Std.ExtHashMap.not_mem_empty hI
  rcases (w.liveDom p).mp ⟨allocCap sz.toNat, hlvW⟩ with
    hInA | hInQ | ⟨hCapPos, hEqDs⟩ | ⟨c, hc⟩ | ⟨_, hPop⟩ | ⟨q, o, lcap, hqo, hmb⟩
  · exfalso; obtain ⟨o, ho⟩ := (w.domH p).mpr hInA
    unfold UnivDecodeBridgeWpBase.LkDecodeZoneData.mem at hwmem
    exact hNotZ (kms_sep_mem_of_left (by fperm hwmem : (lkHeapObjsMem H w.addrs ⋆ _) mZ)
      fun _ hO => by
        rw [lkHeapObjsMem_split_mem H w.nd hInA ho] at hO
        exact kms_sep_mem_of_left hO fun _ ha => by
          obtain ⟨_, hFh⟩ := UnivAddDeclLeafTotalSafeBase.lkHeapObj_hdr_sep (F := emp)
            (by rwa [sep_emp])
          exact kms_sep_mem_of_left hFh fun _ h => cell64_mem_base h)
  · cases hInQ
  · exfalso; subst hEqDs
    obtain ⟨_, _, _, _, hLenEq⟩ := w.capPos hCapPos
    simp only [List.length_nil, Nat.zero_add] at hLenEq
    unfold UnivDecodeBridgeWpBase.LkDecodeZoneData.mem at hwmem
    exact hNotZ (kms_sep_mem_of_left (by fperm hwmem :
      (lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ _) mZ) fun _ hD => by
        unfold lkDelStackMem at hD; rw [ite_eq_right (by omega)] at hD
        simp only [List.nil_append] at hD
        exact kms_sep_mem_of_left hD fun _ ha => array64_mem_base (by omega) ha)
  · have heq := Option.some.inj ((w.rawInLive p c hc).symm.trans hlvW); exact heq ▸ hc
  · cases hPop
  · exfalso; rcases hqo with hqH | hqQ
    · have hqA := (w.domH q).mp ⟨o, hqH⟩
      have hwfO := w.objWf q o (Or.inl hqH)
      obtain ⟨mMh, hmMh⟩ : ∃ mMh, MultiHeapInv rt w.regs w.live mMh := by
        obtain ⟨m1, _, _, _, h1, _⟩ := sep_iff.mp hMhW; exact ⟨m1, h1⟩
      have hlc16 := (multiHeapInv_live_bounds hmMh (hwfO.2.2.2.2.2.2.2 p lcap hmb).2.2).2.2.1
      unfold UnivDecodeBridgeWpBase.LkDecodeZoneData.mem at hwmem
      exact hNotZ (kms_sep_mem_of_left (by fperm hwmem : (lkHeapObjsMem H w.addrs ⋆ _) mZ)
        fun _ hO => by
          rw [lkHeapObjsMem_split_mem H w.nd hqA hqH] at hO
          exact kms_sep_mem_of_left hO fun _ ha => by
            cases hp : o.pay with
            | mpz ma ms md ls lc =>
              rw [hp] at hmb hwfO; dsimp only [LkObjPayload.mpzBuf?] at hmb
              by_cases hmd : md = 0#64
              · rw [ite_eq_left hmd] at hmb; cases hmb
              · rw [ite_eq_right hmd] at hmb; injection hmb with hE1; injection hE1 with h1 h2
                subst h1 h2; dsimp only [LkHeapObj.atPtr] at ha; rw [hp] at ha
                dsimp only [LkObjPayload.atPtr] at ha; rw [ite_eq_right hmd] at ha
                have hfit := hwfO.2.2.2.2.2.1.2.2.2.2 hmd
                have h1 := sep_mono (P := array64 md ls) (P' := region md (ls.length * 8))
                  (fun _ h => by have := array64_to_region (by omega : 8 * ls.length ≤ 2 ^ 64) h
                                 rwa [Nat.mul_comm] at this) (by fperm ha)
                have h2 := FullWpBadHdr.sf_region_merge (a := md) (n₁ := ls.length * 8)
                  (n₂ := lc - ls.length * 8) (by omega) (by fperm h1)
                rw [show ls.length * 8 + (lc - ls.length * 8) = lc by omega] at h2
                exact kms_sep_mem_of_left (by fperm h2 : (region md lc ⋆ _) _) fun _ hr =>
                  region_mem_base (by omega) hr
            | ctor _ _ | array _ | sarray _ _ | string _ _ _ _ | closure _ _ _ | thunk _ _
            | task _ _ | ref _ | external _ _ | promise _ => rw [hp] at hmb; cases hmb)
    · cases hqQ

/-! ## 4. End-to-End Live Mode-V Kissat Non-Inductive `hAdSound` (ALL 4 Kinds,
  `0` `hQuotInitFalse`) -/

private theorem kms_tcDataMem_to_initMem {H : LkHeapMap} {ext : AllocMap}
    {stRaw rt pool envPtr : BitVec 64} {td : LkDecodeTcStateData} {mT : Mem 64}
    (hmT : td.mem (H, ext) stRaw rt pool envPtr mT) :
    ∃ Ftc, (sfTcStateInitMem stRaw rt pool envPtr ⋆ Ftc) mT := by
  have hEm : ∀ {d : LkDecodeExprMapData} {mp : BitVec 64} {mx : Mem 64},
      d.mem (H, ext) mp mx → ∃ Fm, (lkExprMapMem mp d.es d.cap d.len ⋆ Fm) mx := by
    intro d mp mx h; unfold LkDecodeExprMapData.mem at h
    by_cases hes : d.es = 0#64
    · rw [ite_eq_left hes] at h; rw [hes]; exact ⟨emp, by rw [sep_emp]; exact h.2.2⟩
    · rw [ite_eq_right hes] at h; cases htk : d.tokEs with
      | none => rw [htk] at h; exact False.elim h
      | some _ => rw [htk] at h; exact ⟨_, by fperm h.2.2.2⟩
  have hEp : ∀ {d : LkDecodeExprPsetData} {sp : BitVec 64} {mx : Mem 64},
      d.mem (H, ext) sp mx → ∃ Fm, (lkExprPsetMem sp d.es d.cap d.len ⋆ Fm) mx := by
    intro d sp mx h; unfold LkDecodeExprPsetData.mem at h
    by_cases hes : d.es = 0#64
    · rw [ite_eq_left hes] at h; rw [hes]; exact ⟨emp, by rw [sep_emp]; exact h.2.2⟩
    · rw [ite_eq_right hes] at h; cases htk : d.tokEs with
      | none => rw [htk] at h; exact False.elim h
      | some _ => rw [htk] at h; exact ⟨_, by fperm h.2.2.2⟩
  unfold LkDecodeTcStateData.mem at hmT
  obtain ⟨F0, hm0⟩ := sep_ex_l.mp (sep_mono (P := td.c0.mem (H, ext) (stRaw + 40#64))
    (fun _ => hEm) (by fperm hmT))
  obtain ⟨F1, hm1⟩ := sep_ex_l.mp (sep_mono (P := td.c1.mem (H, ext) (stRaw + 64#64))
    (fun _ => hEm) (by fperm hm0))
  obtain ⟨F2, hm2⟩ := sep_ex_l.mp (sep_mono (P := td.c2.mem (H, ext) (stRaw + 88#64))
    (fun _ => hEm) (by fperm hm1))
  obtain ⟨F3, hm3⟩ := sep_ex_l.mp (sep_mono (P := td.c3.mem (H, ext) (stRaw + 112#64))
    (fun _ => hEm) (by fperm hm2))
  obtain ⟨F4, hm4⟩ := sep_ex_l.mp (sep_mono (P := td.c4.mem (H, ext) (stRaw + 136#64))
    (fun _ => hEm) (by fperm hm3))
  obtain ⟨F5, hm5⟩ := sep_ex_l.mp (sep_mono (P := td.s0.mem (H, ext) (stRaw + 160#64))
    (fun _ => hEp) (by fperm hm4))
  obtain ⟨F6, hm6⟩ := sep_ex_l.mp (sep_mono (P := td.s1.mem (H, ext) (stRaw + 184#64))
    (fun _ => hEp) (by fperm hm5))
  refine ⟨F0 ⋆ F1 ⋆ F2 ⋆ F3 ⋆ F4 ⋆ F5 ⋆ F6, ?_⟩
  have hTc : (lkTcStateMem stRaw rt pool envPtr td.ngPfx td.ngIdx
      td.c0.es td.c0.cap td.c0.len td.c1.es td.c1.cap td.c1.len
      td.c2.es td.c2.cap td.c2.len td.c3.es td.c3.cap td.c3.len
      td.c4.es td.c4.cap td.c4.len td.s0.es td.s0.cap td.s0.len
      td.s1.es td.s1.cap td.s1.len td.envVer ⋆ (F0 ⋆ F1 ⋆ F2 ⋆ F3 ⋆ F4 ⋆ F5 ⋆ F6)) mT := by
    unfold lkTcStateMem; fperm hm6
  exact sep_mono (fun _ hm' => ⟨td.ngPfx, td.ngIdx, td.c0.es, td.c0.cap, td.c0.len,
    td.c1.es, td.c1.cap, td.c1.len, td.c2.es, td.c2.cap, td.c2.len,
    td.c3.es, td.c3.cap, td.c3.len, td.c4.es, td.c4.cap, td.c4.len,
    td.s0.es, td.s0.cap, td.s0.len, td.s1.es, td.s1.cap, td.s1.len, td.envVer,
    LkHeapMap.empty, [], List.nodup_nil,
    (fun _ => ⟨(fun ⟨_, h⟩ => nomatch h), (fun h => nomatch h)⟩),
    (fun _ _ h => nomatch h), by simp only [lkHeapObjsMem, sep_emp]; exact hm'⟩) hTc

public section

/-- **End-to-End Live Mode-V Kissat (`hooks = blk + 400#64 ≠ 0#64`) Non-Inductive `hAdSound`
With Declaration Containment & `0` `hQuotInitFalse` (`sfV2KissatMv_hAdSound_nonInd_discharged`):**
discharges ALL `4` non-inductive declaration kinds (`axDecl`, `defnDecl`, `thmDecl`, AND
`quotDecl` for BOTH `quotInit = false` AND `quotInit = true`!) directly from the concrete aligned
two-zone Mode-V Kissat state (`v2AdMvKissatRunMem` + `v2AlignEnvInv` + `LkMpzAllocClosedOn` +
`SfDeclLoopInvCastB` + `SfScratchOwned`) with:
- **REAL LIVE `hooks = blk + 400#64 ≠ 0#64`** (NO `hooks = 0#64` shortcut!),
- **ZERO `hCb`**, **ZERO `hJitExec`**, **ZERO `hQuotInitFalse`**, **ZERO global pin assumptions**,
- Full **declaration containment** (`LkEnvContainsDecl lkenv' decl ∧ VEnvContainsDecl env' decl`),
- Paired with live-hook dynamic 12-pin `mv_kissat_cic` `lk_tc_accel_dispatch` soundness! -/
theorem sfV2KissatMv_hAdSound_nonInd_discharged
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    {Frame : Type} {C : NativeBinSyntaxCodec} {symIdx : VExpr}
    (Ψexec Ψ_in Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv) (Γbase : Env)
    {Γ0 Γ₀ : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨtcLe : CodeSpecLe Ψ_tc (sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain Ψexec ro))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hxbB : EnvXFree Γbase) (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ_in) Γ₀)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGdB : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hNe : Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec))
    (hClr : Γbase.Has "lk_tc_state_clear_caches" v2TcClearCachesSpec)
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec)
    (hChk : Γbase.Has "lk_tc_check"
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq"
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hCkM : SpecMono
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
    {pCb : BitVec 64} (hCb0 : pCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    (hB_cb : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hΨM : v2ObsCodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    {rt blk envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pExec
     nbTbl pins np rsl ev csH declPtr tc : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env R_ad rest : Bag} {rawBase rawOuter : AllocMap}
    {H2 : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {ed : LkDecodeEnvData} {td mvTc : LkDecodeTcStateData} {decl : LkDecl}
    {Roots : BitVec 64 → Prop} {RoFrame F_extra : Mem 64 → Prop}
    {okVal : List Nat → Prop} {m3 : Mem 64} {Q3 : Post [i32]}
    (addrs : LkTcCallbackAddrs)
    (hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw)
    (hAdRo : SfV2AdOpsRoMatch ro pChk pES pIP pDE)
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hHooksNe : blk + 400#64 ≠ 0#64)
    (hopsNe : opsRaw ≠ 0#64) (hpChkNe : pChk ≠ 0#64) (hpESNe : pES ≠ 0#64) (hpDENe : pDE ≠ 0#64)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    (hGate : LkDeclStd3GateOk H2 ed decl)
    (hEnvEd : v2AlignEnvInv (H2, ext) envPtr ed)
    (hRef : LkEnvDataReflectsLkEnv H2 ed lkenv)
    (hEdBag : ∀ q, ed.bag q ≤ rest q)
    (hEdSlack : ed.es ≠ 0#64 → ext ed.es = some (allocCap (ed.cap.toNat * 32)))
    (hSup : SfSupportedDecl decl)
    (hDecl2 : LiveDeclIn H2 declPtr decl)
    (hRootDecl : Roots declPtr) (hDeclR : HeapReach H2 (rcSupp R_env) declPtr)
    (hRootsSub : ∀ q, Roots q → 0 < R_env q)
    (hEdAtM : ∃ R_ed,
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ ed.mem (H2, ext) envPtr ⋆ R_ed) m3)
    (hEdAtM_quot : decl = .quotDecl →
      ∃ F_mv_q : Mem 64 → Prop,
        v2EnvExtSplit ext envPtr ed
          (td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆
           lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
           lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
           sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_mv_q) ∧
        (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ ed.mem (H2, ext) envPtr ⋆
         (td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆
          lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
          lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
          sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_mv_q)) m3)
    (hRun : v2AdMvKissatRunMem ro rt blk envPtr ed.ver stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter
      ((if ed.cap = 0#64 then emp
        else region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32))
          (allocCap (ed.cap.toNat * 32) - ed.cap.toNat * 32)) ⋆
        sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)
      H2 ext ex mvEnv td mvTc 0#32 0#32 m3)
    (hMpzCl : LkMpzAllocClosedOn H2 (fun p => ∃ o, H2 p = some o))
    (hInv3 : SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3)
    (hOwn3 : SfScratchOwned (sfScratchOwn rt)
      [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m3)
    (hOk0Ax : ∀ av, decl = .axDecl av →
      okVal (List.replicate av.toConstantVal.levelParams.length 0))
    (hLvlB : LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal decl)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hNonEmpty : ∀ lps : List LkName, ∃ us, us.length = lps.length ∧ okVal us)
    {invH : (Nat → Nat) → LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hDet : ∀ {v1 v2 H1 H2' Fr1 Fr2 lps k1 k2 m p e1 e2},
      invH v1 H1 Fr1 .empty lps k1 m → invH v2 H2' Fr2 .empty lps k2 m →
      LiveExprIn H1 p e1 → LiveExprIn H2' p e2 → e1 = e2)
    (hCfgOf : ∀ (v : Nat → Nat),
      ∃ cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0),
        cfg.base.tc = tc ∧
        cfg.base.rt ≠ 0#64 ∧
        cfg.base.hooks = blk + 400#64 ∧
        TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
        TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) (sfTcCompiledExtEnv Ψ_tc) ∧
        TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) (sfTcCompiledExtEnv Ψ_tc))
    (hBridge :
      let den := sfOpsLkHeapDenFramedZone rt addrs opsRaw H2 Roots
        (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw (blk + 400#64)
          ctxRaw opsRaw RoFrame)
        [(40#64, ctxRaw), (216#64, stRaw)] env lkenv (lkDeclLevelParams decl)
      (∀ {lps : List LkName} {eE : LkExpr} {ePtr lpsPtr errPtr : BitVec 64} {m : Mem 64}
        {os : List (BitVec 64)} {Q : Post [i64]},
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denLps m lpsPtr lps → den.denExpr m ePtr eE →
      Ψ_ad addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
        (addrs.tcCtx, envPtr, 1#32, ePtr, lpsPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∃ H S Fr k,
        (∀ us, us.length = lps.length → okVal us →
          k ≤ 128 ∧ invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
        LiveFootprint H S ∧ S ePtr ∧ LiveExprIn H ePtr eE ∧ LiveLpsIn H lpsPtr lps ∧
        (∀ us, us.length = lps.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty eE) ∧
        ∀ (P : (Nat → Nat) → Post [i64]),
          (∀ us, us.length = lps.length → okVal us →
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)
              "lk_tc_check" [i64, i64, i64] [i64] (tc, ePtr, lpsPtr, ()) m
              (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
          Ψ_ad addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
            (addrs.tcCtx, envPtr, 1#32, ePtr, lpsPtr, errPtr, ()) m
            (fun (raw, ()) m1 =>
              Q (raw, ()) m1 ∧
              ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → raw ≠ 0#64 →
                (∀ us, us.length = lps.length → okVal us →
                  P (fun i => us.getD i 0) (raw, ()) m1) ∧
                (∀ H' rE r', BorrowStepH S H H' → LiveExprIn H' raw rE →
                  TrExprS env lkenv lps .empty rE r' → den.denVExpr m1 raw r') ∧
                den.denEnv m1 envPtr lkenv ∧ den.denOwn m1 envPtr lkenv (raw :: os) ∧
                (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
                (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
            (fun _ _ _ _ => False)) ∧
     (∀ {lps : List LkName} {eE : LkExpr} {sortE' : VExpr}
        {sortEPtr tyPtr errPtr : BitVec 64} {m : Mem 64}
        {os : List (BitVec 64)} {Q : Post [i64]},
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denVExpr m sortEPtr sortE' → den.denExpr m tyPtr eE →
      Ψ_ad addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64]
        (addrs.tcCtx, envPtr, 1#32, sortEPtr, tyPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∃ H S Fr k sE,
        (∀ us, us.length = lps.length → okVal us →
          k ≤ 128 ∧ invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
        LiveFootprint H S ∧ S sortEPtr ∧ (tyPtr = 0#64 ∨ S tyPtr) ∧
        LiveExprIn H sortEPtr sE ∧ lkExprLC sE ∧ TrExprS env lkenv lps .empty sE sortE' ∧
        (∀ us, us.length = lps.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty sE) ∧
        ∀ (P : (Nat → Nat) → Post [i64]),
          (∀ us, us.length = lps.length → okVal us →
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)
              "lk_tc_ensure_sort" [i64, i64, i64] [i64] (tc, sortEPtr, tyPtr, ()) m
              (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
          Ψ_ad addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64]
            (addrs.tcCtx, envPtr, 1#32, sortEPtr, tyPtr, errPtr, ()) m
            (fun (raw, ()) m1 =>
              Q (raw, ()) m1 ∧
              ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → raw ≠ 0#64 →
                (∀ us, us.length = lps.length → okVal us →
                  P (fun i => us.getD i 0) (raw, ()) m1) ∧
                (∀ H' uE u', BorrowStepH S H H' → LiveExprIn H' raw (.sort uE) →
                  lkLevelToVLevel lps uE = some u' → den.denVExpr m1 raw (.sort u')) ∧
                den.denEnv m1 envPtr lkenv ∧ den.denOwn m1 envPtr lkenv (raw :: os) ∧
                (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
                (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
            (fun _ _ _ _ => False)) ∧
     (∀ {lps : List LkName} {tyE : LkExpr} {tyPtr errPtr : BitVec 64} {m : Mem 64} {Q : Post [i32]},
      den.denEnv m envPtr lkenv → den.denExpr m tyPtr tyE →
      Ψ_ad addrs.isPropFn [i64, i64, i32, i64, i64] [i32]
        (addrs.tcCtx, envPtr, 1#32, tyPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∃ H S Fr k,
        (∀ us, us.length = lps.length → okVal us →
          k ≤ 128 ∧ invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
        LiveFootprint H S ∧ S tyPtr ∧ LiveExprIn H tyPtr tyE ∧
        (∀ us, us.length = lps.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty tyE) ∧
        ∀ (P : (Nat → Nat) → Post [i32]),
          (∀ us, us.length = lps.length → okVal us →
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)
              "lk_tc_is_prop" [i64, i64] [i32] (tc, tyPtr, ()) m
              (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
          Ψ_ad addrs.isPropFn [i64, i64, i32, i64, i64] [i32]
            (addrs.tcCtx, envPtr, 1#32, tyPtr, errPtr, ()) m
            (fun (r, ()) m1 =>
              Q (r, ()) m1 ∧
              ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → r ≠ 0#32 →
                (∀ us, us.length = lps.length → okVal us →
                  P (fun i => us.getD i 0) (1#32, ()) m1) ∧
                den.denEnv m1 envPtr lkenv ∧
                (∀ p e, den.denExpr m p e → den.denExpr m1 p e)))
            (fun _ _ _ _ => False)) ∧
     (∀ {lps : List LkName} {t' s' : VExpr} {tPtr sPtr errPtr : BitVec 64}
        {m : Mem 64} {os : List (BitVec 64)} {Q : Post [i32]},
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denVExpr m tPtr t' → den.denVExpr m sPtr s' →
      Ψ_ad addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
        (addrs.tcCtx, envPtr, 1#32, tPtr, sPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∃ H S Fr k tE sE,
        (∀ us, us.length = lps.length → okVal us →
          k ≤ 128 ∧ invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
        LiveFootprint H S ∧ S tPtr ∧ S sPtr ∧
        LiveExprIn H tPtr tE ∧ LiveExprIn H sPtr sE ∧ lkExprLC tE ∧ lkExprLC sE ∧
        TrExprS env lkenv lps .empty tE t' ∧ TrExprS env lkenv lps .empty sE s' ∧
        (∀ us, us.length = lps.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty tE ∧
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty sE) ∧
        ∀ (P : (Nat → Nat) → Post [i32]),
          (∀ us, us.length = lps.length → okVal us →
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)
              "lk_tc_is_def_eq" [i64, i64, i64] [i32] (tc, tPtr, sPtr, ()) m
              (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
          Ψ_ad addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
            (addrs.tcCtx, envPtr, 1#32, tPtr, sPtr, errPtr, ()) m
            (fun (r, ()) m1 =>
              Q (r, ()) m1 ∧
              ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → r ≠ 0#32 →
                (∀ us, us.length = lps.length → okVal us →
                  P (fun i => us.getD i 0) (1#32, ()) m1) ∧
                den.denEnv m1 envPtr lkenv ∧ den.denOwn m1 envPtr lkenv os ∧
                (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
            (fun _ _ _ _ => False)))
    (hPre3 : lkCps (lkEnvAddDeclExtSpec Ψ_ad lkExprCheckStructuralSafeSpec
        lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
      (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) Q3 m3) :
    let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw
      (blk + 400#64) ctxRaw opsRaw RoFrame
    -- 1. Full non-inductive `lk_env_add_decl` soundness + decl containment over live Mode-V
    --    `hooks = blk + 400#64 ≠ 0#64` (ALL 4 non-inductive kinds, `0` `hQuotInitFalse`!):
    foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 =>
        Q3 (rc, ()) m4 ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧
            env.LE env' ∧
            LkEnvContainsDecl lkenv' decl ∧
            VEnvContainsDecl env' decl ∧
            LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
            SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
              region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
      (fun _ _ _ _ => False) ∧
    -- 2. Live-hook (`cfg.base.hooks = blk + 400#64 ≠ 0#64`) dynamic 12-pin `mv_kissat_cic`
    --    `lk_tc_accel_dispatch` soundness for every `v`:
    (∀ (v : Nat → Nat),
      ∃ cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0),
        cfg.base.tc = tc ∧
        cfg.base.hooks = blk + 400#64 ∧
        ∀ {actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins0 np0 tbl singH rsl0 ev0 csH0 pExec0
            e : BitVec 64} {pes0 : List PinEntryTuple} {mvM0 : UnivModeVBlob}
          {rest0 : Bag} {rawOuter0 : AllocMap} {F_outer0 F_call0 : Mem 64 → Prop}
          {H : LkHeapMap} {R_c : BitVec 64 → Nat} {A : AllocMap}
          {e' Aty : VExpr} {lps : List LkName} {Δ : VLCtx}
          {m : Mem 64} {Q : Post [i64]},
          mvM0.pins =
            ((kwPinSpecs kissatWorkCap8K 20).map fun p => ⟨p.name, p.expected, p.pinKind⟩) →
          (∀ eE H' res, lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20) →
            V2KissatLiveNb5Hit lkenv mvM0 H' eE res →
            V2MvKissatCicHitB8 C bud env oc lkenv v lps Δ symIdx H' eE res) →
          SfV2KissatLiveTcStateAt ro cfg pCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
            pins0 np0 tbl singH rsl0 ev0 csH0 pExec0 pes0 mvM0 rest0 rawOuter0 F_outer0
            H R_c A F_call0 m →
          denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H Δ e e' →
          HeapReach H (rcSupp (rcFull cfg.R_env R_c)) e →
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' Aty →
          (∀ ar H' m',
            LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (rcFull cfg.R_env R_c)))
              (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
            SfV2KissatLiveTcStateAt ro cfg pCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
              pins0 np0 tbl singH rsl0 ev0 csH0 pExec0 pes0 mvM0 rest0 rawOuter0 F_outer0
              H' (if ar = 0#64 then R_c else rcAdd1 R_c ar) A F_call0 m' →
            (ar ≠ 0#64 →
              (∃ eE, LiveExprIn H e eE ∧
                V2KissatLiveNb5Hit lkenv mvM0 H' eE ar ∧
                V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
                  (lps := lps) (Δ := Δ) (lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20))
                  H' eE ar) ∧
              ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H' Δ ar r' ∧
                IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty) →
            Q (ar, ()) m') →
          sfFullCompiledTcEnv Ψ_tc "lk_tc_accel_dispatch" [i64, i64] [i64] (tc, e, ()) m Q
            (fun _ _ _ _ => False) ∧
          sfMasterTcCbClosedEnv ro Ψ_tc "lk_tc_accel_dispatch" [i64, i64] [i64] (tc, e, ()) m Q
            (fun _ _ _ _ => False)) := by
  intro ExtFrame
  have hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64 :=
    hRun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hEdAtM0 : ∃ R_ed, (ed.mem (H2, ext) envPtr ⋆ R_ed) m3 := by
    obtain ⟨R_ed, hmE⟩ := hEdAtM; exact ⟨_, by fperm hmE⟩
  have ⟨hOpsAl, hZone3⟩ := sfV2KissatMv_align_to_opsDenEnvFramedZone (Roots := Roots) addrs hAddrs
    hEnvEd hRef hEdSlack hRun hEdAtM0 hMpzCl hOwn3
  refine ⟨?_, fun v => ?_⟩
  · cases hD : decl with
    | axDecl _ | defnDecl _ | thmDecl _ =>
      rw [← hD]
      let Γrec : Env := fun g a b xs m Q _ =>
        lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1) g a b xs m Q
          (fun _ _ _ _ => False)
      have hTcOps : TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal
          (sfOpsLkHeapDenFramedZone rt addrs opsRaw H2 Roots ExtFrame
            [(40#64, ctxRaw), (216#64, stRaw)] env lkenv (lkDeclLevelParams decl))
          addrs Ψ_ad lkenv envPtr := by
        refine v2Sound_tcSoundOpsBCast_of_v2PinFullLink_M0_fl128 (Γrec := Γrec) (tc := tc)
          (invH := invH) hΨm (wfStd3CastB_model_exists_cast boundedHierarchy8 hInv3.2.1.wf_cast).2.1
          hmE hNonEmpty hDet (fun v => ?_) hBridge.1 hBridge.2.1 hBridge.2.2.1 hBridge.2.2.2
        obtain ⟨cfg, hTcEq, _, _, hs, hdI, hdE⟩ := hCfgOf v
        have h74 := sfV2BudgetStep_all7_and_all4_ad_cic_sound_M0_fl128 deps api hL2Sub Ψexec ro
          hL1Le hΨtcM hΨtcLe hB hmE hs hdI hdE hAdRo
        rw [← hTcEq]; exact h74.1
      have hKind : (∃ av, decl = .axDecl av) ∨ (∃ dv, decl = .defnDecl dv) ∨
          (∃ tv, decl = .thmDecl tv) := by
        cases hD' : decl with
        | axDecl av => exact Or.inl ⟨av, rfl⟩
        | defnDecl dv => exact Or.inr (Or.inl ⟨dv, rfl⟩)
        | thmDecl tv => exact Or.inr (Or.inr ⟨tv, rfl⟩)
        | _ => rw [hD'] at hD; cases hD
      have hPre0 := sfV2KissatMv_align_to_envAddDecl0Spec_axDefnThm api ro Ψ_in Ψ_tc Ψ1b Ψ_ad Γbase
        hnd hxbB hΨm hΨinM hΨtcM hΨ1bLe hΓ₀ hΨNb hIp hTg hGt hGdB hNu hSl hSc hNe hS3 hPi hFp hClr
        hMal hFree hInit hTd hChk hDeq hCkM hDqM hInc hDec hNat hNil hApp hMc hMkLit addrs hB_cb
        hCb0 hCbBind hΨAd hAddrs hopsNe hpChkNe hpESNe hpDENe hKind hGate hEnvEd.1 hEdBag hEdAtM
        hDecl2 hRootDecl hDeclR hOpsAl hZone3 hLvlB hTcOps hRun
      exact sfV2Leaf_addDecl_nonInd_sound_declContains ro Ψ_ad hxb hΨm hL1 hShortNm hGd hΨM hΨA
        hM0 hA0 hNotInd hGate hRef hSup hDecl2 hRootDecl hInv3 hOpsAl addrs hZone3
        ⟨okVal, hOk0Ax, hLvlB, hTcOps⟩ hPre0 hPre3
    | opaqueDecl _ | mutualDefnDecl _ => rw [hD] at hSup; exact False.elim hSup
    | inductDecl lps np tys isU => exact absurd hD (hNotInd lps np tys isU)
    | quotDecl =>
      subst hD
      obtain ⟨F_mv_q, hSpQ, hm3Q⟩ := hEdAtM_quot rfl
      let F_ctx : Mem 64 → Prop :=
        td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆
        lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
        sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_mv_q
      have hV2Full : v2HeapInv H2 (bagAdd ed.bag R_env) := v2HeapInv_weaken (fun q => by
        have h1 := hEdBag q; dsimp only [bagAdd, rcFull] at *; omega)
        hRun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hZoneC := UnivV2QuotAndNonIndSoundPlainZone.sfV2Plain_twoZoneExt_to_zoneCore
        (by fperm hm3Q : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
          (ed.mem (H2, ext) envPtr ⋆ F_ctx)) m3)
        (UnivV2SimpleIndSafeSpecs.v2EnvExtSplit_to_extFramed hSpQ) hV2Full hMpzCl
      have hCtxInF : ∀ mF, F_ctx mF → ctxRaw ∈ mF := fun _ hmF =>
        kms_sep_mem_of_left (by dsimp only [F_ctx] at hmF; fperm hmF :
          (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
            (td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆
             lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
             sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_mv_q)) _)
          fun _ hc => region_mem_base (by decide) (lkSfCtxMem_to_region hc)
      have hStInF : ∀ mF, F_ctx mF → stRaw ∈ mF := fun _ hmF =>
        kms_sep_mem_of_left (by dsimp only [F_ctx] at hmF; fperm hmF :
          (td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆
            (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
             lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
             sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_mv_q)) _)
          fun _ hT => td.mem_base hT
      have hExtCtx : ext ctxRaw = some (allocCap 40) :=
        kms_scratchOwn_to_ext hZoneC
          (hOwn3 (40#64, ctxRaw) (List.mem_cons_of_mem _ List.mem_cons_self))
          fun _ hM => kms_sep_mem_of_left
            (by fperm hM : (F_ctx ⋆ ed.mem (H2, ext) envPtr) _) hCtxInF
      have hExtSt : ext stRaw = some (allocCap 216) :=
        kms_scratchOwn_to_ext hZoneC
          (hOwn3 (216#64, stRaw)
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          fun _ hM => kms_sep_mem_of_left
            (by fperm hM : (F_ctx ⋆ ed.mem (H2, ext) envPtr) _) hStInF
      have hFctxToExt : ∀ mF, F_ctx mF → ∃ F4, (region opsRaw 56 ⋆ ExtFrame ⋆ F4) mF := by
        intro mF hmF
        obtain ⟨Ftc, hm1⟩ := sep_ex_l.mp (sep_mono (P := td.mem (H2, ext) stRaw rt 0#64 envPtr)
          (fun _ => kms_tcDataMem_to_initMem) (by dsimp only [F_ctx] at hmF; fperm hmF))
        have hm2 := sep_mono (P := lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32)
          (fun _ => lkAddDeclTcOpsMem_to_region) (by fperm hm1)
        have hm3f := sep_mono (P := lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32)
          (P' := fun mx => ∃ mR fu lE pC, lkSfCtxMem ctxRaw stRaw (blk + 400#64) mR fu lE pC mx)
          (fun _ hc => ⟨64#64, 128#64, 0#32, 0#32, hc⟩) (by fperm hm2)
        exact ⟨Ftc ⋆ F_mv_q, by dsimp only [ExtFrame, SfDeclStepExtFrame]; fperm hm3f⟩
      exact sfV2Align_addDecl_quot_sound_uncond ro Ψ_ad hxb hΨm hL1 hShortNm hGd hΨM hΨA hM0 hA0
        hRun.2.2.1 hGate hRef hDecl2 hRootsSub hEnvEd hV2Full hSpQ hExtCtx hExtSt hCtxInF hStInF
        hFctxToExt hm3Q hInv3 hPre3
  · obtain ⟨cfg, hTcEq, hrt0, hHkEq, _, _, _⟩ := hCfgOf v
    refine ⟨cfg, hTcEq, hHkEq, fun hPinsEq hToCic hState hd hRE heT hQ => ?_⟩
    rw [← hTcEq]
    refine sfV2Kissat_tcAccelDispatch_live_sound api ro Ψ_in Ψ_tc Γbase hxbB hΨinM hΨtcM hΓ₀ hΨNb
      hIp hTg hGt hGdB hNu hSl hSc hNe hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq hCkM hDqM
      hInc hDec hNat hNil hApp hMc hMkLit cfg hmE hB_cb (hHkEq ▸ hHooksNe) hCb0 hCbBind hrt0
      hRecAr (fun eE H' res hLiveHit => ?_) hState hd hRE heT hQ
    have hKw := kwPinSpecs_noMData_and_not_refl kissatWorkCap8K 20
    have hPass : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20) :=
      lkEnvPinsMatch_to_lkSfEnvPassesPins hKw.1 (fun p hp => (hKw.2.2.2 p hp).2)
        (hPinsEq ▸ hLiveHit.1)
    exact (v2MvKissatCicHitB8_to_dynHitSound hInv3.2.1 (hToCic eE H' res hPass hLiveHit)).1

/-- **`sfV2Leaf_addDecl_nonInd_sound`-Matching Projection of
`sfV2KissatMv_hAdSound_nonInd_discharged` (`sfV2KissatMv_hAdSound_nonInd_discharged_std3`):**
drops `LkEnvContainsDecl ∧ VEnvContainsDecl` to match `sfV2Leaf_addDecl_nonInd_sound` directly! -/
theorem sfV2KissatMv_hAdSound_nonInd_discharged_std3
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    {Frame : Type} {C : NativeBinSyntaxCodec} {symIdx : VExpr}
    (Ψexec Ψ_in Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv) (Γbase : Env)
    {Γ0 Γ₀ : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨtcLe : CodeSpecLe Ψ_tc (sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain Ψexec ro))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hxbB : EnvXFree Γbase) (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ_in) Γ₀)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGdB : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hNe : Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec))
    (hClr : Γbase.Has "lk_tc_state_clear_caches" v2TcClearCachesSpec)
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec)
    (hChk : Γbase.Has "lk_tc_check"
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq"
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hCkM : SpecMono
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
    {pCb : BitVec 64} (hCb0 : pCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    (hB_cb : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hΨM : v2ObsCodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    {rt blk envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pExec
     nbTbl pins np rsl ev csH declPtr tc : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env R_ad rest : Bag} {rawBase rawOuter : AllocMap}
    {H2 : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {ed : LkDecodeEnvData} {td mvTc : LkDecodeTcStateData} {decl : LkDecl}
    {Roots : BitVec 64 → Prop} {RoFrame F_extra : Mem 64 → Prop}
    {okVal : List Nat → Prop} {m3 : Mem 64} {Q3 : Post [i32]}
    (addrs : LkTcCallbackAddrs)
    (hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw)
    (hAdRo : SfV2AdOpsRoMatch ro pChk pES pIP pDE)
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hHooksNe : blk + 400#64 ≠ 0#64)
    (hopsNe : opsRaw ≠ 0#64) (hpChkNe : pChk ≠ 0#64) (hpESNe : pES ≠ 0#64) (hpDENe : pDE ≠ 0#64)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    (hGate : LkDeclStd3GateOk H2 ed decl)
    (hEnvEd : v2AlignEnvInv (H2, ext) envPtr ed)
    (hRef : LkEnvDataReflectsLkEnv H2 ed lkenv)
    (hEdBag : ∀ q, ed.bag q ≤ rest q)
    (hEdSlack : ed.es ≠ 0#64 → ext ed.es = some (allocCap (ed.cap.toNat * 32)))
    (hSup : SfSupportedDecl decl)
    (hDecl2 : LiveDeclIn H2 declPtr decl)
    (hRootDecl : Roots declPtr) (hDeclR : HeapReach H2 (rcSupp R_env) declPtr)
    (hRootsSub : ∀ q, Roots q → 0 < R_env q)
    (hEdAtM : ∃ R_ed,
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ ed.mem (H2, ext) envPtr ⋆ R_ed) m3)
    (hEdAtM_quot : decl = .quotDecl →
      ∃ F_mv_q : Mem 64 → Prop,
        v2EnvExtSplit ext envPtr ed
          (td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆
           lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
           lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
           sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_mv_q) ∧
        (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ ed.mem (H2, ext) envPtr ⋆
         (td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆
          lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
          lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
          sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_mv_q)) m3)
    (hRun : v2AdMvKissatRunMem ro rt blk envPtr ed.ver stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter
      ((if ed.cap = 0#64 then emp
        else region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32))
          (allocCap (ed.cap.toNat * 32) - ed.cap.toNat * 32)) ⋆
        sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)
      H2 ext ex mvEnv td mvTc 0#32 0#32 m3)
    (hMpzCl : LkMpzAllocClosedOn H2 (fun p => ∃ o, H2 p = some o))
    (hInv3 : SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3)
    (hOwn3 : SfScratchOwned (sfScratchOwn rt)
      [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m3)
    (hOk0Ax : ∀ av, decl = .axDecl av →
      okVal (List.replicate av.toConstantVal.levelParams.length 0))
    (hLvlB : LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal decl)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hNonEmpty : ∀ lps : List LkName, ∃ us, us.length = lps.length ∧ okVal us)
    {invH : (Nat → Nat) → LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hDet : ∀ {v1 v2 H1 H2' Fr1 Fr2 lps k1 k2 m p e1 e2},
      invH v1 H1 Fr1 .empty lps k1 m → invH v2 H2' Fr2 .empty lps k2 m →
      LiveExprIn H1 p e1 → LiveExprIn H2' p e2 → e1 = e2)
    (hCfgOf : ∀ (v : Nat → Nat),
      ∃ cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0),
        cfg.base.tc = tc ∧
        cfg.base.rt ≠ 0#64 ∧
        cfg.base.hooks = blk + 400#64 ∧
        TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
        TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) (sfTcCompiledExtEnv Ψ_tc) ∧
        TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) (sfTcCompiledExtEnv Ψ_tc))
    (hBridge :
      let den := sfOpsLkHeapDenFramedZone rt addrs opsRaw H2 Roots
        (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw (blk + 400#64)
          ctxRaw opsRaw RoFrame)
        [(40#64, ctxRaw), (216#64, stRaw)] env lkenv (lkDeclLevelParams decl)
      (∀ {lps : List LkName} {eE : LkExpr} {ePtr lpsPtr errPtr : BitVec 64} {m : Mem 64}
        {os : List (BitVec 64)} {Q : Post [i64]},
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denLps m lpsPtr lps → den.denExpr m ePtr eE →
      Ψ_ad addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
        (addrs.tcCtx, envPtr, 1#32, ePtr, lpsPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∃ H S Fr k,
        (∀ us, us.length = lps.length → okVal us →
          k ≤ 128 ∧ invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
        LiveFootprint H S ∧ S ePtr ∧ LiveExprIn H ePtr eE ∧ LiveLpsIn H lpsPtr lps ∧
        (∀ us, us.length = lps.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty eE) ∧
        ∀ (P : (Nat → Nat) → Post [i64]),
          (∀ us, us.length = lps.length → okVal us →
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)
              "lk_tc_check" [i64, i64, i64] [i64] (tc, ePtr, lpsPtr, ()) m
              (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
          Ψ_ad addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
            (addrs.tcCtx, envPtr, 1#32, ePtr, lpsPtr, errPtr, ()) m
            (fun (raw, ()) m1 =>
              Q (raw, ()) m1 ∧
              ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → raw ≠ 0#64 →
                (∀ us, us.length = lps.length → okVal us →
                  P (fun i => us.getD i 0) (raw, ()) m1) ∧
                (∀ H' rE r', BorrowStepH S H H' → LiveExprIn H' raw rE →
                  TrExprS env lkenv lps .empty rE r' → den.denVExpr m1 raw r') ∧
                den.denEnv m1 envPtr lkenv ∧ den.denOwn m1 envPtr lkenv (raw :: os) ∧
                (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
                (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
            (fun _ _ _ _ => False)) ∧
     (∀ {lps : List LkName} {eE : LkExpr} {sortE' : VExpr}
        {sortEPtr tyPtr errPtr : BitVec 64} {m : Mem 64}
        {os : List (BitVec 64)} {Q : Post [i64]},
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denVExpr m sortEPtr sortE' → den.denExpr m tyPtr eE →
      Ψ_ad addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64]
        (addrs.tcCtx, envPtr, 1#32, sortEPtr, tyPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∃ H S Fr k sE,
        (∀ us, us.length = lps.length → okVal us →
          k ≤ 128 ∧ invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
        LiveFootprint H S ∧ S sortEPtr ∧ (tyPtr = 0#64 ∨ S tyPtr) ∧
        LiveExprIn H sortEPtr sE ∧ lkExprLC sE ∧ TrExprS env lkenv lps .empty sE sortE' ∧
        (∀ us, us.length = lps.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty sE) ∧
        ∀ (P : (Nat → Nat) → Post [i64]),
          (∀ us, us.length = lps.length → okVal us →
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)
              "lk_tc_ensure_sort" [i64, i64, i64] [i64] (tc, sortEPtr, tyPtr, ()) m
              (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
          Ψ_ad addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64]
            (addrs.tcCtx, envPtr, 1#32, sortEPtr, tyPtr, errPtr, ()) m
            (fun (raw, ()) m1 =>
              Q (raw, ()) m1 ∧
              ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → raw ≠ 0#64 →
                (∀ us, us.length = lps.length → okVal us →
                  P (fun i => us.getD i 0) (raw, ()) m1) ∧
                (∀ H' uE u', BorrowStepH S H H' → LiveExprIn H' raw (.sort uE) →
                  lkLevelToVLevel lps uE = some u' → den.denVExpr m1 raw (.sort u')) ∧
                den.denEnv m1 envPtr lkenv ∧ den.denOwn m1 envPtr lkenv (raw :: os) ∧
                (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
                (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
            (fun _ _ _ _ => False)) ∧
     (∀ {lps : List LkName} {tyE : LkExpr} {tyPtr errPtr : BitVec 64} {m : Mem 64} {Q : Post [i32]},
      den.denEnv m envPtr lkenv → den.denExpr m tyPtr tyE →
      Ψ_ad addrs.isPropFn [i64, i64, i32, i64, i64] [i32]
        (addrs.tcCtx, envPtr, 1#32, tyPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∃ H S Fr k,
        (∀ us, us.length = lps.length → okVal us →
          k ≤ 128 ∧ invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
        LiveFootprint H S ∧ S tyPtr ∧ LiveExprIn H tyPtr tyE ∧
        (∀ us, us.length = lps.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty tyE) ∧
        ∀ (P : (Nat → Nat) → Post [i32]),
          (∀ us, us.length = lps.length → okVal us →
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)
              "lk_tc_is_prop" [i64, i64] [i32] (tc, tyPtr, ()) m
              (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
          Ψ_ad addrs.isPropFn [i64, i64, i32, i64, i64] [i32]
            (addrs.tcCtx, envPtr, 1#32, tyPtr, errPtr, ()) m
            (fun (r, ()) m1 =>
              Q (r, ()) m1 ∧
              ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → r ≠ 0#32 →
                (∀ us, us.length = lps.length → okVal us →
                  P (fun i => us.getD i 0) (1#32, ()) m1) ∧
                den.denEnv m1 envPtr lkenv ∧
                (∀ p e, den.denExpr m p e → den.denExpr m1 p e)))
            (fun _ _ _ _ => False)) ∧
     (∀ {lps : List LkName} {t' s' : VExpr} {tPtr sPtr errPtr : BitVec 64}
        {m : Mem 64} {os : List (BitVec 64)} {Q : Post [i32]},
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denVExpr m tPtr t' → den.denVExpr m sPtr s' →
      Ψ_ad addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
        (addrs.tcCtx, envPtr, 1#32, tPtr, sPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∃ H S Fr k tE sE,
        (∀ us, us.length = lps.length → okVal us →
          k ≤ 128 ∧ invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
        LiveFootprint H S ∧ S tPtr ∧ S sPtr ∧
        LiveExprIn H tPtr tE ∧ LiveExprIn H sPtr sE ∧ lkExprLC tE ∧ lkExprLC sE ∧
        TrExprS env lkenv lps .empty tE t' ∧ TrExprS env lkenv lps .empty sE s' ∧
        (∀ us, us.length = lps.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty tE ∧
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty sE) ∧
        ∀ (P : (Nat → Nat) → Post [i32]),
          (∀ us, us.length = lps.length → okVal us →
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)
              "lk_tc_is_def_eq" [i64, i64, i64] [i32] (tc, tPtr, sPtr, ()) m
              (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
          Ψ_ad addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
            (addrs.tcCtx, envPtr, 1#32, tPtr, sPtr, errPtr, ()) m
            (fun (r, ()) m1 =>
              Q (r, ()) m1 ∧
              ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → r ≠ 0#32 →
                (∀ us, us.length = lps.length → okVal us →
                  P (fun i => us.getD i 0) (1#32, ()) m1) ∧
                den.denEnv m1 envPtr lkenv ∧ den.denOwn m1 envPtr lkenv os ∧
                (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
            (fun _ _ _ _ => False)))
    (hPre3 : lkCps (lkEnvAddDeclExtSpec Ψ_ad lkExprCheckStructuralSafeSpec
        lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
      (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) Q3 m3) :
    let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw
      (blk + 400#64) ctxRaw opsRaw RoFrame
    foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 =>
        Q3 (rc, ()) m4 ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧
            env.LE env' ∧
            LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
            SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
              region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
      (fun _ _ _ _ => False) := by
  have h5 := UnivV2CapstoneSoundStepCore.sfV2Capstone_preDeclHooks_has_all5 ro Ψ_ad hxb hL1
    hShortNm hGd hΨM hΨA hM0 hA0
  have hDis := (sfV2KissatMv_hAdSound_nonInd_discharged deps api hL2Sub (Frame := Frame) (C := C)
    (symIdx := symIdx) Ψexec Ψ_in Ψ_tc Ψ1b ro Ψ_ad Γbase hnd hxb hΨm hL1 hL1Le hΨtcM hΨtcLe
    hΨ1bLe hxbB hΨinM hΓ₀ hΨNb hIp hTg hGt hGdB hNu hSl hSc hNe hS3 hPi hFp hClr hMal hFree hInit
    hTd hChk hDeq hCkM hDqM hInc hDec hNat hNil hApp hMc hMkLit hCb0 hCbBind hB hB_cb hShortNm hGd
    hΨM hΨA hM0 hA0 addrs hAddrs hAdRo hΨAd hHooksNe hopsNe hpChkNe hpESNe hpDENe hNotInd hGate
    hEnvEd hRef hEdBag hEdSlack hSup hDecl2 hRootDecl hDeclR hRootsSub hEdAtM hEdAtM_quot hRun
    hMpzCl hInv3 hOwn3 hOk0Ax hLvlB hmE hNonEmpty hDet hCfgOf hBridge hPre3).1
  exact h5.2.2.2.2.2.1 _ _ _ _ _ _ _ _ (fun (rc, ()) m4 ⟨hQ, hS⟩ => ⟨hQ, fun h0 => by
    obtain ⟨b1, b2, oc', lk', e', H4, F4, h1, h2, h3, h4, _, _, h5', h6, h7⟩ := hS h0
    exact ⟨b1, b2, oc', lk', e', H4, F4, h1, h2, h3, h4, h5', h6, h7⟩⟩) hDis

end

#assert_std3 sfV2KissatMv_hAdSound_nonInd_discharged
#assert_std3 sfV2KissatMv_hAdSound_nonInd_discharged_std3

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatMvNonIndSound
