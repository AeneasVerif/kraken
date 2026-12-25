/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage13SemProps
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundPlain
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatMvNonIndSound
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Stage-1/3 Semantic Close — Aligned Two-Zone Inductive `hAdSound` (Plain & Live Mode-V)
(`SingleFile/UnivV2IndObsStage13SemZone`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **Declaration-Containment `.inductDecl` `lk_env_add_decl` Closure
   (`sfV2Align_addDecl_ind_sound_declContains`):**
   walks `foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"` on `.inductDecl` across
   ARBITRARY `hooks` (`0#64` Plain AND `blk + 400#64 ≠ 0#64` Live Mode-V!), eliminating the
   `mW` re-quantification via exact singleton-cell framing (`mW = m3`) and delivering
   `LkEnvContainsDecl lkenv' (.inductDecl ...) ∧ VEnvContainsDecl env' (.inductDecl ...)` via
   `sfV2Capstone_indExtract_to_wfStd3_declContains`.
2. **Concrete Two-Zone → `V2IndObsEntryInv` Bridges:**
   - `sfV2Plain_align_to_indEntryInv`: lifts concrete aligned Plain two-zone
     `v2AdPlainAlignRunMem` (`hooks = 0#64`) into `V2IndObsEntryInv` (including
     `V2IndObsEnvTableAligned`!).
   - `sfV2KissatMv_align_to_indEntryInv`: lifts the unpacked concrete aligned LIVE Kissat Mode-V
     two-zone components (`hooks = blk + 400#64 ≠ 0#64`!, used by `UnivV2IndObsStage13SemTop`'s
     `sfV2KissatMv_hAdSound_all5_declContains` after unpacking `v2AdMvKissatRunMem`) into
     `V2IndObsEntryInv`!
3. **Aligned Two-Zone Inductive `hAdSound` with Declaration Containment (BOTH Plain & LIVE
   Kissat Mode-V!):**
   - `sfV2Plain_hAdSound_ind_declContains`: connects
     `v2Obs_ad_add_inductive_extract_fullyClosed_declContains` +
     `sfV2Capstone_indExtract_to_wfStd3_declContains` + `sfV2Align_addDecl_ind_sound_declContains`
     on aligned Plain two-zone state (`hooks = 0#64`).
   - `sfV2KissatMv_hAdSound_ind_declContains`: connects
     `v2Obs_ad_add_inductive_extract_fullyClosed_declContains` +
     `sfV2Capstone_indExtract_to_wfStd3_declContains` + `sfV2Align_addDecl_ind_sound_declContains`
     on aligned LIVE Kissat Mode-V two-zone state (`hooks = blk + 400#64 ≠ 0#64`!), paired with
     live 12-pin `mv_kissat_cic` `lk_tc_accel_dispatch` soundness!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage13SemZone

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.AddDecl Env.AddDeclProofs
open Env.DeclCicBridge Env.InductiveCicBridge
open Env.QuotProofs (SpecMono lkCps)
open Env.Std3CleanCacheWp (lkEnvConstProofFastpathSpec)
open TypeChecker.Spec TypeChecker.EngineProofs
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open Spec.TcEnvMetaCastInv
open Accel.Hook.Spec
open Kernel KernelV2 SimpleInductV2 Wp Wp2 WpDecode KissatWitness
open FullWpCanon FullWpDecode FullWpL1Env FullWpL1Env2 FullWpL1Check FullWpL2Api FullWpL3Plain
open NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase
open UnivArenaDriverWpBase (sfScratchOwn sfScratchPad sfTcStateInitMem lkEnvFullMem_to_region64_d2)
open UnivArenaDriverWpModeV (lkSfVerifyEnvPinnedRealSpec)
open UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeEnvBase UnivDeclStepTotalSafeAddDeclBase
open UnivAddDeclLeafTotalSafeBase (lkHeapObj_hdr_sep liveCtor_extract_lt)
open UnivAddDeclLeafTotalSafeStructBase (lkExprCheckStructuralSafeSpec)
open UnivLeafUpdQuotSafeUpd (lkEnvUpdateCleanSingleSafeSpec)
open UnivLeafQuotSafeCore (lkEnvAddQuotSafeSpec)
open UnivAddDeclIndWpBase (SfScratchOwned SfLiveEnvCore)
open UnivAddDeclIndWp (SfDeclStepExtFrame)
open UnivTcCicEnvWpBase (lkNatPairCompat_of_liveHeapInv)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_to_liveHeapInv)
open UnivTcCicEnvWpCtors
  (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec lkExprMkConstExtSpec)
open UnivTcCicUnifiedWpBase (SfUnifiedTcCfg)
open UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull)
open UnivTcWhnfDeepWpInstBase (LkHeapMpzBoundWf)
open UnivTcDefEqStructWpBase (vLCtxFreshFVar)
open UnivTcTotalTermBase (LiveLctxChainMemSafe)
open UnivSafeSnapTcTotalBase (lkDecodeTcToSfCaches sfSafeTcInv_to_sfTcCaches)
open UnivTcZeroAlgBase (sfFullCompiledTcEnv)
open UnivTcCbUnifiedBase (sfMasterTcCbClosedEnv)
open UnivTcFullCicBase UnivTcFullCicCic UnivTcFullCicCic2 UnivTcFullCicCic3 UnivTcFullCicCastEnv
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcBudgetStepSoundLift (sfTcCompiledExtEnv)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivMpzBoundLeReach (lkHeapMaskTwoZone)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivGEnvIndBase (GEnvIndState)
open UnivSingleFileDeclLoop (SfDeclLoopInvCastB)
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugRo3 UnivV2AccelTcPlugStd3
open UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2PinRoDecode UnivV2PinDynSem UnivV2PinDynCb UnivV2PinDynTop UnivV2PinDynKissat
open UnivV2PinFullLink (kwPinSpecs_noMData_and_not_refl lkEnvPinsMatch_to_lkSfEnvPassesPins)
open UnivV2Std3GateWpBase UnivV2Std3GateWpTop
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundTop UnivV2SimpleIndExtractTop
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignTcInv)
open UnivV2LoopAlignPostLeavesUnsync (v2AdPlainAlignRunMem)
open UnivV2IndObsBase UnivV2IndObsStage3Base UnivV2IndObsStage3TeleBase UnivV2IndObsStage4
open UnivV2IndObsDischargeL1 (v2Obs_vLevelOfNat)
open UnivV2IndObsCalleesCloseEnv
open UnivV2IndObsFinalCloseBuildMinorStage (V2ObsBuildMinorFieldBridge)
open UnivV2IndObsFinalCloseTcBridge
open UnivV2CapstoneSoundStepBase (lkSfV2AdPostPreDeclHooks)
open UnivV2CapstoneSoundStepCore (sfV2Capstone_preDeclHooks_has_all5)
open UnivV2SoundStepLeafCloseAddDeclBase (v2PreDeclHooks_has_addDecl_real)
open UnivV2QuotAndNonIndSoundDeclContains (LkEnvContainsDecl VEnvContainsDecl)
open UnivV2KissatSoundCbRecog UnivV2KissatSoundCbExec UnivV2KissatSoundCb
open UnivV2KissatSoundCbLive (SfV2KissatLiveTcStateAt sfV2Kissat_tcAccelDispatch_live_sound)
open UnivV2IndObsStage13SemTc
open UnivV2IndObsStage13SemProps
open scoped LeanQbe.T.FC

attribute [local irreducible] UnivArenaSnapWpBase.sfL1WpEnv sfCanonΓL1 lkSfV2AdPostPreDeclHooks

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsStage13SemZone leaked arch imports: {arch.toList}"

private theorem sz_cell_sing {t : Ty} {a : BitVec 64} {v : Val t} {m1 m2 : Mem 64}
    (h1 : cell (t := t) a v m1) (h2 : cell (t := t) a v m2) : m1 = m2 :=
  h1.symm.trans h2

private theorem sz_sep_sing {A B : Mem 64 → Prop}
    (hA : ∀ m1 m2, A m1 → A m2 → m1 = m2) (hB : ∀ m1 m2, B m1 → B m2 → m1 = m2) :
    ∀ m1 m2, (A ⋆ B) m1 → (A ⋆ B) m2 → m1 = m2 := by
  intro m1 m2 h1 h2
  obtain ⟨a1, b1, hu1, _, ha1, hb1⟩ := sep_iff.mp h1
  obtain ⟨a2, b2, hu2, _, ha2, hb2⟩ := sep_iff.mp h2
  rw [← hu1, ← hu2, hA _ _ ha1 ha2, hB _ _ hb1 hb2]

private theorem sz_tcCacheBufs_framed {H : LkHeapMap} {ext : AllocMap}
    {stRaw rt pool envRaw : BitVec 64} {td : LkDecodeTcStateData}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td) :
    LkExtFramed (v2TcCacheBufs td) (td.mem (H, ext) stRaw rt pool envRaw) := by
  intro q c hq mT hmT
  obtain ⟨hCsWf, hBufEq, _, hmCs⟩ := sfSafeTcInv_to_sfTcCaches hTc hmT
  have hq' : (lkDecodeTcToSfCaches td).bufLive q = some c := by rw [hBufEq]; exact hq
  exact sep_mem_of_left (by fperm hmCs : ((lkDecodeTcToSfCaches td).mem stRaw ⋆ _) mT)
    fun _ hC => UnivTcTotalTermBase.sfMemSafeCachesWf_extFramed (st := stRaw) hCsWf q c hq' _ hC

private theorem sz_envData_mem_base {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {mE : Mem 64} (hm : ed.mem (H, ext) envRaw mE) : envRaw ∈ mE := by
  unfold LkDecodeEnvData.mem at hm; by_cases hes : ed.es = 0#64
  · rw [ite_eq_left hes] at hm
    exact region_mem_base (by decide) (lkEnvFullMem_to_region64_d2 hm.2.2)
  · rw [ite_eq_right hes] at hm
    cases htk : ed.tokEs with
    | none => rw [htk] at hm; exact False.elim hm
    | some _ =>
      rw [htk] at hm
      exact sep_mem_of_left (by fperm hm.2.2 :
        (lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen ⋆ _)
        mE) fun _ hf => region_mem_base (by decide) (lkEnvFullMem_to_region64_d2 hf)

private theorem sz_envData_mem_es {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {mE : Mem 64} (hes : ed.es ≠ 0#64) (hm : ed.mem (H, ext) envRaw mE) :
    ed.es ∈ mE := by
  unfold LkDecodeEnvData.mem at hm; rw [ite_eq_right hes] at hm
  cases htk : ed.tokEs with
  | none => rw [htk] at hm; exact False.elim hm
  | some aSz =>
    rw [htk] at hm; rcases hm with ⟨hslen, hlv, hsp⟩
    have hS : ((lkEnvSlots ed.es ed.slots ⋆
        lkDecodeModel.rawSlack ed.es (ed.cap.toNat * 32) aSz) ⋆
        lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen) mE := by
      fperm hsp
    refine sep_mem_of_left hS fun _ hA => ?_
    have hreg := sep_mono (P := lkEnvSlots ed.es ed.slots) (fun _ hs => by
      have hle := hlv.2.2.1; have hnw := hlv.2.2.2.2
      have hr := lkEnvSlots_to_region ed.es ed.slots (by omega) hs
      rwa [hslen] at hr) hA
    exact lkDecodeRawLive_region_mem_base hlv hreg

private theorem sz_extFramed_of_split {H : LkHeapMap} {ext : AllocMap}
    {rt stRaw envRaw : BitVec 64} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {F : Mem 64 → Prop} (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hSp : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td F) :
    LkExtFramed ext (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F) := by
  intro q c hqc mAll hmAll
  rcases hSp q c hqc with ⟨h0, _⟩ | rfl | rfl | ⟨hes, rfl⟩ | hBuf | hInF
  · exact absurd rfl h0
  · exact sep_mem_of_left (by fperm hmAll :
      (td.mem (H, ext) q rt 0#64 envRaw ⋆ (ed.mem (H, ext) envRaw ⋆ F)) mAll)
      fun _ hT => td.mem_base hT
  · exact sep_mem_of_left (by fperm hmAll :
      (ed.mem (H, ext) q ⋆ (td.mem (H, ext) stRaw rt 0#64 q ⋆ F)) mAll)
      fun _ hE => sz_envData_mem_base hE
  · exact sep_mem_of_left (by fperm hmAll :
      (ed.mem (H, ext) envRaw ⋆ (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ F)) mAll)
      fun _ hE => sz_envData_mem_es hes hE
  · exact sep_mem_of_left (by fperm hmAll :
      (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ (ed.mem (H, ext) envRaw ⋆ F)) mAll)
      fun _ hT => sz_tcCacheBufs_framed hTc q c hBuf _ hT
  · exact sep_mem_of_left (by fperm hmAll :
      (F ⋆ (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ ed.mem (H, ext) envRaw)) mAll) hInF

/-! ## 1. Declaration-Containment `.inductDecl` `lk_env_add_decl` Closure (Arbitrary `hooks`) -/

public section

/-- **Declaration-Containment `.inductDecl` `hAdSound` Closure
(`sfV2Align_addDecl_ind_sound_declContains`):**
walks `foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"` on `.inductDecl` into
`lean__add_decl_tc_add_inductive` → `Ψ pAI` (`lk_sf_v2_ad_add_inductive`) for ARBITRARY `hooks`
(`0#64` Plain OR `blk + 400#64 ≠ 0#64` Live Mode-V!), fixing `mW = m3` via singleton-cell framing
and plugging `sfV2Capstone_indExtract_to_wfStd3_declContains` to deliver `WFStd3CastB ∧
TrEnvCastB ∧ EnvFreshAligned ∧ env.LE env' ∧ LkEnvContainsDecl lkenv' (.inductDecl ...) ∧
VEnvContainsDecl env' (.inductDecl ...)`! -/
theorem sfV2Align_addDecl_ind_sound_declContains (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hΨM : v2ObsCodeSpecMono Ψ) (hΨA : v2ObsCodeSpecAll Ψ)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    {rt envPtr stRaw hooks : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H2 : LkHeapMap}
    {declPtr ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    {Roots : BitVec 64 → Prop} {RoFrame F2 : Mem 64 → Prop}
    {m3 : Mem 64} {Q3 : Post [i32]}
    (hDecl2 : LiveDeclIn H2 declPtr (.inductDecl lps np tys isU))
    (hInv3 : SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3)
    (hm3 : (LkLiveHeapInvCore rt H2 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      lkEnvLiveMem H2 envPtr lkenv ⋆
      SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks ctxRaw opsRaw
        RoFrame ⋆ F2) m3)
    (hIndCb :
      Ψ pAI [i64, i64, i64, i64, i64, i64] [i32]
        (ctxRaw, rt, 0#64, envPtr, declPtr, opsRaw + 48#64, ()) m3
        (fun (rc, ()) m4 =>
          ∃ (eb : BitVec 32) (Re : Mem 64 → Prop),
            (cell (t := i32) (opsRaw + 48#64) eb ⋆ Re) m4 ∧
            (rc = 0#32 → eb = 0#32 →
              ∃ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv)
                (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
                v2IndExtractOutcome.{10} (fun k => k ≤ 8) budSub bud env oc vd okInd lkenv' ∧
                ((vd.largeElim = true → vd.CanLargeElim) ∧
                 (vd.CanLargeElim → vd.largeElim = true)) ∧
                (∀ it ∈ tys, ∃ vit ∈ vd.types,
                  vit.name = lkNameToVName it.name ∧
                  ∀ c ∈ it.ctors, ∃ vc ∈ vit.ctors, vc.name = lkNameToVName c.name) ∧
                LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
                SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
                (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
                  region opsRaw 56 ⋆
                  SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks
                    ctxRaw opsRaw RoFrame ⋆ F4) m4))
        (fun _ _ _ _ => False))
    (hPre3 : lkCps (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
        lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
      (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) Q3 m3) :
    let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks
      ctxRaw opsRaw RoFrame
    foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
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
            LkEnvContainsDecl lkenv' (.inductDecl lps np tys isU) ∧
            VEnvContainsDecl env' (.inductDecl lps np tys isU) ∧
            LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
            SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
              region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
      (fun _ _ _ _ => False) := by
  intro ExtFrame
  have h5 := sfV2Capstone_preDeclHooks_has_all5 ro Ψ hxb hL1 hShortNm hGd hΨM hΨA hM0 hA0
  have hHasExt := h5.2.2.2.2.1
  have hMonoDH := h5.2.2.2.2.2.1
  have hConjDH : v2ObsEnvConj (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks) := h5.2.2.2.2.2.2
  have hCall1 := hHasExt (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3 Q3
    (fun _ _ _ _ => False) hPre3
  have hCall2 : foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 =>
        rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧
            env.LE env' ∧
            LkEnvContainsDecl lkenv' (.inductDecl lps np tys isU) ∧
            VEnvContainsDecl env' (.inductDecl lps np tys isU) ∧
            LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
            SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
              region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4)
      (fun _ _ _ _ => False) := by
    refine v2PreDeclHooks_has_addDecl_real ro Ψ hxb hΨm hL1 (S_quot := fun _ _ _ _ => False)
      (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ h => False.elim h)
      _ m3 _ (fun _ _ _ _ => False) ?_
    dsimp only [lkCWrapVoidSpec, lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec, lkCps]
    by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64
    · rw [ite_eq_left h0]; intro h; exact absurd h (by decide)
    rw [ite_eq_right h0]
    rcases hDecl2 with ⟨_, _, _, hcD, _, _, _⟩
    obtain ⟨_, _, oD, hoD, htD, _, _⟩ := liveCtor_extract_lt hcD
    obtain ⟨Fobj, hFobj⟩ := lkLiveHeapInv_obj_sep hInv3.2.2.2.2.1 hoD
    obtain ⟨FhD, hFhD⟩ := lkHeapObj_hdr_sep hFobj
    dsimp only [lkObjTagSpec]; rw [hcD.2.1]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨oD.hdr, FhD, hFhD, ?_⟩
    have htag6 : oD.hdr.tag.setWidth 32 = 6#32 := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, htD]; rfl
    rw [htag6]
    simp only [show (6#32 : BitVec 32) ≠ 4#32 by decide, show (6#32 : BitVec 32) ≠ 0#32 by decide,
      show (6#32 : BitVec 32) ≠ 1#32 by decide, show (6#32 : BitVec 32) ≠ 2#32 by decide,
      show (6#32 : BitVec 32) ≠ 3#32 by decide, show (6#32 : BitVec 32) ≠ 5#32 by decide,
      ↓reduceIte]
    dsimp only [lkTcAddInductiveSpec]
    by_cases hops : opsRaw = 0#64
    · rw [ite_eq_left hops]; intro h; exact absurd h (by decide)
    rw [ite_eq_right hops]
    unfold lkAddDeclTcOpsMem at hm3
    refine ⟨pAI, _, by fperm hm3, ?_⟩
    by_cases hp0 : pAI = 0#64
    · rw [ite_eq_left hp0]; intro h; exact absurd h (by decide)
    rw [ite_eq_right hp0]
    let P3 : Mem 64 → Prop :=
      cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 48#64) 0#32
    have hSpP3 : (P3 ⋆ (cell64 (opsRaw + 32#64) pAI ⋆ LkLiveHeapInvCore rt H2 ⋆
        cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
        cell64 (opsRaw + 24#64) pDE ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆
        lkEnvLiveMem H2 envPtr lkenv ⋆ ExtFrame ⋆ F2)) m3 := by
      dsimp only [P3, ExtFrame]; fperm hm3
    obtain ⟨mP, mRest, huP, hdP, hmP, _⟩ := sep_iff.mp hSpP3
    have hm3Eq : (cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 48#64) 0#32 ⋆
        Eq mRest) m3 := by
      have t : (P3 ⋆ Eq mRest) m3 := sep_iff.mpr ⟨mP, mRest, huP, hdP, hmP, rfl⟩
      dsimp only [P3] at t; fperm t
    refine ⟨ctxRaw, 0#32, Eq mRest, hm3Eq, fun mW hmW => ?_⟩
    have hmWeq : mW = m3 := by
      have hmW' : (P3 ⋆ Eq mRest) mW := by dsimp only [P3]; fperm hmW
      obtain ⟨mP', mR', hu', _, hmP', hmR'⟩ := sep_iff.mp hmW'
      subst hmR'
      have hPe : mP' = mP := by
        dsimp only [P3, cell64] at hmP' hmP
        exact sz_sep_sing (fun _ _ h1 h2 => h1.symm.trans h2) (fun _ _ => sz_cell_sing)
          mP' mP hmP' hmP
      rw [← hu', hPe, huP]
    subst hmWeq
    refine hΨm _ _ _ _ _ _ _ hIndCb ?_
    rintro ⟨rc, ⟨⟩⟩ m4 ⟨eb, Re, hme, hOk⟩
    by_cases hrc : rc ≠ 0#32
    · rw [ite_eq_left hrc]; intro h; exact absurd h hrc
    rw [ite_eq_right hrc]; have hrc0 : rc = 0#32 := Classical.not_not.mp hrc; subst hrc0
    refine ⟨eb, Re, hme, ?_⟩
    by_cases heb : eb ≠ 0#32
    · rw [ite_eq_left heb]; intro h; exact absurd h heb
    rw [ite_eq_right heb]; have heb0 : eb = 0#32 := Classical.not_not.mp heb; subst heb0
    intro _
    obtain ⟨vd, okInd, lkenv', H4, F4, hOut, hRep, hMatch, hLe24, hOwn4, hCore4⟩ := hOk rfl rfl
    obtain ⟨budSub', bud', oc', env', hwf', htr', hal', hle', hLkC, hVC⟩ :=
      sfV2Capstone_indExtract_to_wfStd3_declContains hOut hRep hMatch
    exact ⟨budSub', bud', oc', lkenv', env', H4, F4, hwf', htr', hal', hle', hLkC, hVC, hLe24,
      hOwn4, hCore4⟩
  exact hMonoDH _ _ _ _ _ _ _ _ (fun _ _ h => h) (hConjDH hCall1 hCall2)

end

/-! ## 2. Concrete Two-Zone → `V2IndObsEntryInv` Bridges (Plain & Live Kissat Mode-V) -/

private theorem sz_align_envTableAligned {rt envPtr : BitVec 64} {H2 : LkHeapMap} {ext : AllocMap}
    {R : Bag} {ed : LkDecodeEnvData} {lkenv : LkEnv} {F : Mem 64 → Prop} {m : Mem 64}
    (hEnv : sfSafeEnvInv (H2, ext) envPtr ed)
    (hRef : LkEnvDataReflectsLkEnv H2 ed lkenv)
    (hInv : v2HeapInv H2 (bagAdd ed.bag R))
    (hCmp : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ s ∈ ed.slots, (s.state &&& 3#64) = 1#64 ∧ LiveNameIn H2 s.name nm)
    (hm : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ ed.mem (H2, ext) envPtr ⋆ F) m) :
    V2IndObsEnvTableAligned m ed lkenv := by
  refine (v2Obs_envTableAligned_iff_mem hEnv hInv hm).mpr fun nm => ⟨?_, ?_⟩
  · rintro ⟨s, hs, hu, hnm⟩
    have hes : ed.es ≠ 0#64 := fun h0 => by rw [(hEnv.2.1 h0).2.2.2.1] at hs; cases hs
    obtain ⟨nm0, ci0, hnm0, _, hci0, hcn0⟩ :=
      (hEnv.2.2 hes).2.2.2.2.2.2.2.2.2.2.1 s hs hu
    have hEq := liveNameIn_func hInv.1.1 hnm0 hnm
    subst hEq
    have hf := hRef nm0 ci0 ⟨s, hs, hu, hnm0, hci0, hcn0⟩
    rw [hf]; rfl
  · intro hSome
    obtain ⟨ci, hf⟩ := Option.isSome_iff_exists.mp hSome
    exact hCmp nm ci hf

private theorem sz_liveDecl_ind_ne0 {H : LkHeapMap} {declPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    (hDecl : LiveDeclIn H declPtr (.inductDecl lps np tys isU)) : declPtr ≠ 0#64 := by
  rcases hDecl with ⟨_, _, _, hc, _, _, _⟩; exact hc.1

private theorem sz_zone_slots_cmp {rt envPtr : BitVec 64} {lkenv : LkEnv} {H2 : LkHeapMap}
    {ext0 : AllocMap} {ed : LkDecodeEnvData} {m3 : Mem 64}
    (hEnv : sfSafeEnvInv (H2, ext0) envPtr ed)
    (hEdM : ∃ R_ed, (ed.mem (H2, ext0) envPtr ⋆ R_ed) m3)
    (hCore : ∃ F_l, (LkLiveHeapInvCore rt H2 ⋆ lkEnvLiveMem H2 envPtr lkenv ⋆ F_l) m3) :
    ∀ nm ci, lkenv.find? nm = some ci →
      ∃ s ∈ ed.slots, (s.state &&& 3#64) = 1#64 ∧ LiveNameIn H2 s.name nm := by
  obtain ⟨R_ed, hmEd⟩ := hEdM
  obtain ⟨F_l, hmL⟩ := hCore
  obtain ⟨mEL, mPL, huL, hdL, ⟨_, es', cap', len', tomb', ver', upGen', qi', tl', slots',
    _, _, hsl', _, _, hcmp', hmEL⟩, _⟩ := sep_iff.mp (by fperm hmL :
      (lkEnvLiveMem H2 envPtr lkenv ⋆ (LkLiveHeapInvCore rt H2 ⋆ F_l)) m3)
  have hZAt : (lkEnvFullMem envPtr es' cap' len' tomb' qi' tl' ver' 0#64 upGen' ⋆
      (if cap' = 0#64 then emp else lkEnvEntriesMem es' slots') ⋆ Eq mPL) m3 := by
    have t := sep_iff.mpr ⟨mEL, mPL, huL, hdL, hmEL, rfl⟩; unfold lkEnvFullMem; fperm t
  obtain ⟨mED, mRD, huD, hdD, hED, hRD⟩ := sep_iff.mp hmEd
  have hFullD : ∃ RF, (lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs ed.qi ed.tl
      ed.ver 0#64 ed.upGen ⋆
      (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆ RF) m3 := by
    unfold LkDecodeEnvData.mem at hED; by_cases hes : ed.es = 0#64
    · rw [ite_eq_left hes] at hED
      have hc0 : ed.cap = 0#64 := (hEnv.2.1 hes).1
      rw [ite_eq_left hc0, sep_emp, hes]
      exact ⟨_, sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, hRD⟩⟩
    · rw [ite_eq_right hes, (hEnv.2.2 hes).2.2.2.2.2.1] at hED
      have hcne : ed.cap ≠ 0#64 := fun hc0 => by
        have := (hEnv.2.2 hes).1; rw [hc0] at this; simp at this
      rw [ite_eq_right hcne]
      have t := sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, hRD⟩
      exact ⟨_, by fperm t⟩
  obtain ⟨RF, hRF⟩ := hFullD
  have eq64 : ∀ {a v1 v2} {P1 P2 : Mem 64 → Prop},
      (cell64 a v1 ⋆ P1) m3 → (cell64 a v2 ⋆ P2) m3 → v1 = v2 := fun ha hb =>
    Option.some.inj ((loadVal_cell64 ha).symm.trans (loadVal_cell64 hb))
  have hesEq : ed.es = es' := by
    unfold lkEnvFullMem lkEnvStructMem at hRF hZAt
    exact eq64 (by fperm hRF) (by fperm hZAt)
  have hcapEq : ed.cap = cap' := by
    unfold lkEnvFullMem lkEnvStructMem at hRF hZAt
    exact eq64 (by fperm hRF) (by fperm hZAt)
  subst hesEq; subst hcapEq
  have hSlLen : ed.slots.length = ed.cap.toNat := by
    by_cases hes : ed.es = 0#64
    · rw [(hEnv.2.1 hes).1, (hEnv.2.1 hes).2.2.2.1]; rfl
    · exact (hEnv.2.2 hes).2.2.2.2.2.2.1
  have hSlEq : slots' = ed.slots.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩ := by
    by_cases hc0 : ed.cap = 0#64
    · have hes0 : ed.es = 0#64 := Classical.byContradiction fun hne => by
        have := (hEnv.2.2 hne).1; rw [hc0] at this; simp at this
      rw [List.eq_nil_of_length_eq_zero (l := slots') (by rw [hsl', hc0]; rfl),
        (hEnv.2.1 hes0).2.2.2.1]; rfl
    · rw [ite_eq_right hc0] at hRF hZAt
      have go : ∀ {base : BitVec 64} {s1 : List LkEnvSlot} {s2 : List LkEnvEntryVal}
          {R1 R2 : Mem 64 → Prop}, s1.length = s2.length →
          (lkEnvSlots base s1 ⋆ R1) m3 → (lkEnvEntriesMem base s2 ⋆ R2) m3 →
          s2 = s1.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩ := by
        intro base s1; induction s1 generalizing base with
        | nil => intro s2 _ _ hl _ _; cases s2 <;> simp at hl ⊢
        | cons a as ih =>
          intro s2 R1 R2 hl h1 h2; cases s2 with
          | nil => simp at hl
          | cons b bs =>
            simp only [lkEnvSlots, lkEnvEntriesMem] at h1 h2
            rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
            unfold LkEnvSlot.atPtr at h1; unfold LkEnvEntryVal.atPtr at h2
            have e0 : b0 = a0 := eq64 (by fperm h2) (by fperm h1)
            have e1 : b1 = a1 := eq64 (by fperm h2) (by fperm h1)
            have e2 : b2 = a2 := eq64 (by fperm h2) (by fperm h1)
            have e3 : b3 = a3 := eq64 (by fperm h2) (by fperm h1)
            subst e0 e1 e2 e3
            exact congrArg _ (ih (Nat.succ.inj hl) (by fperm h1) (by fperm h2))
      exact go (by rw [hSlLen, hsl']) (by fperm hRF) (by fperm hZAt)
  intro nm ci hf
  obtain ⟨ent, hent, hu, hnm, _, _⟩ := hcmp' nm ci hf
  rw [hSlEq] at hent; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hent
  exact ⟨s, hs, hu, hnm⟩

public section

/-- **Concrete Aligned Plain Two-Zone → `V2IndObsEntryInv` (`sfV2Plain_align_to_indEntryInv`):**
constructively lifts `v2AdPlainAlignRunMem` (`hooks = 0#64`) + `LkEnvDataReflectsLkEnv` +
`lkEnvLiveMem` into `V2IndObsEntryInv` (including `V2IndObsEnvTableAligned`!)! -/
theorem sfV2Plain_align_to_indEntryInv {rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
    declPtr : BitVec 64} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    {rest ex : Bag} {F_out F_l : Mem 64 → Prop} {H2 : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {m3 : Mem 64}
    (hRef : LkEnvDataReflectsLkEnv H2 ed lkenv)
    (hDecl : LiveDeclIn H2 declPtr (.inductDecl lps np tys isU))
    (hDeclR : HeapReach H2 (rcSupp (bagAdd ex rest)) declPtr)
    (hRun : v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
      H2 ext ex ed td 0#32 0#32 m3)
    (hCore : (LkLiveHeapInvCore rt H2 ⋆ lkEnvLiveMem H2 envPtr lkenv ⋆ F_l) m3)
    (hMpzB : LkHeapMpzBoundWf H2)
    (hIndGuard : ∀ lps' np' lkIt,
      LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt] false →
      V2IndObsHookGuard env lkenv lps' np' lkIt ∧ v2ObsIsPiSort lkIt.type = true) :
    V2IndObsEntryInv env lkenv ctxRaw rt 0#64 envPtr declPtr (opsRaw + 48#64)
      (.inductDecl lps np tys isU) m3 := by
  rcases hRun with ⟨hrtNe, hctxNe, herrNe, ⟨hEnv, hAr⟩, ⟨hTc, hNg⟩, hV2, hSp, hm⟩
  have hCmp := sz_zone_slots_cmp hEnv ⟨_, by fperm hm⟩ ⟨F_l, hCore⟩
  have hInvSwap : v2HeapInv H2 (bagAdd td.bag (bagAdd ed.bag (bagAdd ex rest))) :=
    v2HeapInv_weaken (fun q => by simp only [bagAdd]; omega) hV2
  have hInvEd : v2HeapInv H2 (bagAdd ed.bag (bagAdd td.bag (bagAdd ex rest))) :=
    v2HeapInv_weaken (fun q => by simp only [bagAdd]; omega) hV2
  have hLh : LkLiveHeapInv rt H2 m3 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm) hV2.1.2.2.2.2.2.1
  let F_rem : Mem 64 → Prop :=
    cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
    cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
    cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out
  let F_call : Mem 64 → Prop :=
    sfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    (if opsRaw + 48#64 = 0#64 then emp else cell (t := i32) (opsRaw + 48#64) 0#32) ⋆ F_rem
  have hFcallEq : F_call =
      (lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_out) := by
    funext mx; apply propext
    dsimp only [F_call, F_rem]
    rw [ite_eq_right herrNe]
    unfold sfCtxMem lkSfCtxMem lkAddDeclTcOpsMem
    constructor <;> intro hx <;> fperm hx
  have hSp' : v2ExtFramedSplit ext 0#64 stRaw envPtr ed td F_call := by rw [hFcallEq]; exact hSp
  have hFr' : LkExtFramed ext (td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆
      ed.mem (H2, ext) envPtr ⋆ F_call) := by
    rw [hFcallEq]; exact sz_extFramed_of_split hTc hSp
  have hm' : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
      td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆ ed.mem (H2, ext) envPtr ⋆ F_call) m3 := by
    rw [hFcallEq]; fperm hm
  have hAl : V2IndObsEnvTableAligned m3 ed lkenv :=
    sz_align_envTableAligned hEnv hRef hInvEd hCmp (by fperm hm)
  exact ⟨stRaw, 0#64, 64#64, 128#64, 0#32, 0#32, 0#32, H2, ext, ed, td, bagAdd ex rest, F_rem,
    hrtNe, hctxNe, hEnv.1, hTc.1, sz_liveDecl_ind_ne0 hDecl, hEnv, hTc, hAr, hNg, hLh,
    lkNatPairCompat_of_liveHeapInv hLh hMpzB, hDecl, hDeclR, hInvSwap, hSp', hFr', hm', hAl,
    hIndGuard⟩

/-- **Concrete Aligned LIVE Kissat Mode-V (`hooks = blk + 400#64 ≠ 0#64`) Two-Zone →
`V2IndObsEntryInv` (`sfV2KissatMv_align_to_indEntryInv`):**
constructively lifts concrete aligned Mode-V Kissat two-zone state (`hooks = blk + 400#64 ≠ 0#64`)
into `V2IndObsEntryInv` (including `V2IndObsEnvTableAligned`!)! -/
theorem sfV2KissatMv_align_to_indEntryInv {rt blk envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
    declPtr : BitVec 64} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    {rest : Bag} {F_mv F_l : Mem 64 → Prop} {H2 : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {m3 : Mem 64}
    (hrtNe : rt ≠ 0#64) (hctxNe : ctxRaw ≠ 0#64) (herrNe : opsRaw + 48#64 ≠ 0#64)
    (hEnvEd : v2AlignEnvInv (H2, ext) envPtr ed)
    (hTcTd : v2AlignTcInv (H2, ext) stRaw envPtr td)
    (hRef : LkEnvDataReflectsLkEnv H2 ed lkenv)
    (hDecl : LiveDeclIn H2 declPtr (.inductDecl lps np tys isU))
    (hDeclR : HeapReach H2 (rcSupp rest) declPtr)
    (hV2 : v2HeapInv H2 (bagAdd td.bag (bagAdd ed.bag rest)))
    (hSp : v2ExtFramedSplit ext 0#64 stRaw envPtr ed td
      (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_mv))
    (hm : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
      td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆ ed.mem (H2, ext) envPtr ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_mv) m3)
    (hCore : (LkLiveHeapInvCore rt H2 ⋆ lkEnvLiveMem H2 envPtr lkenv ⋆ F_l) m3)
    (hMpzB : LkHeapMpzBoundWf H2)
    (hIndGuard : ∀ lps' np' lkIt,
      LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt] false →
      V2IndObsHookGuard env lkenv lps' np' lkIt ∧ v2ObsIsPiSort lkIt.type = true) :
    V2IndObsEntryInv env lkenv ctxRaw rt 0#64 envPtr declPtr (opsRaw + 48#64)
      (.inductDecl lps np tys isU) m3 := by
  have hCmp := sz_zone_slots_cmp hEnvEd.1 ⟨_, by fperm hm⟩ ⟨F_l, hCore⟩
  have hInvEd : v2HeapInv H2 (bagAdd ed.bag (bagAdd td.bag rest)) :=
    v2HeapInv_weaken (fun q => by simp only [bagAdd]; omega) hV2
  have hLh : LkLiveHeapInv rt H2 m3 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm) hV2.1.2.2.2.2.2.1
  let F_rem : Mem 64 → Prop :=
    cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
    cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
    cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_mv
  let F_call : Mem 64 → Prop :=
    sfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
    (if opsRaw + 48#64 = 0#64 then emp else cell (t := i32) (opsRaw + 48#64) 0#32) ⋆ F_rem
  have hFcallEq : F_call =
      (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_mv) := by
    funext mx; apply propext
    dsimp only [F_call, F_rem]
    rw [ite_eq_right herrNe]
    unfold sfCtxMem lkSfCtxMem lkAddDeclTcOpsMem
    constructor <;> intro hx <;> fperm hx
  have hSp' : v2ExtFramedSplit ext 0#64 stRaw envPtr ed td F_call := by rw [hFcallEq]; exact hSp
  have hFr' : LkExtFramed ext (td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆
      ed.mem (H2, ext) envPtr ⋆ F_call) := by
    rw [hFcallEq]; exact sz_extFramed_of_split hTcTd.1 hSp
  have hm' : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
      td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆ ed.mem (H2, ext) envPtr ⋆ F_call) m3 := by
    rw [hFcallEq]; fperm hm
  have hAl : V2IndObsEnvTableAligned m3 ed lkenv :=
    sz_align_envTableAligned hEnvEd.1 hRef hInvEd hCmp (by fperm hm)
  exact ⟨stRaw, blk + 400#64, 64#64, 128#64, 0#32, 0#32, 0#32, H2, ext, ed, td, rest, F_rem,
    hrtNe, hctxNe, hEnvEd.1.1, hTcTd.1.1, sz_liveDecl_ind_ne0 hDecl, hEnvEd.1, hTcTd.1, hEnvEd.2,
    hTcTd.2, hLh, lkNatPairCompat_of_liveHeapInv hLh hMpzB, hDecl, hDeclR, hV2, hSp', hFr', hm',
    hAl, hIndGuard⟩

/-! ## 3. Aligned Plain-Mode (`hooks = 0#64`) Inductive `hAdSound` + Decl Containment -/

/-- **Concrete Aligned Plain-Mode (`hooks = 0#64`) `.inductDecl` `hAdSound` with Declaration
Containment (`sfV2Plain_hAdSound_ind_declContains`):**
constructively lifts concrete aligned two-zone `v2AdPlainAlignRunMem` (`hooks = 0#64`) into
`V2IndObsEntryInv` via `sfV2Plain_align_to_indEntryInv`, runs
`v2Obs_ad_add_inductive_extract_fullyClosed_declContains` +
`sfV2Capstone_indExtract_to_wfStd3_declContains` + `sfV2Align_addDecl_ind_sound_declContains`,
and proves full `.inductDecl` `lk_env_add_decl` soundness + `LkEnvContainsDecl ∧ VEnvContainsDecl`!
-/
theorem sfV2Plain_hAdSound_ind_declContains
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hΨM : v2ObsCodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    {rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI declPtr : BitVec 64}
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv}
    {H2 : LkHeapMap} {ext : AllocMap} {rest ex : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    {Roots : BitVec 64 → Prop} {RoFrame F_extra F2 : Mem 64 → Prop}
    {m3 : Mem 64} {Q3 : Post [i32]}
    (S : GEnvIndState boundedHierarchy8 budSub env) (hConst : DefEqsConstInvB budSub env)
    (hΨAI : ∀ xs mx Px Xx,
      sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro "lk_sf_v2_ad_add_inductive"
        [i64, i64, i64, i64, i64, i64] [i32] xs mx Px (fun _ _ _ _ => False) →
      Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs mx Px Xx)
    (hRef : LkEnvDataReflectsLkEnv H2 ed lkenv)
    (hDecl2 : LiveDeclIn H2 declPtr (.inductDecl lps np tys isU))
    (hDeclR : HeapReach H2 (rcSupp (bagAdd ex rest)) declPtr)
    (hRun : v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest
      (sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)
      H2 ext ex ed td 0#32 0#32 m3)
    (hMpzB : LkHeapMpzBoundWf H2)
    (hInv3 : SfDeclLoopInvCastB rt envPtr budSub bud (fun _ _ _ _ _ _ => False) lkenv env H2 m3)
    (hIndGuard : ∀ lps' np' lkIt,
      LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt] false →
      V2IndObsHookGuard env lkenv lps' np' lkIt ∧ v2ObsIsPiSort lkIt.type = true)
    (hS1Sem : ∀ (lps' : List LkName) (lkIt : LkInductiveType),
      (∃ np', LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt] false) →
      ∃ (Frame : Type) (okInd : List Nat → Prop) (okV : List LkName → Prop)
        (stRaw0 : BitVec 64)
        (invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
          Mem 64 → Prop)
        (lctxOk : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop),
        (∃ us0, us0.length = lps'.length ∧ okInd us0) ∧ okV lps' ∧
        (∀ us, us.length = lps'.length → okInd us →
          let v := fun i => us.getD i 0
          ∀ tc : BitVec 64,
            TcLowerCicInvH Frame (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv v
              okV rt 0#64 stRaw0 tc (invH v tc) 0 (sfTcCompiledExtEnv sfBotCodeSpec) ∧
            TcLowerDeepInvH Frame (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv v
              okV rt 0#64 stRaw0 tc (invH v tc) (sfTcCompiledExtEnv sfBotCodeSpec) ∧
            TcLowerDefEqInvH Frame (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv v
              okV rt 0#64 stRaw0 tc (invH v tc) (sfTcCompiledExtEnv sfBotCodeSpec)) ∧
        (∀ us, us.length = lps'.length → okInd us →
          ∀ Δ e, TrExprCohSub (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps'
            (fun i => us.getD i 0) Δ e) ∧
        (∀ H, lctxOk H [] 1#64 .empty) ∧
        (∀ {S0 H H' lctxN lh Δ}, LkHeapLeOn S0 H H' → HeapClosed H S0 → S0 lh →
          lctxOk H lctxN lh Δ → lctxOk H' lctxN lh Δ) ∧
        (∀ {st piExpr lh ln ngPfx ngIdx H ext0 R lctxN pfxNm un domE bdE bi Δ A F m},
          st + 168#64 ≠ 0#64 → st + 192#64 ≠ 0#64 → ngIdx.toNat ≤ 0xFFFFFFFF →
          LiveLctxChainMemSafe H lctxN lh → lctxOk H lctxN lh Δ →
          LiveNameIn H ngPfx pfxNm → LiveExprIn H piExpr (.forallE un domE bdE bi) →
          HeapReach H (rcSupp R) piExpr →
          v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) R)) →
          LkExtFramed ext0 (cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln 0#64 ⋆
            sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) →
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext0 ⋆ cell64 st rt ⋆
           sfLocalCtxMem (st + 168#64) lh ln 0#64 ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) m →
          v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
            "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, piExpr, ())
            (fun fv m' => fv ≠ 0#64 →
              ∀ H' lh' lctxN' fid, LiveExprIn H' fv (.fvar fid) →
                LiveLctxChainMemSafe H' lctxN' lh' →
                (∃ R', (LkTwoZoneExtInv rt H' LkPersistMap.empty ext0 ⋆
                  cell64 (st + 168#64) lh' ⋆ R') m') →
                vLCtxFreshFVar Δ fid ∧ lctxOk H' lctxN' lh' (Δ.pushLam (some fid) A)) m) ∧
        (∀ {st envRaw1 stRaw1 lh ln tc H ext0 ed0 lctxN Δ F m1},
          tc ≠ 0#64 → lctxOk H lctxN lh Δ →
          v2ObsTcAllocPostMem st rt 0#64 envRaw1 stRaw1 lh ln tc H ext0 ed0 F m1 →
          ∀ us, us.length = lps'.length → okInd us →
            ∃ Fr, invH (fun i => us.getD i 0) tc H Fr Δ lps' 128 m1) ∧
        (∀ {st tc r us H_tc Fr Δ m2},
          tc ≠ 0#64 → us.length = lps'.length → okInd us →
          invH (fun i => us.getD i 0) tc H_tc Fr Δ lps' 128 m2 →
          v2ObsTcFreePreMem st rt tc r H_tc m2) ∧
        (∀ us, us.length = lps'.length → okInd us →
          LkExprLevelsBound (fun k => k ≤ 8) budSub env lps' (fun i => us.getD i 0) lkIt.type) ∧
        (∀ us, us.length = lps'.length → okInd us → ∀ i < lps'.length, 1 ≤ us.getD i 0))
    (hS3Sem : ∀ (lps' : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel) (okInd : List Nat → Prop)
        (isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool),
      (∃ np', LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt] false) →
      v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt params indices resLvl okInd →
      v2Stage2CheckOk lkIt indices resLvl isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
        isNotZeroB →
      isKB = lkIt.isK → hasLEB = lkIt.hasLargeElim →
      TrExprS env lkenv lps' .empty lkIt.type (VExpr.foralls (params ++ indices) (.sort resLvl)) →
      (∀ us, us.length = lps'.length → okInd us → ∀ i < lps'.length, 1 ≤ us.getD i 0) →
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps'.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      let envInd := vd0.addIndTypes env
      let budInd := addIndTypesBudget budSub vd0 okInd
      let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps', lkIt.type⟩, false⟩)
      (∃ (Frame : Type) (okV : List LkName → Prop) (stRawInd : BitVec 64)
        (invHInd : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
          Mem 64 → Prop)
        (lctxOkInd : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop),
        (∃ us0, us0.length = lps'.length ∧ okInd us0) ∧ okV lps' ∧
        (∀ us, us.length = lps'.length → okInd us →
          let v := fun i => us.getD i 0
          ∀ tc : BitVec 64,
            TcLowerCicInvH Frame (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp
              v okV rt 0#64 stRawInd tc (invHInd v tc) 0 (sfTcCompiledExtEnv sfBotCodeSpec) ∧
            TcLowerDeepInvH Frame (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp
              v okV rt 0#64 stRawInd tc (invHInd v tc) (sfTcCompiledExtEnv sfBotCodeSpec) ∧
            TcLowerDefEqInvH Frame (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False)
              lkenvTmp v okV rt 0#64 stRawInd tc (invHInd v tc)
              (sfTcCompiledExtEnv sfBotCodeSpec)) ∧
        (∀ us, us.length = lps'.length → okInd us →
          ∀ Δ e, TrExprCohSub (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp
            lps' (fun i => us.getD i 0) Δ e) ∧
        (∀ H, lctxOkInd H [] 1#64 .empty) ∧
        (∀ {S0 H H' lctxN lh Δ}, LkHeapLeOn S0 H H' → HeapClosed H S0 → S0 lh →
          lctxOkInd H lctxN lh Δ → lctxOkInd H' lctxN lh Δ) ∧
        (∀ {st piExpr lh ln ngPfx ngIdx H ext0 R lctxN pfxNm un domE bdE bi Δ A F m},
          st + 168#64 ≠ 0#64 → st + 192#64 ≠ 0#64 → ngIdx.toNat ≤ 0xFFFFFFFF →
          LiveLctxChainMemSafe H lctxN lh → lctxOkInd H lctxN lh Δ →
          LiveNameIn H ngPfx pfxNm → LiveExprIn H piExpr (.forallE un domE bdE bi) →
          HeapReach H (rcSupp R) piExpr →
          v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) R)) →
          LkExtFramed ext0 (cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln 0#64 ⋆
            sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) →
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext0 ⋆ cell64 st rt ⋆
           sfLocalCtxMem (st + 168#64) lh ln 0#64 ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) m →
          v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
            "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, piExpr, ())
            (fun fv m' => fv ≠ 0#64 →
              ∀ H' lh' lctxN' fid, LiveExprIn H' fv (.fvar fid) →
                LiveLctxChainMemSafe H' lctxN' lh' →
                (∃ R', (LkTwoZoneExtInv rt H' LkPersistMap.empty ext0 ⋆
                  cell64 (st + 168#64) lh' ⋆ R') m') →
                vLCtxFreshFVar Δ fid ∧ lctxOkInd H' lctxN' lh' (Δ.pushLam (some fid) A)) m) ∧
        (∀ {st envRaw1 stRaw1 lh ln tc H ext0 ed0 lctxN Δ F m1},
          tc ≠ 0#64 → lctxOkInd H lctxN lh Δ →
          v2ObsTcAllocPostMem st rt 0#64 envRaw1 stRaw1 lh ln tc H ext0 ed0 F m1 →
          ∀ us, us.length = lps'.length → okInd us →
            ∃ Fr, invHInd (fun i => us.getD i 0) tc H Fr Δ lps' 128 m1) ∧
        (∀ {st tc r us H_tc Fr Δ m2},
          tc ≠ 0#64 → us.length = lps'.length → okInd us →
          invHInd (fun i => us.getD i 0) tc H_tc Fr Δ lps' 128 m2 →
          v2ObsTcFreePreMem st rt tc r H_tc m2) ∧
        (∀ {Δ e v1 v2}, TrExprS envInd lkenvTmp lps' Δ e v1 →
          TrExprS envInd lkenvTmp lps' Δ e v2 → v1 = v2) ∧
        (∀ {Δ curE curV curFi},
          TrExprS envInd lkenvTmp lps' Δ curE curV →
          v2ObsIsEasyWhnfTag curE = false → ¬ vd0.IsPosField curFi curV →
          ∀ {st envRaw1 stRaw1 lh ln te H ext0 ed0 td0 lctxN rest0 F m cur},
            v2IndTcPre st rt 0#64 envRaw1 stRaw1 lh ln te H ext0 ed0 td0 lctxN rest0 F m →
            LiveExprIn H cur curE →
            HeapReach H (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh) rest0))) cur →
            sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_tc_whnf" [i64, i64] [i64]
              (st, cur, ()) m
              (fun w m1 => w.1 ≠ 0#64 → ∀ te1 H1 ext1 td1 wE wV,
                v2IndTcPost st rt 0#64 envRaw1 stRaw1 lh ln w.1 te1 H H1 ext0 ext1 ed0 td1 lctxN
                  rest0 F m1 →
                LiveExprIn H1 w.1 wE → TrExprS envInd lkenvTmp lps' Δ wE wV →
                vd0.IsPosField curFi wV → vd0.IsPosField curFi curV)
              (fun _ _ _ _ => False)) ∧
        (lkNameToVName lkIt.name ≠ vNameNatZero ∧ lkNameToVName lkIt.name ≠ vNameNatSucc ∧
         lkNameToVName lkIt.name ≠ vNameChar ∧ lkNameToVName lkIt.name ≠ vNameListNil ∧
         lkNameToVName lkIt.name ≠ vNameListCons ∧ lkNameToVName lkIt.name ≠ vNameCharOfNat ∧
         lkNameToVName lkIt.name ≠ vNameStringOfList) ∧
        (∀ {Δ' sname idx e e' eTy projE projTy},
          TrExprS envInd lkenvTmp lps' Δ' e e' → vd0.hasIndOcc e' = false →
          TrProj envInd lkenvTmp lps'.length Δ'.toVCtx sname idx e' eTy projE projTy →
          vd0.hasIndOcc projE = false) ∧
        (∀ {H lctxN lh Δpar},
          LiveLctxChainMemSafe H lctxN lh → Δpar.toVCtx = params.reverse →
          (∀ entry ∈ Δpar.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False) →
          lctxOkInd H lctxN lh Δpar) ∧
        (∀ c ∈ lkIt.ctors,
          (∀ us, us.length = lps'.length → okInd us →
            LkExprLevelsBound (fun k => k ≤ 8) budInd envInd lps' (fun i => us.getD i 0) c.type) ∧
          (∀ Δ e, lkExprLC e →
            (∀ us, us.length = lps'.length → okInd us →
              ∃ e' T, TrExprS envInd lkenvTmp lps' Δ e e' ∧
                HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps'.length
                  (fun i => us.getD i 0) Δ.toVCtx e' T) →
            ∀ us, us.length = lps'.length → okInd us →
              TcInferPreCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp
                lps' (fun i => us.getD i 0) Δ true e)) ∧
        (∀ (vCtors : List VInductCtor),
          vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name) →
          let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
          let vd : VInductDecl :=
            { uvars := lps'.length, params := params, types := [vIt], level := resLvl
            , largeElim := hasLEB, isK := isKB }
          V2IndObsCanonHooksOk env vd) ∧
        V2IndObsCtorParamAlign env lkenv lps' lkIt params indices resLvl isKB hasLEB ∧
        (∀ {H' lctxN' lh'}, LiveLctxChainMemSafe H' lctxN' lh' → lctxOkInd H' lctxN' lh' .empty)) ∧
      (∀ us, us.length = lps'.length → okInd us → resLvl.eval (fun i => us.getD i 0) + 1 ≤ 8) ∧
      (∀ {ls1 ls2 : List VLevel} {U' : Nat} {v' : Nat → Nat},
        ls1.length = lps'.length → ls2.length = lps'.length →
        (∀ l ∈ ls1, l.WF U') → (∀ l ∈ ls2, l.WF U') →
        VLevel.ListEquiv ls1 ls2 → okInd (ls1.map (VLevel.eval v')) →
        ∃ u : VLevel, u.eval v' ≤ 8 ∧
          IsDefEqB (fun k => k ≤ 8) budSub env U' v' []
            ((VExpr.foralls (params ++ indices) (.sort resLvl)).instL ls1)
            ((VExpr.foralls (params ++ indices) (.sort resLvl)).instL ls2) (.sort u)) ∧
      (∀ (vCtors : List VInductCtor) (isImpredB' hasProjsB' : Bool),
        v2Stage3CheckOkCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps' lkIt
          params indices resLvl vCtors okInd isRecB isImpredB' isKB hasProjsB' hasLEB →
        ∀ us, us.length = lps'.length → okInd us →
          ∀ c ∈ vCtors, ∀ u ∈ c.fieldSorts, u.eval (fun i => us.getD i 0) + 1 ≤ 8) ∧
      (isRecB = false →
        (∀ us, us.length = lps'.length → okInd us →
          lps' = [] ∨
          (VTelescopeWFB (fun k => k ≤ 7) budSub env lps'.length (fun i => us.getD i 0) [] params ∧
           VTelescopeWFB (fun k => k ≤ 7) budSub env lps'.length (fun i => us.getD i 0)
             params.reverse indices)) ∧
        ∀ us, us.length = lps'.length → okInd us →
          let v := fun i => us.getD i 0
          ∀ ls1 : List VLevel, ls1.length = lps'.length → (∀ l ∈ ls1, l.WF lps'.length) →
            okInd (ls1.map (VLevel.eval v)) →
            (resLvl.inst ls1).eval v = 0 ∨
            ((resLvl.inst ls1).eval v + 1 ≤ 8 ∧
             (resLvl.inst ls1).Equiv (v2Obs_vLevelOfNat ((resLvl.inst ls1).eval v)))))
    (hFieldBr : ∀ (lps' : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel) (vCtors : List VInductCtor) (isKB hasLEB : Bool) (lkenv4 : LkEnv),
      (∃ np', LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt] false) →
      V2IndObsSt4Sem env lkenv lkenv4 lps' lkIt params indices resLvl vCtors isKB hasLEB →
      V2ObsBuildMinorFieldBridge env lps' lkIt params indices resLvl vCtors isKB hasLEB rt 0#64
        (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro))
    (hm3 : (LkLiveHeapInvCore rt H2 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      lkEnvLiveMem H2 envPtr lkenv ⋆
      SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw 0#64 ctxRaw opsRaw
        RoFrame ⋆ F2) m3)
    (hPreInd :
      let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw 0#64
        ctxRaw opsRaw RoFrame
      v2AdAddInductiveSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
        (ctxRaw, rt, 0#64, envPtr, declPtr, opsRaw + 48#64, ()) m3
        (fun (rc, ()) m4 =>
          ∃ (eb : BitVec 32) (Re : Mem 64 → Prop),
            (cell (t := i32) (opsRaw + 48#64) eb ⋆ Re) m4 ∧
            (rc = 0#32 → eb = 0#32 →
              ∀ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
                v2IndExtractOutcome.{10} (fun k => k ≤ 8) budSub bud env
                  (fun _ _ _ _ _ _ => False) vd okInd lkenv' →
                ((vd.largeElim = true → vd.CanLargeElim) ∧
                 (vd.CanLargeElim → vd.largeElim = true)) ∧
                ∃ (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
                  LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
                  SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
                  (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
                    region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
        (fun _ _ _ _ => False))
    (hPre3 : lkCps (lkEnvAddDeclExtSpec Ψ_ad lkExprCheckStructuralSafeSpec
        lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
      (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) Q3 m3) :
    let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw 0#64
      ctxRaw opsRaw RoFrame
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
            LkEnvContainsDecl lkenv' (.inductDecl lps np tys isU) ∧
            VEnvContainsDecl env' (.inductDecl lps np tys isU) ∧
            LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
            SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
              region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
      (fun _ _ _ _ => False) := by
  have hEntry := sfV2Plain_align_to_indEntryInv hRef hDecl2 hDeclR hRun
    (by fperm hm3 : (LkLiveHeapInvCore rt H2 ⋆ lkEnvLiveMem H2 envPtr lkenv ⋆ _) m3) hMpzB
    hIndGuard
  have hExt := v2Obs_ad_add_inductive_extract_fullyClosed_declContains
    (X := fun _ _ _ _ => False) deps api hL2Sub ro hL1Ro
    hB128 hL1Wf hSemM hSemA S hConst hInv3.2.1 hInv3.2.2.1 hS1Sem hS3Sem hFieldBr hEntry hPreInd
  refine sfV2Align_addDecl_ind_sound_declContains ro Ψ_ad hxb hΨm hL1 hShortNm hGd hΨM hΨA hM0 hA0
    hDecl2 hInv3 hm3 ?_ hPre3
  refine hΨm _ _ _ _ _ _ _ (hΨAI _ m3 _ (fun _ _ _ _ => False) hExt) ?_
  rintro ⟨rc, ⟨⟩⟩ m4 ⟨⟨eb, Re, hme, hQok⟩, hExOk⟩
  refine ⟨eb, Re, hme, fun hrc0 heb0 => ?_⟩
  obtain ⟨vd, okInd, lkenv', hOut, hM⟩ := hExOk hrc0
  obtain ⟨hRep, H4, F4, hLe24, hOwn4, hCore4⟩ := hQok hrc0 heb0 vd okInd lkenv' hOut
  exact ⟨vd, okInd, lkenv', H4, F4, hOut, hRep, hM lps np tys isU rfl, hLe24, hOwn4, hCore4⟩

/-! ## 4. Aligned LIVE Kissat Mode-V (`hooks = blk + 400#64 ≠ 0#64`) Inductive `hAdSound` -/

/-- **Concrete Aligned LIVE Kissat Mode-V (`hooks = blk + 400#64 ≠ 0#64`) `.inductDecl`
`hAdSound` with Declaration Containment & Live 12-Pin `mv_kissat_cic` Dispatch
(`sfV2KissatMv_hAdSound_ind_declContains`):**
constructively lifts concrete aligned Mode-V Kissat two-zone state (`hooks = blk + 400#64 ≠ 0#64`)
into `V2IndObsEntryInv` via `sfV2KissatMv_align_to_indEntryInv`, wires
`v2Obs_ad_add_inductive_extract_fullyClosed_declContains` +
`sfV2Capstone_indExtract_to_wfStd3_declContains` + `sfV2Align_addDecl_ind_sound_declContains`,
AND pairs it with LIVE-HOOK (`cfg.base.hooks = blk + 400#64 ≠ 0#64`) 12-pin `mv_kissat_cic`
`lk_tc_accel_dispatch` soundness in BOTH `sfFullCompiledTcEnv Ψ_tc` AND `725`-fn
`sfMasterTcCbClosedEnv ro Ψ_tc`! -/
theorem sfV2KissatMv_hAdSound_ind_declContains
    {L1Mod L2PlainMod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCost minFloor maxB semAt)
    (apiMv : SfL2BudgetApi semL2 lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    {C : NativeBinSyntaxCodec} {symIdx : VExpr}
    (Ψ_in Ψ_tc : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv) (Γbase : Env) {Γ0 Γ₀ : Env}
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hB_cb : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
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
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hΨM : v2ObsCodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    {rt blk envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI declPtr tc : BitVec 64}
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv}
    {H2 : LkHeapMap} {ext : AllocMap} {rest : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    {Roots : BitVec 64 → Prop} {RoFrame F_mv F2 : Mem 64 → Prop}
    {okVal : List Nat → Prop} {m3 : Mem 64} {Q3 : Post [i32]}
    (S : GEnvIndState boundedHierarchy8 budSub env) (hConst : DefEqsConstInvB budSub env)
    (hΨAI : ∀ xs mx Px Xx,
      sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro "lk_sf_v2_ad_add_inductive"
        [i64, i64, i64, i64, i64, i64] [i32] xs mx Px (fun _ _ _ _ => False) →
      Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs mx Px Xx)
    (hrtNe : rt ≠ 0#64) (hctxNe : ctxRaw ≠ 0#64) (herrNe : opsRaw + 48#64 ≠ 0#64)
    (hHooksNe : blk + 400#64 ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hEnvEd : v2AlignEnvInv (H2, ext) envPtr ed)
    (hTcTd : v2AlignTcInv (H2, ext) stRaw envPtr td)
    (hRef : LkEnvDataReflectsLkEnv H2 ed lkenv)
    (hDecl2 : LiveDeclIn H2 declPtr (.inductDecl lps np tys isU))
    (hDeclR : HeapReach H2 (rcSupp rest) declPtr)
    (hV2 : v2HeapInv H2 (bagAdd td.bag (bagAdd ed.bag rest)))
    (hSp : v2ExtFramedSplit ext 0#64 stRaw envPtr ed td
      (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_mv))
    (hmRun : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
      td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆ ed.mem (H2, ext) envPtr ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_mv) m3)
    (hMpzB : LkHeapMpzBoundWf H2)
    (hInv3 : SfDeclLoopInvCastB rt envPtr budSub bud (fun _ _ _ _ _ _ => False) lkenv env H2 m3)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hCfgOf : ∀ (v : Nat → Nat),
      ∃ cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv v
          (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0),
        cfg.base.tc = tc ∧ cfg.base.rt ≠ 0#64 ∧ cfg.base.hooks = blk + 400#64)
    (hIndGuard : ∀ lps' np' lkIt,
      LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt] false →
      V2IndObsHookGuard env lkenv lps' np' lkIt ∧ v2ObsIsPiSort lkIt.type = true)
    (hS1Sem : ∀ (lps' : List LkName) (lkIt : LkInductiveType),
      (∃ np', LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt] false) →
      ∃ (Frame : Type) (okInd : List Nat → Prop) (okV : List LkName → Prop)
        (stRaw0 : BitVec 64)
        (invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
          Mem 64 → Prop)
        (lctxOk : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop),
        (∃ us0, us0.length = lps'.length ∧ okInd us0) ∧ okV lps' ∧
        (∀ us, us.length = lps'.length → okInd us →
          let v := fun i => us.getD i 0
          ∀ tc0 : BitVec 64,
            TcLowerCicInvH Frame (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv v
              okV rt 0#64 stRaw0 tc0 (invH v tc0) 0 (sfTcCompiledExtEnv sfBotCodeSpec) ∧
            TcLowerDeepInvH Frame (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv v
              okV rt 0#64 stRaw0 tc0 (invH v tc0) (sfTcCompiledExtEnv sfBotCodeSpec) ∧
            TcLowerDefEqInvH Frame (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv v
              okV rt 0#64 stRaw0 tc0 (invH v tc0) (sfTcCompiledExtEnv sfBotCodeSpec)) ∧
        (∀ us, us.length = lps'.length → okInd us →
          ∀ Δ e, TrExprCohSub (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps'
            (fun i => us.getD i 0) Δ e) ∧
        (∀ H, lctxOk H [] 1#64 .empty) ∧
        (∀ {S0 H H' lctxN lh Δ}, LkHeapLeOn S0 H H' → HeapClosed H S0 → S0 lh →
          lctxOk H lctxN lh Δ → lctxOk H' lctxN lh Δ) ∧
        (∀ {st piExpr lh ln ngPfx ngIdx H ext0 R lctxN pfxNm un domE bdE bi Δ A F m},
          st + 168#64 ≠ 0#64 → st + 192#64 ≠ 0#64 → ngIdx.toNat ≤ 0xFFFFFFFF →
          LiveLctxChainMemSafe H lctxN lh → lctxOk H lctxN lh Δ →
          LiveNameIn H ngPfx pfxNm → LiveExprIn H piExpr (.forallE un domE bdE bi) →
          HeapReach H (rcSupp R) piExpr →
          v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) R)) →
          LkExtFramed ext0 (cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln 0#64 ⋆
            sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) →
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext0 ⋆ cell64 st rt ⋆
           sfLocalCtxMem (st + 168#64) lh ln 0#64 ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) m →
          v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
            "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, piExpr, ())
            (fun fv m' => fv ≠ 0#64 →
              ∀ H' lh' lctxN' fid, LiveExprIn H' fv (.fvar fid) →
                LiveLctxChainMemSafe H' lctxN' lh' →
                (∃ R', (LkTwoZoneExtInv rt H' LkPersistMap.empty ext0 ⋆
                  cell64 (st + 168#64) lh' ⋆ R') m') →
                vLCtxFreshFVar Δ fid ∧ lctxOk H' lctxN' lh' (Δ.pushLam (some fid) A)) m) ∧
        (∀ {st envRaw1 stRaw1 lh ln tc0 H ext0 ed0 lctxN Δ F m1},
          tc0 ≠ 0#64 → lctxOk H lctxN lh Δ →
          v2ObsTcAllocPostMem st rt 0#64 envRaw1 stRaw1 lh ln tc0 H ext0 ed0 F m1 →
          ∀ us, us.length = lps'.length → okInd us →
            ∃ Fr, invH (fun i => us.getD i 0) tc0 H Fr Δ lps' 128 m1) ∧
        (∀ {st tc0 r us H_tc Fr Δ m2},
          tc0 ≠ 0#64 → us.length = lps'.length → okInd us →
          invH (fun i => us.getD i 0) tc0 H_tc Fr Δ lps' 128 m2 →
          v2ObsTcFreePreMem st rt tc0 r H_tc m2) ∧
        (∀ us, us.length = lps'.length → okInd us →
          LkExprLevelsBound (fun k => k ≤ 8) budSub env lps' (fun i => us.getD i 0) lkIt.type) ∧
        (∀ us, us.length = lps'.length → okInd us → ∀ i < lps'.length, 1 ≤ us.getD i 0))
    (hS3Sem : ∀ (lps' : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel) (okInd : List Nat → Prop)
        (isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool),
      (∃ np', LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt] false) →
      v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt params indices resLvl okInd →
      v2Stage2CheckOk lkIt indices resLvl isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
        isNotZeroB →
      isKB = lkIt.isK → hasLEB = lkIt.hasLargeElim →
      TrExprS env lkenv lps' .empty lkIt.type (VExpr.foralls (params ++ indices) (.sort resLvl)) →
      (∀ us, us.length = lps'.length → okInd us → ∀ i < lps'.length, 1 ≤ us.getD i 0) →
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps'.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      let envInd := vd0.addIndTypes env
      let budInd := addIndTypesBudget budSub vd0 okInd
      let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps', lkIt.type⟩, false⟩)
      (∃ (Frame : Type) (okV : List LkName → Prop) (stRawInd : BitVec 64)
        (invHInd : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
          Mem 64 → Prop)
        (lctxOkInd : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop),
        (∃ us0, us0.length = lps'.length ∧ okInd us0) ∧ okV lps' ∧
        (∀ us, us.length = lps'.length → okInd us →
          let v := fun i => us.getD i 0
          ∀ tc0 : BitVec 64,
            TcLowerCicInvH Frame (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp
              v okV rt 0#64 stRawInd tc0 (invHInd v tc0) 0 (sfTcCompiledExtEnv sfBotCodeSpec) ∧
            TcLowerDeepInvH Frame (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp
              v okV rt 0#64 stRawInd tc0 (invHInd v tc0) (sfTcCompiledExtEnv sfBotCodeSpec) ∧
            TcLowerDefEqInvH Frame (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False)
              lkenvTmp v okV rt 0#64 stRawInd tc0 (invHInd v tc0)
              (sfTcCompiledExtEnv sfBotCodeSpec)) ∧
        (∀ us, us.length = lps'.length → okInd us →
          ∀ Δ e, TrExprCohSub (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp
            lps' (fun i => us.getD i 0) Δ e) ∧
        (∀ H, lctxOkInd H [] 1#64 .empty) ∧
        (∀ {S0 H H' lctxN lh Δ}, LkHeapLeOn S0 H H' → HeapClosed H S0 → S0 lh →
          lctxOkInd H lctxN lh Δ → lctxOkInd H' lctxN lh Δ) ∧
        (∀ {st piExpr lh ln ngPfx ngIdx H ext0 R lctxN pfxNm un domE bdE bi Δ A F m},
          st + 168#64 ≠ 0#64 → st + 192#64 ≠ 0#64 → ngIdx.toNat ≤ 0xFFFFFFFF →
          LiveLctxChainMemSafe H lctxN lh → lctxOkInd H lctxN lh Δ →
          LiveNameIn H ngPfx pfxNm → LiveExprIn H piExpr (.forallE un domE bdE bi) →
          HeapReach H (rcSupp R) piExpr →
          v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) R)) →
          LkExtFramed ext0 (cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln 0#64 ⋆
            sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) →
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext0 ⋆ cell64 st rt ⋆
           sfLocalCtxMem (st + 168#64) lh ln 0#64 ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) m →
          v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
            "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, piExpr, ())
            (fun fv m' => fv ≠ 0#64 →
              ∀ H' lh' lctxN' fid, LiveExprIn H' fv (.fvar fid) →
                LiveLctxChainMemSafe H' lctxN' lh' →
                (∃ R', (LkTwoZoneExtInv rt H' LkPersistMap.empty ext0 ⋆
                  cell64 (st + 168#64) lh' ⋆ R') m') →
                vLCtxFreshFVar Δ fid ∧ lctxOkInd H' lctxN' lh' (Δ.pushLam (some fid) A)) m) ∧
        (∀ {st envRaw1 stRaw1 lh ln tc0 H ext0 ed0 lctxN Δ F m1},
          tc0 ≠ 0#64 → lctxOkInd H lctxN lh Δ →
          v2ObsTcAllocPostMem st rt 0#64 envRaw1 stRaw1 lh ln tc0 H ext0 ed0 F m1 →
          ∀ us, us.length = lps'.length → okInd us →
            ∃ Fr, invHInd (fun i => us.getD i 0) tc0 H Fr Δ lps' 128 m1) ∧
        (∀ {st tc0 r us H_tc Fr Δ m2},
          tc0 ≠ 0#64 → us.length = lps'.length → okInd us →
          invHInd (fun i => us.getD i 0) tc0 H_tc Fr Δ lps' 128 m2 →
          v2ObsTcFreePreMem st rt tc0 r H_tc m2) ∧
        (∀ {Δ e v1 v2}, TrExprS envInd lkenvTmp lps' Δ e v1 →
          TrExprS envInd lkenvTmp lps' Δ e v2 → v1 = v2) ∧
        (∀ {Δ curE curV curFi},
          TrExprS envInd lkenvTmp lps' Δ curE curV →
          v2ObsIsEasyWhnfTag curE = false → ¬ vd0.IsPosField curFi curV →
          ∀ {st envRaw1 stRaw1 lh ln te H ext0 ed0 td0 lctxN rest0 F m cur},
            v2IndTcPre st rt 0#64 envRaw1 stRaw1 lh ln te H ext0 ed0 td0 lctxN rest0 F m →
            LiveExprIn H cur curE →
            HeapReach H (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh) rest0))) cur →
            sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_tc_whnf" [i64, i64] [i64]
              (st, cur, ()) m
              (fun w m1 => w.1 ≠ 0#64 → ∀ te1 H1 ext1 td1 wE wV,
                v2IndTcPost st rt 0#64 envRaw1 stRaw1 lh ln w.1 te1 H H1 ext0 ext1 ed0 td1 lctxN
                  rest0 F m1 →
                LiveExprIn H1 w.1 wE → TrExprS envInd lkenvTmp lps' Δ wE wV →
                vd0.IsPosField curFi wV → vd0.IsPosField curFi curV)
              (fun _ _ _ _ => False)) ∧
        (lkNameToVName lkIt.name ≠ vNameNatZero ∧ lkNameToVName lkIt.name ≠ vNameNatSucc ∧
         lkNameToVName lkIt.name ≠ vNameChar ∧ lkNameToVName lkIt.name ≠ vNameListNil ∧
         lkNameToVName lkIt.name ≠ vNameListCons ∧ lkNameToVName lkIt.name ≠ vNameCharOfNat ∧
         lkNameToVName lkIt.name ≠ vNameStringOfList) ∧
        (∀ {Δ' sname idx e e' eTy projE projTy},
          TrExprS envInd lkenvTmp lps' Δ' e e' → vd0.hasIndOcc e' = false →
          TrProj envInd lkenvTmp lps'.length Δ'.toVCtx sname idx e' eTy projE projTy →
          vd0.hasIndOcc projE = false) ∧
        (∀ {H lctxN lh Δpar},
          LiveLctxChainMemSafe H lctxN lh → Δpar.toVCtx = params.reverse →
          (∀ entry ∈ Δpar.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False) →
          lctxOkInd H lctxN lh Δpar) ∧
        (∀ c ∈ lkIt.ctors,
          (∀ us, us.length = lps'.length → okInd us →
            LkExprLevelsBound (fun k => k ≤ 8) budInd envInd lps' (fun i => us.getD i 0) c.type) ∧
          (∀ Δ e, lkExprLC e →
            (∀ us, us.length = lps'.length → okInd us →
              ∃ e' T, TrExprS envInd lkenvTmp lps' Δ e e' ∧
                HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps'.length
                  (fun i => us.getD i 0) Δ.toVCtx e' T) →
            ∀ us, us.length = lps'.length → okInd us →
              TcInferPreCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp
                lps' (fun i => us.getD i 0) Δ true e)) ∧
        (∀ (vCtors : List VInductCtor),
          vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name) →
          let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
          let vd : VInductDecl :=
            { uvars := lps'.length, params := params, types := [vIt], level := resLvl
            , largeElim := hasLEB, isK := isKB }
          V2IndObsCanonHooksOk env vd) ∧
        V2IndObsCtorParamAlign env lkenv lps' lkIt params indices resLvl isKB hasLEB ∧
        (∀ {H' lctxN' lh'}, LiveLctxChainMemSafe H' lctxN' lh' → lctxOkInd H' lctxN' lh' .empty)) ∧
      (∀ us, us.length = lps'.length → okInd us → resLvl.eval (fun i => us.getD i 0) + 1 ≤ 8) ∧
      (∀ {ls1 ls2 : List VLevel} {U' : Nat} {v' : Nat → Nat},
        ls1.length = lps'.length → ls2.length = lps'.length →
        (∀ l ∈ ls1, l.WF U') → (∀ l ∈ ls2, l.WF U') →
        VLevel.ListEquiv ls1 ls2 → okInd (ls1.map (VLevel.eval v')) →
        ∃ u : VLevel, u.eval v' ≤ 8 ∧
          IsDefEqB (fun k => k ≤ 8) budSub env U' v' []
            ((VExpr.foralls (params ++ indices) (.sort resLvl)).instL ls1)
            ((VExpr.foralls (params ++ indices) (.sort resLvl)).instL ls2) (.sort u)) ∧
      (∀ (vCtors : List VInductCtor) (isImpredB' hasProjsB' : Bool),
        v2Stage3CheckOkCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps' lkIt
          params indices resLvl vCtors okInd isRecB isImpredB' isKB hasProjsB' hasLEB →
        ∀ us, us.length = lps'.length → okInd us →
          ∀ c ∈ vCtors, ∀ u ∈ c.fieldSorts, u.eval (fun i => us.getD i 0) + 1 ≤ 8) ∧
      (isRecB = false →
        (∀ us, us.length = lps'.length → okInd us →
          lps' = [] ∨
          (VTelescopeWFB (fun k => k ≤ 7) budSub env lps'.length (fun i => us.getD i 0) [] params ∧
           VTelescopeWFB (fun k => k ≤ 7) budSub env lps'.length (fun i => us.getD i 0)
             params.reverse indices)) ∧
        ∀ us, us.length = lps'.length → okInd us →
          let v := fun i => us.getD i 0
          ∀ ls1 : List VLevel, ls1.length = lps'.length → (∀ l ∈ ls1, l.WF lps'.length) →
            okInd (ls1.map (VLevel.eval v)) →
            (resLvl.inst ls1).eval v = 0 ∨
            ((resLvl.inst ls1).eval v + 1 ≤ 8 ∧
             (resLvl.inst ls1).Equiv (v2Obs_vLevelOfNat ((resLvl.inst ls1).eval v)))))
    (hFieldBr : ∀ (lps' : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel) (vCtors : List VInductCtor) (isKB hasLEB : Bool) (lkenv4 : LkEnv),
      (∃ np', LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt] false) →
      V2IndObsSt4Sem env lkenv lkenv4 lps' lkIt params indices resLvl vCtors isKB hasLEB →
      V2ObsBuildMinorFieldBridge env lps' lkIt params indices resLvl vCtors isKB hasLEB rt 0#64
        (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro))
    (hm3 : (LkLiveHeapInvCore rt H2 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      lkEnvLiveMem H2 envPtr lkenv ⋆
      SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw (blk + 400#64) ctxRaw
        opsRaw RoFrame ⋆ F2) m3)
    (hPreInd :
      let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw
        (blk + 400#64) ctxRaw opsRaw RoFrame
      v2AdAddInductiveSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
        (ctxRaw, rt, 0#64, envPtr, declPtr, opsRaw + 48#64, ()) m3
        (fun (rc, ()) m4 =>
          ∃ (eb : BitVec 32) (Re : Mem 64 → Prop),
            (cell (t := i32) (opsRaw + 48#64) eb ⋆ Re) m4 ∧
            (rc = 0#32 → eb = 0#32 →
              ∀ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
                v2IndExtractOutcome.{10} (fun k => k ≤ 8) budSub bud env
                  (fun _ _ _ _ _ _ => False) vd okInd lkenv' →
                ((vd.largeElim = true → vd.CanLargeElim) ∧
                 (vd.CanLargeElim → vd.largeElim = true)) ∧
                ∃ (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
                  LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
                  SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
                  (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
                    region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
        (fun _ _ _ _ => False))
    (hPre3 : lkCps (lkEnvAddDeclExtSpec Ψ_ad lkExprCheckStructuralSafeSpec
        lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
      (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) Q3 m3) :
    let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw
      (blk + 400#64) ctxRaw opsRaw RoFrame
    -- 1. Full `.inductDecl` `lk_env_add_decl` soundness + decl containment over LIVE Mode-V
    --    `hooks = blk + 400#64 ≠ 0#64`:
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
            LkEnvContainsDecl lkenv' (.inductDecl lps np tys isU) ∧
            VEnvContainsDecl env' (.inductDecl lps np tys isU) ∧
            LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
            SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
              region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
      (fun _ _ _ _ => False) ∧
    -- 2. Live-hook (`cfg.base.hooks = blk + 400#64 ≠ 0#64`) dynamic 12-pin `mv_kissat_cic`
    --    `lk_tc_accel_dispatch` soundness for every `v`:
    (∀ (v : Nat → Nat),
      ∃ cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv v
          (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0),
        cfg.base.tc = tc ∧
        cfg.base.hooks = blk + 400#64 ∧
        ∀ {actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins0 np0 tbl singH rsl0 ev0 csH0 pExec0
            e : BitVec 64} {pes0 : List PinEntryTuple} {mvM0 : UnivModeVBlob}
          {rest0 : Bag} {rawOuter0 : AllocMap} {F_outer0 F_call0 : Mem 64 → Prop}
          {H : LkHeapMap} {R_c : BitVec 64 → Nat} {A : AllocMap}
          {e' Aty : VExpr} {lps0 : List LkName} {Δ : VLCtx}
          {m : Mem 64} {Q : Post [i64]},
          mvM0.pins =
            ((kwPinSpecs kissatWorkCap8K 20).map fun p => ⟨p.name, p.expected, p.pinKind⟩) →
          (∀ eE H' res, lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20) →
            V2KissatLiveNb5Hit lkenv mvM0 H' eE res →
            V2MvKissatCicHitB8 C bud env (fun _ _ _ _ _ _ => False) lkenv v lps0 Δ symIdx
              H' eE res) →
          SfV2KissatLiveTcStateAt ro cfg pCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
            pins0 np0 tbl singH rsl0 ev0 csH0 pExec0 pes0 mvM0 rest0 rawOuter0 F_outer0
            H R_c A F_call0 m →
          denVOfHC (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps0 v H Δ e e' →
          HeapReach H (rcSupp (rcFull cfg.R_env R_c)) e →
          HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps0.length v
            Δ.toVCtx e' Aty →
          (∀ ar H' m',
            LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (rcFull cfg.R_env R_c)))
              (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
            SfV2KissatLiveTcStateAt ro cfg pCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
              pins0 np0 tbl singH rsl0 ev0 csH0 pExec0 pes0 mvM0 rest0 rawOuter0 F_outer0
              H' (if ar = 0#64 then R_c else rcAdd1 R_c ar) A F_call0 m' →
            (ar ≠ 0#64 →
              (∃ eE, LiveExprIn H e eE ∧
                V2KissatLiveNb5Hit lkenv mvM0 H' eE ar ∧
                V2DynHitSoundB8 (bud := bud) (env := env) (oc := fun _ _ _ _ _ _ => False)
                  (lkenv := lkenv) (v := v) (lps := lps0) (Δ := Δ)
                  (lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20)) H' eE ar) ∧
              ∃ r', denVOfHC (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps0 v
                  H' Δ ar r' ∧
                IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                  lps0.length v Δ.toVCtx e' r' Aty) →
            Q (ar, ()) m') →
          sfFullCompiledTcEnv Ψ_tc "lk_tc_accel_dispatch" [i64, i64] [i64] (tc, e, ()) m Q
            (fun _ _ _ _ => False) ∧
          sfMasterTcCbClosedEnv ro Ψ_tc "lk_tc_accel_dispatch" [i64, i64] [i64] (tc, e, ()) m Q
            (fun _ _ _ _ => False)) := by
  refine ⟨?_, fun v => ?_⟩
  · have hEntry := sfV2KissatMv_align_to_indEntryInv hrtNe hctxNe herrNe hEnvEd hTcTd hRef hDecl2
      hDeclR hV2 hSp hmRun
      (by fperm hm3 : (LkLiveHeapInvCore rt H2 ⋆ lkEnvLiveMem H2 envPtr lkenv ⋆ _) m3) hMpzB
      hIndGuard
    have hExt := v2Obs_ad_add_inductive_extract_fullyClosed_declContains
      (X := fun _ _ _ _ => False) deps apiPlain hL2Sub ro
      hL1Ro hB128 hL1Wf hSemM hSemA S hConst hInv3.2.1 hInv3.2.2.1 hS1Sem hS3Sem hFieldBr hEntry
      hPreInd
    refine sfV2Align_addDecl_ind_sound_declContains ro Ψ_ad hxb hΨm hL1 hShortNm hGd hΨM hΨA
      hM0 hA0 hDecl2 hInv3 hm3 ?_ hPre3
    refine hΨm _ _ _ _ _ _ _ (hΨAI _ m3 _ (fun _ _ _ _ => False) hExt) ?_
    rintro ⟨rc, ⟨⟩⟩ m4 ⟨⟨eb, Re, hme, hQok⟩, hExOk⟩
    refine ⟨eb, Re, hme, fun hrc0 heb0 => ?_⟩
    obtain ⟨vd, okInd, lkenv', hOut, hM⟩ := hExOk hrc0
    obtain ⟨hRep, H4, F4, hLe24, hOwn4, hCore4⟩ := hQok hrc0 heb0 vd okInd lkenv' hOut
    exact ⟨vd, okInd, lkenv', H4, F4, hOut, hRep, hM lps np tys isU rfl, hLe24, hOwn4, hCore4⟩
  · obtain ⟨cfg, hTcEq, hRtNe, hHkEq⟩ := hCfgOf v
    refine ⟨cfg, hTcEq, hHkEq,
      fun hPinsEq hHitToMv hState hd hRE heT hQ => ?_⟩
    rw [← hTcEq]
    refine sfV2Kissat_tcAccelDispatch_live_sound apiMv ro Ψ_in Ψ_tc Γbase hxbB hΨinM hΨtcM hΓ₀
      hΨNb hIp hTg hGt hGdB hNu hSl hSc hNe hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq hCkM
      hDqM hInc hDec hNat hNil hApp hMc hMkLit cfg hmE hB_cb (hHkEq ▸ hHooksNe) hCb0 hCbBind hRtNe
      hRecAr (fun eE H' res hLive => ?_) hState hd hRE heT hQ
    have hKw := kwPinSpecs_noMData_and_not_refl kissatWorkCap8K 20
    have hPasses : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20) :=
      lkEnvPinsMatch_to_lkSfEnvPassesPins hKw.1 (fun p hp => (hKw.2.2.2 p hp).2)
        (hPinsEq ▸ hLive.1)
    exact (v2MvKissatCicHitB8_to_dynHitSound hInv3.2.1
      (hHitToMv eE H' res hPasses hLive)).1

end

#assert_std3 sfV2Align_addDecl_ind_sound_declContains
#assert_std3 sfV2Plain_align_to_indEntryInv
#assert_std3 sfV2KissatMv_align_to_indEntryInv
#assert_std3 sfV2Plain_hAdSound_ind_declContains
#assert_std3 sfV2KissatMv_hAdSound_ind_declContains

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage13SemZone
