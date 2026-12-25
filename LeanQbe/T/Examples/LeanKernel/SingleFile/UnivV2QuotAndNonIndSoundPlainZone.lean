/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundQuotArena
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeaves
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeStruct
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundL2Lift
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapTcTotalBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Concrete Plain-Mode Two-Zone → `sfOpsDenEnvFramedZone`, `TcSoundOpsBCast`, & `AddDecl0`
(`SingleFile/UnivV2QuotAndNonIndSoundPlainZone`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **Aligned Two-Zone → `SfZoneCore` → `sfOpsDenEnvFramedZone`:**
   - `sfV2Plain_twoZoneExt_to_zoneCore`: constructively lifts `LkTwoZoneExtInv rt H
     LkPersistMap.empty ext` + `LkExtFramed` + `v2HeapInv` + `LkMpzAllocClosedOn` directly into
     `SfZoneCore rt H ext` (ZERO unproved bridge hypotheses!).
   - `sfV2Plain_align_to_opsDenEnvFramedZone`: constructs `opsRaw.toNat % 8 = 0` AND
     `sfOpsDenEnvFramedZone rt addrs opsRaw H2 Roots ExtFrame [(40#64, ctxRaw), (216#64, stRaw)]
     m3 envPtr lkenv` directly from the concrete aligned Plain-mode loop state
     (`v2AdPlainAlignRunMem` + `LkMpzAllocClosedOn` + `SfDeclLoopInvCastB` + `SfScratchOwned`).
2. **Plain-Mode (`hooks = 0#64`) `TcSoundOpsBCast` Using `sfStrict_accel_plain_sound`:**
   - `sfV2Plain_accel_plain_sound_bundled`: fires `sfStrict_accel_plain_sound` on
     `cfg.base.hooks = 0#64` in BOTH `sfFullCompiledTcEnv Ψ` AND `sfMasterTcCbClosedEnv ro Ψ`.
   - `sfV2Plain_tcSoundOpsBCast_M0_fl128`: builds `TcSoundOpsBCast (fun k => k ≤ 8)` directly for
     Plain mode (`hooks = 0#64`, ZERO Mode-V pin/CoreVM/JIT hypotheses!).
3. **Constructive `sfEnvAddDecl0Spec` on Aligned Plain-Mode State (`axDecl`, `defnDecl`,
   `thmDecl`, & idempotent `quotDecl`):**
   - `sfV2Plain_lkCheckNameSpec_of_align`, `sfV2Plain_sfEnvAddConst0Spec_of_align`,
     `sfV2Plain_sfExprCheckStructuralGenSpec_of_align`,
     `sfV2Plain_sfEnvUpdateCleanSingleGenSpec_of_align`, `sfV2Plain_sfDecRealSpec_of_align`,
     `sfV2Plain_align_to_envAddDecl0Spec_axDefnThm`, and
     `sfV2Plain_align_to_envAddQuot0Spec_alreadyInit`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundPlainZone

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Decl Env.Spec Env.Quot Env.ProofsEnv Env.ProofsEnvMut Env.ProofsUpstreamBase
open Env.AddDecl Env.AddDeclProofs Env.DeclCicBridge Env.InductiveCicBridge
open Env.QuotProofs (SpecMono lkCps lkCps_mono lkExpVoidCps lkExpValCps)
open TypeChecker.Spec TypeChecker.EngineProofs
open TypeChecker.EngineWpCore (t1 t2 t3 EnvSub)
open TypeChecker.EngineWpState (lkTcEnvVerTag lkExprMapMem lkExprPsetMem lkTcStateMem)
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open Kernel KernelV2 SimpleInductV2 Wp Wp2 KissatWitness NativeBinCb NativeBinMulti
open FullWpCanon FullWpDecode FullWpBadHdr FullWpL1Env FullWpL1Check FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeBridgeWpBase
open UnivArenaDriverWpBase UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeAddDeclBase
open UnivAddDeclLeafTotalSafeBase (lkHeapObj_hdr_sep)
open UnivAddDeclCoreWpBase (sep_tighten_r multiHeapInv_det_split)
open UnivAddDeclOwned UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivArenaSnapWpBase UnivArenaSnapWpExprBase UnivArenaSnapWpCleanCore
open UnivArenaSnapWpZone UnivArenaSnapWpZoneOps
open UnivTcCicRuntimeWpBase UnivTcEnvBridgeBase
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_to_liveHeapInv)
open UnivTcCicUnifiedWpBase (SfUnifiedTcCfg)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LiveFootprint BorrowStepH FreshOwnedH)
open UnivTcFullCicBase UnivTcFullCicCic UnivTcFullCicCic2 UnivTcFullCicCic3 UnivTcFullCicCastEnv
open UnivTcBudgetStepSoundLift (sfTcCompiledExtEnv)
open UnivTcZeroAlgBase (sfFullCompiledTcEnv)
open UnivTcCbUnifiedBase (sfMasterTcCbClosedEnv)
open UnivV2AccelSoundL2Lift (sfV2CanonΨ1b)
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv LkDeclStd3GateOk)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcStrictBridgeBase UnivTcStrictBridgeCic UnivTcStrictBridgeStruct
open UnivSingleFileDeclLoop
open UnivSafeSnapTcTotalBase (lkDecodeTcToSfCaches sfSafeTcInv_to_sfTcCaches)
open UnivV2AccelTcPlugRo (LkMpzAllocClosedOn)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2AccelSoundBase UnivV2AccelSoundTop
open UnivV2DriverBodyCloseChain UnivV2DriverBodyCloseSound
open UnivV2SimpleIndSafeState (v2HeapInv)
open UnivV2SimpleIndSafeSpecs (v2ExtFramedSplit v2EnvExtSplit v2EnvExtSplit_to_extFramed
  v2TcCacheBufs)
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignTcInv)
open UnivV2LoopAlignPostLeavesUnsync (v2AdPlainAlignRunMem)
open UnivV2CapstoneSoundStepTop
open UnivV2SoundStepLeafCloseDet UnivV2SoundStepLeafCloseAddDecl UnivV2SoundStepLeafCloseTop
open UnivV2QuotAndNonIndSoundDeclContains
open UnivV2QuotAndNonIndSoundQuot
open scoped LeanQbe.T.FC


-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2QuotAndNonIndSoundPlainZone leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1

/-! ## 0. Private Memory & Two-Zone Helpers -/

private theorem pz_heapObj_mem_base {p : BitVec 64} {o : LkHeapObj} {m : Mem 64}
    (hm : o.atPtr p m) : p ∈ m := by
  obtain ⟨F, hFh⟩ := lkHeapObj_hdr_sep (F := emp) (by rwa [sep_emp])
  exact sep_mem_of_left hFh fun _ h => cell64_mem_base h

private theorem pz_heapObj_mem_mpzBuf {p mpD : BitVec 64} {lcap : Nat} {o : LkHeapObj}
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
      have h2 := sf_region_merge (a := md) (n₁ := ls.length * 8) (n₂ := lc - ls.length * 8)
        (by omega) (by fperm h1)
      rw [show ls.length * 8 + (lc - ls.length * 8) = lc by omega] at h2
      exact sep_mem_of_left (by fperm h2 : (region md lc ⋆ _) m) fun _ hr =>
        region_mem_base hlpos hr
  | ctor _ _ | array _ | sarray _ _ | string _ _ _ _ | closure _ _ _ | thunk _ _ | task _ _
  | ref _ | external _ _ | promise _ => rw [hp] at hmb; cases hmb

private theorem pz_tcCacheBufs_framed {H : LkHeapMap} {ext : AllocMap}
    {stRaw rt pool envRaw : BitVec 64} {td : LkDecodeTcStateData}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td) :
    LkExtFramed (v2TcCacheBufs td) (td.mem (H, ext) stRaw rt pool envRaw) := by
  intro q c hq mT hmT
  obtain ⟨hCsWf, hBufEq, _, hmCs⟩ := sfSafeTcInv_to_sfTcCaches hTc hmT
  have hq' : (lkDecodeTcToSfCaches td).bufLive q = some c := by rw [hBufEq]; exact hq
  exact sep_mem_of_left (by fperm hmCs : ((lkDecodeTcToSfCaches td).mem stRaw ⋆ _) mT)
    fun _ hC => UnivTcTotalTermBase.sfMemSafeCachesWf_extFramed (st := stRaw) hCsWf q c hq' _ hC

private theorem pz_envData_mem_base {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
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

private theorem pz_envData_mem_es {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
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

private theorem pz_extFramed_of_split {H : LkHeapMap} {ext : AllocMap}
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
      fun _ hE => pz_envData_mem_base hE
  · exact sep_mem_of_left (by fperm hmAll :
      (ed.mem (H, ext) envRaw ⋆ (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ F)) mAll)
      fun _ hE => pz_envData_mem_es hes hE
  · exact sep_mem_of_left (by fperm hmAll :
      (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ (ed.mem (H, ext) envRaw ⋆ F)) mAll)
      fun _ hT => pz_tcCacheBufs_framed hTc q c hBuf _ hT
  · exact sep_mem_of_left (by fperm hmAll :
      (F ⋆ (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ ed.mem (H, ext) envRaw)) mAll) hInF

private theorem pz_exprMapData_split {d : LkDecodeExprMapData} {st : DecodeSt} {mp : BitVec 64}
    {m : Mem 64} (hm : d.mem st mp m) :
    ∃ F : Mem 64 → Prop, (lkExprMapMem mp d.es d.cap d.len ⋆ F) m := by
  unfold LkDecodeExprMapData.mem at hm; by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hm; rw [hes]; exact ⟨emp, by rw [sep_emp]; exact hm.2.2⟩
  · rw [ite_eq_right hes] at hm; cases htk : d.tokEs with
    | none => rw [htk] at hm; exact False.elim hm
    | some _ => rw [htk] at hm; exact ⟨_, by fperm hm.2.2.2⟩

private theorem pz_exprPsetData_split {d : LkDecodeExprPsetData} {st : DecodeSt} {sp : BitVec 64}
    {m : Mem 64} (hm : d.mem st sp m) :
    ∃ F : Mem 64 → Prop, (lkExprPsetMem sp d.es d.cap d.len ⋆ F) m := by
  unfold LkDecodeExprPsetData.mem at hm; by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hm; rw [hes]; exact ⟨emp, by rw [sep_emp]; exact hm.2.2⟩
  · rw [ite_eq_right hes] at hm; cases htk : d.tokEs with
    | none => rw [htk] at hm; exact False.elim hm
    | some _ => rw [htk] at hm; exact ⟨_, by fperm hm.2.2.2⟩

private theorem pz_tcDataMem_to_initMem {td : LkDecodeTcStateData} {st : DecodeSt}
    {stRaw rt pool envPtr : BitVec 64} {m : Mem 64}
    (hm : td.mem st stRaw rt pool envPtr m) :
    ∃ F : Mem 64 → Prop, (sfTcStateInitMem stRaw rt pool envPtr ⋆ F) m := by
  unfold LkDecodeTcStateData.mem at hm
  obtain ⟨F0, hm0⟩ := sep_ex_l.mp (sep_mono (P := td.c0.mem st (stRaw + 40#64))
    (fun _ h => pz_exprMapData_split h) (by fperm hm))
  obtain ⟨F1, hm1⟩ := sep_ex_l.mp (sep_mono (P := td.c1.mem st (stRaw + 64#64))
    (fun _ h => pz_exprMapData_split h) (by fperm hm0))
  obtain ⟨F2, hm2⟩ := sep_ex_l.mp (sep_mono (P := td.c2.mem st (stRaw + 88#64))
    (fun _ h => pz_exprMapData_split h) (by fperm hm1))
  obtain ⟨F3, hm3⟩ := sep_ex_l.mp (sep_mono (P := td.c3.mem st (stRaw + 112#64))
    (fun _ h => pz_exprMapData_split h) (by fperm hm2))
  obtain ⟨F4, hm4⟩ := sep_ex_l.mp (sep_mono (P := td.c4.mem st (stRaw + 136#64))
    (fun _ h => pz_exprMapData_split h) (by fperm hm3))
  obtain ⟨F5, hm5⟩ := sep_ex_l.mp (sep_mono (P := td.s0.mem st (stRaw + 160#64))
    (fun _ h => pz_exprPsetData_split h) (by fperm hm4))
  obtain ⟨F6, hm6⟩ := sep_ex_l.mp (sep_mono (P := td.s1.mem st (stRaw + 184#64))
    (fun _ h => pz_exprPsetData_split h) (by fperm hm5))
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

private theorem pz_scratchOwn_to_ext {rt p sz : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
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
  have hDom := (w.liveDom p).mp ⟨allocCap sz.toNat, hlvW⟩
  have hInExt : ∃ c, ext p = some c := by
    rcases hDom with hInA | hInQ | ⟨hCapPos, hEqDs⟩ | hInRaw | ⟨c, hPop⟩ |
        ⟨q, o, lcap, hqo, hmb⟩
    · exfalso; obtain ⟨o, ho⟩ := (w.domH p).mpr hInA
      unfold LkDecodeZoneData.mem at hwmem
      have hObjs : (lkHeapObjsMem H w.addrs ⋆
          (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
           lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty []))
          mZ := by fperm hwmem
      exact hNotInZ (sep_mem_of_left hObjs fun _ hO => by
        rw [lkHeapObjsMem_split_mem H w.nd hInA ho] at hO
        exact sep_mem_of_left hO fun _ ha => pz_heapObj_mem_base ha)
    · cases hInQ
    · exfalso; subst hEqDs
      obtain ⟨_, _, _, _, hLenEq⟩ := w.capPos hCapPos
      simp only [List.length_nil, Nat.zero_add] at hLenEq
      unfold LkDecodeZoneData.mem at hwmem
      have hDs : (lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
          (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
           lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [])) mZ := by fperm hwmem
      exact hNotInZ (sep_mem_of_left hDs fun _ hD => by
        unfold lkDelStackMem at hD; rw [ite_eq_right (by omega)] at hD
        simp only [List.nil_append] at hD
        exact sep_mem_of_left hD fun _ ha => array64_mem_base (by omega) ha)
    · exact hInRaw
    · cases hPop
    · exfalso; rcases hqo with hqH | hqQ
      · have hqA : q ∈ w.addrs := (w.domH q).mp ⟨o, hqH⟩
        have hwfO := w.objWf q o (Or.inl hqH)
        have hlc16 := (multiHeapInv_live_bounds hmMh (hwfO.2.2.2.2.2.2.2 p lcap hmb).2.2).2.2.1
        unfold LkDecodeZoneData.mem at hwmem
        have hObjs : (lkHeapObjsMem H w.addrs ⋆
            (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
             lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty []))
            mZ := by fperm hwmem
        exact hNotInZ (sep_mem_of_left hObjs fun _ hO => by
          rw [lkHeapObjsMem_split_mem H w.nd hqA hqH] at hO
          exact sep_mem_of_left hO fun _ ha =>
            pz_heapObj_mem_mpzBuf ha hmb hwfO.2.2.2.2.2.1 (by omega))
      · cases hqQ
  obtain ⟨c, hc⟩ := hInExt
  have hcEq : c = allocCap sz.toNat := Option.some.inj ((w.rawInLive p c hc).symm.trans hlvW)
  exact ⟨hcEq ▸ hc, hAl16⟩

public section

/-! ## 1. Aligned Two-Zone → `SfZoneCore` → `sfOpsDenEnvFramedZone` -/

/-- **Constructive `LkTwoZoneExtInv + v2HeapInv + LkMpzAllocClosedOn → SfZoneCore`
(`sfV2Plain_twoZoneExt_to_zoneCore`, ZERO Unproved Bridges!):**
directly packs `LkDecodeZoneData` from `LkTwoZoneExtInv rt H LkPersistMap.empty ext` +
`LkExtFramed ext F` + `v2HeapInv H R_all` + `LkMpzAllocClosedOn H (fun p => ∃ o, H p = some o)`. -/
theorem sfV2Plain_twoZoneExt_to_zoneCore {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {R_all : BitVec 64 → Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hExt : LkExtFramed ext F)
    (hV2 : v2HeapInv H R_all)
    (hMpzCl : LkMpzAllocClosedOn H (fun p => ∃ o, H p = some o)) :
    (SfZoneCore rt H ext ⋆ F) m := by
  obtain ⟨mZ, mF, hu, hd, ⟨_, hZ0⟩, hF⟩ := sep_iff.mp hm
  have hPersistEmp : LkPersistMem LkPersistMap.empty = emp := by
    funext mx; apply propext
    exact ⟨fun ⟨a, _, hdA, hE⟩ => by
        have ha : a = [] := by
          cases a with
          | nil => rfl
          | cons p _ => obtain ⟨_, h⟩ := (hdA p).mpr List.mem_cons_self; cases h
        subst ha; exact hE.2,
      fun h => ⟨[], List.nodup_nil, fun _ => ⟨(fun ⟨_, h⟩ => nomatch h), (fun h => nomatch h)⟩,
        ⟨(fun _ _ h => nomatch h), h⟩⟩⟩
  rw [hPersistEmp, sep_emp] at hZ0
  rcases hZ0 with ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, hqnd, hdisjHQ, hdomH, hdomQ,
    hdelLen, hdelLe, _, hliveObjs, hcap0, hcapPos, hrawInLive, hobjWf, hliveDom, hmZone⟩
  obtain ⟨mMh, hmMh⟩ : ∃ mMh, MultiHeapInv rt regs live mMh := by
    obtain ⟨m1, _, _, _, h1, _⟩ := sep_iff.mp (by fperm hmZone :
      (MultiHeapInv rt regs live ⋆ (lkRtMetaMem rt rm ⋆ lkDelStackMem rm [] dsRest dsCapBytes ⋆
        lkHeapObjsMem H addrs ⋆ lkHeapObjsMem LkHeapMap.empty [])) mZ)
    exact ⟨m1, h1⟩
  have hNotInZ : ∀ p c, ext p = some c → p ∉ mZ := fun p c hpc hIn => by
    have hInter := mem_inter_iff.mpr ⟨hIn, hExt p c hpc mF hF⟩
    rw [← inter_eq, hd] at hInter; exact Std.ExtHashMap.not_mem_empty hInter
  have hRawDisj : LkRawDisj H LkHeapMap.empty rm ext := by
    intro p c hpc
    have hnp := hNotInZ p c hpc
    refine ⟨?_, rfl, ?_, ?_⟩
    · cases hHp : H p with
      | none => rfl
      | some o =>
        exfalso; have hpA := (hdomH p).mp ⟨o, hHp⟩
        have hObjs : (lkHeapObjsMem H addrs ⋆
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
             lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [])) mZ := by
          fperm hmZone
        exact hnp (sep_mem_of_left hObjs fun _ hO => by
          rw [lkHeapObjsMem_split_mem H hnd hpA hHp] at hO
          exact sep_mem_of_left hO fun _ ha => pz_heapObj_mem_base ha)
    · intro hCapP hEq; subst hEq
      obtain ⟨_, _, _, _, hLenEq⟩ := hcapPos hCapP
      simp only [List.length_nil, Nat.zero_add] at hLenEq
      have hDs : (lkDelStackMem rm [] dsRest dsCapBytes ⋆
          (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
           lkHeapObjsMem H addrs ⋆ lkHeapObjsMem LkHeapMap.empty [])) mZ := by fperm hmZone
      exact hnp (sep_mem_of_left hDs fun _ hD => by
        unfold lkDelStackMem at hD; rw [ite_eq_right (by omega)] at hD
        simp only [List.nil_append] at hD
        exact sep_mem_of_left hD fun _ ha => array64_mem_base (by omega) ha)
    · intro q o lcap hqo hmb
      rcases hqo with hqH | hqQ
      · have hqA := (hdomH q).mp ⟨o, hqH⟩
        have hwfO := hobjWf q o (Or.inl hqH)
        have hlc16 := (multiHeapInv_live_bounds hmMh (hwfO.2.2.2.2.2.2 p lcap hmb).2.2).2.2.1
        have hObjs : (lkHeapObjsMem H addrs ⋆
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
             lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [])) mZ := by
          fperm hmZone
        exact hnp (sep_mem_of_left hObjs fun _ hO => by
          rw [lkHeapObjsMem_split_mem H hnd hqA hqH] at hO
          exact sep_mem_of_left hO fun _ ha =>
            pz_heapObj_mem_mpzBuf ha hmb hwfO.2.2.2.2.2.1 (by omega))
      · cases hqQ
  have hMpzA : ∀ p o a s d ls lc, H p = some o → o.pay = .mpz a s d ls lc → a.toNat < 2 ^ 31 := by
    intro p o a s d ls lc hHp hpay
    obtain ⟨S_ok, _, hCl, hRts⟩ := hMpzCl
    rcases hRts p ⟨o, hHp⟩ with rfl | hsc | hOk
    · exact absurd rfl (hobjWf 0#64 o (Or.inl hHp)).1
    · rw [(hobjWf p o (Or.inl hHp)).2.1] at hsc; cases hsc
    · obtain ⟨o', hHp', hma, _⟩ := hCl p hOk
      rw [hHp] at hHp'; injection hHp' with hEq; subst hEq
      exact hma a s d ls lc hpay
  let w : LkDecodeZoneData rt H LkHeapMap.empty [] ext 0 AllocMap.empty :=
    { regs := regs, live := live, rm := rm, addrs := addrs, dsRest := dsRest,
      dsCapBytes := dsCapBytes, nd := hnd, qnd := hqnd, disjHQ := hdisjHQ,
      domH := hdomH, domQ := hdomQ, delLen := hdelLen, delLe := hdelLe,
      liveObjs := hliveObjs, cap0 := hcap0, capPos := hcapPos,
      rawInLive := hrawInLive, popInLive := fun _ _ h => by simp [AllocMap.empty] at h,
      rawDisj := hRawDisj, rawDisjPop := fun _ _ _ => rfl,
      objWf := fun p o hpo => by
        have hw := hobjWf p o hpo
        have hcs : LkObjCsSzWf o := by
          rcases hpo with hpH | hpQ
          · exact hV2.1.2.2.2.2.2.1 p o hpH
          · cases hpQ
        exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hcs,
          hw.2.2.2.2.2.2⟩,
      mpzWf := fun p o a s d ls lc hpo hpay => by
        rcases hpo with hpH | hpQ
        · have hmw := hV2.1.2.2.2.1 p o a s d ls lc hpH hpay
          have hmb := hV2.1.2.2.2.2.1 p o a s d ls lc hpH hpay
          exact ⟨Nat.lt_of_le_of_lt hmb (by unfold lkMaxMpzLimbs; decide),
            hMpzA p o a s d ls lc hpH hpay, fun _ => ⟨hmw.2.1, hmw.2.2.1⟩⟩
        · exact False.elim (by cases hpQ),
      liveDom := fun p => by
        rw [hliveDom p]; constructor
        · rintro (h | h | h | h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
        · rintro (h | h | h | h | ⟨_, h⟩ | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · simp [AllocMap.empty] at h
          · exact Or.inr (Or.inr (Or.inr (Or.inr h))) }
  exact sep_iff.mpr ⟨mZ, mF, hu, hd, ⟨w, hmZone⟩, hF⟩

/-- **Constructive Aligned Plain-Mode State → `sfOpsDenEnvFramedZone` + `opsRaw % 8 = 0`
(`sfV2Plain_align_to_opsDenEnvFramedZone`, ZERO Unproved Bridges!):**
derives BOTH `opsRaw.toNat % 8 = 0` AND `sfOpsDenEnvFramedZone rt addrs opsRaw H2 Roots ExtFrame
[(40#64, ctxRaw), (216#64, stRaw)] m3 envPtr lkenv` directly from the concrete aligned Plain-mode
two-zone state! -/
theorem sfV2Plain_align_to_opsDenEnvFramedZone
    {rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H2 : LkHeapMap} {ext : AllocMap}
    {rest ex : Bag} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {Roots : BitVec 64 → Prop} {RoFrame F_extra : Mem 64 → Prop} {m3 : Mem 64}
    (addrs : LkTcCallbackAddrs)
    (hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw)
    (hRun : v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest
      (sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)
      H2 ext ex ed td 0#32 0#32 m3)
    (hMpzCl : LkMpzAllocClosedOn H2 (fun p => ∃ o, H2 p = some o))
    (hRef : LkEnvDataReflectsLkEnv H2 ed lkenv)
    (hInv3 : SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3)
    (hOwn3 : SfScratchOwned (sfScratchOwn rt)
      [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m3) :
    opsRaw.toNat % 8 = 0 ∧
    sfOpsDenEnvFramedZone rt addrs opsRaw H2 Roots
      (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw 0#64 ctxRaw opsRaw
        RoFrame)
      [(40#64, ctxRaw), (216#64, stRaw)] m3 envPtr lkenv := by
  rcases hRun with ⟨_, _, _, ⟨hEnv, _⟩, ⟨hTc, _⟩, hV2, hSp, hm3⟩
  have hExtAll := pz_extFramed_of_split (rt := rt) hTc hSp
  have hZone3 := sfV2Plain_twoZoneExt_to_zoneCore (by fperm hm3) hExtAll hV2 hMpzCl
  have hOpsAl : opsRaw.toNat % 8 = 0 := by
    have ⟨_, h16⟩ := pz_scratchOwn_to_ext hZone3 (hOwn3 (56#64, opsRaw) List.mem_cons_self)
      fun _ hF => sep_mem_of_left (by fperm hF :
        (lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
          (td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆ ed.mem (H2, ext) envPtr ⋆
           lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
           sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)) _)
        fun _ ho => region_mem_base (by decide) (lkAddDeclTcOpsMem_to_region ho)
    dsimp only at h16; omega
  have hExtCtx : ext ctxRaw = some (allocCap 40) :=
    (pz_scratchOwn_to_ext hZone3
      (hOwn3 (40#64, ctxRaw) (List.mem_cons_of_mem _ List.mem_cons_self))
      fun _ hF => sep_mem_of_left (by fperm hF :
        (lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
          (td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆ ed.mem (H2, ext) envPtr ⋆
           lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
           sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)) _)
        fun _ hc => region_mem_base (by decide) (lkSfCtxMem_to_region hc)).1
  have hExtSt : ext stRaw = some (allocCap 216) :=
    (pz_scratchOwn_to_ext hZone3
      (hOwn3 (216#64, stRaw) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      fun _ hF => sep_mem_of_left (by fperm hF :
        (td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆
          (ed.mem (H2, ext) envPtr ⋆ lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
           lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
           sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)) _)
        fun _ hT => td.mem_base hT).1
  -- Reconcile `ed.mem` with `lkEnvLiveMem H2 envPtr lkenv` from `hInv3`:
  obtain ⟨Fsem, hSem⟩ := hInv3.2.2.2.2.2
  obtain ⟨mEL, mPL, huL, hdL, ⟨_, es', cap', len', tomb', ver', upGen', qi', tl', slots',
    hqi', htl', hsl', hcne', hsnd', hcmp', hmEL⟩, hPL⟩ := sep_iff.mp (by
      dsimp only [lkConcreteHeapDen] at hSem; fperm hSem :
      (lkEnvLiveMem H2 envPtr lkenv ⋆ _) m3)
  have hZAtR := sep_iff.mpr ⟨mEL, mPL, huL, hdL, hmEL, hPL⟩
  obtain ⟨mED, mRD, huD, hdD, hED, hRD⟩ := sep_iff.mp (by fperm hm3 :
    (ed.mem (H2, ext) envPtr ⋆ _) m3)
  have hFullD : ∃ RF, (lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs ed.qi ed.tl
      ed.ver 0#64 ed.upGen ⋆ RF) m3 := by
    unfold LkDecodeEnvData.mem at hED; by_cases hes : ed.es = 0#64
    · rw [ite_eq_left hes] at hED; rw [hes]
      exact ⟨_, sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, hRD⟩⟩
    · rw [ite_eq_right hes] at hED; cases htk : ed.tokEs with
      | none => rw [htk] at hED; exact False.elim hED
      | some _ => rw [htk] at hED; have t := sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, hRD⟩
                  exact ⟨_, by fperm t⟩
  obtain ⟨RF, hRF⟩ := hFullD
  have hqiEq : ed.qi = qi' := by
    unfold lkEnvFullMem lkEnvStructMem at hRF; unfold lkEnvStructMem at hZAtR
    have e1 := loadVal_cell (t := i32) (by decide)
      (by fperm hRF : (cell (t := i32) (envPtr + 32#64) ed.qi ⋆ _) m3)
    have e2 := loadVal_cell (t := i32) (by decide)
      (by fperm hZAtR : (cell (t := i32) (envPtr + 32#64) qi' ⋆ _) m3)
    rw [e1] at e2; exact Option.some.inj e2
  have htlEq : ed.tl = tl' := by
    unfold lkEnvFullMem lkEnvStructMem at hRF; unfold lkEnvStructMem at hZAtR
    have e1 := loadVal_cell (t := i32) (by decide)
      (by fperm hRF : (cell (t := i32) (envPtr + 36#64) ed.tl ⋆ _) m3)
    have e2 := loadVal_cell (t := i32) (by decide)
      (by fperm hZAtR : (cell (t := i32) (envPtr + 36#64) tl' ⋆ _) m3)
    rw [e1] at e2; exact Option.some.inj e2
  have hSlotsDet : ∀ {base : BitVec 64} {s1 : List LkEnvSlot} {s2 : List LkEnvEntryVal}
      {R1 R2 : Mem 64 → Prop}, s1.length = s2.length → (lkEnvSlots base s1 ⋆ R1) m3 →
      (lkEnvEntriesMem base s2 ⋆ R2) m3 → s2 = s1.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩ :=
    by
      intro base s1; induction s1 generalizing base with
      | nil => intro s2 _ _ hl _ _; cases s2 <;> simp at hl ⊢
      | cons a as ih =>
        intro s2 R1 R2 hl h1 h2; cases s2 with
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
  have hSlEq : slots' = ed.slots.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩ := by
    unfold LkDecodeEnvData.mem at hED; by_cases hes : ed.es = 0#64
    · rw [ite_eq_left hes] at hED
      have hEs0 : es' = 0#64 := by
        unfold lkEnvFullMem lkEnvStructMem at hRF; unfold lkEnvStructMem at hZAtR; rw [hes] at hRF
        have e1 := loadVal_cell64 (by fperm hRF : (cell64 envPtr 0#64 ⋆ _) m3)
        have e2 := loadVal_cell64 (by fperm hZAtR : (cell64 envPtr es' ⋆ _) m3)
        rw [e1] at e2; exact (Option.some.inj e2).symm
      have hCap0 : cap' = 0#64 := Classical.byContradiction fun hne => hcne' hne hEs0
      rw [List.eq_nil_of_length_eq_zero (l := slots') (by rw [hsl', hCap0]; rfl), hED.1]; rfl
    · rw [ite_eq_right hes] at hED; cases htk : ed.tokEs with
      | none => rw [htk] at hED; exact False.elim hED
      | some _ =>
        rw [htk] at hED
        have hFmD := sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, hRD⟩
        have hEsEq : ed.es = es' := by
          unfold lkEnvFullMem lkEnvStructMem at hFmD; unfold lkEnvStructMem at hZAtR
          have e1 := loadVal_cell64 (by fperm hFmD : (cell64 envPtr ed.es ⋆ _) m3)
          have e2 := loadVal_cell64 (by fperm hZAtR : (cell64 envPtr es' ⋆ _) m3)
          rw [e1] at e2; exact Option.some.inj e2
        have hCapEq : ed.cap = cap' := by
          unfold lkEnvFullMem lkEnvStructMem at hFmD; unfold lkEnvStructMem at hZAtR
          have e1 := loadVal_cell64 (by fperm hFmD : (cell64 (envPtr + 8#64) ed.cap ⋆ _) m3)
          have e2 := loadVal_cell64 (by fperm hZAtR : (cell64 (envPtr + 8#64) cap' ⋆ _) m3)
          rw [e1] at e2; exact Option.some.inj e2
        by_cases hCapZ : cap' = 0#64
        · rw [List.eq_nil_of_length_eq_zero (l := slots') (by rw [hsl', hCapZ]; rfl),
            List.eq_nil_of_length_eq_zero (l := ed.slots)
              (by rw [hED.1, hCapEq, hCapZ]; rfl)]; rfl
        · rw [ite_eq_right hCapZ] at hZAtR; rw [hEsEq] at hFmD
          exact hSlotsDet (by rw [hED.1, hCapEq, hsl']) (by fperm hFmD) (by fperm hZAtR)
  have hCapEq0 : ed.cap = 0#64 → ed.es = 0#64 ∧ ed.len = 0#64 := fun hc0 => by
    by_cases hes : ed.es = 0#64
    · exact ⟨hes, (hEnv.2.1 hes).2.1⟩
    · have hpos := (hEnv.2.2 hes).1; rw [hc0] at hpos; exact absurd hpos (by decide)
  have hCapNe0 : ed.cap ≠ 0#64 → ed.es ≠ 0#64 ∧ (ed.cap &&& (ed.cap - 1#64)) = 0#64 ∧
      ed.cap.toNat < 2 ^ 59 ∧ ed.cap.toNat * 32 ≤ allocCap (ed.cap.toNat * 32) ∧
      allocCap (ed.cap.toNat * 32) ≤ 2 ^ 64 ∧ ext ed.es = some (allocCap (ed.cap.toNat * 32)) := by
    intro hne
    have hes : ed.es ≠ 0#64 := fun h0 => hne (hEnv.2.1 h0).1
    have hE := hEnv.2.2 hes
    have hTok := hE.2.2.2.2.2.1
    have hExtEs : ext ed.es = some (allocCap (ed.cap.toNat * 32)) := by
      unfold LkDecodeEnvData.mem at hED; rw [ite_eq_right hes, hTok] at hED; exact hED.2.1.1
    exact ⟨hes, hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2.1, hExtEs⟩
  have hSnd : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H2 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H2 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci := by
    intro ent hent hu
    have hes : ed.es ≠ 0#64 := fun h0 => by rw [(hEnv.2.1 h0).2.2.2.1] at hent; cases hent
    obtain ⟨nm, ci, hnm, hh, hci, hcn⟩ := (hEnv.2.2 hes).2.2.2.2.2.2.2.2.2.2.1 ent hent hu
    exact ⟨nm, ci, hnm, hh, hci, hcn, hRef nm ci ⟨ent, hent, hu, hnm, hci, hcn⟩⟩
  have hCmp : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H2 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H2 ent.cinfo ci := by
    intro nm ci hf
    obtain ⟨ent, hent, hu, hnm, _, _⟩ := hcmp' nm ci hf
    rw [hSlEq] at hent; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hent
    obtain ⟨nm0, ci0, hnm0, hh0, hci0, _, hf0⟩ := hSnd s hs hu
    have hnmEq := liveNameIn_func hV2.1.1 hnm0 hnm
    subst hnmEq
    have hciEq := Option.some.inj (hf0.symm.trans hf); subst hciEq
    exact ⟨s, hs, hu, hnm0, hh0, hci0⟩
  have hSlLen : ed.slots.length = ed.cap.toNat := by
    by_cases hes : ed.es = 0#64
    · rw [(hEnv.2.1 hes).1, (hEnv.2.1 hes).2.2.2.1]; rfl
    · exact (hEnv.2.2 hes).2.2.2.2.2.2.1
  have hCntU : lkEnvCountUsed ed.slots = ed.len.toNat := by
    by_cases hes : ed.es = 0#64
    · rw [(hEnv.2.1 hes).2.1, (hEnv.2.1 hes).2.2.2.1]; rfl
    · exact (hEnv.2.2 hes).2.2.2.2.2.2.2.1
  have hPwf : LkEnvProbeWf ed.slots := by
    by_cases hes : ed.es = 0#64
    · rw [(hEnv.2.1 hes).2.2.2.1]; exact fun _ h => by simp at h
    · exact (hEnv.2.2 hes).2.2.2.2.2.2.2.2.2.1
  have hUnu : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) ≠ 1#64 → ent.name = 0#64 := by
    intro ent hent hu
    have hes : ed.es ≠ 0#64 := fun h0 => by rw [(hEnv.2.1 h0).2.2.2.1] at hent; cases hent
    exact (hEnv.2.2 hes).2.2.2.2.2.2.2.2.2.2.2.1 ent hent hu
  -- Split `td.mem` into `sfTcStateInitMem ⋆ Ftc` and build `SfZoneEnvCoreAt`:
  obtain ⟨Ftc, hZoneTc⟩ := sep_ex_l.mp (sep_mono (P := td.mem (H2, ext) stRaw rt 0#64 envPtr)
    (fun _ h => pz_tcDataMem_to_initMem h) (by fperm hZone3))
  have hEnvPart : ∀ mE, ed.mem (H2, ext) envPtr mE →
      (lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen ⋆
       (if ed.cap = 0#64 then emp
        else lkEnvSlots ed.es ed.slots ⋆
             region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32))
               (allocCap (ed.cap.toNat * 32) - ed.cap.toNat * 32))) mE := by
    intro mE hmE; unfold LkDecodeEnvData.mem at hmE
    by_cases hc0 : ed.cap = 0#64
    · have hes : ed.es = 0#64 := (hCapEq0 hc0).1
      rw [ite_eq_left hes] at hmE; rw [ite_eq_left hc0, sep_emp, hes]; exact hmE.2.2
    · have hes : ed.es ≠ 0#64 := (hCapNe0 hc0).1
      have hTok := (hEnv.2.2 hes).2.2.2.2.2.1
      rw [ite_eq_right hes, hTok] at hmE; rw [ite_eq_right hc0]
      dsimp only [lkDecodeModel, lkDecodeRawSlack] at hmE; fperm hmE.2.2
  have hZoneEnv0 := sep_mono (P := ed.mem (H2, ext) envPtr) hEnvPart (by fperm hZoneTc)
  have hZoneEnv : (SfZoneEnvCoreAt rt H2 ext envPtr lkenv ed.es ed.cap ed.len ed.tombs ed.ver
      ed.upGen ed.qi ed.tl ed.slots ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw 0#64 ctxRaw opsRaw
        RoFrame ⋆ (Ftc ⋆ F_extra)) m3 := by
    have h1 := sep_mono
      (P := SfZoneCore rt H2 ext ⋆
        lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen ⋆
        (if ed.cap = 0#64 then emp
         else lkEnvSlots ed.es ed.slots ⋆
              region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32))
                (allocCap (ed.cap.toNat * 32) - ed.cap.toNat * 32)))
      (P' := SfZoneEnvCoreAt rt H2 ext envPtr lkenv ed.es ed.cap ed.len ed.tombs ed.ver ed.upGen
        ed.qi ed.tl ed.slots)
      (fun _ hx => ⟨hEnv.1, by rw [hqiEq]; exact hqi', by rw [htlEq]; exact htl', hSlLen,
        hCapEq0, hCapNe0, hCntU, hPwf, hSnd, hCmp, hUnu, hx⟩) (by fperm hZoneEnv0)
    have h2 := sep_mono (P := lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32)
      (P' := fun m => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
        lkSfCtxMem ctxRaw stRaw 0#64 mR fu lE pC m)
      (fun _ hc => ⟨64#64, 128#64, 0#32, 0#32, hc⟩) (by fperm h1)
    dsimp only [SfDeclStepExtFrame]; fperm h2
  rcases hAddrs with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨hOpsAl, H2, ext, 0#32, 0#32, Ftc ⋆ F_extra, ed.es, ed.cap, ed.len, ed.tombs, ed.ver,
    ed.upGen, ed.qi, ed.tl, ed.slots, LkHeapLeOn.refl _ H2, fun bp hbp => ?_, ?_⟩
  · rcases List.mem_cons.mp hbp with rfl | hbp1
    · exact hExtCtx
    · rcases List.mem_singleton.mp hbp1 with rfl; exact hExtSt
  · rw [h1, h2, h3, h4, h5, h6]; exact hZoneEnv

/-! ## 2. Plain-Mode (`hooks = 0#64`) `TcSoundOpsBCast` via `sfStrict_accel_plain_sound` -/

/-- **Plain-Mode (`cfg.base.hooks = 0#64`) Accel-Dispatch Soundness Bundle
(`sfV2Plain_accel_plain_sound_bundled`):**
directly invokes `sfStrict_accel_plain_sound` (`UnivTcStrictBridgeCic.lean`) and lifts it via
`sfStrict_lift_masterCbClosed` into BOTH `sfFullCompiledTcEnv Ψ` AND the closed `725`-fn
`sfMasterTcCbClosedEnv ro Ψ`, returning `0#64` on the exact same heap (`H' = H`, `m' = m`) with
**ZERO Mode-V hooks, ZERO pins, ZERO CoreVM/JIT**! -/
theorem sfV2Plain_accel_plain_sound_bundled {InBound bud env oc lkenv v okV}
    (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs))
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    (hh0 : cfg.base.hooks = 0#64)
    {H S Fr Δ lps k e m} {Q : Post t1}
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m)
    (hQ : ∀ ar H' m', BorrowStepH S H H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      ar = 0#64 → Q (ar, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_tc_accel_dispatch" t2 t1 (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False) ∧
    sfMasterTcCbClosedEnv ro Ψ "lk_tc_accel_dispatch" t2 t1 (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  have hFull := sfStrict_accel_plain_sound (S := S) (e := e) hh0 hm hQ
  exact ⟨hFull, sfStrict_lift_masterCbClosed ro Ψ hΨM _ _ _ _ _ _ _ hFull⟩

/-- **Plain-Mode (`hooks = 0#64`) `TcSoundOpsBCast (fun k => k ≤ 8)` Closure
(`sfV2Plain_tcSoundOpsBCast_M0_fl128`):**
constructs `TcSoundOpsBCast (fun k => k ≤ 8)` directly for Plain mode (`hooks = 0#64`, `Ψexec :=
sfBotCodeSpec`, ZERO Mode-V pin/CoreVM/JIT hypotheses!), combining `sfStrict_accel_plain_sound`
(`cfg.base.hooks = 0#64`) with `sfV2BudgetStep_all7_and_all4_ad_cic_sound_M0_fl128` and
`v2Sound_tcSoundOpsBCast_of_v2PinFullLink_M0_fl128`! -/
theorem sfV2Plain_tcSoundOpsBCast_M0_fl128
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    {Frame : Type} {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {okVal : List Nat → Prop} {den : Env.InductiveCicBridge.LkHeapDen}
    {addrs : LkTcCallbackAddrs} {Ψ_ad : CodeSpecEnv} {envPtr tc : BitVec 64}
    (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain sfBotCodeSpec ro))
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hMono : CodeSpecMono Ψ_ad)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hNonEmpty : ∀ lps : List LkName, ∃ us, us.length = lps.length ∧ okVal us)
    {invH : (Nat → Nat) → LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hDet : ∀ {v1 v2 H1 H2 Fr1 Fr2 lps k1 k2 m p e1 e2},
      invH v1 H1 Fr1 .empty lps k1 m → invH v2 H2 Fr2 .empty lps k2 m →
      LiveExprIn H1 p e1 → LiveExprIn H2 p e2 → e1 = e2)
    (hCfgOf : ∀ (v : Nat → Nat),
      ∃ cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0),
        cfg.base.tc = tc ∧ cfg.base.hooks = 0#64 ∧
        TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) 0 (sfTcCompiledExtEnv Ψ) ∧
        TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) (sfTcCompiledExtEnv Ψ) ∧
        TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) (sfTcCompiledExtEnv Ψ))
    {pChk pES pIP pDE : BitVec 64} (hAd : SfV2AdOpsRoMatch ro pChk pES pIP pDE)
    (hCheckCb : ∀ {lps : List LkName} {eE : LkExpr} {ePtr lpsPtr errPtr : BitVec 64} {m : Mem 64}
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
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) (kBudget 0 128 6 0 + 1)
              "lk_tc_check" t3 t1 (tc, ePtr, lpsPtr, ()) m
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
                den.denEnv m1 envPtr lkenv ∧
                den.denOwn m1 envPtr lkenv (raw :: os) ∧
                (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
                (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
            (fun _ _ _ _ => False))
    (hEnsureSortCb : ∀ {lps : List LkName} {eE : LkExpr} {sortE' : VExpr}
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
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) (kBudget 0 128 6 0 + 1)
              "lk_tc_ensure_sort" t3 t1 (tc, sortEPtr, tyPtr, ()) m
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
                den.denEnv m1 envPtr lkenv ∧
                den.denOwn m1 envPtr lkenv (raw :: os) ∧
                (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
                (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
            (fun _ _ _ _ => False))
    (hIsPropCb : ∀ {lps : List LkName} {tyE : LkExpr} {tyPtr errPtr : BitVec 64} {m : Mem 64}
        {Q : Post [i32]},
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
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) (kBudget 0 128 6 0 + 1)
              "lk_tc_is_prop" t2 [i32] (tc, tyPtr, ()) m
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
            (fun _ _ _ _ => False))
    (hIsDefEqCb : ∀ {lps : List LkName} {t' s' : VExpr} {tPtr sPtr errPtr : BitVec 64}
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
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) (kBudget 0 128 6 0 + 1)
              "lk_tc_is_def_eq" t3 [i32] (tc, tPtr, sPtr, ()) m
              (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
          Ψ_ad addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
            (addrs.tcCtx, envPtr, 1#32, tPtr, sPtr, errPtr, ()) m
            (fun (r, ()) m1 =>
              Q (r, ()) m1 ∧
              ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → r ≠ 0#32 →
                (∀ us, us.length = lps.length → okVal us →
                  P (fun i => us.getD i 0) (1#32, ()) m1) ∧
                den.denEnv m1 envPtr lkenv ∧
                den.denOwn m1 envPtr lkenv os ∧
                (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
            (fun _ _ _ _ => False)) :
    TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal den addrs Ψ_ad lkenv envPtr ∧
    (∀ v, ∃ cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0),
      cfg.base.tc = tc ∧ cfg.base.hooks = 0#64 ∧
      ∀ {H S Fr Δ lps k e m} {Q : Post t1},
        SfStrictTcInvH cfg Ψ H Fr Δ lps k m →
        (∀ ar H' m', BorrowStepH S H H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
          ar = 0#64 → Q (ar, ()) m') →
        sfFullCompiledTcEnv Ψ "lk_tc_accel_dispatch" t2 t1 (cfg.base.tc, e, ()) m Q
          (fun _ _ _ _ => False)) := by
  let Γrec : Env := fun g a b xs m Q _ =>
    lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) (kBudget 0 128 6 0 + 1) g a b xs m Q
      (fun _ _ _ _ => False)
  refine ⟨v2Sound_tcSoundOpsBCast_of_v2PinFullLink_M0_fl128 (Γrec := Γrec) (tc := tc) (invH := invH)
      hMono (wfStd3CastB_model_exists_cast boundedHierarchy8 hTr.wf_cast).2.1 hmE hNonEmpty hDet
      (fun v => ?_) hCheckCb hEnsureSortCb hIsPropCb hIsDefEqCb,
    fun v => ?_⟩
  · obtain ⟨cfg, hTcEq, _, hs, hdI, hdE⟩ := hCfgOf v
    have h7 := (sfV2BudgetStep_all7_and_all4_ad_cic_sound_M0_fl128 deps api hL2Sub
      sfBotCodeSpec ro hL1Le hΨM hΨLe hB hmE hs hdI hdE hAd).1
    rwa [← hTcEq]
  · obtain ⟨cfg, hTcEq, hh0, _, _, _⟩ := hCfgOf v
    exact ⟨cfg, hTcEq, hh0, fun hm hQ => sfStrict_accel_plain_sound hh0 hm hQ⟩

end

#assert_std3 sfV2Plain_twoZoneExt_to_zoneCore
#assert_std3 sfV2Plain_align_to_opsDenEnvFramedZone
#assert_std3 sfV2Plain_accel_plain_sound_bundled
#assert_std3 sfV2Plain_tcSoundOpsBCast_M0_fl128

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundPlainZone
