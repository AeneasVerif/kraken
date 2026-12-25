/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgePlain
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeHelpers
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafePos
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Plain-Mode (`hooks = 0#64`) Bridge-Closed Non-Inductive `hAdSound`
(`SingleFile/UnivV2NonIndTcBridgePlainSound`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

- **`sfV2Plain_hAdSound_nonInd_bridgeClosed`**:
  constructively closes Plain-mode (`hooks = 0#64`) `lk_env_add_decl` soundness + full declaration
  containment (`LkEnvContainsDecl lkenv' decl ∧ VEnvContainsDecl env' decl`) across ALL `4`
  non-inductive declaration kinds (`axDecl`, `defnDecl`, `thmDecl`, AND `quotDecl` for BOTH
  `quotInit = false` AND `quotInit = true`!) with **ZERO `v2NonIndTcBridge`**, **ZERO `hDet`**,
  **ZERO `hCb`**, **ZERO `hJitExec`**, **ZERO `hQuotInitFalse`**, and **ZERO
  `LkMpzAllocClosedOn`**!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgePlainSound

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.ProofsEnvMut Env.ProofsUpstreamBase
open Env.AddDecl Env.AddDeclProofs Env.DeclCicBridge Env.InductiveCicBridge
open Env.QuotProofs (SpecMono lkCps lkCps_mono lkExpVoidCps lkExpValCps)
open TypeChecker.Spec TypeChecker.EngineProofs
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open Kernel KernelV2 Wp Wp2 FullWpCanon FullWpL1Env FullWpL1Check FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaDriverWpBase (sfScratchOwn sfScratchPad sfTcStateInitMem)
open UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase (sfSafeTcInv sfSafeEnvInv sfSafeEnvInv_preserve
  sfSafeTcInv_preserve lkDecodePreservesOn_of_heapLeOn)
open UnivDeclStepTotalSafeAddDeclBase (lkEnvAddDeclExtSpec)
open UnivAddDeclLeafTotalSafeStructBase (lkExprCheckStructuralSafeSpec)
open UnivLeafUpdQuotSafeUpd (lkEnvUpdateCleanSingleSafeSpec)
open UnivLeafQuotSafeCore (lkEnvAddQuotSafeSpec)
open UnivAddDeclOwned UnivAddDeclCoreWpBase UnivAddDeclCoreWp UnivAddDeclCoreWpEnv
open UnivAddDeclIndWpBase (SfScratchOwned SfLiveEnvCore lkSfCtxMem_to_region
  lkAddDeclTcOpsMem_to_region)
open UnivAddDeclIndWp (SfSupportedDecl SfDeclStepExtFrame)
open UnivArenaSnapWpBase UnivArenaSnapWpCleanCore UnivArenaSnapWpZone UnivArenaSnapWpZoneOps
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LiveFootprint)
open UnivTcBudgetStepSoundLift (sfTcCompiledExtEnv)
open UnivTcFullCicBase UnivTcFullCicCic UnivTcFullCicCic2 UnivTcFullCicCic3 UnivTcFullCicCastEnv
open UnivSingleFileDeclLoop (SfDeclLoopInvCastB)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken v2BagOfOptPtr v2BagOfTcTmp)
open UnivV2SimpleIndSafeSpecs (v2ExtFramedSplit v2EnvExtSplit v2TcCacheBufs)
open UnivV2SimpleIndSafeTcAdapters (v2_extFramed_cell32_upd)
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignTcInv)
open UnivV2LoopAlignPostLeavesUnsync (v2AdPlainAlignRunMem)
open UnivV2Std3GateWpBase (lkSfV2DeclDepthNoMDataSpec)
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv LkDeclStd3GateOk lkV2IndMkShortNameEqSpec)
open UnivV2IndObsBase (v2ObsCodeSpecMono v2ObsCodeSpecAll v2ObsEnvPostMono v2ObsEnvAll)
open UnivV2CapstoneSoundStepBase (lkSfV2AdPostPreDeclHooks)
open UnivV2CapstoneSoundStepCore (sfV2Capstone_keepMetaOnFrame_ctxSt)
open UnivV2SoundStepLeafCloseAddDeclBase (ad_checkName_to_local)
open UnivV2QuotAndNonIndSoundDeclContains (LkEnvContainsDecl VEnvContainsDecl)
open UnivV2QuotAndNonIndSoundPlainAddDecl
  (sfV2Plain_lkCheckNameSpec_of_align sfV2Plain_sfEnvAddConst0Spec_of_align
   sfV2Plain_sfExprCheckStructuralGenSpec_of_align sfV2Plain_sfEnvUpdateCleanSingleGenSpec_of_align
   sfV2Plain_sfDecRealSpec_of_align)
open UnivV2KissatMvNonIndQuotInit (sfV2Align_addDecl_quot_sound_uncond)
open UnivV2NonIndTcBridgeBase
open UnivV2NonIndTcBridgeStore
open UnivV2NonIndTcBridgePlain
open UnivV2NonIndTcBridgeHelpers
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfL1WpEnv sfDecRealSpec sfV2AdTcEnv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2NonIndTcBridgePlainSound leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers: Plain Environment Reflection, `sfOpsDenEnvFramedWf`, & CPS Combinators -/

private theorem ps_spec_to_lkCps {as bs : List Ty} {S : Spec as bs} {xs : Tup Val as}
    {k : Post bs} {m : Mem 64} (h : S xs m k (fun _ _ _ _ => False)) : lkCps S xs k m := h

private theorem ps_expVoid_enter {as : List Ty} {S : Spec as [.bool, i32]} {xs : Tup Val as}
    {onErr : BitVec 32 → Mem 64 → Prop} {k : Mem 64 → Prop} {m : Mem 64}
    (h : S xs m (fun (ok, err, ()) m' => if ok = false then onErr err m' else k m')
      (fun _ _ _ _ => False)) : lkExpVoidCps S xs onErr k m := h

private theorem ps_expVal_enter {as : List Ty} {S : Spec as [.bool, i64, i32]} {xs : Tup Val as}
    {onErr : BitVec 32 → Mem 64 → Prop} {k : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (h : S xs m (fun (ok, v, err, ()) m' => if ok = false then onErr err m' else k v m')
      (fun _ _ _ _ => False)) : lkExpValCps S xs onErr k m := h

private theorem ps_expBool_enter {as : List Ty} {S : Spec as [.bool, .bool, i32]}
    {xs : Tup Val as} {onErr : BitVec 32 → Mem 64 → Prop} {k : Bool → Mem 64 → Prop}
    {m : Mem 64}
    (h : S xs m (fun (ok, b, err, ()) m' => if ok = false then onErr err m' else k b m')
      (fun _ _ _ _ => False)) : lkExpBoolCps S xs onErr k m := h

private theorem ps_expectOk_enter {rt : BitVec 64} {rc : BitVec 32}
    {onErr : BitVec 32 → Mem 64 → Prop} {k : Mem 64 → Prop} {m : Mem 64}
    (hErr : rc ≠ 0#32 → onErr rc m) (hOk : rc = 0#32 → k m) :
    lkExpVoidCps lkExpectOkRcSpec (rt, rc, ()) onErr k m := by
  refine ps_expVoid_enter ?_; dsimp only [lkExpectOkRcSpec]
  by_cases h : rc ≠ 0#32
  · rw [ite_eq_left h]; simp only [↓reduceIte]; exact hErr h
  · rw [ite_eq_right h]; simp only [Bool.true_eq_false, ↓reduceIte]
    exact hOk (Classical.not_not.mp h)

private theorem ps_reach_mono_roots {H : LkHeapMap} {S1 S2 : BitVec 64 → Prop}
    (h : ∀ q, S1 q → S2 q) {p : BitVec 64} (hp : HeapReach H S1 p) : HeapReach H S2 p :=
  heapReach_mono_root h p hp

private theorem ps_sep_mem_of_left {P Q : Mem 64 → Prop} {m : Mem 64} {q : BitVec 64}
    (hm : (P ⋆ Q) m) (hP : ∀ m1, P m1 → q ∈ m1) : q ∈ m := by
  obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp hm
  rw [← hu, union_eq, mem_union_iff]; exact Or.inl (hP m1 h1)

private theorem ps_persistEmp : LkPersistMem LkPersistMap.empty = emp := by
  funext mx; apply propext
  exact ⟨fun ⟨a, _, hdA, hE⟩ => by
      have ha : a = [] := by
        cases a with
        | nil => rfl
        | cons p _ => obtain ⟨_, h⟩ := (hdA p).mpr List.mem_cons_self; cases h
      subst ha; exact hE.2,
    fun h => ⟨[], List.nodup_nil, fun _ => ⟨(fun ⟨_, h⟩ => nomatch h), (fun h => nomatch h)⟩,
      ⟨(fun _ _ h => nomatch h), h⟩⟩⟩

private theorem ps_tcCacheBufs_framed {H : LkHeapMap} {ext : AllocMap}
    {stRaw rt pool envRaw : BitVec 64} {td : LkDecodeTcStateData}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td) :
    LkExtFramed (v2TcCacheBufs td) (td.mem (H, ext) stRaw rt pool envRaw) := by
  intro q c hq mT hmT
  obtain ⟨hCsWf, hBufEq, _, hmCs⟩ := UnivSafeSnapTcTotalBase.sfSafeTcInv_to_sfTcCaches hTc hmT
  have hq' : (UnivSafeSnapTcTotalBase.lkDecodeTcToSfCaches td).bufLive q = some c := by
    rw [hBufEq]; exact hq
  exact ps_sep_mem_of_left (by fperm hmCs :
    ((UnivSafeSnapTcTotalBase.lkDecodeTcToSfCaches td).mem stRaw ⋆ _) mT)
    fun _ hC => UnivTcTotalTermBase.sfMemSafeCachesWf_extFramed (st := stRaw) hCsWf q c hq' _ hC

private theorem ps_envData_mem_base {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {mE : Mem 64} (hm : ed.mem (H, ext) envRaw mE) : envRaw ∈ mE := by
  unfold LkDecodeEnvData.mem at hm; by_cases hes : ed.es = 0#64
  · rw [ite_eq_left hes] at hm
    have hf := hm.2.2; unfold lkEnvFullMem lkEnvStructMem at hf
    exact ps_sep_mem_of_left (by fperm hf : (cell64 envRaw _ ⋆ _) mE) fun _ h => cell64_mem_base h
  · rw [ite_eq_right hes] at hm; cases htk : ed.tokEs with
    | none => rw [htk] at hm; exact False.elim hm
    | some _ =>
      rw [htk] at hm; have hf := hm.2.2; unfold lkEnvFullMem lkEnvStructMem at hf
      exact ps_sep_mem_of_left (by fperm hf : (cell64 envRaw _ ⋆ _) mE)
        fun _ h => cell64_mem_base h

private theorem ps_envData_mem_es {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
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
    refine ps_sep_mem_of_left hS fun _ hA => ?_
    have hreg := sep_mono (P := lkEnvSlots ed.es ed.slots) (fun _ hs => by
      have hle := hlv.2.2.1; have hnw := hlv.2.2.2.2
      have hr := lkEnvSlots_to_region ed.es ed.slots (by omega) hs
      rwa [hslen] at hr) hA
    exact lkDecodeRawLive_region_mem_base hlv hreg

private theorem ps_envData_ver {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {mE : Mem 64} (hm : ed.mem (H, ext) envRaw mE) :
    ∃ Rv, (cell64 (envRaw + 40#64) ed.ver ⋆ Rv) mE := by
  unfold LkDecodeEnvData.mem at hm; by_cases hes : ed.es = 0#64
  · rw [ite_eq_left hes] at hm
    have h := hm.2.2; unfold lkEnvFullMem lkEnvStructMem at h; exact ⟨_, by fperm h⟩
  · rw [ite_eq_right hes] at hm; cases htk : ed.tokEs with
    | none => rw [htk] at hm; exact False.elim hm
    | some _ =>
      rw [htk] at hm; have h := hm.2.2; unfold lkEnvFullMem lkEnvStructMem at h
      exact ⟨_, by fperm h⟩

private theorem ps_extFramed_of_split {H : LkHeapMap} {ext : AllocMap}
    {rt stRaw envRaw : BitVec 64} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {F : Mem 64 → Prop} (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hSp : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td F) :
    LkExtFramed ext (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F) := by
  intro q c hqc mAll hmAll
  rcases hSp q c hqc with ⟨h0, _⟩ | rfl | rfl | ⟨hes, rfl⟩ | hBuf | hInF
  · exact absurd rfl h0
  · exact ps_sep_mem_of_left (by fperm hmAll :
      (td.mem (H, ext) q rt 0#64 envRaw ⋆ (ed.mem (H, ext) envRaw ⋆ F)) mAll)
      fun _ hT => td.mem_base hT
  · exact ps_sep_mem_of_left (by fperm hmAll :
      (ed.mem (H, ext) q ⋆ (td.mem (H, ext) stRaw rt 0#64 q ⋆ F)) mAll)
      fun _ hE => ps_envData_mem_base hE
  · exact ps_sep_mem_of_left (by fperm hmAll :
      (ed.mem (H, ext) envRaw ⋆ (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ F)) mAll)
      fun _ hE => ps_envData_mem_es hes hE
  · exact ps_sep_mem_of_left (by fperm hmAll :
      (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ (ed.mem (H, ext) envRaw ⋆ F)) mAll)
      fun _ hT => ps_tcCacheBufs_framed hTc q c hBuf _ hT
  · exact ps_sep_mem_of_left (by fperm hmAll :
      (F ⋆ (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ ed.mem (H, ext) envRaw)) mAll) hInF

private theorem ps_extSplit_setErr {ext : AllocMap}
    {stRaw envRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {le e1 e2 : BitVec 32}
    {F_out : Mem 64 → Prop}
    (hSp : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
      (lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw e1 0#32 ⋆ F_out)) :
    v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
      (lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw e2 0#32 ⋆ F_out) := by
  intro q c hqc
  rcases hSp q c hqc with h1 | h2 | h3 | h4 | h5 | h6
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mF hmF => ?_))))
    have hFr : LkExtFramed (fun p => if p = q then some 1 else none)
        (cell (t := i32) (opsRaw + 48#64) e1 ⋆
          (lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
           cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
           cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
           cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out)) := by
      intro p _ hp mx hmx
      have hpq : p = q := if h : p = q then h else by simp [h] at hp
      subst hpq; exact h6 mx (by unfold lkAddDeclTcOpsMem; fperm hmx)
    exact v2_extFramed_cell32_upd (v2 := e2) hFr q 1 (by simp) mF
      (by unfold lkAddDeclTcOpsMem at hmF; fperm hmF)

private theorem ps_run_envExtSplit {rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {rest : Bag} {F_out : Mem 64 → Prop} {H : LkHeapMap} {ext : AllocMap} {ex : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hRun : v2AdPlainAlignRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
      H ext ex ed td le errSlot m) :
    v2EnvExtSplit ext envRaw ed (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
      lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out) := by
  intro q c hqc
  rcases hRun.2.2.2.2.2.2.1 q c hqc with ⟨h0, _⟩ | rfl | rfl | hEs | hBuf | hInF
  · exact absurd rfl h0
  · exact Or.inr (Or.inr fun _ hmF => ps_sep_mem_of_left (by fperm hmF :
      (td.mem (H, ext) q rt 0#64 envRaw ⋆
        (lkSfCtxMem ctxRaw q 0#64 64#64 128#64 le 0#32 ⋆
         lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out)) _)
      fun _ hT => td.mem_base hT)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hEs)
  · exact Or.inr (Or.inr fun _ hmF => ps_sep_mem_of_left (by fperm hmF :
      (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
        (lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
         lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out)) _)
      fun _ hT => ps_tcCacheBufs_framed hRun.2.2.2.2.1.1 q c hBuf _ hT)
  · exact Or.inr (Or.inr fun _ hmF => ps_sep_mem_of_left (by fperm hmF :
      ((lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out) ⋆
       td.mem (H, ext) stRaw rt 0#64 envRaw) _) hInF)

private theorem ps_edBag_slot_pos {ed : LkDecodeEnvData} {s : LkEnvSlot}
    (hs : s ∈ ed.slots) (hst : (s.state &&& 3#64) = 1#64) :
    0 < ed.bag s.name ∧ 0 < ed.bag s.cinfo := by
  unfold LkDecodeEnvData.bag
  suffices ∀ (ss : List LkEnvSlot), s ∈ ss → (s.state &&& 3#64) = 1#64 →
      0 < bagOfEnvSlots ss s.name ∧ 0 < bagOfEnvSlots ss s.cinfo from this ed.slots hs hst
  intro ss; induction ss with
  | nil => intro hm; cases hm
  | cons x xs ih =>
    intro hm hst; dsimp only [bagOfEnvSlots]
    rcases List.mem_cons.mp hm with rfl | htl
    · rw [ite_eq_left hst]
      exact ⟨bagAdd_pos_left (bagSingle_pos _),
             bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))⟩
    · obtain ⟨h1, h2⟩ := ih htl hst
      by_cases hx : (x.state &&& 3#64) = 1#64
      · rw [ite_eq_left hx]
        exact ⟨bagAdd_pos_right (bagAdd_pos_right h1), bagAdd_pos_right (bagAdd_pos_right h2)⟩
      · rw [ite_eq_right hx]; exact ⟨h1, h2⟩

private theorem ps_reconcile_env_init {H2 : LkHeapMap} {ext : AllocMap} {envPtr : BitVec 64}
    {lkenv : LkEnv} {ed : LkDecodeEnvData} {R_env : Mem 64 → Prop} {m3 : Mem 64}
    (hEnv : v2AlignEnvInv (H2, ext) envPtr ed) (hRef : LkEnvDataReflectsLkEnv H2 ed lkenv)
    (hWf : LkHeapWf H2) (hLive : ∃ F_l, (lkEnvLiveMem H2 envPtr lkenv ⋆ F_l) m3)
    (hmEd : (ed.mem (H2, ext) envPtr ⋆ R_env) m3) :
    ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit ∧ ed.tl.toNat = lkenv.trustLevel ∧
    (∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H2 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H2 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) ∧
    (∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H2 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H2 ent.cinfo ci) := by
  obtain ⟨F_l, hmLive⟩ := hLive
  obtain ⟨mEL, mFL, huL, hdL, ⟨_, es', cap', len', tomb', ver', upGen', qi', tl', slots',
    hqi', htl', hsl', _, _, hcmp', hmEL0⟩, _⟩ := sep_iff.mp hmLive
  have hmEL : (lkEnvStructMem envPtr es' cap' len' tomb' qi' tl' ⋆
      cell64 (envPtr + 40#64) ver' ⋆ cell64 (envPtr + 48#64) 0#64 ⋆
      cell64 (envPtr + 56#64) upGen' ⋆
      (if cap' = 0#64 then emp else lkEnvEntriesMem es' slots') ⋆ Eq mFL) m3 := by
    have t := sep_iff.mpr ⟨mEL, mFL, huL, hdL, hmEL0, rfl⟩; fperm t
  have hDet : ed.es = es' ∧ ed.cap = cap' ∧ ed.qi = qi' ∧ ed.tl = tl' ∧
      slots' = ed.slots.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩ := by
    obtain ⟨mED, mRD, huD, hdD, hED, hRD⟩ := sep_iff.mp hmEd
    have hFullD : ∃ RF, (lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs ed.qi ed.tl
        ed.ver 0#64 ed.upGen ⋆
        (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆ RF) m3 := by
      unfold LkDecodeEnvData.mem at hED; by_cases hes : ed.es = 0#64
      · rw [ite_eq_left hes] at hED; rw [ite_eq_left (hEnv.1.2.1 hes).1, sep_emp, hes]
        exact ⟨_, sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, hRD⟩⟩
      · rw [ite_eq_right hes] at hED; cases htk : ed.tokEs with
        | none => rw [htk] at hED; exact False.elim hED
        | some _ =>
          rw [htk] at hED
          have hcne : ed.cap ≠ 0#64 := fun hc0 => by
            have := (hEnv.1.2.2 hes).1; rw [hc0] at this; simp at this
          rw [ite_eq_right hcne]
          have t := sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, hRD⟩; exact ⟨_, by fperm t⟩
    obtain ⟨RF, hRF⟩ := hFullD
    have eq64 : ∀ {a v1 v2} {P1 P2 : Mem 64 → Prop},
        (cell64 a v1 ⋆ P1) m3 → (cell64 a v2 ⋆ P2) m3 → v1 = v2 := fun ha hb =>
      Option.some.inj ((loadVal_cell64 ha).symm.trans (loadVal_cell64 hb))
    have eq32 : ∀ {a v1 v2} {P1 P2 : Mem 64 → Prop},
        (cell (t := i32) a v1 ⋆ P1) m3 → (cell (t := i32) a v2 ⋆ P2) m3 → v1 = v2 := fun ha hb =>
      Option.some.inj ((loadVal_cell (by decide) ha).symm.trans (loadVal_cell (by decide) hb))
    unfold lkEnvFullMem lkEnvStructMem at hRF; unfold lkEnvStructMem at hmEL
    have hEs : ed.es = es' := eq64 (by fperm hRF) (by fperm hmEL)
    have hCap : ed.cap = cap' := eq64 (by fperm hRF) (by fperm hmEL)
    have hQi : ed.qi = qi' := eq32 (by fperm hRF) (by fperm hmEL)
    have hTl : ed.tl = tl' := eq32 (by fperm hRF) (by fperm hmEL)
    refine ⟨hEs, hCap, hQi, hTl, ?_⟩
    have hSlLen : ed.slots.length = ed.cap.toNat := by
      by_cases hes : ed.es = 0#64
      · rw [(hEnv.1.2.1 hes).1, (hEnv.1.2.1 hes).2.2.2.1]; rfl
      · exact (hEnv.1.2.2 hes).2.2.2.2.2.2.1
    by_cases hc0 : ed.cap = 0#64
    · rw [List.eq_nil_of_length_eq_zero (l := slots') (by rw [hsl', ← hCap, hc0]; rfl),
        List.eq_nil_of_length_eq_zero (l := ed.slots) (by rw [hSlLen, hc0]; rfl)]; rfl
    · rw [ite_eq_right hc0] at hRF; rw [← hCap, ite_eq_right hc0, ← hEs] at hmEL
      have hDetS : ∀ {base : BitVec 64} {s1 : List LkEnvSlot} {s2 : List LkEnvEntryVal}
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
            unfold LkEnvSlot.atPtr at h1; unfold LkEnvEntryVal.atPtr at h2; dsimp only at h1 h2
            have e0 := eq64 (a := base) (v1 := b0) (v2 := a0)
              (by fperm h2 : (cell64 base b0 ⋆ (cell64 (base + 8#64) b1 ⋆
                cell64 (base + 16#64) b2 ⋆ cell64 (base + 24#64) b3 ⋆
                lkEnvEntriesMem (base + 32#64) bs ⋆ R2)) m3)
              (by fperm h1 : (cell64 base a0 ⋆ (cell64 (base + 8#64) a1 ⋆
                cell64 (base + 16#64) a2 ⋆ cell64 (base + 24#64) a3 ⋆
                lkEnvSlots (base + 32#64) as ⋆ R1)) m3)
            have e1 := eq64 (a := base + 8#64) (v1 := b1) (v2 := a1)
              (by fperm h2 : (cell64 (base + 8#64) b1 ⋆ (cell64 base b0 ⋆
                cell64 (base + 16#64) b2 ⋆ cell64 (base + 24#64) b3 ⋆
                lkEnvEntriesMem (base + 32#64) bs ⋆ R2)) m3)
              (by fperm h1 : (cell64 (base + 8#64) a1 ⋆ (cell64 base a0 ⋆
                cell64 (base + 16#64) a2 ⋆ cell64 (base + 24#64) a3 ⋆
                lkEnvSlots (base + 32#64) as ⋆ R1)) m3)
            have e2 := eq64 (a := base + 16#64) (v1 := b2) (v2 := a2)
              (by fperm h2 : (cell64 (base + 16#64) b2 ⋆ (cell64 base b0 ⋆
                cell64 (base + 8#64) b1 ⋆ cell64 (base + 24#64) b3 ⋆
                lkEnvEntriesMem (base + 32#64) bs ⋆ R2)) m3)
              (by fperm h1 : (cell64 (base + 16#64) a2 ⋆ (cell64 base a0 ⋆
                cell64 (base + 8#64) a1 ⋆ cell64 (base + 24#64) a3 ⋆
                lkEnvSlots (base + 32#64) as ⋆ R1)) m3)
            have e3 := eq64 (a := base + 24#64) (v1 := b3) (v2 := a3)
              (by fperm h2 : (cell64 (base + 24#64) b3 ⋆ (cell64 base b0 ⋆
                cell64 (base + 8#64) b1 ⋆ cell64 (base + 16#64) b2 ⋆
                lkEnvEntriesMem (base + 32#64) bs ⋆ R2)) m3)
              (by fperm h1 : (cell64 (base + 24#64) a3 ⋆ (cell64 base a0 ⋆
                cell64 (base + 8#64) a1 ⋆ cell64 (base + 16#64) a2 ⋆
                lkEnvSlots (base + 32#64) as ⋆ R1)) m3)
            subst e0 e1 e2 e3
            exact congrArg _ (ih (Nat.succ.inj hl)
              (by fperm h1 : (lkEnvSlots (base + 32#64) as ⋆ (cell64 base b0 ⋆
                cell64 (base + 8#64) b1 ⋆ cell64 (base + 16#64) b2 ⋆
                cell64 (base + 24#64) b3 ⋆ R1)) m3)
              (by fperm h2 : (lkEnvEntriesMem (base + 32#64) bs ⋆ (cell64 base b0 ⋆
                cell64 (base + 8#64) b1 ⋆ cell64 (base + 16#64) b2 ⋆
                cell64 (base + 24#64) b3 ⋆ R2)) m3))
      exact hDetS (by rw [hSlLen, hCap, hsl']) (by fperm hRF) (by fperm hmEL)
  rcases hDet with ⟨_, _, hQi, hTl, hSlEq⟩
  have hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H2 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H2 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci := by
    intro ent hent hu
    have hes : ed.es ≠ 0#64 := fun h0 => by rw [(hEnv.1.2.1 h0).2.2.2.1] at hent; cases hent
    obtain ⟨nm, ci, hnm, hh, hci, hcn⟩ := (hEnv.1.2.2 hes).2.2.2.2.2.2.2.2.2.2.1 ent hent hu
    exact ⟨nm, ci, hnm, hh, hci, hcn, hRef nm ci ⟨ent, hent, hu, hnm, hci, hcn⟩⟩
  refine ⟨hQi ▸ hqi', hTl ▸ htl', hSnd0, fun nm ci hf => ?_⟩
  obtain ⟨ent, hent, hu, hnm, _, _⟩ := hcmp' nm ci hf
  rw [hSlEq] at hent; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hent
  obtain ⟨nm0, ci0, hnm0, hh0, hci0, _, hf0⟩ := hSnd0 s hs hu
  have hnmEq := liveNameIn_func hWf hnm0 hnm; subst hnmEq
  have hciEq := Option.some.inj (hf0.symm.trans hf); subst hciEq
  exact ⟨s, hs, hu, hnm0, hh0, hci0⟩

private theorem ps_run_to_opsDenEnvFramedWf
    {rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {addrs : LkTcCallbackAddrs} {lkenv : LkEnv}
    {H2 H : LkHeapMap} {ext : AllocMap} {ex rest : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {errSlot : BitVec 32}
    {Roots : BitVec 64 → Prop} {RoFrame F_extra : Mem 64 → Prop} {m : Mem 64}
    (hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw)
    (hRootsSub : ∀ q, Roots q → 0 < rest q)
    (hLe : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed.bag rest))) H2 H)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H2 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H2 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H2 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H2 ent.cinfo ci)
    (hOwn : SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m)
    (hRun : v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest
      (sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)
      H ext ex ed td 0#32 errSlot m) :
    sfOpsDenEnvFramedWf rt addrs opsRaw H2 Roots
      (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw 0#64 ctxRaw opsRaw
        RoFrame) (SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)])
      false m envPtr lkenv := by
  rcases hRun with ⟨_, _, _, hEnv, _, hV2, _, hm⟩
  have hLeRoots : LkHeapLeOn (HeapReach H2 Roots) H2 H :=
    hLe.anti fun _ => ps_reach_mono_roots fun q hq => by
      have := hRootsSub q hq; dsimp only [rcSupp, bagAdd]; omega
  obtain ⟨mZ, mRest, huZ, hdZ, ⟨_, hZ0⟩, hRest⟩ := sep_iff.mp (by fperm hm :
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m)
  rw [ps_persistEmp, sep_emp] at hZ0
  rcases hZ0 with ⟨regs, live, rm, addrsH, dsRest, dsCapBytes, hndH, _, _, hdomH, _, hdelLen,
    _, _, _, hcap0, hcapPos, hrawInLive, hobjWf, _, hmZ⟩
  have hSlLen : ed.slots.length = ed.cap.toNat := by
    by_cases hes : ed.es = 0#64
    · rw [(hEnv.1.2.1 hes).1, (hEnv.1.2.1 hes).2.2.2.1]; rfl
    · exact (hEnv.1.2.2 hes).2.2.2.2.2.2.1
  have hCapEq0 : ed.cap = 0#64 → ed.es = 0#64 ∧ ed.len = 0#64 := fun hc0 => by
    by_cases hes : ed.es = 0#64
    · exact ⟨hes, (hEnv.1.2.1 hes).2.1⟩
    · have hpos := (hEnv.1.2.2 hes).1; rw [hc0] at hpos; exact absurd hpos (by decide)
  have hCapNe0 : ed.cap ≠ 0#64 → ed.es ≠ 0#64 ∧ (ed.cap &&& (ed.cap - 1#64)) = 0#64 ∧
      ed.cap.toNat < 2 ^ 59 ∧ ed.cap.toNat * 32 ≤ allocCap (ed.cap.toNat * 32) ∧
      allocCap (ed.cap.toNat * 32) ≤ 2 ^ 64 ∧
      live ed.es = some (allocCap (ed.cap.toNat * 32)) := by
    intro hne
    have hes : ed.es ≠ 0#64 := fun h0 => hne (hEnv.1.2.1 h0).1
    have hE := hEnv.1.2.2 hes
    have hTok := hE.2.2.2.2.2.1
    have hExtEs : ext ed.es = some (allocCap (ed.cap.toNat * 32)) := by
      obtain ⟨mE, _, _, _, hED, _⟩ :=
        sep_iff.mp (by fperm hRest : (ed.mem (H, ext) envPtr ⋆ _) mRest)
      unfold LkDecodeEnvData.mem at hED; rw [ite_eq_right hes, hTok] at hED; exact hED.2.1.1
    exact ⟨hes, hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2.1, hrawInLive ed.es _ hExtEs⟩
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
  have hSnd : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci := by
    intro ent hent hu
    obtain ⟨nm, ci, hnm2, hh, hci2, hcn, hf⟩ := hSnd0 ent hent hu
    obtain ⟨hPosN, hPosC⟩ := ps_edBag_slot_pos hent hu
    exact ⟨nm, ci,
      liveNameIn_mono_on hLe (heapClosed_reach _ _)
        (TwoZoneReach.root (by dsimp only [rcSupp, bagAdd]; omega)) hnm2, hh,
      liveCInfoIn_mono_on hLe (heapClosed_reach _ _)
        (TwoZoneReach.root (by dsimp only [rcSupp, bagAdd]; omega)) hci2, hcn, hf⟩
  have hCmp : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci := by
    intro nm ci hf
    obtain ⟨ent, hent, hu, hnm2, hh, hci2⟩ := hCmp0 nm ci hf
    obtain ⟨hPosN, hPosC⟩ := ps_edBag_slot_pos hent hu
    exact ⟨ent, hent, hu,
      liveNameIn_mono_on hLe (heapClosed_reach _ _)
        (TwoZoneReach.root (by dsimp only [rcSupp, bagAdd]; omega)) hnm2, hh,
      liveCInfoIn_mono_on hLe (heapClosed_reach _ _)
        (TwoZoneReach.root (by dsimp only [rcSupp, bagAdd]; omega)) hci2⟩
  have hEnvPart : ∀ mE, ed.mem (H, ext) envPtr mE →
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
      have hTok := (hEnv.1.2.2 hes).2.2.2.2.2.1
      rw [ite_eq_right hes, hTok] at hmE; rw [ite_eq_right hc0]
      dsimp only [lkDecodeModel, lkDecodeRawSlack] at hmE; fperm hmE.2.2
  have hFull0 : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
      lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      td.mem (H, ext) stRaw rt 0#64 envPtr ⋆ ed.mem (H, ext) envPtr ⋆
      lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆
      sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra) m := by
    have t := sep_iff.mpr ⟨mZ, mRest, huZ, hdZ, hmZ, hRest⟩; fperm t
  obtain ⟨Ftc, hFull1⟩ := sep_ex_l.mp (sep_mono (P := td.mem (H, ext) stRaw rt 0#64 envPtr)
    (fun _ => v2NonInd_tcDataMem_to_initMem) (by fperm hFull0))
  have hFull2 := sep_mono (P := ed.mem (H, ext) envPtr) hEnvPart (by fperm hFull1)
  have hDelIdle :
      ∀ mx, lkDelStackMem rm [] dsRest dsCapBytes mx → LkDelStackIdleMem rm live mx := by
    intro mx hmx
    refine ⟨hdelLen, fun hc0 => ⟨(hcap0 hc0).1, by
      unfold lkDelStackMem at hmx; rwa [ite_eq_left hc0] at hmx⟩, fun hcp => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hcapPos hcp
    refine ⟨dsRest, dsCapBytes, h1, h2, h3, h4, by simpa using h5, ?_⟩
    unfold lkDelStackMem at hmx; rw [ite_eq_right (by omega)] at hmx
    simpa only [List.nil_append] using hmx
  have hFull3 := sep_mono
    (P := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
      lkDelStackMem rm [] dsRest dsCapBytes ⋆
      lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen ⋆
      (if ed.cap = 0#64 then emp
       else lkEnvSlots ed.es ed.slots ⋆
            region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32))
              (allocCap (ed.cap.toNat * 32) - ed.cap.toNat * 32)))
    (P' := SfEnvLiveCoreAt rt H envPtr lkenv ed.es ed.cap ed.len ed.tombs ed.ver ed.upGen ed.qi
      ed.tl ed.slots)
    (fun _ hx => ⟨regs, live, rm, addrsH, hndH, hdomH, fun p o hp => by
        have hw := hobjWf p o (Or.inl hp)
        exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
          hV2.1.2.2.2.2.2.1 p o hp, hw.2.2.2.2.2.2⟩,
      hEnv.1.1, hQi, hTl, hSlLen, hCapEq0, hCapNe0, hCntU, hPwf, hSnd, hCmp, hUnu, by
        have h1 := sep_mono (P := lkDelStackMem rm [] dsRest dsCapBytes) hDelIdle (by fperm hx)
        fperm h1⟩)
    (by fperm hFull2)
  have hFull4 := sep_mono (P := lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32)
    (P' := fun mx => ∃ mR fu lE pC, lkSfCtxMem ctxRaw stRaw 0#64 mR fu lE pC mx)
    (fun _ hc => ⟨64#64, 128#64, 0#32, 0#32, hc⟩) (by fperm hFull3)
  have hExtPack : (SfEnvLiveCoreAt rt H envPtr lkenv ed.es ed.cap ed.len ed.tombs ed.ver ed.upGen
      ed.qi ed.tl ed.slots ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆
      SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw 0#64 ctxRaw opsRaw
        RoFrame ⋆ (lkHeapObjsMem LkHeapMap.empty [] ⋆ Ftc ⋆ F_extra)) m := by
    have h4a : (SfEnvLiveCoreAt rt H envPtr lkenv ed.es ed.cap ed.len ed.tombs ed.ver ed.upGen
        ed.qi ed.tl ed.slots ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆
        ((fun mx => ∃ mR fu lE pC, lkSfCtxMem ctxRaw stRaw 0#64 mR fu lE pC mx) ⋆
         sfTcStateInitMem stRaw rt 0#64 envPtr ⋆
         sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame) ⋆
        (lkHeapObjsMem LkHeapMap.empty [] ⋆ Ftc ⋆ F_extra)) m := by fperm hFull4
    exact h4a
  rcases hAddrs with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨H, errSlot, 0#32, lkHeapObjsMem LkHeapMap.empty [] ⋆ Ftc ⋆ F_extra,
    ed.es, ed.cap, ed.len, ed.tombs, ed.ver, ed.upGen, ed.qi, ed.tl, ed.slots,
    hLeRoots, hOwn, ?_, fun h => by cases h⟩
  rw [h1, h2, h3, h4, h5, h6]; exact hExtPack

private theorem ps_run_dec_step (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI r : BitVec 64}
    {rest : Bag} {F_out : Mem 64 → Prop} {H : LkHeapMap} {ext : AllocMap} {ex : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    {Q : Post [i32]}
    (hRun : v2AdPlainAlignRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      (bagAdd (bagSingle r) rest) F_out H ext ex ed td le errSlot m)
    (hQ : ∀ (rc : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdPlainAlignRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
        H' ext ex ed td le errSlot m' → Q (rc, ()) m') :
    lkCps sfDecRealSpec (rt, r, ()) Q m := by
  let R_bag := bagAdd ex (bagAdd ed.bag (bagAdd td.bag rest))
  have hInv1 : v2HeapInv H (rcAdd1 R_bag r) :=
    v2HeapInv_weaken (fun q => by
      dsimp only [rcAdd1, R_bag, bagAdd, bagSingle]
      by_cases h : q = r <;> simp [h] <;> omega) hRun.2.2.2.2.2.1
  have hFr := ps_extFramed_of_split (rt := rt) hRun.2.2.2.2.1.1 hRun.2.2.2.2.2.2.1
  let Frest := lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
    lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out
  refine ps_spec_to_lkCps (S := sfDecRealSpec) (sfV2Plain_sfDecRealSpec_of_align (Q := Q)
    (F := td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ ed.mem (H, ext) envRaw ⋆ Frest)
    hnd hInv1 hFr (by have hm := hRun.2.2.2.2.2.2.2; dsimp only [Frest]; fperm hm)
    fun rc H' m' hle hI' hm' => ?_)
  have hleE : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' :=
    hle.anti fun _ => ps_reach_mono_roots fun q hq => by
      dsimp only [rcSupp, R_bag, bagAdd] at *; omega
  have hleAll : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ex (bagAdd ed.bag (bagAdd td.bag rest)))))
      H H' := hle
  have hEnv' : v2AlignEnvInv (H', ext) envRaw ed :=
    UnivV2LoopInvAlignState.v2AlignEnvInv_mono hRun.2.2.2.1 hI'.1.1
      (hleE.anti fun _ => ps_reach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
  have hTc' : v2AlignTcInv (H', ext) stRaw envRaw td :=
    ⟨sfSafeTcInv_preserve hRun.2.2.2.2.1.1
       (lkDecodePreservesOn_of_heapLeOn
         (hleAll.anti fun _ => ps_reach_mono_roots fun q hq => by
           dsimp only [rcSupp, bagAdd] at *; omega)
         (fun _ _ h _ => False.elim h)),
     hRun.2.2.2.2.1.2⟩
  have hm'1 := sep_mono (P := td.mem (H, ext) stRaw rt 0#64 envRaw)
    (P' := td.mem (H', ext) stRaw rt 0#64 envRaw)
    (Q := LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ ed.mem (H, ext) envRaw ⋆ Frest)
    (fun _ => UnivV2SimpleIndSafePos.v2_pos_tc_mem_mono) (by fperm hm')
  have hm'2 := sep_mono (P := ed.mem (H, ext) envRaw) (P' := ed.mem (H', ext) envRaw)
    (Q := LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ td.mem (H', ext) stRaw rt 0#64 envRaw ⋆
      Frest)
    (fun _ => UnivV2SimpleIndSafePos.v2_pos_env_mem_mono) (by fperm hm'1)
  exact hQ rc H' m' hleE
    ⟨hRun.1, hRun.2.1, hRun.2.2.1, hEnv', hTc', hI', hRun.2.2.2.2.2.2.1,
     by dsimp only [Frest] at hm'2; fperm hm'2⟩

private theorem ps_storeConst0_true
    {rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI ciPtr : BitVec 64}
    {ci : LkConstInfo} {rest : Bag} {F_out : Mem 64 → Prop} {H : LkHeapMap}
    {ext : AllocMap} {ex : Bag} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {le errSlot : BitVec 32} {m : Mem 64}
    (hRecAr : ∀ rv, ci = .recInfo rv →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hci : LiveCInfoIn H ciPtr ci) (hciR : HeapReach H (fun q => 0 < rest q) ciPtr)
    (hRun : v2AdPlainAlignRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
      H ext ex ed td le errSlot m) :
    sfEnvStoreConst0Spec (rt, 0#64, envRaw, ciPtr, 1#32, ()) m (fun _ _ => True)
      (fun _ _ _ _ => False) := by
  dsimp only [sfEnvStoreConst0Spec, lkEnvStoreConstSpec, lkCps]
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  let Rfull := bagAdd ex (bagAdd td.bag rest)
  have hInvE : v2HeapInv H (bagAdd ed.bag Rfull) :=
    v2HeapInv_weaken (fun q => by dsimp only [Rfull, bagAdd]; omega) hRun.2.2.2.2.2.1
  have hciRF : HeapReach H (rcSupp Rfull) ciPtr :=
    ps_reach_mono_roots (fun q hq => by dsimp only [rcSupp, Rfull, bagAdd]; omega) hciR
  refine sfV2Plain_sfEnvAddConst0Spec_of_align hRun.1 hRun.2.2.2.1 hRecAr hci hciRF hInvE
    (ps_run_envExtSplit hRun) (by have hm := hRun.2.2.2.2.2.2.2; fperm hm)
    fun rc H1 ext1 ed1 m1 hle1 _ _ _ hEnv1 hI1 hm1 => ?_
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc]; trivial
  · rw [ite_eq_right hrc, ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    have hci1 : LiveCInfoIn H1 ciPtr ci := liveCInfoIn_mono_on hle1 (heapClosed_reach _ _) hciRF hci
    exact sfV2Plain_sfEnvUpdateCleanSingleGenSpec_of_align hRun.1 hI1.1.2.2.2.2.2.1 hEnv1 hci1 hm1

private theorem ps_liveCtor_mono_on {S : BitVec 64 → Prop} {H1 H2 : LkHeapMap} {p : BitVec 64}
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hle : LkHeapLeOn S H1 H2) (hp : S p) (hc : LkTwoZoneCtor H1 LkPersistMap.empty p tag objs sc) :
    LkTwoZoneCtor H2 LkPersistMap.empty p tag objs sc := by
  rcases hc with ⟨h1, h2, ⟨o, ho, ht, hot, hpay⟩ | ⟨_, hp0, _⟩⟩
  · obtain ⟨o2, ho2, hpay2, ht2, hot2, _⟩ := hle p o hp ho
    exact ⟨h1, h2, Or.inl ⟨o2, ho2, (congrArg BitVec.toNat ht2).trans ht,
      (congrArg BitVec.toNat hot2).trans hot, hpay2.trans hpay⟩⟩
  · cases hp0

private theorem ps_le_trans {H0 H1 H2 : LkHeapMap} {ed : LkDecodeEnvData} {rest : Bag}
    (h01 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag rest))) H0 H1)
    (h12 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed.bag rest))) H1 H2) :
    LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag rest))) H0 H2 :=
  LkHeapLeOn.trans h01 fun p o hp ho =>
    h12 p o (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) h01
      (fun _ hq => TwoZoneReach.root hq) p hp) ho

private theorem ps_le_trans_add1 {H0 H1 H2 : LkHeapMap} {ed : LkDecodeEnvData} {rest : Bag}
    {r : BitVec 64}
    (h01 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag rest))) H0 H1)
    (h12 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed.bag (bagAdd (bagSingle r) rest)))) H1 H2) :
    LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag rest))) H0 H2 :=
  ps_le_trans h01 (h12.anti fun _ => ps_reach_mono_roots fun q hq => by
    dsimp only [rcSupp, bagAdd] at hq ⊢; omega)

private theorem ps_run_split_for_keepF
    {rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {rest : Bag} {F_out : Mem 64 → Prop} {H : LkHeapMap} {ext : AllocMap} {ex : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hRun : v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
      H ext ex ed td le errSlot m) :
    ∃ F_rest : Mem 64 → Prop,
      ctxRaw ≠ 0#64 ∧ stRaw ≠ 0#64 ∧ envPtr ≠ 0#64 ∧ opsRaw + 48#64 ≠ 0#64 ∧
      sfSafeTcInv (H, ext) stRaw envPtr td ∧
      v2HeapInv H (bagAdd td.bag (bagAdd ex (bagAdd ed.bag rest))) ∧
      LkExtFramed ext (td.mem (H, ext) stRaw rt 0#64 envPtr ⋆
        lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
        cell (t := i32) (opsRaw + 48#64) errSlot ⋆ F_rest) ∧
      (∀ mF, F_rest mF → ∃ Rv, (cell64 (envPtr + 40#64) ed.ver ⋆ Rv) mF) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ td.mem (H, ext) stRaw rt 0#64 envPtr ⋆
       lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
       cell (t := i32) (opsRaw + 48#64) errSlot ⋆ F_rest) m := by
  rcases hRun with ⟨_, hCtxNe, hOps48, hEnv, hTc, hInv, hSp, hm⟩
  let F_rest : Mem 64 → Prop :=
    ed.mem (H, ext) envPtr ⋆ cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆
    cell64 (opsRaw + 16#64) pIP ⋆ cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
    cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out
  refine ⟨F_rest, hCtxNe, hTc.1.1, hEnv.1.1, hOps48, hTc.1,
    v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv, ?_, ?_, ?_⟩
  · intro q c hqc mx hmx
    rcases hSp q c hqc with ⟨h0, _⟩ | rfl | rfl | ⟨hes, rfl⟩ | hBuf | hInF
    · exact absurd rfl h0
    · exact ps_sep_mem_of_left (by fperm hmx : (td.mem (H, ext) q rt 0#64 envPtr ⋆ _) mx)
        fun _ hT => td.mem_base hT
    · exact ps_sep_mem_of_left (by dsimp only [F_rest] at hmx; fperm hmx :
        (ed.mem (H, ext) q ⋆ _) mx) fun _ hE => ps_envData_mem_base hE
    · exact ps_sep_mem_of_left (by dsimp only [F_rest] at hmx; fperm hmx :
        (ed.mem (H, ext) envPtr ⋆ _) mx) fun _ hE => ps_envData_mem_es hes hE
    · exact ps_sep_mem_of_left (by fperm hmx : (td.mem (H, ext) stRaw rt 0#64 envPtr ⋆ _) mx)
        fun _ hT => ps_tcCacheBufs_framed hTc.1 q c hBuf _ hT
    · exact ps_sep_mem_of_left (by
        dsimp only [F_rest] at hmx
        have h1 : ((lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
            lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out) ⋆
            (td.mem (H, ext) stRaw rt 0#64 envPtr ⋆ ed.mem (H, ext) envPtr)) mx := by
          unfold lkAddDeclTcOpsMem; fperm hmx
        exact h1) hInF
  · intro mF hmF
    have hmF' : (ed.mem (H, ext) envPtr ⋆
        (cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆
         cell64 (opsRaw + 16#64) pIP ⋆ cell64 (opsRaw + 24#64) pDE ⋆
         cell64 (opsRaw + 32#64) pAI ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
         cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out)) mF := by
      dsimp only [F_rest] at hmF; fperm hmF
    obtain ⟨mE, mR, hu1, hd1, hE, _⟩ := sep_iff.mp hmF'
    obtain ⟨Rv, hRv⟩ := ps_envData_ver hE
    have hAll : ((cell64 (envPtr + 40#64) ed.ver ⋆ Rv) ⋆ Eq mR) mF :=
      sep_iff.mpr ⟨mE, mR, hu1, hd1, hRv, rfl⟩
    exact ⟨Rv ⋆ Eq mR, by fperm hAll⟩
  · dsimp only [F_rest]; unfold lkAddDeclTcOpsMem at hm; fperm hm

private theorem ps_checkName_local_sound
    {rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI cvalPtr nmPtr : BitVec 64}
    {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv} {cv : LkConstantVal}
    {H2 : LkHeapMap} {ext : AllocMap} {ex rest : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {Roots : BitVec 64 → Prop} {RoFrame F_extra : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]}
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
    (hOwn : SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m)
    (hcv : cv.Realizes H2 LkPersistMap.empty cvalPtr) (hRcv : HeapReach H2 Roots cvalPtr)
    (hnm : LiveNameIn H2 nmPtr cv.name) (hRnm : HeapReach H2 (fun q => 0 < rest q) nmPtr)
    (hRun : v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest
      (sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)
      H2 ext ex ed td 0#32 0#32 m)
    (hQ : ∀ rc : BitVec 32, (rc = 0#32 → lkenv.find? cv.name = none) → Q (rc, ()) m) :
    sfCheckNameLocalSpec (0#64, envPtr, nmPtr, ()) m Q (fun _ _ _ _ => False) := by
  let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw 0#64
    ctxRaw opsRaw RoFrame
  have hKmF : KeepMetaOnFrame rt ExtFrame
      (SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)]) :=
    sfV2Capstone_keepMetaOnFrame_ctxSt rt 0#64 envPtr stRaw 0#64 ctxRaw opsRaw RoFrame
  have hWf := ps_run_to_opsDenEnvFramedWf (Roots := Roots) hAddrs hRootsSub
    (LkHeapLeOn.refl _ H2) hQi hTl hSnd0 hCmp0 hOwn hRun
  have hfh := sfOpsDen_cvalHeapFaithful (Γext := sfRealC0AddDeclCoreExtEnvGen)
    (Ψ := fun _ => fun _ _ _ _ _ _ _ => False) (ro := RoState.empty) (pool := 0#64)
    (envPtr := envPtr) (addrs := addrs) (env := env) (lkenv := lkenv)
    sfRealC0AddDeclCoreExtEnvGen_compat hKmF hOpsAl hcv hRcv
  have hDenNm : (sfOpsLkHeapDenFramedWf rt addrs opsRaw H2 Roots ExtFrame
      (SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)]) env lkenv
      cv.levelParams false).denName m nmPtr cv.name := by
    refine ⟨H2, ?_, hnm⟩
    obtain ⟨mZ, mRest, huZ, hdZ, ⟨_, hZ0⟩, hRest⟩ := sep_iff.mp
      (by have hm := hRun.2.2.2.2.2.2.2; fperm hm :
        (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ _) m)
    rw [ps_persistEmp, sep_emp] at hZ0
    rcases hZ0 with ⟨regs, live, rm, addrsH, dsRest, dsCapBytes, hndH, _, _, hdomH, _, _, _, _, _,
      _, _, _, hobjWf, _, hmZ⟩
    have hCore : (LkLiveHeapInvCore rt H2 ⋆ (cell (t := i32) (opsRaw + 48#64) 0#32 ⋆
        (lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
         td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆ ed.mem (H2, ext) envPtr ⋆
         lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
         cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
         cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
         cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆
         sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra))) m := by
      have t := sep_iff.mpr ⟨mZ, mRest, huZ, hdZ, hmZ, hRest⟩
      unfold lkAddDeclTcOpsMem at t
      refine sep_mono (P := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H2 addrsH)
        (P' := LkLiveHeapInvCore rt H2)
        (fun _ hx => ⟨regs, live, rm, addrsH, hndH, hdomH, fun p o hp => by
          have hw := hobjWf p o (Or.inl hp)
          exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
            hRun.2.2.2.2.2.1.1.2.2.2.2.2.1 p o hp, hw.2.2.2.2.2.2⟩, hx⟩) (by fperm t)
    dsimp only [lkConcreteHeapDen]
    exact ⟨0#32, _, by fperm hCore⟩
  have hRaw : lkCheckNameSpec (0#64, envPtr, nmPtr, ()) m (fun _ m' => m' = m)
      (fun _ _ _ _ => False) :=
    sfV2Plain_lkCheckNameSpec_of_align (F := td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆
      lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)
      hRun.2.2.2.1.1 hnm
      (ps_reach_mono_roots (fun q hq => by dsimp only [rcSupp, bagAdd]; omega) hRnm)
      (v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hRun.2.2.2.2.2.1)
      (by have hm := hRun.2.2.2.2.2.2.2; fperm hm) fun _ => rfl
  have hUp0 : envPtr ≠ 0#64 → ∃ R0, (cell64 (envPtr + 48#64) 0#64 ⋆ R0) m := fun _ =>
    ed.upEnv_zero (st := (H2, ext)) (R := LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
      td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆
      lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)
      (by have hm := hRun.2.2.2.2.2.2.2; fperm hm)
  have hFaith := hfh.check_name_faithful hWf hDenNm hRaw
  refine ad_checkName_to_local hUp0
    (lkCheckNameSpec_mono_cic _ _ _ _ _ _ hFaith fun ⟨rc, ⟨⟩⟩ m' ⟨hmEq, hOk⟩ => ?_)
  subst hmEq; exact hQ rc fun h0 => (hOk h0).1

/-! ## 1. Bridge-Closed Plain-Mode `checkConstantVal` & `checkValHasType` Walkers -/

private theorem ps_checkConstantVal_sound
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    {Frame : Type} (Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    {rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI cvalPtr : BitVec 64}
    {addrs : LkTcCallbackAddrs} {bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {cv : LkConstantVal} {okVal : List Nat → Prop}
    {H2 : LkHeapMap} {ext : AllocMap} {ex rest : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {Roots : BitVec 64 → Prop} {RoFrame F_extra : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [.bool, i32]}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (hΨAd :
      let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
      let ΓAd := sfV2AdTcEnv ro Ψ_tc semL2 Γ1b
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx →
        Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
        xs mx Px Xx → Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32] xs mx Px Xx →
        Ψ_ad pIP [i64, i64, i32, i64, i64] [i32] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
        xs mx Px Xx → Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32] xs mx Px Xx))
    (hopsNe : opsRaw ≠ 0#64) (hOpsAl : opsRaw.toNat % 8 = 0)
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
    (hOwn : SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m)
    (hUses : EnvUsesOnlyDeclared env)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hNonEmpty : ∀ lps : List LkName, ∃ us, us.length = lps.length ∧ okVal us)
    (hCohLvl : ∀ us, us.length = cv.levelParams.length → okVal us →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv cv.levelParams (fun i => us.getD i 0) .empty
        cv.type ∧
      LkExprLevelsBound (fun k => k ≤ 8) bud env cv.levelParams (fun i => us.getD i 0) cv.type)
    (hTriad : ∀ (v : Nat → Nat) (tc : BitVec 64), tc ≠ 0#64 →
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc))
    (hEnterInv : ∀ {tc H ext R_keep F_rest lps m1} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      v2NonIndTcAllocPostMem rt envPtr stRaw 0#64 tc H ext R_keep F_rest m1 →
      ∃ Fr, invH (fun i => us.getD i 0) tc H Fr .empty lps 128 m1 ∧
        LiveFootprint H (HeapReach H (rcSupp R_keep)))
    (hExitInv : ∀ {tc r H_tc Fr lps m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps 128 m2 →
      ∃ (lh ln lp0 lps0 rd mrd fl d1 d2 dn natMax : BitVec 64)
        (ds er te pad err1 : BitVec 32) (tcCap : Nat) (ext0 : AllocMap) (R_keep0 : Bag)
        (F_rest0 : Mem 64 → Prop),
        120 ≤ tcCap ∧ tc.toNat + tcCap < 2 ^ 64 ∧ ext0 tc = none ∧
        ext0 ctxRaw = some (allocCap 40) ∧ ext0 stRaw = some (allocCap 216) ∧
        (lh = 0#64 ∨ isTaggedScalar lh = true) ∧
        v2HeapInv H_tc (bagAdd (v2BagOfTcTmp lh d1 d2 dn) (bagAdd (v2BagOfOptPtr r) R_keep0)) ∧
        LkExtFramed ext0 (cell64 stRaw rt ⋆ cell (t := i32) (opsRaw + 48#64) err1 ⋆ F_rest0) ∧
        (LkTwoZoneExtInv rt H_tc LkPersistMap.empty (ext0.insert tc tcCap) ⋆
         lkTypeCheckerMem tc stRaw lh ln lp0 ds er lps0 rd mrd fl te pad d1 d2 dn 0#64 natMax ⋆
         region (tc + 120#64) (tcCap - 120) ⋆
         cell64 stRaw rt ⋆ cell (t := i32) (opsRaw + 48#64) err1 ⋆ F_rest0) m2)
    (hcv : cv.Realizes H2 LkPersistMap.empty cvalPtr)
    (hRcvR : HeapReach H2 Roots cvalPtr)
    (hRcv : HeapReach H2 (fun q => 0 < rest q) cvalPtr)
    (hRun : v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest
      (sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)
      H2 ext ex ed td 0#32 0#32 m)
    (hErr : ∀ e m', e ≠ 0#32 → Q (false, e, ()) m')
    (hOk : ∀ (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData)
        (errOut : BitVec 32) (m' : Mem 64) (ty' : VExpr) (u : VLevel),
      LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed.bag rest))) H2 H' →
      SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m' →
      v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest
        (sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)
        H' ext' ex ed td' 0#32 errOut m' →
      lkenv.find? cv.name = none →
      cv.levelParams.Nodup →
      lkExprLC cv.type →
      TrExprS env lkenv cv.levelParams .empty cv.type ty' →
      ty'.WF cv.levelParams.length 0 →
      ty'.hasConst (fun n => (env.constants n).isNone) = false →
      (∀ us, us.length = cv.levelParams.length → okVal us →
        u.eval (fun i => us.getD i 0) ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env oc cv.levelParams.length (fun i => us.getD i 0) []
          ty' (.sort u)) →
      Q (true, 0#32, ()) m') :
    sfLeanCheckConstantValRealSpec Ψ_ad sfCheckNameLocalSpec
      (rt, 0#64, envPtr, cvalPtr, 1#32, opsRaw, ()) m Q (fun _ _ _ _ => False) := by
  let F_out : Mem 64 → Prop :=
    sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra
  have hEx0 : ∀ {tc r H_tc Fr lps m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps 128 m2 →
      v2NonIndTcFreePreMem rt stRaw 0#64 tc (opsRaw + 48#64) r H_tc m2 := by
    intro tc r H_tc Fr lps m2 us htc0 hlen hok hI
    rcases hExitInv htc0 hlen hok hI with ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax,
      ds, er, te, pad, err1, tcCap, ext0, R_keep0, F_rest0, h1, h2, h3, _, _, h6, h7, h8, h9⟩
    exact ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te, pad, err1, tcCap,
      ext0, R_keep0, F_rest0, h1, h2, h3, h6, h7, h8, h9⟩
  have hBr := sfV2Plain_nonIndTcBridge_discharged deps api hL2Sub Ψ_tc Ψ1b ro Ψ_ad hnd hΨm hΨA
    hΨtcM hΨ1bLe hB (ctxRaw := ctxRaw) (pAI := pAI) (F_out := F_out) hΨAd hUses hmE hNonEmpty
    hTriad hEnterInv hEx0
  rcases cv with ⟨nm, lps, ty⟩
  rcases hcv with ⟨np, lp, tp, hcvC, hnm, hlps, hty⟩
  have hRnp : HeapReach H2 (fun q => 0 < rest q) np :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np, lp, tp], [], hcvC, List.mem_cons_self⟩)
  have hRlp : HeapReach H2 (fun q => 0 < rest q) lp :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np, lp, tp], [], hcvC,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have hRtp : HeapReach H2 (fun q => 0 < rest q) tp :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np, lp, tp], [], hcvC,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
  have hinv0 := lkTwoZoneExt_to_liveHeapInv (by have hm := hRun.2.2.2.2.2.2.2; fperm hm)
    hRun.2.2.2.2.2.1.1.2.2.2.2.2.1
  dsimp only [sfLeanCheckConstantValRealSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.1.1.1,
    not_or.mpr ⟨hcvC.1, by rw [hcvC.2.1]; decide⟩⟩⟩), ite_eq_right hopsNe]
  refine ⟨pChk, pES, _,
    by have hm := hRun.2.2.2.2.2.2.2; unfold lkAddDeclTcOpsMem at hm; fperm hm, ?_⟩
  by_cases hfn0 : pChk = 0#64 ∨ pES = 0#64
  · rw [ite_eq_left hfn0]; exact hErr 13#32 m (by decide)
  rw [ite_eq_right hfn0]
  refine ps_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hcvC 0 (by simp) ?_)
  refine ps_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hcvC 1 (by simp) ?_)
  refine ps_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hcvC 2 (by simp) ?_)
  refine ps_spec_to_lkCps (ps_checkName_local_sound (cv := ⟨nm, lps, ty⟩) (env := env) hOpsAl
    hAddrs hRootsSub hQi hTl hSnd0 hCmp0 hOwn ⟨np, lp, tp, hcvC, hnm, hlps, hty⟩ hRcvR hnm hRnp
    hRun fun e1 hFreshFn => ?_)
  refine ps_expectOk_enter (fun he1 => hErr e1 m he1) fun h10 => ?_
  have hFresh := hFreshFn h10
  refine ps_spec_to_lkCps (v2NonInd_checkDupUnivParams_nodup hRun.2.2.2.2.2.1 hinv0
    (ps_reach_mono_roots (fun q hq => by dsimp only [rcSupp, bagAdd]; omega) hRlp) hlps
    fun e2 hNdFn => ?_)
  refine ps_expectOk_enter (fun he2 => hErr e2 m he2) fun h20 => ?_
  have hNd := hNdFn h20
  refine ps_spec_to_lkCps (sfV2Plain_sfExprCheckStructuralGenSpec_of_align hRun.1
    hRun.2.2.2.2.2.1.1.2.2.2.2.2.1 hty (by have hm := hRun.2.2.2.2.2.2.2; fperm hm)
    fun e0s m1 hm1 => ?_)
  have hRun1 : v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
      H2 ext ex ed td 0#32 0#32 m1 :=
    ⟨hRun.1, hRun.2.1, hRun.2.2.1, hRun.2.2.2.1, hRun.2.2.2.2.1, hRun.2.2.2.2.2.1,
     hRun.2.2.2.2.2.2.1, by fperm hm1⟩
  have hinv1 := lkTwoZoneExt_to_liveHeapInv hm1 hRun.2.2.2.2.2.1.1.2.2.2.2.2.1
  refine ps_expectOk_enter (fun he0s => hErr e0s m1 he0s) fun _ => ?_
  refine ps_spec_to_lkCps (v2NonInd_checkNoMf hinv1 hty fun e0 => ?_)
  refine ps_expectOk_enter (fun he0 => hErr e0 m1 he0) fun _ => ?_
  refine ps_spec_to_lkCps (v2NonInd_checkNoLb_lc hinv1 hty fun e1b hLcFn => ?_)
  refine ps_expectOk_enter (fun he1b => hErr e1b m1 he1b) fun h1b0 => ?_
  have hLcTy := hLcFn h1b0
  -- Step 1: `check(ty, lps)` via `hBr.1` + `v2NonInd_adCheck_keepF` (for `SfScratchOwned`)!
  refine ps_expVal_enter ?_
  refine ⟨pChk, ctxRaw, 0#32, _,
    by unfold lkAddDeclTcOpsMem at hm1; rw [BitVec.add_zero]; fperm hm1, fun mw1 hmw1 => ?_⟩
  have hRun1w : v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
      H2 ext ex ed td 0#32 0#32 mw1 :=
    ⟨hRun1.1, hRun1.2.1, hRun1.2.2.1, hRun1.2.2.2.1, hRun1.2.2.2.2.1, hRun1.2.2.2.2.2.1,
     ps_extSplit_setErr hRun1.2.2.2.2.2.2.1,
     by unfold lkAddDeclTcOpsMem; rw [BitVec.add_zero] at hmw1; fperm hmw1⟩
  have hChkBoth : Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
      (ctxRaw, envPtr, 1#32, tp, lp, opsRaw + 48#64, ()) mw1
      (fun (r, ()) m2 =>
        (∃ H1 ext1 td1 err1,
          LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed.bag rest))) H2 H1 ∧
          v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
            (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H1 ext1 ex ed td1 0#32
            err1 m2 ∧
          (r ≠ 0#64 → ∃ rE e' ty',
            LiveExprIn H1 r rE ∧ lkExprLC rE ∧
            TrExprS env lkenv lps .empty ty e' ∧ TrExprS env lkenv lps .empty rE ty' ∧
            e'.WF lps.length 0 ∧ ty'.WF lps.length 0 ∧
            e'.hasConst (fun n => (env.constants n).isNone) = false ∧
            ty'.hasConst (fun n => (env.constants n).isNone) = false ∧
            ∀ us, us.length = lps.length → okVal us →
              TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty rE ∧
              HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] e' ty' ∧
              ∃ w, w.eval (fun i => us.getD i 0) ≤ 8 ∧
                HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) []
                  ty' (.sort w))) ∧
        (r ≠ 0#64 → SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m2))
      (fun _ _ _ _ => False) := by
    let Qs : Bool → Post [i64] := fun
      | false => fun (r, ()) m2 =>
        ∃ H1 ext1 td1 err1,
          LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed.bag rest))) H2 H1 ∧
          v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
            (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H1 ext1 ex ed td1 0#32
            err1 m2 ∧
          (r ≠ 0#64 → ∃ rE e' ty',
            LiveExprIn H1 r rE ∧ lkExprLC rE ∧
            TrExprS env lkenv lps .empty ty e' ∧ TrExprS env lkenv lps .empty rE ty' ∧
            e'.WF lps.length 0 ∧ ty'.WF lps.length 0 ∧
            e'.hasConst (fun n => (env.constants n).isNone) = false ∧
            ty'.hasConst (fun n => (env.constants n).isNone) = false ∧
            ∀ us, us.length = lps.length → okVal us →
              TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty rE ∧
              HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] e' ty' ∧
              ∃ w, w.eval (fun i => us.getD i 0) ≤ 8 ∧
                HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) []
                  ty' (.sort w))
      | true => fun (r, ()) m2 =>
        r ≠ 0#64 → SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m2
    have hAll : ∀ b : Bool, Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envPtr, 1#32, tp, lp, opsRaw + 48#64, ()) mw1 (Qs b)
        (fun _ _ _ _ => False) := by
      intro b; cases b with
      | false =>
        exact hBr.1 hty hRtp hlps hRlp hCohLvl hRun1w fun r H1 ext1 td1 err1 m2 hle1 hRun2 hCic =>
          ⟨H1, ext1, td1, err1, hle1, hRun2, hCic⟩
      | true =>
        obtain ⟨us0, hlen0, hok0⟩ := hNonEmpty lps
        obtain ⟨F_rest, hCtxNe, hStNe, henvNe, hOps48, hTc, hV2k, hFr, hEnvVer, hmS⟩ :=
          ps_run_split_for_keepF hRun1w
        let R_keep := bagAdd ex (bagAdd ed.bag rest)
        refine hΨAd.1 _ _ _ _ (v2NonInd_adCheck_keepF deps api hL2Sub ro Ψ_tc Ψ1b hΨtcM hΨ1bLe hB
          (v := fun i => us0.getD i 0)
          (okV := fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧
            (fun i => us0.getD i 0) = fun i => us.getD i 0)
          (R_keep := R_keep) (F_rest := F_rest) (invH := invH (fun i => us0.getD i 0))
          hmE hCtxNe hStNe henvNe hOps48 hTc hV2k hFr hEnvVer hmS ⟨us0, hlen0, hok0, rfl⟩
          (hTriad (fun i => us0.getD i 0))
          (fun tc m1 htc0 hPost => by
            obtain ⟨Fr, hI1, hfp⟩ := hEnterInv htc0 hlen0 hok0 hPost
            exact ⟨H2, HeapReach H2 (rcSupp R_keep), Fr, hI1, hfp,
              heapReach_mono_root (fun q hq => by dsimp only [rcSupp, R_keep, bagAdd] at *; omega)
                tp hRtp, hty, hlps⟩)
          (fun tc r H_tc Fr m2 htc0 hI2 => by
            rcases hExitInv htc0 hlen0 hok0 hI2 with ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn,
              natMax, ds, er, te, pad, err1, tcCap, ext0, R_keep0, F_rest0, h1, h2, h3, h4, h5,
              h6, h7, h8, h9⟩
            refine ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te, pad, err1,
              tcCap, ext0, R_keep0, F_rest0, h1, h2, h3, h6, h7, h8, h9, fun H_end errOut m4 hm4 =>
                fun bp hbp => ?_⟩
            rcases List.mem_cons.mp hbp with rfl | hbp1
            · exact v2NonInd_twoZoneExt_ext_to_scratchOwn (by fperm hm4) h4
            · rcases List.mem_singleton.mp hbp1 with rfl
              exact v2NonInd_twoZoneExt_ext_to_scratchOwn (by fperm hm4) h5)
          (hCohLvl us0 hlen0 hok0).2)
    exact hΨm _ _ _ _ _ _ _ (hΨA hAll) fun _ _ hall => ⟨hall false, hall true⟩
  refine hΨm _ _ _ _ _ _ _ hChkBoth fun ⟨tyOfTy, ⟨⟩⟩ m2
    ⟨⟨H1, ext1, td1, err1, hle1, hRun2, hCic1⟩, _⟩ => ?_
  refine ⟨err1, _,
    by have hm2 := hRun2.2.2.2.2.2.2.2; unfold lkAddDeclTcOpsMem at hm2; fperm hm2, ?_⟩
  by_cases hb1 : err1 ≠ 0#32 ∨ tyOfTy = 0#64
  · rw [ite_eq_left hb1]
    have hecNe : (if err1 ≠ 0#32 then err1 else 13#32) ≠ 0#32 := by
      by_cases he : err1 ≠ 0#32
      · rwa [ite_eq_left he]
      · rw [ite_eq_right he]; decide
    by_cases ht1 : tyOfTy ≠ 0#64
    · rw [ite_eq_left ht1]; rw [ite_eq_right ht1] at hRun2
      exact ps_run_dec_step hnd hRun2 fun _ _ m3 _ _ => by
        simp only [↓reduceIte]; exact hErr _ m3 hecNe
    · rw [ite_eq_right ht1]; simp only [↓reduceIte]; exact hErr _ m2 hecNe
  rw [ite_eq_right hb1]; simp only [Bool.true_eq_false, ↓reduceIte]
  have htNe : tyOfTy ≠ 0#64 := fun h => hb1 (Or.inr h)
  rw [ite_eq_right htNe] at hRun2
  obtain ⟨rE, ty', sortTy', hrE, hlcR, htrTy, htrSort, hwfTy, _, huseTy, _, hAllTy⟩ := hCic1 htNe
  have hRtyOf : HeapReach H1 (fun q => 0 < bagAdd (bagSingle tyOfTy) rest q) tyOfTy :=
    TwoZoneReach.root (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega)
  have hle1R : LkHeapLeOn (HeapReach H2 (fun q => 0 < rest q)) H2 H1 :=
    hle1.anti fun _ => ps_reach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
  have hty1 : LiveExprIn H1 tp ty := liveExprIn_mono_on hle1R (heapClosed_reach _ _) hRtp hty
  have hRtp1 : HeapReach H1 (fun q => 0 < bagAdd (bagSingle tyOfTy) rest q) tp :=
    ps_reach_mono_roots (fun q hq => by dsimp only [bagAdd]; omega)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle1R
        (fun _ hq => TwoZoneReach.root hq) tp hRtp)
  -- Step 2: `ensure_sort(tyOfTy, ty)` via `hBr.2.1` + `v2NonInd_adEnsureSort_keepF`!
  refine ps_expVal_enter ?_
  refine ⟨pES, ctxRaw, err1, _,
    by have hm2 := hRun2.2.2.2.2.2.2.2; unfold lkAddDeclTcOpsMem at hm2; fperm hm2,
    fun mw2 hmw2 => ?_⟩
  have hRun2w : v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      (bagAdd (bagSingle tyOfTy) rest) F_out H1 ext1 ex ed td1 0#32 0#32 mw2 :=
    ⟨hRun2.1, hRun2.2.1, hRun2.2.2.1, hRun2.2.2.2.1, hRun2.2.2.2.2.1, hRun2.2.2.2.2.2.1,
     ps_extSplit_setErr hRun2.2.2.2.2.2.2.1, by unfold lkAddDeclTcOpsMem; fperm hmw2⟩
  have hEsBoth : Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
      (ctxRaw, envPtr, 1#32, tyOfTy, tp, opsRaw + 48#64, ()) mw2
      (fun (r, ()) m3 =>
        (∃ H3 ext3 td3 err3,
          LkHeapLeOn
            (HeapReach H1 (rcSupp (bagAdd ed.bag (bagAdd (bagSingle tyOfTy) rest)))) H1 H3 ∧
          v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
            (if r = 0#64 then bagAdd (bagSingle tyOfTy) rest
             else bagAdd (bagSingle r) (bagAdd (bagSingle tyOfTy) rest))
            F_out H3 ext3 ex ed td3 0#32 err3 m3 ∧
          (r ≠ 0#64 → ∃ uE u',
            u'.WF lps.length ∧ LiveExprIn H3 r (.sort uE) ∧
            lkLevelToVLevel lps uE = some u' ∧
            ∀ us, us.length = lps.length → okVal us →
              u'.eval (fun i => us.getD i 0) ≤ 8 ∧
              HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) []
                ty' (.sort u'))) ∧
        (r ≠ 0#64 → SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m3))
      (fun _ _ _ _ => False) := by
    let Qs : Bool → Post [i64] := fun
      | false => fun (r, ()) m3 =>
        ∃ H3 ext3 td3 err3,
          LkHeapLeOn
            (HeapReach H1 (rcSupp (bagAdd ed.bag (bagAdd (bagSingle tyOfTy) rest)))) H1 H3 ∧
          v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
            (if r = 0#64 then bagAdd (bagSingle tyOfTy) rest
             else bagAdd (bagSingle r) (bagAdd (bagSingle tyOfTy) rest))
            F_out H3 ext3 ex ed td3 0#32 err3 m3 ∧
          (r ≠ 0#64 → ∃ uE u',
            u'.WF lps.length ∧ LiveExprIn H3 r (.sort uE) ∧
            lkLevelToVLevel lps uE = some u' ∧
            ∀ us, us.length = lps.length → okVal us →
              u'.eval (fun i => us.getD i 0) ≤ 8 ∧
              HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) []
                ty' (.sort u'))
      | true => fun (r, ()) m3 =>
        r ≠ 0#64 → SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m3
    have hAll : ∀ b : Bool, Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envPtr, 1#32, tyOfTy, tp, opsRaw + 48#64, ()) mw2 (Qs b)
        (fun _ _ _ _ => False) := by
      intro b; cases b with
      | false =>
        exact hBr.2.1 hrE hRtyOf (Or.inr ⟨⟨ty, hty1⟩, hRtp1⟩) hlcR htrSort hAllTy hRun2w
          fun r H3 ext3 td3 err3 m3 hle2 hRun3 hCic => ⟨H3, ext3, td3, err3, hle2, hRun3, hCic⟩
      | true =>
        obtain ⟨us0, hlen0, hok0⟩ := hNonEmpty lps
        obtain ⟨hcohS, hx0, w0, hBw0, hsT0⟩ := hAllTy us0 hlen0 hok0
        obtain ⟨F_rest, hCtxNe, hStNe, henvNe, hOps48, hTc, hV2k, hFr, hEnvVer, hmS⟩ :=
          ps_run_split_for_keepF hRun2w
        let R_keep := bagAdd ex (bagAdd ed.bag (bagAdd (bagSingle tyOfTy) rest))
        refine hΨAd.2.1 _ _ _ _ (v2NonInd_adEnsureSort_keepF deps api hL2Sub ro Ψ_tc Ψ1b hΨtcM
          hΨ1bLe hB (v := fun i => us0.getD i 0)
          (okV := fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧
            (fun i => us0.getD i 0) = fun i => us.getD i 0)
          (R_keep := R_keep) (F_rest := F_rest) (invH := invH (fun i => us0.getD i 0))
          hmE hCtxNe hStNe henvNe hOps48 hTc hV2k hFr hEnvVer hmS ⟨us0, hlen0, hok0, rfl⟩
          hlcR hcohS htrSort hBw0 hx0 hsT0 (hTriad (fun i => us0.getD i 0))
          (fun tc m1 htc0 hPost => by
            obtain ⟨Fr, hI1, hfp⟩ := hEnterInv htc0 hlen0 hok0 hPost
            exact ⟨H1, HeapReach H1 (rcSupp R_keep), Fr, hI1, hfp,
              heapReach_mono_root (fun q hq => by dsimp only [rcSupp, R_keep, bagAdd] at *; omega)
                tyOfTy hRtyOf,
              Or.inr (heapReach_mono_root (fun q hq => by
                dsimp only [rcSupp, R_keep, bagAdd] at *; omega) tp hRtp1), hrE⟩)
          (fun tc r H_tc Fr m2 htc0 hI2 => by
            rcases hExitInv htc0 hlen0 hok0 hI2 with ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn,
              natMax, ds, er, te, pad, err1, tcCap, ext0, R_keep0, F_rest0, h1, h2, h3, h4, h5,
              h6, h7, h8, h9⟩
            refine ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te, pad, err1,
              tcCap, ext0, R_keep0, F_rest0, h1, h2, h3, h6, h7, h8, h9, fun H_end errOut m4 hm4 =>
                fun bp hbp => ?_⟩
            rcases List.mem_cons.mp hbp with rfl | hbp1
            · exact v2NonInd_twoZoneExt_ext_to_scratchOwn (by fperm hm4) h4
            · rcases List.mem_singleton.mp hbp1 with rfl
              exact v2NonInd_twoZoneExt_ext_to_scratchOwn (by fperm hm4) h5))
    exact hΨm _ _ _ _ _ _ _ (hΨA hAll) fun _ _ hall => ⟨hall false, hall true⟩
  refine hΨm _ _ _ _ _ _ _ hEsBoth fun ⟨sortE, ⟨⟩⟩ m3
    ⟨⟨H3, ext3, td3, err3, hle2, hRun3, hCic2⟩, hOwn3Fn⟩ => ?_
  refine ⟨err3, _,
    by have hm3 := hRun3.2.2.2.2.2.2.2; unfold lkAddDeclTcOpsMem at hm3; fperm hm3, ?_⟩
  by_cases hb2 : err3 ≠ 0#32 ∨ sortE = 0#64
  · rw [ite_eq_left hb2]
    have hecNe : (if err3 ≠ 0#32 then err3 else 7#32) ≠ 0#32 := by
      by_cases he : err3 ≠ 0#32
      · rwa [ite_eq_left he]
      · rw [ite_eq_right he]; decide
    by_cases hs2 : sortE ≠ 0#64
    · rw [ite_eq_left hs2]; rw [ite_eq_right hs2] at hRun3
      refine ps_run_dec_step hnd hRun3 fun _ _ m4 _ hRun4 => ?_
      simp only [↓reduceIte]
      exact ps_run_dec_step hnd hRun4 fun _ _ m5 _ _ => hErr _ m5 hecNe
    · rw [ite_eq_right hs2]
      have hs0 : sortE = 0#64 := Classical.not_not.mp hs2; subst hs0
      rw [ite_eq_left rfl] at hRun3; simp only [↓reduceIte]
      exact ps_run_dec_step hnd hRun3 fun _ _ m4 _ _ => hErr _ m4 hecNe
  rw [ite_eq_right hb2]; simp only [Bool.true_eq_false, ↓reduceIte]
  have hsNe : sortE ≠ 0#64 := fun h => hb2 (Or.inr h)
  rw [ite_eq_right hsNe] at hRun3
  obtain ⟨_, u', _, _, _, hHasSortU⟩ := hCic2 hsNe
  have hOwn3 := hOwn3Fn hsNe
  have hCtxIn3 : ∀ mF, (td3.mem (H3, ext3) stRaw rt 0#64 envPtr ⋆ ed.mem (H3, ext3) envPtr ⋆
      lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw err3 0#32 ⋆ F_out) mF → ctxRaw ∈ mF :=
    fun _ hmF => ps_sep_mem_of_left (by fperm hmF :
      (lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
        (td3.mem (H3, ext3) stRaw rt 0#64 envPtr ⋆ ed.mem (H3, ext3) envPtr ⋆
         lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw err3 0#32 ⋆ F_out)) _)
      fun _ hc => region_mem_base (by decide) (lkSfCtxMem_to_region hc)
  have hStIn3 : ∀ mF, (td3.mem (H3, ext3) stRaw rt 0#64 envPtr ⋆ ed.mem (H3, ext3) envPtr ⋆
      lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw err3 0#32 ⋆ F_out) mF → stRaw ∈ mF :=
    fun _ hmF => ps_sep_mem_of_left (by fperm hmF :
      (td3.mem (H3, ext3) stRaw rt 0#64 envPtr ⋆
        (ed.mem (H3, ext3) envPtr ⋆ lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
         lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw err3 0#32 ⋆ F_out)) _)
      fun _ hT => td3.mem_base hT
  have hExtCtx3 : ext3 ctxRaw = some (allocCap 40) :=
    (v2NonInd_twoZoneExt_scratchOwn_to_ext (by have hm := hRun3.2.2.2.2.2.2.2; fperm hm)
      (hOwn3 (40#64, ctxRaw) List.mem_cons_self) hCtxIn3).1
  have hExtSt3 : ext3 stRaw = some (allocCap 216) :=
    (v2NonInd_twoZoneExt_scratchOwn_to_ext (by have hm := hRun3.2.2.2.2.2.2.2; fperm hm)
      (hOwn3 (216#64, stRaw) (List.mem_cons_of_mem _ List.mem_cons_self)) hStIn3).1
  refine ps_run_dec_step hnd hRun3 fun _ H4 m4 hle3 hRun4 => ?_
  refine ps_run_dec_step hnd hRun4 fun _ H5 m5 hle4 hRun5 => ?_
  have hOwn5 : SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m5 := by
    intro bp hbp
    rcases List.mem_cons.mp hbp with rfl | hbp1
    · exact v2NonInd_twoZoneExt_ext_to_scratchOwn (by have hm := hRun5.2.2.2.2.2.2.2; fperm hm)
        hExtCtx3
    · rcases List.mem_singleton.mp hbp1 with rfl
      exact v2NonInd_twoZoneExt_ext_to_scratchOwn (by have hm := hRun5.2.2.2.2.2.2.2; fperm hm)
        hExtSt3
  have hle05 := ps_le_trans (ps_le_trans_add1 (ps_le_trans_add1 hle1 hle2) hle3) hle4
  exact hOk H5 ext3 td3 err3 m5 ty' u' hle05 hOwn5 hRun5 hFresh hNd hLcTy htrTy hwfTy huseTy
    hHasSortU

private theorem ps_checkValHasType_sound
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    {Frame : Type} (Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    {rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI cvalPtr valPtr : BitVec 64}
    {bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {cv : LkConstantVal} {valE : LkExpr}
    {ty' : VExpr} {u : VLevel} {okVal : List Nat → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex rest : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {errSlot : BitVec 32}
    {RoFrame F_extra : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool, i32]}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (hΨAd :
      let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
      let ΓAd := sfV2AdTcEnv ro Ψ_tc semL2 Γ1b
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx →
        Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
        xs mx Px Xx → Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32] xs mx Px Xx →
        Ψ_ad pIP [i64, i64, i32, i64, i64] [i32] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
        xs mx Px Xx → Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32] xs mx Px Xx))
    (hopsNe : opsRaw ≠ 0#64)
    (hUses : EnvUsesOnlyDeclared env)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hNonEmpty : ∀ lps : List LkName, ∃ us, us.length = lps.length ∧ okVal us)
    (hlcTy : lkExprLC cv.type) (htrTy : TrExprS env lkenv cv.levelParams .empty cv.type ty')
    (hCohTy : ∀ us, us.length = cv.levelParams.length → okVal us →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv cv.levelParams (fun i => us.getD i 0) .empty
        cv.type ∧
      u.eval (fun i => us.getD i 0) ≤ 8 ∧
      HasTypeCastB (fun k => k ≤ 8) bud env oc cv.levelParams.length (fun i => us.getD i 0) []
        ty' (.sort u))
    (hCohLvlVal : ∀ us, us.length = cv.levelParams.length → okVal us →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv cv.levelParams (fun i => us.getD i 0) .empty
        valE ∧
      LkExprLevelsBound (fun k => k ≤ 8) bud env cv.levelParams (fun i => us.getD i 0) valE)
    (hTriad : ∀ (v : Nat → Nat) (tc : BitVec 64), tc ≠ 0#64 →
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc))
    (hEnterInv : ∀ {tc H0 ext0 R_keep F_rest lps m1} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      v2NonIndTcAllocPostMem rt envPtr stRaw 0#64 tc H0 ext0 R_keep F_rest m1 →
      ∃ Fr, invH (fun i => us.getD i 0) tc H0 Fr .empty lps 128 m1 ∧
        LiveFootprint H0 (HeapReach H0 (rcSupp R_keep)))
    (hExitInv : ∀ {tc r H_tc Fr lps m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps 128 m2 →
      ∃ (lh ln lp0 lps0 rd mrd fl d1 d2 dn natMax : BitVec 64)
        (ds er te pad err1 : BitVec 32) (tcCap : Nat) (ext0 : AllocMap) (R_keep0 : Bag)
        (F_rest0 : Mem 64 → Prop),
        120 ≤ tcCap ∧ tc.toNat + tcCap < 2 ^ 64 ∧ ext0 tc = none ∧
        ext0 ctxRaw = some (allocCap 40) ∧ ext0 stRaw = some (allocCap 216) ∧
        (lh = 0#64 ∨ isTaggedScalar lh = true) ∧
        v2HeapInv H_tc (bagAdd (v2BagOfTcTmp lh d1 d2 dn) (bagAdd (v2BagOfOptPtr r) R_keep0)) ∧
        LkExtFramed ext0 (cell64 stRaw rt ⋆ cell (t := i32) (opsRaw + 48#64) err1 ⋆ F_rest0) ∧
        (LkTwoZoneExtInv rt H_tc LkPersistMap.empty (ext0.insert tc tcCap) ⋆
         lkTypeCheckerMem tc stRaw lh ln lp0 ds er lps0 rd mrd fl te pad d1 d2 dn 0#64 natMax ⋆
         region (tc + 120#64) (tcCap - 120) ⋆
         cell64 stRaw rt ⋆ cell (t := i32) (opsRaw + 48#64) err1 ⋆ F_rest0) m2)
    (hcv : cv.Realizes H LkPersistMap.empty cvalPtr)
    (hRcv : HeapReach H (fun q => 0 < rest q) cvalPtr)
    (hval : LiveExprIn H valPtr valE) (hRval : HeapReach H (fun q => 0 < rest q) valPtr)
    (hRun : v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest
      (sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)
      H ext ex ed td 0#32 errSlot m)
    (hErr : ∀ e m', e ≠ 0#32 → Q (false, e, ()) m')
    (hOk : ∀ (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData)
        (errOut : BitVec 32) (m' : Mem 64) (val' : VExpr),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m' →
      v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest
        (sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)
        H' ext' ex ed td' 0#32 errOut m' →
      TrExprS env lkenv cv.levelParams .empty valE val' →
      val'.WF cv.levelParams.length 0 →
      val'.hasConst (fun n => (env.constants n).isNone) = false →
      (∀ us, us.length = cv.levelParams.length → okVal us →
        HasTypeCastB (fun k => k ≤ 8) bud env oc cv.levelParams.length (fun i => us.getD i 0) []
          val' ty') →
      Q (true, 0#32, ()) m') :
    sfLeanCheckValHasTypeRealSpec Ψ_ad
      (rt, envPtr, cvalPtr, valPtr, 1#32, opsRaw, ()) m Q (fun _ _ _ _ => False) := by
  let F_out : Mem 64 → Prop :=
    sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra
  have hEx0 : ∀ {tc r H_tc Fr lps m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps 128 m2 →
      v2NonIndTcFreePreMem rt stRaw 0#64 tc (opsRaw + 48#64) r H_tc m2 := by
    intro tc r H_tc Fr lps m2 us htc0 hlen hok hI
    rcases hExitInv htc0 hlen hok hI with ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax,
      ds, er, te, pad, err1, tcCap, ext0, R_keep0, F_rest0, h1, h2, h3, _, _, h6, h7, h8, h9⟩
    exact ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te, pad, err1, tcCap,
      ext0, R_keep0, F_rest0, h1, h2, h3, h6, h7, h8, h9⟩
  have hBr := sfV2Plain_nonIndTcBridge_discharged deps api hL2Sub Ψ_tc Ψ1b ro Ψ_ad hnd hΨm hΨA
    hΨtcM hΨ1bLe hB (ctxRaw := ctxRaw) (pAI := pAI) (F_out := F_out) hΨAd hUses hmE hNonEmpty
    hTriad hEnterInv hEx0
  rcases cv with ⟨nm, lps, ty⟩
  rcases hcv with ⟨np, lp, tp, hcvC, _, hlps, hty⟩
  have hRlp : HeapReach H (fun q => 0 < rest q) lp :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np, lp, tp], [], hcvC,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have hRtp : HeapReach H (fun q => 0 < rest q) tp :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np, lp, tp], [], hcvC,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
  dsimp only [sfLeanCheckValHasTypeRealSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.1.1.1,
    not_or.mpr ⟨hcvC.1, by rw [hcvC.2.1]; decide⟩⟩⟩), ite_eq_right hopsNe]
  refine ⟨pChk, pDE, _,
    by have hm := hRun.2.2.2.2.2.2.2; unfold lkAddDeclTcOpsMem at hm; fperm hm, ?_⟩
  by_cases hfn0 : pChk = 0#64 ∨ pDE = 0#64
  · rw [ite_eq_left hfn0]; exact hErr 13#32 m (by decide)
  rw [ite_eq_right hfn0]
  refine ps_spec_to_lkCps (sfV2Plain_sfExprCheckStructuralGenSpec_of_align hRun.1
    hRun.2.2.2.2.2.1.1.2.2.2.2.2.1 hval (by have hm := hRun.2.2.2.2.2.2.2; fperm hm)
    fun e0s m1 hm1 => ?_)
  have hRun1 : v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
      H ext ex ed td 0#32 errSlot m1 :=
    ⟨hRun.1, hRun.2.1, hRun.2.2.1, hRun.2.2.2.1, hRun.2.2.2.2.1, hRun.2.2.2.2.2.1,
     hRun.2.2.2.2.2.2.1, by fperm hm1⟩
  have hinv1 := lkTwoZoneExt_to_liveHeapInv hm1 hRun.2.2.2.2.2.1.1.2.2.2.2.2.1
  refine ps_expectOk_enter (fun he0s => hErr e0s m1 he0s) fun _ => ?_
  refine ps_spec_to_lkCps (v2NonInd_checkNoMf hinv1 hval fun e0 => ?_)
  refine ps_expectOk_enter (fun he0 => hErr e0 m1 he0) fun _ => ?_
  refine ps_spec_to_lkCps (v2NonInd_checkNoLb_lc hinv1 hval fun e1 _ => ?_)
  refine ps_expectOk_enter (fun he1 => hErr e1 m1 he1) fun _ => ?_
  refine ps_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv1 hcvC 1 (by simp) ?_)
  refine ps_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv1 hcvC 2 (by simp) ?_)
  -- Step 1: `check(val, lps)` via `hBr.1`:
  refine ps_expVal_enter ?_
  refine ⟨pChk, ctxRaw, errSlot, _,
    by unfold lkAddDeclTcOpsMem at hm1; rw [BitVec.add_zero]; fperm hm1, fun mw1 hmw1 => ?_⟩
  have hRun1w : v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
      H ext ex ed td 0#32 0#32 mw1 :=
    ⟨hRun1.1, hRun1.2.1, hRun1.2.2.1, hRun1.2.2.2.1, hRun1.2.2.2.2.1, hRun1.2.2.2.2.2.1,
     ps_extSplit_setErr hRun1.2.2.2.2.2.2.1,
     by unfold lkAddDeclTcOpsMem; rw [BitVec.add_zero] at hmw1; fperm hmw1⟩
  refine hBr.1 hval hRval hlps hRlp hCohLvlVal hRun1w
    fun valTy H1 ext1 td1 err1 m2 hle1 hRun2 hCic1 => ?_
  refine ⟨err1, _,
    by have hm2 := hRun2.2.2.2.2.2.2.2; unfold lkAddDeclTcOpsMem at hm2; fperm hm2, ?_⟩
  by_cases hb1 : err1 ≠ 0#32 ∨ valTy = 0#64
  · rw [ite_eq_left hb1]
    have hecNe : (if err1 ≠ 0#32 then err1 else 13#32) ≠ 0#32 := by
      by_cases he : err1 ≠ 0#32
      · rwa [ite_eq_left he]
      · rw [ite_eq_right he]; decide
    by_cases hv1 : valTy ≠ 0#64
    · rw [ite_eq_left hv1]; rw [ite_eq_right hv1] at hRun2
      exact ps_run_dec_step hnd hRun2 fun _ _ m3 _ _ => by
        simp only [↓reduceIte]; exact hErr _ m3 hecNe
    · rw [ite_eq_right hv1]; simp only [↓reduceIte]; exact hErr _ m2 hecNe
  rw [ite_eq_right hb1]; simp only [Bool.true_eq_false, ↓reduceIte]
  have hvNe : valTy ≠ 0#64 := fun h => hb1 (Or.inr h)
  rw [ite_eq_right hvNe] at hRun2
  obtain ⟨vtE, val', vt', hvtL, hlcVt, htrVal, htrVt, hwfVal, _, huseVal, _, hAllVt⟩ := hCic1 hvNe
  have hle1R : LkHeapLeOn (HeapReach H (fun q => 0 < rest q)) H H1 :=
    hle1.anti fun _ => ps_reach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
  have hty1 : LiveExprIn H1 tp ty := liveExprIn_mono_on hle1R (heapClosed_reach _ _) hRtp hty
  have hRtp1 : HeapReach H1 (fun q => 0 < bagAdd (bagSingle valTy) rest q) tp :=
    ps_reach_mono_roots (fun q hq => by dsimp only [bagAdd]; omega)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle1R
        (fun _ hq => TwoZoneReach.root hq) tp hRtp)
  have hRvt1 : HeapReach H1 (fun q => 0 < bagAdd (bagSingle valTy) rest q) valTy :=
    TwoZoneReach.root (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega)
  -- Step 2: `is_def_eq(valTy, ty)` via `hBr.2.2.2` + `v2NonInd_adIsDefEq_keepF`!
  refine ps_expBool_enter ?_
  refine ⟨pDE, ctxRaw, err1, _,
    by have hm2 := hRun2.2.2.2.2.2.2.2; unfold lkAddDeclTcOpsMem at hm2; fperm hm2,
    fun mw2 hmw2 => ?_⟩
  have hRun2w : v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      (bagAdd (bagSingle valTy) rest) F_out H1 ext1 ex ed td1 0#32 0#32 mw2 :=
    ⟨hRun2.1, hRun2.2.1, hRun2.2.2.1, hRun2.2.2.2.1, hRun2.2.2.2.2.1, hRun2.2.2.2.2.2.1,
     ps_extSplit_setErr hRun2.2.2.2.2.2.2.1, by unfold lkAddDeclTcOpsMem; fperm hmw2⟩
  have hDeqBoth : Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
      (ctxRaw, envPtr, 1#32, valTy, tp, opsRaw + 48#64, ()) mw2
      (fun (res, ()) m3 =>
        (∃ H3 ext3 td3 err3,
          LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed.bag (bagAdd (bagSingle valTy) rest)))) H1 H3 ∧
          v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
            (bagAdd (bagSingle valTy) rest) F_out H3 ext3 ex ed td3 0#32 err3 m3 ∧
          (res ≠ 0#32 → ∀ us, us.length = lps.length → okVal us →
            ∃ u' : VLevel, u'.eval (fun i => us.getD i 0) ≤ 8 ∧
              IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) []
                vt' ty' (.sort u'))) ∧
        (res ≠ 0#32 → SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m3))
      (fun _ _ _ _ => False) := by
    let Qs : Bool → Post [i32] := fun
      | false => fun (res, ()) m3 =>
        ∃ H3 ext3 td3 err3,
          LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed.bag (bagAdd (bagSingle valTy) rest)))) H1 H3 ∧
          v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
            (bagAdd (bagSingle valTy) rest) F_out H3 ext3 ex ed td3 0#32 err3 m3 ∧
          (res ≠ 0#32 → ∀ us, us.length = lps.length → okVal us →
            ∃ u' : VLevel, u'.eval (fun i => us.getD i 0) ≤ 8 ∧
              IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) []
                vt' ty' (.sort u'))
      | true => fun (res, ()) m3 =>
        res ≠ 0#32 → SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m3
    have hAll : ∀ b : Bool, Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envPtr, 1#32, valTy, tp, opsRaw + 48#64, ()) mw2 (Qs b)
        (fun _ _ _ _ => False) := by
      intro b; cases b with
      | false =>
        exact hBr.2.2.2 hvtL hRvt1 hty1 hRtp1 hlcVt hlcTy htrVt htrTy
          (fun us hlen hok =>
            let ⟨hc1, _, w1⟩ := hAllVt us hlen hok
            let ⟨hc2, _, ht2⟩ := hCohTy us hlen hok
            ⟨hc1, hc2, w1, ht2⟩) hRun2w
          fun res H3 ext3 td3 err3 m3 hle2 hRun3 hCic => ⟨H3, ext3, td3, err3, hle2, hRun3, hCic⟩
      | true =>
        obtain ⟨us0, hlen0, hok0⟩ := hNonEmpty lps
        obtain ⟨hc1, _, w0, _, htW0⟩ := hAllVt us0 hlen0 hok0
        obtain ⟨hc2, _, hsU0⟩ := hCohTy us0 hlen0 hok0
        obtain ⟨F_rest, hCtxNe, hStNe, henvNe, hOps48, hTc, hV2k, hFr, hEnvVer, hmS⟩ :=
          ps_run_split_for_keepF hRun2w
        let R_keep := bagAdd ex (bagAdd ed.bag (bagAdd (bagSingle valTy) rest))
        refine hΨAd.2.2.2 _ _ _ _ (v2NonInd_adIsDefEq_keepF deps api hL2Sub ro Ψ_tc Ψ1b hΨtcM
          hΨ1bLe hB (v := fun i => us0.getD i 0)
          (okV := fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧
            (fun i => us0.getD i 0) = fun i => us.getD i 0)
          (R_keep := R_keep) (F_rest := F_rest) (invH := invH (fun i => us0.getD i 0))
          hmE hCtxNe hStNe henvNe hOps48 hTc hV2k hFr hEnvVer hmS ⟨us0, hlen0, hok0, rfl⟩
          hlcVt hlcTy hc1 hc2 htrVt htrTy htW0 hsU0 (hTriad (fun i => us0.getD i 0))
          (fun tc m1 htc0 hPost => by
            obtain ⟨Fr, hI1, hfp⟩ := hEnterInv htc0 hlen0 hok0 hPost
            exact ⟨H1, HeapReach H1 (rcSupp R_keep), Fr, hI1, hfp,
              heapReach_mono_root (fun q hq => by dsimp only [rcSupp, R_keep, bagAdd] at *; omega)
                valTy hRvt1,
              heapReach_mono_root (fun q hq => by dsimp only [rcSupp, R_keep, bagAdd] at *; omega)
                tp hRtp1, hvtL, hty1⟩)
          (fun tc H_tc Fr m2 htc0 hI2 => by
            rcases hExitInv htc0 hlen0 hok0 hI2 with ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn,
              natMax, ds, er, te, pad, err1, tcCap, ext0, R_keep0, F_rest0, h1, h2, h3, h4, h5,
              h6, h7, h8, h9⟩
            refine ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te, pad, err1,
              tcCap, ext0, R_keep0, F_rest0, h1, h2, h3, h6, h7, h8, h9, fun H_end errOut m4 hm4 =>
                fun bp hbp => ?_⟩
            rcases List.mem_cons.mp hbp with rfl | hbp1
            · exact v2NonInd_twoZoneExt_ext_to_scratchOwn (by fperm hm4) h4
            · rcases List.mem_singleton.mp hbp1 with rfl
              exact v2NonInd_twoZoneExt_ext_to_scratchOwn (by fperm hm4) h5))
    exact hΨm _ _ _ _ _ _ _ (hΨA hAll) fun _ _ hall => ⟨hall false, hall true⟩
  refine hΨm _ _ _ _ _ _ _ hDeqBoth fun ⟨res, ⟨⟩⟩ m3
    ⟨⟨H3, ext3, td3, err3, hle2, hRun3, hCic2⟩, hOwn3Fn⟩ => ?_
  refine ⟨err3, _,
    by have hm3 := hRun3.2.2.2.2.2.2.2; unfold lkAddDeclTcOpsMem at hm3; fperm hm3, ?_⟩
  by_cases he3 : err3 ≠ 0#32
  · rw [ite_eq_left he3]; simp only [↓reduceIte]
    exact ps_run_dec_step hnd hRun3 fun _ _ m4 _ _ => hErr err3 m4 he3
  rw [ite_eq_right he3]
  by_cases hr : res = 0#32
  · subst hr; simp only [ne_eq, not_true_eq_false, decide_false, Bool.true_eq_false, ↓reduceIte]
    exact ps_run_dec_step hnd hRun3 fun _ _ m4 _ _ => hErr 3#32 m4 (by decide)
  simp only [ne_eq, hr, not_false_eq_true, decide_true, Bool.true_eq_false, ↓reduceIte]
  have hOwn3 := hOwn3Fn hr
  have hCtxIn3 : ∀ mF, (td3.mem (H3, ext3) stRaw rt 0#64 envPtr ⋆ ed.mem (H3, ext3) envPtr ⋆
      lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw err3 0#32 ⋆ F_out) mF → ctxRaw ∈ mF :=
    fun _ hmF => ps_sep_mem_of_left (by fperm hmF :
      (lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
        (td3.mem (H3, ext3) stRaw rt 0#64 envPtr ⋆ ed.mem (H3, ext3) envPtr ⋆
         lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw err3 0#32 ⋆ F_out)) _)
      fun _ hc => region_mem_base (by decide) (lkSfCtxMem_to_region hc)
  have hStIn3 : ∀ mF, (td3.mem (H3, ext3) stRaw rt 0#64 envPtr ⋆ ed.mem (H3, ext3) envPtr ⋆
      lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw err3 0#32 ⋆ F_out) mF → stRaw ∈ mF :=
    fun _ hmF => ps_sep_mem_of_left (by fperm hmF :
      (td3.mem (H3, ext3) stRaw rt 0#64 envPtr ⋆
        (ed.mem (H3, ext3) envPtr ⋆ lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
         lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw err3 0#32 ⋆ F_out)) _)
      fun _ hT => td3.mem_base hT
  have hExtCtx3 : ext3 ctxRaw = some (allocCap 40) :=
    (v2NonInd_twoZoneExt_scratchOwn_to_ext (by have hm := hRun3.2.2.2.2.2.2.2; fperm hm)
      (hOwn3 (40#64, ctxRaw) List.mem_cons_self) hCtxIn3).1
  have hExtSt3 : ext3 stRaw = some (allocCap 216) :=
    (v2NonInd_twoZoneExt_scratchOwn_to_ext (by have hm := hRun3.2.2.2.2.2.2.2; fperm hm)
      (hOwn3 (216#64, stRaw) (List.mem_cons_of_mem _ List.mem_cons_self)) hStIn3).1
  refine ps_run_dec_step hnd hRun3 fun _ H4 m4 hle3 hRun4 => ?_
  have hOwn4 : SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 := by
    intro bp hbp
    rcases List.mem_cons.mp hbp with rfl | hbp1
    · exact v2NonInd_twoZoneExt_ext_to_scratchOwn (by have hm := hRun4.2.2.2.2.2.2.2; fperm hm)
        hExtCtx3
    · rcases List.mem_singleton.mp hbp1 with rfl
      exact v2NonInd_twoZoneExt_ext_to_scratchOwn (by have hm := hRun4.2.2.2.2.2.2.2; fperm hm)
        hExtSt3
  have hle04 := ps_le_trans (ps_le_trans_add1 hle1 hle2) hle3
  exact hOk H4 ext3 td3 err3 m4 val' hle04 hOwn4 hRun4 htrVal hwfVal huseVal fun us hlen hok =>
    let ⟨_, hHasVt, _⟩ := hAllVt us hlen hok
    let ⟨_, hBu', hDeq⟩ := hCic2 hr us hlen hok
    .defeq hBu' hDeq hHasVt

private theorem ps_thmDecl_sound
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    {Frame : Type} (Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    {rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI declPtr : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {okVal : List Nat → Prop}
    {H2 : LkHeapMap} {ext : AllocMap} {rest ex : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {tv : LkTheoremVal}
    {Roots : BitVec 64 → Prop} {RoFrame F_extra : Mem 64 → Prop} {m3 : Mem 64}
    (addrs : LkTcCallbackAddrs)
    (hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw)
    (hΨAd :
      let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
      let ΓAd := sfV2AdTcEnv ro Ψ_tc semL2 Γ1b
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx →
        Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
        xs mx Px Xx → Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32] xs mx Px Xx →
        Ψ_ad pIP [i64, i64, i32, i64, i64] [i32] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
        xs mx Px Xx → Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32] xs mx Px Xx))
    (hopsNe : opsRaw ≠ 0#64) (hOpsAl : opsRaw.toNat % 8 = 0)
    (hGate : LkDeclStd3GateOk H2 ed (.thmDecl tv)) (hRef : LkEnvDataReflectsLkEnv H2 ed lkenv)
    (hDecl2 : LiveDeclIn H2 declPtr (.thmDecl tv)) (hRootDecl : Roots declPtr)
    (hRootsSub : ∀ q, Roots q → 0 < rest q)
    (hDeclR : HeapReach H2 (fun q => 0 < rest q) declPtr)
    (hRun : v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest
      (sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)
      H2 ext ex ed td 0#32 0#32 m3)
    (hInv3 : SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3)
    (hOwn2 : SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m3)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H2 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H2 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H2 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H2 ent.cinfo ci)
    (hUses : EnvUsesOnlyDeclared env)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hNonEmpty : ∀ lps : List LkName, ∃ us, us.length = lps.length ∧ okVal us)
    (hLvlB : LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal (.thmDecl tv))
    (hCohDecl : ∀ us, us.length = tv.toConstantVal.levelParams.length → okVal us →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv tv.toConstantVal.levelParams
        (fun i => us.getD i 0) .empty tv.toConstantVal.type ∧
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv tv.toConstantVal.levelParams
        (fun i => us.getD i 0) .empty tv.value)
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (hTriad : ∀ (v : Nat → Nat) (tc : BitVec 64), tc ≠ 0#64 →
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc))
    (hEnterInv : ∀ {tc H ext0 R_keep F_rest lps m1} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      v2NonIndTcAllocPostMem rt envPtr stRaw 0#64 tc H ext0 R_keep F_rest m1 →
      ∃ Fr, invH (fun i => us.getD i 0) tc H Fr .empty lps 128 m1 ∧
        LiveFootprint H (HeapReach H (rcSupp R_keep)))
    (hExitInv : ∀ {tc r H_tc Fr lps m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps 128 m2 →
      ∃ (lh ln lp0 lps0 rd mrd fl d1 d2 dn natMax : BitVec 64)
        (ds er te pad err1 : BitVec 32) (tcCap : Nat) (ext0 : AllocMap) (R_keep0 : Bag)
        (F_rest0 : Mem 64 → Prop),
        120 ≤ tcCap ∧ tc.toNat + tcCap < 2 ^ 64 ∧ ext0 tc = none ∧
        ext0 ctxRaw = some (allocCap 40) ∧ ext0 stRaw = some (allocCap 216) ∧
        (lh = 0#64 ∨ isTaggedScalar lh = true) ∧
        v2HeapInv H_tc (bagAdd (v2BagOfTcTmp lh d1 d2 dn) (bagAdd (v2BagOfOptPtr r) R_keep0)) ∧
        LkExtFramed ext0 (cell64 stRaw rt ⋆ cell (t := i32) (opsRaw + 48#64) err1 ⋆ F_rest0) ∧
        (LkTwoZoneExtInv rt H_tc LkPersistMap.empty (ext0.insert tc tcCap) ⋆
         lkTypeCheckerMem tc stRaw lh ln lp0 ds er lps0 rd mrd fl te pad d1 d2 dn 0#64 natMax ⋆
         region (tc + 120#64) (tcCap - 120) ⋆
         cell64 stRaw rt ⋆ cell (t := i32) (opsRaw + 48#64) err1 ⋆ F_rest0) m2) :
    let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw 0#64
      ctxRaw opsRaw RoFrame
    lkCWrapVoidSpec (lkLeanAddDeclSpec Ψ_ad (fun _ _ _ _ => False)
      (sfLeanAddAxiomGenRealSpec Ψ_ad sfCheckNameLocalSpec sfEnvStoreConstLocalSpec)
      (sfLeanAddDefnGenRealSpec Ψ_ad sfCheckNameLocalSpec sfEnvStoreConstLocalSpec)
      (sfLeanAddThmGenRealSpec Ψ_ad sfCheckNameLocalSpec sfEnvStoreConstLocalSpec)
      (fun _ _ _ _ => False) (fun _ _ _ _ => False))
      (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 =>
        rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧
            env.LE env' ∧
            LkEnvContainsDecl lkenv' (.thmDecl tv) ∧
            VEnvContainsDecl env' (.thmDecl tv) ∧
            LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
            SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
              region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4)
      (fun _ _ _ _ => False) := by
  let F_out : Mem 64 → Prop :=
    sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra
  let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw 0#64
    ctxRaw opsRaw RoFrame
  have hKmF : KeepMetaOnFrame rt ExtFrame
      (SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)]) :=
    sfV2Capstone_keepMetaOnFrame_ctxSt rt 0#64 envPtr stRaw 0#64 ctxRaw opsRaw RoFrame
  have hinv0 := lkTwoZoneExt_to_liveHeapInv (by have hm := hRun.2.2.2.2.2.2.2; fperm hm)
    hRun.2.2.2.2.2.1.1.2.2.2.2.2.1
  rcases hDecl2 with ⟨vp, hc0, cvp, valp, ap, hc1, hcv, hval, hall⟩
  dsimp only [lkCWrapVoidSpec]
  refine ps_spec_to_lkCps ?_
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.1.1.1, hc0.1⟩⟩)]
  refine ps_spec_to_lkCps (v2NonInd_liveCtor_objTag hinv0 hc0 (by decide) ?_)
  simp only [show (2#32 : BitVec 32) ≠ 4#32 by decide, hc0.2.1, Bool.false_eq_true,
    show (2#32 : BitVec 32) ≠ 0#32 by decide, show (2#32 : BitVec 32) ≠ 1#32 by decide, ↓reduceIte]
  refine ps_spec_to_lkCps ?_; dsimp only [sfLeanAddThmGenRealSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.1.1.1,
    not_or.mpr ⟨hc0.1, by rw [hc0.2.1]; decide⟩⟩⟩)]
  refine ps_spec_to_lkCps (v2NonInd_liveCtor_objTag hinv0 hc0 (by decide) ?_)
  rw [ite_eq_right (by decide : ¬ (2#32 : BitVec 32) ≠ 2#32)]
  refine ps_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hc0 0 (by simp) ?_)
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32), ite_eq_right hopsNe]
  refine ⟨pIP, _, by have hm := hRun.2.2.2.2.2.2.2; unfold lkAddDeclTcOpsMem at hm; fperm hm, ?_⟩
  by_cases hip0 : pIP = 0#64
  · rw [ite_eq_left hip0]; exact fun h0 => absurd h0 (by decide)
  rw [ite_eq_right hip0]
  refine ps_spec_to_lkCps (v2NonInd_liveCtor_ctorGet0 hinv0 hc1 ?_)
  rcases tv with ⟨⟨nm, lps, ty⟩, val, all⟩
  rcases hcv with ⟨np, lp, tp, hcvC, hnm, hlps, hty⟩
  refine ps_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hcvC 2 (by simp) ?_)
  refine ps_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hc1 1 (by simp) ?_)
  have hRvp : HeapReach H2 (fun q => 0 < rest q) vp :=
    TwoZoneReach.step hDeclR (Or.inl ⟨2, [vp], [], hc0, List.mem_cons_self⟩)
  have hRcv : HeapReach H2 (fun q => 0 < rest q) cvp :=
    TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, ap], [], hc1, List.mem_cons_self⟩)
  have hRval : HeapReach H2 (fun q => 0 < rest q) valp :=
    TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, ap], [], hc1,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have hRap : HeapReach H2 (fun q => 0 < rest q) ap :=
    TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, ap], [], hc1,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
  have hRtp : HeapReach H2 (fun q => 0 < rest q) tp :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np, lp, tp], [], hcvC,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
  have hRcvR : HeapReach H2 Roots cvp := TwoZoneReach.step (TwoZoneReach.step
    (TwoZoneReach.root hRootDecl) (Or.inl ⟨2, [vp], [], hc0, List.mem_cons_self⟩))
    (Or.inl ⟨0, [cvp, valp, ap], [], hc1, List.mem_cons_self⟩)
  refine ps_expVoid_enter (ps_checkConstantVal_sound (cv := ⟨nm, lps, ty⟩) deps api hL2Sub Ψ_tc
    Ψ1b ro Ψ_ad hnd hΨm hΨA hΨtcM hΨ1bLe hB hΨAd hopsNe hOpsAl hAddrs hRootsSub hQi hTl hSnd0
    hCmp0 hOwn2 hUses hmE hNonEmpty
    (fun us hlen hok => ⟨(hCohDecl us hlen hok).1, (hLvlB us hlen hok).1⟩) hTriad hEnterInv
    hExitInv ⟨np, lp, tp, hcvC, hnm, hlps, hty⟩ hRcvR hRcv hRun
    (fun e _ he => by simp only [↓reduceIte]; exact fun h0 => absurd h0 he)
    fun H1 ext1 td1 err1 m1 ty' u hle1 _ hRun1 hFresh hNd hLcTy htrTy hTyWf hTyUses hHasTy => ?_)
  simp only [Bool.true_eq_false, ↓reduceIte]
  have hle1R : LkHeapLeOn (HeapReach H2 (fun q => 0 < rest q)) H2 H1 :=
    hle1.anti fun _ => ps_reach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
  have hty1 := liveExprIn_mono_on hle1R (heapClosed_reach _ _) hRtp hty
  have hRtp1 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle1R
    (fun _ hq => TwoZoneReach.root hq) tp hRtp
  have hEx0 : ∀ {tc r H_tc Fr lps m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps 128 m2 →
      v2NonIndTcFreePreMem rt stRaw 0#64 tc (opsRaw + 48#64) r H_tc m2 := by
    intro tc r H_tc Fr lps m2 us htc0 hlen hok hI
    rcases hExitInv htc0 hlen hok hI with ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax,
      ds, er, te, pad, err1, tcCap, ext0, R_keep0, F_rest0, h1, h2, h3, _, _, h6, h7, h8, h9⟩
    exact ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te, pad, err1, tcCap,
      ext0, R_keep0, F_rest0, h1, h2, h3, h6, h7, h8, h9⟩
  have hBr := sfV2Plain_nonIndTcBridge_discharged deps api hL2Sub Ψ_tc Ψ1b ro Ψ_ad hnd hΨm hΨA
    hΨtcM hΨ1bLe hB (ctxRaw := ctxRaw) (pAI := pAI) (F_out := F_out) hΨAd hUses hmE hNonEmpty
    hTriad hEnterInv hEx0
  refine ps_expBool_enter ?_
  refine ⟨pIP, ctxRaw, err1, _,
    by have hm1 := hRun1.2.2.2.2.2.2.2; unfold lkAddDeclTcOpsMem at hm1; fperm hm1,
    fun mw1 hmw1 => ?_⟩
  have hRun1w : v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
      H1 ext1 ex ed td1 0#32 0#32 mw1 :=
    ⟨hRun1.1, hRun1.2.1, hRun1.2.2.1, hRun1.2.2.2.1, hRun1.2.2.2.2.1, hRun1.2.2.2.2.2.1,
     ps_extSplit_setErr hRun1.2.2.2.2.2.2.1, by unfold lkAddDeclTcOpsMem; fperm hmw1⟩
  refine hBr.2.2.1 hty1 hRtp1 hLcTy htrTy
    (fun us hlen hok => ⟨(hCohDecl us hlen hok).1, (hHasTy us hlen hok).2⟩) hRun1w
    fun rP H3 ext3 td3 err3 m2 hle2 hRun2 hPropFn => ?_
  refine ⟨err3, _,
    by have hm2 := hRun2.2.2.2.2.2.2.2; unfold lkAddDeclTcOpsMem at hm2; fperm hm2, ?_⟩
  by_cases he3 : err3 ≠ 0#32
  · rw [ite_eq_left he3]; simp only [↓reduceIte]; exact fun h0 => absurd h0 he3
  rw [ite_eq_right he3]
  by_cases hrP : rP = 0#32
  · subst hrP; simp only [ne_eq, not_true_eq_false, decide_false, Bool.true_eq_false, ↓reduceIte]
    exact fun h0 => absurd h0 (by decide)
  simp only [ne_eq, hrP, not_false_eq_true, decide_true, Bool.true_eq_false, ↓reduceIte]
  have hPropTy := hPropFn hrP
  have hle02 := ps_le_trans hle1 hle2
  have hle02R : LkHeapLeOn (HeapReach H2 (fun q => 0 < rest q)) H2 H3 :=
    hle02.anti fun _ => ps_reach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
  have hcv2 : LkConstantVal.Realizes H3 LkPersistMap.empty ⟨nm, lps, ty⟩ cvp :=
    liveCValIn_mono_on hle02R (heapClosed_reach _ _) hRcv ⟨np, lp, tp, hcvC, hnm, hlps, hty⟩
  have hval2 := liveExprIn_mono_on hle02R (heapClosed_reach _ _) hRval hval
  have hRcv2 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle02R
    (fun _ hq => TwoZoneReach.root hq) cvp hRcv
  have hRval2 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle02R
    (fun _ hq => TwoZoneReach.root hq) valp hRval
  refine ps_expVoid_enter (ps_checkValHasType_sound (cv := ⟨nm, lps, ty⟩) (u := .zero) deps api
    hL2Sub Ψ_tc Ψ1b ro Ψ_ad hnd hΨm hΨA hΨtcM hΨ1bLe hB hΨAd hopsNe hUses hmE hNonEmpty hLcTy
    htrTy (fun us hlen hok => ⟨(hCohDecl us hlen hok).1, Nat.zero_le 8, hPropTy us hlen hok⟩)
    (fun us hlen hok => ⟨(hCohDecl us hlen hok).2, (hLvlB us hlen hok).2⟩) hTriad hEnterInv
    hExitInv hcv2 hRcv2 hval2 hRval2 hRun2
    (fun e _ he => by simp only [↓reduceIte]; exact fun h0 => absurd h0 he)
    fun H4 ext4 td4 err4 m3' val' hle3 hOwn3' hRun3 htrVal hValWf hValUses hHasVal => ?_)
  simp only [Bool.true_eq_false, ↓reduceIte]
  have hle03 := ps_le_trans hle02 hle3
  have hle03R : LkHeapLeOn (HeapReach H2 (fun q => 0 < rest q)) H2 H4 :=
    hle03.anti fun _ => ps_reach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
  have hci0 : LiveCInfoIn H2 declPtr (.thmInfo ⟨⟨nm, lps, ty⟩, val, all⟩) :=
    ⟨vp, hc0, cvp, valp, ap, hc1, ⟨np, lp, tp, hcvC, hnm, hlps, hty⟩, hval, hall⟩
  have hci3 : LiveCInfoIn H4 declPtr (.thmInfo ⟨⟨nm, lps, ty⟩, val, all⟩) :=
    ⟨vp, ps_liveCtor_mono_on hle03R hDeclR hc0, cvp, valp, ap,
     ps_liveCtor_mono_on hle03R hRvp hc1,
     liveCValIn_mono_on hle03R (heapClosed_reach _ _) hRcv ⟨np, lp, tp, hcvC, hnm, hlps, hty⟩,
     liveExprIn_mono_on hle03R (heapClosed_reach _ _) hRval hval,
     liveLpsIn_mono_on hle03R (heapClosed_reach _ _) hRap hall⟩
  have hDeclR3 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle03R
    (fun _ hq => TwoZoneReach.root hq) declPtr hDeclR
  refine ps_spec_to_lkCps (v2NonInd_storeConst0_walk_wf
    (ci := .thmInfo ⟨⟨nm, lps, ty⟩, val, all⟩) hKmF hci0 hRootDecl
    (ps_run_to_opsDenEnvFramedWf hAddrs hRootsSub hle03 hQi hTl hSnd0 hCmp0 hOwn3' hRun3) hFresh
    (fun e _ he _ => fun h0 => absurd h0 he)
    (fun lkenv' m4 hDen' hAdd _ => by
      intro _
      exact v2NonInd_addConst_cic_step (ci := .thmInfo ⟨⟨nm, lps, ty⟩, val, all⟩)
        hInv3.2.1 hInv3.2.2.1 hGate hRef hFresh hAdd hDen'
        (Or.inr (Or.inr ⟨⟨⟨nm, lps, ty⟩, val, all⟩, ty', val', rfl, rfl, hNd, htrTy, htrVal,
          hTyWf, hValWf, hTyUses, hValUses, hHasVal⟩)))
    (ps_storeConst0_true (fun _ h => by cases h) hci3 hDeclR3 hRun3))

/-! ## 2. Bridge-Closed Plain-Mode (`hooks = 0#64`) ALL-4 Non-Inductive `hAdSound` -/

public section

/-- **Bridge-Closed Plain-Mode (`hooks = 0#64`) ALL-4 Non-Inductive `hAdSound` With Full
Declaration Containment (`sfV2Plain_hAdSound_nonInd_bridgeClosed`):**
constructively discharges ALL `4` non-inductive declaration kinds (`axDecl`, `defnDecl`, `thmDecl`,
AND `quotDecl` for BOTH `quotInit = false` AND `quotInit = true`!) with **ZERO
`v2NonIndTcBridge`**, **ZERO `hDet`**, **ZERO `hCb`**, **ZERO `hJitExec`**, **ZERO
`hQuotInitFalse`**, and **ZERO `LkMpzAllocClosedOn`**! -/
theorem sfV2Plain_hAdSound_nonInd_bridgeClosed
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (ro : RoState) (Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hΨM : v2ObsCodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    {Frame : Type} {rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI declPtr : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {okVal : List Nat → Prop}
    {H2 : LkHeapMap} {ext : AllocMap} {rest ex : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {decl : LkDecl}
    {Roots : BitVec 64 → Prop} {RoFrame F_extra : Mem 64 → Prop}
    {m3 : Mem 64} {Q3 : Post [i32]}
    (addrs : LkTcCallbackAddrs)
    (hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw)
    (hΨAd :
      let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
      let ΓAd := sfV2AdTcEnv ro Ψ_tc semL2 Γ1b
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx →
        Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
        xs mx Px Xx → Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32] xs mx Px Xx →
        Ψ_ad pIP [i64, i64, i32, i64, i64] [i32] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
        xs mx Px Xx → Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32] xs mx Px Xx))
    (hopsNe : opsRaw ≠ 0#64)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    (hGate : LkDeclStd3GateOk H2 ed decl)
    (hRef : LkEnvDataReflectsLkEnv H2 ed lkenv)
    (hSup : SfSupportedDecl decl)
    (hDecl2 : LiveDeclIn H2 declPtr decl) (hRootDecl : Roots declPtr)
    (hRootsSub : ∀ q, Roots q → 0 < rest q)
    (hDeclR : HeapReach H2 (fun q => 0 < rest q) declPtr)
    (hRun : v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest
      (sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)
      H2 ext ex ed td 0#32 0#32 m3)
    (hInv3 : SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3)
    (hOwn3 : SfScratchOwned (sfScratchOwn rt)
      [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m3)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hNonEmpty : ∀ lps : List LkName, ∃ us, us.length = lps.length ∧ okVal us)
    (hAxOk : ∀ av, decl = .axDecl av → okVal (List.replicate av.toConstantVal.levelParams.length 0))
    (hLvlB : LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal decl)
    (hCohDecl : match decl with
      | .axDecl av => ∀ us, us.length = av.toConstantVal.levelParams.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv av.toConstantVal.levelParams
            (fun i => us.getD i 0) .empty av.toConstantVal.type
      | .defnDecl dv => ∀ us, us.length = dv.toConstantVal.levelParams.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv dv.toConstantVal.levelParams
            (fun i => us.getD i 0) .empty dv.toConstantVal.type ∧
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv dv.toConstantVal.levelParams
            (fun i => us.getD i 0) .empty dv.value
      | .thmDecl tv => ∀ us, us.length = tv.toConstantVal.levelParams.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv tv.toConstantVal.levelParams
            (fun i => us.getD i 0) .empty tv.toConstantVal.type ∧
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv tv.toConstantVal.levelParams
            (fun i => us.getD i 0) .empty tv.value
      | _ => True)
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (hTriad : ∀ (v : Nat → Nat) (tc : BitVec 64), tc ≠ 0#64 →
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc))
    (hEnterInv : ∀ {tc H ext0 R_keep F_rest lps m1} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      v2NonIndTcAllocPostMem rt envPtr stRaw 0#64 tc H ext0 R_keep F_rest m1 →
      ∃ Fr, invH (fun i => us.getD i 0) tc H Fr .empty lps 128 m1 ∧
        LiveFootprint H (HeapReach H (rcSupp R_keep)))
    (hExitInv : ∀ {tc r H_tc Fr lps m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps 128 m2 →
      ∃ (lh ln lp0 lps0 rd mrd fl d1 d2 dn natMax : BitVec 64)
        (ds er te pad err1 : BitVec 32) (tcCap : Nat) (ext0 : AllocMap) (R_keep0 : Bag)
        (F_rest0 : Mem 64 → Prop),
        120 ≤ tcCap ∧ tc.toNat + tcCap < 2 ^ 64 ∧ ext0 tc = none ∧
        ext0 ctxRaw = some (allocCap 40) ∧ ext0 stRaw = some (allocCap 216) ∧
        (lh = 0#64 ∨ isTaggedScalar lh = true) ∧
        v2HeapInv H_tc (bagAdd (v2BagOfTcTmp lh d1 d2 dn) (bagAdd (v2BagOfOptPtr r) R_keep0)) ∧
        LkExtFramed ext0 (cell64 stRaw rt ⋆ cell (t := i32) (opsRaw + 48#64) err1 ⋆ F_rest0) ∧
        (LkTwoZoneExtInv rt H_tc LkPersistMap.empty (ext0.insert tc tcCap) ⋆
         lkTypeCheckerMem tc stRaw lh ln lp0 ds er lps0 rd mrd fl te pad d1 d2 dn 0#64 natMax ⋆
         region (tc + 120#64) (tcCap - 120) ⋆
         cell64 stRaw rt ⋆ cell (t := i32) (opsRaw + 48#64) err1 ⋆ F_rest0) m2)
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
            LkEnvContainsDecl lkenv' decl ∧
            VEnvContainsDecl env' decl ∧
            LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
            SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
              region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
      (fun _ _ _ _ => False) := by
  let F_out : Mem 64 → Prop :=
    sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra
  let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw 0#64
    ctxRaw opsRaw RoFrame
  have hKmF : KeepMetaOnFrame rt ExtFrame
      (SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)]) :=
    sfV2Capstone_keepMetaOnFrame_ctxSt rt 0#64 envPtr stRaw 0#64 ctxRaw opsRaw RoFrame
  have hOwn2 : SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m3 :=
    fun bp hbp => hOwn3 bp (List.mem_cons_of_mem _ hbp)
  have hOpsAl : opsRaw.toNat % 8 = 0 := by
    have ⟨_, h16⟩ := v2NonInd_twoZoneExt_scratchOwn_to_ext (ext := ext)
      (F := td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆ ed.mem (H2, ext) envPtr ⋆
        lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_out)
      (by have hm := hRun.2.2.2.2.2.2.2; fperm hm)
      (hOwn3 (56#64, opsRaw) List.mem_cons_self) fun _ hF =>
        ps_sep_mem_of_left (by fperm hF :
          (lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
            (td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆ ed.mem (H2, ext) envPtr ⋆
             lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F_out)) _)
          fun _ ho => region_mem_base (by decide) (lkAddDeclTcOpsMem_to_region ho)
    dsimp only at h16; omega
  have hUses : EnvUsesOnlyDeclared env :=
    (wfStd3CastB_model_exists_cast boundedHierarchy8 hInv3.2.1.wf_cast).2.1
  obtain ⟨hQi, hTl, hSnd0, hCmp0⟩ := ps_reconcile_env_init hRun.2.2.2.1 hRef
    hRun.2.2.2.2.2.1.1.1 (let ⟨F_l, hmL⟩ := hInv3.2.2.2.2.2;
      ⟨LkLiveHeapInvCore rt H2 ⋆ F_l, by dsimp only [lkConcreteHeapDen] at hmL; fperm hmL⟩)
    (by have hm := hRun.2.2.2.2.2.2.2; fperm hm)
  cases hD : decl with
  | opaqueDecl _ | mutualDefnDecl _ => rw [hD] at hSup; exact False.elim hSup
  | inductDecl lps np tys isU => exact absurd hD (hNotInd lps np tys isU)
  | quotDecl =>
    subst hD
    let F_ctx : Mem 64 → Prop :=
      td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆
      lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_out
    have hCtxInF : ∀ mF, F_ctx mF → ctxRaw ∈ mF := fun _ hmF =>
      ps_sep_mem_of_left (by dsimp only [F_ctx] at hmF; fperm hmF :
        (lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
          (td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆
           lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_out)) _)
        fun _ hc => region_mem_base (by decide) (lkSfCtxMem_to_region hc)
    have hStInF : ∀ mF, F_ctx mF → stRaw ∈ mF := fun _ hmF =>
      ps_sep_mem_of_left (by dsimp only [F_ctx] at hmF; fperm hmF :
        (td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆
          (lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
           lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_out)) _)
        fun _ hT => td.mem_base hT
    have hExtCtx : ext ctxRaw = some (allocCap 40) :=
      (v2NonInd_twoZoneExt_scratchOwn_to_ext (by have hm := hRun.2.2.2.2.2.2.2; fperm hm)
        (hOwn3 (40#64, ctxRaw) (List.mem_cons_of_mem _ List.mem_cons_self))
        fun _ hM => ps_sep_mem_of_left (by fperm hM : (F_ctx ⋆ ed.mem (H2, ext) envPtr) _)
          hCtxInF).1
    have hExtSt : ext stRaw = some (allocCap 216) :=
      (v2NonInd_twoZoneExt_scratchOwn_to_ext (by have hm := hRun.2.2.2.2.2.2.2; fperm hm)
        (hOwn3 (216#64, stRaw)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        fun _ hM => ps_sep_mem_of_left (by fperm hM : (F_ctx ⋆ ed.mem (H2, ext) envPtr) _)
          hStInF).1
    have hFctxToExt : ∀ mF, F_ctx mF → ∃ F4, (region opsRaw 56 ⋆ ExtFrame ⋆ F4) mF := by
      intro mF hmF
      obtain ⟨Ftc, hm1⟩ := sep_ex_l.mp (sep_mono (P := td.mem (H2, ext) stRaw rt 0#64 envPtr)
        (fun _ => v2NonInd_tcDataMem_to_initMem) (by dsimp only [F_ctx] at hmF; fperm hmF))
      have hm2 := sep_mono (P := lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32)
        (fun _ => lkAddDeclTcOpsMem_to_region) (by fperm hm1)
      have hm3f := sep_mono (P := lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32)
        (P' := fun mx => ∃ mR fu lE pC, lkSfCtxMem ctxRaw stRaw 0#64 mR fu lE pC mx)
        (fun _ hc => ⟨64#64, 128#64, 0#32, 0#32, hc⟩) (by fperm hm2)
      exact ⟨Ftc ⋆ F_extra, by dsimp only [ExtFrame, SfDeclStepExtFrame]; fperm hm3f⟩
    exact sfV2Align_addDecl_quot_sound_uncond (F_ctx := F_ctx) ro Ψ_ad hxb hΨm hL1 hShortNm hGd
      hΨM hΨA hM0 hA0 hRun.1 hGate hRef hDecl2 hRootsSub hRun.2.2.2.1
      (v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hRun.2.2.2.2.2.1)
      (ps_run_envExtSplit hRun) hExtCtx hExtSt hCtxInF hStInF hFctxToExt
      (by have hm := hRun.2.2.2.2.2.2.2; fperm hm) hInv3 hPre3
  | axDecl av =>
    subst hD; dsimp only at hCohDecl hLvlB
    refine v2NonInd_addDecl_axDefnThm_sound_declContains ro Ψ_ad hxb hΨm hL1 hShortNm hGd hΨM
      hΨA hM0 hA0 ?_ hPre3
    have hinv0 := lkTwoZoneExt_to_liveHeapInv (by have hm := hRun.2.2.2.2.2.2.2; fperm hm)
      hRun.2.2.2.2.2.1.1.2.2.2.2.2.1
    rcases hDecl2 with ⟨vp, hc0, cvp, hc1, hcv⟩
    dsimp only [lkCWrapVoidSpec]
    refine ps_spec_to_lkCps ?_
    dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec]
    rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.1.1.1, hc0.1⟩⟩)]
    refine ps_spec_to_lkCps (v2NonInd_liveCtor_objTag hinv0 hc0 (by decide) ?_)
    simp only [show (0#32 : BitVec 32) ≠ 4#32 by decide, hc0.2.1, Bool.false_eq_true, ↓reduceIte]
    refine ps_spec_to_lkCps ?_; dsimp only [sfLeanAddAxiomGenRealSpec]
    rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.1.1.1,
      not_or.mpr ⟨hc0.1, by rw [hc0.2.1]; decide⟩⟩⟩)]
    refine ps_spec_to_lkCps (v2NonInd_liveCtor_objTag hinv0 hc0 (by decide) ?_)
    rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
    refine ps_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hc0 0 (by simp) ?_)
    rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    refine ps_spec_to_lkCps (v2NonInd_liveCtor_ctorGet0 hinv0 hc1 ?_)
    refine ps_spec_to_lkCps (v2NonInd_liveCtor_scalarU8 hinv0 hc1 ?_)
    rw [hGate.1.1]; simp only [Bool.false_eq_true, ↓reduceIte,
      show ((0 : UInt8).toBitVec.setWidth 32) = 0#32 by decide]
    have hRvp : HeapReach H2 (fun q => 0 < rest q) vp :=
      TwoZoneReach.step hDeclR (Or.inl ⟨0, [vp], [], hc0, List.mem_cons_self⟩)
    have hRcv : HeapReach H2 (fun q => 0 < rest q) cvp :=
      TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp], _, hc1, List.mem_cons_self⟩)
    have hRcvR : HeapReach H2 Roots cvp := TwoZoneReach.step (TwoZoneReach.step
      (TwoZoneReach.root hRootDecl) (Or.inl ⟨0, [vp], [], hc0, List.mem_cons_self⟩))
      (Or.inl ⟨0, [cvp], _, hc1, List.mem_cons_self⟩)
    refine ps_expVoid_enter (ps_checkConstantVal_sound deps api hL2Sub Ψ_tc Ψ1b ro Ψ_ad hnd hΨm
      hΨA hΨtcM hΨ1bLe hB hΨAd hopsNe hOpsAl hAddrs hRootsSub hQi hTl hSnd0 hCmp0 hOwn2 hUses hmE
      hNonEmpty (fun us hlen hok => ⟨hCohDecl us hlen hok, hLvlB us hlen hok⟩) hTriad hEnterInv
      hExitInv hcv hRcvR hRcv hRun
      (fun e _ he => by simp only [↓reduceIte]; exact fun h0 => absurd h0 he)
      fun H1 ext1 td1 err1 m1 ty' u hle1 hOwn1 hRun1 hFresh hNd _ htrTy _ hTyUses hHasTy => ?_)
    simp only [Bool.true_eq_false, ↓reduceIte]
    have hleR : LkHeapLeOn (HeapReach H2 (fun q => 0 < rest q)) H2 H1 :=
      hle1.anti fun _ => ps_reach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
    have hci0 : LiveCInfoIn H2 declPtr (.axInfo av) := ⟨vp, hc0, cvp, hc1, hcv⟩
    have hci1 : LiveCInfoIn H1 declPtr (.axInfo av) :=
      ⟨vp, ps_liveCtor_mono_on hleR hDeclR hc0, cvp, ps_liveCtor_mono_on hleR hRvp hc1,
       liveCValIn_mono_on hleR (heapClosed_reach _ _) hRcv hcv⟩
    have hDeclR1 : HeapReach H1 (fun q => 0 < rest q) declPtr :=
      UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR
        (fun _ hq => TwoZoneReach.root hq) declPtr hDeclR
    refine ps_spec_to_lkCps (v2NonInd_storeConst0_walk_wf (ci := .axInfo av) hKmF hci0 hRootDecl
      (ps_run_to_opsDenEnvFramedWf hAddrs hRootsSub hle1 hQi hTl hSnd0 hCmp0 hOwn1 hRun1) hFresh
      (fun e _ he _ => fun h0 => absurd h0 he)
      (fun lkenv' m4 hDen' hAdd _ => by
        intro _
        exact v2NonInd_addConst_cic_step (ci := .axInfo av) hInv3.2.1 hInv3.2.2.1 hGate hRef
          hFresh hAdd hDen'
          (Or.inl ⟨av, ty', u, rfl, rfl, hNd, hAxOk av rfl, htrTy, hTyUses, hHasTy⟩))
      (ps_storeConst0_true (fun _ h => by cases h) hci1 hDeclR1 hRun1))
  | defnDecl dv =>
    subst hD; dsimp only at hCohDecl hLvlB
    refine v2NonInd_addDecl_axDefnThm_sound_declContains ro Ψ_ad hxb hΨm hL1 hShortNm hGd hΨM
      hΨA hM0 hA0 ?_ hPre3
    have hinv0 := lkTwoZoneExt_to_liveHeapInv (by have hm := hRun.2.2.2.2.2.2.2; fperm hm)
      hRun.2.2.2.2.2.1.1.2.2.2.2.2.1
    rcases hDecl2 with ⟨vp, hc0, cvp, valp, hp, ap, hc1, hcv, hval, hhi, hall⟩
    dsimp only [lkCWrapVoidSpec]
    refine ps_spec_to_lkCps ?_
    dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec]
    rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.1.1.1, hc0.1⟩⟩)]
    refine ps_spec_to_lkCps (v2NonInd_liveCtor_objTag hinv0 hc0 (by decide) ?_)
    simp only [show (1#32 : BitVec 32) ≠ 4#32 by decide, hc0.2.1, Bool.false_eq_true,
      show (1#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte]
    refine ps_spec_to_lkCps ?_; dsimp only [sfLeanAddDefnGenRealSpec]
    rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.1.1.1,
      not_or.mpr ⟨hc0.1, by rw [hc0.2.1]; decide⟩⟩⟩)]
    refine ps_spec_to_lkCps (v2NonInd_liveCtor_objTag hinv0 hc0 (by decide) ?_)
    rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) ≠ 1#32)]
    refine ps_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hc0 0 (by simp) ?_)
    refine ps_spec_to_lkCps (v2NonInd_liveCtor_ctorGet0 hinv0 hc1 ?_)
    refine ps_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hc1 1 (by simp) ?_)
    refine ps_spec_to_lkCps (v2NonInd_liveCtor_scalarU8 hinv0 hc1 ?_)
    rw [hGate.1]; simp only [LkDefSafety.toU8,
      show ((1#8 : BitVec 8).toNat.toUInt8.toBitVec.setWidth 32) = 1#32 by decide,
      ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32),
      ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    have hRvp : HeapReach H2 (fun q => 0 < rest q) vp :=
      TwoZoneReach.step hDeclR (Or.inl ⟨1, [vp], [], hc0, List.mem_cons_self⟩)
    have hRcv : HeapReach H2 (fun q => 0 < rest q) cvp :=
      TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, hp, ap], _, hc1, List.mem_cons_self⟩)
    have hRval : HeapReach H2 (fun q => 0 < rest q) valp :=
      TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, hp, ap], _, hc1,
        List.mem_cons_of_mem _ List.mem_cons_self⟩)
    have hRhp : HeapReach H2 (fun q => 0 < rest q) hp :=
      TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, hp, ap], _, hc1,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
    have hRap : HeapReach H2 (fun q => 0 < rest q) ap :=
      TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, hp, ap], _, hc1,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))⟩)
    have hRcvR : HeapReach H2 Roots cvp := TwoZoneReach.step (TwoZoneReach.step
      (TwoZoneReach.root hRootDecl) (Or.inl ⟨1, [vp], [], hc0, List.mem_cons_self⟩))
      (Or.inl ⟨0, [cvp, valp, hp, ap], _, hc1, List.mem_cons_self⟩)
    refine ps_expVoid_enter (ps_checkConstantVal_sound deps api hL2Sub Ψ_tc Ψ1b ro Ψ_ad hnd hΨm
      hΨA hΨtcM hΨ1bLe hB hΨAd hopsNe hOpsAl hAddrs hRootsSub hQi hTl hSnd0 hCmp0 hOwn2 hUses hmE
      hNonEmpty (fun us hlen hok => ⟨(hCohDecl us hlen hok).1, (hLvlB us hlen hok).1⟩) hTriad
      hEnterInv hExitInv hcv hRcvR hRcv hRun
      (fun e _ he => by simp only [↓reduceIte]; exact fun h0 => absurd h0 he)
      fun H1 ext1 td1 err1 m1 ty' u hle1 _ hRun1 hFresh hNd hLcTy htrTy hTyWf hTyUses hHasTy => ?_)
    simp only [Bool.true_eq_false, ↓reduceIte]
    have hle1R : LkHeapLeOn (HeapReach H2 (fun q => 0 < rest q)) H2 H1 :=
      hle1.anti fun _ => ps_reach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
    have hcv1 := liveCValIn_mono_on hle1R (heapClosed_reach _ _) hRcv hcv
    have hval1 := liveExprIn_mono_on hle1R (heapClosed_reach _ _) hRval hval
    have hRcv1 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle1R
      (fun _ hq => TwoZoneReach.root hq) cvp hRcv
    have hRval1 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle1R
      (fun _ hq => TwoZoneReach.root hq) valp hRval
    refine ps_expVoid_enter (ps_checkValHasType_sound deps api hL2Sub Ψ_tc Ψ1b ro Ψ_ad hnd hΨm hΨA
      hΨtcM hΨ1bLe hB hΨAd hopsNe hUses hmE hNonEmpty hLcTy htrTy
      (fun us hlen hok => ⟨(hCohDecl us hlen hok).1, hHasTy us hlen hok⟩)
      (fun us hlen hok => ⟨(hCohDecl us hlen hok).2, (hLvlB us hlen hok).2⟩) hTriad hEnterInv
      hExitInv hcv1 hRcv1 hval1 hRval1 hRun1
      (fun e _ he => by simp only [↓reduceIte]; exact fun h0 => absurd h0 he)
      fun H3 ext3 td3 err3 m2 val' hle2 hOwn2' hRun2 htrVal hValWf hValUses hHasVal => ?_)
    simp only [Bool.true_eq_false, ↓reduceIte]
    have hle02 := ps_le_trans hle1 hle2
    have hle02R : LkHeapLeOn (HeapReach H2 (fun q => 0 < rest q)) H2 H3 :=
      hle02.anti fun _ => ps_reach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
    have hhi2 : LkReducibilityHints.Realizes H3 LkPersistMap.empty dv.hints hp := by
      match hhv : dv.hints with
      | .regularHint _ => rw [hhv] at hhi; exact ps_liveCtor_mono_on hle02R hRhp hhi
      | .abbrevHint => rw [hhv] at hhi; exact hhi
      | .opaqueHint => rw [hhv] at hhi; exact hhi
    have hci0 : LiveCInfoIn H2 declPtr (.defnInfo dv) :=
      ⟨vp, hc0, cvp, valp, hp, ap, hc1, hcv, hval, hhi, hall⟩
    have hci2 : LiveCInfoIn H3 declPtr (.defnInfo dv) :=
      ⟨vp, ps_liveCtor_mono_on hle02R hDeclR hc0, cvp, valp, hp, ap,
       ps_liveCtor_mono_on hle02R hRvp hc1,
       liveCValIn_mono_on hle02R (heapClosed_reach _ _) hRcv hcv,
       liveExprIn_mono_on hle02R (heapClosed_reach _ _) hRval hval, hhi2,
       liveLpsIn_mono_on hle02R (heapClosed_reach _ _) hRap hall⟩
    have hDeclR2 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle02R
      (fun _ hq => TwoZoneReach.root hq) declPtr hDeclR
    refine ps_spec_to_lkCps (v2NonInd_storeConst0_walk_wf (ci := .defnInfo dv) hKmF hci0 hRootDecl
      (ps_run_to_opsDenEnvFramedWf hAddrs hRootsSub hle02 hQi hTl hSnd0 hCmp0 hOwn2' hRun2) hFresh
      (fun e _ he _ => fun h0 => absurd h0 he)
      (fun lkenv' m4 hDen' hAdd _ => by
        intro _
        exact v2NonInd_addConst_cic_step (ci := .defnInfo dv) hInv3.2.1 hInv3.2.2.1 hGate hRef
          hFresh hAdd hDen'
          (Or.inr (Or.inl ⟨dv, ty', val', rfl, rfl, hNd, htrTy, htrVal, hTyWf, hValWf, hTyUses,
            hValUses, hHasVal⟩)))
      (ps_storeConst0_true (fun _ h => by cases h) hci2 hDeclR2 hRun2))
  | thmDecl tv =>
    subst hD; dsimp only at hCohDecl hLvlB
    exact v2NonInd_addDecl_axDefnThm_sound_declContains ro Ψ_ad hxb hΨm hL1 hShortNm hGd hΨM
      hΨA hM0 hA0
      (ps_thmDecl_sound deps api hL2Sub Ψ_tc Ψ1b ro Ψ_ad hnd hΨm hΨA hΨtcM hΨ1bLe hB addrs hAddrs
        hΨAd hopsNe hOpsAl hGate hRef hDecl2 hRootDecl hRootsSub hDeclR hRun hInv3 hOwn2 hQi hTl
        hSnd0 hCmp0 hUses hmE hNonEmpty hLvlB hCohDecl hTriad hEnterInv hExitInv)
      hPre3

end

#assert_std3 sfV2Plain_hAdSound_nonInd_bridgeClosed

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgePlainSound
