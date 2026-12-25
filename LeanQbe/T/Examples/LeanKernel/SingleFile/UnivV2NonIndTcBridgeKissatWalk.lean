/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeKissat
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeHelpers
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatMvNonIndSound
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafePos
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 LIVE Kissat Mode-V (`hooks = blk + 400#64 ≠ 0#64`) Bridge-Closed Non-Inductive Walkers
(`SingleFile/UnivV2NonIndTcBridgeKissatWalk`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Constructive LIVE Mode-V (`hooks = blk + 400#64 ≠ 0#64`) walkers consuming
`sfV2KissatMv_nonIndTcBridge_discharged` directly (ZERO `v2NonIndTcBridge`, ZERO `hDet`, ZERO
`LkMpzAllocClosedOn`!):
1. `v2Kissat_mask_le_on_twoZone` & `v2Kissat_mask_{trans,reach,liveCtor,liveExpr,liveLps,liveCVal}`,
2. `v2Kissat_run_to_wf`, `v2Kissat_edSlots_reach`, `v2Kissat_run_to_storeConst0`,
   `v2Kissat_run_dec_step`, `v2Kissat_checkName_local_sound`,
3. `v2Kissat_checkConstantVal_sound` & `v2Kissat_checkValHasType_sound`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeKissatWalk

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.ProofsEnvMut Env.ProofsUpstreamBase
open Env.AddDecl Env.AddDeclProofs Env.DeclCicBridge Env.InductiveCicBridge
open Env.QuotProofs (SpecMono lkCps lkCps_mono lkExpVoidCps lkExpValCps)
open Env.Std3CleanCacheWp (lkEnvConstProofFastpathSpec)
open TypeChecker.Spec TypeChecker.EngineProofs
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open Accel.Hook.Spec
open Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpCanon FullWpL1Env FullWpL1Check FullWpL2Api
open NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase (lkDecodeModel lkDecodeDenNz_mono_on)
open UnivArenaDriverWpBase (sfScratchOwn sfScratchPad sfTcStateInitMem)
open UnivArenaDriverWpModeV (lkSfVerifyEnvPinnedRealSpec)
open UnivArenaTotalSafetyWpBase
open UnivArenaTotalSafetyWpLoop (SfModeVRootsIn modeVBlobDen_preserve_of_den)
open UnivDeclStepTotalSafeBase (sfSafeTcInv sfSafeEnvInv sfSafeTcInv_preserve)
open UnivAddDeclOwned UnivAddDeclCoreWpBase UnivAddDeclCoreWp UnivAddDeclCoreWpEnv
open UnivAddDeclIndWpBase (SfScratchOwned lkSfCtxMem_to_region lkAddDeclTcOpsMem_to_region)
open UnivAddDeclIndWp (SfDeclStepExtFrame)
open UnivArenaSnapWpBase UnivArenaSnapWpCleanCore UnivArenaSnapWpZone UnivArenaSnapWpZoneOps
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_to_liveHeapInv)
open UnivTcCicEnvWpCtors
  (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec lkExprMkConstExtSpec)
open UnivTcCicUnifiedWpBase (lkEnvLiveMemVerCov lkEnvLiveMemVerCov_to_ver)
open UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LiveFootprint)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcBudgetStepSoundLift (sfTcCompiledExtEnv)
open UnivMpzBoundLeReach (lkMaskNonTwoZoneObj lkMaskNonTwoZoneObj_hdr lkHeapMaskTwoZone
  liveExprIn_mask_iff liveLpsIn_mask_iff liveNameIn_mask_iff heapReach_mask_iff)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivTcFullCicBase UnivTcFullCicCic UnivTcFullCicCic2 UnivTcFullCicCic3 UnivTcFullCicCastEnv
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugRo3 UnivV2AccelTcPlugStd3
open UnivV2AccelTcSafeBase (lkSfV2AccelCtxMem)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken v2BagOfOptPtr v2BagOfTcTmp)
open UnivV2SimpleIndSafeSpecs (v2TcCacheBufs v2EnvExtSplit v2TcClearCachesSpec)
open UnivV2LoopInvAlignState (v2AlignEnvInv)
open UnivV2LoopInvAlignKissatAd4 (v2AdMvKissatRunMem)
open UnivV2IndObsBase (v2ObsCodeSpecAll)
open UnivV2CapstoneSoundStepCore (sfV2Capstone_keepMetaOnFrame_ctxSt)
open UnivV2SoundStepLeafCloseAddDeclBase (ad_checkName_to_local)
open UnivV2QuotAndNonIndSoundPlainAddDecl
  (sfV2Plain_lkCheckNameSpec_of_align sfV2Plain_sfEnvAddConst0Spec_of_align
   sfV2Plain_sfExprCheckStructuralGenSpec_of_align sfV2Plain_sfEnvUpdateCleanSingleGenSpec_of_align
   sfV2Plain_sfDecRealSpec_of_align)
open UnivV2NonIndTcBridgeBase
open UnivV2NonIndTcBridgeKissat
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
    throwError "SingleFile.UnivV2NonIndTcBridgeKissatWalk leaked arch imports: {arch.toList}"

private theorem kw_spec_to_lkCps {as bs : List Ty} {S : Spec as bs} {xs : Tup Val as}
    {k : Post bs} {m : Mem 64} (h : S xs m k (fun _ _ _ _ => False)) : lkCps S xs k m := h

private theorem kw_expVoid_enter {as : List Ty} {S : Spec as [.bool, i32]} {xs : Tup Val as}
    {onErr : BitVec 32 → Mem 64 → Prop} {k : Mem 64 → Prop} {m : Mem 64}
    (h : S xs m (fun (ok, err, ()) m' => if ok = false then onErr err m' else k m')
      (fun _ _ _ _ => False)) : lkExpVoidCps S xs onErr k m := h

private theorem kw_expVal_enter {as : List Ty} {S : Spec as [.bool, i64, i32]} {xs : Tup Val as}
    {onErr : BitVec 32 → Mem 64 → Prop} {k : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (h : S xs m (fun (ok, v, err, ()) m' => if ok = false then onErr err m' else k v m')
      (fun _ _ _ _ => False)) : lkExpValCps S xs onErr k m := h

private theorem kw_expBool_enter {as : List Ty} {S : Spec as [.bool, .bool, i32]}
    {xs : Tup Val as} {onErr : BitVec 32 → Mem 64 → Prop} {k : Bool → Mem 64 → Prop}
    {m : Mem 64}
    (h : S xs m (fun (ok, b, err, ()) m' => if ok = false then onErr err m' else k b m')
      (fun _ _ _ _ => False)) : lkExpBoolCps S xs onErr k m := h

private theorem kw_expectOk_enter {rt : BitVec 64} {rc : BitVec 32}
    {onErr : BitVec 32 → Mem 64 → Prop} {k : Mem 64 → Prop} {m : Mem 64}
    (hErr : rc ≠ 0#32 → onErr rc m) (hOk : rc = 0#32 → k m) :
    lkExpVoidCps lkExpectOkRcSpec (rt, rc, ()) onErr k m := by
  refine kw_expVoid_enter ?_; dsimp only [lkExpectOkRcSpec]
  by_cases h : rc ≠ 0#32
  · rw [ite_eq_left h]; simp only [↓reduceIte]; exact hErr h
  · rw [ite_eq_right h]; simp only [Bool.true_eq_false, ↓reduceIte]
    exact hOk (Classical.not_not.mp h)

private theorem kw_reach_mono_roots {H : LkHeapMap} {S1 S2 : BitVec 64 → Prop}
    (h : ∀ q, S1 q → S2 q) {p : BitVec 64} (hp : HeapReach H S1 p) : HeapReach H S2 p :=
  heapReach_mono_root h p hp

private theorem kw_sep_mem_of_left {P Q : Mem 64 → Prop} {m : Mem 64} {q : BitVec 64}
    (hm : (P ⋆ Q) m) (hP : ∀ m1, P m1 → q ∈ m1) : q ∈ m := by
  obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp hm
  rw [← hu, union_eq, mem_union_iff]; exact Or.inl (hP m1 h1)

private theorem kw_persistEmp : LkPersistMem LkPersistMap.empty = emp := by
  funext mx; apply propext
  exact ⟨fun ⟨a, _, hdA, hE⟩ => by
      have ha : a = [] := by
        cases a with
        | nil => rfl
        | cons p _ => obtain ⟨_, h⟩ := (hdA p).mpr List.mem_cons_self; cases h
      subst ha; exact hE.2,
    fun h => ⟨[], List.nodup_nil, fun _ => ⟨(fun ⟨_, h⟩ => nomatch h), (fun h => nomatch h)⟩,
      ⟨(fun _ _ h => nomatch h), h⟩⟩⟩

private theorem kw_tcCacheBufs_framed {H : LkHeapMap} {ext : AllocMap}
    {stRaw rt pool envRaw : BitVec 64} {td : LkDecodeTcStateData}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td) :
    LkExtFramed (v2TcCacheBufs td) (td.mem (H, ext) stRaw rt pool envRaw) := by
  intro q c hq mT hmT
  obtain ⟨hCsWf, hBufEq, _, hmCs⟩ := UnivSafeSnapTcTotalBase.sfSafeTcInv_to_sfTcCaches hTc hmT
  have hq' : (UnivSafeSnapTcTotalBase.lkDecodeTcToSfCaches td).bufLive q = some c := by
    rw [hBufEq]; exact hq
  exact kw_sep_mem_of_left (by fperm hmCs :
    ((UnivSafeSnapTcTotalBase.lkDecodeTcToSfCaches td).mem stRaw ⋆ _) mT)
    fun _ hC => UnivTcTotalTermBase.sfMemSafeCachesWf_extFramed (st := stRaw) hCsWf q c hq' _ hC

private theorem kw_run_extFramed {ro : RoState} {rt blk envRaw envVer stRaw ctxRaw opsRaw
    pChk pES pIP pDE pAI pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
    {lkenv : LkEnv} {pes : List PinEntryTuple} {R_env : Bag} {rawBase rawOuter : AllocMap}
    {F_outer : Mem 64 → Prop} {H : LkHeapMap} {ext : AllocMap} {mvEnv : BitVec 64}
    {td mvTc : LkDecodeTcStateData} {le errSlot : BitVec 32}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td) (hMvTc : sfSafeTcInv (H, ext) blk mvEnv mvTc)
    (hFrO : LkExtFramed rawOuter F_outer)
    (hExtEq : ext = allocMapUnion rawBase (allocMapUnion (allocMapUnion (v2TcCacheBufs mvTc)
      rawOuter) (v2TcCacheBufs td)))
    (hRawOrig : ∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
      lkEnvLiveMemVerCov Hx R_env envRaw envVer lkenv mE → q ∈ mE)
    (hits misses rej : BitVec 64) (t0 t1 : BitVec 32)
    (t2 t3 t4 t5 t6 u8 u9 u10 u11 u12 : BitVec 64)
    (nb0 nb1 nb2 nb3 nb4 nb5 nb6 nbMrd nbFl nbRsv : BitVec 64) :
    LkExtFramed ext
      (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆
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
       SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl ⋆ array64 (blk + 624#64) [csH] ⋆
       univPinArrayMem pins pes ⋆ lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_outer) := by
  intro q c hqc mAll hmAll; rw [hExtEq] at hqc
  have hU : ∀ {A B : AllocMap}, allocMapUnion A B q = some c → A q = some c ∨ B q = some c := by
    intro A B h; unfold allocMapUnion at h; cases hA : A q with
    | some ca => simp only [hA, Option.some.injEq] at h; exact Or.inl (by rw [h])
    | none => rw [hA] at h; exact Or.inr h
  rcases hU hqc with hBase | hRest1
  · rcases hRawOrig q c hBase with rfl | hInE
    · exact kw_sep_mem_of_left (by fperm hmAll : (td.mem (H, ext) q rt 0#64 envRaw ⋆ _) mAll)
        fun _ hT => td.mem_base hT
    · exact kw_sep_mem_of_left (by fperm hmAll :
        (lkEnvLiveMemVerCov H R_env envRaw envVer lkenv ⋆ _) mAll) fun _ hE => hInE H _ hE
  · rcases hU hRest1 with hMvOuter | hTdBuf
    · rcases hU hMvOuter with hMvBuf | hOut
      · exact kw_sep_mem_of_left (by fperm hmAll :
          (mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆ _) mAll)
          fun _ hM => kw_tcCacheBufs_framed hMvTc q c hMvBuf _ hM
      · exact kw_sep_mem_of_left (by fperm hmAll : (F_outer ⋆ _) mAll)
          fun _ hO => hFrO q c hOut _ hO
    · exact kw_sep_mem_of_left (by fperm hmAll : (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ _) mAll)
        fun _ hT => kw_tcCacheBufs_framed hTc q c hTdBuf _ hT

private theorem kw_entries_to_slots :
    ∀ (base : BitVec 64) (s : List LkEnvSlot),
      lkEnvEntriesMem base (s.map fun x => ⟨x.name, x.hash, x.cinfo, x.state⟩) = lkEnvSlots base s
  | _, [] => rfl
  | base, a :: as => by
    simp only [List.map_cons, lkEnvEntriesMem, lkEnvSlots, LkEnvEntryVal.atPtr, LkEnvSlot.atPtr]
    rw [kw_entries_to_slots (base + 32#64) as]

private theorem kw_slots_eq_entries {base : BitVec 64} {s1 : List LkEnvSlot}
    {s2 : List LkEnvEntryVal} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hl : s1.length = s2.length) (h1 : (lkEnvSlots base s1 ⋆ R1) m)
    (h2 : (lkEnvEntriesMem base s2 ⋆ R2) m) :
    s2 = s1.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩ := by
  have eq64 : ∀ {a v1 v2} {P1 P2 : Mem 64 → Prop},
      (cell64 a v1 ⋆ P1) m → (cell64 a v2 ⋆ P2) m → v1 = v2 := fun ha hb =>
    Option.some.inj ((loadVal_cell64 ha).symm.trans (loadVal_cell64 hb))
  induction s1 generalizing base s2 R1 R2 with
  | nil => cases s2 <;> simp at hl ⊢
  | cons a as ih =>
    cases s2 with
    | nil => simp at hl
    | cons b bs =>
      simp only [lkEnvSlots, lkEnvEntriesMem] at h1 h2
      rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
      unfold LkEnvSlot.atPtr at h1; unfold LkEnvEntryVal.atPtr at h2; dsimp only at h1 h2
      have e0 := eq64 (a := base) (v1 := b0) (v2 := a0)
        (by fperm h2 : (cell64 base b0 ⋆ (cell64 (base + 8#64) b1 ⋆
          cell64 (base + 16#64) b2 ⋆ cell64 (base + 24#64) b3 ⋆
          lkEnvEntriesMem (base + 32#64) bs ⋆ R2)) m)
        (by fperm h1 : (cell64 base a0 ⋆ (cell64 (base + 8#64) a1 ⋆
          cell64 (base + 16#64) a2 ⋆ cell64 (base + 24#64) a3 ⋆
          lkEnvSlots (base + 32#64) as ⋆ R1)) m)
      have e1 := eq64 (a := base + 8#64) (v1 := b1) (v2 := a1)
        (by fperm h2 : (cell64 (base + 8#64) b1 ⋆ (cell64 base b0 ⋆
          cell64 (base + 16#64) b2 ⋆ cell64 (base + 24#64) b3 ⋆
          lkEnvEntriesMem (base + 32#64) bs ⋆ R2)) m)
        (by fperm h1 : (cell64 (base + 8#64) a1 ⋆ (cell64 base a0 ⋆
          cell64 (base + 16#64) a2 ⋆ cell64 (base + 24#64) a3 ⋆
          lkEnvSlots (base + 32#64) as ⋆ R1)) m)
      have e2 := eq64 (a := base + 16#64) (v1 := b2) (v2 := a2)
        (by fperm h2 : (cell64 (base + 16#64) b2 ⋆ (cell64 base b0 ⋆
          cell64 (base + 8#64) b1 ⋆ cell64 (base + 24#64) b3 ⋆
          lkEnvEntriesMem (base + 32#64) bs ⋆ R2)) m)
        (by fperm h1 : (cell64 (base + 16#64) a2 ⋆ (cell64 base a0 ⋆
          cell64 (base + 8#64) a1 ⋆ cell64 (base + 24#64) a3 ⋆
          lkEnvSlots (base + 32#64) as ⋆ R1)) m)
      have e3 := eq64 (a := base + 24#64) (v1 := b3) (v2 := a3)
        (by fperm h2 : (cell64 (base + 24#64) b3 ⋆ (cell64 base b0 ⋆
          cell64 (base + 8#64) b1 ⋆ cell64 (base + 16#64) b2 ⋆
          lkEnvEntriesMem (base + 32#64) bs ⋆ R2)) m)
        (by fperm h1 : (cell64 (base + 24#64) a3 ⋆ (cell64 base a0 ⋆
          cell64 (base + 8#64) a1 ⋆ cell64 (base + 16#64) a2 ⋆
          lkEnvSlots (base + 32#64) as ⋆ R1)) m)
      subst e0 e1 e2 e3
      exact congrArg _ (ih (Nat.succ.inj hl)
        (by fperm h1 : (lkEnvSlots (base + 32#64) as ⋆ (cell64 base b0 ⋆
          cell64 (base + 8#64) b1 ⋆ cell64 (base + 16#64) b2 ⋆
          cell64 (base + 24#64) b3 ⋆ R1)) m)
        (by fperm h2 : (lkEnvEntriesMem (base + 32#64) bs ⋆ (cell64 base b0 ⋆
          cell64 (base + 8#64) b1 ⋆ cell64 (base + 16#64) b2 ⋆
          cell64 (base + 24#64) b3 ⋆ R2)) m))

private theorem kw_run_split_for_keepF {ro : RoState}
    {rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH : BitVec 64}
    {lkenv : LkEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env R_ad rest : Bag} {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {td mvTc : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hRun : v2AdMvKissatRunMem ro rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
      H ext ex mvEnv td mvTc le errSlot m) :
    ∃ F_rest : Mem 64 → Prop,
      ctxRaw ≠ 0#64 ∧ stRaw ≠ 0#64 ∧ envPtr ≠ 0#64 ∧ opsRaw + 48#64 ≠ 0#64 ∧
      sfSafeTcInv (H, ext) stRaw envPtr td ∧
      v2HeapInv H (bagAdd td.bag (bagAdd ex (bagAdd mvTc.bag (bagAdd rest (rcFull R_env R_ad))))) ∧
      LkExtFramed ext (td.mem (H, ext) stRaw rt 0#64 envPtr ⋆
        lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
        cell (t := i32) (opsRaw + 48#64) errSlot ⋆ F_rest) ∧
      (∀ mF, F_rest mF → ∃ Rv, (cell64 (envPtr + 40#64) envVer ⋆ Rv) mF) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ td.mem (H, ext) stRaw rt 0#64 envPtr ⋆
       lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
       cell (t := i32) (opsRaw + 48#64) errSlot ⋆ F_rest) m := by
  rcases hRun with ⟨hCtxNe, hStNe, _, henvNe, hOps48, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hTc, hMvTc, _, _, _, hFrO, _, _, _, _, _, hInv, hExtEq, _, _, _, hRawOrig,
    hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hm⟩
  refine ⟨mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆ lkEnvLiveMemVerCov H R_env envPtr envVer lkenv ⋆
    lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
    lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
    lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
    lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
      0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
    lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
    lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
      0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
    lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
    SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl ⋆ array64 (blk + 624#64) [csH] ⋆
    univPinArrayMem pins pes ⋆ cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆
    cell64 (opsRaw + 16#64) pIP ⋆ cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
    cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_outer,
    hCtxNe, hStNe, henvNe, hOps48, hTc,
    v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv,
    fun q c hqc mx hmx =>
      kw_run_extFramed (ro := ro) (rt := rt) (pChk := pChk) (pES := pES) (pIP := pIP) (pDE := pDE)
        (pAI := pAI) (pCb := pCb) (pExec := pExec) (nbTbl := nbTbl) (pins := pins) (np := np)
        (rsl := rsl) (ev := ev) (csH := csH) (pes := pes) (le := le) (errSlot := errSlot)
        (blk := blk) (ctxRaw := ctxRaw) (opsRaw := opsRaw)
        hTc hMvTc hFrO hExtEq hRawOrig hits misses rej t0 t1 t2 t3 t4 t5 t6 u8 u9 u10 u11 u12
        nb0 nb1 nb2 nb3 nb4 nb5 nb6 nbMrd nbFl nbRsv q c hqc mx
        (by unfold lkAddDeclTcOpsMem; fperm hmx),
    (fun mF hmF => by
      have hmF' : (lkEnvLiveMemVerCov H R_env envPtr envVer lkenv ⋆
          (mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆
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
           array64 (blk + 624#64) [csH] ⋆ univPinArrayMem pins pes ⋆
           cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
           cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
           cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_outer))
          mF := by fperm hmF
      obtain ⟨mE, mR, hu1, hd1, hE, _⟩ := sep_iff.mp hmF'
      obtain ⟨Rv, hRv⟩ := (lkEnvLiveMemVerCov_to_ver hE).2.1
      have hAll : ((cell64 (envPtr + 40#64) envVer ⋆ Rv) ⋆ Eq mR) mF :=
        sep_iff.mpr ⟨mE, mR, hu1, hd1, hRv, rfl⟩
      exact ⟨Rv ⋆ Eq mR, by fperm hAll⟩),
    by unfold lkAddDeclTcOpsMem at hm; fperm hm⟩

private theorem kw_run_liveHeapInv {ro : RoState} {rt blk envRaw envVer stRaw ctxRaw opsRaw
    pChk pES pIP pDE pAI pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
    {lkenv : LkEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env R_ad rest : Bag} {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {td mvTc : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hRun : v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
      H ext ex mvEnv td mvTc le errSlot m) : LkLiveHeapInv rt H m := by
  rcases hRun with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, hI, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, hm⟩
  exact lkTwoZoneExt_to_liveHeapInv (by fperm hm) hI.1.2.2.2.2.2.1

private theorem kw_run_errCell {ro : RoState} {rt blk envRaw envVer stRaw ctxRaw opsRaw
    pChk pES pIP pDE pAI pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
    {lkenv : LkEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env R_ad rest : Bag} {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {td mvTc : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hRun : v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
      H ext ex mvEnv td mvTc le errSlot m) :
    ∃ R, (cell (t := i32) (opsRaw + 48#64) errSlot ⋆ R) m := by
  rcases hRun with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, hm⟩
  unfold lkAddDeclTcOpsMem at hm; exact ⟨_, by fperm hm⟩

private theorem kw_extEs_of_pin_own {rt envPtr : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {R_env : Bag} {envVer : BitVec 64} {lkenv : LkEnv} {ed : LkDecodeEnvData}
    {F_rest : Mem 64 → Prop} {m : Mem 64}
    (hPosC : 0 < ed.cap.toNat) (hlt : ed.cap.toNat * 32 < 2 ^ 64)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      (lkEnvLiveMemVerCov H R_env envPtr envVer lkenv ⋆ F_rest)) m)
    (hOwnEs : sfScratchOwn rt (BitVec.ofNat 64 (ed.cap.toNat * 32)) ed.es m)
    (hPin : ∃ qi' upGen' Rem, (qi' &&& 1#32) = (ed.qi &&& 1#32) ∧
      (lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs qi' ed.tl ed.ver 0#64 upGen' ⋆
       (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆ Rem) m) :
    ext ed.es = some (allocCap (ed.cap.toNat * 32)) := by
  obtain ⟨mZ, mF, hu, hd, hZ, hF⟩ := sep_iff.mp hm
  have hInF : ed.es ∈ mF := by
    obtain ⟨mE, mR, huE, hdE, hE, _⟩ := sep_iff.mp hF
    obtain ⟨⟨_, es', cap', len', tomb', ver', upGen'', qi'', tl', slots',
      _, _, hsl', _, _, _, hmEL⟩, _, _⟩ := hE
    obtain ⟨qi', upGen', Rem, _, hPinM⟩ := hPin
    have hZAtR : (lkEnvFullMem envPtr es' cap' len' tomb' qi'' tl' ver' 0#64 upGen'' ⋆
        (if cap' = 0#64 then emp else lkEnvEntriesMem es' slots') ⋆ Eq mR ⋆ Eq mZ) m := by
      have t1 : ((lkEnvFullMem envPtr es' cap' len' tomb' qi'' tl' ver' 0#64 upGen'' ⋆
          (if cap' = 0#64 then emp else lkEnvEntriesMem es' slots')) ⋆ Eq mR) mF := by
        have := sep_iff.mpr ⟨mE, mR, huE, hdE, hmEL, rfl⟩; unfold lkEnvFullMem; fperm this
      have t2 := sep_iff.mpr ⟨mZ, mF, hu, hd, rfl, t1⟩; fperm t2
    have eq64 : ∀ {a v1 v2} {P1 P2 : Mem 64 → Prop},
        (cell64 a v1 ⋆ P1) m → (cell64 a v2 ⋆ P2) m → v1 = v2 := fun ha hb =>
      Option.some.inj ((loadVal_cell64 ha).symm.trans (loadVal_cell64 hb))
    unfold lkEnvFullMem lkEnvStructMem at hZAtR hPinM
    have hesEq : es' = ed.es := eq64 (by fperm hZAtR) (by fperm hPinM)
    have hcapEq : cap' = ed.cap := eq64 (by fperm hZAtR) (by fperm hPinM)
    subst hesEq hcapEq
    have hcne : ed.cap ≠ 0#64 := fun hc0 => by rw [hc0] at hPosC; cases hPosC
    rw [ite_eq_right hcne] at hmEL
    cases hsl : slots' with
    | nil => rw [hsl] at hsl'; simp at hsl'; omega
    | cons s0 tlS =>
      rw [hsl] at hmEL; simp only [lkEnvEntriesMem] at hmEL
      have hInE : ed.es ∈ mE := kw_sep_mem_of_left (by
        unfold LkEnvEntryVal.atPtr at hmEL
        exact (by fperm hmEL : (cell64 ed.es s0.name ⋆
          (cell64 (ed.es + 8#64) s0.hash ⋆ cell64 (ed.es + 16#64) s0.cinfo ⋆
           cell64 (ed.es + 24#64) s0.state ⋆ lkEnvEntriesMem (ed.es + 32#64) tlS ⋆
           lkEnvStructMem envPtr ed.es ed.cap len' tomb' qi'' tl' ⋆
           cell64 (envPtr + 40#64) ver' ⋆ cell64 (envPtr + 48#64) 0#64 ⋆
           cell64 (envPtr + 56#64) upGen'')) mE))
        fun _ hc => cell64_mem_base hc
      rw [← huE, union_eq, mem_union_iff]; exact Or.inl hInE
  have h1 := (v2NonInd_twoZoneExt_scratchOwn_to_ext (ext := ext) (F := Eq mF)
    (sep_iff.mpr ⟨mZ, mF, hu, hd, hZ, rfl⟩) hOwnEs fun _ hEq => hEq ▸ hInF).1
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1

private theorem kw_run_exts_of_pin {ro : RoState} {rt blk envPtr stRaw ctxRaw opsRaw
    pChk pES pIP pDE pAI pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
    {lkenv : LkEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env R_ad rest : Bag} {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {H0 H : LkHeapMap} {ext0 ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {ed : LkDecodeEnvData} {td mvTc : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hEnvEd : v2AlignEnvInv (H0, ext0) envPtr ed)
    (hRun : v2AdMvKissatRunMem ro rt blk envPtr ed.ver stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
      H ext ex mvEnv td mvTc le errSlot m)
    (hOwn : SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m)
    (hEsOwn : ed.es ≠ 0#64 → sfScratchOwn rt (BitVec.ofNat 64 (ed.cap.toNat * 32)) ed.es m)
    (hPin : ∃ qi' upGen' Rem, (qi' &&& 1#32) = (ed.qi &&& 1#32) ∧
      (lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs qi' ed.tl ed.ver 0#64 upGen' ⋆
       (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆ Rem) m) :
    ext ctxRaw = some (allocCap 40) ∧ ext stRaw = some (allocCap 216) ∧
    (ed.es ≠ 0#64 → ext ed.es = some (allocCap (ed.cap.toNat * 32))) := by
  rcases hRun with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6,
    u8, u9, u10, u11, u12, nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hm⟩
  let F_rest : Mem 64 → Prop :=
    td.mem (H, ext) stRaw rt 0#64 envPtr ⋆ mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆
    lkEnvLiveMemVerCov H R_env envPtr ed.ver lkenv ⋆
    lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
    lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
    lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
    lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
      0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
    lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
    lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
      0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
    lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
    SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl ⋆ array64 (blk + 624#64) [csH] ⋆
    univPinArrayMem pins pes ⋆ lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
    lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_outer
  have hmF : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F_rest) m := by
    dsimp only [F_rest]; fperm hm
  obtain ⟨mZ, mF, hu, hd, hZ, hFm⟩ := sep_iff.mp hmF
  refine ⟨?_, ?_, fun hes => ?_⟩
  · have hIn : ctxRaw ∈ mF := kw_sep_mem_of_left (by
      dsimp only [F_rest] at hFm
      exact (by fperm hFm : (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
        (td.mem (H, ext) stRaw rt 0#64 envPtr ⋆ mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆
         lkEnvLiveMemVerCov H R_env envPtr ed.ver lkenv ⋆
         lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
         lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
         lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
         lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
           0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
         lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
         lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
           0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
         lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
         SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl ⋆ array64 (blk + 624#64) [csH] ⋆
         univPinArrayMem pins pes ⋆
         lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_outer)) mF))
      fun _ hc => region_mem_base (by decide) (lkSfCtxMem_to_region hc)
    exact (v2NonInd_twoZoneExt_scratchOwn_to_ext (ext := ext) (F := Eq mF)
      (sep_iff.mpr ⟨mZ, mF, hu, hd, hZ, rfl⟩) (hOwn (40#64, ctxRaw) List.mem_cons_self)
      fun _ hEq => hEq ▸ hIn).1
  · have hIn : stRaw ∈ mF := kw_sep_mem_of_left (by
      dsimp only [F_rest] at hFm
      exact (by fperm hFm : (td.mem (H, ext) stRaw rt 0#64 envPtr ⋆
        (mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆ lkEnvLiveMemVerCov H R_env envPtr ed.ver lkenv ⋆
         lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
         lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
         lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
         lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
           0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
         lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
         lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
           0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
         lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
         SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl ⋆ array64 (blk + 624#64) [csH] ⋆
         univPinArrayMem pins pes ⋆ lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
         lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_outer)) mF))
      fun _ hT => td.mem_base hT
    exact (v2NonInd_twoZoneExt_scratchOwn_to_ext (ext := ext) (F := Eq mF)
      (sep_iff.mpr ⟨mZ, mF, hu, hd, hZ, rfl⟩)
      (hOwn (216#64, stRaw) (List.mem_cons_of_mem _ List.mem_cons_self))
      fun _ hEq => hEq ▸ hIn).1
  · exact kw_extEs_of_pin_own (hEnvEd.1.2.2 hes).1 (by have := (hEnvEd.1.2.2 hes).2.2.1; omega)
      (by fperm hm) (hEsOwn hes) hPin

private theorem kw_run_own_of_exts {ro : RoState} {rt blk envPtr envVer stRaw ctxRaw opsRaw
    pChk pES pIP pDE pAI pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
    {lkenv : LkEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env R_ad rest : Bag} {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {td mvTc : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hRun : v2AdMvKissatRunMem ro rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
      H ext ex mvEnv td mvTc le errSlot m)
    (hCtx : ext ctxRaw = some (allocCap 40)) (hSt : ext stRaw = some (allocCap 216)) :
    SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m := by
  rcases hRun with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, hm⟩
  intro bp hbp
  rcases List.mem_cons.mp hbp with rfl | hbp1
  · exact v2NonInd_twoZoneExt_ext_to_scratchOwn (by fperm hm) hCtx
  · rcases List.mem_singleton.mp hbp1 with rfl
    exact v2NonInd_twoZoneExt_ext_to_scratchOwn (by fperm hm) hSt

private theorem kw_run_dec_err (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {ro : RoState} {rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH p : BitVec 64}
    {lkenv : LkEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env R_ad rest : Bag} {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {td mvTc : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i32]}
    (hRun : v2AdMvKissatRunMem ro rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env (rcAdd1 R_ad p) rest rawBase rawOuter
      F_outer H ext ex mvEnv td mvTc le errSlot m)
    (hQ : ∀ rc m', Q (rc, ()) m') :
    lkCps sfDecRealSpec (rt, p, ()) Q m := by
  rcases hRun with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hTc, hMv,
    _, _, _, hFrO, _, _, _, _, _, hI, hExt, _, _, _, hRaw,
    hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hm⟩
  let Rtot := bagAdd ex (bagAdd (bagAdd td.bag mvTc.bag) (bagAdd rest (rcFull R_env R_ad)))
  let F_all : Mem 64 → Prop :=
    td.mem (H, ext) stRaw rt 0#64 envPtr ⋆ mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆
    lkEnvLiveMemVerCov H R_env envPtr envVer lkenv ⋆
    lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
    lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
    lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
    lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
      0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
    lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
    lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
      0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
    lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
    SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl ⋆ array64 (blk + 624#64) [csH] ⋆
    univPinArrayMem pins pes ⋆ lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
    lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_outer
  have hInv1 : v2HeapInv H (rcAdd1 Rtot p) := v2HeapInv_weaken (fun q => by
    dsimp only [Rtot, rcAdd1, bagAdd, rcFull]
    by_cases hqp : q = p
    · subst hqp; simp only [↓reduceIte]; omega
    · simp only [hqp, ↓reduceIte]; omega) hI
  exact kw_spec_to_lkCps (S := sfDecRealSpec) (sfV2Plain_sfDecRealSpec_of_align (Q := Q)
    (F := F_all) hnd hInv1
    (kw_run_extFramed (ro := ro) (rt := rt) (pChk := pChk) (pES := pES) (pIP := pIP) (pDE := pDE)
      (pAI := pAI) (pCb := pCb) (pExec := pExec) (nbTbl := nbTbl) (pins := pins) (np := np)
      (rsl := rsl) (ev := ev) (csH := csH) (pes := pes) (le := le) (errSlot := errSlot)
      (blk := blk) (ctxRaw := ctxRaw) (opsRaw := opsRaw)
      hTc hMv hFrO hExt hRaw hits misses rej t0 t1 t2 t3 t4 t5 t6 u8 u9 u10 u11 u12
      nb0 nb1 nb2 nb3 nb4 nb5 nb6 nbMrd nbFl nbRsv)
    (by dsimp only [F_all]; fperm hm) fun rc _ m' _ _ _ => hQ rc m')

private theorem kw_exit_to_pin {rt envPtr stRaw ctxRaw opsRaw : BitVec 64}
    {H0 H_end : LkHeapMap} {ext0 ext : AllocMap} {ed : LkDecodeEnvData}
    {errOut : BitVec 32} {F_rest0 : Mem 64 → Prop} {m4 : Mem 64}
    (hEnvEd : v2AlignEnvInv (H0, ext0) envPtr ed)
    (hd : ext ctxRaw = some (allocCap 40)) (he : ext stRaw = some (allocCap 216))
    (hf : ed.es ≠ 0#64 → ext ed.es = some (allocCap (ed.cap.toNat * 32)))
    (hj : ∀ mF, F_rest0 mF → ∃ qi' upGen' Rem, (qi' &&& 1#32) = (ed.qi &&& 1#32) ∧
      (lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs qi' ed.tl ed.ver 0#64 upGen' ⋆
       (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆ Rem) mF)
    (hm4 : (LkTwoZoneExtInv rt H_end LkPersistMap.empty ext ⋆ cell64 stRaw rt ⋆
      cell (t := i32) (opsRaw + 48#64) errOut ⋆ F_rest0) m4) :
    SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
    (ed.es ≠ 0#64 → sfScratchOwn rt (BitVec.ofNat 64 (ed.cap.toNat * 32)) ed.es m4) ∧
    ∃ qi' upGen' Rem, (qi' &&& 1#32) = (ed.qi &&& 1#32) ∧
      (lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs qi' ed.tl ed.ver 0#64 upGen' ⋆
       (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆ Rem) m4 :=
  ⟨fun bp hbp => by
     let F0 := cell64 stRaw rt ⋆ cell (t := i32) (opsRaw + 48#64) errOut ⋆ F_rest0
     rcases List.mem_cons.mp hbp with rfl | hbp1
     · exact v2NonInd_twoZoneExt_ext_to_scratchOwn (F := F0) (by dsimp only [F0]; fperm hm4) hd
     · rcases List.mem_singleton.mp hbp1 with rfl
       exact v2NonInd_twoZoneExt_ext_to_scratchOwn (F := F0) (by dsimp only [F0]; fperm hm4) he,
   fun hes => v2NonInd_twoZoneExt_ext_to_scratchOwn
     (F := cell64 stRaw rt ⋆ cell (t := i32) (opsRaw + 48#64) errOut ⋆ F_rest0) (by fperm hm4) (by
     have hlt : ed.cap.toNat * 32 < 2 ^ 64 := by have := (hEnvEd.1.2.2 hes).2.2.1; omega
     rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hf hes),
   by obtain ⟨mF, mR, huF, hdF, hF0, _⟩ := sep_iff.mp (by fperm hm4 :
        (F_rest0 ⋆ (LkTwoZoneExtInv rt H_end LkPersistMap.empty ext ⋆
          cell64 stRaw rt ⋆ cell (t := i32) (opsRaw + 48#64) errOut)) m4)
      obtain ⟨qi', upGen', Rem, hqE, hP⟩ := hj mF hF0
      have hAll := sep_iff.mpr ⟨mF, mR, huF, hdF, hP, rfl⟩
      exact ⟨qi', upGen', Rem ⋆ Eq mR, hqE, by fperm hAll⟩⟩

public section

/-! ## 1. Mask-to-Unmasked Lift & `v2AdMvKissatRunMem` → `sfOpsDenEnvFramedWf` + `storeConst0` -/

/-- Lifts `LkHeapLeOn` on `lkHeapMaskTwoZone` to unmasked `LkHeapLeOn (HeapReach H1 Roots) H1 H2`
whenever all `Roots`-reachable objects in `H1` are two-zone (`lkMaskNonTwoZoneObj o = o`). -/
theorem v2Kissat_mask_le_on_twoZone {H1 H2 : LkHeapMap} {R_env : Bag} {Roots : BitVec 64 → Prop}
    (hMask : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H1) (rcSupp R_env))
      (lkHeapMaskTwoZone H1) (lkHeapMaskTwoZone H2))
    (hRootsSub : ∀ q, Roots q → 0 < R_env q)
    (hWf1 : ∀ p o, H1 p = some o → o.pay.Wf o.hdr o.cap)
    (hWf2 : ∀ p o, H2 p = some o → o.pay.Wf o.hdr o.cap)
    (hTz : ∀ p o, HeapReach H1 Roots p → H1 p = some o → lkMaskNonTwoZoneObj o = o) :
    LkHeapLeOn (HeapReach H1 Roots) H1 H2 := by
  intro p o hp ho
  have hEqO := hTz p o hp ho
  have hpM : HeapReach (lkHeapMaskTwoZone H1) (rcSupp R_env) p :=
    heapReach_mask_iff.mpr (kw_reach_mono_roots (fun q hq => hRootsSub q hq) hp)
  have h1M : (lkHeapMaskTwoZone H1) p = some o := by simp [lkHeapMaskTwoZone, ho, hEqO]
  obtain ⟨o2M, ho2M, hpay, htg, hoth, hcs⟩ := hMask p o hpM h1M
  cases h2 : H2 p with
  | none => simp [lkHeapMaskTwoZone, h2] at ho2M
  | some o2 =>
    simp only [lkHeapMaskTwoZone, h2, Option.map_some, Option.some.injEq] at ho2M
    subst ho2M
    have hhdr := lkMaskNonTwoZoneObj_hdr o2
    have htg2 : o2.hdr.tag = o.hdr.tag := by rwa [hhdr] at htg
    have hoth2 : o2.hdr.other = o.hdr.other := by rwa [hhdr] at hoth
    have hcs2 : o2.hdr.csSz = o.hdr.csSz := by rwa [hhdr] at hcs
    have hpay2 : o2.pay = o.pay := by
      have hw1 := hWf1 p o ho; have hw2 := hWf2 p o2 h2
      cases hpo2 : o2.pay with
      | ctor _ _ | array _ _ | sarray _ _ _ | string _ _ _ _ | mpz _ _ _ _ _ | external _ _ =>
        simpa [lkMaskNonTwoZoneObj, hpo2] using hpay
      | closure _ _ _ | thunk _ _ | task _ _ | ref _ | promise _ =>
        simp only [lkMaskNonTwoZoneObj, hpo2] at hpay
        rw [← hpay] at hw1; rw [hpo2] at hw2
        dsimp only [LkObjPayload.Wf] at hw1 hw2
        have htgN : o2.hdr.tag.toNat = o.hdr.tag.toNat := congrArg BitVec.toNat htg2
        rw [hw2.1, hw1.1] at htgN; exact absurd htgN (by decide)
    exact ⟨o2, rfl, hpay2, htg2, hoth2, hcs2⟩

/-- Mask monotonicity helpers exported for `UnivV2NonIndTcBridgeKissatSound`. -/
theorem v2Kissat_mask_trans {H0 H1 H2 : LkHeapMap} {R_env : Bag}
    (h01 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H0) (rcSupp R_env))
      (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1))
    (h12 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H1) (rcSupp R_env))
      (lkHeapMaskTwoZone H1) (lkHeapMaskTwoZone H2)) :
    LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H0) (rcSupp R_env))
      (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H2) :=
  LkHeapLeOn.trans h01 fun p o hp ho =>
    h12 p o (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) h01
      (fun _ hq => TwoZoneReach.root hq) p hp) ho

theorem v2Kissat_mask_reach {H0 H1 : LkHeapMap} {R_env : Bag} {p : BitVec 64}
    (h01 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H0) (rcSupp R_env))
      (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1))
    (hr : HeapReach H0 (rcSupp R_env) p) : HeapReach H1 (rcSupp R_env) p :=
  heapReach_mask_iff.mp (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) h01
    (fun _ hq => TwoZoneReach.root hq) p (heapReach_mask_iff.mpr hr))

theorem v2Kissat_mask_liveCtor {H0 H1 : LkHeapMap} {R_env : Bag} {p : BitVec 64}
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (h01 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H0) (rcSupp R_env))
      (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1))
    (hr : HeapReach H0 (rcSupp R_env) p)
    (hc : LkTwoZoneCtor H0 LkPersistMap.empty p tag objs sc) :
    LkTwoZoneCtor H1 LkPersistMap.empty p tag objs sc := by
  rcases hc with ⟨h1, h2, ⟨o, ho, ht, hot, hpay⟩ | ⟨_, hp0, _⟩⟩
  · have hM : (lkHeapMaskTwoZone H0) p = some o := by
      simp [lkHeapMaskTwoZone, ho, lkMaskNonTwoZoneObj, hpay]
    obtain ⟨o2M, ho2M, hpay2, ht2, hot2, _⟩ := h01 p o (heapReach_mask_iff.mpr hr) hM
    cases h2p : H1 p with
    | none => simp [lkHeapMaskTwoZone, h2p] at ho2M
    | some o2 =>
      simp only [lkHeapMaskTwoZone, h2p, Option.map_some, Option.some.injEq] at ho2M
      subst ho2M
      have hpayEq : o2.pay = .ctor objs sc := by
        cases hpo : o2.pay <;> simp [lkMaskNonTwoZoneObj, hpo, hpay] at hpay2
        simpa [hpay] using hpay2
      exact ⟨h1, h2, Or.inl ⟨o2, h2p,
        (congrArg BitVec.toNat (lkMaskNonTwoZoneObj_hdr o2 ▸ ht2)).trans ht,
        (congrArg BitVec.toNat (lkMaskNonTwoZoneObj_hdr o2 ▸ hot2)).trans hot, hpayEq⟩⟩
  · cases hp0

theorem v2Kissat_mask_liveExpr {H0 H1 : LkHeapMap} {R_env : Bag} {p : BitVec 64} {e : LkExpr}
    (h01 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H0) (rcSupp R_env))
      (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1))
    (hr : HeapReach H0 (rcSupp R_env) p) (he : LiveExprIn H0 p e) : LiveExprIn H1 p e :=
  liveExprIn_mask_iff.mp (liveExprIn_mono_on h01 (heapClosed_reach _ _)
    (heapReach_mask_iff.mpr hr) (liveExprIn_mask_iff.mpr he))

theorem v2Kissat_mask_liveLps {H0 H1 : LkHeapMap} {R_env : Bag} {p : BitVec 64}
    {lps : List LkName}
    (h01 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H0) (rcSupp R_env))
      (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1))
    (hr : HeapReach H0 (rcSupp R_env) p) (hlp : LiveLpsIn H0 p lps) : LiveLpsIn H1 p lps :=
  liveLpsIn_mask_iff.mp (liveLpsIn_mono_on h01 (heapClosed_reach _ _)
    (heapReach_mask_iff.mpr hr) (liveLpsIn_mask_iff.mpr hlp))

theorem v2Kissat_mask_liveCVal {H0 H1 : LkHeapMap} {R_env : Bag} {p : BitVec 64}
    {cv : LkConstantVal}
    (h01 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H0) (rcSupp R_env))
      (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1))
    (hr : HeapReach H0 (rcSupp R_env) p) (hcv : cv.Realizes H0 LkPersistMap.empty p) :
    cv.Realizes H1 LkPersistMap.empty p := by
  rcases hcv with ⟨np, lp, tp, hc, hnm, hlps, hty⟩
  exact ⟨np, lp, tp, v2Kissat_mask_liveCtor h01 hr hc,
    liveNameIn_mask_iff.mp (liveNameIn_mono_on h01 (heapClosed_reach _ _)
      (heapReach_mask_iff.mpr (TwoZoneReach.step hr (Or.inl ⟨0, [np, lp, tp], [], hc,
        List.mem_cons_self⟩))) (liveNameIn_mask_iff.mpr hnm)),
    v2Kissat_mask_liveLps h01 (TwoZoneReach.step hr (Or.inl ⟨0, [np, lp, tp], [], hc,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)) hlps,
    v2Kissat_mask_liveExpr h01 (TwoZoneReach.step hr (Or.inl ⟨0, [np, lp, tp], [], hc,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)) hty⟩

/-- Preserves `v2AdMvKissatRunMem` AND `envPtr` table pin across `sfDecRealSpec` (dropping 1
temporary `p` from `rcAdd1 R_ad p`). -/
theorem v2Kissat_run_dec_step (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {ro : RoState} {rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH p : BitVec 64}
    {lkenv : LkEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env R_ad rest : Bag} {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {td mvTc : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i32]}
    {ed : LkDecodeEnvData}
    (hSlLen : ed.slots.length = ed.cap.toNat)
    (hRun : v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env (rcAdd1 R_ad p) rest rawBase rawOuter
      F_outer H ext ex mvEnv td mvTc le errSlot m)
    (hPin : ∃ qi' upGen' Rem, (qi' &&& 1#32) = (ed.qi &&& 1#32) ∧
      (lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs qi' ed.tl ed.ver 0#64 upGen' ⋆
       (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆ Rem) m)
    (hQ : ∀ (r : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (∃ qi' upGen' Rem, (qi' &&& 1#32) = (ed.qi &&& 1#32) ∧
        (lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs qi' ed.tl ed.ver 0#64 upGen' ⋆
         (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆ Rem) m') →
      v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
        nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer H' ext ex
        mvEnv td mvTc le errSlot m' → Q (r, ()) m') :
    lkCps sfDecRealSpec (rt, p, ()) Q m := by
  rcases hRun with ⟨hCtxNe, hStNe, hrtNe, henvNe, hOps48, hBlkNe, h216, h248, h296, h448, h504,
    h608, h624, hPinsNe, hNp1, hNpLe, hPesL, hTblNe, hRecAr, hTc, hMvTc, hTdVer, hTdNg, hMvNg,
    hFrO, hEnvSub, hAllocCl, hDenMv, hCsD, hRoots, hInv, hExtEq, hDisjRE, hDisjRC, hDisjEC,
    hRawOrig, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hm⟩
  let Rtot := bagAdd ex (bagAdd (bagAdd td.bag mvTc.bag) (bagAdd rest (rcFull R_env R_ad)))
  have hInv1 : v2HeapInv H (rcAdd1 Rtot p) := v2HeapInv_weaken (fun q => by
    dsimp only [Rtot, rcAdd1, bagAdd, rcFull]; split <;> omega) hInv
  have hFr := kw_run_extFramed (ro := ro) (rt := rt) (pChk := pChk) (pES := pES) (pIP := pIP)
    (pDE := pDE) (pAI := pAI) (pCb := pCb) (pExec := pExec) (nbTbl := nbTbl) (pins := pins)
    (np := np) (rsl := rsl) (ev := ev) (csH := csH) (pes := pes) (le := le) (errSlot := errSlot)
    (blk := blk) (ctxRaw := ctxRaw) (opsRaw := opsRaw)
    hTc hMvTc hFrO hExtEq hRawOrig hits misses rej t0 t1 t2 t3 t4 t5 t6 u8 u9 u10 u11 u12
    nb0 nb1 nb2 nb3 nb4 nb5 nb6 nbMrd nbFl nbRsv
  obtain ⟨mEnv0, mRest0, hu0, hd0, hmEnv0, hmRest0⟩ := sep_iff.mp (by fperm hm :
    (lkEnvLiveMemVerCov H R_env envRaw envVer lkenv ⋆ _) m)
  obtain ⟨qi', upGen', Rem, hQiEq, hPinM⟩ := hPin
  have hmEnvPin : (lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs qi' ed.tl ed.ver 0#64 upGen' ⋆
      (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots)) mEnv0 := by
    obtain ⟨⟨_, es', cap', len', tomb', ver', upGen'', qi'', tl', slots',
      _, _, hsl', _, _, _, hmEL⟩, _, _⟩ := hmEnv0
    have hZAtR : (lkEnvFullMem envRaw es' cap' len' tomb' qi'' tl' ver' 0#64 upGen'' ⋆
        (if cap' = 0#64 then emp else lkEnvEntriesMem es' slots') ⋆ Eq mRest0) m := by
      have t := sep_iff.mpr ⟨mEnv0, mRest0, hu0, hd0, hmEL, rfl⟩; unfold lkEnvFullMem; fperm t
    have eq64 : ∀ {a v1 v2} {P1 P2 : Mem 64 → Prop},
        (cell64 a v1 ⋆ P1) m → (cell64 a v2 ⋆ P2) m → v1 = v2 := fun ha hb =>
      Option.some.inj ((loadVal_cell64 ha).symm.trans (loadVal_cell64 hb))
    have eq32 : ∀ {a v1 v2} {P1 P2 : Mem 64 → Prop},
        (cell (t := i32) a v1 ⋆ P1) m → (cell (t := i32) a v2 ⋆ P2) m → v1 = v2 := fun ha hb =>
      Option.some.inj ((loadVal_cell (by decide) ha).symm.trans (loadVal_cell (by decide) hb))
    have hDetF : es' = ed.es ∧ cap' = ed.cap ∧ len' = ed.len ∧ tomb' = ed.tombs ∧
        qi'' = qi' ∧ tl' = ed.tl ∧ ver' = ed.ver ∧ upGen'' = upGen' := by
      unfold lkEnvFullMem lkEnvStructMem at hZAtR hPinM
      exact ⟨eq64 (by fperm hZAtR) (by fperm hPinM), eq64 (by fperm hZAtR) (by fperm hPinM),
        eq64 (by fperm hZAtR) (by fperm hPinM), eq64 (by fperm hZAtR) (by fperm hPinM),
        eq32 (by fperm hZAtR) (by fperm hPinM), eq32 (by fperm hZAtR) (by fperm hPinM),
        eq64 (by fperm hZAtR) (by fperm hPinM), eq64 (by fperm hZAtR) (by fperm hPinM)⟩
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hDetF
    by_cases hc0 : ed.cap = 0#64
    · rw [ite_eq_left hc0] at hmEL ⊢; unfold lkEnvFullMem; fperm hmEL
    · rw [ite_eq_right hc0] at hmEL hZAtR hPinM ⊢
      have hSlEq := kw_slots_eq_entries (by rw [hSlLen, hsl']) (by fperm hPinM) (by fperm hZAtR)
      rw [hSlEq, kw_entries_to_slots] at hmEL; unfold lkEnvFullMem; fperm hmEL
  have hmPin : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆ Eq mEnv0 ⋆
       lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
       lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
       lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
       lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
         0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
       lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
       lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
         0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
       lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
       SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl ⋆ array64 (blk + 624#64) [csH] ⋆
       univPinArrayMem pins pes ⋆ lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_outer)) m := by
    have t := sep_iff.mpr ⟨mEnv0, mRest0, hu0, hd0, rfl, hmRest0⟩; fperm t
  let F_tail : Mem 64 → Prop :=
    lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
    lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
    lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
    lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
      0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
    lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
    lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
      0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
    lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
    SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl ⋆ array64 (blk + 624#64) [csH] ⋆
    univPinArrayMem pins pes ⋆ lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
    lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_outer
  have hFrPin : LkExtFramed ext
      (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆ Eq mEnv0 ⋆
       F_tail) := fun q c hqc mx hmx => by
    have h1 : (lkEnvLiveMemVerCov H R_env envRaw envVer lkenv ⋆
        (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆ F_tail)) mx :=
      sep_mono (P := Eq mEnv0) (fun _ h => h ▸ hmEnv0) (by fperm hmx)
    exact hFr q c hqc mx (by dsimp only [F_tail] at h1; fperm h1)
  refine kw_spec_to_lkCps (S := sfDecRealSpec)
    (sfV2Plain_sfDecRealSpec_of_align (Q := Q)
      (F := td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆
        Eq mEnv0 ⋆ F_tail)
      hnd hInv1 hFrPin (by dsimp only [F_tail]; fperm hmPin)
      fun rc H' m' hle hI' hm' => ?_)
  have hleTd : LkHeapLeOn (HeapReach H (rcSupp td.bag)) H H' :=
    hle.anti fun _ => kw_reach_mono_roots fun q hq => by
      dsimp only [Rtot, rcSupp, bagAdd] at *; omega
  have hleMv : LkHeapLeOn (HeapReach H (rcSupp mvTc.bag)) H H' :=
    hle.anti fun _ => kw_reach_mono_roots fun q hq => by
      dsimp only [Rtot, rcSupp, bagAdd] at *; omega
  have hleRst : LkHeapLeOn (HeapReach H (rcSupp rest)) H H' :=
    hle.anti fun _ => kw_reach_mono_roots fun q hq => by
      dsimp only [Rtot, rcSupp, bagAdd] at *; omega
  have hleEnv : LkHeapLeOn (HeapReach H (rcSupp R_env)) H H' :=
    hle.anti fun _ => kw_reach_mono_roots fun q hq => by
      dsimp only [Rtot, rcSupp, bagAdd, rcFull] at *; omega
  have hleMask : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
      (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') := by
    intro q oM hq hHq
    have hqR := heapReach_mask_iff.mp hq
    unfold lkHeapMaskTwoZone at hHq; cases h0 : H q with
    | none => rw [h0] at hHq; cases hHq
    | some o =>
      rw [h0] at hHq; simp only [Option.map_some, Option.some.injEq] at hHq; subst hHq
      obtain ⟨o', ho', hp, ht, ho2, hcs⟩ := hleEnv q o hqR h0
      refine ⟨lkMaskNonTwoZoneObj o',
        by unfold lkHeapMaskTwoZone; rw [ho']; rfl, ?_, ?_, ?_, ?_⟩ <;>
        (cases hpo : o.pay <;> simp [lkMaskNonTwoZoneObj, hp, hpo, ht, ho2, hcs])
  have hpTd : LkDecodePreservesOn (H, ext) (H', ext) td.bag (fun _ => True) :=
    ⟨fun q v hq hv => lkDecodeDenNz_mono_on hleTd (heapClosed_reach _ _) (TwoZoneReach.root hq) hv,
     fun _ _ _ _ hl => hl⟩
  have hpMv : LkDecodePreservesOn (H, ext) (H', ext) mvTc.bag (fun _ => True) :=
    ⟨fun q v hq hv => lkDecodeDenNz_mono_on hleMv (heapClosed_reach _ _) (TwoZoneReach.root hq) hv,
     fun _ _ _ _ hl => hl⟩
  have hDenMv' :
      ModeVBlobDen lkDecodeModel (H', AllocMap.empty) rsl ev 0#64 0#64 0#64 csH pes mvM :=
    modeVBlobDen_preserve_of_den hDenMv
      (fun q v hq hv => lkDecodeDenNz_mono_on hleRst (heapClosed_reach _ _)
        (TwoZoneReach.root hq) hv) hRoots
  have hCsD' :
      csH ≠ 0#64 → ∃ shE : LkExpr, lkDecodeModel.den (H', AllocMap.empty) csH (.expr shE) :=
    fun hne =>
      let ⟨shE, hsh⟩ := hCsD hne
      have hCsIn : 0 < rest csH := hRoots csH (by
        unfold UnivArenaTotalSafetyWpLoop.sfModeVRootsBag bagAdd bagOfOpt bagSingle
        rw [ite_eq_right hne]; simp only [↓reduceIte]; omega)
      ⟨shE, lkDecodeDenNz_mono_on hleRst (heapClosed_reach _ _) (TwoZoneReach.root hCsIn) hsh⟩
  have hAllocCl' : LkMpzAllocClosedOn H' (rcSupp rest) :=
    UnivV2AccelTcPlugRo.lkMpzAllocClosedOn_mono hleRst hAllocCl
  have hmEnv' : lkEnvLiveMemVerCov H' R_env envRaw envVer lkenv mEnv0 :=
    UnivTcCicUnifiedWpBase.lkEnvLiveMemVerCov_mono_on hInv.1.2.1
      (fun q hq => hInv.1.2.2.2.2.2.2.2 q (by
        dsimp only [rcSupp, bagAdd, rcFull, rcAdd1] at hq ⊢; split <;> omega)) hleEnv hmEnv0
  have hPin' : ∃ qi' upGen' Rem, (qi' &&& 1#32) = (ed.qi &&& 1#32) ∧
      (lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs qi' ed.tl ed.ver 0#64 upGen' ⋆
       (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆ Rem) m' := by
    have h1 : ((lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs qi' ed.tl ed.ver 0#64 upGen' ⋆
        (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots)) ⋆
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
         mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆ F_tail)) m' :=
      sep_mono (P := Eq mEnv0) (fun _ h => h ▸ hmEnvPin) (by fperm hm')
    exact ⟨qi', upGen', LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
      td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆ F_tail,
      hQiEq, by fperm h1⟩
  have hmTd : (td.mem (H', ext) stRaw rt 0#64 envRaw ⋆
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆
       Eq mEnv0 ⋆ F_tail)) m' :=
    sep_mono (P := td.mem (H, ext) stRaw rt 0#64 envRaw)
      (P' := td.mem (H', ext) stRaw rt 0#64 envRaw)
      (fun _ => UnivV2SimpleIndSafePos.v2_pos_tc_mem_mono) (by fperm hm')
  have hmMv : (mvTc.mem (H', ext) blk rt 0#64 mvEnv ⋆
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ td.mem (H', ext) stRaw rt 0#64 envRaw ⋆
       Eq mEnv0 ⋆ F_tail)) m' :=
    sep_mono (P := mvTc.mem (H, ext) blk rt 0#64 mvEnv)
      (P' := mvTc.mem (H', ext) blk rt 0#64 mvEnv)
      (fun _ => UnivV2SimpleIndSafePos.v2_pos_tc_mem_mono) (by fperm hmTd)
  have hmEnv : (lkEnvLiveMemVerCov H' R_env envRaw envVer lkenv ⋆
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ td.mem (H', ext) stRaw rt 0#64 envRaw ⋆
       mvTc.mem (H', ext) blk rt 0#64 mvEnv ⋆ F_tail)) m' :=
    sep_mono (P := Eq mEnv0) (P' := lkEnvLiveMemVerCov H' R_env envRaw envVer lkenv)
      (fun _ h => h ▸ hmEnv') (by fperm hmMv)
  exact hQ rc H' m' hleMask hPin'
    ⟨hCtxNe, hStNe, hrtNe, henvNe, hOps48, hBlkNe, h216, h248, h296, h448, h504, h608, h624,
     hPinsNe, hNp1, hNpLe, hPesL, hTblNe, hRecAr,
     sfSafeTcInv_preserve hTc hpTd, sfSafeTcInv_preserve hMvTc hpMv,
     hTdVer, hTdNg, hMvNg, hFrO, hEnvSub, hAllocCl', hDenMv', hCsD', hRoots, hI', hExtEq,
     hDisjRE, hDisjRC, hDisjEC, hRawOrig,
     hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
     nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv,
     by dsimp only [F_tail] at hmEnv; fperm hmEnv⟩

/-- Builds `sfOpsDenEnvFramedWf ... false m envPtr lkenv` directly from `v2AdMvKissatRunMem` +
`envPtr` table pin (ZERO `LkMpzAllocClosedOn`!). -/
theorem v2Kissat_run_to_wf
    {ro : RoState} {rt blk envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH : BitVec 64}
    {addrs : LkTcCallbackAddrs} {lkenv : LkEnv}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env R_ad rest : Bag} {rawBase rawOuter : AllocMap}
    {H2 H : LkHeapMap} {ext2 ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {ed : LkDecodeEnvData} {td mvTc : LkDecodeTcStateData} {errSlot : BitVec 32}
    {Roots : BitVec 64 → Prop} {RoFrame F_extra : Mem 64 → Prop} {m : Mem 64}
    (hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw)
    (hEnvEd : v2AlignEnvInv (H2, ext2) envPtr ed)
    (hLeRoots : LkHeapLeOn (HeapReach H2 Roots) H2 H)
    (hOwn : SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m)
    (hExtEs : ed.es ≠ 0#64 → ext ed.es = some (allocCap (ed.cap.toNat * 32)))
    (hEnvPin : ∃ qi' upGen' Rem, (qi' &&& 1#32) = (ed.qi &&& 1#32) ∧
      (lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs qi' ed.tl ed.ver 0#64 upGen' ⋆
       (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆ Rem) m)
    (hRun : v2AdMvKissatRunMem ro rt blk envPtr ed.ver stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter
      ((if ed.cap = 0#64 then emp
        else region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32))
          (allocCap (ed.cap.toNat * 32) - ed.cap.toNat * 32)) ⋆
        sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)
      H ext ex mvEnv td mvTc 0#32 errSlot m) :
    sfOpsDenEnvFramedWf rt addrs opsRaw H2 Roots
      (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw (blk + 400#64)
        ctxRaw opsRaw RoFrame)
      (SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)])
      false m envPtr lkenv := by
  obtain ⟨qi', upGen', Rem, _, hPinM⟩ := hEnvPin
  rcases hRun with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, hV2, _, _, _, _, _,
    hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hm⟩
  obtain ⟨mEL, mPL, huL, hdL, ⟨⟨_, es', cap', len', tomb', ver', upGen'', qi'', tl', slots',
    hqi', htl', hsl', _, hsnd', hcmp', hmEL⟩, _, _⟩, hPL⟩ := sep_iff.mp (by fperm hm :
      (lkEnvLiveMemVerCov H R_env envPtr ed.ver lkenv ⋆ _) m)
  have hZAtR : (lkEnvFullMem envPtr es' cap' len' tomb' qi'' tl' ver' 0#64 upGen'' ⋆
      (if cap' = 0#64 then emp else lkEnvEntriesMem es' slots') ⋆ Eq mPL) m := by
    have t := sep_iff.mpr ⟨mEL, mPL, huL, hdL, hmEL, rfl⟩; unfold lkEnvFullMem; fperm t
  have eq64 : ∀ {a v1 v2} {P1 P2 : Mem 64 → Prop},
      (cell64 a v1 ⋆ P1) m → (cell64 a v2 ⋆ P2) m → v1 = v2 := fun ha hb =>
    Option.some.inj ((loadVal_cell64 ha).symm.trans (loadVal_cell64 hb))
  have eq32 : ∀ {a v1 v2} {P1 P2 : Mem 64 → Prop},
      (cell (t := i32) a v1 ⋆ P1) m → (cell (t := i32) a v2 ⋆ P2) m → v1 = v2 := fun ha hb =>
    Option.some.inj ((loadVal_cell (by decide) ha).symm.trans (loadVal_cell (by decide) hb))
  have hDetF : es' = ed.es ∧ cap' = ed.cap ∧ len' = ed.len ∧ tomb' = ed.tombs ∧
      qi'' = qi' ∧ tl' = ed.tl ∧ ver' = ed.ver ∧ upGen'' = upGen' := by
    unfold lkEnvFullMem lkEnvStructMem at hZAtR hPinM
    exact ⟨eq64 (by fperm hZAtR) (by fperm hPinM), eq64 (by fperm hZAtR) (by fperm hPinM),
      eq64 (by fperm hZAtR) (by fperm hPinM), eq64 (by fperm hZAtR) (by fperm hPinM),
      eq32 (by fperm hZAtR) (by fperm hPinM), eq32 (by fperm hZAtR) (by fperm hPinM),
      eq64 (by fperm hZAtR) (by fperm hPinM), eq64 (by fperm hZAtR) (by fperm hPinM)⟩
  obtain ⟨rfl, rfl, rfl, rfl, hqiEq, rfl, rfl, hupEq⟩ := hDetF
  subst qi'' upGen''
  have hSlLen : ed.slots.length = ed.cap.toNat := by
    by_cases hes : ed.es = 0#64
    · rw [(hEnvEd.1.2.1 hes).1, (hEnvEd.1.2.1 hes).2.2.2.1]; rfl
    · exact (hEnvEd.1.2.2 hes).2.2.2.2.2.2.1
  have hSlEq : slots' = ed.slots.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩ := by
    by_cases hc0 : ed.cap = 0#64
    · rw [List.eq_nil_of_length_eq_zero (l := slots') (by rw [hsl', hc0]; rfl),
        List.eq_nil_of_length_eq_zero (l := ed.slots) (by rw [hSlLen, hc0]; rfl)]; rfl
    · rw [ite_eq_right hc0] at hZAtR hPinM
      exact kw_slots_eq_entries (by rw [hSlLen, hsl']) (by fperm hPinM) (by fperm hZAtR)
  have hSnd : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci := by
    intro ent hent hu
    have hIn : (⟨ent.name, ent.hash, ent.cinfo, ent.state⟩ : LkEnvEntryVal) ∈ slots' := by
      rw [hSlEq]; exact List.mem_map_of_mem hent
    obtain ⟨_, _, nm, ci, hnm, hh, hci, hcn, hf⟩ := hsnd' _ hIn hu
    exact ⟨nm, ci, hnm, hh, hci, hcn, hf⟩
  have hCmp : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci := by
    intro nm ci hf
    obtain ⟨ent, hent, hu, hnm, _, _⟩ := hcmp' nm ci hf
    rw [hSlEq] at hent; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hent
    obtain ⟨nm0, ci0, hnm0, hh0, hci0, _, hf0⟩ := hSnd s hs hu
    have hnmEq := liveNameIn_func hV2.1.1 hnm0 hnm; subst hnmEq
    have hciEq := Option.some.inj (hf0.symm.trans hf); subst hciEq
    exact ⟨s, hs, hu, hnm0, hh0, hci0⟩
  have hmEL' : (lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs qi' ed.tl ed.ver 0#64 upGen' ⋆
      (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots)) mEL := by
    rw [hSlEq] at hmEL; by_cases hc0 : ed.cap = 0#64
    · rw [ite_eq_left hc0] at hmEL ⊢; unfold lkEnvFullMem; fperm hmEL
    · rw [ite_eq_right hc0] at hmEL ⊢; rw [kw_entries_to_slots] at hmEL
      unfold lkEnvFullMem; fperm hmEL
  have hmRe := sep_iff.mpr ⟨mEL, mPL, huL, hdL, hmEL', hPL⟩
  have hCapEq0 : ed.cap = 0#64 → ed.es = 0#64 ∧ ed.len = 0#64 := fun hc0 => by
    by_cases hes : ed.es = 0#64
    · exact ⟨hes, (hEnvEd.1.2.1 hes).2.1⟩
    · have hpos := (hEnvEd.1.2.2 hes).1; rw [hc0] at hpos; exact absurd hpos (by decide)
  have hCapNe0 : ed.cap ≠ 0#64 → ed.es ≠ 0#64 ∧ (ed.cap &&& (ed.cap - 1#64)) = 0#64 ∧
      ed.cap.toNat < 2 ^ 59 ∧ ed.cap.toNat * 32 ≤ allocCap (ed.cap.toNat * 32) ∧
      allocCap (ed.cap.toNat * 32) ≤ 2 ^ 64 ∧
      ext ed.es = some (allocCap (ed.cap.toNat * 32)) := by
    intro hne
    have hes : ed.es ≠ 0#64 := fun h0 => hne (hEnvEd.1.2.1 h0).1
    have hE := hEnvEd.1.2.2 hes
    exact ⟨hes, hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2.1, hExtEs hes⟩
  have hCntU : lkEnvCountUsed ed.slots = ed.len.toNat := by
    by_cases hes : ed.es = 0#64
    · rw [(hEnvEd.1.2.1 hes).2.1, (hEnvEd.1.2.1 hes).2.2.2.1]; rfl
    · exact (hEnvEd.1.2.2 hes).2.2.2.2.2.2.2.1
  have hPwf : LkEnvProbeWf ed.slots := by
    by_cases hes : ed.es = 0#64
    · rw [(hEnvEd.1.2.1 hes).2.2.2.1]; exact fun _ h => by simp at h
    · exact (hEnvEd.1.2.2 hes).2.2.2.2.2.2.2.2.2.1
  have hUnu : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) ≠ 1#64 → ent.name = 0#64 := by
    intro ent hent hu
    have hes : ed.es ≠ 0#64 := fun h0 => by rw [(hEnvEd.1.2.1 h0).2.2.2.1] at hent; cases hent
    exact (hEnvEd.1.2.2 hes).2.2.2.2.2.2.2.2.2.2.2.1 ent hent hu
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
  obtain ⟨mZ, mRest, huZ, hdZ, ⟨_, hZ0⟩, hRest⟩ := sep_iff.mp (by fperm hmRe :
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m)
  rw [kw_persistEmp, sep_emp] at hZ0
  rcases hZ0 with ⟨regs, live, rm, addrsH, dsRest, dsCapBytes, hndH, _, _, hdomH, _, hdelLen,
    _, _, _, hcap0, hcapPos, hrawInLive, hobjWf, _, hmZ⟩
  have hDelIdle :
      ∀ mx, lkDelStackMem rm [] dsRest dsCapBytes mx → LkDelStackIdleMem rm live mx := by
    intro mx hmx
    refine ⟨hdelLen, fun hc0 => ⟨(hcap0 hc0).1, by
      unfold lkDelStackMem at hmx; rwa [ite_eq_left hc0] at hmx⟩, fun hcp => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hcapPos hcp
    refine ⟨dsRest, dsCapBytes, h1, h2, h3, h4, by simpa using h5, ?_⟩
    unfold lkDelStackMem at hmx; rw [ite_eq_right (by omega)] at hmx
    simpa only [List.nil_append] using hmx
  let F_mv_extra : Mem 64 → Prop :=
    lkHeapObjsMem LkHeapMap.empty [] ⋆ mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆
    lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
    lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
    lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
    lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
      0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
    lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
    lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
      0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
    lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
    SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl ⋆ array64 (blk + 624#64) [csH] ⋆
    univPinArrayMem pins pes ⋆ F_extra
  have hFull0 : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
      lkDelStackMem rm [] dsRest dsCapBytes ⋆ td.mem (H, ext) stRaw rt 0#64 envPtr ⋆
      lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs qi' ed.tl ed.ver 0#64 upGen' ⋆
      (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆
      (if ed.cap = 0#64 then emp
       else region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32))
         (allocCap (ed.cap.toNat * 32) - ed.cap.toNat * 32)) ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆
      sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_mv_extra) m := by
    have t := sep_iff.mpr ⟨mZ, mRest, huZ, hdZ, hmZ, hRest⟩; dsimp only [F_mv_extra]; fperm t
  obtain ⟨Ftc, hFull1⟩ := sep_ex_l.mp (sep_mono (P := td.mem (H, ext) stRaw rt 0#64 envPtr)
    (fun _ => v2NonInd_tcDataMem_to_initMem) (by fperm hFull0))
  have hFull2 := sep_mono hEnvComb (by fperm hFull1)
  have hFull3 := sep_mono
    (P := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
      lkDelStackMem rm [] dsRest dsCapBytes ⋆
      lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs qi' ed.tl ed.ver 0#64 upGen' ⋆
      (if ed.cap = 0#64 then emp
       else lkEnvSlots ed.es ed.slots ⋆
            region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32))
              (allocCap (ed.cap.toNat * 32) - ed.cap.toNat * 32)))
    (P' := SfEnvLiveCoreAt rt H envPtr lkenv ed.es ed.cap ed.len ed.tombs ed.ver upGen' qi'
      ed.tl ed.slots)
    (fun _ hx => ⟨regs, live, rm, addrsH, hndH, hdomH, fun p o hp => by
        have hw := hobjWf p o (Or.inl hp)
        exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
          hV2.1.2.2.2.2.2.1 p o hp, hw.2.2.2.2.2.2⟩,
      hEnvEd.1.1, hqi', htl', hSlLen, hCapEq0,
      fun hcne => let ⟨a, b, c, d, e, f⟩ := hCapNe0 hcne; ⟨a, b, c, d, e, hrawInLive _ _ f⟩,
      hCntU, hPwf, hSnd, hCmp, hUnu, by
        have h1 := sep_mono (P := lkDelStackMem rm [] dsRest dsCapBytes) hDelIdle (by fperm hx)
        fperm h1⟩) (by fperm hFull2)
  have hFull4 := sep_mono (P := lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32)
    (P' := fun mx => ∃ mR fu lE pC, lkSfCtxMem ctxRaw stRaw (blk + 400#64) mR fu lE pC mx)
    (fun _ hc => ⟨64#64, 128#64, 0#32, 0#32, hc⟩) (by fperm hFull3)
  have hExtPack : (SfEnvLiveCoreAt rt H envPtr lkenv ed.es ed.cap ed.len ed.tombs ed.ver upGen'
      qi' ed.tl ed.slots ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆
      SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw (blk + 400#64)
        ctxRaw opsRaw RoFrame ⋆ (Ftc ⋆ F_mv_extra)) m := by
    have h4a : (SfEnvLiveCoreAt rt H envPtr lkenv ed.es ed.cap ed.len ed.tombs ed.ver upGen'
        qi' ed.tl ed.slots ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆
        ((fun mx => ∃ mR fu lE pC, lkSfCtxMem ctxRaw stRaw (blk + 400#64) mR fu lE pC mx) ⋆
         sfTcStateInitMem stRaw rt 0#64 envPtr ⋆
         sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame) ⋆
        (Ftc ⋆ F_mv_extra)) m := by fperm hFull4
    exact h4a
  rcases hAddrs with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨H, errSlot, 0#32, Ftc ⋆ F_mv_extra, ed.es, ed.cap, ed.len, ed.tombs, ed.ver, upGen',
    qi', ed.tl, ed.slots, hLeRoots, hOwn, ?_, fun h => by cases h⟩
  rw [h1, h2, h3, h4, h5, h6]; exact hExtPack

/-- Extracts `HeapReach H2 (rcSupp R_env) ent.name` for all used slots of `ed.slots` from
initial `v2AdMvKissatRunMem` + `hEdAtM`! -/
theorem v2Kissat_edSlots_reach
    {ro : RoState} {rt blk envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH : BitVec 64}
    {lkenv : LkEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env R_ad rest : Bag} {rawBase rawOuter : AllocMap}
    {H2 : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {ed : LkDecodeEnvData} {td mvTc : LkDecodeTcStateData} {F_out : Mem 64 → Prop} {m : Mem 64}
    (hEnvEd : v2AlignEnvInv (H2, ext) envPtr ed)
    (hEdAtM : ∃ R_ed,
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ ed.mem (H2, ext) envPtr ⋆ R_ed) m)
    (hRun : v2AdMvKissatRunMem ro rt blk envPtr ed.ver stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_out
      H2 ext ex mvEnv td mvTc 0#32 0#32 m) :
    ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 → HeapReach H2 (rcSupp R_env) ent.name := by
  obtain ⟨R_ed, hEdM⟩ := hEdAtM
  have hPin : ∃ qi' upGen' Rem,
      (lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs qi' ed.tl ed.ver 0#64 upGen' ⋆
       (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆ Rem) m := by
    obtain ⟨mED, mRD, huD, hdD, hED, _⟩ := sep_iff.mp (by fperm hEdM :
      (ed.mem (H2, ext) envPtr ⋆ (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ R_ed)) m)
    unfold LkDecodeEnvData.mem at hED; by_cases hes : ed.es = 0#64
    · rw [ite_eq_left hes] at hED
      exact ⟨ed.qi, ed.upGen, Eq mRD, by
        rw [ite_eq_left (hEnvEd.1.2.1 hes).1, sep_emp, hes]
        exact sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, rfl⟩⟩
    · rw [ite_eq_right hes] at hED; cases htk : ed.tokEs with
      | none => rw [htk] at hED; exact False.elim hED
      | some _ =>
        rw [htk] at hED
        have hcne : ed.cap ≠ 0#64 := fun hc0 => by
          have := (hEnvEd.1.2.2 hes).1; rw [hc0] at this; simp at this
        have t := sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, rfl⟩
        exact ⟨ed.qi, ed.upGen, _, by rw [ite_eq_right hcne]; fperm t⟩
  obtain ⟨qi', upGen', Rem, hPinM⟩ := hPin
  rcases hRun with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, hm⟩
  obtain ⟨mEL, mPL, huL, hdL, ⟨⟨_, es', cap', len', tomb', ver', upGen'', qi'', tl', slots',
    _, _, hsl', _, hsnd', _, hmEL⟩, _, _⟩, _⟩ := sep_iff.mp (by fperm hm :
      (lkEnvLiveMemVerCov H2 R_env envPtr ed.ver lkenv ⋆ _) m)
  have hZAtR : (lkEnvFullMem envPtr es' cap' len' tomb' qi'' tl' ver' 0#64 upGen'' ⋆
      (if cap' = 0#64 then emp else lkEnvEntriesMem es' slots') ⋆ Eq mPL) m := by
    have t := sep_iff.mpr ⟨mEL, mPL, huL, hdL, hmEL, rfl⟩; unfold lkEnvFullMem; fperm t
  have eq64 : ∀ {a v1 v2} {P1 P2 : Mem 64 → Prop},
      (cell64 a v1 ⋆ P1) m → (cell64 a v2 ⋆ P2) m → v1 = v2 := fun ha hb =>
    Option.some.inj ((loadVal_cell64 ha).symm.trans (loadVal_cell64 hb))
  have hDet : es' = ed.es ∧ cap' = ed.cap := by
    unfold lkEnvFullMem lkEnvStructMem at hZAtR hPinM
    exact ⟨eq64 (by fperm hZAtR) (by fperm hPinM), eq64 (by fperm hZAtR) (by fperm hPinM)⟩
  obtain ⟨rfl, rfl⟩ := hDet
  have hSlLen : ed.slots.length = ed.cap.toNat := by
    by_cases hes : ed.es = 0#64
    · rw [(hEnvEd.1.2.1 hes).1, (hEnvEd.1.2.1 hes).2.2.2.1]; rfl
    · exact (hEnvEd.1.2.2 hes).2.2.2.2.2.2.1
  have hSlEq : slots' = ed.slots.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩ := by
    by_cases hc0 : ed.cap = 0#64
    · rw [List.eq_nil_of_length_eq_zero (l := slots') (by rw [hsl', hc0]; rfl),
        List.eq_nil_of_length_eq_zero (l := ed.slots) (by rw [hSlLen, hc0]; rfl)]; rfl
    · rw [ite_eq_right hc0] at hZAtR hPinM
      exact kw_slots_eq_entries (by rw [hSlLen, hsl']) (by fperm hPinM) (by fperm hZAtR)
  intro ent hent hu
  have hIn : (⟨ent.name, ent.hash, ent.cinfo, ent.state⟩ : LkEnvEntryVal) ∈ slots' := by
    rw [hSlEq]; exact List.mem_map_of_mem hent
  exact (hsnd' _ hIn hu).1

/-- Builds `sfEnvStoreConst0Spec` directly from `v2AdMvKissatRunMem` + `envPtr` table pin
(ZERO `LkMpzAllocClosedOn`!). -/
theorem v2Kissat_run_to_storeConst0
    {ro : RoState} {rt blk envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH ciPtr : BitVec 64}
    {lkenv : LkEnv} {ci : LkConstInfo}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env R_ad rest : Bag} {rawBase rawOuter : AllocMap}
    {H2 H : LkHeapMap} {ext2 ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {ed : LkDecodeEnvData} {td mvTc : LkDecodeTcStateData} {errSlot : BitVec 32}
    {RoFrame F_extra : Mem 64 → Prop} {m : Mem 64}
    (hEnvEd : v2AlignEnvInv (H2, ext2) envPtr ed)
    (hEdSlotsR : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      HeapReach H2 (rcSupp R_env) ent.name)
    (hLeMask : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H2) (rcSupp R_env))
      (lkHeapMaskTwoZone H2) (lkHeapMaskTwoZone H))
    (hEdBag : ∀ q, ed.bag q ≤ rest q)
    (hRawBase : ∀ q c, rawBase q = some c → q = stRaw ∨ q = envPtr ∨ (ed.es ≠ 0#64 ∧ q = ed.es))
    (hFrOuterNoSlack : LkExtFramed rawOuter
      (sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra))
    (hRecArCi : ∀ rv, ci = .recInfo rv →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hCi : LiveCInfoIn H ciPtr ci) (hCiR : HeapReach H (rcSupp R_env) ciPtr)
    (hExtEs : ed.es ≠ 0#64 → ext ed.es = some (allocCap (ed.cap.toNat * 32)))
    (hEnvPin : ∃ qi' upGen' Rem, (qi' &&& 1#32) = (ed.qi &&& 1#32) ∧
      (lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs qi' ed.tl ed.ver 0#64 upGen' ⋆
       (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆ Rem) m)
    (hRun : v2AdMvKissatRunMem ro rt blk envPtr ed.ver stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter
      ((if ed.cap = 0#64 then emp
        else region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32))
          (allocCap (ed.cap.toNat * 32) - ed.cap.toNat * 32)) ⋆
        sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)
      H ext ex mvEnv td mvTc 0#32 errSlot m) :
    sfEnvStoreConst0Spec (rt, 0#64, envPtr, ciPtr, 1#32, ()) m (fun _ _ => True)
      (fun _ _ _ _ => False) := by
  obtain ⟨qi', upGen', Rem, _, hPinM⟩ := hEnvPin
  rcases hRun with ⟨_, _, hrtNe, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hRecAr, hTc, hMvTc,
    _, _, _, _, _, _, _, _, _, hV2, hExtEq, _, _, _, _,
    hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hm⟩
  obtain ⟨mEL, mPL, huL, hdL, ⟨⟨_, es', cap', len', tomb', ver', upGen'', qi'', tl', slots',
    _, _, hsl', _, hsnd', _, hmEL⟩, _, _⟩, hPL⟩ := sep_iff.mp (by fperm hm :
      (lkEnvLiveMemVerCov H R_env envPtr ed.ver lkenv ⋆ _) m)
  have hZAtR : (lkEnvFullMem envPtr es' cap' len' tomb' qi'' tl' ver' 0#64 upGen'' ⋆
      (if cap' = 0#64 then emp else lkEnvEntriesMem es' slots') ⋆ Eq mPL) m := by
    have t := sep_iff.mpr ⟨mEL, mPL, huL, hdL, hmEL, rfl⟩; unfold lkEnvFullMem; fperm t
  have eq64 : ∀ {a v1 v2} {P1 P2 : Mem 64 → Prop},
      (cell64 a v1 ⋆ P1) m → (cell64 a v2 ⋆ P2) m → v1 = v2 := fun ha hb =>
    Option.some.inj ((loadVal_cell64 ha).symm.trans (loadVal_cell64 hb))
  have eq32 : ∀ {a v1 v2} {P1 P2 : Mem 64 → Prop},
      (cell (t := i32) a v1 ⋆ P1) m → (cell (t := i32) a v2 ⋆ P2) m → v1 = v2 := fun ha hb =>
    Option.some.inj ((loadVal_cell (by decide) ha).symm.trans (loadVal_cell (by decide) hb))
  have hDetF : es' = ed.es ∧ cap' = ed.cap ∧ len' = ed.len ∧ tomb' = ed.tombs ∧
      qi'' = qi' ∧ tl' = ed.tl ∧ ver' = ed.ver ∧ upGen'' = upGen' := by
    unfold lkEnvFullMem lkEnvStructMem at hZAtR hPinM
    exact ⟨eq64 (by fperm hZAtR) (by fperm hPinM), eq64 (by fperm hZAtR) (by fperm hPinM),
      eq64 (by fperm hZAtR) (by fperm hPinM), eq64 (by fperm hZAtR) (by fperm hPinM),
      eq32 (by fperm hZAtR) (by fperm hPinM), eq32 (by fperm hZAtR) (by fperm hPinM),
      eq64 (by fperm hZAtR) (by fperm hPinM), eq64 (by fperm hZAtR) (by fperm hPinM)⟩
  obtain ⟨rfl, rfl, rfl, rfl, hqiEq, rfl, rfl, hupEq⟩ := hDetF
  subst qi'' upGen''
  have hSlLen : ed.slots.length = ed.cap.toNat := by
    by_cases hes : ed.es = 0#64
    · rw [(hEnvEd.1.2.1 hes).1, (hEnvEd.1.2.1 hes).2.2.2.1]; rfl
    · exact (hEnvEd.1.2.2 hes).2.2.2.2.2.2.1
  have hSlEq : slots' = ed.slots.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩ := by
    by_cases hc0 : ed.cap = 0#64
    · rw [List.eq_nil_of_length_eq_zero (l := slots') (by rw [hsl', hc0]; rfl),
        List.eq_nil_of_length_eq_zero (l := ed.slots) (by rw [hSlLen, hc0]; rfl)]; rfl
    · rw [ite_eq_right hc0] at hZAtR hPinM
      exact kw_slots_eq_entries (by rw [hSlLen, hsl']) (by fperm hPinM) (by fperm hZAtR)
  have hSnd : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci := by
    intro ent hent hu
    have hIn : (⟨ent.name, ent.hash, ent.cinfo, ent.state⟩ : LkEnvEntryVal) ∈ slots' := by
      rw [hSlEq]; exact List.mem_map_of_mem hent
    obtain ⟨_, _, nm, ci, hnm, hh, hci, hcn, hf⟩ := hsnd' _ hIn hu
    exact ⟨nm, ci, hnm, hh, hci, hcn, hf⟩
  have hmEL' : (lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs qi' ed.tl ed.ver 0#64 upGen' ⋆
      (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots)) mEL := by
    rw [hSlEq] at hmEL; by_cases hc0 : ed.cap = 0#64
    · rw [ite_eq_left hc0] at hmEL ⊢; unfold lkEnvFullMem; fperm hmEL
    · rw [ite_eq_right hc0] at hmEL ⊢; rw [kw_entries_to_slots] at hmEL
      unfold lkEnvFullMem; fperm hmEL
  have hmRe := sep_iff.mpr ⟨mEL, mPL, huL, hdL, hmEL', hPL⟩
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
  let ed' : LkDecodeEnvData := { ed with qi := qi', upGen := upGen' }
  have hEnv' : v2AlignEnvInv (H, ext) envPtr ed' := by
    refine ⟨⟨hEnvEd.1.1, fun hes => hEnvEd.1.2.1 hes, fun hes => ?_⟩, fun s rv hs hu hci => ?_⟩
    · have hE := hEnvEd.1.2.2 hes
      refine ⟨hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2.1,
        hE.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.2.1,
        fun ent hent hu => ?_, hE.2.2.2.2.2.2.2.2.2.2.2.1, fun i j hi hj hui huj nm hni hnj => ?_⟩
      · obtain ⟨nm, ci, hnm, hh, hci, hcn, _⟩ := hSnd ent hent hu
        exact ⟨nm, ci, hnm, hh, hci, hcn⟩
      · obtain ⟨nmi0, _, hnmi0, _, _, _⟩ :=
          hE.2.2.2.2.2.2.2.2.2.2.1 (ed.slots[i]'hi) (List.getElem_mem hi) hui
        obtain ⟨nmj0, _, hnmj0, _, _, _⟩ :=
          hE.2.2.2.2.2.2.2.2.2.2.1 (ed.slots[j]'hj) (List.getElem_mem hj) huj
        have hRni := heapReach_mask_iff.mpr (hEdSlotsR (ed.slots[i]'hi) (List.getElem_mem hi) hui)
        have hRnj := heapReach_mask_iff.mpr (hEdSlotsR (ed.slots[j]'hj) (List.getElem_mem hj) huj)
        have hnmi' : LiveNameIn H (ed.slots[i]'hi).name nmi0 :=
          liveNameIn_mask_iff.mp (liveNameIn_mono_on hLeMask (heapClosed_reach _ _) hRni
            (liveNameIn_mask_iff.mpr hnmi0))
        have hnmj' : LiveNameIn H (ed.slots[j]'hj).name nmj0 :=
          liveNameIn_mask_iff.mp (liveNameIn_mono_on hLeMask (heapClosed_reach _ _) hRnj
            (liveNameIn_mask_iff.mpr hnmj0))
        have ei : nmi0 = nm := liveNameIn_func hV2.1.1 hnmi' hni
        have ej : nmj0 = nm := liveNameIn_func hV2.1.1 hnmj' hnj
        exact hE.2.2.2.2.2.2.2.2.2.2.2.2 i j hi hj hui huj nm (ei ▸ hnmi0) (ej ▸ hnmj0)
    · obtain ⟨nm0, ci0, _, _, hci0, _, hf0⟩ := hSnd s hs hu
      have e2 := liveCInfoIn_func hV2.1.1 hci0 hci; subst e2
      exact hRecAr nm0 rv hf0
  let F_rest_mv : Mem 64 → Prop :=
    td.mem (H, ext) stRaw rt 0#64 envPtr ⋆ mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆
    lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
    lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
    lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
    lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
      0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
    lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
    lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
      0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
    lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
    SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl ⋆ array64 (blk + 624#64) [csH] ⋆
    univPinArrayMem pins pes ⋆ lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
    lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆
    sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra
  have hEsBound : ed.es ≠ 0#64 →
      ed.es.toNat + allocCap (ed.cap.toNat * 32) < 2 ^ 64 := fun hes => by
    obtain ⟨mZ, _, _, _, ⟨_, hZ0⟩, _⟩ := sep_iff.mp (by fperm hm :
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m)
    rw [kw_persistEmp, sep_emp] at hZ0
    rcases hZ0 with ⟨regs, live, rm, addrsH, dsRest, dsCapBytes, _, _, _, _, _, _, _, _, _, _, _,
      hrawInLive, _, _, hmZ⟩
    obtain ⟨mMh, _, _, _, hMh, _⟩ := sep_iff.mp (by fperm hmZ :
      (MultiHeapInv rt regs live ⋆ (lkRtMetaMem rt rm ⋆ lkDelStackMem rm [] dsRest dsCapBytes ⋆
        lkHeapObjsMem H addrsH ⋆ lkHeapObjsMem LkHeapMap.empty [])) mZ)
    exact (UnivDeclStepTotalSafeBase.multiHeapInv_live_bounds hMh
      (hrawInLive ed.es _ (hExtEs hes))).2.2.2.2
  have hEdMem' : ∀ mE,
      (lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs qi' ed.tl ed.ver 0#64 upGen' ⋆
       (if ed.cap = 0#64 then emp
        else lkEnvSlots ed.es ed.slots ⋆
             region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32))
               (allocCap (ed.cap.toNat * 32) - ed.cap.toNat * 32))) mE →
      ed'.mem (H, ext) envPtr mE := by
    intro mE hmE; unfold LkDecodeEnvData.mem; dsimp only [ed']
    by_cases hes : ed.es = 0#64
    · have hc0 := (hEnvEd.1.2.1 hes).1
      rw [ite_eq_left hes]; rw [ite_eq_left hc0, sep_emp] at hmE
      exact ⟨(hEnvEd.1.2.1 hes).2.2.2.1, (hEnvEd.1.2.1 hes).2.2.2.2, hes ▸ hmE⟩
    · have hcne : ed.cap ≠ 0#64 := fun hc0 => by
        have := (hEnvEd.1.2.2 hes).1; rw [hc0] at this; simp at this
      have hE := hEnvEd.1.2.2 hes
      rw [ite_eq_right hes, hE.2.2.2.2.2.1]; rw [ite_eq_right hcne] at hmE
      refine ⟨hSlLen, ⟨hExtEs hes, hes, hE.2.2.2.1, ?_, hEsBound hes⟩, ?_⟩
      · have hpos : 0 < ed.cap.toNat := hE.1; have := hE.2.2.2.1; omega
      · dsimp only [lkDecodeModel, UnivDecodeBridgeWpBase.lkDecodeRawSlack]; fperm hmE
  have hmEd' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ ed'.mem (H, ext) envPtr ⋆
      F_rest_mv) m := by
    have h1 := sep_mono hEnvComb (by fperm hmRe)
    have h2 := sep_mono hEdMem' (by fperm h1)
    dsimp only [F_rest_mv]; fperm h2
  have hSp' : v2EnvExtSplit ext envPtr ed' F_rest_mv := by
    intro q c hqc; rw [hExtEq] at hqc
    have hU : ∀ {A B : AllocMap}, allocMapUnion A B q = some c → A q = some c ∨ B q = some c := by
      intro A B h; unfold allocMapUnion at h; cases hA : A q with
      | some ca => simp only [hA, Option.some.injEq] at h; exact Or.inl (by rw [h])
      | none => rw [hA] at h; exact Or.inr h
    let F_mid : Mem 64 → Prop :=
      lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
      lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
      lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
        0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
      SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl ⋆ array64 (blk + 624#64) [csH] ⋆
      univPinArrayMem pins pes ⋆ lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32
    let F_nosl : Mem 64 → Prop :=
      sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra
    rcases hU hqc with hBase | hRest1
    · rcases hRawBase q c hBase with rfl | rfl | hEs
      · exact Or.inr (Or.inr fun _ hmF => kw_sep_mem_of_left
          (by dsimp only [F_rest_mv, F_mid, F_nosl] at hmF ⊢
              exact (by fperm hmF : (td.mem (H, ext) q rt 0#64 envPtr ⋆
                (mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆ F_mid ⋆ F_nosl)) _))
          fun _ hT => td.mem_base hT)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hEs)
    · rcases hU hRest1 with hMvOuter | hTdBuf
      · rcases hU hMvOuter with hMvBuf | hOut
        · exact Or.inr (Or.inr fun _ hmF => kw_sep_mem_of_left
            (by dsimp only [F_rest_mv, F_mid, F_nosl] at hmF ⊢
                exact (by fperm hmF : (mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆
                  (td.mem (H, ext) stRaw rt 0#64 envPtr ⋆ F_mid ⋆ F_nosl)) _))
            fun _ hM => kw_tcCacheBufs_framed hMvTc q c hMvBuf _ hM)
        · exact Or.inr (Or.inr fun _ hmF => kw_sep_mem_of_left
            (by dsimp only [F_rest_mv, F_mid, F_nosl] at hmF ⊢
                exact (by fperm hmF : (F_nosl ⋆
                  (td.mem (H, ext) stRaw rt 0#64 envPtr ⋆
                   mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆ F_mid)) _))
            fun _ hO => hFrOuterNoSlack q c hOut _ hO)
      · exact Or.inr (Or.inr fun _ hmF => kw_sep_mem_of_left
          (by dsimp only [F_rest_mv, F_mid, F_nosl] at hmF ⊢
              exact (by fperm hmF : (td.mem (H, ext) stRaw rt 0#64 envPtr ⋆
                (mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆ F_mid ⋆ F_nosl)) _))
          fun _ hT => kw_tcCacheBufs_framed hTc q c hTdBuf _ hT)
  dsimp only [sfEnvStoreConst0Spec, lkEnvStoreConstSpec, lkCps]
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  let Rfull : Bag := fun q =>
    ex q + td.bag q + mvTc.bag q + (rest q - ed.bag q) + rcFull R_env R_ad q
  have hInvE : v2HeapInv H (bagAdd ed'.bag Rfull) :=
    v2HeapInv_weaken (fun q => by
      have := hEdBag q; dsimp only [Rfull, ed', LkDecodeEnvData.bag, bagAdd] at this ⊢; omega) hV2
  have hCiRF : HeapReach H (rcSupp Rfull) ciPtr :=
    kw_reach_mono_roots (fun q hq => by dsimp only [rcSupp, Rfull, rcFull] at *; omega) hCiR
  refine sfV2Plain_sfEnvAddConst0Spec_of_align hrtNe hEnv' hRecArCi hCi hCiRF hInvE hSp' hmEd'
    fun rc H1 ext1 ed1 m1 hle1 _ _ _ hEnv1 hI1 hm1 => ?_
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc]; trivial
  · rw [ite_eq_right hrc, ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    have hci1 : LiveCInfoIn H1 ciPtr ci := liveCInfoIn_mono_on hle1 (heapClosed_reach _ _) hCiRF hCi
    exact sfV2Plain_sfEnvUpdateCleanSingleGenSpec_of_align hrtNe hI1.1.2.2.2.2.2.1 hEnv1 hci1 hm1

/-- Local `sfCheckNameLocalSpec` soundness directly on `v2AdMvKissatRunMem` + `hEdAtM`! -/
theorem v2Kissat_checkName_local_sound
    {ro : RoState} {rt blk envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH cvalPtr nmPtr : BitVec 64}
    {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv} {cv : LkConstantVal}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env R_ad rest : Bag} {rawBase rawOuter : AllocMap}
    {H2 : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {ed : LkDecodeEnvData} {td mvTc : LkDecodeTcStateData}
    {Roots : BitVec 64 → Prop} {RoFrame F_extra : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hOpsAl : opsRaw.toNat % 8 = 0)
    (hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw)
    (hEnvEd : v2AlignEnvInv (H2, ext) envPtr ed)
    (hEdBag : ∀ q, ed.bag q ≤ rest q)
    (hOwn : SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m)
    (hExtEs : ed.es ≠ 0#64 → ext ed.es = some (allocCap (ed.cap.toNat * 32)))
    (hEdAtM : ∃ R_ed,
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ ed.mem (H2, ext) envPtr ⋆ R_ed) m)
    (hcv : cv.Realizes H2 LkPersistMap.empty cvalPtr) (hRcv : HeapReach H2 Roots cvalPtr)
    (hnm : LiveNameIn H2 nmPtr cv.name) (hRnm : HeapReach H2 (rcSupp R_env) nmPtr)
    (hRun : v2AdMvKissatRunMem ro rt blk envPtr ed.ver stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter
      ((if ed.cap = 0#64 then emp
        else region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32))
          (allocCap (ed.cap.toNat * 32) - ed.cap.toNat * 32)) ⋆
        sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)
      H2 ext ex mvEnv td mvTc 0#32 0#32 m)
    (hQ : ∀ rc : BitVec 32, (rc = 0#32 → lkenv.find? cv.name = none) → Q (rc, ()) m) :
    sfCheckNameLocalSpec (0#64, envPtr, nmPtr, ()) m Q (fun _ _ _ _ => False) := by
  let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw
    (blk + 400#64) ctxRaw opsRaw RoFrame
  have hKmF : KeepMetaOnFrame rt ExtFrame
      (SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)]) :=
    sfV2Capstone_keepMetaOnFrame_ctxSt rt 0#64 envPtr stRaw (blk + 400#64) ctxRaw opsRaw RoFrame
  obtain ⟨R_ed, hEdM⟩ := hEdAtM
  have hPin0 : ∃ qi' upGen' Rem, (qi' &&& 1#32) = (ed.qi &&& 1#32) ∧
      (lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs qi' ed.tl ed.ver 0#64 upGen' ⋆
       (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆ Rem) m := by
    obtain ⟨mED, mRD, huD, hdD, hED, hRD⟩ := sep_iff.mp (by fperm hEdM :
      (ed.mem (H2, ext) envPtr ⋆ (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ R_ed)) m)
    unfold LkDecodeEnvData.mem at hED; by_cases hes : ed.es = 0#64
    · rw [ite_eq_left hes] at hED
      exact ⟨ed.qi, ed.upGen, Eq mRD, rfl, by
        rw [ite_eq_left (hEnvEd.1.2.1 hes).1, sep_emp, hes]
        exact sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, rfl⟩⟩
    · rw [ite_eq_right hes] at hED; cases htk : ed.tokEs with
      | none => rw [htk] at hED; exact False.elim hED
      | some _ =>
        rw [htk] at hED
        have hcne : ed.cap ≠ 0#64 := fun hc0 => by
          have := (hEnvEd.1.2.2 hes).1; rw [hc0] at this; simp at this
        have t := sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, rfl⟩
        exact ⟨ed.qi, ed.upGen, _, rfl, by rw [ite_eq_right hcne]; fperm t⟩
  have hWf := v2Kissat_run_to_wf (Roots := Roots) hAddrs hEnvEd (LkHeapLeOn.refl _ H2) hOwn hExtEs
    hPin0 hRun
  have hfh := sfOpsDen_cvalHeapFaithful (Γext := sfRealC0AddDeclCoreExtEnvGen)
    (Ψ := fun _ => fun _ _ _ _ _ _ _ => False) (ro := RoState.empty) (pool := 0#64)
    (envPtr := envPtr) (addrs := addrs) (env := env) (lkenv := lkenv)
    sfRealC0AddDeclCoreExtEnvGen_compat hKmF hOpsAl hcv hRcv
  have hDenNm : (sfOpsLkHeapDenFramedWf rt addrs opsRaw H2 Roots ExtFrame
      (SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)]) env lkenv
      cv.levelParams false).denName m nmPtr cv.name := by
    refine ⟨H2, ?_, hnm⟩
    rcases hRun with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, hI, _, _, _, _, _, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6,
      u8, u9, u10, u11, u12, nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hm⟩
    obtain ⟨mZ, mR2, huZ, hdZ, ⟨_, hZ0⟩, hR2⟩ := sep_iff.mp (by fperm hm :
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ _) m)
    rw [kw_persistEmp, sep_emp] at hZ0
    rcases hZ0 with ⟨regs, live, rm, addrsH, dsRest, dsCapBytes, hndH, _, _, hdomH, _, _, _, _, _,
      _, _, _, hobjWf, _, hmZ⟩
    have hCore : (LkLiveHeapInvCore rt H2 ⋆ (cell (t := i32) (opsRaw + 48#64) 0#32 ⋆
        (lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
         td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆ mvTc.mem (H2, ext) blk rt 0#64 mvEnv ⋆
         lkEnvLiveMemVerCov H2 R_env envPtr ed.ver lkenv ⋆
         lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
         lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
         lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
         lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
           0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
         lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
         lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
           0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
         lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
         SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl ⋆ array64 (blk + 624#64) [csH] ⋆
         univPinArrayMem pins pes ⋆ lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
         cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
         cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
         cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆
         (if ed.cap = 0#64 then emp
          else region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32))
            (allocCap (ed.cap.toNat * 32) - ed.cap.toNat * 32)) ⋆
         sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra))) m := by
      have t := sep_iff.mpr ⟨mZ, mR2, huZ, hdZ, hmZ, hR2⟩
      unfold lkAddDeclTcOpsMem at t
      refine sep_mono (P := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H2 addrsH)
        (P' := LkLiveHeapInvCore rt H2)
        (fun _ hx => ⟨regs, live, rm, addrsH, hndH, hdomH, fun p o hp => by
          have hw := hobjWf p o (Or.inl hp)
          exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
            hI.1.2.2.2.2.2.1 p o hp, hw.2.2.2.2.2.2⟩, hx⟩) (by fperm t)
    dsimp only [lkConcreteHeapDen]
    exact ⟨0#32, _, by fperm hCore⟩
  let R_other : Bag := fun q =>
    ex q + td.bag q + mvTc.bag q + (rest q - ed.bag q) + rcFull R_env R_ad q
  have hInv2 : v2HeapInv H2 (bagAdd ed.bag R_other) :=
    v2HeapInv_weaken (fun q => by have := hEdBag q; dsimp only [R_other, bagAdd]; omega)
      hRun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRaw : lkCheckNameSpec (0#64, envPtr, nmPtr, ()) m (fun _ m' => m' = m)
      (fun _ _ _ _ => False) :=
    sfV2Plain_lkCheckNameSpec_of_align (F := R_ed) hEnvEd.1 hnm
      (kw_reach_mono_roots (fun q hq => by dsimp only [rcSupp, R_other, rcFull] at *; omega) hRnm)
      hInv2 hEdM fun _ => rfl
  have hUp0 : envPtr ≠ 0#64 → ∃ R0, (cell64 (envPtr + 48#64) 0#64 ⋆ R0) m := fun _ =>
    ed.upEnv_zero (st := (H2, ext)) (R := LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ R_ed)
      (by fperm hEdM)
  have hFaith := hfh.check_name_faithful hWf hDenNm hRaw
  refine ad_checkName_to_local hUp0
    (lkCheckNameSpec_mono_cic _ _ _ _ _ _ hFaith fun ⟨rc, ⟨⟩⟩ m' ⟨hmEq, hOk⟩ => ?_)
  subst hmEq; exact hQ rc fun h0 => (hOk h0).1

/-! ## 2. Bridge-Closed LIVE Mode-V `checkConstantVal` & `checkValHasType` Walkers -/

/-- LIVE Mode-V (`hooks = blk + 400#64 ≠ 0#64`) `sfLeanCheckConstantValRealSpec` walker using
`sfV2KissatMv_nonIndTcBridge_discharged` directly (ZERO `v2NonIndTcBridge`, ZERO `hDet`!). -/
theorem v2Kissat_checkConstantVal_sound
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    {Frame : Type} (Ψ_in Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv) (Γbase : Env)
    {Γ₀ : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hxbB : EnvXFree Γbase) (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ_in) Γ₀)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec) (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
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
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq"
      (fun xs m Q _ =>
        semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (hCkM : SpecMono
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ =>
        semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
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
    {rt blk envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pExec
     nbTbl pins np rsl ev csH cvalPtr : BitVec 64}
    {addrs : LkTcCallbackAddrs} {bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {cv : LkConstantVal} {okVal : List Nat → Prop}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env R_ad rest : Bag} {rawBase rawOuter : AllocMap}
    {H2 : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {ed : LkDecodeEnvData} {td mvTc : LkDecodeTcStateData}
    {Roots : BitVec 64 → Prop} {RoFrame F_extra : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [.bool, i32]}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hopsNe : opsRaw ≠ 0#64) (hOpsAl : opsRaw.toNat % 8 = 0)
    (hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw)
    (hEnvEd : v2AlignEnvInv (H2, ext) envPtr ed) (hEdBag : ∀ q, ed.bag q ≤ rest q)
    (hOwn : SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m)
    (hExtEs : ed.es ≠ 0#64 → ext ed.es = some (allocCap (ed.cap.toNat * 32)))
    (hEdAtM : ∃ R_ed,
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ ed.mem (H2, ext) envPtr ⋆ R_ed) m)
    (hUses : EnvUsesOnlyDeclared env) (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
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
    (hEnterInv : ∀ {tc H ext0 R_keep F_rest lps m1} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      v2NonIndTcAllocPostMem rt envPtr stRaw (blk + 400#64) tc H ext0 R_keep F_rest m1 →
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
        (ed.es ≠ 0#64 → ext0 ed.es = some (allocCap (ed.cap.toNat * 32))) ∧
        (lh = 0#64 ∨ isTaggedScalar lh = true) ∧
        v2HeapInv H_tc (bagAdd (v2BagOfTcTmp lh d1 d2 dn) (bagAdd (v2BagOfOptPtr r) R_keep0)) ∧
        LkExtFramed ext0 (cell64 stRaw rt ⋆ cell (t := i32) (opsRaw + 48#64) err1 ⋆ F_rest0) ∧
        (∀ mF, F_rest0 mF → ∃ qi' upGen' Rem, (qi' &&& 1#32) = (ed.qi &&& 1#32) ∧
          (lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs qi' ed.tl ed.ver 0#64 upGen' ⋆
           (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆ Rem) mF) ∧
        (LkTwoZoneExtInv rt H_tc LkPersistMap.empty (ext0.insert tc tcCap) ⋆
         lkTypeCheckerMem tc stRaw lh ln lp0 ds er lps0 rd mrd fl te pad d1 d2 dn (blk + 400#64)
           natMax ⋆
         region (tc + 120#64) (tcCap - 120) ⋆
         cell64 stRaw rt ⋆ cell (t := i32) (opsRaw + 48#64) err1 ⋆ F_rest0) m2)
    (hcv : cv.Realizes H2 LkPersistMap.empty cvalPtr)
    (hRcvR : HeapReach H2 Roots cvalPtr) (hRcv : HeapReach H2 (rcSupp R_env) cvalPtr)
    (hRun : v2AdMvKissatRunMem ro rt blk envPtr ed.ver stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter
      ((if ed.cap = 0#64 then emp
        else region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32))
          (allocCap (ed.cap.toNat * 32) - ed.cap.toNat * 32)) ⋆
        sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)
      H2 ext ex mvEnv td mvTc 0#32 0#32 m)
    (hErr : ∀ e m', e ≠ 0#32 → Q (false, e, ()) m')
    (hOk : ∀ (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag) (mvEnv' : BitVec 64)
        (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64)
        (ty' : VExpr) (u : VLevel),
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H2) (rcSupp R_env))
        (lkHeapMaskTwoZone H2) (lkHeapMaskTwoZone H') →
      SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m' →
      (ed.es ≠ 0#64 → ext' ed.es = some (allocCap (ed.cap.toNat * 32))) →
      (∃ qi' upGen' Rem, (qi' &&& 1#32) = (ed.qi &&& 1#32) ∧
        (lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs qi' ed.tl ed.ver 0#64 upGen' ⋆
         (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆ Rem) m') →
      v2AdMvKissatRunMem ro rt blk envPtr ed.ver stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter
        ((if ed.cap = 0#64 then emp
          else region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32))
            (allocCap (ed.cap.toNat * 32) - ed.cap.toNat * 32)) ⋆
          sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)
        H' ext' ex' mvEnv' td' mvTc' 0#32 errOut m' →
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
    (if ed.cap = 0#64 then emp
     else region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32))
       (allocCap (ed.cap.toNat * 32) - ed.cap.toNat * 32)) ⋆
    sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra
  have hSlLen : ed.slots.length = ed.cap.toNat := by
    by_cases hes : ed.es = 0#64
    · rw [(hEnvEd.1.2.1 hes).1, (hEnvEd.1.2.1 hes).2.2.2.1]; rfl
    · exact (hEnvEd.1.2.2 hes).2.2.2.2.2.2.1
  have hEx0 : ∀ {tc r H_tc Fr lps m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps 128 m2 →
      v2NonIndTcFreePreMem rt stRaw (blk + 400#64) tc (opsRaw + 48#64) r H_tc m2 := by
    intro tc r H_tc Fr lps m2 us htc0 hlen hok hI
    rcases hExitInv htc0 hlen hok hI with ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax,
      ds, er, te, pad, err1, tcCap, ext0, R_keep0, F_rest0, h1, h2, h3, _, _, _, h7, h8, h9, _,
      h11⟩
    exact ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te, pad, err1, tcCap,
      ext0, R_keep0, F_rest0, h1, h2, h3, h7, h8, h9, h11⟩
  have hBr := sfV2KissatMv_nonIndTcBridge_discharged deps api hL2Sub Ψ_in Ψ_tc Ψ1b ro Ψ_ad Γbase
    hΨm hΨA hΨtcM hΨ1bLe hxbB hΨinM hΓ₀ hΨNb hIp hTg hGt hGdB hNu hSl hSc hNe hS3 hPi hFp hClr
    hMal hFree hInit hTd hChk hDeq hCkM hDqM hInc hDec hNat hNil hApp hMc hMkLit hCb0 hCbBind hB
    (blk := blk) (envPtr := envPtr) (envVer := ed.ver) (stRaw := stRaw) (ctxRaw := ctxRaw)
    (opsRaw := opsRaw) (pChk := pChk) (pES := pES) (pIP := pIP) (pDE := pDE) (pAI := pAI)
    (pExec := pExec) (nbTbl := nbTbl) (pins := pins) (np := np) (rsl := rsl) (ev := ev) (csH := csH)
    (pes := pes) (mvM := mvM) (R_env := R_env) (rest := rest) (rawBase := rawBase)
    (rawOuter := rawOuter) (F_outer := F_out) hΨAd hUses hmE hNonEmpty hTriad hEnterInv hEx0
  rcases cv with ⟨nm, lps, ty⟩
  rcases hcv with ⟨np0, lp0, tp0, hcvC, hnm, hlps, hty⟩
  have hRnp : HeapReach H2 (rcSupp R_env) np0 :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp0, tp0], [], hcvC, List.mem_cons_self⟩)
  have hRlp : HeapReach H2 (rcSupp R_env) lp0 :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp0, tp0], [], hcvC,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have hRtp : HeapReach H2 (rcSupp R_env) tp0 :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp0, tp0], [], hcvC,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
  have hinv0 := kw_run_liveHeapInv hRun; have hrtNe : rt ≠ 0#64 := hRun.2.2.1
  have henvNe : envPtr ≠ 0#64 := hRun.2.2.2.1; dsimp only [sfLeanCheckConstantValRealSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨henvNe,
    not_or.mpr ⟨hcvC.1, by rw [hcvC.2.1]; decide⟩⟩⟩), ite_eq_right hopsNe]
  have hOps0 : ∃ R0, (cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ R0) m := by
    rcases hRun with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, hm⟩
    unfold lkAddDeclTcOpsMem at hm; exact ⟨_, by fperm hm⟩
  obtain ⟨R0, hR0⟩ := hOps0; refine ⟨pChk, pES, R0, hR0, ?_⟩
  by_cases hfn0 : pChk = 0#64 ∨ pES = 0#64
  · rw [ite_eq_left hfn0]; exact hErr 13#32 m (by decide)
  rw [ite_eq_right hfn0]
  refine kw_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hcvC 0 (by simp) ?_)
  refine kw_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hcvC 1 (by simp) ?_)
  refine kw_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hcvC 2 (by simp) ?_)
  refine kw_spec_to_lkCps (v2Kissat_checkName_local_sound (cv := ⟨nm, lps, ty⟩) (env := env) hOpsAl
    hAddrs hEnvEd hEdBag hOwn hExtEs hEdAtM ⟨np0, lp0, tp0, hcvC, hnm, hlps, hty⟩ hRcvR hnm hRnp
    hRun fun e1 hFreshFn => ?_)
  refine kw_expectOk_enter (fun he1 => hErr e1 m he1) fun h10 => ?_; have hFresh := hFreshFn h10
  have hInv0 := hRun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine kw_spec_to_lkCps (v2NonInd_checkDupUnivParams_nodup hInv0 hinv0
    (kw_reach_mono_roots (fun q hq => by dsimp only [rcSupp, bagAdd, rcFull] at *; omega) hRlp) hlps
    fun e2 hNdFn => ?_)
  refine kw_expectOk_enter (fun he2 => hErr e2 m he2) fun h20 => ?_; have hNd := hNdFn h20
  rcases hRun with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10', h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20', h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
    hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hm0⟩
  refine kw_spec_to_lkCps (sfV2Plain_sfExprCheckStructuralGenSpec_of_align hrtNe
    h31.1.2.2.2.2.2.1 hty (by fperm hm0) fun e0s m1 hm1 => ?_)
  have hRun1 : v2AdMvKissatRunMem ro rt blk envPtr ed.ver stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_out
      H2 ext ex mvEnv td mvTc 0#32 0#32 m1 :=
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10', h11, h12, h13, h14, h15, h16, h17, h18, h19, h20',
     h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
     hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
     nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, by fperm hm1⟩
  have hinv1 := kw_run_liveHeapInv hRun1
  refine kw_expectOk_enter (fun he0s => hErr e0s m1 he0s) fun _ => ?_
  refine kw_spec_to_lkCps (v2NonInd_checkNoMf hinv1 hty fun e0 => ?_)
  refine kw_expectOk_enter (fun he0 => hErr e0 m1 he0) fun _ => ?_
  refine kw_spec_to_lkCps (v2NonInd_checkNoLb_lc hinv1 hty fun e1b hLcFn => ?_)
  refine kw_expectOk_enter (fun he1b => hErr e1b m1 he1b) fun h1b0 => ?_; have hLcTy := hLcFn h1b0
  refine kw_expVal_enter ?_
  refine ⟨pChk, ctxRaw, 0#32, _,
    by unfold lkAddDeclTcOpsMem at hm1; rw [BitVec.add_zero]; fperm hm1, fun mw1 hmw1 => ?_⟩
  have hRun1w : v2AdMvKissatRunMem ro rt blk envPtr ed.ver stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_out
      H2 ext ex mvEnv td mvTc 0#32 0#32 mw1 :=
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10', h11, h12, h13, h14, h15, h16, h17, h18, h19, h20',
     h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
     hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
     nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv,
     by unfold lkAddDeclTcOpsMem; rw [BitVec.add_zero] at hmw1; fperm hmw1⟩
  have hRtpF : HeapReach H2 (rcSupp (rcFull R_env R_ad)) tp0 :=
    kw_reach_mono_roots (fun q hq => by dsimp only [rcSupp, rcFull] at *; omega) hRtp
  let P_pin (mx : Mem 64) : Prop :=
    SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] mx ∧
    (ed.es ≠ 0#64 → sfScratchOwn rt (BitVec.ofNat 64 (ed.cap.toNat * 32)) ed.es mx) ∧
    ∃ qi' upGen' Rem, (qi' &&& 1#32) = (ed.qi &&& 1#32) ∧
      (lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs qi' ed.tl ed.ver 0#64 upGen' ⋆
       (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆ Rem) mx
  let Q_chk : Post [i64] := fun (r, ()) m2 =>
    ∃ H1 ext1 ex1 mvEnv1 td1 mvTc1 err1,
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H2) (rcSupp R_env))
        (lkHeapMaskTwoZone H2) (lkHeapMaskTwoZone H1) ∧
      v2AdMvKissatRunMem ro rt blk envPtr ed.ver stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
        pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env
        (if r = 0#64 then R_ad else rcAdd1 R_ad r) rest rawBase rawOuter F_out H1 ext1 ex1
        mvEnv1 td1 mvTc1 0#32 err1 m2 ∧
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
  have hChkBoth : Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
      (ctxRaw, envPtr, 1#32, tp0, lp0, opsRaw + 48#64, ()) mw1
      (fun (r, ()) m2 => Q_chk (r, ()) m2 ∧ (r ≠ 0#64 → P_pin m2))
      (fun _ _ _ _ => False) := by
    refine hΨm _ _ _ _ _ _ _ (hΨA (Qs := fun b =>
      if b then (fun (r, ()) m2 => r ≠ 0#64 → P_pin m2) else Q_chk) fun b : Bool => ?_)
      fun _ _ hall => ⟨hall false, hall true⟩
    cases b with
    | false =>
      exact hBr.1 hty hRtpF hlps hRlp hCohLvl hRun1w
        fun r H1 ext1 ex1 mvEnv1 td1 mvTc1 err1 m2 hle1 hRun2 hCic =>
          ⟨H1, ext1, ex1, mvEnv1, td1, mvTc1, err1, hle1, hRun2, hCic⟩
    | true =>
      obtain ⟨us0, hlen0, hok0⟩ := hNonEmpty lps
      obtain ⟨F_rest, hCtxNe, hStNe, henvNe', hOps48, hTc, hV2k, hFr, hEnvVer, hmS⟩ :=
        kw_run_split_for_keepF hRun1w
      let R_keep := bagAdd ex (bagAdd mvTc.bag (bagAdd rest (rcFull R_env R_ad)))
      refine hΨAd (Or.inl ⟨rfl, rfl⟩) (v2NonInd_adCheck_keepF deps api hL2Sub ro Ψ_tc Ψ1b hΨtcM
        hΨ1bLe hB (v := fun i => us0.getD i 0)
        (okV := fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧
          (fun i => us0.getD i 0) = fun i => us.getD i 0)
        (R_keep := R_keep) (F_rest := F_rest) (invH := invH (fun i => us0.getD i 0))
        hmE hCtxNe hStNe henvNe' hOps48 hTc hV2k hFr hEnvVer hmS ⟨us0, hlen0, hok0, rfl⟩
        (hTriad (fun i => us0.getD i 0))
        (fun tc m1 htc0 hPost => by
          obtain ⟨Fr, hI1, hfp⟩ := hEnterInv htc0 hlen0 hok0 hPost
          exact ⟨H2, HeapReach H2 (rcSupp R_keep), Fr, hI1, hfp,
            kw_reach_mono_roots (fun q hq => by dsimp only [rcSupp, R_keep, bagAdd] at *; omega)
              hRtpF, hty, hlps⟩)
        (fun tc r H_tc Fr m2 htc0 hI2 => by
          rcases hExitInv htc0 hlen0 hok0 hI2 with ⟨lh, ln, lp1, lps1, rd, mrd, fl, d1, d2, dn,
            natMax, ds, er, te, pad, err1, tcCap, ext0, R_keep0, F_rest0, ha, hb, hc, hd, he, hf,
            hg, hh, hi, hj, hk⟩
          exact ⟨lh, ln, lp1, lps1, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te, pad, err1,
            tcCap, ext0, R_keep0, F_rest0, ha, hb, hc, hg, hh, hi, hk, fun _ _ _ hm4 =>
              kw_exit_to_pin hEnvEd hd he hf hj hm4⟩)
        (hCohLvl us0 hlen0 hok0).2)
  refine hΨm _ _ _ _ _ _ _ hChkBoth fun ⟨tyOfTy, ⟨⟩⟩ m2
    ⟨⟨H1, ext1, ex1, mvEnv1, td1, mvTc1, err1, hle1, hRun2, hCic1⟩, hPin1Fn⟩ => ?_
  obtain ⟨Re1, hRe1⟩ := kw_run_errCell hRun2; refine ⟨err1, Re1, hRe1, ?_⟩
  by_cases hb1 : err1 ≠ 0#32 ∨ tyOfTy = 0#64
  · rw [ite_eq_left hb1]
    have hecNe : (if err1 ≠ 0#32 then err1 else 13#32) ≠ 0#32 := by
      by_cases he : err1 ≠ 0#32
      · rwa [ite_eq_left he]
      · rw [ite_eq_right he]; decide
    by_cases ht1 : tyOfTy ≠ 0#64
    · rw [ite_eq_left ht1]; rw [ite_eq_right ht1] at hRun2
      exact kw_run_dec_err hnd hRun2 fun _ m3 => by simp only [↓reduceIte]; exact hErr _ m3 hecNe
    · rw [ite_eq_right ht1]; simp only [↓reduceIte]; exact hErr _ m2 hecNe
  rw [ite_eq_right hb1]; simp only [Bool.true_eq_false, ↓reduceIte]
  have htNe : tyOfTy ≠ 0#64 := fun h => hb1 (Or.inr h)
  rw [ite_eq_right htNe] at hRun2
  obtain ⟨rE, ty', sortTy', hrE, hlcR, htrTy, htrSort, hwfTy, _, huseTy, _, hAllTy⟩ := hCic1 htNe
  have hRtyOf : HeapReach H1 (rcSupp (rcFull R_env (rcAdd1 R_ad tyOfTy))) tyOfTy :=
    TwoZoneReach.root (by dsimp only [rcSupp, rcFull, rcAdd1]; simp only [↓reduceIte]; omega)
  have hty1 : LiveExprIn H1 tp0 ty := v2Kissat_mask_liveExpr hle1 hRtp hty
  have hRtp1 : HeapReach H1 (rcSupp (rcFull R_env (rcAdd1 R_ad tyOfTy))) tp0 :=
    kw_reach_mono_roots (fun q hq => by dsimp only [rcSupp, rcFull, rcAdd1] at *; omega)
      (v2Kissat_mask_reach hle1 hRtp)
  refine kw_expVal_enter ?_
  rcases hRun2 with ⟨h1a, h2a, h3a, h4a, h5a, h6a, h7a, h8a, h9a, h10a, h11a, h12a, h13a, h14a,
    h15a, h16a, h17a, h18a, h19a, h20a, h21a, h22a, h23a, h24a, h25a, h26a, h27a, h28a, h29a, h30a,
    h31a, h32a, h33a, h34a, h35a, h36a, hits1, misses1, rej1, t0a, t1a, t2a, t3a, t4a, t5a, t6a,
    u8a, u9a, u10a, u11a, u12a, nb0a, nb1a, nb2a, nb3a, nb4a, nb5a, nb6a, nbMrda, nbFla, nbRsva,
    hm2⟩
  refine ⟨pES, ctxRaw, err1, _, by unfold lkAddDeclTcOpsMem at hm2; fperm hm2, fun mw2 hmw2 => ?_⟩
  have hRun2w : v2AdMvKissatRunMem ro rt blk envPtr ed.ver stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env (rcAdd1 R_ad tyOfTy) rest rawBase
      rawOuter F_out H1 ext1 ex1 mvEnv1 td1 mvTc1 0#32 0#32 mw2 :=
    ⟨h1a, h2a, h3a, h4a, h5a, h6a, h7a, h8a, h9a, h10a, h11a, h12a, h13a, h14a, h15a, h16a, h17a,
     h18a, h19a, h20a, h21a, h22a, h23a, h24a, h25a, h26a, h27a, h28a, h29a, h30a, h31a, h32a,
     h33a, h34a, h35a, h36a, hits1, misses1, rej1, t0a, t1a, t2a, t3a, t4a, t5a, t6a, u8a, u9a,
     u10a, u11a, u12a, nb0a, nb1a, nb2a, nb3a, nb4a, nb5a, nb6a, nbMrda, nbFla, nbRsva,
     by unfold lkAddDeclTcOpsMem; fperm hmw2⟩
  let Q_es : Post [i64] := fun (r, ()) m3 =>
    ∃ H3 ext3 ex3 mvEnv3 td3 mvTc3 err3,
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H1) (rcSupp R_env))
        (lkHeapMaskTwoZone H1) (lkHeapMaskTwoZone H3) ∧
      v2AdMvKissatRunMem ro rt blk envPtr ed.ver stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
        pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env
        (if r = 0#64 then rcAdd1 R_ad tyOfTy else rcAdd1 (rcAdd1 R_ad tyOfTy) r)
        rest rawBase rawOuter F_out H3 ext3 ex3 mvEnv3 td3 mvTc3 0#32 err3 m3 ∧
      (r ≠ 0#64 → ∃ uE u',
        u'.WF lps.length ∧ LiveExprIn H3 r (.sort uE) ∧
        lkLevelToVLevel lps uE = some u' ∧
        ∀ us, us.length = lps.length → okVal us →
          u'.eval (fun i => us.getD i 0) ≤ 8 ∧
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) []
            ty' (.sort u'))
  have hEsBoth : Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
      (ctxRaw, envPtr, 1#32, tyOfTy, tp0, opsRaw + 48#64, ()) mw2
      (fun (r, ()) m3 => Q_es (r, ()) m3 ∧ (r ≠ 0#64 → P_pin m3))
      (fun _ _ _ _ => False) := by
    refine hΨm _ _ _ _ _ _ _ (hΨA (Qs := fun b =>
      if b then (fun (r, ()) m3 => r ≠ 0#64 → P_pin m3) else Q_es) fun b : Bool => ?_)
      fun _ _ hall => ⟨hall false, hall true⟩
    cases b with
    | false =>
      exact hBr.2.1 hrE hRtyOf (Or.inr ⟨⟨ty, hty1⟩, hRtp1⟩) hlcR htrSort hAllTy hRun2w
        fun r H3 ext3 ex3 mvEnv3 td3 mvTc3 err3 m3 hle2 hRun3 hCic =>
          ⟨H3, ext3, ex3, mvEnv3, td3, mvTc3, err3, hle2, hRun3, hCic⟩
    | true =>
      obtain ⟨us0, hlen0, hok0⟩ := hNonEmpty lps
      obtain ⟨hcohS, hx0, w0, hBw0, hsT0⟩ := hAllTy us0 hlen0 hok0
      obtain ⟨F_rest, hCtxNe, hStNe, henvNe', hOps48, hTc, hV2k, hFr, hEnvVer, hmS⟩ :=
        kw_run_split_for_keepF hRun2w
      let R_keep :=
        bagAdd ex1 (bagAdd mvTc1.bag (bagAdd rest (rcFull R_env (rcAdd1 R_ad tyOfTy))))
      refine hΨAd (Or.inr (Or.inl ⟨rfl, rfl⟩)) (v2NonInd_adEnsureSort_keepF deps api hL2Sub ro
        Ψ_tc Ψ1b hΨtcM hΨ1bLe hB (v := fun i => us0.getD i 0)
        (okV := fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧
          (fun i => us0.getD i 0) = fun i => us.getD i 0)
        (R_keep := R_keep) (F_rest := F_rest) (invH := invH (fun i => us0.getD i 0))
        hmE hCtxNe hStNe henvNe' hOps48 hTc hV2k hFr hEnvVer hmS ⟨us0, hlen0, hok0, rfl⟩
        hlcR hcohS htrSort hBw0 hx0 hsT0 (hTriad (fun i => us0.getD i 0))
        (fun tc m1 htc0 hPost => by
          obtain ⟨Fr, hI1, hfp⟩ := hEnterInv htc0 hlen0 hok0 hPost
          exact ⟨H1, HeapReach H1 (rcSupp R_keep), Fr, hI1, hfp,
            kw_reach_mono_roots (fun q hq => by dsimp only [rcSupp, R_keep, bagAdd] at *; omega)
              hRtyOf,
            Or.inr (kw_reach_mono_roots (fun q hq => by
              dsimp only [rcSupp, R_keep, bagAdd] at *; omega) hRtp1), hrE⟩)
        (fun tc r H_tc Fr m2 htc0 hI2 => by
          rcases hExitInv htc0 hlen0 hok0 hI2 with ⟨lh, ln, lp1, lps1, rd, mrd, fl, d1, d2, dn,
            natMax, ds, er, te, pad, err1, tcCap, ext0, R_keep0, F_rest0, ha, hb, hc, hd, he, hf,
            hg, hh, hi, hj, hk⟩
          exact ⟨lh, ln, lp1, lps1, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te, pad, err1,
            tcCap, ext0, R_keep0, F_rest0, ha, hb, hc, hg, hh, hi, hk, fun _ _ _ hm4 =>
              kw_exit_to_pin hEnvEd hd he hf hj hm4⟩))
  refine hΨm _ _ _ _ _ _ _ hEsBoth fun ⟨sortE, ⟨⟩⟩ m3
    ⟨⟨H3, ext3, ex3, mvEnv3, td3, mvTc3, err3, hle2, hRun3, hCic2⟩, hPin3Fn⟩ => ?_
  obtain ⟨Re3, hRe3⟩ := kw_run_errCell hRun3; refine ⟨err3, Re3, hRe3, ?_⟩
  by_cases hb2 : err3 ≠ 0#32 ∨ sortE = 0#64
  · rw [ite_eq_left hb2]
    have hecNe : (if err3 ≠ 0#32 then err3 else 7#32) ≠ 0#32 := by
      by_cases he : err3 ≠ 0#32
      · rwa [ite_eq_left he]
      · rw [ite_eq_right he]; decide
    by_cases hs2 : sortE ≠ 0#64
    · rw [ite_eq_left hs2]; rw [ite_eq_right hs2] at hRun3
      refine v2Kissat_run_dec_step hnd hSlLen hRun3 (hPin3Fn hs2).2.2 fun _ _ m4 _ _ hRun4 => ?_
      simp only [↓reduceIte]
      exact kw_run_dec_err hnd hRun4 fun _ m5 => hErr _ m5 hecNe
    · rw [ite_eq_right hs2]
      have hs0 : sortE = 0#64 := Classical.not_not.mp hs2; subst hs0
      rw [ite_eq_left rfl] at hRun3; simp only [↓reduceIte]
      exact kw_run_dec_err hnd hRun3 fun _ m4 => hErr _ m4 hecNe
  rw [ite_eq_right hb2]; simp only [Bool.true_eq_false, ↓reduceIte]
  have hsNe : sortE ≠ 0#64 := fun h => hb2 (Or.inr h)
  rw [ite_eq_right hsNe] at hRun3
  obtain ⟨_, u', _, _, _, hHasSortU⟩ := hCic2 hsNe
  obtain ⟨hOwn3, hEsOwn3, hPin3⟩ := hPin3Fn hsNe
  obtain ⟨hExtCtx3, hExtSt3, hExtEs3⟩ := kw_run_exts_of_pin hEnvEd hRun3 hOwn3 hEsOwn3 hPin3
  refine v2Kissat_run_dec_step hnd hSlLen hRun3 hPin3 fun _ H4 m4 hle3 hPin4 hRun4 => ?_
  refine v2Kissat_run_dec_step hnd hSlLen hRun4 hPin4 fun _ H5 m5 hle4 hPin5 hRun5 => ?_
  have hOwn5 := kw_run_own_of_exts hRun5 hExtCtx3 hExtSt3
  have hle05 := v2Kissat_mask_trans (v2Kissat_mask_trans (v2Kissat_mask_trans hle1 hle2) hle3) hle4
  exact hOk H5 ext3 ex3 mvEnv3 td3 mvTc3 err3 m5 ty' u' hle05 hOwn5 hExtEs3 hPin5 hRun5
    hFresh hNd hLcTy htrTy hwfTy huseTy hHasSortU

/-- LIVE Mode-V (`hooks = blk + 400#64 ≠ 0#64`) `sfLeanCheckValHasTypeRealSpec` walker using
`sfV2KissatMv_nonIndTcBridge_discharged` directly (ZERO `v2NonIndTcBridge`, ZERO `hDet`!). -/
theorem v2Kissat_checkValHasType_sound
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    {Frame : Type} (Ψ_in Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv) (Γbase : Env)
    {Γ₀ : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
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
    {rt blk envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pExec
     nbTbl pins np rsl ev csH cvalPtr valPtr : BitVec 64}
    {bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {cv : LkConstantVal} {val : LkExpr}
    {ty' : VExpr} {u : VLevel} {okVal : List Nat → Prop}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env R_ad rest : Bag} {rawBase rawOuter : AllocMap}
    {H0 H : LkHeapMap} {ext0 ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {ed : LkDecodeEnvData} {td mvTc : LkDecodeTcStateData} {errSlot : BitVec 32}
    {F_out : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool, i32]}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hopsNe : opsRaw ≠ 0#64) (hEnvEd : v2AlignEnvInv (H0, ext0) envPtr ed)
    (hUses : EnvUsesOnlyDeclared env) (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hNonEmpty : ∀ lps : List LkName, ∃ us, us.length = lps.length ∧ okVal us)
    (hLcTy : lkExprLC cv.type) (htrTy : TrExprS env lkenv cv.levelParams .empty cv.type ty')
    (hTyOk : ∀ us, us.length = cv.levelParams.length → okVal us →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv cv.levelParams (fun i => us.getD i 0) .empty
        cv.type ∧
      u.eval (fun i => us.getD i 0) ≤ 8 ∧
      HasTypeCastB (fun k => k ≤ 8) bud env oc cv.levelParams.length (fun i => us.getD i 0) []
        ty' (.sort u))
    (hCohLvlVal : ∀ us, us.length = cv.levelParams.length → okVal us →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv cv.levelParams (fun i => us.getD i 0) .empty
        val ∧
      LkExprLevelsBound (fun k => k ≤ 8) bud env cv.levelParams (fun i => us.getD i 0) val)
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
    (hEnterInv : ∀ {tc H1 ext1 R_keep F_rest lps m1} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      v2NonIndTcAllocPostMem rt envPtr stRaw (blk + 400#64) tc H1 ext1 R_keep F_rest m1 →
      ∃ Fr, invH (fun i => us.getD i 0) tc H1 Fr .empty lps 128 m1 ∧
        LiveFootprint H1 (HeapReach H1 (rcSupp R_keep)))
    (hExitInv : ∀ {tc r H_tc Fr lps m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps 128 m2 →
      ∃ (lh ln lp0 lps0 rd mrd fl d1 d2 dn natMax : BitVec 64)
        (ds er te pad err1 : BitVec 32) (tcCap : Nat) (ext1 : AllocMap) (R_keep0 : Bag)
        (F_rest0 : Mem 64 → Prop),
        120 ≤ tcCap ∧ tc.toNat + tcCap < 2 ^ 64 ∧ ext1 tc = none ∧
        ext1 ctxRaw = some (allocCap 40) ∧ ext1 stRaw = some (allocCap 216) ∧
        (ed.es ≠ 0#64 → ext1 ed.es = some (allocCap (ed.cap.toNat * 32))) ∧
        (lh = 0#64 ∨ isTaggedScalar lh = true) ∧
        v2HeapInv H_tc (bagAdd (v2BagOfTcTmp lh d1 d2 dn) (bagAdd (v2BagOfOptPtr r) R_keep0)) ∧
        LkExtFramed ext1 (cell64 stRaw rt ⋆ cell (t := i32) (opsRaw + 48#64) err1 ⋆ F_rest0) ∧
        (∀ mF, F_rest0 mF → ∃ qi' upGen' Rem, (qi' &&& 1#32) = (ed.qi &&& 1#32) ∧
          (lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs qi' ed.tl ed.ver 0#64 upGen' ⋆
           (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆ Rem) mF) ∧
        (LkTwoZoneExtInv rt H_tc LkPersistMap.empty (ext1.insert tc tcCap) ⋆
         lkTypeCheckerMem tc stRaw lh ln lp0 ds er lps0 rd mrd fl te pad d1 d2 dn (blk + 400#64)
           natMax ⋆
         region (tc + 120#64) (tcCap - 120) ⋆
         cell64 stRaw rt ⋆ cell (t := i32) (opsRaw + 48#64) err1 ⋆ F_rest0) m2)
    (hcv : cv.Realizes H LkPersistMap.empty cvalPtr) (hRcv : HeapReach H (rcSupp R_env) cvalPtr)
    (hval : LiveExprIn H valPtr val) (hRval : HeapReach H (rcSupp R_env) valPtr)
    (hRun : v2AdMvKissatRunMem ro rt blk envPtr ed.ver stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_out
      H ext ex mvEnv td mvTc 0#32 errSlot m)
    (hErr : ∀ e m', e ≠ 0#32 → Q (false, e, ()) m')
    (hOk : ∀ (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag) (mvEnv' : BitVec 64)
        (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64) (val' : VExpr),
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m' →
      (ed.es ≠ 0#64 → ext' ed.es = some (allocCap (ed.cap.toNat * 32))) →
      (∃ qi' upGen' Rem, (qi' &&& 1#32) = (ed.qi &&& 1#32) ∧
        (lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs qi' ed.tl ed.ver 0#64 upGen' ⋆
         (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆ Rem) m') →
      v2AdMvKissatRunMem ro rt blk envPtr ed.ver stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
        nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_out H' ext' ex'
        mvEnv' td' mvTc' 0#32 errOut m' →
      TrExprS env lkenv cv.levelParams .empty val val' →
      val'.WF cv.levelParams.length 0 →
      val'.hasConst (fun n => (env.constants n).isNone) = false →
      (∀ us, us.length = cv.levelParams.length → okVal us →
        HasTypeCastB (fun k => k ≤ 8) bud env oc cv.levelParams.length (fun i => us.getD i 0) []
          val' ty') →
      Q (true, 0#32, ()) m') :
    sfLeanCheckValHasTypeRealSpec Ψ_ad (rt, envPtr, cvalPtr, valPtr, 1#32, opsRaw, ()) m Q
      (fun _ _ _ _ => False) := by
  have hSlLen : ed.slots.length = ed.cap.toNat := by
    by_cases hes : ed.es = 0#64
    · rw [(hEnvEd.1.2.1 hes).1, (hEnvEd.1.2.1 hes).2.2.2.1]; rfl
    · exact (hEnvEd.1.2.2 hes).2.2.2.2.2.2.1
  have hEx0 : ∀ {tc r H_tc Fr lps m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps 128 m2 →
      v2NonIndTcFreePreMem rt stRaw (blk + 400#64) tc (opsRaw + 48#64) r H_tc m2 := by
    intro tc r H_tc Fr lps m2 us htc0 hlen hok hI
    rcases hExitInv htc0 hlen hok hI with ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax,
      ds, er, te, pad, err1, tcCap, ext1, R_keep0, F_rest0, ha, hb, hc, _, _, _, hg, hh, hi, _,
      hk⟩
    exact ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te, pad, err1, tcCap,
      ext1, R_keep0, F_rest0, ha, hb, hc, hg, hh, hi, hk⟩
  have hBr := sfV2KissatMv_nonIndTcBridge_discharged deps api hL2Sub Ψ_in Ψ_tc Ψ1b ro Ψ_ad Γbase
    hΨm hΨA hΨtcM hΨ1bLe hxbB hΨinM hΓ₀ hΨNb hIp hTg hGt hGdB hNu hSl hSc hNe hS3 hPi hFp hClr
    hMal hFree hInit hTd hChk hDeq hCkM hDqM hInc hDec hNat hNil hApp hMc hMkLit hCb0 hCbBind hB
    (blk := blk) (envPtr := envPtr) (envVer := ed.ver) (stRaw := stRaw) (ctxRaw := ctxRaw)
    (opsRaw := opsRaw) (pChk := pChk) (pES := pES) (pIP := pIP) (pDE := pDE) (pAI := pAI)
    (pExec := pExec) (nbTbl := nbTbl) (pins := pins) (np := np) (rsl := rsl) (ev := ev) (csH := csH)
    (pes := pes) (mvM := mvM) (R_env := R_env) (rest := rest) (rawBase := rawBase)
    (rawOuter := rawOuter) (F_outer := F_out) hΨAd hUses hmE hNonEmpty hTriad hEnterInv hEx0
  rcases cv with ⟨nm, lps, ty⟩
  rcases hcv with ⟨np0, lp0, tp0, hcvC, _, hlps, hty⟩
  have hRlp : HeapReach H (rcSupp R_env) lp0 :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp0, tp0], [], hcvC,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have hRtp : HeapReach H (rcSupp R_env) tp0 :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp0, tp0], [], hcvC,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
  rcases hRun with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10', h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20', h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
    hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hm0⟩
  dsimp only [sfLeanCheckValHasTypeRealSpec]
  rw [ite_eq_right (not_or.mpr ⟨h3, not_or.mpr ⟨h4,
    not_or.mpr ⟨hcvC.1, by rw [hcvC.2.1]; decide⟩⟩⟩), ite_eq_right hopsNe]
  refine ⟨pChk, pDE, _, by unfold lkAddDeclTcOpsMem at hm0; fperm hm0, ?_⟩
  by_cases hfn0 : pChk = 0#64 ∨ pDE = 0#64
  · rw [ite_eq_left hfn0]; exact hErr 13#32 m (by decide)
  rw [ite_eq_right hfn0]
  refine kw_spec_to_lkCps (sfV2Plain_sfExprCheckStructuralGenSpec_of_align h3
    h31.1.2.2.2.2.2.1 hval (by fperm hm0) fun e0s m1 hm1 => ?_)
  have hRun1 : v2AdMvKissatRunMem ro rt blk envPtr ed.ver stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_out
      H ext ex mvEnv td mvTc 0#32 errSlot m1 :=
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10', h11, h12, h13, h14, h15, h16, h17, h18, h19, h20',
     h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
     hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
     nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, by fperm hm1⟩
  have hinv1 := kw_run_liveHeapInv hRun1
  refine kw_expectOk_enter (fun he0s => hErr e0s m1 he0s) fun _ => ?_
  refine kw_spec_to_lkCps (v2NonInd_checkNoMf hinv1 hval fun e0 => ?_)
  refine kw_expectOk_enter (fun he0 => hErr e0 m1 he0) fun _ => ?_
  refine kw_spec_to_lkCps (v2NonInd_checkNoLb_lc hinv1 hval fun e1 _ => ?_)
  refine kw_expectOk_enter (fun he1 => hErr e1 m1 he1) fun _ => ?_
  refine kw_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv1 hcvC 1 (by simp) ?_)
  refine kw_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv1 hcvC 2 (by simp) ?_)
  refine kw_expVal_enter ?_
  refine ⟨pChk, ctxRaw, errSlot, _,
    by unfold lkAddDeclTcOpsMem at hm1; rw [BitVec.add_zero]; fperm hm1, fun mw1 hmw1 => ?_⟩
  have hRun1w : v2AdMvKissatRunMem ro rt blk envPtr ed.ver stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_out
      H ext ex mvEnv td mvTc 0#32 0#32 mw1 :=
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10', h11, h12, h13, h14, h15, h16, h17, h18, h19, h20',
     h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
     hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
     nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv,
     by unfold lkAddDeclTcOpsMem; rw [BitVec.add_zero] at hmw1; fperm hmw1⟩
  have hRvalF : HeapReach H (rcSupp (rcFull R_env R_ad)) valPtr :=
    kw_reach_mono_roots (fun q hq => by dsimp only [rcSupp, rcFull] at *; omega) hRval
  refine hBr.1 hval hRvalF hlps hRlp hCohLvlVal hRun1w
    fun valTy H1 ext1 ex1 mvEnv1 td1 mvTc1 err1 m2 hle1 hRun2 hCic1 => ?_
  obtain ⟨Re1, hRe1⟩ := kw_run_errCell hRun2; refine ⟨err1, Re1, hRe1, ?_⟩
  by_cases hb1 : err1 ≠ 0#32 ∨ valTy = 0#64
  · rw [ite_eq_left hb1]
    have hecNe : (if err1 ≠ 0#32 then err1 else 13#32) ≠ 0#32 := by
      by_cases he : err1 ≠ 0#32
      · rwa [ite_eq_left he]
      · rw [ite_eq_right he]; decide
    by_cases hv1 : valTy ≠ 0#64
    · rw [ite_eq_left hv1]; rw [ite_eq_right hv1] at hRun2
      exact kw_run_dec_err hnd hRun2 fun _ m3 => by simp only [↓reduceIte]; exact hErr _ m3 hecNe
    · rw [ite_eq_right hv1]; simp only [↓reduceIte]; exact hErr _ m2 hecNe
  rw [ite_eq_right hb1]; simp only [Bool.true_eq_false, ↓reduceIte]
  have hvNe : valTy ≠ 0#64 := fun h => hb1 (Or.inr h)
  rw [ite_eq_right hvNe] at hRun2
  obtain ⟨vtE, val', vt', hvtL, hlcVt, htrVal, htrVt, hwfVal, _, huseVal, _, hAllVt⟩ := hCic1 hvNe
  have hty1 : LiveExprIn H1 tp0 ty := v2Kissat_mask_liveExpr hle1 hRtp hty
  have hRtp1 : HeapReach H1 (rcSupp (rcFull R_env (rcAdd1 R_ad valTy))) tp0 :=
    kw_reach_mono_roots (fun q hq => by dsimp only [rcSupp, rcFull, rcAdd1] at *; omega)
      (v2Kissat_mask_reach hle1 hRtp)
  have hRvt1 : HeapReach H1 (rcSupp (rcFull R_env (rcAdd1 R_ad valTy))) valTy :=
    TwoZoneReach.root (by dsimp only [rcSupp, rcFull, rcAdd1]; simp only [↓reduceIte]; omega)
  refine kw_expBool_enter ?_
  rcases hRun2 with ⟨h1a, h2a, h3a, h4a, h5a, h6a, h7a, h8a, h9a, h10a, h11a, h12a, h13a, h14a,
    h15a, h16a, h17a, h18a, h19a, h20a, h21a, h22a, h23a, h24a, h25a, h26a, h27a, h28a, h29a, h30a,
    h31a, h32a, h33a, h34a, h35a, h36a, hits1, misses1, rej1, t0a, t1a, t2a, t3a, t4a, t5a, t6a,
    u8a, u9a, u10a, u11a, u12a, nb0a, nb1a, nb2a, nb3a, nb4a, nb5a, nb6a, nbMrda, nbFla, nbRsva,
    hm2⟩
  refine ⟨pDE, ctxRaw, err1, _, by unfold lkAddDeclTcOpsMem at hm2; fperm hm2, fun mw2 hmw2 => ?_⟩
  have hRun2w : v2AdMvKissatRunMem ro rt blk envPtr ed.ver stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env (rcAdd1 R_ad valTy) rest rawBase
      rawOuter F_out H1 ext1 ex1 mvEnv1 td1 mvTc1 0#32 0#32 mw2 :=
    ⟨h1a, h2a, h3a, h4a, h5a, h6a, h7a, h8a, h9a, h10a, h11a, h12a, h13a, h14a, h15a, h16a, h17a,
     h18a, h19a, h20a, h21a, h22a, h23a, h24a, h25a, h26a, h27a, h28a, h29a, h30a, h31a, h32a,
     h33a, h34a, h35a, h36a, hits1, misses1, rej1, t0a, t1a, t2a, t3a, t4a, t5a, t6a, u8a, u9a,
     u10a, u11a, u12a, nb0a, nb1a, nb2a, nb3a, nb4a, nb5a, nb6a, nbMrda, nbFla, nbRsva,
     by unfold lkAddDeclTcOpsMem; fperm hmw2⟩
  let P_pin (mx : Mem 64) : Prop :=
    SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] mx ∧
    (ed.es ≠ 0#64 → sfScratchOwn rt (BitVec.ofNat 64 (ed.cap.toNat * 32)) ed.es mx) ∧
    ∃ qi' upGen' Rem, (qi' &&& 1#32) = (ed.qi &&& 1#32) ∧
      (lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs qi' ed.tl ed.ver 0#64 upGen' ⋆
       (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆ Rem) mx
  let Q_deq : Post [i32] := fun (res, ()) m3 =>
    ∃ H3 ext3 ex3 mvEnv3 td3 mvTc3 err3,
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H1) (rcSupp R_env))
        (lkHeapMaskTwoZone H1) (lkHeapMaskTwoZone H3) ∧
      v2AdMvKissatRunMem ro rt blk envPtr ed.ver stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
        pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env (rcAdd1 R_ad valTy) rest rawBase
        rawOuter F_out H3 ext3 ex3 mvEnv3 td3 mvTc3 0#32 err3 m3 ∧
      (res ≠ 0#32 → ∀ us, us.length = lps.length → okVal us →
        ∃ u2, u2.eval (fun i => us.getD i 0) ≤ 8 ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) []
            vt' ty' (.sort u2))
  have hDeqBoth : Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
      (ctxRaw, envPtr, 1#32, valTy, tp0, opsRaw + 48#64, ()) mw2
      (fun (res, ()) m3 => Q_deq (res, ()) m3 ∧ (res ≠ 0#32 → P_pin m3))
      (fun _ _ _ _ => False) := by
    refine hΨm _ _ _ _ _ _ _ (hΨA (Qs := fun b =>
      if b then (fun (res, ()) m3 => res ≠ 0#32 → P_pin m3) else Q_deq) fun b : Bool => ?_)
      fun _ _ hall => ⟨hall false, hall true⟩
    cases b with
    | false =>
      exact hBr.2.2.2 hvtL hRvt1 hty1 hRtp1 hlcVt hLcTy htrVt htrTy
        (fun us hlen hok =>
          let ⟨hc1, _, w1⟩ := hAllVt us hlen hok
          let ⟨hc2, _, ht2⟩ := hTyOk us hlen hok
          ⟨hc1, hc2, w1, ht2⟩)
        hRun2w fun res H3 ext3 ex3 mvEnv3 td3 mvTc3 err3 m3 hle2 hRun3 hCic =>
          ⟨H3, ext3, ex3, mvEnv3, td3, mvTc3, err3, hle2, hRun3, hCic⟩
    | true =>
      obtain ⟨us0, hlen0, hok0⟩ := hNonEmpty lps
      obtain ⟨hcohA, _, _, _, hSwA⟩ := hAllVt us0 hlen0 hok0
      obtain ⟨hcohB, _, hSuB⟩ := hTyOk us0 hlen0 hok0
      obtain ⟨F_rest, hCtxNe, hStNe, henvNe', hOps48, hTc, hV2k, hFr, hEnvVer, hmS⟩ :=
        kw_run_split_for_keepF hRun2w
      let R_keep :=
        bagAdd ex1 (bagAdd mvTc1.bag (bagAdd rest (rcFull R_env (rcAdd1 R_ad valTy))))
      refine hΨAd (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) (v2NonInd_adIsDefEq_keepF deps api hL2Sub
        ro Ψ_tc Ψ1b hΨtcM hΨ1bLe hB (v := fun i => us0.getD i 0)
        (okV := fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧
          (fun i => us0.getD i 0) = fun i => us.getD i 0)
        (R_keep := R_keep) (F_rest := F_rest) (invH := invH (fun i => us0.getD i 0))
        hmE hCtxNe hStNe henvNe' hOps48 hTc hV2k hFr hEnvVer hmS ⟨us0, hlen0, hok0, rfl⟩
        hlcVt hLcTy hcohA hcohB htrVt htrTy hSwA hSuB (hTriad (fun i => us0.getD i 0))
        (fun tc m1 htc0 hPost => by
          obtain ⟨Fr, hI1, hfp⟩ := hEnterInv htc0 hlen0 hok0 hPost
          exact ⟨H1, HeapReach H1 (rcSupp R_keep), Fr, hI1, hfp,
            kw_reach_mono_roots (fun q hq => by dsimp only [rcSupp, R_keep, bagAdd] at *; omega)
              hRvt1,
            kw_reach_mono_roots (fun q hq => by dsimp only [rcSupp, R_keep, bagAdd] at *; omega)
              hRtp1, hvtL, hty1⟩)
        (fun tc H_tc Fr m2 htc0 hI2 => by
          rcases hExitInv (r := 0#64) htc0 hlen0 hok0 hI2 with ⟨lh, ln, lp1, lps1, rd, mrd, fl,
            d1, d2, dn, natMax, ds, er, te, pad, err1, tcCap, ext1, R_keep0, F_rest0, ha, hb, hc,
            hd, he, hf, hg, hh, hi, hj, hk⟩
          exact ⟨lh, ln, lp1, lps1, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te, pad, err1,
            tcCap, ext1, R_keep0, F_rest0, ha, hb, hc, hg, hh, hi, hk, fun _ _ _ hm4 =>
              kw_exit_to_pin hEnvEd hd he hf hj hm4⟩))
  refine hΨm _ _ _ _ _ _ _ hDeqBoth fun ⟨res, ⟨⟩⟩ m3
    ⟨⟨H3, ext3, ex3, mvEnv3, td3, mvTc3, err3, hle2, hRun3, hCic2⟩, hPin3Fn⟩ => ?_
  obtain ⟨Re3, hRe3⟩ := kw_run_errCell hRun3; refine ⟨err3, Re3, hRe3, ?_⟩
  by_cases he3 : err3 ≠ 0#32
  · rw [ite_eq_left he3]; simp only [↓reduceIte]
    exact kw_run_dec_err hnd hRun3 fun _ m4 => hErr err3 m4 he3
  rw [ite_eq_right he3]
  by_cases hr : res = 0#32
  · subst hr; simp only [ne_eq, not_true_eq_false, decide_false, Bool.true_eq_false, ↓reduceIte]
    exact kw_run_dec_err hnd hRun3 fun _ m4 => hErr 3#32 m4 (by decide)
  simp only [ne_eq, hr, not_false_eq_true, decide_true, Bool.true_eq_false, ↓reduceIte]
  obtain ⟨hOwn3, hEsOwn3, hPin3⟩ := hPin3Fn hr
  obtain ⟨hExtCtx3, hExtSt3, hExtEs3⟩ := kw_run_exts_of_pin hEnvEd hRun3 hOwn3 hEsOwn3 hPin3
  refine v2Kissat_run_dec_step hnd hSlLen hRun3 hPin3 fun _ H4 m4 hle3 hPin4 hRun4 => ?_
  have hOwn4 := kw_run_own_of_exts hRun4 hExtCtx3 hExtSt3
  have hle04 := v2Kissat_mask_trans (v2Kissat_mask_trans hle1 hle2) hle3
  exact hOk H4 ext3 ex3 mvEnv3 td3 mvTc3 err3 m4 val' hle04 hOwn4 hExtEs3 hPin4 hRun4
    htrVal hwfVal huseVal fun us hlen hok =>
      let ⟨_, hHasVt, _⟩ := hAllVt us hlen hok
      let ⟨_, hBu', hDeq⟩ := hCic2 hr us hlen hok
      .defeq hBu' hDeq hHasVt

end

#assert_std3 v2Kissat_mask_le_on_twoZone
#assert_std3 v2Kissat_mask_trans
#assert_std3 v2Kissat_mask_reach
#assert_std3 v2Kissat_mask_liveCtor
#assert_std3 v2Kissat_mask_liveExpr
#assert_std3 v2Kissat_mask_liveLps
#assert_std3 v2Kissat_mask_liveCVal
#assert_std3 v2Kissat_run_dec_step
#assert_std3 v2Kissat_run_to_wf
#assert_std3 v2Kissat_edSlots_reach
#assert_std3 v2Kissat_run_to_storeConst0
#assert_std3 v2Kissat_checkName_local_sound
#assert_std3 v2Kissat_checkConstantVal_sound
#assert_std3 v2Kissat_checkValHasType_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeKissatWalk
