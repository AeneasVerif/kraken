/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5Tc4FuseHooks
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5Tc4FuseLoop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionTopBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverTopBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverRoDisj
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireGates
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 All-5 + 0-Obstruction TC4 Fusion — Shard 3b: Arch-Free Top Hub (`UnivV2All5Tc4FuseTop`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **`v2All5Tc4Fuse_checkSingleFileStd3_nonInd_fullCic_tc4Le_closed`** &
   **`v2All5Tc4Fuse_checkSingleFileStd3_nonInd_declContains_tc4Le_closed`**:
   upgrades MR 205's `v2TcTriad_checkSingleFileStd3_bound8_fullCic_closed` from obstructed
   `v2ModeVTc4EntrySound ro Ψ_tc` to MR 206's obstruction-free **`v2ModeVTc4EntrySoundLe ro Γ2`**
   over `lkSfV2SingleFileStd3NoMDataNoIndBound8Dom slabLen maxArena`, proving total memory safety
   + **`lkSfV2SingleFileStd3FullCicPost`** (REAL `SfBudAll3Ok` `HasTypeCastB` at `tcOkVal3` +
   `EnvModel boundedHierarchy8` + logical consistency + `DeclContains`) under LIVE Kissat Mode-V!
2. **`v2All5Tc4Fuse_checkSingleFileStd3_all5_tc4Le_indLeaf_closed`**:
   unified ALL-5-declaration-kinds arch-free `ArenaSpecLiftNoWrap` theorem over
   `lkSfV2SingleFileStd3NoMDataAll5FusedDom slabLen maxArena` (covering 100% of malformed streams,
   empty `[]`, ALL bound-8 non-inductive streams, ALL inductive-only streams, `[Eq, quotDecl]`,
   and mixed all-5 streams `[idProp, idPropThm, Nat]`!), executing LIVE Kissat Mode-V
   (`hooks = blk + 400#64 ≠ 0#64`); beyond standard arch-free wiring hypotheses, its ONLY
   remaining semantic/domain leaves are **`hTc4 : v2ModeVTc4EntrySoundLe ro Γ2`** and
   **`hIndExtract : v2IndObsAdAddIndLeaf`** (plus `hSlabFit`, `hArenaFit`)!
3. **`v2All5Tc4Fuse_archFree_zero_hyp_witness`** (compile-time MetaM-verified `raw & whnf
   isForall = false` + non-trivial conjuncts)!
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
    throwError "SingleFile.UnivV2All5Tc4FuseTop leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5Tc4FuseTop

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.AddDecl Env.AddDeclProofs Env.DeclCicBridge
open Env.QuotProofs (SpecMono lkCps)
open TypeChecker.Spec
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency
open Kernel KernelV2 SimpleInductV2 Wp Wp2 KissatWitness
open NativeBinCb NativeBinMulti NativeBinWpCore NativeBinWp
open FullWpCanon FullWpDecode FullWpBadHdr FullWpL1Check FullWpL1Env FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp UnivDecodeHelpersWp2
open UnivDecodeHelpersWp7 UnivDecodeHelpersWp8 UnivDecodeHelpersWp9
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcFullCicBase UnivTcFullCicCastEnv
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivV2AccelTcPlugRo (LkMpzAllocClosedOn)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken)
open UnivV2SimpleIndSafeTop (sfV2SimpleIndEnv)
open UnivV2Std3GateWpTop (LkDeclStd3GateOk)
open UnivV2DriverWpRo UnivV2DriverWpDeclStep
open UnivV2DriverWpLoop
open UnivV2DriverWpModeV UnivV2DriverWpTopBase UnivV2DriverWpTop
open UnivV2DriverBodyCloseChain
open UnivV2IndObsBase (v2ObsEnvPostMono v2ObsEnvAll v2ObsCodeSpecMono v2ObsCodeSpecAll)
open UnivV2CapstoneSoundStepBase (sfV2CapstoneDeclOutSpec sfV2CapstoneDeclOutSpec_has
  sfV2CapstoneDeclOutSpec_mono)
open UnivV2LoopInvAlignState UnivV2LoopInvAlignDecode UnivV2LoopAlignDecodeWpOps
open UnivV2LoopAlignDecodeWpFile UnivV2LoopAlignDecodeWp
open UnivV2LoopAlignPostLeavesBase
open UnivV2LoopAlignPostLeavesGuard UnivV2LoopAlignPostLeavesStd3 UnivV2LoopAlignPostLeavesNonInd
open UnivV2LoopAlignDriverBase UnivV2LoopAlignDriverLoopStepBase UnivV2LoopAlignDriverLoopStep
open UnivV2LoopAlignDriverLoop UnivV2LoopAlignDriverDom UnivV2LoopAlignDriverTopBase
open UnivV2LoopAlignDriverRoDisj (v2Drv_has_roDisj_of_pres v2Drv_foldFnEnv_post_mono)
open UnivV2LoopAlignDriverTop
open UnivV2QuotAndNonIndSoundDeclContains (SfStreamSoundDeclContainsCastB8
  SfBytesSoundDeclContainsCastB8 lkSfV2SingleFileStd3DeclContainsPost)
open UnivV2GrandFusionTopBase
open UnivV2GfNonIndClosePureStep (gfIdPropVal gfIdPropThmVal)
open UnivV2TcTriadCloseInv
open UnivV2TcTriadCloseWalk
open UnivV2Tc4DischargeMeta
open UnivV2Tc4DischargeMetaCr
open UnivV2Tc4DischargeInv
open UnivV2Tc4DischargeTop (v2Tc4Discharge_part1_zero_hyp_witness)
open UnivV2IndObsDriverWit
open UnivV2IndObsDriverStep (v2IndObsAdAddIndLeaf)
open UnivV2All5Tc4FuseWalk
open UnivV2All5Tc4FuseHooks
open UnivV2All5Tc4FuseLoop
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2AdTcEnv

/-! ## 0. Private Arena Driver Shell -/

private theorem ft_mk_out {slabPtr hitsPtr : BitVec 64} {slabLen : Nat}
    {bs : List UInt8} {rc : BitVec 64} {m' : Mem 64} {hits : BitVec 64} {Rh : Mem 64 → Prop}
    {PostB : List UInt8 → Prop}
    (hSnd : rc = 0#64 → PostB bs)
    (hm' : ((if hitsPtr = 0#64 then emp else cell64 hitsPtr hits) ⋆
      (if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp) ⋆ Rh) m') :
    ∃ outs : NativeOutputs,
      ArenaReadsOuts m' [(slabPtr, List.replicate slabLen 0), (hitsPtr, List.replicate 8 0)]
        (lkSfV2SingleFileStd3Abi slabLen).outs outs ∧
      (outs.size = 1 ∧ outs[0]!.length = 8 ∧ (rc = 0#64 → PostB bs)) := by
  have hCell : ∃ v Rh', (cell64 hitsPtr v ⋆ Rh') m' := by
    by_cases hh : hitsPtr = 0#64
    · rw [ite_eq_left hh, ite_eq_left hh] at hm'; exact ⟨0#64, _, by fperm hm'⟩
    · rw [ite_eq_right hh, ite_eq_right hh] at hm'; exact ⟨hits, _, by fperm hm'⟩
  obtain ⟨v, Rh', hmV⟩ := hCell
  have hld : m'.loadBytes hitsPtr 8 = some (Int.toBytes 8 v.toInt) := by
    have h0 := loadBytes_sep_At (a := hitsPtr) (bs := Int.toBytes 8 v.toInt)
      (by rw [Int.toBytes_length]; decide) hmV
    rwa [Int.toBytes_length] at h0
  exact ⟨#[Int.toBytes 8 v.toInt], ArenaReadsOuts.singleton (j := 1) (len := 8)
    (bs := Int.toBytes 8 v.toInt) (by simpa using hld), rfl, by simp [Int.toBytes_length], hSnd⟩

private theorem ft_init_arena_buf_inv
    {G_slab : List RegionEntry → Prop} {slabPtr filePtr ab : BitVec 64}
    {abCap : Nat} {bs : List UInt8} {regs3 : List RegionEntry}
    {F_keep0 : Mem 64 → Prop} {m4 : Mem 64}
    (hG_slab : ∀ r1 r2, SameRegionsGeom r1 r2 → G_slab r1 → G_slab r2)
    (hG3 : G_slab regs3)
    (hm4Full : ((cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
      lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32) ⋆
      (region (ab + 88#64) (abCap - 88) ⋆ MultiHeapInv slabPtr regs3
        (AllocMap.empty.insert ab abCap) ⋆ lkRtMetaMem slabPtr ⟨0#64, 0, 0, 0, 0, 0⟩ ⋆
        (bytes filePtr bs ⋆ F_keep0))) m4) :
    (lkV2NoMdGeomInv G_slab slabPtr (LkHeapMap.empty, AllocMap.empty.insert ab abCap) bagEmpty ⋆
      bytes filePtr bs ⋆ cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
      (FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
        0#32 0#32 ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆ F_keep0)) m4 := by
  have t0 := sep_mono (fun _ h => lkDecodeInv_of_single_raw h) (by fperm hm4Full :
    ((MultiHeapInv slabPtr regs3 (AllocMap.empty.insert ab abCap) ⋆
      lkRtMetaMem slabPtr ⟨0#64, 0, 0, 0, 0, 0⟩) ⋆
      ((bytes filePtr bs ⋆ F_keep0) ⋆ cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
       lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
       region (ab + 88#64) (abCap - 88))) m4)
  have t1 := lkDecodeInv_with_noMdGeom hG_slab t0 v2NoMdHeap_empty
    (by fperm hm4Full : (MultiHeapInv slabPtr regs3 (AllocMap.empty.insert ab abCap) ⋆ _) m4) hG3
  have hSl : region (ab + 88#64) (abCap - 88) = lkDecodeModel.rawSlack ab 88 abCap := rfl
  rw [hSl] at t1; unfold FullWpDecode.sfModeVSpecMem; unfold lkSfModeVSpecMem at t1; fperm t1

private theorem ft_decode_err_teardown
    {G_slab : List RegionEntry → Prop} {slabPtr filePtr ab : BitVec 64} {drc : BitVec 32}
    {abCap : Nat} {bs : List UInt8} {stE : DecodeSt} {exE : Bag}
    {F_keep0 : Mem 64 → Prop} {mE : Mem 64} {Q : Post [i64]}
    (hdrc : drc ≠ 0#32) (habE : lkDecodeModel.rawLive stE ab 88 abCap)
    (hmE : ((lkDecodeModelV2NoMdGeom G_slab).inv slabPtr stE (bagAdd exE bagEmpty) ⋆
      bytes filePtr bs ⋆ cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
      (FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
        0#32 0#32 ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆ F_keep0)) mE)
    (hEnd : ∀ rc' mEnd Rh, rc' ≠ 0#64 → (F_keep0 ⋆ Rh) mEnd → Q (rc', ()) mEnd) :
    lkCps c0MheapFreeSpec (slabPtr, ab, ())
      (fun () m6 => ∃ lk Rl, (cell64 (slabPtr + 1576#64) lk ⋆ Rl) m6 ∧
        lkCps lkRtDestroySpec (slabPtr, ()) (fun () m7 =>
          Q (if drc.setWidth 64 = 0#64 ∧ lk ≠ 0#64 then 13#64 else drc.setWidth 64, ()) m7) m6)
      mE := by
  have hmEDec := (lkV2NoMdGeomInv_to_decodeInv (rt := slabPtr) (st := stE)
    (roots := bagAdd exE bagEmpty) (m := mE)
    (R := bytes filePtr bs ⋆ cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
      FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
        0#32 0#32 ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆ F_keep0)
    (by dsimp only [lkDecodeModelV2NoMdGeom] at hmE; fperm hmE)).1
  have hdrc64 : drc.setWidth 64 ≠ 0#64 := fun h0 => hdrc (by
    apply BitVec.eq_of_toNat_eq; have h1 := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_setWidth] at h1
    have hlt : drc.toNat < 2 ^ 32 := drc.isLt
    rw [Nat.mod_eq_of_lt (by omega : drc.toNat < 2 ^ 64)] at h1; exact h1)
  exact lkSfV2FreeAbRtDestroy (rc := drc) (Q := Q) (F_keep := F_keep0)
    (R_drop := bytes filePtr bs) habE
    (by fperm [FullWpDecode.sfModeVSpecMem, lkSfModeVSpecMem, lkDecodeModel] hmEDec)
    fun lk mEnd Rh hmEnd => hEnd _ mEnd Rh (fun h0 => by
      by_cases hc : drc.setWidth 64 = 0#64 ∧ lk ≠ 0#64
      · rw [ite_eq_left hc] at h0; cases h0
      · rw [ite_eq_right hc] at h0; exact absurd h0 hdrc64) hmEnd

private theorem ft_adPost_has_single_file_std3_declOut
    {G : List RegionEntry → Prop}
    (hG : ∀ r1 r2, SameRegionsGeom r1 r2 → G r1 → G r2) (S_dom : BitVec 64 → Prop)
    (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ0)
    (hStInit : Γ0.Has "lk_tc_state_init" lkTcStateInitExtSpec)
    (hStDest : Γ0.Has "lk_tc_state_destroy" lkTcStateDestroyExtSpec)
    (hHkInit : Γ0.Has "lk_cpp0_accel_hooks_init" lkCpp0AccelHooksInitSpec)
    (hM0 : v2ObsEnvPostMono Γ0)
    (hPresΓ0 : ∀ g a b xs m P E, m.inter ro.mem = ∅ → Γ0 g a b xs m P E →
      Γ0 g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E) :
    let Γfin := foldFnEnv ro Ψ Γ0 lkSfV2AdPostFns
    let S_decl := sfV2CapstoneDeclOutSpec ro Ψ Γ0
    let S_declsH := lkSfCheckDeclsHooksSpec (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec)
      c0MheapFreeSpec (lkSfV2RoDisjSpec ro.mem lkTcStateInitExtSpec)
      lkTcStateDestroyExtSpec S_decl
    let S_file := lkSfCheckFileFromEmptySpec (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec)
      c0MheapFreeSpec (lkSfV2RoDisjSpec ro.mem sfEnvInitSpec) lkEnvDestroyExtSpec S_declsH
    let S_modeV := lkSfV2CheckFileModeVWithJitSpec ro
      (lkSfV2NativeBinTablePtrRoSpec ro) (lkSfV2NativeBinTableCountRoSpec ro)
      (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) c0MheapFreeSpec
      (lkSfV2RoDisjSpec ro.mem lkTcStateInitExtSpec) lkTcStateDestroyExtSpec
      (lkSfV2RoDisjSpec ro.mem lkCpp0AccelHooksInitSpec) S_file
    let S_run := lkSfV2RunArenaDecodedSpec ro
      (dtDomPresSpec S_dom (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec)) c0MheapFreeSpec
      (dtDomPresSpec S_dom (lkSfV2RoDisjSpec ro.mem
        (univDecodeFileNo13Spec (lkDecodeModelV2NoMdGeom G))))
      (dtDomPresSpec S_dom (lkSfV2RoDisjSpec ro.mem
        (univDecodeModeVBlobRoNo13Spec ro (lkDecodeModelV2NoMdGeom G))))
      S_modeV S_file v2FreeModeVSpecSpec v2FreeObjArraySpec
    let S_runShort := lkSfV2RunArenaDecodedSpec ro
      (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) c0MheapFreeSpec sfDecodeFileShortSpec
      (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
      (fun _ _ _ _ => False) (fun _ _ _ _ => False)
    let S_arena := lkSfCheckArenaNativeSpec
      (dtDomPresSpec S_dom (lkSfV2RoDisjSpec ro.mem lkRtInitSpec))
      (dtDomPresSpec S_dom (lkSfV2RoDisjSpec ro.mem lkRtAddRegionSpec))
      S_run lkRtDestroySpec
    let S_arenaShort := lkSfCheckArenaNativeSpec
      (lkSfV2RoDisjSpec ro.mem lkRtInitSpec) (lkSfV2RoDisjSpec ro.mem lkRtAddRegionSpec)
      S_runShort lkRtDestroySpec
    Γfin.Has "lk_sf_v2_check_single_file_std3"
      (lkSfV2CheckSingleFileStd3Spec
        (lkSfV2BuiltinMvLenRoSpec ro) (lkSfV2BuiltinMvPtrRoSpec ro) S_arena) ∧
    Γfin.Has "lk_sf_v2_check_single_file_std3"
      (lkSfV2CheckSingleFileStd3Spec
        (lkSfV2BuiltinMvLenRoSpec ro) (lkSfV2BuiltinMvPtrRoSpec ro) S_arenaShort) := by
  intro Γfin S_decl S_declsH S_file S_modeV S_run S_runShort S_arena S_arenaShort
  have hndRt := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hL1RoHas : ∀ {g as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod ro).Has g S → Γ0.Has g S :=
    fun h xs m Q X hs => hL1Ro _ _ _ xs m Q X (h xs m Q X hs)
  have hFree := hL1RoHas (FullWpBadHdr.sfCanonΓL1_has_mheap_free ro hndRt)
  have hEnvInitRo := hL1RoHas (UnivV2CapstoneWireGates.sfCanonΓL1_has_roDisj_of_has ro
    (FullWpL1Check.sfCanonΓL1_has_env_init ro hndRt))
  have hStInitRo : Γ0.Has "lk_tc_state_init" (lkSfV2RoDisjSpec ro.mem lkTcStateInitExtSpec) :=
    v2Drv_has_roDisj_of_pres hPresΓ0 (fun g a b xs m P Q E h hImp => hM0 g a b xs m P Q E hImp h)
      hStInit
  have hHkInitRo : Γ0.Has "lk_cpp0_accel_hooks_init"
      (lkSfV2RoDisjSpec ro.mem lkCpp0AccelHooksInitSpec) :=
    v2Drv_has_roDisj_of_pres hPresΓ0 (fun g a b xs m P Q E h hImp => hM0 g a b xs m P Q E hImp h)
      hHkInit
  have hEnvDest := hL1RoHas (UnivArenaDriverWpExt.sfCanonΓL1_has_env_destroy_ext ro hndRt)
  have hRtInit := hL1RoHas (UnivV2CapstoneWireGates.sfCanonΓL1_has_roDisj_of_has ro
    (FullWpBadHdr.sfCanonΓL1_has_rt_init ro hndRt))
  have hRtInitDom := hL1RoHas (dt_sfCanonΓL1_has_domPres ro S_dom
    (UnivV2CapstoneWireGates.sfCanonΓL1_has_roDisj_of_has ro
      (FullWpBadHdr.sfCanonΓL1_has_rt_init ro hndRt)))
  have hAddReg := hL1RoHas (UnivV2CapstoneWireGates.sfCanonΓL1_has_roDisj_of_has ro
    (FullWpBadHdr.sfCanonΓL1_has_rt_add_region ro hndRt))
  have hAddRegDom := hL1RoHas (dt_sfCanonΓL1_has_domPres ro S_dom
    (UnivV2CapstoneWireGates.sfCanonΓL1_has_roDisj_of_has ro
      (FullWpBadHdr.sfCanonΓL1_has_rt_add_region ro hndRt)))
  have hRtDest := hL1RoHas (FullWpBadHdr.sfCanonΓL1_has_rt_destroy ro hndRt)
  have hMalRo := hL1RoHas (UnivV2CapstoneWireGates.sfCanonΓL1_has_roDisj_of_has ro
    (FullWpBadHdr.sfCanonΓL1_has_mheap_malloc ro hndRt))
  have hMalRoDom := hL1RoHas (dt_sfCanonΓL1_has_domPres ro S_dom
    (UnivV2CapstoneWireGates.sfCanonΓL1_has_roDisj_of_has ro
      (FullWpBadHdr.sfCanonΓL1_has_mheap_malloc ro hndRt)))
  have hDecFile := hL1RoHas (dt_sfCanonΓL1_has_domPres ro S_dom
    (sfCanonΓL1_has_decode_file_roDisj_v2NoMdGeom hG ro hndRt))
  have hDecShort := hL1RoHas (FullWpBadHdr.sfCanonΓL1_has_decode_file_short ro hndRt)
  have hDecMv := hL1RoHas (dt_sfCanonΓL1_has_domPres ro S_dom
    (sfCanonΓL1_has_decode_mode_v_blob_ro_v2NoMdGeom hG ro hndRt))
  have hFreeMv := hL1RoHas (sfCanonΓL1_has_v2_free_mode_v_spec ro hndRt)
  have hFreeArr := hL1RoHas (sfCanonΓL1_has_v2_free_obj_array ro hndRt)
  have hDeclAt : (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclsHooks).Has "lk_sf_v2_check_decl_hooks"
      S_decl := sfV2CapstoneDeclOutSpec_has ro Ψ Γ0
  have hDeclM : SpecMono S_decl := sfV2CapstoneDeclOutSpec_mono ro Ψ hxb
  have hMalRoM := lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2
  have hStInitRoM := lkSfV2RoDisjSpec_mono ro.mem lkTcStateInitExtSpec_mono
  have hEnvInitRoM := lkSfV2RoDisjSpec_mono ro.mem sfEnvInitSpec_mono_d2
  have hHkInitRoM := lkSfV2RoDisjSpec_mono ro.mem lkCpp0AccelHooksInitSpec_mono_m
  have hDeclsM := lkSfCheckDeclsHooksSpec_mono hMalRoM c0MheapFreeSpec_mono_d2
    hStInitRoM lkTcStateDestroyExtSpec_mono hDeclM
  have hFileM := lkSfCheckFileFromEmptySpec_mono hMalRoM c0MheapFreeSpec_mono_d2
    hEnvInitRoM lkEnvDestroyExtSpec_mono hDeclsM
  have hTblPtrM : SpecMono (lkSfV2NativeBinTablePtrRoSpec ro) := by
    rintro ⟨⟩ m Q1 Q2 _ _ ⟨p, hp, hq⟩ hi; exact ⟨p, hp, hi _ _ hq⟩
  have hTblCntM : SpecMono (lkSfV2NativeBinTableCountRoSpec ro) := by
    rintro ⟨⟩ m Q1 Q2 _ _ ⟨p, n, hp, hl, hq⟩ hi; exact ⟨p, n, hp, hl, hi _ _ hq⟩
  have hMvLenM : SpecMono (lkSfV2BuiltinMvLenRoSpec ro) := by
    rintro ⟨⟩ m Q1 Q2 _ _ ⟨p, n, hp, hl, hq⟩ hi; exact ⟨p, n, hp, hl, hi _ _ hq⟩
  have hMvPtrM : SpecMono (lkSfV2BuiltinMvPtrRoSpec ro) := by
    rintro ⟨⟩ m Q1 Q2 _ _ ⟨p, hp, hq⟩ hi; exact ⟨p, hp, hi _ _ hq⟩
  have hMvM := @lkSfV2CheckFileModeVWithJitSpec_mono ro _ _ _ _ _ _ _ _ hTblPtrM hTblCntM
    hMalRoM c0MheapFreeSpec_mono_d2 hStInitRoM lkTcStateDestroyExtSpec_mono hHkInitRoM hFileM
  have hMalDomM := dtDomPresSpec_mono S_dom (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2)
  have hDecFM : SpecMono (dtDomPresSpec S_dom (lkSfV2RoDisjSpec ro.mem
      (univDecodeFileNo13Spec (lkDecodeModelV2NoMdGeom G)))) :=
    dtDomPresSpec_mono S_dom (lkSfV2RoDisjSpec_mono ro.mem fun xs m Q1 Q2 X1 X2 h hi =>
      univDecodeFileNo13Spec_mono (lkDecodeModelV2NoMdGeom G) xs m Q1 Q2 X1 X2 h hi)
  have hDecMvM : SpecMono (dtDomPresSpec S_dom (lkSfV2RoDisjSpec ro.mem
      (univDecodeModeVBlobRoNo13Spec ro (lkDecodeModelV2NoMdGeom G)))) :=
    dtDomPresSpec_mono S_dom (lkSfV2RoDisjSpec_mono ro.mem fun xs m Q1 Q2 X1 X2 h hi =>
      univDecodeModeVBlobRoNo13Spec_mono ro (lkDecodeModelV2NoMdGeom G) xs m Q1 Q2 X1 X2 h hi)
  have hShM : SpecMono sfDecodeFileShortSpec :=
    fun _ _ _ _ _ _ h hi => sfDecodeFileShortSpec_mono _ _ _ _ _ _ h hi
  have hRunM := lkSfV2RunArenaDecodedSpec_mono (ro := ro)
    hMalDomM c0MheapFreeSpec_mono_d2 hDecFM hDecMvM hMvM hFileM
    v2FreeModeVSpecSpec_mono v2FreeObjArraySpec_mono
  have hRunSM := lkSfV2RunArenaDecodedSpec_mono (ro := ro)
    (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2) c0MheapFreeSpec_mono_d2 hShM
    (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ _ _ h _ => False.elim h)
    (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ _ _ h _ => False.elim h)
    (fun _ _ _ _ _ _ h _ => False.elim h)
  have hRtInitDomM := dtDomPresSpec_mono S_dom (lkSfV2RoDisjSpec_mono ro.mem lkRtInitSpec_mono_d2)
  have hAddRegDomM := dtDomPresSpec_mono S_dom
    (lkSfV2RoDisjSpec_mono ro.mem lkRtAddRegionSpec_mono_d2)
  have hArMono : ∀ {SI : Spec [i64] []} {SA : Spec [i64, i64, i64] [i64]}
      {SR : Spec [i64, i64, i64, i64, i64] [i64]} {SD : Spec [i64] []},
      SpecMono SI → SpecMono SA → SpecMono SR → SpecMono SD →
      SpecMono (lkSfCheckArenaNativeSpec SI SA SR SD) := by
    intro SI SA SR SD hI hA hR hD
    rintro ⟨rt, sl, fp, fl, mp, oh, ⟨⟩⟩ m Q1 Q2 _ _ h hi
    dsimp only [lkSfCheckArenaNativeSpec] at h ⊢
    have hWr : ∀ {k1 k2 : Mem 64 → Prop},
        sfWriteOptU64 oh 0#64 m k1 → (∀ m', k1 m' → k2 m') → sfWriteOptU64 oh 0#64 m k2 := by
      intro k1 k2 h1 h2; dsimp only [sfWriteOptU64] at h1 ⊢
      by_cases h0 : oh = 0#64
      · rw [ite_eq_left h0] at h1 ⊢; exact h2 _ h1
      · rw [ite_eq_right h0] at h1 ⊢; rcases h1 with ⟨v, R, hm, hk⟩
        exact ⟨v, R, hm, fun m' hm' => h2 _ (hk m' hm')⟩
    refine hWr h fun m1 h1 => ?_
    by_cases hb : rt = 0#64 ∨ sl.ult 4096#64 = true
    · rw [ite_eq_left hb] at h1 ⊢; exact hi _ _ h1
    rw [ite_eq_right hb] at h1 ⊢
    refine hI _ _ _ _ _ _ h1 fun () m2 h2 => hA _ _ _ _ _ _ h2 fun ⟨ok, ⟨⟩⟩ m3 h3 => ?_
    dsimp only at h3 ⊢
    by_cases ho : ok = 0#64
    · rw [ite_eq_left ho] at h3 ⊢; exact hD _ _ _ _ _ _ h3 fun () _ => hi _ _
    rw [ite_eq_right ho] at h3 ⊢
    refine hR _ _ _ _ _ _ h3 fun ⟨rc, ⟨⟩⟩ m4 ⟨lk, Rl, hm4, h4⟩ =>
      ⟨lk, Rl, hm4, hD _ _ _ _ _ _ h4 fun () _ => hi _ _⟩
  have hArM := hArMono hRtInitDomM hAddRegDomM hRunM lkRtDestroySpec_mono_d2
  have hArSM := hArMono
    (lkSfV2RoDisjSpec_mono ro.mem lkRtInitSpec_mono_d2)
    (lkSfV2RoDisjSpec_mono ro.mem lkRtAddRegionSpec_mono_d2) hRunSM lkRtDestroySpec_mono_d2
  have hStdM := lkSfV2CheckSingleFileStd3Spec_mono hMvLenM hMvPtrM hArM
  have hStdSM := lkSfV2CheckSingleFileStd3Spec_mono hMvLenM hMvPtrM hArSM
  have hExtSelf : ∀ {Γ : Env} {f : Fn} {S : Spec f.as f.rs}, SpecMono S →
      (∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
        Func.wpRoInd ro Γ Ψ f.body xs m Q (fun _ _ _ _ => False)) →
      (extendFnEnv ro Ψ Γ f).Has f.name S := fun {_ f _} hM hwp xs m Q X hs => by
    dsimp only [extendFnEnv]; rw [ite_eq_left rfl]
    exact ⟨rfl, rfl, wpRoInd_mono (fun _ _ hq => hq) (fun _ _ _ _ h => False.elim h) _ _
      (hwp xs m Q (hM xs m Q Q X (fun _ _ _ _ => False) hs fun _ _ hq => hq))⟩
  have hFoldPrev : ∀ {Γ : Env} {fs : List Fn} {g : Sym} {as bs : List Ty} {S : Spec as bs},
      EnvXFree Γ → Γ.Has g S → g ∉ fs.map Fn.name → (foldFnEnv ro Ψ Γ fs).Has g S := by
    intro Γ fs g as bs S hxf hG hnin
    induction fs generalizing Γ with
    | nil => exact fun xs m Q X hs => hxf _ _ _ _ _ _ _ _ (hG xs m Q X hs)
    | cons f fs ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hnin
      exact ih (extendFnEnv_xFree ro Ψ Γ f)
        (fun xs m Q X hs => by
          dsimp only [extendFnEnv]; rw [ite_eq_right hnin.1]
          exact hxf _ _ _ _ _ _ _ _ (hG xs m Q X hs)) hnin.2
  have hPreNot : ∀ {pre suf : List Fn}, lkSfV2AdPostFns = pre ++ suf →
      ∀ {g : Sym} {as bs : List Ty} {S : Spec as bs}, Γ0.Has g S →
      g ∉ lkSfV2AdPostFns.map Fn.name → (foldFnEnv ro Ψ Γ0 pre).Has g S := by
    intro pre suf hSp g as bs S hG hN
    exact hFoldPrev hxb hG fun hm =>
      hN (by rw [hSp, List.map_append]; exact List.mem_append_left _ hm)
  let pFE := lkSfV2AdPostPreDeclsHooks ++ [lk_sf_v2_check_decls_hooks, lk_sf_v2_check_decls]
  let pMV := pFE ++
    [lk_sf_v2_check_file_from_empty, lk_sf_v2_check_decls_native, lk_sf_v2_check_file_native]
  let pRA := pMV ++ [lk_sf_v2_check_file_mode_v_with_jit, lk_sf_v2_check_file_mode_v]
  let pAr := pRA ++ [lk_sf_v2_run_arena_decoded]
  let pS3 := pAr ++ [lk_sf_v2_check_arena_native]
  have hSp1 : lkSfV2AdPostFns = lkSfV2AdPostPreDeclsHooks ++ lkSfV2EntrySrc_fns.drop 3 := by
    dsimp only [lkSfV2AdPostFns, lkSfV2AdPostPreDeclsHooks, lkSfV2EntrySrc_fns, List.drop]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hSp2 : lkSfV2AdPostFns = pFE ++ lkSfV2EntrySrc_fns.drop 5 := by
    dsimp only [lkSfV2AdPostFns, pFE, lkSfV2AdPostPreDeclsHooks, lkSfV2EntrySrc_fns, List.drop]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hSp3 : lkSfV2AdPostFns = pMV ++ lkSfV2EntrySrc_fns.drop 8 := by
    dsimp only [lkSfV2AdPostFns, pMV, pFE, lkSfV2AdPostPreDeclsHooks, lkSfV2EntrySrc_fns, List.drop]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hSp4 : lkSfV2AdPostFns = pRA ++ lkSfV2EntrySrc_fns.drop 10 := by
    dsimp only [lkSfV2AdPostFns, pRA, pMV, pFE, lkSfV2AdPostPreDeclsHooks, lkSfV2EntrySrc_fns,
      List.drop]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hSp5 : lkSfV2AdPostFns = pAr ++ lkSfV2EntrySrc_fns.drop 11 := by
    dsimp only [lkSfV2AdPostFns, pAr, pRA, pMV, pFE, lkSfV2AdPostPreDeclsHooks, lkSfV2EntrySrc_fns,
      List.drop]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hSp6 : lkSfV2AdPostFns = pS3 ++ [lk_sf_v2_check_single_file_std3] := by
    dsimp only [lkSfV2AdPostFns, pS3, pAr, pRA, pMV, pFE, lkSfV2AdPostPreDeclsHooks,
      lkSfV2EntrySrc_fns]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hPicIn : ∀ (pre : List Fn) (f : Fn) (suf : List Fn) {S : Spec f.as f.rs},
      f.name ∉ suf.map Fn.name → SpecMono S →
      (∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
        Func.wpRoInd ro (foldFnEnv ro Ψ Γ0 pre) Ψ f.body xs m Q (fun _ _ _ _ => False)) →
      (foldFnEnv ro Ψ Γ0 (pre ++ f :: suf)).Has f.name S := fun pre f suf {_} hns hM hwp => by
    rw [foldFnEnv_append ro Ψ hxb]; dsimp only [foldFnEnv]
    exact hFoldPrev (extendFnEnv_xFree _ _ _ _) (hExtSelf hM hwp) hns
  have hDecls1 : (foldFnEnv ro Ψ Γ0 pFE).Has "lk_sf_v2_check_decls_hooks" S_declsH := by
    dsimp only [pFE]; rw [foldFnEnv_append ro Ψ hxb]
    refine hFoldPrev (fs := [lk_sf_v2_check_decls]) (extendFnEnv_xFree _ _ _ _) ?_ (by decide)
    exact hExtSelf hDeclsM fun xs m Q hs =>
      lk_sf_v2_check_decls_hooks_wp ro _ Ψ hMalRoM c0MheapFreeSpec_mono_d2
        hStInitRoM lkTcStateDestroyExtSpec_mono hDeclM
        (hPreNot hSp1 hMalRo (by decide)) (hPreNot hSp1 hFree (by decide))
        (hPreNot hSp1 hStInitRo (by decide)) (hPreNot hSp1 hStDest (by decide)) hDeclAt xs m Q _ hs
  have hFile2 : (foldFnEnv ro Ψ Γ0 pMV).Has "lk_sf_v2_check_file_from_empty" S_file := by
    dsimp only [pMV]; rw [foldFnEnv_append ro Ψ hxb]
    refine hFoldPrev (fs := [lk_sf_v2_check_decls_native, lk_sf_v2_check_file_native])
      (extendFnEnv_xFree _ _ _ _) ?_ (by decide)
    exact hExtSelf hFileM fun xs m Q hs =>
      lk_sf_v2_check_file_from_empty_wp ro _ Ψ hMalRoM c0MheapFreeSpec_mono_d2
        hEnvInitRoM lkEnvDestroyExtSpec_mono hDeclsM
        (hPreNot hSp2 hMalRo (by decide)) (hPreNot hSp2 hFree (by decide))
        (hPreNot hSp2 hEnvInitRo (by decide)) (hPreNot hSp2 hEnvDest (by decide)) hDecls1
        xs m Q _ hs
  let pRo0 := lkAddDecl_fns ++ lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns
  have hTblPtr2 : (foldFnEnv ro Ψ Γ0 pMV).Has "lk_sf_v2_native_bin_table_ptr"
      (lkSfV2NativeBinTablePtrRoSpec ro) := by
    let suf := [lk_sf_v2_native_bin_table_count, lk_sf_v2_builtin_mv_ptr,
      lk_sf_v2_builtin_mv_len] ++ lkSfV2Std3Src_fns ++ lkSfV2EntrySrc_fns.take 8
    have hSp : pMV = pRo0 ++ lk_sf_v2_native_bin_table_ptr :: suf := by
      dsimp only [pMV, pFE, lkSfV2AdPostPreDeclsHooks, pRo0, suf, lkSfV2NbRoAccessor_fns,
        lkSfV2EntrySrc_fns, List.take]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hSp]
    exact hPicIn _ _ _ (by decide) hTblPtrM
      (fun xs m Q hs => lk_sf_v2_native_bin_table_ptr_wpRoInd ro _ _ xs m Q _ hs)
  have hTblCnt2 : (foldFnEnv ro Ψ Γ0 pMV).Has "lk_sf_v2_native_bin_table_count"
      (lkSfV2NativeBinTableCountRoSpec ro) := by
    let suf := [lk_sf_v2_builtin_mv_ptr, lk_sf_v2_builtin_mv_len] ++
      lkSfV2Std3Src_fns ++ lkSfV2EntrySrc_fns.take 8
    have hSp : pMV = (pRo0 ++ [lk_sf_v2_native_bin_table_ptr]) ++
        lk_sf_v2_native_bin_table_count :: suf := by
      dsimp only [pMV, pFE, lkSfV2AdPostPreDeclsHooks, pRo0, suf, lkSfV2NbRoAccessor_fns,
        lkSfV2EntrySrc_fns, List.take]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hSp]
    exact hPicIn _ _ _ (by decide) hTblCntM
      (fun xs m Q hs => lk_sf_v2_native_bin_table_count_wpRoInd ro _ _ xs m Q _ hs)
  have hMv3 : (foldFnEnv ro Ψ Γ0 pRA).Has "lk_sf_v2_check_file_mode_v_with_jit" S_modeV := by
    dsimp only [pRA]; rw [foldFnEnv_append ro Ψ hxb]
    refine hFoldPrev (fs := [lk_sf_v2_check_file_mode_v]) (extendFnEnv_xFree _ _ _ _) ?_ (by decide)
    exact hExtSelf hMvM fun xs m Q hs =>
      lk_sf_v2_check_file_mode_v_with_jit_wp ro _ Ψ hTblPtrM hTblCntM
        hMalRoM c0MheapFreeSpec_mono_d2 hStInitRoM
        lkTcStateDestroyExtSpec_mono hHkInitRoM hFileM
        hTblPtr2 hTblCnt2 (hPreNot hSp3 hMalRo (by decide)) (hPreNot hSp3 hFree (by decide))
        (hPreNot hSp3 hStInitRo (by decide)) (hPreNot hSp3 hStDest (by decide))
        (hPreNot hSp3 hHkInitRo (by decide)) hFile2 xs m Q _ hs
  have hFile3 : (foldFnEnv ro Ψ Γ0 pRA).Has "lk_sf_v2_check_file_from_empty" S_file := by
    dsimp only [pRA]; rw [foldFnEnv_append ro Ψ hxb]
    exact hFoldPrev (foldFnEnv_xFree _ _ _ _) hFile2 (by decide)
  have hRun4 : (foldFnEnv ro Ψ Γ0 pAr).Has "lk_sf_v2_run_arena_decoded" S_run := by
    dsimp only [pAr]; rw [foldFnEnv_append ro Ψ hxb]
    exact hExtSelf hRunM fun xs m Q hs =>
      lk_sf_v2_run_arena_decoded_wp ro _ Ψ hMalDomM c0MheapFreeSpec_mono_d2 hDecFM hDecMvM hMvM
        hFileM v2FreeModeVSpecSpec_mono v2FreeObjArraySpec_mono
        (hPreNot hSp4 hMalRoDom (by decide)) (hPreNot hSp4 hFree (by decide))
        (hPreNot hSp4 hDecFile (by decide)) (hPreNot hSp4 hDecMv (by decide))
        hMv3 hFile3 (hPreNot hSp4 hFreeMv (by decide)) (hPreNot hSp4 hFreeArr (by decide))
        xs m Q _ hs
  have hRun4S : (foldFnEnv ro Ψ Γ0 pAr).Has "lk_sf_v2_run_arena_decoded" S_runShort := by
    dsimp only [pAr]; rw [foldFnEnv_append ro Ψ hxb]
    exact hExtSelf hRunSM fun xs m Q hs =>
      lk_sf_v2_run_arena_decoded_wp ro _ Ψ (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2)
        c0MheapFreeSpec_mono_d2 hShM (fun _ _ _ _ _ _ h _ => False.elim h)
        (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ _ _ h _ => False.elim h)
        (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ _ _ h _ => False.elim h)
        (hPreNot hSp4 hMalRo (by decide)) (hPreNot hSp4 hFree (by decide))
        (hPreNot hSp4 hDecShort (by decide)) (fun _ _ _ _ h => False.elim h)
        (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
        (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h) xs m Q _ hs
  have hAr5 : (foldFnEnv ro Ψ Γ0 pS3).Has "lk_sf_v2_check_arena_native" S_arena := by
    dsimp only [pS3]; rw [foldFnEnv_append ro Ψ hxb]
    exact hExtSelf hArM fun xs m Q hs =>
      lk_sf_v2_check_arena_native_wp ro _ Ψ hRtInitDomM hAddRegDomM hRunM lkRtDestroySpec_mono_d2
        (hPreNot hSp5 hRtInitDom (by decide)) (hPreNot hSp5 hAddRegDom (by decide)) hRun4
        (hPreNot hSp5 hRtDest (by decide)) xs m Q _ hs
  have hAr5S : (foldFnEnv ro Ψ Γ0 pS3).Has "lk_sf_v2_check_arena_native" S_arenaShort := by
    dsimp only [pS3]; rw [foldFnEnv_append ro Ψ hxb]
    exact hExtSelf hArSM fun xs m Q hs =>
      lk_sf_v2_check_arena_native_wp ro _ Ψ
        (lkSfV2RoDisjSpec_mono ro.mem lkRtInitSpec_mono_d2)
        (lkSfV2RoDisjSpec_mono ro.mem lkRtAddRegionSpec_mono_d2) hRunSM lkRtDestroySpec_mono_d2
        (hPreNot hSp5 hRtInit (by decide)) (hPreNot hSp5 hAddReg (by decide)) hRun4S
        (hPreNot hSp5 hRtDest (by decide)) xs m Q _ hs
  have hMvPtr5 : (foldFnEnv ro Ψ Γ0 pS3).Has "lk_sf_v2_builtin_mv_ptr"
      (lkSfV2BuiltinMvPtrRoSpec ro) := by
    let suf := [lk_sf_v2_builtin_mv_len] ++ lkSfV2Std3Src_fns ++ lkSfV2EntrySrc_fns.take 12
    have hSp : pS3 = (pRo0 ++ [lk_sf_v2_native_bin_table_ptr, lk_sf_v2_native_bin_table_count]) ++
        lk_sf_v2_builtin_mv_ptr :: suf := by
      dsimp only [pS3, pAr, pRA, pMV, pFE, lkSfV2AdPostPreDeclsHooks, pRo0, suf,
        lkSfV2NbRoAccessor_fns, lkSfV2EntrySrc_fns, List.take]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hSp]
    exact hPicIn _ _ _ (by decide) hMvPtrM
      (fun xs m Q hs => lk_sf_v2_builtin_mv_ptr_wpRoInd ro _ _ xs m Q _ hs)
  have hMvLen5 : (foldFnEnv ro Ψ Γ0 pS3).Has "lk_sf_v2_builtin_mv_len"
      (lkSfV2BuiltinMvLenRoSpec ro) := by
    let suf := lkSfV2Std3Src_fns ++ lkSfV2EntrySrc_fns.take 12
    have hSp : pS3 = (pRo0 ++ [lk_sf_v2_native_bin_table_ptr, lk_sf_v2_native_bin_table_count,
          lk_sf_v2_builtin_mv_ptr]) ++ lk_sf_v2_builtin_mv_len :: suf := by
      dsimp only [pS3, pAr, pRA, pMV, pFE, lkSfV2AdPostPreDeclsHooks, pRo0, suf,
        lkSfV2NbRoAccessor_fns, lkSfV2EntrySrc_fns, List.take]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hSp]
    exact hPicIn _ _ _ (by decide) hMvLenM
      (fun xs m Q hs => lk_sf_v2_builtin_mv_len_wpRoInd ro _ _ xs m Q _ hs)
  constructor
  · dsimp only [Γfin]; rw [hSp6, foldFnEnv_append ro Ψ hxb]
    exact hExtSelf hStdM fun xs m Q hs =>
      lk_sf_v2_check_single_file_std3_wp ro _ Ψ hMvLenM hMvPtrM hArM hMvLen5 hMvPtr5 hAr5
        xs m Q _ hs
  · dsimp only [Γfin]; rw [hSp6, foldFnEnv_append ro Ψ hxb]
    exact hExtSelf hStdSM fun xs m Q hs =>
      lk_sf_v2_check_single_file_std3_wp ro _ Ψ hMvLenM hMvPtrM hArSM hMvLen5 hMvPtr5 hAr5S
        xs m Q _ hs

private theorem ft_null_file_branch
    {slabPtr hitsPtr mvPtr mvLenPtr : BitVec 64} {slabLen : Nat}
    {ro : RoState} {bs : List UInt8} {m0 : Mem 64} {PostB : List UInt8 → Prop}
    {Q_out : Post [i64]}
    (hSlabFit : slabLen < 2 ^ 64)
    (hdisj0 : m0.inter ro.mem = ∅)
    (hMvAddr : ro.addr "lk_sf_v2_builtin_mv_bytes" = some mvPtr)
    (hMvLenAddr : ro.addr "lk_sf_v2_builtin_mv_len_val" = some mvLenPtr)
    (hMvLenLd : loadVal (roLoadMem ro.mem m0) i64 mvLenPtr = some 2018#64)
    (hReg : (bytes 0#64 bs ⋆ region slabPtr slabLen ⋆ cell64 hitsPtr 0#64) m0)
    (hMkOut : ∀ (rc : BitVec 64) (m' : Mem 64) (hits : BitVec 64) (Rh : Mem 64 → Prop),
      (rc = 0#64 → PostB bs) →
      ((if hitsPtr = 0#64 then emp else cell64 hitsPtr hits) ⋆
       (if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp) ⋆ Rh) m' →
      Q_out (rc, ()) m') :
    lkSfV2CheckSingleFileStd3Spec (lkSfV2BuiltinMvLenRoSpec ro) (lkSfV2BuiltinMvPtrRoSpec ro)
      (lkSfCheckArenaNativeSpec
        (lkSfV2RoDisjSpec ro.mem lkRtInitSpec) (lkSfV2RoDisjSpec ro.mem lkRtAddRegionSpec)
        (lkSfV2RunArenaDecodedSpec ro (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec)
          c0MheapFreeSpec sfDecodeFileShortSpec (fun _ _ _ _ => False) (fun _ _ _ _ => False)
          (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False))
        lkRtDestroySpec)
      (slabPtr, BitVec.ofNat 64 slabLen, 0#64, BitVec.ofNat 64 bs.length, hitsPtr, ()) m0
      Q_out (fun _ _ _ _ => False) := by
  have hSlabTn : (BitVec.ofNat 64 slabLen).toNat = slabLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSlabFit]
  dsimp only [lkSfV2CheckSingleFileStd3Spec, lkCps, TypeChecker.EngineWpState.lkCps,
    lkSfV2BuiltinMvLenRoSpec, lkSfV2BuiltinMvPtrRoSpec]
  refine ⟨mvLenPtr, 2018#64, hMvLenAddr, hMvLenLd, ?_⟩
  rw [ite_eq_left (by decide : (2018#64 : BitVec 64) ≠ 0#64)]; refine ⟨mvPtr, hMvAddr, ?_⟩
  have hmNull : (emp ⋆ region slabPtr (BitVec.ofNat 64 slabLen).toNat ⋆
      (if hitsPtr = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) ⋆
      (bytes 0#64 bs ⋆ if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp)) m0 := by
    rw [hSlabTn, emp_sep]; by_cases hh : hitsPtr = 0#64
    · rw [ite_eq_left hh, ite_eq_left hh]; fperm hReg
    · rw [ite_eq_right hh, ite_eq_right hh]
      have h1 := sep_mono (P := cell64 hitsPtr 0#64)
        (P' := fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) (fun _ hc => ⟨0#64, hc⟩)
        (by fperm hReg)
      fperm h1
  refine lkSfV2ArenaStage1RoDisj hdisj0 hmNull
    (fun rc64 _ Rh hrc hm' => hMkOut rc64 _ 0#64 (bytes 0#64 bs ⋆ Rh)
      (fun h => absurd h hrc) (by fperm hm'))
    fun ab abCap st0 m4 _ habNe hge88 hnwAb _ habLive0 hm4 => ?_
  have habOffNe : ab + 8#64 ≠ 0#64 := fun h => by
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)] at h1; simp at h1
  refine ⟨habNe, habOffNe, Or.inl rfl, 0#64, 0#64,
    lkDecodeModel.inv slabPtr st0 bagEmpty ⋆ FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64
      0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆
      (if hitsPtr = 0#64 then emp else cell64 hitsPtr 0#64) ⋆
      (bytes 0#64 bs ⋆ if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp),
    by rw [sep_emp] at hm4; fperm hm4, fun m5 hm5 => ?_⟩
  dsimp only; rw [ite_eq_left (by decide : (13#32 : BitVec 32) ≠ 0#32)]
  exact lkSfV2FreeAbRtDestroy (rc := 13#32) (Q := Q_out)
    (F_keep := (if hitsPtr = 0#64 then emp else cell64 hitsPtr 0#64) ⋆
      (bytes 0#64 bs ⋆ if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp))
    (R_drop := emp) habLive0
    (by unfold FullWpDecode.sfModeVSpecMem at hm5; unfold lkSfModeVSpecMem
        rw [sep_emp]; fperm hm5)
    fun lk m' Rh hm' => hMkOut _ m' 0#64 (bytes 0#64 bs ⋆ Rh)
      (fun h => by
        by_cases hc : (13#32 : BitVec 32).setWidth 64 = 0#64 ∧ lk ≠ 0#64
        · rw [ite_eq_left hc] at h; cases h
        · rw [ite_eq_right hc] at h; cases h) (by fperm hm')

private theorem ft_arena_buf_reg {filePtr slabPtr hitsPtr : BitVec 64} {slabLen : Nat}
    {bs : List UInt8} {m0 : Mem 64}
    (hm : (arenaMem [(filePtr, bs)] ⋆
      arenaMem [(slabPtr, List.replicate slabLen 0), (hitsPtr, List.replicate 8 0)]) m0) :
    (bytes filePtr bs ⋆ region slabPtr slabLen ⋆ cell64 hitsPtr 0#64) m0 := by
  have hCell0 : Eq ((List.replicate 8 (0 : UInt8)).At hitsPtr) = cell64 hitsPtr 0#64 := by
    rw [show List.replicate 8 (0 : UInt8) = Int.toBytes 8 (0#64 : BitVec 64).toInt by decide]; rfl
  dsimp only [arenaMem] at hm; rw [sep_emp, sep_emp, hCell0] at hm
  rcases sep_iff.mp hm with ⟨mA, mB, hu1, hd1, hmA, hmB⟩
  rcases sep_iff.mp hmB with ⟨mB1, mB2, hu2, hd2, hmB1, hmB2⟩
  fperm (sep_iff.mpr ⟨mA, mB, hu1, hd1, hmA, sep_iff.mpr ⟨mB1, mB2, hu2, hd2,
    ⟨List.replicate slabLen 0, List.length_replicate, hmB1.symm⟩, hmB2⟩⟩ :
    (bytes filePtr bs ⋆ (region slabPtr slabLen ⋆ cell64 hitsPtr 0#64)) m0)

private theorem ft_ins0_fit {slabLen maxArena : Nat} {ins : NativeInputs}
    (hArenaFit : maxArena < 2 ^ 64)
    (hA : nativeArenaDom (lkSfV2SingleFileStd3Abi slabLen) maxArena ins = true)
    (hsz : ins.size = 1) : ins[0]!.length < 2 ^ 64 := by
  unfold nativeArenaDom NativeAbi.guardDom lkSfV2SingleFileStd3Abi NativeAbi.ofArgs at hA
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hA; have hTot := hA.2
  cases ins with
  | mk l =>
    rcases l with _ | ⟨bs, _ | _⟩ <;> try (simp at hsz)
    dsimp only [Array.toList] at hTot
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hTot
    change bs.length < 2 ^ 64; omega

private theorem ft_reg_to_full {filePtr slabPtr hitsPtr : BitVec 64} {slabLen : Nat}
    {bs : List UInt8} {m0 : Mem 64} (hSlabFit : slabLen < 2 ^ 64)
    (hReg : (bytes filePtr bs ⋆ region slabPtr slabLen ⋆ cell64 hitsPtr 0#64) m0) :
    (bytes filePtr bs ⋆ region slabPtr (BitVec.ofNat 64 slabLen).toNat ⋆
      (if hitsPtr = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) ⋆
      (if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp)) m0 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSlabFit]
  by_cases hh : hitsPtr = 0#64
  · rw [ite_eq_left hh, ite_eq_left hh]; fperm hReg
  · rw [ite_eq_right hh, ite_eq_right hh]
    have h1 := sep_mono (P := cell64 hitsPtr 0#64)
      (P' := fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) (fun _ hc => ⟨0#64, hc⟩)
      (by fperm hReg)
    fperm h1

private theorem ft_spOut6 {G_slab : List RegionEntry → Prop}
    {st5 st6 : DecodeSt} {ab declsPtr pins filePtr : BitVec 64}
    {dPtrs : List (BitVec 64)} {tokD : Option Nat} {bs : List UInt8}
    {nDecls abCap : Nat} {F_init : Mem 64 → Prop} {mOutBase : Mem 64}
    (hSp6 : ∀ q c, st6.2 q = some c → q = pins ∨ q = ab ∨ (declsPtr ≠ 0#64 ∧ q = declsPtr))
    (hmOut6 : (optRawArray64 (lkDecodeModelV2NoMdGeom G_slab) st5 declsPtr dPtrs tokD ⋆
      bytes filePtr bs ⋆ cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 nDecls) ⋆
      region (ab + 88#64) (abCap - 88) ⋆ F_init) mOutBase) :
    ∀ q c, st6.2 q = some c → q = pins ∨ q ∈ mOutBase := fun q c hq => by
  rcases hSp6 q c hq with rfl | rfl | ⟨hneD, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (sep_mem_of_left (by fperm hmOut6 : (cell64 q declsPtr ⋆ _) mOutBase)
      fun _ hc => dl_cell64_base hc)
  · exact Or.inr (sep_mem_of_left
      (by fperm hmOut6 :
        (optRawArray64 (lkDecodeModelV2NoMdGeom G_slab) st5 q dPtrs tokD ⋆
        (bytes filePtr bs ⋆ cell64 ab q ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 nDecls) ⋆
          region (ab + 88#64) (abCap - 88) ⋆ F_init)) mOutBase)
      fun _ hO => gf_top_optRawArray64_base hneD hO)

private theorem ft_checkSingleFileStd3_core
    {semL2 semL2Plain : Env → Env} {stepCost minFloor maxB stepCostP minFloorP maxBP : Nat}
    {semAt semAtP : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    {pCb pExec nbTbl cntPtr mvPtr mvLenPtr : BitVec 64} {mTbl : Mem 64}
    {slabLen maxArena : Nat} {Dom : NativeDom} {PostS : List LkDecl → Prop}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64]))
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec)
    (hStInit : Γ0.Has "lk_tc_state_init" lkTcStateInitExtSpec)
    (hStDest : Γ0.Has "lk_tc_state_destroy" lkTcStateDestroyExtSpec)
    (hHkInit : Γ0.Has "lk_cpp0_accel_hooks_init" lkCpp0AccelHooksInitSpec)
    (hΨAdM : v2ObsCodeSpecMono Ψ_ad) (hΨAdA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (hPresΓ0 : ∀ g a b xs m P E, m.inter ro.mem = ∅ → Γ0 g a b xs m P E →
      Γ0 g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hPresΨad : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_ad p a b xs m P E →
      Ψ_ad p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b)) (hΨM1 : ∀ p a b, SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hPresL2 : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoL2 : ∀ g a b xs m P Q E,
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m Q E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (hTbl : SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧ ∃ Rro, (Eq mTbl ⋆ Rro) ro.mem)
    (hTblAddr : ro.addr "lk_sf_native_bin_table" = some nbTbl)
    (hCntAddr : ro.addr "lk_sf_native_bin_count" = some cntPtr)
    (hCntMem : ∃ Rro, (cell64 cntPtr 1#64 ⋆ Rro) ro.mem)
    (hMvAddr : ro.addr "lk_sf_v2_builtin_mv_bytes" = some mvPtr)
    (hMvNe : mvPtr ≠ 0#64) (hMvMem : ∃ Rro, (bytes mvPtr mv_kissat ⋆ Rro) ro.mem)
    (hMvLenAddr : ro.addr "lk_sf_v2_builtin_mv_len_val" = some mvLenPtr)
    (hMvLenMem : ∃ Rro, (cell64 mvLenPtr 2018#64 ⋆ Rro) ro.mem)
    (hCbAddr : ro.codeAddr "lk_sf_v2_accel_cb" = some pCb)
    (hExAddr : ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hPresPlain : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoPlain : ∀ g a b xs m P Q E,
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m Q E)
    (hPresΨ : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_inner p a b xs m P E →
      Ψ_inner p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hCb0 : pCb ≠ 0#64) (hTblNe : nbTbl ≠ 0#64)
    (hCb : ∀ xs m Q X,
      (m.inter ro.mem = ∅ →
        sfV2AccelCbEnv ro Ψ_inner (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro)
          "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X) →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hAdRo : ∀ {pChk pES pIP pDE pAI : BitVec 64},
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      pAI ≠ 0#64 ∧
      (∀ {g as bs p xs m Q X},
        ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
         (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
        sfV2AdTcEnv ro Ψ_tc semL2
          (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
          g as bs xs m Q (fun _ _ _ _ => False) →
        Ψ_ad p as bs xs m Q X) ∧
      (∀ xs m0 Q0 X0,
        sfV2SimpleIndEnv ro Ψ_ind
          (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
            (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns))
          "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0
          (fun _ _ _ _ => False) →
        Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0 X0))
    (hAdOps : ∃ pChk pES pIP pDE pAI, lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hDomOk : ∀ ins, Dom ins = true →
      lkSfV2SingleFileStd3NoMDataAll5FusedDom slabLen maxArena ins = true ∧
      ∀ bs ds, ins[0]? = some bs → sfDecodeFilePure bs = some ds →
        (SfStreamSoundFullCicCastB8 ds → PostS ds) ∧
        ((∀ d ∈ ds, ∀ lps np tys iu, d ≠ .inductDecl lps np tys iu) ∨
          ((SfStreamSoundDeclContainsCastB8 ds → PostS ds) ∧
            ∀ {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI dP : BitVec 64}
              {cCap oCap : Nat} {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
              {isU : Bool} {budSub bud : VBudget}
              {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
              {lkenv : LkEnv} {env : Spec.VEnv} {H1 : LkHeapMap} {extCO : AllocMap}
              {ex_i hBag_i rest_i : Bag} {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData}
              {mH_i m3 : Mem 64},
            v2IndObsAdAddIndLeaf ro Ψ_ad rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI dP
              cCap oCap lps np tys isU budSub bud oc lkenv env H1 extCO ex_i hBag_i rest_i ed_i
              td_i mH_i m3)))
    (hTc4 : v2ModeVTc4EntrySoundLe ro
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)))
    (hSlabFit : slabLen < 2 ^ 64) (hArenaFit : maxArena < 2 ^ 64) :
    ArenaSpecLiftNoWrap ro.mem (lkSfV2SingleFileStd3Abi slabLen) Dom
      (fun ins obs => obs.outs.size = 1 ∧ obs.outs[0]!.length = 8 ∧
        match ins[0]? with
        | none => True
        | some bs => obs.rc = 0#64 → ∃ ds, sfDecodeFilePure bs = some ds ∧ PostS ds)
      (foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostFns "lk_sf_v2_check_single_file_std3"
        [i64, i64, i64, i64, i64] [i64]) := by
  intro ins hdom inBufs scrBufs hin hscr _ hnwScr m0 hm hdisjRo
  obtain ⟨hAll5Dom, hPostSpec⟩ := hDomOk ins hdom
  obtain ⟨hNoMdDom, hStreamP⟩ := lkSfV2SingleFileStd3NoMDataAll5FusedDom_props hAll5Dom
  obtain ⟨hStdDom, hNo13All⟩ := lkSfV2SingleFileStd3NoMDataDom_implies_std3Dom hNoMdDom
  obtain ⟨hA, _, hsz⟩ := lkSfV2SingleFileStd3Dom_implies_arenaDom hStdDom
  have hIns0 : ins[0]? = some ins[0]! := by
    rw [getElem!_pos ins 0 (by omega), Array.getElem?_eq_getElem (by omega)]
  have hNo13 : sfLksfNoTag13 ins[0]! = true := hNo13All ins[0]! hIns0
  have hBsFit : ins[0]!.length < 2 ^ 64 := ft_ins0_fit hArenaFit hA hsz
  rcases hin with ⟨hli, hgi⟩; rcases hscr with ⟨hls, hgs⟩
  have hli1 : inBufs.length = 1 := hli.trans hsz
  rcases inBufs with _ | ⟨⟨filePtr, fb⟩, _ | _⟩ <;> try (cases hli1)
  rcases scrBufs with _ | ⟨⟨slabPtr, sb⟩, _ | ⟨⟨hitsPtr, hb⟩, _ | _⟩⟩ <;> try (cases hls)
  have hfb : fb = ins[0]! := by rw [getElem!_pos ins 0 (by omega)]; exact hgi 0 (by omega)
  have hsb : sb = List.replicate slabLen 0 := by
    simpa [lkSfV2SingleFileStd3Abi, NativeAbi.ofArgs] using
      hgs 0 (by simp [lkSfV2SingleFileStd3Abi, NativeAbi.ofArgs])
  have hhb : hb = List.replicate 8 0 := by
    simpa [lkSfV2SingleFileStd3Abi, NativeAbi.ofArgs] using
      hgs 1 (by simp [lkSfV2SingleFileStd3Abi, NativeAbi.ofArgs])
  subst hfb; subst hsb; subst hhb
  have hSlabNoWrap : slabPtr.toNat + slabLen < 2 ^ 64 := by
    simpa [List.length_replicate] using
      hnwScr (slabPtr, List.replicate slabLen 0) List.mem_cons_self
  let G_slab : List RegionEntry → Prop := fun regs =>
    ∀ r ∈ regs, r.base = slabPtr + 1600#64 ∧ r.cap = (BitVec.ofNat 64 slabLen).toNat - 1600
  have hG_slab : ∀ r1 r2, SameRegionsGeom r1 r2 → G_slab r1 → G_slab r2 := by
    rintro r1 r2 ⟨hlen, hEq⟩ h1 r hr; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hi1 : i < r1.length := hlen ▸ hi; have ⟨_, hb, hc⟩ := hEq i hi1 hi
    have h0 := h1 (r1[i]'hi1) (List.getElem_mem hi1); exact ⟨hb.trans h0.1, hc.trans h0.2⟩
  have ⟨hStdFull, hStdShort⟩ := ft_adPost_has_single_file_std3_declOut hG_slab (fun k => k ∈ m0)
    ro Ψ_ad hxb hL1Ro hStInit hStDest hHkInit hM0 hPresΓ0
  have hArgs : nativeArgs [(filePtr, ins[0]!)]
      [(slabPtr, List.replicate slabLen 0), (hitsPtr, List.replicate 8 0)]
      (lkSfV2SingleFileStd3Abi slabLen).args.toList =
      (slabPtr, BitVec.ofNat 64 slabLen, filePtr, BitVec.ofNat 64 ins[0]!.length, hitsPtr, ()) := by
    simp [nativeArgs, evalNativeArg, lkSfV2SingleFileStd3Abi, NativeAbi.ofArgs,
      List.length_replicate]; rfl
  rw [hArgs]
  have hdisj0 : m0.inter ro.mem = ∅ := gf_top_disj_symm hdisjRo
  have hReg := ft_arena_buf_reg hm
  have hSlabTn : (BitVec.ofNat 64 slabLen).toNat = slabLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSlabFit]
  have hMvLenLd : loadVal (roLoadMem ro.mem m0) i64 mvLenPtr = some 2018#64 :=
    let ⟨_, hmRo⟩ := hMvLenMem; loadVal_roLoadMem_of_ro hdisj0 (loadVal_cell64 hmRo)
  let PostB : List UInt8 → Prop := fun bs => ∃ ds, sfDecodeFilePure bs = some ds ∧ PostS ds
  let Q_out : Post [i64] := fun (rc, ()) m' =>
    ∃ outs : NativeOutputs, ArenaReadsOuts m' [(slabPtr, List.replicate slabLen 0),
      (hitsPtr, List.replicate 8 0)] (lkSfV2SingleFileStd3Abi slabLen).outs outs ∧
      (outs.size = 1 ∧ outs[0]!.length = 8 ∧
        match ins[0]? with | none => True | some bs => rc = 0#64 → PostB bs)
  have hMkOut : ∀ (rc : BitVec 64) (m' : Mem 64) (hits : BitVec 64) (Rh : Mem 64 → Prop),
      (rc = 0#64 → PostB ins[0]!) →
      ((if hitsPtr = 0#64 then emp else cell64 hitsPtr hits) ⋆
       (if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp) ⋆ Rh) m' →
      Q_out (rc, ()) m' := by
    intro rc m' hits Rh hSnd hm'
    dsimp only [Q_out]; rw [hIns0]; exact ft_mk_out hSnd hm'
  by_cases hfp0 : filePtr = 0#64
  · subst hfp0; apply hStdShort
    exact ft_null_file_branch (PostB := PostB) (Q_out := Q_out) hSlabFit hdisj0 hMvAddr
      hMvLenAddr hMvLenLd hReg hMkOut
  · apply hStdFull
    dsimp only [lkSfV2CheckSingleFileStd3Spec, lkCps, TypeChecker.EngineWpState.lkCps,
      lkSfV2BuiltinMvLenRoSpec, lkSfV2BuiltinMvPtrRoSpec]
    refine ⟨mvLenPtr, 2018#64, hMvLenAddr, hMvLenLd, ?_⟩
    rw [ite_eq_left (by decide : (2018#64 : BitVec 64) ≠ 0#64)]; refine ⟨mvPtr, hMvAddr, ?_⟩
    let F_init : Mem 64 → Prop := if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp
    have hmFull := ft_reg_to_full hSlabFit hReg
    dsimp only [lkSfCheckArenaNativeSpec]
    refine gf_top_writeOptU64_init hdisj0 hmFull fun m0b hdisj0b hDom0b hm0b => ?_
    by_cases hBad : slabPtr = 0#64 ∨ (BitVec.ofNat 64 slabLen).ult 4096#64 = true
    · rw [ite_eq_left hBad]
      exact hMkOut 15#64 m0b 0#64
        (bytes filePtr ins[0]! ⋆ region slabPtr (BitVec.ofNat 64 slabLen).toNat)
        (fun h => by cases h) (by fperm hm0b)
    rw [ite_eq_right hBad]; have ⟨hslabNe, hultF⟩ := not_or.mp hBad
    have hge4096 : 4096 ≤ (BitVec.ofNat 64 slabLen).toNat := by
      have hf : (BitVec.ofNat 64 slabLen).ult 4096#64 = false := Bool.eq_false_iff.mpr hultF
      simp only [BitVec.ult, decide_eq_false_iff_not,
        show (4096#64 : BitVec 64).toNat = 4096 from rfl] at hf; omega
    have hsubLen : (BitVec.ofNat 64 slabLen - 1600#64).toNat =
        (BitVec.ofNat 64 slabLen).toNat - 1600 := by
      rw [BitVec.toNat_sub_of_le (by change 1600 ≤ (BitVec.ofNat 64 slabLen).toNat; omega)]; rfl
    have hFitRt1600 : slabPtr.toNat + 1600 < 2 ^ 64 := by omega
    have hBase1600 : (slabPtr + 1600#64).toNat = slabPtr.toNat + 1600 := by
      rw [BitVec.toNat_add, show (1600#64 : BitVec 64).toNat = 1600 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    let F_keep0 := (if hitsPtr = 0#64 then emp else cell64 hitsPtr 0#64) ⋆ F_init
    let Rbufs := bytes filePtr ins[0]! ⋆ F_keep0
    have hSlabBodyProps :=
      gf_top_slab_body_props hge4096 (by rw [hSlabTn]; exact hSlabNoWrap) hBase1600 hDom0b hm0b
    have hmInit : (lkRtSlot slabPtr ⋆
        (region (slabPtr + 1600#64) ((BitVec.ofNat 64 slabLen).toNat - 1600) ⋆ Rbufs)) m0b := by
      have hSp0 : region slabPtr (BitVec.ofNat 64 slabLen).toNat = (region slabPtr 1600 ⋆
          region (slabPtr + 1600#64) ((BitVec.ofNat 64 slabLen).toNat - 1600)) :=
        (region_merge_eq (by omega) (by have := (BitVec.ofNat 64 slabLen).isLt; omega)).symm
      rw [hSp0] at hm0b
      exact sep_mono (fun _ hr => region_to_lkRtSlot hr)
        (by dsimp only [Rbufs, F_keep0]; fperm hm0b)
    refine ⟨hDom0b, hdisj0b, _, hmInit, fun m1 hm1 hdisj1 hDom1 => ?_⟩
    let rm0 : LkRtMeta := ⟨0#64, 0, 0, 0, 0, 0⟩
    refine ⟨hDom1, hdisj1, [], AllocMap.empty, lkRtMetaMem slabPtr rm0 ⋆ Rbufs,
      by rw [hsubLen]; fperm hm1, fun ok m2 hres hdisj2 hDom2 => ?_⟩
    rcases hres with ⟨rfl, _, hm2⟩ | ⟨rfl, _, _, _, _, _, hm2⟩
    · dsimp only; rw [ite_eq_left rfl]
      refine ⟨[], AllocMap.empty, rm0,
        region (slabPtr + 1600#64) ((BitVec.ofNat 64 slabLen).toNat - 1600) ⋆ Rbufs, ?_⟩
      rw [ite_eq_left rfl]
      exact ⟨by rw [hsubLen] at hm2; fperm hm2, fun m3 hm3 => hMkOut 15#64 m3 0#64
        (MultiHeapInv slabPtr [] AllocMap.empty ⋆ lkRtMetaMem slabPtr rm0 ⋆
          region (slabPtr + 1600#64) ((BitVec.ofNat 64 slabLen).toNat - 1600) ⋆
          bytes filePtr ins[0]!) (fun h => by cases h)
        (by dsimp only [Rbufs, F_keep0, F_init] at hm3; fperm hm3)⟩
    · dsimp only; rw [ite_eq_right (by decide : (1#64 : BitVec 64) ≠ 0#64)]
      refine ⟨hDom2, hdisj2, _, AllocMap.empty, _, by fperm hm2, fun ab m3 hmal hdisj3 hDom3 => ?_⟩
      dsimp only at hmal ⊢
      rcases hmal with ⟨rfl, _, hm3⟩ |
        ⟨regs3, abCap, hGeom3, habNe, _, hge88, _, hge16, _, hnwAb, _, hm3⟩
      · rw [ite_eq_left rfl]
        refine ⟨0#64, _, by unfold lkRtMetaMem at hm3; fperm hm3,
          [{ h := slabPtr + 1600#64 + BitVec.ofNat 64 (initPad (slabPtr + 1600#64)),
             base := slabPtr + 1600#64, cap := (BitVec.ofNat 64 slabLen - 1600#64).toNat,
             live := AllocMap.empty }], AllocMap.empty, rm0, Rbufs, ?_⟩
        rw [ite_eq_left rfl]
        exact ⟨by simp only [List.nil_append] at hm3; fperm hm3, fun m4 hm4 => hMkOut 15#64 m4 0#64
          (MultiHeapInv slabPtr _ AllocMap.empty ⋆ lkRtMetaMem slabPtr rm0 ⋆ bytes filePtr ins[0]!)
          (fun h => by cases h) (by dsimp only [Rbufs, F_keep0, F_init] at hm4; fperm hm4)⟩
      · rw [ite_eq_right habNe]; have hge88' : 88 ≤ abCap := hge88
        have hG3 : G_slab regs3 := hG_slab _ _ hGeom3 (fun r hr => by
          simp only [List.nil_append, List.mem_singleton] at hr; subst hr; exact ⟨rfl, hsubLen⟩)
        have hSpAb := sf_region_split (a := ab) (n₁ := 88) (n₂ := abCap - 88) (by omega) (m := m3)
          (by rw [show 88 + (abCap - 88) = abCap by omega]; framecalc using hm3)
        obtain ⟨a0, a1, b0, b1, b2, b3, b4, b5, b6, b7, e0, e1, hm3Ab⟩ :=
          region_to_sfArenaBuf (ab := ab) (m := m3) (by framecalc using hSpAb)
        obtain ⟨mAb3, mRest3, hu3, hd3, hAb3, hRest3⟩ := sep_iff.mp (by
          fperm [FullWpPlain.sfArenaBufMem, FullWpDecode.sfModeVSpecMem, lkSfModeVSpecMem] hm3Ab :
            ((cell64 ab a0 ⋆ cell64 (ab + 8#64) a1 ⋆
              lkSfModeVSpecMem (ab + 16#64) b0 b1 b2 b3 b4 b5 b6 b7 e0 e1) ⋆
            (region (ab + 88#64) (abCap - 88) ⋆ MultiHeapInv slabPtr regs3
              (AllocMap.empty.insert ab abCap) ⋆ lkRtMetaMem slabPtr rm0 ⋆ Rbufs)) m3)
        refine ⟨a0, a1, b0, b1, b2, b3, b4, b5, b6, b7, e0, e1, Eq mRest3,
          by have t := sep_iff.mpr ⟨mAb3, mRest3, hu3, hd3, hAb3, rfl⟩; fperm t, fun m4 hm4 => ?_⟩
        obtain ⟨hDom4, hdisj4⟩ := gf_top_arena_buf_zero_dom hu3 hAb3 hdisj3 hDom3 (by fperm hm4)
        have hm4Full := sep_mono_r (fun _ h => h ▸ hRest3) (by fperm hm4 : ((cell64 ab 0#64 ⋆
          cell64 (ab + 8#64) 0#64 ⋆ lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64
            0#64 0#64 0#32 0#32) ⋆ Eq mRest3) m4)
        have hInv4 := ft_init_arena_buf_inv hG_slab hG3 hm4Full
        have habOff : ∀ k : BitVec 64, 0 < k.toNat → ab.toNat + k.toNat < 2 ^ 64 → ab + k ≠ 0#64 :=
          fun k hk hlt h => by
            have h1 := congrArg BitVec.toNat h
            rw [BitVec.toNat_add, Nat.mod_eq_of_lt hlt] at h1; simp at h1; omega
        have habOff8 := habOff 8#64 (by decide) (by show ab.toNat + 8 < 2 ^ 64; omega)
        have habOff16 := habOff 16#64 (by decide) (by show ab.toNat + 16 < 2 ^ 64; omega)
        refine ⟨hDom4, hdisj4, hslabNe, hfp0, habNe, habOff8, ins[0]!,
          (LkHeapMap.empty, AllocMap.empty.insert ab abCap), bagEmpty, 0#64, 0#64,
          FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
            0#32 0#32 ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆ F_keep0,
          hBsFit, rfl, hNo13, hInv4, ?_, ?_⟩
        · intro drc stE exE mE hdrc hprE hmE _ _
          dsimp only; rw [ite_eq_left hdrc]
          exact ft_decode_err_teardown (Q := Q_out) hdrc
            (hprE.2 ab 88 abCap ⟨AllocMap.insert_self _ _ _, habNe, hge88', hge16, hnwAb⟩)
            hmE fun rc' mEnd Rh hrc' hmEnd => hMkOut rc' mEnd 0#64 Rh (fun h0 => absurd h0 hrc')
              (by dsimp only [F_keep0] at hmEnd; fperm hmEnd)
        · intro st5 ex5 declsPtr dPtrs tokD declsM m5 hpr5 hdecF hdLen hmax hden5 hm5 hdisj5 hDom5
          dsimp only; rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32),
            ite_eq_left hMvNe]
          have hab5 : lkDecodeModel.rawLive st5 ab 88 abCap :=
            hpr5.2 ab 88 abCap ⟨AllocMap.insert_self _ _ _, habNe, hge88', hge16, hnwAb⟩
          obtain ⟨Rmv, hmMvRo⟩ := hMvMem
          have hMvLen8 : 8 ≤ mv_kissat.length := by rw [mv_kissat_length_eq]; decide
          have hMvFit : mv_kissat.length < 2 ^ 64 := by rw [mv_kissat_length_eq]; decide
          have hMvTl : ∀ totalLen rest, univDecU64 mv_kissat = some (totalLen, rest) →
              32 ≤ totalLen → totalLen ≤ 16777216 → totalLen ≤ mv_kissat.length :=
            fun totalLen rest hu _ _ => gf_top_mv_kissat_tl totalLen rest hu
          refine ⟨hDom5, hdisj5, Or.inr ⟨hslabNe, hMvNe, habOff16, hdisj5, mv_kissat, st5,
            bagAdd ex5 (bagAdd (bagOfNzList dPtrs) bagEmpty), 0#32,
            optRawArray64 (lkDecodeModelV2NoMdGeom G_slab) st5 declsPtr dPtrs tokD ⋆
              bytes filePtr ins[0]! ⋆ cell64 ab declsPtr ⋆
              cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
              lkDecodeModel.rawSlack ab 88 abCap ⋆ F_keep0,
            Rmv, hMvLen8, hMvFit, sfLkmvNoTag13_mv_kissat, hMvTl, hmMvRo,
            by dsimp only [lkDecodeModelV2NoMdGeom] at hm5 ⊢; fperm hm5, ?_, ?_⟩⟩
          · intro mrc stE exE mE hmrc hprE hmE _ hDomE
            refine ⟨declsPtr, BitVec.ofNat 64 declsM.length, _, by fperm hmE, ?_⟩
            rw [ite_eq_left hmrc]
            exact gf_top_mv_err_teardown (tokD := tokD) (mrc := mrc) (Q := Q_out)
              hslabNe habNe hge88' hnwAb hFitRt1600 hBase1600 hdLen hmax hmrc
              hSlabBodyProps (hprE.2 ab 88 abCap hab5) hprE hDomE
              (by dsimp only [G_slab] at hmE; fperm [lkDecodeModelV2NoMdGeom] hmE)
              fun rc' mEnd Rh hrc'Ne hmEnd => hMkOut rc' mEnd 0#64 Rh
                (fun h0 => absurd h0 hrc'Ne) (by fperm hmEnd)
          · intro st6 ex6 rsl ev roH pm cw csH pins np pes (pinCap : Nat) mvM m6 hpr6 hdecMv
              ⟨hnp1, hnpLe, hPinsNe, hPesL, hPinLive6, hMvDen6⟩ hm6 hdisj6 hDom6
            obtain ⟨mvM0, hdec0, _, _, hroNone, hpmNone, hcwNone, _, _, _, _, _, _⟩ :=
              univDecodeModeVBlobPure_mv_kissat
            rw [hdec0] at hdecMv; cases hdecMv
            have hro0 : roH = 0#64 := by simpa [OptDen, hroNone] using hMvDen6.2.2.1
            have hpm0 : pm = 0#64 := by simpa [OptDen, hpmNone] using hMvDen6.2.2.2.1
            have hcw0 : cw = 0#64 := by simpa [OptDen, hcwNone] using hMvDen6.2.2.2.2.1
            subst hro0; subst hpm0; subst hcw0
            refine ⟨declsPtr, BitVec.ofNat 64 declsM.length, _, by fperm hm6, ?_⟩
            rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]; refine ⟨pExec, hExAddr, ?_⟩
            have hab6 : lkDecodeModel.rawLive st6 ab 88 abCap := hpr6.2 ab 88 abCap hab5
            have ⟨htz6, hInv6, hCl6⟩ := dt_v2NoMdGeomInv_to_twoZoneExt_v2HeapInv
              (G := G_slab) (rt := slabPtr) (st := st6)
              (roots := bagAdd ex6 (bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev)
                (bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt 0#64)
                  (bagAdd (bagOfOpt csH) (bagAdd (bagOfPins (pes.map fun e => (e.1, e.2.1)))
                    (bagAdd ex5 (bagAdd (bagOfNzList dPtrs) bagEmpty))))))))))
              (m := m6)
              (F := FullWpDecode.sfModeVSpecMem (ab + 16#64) rsl ev 0#64 0#64 0#64 csH pins np
                1#32 0#32 ⋆ univPinArrayMem pins pes ⋆
                region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
                optRawArray64 (lkDecodeModelV2NoMdGeom G_slab) st5 declsPtr dPtrs tokD ⋆
                bytes filePtr ins[0]! ⋆ cell64 ab declsPtr ⋆
                cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
                lkDecodeModel.rawSlack ab 88 abCap ⋆ F_keep0)
              (by fperm [lkDecodeModelV2NoMdGeom, lkDecodeRawSlack] hm6)
            have hSp6 := gf_top_mv_ok_ext_support (tokD := tokD) (pinCap := pinCap) hge88' hnwAb
              hFitRt1600 hBase1600 hPesL hSlabBodyProps hab6 hPinLive6
              (fun p sz cap h => hpr6.2 p sz cap h) hDom6
              (by dsimp only [G_slab] at htz6; fperm htz6)
              (by dsimp only [G_slab] at hm6; fperm [lkDecodeModelV2NoMdGeom, lkDecodeRawSlack] hm6)
            obtain ⟨mOutBase, mRem6, hu6, hd6, hmOut6, hmRem6⟩ := sep_iff.mp (by
              dsimp only [F_keep0] at htz6
              fperm [FullWpDecode.sfModeVSpecMem, lkSfModeVSpecMem, lkDecodeModel,
                lkDecodeRawSlack] htz6 :
              ((optRawArray64 (lkDecodeModelV2NoMdGeom G_slab) st5 declsPtr dPtrs tokD ⋆
                bytes filePtr ins[0]! ⋆ cell64 ab declsPtr ⋆
                cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
                region (ab + 88#64) (abCap - 88) ⋆ F_init) ⋆
               (LkTwoZoneExtInv slabPtr st6.1 LkPersistMap.empty st6.2 ⋆
                lkSfModeVSpecMem (ab + 16#64) rsl ev 0#64 0#64 0#64 csH pins np 1#32 0#32 ⋆
                univPinArrayMem pins pes ⋆
                region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
                (if hitsPtr = 0#64 then emp else cell64 hitsPtr 0#64))) m6)
            let rest6 := bagAdd ex6 (bagAdd ex5 (bagOfNzList dPtrs))
            have hInv6' : v2HeapInv st6.1
                (bagAdd (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes) rest6) :=
              v2HeapInv_weaken (fun q => by
                dsimp only [rest6, sfModeVRootsBag, bagAdd, bagOfOpt, bagEmpty]; omega) hInv6
            have hCl6' : LkMpzAllocClosedOn st6.1
                (rcSupp (bagAdd (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes) rest6)) :=
              gf_top_mpzClosed_anti (fun q hq => by
                dsimp only [rcSupp, rest6, sfModeVRootsBag, bagAdd, bagOfOpt,
                  bagEmpty] at hq ⊢; omega) hCl6
            have hLenP6 : dPtrs.length = (BitVec.ofNat 64 declsM.length).toNat := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hdLen
            have hArrOut6 := gf_top_arr_out_of_mOutBase hdLen hmOut6
            have hDecls6 : ∀ (i : Nat) (hi : i < dPtrs.length),
                dPtrs[i]'hi ≠ 0#64 ∧
                  LiveDeclIn st6.1 (dPtrs[i]'hi) (declsM[i]'(hdLen.symm ▸ hi)) := fun i hi =>
              let hd5 := hden5 i (hdLen.symm ▸ hi)
              hpr6.1 (dPtrs[i]'hi) (.decl (declsM[i]'(hdLen.symm ▸ hi))) (by
                dsimp only [bagAdd]; have := gf_top_bagOfNzList_pos (List.getElem_mem hi) hd5.1
                omega) hd5
            have hDeclsInRest6 : ∀ q, 0 < bagOfNzList dPtrs q → 0 < rest6 q := fun q hq => by
              dsimp only [rest6, bagAdd]; omega
            have hCsD6 : csH ≠ 0#64 →
                ∃ shE : LkExpr, lkDecodeModel.den (st6.1, AllocMap.empty) csH (.expr shE) := by
              intro hne; have hcs := hMvDen6.2.2.2.2.2.1
              cases hc : mvM.csHead with
              | none => rw [hc] at hcs; exact absurd hcs hne
              | some shE => rw [hc] at hcs; exact ⟨shE, hcs.2⟩
            have hSpOut6 := ft_spOut6 hSp6 hmOut6
            have hdecSf : sfDecodeFilePure ins[0]! = some declsM :=
              (univDecodeFilePure_eq_sfDecodeFilePure ins[0]!).symm.trans hdecF
            have hStrAll := hStreamP ins[0]! declsM hIns0 hdecSf
            obtain ⟨hPostP1, hSwitchFull⟩ := hPostSpec ins[0]! declsM hIns0 hdecSf
            refine v2All5Tc4Fuse_checkFileModeVWithJit_sound api apiPlain ro Ψ_inner Ψ_tc Ψ_ind
              Ψ1b Ψ_ad hnd hxb hL1 hL1Ro hShortNm hGd hΨAdM hΨAdA hM0 hA0 hPresΓ0 hPresΨad hΨM
              hΨM1 hΨLe hΨNb hCkM hDqM hTbl hTblAddr hCntAddr
              (let ⟨_, hmRo⟩ := hCntMem; loadVal_roLoadMem_of_ro hdisj6 (loadVal_cell64 hmRo))
              hCbAddr hB hBP hPresPlain hMonoPlain hPresΨ hCb0 hTblNe hCb hAdRo hAdOps
              (fun blk envRaw stRaw dP d budSub bud lkenv env H_i H_s ext_i ext_out ex_i hBag_i
                  ed_i td_i blkCap mOut_i mH_i m_i hB8d hNiD hne hld hrtD hE hT hI hCl hBlk hSp
                  hdisj_i hL hMeta_i hBud_i hBudDe_i hQUv_i hNoSh_i hLkNi_i hNoEqNe_i hTdStale_i
                  hMvStale_i hm =>
                v2All5Tc4Fuse_checkDeclHooks_nonInd_tc4Le_closed api apiPlain ro Ψ_inner Ψ_tc Ψ1b
                  Ψ_ad hnd hxb hL1 hL1Ro hShortNm hGd hΨAdM hΨAdA hM0 hA0 hPresΓ0 hPresΨad hΨM
                  hΨM1 hΨLe hPresL2 hMonoL2 hΨNb hCkM hDqM hTbl hTblAddr hCbAddr hExAddr hB hBP
                  hPresPlain hMonoPlain hPresΨ hCb0 hCb (fun hRo => (hAdRo hRo).2.1) hAdOps hTc4
                  hdec0 hB8d hMeta_i hBud_i hBudDe_i hQUv_i hNoSh_i hLkNi_i hNoEqNe_i hTdStale_i
                  hMvStale_i hNiD hslabNe hne hld hrtD hE hT hI hCl hBlk hSp hdisj_i hL hm)
              (fun blk envRaw stRaw dP d budSub bud oc lkenv env H_i H_s ext_i ext_out ex_i hBag_i
                  ed_i td_i blkCap mOut_i mH_i m_i hdMem hP2d hne hld hrtD hE hT hI hCl hBlk hSp
                  hL hm =>
                match hSwitchFull with
                | Or.inl hNoInd =>
                  v2All5Tc4Fuse_checkDeclHooks_phase2_closed api apiPlain ro Ψ_inner Ψ_tc Ψ_ind Ψ1b
                    Ψ_ad hnd hxb hL1 hL1Ro hShortNm hGd hΨAdM hΨAdA hM0 hA0 hΨM hΨM1 hΨLe hΨNb hCkM
                    hDqM hTbl hB hBP hPresPlain hMonoPlain hPresΨ hCb0 hCb hAdRo hAdOps hP2d
                    (fun hEq => absurd hEq (hNoInd d hdMem _ _ _ _))
                    hslabNe hne hld hrtD hE hT hI hCl hBlk hSp hL hm
                | Or.inr ⟨_, hIndEx⟩ =>
                  v2All5Tc4Fuse_checkDeclHooks_phase2_closed api apiPlain ro Ψ_inner Ψ_tc Ψ_ind Ψ1b
                    Ψ_ad hnd hxb hL1 hL1Ro hShortNm hGd hΨAdM hΨAdA hM0 hA0 hΨM hΨM1 hΨLe hΨNb hCkM
                    hDqM hTbl hB hBP hPresPlain hMonoPlain hPresΨ hCb0 hCb hAdRo hAdOps hP2d
                    (fun _ => hIndEx) hslabNe hne hld hrtD hE hT hI hCl hBlk hSp hL hm)
              hStrAll hPostP1 (hSwitchFull.imp id And.left) hslabNe habOff16 hdisj6 hPinsNe
              hnp1 hnpLe hPesL
              hPinLive6.2.2.1 hPinLive6.2.2.2.2 hPinLive6.1 hLenP6 hdLen.symm (by omega) hArrOut6
              hDecls6 hDeclsInRest6 hMvDen6 hCsD6 hInv6' hCl6' hSpOut6
              (by have h0 := sep_iff.mpr ⟨mOutBase, mRem6, hu6, hd6, rfl, hmRem6⟩; fperm h0)
              fun rc H7 ext7 ex7 hitsOut m7 hSound7 _ hInv7 hKeep7 hFr7 hm7 =>
                gf_top_post_jit_teardown (rc := rc) (Q := Q_out) hslabNe habNe habOff16 hPinsNe
                  hge88' hnwAb hnp1 hPesL hdLen hmax hab6 hPinLive6
                  (fun p sz cap h => hpr6.2 p sz cap h)
                  hKeep7 hmOut6 hInv7 hFr7 hm7 fun rc' mEnd Rh hrcImp hmEnd =>
                    hMkOut rc' mEnd hitsOut Rh (fun h0 => ⟨declsM, hdecSf, hSound7 (hrcImp h0)⟩)
                      hmEnd

/-! ## 1. Headline Arch-Free Theorems & 0-Hyp Witness -/

public section

/-- **Headline 1 — Upgraded 0-Obstruction Non-Inductive Full-CIC (`tcOkVal3`) Arch-Free Theorem
(`v2All5Tc4Fuse_checkSingleFileStd3_nonInd_fullCic_tc4Le_closed`):**
replaces MR 205's obstructed `v2ModeVTc4EntrySound ro Ψ_tc` with MR 206's obstruction-free
**`v2ModeVTc4EntrySoundLe ro Γ2`** over `lkSfV2SingleFileStd3NoMDataNoIndBound8Dom slabLen
maxArena`, executing REAL LIVE Kissat Mode-V (`hooks = blk + 400#64 ≠ 0#64`) and proving
simultaneous total memory safety + **`lkSfV2SingleFileStd3FullCicPost`** (ZERO `deps`, ZERO
`hL2Sub`, ZERO `hIndExtract`!). -/
theorem v2All5Tc4Fuse_checkSingleFileStd3_nonInd_fullCic_tc4Le_closed
    {semL2 semL2Plain : Env → Env} {stepCost minFloor maxB stepCostP minFloorP maxBP : Nat}
    {semAt semAtP : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    {pCb pExec nbTbl cntPtr mvPtr mvLenPtr : BitVec 64} {mTbl : Mem 64}
    {slabLen maxArena : Nat}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64]))
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec)
    (hStInit : Γ0.Has "lk_tc_state_init" lkTcStateInitExtSpec)
    (hStDest : Γ0.Has "lk_tc_state_destroy" lkTcStateDestroyExtSpec)
    (hHkInit : Γ0.Has "lk_cpp0_accel_hooks_init" lkCpp0AccelHooksInitSpec)
    (hΨAdM : v2ObsCodeSpecMono Ψ_ad) (hΨAdA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (hPresΓ0 : ∀ g a b xs m P E, m.inter ro.mem = ∅ → Γ0 g a b xs m P E →
      Γ0 g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hPresΨad : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_ad p a b xs m P E →
      Ψ_ad p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b)) (hΨM1 : ∀ p a b, SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hPresL2 : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoL2 : ∀ g a b xs m P Q E,
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m Q E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (hTbl : SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧ ∃ Rro, (Eq mTbl ⋆ Rro) ro.mem)
    (hTblAddr : ro.addr "lk_sf_native_bin_table" = some nbTbl)
    (hCntAddr : ro.addr "lk_sf_native_bin_count" = some cntPtr)
    (hCntMem : ∃ Rro, (cell64 cntPtr 1#64 ⋆ Rro) ro.mem)
    (hMvAddr : ro.addr "lk_sf_v2_builtin_mv_bytes" = some mvPtr)
    (hMvNe : mvPtr ≠ 0#64) (hMvMem : ∃ Rro, (bytes mvPtr mv_kissat ⋆ Rro) ro.mem)
    (hMvLenAddr : ro.addr "lk_sf_v2_builtin_mv_len_val" = some mvLenPtr)
    (hMvLenMem : ∃ Rro, (cell64 mvLenPtr 2018#64 ⋆ Rro) ro.mem)
    (hCbAddr : ro.codeAddr "lk_sf_v2_accel_cb" = some pCb)
    (hExAddr : ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hPresPlain : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoPlain : ∀ g a b xs m P Q E,
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m Q E)
    (hPresΨ : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_inner p a b xs m P E →
      Ψ_inner p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hCb0 : pCb ≠ 0#64) (hTblNe : nbTbl ≠ 0#64)
    (hCb : ∀ xs m Q X,
      (m.inter ro.mem = ∅ →
        sfV2AccelCbEnv ro Ψ_inner (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro)
          "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X) →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hAdRo : ∀ {pChk pES pIP pDE pAI : BitVec 64},
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      pAI ≠ 0#64 ∧
      (∀ {g as bs p xs m Q X},
        ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
         (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
        sfV2AdTcEnv ro Ψ_tc semL2
          (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
          g as bs xs m Q (fun _ _ _ _ => False) →
        Ψ_ad p as bs xs m Q X) ∧
      (∀ xs m0 Q0 X0,
        sfV2SimpleIndEnv ro Ψ_ind
          (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
            (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns))
          "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0
          (fun _ _ _ _ => False) →
        Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0 X0))
    (hAdOps : ∃ pChk pES pIP pDE pAI, lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hTc4 : v2ModeVTc4EntrySoundLe ro
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)))
    (hSlabFit : slabLen < 2 ^ 64) (hArenaFit : maxArena < 2 ^ 64) :
    ArenaSpecLiftNoWrap ro.mem (lkSfV2SingleFileStd3Abi slabLen)
      (lkSfV2SingleFileStd3NoMDataNoIndBound8Dom slabLen maxArena)
      lkSfV2SingleFileStd3FullCicPost
      (foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostFns "lk_sf_v2_check_single_file_std3"
        [i64, i64, i64, i64, i64] [i64]) := by
  exact ft_checkSingleFileStd3_core (PostS := SfStreamSoundFullCicCastB8) api apiPlain ro
    Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad hnd hxb hL1 hL1Ro hShortNm hGd hStInit hStDest hHkInit hΨAdM
    hΨAdA hM0 hA0 hPresΓ0 hPresΨad hΨM hΨM1 hΨLe hPresL2 hMonoL2 hΨNb hCkM hDqM hTbl hTblAddr
    hCntAddr hCntMem hMvAddr hMvNe hMvMem hMvLenAddr hMvLenMem hCbAddr hExAddr hB hBP hPresPlain
    hMonoPlain hPresΨ hCb0 hTblNe hCb hAdRo hAdOps
    (fun ins hdom =>
      ⟨lkSfV2SingleFileStd3NoMDataNoIndBound8Dom_sub_all5Fused hdom,
       fun bs ds hbs hdec =>
         ⟨id, Or.inl fun d hd lps np tys iu hEq => by
            have hb := (lkSfV2SingleFileStd3NoMDataNoIndBound8Dom_props hdom).2 bs ds hbs hdec d hd
            rw [hEq] at hb; cases hb⟩⟩)
    hTc4 hSlabFit hArenaFit

/-- Direct projection of `v2All5Tc4Fuse_checkSingleFileStd3_nonInd_fullCic_tc4Le_closed` onto
`lkSfV2SingleFileStd3DeclContainsPost`. -/
theorem v2All5Tc4Fuse_checkSingleFileStd3_nonInd_declContains_tc4Le_closed
    {semL2 semL2Plain : Env → Env} {stepCost minFloor maxB stepCostP minFloorP maxBP : Nat}
    {semAt semAtP : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    {pCb pExec nbTbl cntPtr mvPtr mvLenPtr : BitVec 64} {mTbl : Mem 64}
    {slabLen maxArena : Nat}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64]))
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec)
    (hStInit : Γ0.Has "lk_tc_state_init" lkTcStateInitExtSpec)
    (hStDest : Γ0.Has "lk_tc_state_destroy" lkTcStateDestroyExtSpec)
    (hHkInit : Γ0.Has "lk_cpp0_accel_hooks_init" lkCpp0AccelHooksInitSpec)
    (hΨAdM : v2ObsCodeSpecMono Ψ_ad) (hΨAdA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (hPresΓ0 : ∀ g a b xs m P E, m.inter ro.mem = ∅ → Γ0 g a b xs m P E →
      Γ0 g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hPresΨad : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_ad p a b xs m P E →
      Ψ_ad p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b)) (hΨM1 : ∀ p a b, SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hPresL2 : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoL2 : ∀ g a b xs m P Q E,
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m Q E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (hTbl : SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧ ∃ Rro, (Eq mTbl ⋆ Rro) ro.mem)
    (hTblAddr : ro.addr "lk_sf_native_bin_table" = some nbTbl)
    (hCntAddr : ro.addr "lk_sf_native_bin_count" = some cntPtr)
    (hCntMem : ∃ Rro, (cell64 cntPtr 1#64 ⋆ Rro) ro.mem)
    (hMvAddr : ro.addr "lk_sf_v2_builtin_mv_bytes" = some mvPtr)
    (hMvNe : mvPtr ≠ 0#64) (hMvMem : ∃ Rro, (bytes mvPtr mv_kissat ⋆ Rro) ro.mem)
    (hMvLenAddr : ro.addr "lk_sf_v2_builtin_mv_len_val" = some mvLenPtr)
    (hMvLenMem : ∃ Rro, (cell64 mvLenPtr 2018#64 ⋆ Rro) ro.mem)
    (hCbAddr : ro.codeAddr "lk_sf_v2_accel_cb" = some pCb)
    (hExAddr : ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hPresPlain : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoPlain : ∀ g a b xs m P Q E,
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m Q E)
    (hPresΨ : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_inner p a b xs m P E →
      Ψ_inner p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hCb0 : pCb ≠ 0#64) (hTblNe : nbTbl ≠ 0#64)
    (hCb : ∀ xs m Q X,
      (m.inter ro.mem = ∅ →
        sfV2AccelCbEnv ro Ψ_inner (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro)
          "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X) →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hAdRo : ∀ {pChk pES pIP pDE pAI : BitVec 64},
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      pAI ≠ 0#64 ∧
      (∀ {g as bs p xs m Q X},
        ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
         (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
        sfV2AdTcEnv ro Ψ_tc semL2
          (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
          g as bs xs m Q (fun _ _ _ _ => False) →
        Ψ_ad p as bs xs m Q X) ∧
      (∀ xs m0 Q0 X0,
        sfV2SimpleIndEnv ro Ψ_ind
          (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
            (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns))
          "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0
          (fun _ _ _ _ => False) →
        Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0 X0))
    (hAdOps : ∃ pChk pES pIP pDE pAI, lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hTc4 : v2ModeVTc4EntrySoundLe ro
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)))
    (hSlabFit : slabLen < 2 ^ 64) (hArenaFit : maxArena < 2 ^ 64) :
    ArenaSpecLiftNoWrap ro.mem (lkSfV2SingleFileStd3Abi slabLen)
      (lkSfV2SingleFileStd3NoMDataNoIndBound8Dom slabLen maxArena)
      lkSfV2SingleFileStd3DeclContainsPost
      (foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostFns "lk_sf_v2_check_single_file_std3"
        [i64, i64, i64, i64, i64] [i64]) := by
  intro ins hdom inBufs scrBufs hin hscr hnwIn hnwScr m0 hm hdisjRo
  have hFull := v2All5Tc4Fuse_checkSingleFileStd3_nonInd_fullCic_tc4Le_closed api apiPlain ro
    Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad hnd hxb hL1 hL1Ro hShortNm hGd hStInit hStDest hHkInit hΨAdM
    hΨAdA hM0 hA0 hPresΓ0 hPresΨad hΨM hΨM1 hΨLe hPresL2 hMonoL2 hΨNb hCkM hDqM hTbl hTblAddr
    hCntAddr hCntMem hMvAddr hMvNe hMvMem hMvLenAddr hMvLenMem hCbAddr hExAddr hB hBP hPresPlain
    hMonoPlain hPresΨ hCb0 hTblNe hCb hAdRo hAdOps hTc4 hSlabFit hArenaFit
    ins hdom inBufs scrBufs hin hscr hnwIn hnwScr m0 hm hdisjRo
  refine v2Drv_foldFnEnv_post_mono ro Ψ_ad lkSfV2AdPostFns Γ0
    (fun g a b x mx P Q0 E hp hi => hM0 g a b x mx P Q0 E hi hp)
    _ _ _ _ _ _ _ _ hFull fun ⟨rc, ⟨⟩⟩ m' ⟨outs, hRead, h1, h2, h3⟩ =>
      ⟨outs, hRead, h1, h2, ?_⟩
  cases h0 : ins[0]? with
  | none => trivial
  | some bs => rw [h0] at h3; exact fun hrc => sfBytesSoundFullCicCastB8_to_declContains (h3 hrc)

/-- **Headline 2 — Unified All-5-Declaration-Kinds (Axioms, Definitions, Theorems, Quotients,
AND Inductive Types) 0-Obstruction Arch-Free Theorem
(`v2All5Tc4Fuse_checkSingleFileStd3_all5_tc4Le_indLeaf_closed`):**
over `lkSfV2SingleFileStd3NoMDataAll5FusedDom slabLen maxArena` (covering 100% of malformed
streams, empty `[]`, ALL bound-8 non-inductive streams, ALL inductive-only streams,
`[Eq, quotDecl]`, AND mixed all-5 streams `[idProp, idPropThm, Nat]`!), executing REAL LIVE
Kissat Mode-V (`mvLen = 2018#64 ≠ 0#64`, `hooks = blk + 400#64 ≠ 0#64`), proves simultaneous
total memory safety (`XPost := False`, `0` leaks, `8`-byte `hits`) +
**`lkSfV2SingleFileStd3DeclContainsPost`** (`WFStd3CastB`, `TrEnvCastB`, `EnvFreshAligned`,
`LkEnvContainsDecl ∧ VEnvContainsDecl`, `¬ ∃ t, HasTypeCastB ... False`). Beyond the standard
arch-free wiring hypotheses, its ONLY remaining semantic/domain leaves are
**`hTc4 : v2ModeVTc4EntrySoundLe ro Γ2`** and **`hIndExtract : v2IndObsAdAddIndLeaf`** (plus
`hSlabFit`, `hArenaFit`)! -/
theorem v2All5Tc4Fuse_checkSingleFileStd3_all5_tc4Le_indLeaf_closed
    {semL2 semL2Plain : Env → Env} {stepCost minFloor maxB stepCostP minFloorP maxBP : Nat}
    {semAt semAtP : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    {pCb pExec nbTbl cntPtr mvPtr mvLenPtr : BitVec 64} {mTbl : Mem 64}
    {slabLen maxArena : Nat}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64]))
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec)
    (hStInit : Γ0.Has "lk_tc_state_init" lkTcStateInitExtSpec)
    (hStDest : Γ0.Has "lk_tc_state_destroy" lkTcStateDestroyExtSpec)
    (hHkInit : Γ0.Has "lk_cpp0_accel_hooks_init" lkCpp0AccelHooksInitSpec)
    (hΨAdM : v2ObsCodeSpecMono Ψ_ad) (hΨAdA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (hPresΓ0 : ∀ g a b xs m P E, m.inter ro.mem = ∅ → Γ0 g a b xs m P E →
      Γ0 g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hPresΨad : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_ad p a b xs m P E →
      Ψ_ad p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b)) (hΨM1 : ∀ p a b, SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hPresL2 : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoL2 : ∀ g a b xs m P Q E,
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m Q E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (hTbl : SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧ ∃ Rro, (Eq mTbl ⋆ Rro) ro.mem)
    (hTblAddr : ro.addr "lk_sf_native_bin_table" = some nbTbl)
    (hCntAddr : ro.addr "lk_sf_native_bin_count" = some cntPtr)
    (hCntMem : ∃ Rro, (cell64 cntPtr 1#64 ⋆ Rro) ro.mem)
    (hMvAddr : ro.addr "lk_sf_v2_builtin_mv_bytes" = some mvPtr)
    (hMvNe : mvPtr ≠ 0#64) (hMvMem : ∃ Rro, (bytes mvPtr mv_kissat ⋆ Rro) ro.mem)
    (hMvLenAddr : ro.addr "lk_sf_v2_builtin_mv_len_val" = some mvLenPtr)
    (hMvLenMem : ∃ Rro, (cell64 mvLenPtr 2018#64 ⋆ Rro) ro.mem)
    (hCbAddr : ro.codeAddr "lk_sf_v2_accel_cb" = some pCb)
    (hExAddr : ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hPresPlain : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoPlain : ∀ g a b xs m P Q E,
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m Q E)
    (hPresΨ : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_inner p a b xs m P E →
      Ψ_inner p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hCb0 : pCb ≠ 0#64) (hTblNe : nbTbl ≠ 0#64)
    (hCb : ∀ xs m Q X,
      (m.inter ro.mem = ∅ →
        sfV2AccelCbEnv ro Ψ_inner (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro)
          "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X) →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hAdRo : ∀ {pChk pES pIP pDE pAI : BitVec 64},
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      pAI ≠ 0#64 ∧
      (∀ {g as bs p xs m Q X},
        ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
         (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
        sfV2AdTcEnv ro Ψ_tc semL2
          (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
          g as bs xs m Q (fun _ _ _ _ => False) →
        Ψ_ad p as bs xs m Q X) ∧
      (∀ xs m0 Q0 X0,
        sfV2SimpleIndEnv ro Ψ_ind
          (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
            (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns))
          "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0
          (fun _ _ _ _ => False) →
        Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0 X0))
    (hAdOps : ∃ pChk pES pIP pDE pAI, lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hTc4 : v2ModeVTc4EntrySoundLe ro
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)))
    (hIndExtract : ∀ {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI dP : BitVec 64}
        {cCap oCap : Nat} {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
        {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
        {lkenv : LkEnv} {env : Spec.VEnv} {H1 : LkHeapMap} {extCO : AllocMap}
        {ex_i hBag_i rest_i : Bag} {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData}
        {mH_i m3 : Mem 64},
      v2IndObsAdAddIndLeaf ro Ψ_ad rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI dP
        cCap oCap lps np tys isU budSub bud oc lkenv env H1 extCO ex_i hBag_i rest_i ed_i td_i
        mH_i m3)
    (hSlabFit : slabLen < 2 ^ 64) (hArenaFit : maxArena < 2 ^ 64) :
    ArenaSpecLiftNoWrap ro.mem (lkSfV2SingleFileStd3Abi slabLen)
      (lkSfV2SingleFileStd3NoMDataAll5FusedDom slabLen maxArena)
      lkSfV2SingleFileStd3DeclContainsPost
      (foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostFns "lk_sf_v2_check_single_file_std3"
        [i64, i64, i64, i64, i64] [i64]) := by
  exact ft_checkSingleFileStd3_core (PostS := SfStreamSoundDeclContainsCastB8) api apiPlain ro
    Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad hnd hxb hL1 hL1Ro hShortNm hGd hStInit hStDest hHkInit hΨAdM
    hΨAdA hM0 hA0 hPresΓ0 hPresΨad hΨM hΨM1 hΨLe hPresL2 hMonoL2 hΨNb hCkM hDqM hTbl hTblAddr
    hCntAddr hCntMem hMvAddr hMvNe hMvMem hMvLenAddr hMvLenMem hCbAddr hExAddr hB hBP hPresPlain
    hMonoPlain hPresΨ hCb0 hTblNe hCb hAdRo hAdOps
    (fun ins hdom =>
      ⟨hdom, fun _ _ _ _ => ⟨sfStreamSoundFullCicCastB8_to_declContains, Or.inr ⟨id, hIndExtract⟩⟩⟩)
    hTc4 hSlabFit hArenaFit

/-- **Compile-Time `#eval`-Verified `0`-Hypothesis Arch-Free All-5 + TC4Le Fusion Witness
(`v2All5Tc4Fuse_archFree_zero_hyp_witness`, `raw & whnf isForall = false`):**
certifies (with ZERO binders!):
1. Concrete mixed all-5 stream `[idProp, idPropThm, Nat]` (`v2All5BothNatLksfBytes`): exact
   decoding, membership in `lkSfV2SingleFileStd3NoMDataAll5FusedDom`, AND constructive
   `SfBytesSoundDeclContainsCastB8 v2All5BothNatLksfBytes`!
2. Concrete inductive-only `[Nat]` (`v2IndObsNatLksfBytes`): exact decoding, membership in
   `lkSfV2SingleFileStd3NoMDataAll5FusedDom`, `LkDeclStd3GateOk`, AND constructive
   `SfBytesSoundDeclContainsCastB8`!
3. Constructive `V2NonIndGEnvState boundedHierarchy8` + `SfBudDownClosed` on `[idProp, idPropThm]`!
-/
theorem v2All5Tc4Fuse_archFree_zero_hyp_witness :
    sfDecodeFilePure v2All5BothNatLksfBytes =
      some [v2IndObsIdPropDecl, v2IndObsIdPropThmDecl, v2IndObsNatDecl] ∧
    lkSfV2SingleFileStd3NoMDataAll5FusedDom (1024 * 1024) maxNativeArenaBytes
      #[v2All5BothNatLksfBytes] = true ∧
    SfBytesSoundDeclContainsCastB8 v2All5BothNatLksfBytes ∧
    sfDecodeFilePure v2IndObsNatLksfBytes = some [v2IndObsNatDecl] ∧
    lkSfV2SingleFileStd3NoMDataAll5FusedDom (1024 * 1024) maxNativeArenaBytes
      #[v2IndObsNatLksfBytes] = true ∧
    LkDeclStd3GateOk LkHeapMap.empty LkDecodeEnvData.empty v2IndObsNatDecl ∧
    SfBytesSoundDeclContainsCastB8 v2IndObsNatLksfBytes ∧
    (let nm1 := lkNameToVName gfIdPropVal.toConstantVal.name
     let nm2 := lkNameToVName gfIdPropThmVal.toConstantVal.name
     let ty1' : VExpr := .forallE (.sort .zero) (.sort .zero)
     let val1' : VExpr := .lam (.sort .zero) (.bvar 0)
     let ty2' : VExpr := .forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))
     let bud1 := Env.DeclCicBridge.budDefn8 VBudget.empty nm1 0 ty1' val1' tcOkVal3
     let bud2 := Env.DeclCicBridge.budThm8 bud1 nm2 tcOkVal3
     let env1 := (Spec.VEnv.empty.addConstRaw nm1 ⟨0, ty1'⟩).addDefEq
       ⟨0, .const nm1 (VLevel.params 0), val1', ty1'⟩
     let env2 := env1.addConstRaw nm2 ⟨0, ty2'⟩
     V2NonIndGEnvState boundedHierarchy8 bud2 env2 ∧ SfBudDownClosed bud2) :=
  ⟨v2All5BothNat_decode, v2All5BothNat_dom, v2All5BothNat_sound_constructive,
   v2IndObs_nat_decode, lkSfV2SingleFileStd3NoMDataIndOnlyDom_sub_all5Fused v2IndObs_nat_dom,
   v2IndObs_nat_gate_ok, v2IndObs_nat_sound_constructive,
   v2Tc4Discharge_part1_zero_hyp_witness.1⟩

end

-- Compile-time `MetaM` zero-hypothesis (`isForall = false` raw & `Meta.whnf`, every whnf conjunct
-- non-trivial: `isTrue = false`, `isFalse = false`) guard!
#eval show Lean.Meta.MetaM Unit from do
  let ci ← Lean.getConstInfo ``v2All5Tc4Fuse_archFree_zero_hyp_witness
  let raw := ci.type
  let wh ← Lean.Meta.whnf raw
  if raw.isForall || wh.isForall then
    throwError "v2All5Tc4Fuse_archFree_zero_hyp_witness must have 0 binders!"
  let rec checkConj (e : Lean.Expr) : Lean.Meta.MetaM Unit := do
    let w ← Lean.Meta.whnf e
    if w.isAppOfArity ``And 2 then
      checkConj (w.getArg! 0); checkConj (w.getArg! 1)
    else
      if w.isConstOf ``True || w.isConstOf ``False then
        throwError "Trivial True/False conjunct in v2All5Tc4Fuse_archFree_zero_hyp_witness!"
  checkConj wh
  Lean.logInfo "UnivV2All5Tc4FuseTop OK: 0-hyp (raw & whnf, non-trivial) verified!"

#assert_std3 v2All5Tc4Fuse_checkSingleFileStd3_nonInd_fullCic_tc4Le_closed
#assert_std3 v2All5Tc4Fuse_checkSingleFileStd3_nonInd_declContains_tc4Le_closed
#assert_std3 v2All5Tc4Fuse_checkSingleFileStd3_all5_tc4Le_indLeaf_closed
#assert_std3 v2All5Tc4Fuse_archFree_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5Tc4FuseTop
