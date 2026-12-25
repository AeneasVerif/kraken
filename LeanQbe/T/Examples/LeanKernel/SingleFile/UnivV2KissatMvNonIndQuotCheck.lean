/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatMvNonIndQuotBuild
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundPlain
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesQuotCheck
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireIndBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2EnvMut
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2Builders
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotAst
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotCheck
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpDet
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpTable
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpExprEq
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpClean
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivProofGateCoreSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeBuild
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Clean
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Unconditional `quotInit = false` `.quotDecl` Soundness on Aligned Two-Zone State
(`SingleFile/UnivV2KissatMvNonIndQuotCheck`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Closes the `quotInit = false` first-time `.quotDecl` initialization branch directly on the
concrete aligned two-zone state (`LkTwoZoneExtInv rt H LkPersistMap.empty ext` + `v2HeapInv` +
`v2AlignEnvInv` + `v2EnvExtSplit` + `SfDeclLoopInvCastB`) for **ARBITRARY `ext : AllocMap`**
(superseding the legacy `sfEnvAddQuot0Spec` whose inner `lkQuotMk*Spec` OOM branches hardcoded
`lkDecCoreSpec` / `ext = AllocMap.empty`, with **ZERO `hQuotInitFalse`** and **ZERO
`¬ MultiMayOom`** assumptions!):

1. **`sfV2Align_envAddQuot_sound_initFalse` & `sfV2Align_envAddQuot_sound_uncond`:**
   executes REAL compiled `sfCanonΓL1 lkSfRtLiveMod ro "lk_env_add_quot"` across BOTH
   `quotInit = false` (full `lean__check_eq_type` + 4 freshness checks + exact `Quot`/`Quot.mk`/
   `Quot.lift`/`Quot.ind` AST construction + 4 `lk_env_add_const` installations +
   `lk_env_mark_quot_init` + clean-bit update + full OOM/error rollback) AND `quotInit = true`
   (idempotent), proving `rc = 0#32 → ∃ lkenv', lkEnvAddQuotPure lkenv = .ok lkenv' ∧ ...`!
2. **`sfV2Align_addDecl_quot_sound_uncond`:**
   discharges real compiled `foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"` on
   `decl = .quotDecl` (`declPtr = 9#64`) for BOTH `quotInit = false` AND `quotInit = true`,
   delivering `WFStd3CastB`, `TrEnvCastB`, `EnvFreshAligned`, `env.LE`, `LkEnvContainsDecl`,
   `VEnvContainsDecl`, `LkHeapLeOn`, `SfScratchOwned`, `SfLiveEnvCore`, AND `Q3`!
3. **`sfV2Plain_hAdSound_nonInd_discharged_noQuotInitHyp` &
   `sfV2Plain_hAdSound_nonInd_discharged_noQuotInitHyp_std3`:**
   eliminates `hQuotInitFalse` completely from MR 195's `sfV2Plain_hAdSound_nonInd_discharged`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatMvNonIndQuotCheck

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Name Core.Level Core.Expr Core.Abstract Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Quot Env.Std3CleanCacheC0 Env.Std3CleanCacheWp Env.Spec
open Env.Environment Env.ProofsEnv Env.ProofsDecl Env.ProofsEnvMut Env.ProofsUpstreamBase
open Env.AddDecl Env.AddDeclProofs Env.DeclCicBridge Env.InductiveCicBridge
open Env.QuotProofs (SpecMono lkCps lkCps_mono lkExpVoidCps lkExpValCps
  lkExpectedEqType lkExpectedEqReflType lkQuotType lkQuotMkType lkQuotLiftType lkQuotIndType
  lkQuotVal lkQuotMkVal lkQuotLiftVal lkQuotIndVal lkQuotCheckEqTypePure lkEnvAddQuotPure)
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open TypeChecker.Spec TypeChecker.EngineProofs TypeChecker.EngineWpFullRec
open TypeChecker.EngineWpFullCic
open TypeChecker.EngineWpCore (t1 t2 t3)
open Kernel KernelV2 Wp Wp2
open FullWpCanon FullWpDecode FullWpL1Env FullWpL1Check FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaDriverWpBase UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeAddDeclBase (lkEnvAddDeclExtSpec sfCanonΓL1_has_quot_err_of_env_rc)
open UnivAddDeclLeafTotalSafeBase (list_sublist_of_filter_eq_lt lkQuotAll_sub_rtCoreEnv_lt)
open UnivAddDeclLeafTotalSafeStructBase (lkExprCheckStructuralSafeSpec)
open UnivLeafUpdQuotSafeUpd (lkEnvUpdateCleanSingleSafeSpec)
open UnivLeafQuotSafeCore (lkEnvAddQuotSafeSpec)
open UnivAddDeclOwned (LkEnvProbeWf)
open UnivAddDeclCoreWp (lkDeclLevelParams)
open UnivAddDeclCoreWpBase (LkEnvCleanBitDelta)
open UnivAddDeclCoreWpTable (lkEnvFindSlot_ne_none_of_probeWf lkEnvRehashFold_props
  lkEnvFindInsertSlot_set_props)
open UnivAddDeclIndWpBase (SfScratchOwned SfLiveEnvCore)
open UnivAddDeclIndWp (SfSupportedDecl SfDeclStepExtFrame)
open UnivArenaSnapWpClean (sfEnvIsEntryCleanLiveRoSpec sfCanonΓL1_has_env_is_entry_clean_liveRo)
open UnivArenaSnapWpZone (sfOpsLkHeapDenFramedZone)
open UnivArenaSnapWpZoneOps (sfEnvAddConst0Spec)
open UnivTcCicUnifiedWpExprEq (lkExprEqvHeapSpec)
open UnivProofGateCoreSafeBase (sfCanonΓL1_has_expr_eqv_heap_safe)
open UnivMpzBoundLeBase (lkHeapReachPart)
open UnivAddDeclCoreWpQuotCheck (liveCtor_field_det)
open UnivAddDeclCoreWpDet (liveNameIn_eq_of_upNameAt)
open UnivLeafQuotSafeBase (sfCanonΓL1_has_env_is_quot_init sfCanonΓL1_has_env_mark_quot_init
  sfCanonΓL1_has_cinfo_is_induct sfCanonΓL1_has_cinfo_val sfCanonΓL1_has_induct_val_ctors
  sfCanonΓL1_has_list_length sfCanonΓL1_has_env_find_rt_local)
open UnivLeafQuotSafeBuild (lkQuotBytes LkQuotNameSpecOk)
open UnivTcCicEnvWpBase (liveCtor_sep lkEnvFindSlot_some_props)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcCicUnifiedWpBase (SfUnifiedTcCfg)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LiveFootprint BorrowStepH)
open UnivTcBudgetStepSoundLift (sfTcCompiledExtEnv)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcEnvBridgeBase (CodeSpecLe)
open UnivTcFullCicBase UnivTcFullCicCic UnivTcFullCicCic2 UnivTcFullCicCic3 UnivTcFullCicCastEnv
open UnivSingleFileDeclLoop (SfDeclLoopInvCastB)
open UnivV2AccelTcPlugRo (LkMpzAllocClosedOn)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2AccelSoundBase UnivV2AccelSoundTop
open UnivV2AccelSoundL2Lift (sfV2CanonΨ1b)
open UnivV2Std3GateWpBase (lkSfV2DeclDepthNoMDataSpec)
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv LkDeclStd3GateOk lkV2IndMkShortNameEqSpec)
open UnivV2IndObsBase (v2ObsCodeSpecMono v2ObsCodeSpecAll v2ObsEnvPostMono v2ObsEnvAll
  v2ObsEnvConj)
open UnivV2CapstoneSoundStepBase (lkSfV2AdPostPreDeclHooks)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken v2HeapInv_add_scalar
  v2HeapInv_strictSub v2HeapInv_inc v2HeapInv_dec)
open UnivV2SimpleIndSafeSpecs (v2EnvExtSplit v2EnvExtSplit_of_add v2EnvExtSplit_to_extFramed
  v2EnvEraseSpec v2LevelMkParamSpec v2ListConsSpec)
open UnivV2CapstoneWireInd2Builders (sfCanonΓL1_has_v2_level_mk_param)
open UnivV2CapstoneWireInd2EnvMut (sfCanonΓL1_has_v2_env_erase)
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignEnvInv_mono)
open UnivV2LoopAlignPostLeavesBase (sfCanonΓL1_has_dec_extCore)
open UnivV2LoopAlignPostLeavesQuotBuild1
open UnivV2LoopAlignPostLeavesQuotCheck
open UnivV2LoopAlignPostLeavesUnsync (v2AdPlainAlignRunMem)
open UnivV2QuotAndNonIndSoundDeclContains
open UnivV2QuotAndNonIndSoundPlainAddDecl
open UnivV2QuotAndNonIndSoundPlain
open UnivV2KissatMvNonIndQuotBuild
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

attribute [local irreducible] sfCanonΓL1 sfV2AdTcEnv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2KissatMvNonIndQuotCheck leaked arch imports: {arch.toList}"

/-! ## 0. Private Semantic Env-Matching & Hash-Table Reflection Helpers -/

/-- Exact reflection between `LkDecodeEnvData` and semantic `LkEnv` on heap `H`. -/
@[expose] public def qi_envMatches (H : LkHeapMap) (ed : LkDecodeEnvData) (lkenv : LkEnv) : Prop :=
  ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit ∧
  ed.tl.toNat = lkenv.trustLevel ∧
  (∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
    ∃ nm ci, LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
      LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) ∧
  (∀ nm ci, lkenv.find? nm = some ci →
    ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
      LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci)

private theorem qi_slot_reach_in_bag {H : LkHeapMap} {ed : LkDecodeEnvData} {ent : LkEnvSlot}
    (hent : ent ∈ ed.slots) (hst : (ent.state &&& 3#64) = 1#64) :
    HeapReach H (rcSupp ed.bag) ent.name ∧ HeapReach H (rcSupp ed.bag) ent.cinfo := by
  have go : ∀ ss : List LkEnvSlot, ent ∈ ss → (ent.state &&& 3#64) = 1#64 →
      0 < bagOfEnvSlots ss ent.name ∧ 0 < bagOfEnvSlots ss ent.cinfo := by
    intro ss; induction ss with
    | nil => intro hm; cases hm
    | cons x xs ih =>
      intro hm hst0; dsimp only [bagOfEnvSlots]
      rcases List.mem_cons.mp hm with rfl | htl
      · rw [ite_eq_left hst0]
        exact ⟨bagAdd_pos_left (bagSingle_pos _),
          bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))⟩
      · by_cases hx : (x.state &&& 3#64) = 1#64
        · rw [ite_eq_left hx]; obtain ⟨h1, h2⟩ := ih htl hst0
          exact ⟨bagAdd_pos_right (bagAdd_pos_right h1), bagAdd_pos_right (bagAdd_pos_right h2)⟩
        · rw [ite_eq_right hx]; exact ih htl hst0
  obtain ⟨h1, h2⟩ := go ed.slots hent hst
  exact ⟨TwoZoneReach.root h1, TwoZoneReach.root h2⟩

public theorem qi_envMatches_mono_on {H H' : LkHeapMap} {ed : LkDecodeEnvData} {lkenv : LkEnv}
    (hle : LkHeapLeOn (HeapReach H (rcSupp ed.bag)) H H')
    (hm : qi_envMatches H ed lkenv) : qi_envMatches H' ed lkenv := by
  rcases hm with ⟨hqi, htl, hsnd, hcmp⟩
  refine ⟨hqi, htl, fun ent hent hst => ?_, fun nm ci hf => ?_⟩
  · obtain ⟨nm, ci, hnm, hh, hci, hcn, hfind⟩ := hsnd ent hent hst
    obtain ⟨hRn, hRc⟩ := qi_slot_reach_in_bag (H := H) hent hst
    exact ⟨nm, ci, liveNameIn_mono_on hle (heapClosed_reach _ _) hRn hnm, hh,
      liveCInfoIn_mono_on hle (heapClosed_reach _ _) hRc hci, hcn, hfind⟩
  · obtain ⟨ent, hent, hst, hnm, hh, hci⟩ := hcmp nm ci hf
    obtain ⟨hRn, hRc⟩ := qi_slot_reach_in_bag (H := H) hent hst
    exact ⟨ent, hent, hst, liveNameIn_mono_on hle (heapClosed_reach _ _) hRn hnm, hh,
      liveCInfoIn_mono_on hle (heapClosed_reach _ _) hRc hci⟩

private theorem qi_envMatches_cleanDelta {H : LkHeapMap} {ed : LkDecodeEnvData}
    {slots' : List LkEnvSlot} {lkenv : LkEnv}
    (hD : LkEnvCleanBitDelta ed.slots slots') (hm : qi_envMatches H ed lkenv) :
    qi_envMatches H { ed with slots := slots' } lkenv := by
  have hAnd3 : ∀ st : BitVec 64, ((st ||| 0x100000000#64) &&& 3#64) = (st &&& 3#64) := fun st =>
    UnivAddDeclCoreWpTable.cleanBit_and3_eq st
  rcases hm with ⟨hqi, htl, hsnd, hcmp⟩
  refine ⟨hqi, htl, fun ent hent hst => ?_, fun nm ci hf => ?_⟩
  · obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hent
    have hi : i < ed.slots.length := hD.1 ▸ hi'
    rcases hD.2 i hi hi' with heq | ⟨_, heq⟩
    · rw [heq] at hst ⊢; exact hsnd _ (List.getElem_mem hi) hst
    · rw [heq] at hst ⊢; rw [hAnd3] at hst
      exact hsnd (ed.slots[i]'hi) (List.getElem_mem hi) hst
  · obtain ⟨ent, hent, hst, hnm, hh, hci⟩ := hcmp nm ci hf
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hent
    have hi' : i < slots'.length := hD.1.symm ▸ hi
    refine ⟨slots'[i]'hi', List.getElem_mem hi', ?_⟩
    rcases hD.2 i hi hi' with heq | ⟨_, heq⟩
    · rw [heq]; exact ⟨hst, hnm, hh, hci⟩
    · rw [heq, hAnd3]; exact ⟨hst, hnm, hh, hci⟩

public theorem qi_packed_eq :
    v2QuotPackedName .anonymous 0x0002000200007145#64 = lkStrName1 "Eq" :=
  congrArg (LkName.str .anonymous) (UnivAddDeclCoreWpQuotAst.packed_bytes_toUTF8 _ "Eq" rfl)
public theorem qi_packed_quot :
    v2QuotPackedName .anonymous 0x00040004746F7551#64 = lkStrName1 "Quot" :=
  congrArg (LkName.str .anonymous) (UnivAddDeclCoreWpQuotAst.packed_bytes_toUTF8 _ "Quot" rfl)
public theorem qi_packed_quot_mk :
    v2QuotPackedName (lkStrName1 "Quot") 0x0002000200006B6D#64 = lkStrName2 "Quot" "mk" :=
  congrArg (LkName.str (lkStrName1 "Quot"))
    (UnivAddDeclCoreWpQuotAst.packed_bytes_toUTF8 _ "mk" rfl)
public theorem qi_packed_quot_lift :
    v2QuotPackedName (lkStrName1 "Quot") 0x000400047466696C#64 = lkStrName2 "Quot" "lift" :=
  congrArg (LkName.str (lkStrName1 "Quot"))
    (UnivAddDeclCoreWpQuotAst.packed_bytes_toUTF8 _ "lift" rfl)
public theorem qi_packed_quot_ind :
    v2QuotPackedName (lkStrName1 "Quot") 0x0003000300646E69#64 = lkStrName2 "Quot" "ind" :=
  congrArg (LkName.str (lkStrName1 "Quot"))
    (UnivAddDeclCoreWpQuotAst.packed_bytes_toUTF8 _ "ind" rfl)
public theorem qi_packed_u :
    v2QuotPackedName .anonymous 0x0001000100000075#64 = lkStrName1 "u" :=
  congrArg (LkName.str .anonymous) (UnivAddDeclCoreWpQuotAst.packed_bytes_toUTF8 _ "u" rfl)
public theorem qi_packed_v :
    v2QuotPackedName .anonymous 0x0001000100000076#64 = lkStrName1 "v" :=
  congrArg (LkName.str .anonymous) (UnivAddDeclCoreWpQuotAst.packed_bytes_toUTF8 _ "v" rfl)

private theorem qi_envSlots_det :
    ∀ {base : BitVec 64} {s1 s2 : List LkEnvSlot} {R1 R2 : Mem 64 → Prop} {m : Mem 64},
      s1.length = s2.length → (lkEnvSlots base s1 ⋆ R1) m → (lkEnvSlots base s2 ⋆ R2) m →
      s1 = s2
  | _, [], [], _, _, _, _, _, _ => rfl
  | _, [], _ :: _, _, _, _, hl, _, _ => by cases hl
  | _, _ :: _, [], _, _, _, hl, _, _ => by cases hl
  | base, a :: as, b :: bs, R1, R2, m, hl, h1, h2 => by
    simp only [lkEnvSlots] at h1 h2
    rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
    unfold LkEnvSlot.atPtr at h1 h2
    have e0 : a0 = b0 := Option.some.inj
      ((loadVal_cell64 (by fperm h1)).symm.trans (loadVal_cell64 (by fperm h2)))
    have e1 : a1 = b1 := Option.some.inj
      ((loadVal_cell64 (by fperm h1)).symm.trans (loadVal_cell64 (by fperm h2)))
    have e2 : a2 = b2 := Option.some.inj
      ((loadVal_cell64 (by fperm h1)).symm.trans (loadVal_cell64 (by fperm h2)))
    have e3 : a3 = b3 := Option.some.inj
      ((loadVal_cell64 (by fperm h1)).symm.trans (loadVal_cell64 (by fperm h2)))
    subst e0 e1 e2 e3
    exact congrArg _ (qi_envSlots_det (Nat.succ.inj hl) (by fperm h1) (by fperm h2))

private theorem qi_envFullMem_det {env es1 cap1 len1 tm1 ver1 up1 ug1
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

private theorem qi_envMem_to_full_slots {H : LkHeapMap} {ext : AllocMap} {envPtr : BitVec 64}
    {ed : LkDecodeEnvData} {R : Mem 64 → Prop} {m : Mem 64}
    (hEnv : sfSafeEnvInv (H, ext) envPtr ed) (hm : (ed.mem (H, ext) envPtr ⋆ R) m) :
    ∃ RF, (lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen ⋆
      (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆ RF) m := by
  obtain ⟨Slack, _, hmSp⟩ := q4_env_split_clean hEnv hm
  exact ⟨Slack ⋆ R, by fperm hmSp⟩

private theorem qi_slots_eq_entries {base : BitVec 64} {s1 : List LkEnvSlot}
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

private theorem qi_entries_eq_slots :
    ∀ (base : BitVec 64) (s : List LkEnvSlot),
      lkEnvEntriesMem base (s.map fun x => ⟨x.name, x.hash, x.cinfo, x.state⟩) =
        lkEnvSlots base s
  | _, [] => rfl
  | base, a :: as => by
    simp only [List.map_cons, lkEnvEntriesMem, lkEnvSlots, LkEnvEntryVal.atPtr, LkEnvSlot.atPtr]
    rw [qi_entries_eq_slots (base + 32#64) as]

public theorem qi_envMatches_of_loopInv {rt envPtr : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {R_bag : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (hEnv : v2AlignEnvInv (H, ext) envPtr ed)
    (hRef : LkEnvDataReflectsLkEnv H ed lkenv)
    (hV2 : v2HeapInv H R_bag)
    (hm : (ed.mem (H, ext) envPtr ⋆ F) m)
    (hInv : SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H m) :
    qi_envMatches H ed lkenv := by
  obtain ⟨Fsem, hSem⟩ := hInv.2.2.2.2.2
  obtain ⟨mEL, mPL, huL, hdL, ⟨_, es', cap', len', tomb', ver', upGen', qi', tl', slots',
    hqi', htl', hsl', hcne', hsnd', hcmp', hmEL⟩, hPL⟩ := sep_iff.mp (by
      dsimp only [lkConcreteHeapDen] at hSem; fperm hSem : (lkEnvLiveMem H envPtr lkenv ⋆ _) m)
  have hZAtR : (lkEnvFullMem envPtr es' cap' len' tomb' qi' tl' ver' 0#64 upGen' ⋆
      (if cap' = 0#64 then emp else lkEnvEntriesMem es' slots') ⋆ Eq mPL) m := by
    have t := sep_iff.mpr ⟨mEL, mPL, huL, hdL, hmEL, rfl⟩; unfold lkEnvFullMem; fperm t
  obtain ⟨RF, hRF⟩ := qi_envMem_to_full_slots hEnv.1 (by fperm hm)
  have hDet := qi_envFullMem_det (by fperm hRF) (by fperm hZAtR)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl⟩ := hDet
  have hSlEq : slots' = ed.slots.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩ := by
    by_cases hc0 : ed.cap = 0#64
    · have hes0 : ed.es = 0#64 := Classical.byContradiction fun hne => by
        have := (hEnv.1.2.2 hne).1; rw [hc0] at this; simp at this
      rw [List.eq_nil_of_length_eq_zero (l := slots') (by rw [hsl', hc0]; rfl),
        (hEnv.1.2.1 hes0).2.2.2.1]; rfl
    · have hesNe : ed.es ≠ 0#64 := hcne' hc0
      rw [ite_eq_right hc0] at hRF hZAtR
      exact qi_slots_eq_entries (by rw [(hEnv.1.2.2 hesNe).2.2.2.2.2.2.1, hsl'])
        (by fperm hRF) (by fperm hZAtR)
  have hSnd : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ nm ci, LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci := by
    intro ent hent hu
    have hes : ed.es ≠ 0#64 := fun h0 => by rw [(hEnv.1.2.1 h0).2.2.2.1] at hent; cases hent
    obtain ⟨nm, ci, hnm, hh, hci, hcn⟩ := (hEnv.1.2.2 hes).2.2.2.2.2.2.2.2.2.2.1 ent hent hu
    exact ⟨nm, ci, hnm, hh, hci, hcn, hRef nm ci ⟨ent, hent, hu, hnm, hci, hcn⟩⟩
  refine ⟨hqi', htl', hSnd, fun nm ci hf => ?_⟩
  obtain ⟨ent, hent, hu, hnm, _, _⟩ := hcmp' nm ci hf
  rw [hSlEq] at hent; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hent
  obtain ⟨nm0, ci0, hnm0, hh0, hci0, _, hf0⟩ := hSnd s hs hu
  have hnmEq := liveNameIn_func hV2.1.1 hnm0 hnm
  subst hnmEq
  have hciEq := Option.some.inj (hf0.symm.trans hf); subst hciEq
  exact ⟨s, hs, hu, hnm0, hh0, hci0⟩

public theorem qi_to_liveEnvCore {rt envPtr : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {lkenv : LkEnv} {F : Mem 64 → Prop} {m : Mem 64}
    (hCs : ∀ p o, H p = some o → LkObjCsSzWf o)
    (hEnv : v2AlignEnvInv (H, ext) envPtr ed)
    (hMatch : qi_envMatches H ed lkenv)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ ed.mem (H, ext) envPtr ⋆ F) m) :
    ∃ F_sl : Mem 64 → Prop,
      (SfLiveEnvCore (lkConcreteHeapDen rt) H envPtr lkenv ⋆ F ⋆ F_sl) m := by
  have hPersEmp : LkPersistMem LkPersistMap.empty = emp := by
    funext mx; apply propext
    exact ⟨fun ⟨a, _, hdA, hE⟩ => by
        have ha : a = [] := by
          cases a with
          | nil => rfl
          | cons p _ => obtain ⟨_, h⟩ := (hdA p).mpr List.mem_cons_self; cases h
        subst ha; exact hE.2,
      fun h => ⟨[], List.nodup_nil, fun _ => ⟨(fun ⟨_, h⟩ => nomatch h), (fun h => nomatch h)⟩,
        ⟨(fun _ _ h => nomatch h), h⟩⟩⟩
  have hTZtoCore : ∀ mZ, LkTwoZoneExtInv rt H LkPersistMap.empty ext mZ →
      ∃ Fz : Mem 64 → Prop, (LkLiveHeapInvCore rt H ⋆ Fz) mZ := by
    intro mZ ⟨_, hZ0⟩; rw [hPersEmp, sep_emp] at hZ0
    rcases hZ0 with ⟨regs, live, rm, addrs, dsRest, dsCap, hnd, _, _, hdomH, _, _, _, _, _, _, _,
      _, hobjWf, _, hmZone⟩
    refine ⟨lkDelStackMem rm [] dsRest dsCap ⋆ lkHeapObjsMem LkHeapMap.empty [], ?_⟩
    exact sep_mono (P := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs)
      (fun _ hm => ⟨regs, live, rm, addrs, hnd, hdomH, fun p o hp => by
        have hw := hobjWf p o (Or.inl hp)
        exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hCs p o hp,
          hw.2.2.2.2.2.2⟩, hm⟩) (by fperm hmZone)
  obtain ⟨Slack, _, hmSp⟩ := q4_env_split_clean hEnv.1 (by fperm hm :
    (ed.mem (H, ext) envPtr ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m)
  obtain ⟨hsl, hcapP, _⟩ := q4_env_table_props hEnv.1
  rcases hMatch with ⟨hqi, htl, hsnd, hcmp⟩
  have hEnvLive : ∀ mE,
      (lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen ⋆
        (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots)) mE →
      lkEnvLiveMem H envPtr lkenv mE := fun mE hmE => by
    refine ⟨hEnv.1.1, ed.es, ed.cap, ed.len, ed.tombs, ed.ver, ed.upGen, ed.qi, ed.tl,
      ed.slots.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩, hqi, htl, by simp [hsl],
      fun hc => (hcapP hc).1, fun ent hent hst => ?_, fun nm ci hf => ?_, ?_⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hent; exact hsnd s hs hst
    · obtain ⟨s, hs, hst, hnm, hh, hci⟩ := hcmp nm ci hf
      exact ⟨⟨s.name, s.hash, s.cinfo, s.state⟩, List.mem_map_of_mem hs, hst, hnm, hh, hci⟩
    · by_cases hc0 : ed.cap = 0#64
      · rw [ite_eq_left hc0] at hmE ⊢; unfold lkEnvFullMem at hmE; fperm hmE
      · rw [ite_eq_right hc0] at hmE ⊢; rw [qi_entries_eq_slots]
        unfold lkEnvFullMem at hmE; fperm hmE
  obtain ⟨Fz, h1⟩ := sep_ex_l.mp (sep_mono (P := LkTwoZoneExtInv rt H LkPersistMap.empty ext)
    hTZtoCore (by fperm hmSp))
  refine ⟨Slack ⋆ Fz, ?_⟩
  have h2 := sep_mono
    (P := lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen ⋆
      (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots)) hEnvLive (by fperm h1)
  dsimp only [SfLiveEnvCore, lkConcreteHeapDen]; fperm h2

public theorem qi_twoZoneExt_to_scratchOwn {rt sz p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hext : ext p = some (allocCap sz.toNat))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    sfScratchOwn rt sz p m := by
  obtain ⟨mZ, mF, hu, hd, ⟨_, hZ0⟩, hF⟩ := sep_iff.mp hm
  obtain ⟨mC, mP, huC, hdC, hC, _⟩ := sep_iff.mp hZ0
  rcases hC with ⟨regs, live, rm, addrs, dsRest, dsCap, _, _, _, _, _, _, _, _, _, _, _,
    hrawInLive, _, _, hmC⟩
  have hmMh : (MultiHeapInv rt regs live ⋆
      (lkRtMetaMem rt rm ⋆ lkDelStackMem rm [] dsRest dsCap ⋆
       lkHeapObjsMem H addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mP ⋆ Eq mF)) m := by
    have t1 := sep_iff.mpr ⟨mC, mP, huC, hdC, hmC, rfl⟩
    have t2 := sep_iff.mpr ⟨mZ, mF, hu, hd, t1, rfl⟩; fperm t2
  exact ⟨regs, live, _, hmMh, hrawInLive p _ hext⟩

/-! ## 1. Exact Semantic Sub-Callees of `lean__env_add_quot` (`sfCanonΓL1`) -/

@[expose] public def qi_quotMkNameExpSpec : Spec [i64, i64, i64] [.bool, i64, i32] :=
  fun (rt, pre, spec, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (vPre : LkName) (F : Mem 64 → Prop),
      LkQuotNameSpecOk spec ∧ v2HeapInv H R ∧ LkExtFramed ext F ∧
      LiveNameIn H pre vPre ∧ (pre ≠ 1#64 → HeapReach H (rcSupp R) pre) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (ok : Bool) (r : BitVec 64) (err : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (if ok then rcAdd1 R r else R) →
        (ok = true → r ≠ 0#64 ∧ LiveNameIn H' r (v2QuotPackedName vPre spec)) →
        (ok = false → err ≠ 0#32) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (ok, r, err, ()) m'

@[expose] public def qi_quotMkCinfoExpSpec : Spec [i64, i64, i64, i64, i32] [.bool, i64, i32] :=
  fun (rt, nm, lps, ty, kind, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (nmV : LkName) (lpsV : List LkName)
      (tyE : LkExpr) (F : Mem 64 → Prop),
      v2HeapInv H (v2OptAdd R ty) ∧ LkExtFramed ext F ∧
      LiveNameIn H nm nmV ∧ LiveLpsIn H lps lpsV ∧ v2OptExprEq H ty tyE ∧
      HeapReach H (rcSupp R) nm ∧ HeapReach H (rcSupp R) lps ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (ok : Bool) (r : BitVec 64) (err : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (if ok then rcAdd1 R r else R) →
        (ok = true → r ≠ 0#64 ∧
          LiveCInfoIn H' r (.quotInfo ⟨⟨nmV, lpsV, tyE⟩, v2QuotKindOfU32 kind⟩)) →
        (ok = false → err ≠ 0#32) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (ok, r, err, ()) m'

@[expose] public def qi_quotCheckFreshSpec : Spec [i64, i64, i64, i64] [.bool, i32] :=
  fun (rt, _pool, envRaw, nm, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (nmV : LkName) (envD : LkDecodeEnvData)
      (lkenv : LkEnv) (F : Mem 64 → Prop),
      sfSafeEnvInv (H, ext) envRaw envD ∧ qi_envMatches H envD lkenv ∧
      LiveNameIn H nm nmV ∧ HeapReach H (rcSupp R) nm ∧
      v2HeapInv H (bagAdd envD.bag R) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envD.mem (H, ext) envRaw ⋆ F) m ∧
      ∀ (ok : Bool) (err : BitVec 32),
        (ok = true → lkenv.contains nmV = false) → (ok = false → err ≠ 0#32) → Q (ok, err, ()) m

@[expose] public def qi_checkEqTypeSpec : Spec [i64, i64, i64] [.bool, i32] :=
  fun (rt, _pool, envRaw, ()) m Q _ =>
    if rt = 0#64 ∨ envRaw = 0#64 then Q (false, 13#32, ()) m
    else
      ∃ (H : LkHeapMap) (ext : AllocMap) (rest : Bag) (envD : LkDecodeEnvData)
        (lkenv : LkEnv) (F : Mem 64 → Prop),
        v2AlignEnvInv (H, ext) envRaw envD ∧ qi_envMatches H envD lkenv ∧
        v2HeapInv H (bagAdd envD.bag rest) ∧
        LkExtFramed ext (envD.mem (H, ext) envRaw ⋆ F) ∧
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envD.mem (H, ext) envRaw ⋆ F) m ∧
        ∀ (ok : Bool) (err : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
          LkHeapLeOn (HeapReach H (rcSupp (bagAdd envD.bag rest))) H H' →
          v2AlignEnvInv (H', ext) envRaw envD →
          qi_envMatches H' envD lkenv →
          v2HeapInv H' (bagAdd envD.bag rest) →
          (ok = true → lkQuotCheckEqTypePure lkenv = true) →
          (ok = false → err ≠ 0#32) →
          (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ envD.mem (H', ext) envRaw ⋆ F) m' →
          Q (ok, err, ()) m'

@[expose] public def qi_quotAddConstSpec : Spec [i64, i64, i64, i64] [.bool, i32] :=
  fun (rt, _pool, envRaw, ciPtr, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (qv : LkQuotVal) (envD : LkDecodeEnvData)
      (lkenv : LkEnv) (F : Mem 64 → Prop),
      rt ≠ 0#64 ∧ v2AlignEnvInv (H, ext) envRaw envD ∧ qi_envMatches H envD lkenv ∧
      lkenv.find? qv.toConstantVal.name = none ∧
      LiveCInfoIn H ciPtr (.quotInfo qv) ∧ HeapReach H (rcSupp R) ciPtr ∧
      v2HeapInv H (bagAdd envD.bag R) ∧ v2EnvExtSplit ext envRaw envD F ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envD.mem (H, ext) envRaw ⋆ F) m ∧
      ∀ (ok : Bool) (err : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (envD' : LkDecodeEnvData)
        (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        (∀ q c, (∀ mF, F mF → q ∈ mF) → ext q = some c → ext' q = some c) →
        (∀ q c, ext' q = some c →
          (envD'.es ≠ 0#64 ∧ q = envD'.es) ∨
          ((envD.es ≠ 0#64 → q ≠ envD.es) ∧ ext q = some c)) →
        v2EnvExtSplit ext' envRaw envD' F →
        v2AlignEnvInv (H', ext') envRaw envD' →
        v2HeapInv H' (bagAdd envD'.bag R) →
        (ok = true →
          ∃ lkenv', lkenv.addConst (.quotInfo qv) = some lkenv' ∧ qi_envMatches H' envD' lkenv') →
        (ok = false → err ≠ 0#32) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ envD'.mem (H', ext') envRaw ⋆ F) m' →
        Q (ok, err, ()) m'

@[expose] public def qi_envEraseOptSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, pool, env, nm, ()) m Q X =>
    if nm = 0#64 then Q (0#32, ()) m else v2EnvEraseSpec (rt, pool, env, nm, ()) m Q X

public theorem qi_has_env_erase_opt (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_erase" qi_envEraseOptSpec := by
  rintro ⟨rt, pool, env, nm, ⟨⟩⟩ m Q X h
  dsimp only [qi_envEraseOptSpec] at h
  by_cases h0 : nm = 0#64
  · rw [ite_eq_left h0] at h; subst h0
    refine sfCanonΓL1_has_env_erase_ext ro hnd (rt, pool, env, 0#64, ()) m Q X ?_
    dsimp only [lkEnvEraseExtSpec]; rw [ite_eq_left (Or.inr rfl)]; exact h
  · rw [ite_eq_right h0] at h
    exact sfCanonΓL1_has_v2_env_erase ro hnd (rt, pool, env, nm, ()) m Q X h

public theorem qi_has_quot_mk_name_exp (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lean__quot_mk_name_exp" qi_quotMkNameExpSpec := by
  have hQ : List.Sublist [lk_quot_mk_name, lean__quot_mk_name_exp] lkQuot_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_quot_mk_name" || f.name == "lean__quot_mk_name_exp") rfl
  have hSub : List.Sublist ([lk_quot_mk_name] ++ [lean__quot_mk_name_exp]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_quot_mk_name]) (f := lean__quot_mk_name_exp)
    hSub (by t_kernel_rfl) lean__quot_mk_name_exp_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  dsimp [lean__quot_mk_name_exp]; rintro ⟨rt, pre, spec, ⟨⟩⟩ m Q
    ⟨H, ext, R, vPre, F, hSp, hInv, hFr, hPre, hRPre, hm, hQ⟩
  unfold Func.wp lean__quot_mk_name_exp_body
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_name_exact ro hnd
  dsimp only [vals, Arg.val, v2QuotMkNameExactSpec]
  refine ⟨H, ext, R, vPre, F, hSp, hInv, hFr, hPre, hRPre, hm, fun r H' m' hle hInv' hr hm' => ?_⟩
  by_cases hr0 : r = 0#64
  · subst hr0; rw [qb_optAdd_0] at hInv'
    c0_hsteps; exact hQ false 0#64 15#32 H' m' hle hInv' (fun h => by cases h)
      (fun _ => by decide) hm'
  · rw [qb_optAdd_ne hr0] at hInv'
    c0_hsteps; exact hQ true r 0#32 H' m' hle hInv' (fun _ => ⟨hr0, hr hr0⟩)
      (fun h => by cases h) hm'

public theorem qi_has_quot_mk_cinfo_exp (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lean__quot_mk_cinfo_exp" qi_quotMkCinfoExpSpec := by
  have hQ : List.Sublist [lk_quot_mk_cinfo, lean__quot_mk_cinfo_exp] lkQuot_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_quot_mk_cinfo" || f.name == "lean__quot_mk_cinfo_exp") rfl
  have hSub : List.Sublist ([lk_quot_mk_cinfo] ++ [lean__quot_mk_cinfo_exp]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_quot_mk_cinfo]) (f := lean__quot_mk_cinfo_exp)
    hSub (by t_kernel_rfl) lean__quot_mk_cinfo_exp_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  dsimp [lean__quot_mk_cinfo_exp]; rintro ⟨rt, nm, lps, ty, kind, ⟨⟩⟩ m Q
    ⟨H, ext, R, nmV, lpsV, tyE, F, hInv, hFr, hnm, hlps, hty, hRnm, hRlps, hm, hQ⟩
  unfold Func.wp lean__quot_mk_cinfo_exp_body
  apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_cinfo_exact ro hnd
  dsimp only [vals, Arg.val, v2QuotMkCinfoExactSpec]
  refine ⟨H, ext, R, nmV, lpsV, tyE, F, hInv, hFr, hnm, hlps, hty, hRnm, hRlps, hm,
    fun r H' m' hle hInv' hr hm' => ?_⟩
  by_cases hr0 : r = 0#64
  · subst hr0; rw [qb_optAdd_0] at hInv'
    c0_hsteps; exact hQ false 0#64 15#32 H' m' hle hInv' (fun h => by cases h)
      (fun _ => by decide) hm'
  · rw [qb_optAdd_ne hr0] at hInv'
    c0_hsteps; exact hQ true r 0#32 H' m' hle hInv' (fun _ => ⟨hr0, hr hr0⟩)
      (fun h => by cases h) hm'

private theorem qi_find_local_exact {rt pool envRaw nmPtr : BitVec 64} {H : LkHeapMap}
    {ext : AllocMap} {R : Bag} {d : LkDecodeEnvData} {lkenv : LkEnv} {nm : LkName}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hEnv : sfSafeEnvInv (H, ext) envRaw d) (hMatch : qi_envMatches H d lkenv)
    (hInv : v2HeapInv H (bagAdd d.bag R)) (hNm : LiveNameIn H nmPtr nm)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ d.mem (H, ext) envRaw ⋆ F) m)
    (hQ : ∀ ci : BitVec 64,
      (ci = 0#64 ∧ lkenv.find? nm = none ∨
       ∃ ciV : LkConstInfo, lkenv.find? nm = some ciV ∧ LiveCInfoIn H ci ciV ∧
         HeapReach H (rcSupp d.bag) ci) →
      Q (ci, ()) m) :
    UnivTcCicEnvWpBase.lkSfEnvFindLocalSpec (pool, envRaw, nmPtr, ()) m Q X := by
  have hnmNe : nmPtr ≠ 0#64 := by
    cases nm with
    | anonymous => rw [hNm]; decide
    | str _ _ | num _ _ => rcases hNm with ⟨_, _, hc, _⟩; exact hc.1
  dsimp only [UnivTcCicEnvWpBase.lkSfEnvFindLocalSpec]
  rw [ite_eq_right (not_or.mpr ⟨hEnv.1, hnmNe⟩)]
  obtain ⟨w, mObjOk, mObjBad, hRoOk, hBad, hmSp, _⟩ :=
    UnivV2AccelTcPlugRo.plug_twoZoneExt_split_goodMpz hInv.1 (by fperm hm :
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (d.mem (H, ext) envRaw ⋆ F)) m)
  have hmSp' : (Eq mObjOk ⋆ Eq mObjBad ⋆ (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      d.mem (H, ext) envRaw ⋆ F)) m := by fperm hmSp
  have hUpOf : ∀ {q : BitVec 64} {qn : LkName}, LiveNameIn H q qn →
      UpNameAt m q qn :=
    fun hq => UnivV2AccelTcPlugRo.plug_liveName_to_upNameAt hRoOk hBad hInv.1.2.2.2.2.1 hmSp' hq
  obtain ⟨mE, mRest, hu, hd, hEm, _⟩ := sep_iff.mp (by fperm hm :
    (d.mem (H, ext) envRaw ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m)
  unfold LkDecodeEnvData.mem at hEm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hEm
    have hcap0 := (hEnv.2.1 hes).1
    have hnil := (hEnv.2.1 hes).2.2.2.1
    have hM0 : (lkEnvFullMem envRaw 0#64 0#64 d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        Eq mRest) m := by
      have t := sep_iff.mpr ⟨mE, mRest, hu, hd, hEm.2.2, rfl⟩; rwa [hcap0] at t
    refine ⟨0#64, 0#64, _, by unfold lkEnvFullMem lkEnvStructMem at hM0; fperm hM0, ?_⟩
    rw [ite_eq_right (by decide)]
    have hNone : lkenv.find? nm = none := by
      cases hf : lkenv.find? nm with
      | none => rfl
      | some ci => obtain ⟨e, he, _⟩ := hMatch.2.2.2 nm ci hf; rw [hnil] at he; cases he
    exact hQ 0#64 (Or.inl ⟨rfl, hNone⟩)
  · rw [ite_eq_right hes] at hEm
    obtain ⟨hcapPos, hpow, hclt, _, _, htok, hsl, _, _, hpwf, hliveS, _, _⟩ := hEnv.2.2 hes
    rw [htok] at hEm; rcases hEm with ⟨_, _, hMemE⟩
    have hcapNe : d.cap ≠ 0#64 := fun h => by rw [h] at hcapPos; simp at hcapPos
    have hAll : (lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        lkEnvSlots d.es d.slots ⋆
        (lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)) ⋆
          Eq mRest)) m := by
      have t := sep_iff.mpr ⟨mE, mRest, hu, hd, hMemE, rfl⟩; fperm t
    refine ⟨d.es, d.cap, _, by unfold lkEnvFullMem lkEnvStructMem at hAll; fperm hAll, ?_⟩
    rw [ite_eq_left ⟨hcapNe, hes⟩]
    classical
    let kns : Nat → Option LkName := fun i =>
      if hi : i < d.slots.length then
        if hst : ((d.slots[i]'hi).state &&& 3#64) = 1#64 then
          some (Classical.choose (hliveS _ (List.getElem_mem hi) hst))
        else none
      else none
    have hKnsEq : ∀ (i : Nat) (hi : i < d.slots.length)
        (hst : ((d.slots[i]'hi).state &&& 3#64) = 1#64)
        (qn : LkName), LiveNameIn H (d.slots[i]'hi).name qn → kns i = some qn := by
      intro i hi hst qn hqn
      dsimp only [kns]; rw [dite_eq_left hi, dite_eq_left hst]
      obtain ⟨_, hnm0, _, _, _⟩ := Classical.choose_spec (hliveS _ (List.getElem_mem hi) hst)
      exact congrArg some (liveNameIn_func hInv.1.1 hnm0 hqn)
    have hMeta : LkEnvSlotsMeta m d.slots kns := fun i hi => by
      dsimp only [kns]; rw [dite_eq_left hi]
      by_cases hst : ((d.slots[i]'hi).state &&& 3#64) = 1#64
      · rw [dite_eq_left hst]
        obtain ⟨_, hnm0, _, _, _⟩ := Classical.choose_spec (hliveS _ (List.getElem_mem hi) hst)
        have hne0 : (d.slots[i]'hi).name ≠ 0#64 := by
          cases hnm0' : Classical.choose (hliveS _ (List.getElem_mem hi) hst) with
          | anonymous => rw [hnm0'] at hnm0; rw [hnm0]; decide
          | str _ _ | num _ _ => rw [hnm0'] at hnm0; rcases hnm0 with ⟨_, _, hc, _⟩; exact hc.1
        exact fun _ => ⟨_, rfl, hne0, hUpOf hnm0⟩
      · rw [dite_eq_right hst]; exact fun h => absurd h hst
    refine ⟨d.slots, kns, nm, _, hpow, by omega, hsl, by fperm hAll, hUpOf hNm, hMeta, ?_⟩
    cases hpr : lkEnvFindSlot d.slots kns nm.hash nm (d.cap - 1#64)
        (nm.hash &&& (d.cap - 1#64)) d.cap.toNat with
    | none =>
      dsimp only
      have hNone : lkenv.find? nm = none := by
        cases hf : lkenv.find? nm with
        | none => rfl
        | some ci =>
          exfalso
          obtain ⟨ent, hent, hst, hnmE, hhE, _⟩ := hMatch.2.2.2 nm ci hf
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hent
          exact lkEnvFindSlot_ne_none_of_probeWf hcapNe hpow hsl hpwf hj hst hhE
            (hKnsEq j hj hst nm hnmE) hpr
      exact hQ 0#64 (Or.inl ⟨rfl, hNone⟩)
    | some j =>
      dsimp only
      have ⟨hjlt, hjst, _, hknsJ⟩ := lkEnvFindSlot_some_props d.slots kns nm.hash nm
        (d.cap - 1#64) d.cap.toNat (nm.hash &&& (d.cap - 1#64)) j hpr
      rw [getElem!_pos d.slots j hjlt]
      obtain ⟨nmJ, ciV, hnmJ, _, hCi, _, hfindJ⟩ := hMatch.2.2.1 _ (List.getElem_mem hjlt) hjst
      have hEqNm : nmJ = nm := Option.some.inj ((hKnsEq j hjlt hjst nmJ hnmJ).symm.trans hknsJ)
      subst hEqNm
      exact hQ _ (Or.inr ⟨ciV, hfindJ, hCi, (qi_slot_reach_in_bag (List.getElem_mem hjlt) hjst).2⟩)

public theorem qi_has_quot_check_fresh (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lean__quot_check_fresh" qi_quotCheckFreshSpec := by
  have hE : List.Sublist [lk_env_contains] lkSfEnvLocalCore_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_env_contains") rfl
  have hQ : List.Sublist [lean__quot_check_fresh] lkQuot_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lean__quot_check_fresh") rfl
  have hSub : List.Sublist ([lk_env_contains] ++ [lean__quot_check_fresh]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt (List.nil_sublist _) (List.nil_sublist _) hE
      (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_env_contains]) (f := lean__quot_check_fresh)
    hSub (by t_kernel_rfl) lean__quot_check_fresh_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  dsimp [lean__quot_check_fresh]; rintro ⟨rt, pool, envRaw, nm, ⟨⟩⟩ m Q
    ⟨H, ext, R, nmV, envD, lkenv, F, hEnv, hMatch, hnm, _, hInv, hm, hQ⟩
  unfold Func.wp lean__quot_check_fresh_body
  apply wp_call_of_spec; apply sfCanonΓL1_has_env_contains_local ro hnd
  dsimp only [vals, Arg.val, lkSfEnvContainsLocalSpec, TypeChecker.EngineWpState.lkCps]
  have hFind : ∀ {Q' : Post [i64]},
      (∀ (ci : BitVec 64),
        ((ci = 0#64 ∧ lkenv.find? nmV = none) ∨
         (∃ ciV, lkenv.find? nmV = some ciV ∧ LiveCInfoIn H ci ciV ∧
           HeapReach H (rcSupp envD.bag) ci)) → Q' (ci, ()) m) →
      Wp.lkSfEnvFindLocalSpec (pool, envRaw, nm, ()) m Q' (fun _ _ _ _ => False) :=
    fun hk => qi_find_local_exact (pool := pool) (X := fun _ _ _ _ => False)
      hEnv hMatch hInv hnm hm hk
  refine hFind fun ci hci => ?_
  rcases hci with ⟨rfl, hNone⟩ | ⟨ciV, _, hCi, _⟩
  · c0_hsteps
    exact hQ true 0#32 (fun _ => by simp [LkEnv.contains, hNone]) (fun h => by cases h)
  · have hciNe : ci ≠ 0#64 := by
      cases ciV <;> (rcases hCi with ⟨_, hc, _⟩; exact hc.1)
    rw [ite_eq_left hciNe]
    c0_hsteps; exact hQ false 2#32 (fun h => by cases h) (fun _ => by decide)

private def qi_simpleExpr : LkExpr → Prop
  | .bvar _ | .sort _ | .const _ _ => True
  | .app f a => qi_simpleExpr f ∧ qi_simpleExpr a
  | .forallE _ t b _ => qi_simpleExpr t ∧ qi_simpleExpr b
  | _ => False

private theorem qi_simpleExpr_expEq (u : LkName) : qi_simpleExpr (lkExpectedEqType u) := by
  simp [lkExpectedEqType, Env.QuotProofs.lkQuotRelTy, qi_simpleExpr]

private theorem qi_simpleExpr_expRefl (u : LkName) : qi_simpleExpr (lkExpectedEqReflType u) := by
  simp [lkExpectedEqReflType, qi_simpleExpr]

private theorem qi_simpleExpr_of_eqv_l : ∀ {a b : LkExpr}, qi_simpleExpr a →
    a.eqv b = true → qi_simpleExpr b
  | .bvar _, .bvar _, _, _ => trivial
  | .sort _, .sort _, _, _ => trivial
  | .const _ _, .const _ _, _, _ => trivial
  | .app f1 a1, .app f2 a2, ⟨hf, ha⟩, h => by
    simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at h
    exact ⟨qi_simpleExpr_of_eqv_l hf h.1, qi_simpleExpr_of_eqv_l ha h.2⟩
  | .forallE _ t1 b1 _, .forallE _ t2 b2 _, ⟨ht, hb⟩, h => by
    simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at h
    exact ⟨qi_simpleExpr_of_eqv_l ht h.1.2, qi_simpleExpr_of_eqv_l hb h.2⟩
  | .bvar _, .fvar _, _, h | .bvar _, .mvar _, _, h | .bvar _, .sort _, _, h
  | .bvar _, .const _ _, _, h | .bvar _, .app _ _, _, h | .bvar _, .lam _ _ _ _, _, h
  | .bvar _, .forallE _ _ _ _, _, h | .bvar _, .letE _ _ _ _ _, _, h | .bvar _, .lit _, _, h
  | .bvar _, .mdata _ _, _, h | .bvar _, .proj _ _ _, _, h
  | .sort _, .bvar _, _, h | .sort _, .fvar _, _, h | .sort _, .mvar _, _, h
  | .sort _, .const _ _, _, h | .sort _, .app _ _, _, h | .sort _, .lam _ _ _ _, _, h
  | .sort _, .forallE _ _ _ _, _, h | .sort _, .letE _ _ _ _ _, _, h | .sort _, .lit _, _, h
  | .sort _, .mdata _ _, _, h | .sort _, .proj _ _ _, _, h
  | .const _ _, .bvar _, _, h | .const _ _, .fvar _, _, h | .const _ _, .mvar _, _, h
  | .const _ _, .sort _, _, h | .const _ _, .app _ _, _, h | .const _ _, .lam _ _ _ _, _, h
  | .const _ _, .forallE _ _ _ _, _, h | .const _ _, .letE _ _ _ _ _, _, h
  | .const _ _, .lit _, _, h | .const _ _, .mdata _ _, _, h | .const _ _, .proj _ _ _, _, h
  | .app _ _, .bvar _, _, h | .app _ _, .fvar _, _, h | .app _ _, .mvar _, _, h
  | .app _ _, .sort _, _, h | .app _ _, .const _ _, _, h | .app _ _, .lam _ _ _ _, _, h
  | .app _ _, .forallE _ _ _ _, _, h | .app _ _, .letE _ _ _ _ _, _, h | .app _ _, .lit _, _, h
  | .app _ _, .mdata _ _, _, h | .app _ _, .proj _ _ _, _, h
  | .forallE _ _ _ _, .bvar _, _, h | .forallE _ _ _ _, .fvar _, _, h
  | .forallE _ _ _ _, .mvar _, _, h | .forallE _ _ _ _, .sort _, _, h
  | .forallE _ _ _ _, .const _ _, _, h | .forallE _ _ _ _, .app _ _, _, h
  | .forallE _ _ _ _, .lam _ _ _ _, _, h | .forallE _ _ _ _, .letE _ _ _ _ _, _, h
  | .forallE _ _ _ _, .lit _, _, h | .forallE _ _ _ _, .mdata _ _, _, h
  | .forallE _ _ _ _, .proj _ _ _, _, h => by simp [LkExpr.eqv, LkExpr.eqWith] at h
  | .fvar _, _, hs, _ | .mvar _, _, hs, _ | .lam _ _ _ _, _, hs, _
  | .letE _ _ _ _ _, _, hs, _ | .lit _, _, hs, _ | .mdata _ _, _, hs, _
  | .proj _ _ _, _, hs, _ => False.elim hs

private theorem qi_simpleExpr_of_eqv_r : ∀ {a b : LkExpr}, qi_simpleExpr b →
    a.eqv b = true → qi_simpleExpr a
  | .bvar _, .bvar _, _, _ => trivial
  | .sort _, .sort _, _, _ => trivial
  | .const _ _, .const _ _, _, _ => trivial
  | .app f1 a1, .app f2 a2, ⟨hf, ha⟩, h => by
    simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at h
    exact ⟨qi_simpleExpr_of_eqv_r hf h.1, qi_simpleExpr_of_eqv_r ha h.2⟩
  | .forallE _ t1 b1 _, .forallE _ t2 b2 _, ⟨ht, hb⟩, h => by
    simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at h
    exact ⟨qi_simpleExpr_of_eqv_r ht h.1.2, qi_simpleExpr_of_eqv_r hb h.2⟩
  | .fvar _, .bvar _, _, h | .mvar _, .bvar _, _, h | .sort _, .bvar _, _, h
  | .const _ _, .bvar _, _, h | .app _ _, .bvar _, _, h | .lam _ _ _ _, .bvar _, _, h
  | .forallE _ _ _ _, .bvar _, _, h | .letE _ _ _ _ _, .bvar _, _, h | .lit _, .bvar _, _, h
  | .mdata _ _, .bvar _, _, h | .proj _ _ _, .bvar _, _, h
  | .bvar _, .sort _, _, h | .fvar _, .sort _, _, h | .mvar _, .sort _, _, h
  | .const _ _, .sort _, _, h | .app _ _, .sort _, _, h | .lam _ _ _ _, .sort _, _, h
  | .forallE _ _ _ _, .sort _, _, h | .letE _ _ _ _ _, .sort _, _, h | .lit _, .sort _, _, h
  | .mdata _ _, .sort _, _, h | .proj _ _ _, .sort _, _, h
  | .bvar _, .const _ _, _, h | .fvar _, .const _ _, _, h | .mvar _, .const _ _, _, h
  | .sort _, .const _ _, _, h | .app _ _, .const _ _, _, h | .lam _ _ _ _, .const _ _, _, h
  | .forallE _ _ _ _, .const _ _, _, h | .letE _ _ _ _ _, .const _ _, _, h
  | .lit _, .const _ _, _, h | .mdata _ _, .const _ _, _, h | .proj _ _ _, .const _ _, _, h
  | .bvar _, .app _ _, _, h | .fvar _, .app _ _, _, h | .mvar _, .app _ _, _, h
  | .sort _, .app _ _, _, h | .const _ _, .app _ _, _, h | .lam _ _ _ _, .app _ _, _, h
  | .forallE _ _ _ _, .app _ _, _, h | .letE _ _ _ _ _, .app _ _, _, h | .lit _, .app _ _, _, h
  | .mdata _ _, .app _ _, _, h | .proj _ _ _, .app _ _, _, h
  | .bvar _, .forallE _ _ _ _, _, h | .fvar _, .forallE _ _ _ _, _, h
  | .mvar _, .forallE _ _ _ _, _, h | .sort _, .forallE _ _ _ _, _, h
  | .const _ _, .forallE _ _ _ _, _, h | .app _ _, .forallE _ _ _ _, _, h
  | .lam _ _ _ _, .forallE _ _ _ _, _, h | .letE _ _ _ _ _, .forallE _ _ _ _, _, h
  | .lit _, .forallE _ _ _ _, _, h | .mdata _ _, .forallE _ _ _ _, _, h
  | .proj _ _ _, .forallE _ _ _ _, _, h => by simp [LkExpr.eqv, LkExpr.eqWith] at h
  | _, .fvar _, hs, _ | _, .mvar _, hs, _ | _, .lam _ _ _ _, hs, _
  | _, .letE _ _ _ _ _, hs, _ | _, .lit _, hs, _ | _, .mdata _ _, hs, _
  | _, .proj _ _ _, hs, _ => False.elim hs

private theorem qi_expr_eqv_symm_simple : ∀ {a b : LkExpr}, qi_simpleExpr a →
    a.eqv b = true → b.eqv a = true
  | .bvar i1, .bvar i2, _, h => by simp [LkExpr.eqv, LkExpr.eqWith] at h ⊢; exact h.symm
  | .sort u1, .sort u2, _, h => by simp [LkExpr.eqv, LkExpr.eqWith] at h ⊢; exact h.symm
  | .const n1 us1, .const n2 us2, _, h => by
    simp [LkExpr.eqv, LkExpr.eqWith] at h ⊢; exact ⟨h.1.symm, h.2.symm⟩
  | .app f1 a1, .app f2 a2, ⟨hf, ha⟩, h => by
    simp [LkExpr.eqv, LkExpr.eqWith] at h ⊢
    exact ⟨qi_expr_eqv_symm_simple hf h.1, qi_expr_eqv_symm_simple ha h.2⟩
  | .forallE _ t1 b1 _, .forallE _ t2 b2 _, ⟨ht, hb⟩, h => by
    simp [LkExpr.eqv, LkExpr.eqWith] at h ⊢
    exact ⟨qi_expr_eqv_symm_simple ht h.1, qi_expr_eqv_symm_simple hb h.2⟩
  | .bvar _, .fvar _, _, h | .bvar _, .mvar _, _, h | .bvar _, .sort _, _, h
  | .bvar _, .const _ _, _, h | .bvar _, .app _ _, _, h | .bvar _, .lam _ _ _ _, _, h
  | .bvar _, .forallE _ _ _ _, _, h | .bvar _, .letE _ _ _ _ _, _, h | .bvar _, .lit _, _, h
  | .bvar _, .mdata _ _, _, h | .bvar _, .proj _ _ _, _, h
  | .sort _, .bvar _, _, h | .sort _, .fvar _, _, h | .sort _, .mvar _, _, h
  | .sort _, .const _ _, _, h | .sort _, .app _ _, _, h | .sort _, .lam _ _ _ _, _, h
  | .sort _, .forallE _ _ _ _, _, h | .sort _, .letE _ _ _ _ _, _, h | .sort _, .lit _, _, h
  | .sort _, .mdata _ _, _, h | .sort _, .proj _ _ _, _, h
  | .const _ _, .bvar _, _, h | .const _ _, .fvar _, _, h | .const _ _, .mvar _, _, h
  | .const _ _, .sort _, _, h | .const _ _, .app _ _, _, h | .const _ _, .lam _ _ _ _, _, h
  | .const _ _, .forallE _ _ _ _, _, h | .const _ _, .letE _ _ _ _ _, _, h
  | .const _ _, .lit _, _, h | .const _ _, .mdata _ _, _, h | .const _ _, .proj _ _ _, _, h
  | .app _ _, .bvar _, _, h | .app _ _, .fvar _, _, h | .app _ _, .mvar _, _, h
  | .app _ _, .sort _, _, h | .app _ _, .const _ _, _, h | .app _ _, .lam _ _ _ _, _, h
  | .app _ _, .forallE _ _ _ _, _, h | .app _ _, .letE _ _ _ _ _, _, h | .app _ _, .lit _, _, h
  | .app _ _, .mdata _ _, _, h | .app _ _, .proj _ _ _, _, h
  | .forallE _ _ _ _, .bvar _, _, h | .forallE _ _ _ _, .fvar _, _, h
  | .forallE _ _ _ _, .mvar _, _, h | .forallE _ _ _ _, .sort _, _, h
  | .forallE _ _ _ _, .const _ _, _, h | .forallE _ _ _ _, .app _ _, _, h
  | .forallE _ _ _ _, .lam _ _ _ _, _, h | .forallE _ _ _ _, .letE _ _ _ _ _, _, h
  | .forallE _ _ _ _, .lit _, _, h | .forallE _ _ _ _, .mdata _ _, _, h
  | .forallE _ _ _ _, .proj _ _ _, _, h => by simp [LkExpr.eqv, LkExpr.eqWith] at h
  | .fvar _, _, hs, _ | .mvar _, _, hs, _ | .lam _ _ _ _, _, hs, _
  | .letE _ _ _ _ _, _, hs, _ | .lit _, _, hs, _ | .mdata _ _, _, hs, _
  | .proj _ _ _, _, hs, _ => False.elim hs

private theorem qi_expr_eqv_trans_simple : ∀ {a b c : LkExpr}, qi_simpleExpr a →
    a.eqv b = true → b.eqv c = true → a.eqv c = true := by
  intro a
  induction a with
  | bvar i1 =>
    intro b c _ h1 h2
    cases b <;> cases c <;> simp [LkExpr.eqv, LkExpr.eqWith] at h1 h2 ⊢
    exact h1.trans h2
  | sort u1 =>
    intro b c _ h1 h2
    cases b <;> cases c <;> simp [LkExpr.eqv, LkExpr.eqWith] at h1 h2 ⊢
    exact h1.trans h2
  | const n1 us1 =>
    intro b c _ h1 h2
    cases b <;> cases c <;> simp [LkExpr.eqv, LkExpr.eqWith] at h1 h2 ⊢
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  | app f1 a1 ihf iha =>
    intro b c hs h1 h2
    cases b <;> cases c <;> simp [LkExpr.eqv, LkExpr.eqWith] at h1 h2 ⊢
    exact ⟨ihf hs.1 h1.1 h2.1, iha hs.2 h1.2 h2.2⟩
  | forallE _ t1 b1 _ iht ihb =>
    intro b c hs h1 h2
    cases b <;> cases c <;> simp [LkExpr.eqv, LkExpr.eqWith] at h1 h2 ⊢
    exact ⟨iht hs.1 h1.1 h2.1, ihb hs.2 h1.2 h2.2⟩
  | fvar _ | mvar _ | lam _ _ _ _ | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    intro _ _ hs; exact False.elim hs

private theorem qi_array64_elem : ∀ {base : BitVec 64} {xs : List (BitVec 64)} {m : Mem 64}
    {i : Nat} (hi : i < xs.length),
    array64 base xs m → ∃ R, (cell64 (base + BitVec.ofNat 64 (i * 8)) xs[i] ⋆ R) m := by
  intro base xs
  induction xs generalizing base with
  | nil => intro _ _ hi; cases hi
  | cons x xs ih =>
    intro m i hi hm
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.zero_mul, BitVec.add_zero]
      rw [array64_cons] at hm; exact ⟨_, hm⟩
    | succ j =>
      rw [array64_cons] at hm
      obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
      obtain ⟨R, hR⟩ := ih (Nat.lt_of_succ_lt_succ hi) h2
      have haddr : base + 8 + BitVec.ofNat 64 (j * 8) =
          base + BitVec.ofNat 64 ((j + 1) * 8) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; wnf; omega
      rw [haddr] at hR
      exact ⟨Eq m1 ⋆ R, by have t := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR⟩; fperm t⟩

private theorem qi_obj_of_heapObjs {H : LkHeapMap} {addrs : List (BitVec 64)}
    {F : Mem 64 → Prop} {m mR : Mem 64}
    (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hl : ∀ P : Mem 64 → Prop, (∃ R, (P ⋆ R) mR) → ∃ R', (P ⋆ R') m)
    (hmR : (lkHeapObjsMem H addrs ⋆ F) mR) {p : BitVec 64} {o : LkHeapObj} (ho : H p = some o) :
    ∃ R, (LkHeapObj.atPtr p o ⋆ R) m := by
  have hmem := (hdom p).mp ⟨o, ho⟩
  have hExt : ∀ (ls : List (BitVec 64)) (F0 : Mem 64 → Prop),
      p ∈ ls → (lkHeapObjsMem H ls ⋆ F0) mR → ∃ R, (LkHeapObj.atPtr p o ⋆ R) mR := by
    intro ls; induction ls with
    | nil => intro _ hp _; cases hp
    | cons x xs ih =>
      intro F0 hp hm0
      rcases List.mem_cons.mp hp with rfl | hxs
      · simp only [lkHeapObjsMem, ho] at hm0; exact ⟨_, by fperm hm0⟩
      · simp only [lkHeapObjsMem] at hm0; exact ih _ hxs (by fperm hm0)
  exact hl _ (hExt addrs F hmem hmR)

private theorem qi_ctor_hdr_objs_of_obj {H : LkHeapMap} {m : Mem 64}
    (hObj : ∀ p o, H p = some o → o.pay.Wf o.hdr o.cap ∧ ∃ R, (LkHeapObj.atPtr p o ⋆ R) m)
    {p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    ∃ hdr : LeanObjHdr, hdr.tag.toNat = tag ∧ UpHdrAt m p hdr ∧
      ∀ (i : Nat) (hi : i < objs.length), UpCell64 m (p + BitVec.ofNat 64 (8 + i * 8)) objs[i] := by
  rcases hc with ⟨_, _, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hpe, _⟩⟩
  · obtain ⟨hwf, R, hm⟩ := hObj p o ho
    rw [hpay] at hwf; dsimp only [LkHeapObj.atPtr] at hm; rw [hpay] at hm
    dsimp only [LkObjPayload.atPtr] at hm
    refine ⟨o.hdr, ht, ⟨_, by fperm hm⟩, fun i hi => ?_⟩
    obtain ⟨m1, m2, hu, hd, h1, _⟩ := sep_iff.mp (by fperm hm : (array64 (p + 8#64) objs ⋆ _) m)
    obtain ⟨R1, hA1⟩ := qi_array64_elem hi h1
    have hcell : (cell64 (p + BitVec.ofNat 64 (8 + i * 8)) objs[i] ⋆ (R1 ⋆ Eq m2)) m := by
      rw [show p + BitVec.ofNat 64 (8 + i * 8) = p + 8#64 + BitVec.ofNat 64 (i * 8) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
      exact sep_iff.mpr ⟨m1, m2, hu, hd, hA1, rfl⟩ |> fun t => by fperm t
    exact ⟨_, hcell⟩
  · cases hpe

private theorem qi_ctor_tag_objs_det {H1 H2 : LkHeapMap} {m : Mem 64}
    (hO1 : ∀ p o, H1 p = some o → o.pay.Wf o.hdr o.cap ∧ ∃ R, (LkHeapObj.atPtr p o ⋆ R) m)
    (hO2 : ∀ p o, H2 p = some o → o.pay.Wf o.hdr o.cap ∧ ∃ R, (LkHeapObj.atPtr p o ⋆ R) m)
    {p : BitVec 64} {t1 t2 : Nat} {os1 os2 : List (BitVec 64)} {sc1 sc2 : List UInt8}
    (hc1 : LkTwoZoneCtor H1 LkPersistMap.empty p t1 os1 sc1)
    (hc2 : LkTwoZoneCtor H2 LkPersistMap.empty p t2 os2 sc2) :
    t1 = t2 ∧ ∀ (i : Nat) (hi1 : i < os1.length) (hi2 : i < os2.length), os1[i] = os2[i] := by
  obtain ⟨hd1, ht1, hm1, hob1⟩ := qi_ctor_hdr_objs_of_obj hO1 hc1
  obtain ⟨hd2, ht2, hm2, hob2⟩ := qi_ctor_hdr_objs_of_obj hO2 hc2
  have heq := upHdrAt_det hm1 hm2
  exact ⟨by rw [← ht1, ← ht2, heq], fun i hi1 hi2 => upCell64_det (hob1 i hi1) (hob2 i hi2)⟩

private theorem qi_nat_det_of_obj {H1 H2 : LkHeapMap} {m : Mem 64}
    (hW1 : LkHeapWf H1) (hW2 : LkHeapWf H2)
    (hO1 : ∀ p o, H1 p = some o → o.pay.Wf o.hdr o.cap ∧ ∃ R, (LkHeapObj.atPtr p o ⋆ R) m)
    (hO2 : ∀ p o, H2 p = some o → o.pay.Wf o.hdr o.cap ∧ ∃ R, (LkHeapObj.atPtr p o ⋆ R) m)
    {p : BitVec 64} {n1 n2 : Nat}
    (h1 : LiveNatIn H1 p n1) (h2 : LiveNatIn H2 p n2) : n1 = n2 := by
  have toUp : ∀ {H : LkHeapMap} {n : Nat}, LkHeapWf H →
      (∀ q o, H q = some o → o.pay.Wf o.hdr o.cap ∧ ∃ R, (LkHeapObj.atPtr q o ⋆ R) m) →
      LiveNatIn H p n →
      (n ≤ lkMaxSmallNat ∧ p = lkBox (BitVec.ofNat 64 n)) ∨
      (lkMaxSmallNat < n ∧ isTaggedScalar p = false ∧
        ∃ (limbs : List (BitVec 64)) (mpD : BitVec 64),
        limbs.length < 2 ^ 32 ∧ limbsVal limbs = n ∧
        UpCell32 m (p + 12#64) (BitVec.ofNat 32 limbs.length) ∧
        UpCell64 m (p + 16#64) mpD ∧
        ∀ (i : Nat) (hi : i < limbs.length),
          UpCell64 m (mpD + BitVec.ofNat 64 (i * 8)) limbs[i]) := by
    intro H n hW hO hn
    rcases hn with (⟨hle, rfl⟩ |
        ⟨hgt, o, mpA, mpS, mpD, ls, lcap, ho, _, hpay, hmpD, hsz, _, _, hv⟩) |
        ⟨_, _, _, _, hpe, _⟩
    · exact Or.inl ⟨hle, rfl⟩
    · obtain ⟨_, R, hm⟩ := hO p o ho
      dsimp only [LkHeapObj.atPtr] at hm; rw [hpay] at hm; dsimp only [LkObjPayload.atPtr] at hm
      rw [ite_eq_right hmpD] at hm
      have hmsEq : mpS = BitVec.ofNat 32 ls.length := by rw [← hsz, BitVec.ofNat_toNat]; simp
      refine Or.inr ⟨hgt, (hW p o ho).2, ls, mpD, by rw [← hsz]; exact mpS.isLt, hv,
        ⟨_, by rw [← hmsEq]; fperm hm⟩, ⟨_, by fperm hm⟩, fun i hi => ?_⟩
      obtain ⟨m1, m2, hu, hd, ha1, _⟩ := sep_iff.mp (by fperm hm : (array64 mpD ls ⋆ _) m)
      obtain ⟨R1, hA1⟩ := qi_array64_elem hi ha1
      exact ⟨_, by have t := sep_iff.mpr ⟨m1, m2, hu, hd, hA1, rfl⟩; fperm t⟩
    · cases hpe
  have hScBox : ∀ x : BitVec 64, isTaggedScalar (lkBox x) = true :=
    Runtime.ProofsMpzBridge.isTaggedScalar_lkBox
  have hBoxInj : ∀ {a b : Nat}, a ≤ lkMaxSmallNat → b ≤ lkMaxSmallNat →
      lkBox (BitVec.ofNat 64 a) = lkBox (BitVec.ofNat 64 b) → a = b := by
    intro a b ha hb heq
    have hu := congrArg lkUnbox heq
    have hU : ∀ k : Nat, k ≤ lkMaxSmallNat → (lkUnbox (lkBox (BitVec.ofNat 64 k))).toNat = k := by
      intro k hk
      have hlt : k < 2 ^ 64 := by unfold lkMaxSmallNat at hk; omega
      rw [Runtime.ProofsMpzBridge.lkBox_unbox_small (BitVec.ofNat 64 k) (by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hk)]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    rw [← hU a ha, ← hU b hb, hu]
  rcases toUp hW1 hO1 h1 with ⟨hle1, hp1⟩ | ⟨_, hns1, l1, d1, hlt1, hv1, hs1, hd1, hl1⟩
  · rcases toUp hW2 hO2 h2 with ⟨hle2, hp2⟩ | ⟨_, hns2, _, _, _, _, _, _, _⟩
    · rw [hp1] at hp2; exact hBoxInj hle1 hle2 hp2
    · rw [hp1, hScBox] at hns2; cases hns2
  · rcases toUp hW2 hO2 h2 with ⟨_, hp2⟩ | ⟨_, _, l2, d2, hlt2, hv2, hs2, hd2, hl2⟩
    · rw [hp2, hScBox] at hns1; cases hns1
    · have hsz := upCell32_det hs1 hs2
      have hlen : l1.length = l2.length := by
        have ht := congrArg BitVec.toNat hsz
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at ht
        exact ht
      have hd := upCell64_det hd1 hd2; subst hd
      have hleq : l1 = l2 := List.ext_getElem hlen fun i hi1 hi2 =>
        upCell64_det (hl1 i hi1) (hl2 i hi2)
      rw [← hv1, ← hv2, hleq]

private theorem qi_str_det_of_obj {H1 H2 : LkHeapMap} {m : Mem 64}
    (hO1 : ∀ p o, H1 p = some o → o.pay.Wf o.hdr o.cap ∧ ∃ R, (LkHeapObj.atPtr p o ⋆ R) m)
    (hO2 : ∀ p o, H2 p = some o → o.pay.Wf o.hdr o.cap ∧ ∃ R, (LkHeapObj.atPtr p o ⋆ R) m)
    {p : BitVec 64} {s1 s2 : List UInt8}
    (h1 : LiveStrIn H1 p s1) (h2 : LiveStrIn H2 p s2) : s1 = s2 := by
  have toAt : ∀ {H : LkHeapMap} {s : List UInt8},
      (∀ q o, H q = some o → o.pay.Wf o.hdr o.cap ∧ ∃ R, (LkHeapObj.atPtr q o ⋆ R) m) →
      LiveStrIn H p s → Core.ProofsNameLevelCtors.lkStringMemAt p s m := by
    intro H s hO hs
    rcases hs with ⟨_, _, hlt, ⟨o, sz, arrCap, ulen, ho, _, hpay, hsz⟩ | ⟨_, _, _, _, hpe, _⟩⟩
    · obtain ⟨_, R, hm⟩ := hO p o ho
      dsimp only [LkHeapObj.atPtr] at hm; rw [hpay, hsz] at hm
      dsimp only [LkObjPayload.atPtr] at hm
      rw [show bytes (p + 32#64) (s ++ [0]) =
          (bytes (p + 32#64) s ⋆ bytes (p + 32#64 + BitVec.ofNat 64 s.length) [0]) from
        eq_append_At (p + 32#64) s [0] (by simp; omega)] at hm
      exact ⟨hlt, _, by fperm hm⟩
    · cases hpe
  exact lkStringMemAt_det (toAt hO1 h1) (toAt hO2 h2)

private theorem qi_name_det_of_obj {H1 H2 : LkHeapMap} {m : Mem 64}
    (hW1 : LkHeapWf H1) (hW2 : LkHeapWf H2)
    (hO1 : ∀ p o, H1 p = some o → o.pay.Wf o.hdr o.cap ∧ ∃ R, (LkHeapObj.atPtr p o ⋆ R) m)
    (hO2 : ∀ p o, H2 p = some o → o.pay.Wf o.hdr o.cap ∧ ∃ R, (LkHeapObj.atPtr p o ⋆ R) m) :
    ∀ {p : BitVec 64} {n1 n2 : LkName}, LiveNameIn H1 p n1 → LiveNameIn H2 p n2 → n1 = n2
  | p, .anonymous, .anonymous, _, _ => rfl
  | p, .anonymous, .str _ _, h1, ⟨_, _, ⟨_, hns, _⟩, _, _⟩
  | p, .anonymous, .num _ _, h1, ⟨_, _, ⟨_, hns, _⟩, _, _⟩ => by rw [h1] at hns; cases hns
  | p, .str _ _, .anonymous, ⟨_, _, ⟨_, hns, _⟩, _, _⟩, h2
  | p, .num _ _, .anonymous, ⟨_, _, ⟨_, hns, _⟩, _, _⟩, h2 => by rw [h2] at hns; cases hns
  | p, .str p1 s1, .str p2 s2, ⟨pp1, sp1, hc1, hp1, hs1⟩, ⟨pp2, sp2, hc2, hp2, hs2⟩ => by
    obtain ⟨_, hob⟩ := qi_ctor_tag_objs_det hO1 hO2 hc1 hc2
    have epp : pp1 = pp2 := hob 0 (by simp) (by simp)
    have esp : sp1 = sp2 := hob 1 (by simp) (by simp)
    subst epp; subst esp
    rw [qi_name_det_of_obj hW1 hW2 hO1 hO2 hp1 hp2, qi_str_det_of_obj hO1 hO2 hs1 hs2]
  | p, .num p1 i1, .num p2 i2, ⟨pp1, ip1, hc1, hp1, hi1⟩, ⟨pp2, ip2, hc2, hp2, hi2⟩ => by
    obtain ⟨_, hob⟩ := qi_ctor_tag_objs_det hO1 hO2 hc1 hc2
    have epp : pp1 = pp2 := hob 0 (by simp) (by simp)
    have eip : ip1 = ip2 := hob 1 (by simp) (by simp)
    subst epp; subst eip
    rw [qi_name_det_of_obj hW1 hW2 hO1 hO2 hp1 hp2, qi_nat_det_of_obj hW1 hW2 hO1 hO2 hi1 hi2]
  | p, .str _ _, .num _ _, ⟨_, _, hc1, _, _⟩, ⟨_, _, hc2, _, _⟩
  | p, .num _ _, .str _ _, ⟨_, _, hc1, _, _⟩, ⟨_, _, hc2, _, _⟩ => by
    obtain ⟨ht, _⟩ := qi_ctor_tag_objs_det hO1 hO2 hc1 hc2; cases ht

private theorem qi_level_det_of_obj {H1 H2 : LkHeapMap} {m : Mem 64}
    (hW1 : LkHeapWf H1) (hW2 : LkHeapWf H2)
    (hO1 : ∀ p o, H1 p = some o → o.pay.Wf o.hdr o.cap ∧ ∃ R, (LkHeapObj.atPtr p o ⋆ R) m)
    (hO2 : ∀ p o, H2 p = some o → o.pay.Wf o.hdr o.cap ∧ ∃ R, (LkHeapObj.atPtr p o ⋆ R) m) :
    ∀ {p : BitVec 64} {u1 u2 : LkLevel}, LiveLevelIn H1 p u1 → LiveLevelIn H2 p u2 → u1 = u2
  | p, .zero, .zero, _, _ => rfl
  | p, .zero, .succ _, h1, ⟨_, ⟨_, hns, _⟩, _⟩
  | p, .zero, .max _ _, h1, ⟨_, _, ⟨_, hns, _⟩, _, _⟩
  | p, .zero, .imax _ _, h1, ⟨_, _, ⟨_, hns, _⟩, _, _⟩
  | p, .zero, .param _, h1, ⟨_, ⟨_, hns, _⟩, _⟩
  | p, .zero, .mvar _, h1, ⟨_, ⟨_, hns, _⟩, _⟩ => by rw [h1] at hns; cases hns
  | p, .succ _, .zero, ⟨_, ⟨_, hns, _⟩, _⟩, h2
  | p, .max _ _, .zero, ⟨_, _, ⟨_, hns, _⟩, _, _⟩, h2
  | p, .imax _ _, .zero, ⟨_, _, ⟨_, hns, _⟩, _, _⟩, h2
  | p, .param _, .zero, ⟨_, ⟨_, hns, _⟩, _⟩, h2
  | p, .mvar _, .zero, ⟨_, ⟨_, hns, _⟩, _⟩, h2 => by rw [h2] at hns; cases hns
  | p, .succ u1, .succ u2, ⟨p1, hc1, hu1⟩, ⟨p2, hc2, hu2⟩ => by
    obtain ⟨_, hob⟩ := qi_ctor_tag_objs_det hO1 hO2 hc1 hc2
    have ep : p1 = p2 := hob 0 (by simp) (by simp); subst ep
    exact congrArg LkLevel.succ (qi_level_det_of_obj hW1 hW2 hO1 hO2 hu1 hu2)
  | p, .max u1 v1, .max u2 v2, ⟨p1, q1, hc1, hu1, hv1⟩, ⟨p2, q2, hc2, hu2, hv2⟩ => by
    obtain ⟨_, hob⟩ := qi_ctor_tag_objs_det hO1 hO2 hc1 hc2
    have ep : p1 = p2 := hob 0 (by simp) (by simp)
    have eq : q1 = q2 := hob 1 (by simp) (by simp)
    subst ep; subst eq
    rw [qi_level_det_of_obj hW1 hW2 hO1 hO2 hu1 hu2, qi_level_det_of_obj hW1 hW2 hO1 hO2 hv1 hv2]
  | p, .imax u1 v1, .imax u2 v2, ⟨p1, q1, hc1, hu1, hv1⟩, ⟨p2, q2, hc2, hu2, hv2⟩ => by
    obtain ⟨_, hob⟩ := qi_ctor_tag_objs_det hO1 hO2 hc1 hc2
    have ep : p1 = p2 := hob 0 (by simp) (by simp)
    have eq : q1 = q2 := hob 1 (by simp) (by simp)
    subst ep; subst eq
    rw [qi_level_det_of_obj hW1 hW2 hO1 hO2 hu1 hu2, qi_level_det_of_obj hW1 hW2 hO1 hO2 hv1 hv2]
  | p, .param n1, .param n2, ⟨p1, hc1, hn1⟩, ⟨p2, hc2, hn2⟩ => by
    obtain ⟨_, hob⟩ := qi_ctor_tag_objs_det hO1 hO2 hc1 hc2
    have ep : p1 = p2 := hob 0 (by simp) (by simp); subst ep
    exact congrArg LkLevel.param (qi_name_det_of_obj hW1 hW2 hO1 hO2 hn1 hn2)
  | p, .mvar n1, .mvar n2, ⟨p1, hc1, hn1⟩, ⟨p2, hc2, hn2⟩ => by
    obtain ⟨_, hob⟩ := qi_ctor_tag_objs_det hO1 hO2 hc1 hc2
    have ep : p1 = p2 := hob 0 (by simp) (by simp); subst ep
    exact congrArg LkLevel.mvar (qi_name_det_of_obj hW1 hW2 hO1 hO2 hn1 hn2)
  | p, .succ _, .max _ _, ⟨_, hc1, _⟩, ⟨_, _, hc2, _, _⟩
  | p, .succ _, .imax _ _, ⟨_, hc1, _⟩, ⟨_, _, hc2, _, _⟩
  | p, .succ _, .param _, ⟨_, hc1, _⟩, ⟨_, hc2, _⟩
  | p, .succ _, .mvar _, ⟨_, hc1, _⟩, ⟨_, hc2, _⟩
  | p, .max _ _, .succ _, ⟨_, _, hc1, _, _⟩, ⟨_, hc2, _⟩
  | p, .max _ _, .imax _ _, ⟨_, _, hc1, _, _⟩, ⟨_, _, hc2, _, _⟩
  | p, .max _ _, .param _, ⟨_, _, hc1, _, _⟩, ⟨_, hc2, _⟩
  | p, .max _ _, .mvar _, ⟨_, _, hc1, _, _⟩, ⟨_, hc2, _⟩
  | p, .imax _ _, .succ _, ⟨_, _, hc1, _, _⟩, ⟨_, hc2, _⟩
  | p, .imax _ _, .max _ _, ⟨_, _, hc1, _, _⟩, ⟨_, _, hc2, _, _⟩
  | p, .imax _ _, .param _, ⟨_, _, hc1, _, _⟩, ⟨_, hc2, _⟩
  | p, .imax _ _, .mvar _, ⟨_, _, hc1, _, _⟩, ⟨_, hc2, _⟩
  | p, .param _, .succ _, ⟨_, hc1, _⟩, ⟨_, hc2, _⟩
  | p, .param _, .max _ _, ⟨_, hc1, _⟩, ⟨_, _, hc2, _, _⟩
  | p, .param _, .imax _ _, ⟨_, hc1, _⟩, ⟨_, _, hc2, _, _⟩
  | p, .param _, .mvar _, ⟨_, hc1, _⟩, ⟨_, hc2, _⟩
  | p, .mvar _, .succ _, ⟨_, hc1, _⟩, ⟨_, hc2, _⟩
  | p, .mvar _, .max _ _, ⟨_, hc1, _⟩, ⟨_, _, hc2, _, _⟩
  | p, .mvar _, .imax _ _, ⟨_, hc1, _⟩, ⟨_, _, hc2, _, _⟩
  | p, .mvar _, .param _, ⟨_, hc1, _⟩, ⟨_, hc2, _⟩ => by
    obtain ⟨ht, _⟩ := qi_ctor_tag_objs_det hO1 hO2 hc1 hc2; cases ht

private theorem qi_levelList_det_of_obj {H1 H2 : LkHeapMap} {m : Mem 64}
    (hW1 : LkHeapWf H1) (hW2 : LkHeapWf H2)
    (hO1 : ∀ p o, H1 p = some o → o.pay.Wf o.hdr o.cap ∧ ∃ R, (LkHeapObj.atPtr p o ⋆ R) m)
    (hO2 : ∀ p o, H2 p = some o → o.pay.Wf o.hdr o.cap ∧ ∃ R, (LkHeapObj.atPtr p o ⋆ R) m) :
    ∀ {p : BitVec 64} {u1 u2 : List LkLevel},
      LkListRealizes H1 LkPersistMap.empty (LkLevel.Realizes H1 LkPersistMap.empty) u1 p →
      LkListRealizes H2 LkPersistMap.empty (LkLevel.Realizes H2 LkPersistMap.empty) u2 p →
      u1 = u2
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, h1, ⟨_, _, ⟨_, hns, _⟩, _, _⟩ => by rw [h1] at hns; cases hns
  | _, _ :: _, [], ⟨_, _, ⟨_, hns, _⟩, _, _⟩, h2 => by rw [h2] at hns; cases hns
  | _, u1 :: us1, u2 :: us2, ⟨h1, t1, hc1, hu1, hus1⟩, ⟨h2, t2, hc2, hu2, hus2⟩ => by
    obtain ⟨_, hob⟩ := qi_ctor_tag_objs_det hO1 hO2 hc1 hc2
    have eh : h1 = h2 := hob 0 (by simp) (by simp)
    have et : t1 = t2 := hob 1 (by simp) (by simp)
    subst eh; subst et
    rw [qi_level_det_of_obj hW1 hW2 hO1 hO2 hu1 hu2,
      qi_levelList_det_of_obj hW1 hW2 hO1 hO2 hus1 hus2]

private def qi_exprTag : LkExpr → Nat
  | .bvar _ => 0 | .fvar _ => 1 | .mvar _ => 2 | .sort _ => 3 | .const _ _ => 4
  | .app _ _ => 5 | .lam _ _ _ _ => 6 | .forallE _ _ _ _ => 7 | .letE _ _ _ _ _ => 8
  | .lit _ => 9 | .mdata _ _ => 10 | .proj _ _ _ => 11

private theorem qi_expr_tag_of_live {H : LkHeapMap} {m : Mem 64}
    (hO : ∀ p o, H p = some o → o.pay.Wf o.hdr o.cap ∧ ∃ R, (LkHeapObj.atPtr p o ⋆ R) m)
    {p : BitVec 64} {e : LkExpr} (he : LiveExprIn H p e) :
    ∃ hdr : LeanObjHdr, hdr.tag.toNat = qi_exprTag e ∧ UpHdrAt m p hdr := by
  cases e with
  | bvar _ | sort _ =>
    rcases he with ⟨_, hc, _, _⟩
    obtain ⟨hdr, ht, hm, _⟩ := qi_ctor_hdr_objs_of_obj hO hc; exact ⟨hdr, ht, hm⟩
  | fvar _ | mvar _ | lit _ =>
    rcases he with ⟨_, hc, _⟩
    obtain ⟨hdr, ht, hm, _⟩ := qi_ctor_hdr_objs_of_obj hO hc; exact ⟨hdr, ht, hm⟩
  | const _ _ | app _ _ | mdata _ _ =>
    rcases he with ⟨_, _, hc, _, _⟩
    obtain ⟨hdr, ht, hm, _⟩ := qi_ctor_hdr_objs_of_obj hO hc; exact ⟨hdr, ht, hm⟩
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _, _, _⟩
    obtain ⟨hdr, ht, hm, _⟩ := qi_ctor_hdr_objs_of_obj hO hc; exact ⟨hdr, ht, hm⟩
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _, _, _, _⟩
    obtain ⟨hdr, ht, hm, _⟩ := qi_ctor_hdr_objs_of_obj hO hc; exact ⟨hdr, ht, hm⟩

private theorem qi_expr_eqv_of_obj_simple {H1 H2 : LkHeapMap} {m : Mem 64}
    (hW1 : LkHeapWf H1) (hW2 : LkHeapWf H2)
    (hO1 : ∀ p o, H1 p = some o → o.pay.Wf o.hdr o.cap ∧ ∃ R, (LkHeapObj.atPtr p o ⋆ R) m)
    (hO2 : ∀ p o, H2 p = some o → o.pay.Wf o.hdr o.cap ∧ ∃ R, (LkHeapObj.atPtr p o ⋆ R) m) :
    ∀ {p : BitVec 64} {e1 e2 : LkExpr}, qi_simpleExpr e1 →
      LiveExprIn H1 p e1 → LiveExprIn H2 p e2 → e1.eqv e2 = true := by
  intro p e1 e2 hs h1 h2
  have htag : qi_exprTag e1 = qi_exprTag e2 := by
    obtain ⟨hd1, ht1, hm1⟩ := qi_expr_tag_of_live hO1 h1
    obtain ⟨hd2, ht2, hm2⟩ := qi_expr_tag_of_live hO2 h2
    rw [← ht1, ← ht2, upHdrAt_det hm1 hm2]
  cases e1 with
  | bvar i1 =>
    cases e2 with
    | bvar i2 =>
      rcases h1 with ⟨p1, hc1, hn1, _⟩; rcases h2 with ⟨p2, hc2, hn2, _⟩
      obtain ⟨_, hob⟩ := qi_ctor_tag_objs_det hO1 hO2 hc1 hc2
      have ep : p1 = p2 := hob 0 (by simp) (by simp); subst ep
      rw [qi_nat_det_of_obj hW1 hW2 hO1 hO2 hn1 hn2]; simp [LkExpr.eqv, LkExpr.eqWith]
    | _ => simp [qi_exprTag] at htag
  | sort u1 =>
    cases e2 with
    | sort u2 =>
      rcases h1 with ⟨p1, hc1, hu1, _⟩; rcases h2 with ⟨p2, hc2, hu2, _⟩
      obtain ⟨_, hob⟩ := qi_ctor_tag_objs_det hO1 hO2 hc1 hc2
      have ep : p1 = p2 := hob 0 (by simp) (by simp); subst ep
      rw [qi_level_det_of_obj hW1 hW2 hO1 hO2 hu1 hu2]; simp [LkExpr.eqv, LkExpr.eqWith]
    | _ => simp [qi_exprTag] at htag
  | const n1 us1 =>
    cases e2 with
    | const n2 us2 =>
      rcases h1 with ⟨np1, up1, hc1, hn1, hu1⟩; rcases h2 with ⟨np2, up2, hc2, hn2, hu2⟩
      obtain ⟨_, hob⟩ := qi_ctor_tag_objs_det hO1 hO2 hc1 hc2
      have en : np1 = np2 := hob 0 (by simp) (by simp)
      have eu : up1 = up2 := hob 1 (by simp) (by simp)
      subst en; subst eu
      rw [qi_name_det_of_obj hW1 hW2 hO1 hO2 hn1 hn2,
        qi_levelList_det_of_obj hW1 hW2 hO1 hO2 hu1.1 hu2.1]; simp [LkExpr.eqv, LkExpr.eqWith]
    | _ => simp [qi_exprTag] at htag
  | app f1 a1 =>
    cases e2 with
    | app f2 a2 =>
      rcases h1 with ⟨fp1, ap1, hc1, hf1, ha1⟩; rcases h2 with ⟨fp2, ap2, hc2, hf2, ha2⟩
      obtain ⟨_, hob⟩ := qi_ctor_tag_objs_det hO1 hO2 hc1 hc2
      have ef : fp1 = fp2 := hob 0 (by simp) (by simp)
      have ea : ap1 = ap2 := hob 1 (by simp) (by simp)
      subst ef; subst ea
      have hfe := qi_expr_eqv_of_obj_simple hW1 hW2 hO1 hO2 hs.1 hf1 hf2
      have hae := qi_expr_eqv_of_obj_simple hW1 hW2 hO1 hO2 hs.2 ha1 ha2
      simp only [LkExpr.eqv, LkExpr.eqWith] at hfe hae ⊢
      simp [hfe, hae]
    | _ => simp [qi_exprTag] at htag
  | forallE _ t1 b1 _ =>
    cases e2 with
    | forallE _ t2 b2 _ =>
      rcases h1 with ⟨_, tp1, bp1, hc1, _, ht1, hb1⟩; rcases h2 with ⟨_, tp2, bp2, hc2, _, ht2, hb2⟩
      obtain ⟨_, hob⟩ := qi_ctor_tag_objs_det hO1 hO2 hc1 hc2
      have et : tp1 = tp2 := hob 1 (by simp) (by simp)
      have eb : bp1 = bp2 := hob 2 (by simp) (by simp)
      subst et; subst eb
      have hte := qi_expr_eqv_of_obj_simple hW1 hW2 hO1 hO2 hs.1 ht1 ht2
      have hbe := qi_expr_eqv_of_obj_simple hW1 hW2 hO1 hO2 hs.2 hb1 hb2
      simp only [LkExpr.eqv, LkExpr.eqWith] at hte hbe ⊢
      simp [hte, hbe]
    | _ => simp [qi_exprTag] at htag
  | fvar _ | mvar _ | lam _ _ _ _ | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    exact False.elim hs

private theorem qi_exprEqv_exact_step {rt pool a b : BitVec 64} {H : LkHeapMap}
    {ext : AllocMap} {R : Bag} {aE bE : LkExpr} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hInv : v2HeapInv H R) (hFr : LkExtFramed ext F)
    (hSimp : qi_simpleExpr aE ∨ qi_simpleExpr bE)
    (ha : LiveExprIn H a aE) (hRa : HeapReach H (rcSupp R) a)
    (hb : LiveExprIn H b bE) (hRb : HeapReach H (rcSupp R) b)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ (res : BitVec 32) (m' : Mem 64),
      (res = 1#32 → aE.eqv bE = true) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' → Q (res, ()) m') :
    lkExprEqvHeapSpec (rt, pool, a, b, ()) m Q X := by
  classical
  have hSub := v2HeapInv_strictSub hInv
  have hLeSub : LkHeapLeOn (HeapReach H (rcSupp R)) H (lkHeapReachPart H (rcSupp R)) :=
    fun p o hp ho => ⟨o, hSub.2.2.2 p o hp ho, rfl, rfl, rfl, rfl⟩
  have haS := liveExprIn_mono_on hLeSub (heapClosed_reach _ _) hRa ha
  have hbS := liveExprIn_mono_on hLeSub (heapClosed_reach _ _) hRb hb
  have hProbe : lkExprEqvHeapSpec (rt, pool, a, b, ()) m
      (fun _ m' => (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m') X :=
    UnivV2CapstoneWireIndBase.v2_exprEqv_of_heap
      ⟨H, ext, R, aE, bE, F, hInv, hFr, ha, hRa, hb, hRb, hm, fun _ _ _ hm' => hm'⟩
  rcases hProbe with ⟨M, H_ab, addrsH, Fsub, ea', eb', regs, live, mR,
    hndH, hdomH, hwfH, hwfOH, hTcWf, hmMH, hmSub, haAb, hbAb, hPost⟩
  have hSubH : ∀ p o, lkHeapReachPart H (rcSupp R) p = some o → H p = some o := hSub.1
  have hmpzS := hSub.2.1
  obtain ⟨_, _, addrsS, mRS, FS, _, hdomS, hwfS, hwfOS, hmMHS, hmSubS, _, _⟩ :=
    UnivMpzBoundLeCoreOps.lkAlgLe_split_multiHeap_sub hInv.1.1 hSubH hmpzS hm
  have hl1 : ∀ P : Mem 64 → Prop, (∃ R0, (P ⋆ R0) mRS) → ∃ R', (P ⋆ R') m := by
    intro P ⟨R0, hP⟩
    obtain ⟨m1, _, hu1, hd1, _, rfl⟩ := sep_iff.mp hmMHS
    obtain ⟨m2, m3, hu2, hd2, hP2, _⟩ := sep_iff.mp hP
    exact ⟨Eq m1 ⋆ Eq m3, by
      have t : (Eq m1 ⋆ (P ⋆ Eq m3)) m :=
        sep_iff.mpr ⟨m1, mRS, hu1, hd1, rfl, sep_iff.mpr ⟨m2, m3, hu2, hd2, hP2, rfl⟩⟩
      fperm t⟩
  have hl2 : ∀ P : Mem 64 → Prop, (∃ R0, (P ⋆ R0) mR) → ∃ R', (P ⋆ R') m := by
    intro P ⟨R0, hP⟩
    obtain ⟨m1, _, hu1, hd1, _, rfl⟩ := sep_iff.mp hmMH
    obtain ⟨m2, m3, hu2, hd2, hP2, _⟩ := sep_iff.mp hP
    exact ⟨Eq m1 ⋆ Eq m3, by
      have t : (Eq m1 ⋆ (P ⋆ Eq m3)) m :=
        sep_iff.mpr ⟨m1, mR, hu1, hd1, rfl, sep_iff.mpr ⟨m2, m3, hu2, hd2, hP2, rfl⟩⟩
      fperm t⟩
  have hO1 : ∀ p o, lkHeapReachPart H (rcSupp R) p = some o →
      o.pay.Wf o.hdr o.cap ∧ ∃ R0, (LkHeapObj.atPtr p o ⋆ R0) m :=
    fun p o ho => ⟨hwfOS p o ho, qi_obj_of_heapObjs hdomS hl1 hmSubS ho⟩
  have hO2 : ∀ p o, H_ab p = some o →
      o.pay.Wf o.hdr o.cap ∧ ∃ R0, (LkHeapObj.atPtr p o ⋆ R0) m :=
    fun p o ho => ⟨hwfOH p o ho, qi_obj_of_heapObjs hdomH hl2 hmSub ho⟩
  refine ⟨M, H_ab, addrsH, Fsub, ea', eb', regs, live, mR,
    hndH, hdomH, hwfH, hwfOH, hTcWf, hmMH, hmSub, haAb, hbAb,
    fun res regs' m' hgeom hm' hres => hQ res m' (fun h1 => ?_) (hPost res regs' m' hgeom hm' hres)⟩
  have heqv' : ea'.eqv eb' = true := by
    rcases hres with hEq | h2
    · rw [h1] at hEq; cases hc : ea'.eqv eb' <;> simp [hc] at hEq; rfl
    · rw [h1] at h2; cases h2
  rcases hSimp with hsA | hsB
  · have hAeq : aE.eqv ea' = true := qi_expr_eqv_of_obj_simple hwfS hwfH hO1 hO2 hsA haS haAb
    have hAe2 : aE.eqv eb' = true := qi_expr_eqv_trans_simple hsA hAeq heqv'
    have hsEb' : qi_simpleExpr eb' := qi_simpleExpr_of_eqv_l hsA hAe2
    have hBeq : eb'.eqv bE = true := qi_expr_eqv_of_obj_simple hwfH hwfS hO2 hO1 hsEb' hbAb hbS
    exact qi_expr_eqv_trans_simple hsA hAe2 hBeq
  · have hBeq : bE.eqv eb' = true := qi_expr_eqv_of_obj_simple hwfS hwfH hO1 hO2 hsB hbS hbAb
    have hsEb' : qi_simpleExpr eb' := qi_simpleExpr_of_eqv_l hsB hBeq
    have hsEa' : qi_simpleExpr ea' := qi_simpleExpr_of_eqv_r hsEb' heqv'
    have hAeq : ea'.eqv aE = true := qi_expr_eqv_of_obj_simple hwfH hwfS hO2 hO1 hsEa' haAb haS
    have hAea' : aE.eqv ea' = true := qi_expr_eqv_symm_simple hsEa' hAeq
    have hsA : qi_simpleExpr aE := qi_simpleExpr_of_eqv_l hsEa' hAeq
    have hEbB : eb'.eqv bE = true := qi_expr_eqv_symm_simple hsB hBeq
    exact qi_expr_eqv_trans_simple hsA (qi_expr_eqv_trans_simple hsA hAea' heqv') hEbB

private theorem qi_fieldCell_live {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (i : Nat) (hi : i < objs.length) :
    ∃ R : Mem 64 → Prop, (cell64 (p + BitVec.ofNat 64 (8 + i * 8)) (objs[i]'hi) ⋆ R) m := by
  obtain ⟨hdr, R0, _, _, hfit, hmC⟩ := liveCtor_sep hinv hc
  have hcell := univ_array64_cell_at hi (by omega)
    (R := LeanObjHdr.bytesRep.atPtr p hdr ⋆ bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆
      R0) (m := m) (by fperm hmC)
  have haddr : p + BitVec.ofNat 64 (8 + i * 8) = p + 8#64 + BitVec.ofNat 64 (i * 8) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; wnf; omega
  exact ⟨_, by rwa [haddr]⟩

private theorem qi_fieldGet_live {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (i : Nat) (hi : i < objs.length) (hQ : Q (objs[i]'hi, ()) m) :
    lkFieldGetSpec i (p, ()) m Q X := by
  obtain ⟨R, hcell⟩ := qi_fieldCell_live hinv hc i hi; exact ⟨objs[i]'hi, R, hcell, hQ⟩

private theorem qi_listHead_live {rt p h tl : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p 1 [h, tl] [])
    (hQ : Q (h, ()) m) : lkListHeadSpec (p, ()) m Q X := by
  obtain ⟨R, hcell⟩ := qi_fieldCell_live hinv hc 0 (by simp); exact ⟨h, R, hcell, hQ⟩

private theorem qi_ctor_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap} {p : BitVec 64}
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hle : LkHeapLeOn S H H') (hp : S p)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    LkTwoZoneCtor H' LkPersistMap.empty p tag objs sc :=
  ⟨hc.1, hc.2.1, hc.2.2.imp (fun ⟨o, ho, ht, hot, hpay⟩ => by
    obtain ⟨o', ho', hp', ht', hot', _⟩ := hle p o hp ho
    exact ⟨o', ho', ht' ▸ ht, hot' ▸ hot, hp'.trans hpay⟩) id⟩

private theorem qi_list_chain_live {rt p : BitVec 64} {H : LkHeapMap} {α : Type}
    {R : LkHeapMap → LkPersistMap → α → BitVec 64 → Prop} {xs : List α} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m)
    (hl : LkListRealizes H LkPersistMap.empty (R H LkPersistMap.empty) xs p) :
    lkListChainAt xs.length p m := by
  induction xs generalizing p with
  | nil => rw [LkListRealizes] at hl; subst hl; simp only [List.length_nil, lkListChainAt]; decide
  | cons a tl ih =>
    rcases hl with ⟨hp, tp, hC, _, htl⟩
    obtain ⟨hdr, R0, _, _, _, hmC⟩ := liveCtor_sep hinv hC
    have hcell := univ_array64_cell_at (xs := [hp, tp]) (i := 1) (by simp) (by simp)
      (R := LeanObjHdr.bytesRep.atPtr p hdr ⋆ bytes (p + BitVec.ofNat 64 (8 + 2 * 8)) [] ⋆ R0)
      (m := m) (by fperm hmC)
    rw [show p + 8#64 + BitVec.ofNat 64 (1 * 8) = p + 16#64 by
      rw [BitVec.add_assoc]; rfl] at hcell
    exact ⟨hC.2.1, tp, _, hcell, ih htl⟩

private theorem qi_list_len1_of_bv1 {α : Type} {rt p : BitVec 64} {H : LkHeapMap}
    {R : LkHeapMap → LkPersistMap → α → BitVec 64 → Prop} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m)
    {xs : List α} (hl : LkListRealizes H LkPersistMap.empty (R H LkPersistMap.empty) xs p)
    (h1 : BitVec.ofNat 64 xs.length = 1#64) : ∃ a, xs = [a] := by
  -- Every cons node in `xs` occupies a distinct 16B-aligned heap address in `[0, 2^64)`.
  have hLenLt : xs.length < 2 ^ 64 := by
    have hNd : ∀ {q : BitVec 64} {ys : List α},
        LkListRealizes H LkPersistMap.empty (R H LkPersistMap.empty) ys q →
        ∃ ps : List (BitVec 64), ps.length = ys.length ∧ ps.Nodup ∧
          ∀ x ∈ ps, x.toNat % 16 = 0 ∧ ∃ k ≤ ys.length, 0 < k ∧ lkListChainAt k x m := by
      intro q ys; induction ys generalizing q with
      | nil => intro _; exact ⟨[], rfl, List.nodup_nil, fun _ h => by cases h⟩
      | cons a tl ih =>
        intro hyl
        have hCh : lkListChainAt (tl.length + 1) q m := qi_list_chain_live (R := R) hinv hyl
        rcases hyl with ⟨hp, tp, hC, _, htl⟩
        obtain ⟨ps, hlen, hnd, hmem⟩ := ih htl
        have hNotIn : q ∉ ps := fun hm => by
          obtain ⟨_, k, hkle, _, hChk⟩ := hmem q hm
          have hdet : ∀ {n1 n2 : Nat} {x : BitVec 64},
              lkListChainAt n1 x m → lkListChainAt n2 x m → n1 = n2 := by
            intro n1; induction n1 with
            | zero =>
              intro n2 x ha hb; cases n2 with
              | zero => rfl
              | succ _ => dsimp only [lkListChainAt] at ha hb; rw [ha] at hb; cases hb.1
            | succ n1 ihD =>
              intro n2 x ha hb; cases n2 with
              | zero => dsimp only [lkListChainAt] at ha hb; rw [hb] at ha; cases ha.1
              | succ n2 =>
                rcases ha with ⟨_, t1, _, hc1, hr1⟩; rcases hb with ⟨_, t2, _, hc2, hr2⟩
                have ht : t1 = t2 :=
                  Option.some.inj ((loadVal_cell64 hc1).symm.trans (loadVal_cell64 hc2))
                subst ht; exact congrArg Nat.succ (ihD hr1 hr2)
          have := hdet hCh hChk; omega
        have hAl16 : q.toNat % 16 = 0 := by
          rcases hC with ⟨_, _, ⟨o, ho, _, _, _⟩ | ⟨_, hpe, _⟩⟩
          · obtain ⟨_, hinvS⟩ := hinv
            obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hinvS
            exact (hwf q o ho).2.2.1
          · cases hpe
        refine ⟨q :: ps, by simp [hlen], List.nodup_cons.mpr ⟨hNotIn, hnd⟩, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨hAl16, tl.length + 1, Nat.le_refl _, Nat.succ_pos _, hCh⟩
        · obtain ⟨ha, k, hkle, hk0, hChk⟩ := hmem x hx'
          exact ⟨ha, k, Nat.le_succ_of_le hkle, hk0, hChk⟩
    obtain ⟨ps, hlen, hnd, hmem⟩ := hNd hl
    have hNodupLe : ∀ (N : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < N) → l.length ≤ N := by
      intro N; induction N with
      | zero =>
        intro l _ h
        cases l with
        | nil => exact Nat.zero_le _
        | cons x _ => exact absurd (h x List.mem_cons_self) (Nat.not_lt_zero _)
      | succ N ih =>
        intro l hndL hlt
        have hSub := ih (l.filter (· != N)) (hndL.filter _) fun x hx => by
          have ⟨hm, hne⟩ := List.mem_filter.mp hx; have := hlt x hm
          have hne' : x ≠ N := by simpa using hne
          omega
        have hEq : l.length = (l.filter (· != N)).length + (l.filter (· == N)).length := by
          clear hndL hlt hSub; induction l with
          | nil => simp
          | cons a as ihL =>
            by_cases ha : a = N
            · subst ha; simp [ihL]; omega
            · simp [beq_false_of_ne ha, bne_iff_ne.mpr ha, ihL]; omega
        have hLe1 : (l.filter (· == N)).length ≤ 1 := by
          have hndF := hndL.filter (· == N)
          cases hf : l.filter (· == N) with
          | nil => simp
          | cons a rest =>
            cases rest with
            | nil => simp
            | cons b _ =>
              rw [hf] at hndF
              have ha : a = N := beq_iff_eq.mp (List.mem_filter.mp
                (show a ∈ l.filter (· == N) by rw [hf]; exact List.mem_cons_self)).2
              have hb : b = N := beq_iff_eq.mp (List.mem_filter.mp
                (show b ∈ l.filter (· == N) by
                  rw [hf]; exact List.mem_cons_of_mem _ List.mem_cons_self)).2
              subst ha hb; exact absurd List.mem_cons_self (List.nodup_cons.mp hndF).1
        omega
    have hMapNd : (ps.map fun q => q.toNat / 16).Nodup := by
      have hInj : ∀ a ∈ ps, ∀ b ∈ ps, a.toNat / 16 = b.toNat / 16 → a = b := fun a ha b hb hd =>
        BitVec.eq_of_toNat_eq (by have := (hmem a ha).1; have := (hmem b hb).1; omega)
      clear hlen; induction ps with
      | nil => exact List.nodup_nil
      | cons x xs ihM =>
        have hnd' := List.nodup_cons.mp hnd
        refine List.nodup_cons.mpr ⟨fun hm => ?_,
          ihM hnd'.2 (fun p hp => hmem p (List.mem_cons_of_mem _ hp))
            (fun a ha b hb => hInj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
        obtain ⟨y, hy, hye⟩ := List.mem_map.mp hm
        exact hnd'.1 (hInj y (List.mem_cons_of_mem _ hy) x List.mem_cons_self hye ▸ hy)
    have hLe := hNodupLe (2 ^ 60) (ps.map fun q => q.toNat / 16) hMapNd fun y hy => by
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hy; have := q.isLt; omega
    rw [List.length_map, hlen] at hLe; omega
  have ht := congrArg BitVec.toNat h1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenLt] at ht
  cases xs with
  | nil => simp at ht
  | cons a tl => cases tl with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at ht

private theorem qi_cinfo_cval_live {H : LkHeapMap} {ci : BitVec 64} {ciV : LkConstInfo}
    (h : LiveCInfoIn H ci ciV) :
    ∃ (tg : Nat) (vp cvp nmp lpp typ : BitVec 64) (vs : List (BitVec 64)) (vsc : List UInt8),
      LkTwoZoneCtor H LkPersistMap.empty ci tg [vp] [] ∧
      LkTwoZoneCtor H LkPersistMap.empty vp 0 (cvp :: vs) vsc ∧
      LkTwoZoneCtor H LkPersistMap.empty cvp 0 [nmp, lpp, typ] [] ∧
      LiveLpsIn H lpp ciV.toConstantVal.levelParams ∧
      LiveExprIn H typ ciV.toConstantVal.type := by
  cases ciV with
  | axInfo v =>
    rcases h with ⟨vp, hci, cvp, hv, nmp, lpp, typ, hcv, _, hlp, hty⟩
    exact ⟨0, vp, cvp, nmp, lpp, typ, _, _, hci, hv, hcv, hlp, hty⟩
  | defnInfo v =>
    rcases h with ⟨vp, hci, cvp, _, _, _, hv, ⟨nmp, lpp, typ, hcv, _, hlp, hty⟩, _⟩
    exact ⟨1, vp, cvp, nmp, lpp, typ, _, _, hci, hv, hcv, hlp, hty⟩
  | thmInfo v =>
    rcases h with ⟨vp, hci, cvp, _, _, hv, ⟨nmp, lpp, typ, hcv, _, hlp, hty⟩, _⟩
    exact ⟨2, vp, cvp, nmp, lpp, typ, _, _, hci, hv, hcv, hlp, hty⟩
  | opaqueInfo v =>
    rcases h with ⟨vp, hci, cvp, _, _, hv, ⟨nmp, lpp, typ, hcv, _, hlp, hty⟩, _⟩
    exact ⟨3, vp, cvp, nmp, lpp, typ, _, _, hci, hv, hcv, hlp, hty⟩
  | quotInfo v =>
    rcases h with ⟨vp, hci, cvp, hv, nmp, lpp, typ, hcv, _, hlp, hty⟩
    exact ⟨4, vp, cvp, nmp, lpp, typ, _, _, hci, hv, hcv, hlp, hty⟩
  | inductInfo v =>
    rcases h with ⟨vp, hci, _, cvp, _, _, _, _, _, hv, ⟨nmp, lpp, typ, hcv, _, hlp, hty⟩, _⟩
    exact ⟨5, vp, cvp, nmp, lpp, typ, _, _, hci, hv, hcv, hlp, hty⟩
  | ctorInfo v =>
    rcases h with ⟨vp, hci, cvp, _, _, _, _, hv, ⟨nmp, lpp, typ, hcv, _, hlp, hty⟩, _⟩
    exact ⟨6, vp, cvp, nmp, lpp, typ, _, _, hci, hv, hcv, hlp, hty⟩
  | recInfo v =>
    rcases h with ⟨vp, hci, cvp, _, _, _, _, _, _, hv, ⟨nmp, lpp, typ, hcv, _, hlp, hty⟩, _⟩
    exact ⟨7, vp, cvp, nmp, lpp, typ, _, _, hci, hv, hcv, hlp, hty⟩

public theorem qi_has_check_eq_type (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lean__check_eq_type" qi_checkEqTypeSpec := by
  have hO : List.Sublist [lk_dec] lkObj_fns := list_sublist_of_filter_eq_lt (·.name == "lk_dec") rfl
  have hL : List.Sublist [lk_list_head] lkLevel_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_list_head") rfl
  have hEq : List.Sublist [Core.ExprEq.lk_expr_eqv] Core.ExprEq.lkExprEq_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_expr_eqv") rfl
  have hCore : List.Sublist [lk_dec, lk_list_head, Core.ExprEq.lk_expr_eqv] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) hL
      (List.nil_sublist _) (List.nil_sublist _) hEq
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  have hD : List.Sublist [lk_induct_val_ctors, lk_cinfo_val, lk_cinfo_lparams, lk_cinfo_type,
      lk_list_length, lk_cinfo_is_induct] lkDecl_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_induct_val_ctors" ||
      f.name == "lk_cinfo_val" || f.name == "lk_cinfo_lparams" || f.name == "lk_cinfo_type" ||
      f.name == "lk_list_length" || f.name == "lk_cinfo_is_induct") rfl
  have hRt : List.Sublist [{ lk_sf_env_find_rt_local with name := "lk_env_find_rt" }]
      lkSfEnvLocalRt_fns := list_sublist_of_filter_eq_lt (·.name == "lk_env_find_rt") rfl
  have hQ : List.Sublist [lk_quot_mk_expected_eq_type, lk_quot_mk_expected_eq_refl_type,
      lean__quot_mk_name_exp, lean__check_eq_type] lkQuot_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_quot_mk_expected_eq_type" ||
      f.name == "lk_quot_mk_expected_eq_refl_type" || f.name == "lean__quot_mk_name_exp" ||
      f.name == "lean__check_eq_type") rfl
  have hSub : List.Sublist ([lk_dec, lk_list_head, Core.ExprEq.lk_expr_eqv, lk_induct_val_ctors,
      lk_cinfo_val, lk_cinfo_lparams, lk_cinfo_type, lk_list_length, lk_cinfo_is_induct,
      { lk_sf_env_find_rt_local with name := "lk_env_find_rt" }, lk_quot_mk_expected_eq_type,
      lk_quot_mk_expected_eq_refl_type, lean__quot_mk_name_exp] ++ [lean__check_eq_type])
      lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt hCore hD (List.nil_sublist _) hRt (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_dec, lk_list_head, Core.ExprEq.lk_expr_eqv, lk_induct_val_ctors, lk_cinfo_val,
      lk_cinfo_lparams, lk_cinfo_type, lk_list_length, lk_cinfo_is_induct,
      { lk_sf_env_find_rt_local with name := "lk_env_find_rt" }, lk_quot_mk_expected_eq_type,
      lk_quot_mk_expected_eq_refl_type, lean__quot_mk_name_exp])
    (f := lean__check_eq_type) hSub (by t_kernel_rfl)
    (lkQuot_fns_wf lean__check_eq_type (by simp [lkQuot_fns, lkQuotCore_fns]))
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h) ?_
  dsimp [lean__check_eq_type]; rintro ⟨rt, pool, envRaw, ⟨⟩⟩ m Q hspec
  dsimp only [qi_checkEqTypeSpec] at hspec
  unfold Func.wp lean__check_eq_type_body
  by_cases h0 : rt = 0#64 ∨ envRaw = 0#64
  · rw [ite_eq_left h0] at hspec
    rcases h0 with rfl | rfl
    · c0_hsteps; exact hspec
    · by_cases hrt : rt = 0#64 <;> (try subst hrt) <;> (c0_hsteps; exact hspec)
  rw [ite_eq_right h0] at hspec
  rcases hspec with ⟨H, ext, rest, envD, lkenv, F, hEnv, hMatch, hInv, hFr, hm, hQ⟩
  have hDec := sfCanonΓL1_has_dec_extCore ro
  have hEqv := sfCanonΓL1_has_expr_eqv_heap_safe ro hnd
  have hLen := sfCanonΓL1_has_list_length ro hnd
  have hHead := sfCanonΓL1_has_list_head ro hnd
  have hLpsF := FullWpL1Clean.sfCanonΓL1_has_cinfo_lparams ro hnd
  have hTyF := FullWpL1Clean.sfCanonΓL1_has_cinfo_type ro hnd
  c0_hsteps; apply wp_call_of_spec; apply qi_has_quot_mk_name_exp ro hnd
  dsimp only [vals, Arg.val, qi_quotMkNameExpSpec]
  refine ⟨H, ext, bagAdd envD.bag rest, .anonymous, envD.mem (H, ext) envRaw ⋆ F,
    by unfold LkQuotNameSpecOk; decide, hInv, hFr, rfl, fun h => absurd rfl h,
    by fperm hm, fun ok1 nmEq err1 H1 m1 hle1 hInv1 hok1 herr1 hm1 => ?_⟩
  have hEnv1 : v2AlignEnvInv (H1, ext) envRaw envD :=
    v2AlignEnvInv_mono hEnv hInv1.1.1 (hle1.anti fun _ hr => q4_reach_mono_addL hr)
  have hMatch1 : qi_envMatches H1 envD lkenv :=
    qi_envMatches_mono_on (hle1.anti fun _ hr => q4_reach_mono_addL hr) hMatch
  have hm1' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ envD.mem (H1, ext) envRaw ⋆ F) m1 :=
    q4_tz_envMem_swap hm1
  cases ok1 with
  | false =>
    c0_hsteps; exact hQ false err1 H1 m1 hle1 hEnv1 hMatch1 hInv1 (fun h => by cases h)
      (fun _ => herr1 rfl) hm1'
  | true =>
    obtain ⟨_, hnmEqV0⟩ := hok1 rfl
    have hnmEqV : LiveNameIn H1 nmEq (lkStrName1 "Eq") := by
      have hpe : v2QuotPackedName .anonymous (562958543384901 : BitVec 64) = lkStrName1 "Eq" :=
        qi_packed_eq
      rwa [hpe] at hnmEqV0
    c0_hsteps
    let finish (ok : Bool) (err : BitVec 32) {Hx : LkHeapMap} {mx : Mem 64}
        (hlex : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envD.bag rest))) H Hx)
        (hInvx : v2HeapInv Hx (rcAdd1 (bagAdd envD.bag rest) nmEq))
        (hPure : ok = true → lkQuotCheckEqTypePure lkenv = true)
        (hErr : ok = false → err ≠ 0#32)
        (hmx : (LkTwoZoneExtInv rt Hx LkPersistMap.empty ext ⋆ envD.mem (Hx, ext) envRaw ⋆ F) mx) :
        wp (sfCanonΓL1 lkSfRtLiveMod ro) Q (fun _ _ _ _ => False)
          (.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (.var rt, .var nmEq, ()) fun _ =>
            .ret (.imm ok, .imm err, ())) mx := by
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      have hFrx : LkExtFramed ext (envD.mem (Hx, ext) envRaw ⋆ F) := fun q c hqc m0 hm0 =>
        hFr q c hqc m0 (sep_mono (fun _ hx => q4_envMem_heap_irrel (HB := H) hx) hm0)
      refine v2HeapInv_dec hFrx hInvx (by fperm hmx) fun _ Hy my hley _ hInvy hmy => by
        c0_hsteps
        have hle0y := lkHeapLeOn_reach_trans hlex hley
        have hEnvy := v2AlignEnvInv_mono (ext' := ext) hEnv hInvy.1.1
          (hle0y.anti fun _ hr => q4_reach_mono_addL hr)
        have hMatchy := qi_envMatches_mono_on (hle0y.anti fun _ hr => q4_reach_mono_addL hr) hMatch
        exact hQ ok err Hy my hle0y hEnvy hMatchy hInvy hPure hErr (q4_tz_envMem_swap hmy)
    have hInv1B : v2HeapInv H1 (bagAdd envD.bag (rcAdd1 rest nmEq)) :=
      v2HeapInv_weaken (fun q => by
        simp only [↓reduceIte]; dsimp only [bagAdd, rcAdd1]; split <;> omega) hInv1
    apply wp_call_of_spec; apply sfCanonΓL1_has_env_find_rt_local ro hnd
    dsimp only [vals, Arg.val, UnivTcCicEnvWpBase.lkSfEnvFindRtLocalSpec]
    refine qi_find_local_exact hEnv1.1 hMatch1 hInv1B hnmEqV hm1' fun eqCi heqCi => ?_
    rcases heqCi with ⟨rfl, _⟩ | ⟨eqCiV, hFindEq, hEqCiL, hEqCiR⟩
    · c0_hsteps; exact finish false 1#32 hle1 hInv1 (fun h => by cases h) (fun _ => by decide) hm1'
    have hinvL1 := lkTwoZoneExt_to_liveHeapInv (by fperm hm1') hInv1.1.2.2.2.2.2.1
    cases eqCiV with
    | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | ctorInfo _ | recInfo _ =>
      rcases hEqCiL with ⟨vp, hCci, _⟩
      have hCiNe : eqCi ≠ 0#64 := hCci.1
      c0_hsteps; apply wp_call_of_spec; apply sfCanonΓL1_has_cinfo_is_induct ro hnd
      dsimp only [vals, Arg.val, lkCinfoIsKindSpec, lkRhIsTagSpec, lkObjTagSpec]
      rw [ite_eq_right (by rw [hCci.2.1]; decide)]
      obtain ⟨hdr, _, ht, _, _, hmC⟩ := liveCtor_sep hinvL1 hCci
      refine ⟨hdr, _, by fperm hmC, ?_⟩
      have hne5 : (hdr.tag.setWidth 32 == 5#32) = false := by
        apply beq_eq_false_iff_ne.mpr; intro h
        have := congrArg BitVec.toNat h; simp [ht] at this
      rw [hne5]; simp only [Bool.false_eq_true, ↓reduceIte]
      c0_hsteps; exact finish false 13#32 hle1 hInv1 (fun h => by cases h) (fun _ => by decide) hm1'
    | inductInfo iv =>
      rcases hEqCiL with ⟨ivp, hCci, hIvR⟩
      rcases hIvR with ⟨_, cvp, _, _, _, ctp, _, hCiv, ⟨_, lpp, typ, hCcv, _, hLpsR, hTyR⟩,
        _, _, _, hCtR, _⟩
      have hCiNe : eqCi ≠ 0#64 := hCci.1
      c0_hsteps; apply wp_call_of_spec; apply sfCanonΓL1_has_cinfo_is_induct ro hnd
      dsimp only [vals, Arg.val, lkCinfoIsKindSpec, lkRhIsTagSpec, lkObjTagSpec]
      rw [ite_eq_right (by rw [hCci.2.1]; decide)]
      obtain ⟨hdr, _, ht, _, _, hmC⟩ := liveCtor_sep hinvL1 hCci
      refine ⟨hdr, _, by fperm hmC, ?_⟩
      have heq5 : hdr.tag.setWidth 32 = 5#32 := BitVec.eq_of_toNat_eq (by simp [ht])
      rw [heq5]; simp only [beq_self_eq_true, ↓reduceIte]; c0_hsteps
      apply wp_call_of_spec; apply hLpsF; dsimp only [vals, Arg.val, lkCinfoCValFieldSpec]
      obtain ⟨_, hCci0⟩ := qi_fieldCell_live hinvL1 hCci 0 (by simp)
      obtain ⟨_, hCiv0⟩ := qi_fieldCell_live hinvL1 hCiv 0 (by simp)
      obtain ⟨_, hCcv1⟩ := qi_fieldCell_live hinvL1 hCcv 1 (by simp)
      refine ⟨ivp, cvp, lpp, _, _, _, hCci0, hCiv0, hCcv1, ?_⟩
      apply wp_call_of_spec; apply hLen; dsimp only [vals, Arg.val, lkListLengthSpec]
      refine ⟨iv.toConstantVal.levelParams.length, qi_list_chain_live hinvL1 hLpsR, ?_⟩
      by_cases hlen1 : BitVec.ofNat 64 iv.toConstantVal.levelParams.length ≠ 1#64
      · c0_hsteps; exact finish false 13#32 hle1 hInv1 (fun h => by cases h)
          (fun _ => by decide) hm1'
      have hlen1' := Classical.not_not.mp hlen1
      obtain ⟨uNm0, hLps⟩ := qi_list_len1_of_bv1 hinvL1 hLpsR hlen1'
      rw [hLps] at hLpsR
      rcases hLpsR with ⟨up0, _, hClp0, huNm0, _⟩
      have hLen1Eq : BitVec.ofNat 64 iv.toConstantVal.levelParams.length = 1#64 := hlen1'
      rw [hLen1Eq]
      c0_hsteps; apply wp_call_of_spec; apply sfCanonΓL1_has_cinfo_val ro hnd
      dsimp only [vals, Arg.val]
      refine qi_fieldGet_live hinvL1 hCci 0 (by simp) ?_
      apply wp_call_of_spec; apply sfCanonΓL1_has_induct_val_ctors ro hnd
      dsimp only [vals, Arg.val]
      refine qi_fieldGet_live hinvL1 hCiv 4 (by simp) ?_
      apply wp_call_of_spec; apply hLen; dsimp only [vals, Arg.val, lkListLengthSpec]
      refine ⟨iv.ctors.length, qi_list_chain_live hinvL1 hCtR, ?_⟩
      by_cases hclen1 : BitVec.ofNat 64 iv.ctors.length ≠ 1#64
      · c0_hsteps; exact finish false 13#32 hle1 hInv1 (fun h => by cases h)
          (fun _ => by decide) hm1'
      have hclen1' := Classical.not_not.mp hclen1
      obtain ⟨cNm0, hCts⟩ := qi_list_len1_of_bv1 hinvL1 hCtR hclen1'
      rw [hCts] at hCtR
      rcases hCtR with ⟨cp0, _, hCct0, hcNm0, _⟩
      rw [hclen1']
      have hR_ivp : HeapReach H1 (rcSupp (rcAdd1 (bagAdd envD.bag rest) nmEq)) ivp :=
        TwoZoneReach.step (q4_reach_mono_rcAdd1 (q4_reach_mono_addL hEqCiR))
          (Or.inl ⟨5, [ivp], [], hCci, by simp⟩)
      have hR_cvp : HeapReach H1 (rcSupp (rcAdd1 (bagAdd envD.bag rest) nmEq)) cvp :=
        TwoZoneReach.step hR_ivp (Or.inl ⟨0, _, _, hCiv, by simp⟩)
      have hR_lpp : HeapReach H1 (rcSupp (rcAdd1 (bagAdd envD.bag rest) nmEq)) lpp :=
        TwoZoneReach.step hR_cvp (Or.inl ⟨0, _, _, hCcv, by simp⟩)
      have hR_typ : HeapReach H1 (rcSupp (rcAdd1 (bagAdd envD.bag rest) nmEq)) typ :=
        TwoZoneReach.step hR_cvp (Or.inl ⟨0, _, _, hCcv, by simp⟩)
      have hR_up0 : HeapReach H1 (rcSupp (rcAdd1 (bagAdd envD.bag rest) nmEq)) up0 :=
        TwoZoneReach.step hR_lpp (Or.inl ⟨1, _, _, hClp0, by simp⟩)
      have hR_ctp : HeapReach H1 (rcSupp (rcAdd1 (bagAdd envD.bag rest) nmEq)) ctp :=
        TwoZoneReach.step hR_ivp (Or.inl ⟨0, _, _, hCiv, by simp⟩)
      have hR_cp0 : HeapReach H1 (rcSupp (rcAdd1 (bagAdd envD.bag rest) nmEq)) cp0 :=
        TwoZoneReach.step hR_ctp (Or.inl ⟨1, _, _, hCct0, by simp⟩)
      c0_hsteps; apply wp_call_of_spec; apply hHead; dsimp only [vals, Arg.val]
      refine qi_listHead_live hinvL1 hClp0 ?_
      apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_expected_eq_type_exact ro hnd
      dsimp only [vals, Arg.val, v2QuotMkExpEqTyExactSpec]
      have hFr1 : LkExtFramed ext (envD.mem (H1, ext) envRaw ⋆ F) := fun q c hqc m0 hm0 =>
        hFr q c hqc m0 (sep_mono (fun _ hx => q4_envMem_heap_irrel (HB := H) hx) hm0)
      refine ⟨H1, ext, rcAdd1 (bagAdd envD.bag rest) nmEq, uNm0, envD.mem (H1, ext) envRaw ⋆ F,
        hInv1, hFr1, huNm0, hR_up0, by fperm hm1', fun expEq H2 m2 hle2 hInv2 hexpEq hm2 => ?_⟩
      have hle02 := lkHeapLeOn_reach_trans hle1 (hle2.anti fun _ hr => q4_reach_mono_rcAdd1 hr)
      have hm2' :
          (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ envD.mem (H2, ext) envRaw ⋆ F) m2 :=
        q4_tz_envMem_swap hm2
      by_cases hex0 : expEq = 0#64
      · subst hex0; rw [qb_optAdd_0] at hInv2
        c0_hsteps; exact finish false 15#32 hle02 hInv2 (fun h => by cases h)
          (fun _ => by decide) hm2'
      · rcases hexpEq with h1 | hexpEqV; · exact absurd h1 hex0
        rw [qb_optAdd_ne hex0] at hInv2
        c0_hsteps
        have hinvL2 := lkTwoZoneExt_to_liveHeapInv (by fperm hm2') hInv2.1.2.2.2.2.2.1
        have hCci2 := qi_ctor_mono_on hle2 (q4_reach_mono_rcAdd1 (q4_reach_mono_addL hEqCiR)) hCci
        have hCiv2 := qi_ctor_mono_on hle2 hR_ivp hCiv
        have hCcv2 := qi_ctor_mono_on hle2 hR_cvp hCcv
        apply wp_call_of_spec; apply hTyF; dsimp only [vals, Arg.val, lkCinfoCValFieldSpec]
        obtain ⟨_, hCci02⟩ := qi_fieldCell_live hinvL2 hCci2 0 (by simp)
        obtain ⟨_, hCiv02⟩ := qi_fieldCell_live hinvL2 hCiv2 0 (by simp)
        obtain ⟨_, hCcv22⟩ := qi_fieldCell_live hinvL2 hCcv2 2 (by simp)
        refine ⟨ivp, cvp, typ, _, _, _, hCci02, hCiv02, hCcv22, ?_⟩
        have hFr2 : LkExtFramed ext (envD.mem (H2, ext) envRaw ⋆ F) := fun q c hqc m0 hm0 =>
          hFr q c hqc m0 (sep_mono (fun _ hx => q4_envMem_heap_irrel (HB := H) hx) hm0)
        apply wp_call_of_spec; apply hEqv; dsimp only [vals, Arg.val]
        refine qi_exprEqv_exact_step hInv2 hFr2 (Or.inl (qi_simpleExpr_expEq uNm0)) hexpEqV
          (TwoZoneReach.root (by unfold rcSupp rcAdd1; simp))
          (liveExprIn_mono_on hle2 (heapClosed_reach _ _) hR_typ hTyR)
          (q4_reach_mono_rcAdd1 (q4_reach_le hle2 hR_typ)) (by fperm hm2') fun eq1 m3 heq1 hm3 => ?_
        have hDropExp (okR : Bool) (errR : BitVec 32)
            (hP : okR = true → lkQuotCheckEqTypePure lkenv = true)
            (hE : okR = false → errR ≠ 0#32) :
            wp (sfCanonΓL1 lkSfRtLiveMod ro) Q (fun _ _ _ _ => False)
              (.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (.var rt, .var expEq, ()) fun _ =>
               .call (as := [i64, i64]) (bs := [i32]) "lk_dec" (.var rt, .var nmEq, ()) fun _ =>
               .ret (.imm okR, .imm errR, ())) m3 := by
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine v2HeapInv_dec hFr2 hInv2 hm3 fun _ H3 m4 hle3 _ hInv3 hm4 =>
            finish okR errR (lkHeapLeOn_reach_trans hle02
              (hle3.anti fun _ hr => q4_reach_mono_rcAdd1 hr)) hInv3 hP hE (q4_tz_envMem_swap hm4)
        by_cases h2e : eq1 = 2#32
        · subst h2e; c0_hsteps
          exact hDropExp false 15#32 (fun h => by cases h) (fun _ => by decide)
        by_cases h1e : eq1 = 1#32
        · subst h1e
          have heqv1 : (lkExpectedEqType uNm0).eqv iv.toConstantVal.type = true := heq1 rfl
          c0_hsteps; apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine v2HeapInv_dec hFr2 hInv2 hm3 fun _ H3 m4 hle3 _ hInv3 hm4 => ?_
          have hle13 := lkHeapLeOn_reach_trans hle2 hle3
          have hle03 := lkHeapLeOn_reach_trans hle1 (hle13.anti fun _ hr => q4_reach_mono_rcAdd1 hr)
          have hEnv3 := v2AlignEnvInv_mono (ext' := ext) hEnv hInv3.1.1
            (hle03.anti fun _ hr => q4_reach_mono_addL hr)
          have hMatch3 :=
            qi_envMatches_mono_on (hle03.anti fun _ hr => q4_reach_mono_addL hr) hMatch
          have hm4' : (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆ envD.mem (H3, ext) envRaw ⋆ F)
              m4 := q4_tz_envMem_swap hm4
          have hinvL3 := lkTwoZoneExt_to_liveHeapInv (by fperm hm4') hInv3.1.2.2.2.2.2.1
          have hCct03 := qi_ctor_mono_on hle13 hR_ctp hCct0
          c0_hsteps; apply wp_call_of_spec; apply hHead; dsimp only [vals, Arg.val]
          refine qi_listHead_live hinvL3 hCct03 ?_
          have hInv3B : v2HeapInv H3 (bagAdd envD.bag (rcAdd1 rest nmEq)) :=
            v2HeapInv_weaken (fun q => by dsimp only [bagAdd, rcAdd1]; split <;> omega) hInv3
          apply wp_call_of_spec; apply sfCanonΓL1_has_env_find_rt_local ro hnd
          dsimp only [vals, Arg.val, UnivTcCicEnvWpBase.lkSfEnvFindRtLocalSpec]
          refine qi_find_local_exact hEnv3.1 hMatch3 hInv3B
            (liveNameIn_mono_on hle13 (heapClosed_reach _ _) hR_cp0 hcNm0) hm4' fun rCi hrCi => ?_
          rcases hrCi with ⟨rfl, _⟩ | ⟨rCiV, hFindRefl, hRCiL, hRCiR⟩
          · c0_hsteps; exact finish false 1#32 hle03 hInv3 (fun h => by cases h)
              (fun _ => by decide) hm4'
          obtain ⟨_, rvp, rcvp, _, rlpp, rtyp, _, _, hCrci, hCrv, hCrcv, hRLps, hRTy⟩ :=
            qi_cinfo_cval_live hRCiL
          have hRCiNe : rCi ≠ 0#64 := hCrci.1
          c0_hsteps; apply wp_call_of_spec; apply hLpsF
          dsimp only [vals, Arg.val, lkCinfoCValFieldSpec]
          obtain ⟨_, hCrci0⟩ := qi_fieldCell_live hinvL3 hCrci 0 (by simp)
          obtain ⟨_, hCrv0⟩ := qi_fieldCell_live hinvL3 hCrv 0 (by simp)
          obtain ⟨_, hCrcv1⟩ := qi_fieldCell_live hinvL3 hCrcv 1 (by simp)
          refine ⟨rvp, rcvp, rlpp, _, _, _, hCrci0, hCrv0, hCrcv1, ?_⟩
          apply wp_call_of_spec; apply hLen; dsimp only [vals, Arg.val, lkListLengthSpec]
          refine ⟨rCiV.toConstantVal.levelParams.length, qi_list_chain_live hinvL3 hRLps, ?_⟩
          by_cases hrlen1 : BitVec.ofNat 64 rCiV.toConstantVal.levelParams.length ≠ 1#64
          · c0_hsteps; exact finish false 13#32 hle03 hInv3 (fun h => by cases h)
              (fun _ => by decide) hm4'
          have hrlen1' := Classical.not_not.mp hrlen1
          obtain ⟨ru0, hRL⟩ := qi_list_len1_of_bv1 hinvL3 hRLps hrlen1'
          rw [hRL] at hRLps; rcases hRLps with ⟨rup0, _, hCrlp0, hru0, _⟩
          rw [hrlen1']
          have hR_rvp : HeapReach H3 (rcSupp (rcAdd1 (bagAdd envD.bag rest) nmEq)) rvp :=
            TwoZoneReach.step (q4_reach_mono_rcAdd1 (q4_reach_mono_addL hRCiR))
              (Or.inl ⟨_, [rvp], [], hCrci, by simp⟩)
          have hR_rcvp : HeapReach H3 (rcSupp (rcAdd1 (bagAdd envD.bag rest) nmEq)) rcvp :=
            TwoZoneReach.step hR_rvp (Or.inl ⟨0, _, _, hCrv, by simp⟩)
          have hR_rlpp : HeapReach H3 (rcSupp (rcAdd1 (bagAdd envD.bag rest) nmEq)) rlpp :=
            TwoZoneReach.step hR_rcvp (Or.inl ⟨0, _, _, hCrcv, by simp⟩)
          have hR_rtyp : HeapReach H3 (rcSupp (rcAdd1 (bagAdd envD.bag rest) nmEq)) rtyp :=
            TwoZoneReach.step hR_rcvp (Or.inl ⟨0, _, _, hCrcv, by simp⟩)
          have hR_rup0 : HeapReach H3 (rcSupp (rcAdd1 (bagAdd envD.bag rest) nmEq)) rup0 :=
            TwoZoneReach.step hR_rlpp (Or.inl ⟨1, _, _, hCrlp0, by simp⟩)
          have hFr3 : LkExtFramed ext (envD.mem (H3, ext) envRaw ⋆ F) := fun q c hqc m0 hm0 =>
            hFr q c hqc m0 (sep_mono (fun _ hx => q4_envMem_heap_irrel (HB := H) hx) hm0)
          c0_hsteps; apply wp_call_of_spec; apply hHead; dsimp only [vals, Arg.val]
          refine qi_listHead_live hinvL3 hCrlp0 ?_
          apply wp_call_of_spec; apply sfCanonΓL1_has_v2_quot_mk_expected_eq_refl_type_exact ro hnd
          dsimp only [vals, Arg.val, v2QuotMkExpEqReflTyExactSpec]
          refine ⟨H3, ext, rcAdd1 (bagAdd envD.bag rest) nmEq, ru0,
            envD.mem (H3, ext) envRaw ⋆ F, hInv3, hFr3,
            liveNameIn_mono_on hle13 (heapClosed_reach _ _)
              (TwoZoneReach.root (by unfold rcSupp rcAdd1; simp)) hnmEqV,
            hru0, TwoZoneReach.root (by unfold rcSupp rcAdd1; simp), hR_rup0,
            by fperm hm4', fun expR H4 m5 hle4 hInv4 hexpR hm5 => ?_⟩
          have hle04 := lkHeapLeOn_reach_trans hle03 (hle4.anti fun _ hr => q4_reach_mono_rcAdd1 hr)
          have hm5' : (LkTwoZoneExtInv rt H4 LkPersistMap.empty ext ⋆ envD.mem (H4, ext) envRaw ⋆ F)
              m5 := q4_tz_envMem_swap hm5
          by_cases hxr0 : expR = 0#64
          · subst hxr0; rw [qb_optAdd_0] at hInv4
            c0_hsteps; exact finish false 15#32 hle04 hInv4 (fun h => by cases h)
              (fun _ => by decide) hm5'
          · rcases hexpR with h1 | hexpRV; · exact absurd h1 hxr0
            rw [qb_optAdd_ne hxr0] at hInv4; c0_hsteps
            have hinvL4 := lkTwoZoneExt_to_liveHeapInv (by fperm hm5') hInv4.1.2.2.2.2.2.1
            have hCrci4 :=
              qi_ctor_mono_on hle4 (q4_reach_mono_rcAdd1 (q4_reach_mono_addL hRCiR)) hCrci
            have hCrv4 := qi_ctor_mono_on hle4 hR_rvp hCrv
            have hCrcv4 := qi_ctor_mono_on hle4 hR_rcvp hCrcv
            apply wp_call_of_spec; apply hTyF; dsimp only [vals, Arg.val, lkCinfoCValFieldSpec]
            obtain ⟨_, hCrci04⟩ := qi_fieldCell_live hinvL4 hCrci4 0 (by simp)
            obtain ⟨_, hCrv04⟩ := qi_fieldCell_live hinvL4 hCrv4 0 (by simp)
            obtain ⟨_, hCrcv24⟩ := qi_fieldCell_live hinvL4 hCrcv4 2 (by simp)
            refine ⟨rvp, rcvp, rtyp, _, _, _, hCrci04, hCrv04, hCrcv24, ?_⟩
            have hFr4 : LkExtFramed ext (envD.mem (H4, ext) envRaw ⋆ F) := fun q c hqc m0 hm0 =>
              hFr q c hqc m0 (sep_mono (fun _ hx => q4_envMem_heap_irrel (HB := H) hx) hm0)
            apply wp_call_of_spec; apply hEqv; dsimp only [vals, Arg.val]
            refine qi_exprEqv_exact_step hInv4 hFr4 (Or.inr (qi_simpleExpr_expRefl ru0))
              (liveExprIn_mono_on hle4 (heapClosed_reach _ _) hR_rtyp hRTy)
              (q4_reach_mono_rcAdd1 (q4_reach_le hle4 hR_rtyp)) hexpRV
              (TwoZoneReach.root (by unfold rcSupp rcAdd1; simp)) (by fperm hm5')
              fun eq2 m6 heq2 hm6 => ?_
            have hDropRefl (okR : Bool) (errR : BitVec 32)
                (hP : okR = true → lkQuotCheckEqTypePure lkenv = true)
                (hE : okR = false → errR ≠ 0#32) :
                wp (sfCanonΓL1 lkSfRtLiveMod ro) Q (fun _ _ _ _ => False)
                  (.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (.var rt, .var expR, ())
                    fun _ => .call (as := [i64, i64]) (bs := [i32]) "lk_dec"
                      (.var rt, .var nmEq, ()) fun _ => .ret (.imm okR, .imm errR, ())) m6 := by
              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
              refine v2HeapInv_dec hFr4 hInv4 hm6 fun _ H5 m7 hle5 _ hInv5 hm7 =>
                finish okR errR (lkHeapLeOn_reach_trans hle04
                  (hle5.anti fun _ hr => q4_reach_mono_rcAdd1 hr)) hInv5 hP hE
                  (q4_tz_envMem_swap hm7)
            by_cases h2e2 : eq2 = 2#32
            · subst h2e2; c0_hsteps; exact hDropRefl false 15#32 (fun h => by cases h)
                (fun _ => by decide)
            by_cases h1e2 : eq2 = 1#32
            · subst h1e2
              have heqv2 : rCiV.toConstantVal.type.eqv (lkExpectedEqReflType ru0) = true := heq2 rfl
              c0_hsteps
              refine hDropRefl true 0#32 (fun _ => ?_) (fun h => by cases h)
              unfold lkQuotCheckEqTypePure
              rw [hFindEq]; dsimp only; rw [hLps, hCts]; dsimp only
              rw [heqv1]; simp only [↓reduceIte, hFindRefl]
              dsimp only [LkConstInfo.levelParams, LkConstInfo.type]
              rw [hRL]; exact heqv2
            · c0_hsteps; exact hDropRefl false 13#32 (fun h => by cases h) (fun _ => by decide)
        · c0_hsteps; exact hDropExp false 13#32 (fun h => by cases h) (fun _ => by decide)

private theorem qi_addConstLocal_exact_step {rt envRaw ciPtr : BitVec 64} {H : LkHeapMap}
    {ext : AllocMap} {R : Bag} {qv : LkQuotVal} {d : LkDecodeEnvData} {lkenv : LkEnv}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hrtNe : rt ≠ 0#64) (hEnv : v2AlignEnvInv (H, ext) envRaw d)
    (hMatch : qi_envMatches H d lkenv) (hFresh : lkenv.find? qv.toConstantVal.name = none)
    (hci : LiveCInfoIn H ciPtr (.quotInfo qv)) (hciR : HeapReach H (rcSupp R) ciPtr)
    (hInv : v2HeapInv H (bagAdd d.bag R)) (hSp : v2EnvExtSplit ext envRaw d F)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ d.mem (H, ext) envRaw ⋆ F) m)
    (hQ : ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (d' : LkDecodeEnvData)
        (m' : Mem 64),
      H ⊆_heap H' →
      (∀ q c, (∀ mF, F mF → q ∈ mF) → ext q = some c → ext' q = some c) →
      (∀ q c, ext' q = some c → (d'.es ≠ 0#64 ∧ q = d'.es) ∨
        ((d.es ≠ 0#64 → q ≠ d.es) ∧ ext q = some c)) →
      v2EnvExtSplit ext' envRaw d' F →
      v2AlignEnvInv (H', ext') envRaw d' →
      v2HeapInv H' (bagAdd d'.bag R) →
      (rc = 0#32 → ∃ lkenv', lkenv.addConst (.quotInfo qv) = some lkenv' ∧
        qi_envMatches H' d' lkenv') →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ d'.mem (H', ext') envRaw ⋆ F) m' →
      Q (rc, ()) m') :
    lkSfEnvAddConstLocalSpec (rt, 0#64, envRaw, ciPtr, ()) m Q (fun _ _ _ _ => False) := by
  let Qv2 : Post [i32] := fun (rc, ()) m' =>
    ∃ (H' : LkHeapMap) (ext' : AllocMap) (d' : LkDecodeEnvData),
      H ⊆_heap H' ∧
      (∀ q c, (∀ mF, F mF → q ∈ mF) → ext q = some c → ext' q = some c) ∧
      (∀ q c, ext' q = some c → (d'.es ≠ 0#64 ∧ q = d'.es) ∨
        ((d.es ≠ 0#64 → q ≠ d.es) ∧ ext q = some c)) ∧
      v2EnvExtSplit ext' envRaw d' F ∧
      v2AlignEnvInv (H', ext') envRaw d' ∧
      v2HeapInv H' (bagAdd d'.bag R) ∧
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ d'.mem (H', ext') envRaw ⋆ F) m'
  have hLoc : lkSfEnvAddConstLocalSpec (rt, 0#64, envRaw, ciPtr, ()) m Qv2
      (fun _ _ _ _ => False) :=
    UnivV2CapstoneWireIndLast2.v2_envAddConst_of_local
      ⟨H, ext, R, .quotInfo qv, d, F, hrtNe, hEnv.1, hEnv.2, (fun _ h => by cases h),
       hci, hciR, hInv, hSp, hm, fun rc H' ext' d' m' hsub hK hN hE1 hE2 hI' _ hm' =>
        ⟨H', ext', d', hsub, hK, hN, v2EnvExtSplit_of_add hSp hN, ⟨hE1, hE2⟩, hI', hm'⟩⟩
  have hinv0 := lkTwoZoneExt_to_liveHeapInv (by fperm hm) hInv.1.2.2.2.2.2.1
  rcases hci with ⟨vp0, hCci0, cvp0, hCqv0, nmp0, lpp0, typ0, hCcv0, hNm0, hLps0, hTy0⟩
  have hciNe : ¬ (rt = 0#64 ∨ envRaw = 0#64 ∨ ciPtr = 0#64 ∨ isTaggedScalar ciPtr = true) :=
    not_or.mpr ⟨hrtNe, not_or.mpr ⟨hEnv.1.1, not_or.mpr ⟨hCci0.1, by rw [hCci0.2.1]; decide⟩⟩⟩
  dsimp only [lkSfEnvAddConstLocalSpec, lkSfEnvInsertCoreLocalSpec, lkCps,
    TypeChecker.EngineWpState.lkCps] at hLoc ⊢
  rw [ite_eq_right hciNe] at hLoc ⊢
  dsimp only [lkCinfoKindSpec, lkObjTagSpec, lkCps, TypeChecker.EngineWpState.lkCps] at hLoc ⊢
  rw [ite_eq_right (by rw [hCci0.2.1]; decide)] at hLoc ⊢
  rcases hLoc with ⟨hdr, Rh, hmH, hbr0⟩; refine ⟨hdr, Rh, hmH, ?_⟩
  by_cases hk7 : 7 < (hdr.tag.setWidth 32).toNat
  · rw [ite_eq_left hk7] at hbr0 ⊢
    rcases hbr0 with ⟨H', ext', d', h1, h2, h3, h4, h5, h6, hm'⟩
    exact hQ _ H' ext' d' m h1 h2 h3 h4 h5 h6 (fun h => absurd h (by decide)) hm'
  rw [ite_eq_right hk7] at hbr0 ⊢
  dsimp only [lkCinfoCValFieldSpec, lkCps, TypeChecker.EngineWpState.lkCps] at hbr0 ⊢
  rcases hbr0 with ⟨vp, cv, nm, R1, R2, R3, hm1, hm2, hm3, hbr1⟩
  refine ⟨vp, cv, nm, R1, R2, R3, hm1, hm2, hm3, ?_⟩
  have hvpEq : vp = vp0 := liveCtor_field_det hinv0 hCci0 (idx := 0) (by simp) hm1; subst hvpEq
  have hcvEq : cv = cvp0 := liveCtor_field_det hinv0 hCqv0 (idx := 0) (by simp) hm2; subst hcvEq
  have hnmEq : nm = nmp0 := liveCtor_field_det hinv0 hCcv0 (idx := 0) (by simp) hm3; subst hnmEq
  by_cases hnm0 : nm = 0#64
  · rw [ite_eq_left hnm0] at hbr1 ⊢
    rcases hbr1 with ⟨H', ext', d', h1, h2, h3, h4, h5, h6, hm'⟩
    exact hQ _ H' ext' d' m h1 h2 h3 h4 h5 h6 (fun h => absurd h (by decide)) hm'
  rw [ite_eq_right hnm0] at hbr1 ⊢
  rcases hbr1 with ⟨qnm, hUpQ, es, cap, len, tm, qi, tl, ver, upEnv, ug, slots, R0, hmEnv, hBr⟩
  have hqnmEq : qv.toConstantVal.name = qnm := liveNameIn_eq_of_upNameAt hinv0 hNm0 hUpQ
  subst hqnmEq
  obtain ⟨RF, hRF⟩ := qi_envMem_to_full_slots hEnv.1 (by fperm hm)
  have hFullAtM : (lkEnvFullMem envRaw es cap len tm qi tl ver upEnv ug ⋆
      ((if cap ≠ 0#64 ∧ es ≠ 0#64 then lkEnvSlots es slots else emp) ⋆ R0)) m := by
    by_cases hc : cap ≠ 0#64 ∧ es ≠ 0#64
    · rw [ite_eq_left hc] at hmEnv ⊢; fperm hmEnv
    · rw [ite_eq_right hc] at hmEnv ⊢; rw [emp_sep]; exact hmEnv
  have hDet0 := qi_envFullMem_det hFullAtM (by fperm hRF)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hDet0
  have hWrap : ∀ {m1 : Mem 64} (es1 cap1 : BitVec 64) (qi1 tl1 : BitVec 32)
      (slots1 : List LkEnvSlot),
      ((qi1 &&& 1#32) != 0#32) = lkenv.quotInit → tl1.toNat = lkenv.trustLevel →
      LkEnvProbeWf slots1 →
      (∀ ent, (ent ∈ slots1 ∧ (ent.state &&& 3#64) = 1#64) ↔
        (ent ∈ d.slots ∧ (ent.state &&& 3#64) = 1#64)) →
      (∀ (es2 cap2 len2 tm2 ver2 up2 ug2 : BitVec 64) (qi2 tl2 : BitVec 32)
          (s2 : List LkEnvSlot) (R2 : Mem 64 → Prop),
        s2.length = cap2.toNat →
        (lkEnvFullMem envRaw es2 cap2 len2 tm2 qi2 tl2 ver2 up2 ug2 ⋆ lkEnvSlots es2 s2 ⋆ R2) m1 →
        es2 = es1 ∧ cap2 = cap1 ∧ qi2 = qi1 ∧ tl2 = tl1 ∧ s2 = slots1) →
      lkSfEnvInsertSlotWrap envRaw ciPtr nm qv.toConstantVal.name.hash 0#32 m1 Qv2 →
      lkSfEnvInsertSlotWrap envRaw ciPtr nm qv.toConstantVal.name.hash 0#32 m1 Q := by
    intro m1 es1 cap1 qi1 tl1 slots1 hqi1 htl1 hpwf1 hSame1 hDet1 hw
    dsimp only [lkSfEnvInsertSlotWrap] at hw ⊢
    rw [ite_eq_left rfl] at hw ⊢
    rcases hw with ⟨es2, cap2, len2, tm2, qi2, tl2, ver2, up2, ug2, s2, R2,
      hc2, hpow2, hlt2, hsl2, hm2, hfind⟩
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hDet1 es2 cap2 len2 tm2 ver2 up2 ug2 qi2 tl2 s2 R2 hsl2 hm2
    refine ⟨es2, cap2, len2, tm2, qi2, tl2, ver2, up2, ug2, s2, R2, hc2, hpow2, hlt2, hsl2, hm2, ?_⟩
    cases hfi : lkEnvFindInsertSlot s2 (cap2 - 1#64)
        (qv.toConstantVal.name.hash &&& (cap2 - 1#64)) cap2 cap2 cap2.toNat with
    | none =>
      rw [hfi] at hfind
      rcases hfind with ⟨H', ext', d', h1, h2, h3, h4, h5, h6, hm'⟩
      exact hQ _ H' ext' d' m1 h1 h2 h3 h4 h5 h6 (fun h => absurd h (by decide)) hm'
    | some pr =>
      rcases pr with ⟨dst, reusedTomb⟩; rw [hfi] at hfind
      obtain ⟨_, _, hsl3, _, _, hSlots3Iff⟩ :=
        lkEnvFindInsertSlot_set_props hc2 hpow2 hsl2 hpwf1 hfi
      intro m0 hm0
      refine Env.QuotProofs.lkIncSpec_mono _ _ _ _ _ _ (hfind m0 hm0) fun () m1a h1a =>
        Env.QuotProofs.lkIncSpec_mono _ _ _ _ _ _ h1a fun () m2a ⟨R2a, hm2a, hk2⟩ =>
          ⟨R2a, hm2a, fun m3a hm3a => ?_⟩
      rcases hk2 m3a hm3a with ⟨H', ext', d', h1, h2, h3, h4, h5, h6, hm'⟩
      refine hQ 0#32 H' ext' d' m3a h1 h2 h3 h4 h5 h6 (fun _ => ?_) hm'
      obtain ⟨RF', hRF'⟩ := qi_envMem_to_full_slots h5.1 (by fperm hm')
      have hDet3 := qi_envFullMem_det (by fperm hm3a) (by fperm hRF')
      obtain ⟨hEs3, hCap3, _, _, hQi3, hTl3, _, _, _⟩ := hDet3
      have hes' : d'.es ≠ 0#64 := fun h0 => by
        have := (h5.1.2.1 h0).1; rw [← hCap3] at this; exact hc2 this
      have hSl3 : d'.slots = s2.set dst.toNat ⟨nm, qv.toConstantVal.name.hash, ciPtr, 1#64⟩ := by
        rw [← hCap3, ite_eq_right hc2, ← hEs3] at hRF'
        exact qi_envSlots_det (by rw [(h5.1.2.2 hes').2.2.2.2.2.2.1, ← hCap3, hsl3, hsl2])
          (by fperm hRF') (by fperm hm3a)
      let lkenv' : LkEnv :=
        { constants := (qv.toConstantVal.name, .quotInfo qv) :: lkenv.constants
          quotInit := lkenv.quotInit, trustLevel := lkenv.trustLevel }
      have hAddOk : lkenv.addConst (.quotInfo qv) = some lkenv' := by
        simp [LkEnv.addConst, LkEnv.contains, hFresh, LkConstInfo.name, LkConstInfo.toConstantVal,
          lkenv']
      have hNm' := liveNameIn_mono h1 hNm0
      have hCi' : LiveCInfoIn H' ciPtr (.quotInfo qv) :=
        liveCInfoIn_mono h1 ⟨vp, hCci0, cv, hCqv0, nm, lpp0, typ0, hCcv0, hNm0, hLps0, hTy0⟩
      refine ⟨lkenv', hAddOk, by rw [← hQi3]; exact hqi1, by rw [← hTl3]; exact htl1, ?_, ?_⟩
      · intro ent hent hst
        rw [hSl3] at hent
        rcases (hSlots3Iff ent).mp ⟨hent, hst⟩ with rfl | hOld1
        · exact ⟨qv.toConstantVal.name, .quotInfo qv, hNm', rfl, hCi', rfl,
            by simp [LkEnv.find?, lkenv']⟩
        · obtain ⟨hOldD, hstOld⟩ := (hSame1 ent).mp hOld1
          obtain ⟨nmO, ciO, hnmO, hhO, hciO, hcnO, hfindO⟩ := hMatch.2.2.1 ent hOldD hstOld
          have hneQ : nmO ≠ qv.toConstantVal.name := fun heq => by
            rw [heq, hFresh] at hfindO; cases hfindO
          refine ⟨nmO, ciO, liveNameIn_mono h1 hnmO, hhO, liveCInfoIn_mono h1 hciO, hcnO, ?_⟩
          simp only [LkEnv.find?, lkenv', List.find?_cons]
          rw [beq_false_of_ne (Ne.symm hneQ)]; exact hfindO
      · intro nmK ciK hfindK
        simp only [LkEnv.find?, lkenv', List.find?_cons] at hfindK
        by_cases heqK : nmK = qv.toConstantVal.name
        · subst heqK; simp only [beq_self_eq_true, Option.map_some, Option.some.injEq] at hfindK
          subst hfindK
          refine ⟨⟨nm, qv.toConstantVal.name.hash, ciPtr, 1#64⟩, ?_,
            (by decide : ((1#64 : BitVec 64) &&& 3#64) = 1#64), hNm', rfl, hCi'⟩
          rw [hSl3]; exact ((hSlots3Iff _).mpr (Or.inl rfl)).1
        · have hbe : (qv.toConstantVal.name == nmK) = false := beq_false_of_ne (Ne.symm heqK)
          rw [hbe] at hfindK
          obtain ⟨ent, hent, hst, hnmE, hhE, hciE⟩ := hMatch.2.2.2 nmK ciK hfindK
          have hent1 := (hSame1 ent).mpr ⟨hent, hst⟩
          refine ⟨ent, ?_, hst, liveNameIn_mono h1 hnmE, hhE, liveCInfoIn_mono h1 hciE⟩
          rw [hSl3]; exact ((hSlots3Iff ent).mpr (Or.inr hent1)).1
  have hRehWrap : ∀ {newCap : BitVec 64},
      lkCps lkEnvRehashSpec (rt, envRaw, newCap, ())
        (fun (ok, ()) m2 =>
          if ok = 0#64 then Qv2 (1#32, ()) m2
          else lkSfEnvInsertSlotWrap envRaw ciPtr nm qv.toConstantVal.name.hash 0#32 m2 Qv2) m →
      lkCps lkEnvRehashSpec (rt, envRaw, newCap, ())
        (fun (ok, ()) m2 =>
          if ok = 0#64 then Q (1#32, ()) m2
          else lkSfEnvInsertSlotWrap envRaw ciPtr nm qv.toConstantVal.name.hash 0#32 m2 Q) m := by
    intro newCap hr
    rcases hr with ⟨oe, oc, ol, ot, oq, otl, ov, oup, oug, Ro, hbrR⟩
    refine ⟨oe, oc, ol, ot, oq, otl, ov, oup, oug, Ro, ?_⟩
    by_cases hbad : newCap = 0#64 ∨ (newCap &&& (newCap - 1#64)) ≠ 0#64 ∨
        0x04000000 < newCap.toNat ∨ newCap.toNat ≤ ol.toNat
    · rw [ite_eq_left hbad] at hbrR ⊢
      refine ⟨hbrR.1, ?_⟩
      have h1 := hbrR.2; dsimp only at h1 ⊢; rw [ite_eq_left rfl] at h1 ⊢
      rcases h1 with ⟨H', ext', d', a1, a2, a3, a4, a5, a6, hm'⟩
      exact hQ _ H' ext' d' m a1 a2 a3 a4 a5 a6 (fun h => absurd h (by decide)) hm'
    · rw [ite_eq_right hbad] at hbrR ⊢
      rcases hbrR with ⟨regs, live, oldSlots, oldAlloc, hOkR, hmR, hOomR, hPostR⟩
      have hDetR := qi_envFullMem_det (by fperm hmR) (by fperm hRF)
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hDetR
      have hOldSlEq : d.es ≠ 0#64 → oldSlots = d.slots := fun hesNe => by
        rcases hOkR with h0 | ⟨hslOld, _⟩
        · exact absurd h0 hesNe
        · have hcNe : d.cap ≠ 0#64 := fun h0 => by
            have := (hEnv.1.2.2 hesNe).1; rw [h0] at this; simp at this
          rw [ite_eq_right hcNe] at hRF; rw [ite_eq_right hesNe] at hmR
          exact qi_envSlots_det (by rw [hslOld, (hEnv.1.2.2 hesNe).2.2.2.2.2.2.1])
            (by fperm hmR) (by fperm hRF)
      refine ⟨regs, live, oldSlots, oldAlloc, hOkR, hmR, fun m1 hoom hm1 => ?_,
        fun ne regs' na m1 h1 h2 h3 h4 h5 h6 h7 hm1 => ?_⟩
      · have h1 := hOomR m1 hoom hm1; dsimp only at h1 ⊢; rw [ite_eq_left rfl] at h1 ⊢
        rcases h1 with ⟨H', ext', d', a1, a2, a3, a4, a5, a6, hm'⟩
        exact hQ _ H' ext' d' m1 a1 a2 a3 a4 a5 a6 (fun h => absurd h (by decide)) hm'
      · have hP := hPostR ne regs' na m1 h1 h2 h3 h4 h5 h6 h7 hm1
        dsimp only at hP ⊢; rw [ite_eq_right (by decide : (1#64 : BitVec 64) ≠ 0#64)] at hP ⊢
        have hnc0 : newCap ≠ 0#64 := fun h0 => hbad (Or.inl h0)
        have hncPow : (newCap &&& (newCap - 1#64)) = 0#64 :=
          Classical.not_not.mp fun hne => hbad (Or.inr (Or.inl hne))
        have hLenEq : lkEnvCountUsed d.slots = d.len.toNat := by
          by_cases hes : d.es = 0#64
          · rw [(hEnv.1.2.1 hes).2.1, (hEnv.1.2.1 hes).2.2.2.1]; rfl
          · exact (hEnv.1.2.2 hes).2.2.2.2.2.2.2.1
        have hUsedLt : lkEnvCountUsed d.slots < newCap.toNat := by
          rw [hLenEq]; exact Nat.lt_of_not_le fun hle => hbad (Or.inr (Or.inr (Or.inr hle)))
        let finalSlots :=
          if d.es = 0#64 then List.replicate newCap.toNat LkEnvSlot.empty
          else lkEnvRehashFold newCap (List.replicate newCap.toNat LkEnvSlot.empty) oldSlots
        have hFinProps : finalSlots.length = newCap.toNat ∧ LkEnvProbeWf finalSlots ∧
            (∀ ent, (ent ∈ finalSlots ∧ (ent.state &&& 3#64) = 1#64) ↔
              (ent ∈ d.slots ∧ (ent.state &&& 3#64) = 1#64)) := by
          by_cases hes : d.es = 0#64
          · dsimp only [finalSlots]; rw [ite_eq_left hes]
            refine ⟨List.length_replicate, ?_, fun ent => ?_⟩
            · intro i hi hst _ _
              simp only [List.getElem_replicate] at hst; exact absurd hst (by decide)
            · rw [(hEnv.1.2.1 hes).2.2.2.1]
              constructor
              · rintro ⟨hm, hst⟩
                rw [(List.mem_replicate.mp hm).2] at hst; exact absurd hst (by decide)
              · rintro ⟨hm, _⟩; cases hm
          · dsimp only [finalSlots]; rw [ite_eq_right hes, hOldSlEq hes]
            have ⟨hslF, _, hpwfF, hSameF⟩ := lkEnvRehashFold_props hnc0 hncPow hUsedLt
            exact ⟨hslF, hpwfF, hSameF⟩
        refine hWrap ne newCap d.qi d.tl finalSlots hMatch.1 hMatch.2.1
          hFinProps.2.1 hFinProps.2.2
          (fun es2 cap2 len2 tm2 ver2 up2 ug2 qi2 tl2 s2 R2 hsl2 hm2 => ?_)
          hP
        have hDet2 := qi_envFullMem_det (by fperm hm2) (by fperm hm1)
        obtain ⟨rfl, rfl, _, _, rfl, rfl, _, _, _⟩ := hDet2
        exact ⟨rfl, rfl, rfl, rfl,
          qi_envSlots_det (by rw [hsl2, hFinProps.1]) (by fperm hm2) (by fperm hm1)⟩
  have hAfter :
      lkSfEnvInsertAfterLocalSpec rt envRaw ciPtr nm qv.toConstantVal.name.hash 0#32
        d.cap d.len d.tombs m Qv2 →
      lkSfEnvInsertAfterLocalSpec rt envRaw ciPtr nm qv.toConstantVal.name.hash 0#32
        d.cap d.len d.tombs m Q := by
    intro hA; dsimp only [lkSfEnvInsertAfterLocalSpec] at hA ⊢
    by_cases hc0 : d.cap = 0#64
    · rw [ite_eq_left hc0] at hA ⊢; exact hRehWrap hA
    · rw [ite_eq_right hc0] at hA ⊢
      by_cases hg : (d.cap * 3#64).ult ((d.len + d.tombs + 1#64) * 4#64) = true
      · rw [ite_eq_left hg] at hA ⊢; exact hRehWrap hA
      · rw [ite_eq_right hg] at hA ⊢
        have hesNe : d.es ≠ 0#64 := fun h0 => hc0 (hEnv.1.2.1 h0).1
        have hpwf0 : LkEnvProbeWf d.slots := (hEnv.1.2.2 hesNe).2.2.2.2.2.2.2.2.2.1
        have hsl0 : d.slots.length = d.cap.toNat := (hEnv.1.2.2 hesNe).2.2.2.2.2.2.1
        refine hWrap d.es d.cap d.qi d.tl d.slots hMatch.1 hMatch.2.1 hpwf0 (fun _ => Iff.rfl)
          (fun es2 cap2 len2 tm2 ver2 up2 ug2 qi2 tl2 s2 R2 hsl2 hm2 => ?_) hA
        have hDet2 := qi_envFullMem_det (by fperm hm2) (by fperm hRF)
        obtain ⟨rfl, rfl, _, _, rfl, rfl, _, _, _⟩ := hDet2
        rw [ite_eq_right hc0] at hRF
        exact ⟨rfl, rfl, rfl, rfl,
          qi_envSlots_det (by rw [hsl2, hsl0]) (by fperm hm2) (by fperm hRF)⟩
  refine ⟨qv.toConstantVal.name, hUpQ, d.es, d.cap, d.len, d.tombs, d.qi, d.tl, d.ver, 0#64,
    d.upGen, slots, R0, hmEnv, ?_⟩
  by_cases hc : d.cap ≠ 0#64 ∧ d.es ≠ 0#64
  · rw [ite_eq_left hc] at hBr ⊢
    rcases hBr with ⟨kns, hpow, hlt, hsl, hms, hpr⟩
    refine ⟨kns, hpow, hlt, hsl, hms, ?_⟩
    cases hfs : lkEnvFindSlot slots kns qv.toConstantVal.name.hash qv.toConstantVal.name
        (d.cap - 1#64) (qv.toConstantVal.name.hash &&& (d.cap - 1#64)) d.cap.toNat with
    | some j =>
      rw [hfs] at hpr; dsimp only at hpr ⊢; rw [ite_eq_left rfl] at hpr ⊢
      rcases hpr with ⟨H', ext', d', h1, h2, h3, h4, h5, h6, hm'⟩
      exact hQ _ H' ext' d' m h1 h2 h3 h4 h5 h6 (fun h => absurd h (by decide)) hm'
    | none => rw [hfs] at hpr; exact hAfter hpr
  · rw [ite_eq_right hc] at hBr ⊢; exact hAfter hBr

public theorem qi_has_quot_add_const (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lean__quot_add_const" qi_quotAddConstSpec := by
  have hE : List.Sublist [lk_env_add_const] lkSfEnvLocalCore_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_env_add_const") rfl
  have hQ : List.Sublist [lk_quot_err_of_env_rc, lean__quot_add_const] lkQuot_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_quot_err_of_env_rc" || f.name == "lean__quot_add_const") rfl
  have hSub : List.Sublist ([lk_env_add_const, lk_quot_err_of_env_rc] ++ [lean__quot_add_const])
      lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt (List.nil_sublist _) (List.nil_sublist _) hE
      (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_env_add_const, lk_quot_err_of_env_rc])
    (f := lean__quot_add_const) hSub (by t_kernel_rfl) lean__quot_add_const_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h) ?_
  dsimp [lean__quot_add_const]; rintro ⟨rt, pool, envRaw, ciPtr, ⟨⟩⟩ m Q
    ⟨H, ext, R, qv, envD, lkenv, F, hrtNe, hEnv, hMatch, hFresh, hCi, hRCi, hInv, hSp, hm, hQ⟩
  unfold Func.wp lean__quot_add_const_body
  apply wp_call_of_spec; apply sfCanonΓL1_has_env_add_const_local ro hnd
  dsimp only [vals, Arg.val]
  refine qi_addConstLocal_exact_step hrtNe hEnv hMatch hFresh hCi hRCi hInv hSp hm
    fun rc H' ext' envD' m' hsub hFext hNew hSp' hEnv' hInv' hOk hm' => ?_
  by_cases hrc : rc = 0#32
  · subst hrc; c0_hsteps
    exact hQ true 0#32 H' ext' envD' m' hsub.to_on hFext hNew hSp' hEnv' hInv'
      (fun _ => hOk rfl) (fun h => by cases h) hm'
  · c0_hsteps; apply wp_call_of_spec; apply sfCanonΓL1_has_quot_err_of_env_rc ro hnd
    dsimp only [vals, Arg.val, Env.QuotProofs.lkQuotErrOfEnvRcSpec]
    have hErrNe0 : Env.QuotProofs.lkQuotErrOfEnvRc rc ≠ 0#32 := by
      unfold Env.QuotProofs.lkQuotErrOfEnvRc
      rw [ite_eq_right hrc]
      by_cases h2 : rc = 2#32; · rw [ite_eq_left h2]; decide
      rw [ite_eq_right h2]
      by_cases h1 : rc = 1#32; · rw [ite_eq_left h1]; decide
      rw [ite_eq_right h1]; decide
    c0_hsteps
    exact hQ false _ H' ext' envD' m' hsub.to_on hFext hNew hSp' hEnv' hInv'
      (fun h => by cases h) (fun _ => hErrNe0) hm'

/-! ## 2. Unconditional Compiled `lk_env_add_quot` Soundness (`quotInit = false` & `true`!) -/

@[expose] public def qi_envMarkQuotClean4Spec : Spec [i64, i64, i64, i64, i64, i64] [] :=
  fun (_pool, envRaw, nmQ, nmMk, nmL, nmI, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag) (envD : LkDecodeEnvData)
      (lkenv : LkEnv) (nQ nMk nL nI : LkName) (F : Mem 64 → Prop),
      v2AlignEnvInv (H, ext) envRaw envD ∧ qi_envMatches H envD lkenv ∧
      v2HeapInv H (bagAdd envD.bag R) ∧
      LiveNameIn H nmQ nQ ∧ LiveNameIn H nmMk nMk ∧ LiveNameIn H nmL nL ∧ LiveNameIn H nmI nI ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envD.mem (H, ext) envRaw ⋆ F) m ∧
      ∀ (envD' : LkDecodeEnvData) (m' : Mem 64),
        envD'.bag = envD.bag → envD'.es = envD.es →
        v2AlignEnvInv (H, ext) envRaw envD' → qi_envMatches H envD' lkenv →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envD'.mem (H, ext) envRaw ⋆ F) m' →
        Q () m'

private theorem qi_set_clean_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hSet : Γ.Has "lk_env_set_entry_clean" UnivArenaSnapWpClean.sfEnvSetEntryCleanLiveSpec)
    {rt pool envRaw nm : BitVec 64} {H : LkHeapMap} {ext : AllocMap} {R : Bag}
    {envD : LkDecodeEnvData} {lkenv : LkEnv} {nV : LkName} {F : Mem 64 → Prop} {m : Mem 64}
    (hEnv : v2AlignEnvInv (H, ext) envRaw envD) (hMatch : qi_envMatches H envD lkenv)
    (hInv : v2HeapInv H (bagAdd envD.bag R)) (hnm : LiveNameIn H nm nV)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envD.mem (H, ext) envRaw ⋆ F) m)
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : ∀ rc envD' m', envD'.bag = envD.bag → envD'.es = envD.es →
      v2AlignEnvInv (H, ext) envRaw envD' → qi_envMatches H envD' lkenv →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envD'.mem (H, ext) envRaw ⋆ F) m' →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i32]) "lk_env_set_entry_clean"
      (.var pool, .var envRaw, .var nm, ()) k) m := by
  apply wp_call_of_spec; apply hSet
  dsimp only [vals, Arg.val, UnivArenaSnapWpClean.sfEnvSetEntryCleanLiveSpec]
  have hinvL := lkTwoZoneExt_to_liveHeapInv (by fperm hm) hInv.1.2.2.2.2.2.1
  obtain ⟨Slack, hPack, hmSp⟩ := q4_env_split_clean hEnv.1 (by fperm hm :
    (envD.mem (H, ext) envRaw ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m)
  obtain ⟨hsl, hcapP, hKeys⟩ := q4_env_table_props hEnv.1
  refine ⟨rt, H, nV, envD.es, envD.cap, envD.len, envD.tombs, envD.ver, envD.upGen, envD.qi,
    envD.tl, envD.slots, Slack ⋆ LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F,
    hinvL, hnm, hEnv.1.1, hsl, hcapP, hKeys, by fperm hmSp, fun rc slots' m' hD hm' => ?_⟩
  have ⟨hBagEq, _, hEnv'⟩ := q4_cleanBitDelta_preserves_alignEnvInv hD hEnv
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp (by fperm hm' :
    ((lkEnvFullMem envRaw envD.es envD.cap envD.len envD.tombs envD.qi envD.tl envD.ver 0#64
        envD.upGen ⋆
      (if envD.cap = 0#64 then emp else lkEnvSlots envD.es slots') ⋆ Slack) ⋆
     (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m')
  exact hk rc { envD with slots := slots' } m' hBagEq rfl hEnv' (qi_envMatches_cleanDelta hD hMatch)
    (by have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hPack slots' m1 hD hm1, hm2⟩; fperm h0)

public theorem qi_has_env_mark_quot_clean4 (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_mark_quot_clean4" qi_envMarkQuotClean4Spec := by
  have hSc : List.Sublist [lk_env_set_entry_clean, lk_env_mark_quot_clean4] lkStd3CleanCache_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_env_set_entry_clean" || f.name == "lk_env_mark_quot_clean4") rfl
  have hSub : List.Sublist ([lk_env_set_entry_clean] ++ [lk_env_mark_quot_clean4])
      lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) hSc (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_env_set_entry_clean])
    (f := lk_env_mark_quot_clean4) hSub (by t_kernel_rfl) lk_env_mark_quot_clean4_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h) ?_
  dsimp [lk_env_mark_quot_clean4]
  rintro ⟨pool, envRaw, nmQ, nmMk, nmL, nmI, ⟨⟩⟩ m Q
    ⟨rt, H, ext, R, envD, lkenv, nQ, nMk, nL, nI, F, hEnv, hMatch, hInv,
      hQ1, hMk1, hL1, hI1, hm, hK⟩
  unfold Func.wp lk_env_mark_quot_clean4_body
  have hSet := UnivArenaSnapWpClean.sfCanonΓL1_has_env_set_entry_clean_live ro hnd
  refine qi_set_clean_step hSet hEnv hMatch hInv hQ1 hm fun _ d1 m1 hb1 he1 hE1 hM1 hm1 =>
    qi_set_clean_step hSet hE1 hM1 (hb1 ▸ hInv) hMk1 hm1 fun _ d2 m2 hb2 he2 hE2 hM2 hm2 =>
    qi_set_clean_step hSet hE2 hM2 (hb2 ▸ hb1 ▸ hInv) hL1 hm2 fun _ d3 m3 hb3 he3 hE3 hM3 hm3 =>
    qi_set_clean_step hSet hE3 hM3 (hb3 ▸ hb2 ▸ hb1 ▸ hInv) hI1 hm3
      fun _ d4 m4 hb4 he4 hE4 hM4 hm4 => ?_
  c0_hsteps
  exact hK d4 m4 (hb4.trans (hb3.trans (hb2.trans hb1))) (he4.trans (he3.trans (he2.trans he1)))
    hE4 hM4 hm4


#assert_std3 qi_envMatches
#assert_std3 qi_envMatches_mono_on
#assert_std3 qi_envMatches_of_loopInv
#assert_std3 qi_to_liveEnvCore
#assert_std3 qi_twoZoneExt_to_scratchOwn
#assert_std3 qi_packed_eq
#assert_std3 qi_packed_quot
#assert_std3 qi_packed_quot_mk
#assert_std3 qi_packed_quot_lift
#assert_std3 qi_packed_quot_ind
#assert_std3 qi_packed_u
#assert_std3 qi_packed_v
#assert_std3 qi_quotMkNameExpSpec
#assert_std3 qi_quotMkCinfoExpSpec
#assert_std3 qi_quotCheckFreshSpec
#assert_std3 qi_checkEqTypeSpec
#assert_std3 qi_quotAddConstSpec
#assert_std3 qi_envEraseOptSpec
#assert_std3 qi_envMarkQuotClean4Spec
#assert_std3 qi_has_env_erase_opt
#assert_std3 qi_has_quot_mk_name_exp
#assert_std3 qi_has_quot_mk_cinfo_exp
#assert_std3 qi_has_quot_check_fresh
#assert_std3 qi_has_check_eq_type
#assert_std3 qi_has_quot_add_const
#assert_std3 qi_has_env_mark_quot_clean4

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatMvNonIndQuotCheck
