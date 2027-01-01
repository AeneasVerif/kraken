/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2MultiIndQuotDom
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2MultiIndQuotQuot
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverLoopStepBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesGuard
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeCbLifts
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndCloseStep
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatMvNonIndQuotInitCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndClosePack
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeStore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeHelpers
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseAddDeclBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundPlainAddDecl
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionStd3Gate
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverRoDisj
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverTopBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesNonInd
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeTcAdapters
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafePos
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsHeader
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpCleanCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndTotalSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Multi-Inductive + Accepted `Eq.{u}` & `.quotDecl` Zero-Hyp — Shard 4b:
  Phase-1 Non-Inductive `"Eq.refl"` Absence Observer (`SingleFile/UnivV2MultiIndQuotP1Refl`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `set_option framecalc.check true`, `XPost := False`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`v2Miq_checkDeclHooks_nonInd_noEqRefl`**: pure slot-level observer on compiled LIVE Kissat
   Mode-V `lk_sf_v2_check_decl_hooks` proving that across ANY non-inductive declaration `d`
   satisfying `v2MiqDeclDeclaresEqRefl d = false` when `lkenv.find? "Eq" = none ∧
   lkenv.quotInit = false` and `lkenv.find? "Eq.refl" = none`, if `rc = 0#32`, the resulting
   live environment still satisfies `lkenv'.find? "Eq.refl" = none` (ZERO TC soundness needed!).
2. **`v2Miq_liveCore_noEqRefl_transfer`**: transfers `lkenv_d.find? "Eq.refl" = none` across any
   two `SfEnvLiveCore` views of the same memory `m_j` (conjoined via `hDeclsConj` with
   `v2Part2_checkDeclHooks_bound8_fullCic_closed` in Phase 1!).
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
    throwError "SingleFile.UnivV2MultiIndQuotP1Refl leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2MultiIndQuotP1Refl

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.ProofsEnvMut Env.AddDecl Env.AddDeclProofs
  Env.AddDeclFullCert Env.InductiveCicBridge Env.DeclCicBridge
open Env.QuotProofs (SpecMono lkCps lkExpVoidCps lkExpValCps)
open TypeChecker.Spec
open Spec Spec.Model
open Kernel KernelV2 SimpleInductV2 Wp Wp2 KissatWitness
open NativeBinCb NativeBinMulti NativeBinWpCore NativeBinWp
open FullWpCanon FullWpBadHdr FullWpL1Check FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp UnivDecodeHelpersWp7
  UnivDecodeHelpersWp8
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaTotalSafetyWpBase
open UnivAddDeclOwned UnivAddDeclCoreWpBase UnivAddDeclCoreWpEnv
open UnivAddDeclIndWpBase (region_mem_iff SfScratchOwned)
open UnivAddIndTotalSafeBase (lkDecodeEnvData_preserve_on lkDecodeTcStateData_preserve_on)
open UnivDeclStepTotalSafeBase (sfSafeTcInv sfSafeTcInv_preserve lkDecodePreservesOn_of_heapLeOn)
open UnivDeclStepTotalSafeDec (heapReach_mono_roots)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_malloc_buf
  lkTwoZoneExt_free_buf)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivArenaSnapWpBase UnivArenaSnapWpExprBase UnivArenaSnapWpCleanCore UnivArenaSnapWpZone
  UnivArenaSnapWpZoneOps UnivArenaSnapWpZoneWalk
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivV2AccelTcPlugRo (LkMpzAllocClosedOn)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken)
open UnivV2SimpleIndSafeSpecs (v2TcCacheBufs v2ExtFramedSplit)
open UnivV2SimpleIndSafeTcAdapters (v2ExtFramed_of_split)
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv sfV2Std3GateEnv sfV2Std3GateFns)
open UnivV2DriverWpDeclStep (lkSfV2AdOpsRoMatch lkSfV2CheckDeclHooksSpec
  lk_sf_v2_check_decl_hooks_wp)
open UnivV2DriverWpTopBase (lkSfV2RoDisjSpec lkSfV2RoDisjSpec_mono)
open UnivV2DriverBodyCloseChain
open UnivV2IndObsBase (v2ObsEnvPostMono v2ObsEnvAll v2ObsEnvConj v2ObsCodeSpecMono
  v2ObsCodeSpecAll v2Obs_envXFree_to_xMono)
open UnivV2IndObsHeader (v2Obs_cell_eq_of_sep)
open UnivV2IndObsWireBase (v2ObsWire_liveHeapInv_name_det v2ObsWire_liveHeapInv_cinfo_det)
open UnivV2CapstoneSoundStepBase (lkSfV2AdPostPreDeclHooks sfV2CapstoneDeclOutSpec
  sfV2CapstoneDeclOutSpec_of_preDeclHooks v2PreDeclHooks_conj)
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignTcInv v2AlignEnvInv_mono)
open UnivV2LoopAlignPostLeavesGuard (v2DeclDepthNoMDataSpec v2DeclDepthNoMDataSpec_mono)
open UnivV2LoopAlignPostLeavesNonInd (v2AdAlignRunMem v2EnvAddDeclNonIndSpec)
open UnivV2LoopAlignDriverRoDisj (v2Drv_foldFnEnv_roDisj_lift v2Drv_has_roDisj_of_pres
  v2Drv_foldFnEnv_post_mono)
open UnivV2LoopAlignDriverTopBase (dt_func_wpRoInd_le_of_callsOk)
open UnivV2LoopAlignDriverLoopStepBase
open UnivV2GrandFusionStd3Gate (v2CheckStd3DeclSoundSpec v2CheckStd3DeclSoundSpec_mono
  sfV2Std3GateEnv_has_v2_check_std3_decl_sound)
open UnivV2SoundStepLeafCloseAddDeclBase (ad_checkName_to_local v2PreDeclHooks_has_addDecl_real)
open UnivV2QuotAndNonIndSoundPlainAddDecl (sfV2Plain_lkCheckNameSpec_of_align
  sfV2Plain_sfDecRealSpec_of_align sfV2Plain_sfExprCheckStructuralGenSpec_of_align)
open UnivV2NonIndTcBridgeHelpers (v2NonInd_liveCtor_objTag v2NonInd_liveCtor_fieldGet
  v2NonInd_liveCtor_ctorGet0 v2NonInd_liveCtor_scalarU8 v2NonInd_checkDupUnivParams_nodup
  v2NonInd_checkNoMf v2NonInd_checkNoLb_lc)
open UnivV2NonIndTcBridgeStore (v2NonInd_storeConst0_walk_wf)
open UnivV2GfNonIndClosePack (gfNi_mv_tc4_safe_pin)
open UnivV2GfNonIndCloseWalk
open UnivV2GfNonIndCloseStep (gfNi_twoZone_to_sfEnvLiveCore)
open UnivV2All5ZeroHypDom (v2All5ZeroHypNameEq)
open UnivV2MultiIndQuotDom
open UnivV2KissatMvNonIndQuotCheck (qi_envMatches qi_envMatches_mono_on)
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfL1WpEnv sfDecRealSpec
  sfV2AdTcEnv

/-! ## 1. Pure Helpers: LiveCore Sync, `addConst` Preservation, & Slot-Only Walkers -/

private theorem p1r_spec_to_lkCps {as bs : List Ty} {S : Spec as bs} {xs : Tup Val as}
    {m : Mem 64} {Q : Post bs} (h : S xs m Q (fun _ _ _ _ => False)) :
    lkCps S xs Q m := h

private theorem p1r_expVoid_enter {as : List Ty} {S : Spec as [.bool, i32]} {xs : Tup Val as}
    {onErr : BitVec 32 → Mem 64 → Prop} {k : Mem 64 → Prop} {m : Mem 64}
    (h : S xs m (fun (ok, err, ()) m' => if ok = false then onErr err m' else k m')
      (fun _ _ _ _ => False)) : lkExpVoidCps S xs onErr k m := h

private theorem p1r_expVal_enter {as : List Ty} {S : Spec as [.bool, i64, i32]} {xs : Tup Val as}
    {onErr : BitVec 32 → Mem 64 → Prop} {k : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (h : S xs m (fun (ok, v, err, ()) m' => if ok = false then onErr err m' else k v m')
      (fun _ _ _ _ => False)) : lkExpValCps S xs onErr k m := h

private theorem p1r_expBool_enter {as : List Ty} {S : Spec as [.bool, .bool, i32]}
    {xs : Tup Val as} {onErr : BitVec 32 → Mem 64 → Prop} {k : Bool → Mem 64 → Prop}
    {m : Mem 64}
    (h : S xs m (fun (ok, b, err, ()) m' => if ok = false then onErr err m' else k b m')
      (fun _ _ _ _ => False)) : lkExpBoolCps S xs onErr k m := h

private theorem p1r_expectOk_enter {rt : BitVec 64} {rc : BitVec 32}
    {onErr : BitVec 32 → Mem 64 → Prop} {k : Mem 64 → Prop} {m : Mem 64}
    (hErr : rc ≠ 0#32 → onErr rc m) (hOk : rc = 0#32 → k m) :
    lkExpVoidCps lkExpectOkRcSpec (rt, rc, ()) onErr k m := by
  refine p1r_expVoid_enter ?_; dsimp only [lkExpectOkRcSpec]
  by_cases h : rc ≠ 0#32
  · rw [ite_eq_left h]; simp only [↓reduceIte]; exact hErr h
  · rw [ite_eq_right h]; simp only [Bool.true_eq_false, ↓reduceIte]
    exact hOk (Classical.not_not.mp h)

private theorem p1r_persistEmp : LkPersistMem LkPersistMap.empty = emp := by
  funext mx; apply propext
  exact ⟨fun ⟨a, _, hdA, hE⟩ => by
      have ha : a = [] := by
        cases a with
        | nil => rfl
        | cons p _ => obtain ⟨_, h⟩ := (hdA p).mpr List.mem_cons_self; cases h
      subst ha; exact hE.2,
    fun h => ⟨[], List.nodup_nil, fun _ => ⟨(fun ⟨_, h⟩ => nomatch h), (fun h => nomatch h)⟩,
      ⟨(fun _ _ h => nomatch h), h⟩⟩⟩

private theorem p1r_wf_km_map {rt opsPtr envPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame K1 K2 : Mem 64 → Prop}
    {pinOn : Bool} {m : Mem 64} {lkenv : LkEnv}
    (hImp : ∀ mx, K1 mx → K2 mx)
    (h : sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame K1 pinOn m envPtr lkenv) :
    sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame K2 pinOn m envPtr lkenv := by
  rcases h with ⟨H, e, p, F, es, cap, len, tm, ver, ug, qi, tl, sl, hle, hK, hm, hp⟩
  exact ⟨H, e, p, F, es, cap, len, tm, ver, ug, qi, tl, sl, hle, hImp m hK, hm, hp⟩

private theorem p1r_kmf_nil (rt : BitVec 64) :
    KeepMetaOnFrame rt emp (SfScratchOwned (sfScratchOwn rt) []) :=
  fun _ _ _ _ _ _ h => nomatch h

private theorem p1r_den_to_sfEnvLiveCore {rt envPtr opsRaw : BitVec 64} {addrs : LkTcCallbackAddrs}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {lkenv' : LkEnv} {m4 : Mem 64}
    (hDen' : sfOpsDenEnvFramedWf rt addrs opsRaw H0 Roots ExtFrame
      (SfScratchOwned (sfScratchOwn rt) kept) false m4 envPtr lkenv') :
    ∃ H4 F4, (SfEnvLiveCore rt H4 envPtr lkenv' ⋆ F4) m4 := by
  rcases hDen' with ⟨H4, _, _, F4, es4, cap4, len4, tomb4, ver4, up4, qi4, tl4, sl4, _, _, hC4, _⟩
  exact ⟨H4, _, sep_mono (P := SfEnvLiveCoreAt rt H4 envPtr lkenv' es4 cap4 len4 tomb4 ver4 up4
    qi4 tl4 sl4) (fun _ hx => ⟨es4, cap4, len4, tomb4, ver4, up4, qi4, tl4, sl4, hx⟩)
    (by fperm hC4)⟩

private theorem p1r_addConst_pres_noEqRefl {lkenv lkenv' : LkEnv} {ci : LkConstInfo}
    (hAdd : lkenv.addConst ci = some lkenv') (hne : ci.name ≠ lkStrName2 "Eq" "refl")
    (hNoRf : lkenv.find? (lkStrName2 "Eq" "refl") = none) :
    lkenv'.find? (lkStrName2 "Eq" "refl") = none := by
  unfold LkEnv.addConst at hAdd
  by_cases hc : lkenv.contains ci.name
  · rw [ite_eq_left hc] at hAdd; cases hAdd
  rw [ite_eq_right hc] at hAdd; injection hAdd with hEq; subst hEq
  dsimp only [LkEnv.find?]; rw [List.find?_cons, beq_eq_false_iff_ne.mpr hne]; exact hNoRf

private theorem p1r_slots_of_liveCore {rt envRaw : BitVec 64} {lkenv : LkEnv}
    {H H_s : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData}
    {R F_s : Mem 64 → Prop} {m : Mem 64}
    (hEnv : v2AlignEnvInv (H, ext) envRaw ed) (hInv : LkLiveHeapInv rt H m)
    (hmEd : (ed.mem (H, ext) envRaw ⋆ R) m)
    (hCore : (SfEnvLiveCore rt H_s envRaw lkenv ⋆ F_s) m) :
    qi_envMatches H ed lkenv ∧ LkEnvDataReflectsLkEnv H ed lkenv := by
  obtain ⟨F_wf, hWf⟩ := UnivAddDeclOwned.sfEnvLiveCore_to_liveHeap_envWf hCore
  have hLhS : LkLiveHeapInv rt H_s m := ⟨_, by fperm hWf⟩
  obtain ⟨mEL, mREL, huEL, hdEL, hEL, _⟩ := sep_iff.mp (by fperm hWf :
    (UnivAddDeclOwned.lkEnvLiveMemWf H_s envRaw lkenv ⋆ (LkLiveHeapInvCore rt H_s ⋆ F_wf)) m)
  rcases hEL with ⟨_, es', cap', len', tm', ver', ug', qi', tl', slots',
    hqi', htl', hsl', _, _, _, _, hSnd', hCmp', _, hmEL0⟩
  have hmEL : (lkEnvFullMem envRaw es' cap' len' tm' qi' tl' ver' 0#64 ug' ⋆
      (if cap' = 0#64 then emp
       else lkEnvSlots es' slots' ⋆
            region (es' + BitVec.ofNat 64 (cap'.toNat * 32))
              (allocCap (cap'.toNat * 32) - cap'.toNat * 32)) ⋆ Eq mREL) m := by
    have t := sep_iff.mpr ⟨mEL, mREL, huEL, hdEL, hmEL0, rfl⟩; fperm t
  have hFullD : ∃ RF, (lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64
      ed.upGen ⋆ (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆ RF) m := by
    obtain ⟨mED, mRD, huD, hdD, hED, hRD⟩ := sep_iff.mp hmEd
    unfold LkDecodeEnvData.mem at hED; by_cases hes : ed.es = 0#64
    · rw [ite_eq_left hes] at hED; have hcap0 := (hEnv.1.2.1 hes).1
      rw [hcap0] at hED; rw [hcap0, ite_eq_left rfl, sep_emp, hes]
      exact ⟨R, sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, hRD⟩⟩
    · rw [ite_eq_right hes] at hED; cases htk : ed.tokEs with
      | none => rw [htk] at hED; exact False.elim hED
      | some _ =>
        rw [htk] at hED
        have hcne : ed.cap ≠ 0#64 := fun hc0 => by
          have := (hEnv.1.2.2 hes).1; rw [hc0] at this; simp at this
        rw [ite_eq_right hcne]
        exact ⟨_, by have t := sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, hRD⟩; fperm t⟩
  obtain ⟨RF, hRF⟩ := hFullD
  have eq64 : ∀ {a v1 v2} {P1 P2 : Mem 64 → Prop},
      (cell64 a v1 ⋆ P1) m → (cell64 a v2 ⋆ P2) m → v1 = v2 := fun ha hb =>
    Option.some.inj ((loadVal_cell64 ha).symm.trans (loadVal_cell64 hb))
  have eq32 : ∀ {a v1 v2} {P1 P2 : Mem 64 → Prop},
      (cell (t := i32) a v1 ⋆ P1) m → (cell (t := i32) a v2 ⋆ P2) m → v1 = v2 :=
    fun h1 h2 => v2Obs_cell_eq_of_sep (t := i32) h1 h2 (by decide) fun x y hxy => by
      have h := congrArg (scalarFromBytes i32) hxy
      rwa [scalarFromBytes_toBytes i32 rfl, scalarFromBytes_toBytes i32 rfl] at h
  unfold lkEnvFullMem lkEnvStructMem at hRF hmEL
  have hEs : ed.es = es' := eq64 (by fperm hRF) (by fperm hmEL)
  have hCap : ed.cap = cap' := eq64 (by fperm hRF) (by fperm hmEL)
  have hQi : ed.qi = qi' := eq32 (by fperm hRF) (by fperm hmEL)
  have hTl : ed.tl = tl' := eq32 (by fperm hRF) (by fperm hmEL)
  have hSlLen : ed.slots.length = ed.cap.toNat := by
    by_cases hes : ed.es = 0#64
    · rw [(hEnv.1.2.1 hes).1, (hEnv.1.2.1 hes).2.2.2.1]; rfl
    · exact (hEnv.1.2.2 hes).2.2.2.2.2.2.1
  have hSlEq : ed.slots = slots' := by
    by_cases hc0 : ed.cap = 0#64
    · exact (List.eq_nil_of_length_eq_zero (by rw [hSlLen, hc0]; rfl)).trans
        (List.eq_nil_of_length_eq_zero (by rw [hsl', ← hCap, hc0]; rfl)).symm
    · have hc0' : cap' ≠ 0#64 := hCap ▸ hc0
      simp only [hc0, ↓reduceIte] at hRF; simp only [hc0', ↓reduceIte] at hmEL
      rw [← hEs] at hmEL
      have hDetS : ∀ {base : BitVec 64} {s1 s2 : List LkEnvSlot} {R1 R2 : Mem 64 → Prop},
          s1.length = s2.length → (lkEnvSlots base s1 ⋆ R1) m → (lkEnvSlots base s2 ⋆ R2) m →
          s1 = s2 := by
        intro base s1; induction s1 generalizing base with
        | nil => intro s2 _ _ hl _ _; cases s2 <;> simp at hl ⊢
        | cons a as ih =>
          intro s2 R1 R2 hl h1 h2; cases s2 with
          | nil => simp at hl
          | cons b bs =>
            simp only [lkEnvSlots] at h1 h2
            rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
            unfold LkEnvSlot.atPtr at h1 h2; dsimp only at h1 h2
            have e0 := eq64 (a := base) (by fperm h1) (by fperm h2)
            have e1 := eq64 (a := base + 8#64) (by fperm h1) (by fperm h2)
            have e2 := eq64 (a := base + 16#64) (by fperm h1) (by fperm h2)
            have e3 := eq64 (a := base + 24#64) (by fperm h1) (by fperm h2)
            subst e0 e1 e2 e3
            exact congrArg (List.cons _) (ih (Nat.succ.inj hl) (by fperm h1) (by fperm h2))
      exact hDetS (by rw [hSlLen, hCap, hsl']) (by fperm hRF) (by fperm hmEL)
  have hSndH : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ nm ci, LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci := by
    intro ent hent hu
    obtain ⟨nmS, ciS, hNmS, hHashS, hCiS, hCnS, hFindS⟩ := hSnd' ent (hSlEq ▸ hent) hu
    have hes : ed.es ≠ 0#64 := fun h0 => by rw [(hEnv.1.2.1 h0).2.2.2.1] at hent; cases hent
    obtain ⟨nmH, ciH, hNmH, _, hCiH, _⟩ := (hEnv.1.2.2 hes).2.2.2.2.2.2.2.2.2.2.1 ent hent hu
    have hEqN := v2ObsWire_liveHeapInv_name_det hLhS hInv hNmS hNmH
    have hEqC := v2ObsWire_liveHeapInv_cinfo_det hLhS hInv hCiS hCiH
    subst hEqN; subst hEqC
    exact ⟨nmS, ciS, hNmH, hHashS, hCiH, hCnS, hFindS⟩
  have hCmpH : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci := by
    intro nm ci hfd
    obtain ⟨ent, hent, hu, hNmS, hHashS, hCiS⟩ := hCmp' nm ci hfd
    have hentD : ent ∈ ed.slots := hSlEq.symm ▸ hent
    have hes : ed.es ≠ 0#64 := fun h0 => by rw [(hEnv.1.2.1 h0).2.2.2.1] at hentD; cases hentD
    obtain ⟨nmH, ciH, hNmH, _, hCiH, _⟩ := (hEnv.1.2.2 hes).2.2.2.2.2.2.2.2.2.2.1 ent hentD hu
    have hEqN := v2ObsWire_liveHeapInv_name_det hLhS hInv hNmS hNmH
    have hEqC := v2ObsWire_liveHeapInv_cinfo_det hLhS hInv hCiS hCiH
    subst hEqN; subst hEqC
    exact ⟨ent, hentD, hu, hNmH, hHashS, hCiH⟩
  refine ⟨⟨hQi ▸ hqi', hTl ▸ htl', hSndH, hCmpH⟩, fun nm ci ⟨s, hs, hu, hnm, hci, _⟩ => ?_⟩
  obtain ⟨nmS, ciS, hNmS, _, hCiS, _, hFindS⟩ := hSnd' s (hSlEq ▸ hs) hu
  have hEqN := v2ObsWire_liveHeapInv_name_det hLhS hInv hNmS hnm
  have hEqC := v2ObsWire_liveHeapInv_cinfo_det hLhS hInv hCiS hci
  subst hEqN; subst hEqC; exact hFindS

private theorem p1r_reflects_mono {H1 H2 : LkHeapMap} {ed : LkDecodeEnvData} {lkenv : LkEnv}
    (hwf2 : LkHeapWf H2)
    (hle : LkHeapLeOn (HeapReach H1 (rcSupp ed.bag)) H1 H2)
    (hSnd : ∀ s ∈ ed.slots, (s.state &&& 3#64) = 1#64 →
      ∃ nm ci, LiveNameIn H1 s.name nm ∧ LiveCInfoIn H1 s.cinfo ci ∧ ci.name = nm)
    (hRef : LkEnvDataReflectsLkEnv H1 ed lkenv) : LkEnvDataReflectsLkEnv H2 ed lkenv := by
  intro nm ci ⟨s, hs, hu, hnm1, hci1, _⟩
  obtain ⟨nm0, ci0, hnm0, hci0, hcn0⟩ := hSnd s hs hu
  have hpos : 0 < ed.bag s.name ∧ 0 < ed.bag s.cinfo := by
    have go : ∀ (xs : List LkEnvSlot), s ∈ xs →
        0 < bagOfEnvSlots xs s.name ∧ 0 < bagOfEnvSlots xs s.cinfo := by
      intro xs; induction xs with
      | nil => intro h; cases h
      | cons x xs ih =>
        intro h; rcases List.mem_cons.mp h with rfl | htl
        · unfold bagOfEnvSlots; rw [ite_eq_left hu]
          dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega
        · obtain ⟨a, b⟩ := ih htl; unfold bagOfEnvSlots
          by_cases hx : (x.state &&& 3#64) = 1#64
          · rw [ite_eq_left hx]; dsimp only [bagAdd]; omega
          · rw [ite_eq_right hx]; exact ⟨a, b⟩
    exact go ed.slots hs
  have hnm0' := liveNameIn_mono_on hle (heapClosed_reach H1 _) (TwoZoneReach.root hpos.1) hnm0
  have hci0' := liveCInfoIn_mono_on hle (heapClosed_reach H1 _) (TwoZoneReach.root hpos.2) hci0
  rw [← liveNameIn_func hwf2 hnm0' hnm1, ← liveCInfoIn_func hwf2 hci0' hci1]
  exact hRef nm0 ci0 ⟨s, hs, hu, hnm0, hci0, hcn0⟩

private theorem p1r_le_trans_add1 {H0 H1 H2 : LkHeapMap} {ed : LkDecodeEnvData} {rest : Bag}
    {r : BitVec 64}
    (h1 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag rest))) H0 H1)
    (h2 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed.bag (bagAdd (bagSingle r) rest)))) H1 H2) :
    LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag rest))) H0 H2 :=
  gfNi_le_trans h1 (h2.anti fun _ => heapReach_mono_roots fun q hq => by
    dsimp only [rcSupp, bagAdd] at hq ⊢; omega)

private theorem p1r_run_checkStruct
    {rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI e : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {rest : Bag} {F_out : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {eV : LkExpr} {m : Mem 64} {Q : Post [i32]}
    (he : LiveExprIn H e eV)
    (hRun : v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest
      F_out H ext ex hBag ed td le errSlot m)
    (hQ : ∀ (rc : BitVec 32) (m1 : Mem 64),
      v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest
        F_out H ext ex hBag ed td le errSlot m1 → Q (rc, ()) m1) :
    sfExprCheckStructuralGenSpec (rt, e, ()) m Q (fun _ _ _ _ => False) := by
  rcases hRun with ⟨h1, h2, h3, h4, hE, hT, hI, mH, hHk, hSp, hm⟩
  exact sfV2Plain_sfExprCheckStructuralGenSpec_of_align h1 hI.1.2.2.2.2.2.1 he (by fperm hm)
    fun rc m1 hm1 => hQ rc m1 ⟨h1, h2, h3, h4, hE, hT, hI, mH, hHk, hSp, by fperm hm1⟩

private theorem p1r_run_extFramed
    {rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {F_out : Mem 64 → Prop} {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {mH : Mem 64}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hSp : ∀ q c, ext q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
      v2TcCacheBufs td q = some c ∨ q ∈ mH ∨ q = ctxRaw ∨ q = opsRaw ∨
      (∀ mF, F_out mF → q ∈ mF)) :
    LkExtFramed ext (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ ed.mem (H, ext) envRaw ⋆ Eq mH ⋆
      lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out) := by
  intro q c hq mx hmx
  rcases hSp q c hq with rfl | rfl | ⟨hne, rfl⟩ | hT | hH | rfl | rfl | hOut
  · exact sep_mem_of_left (by fperm hmx : (td.mem (H, ext) q rt 0#64 envRaw ⋆ _) mx)
      fun _ h => dl_tc_mem_base h
  · exact sep_mem_of_left (by fperm hmx : (ed.mem (H, ext) q ⋆ _) mx) fun _ h => dl_env_mem_base h
  · exact sep_mem_of_left (by fperm hmx : (ed.mem (H, ext) envRaw ⋆ _) mx) fun _ h =>
      UnivV2GrandFusionAlignBase.gfa_env_es_mem hne h
  · exact sep_mem_of_left (by fperm hmx : (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ _) mx)
      fun _ h => dl_tc_cacheBufs_mem hTc hT h
  · exact sep_mem_of_left (by fperm hmx : (Eq mH ⋆ _) mx) fun _ he => he ▸ hH
  · exact sep_mem_of_left (by unfold lkSfCtxMem at hmx; fperm hmx : (cell64 q stRaw ⋆ _) mx)
      fun _ hc => dl_cell64_base hc
  · exact sep_mem_of_left (by unfold lkAddDeclTcOpsMem at hmx; fperm hmx : (cell64 q pChk ⋆ _) mx)
      fun _ hc => dl_cell64_base hc
  · exact sep_mem_of_left (by fperm hmx : (F_out ⋆ _) mx) hOut

private theorem p1r_run_dec_step (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI r : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {rest : Bag} {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    {Q : Post [i32]}
    (hHkM : ∀ {HA HB extA hB mH},
      LkHeapLeOn (HeapReach HA (rcSupp hB)) HA HB →
      HookInv (HA, extA) hB mH → HookInv (HB, extA) hB mH)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv (bagAdd (bagSingle r) rest) F_out H ext ex hBag ed td le errSlot m)
    (hQ : ∀ (rc : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H' ext ex hBag ed td le errSlot m' → Q (rc, ()) m') :
    lkCps sfDecRealSpec (rt, r, ()) Q m := by
  rcases hRun with ⟨hrtNe, hctxNe, hopsNe, hops48, hEnv, hTc, hInv, mH, hHk, hSp, hm⟩
  let R_bag := bagAdd ex (bagAdd ed.bag (bagAdd td.bag (bagAdd hBag rest)))
  have hInv1 : v2HeapInv H (rcAdd1 R_bag r) :=
    v2HeapInv_weaken (fun q => by
      dsimp only [rcAdd1, R_bag, bagAdd, bagSingle]
      by_cases h : q = r <;> simp [h] <;> omega) hInv
  have hFr := p1r_run_extFramed (rt := rt) (hooks := blk + 400#64) (pChk := pChk) (pES := pES)
    (pIP := pIP) (pDE := pDE) (pAI := pAI) (le := le) (errSlot := errSlot) hTc.1 hSp
  let Frest := Eq mH ⋆ lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
    lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out
  refine p1r_spec_to_lkCps (S := sfDecRealSpec) (sfV2Plain_sfDecRealSpec_of_align (Q := Q)
    (F := td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ ed.mem (H, ext) envRaw ⋆ Frest)
    hnd hInv1 (fun q c hqc mx hmx => hFr q c hqc mx (by dsimp only [Frest] at hmx; fperm hmx))
    (by dsimp only [Frest]; fperm hm) fun rc H' m' hle hI' hm' => ?_)
  have hleE : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' :=
    hle.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, R_bag, bagAdd] at *; omega
  have hleH : LkHeapLeOn (HeapReach H (rcSupp hBag)) H H' :=
    hle.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, R_bag, bagAdd] at *; omega
  have hEnv' : v2AlignEnvInv (H', ext) envRaw ed :=
    v2AlignEnvInv_mono hEnv hI'.1.1 (hleE.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
  have hTc' : v2AlignTcInv (H', ext) stRaw envRaw td :=
    ⟨sfSafeTcInv_preserve hTc.1
       (lkDecodePreservesOn_of_heapLeOn
         (hle.anti fun _ => heapReach_mono_roots fun q hq => by
           dsimp only [rcSupp, R_bag, bagAdd] at *; omega)
         (fun _ _ h _ => False.elim h)), hTc.2⟩
  have hm'1 := sep_mono (P := td.mem (H, ext) stRaw rt 0#64 envRaw)
    (P' := td.mem (H', ext) stRaw rt 0#64 envRaw)
    (Q := LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ ed.mem (H, ext) envRaw ⋆ Frest)
    (fun _ => UnivV2SimpleIndSafePos.v2_pos_tc_mem_mono) (by fperm hm')
  have hm'2 := sep_mono (P := ed.mem (H, ext) envRaw) (P' := ed.mem (H', ext) envRaw)
    (Q := LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ td.mem (H', ext) stRaw rt 0#64 envRaw ⋆
      Frest)
    (fun _ => UnivV2SimpleIndSafePos.v2_pos_env_mem_mono) (by fperm hm'1)
  exact hQ rc H' m' hleE ⟨hrtNe, hctxNe, hopsNe, hops48, hEnv', hTc', hI', mH,
    hHkM hleH hHk, hSp, by dsimp only [Frest] at hm'2; fperm hm'2⟩

private theorem p1r_checkName_local_sound
    {rt hooks envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI cvalPtr nmPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {addrs : LkTcCallbackAddrs} {lkenv : LkEnv} {cv : LkConstantVal}
    {H2 : LkHeapMap} {ext : AllocMap} {ex hBag rest : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {Roots : BitVec 64 → Prop} {m : Mem 64} {Q : Post [i32]}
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
    (hcv : cv.Realizes H2 LkPersistMap.empty cvalPtr) (hRcv : HeapReach H2 Roots cvalPtr)
    (hnm : LiveNameIn H2 nmPtr cv.name) (hRnm : HeapReach H2 (fun q => 0 < rest q) nmPtr)
    (hRun : v2AdAlignRunMem rt hooks envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest
      F_out H2 ext ex hBag ed td 0#32 0#32 m)
    (hQ : ∀ rc : BitVec 32, (rc = 0#32 → lkenv.find? cv.name = none) → Q (rc, ()) m) :
    sfCheckNameLocalSpec (0#64, envPtr, nmPtr, ()) m Q (fun _ _ _ _ => False) := by
  have hKmF : KeepMetaOnFrame rt emp (fun _ => True) := keepMetaOnFrame_true rt emp
  have hWf := gfNi_run_to_wf (Roots := Roots) hAddrs hRootsSub (LkHeapLeOn.refl _ H2) rfl
    hQi hTl hSnd0 hCmp0 hRun
  have hfh := sfOpsDen_cvalHeapFaithful (Γext := sfRealC0AddDeclCoreExtEnvGen)
    (Ψ := fun _ => fun _ _ _ _ _ _ _ => False) (ro := RoState.empty) (pool := 0#64)
    (envPtr := envPtr) (addrs := addrs) (env := Spec.VEnv.empty) (lkenv := lkenv)
    sfRealC0AddDeclCoreExtEnvGen_compat hKmF hOpsAl hcv hRcv
  rcases hRun with ⟨_, _, _, _, hEnv, _, hV2, mH, _, _, hm⟩
  have hDenNm : (sfOpsLkHeapDenFramedWf rt addrs opsRaw H2 Roots emp (fun _ => True)
      Spec.VEnv.empty lkenv cv.levelParams false).denName m nmPtr cv.name := by
    refine ⟨H2, ?_, hnm⟩
    obtain ⟨mZ, mRest, huZ, hdZ, ⟨_, hZ0⟩, hRest⟩ := sep_iff.mp
      (by fperm hm : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ _) m)
    rw [p1r_persistEmp, sep_emp] at hZ0
    rcases hZ0 with ⟨regs, live, rm, addrsH, dsRest, dsCapBytes, hndH, _, _, hdomH, _, _, _, _, _,
      _, _, _, hobjWf, _, hmZ⟩
    have hCore : (LkLiveHeapInvCore rt H2 ⋆ (cell (t := i32) (opsRaw + 48#64) 0#32 ⋆
        (lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
         td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆ ed.mem (H2, ext) envPtr ⋆ Eq mH ⋆
         lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 0#32 0#32 ⋆
         cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
         cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
         cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out))) m := by
      have t := sep_iff.mpr ⟨mZ, mRest, huZ, hdZ, hmZ, hRest⟩
      unfold lkAddDeclTcOpsMem at t
      refine sep_mono (P := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H2 addrsH)
        (P' := LkLiveHeapInvCore rt H2)
        (fun _ hx => ⟨regs, live, rm, addrsH, hndH, hdomH, fun p o hp => by
          have hw := hobjWf p o (Or.inl hp)
          exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
            hV2.1.2.2.2.2.2.1 p o hp, hw.2.2.2.2.2.2⟩, hx⟩) (by fperm t)
    dsimp only [lkConcreteHeapDen]
    exact ⟨0#32, _, by fperm hCore⟩
  have hRaw : lkCheckNameSpec (0#64, envPtr, nmPtr, ()) m (fun _ m' => m' = m)
      (fun _ _ _ _ => False) :=
    sfV2Plain_lkCheckNameSpec_of_align hEnv.1 hnm
      (heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, bagAdd]; omega) hRnm)
      (v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hV2)
      (by fperm hm) fun _ => rfl
  have hUp0 : envPtr ≠ 0#64 → ∃ R0, (cell64 (envPtr + 48#64) 0#64 ⋆ R0) m := fun _ =>
    ed.upEnv_zero (st := (H2, ext))
      (R := LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
        td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆ Eq mH ⋆
        lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 0#32 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_out)
      (by fperm hm)
  have hFaith := hfh.check_name_faithful hWf hDenNm hRaw
  refine ad_checkName_to_local hUp0
    (lkCheckNameSpec_mono_cic _ _ _ _ _ _ hFaith fun ⟨rc, ⟨⟩⟩ m' ⟨hmEq, hOk⟩ => ?_)
  subst hmEq; exact hQ rc fun h0 => (hOk h0).1

private theorem p1r_checkConstantVal_slots
    (ro : RoState) (Ψ_ad : CodeSpecEnv)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI cvalPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {addrs : LkTcCallbackAddrs} {lkenv : LkEnv} {cv : LkConstantVal}
    {H2 : LkHeapMap} {ext : AllocMap} {ex hBag rest : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {Roots : BitVec 64 → Prop}
    {m : Mem 64} {Q : Post [.bool, i32]}
    (hHkM : ∀ {HA HB extA hB mH},
      LkHeapLeOn (HeapReach HA (rcSupp hB)) HA HB →
      HookInv (HA, extA) hB mH → HookInv (HB, extA) hB mH)
    (hSafeChk : ∀ {restA : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA e eV → HeapReach HA (fun q => 0 < restA q) e →
      LiveLpsIn HA lp lpsV → HeapReach HA (fun q => 0 < restA q) lp →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' →
        QA (r, ()) m') →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hSafeES : ∀ {restA : Bag} {se oe : BitVec 64} {seV : LkExpr}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA se seV → HeapReach HA (fun q => 0 < restA q) se →
      (oe = 0#64 ∨ (∃ oeV, LiveExprIn HA oe oeV) ∧ HeapReach HA (fun q => 0 < restA q) oe) →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' →
        QA (r, ()) m') →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, se, oe, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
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
    (hcv : cv.Realizes H2 LkPersistMap.empty cvalPtr)
    (hRcvR : HeapReach H2 Roots cvalPtr) (hRcv : HeapReach H2 (fun q => 0 < rest q) cvalPtr)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H2 ext ex hBag ed td 0#32 0#32 m)
    (hErr : ∀ e m', e ≠ 0#32 → Q (false, e, ()) m')
    (hOk : ∀ (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag) (ed' : LkDecodeEnvData)
        (td' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
      (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
       ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) →
      LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed.bag rest))) H2 H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H' ext' ex' hBag' ed' td' 0#32 errOut m' →
      lkenv.find? cv.name = none → Q (true, 0#32, ()) m') :
    sfLeanCheckConstantValRealSpec
      (fun p a b xs mx Qx Xx => mx.inter ro.mem = ∅ → Ψ_ad p a b xs mx Qx Xx)
      sfCheckNameLocalSpec (rt, 0#64, envRaw, cvalPtr, 1#32, opsRaw, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases cv with ⟨nm, lps, ty⟩
  rcases hcv with ⟨np0, lp, tp, hcvC, hnm, hlps, hty⟩
  have hRnp : HeapReach H2 (fun q => 0 < rest q) np0 :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp, tp], [], hcvC, List.mem_cons_self⟩)
  have hRlp : HeapReach H2 (fun q => 0 < rest q) lp :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp, tp], [], hcvC,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have hRtp : HeapReach H2 (fun q => 0 < rest q) tp :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp, tp], [], hcvC,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
  have hinv0 := gfNi_run_liveHeapInv hRun
  dsimp only [sfLeanCheckConstantValRealSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.2.1.1.1,
    not_or.mpr ⟨hcvC.1, by rw [hcvC.2.1]; decide⟩⟩⟩), ite_eq_right hopsNe]
  obtain ⟨Rops0, hmOps0, _⟩ := gfNi_run_ops_cells hRun
  refine ⟨pChk, pES, _, by unfold lkAddDeclTcOpsMem at hmOps0; fperm hmOps0, ?_⟩
  by_cases hfn0 : pChk = 0#64 ∨ pES = 0#64
  · rw [ite_eq_left hfn0]; exact hErr 13#32 m (by decide)
  rw [ite_eq_right hfn0]
  refine p1r_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hcvC 0 (by simp) ?_)
  refine p1r_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hcvC 1 (by simp) ?_)
  refine p1r_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hcvC 2 (by simp) ?_)
  refine p1r_spec_to_lkCps (p1r_checkName_local_sound (cv := ⟨nm, lps, ty⟩) hOpsAl hAddrs hRootsSub
    hQi hTl hSnd0 hCmp0 ⟨np0, lp, tp, hcvC, hnm, hlps, hty⟩ hRcvR hnm hRnp hRun
    fun e1 hFreshFn => ?_)
  refine p1r_expectOk_enter (fun he1 => hErr e1 m he1) fun h10 => ?_
  have hFresh := hFreshFn h10
  refine p1r_spec_to_lkCps (v2NonInd_checkDupUnivParams_nodup hRun.2.2.2.2.2.2.1 hinv0
    (heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, bagAdd]; omega) hRlp) hlps
    fun e2 _ => ?_)
  refine p1r_expectOk_enter (fun he2 => hErr e2 m he2) fun _ => ?_
  refine p1r_spec_to_lkCps (p1r_run_checkStruct hty hRun fun e0s m1 hRun1 => ?_)
  have hinv1 := gfNi_run_liveHeapInv hRun1
  refine p1r_expectOk_enter (fun he0s => hErr e0s m1 he0s) fun _ => ?_
  refine p1r_spec_to_lkCps (v2NonInd_checkNoMf hinv1 hty fun e0 => ?_)
  refine p1r_expectOk_enter (fun he0 => hErr e0 m1 he0) fun _ => ?_
  refine p1r_spec_to_lkCps (v2NonInd_checkNoLb_lc hinv1 hty fun e1b _ => ?_)
  refine p1r_expectOk_enter (fun he1b => hErr e1b m1 he1b) fun _ => ?_
  obtain ⟨Rops1, hmOps1, hSet1⟩ := gfNi_run_ops_cells hRun1
  refine p1r_expVal_enter ?_
  refine ⟨pChk, ctxRaw, 0#32, _,
    by unfold lkAddDeclTcOpsMem at hmOps1; rw [BitVec.add_zero]; fperm hmOps1, fun mw1 hmw1 => ?_⟩
  have hRun1w := hSet1 mw1 0#32
    (by unfold lkAddDeclTcOpsMem; rw [BitVec.add_zero] at hmw1; fperm hmw1)
  intro _
  refine hSafeChk hty hRtp hlps hRlp hRun1w
    fun tyOfTy H1 ext1 ex1 hBag1 ed1 td1 err1 m2 hEd1 hle1 hRes1 hRun2 => ?_
  obtain ⟨Rops2, hmOps2, _⟩ := gfNi_run_ops_cells hRun2
  refine ⟨err1, _, by unfold lkAddDeclTcOpsMem at hmOps2; fperm hmOps2, ?_⟩
  by_cases hb1 : err1 ≠ 0#32 ∨ tyOfTy = 0#64
  · rw [ite_eq_left hb1]
    have hecNe : (if err1 ≠ 0#32 then err1 else 13#32) ≠ 0#32 := by
      by_cases he : err1 ≠ 0#32
      · rwa [ite_eq_left he]
      · rw [ite_eq_right he]; decide
    by_cases ht1 : tyOfTy ≠ 0#64
    · rw [ite_eq_left ht1]; rw [ite_eq_right ht1] at hRun2
      exact p1r_run_dec_step hnd hHkM hRun2 fun _ _ m3 _ _ => by
        simp only [↓reduceIte]; exact hErr _ m3 hecNe
    · rw [ite_eq_right ht1]; simp only [↓reduceIte]; exact hErr _ m2 hecNe
  rw [ite_eq_right hb1]; simp only [Bool.true_eq_false, ↓reduceIte]
  have htNe : tyOfTy ≠ 0#64 := fun h => hb1 (Or.inr h)
  rw [ite_eq_right htNe] at hRun2
  obtain ⟨rE, hrE⟩ := hRes1 htNe
  have hRtyOf : HeapReach H1 (fun q => 0 < bagAdd (bagSingle tyOfTy) rest q) tyOfTy :=
    TwoZoneReach.root (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega)
  have hle1R : LkHeapLeOn (HeapReach H2 (fun q => 0 < rest q)) H2 H1 :=
    hle1.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
  have hty1 : LiveExprIn H1 tp ty := liveExprIn_mono_on hle1R (heapClosed_reach _ _) hRtp hty
  have hRtp1 : HeapReach H1 (fun q => 0 < bagAdd (bagSingle tyOfTy) rest q) tp :=
    heapReach_mono_roots (fun q hq => by dsimp only [bagAdd]; omega)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle1R
        (fun _ hq => TwoZoneReach.root hq) tp hRtp)
  obtain ⟨Rops2b, hmOps2b, hSet2b⟩ := gfNi_run_ops_cells hRun2
  refine p1r_expVal_enter ?_
  refine ⟨pES, ctxRaw, err1, _, by unfold lkAddDeclTcOpsMem at hmOps2b; fperm hmOps2b,
    fun mw2 hmw2 => ?_⟩
  have hRun2w := hSet2b mw2 0#32 (by unfold lkAddDeclTcOpsMem; fperm hmw2)
  intro _
  refine hSafeES hrE hRtyOf (Or.inr ⟨⟨ty, hty1⟩, hRtp1⟩) hRun2w
    fun sRes H3 ext3 ex3 hBag3 ed3 td3 err3 m3 hEd3 hle3 _ hRun3 => ?_
  have hEd13 : ed3.bag = ed.bag ∧ ed3.es = ed.es ∧ ed3.slots = ed.slots ∧ ed3.tl = ed.tl ∧
      ed3.ver = ed.ver ∧ (ed3.qi &&& 1#32) = (ed.qi &&& 1#32) :=
    ⟨hEd3.1.trans hEd1.1, hEd3.2.1.trans hEd1.2.1, hEd3.2.2.1.trans hEd1.2.2.1,
     hEd3.2.2.2.1.trans hEd1.2.2.2.1, hEd3.2.2.2.2.1.trans hEd1.2.2.2.2.1,
     hEd3.2.2.2.2.2.trans hEd1.2.2.2.2.2⟩
  have hle03 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed.bag rest))) H2 H3 :=
    p1r_le_trans_add1 hle1 (hEd1.1 ▸ hle3)
  obtain ⟨Rops3, hmOps3, _⟩ := gfNi_run_ops_cells hRun3
  refine ⟨err3, _, by unfold lkAddDeclTcOpsMem at hmOps3; fperm hmOps3, ?_⟩
  by_cases hb2 : err3 ≠ 0#32 ∨ sRes = 0#64
  · rw [ite_eq_left hb2]
    have hecNe : (if err3 ≠ 0#32 then err3 else 7#32) ≠ 0#32 := by
      by_cases he : err3 ≠ 0#32
      · rwa [ite_eq_left he]
      · rw [ite_eq_right he]; decide
    by_cases hs0 : sRes ≠ 0#64
    · rw [ite_eq_left hs0]; rw [ite_eq_right hs0] at hRun3
      refine p1r_run_dec_step hnd hHkM hRun3 fun _ _ m4 _ hRun4 => ?_
      simp only [↓reduceIte]
      exact p1r_run_dec_step hnd hHkM hRun4 fun _ _ m5 _ _ => hErr _ m5 hecNe
    · rw [ite_eq_right hs0]; simp only [↓reduceIte]
      have hsE : sRes = 0#64 := Classical.not_not.mp hs0
      rw [ite_eq_left hsE] at hRun3
      exact p1r_run_dec_step hnd hHkM hRun3 fun _ _ m4 _ _ => hErr _ m4 hecNe
  rw [ite_eq_right hb2]; simp only [Bool.true_eq_false, ↓reduceIte]
  have hsNe : sRes ≠ 0#64 := fun h => hb2 (Or.inr h)
  rw [ite_eq_right hsNe] at hRun3
  refine p1r_run_dec_step hnd hHkM hRun3 fun _ H4 m4 hle34 hRun4 => ?_
  refine p1r_run_dec_step hnd hHkM hRun4 fun _ H5 m5 hle45 hRun5 => ?_
  have hle05 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed.bag rest))) H2 H5 :=
    gfNi_le_trans (p1r_le_trans_add1 hle03 (hEd13.1 ▸ hle34)) (hEd13.1 ▸ hle45)
  exact hOk H5 ext3 ex3 hBag3 ed3 td3 err3 m5 hEd13 hle05 hRun5 hFresh

private theorem p1r_checkValHasType_slots
    (ro : RoState) (Ψ_ad : CodeSpecEnv)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI cvalPtr valPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {cv : LkConstantVal} {valE : LkExpr}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag rest : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {errSlot : BitVec 32}
    {m : Mem 64} {Q : Post [.bool, i32]}
    (hHkM : ∀ {HA HB extA hB mH},
      LkHeapLeOn (HeapReach HA (rcSupp hB)) HA HB →
      HookInv (HA, extA) hB mH → HookInv (HB, extA) hB mH)
    (hSafeChk : ∀ {restA : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
        {safety le errSlotA : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA e eV → HeapReach HA (fun q => 0 < restA q) e →
      LiveLpsIn HA lp lpsV → HeapReach HA (fun q => 0 < restA q) lp →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlotA mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' →
        QA (r, ()) m') →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hSafeDE : ∀ {restA : Bag} {t s : BitVec 64} {tV sV : LkExpr}
        {safety le errSlotA : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i32]},
      LiveExprIn HA t tV → HeapReach HA (fun q => 0 < restA q) t →
      LiveExprIn HA s sV → HeapReach HA (fun q => 0 < restA q) s →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlotA mA →
      (∀ res H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv restA F_out H' ext' ex' hB' ed' td' le errOut m' →
        QA (res, ()) m') →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envRaw, safety, t, s, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hopsNe : opsRaw ≠ 0#64)
    (hcv : cv.Realizes H LkPersistMap.empty cvalPtr)
    (hRcv : HeapReach H (fun q => 0 < rest q) cvalPtr)
    (hval : LiveExprIn H valPtr valE) (hRval : HeapReach H (fun q => 0 < rest q) valPtr)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H ext ex hBag ed td 0#32 errSlot m)
    (hErr : ∀ e m', e ≠ 0#32 → Q (false, e, ()) m')
    (hOk : ∀ (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag) (ed' : LkDecodeEnvData)
        (td' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
      (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
       ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H' ext' ex' hBag' ed' td' 0#32 errOut m' →
      Q (true, 0#32, ()) m') :
    sfLeanCheckValHasTypeRealSpec
      (fun p a b xs mx Qx Xx => mx.inter ro.mem = ∅ → Ψ_ad p a b xs mx Qx Xx)
      (rt, envRaw, cvalPtr, valPtr, 1#32, opsRaw, ()) m Q (fun _ _ _ _ => False) := by
  rcases cv with ⟨nm, lps, ty⟩
  rcases hcv with ⟨np0, lp, tp, hcvC, _, hlps, hty⟩
  have hRlp : HeapReach H (fun q => 0 < rest q) lp :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp, tp], [], hcvC,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have hRtp : HeapReach H (fun q => 0 < rest q) tp :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp, tp], [], hcvC,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
  dsimp only [sfLeanCheckValHasTypeRealSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.2.1.1.1,
    not_or.mpr ⟨hcvC.1, by rw [hcvC.2.1]; decide⟩⟩⟩), ite_eq_right hopsNe]
  obtain ⟨Rops0, hmOps0, _⟩ := gfNi_run_ops_cells hRun
  refine ⟨pChk, pDE, _, by unfold lkAddDeclTcOpsMem at hmOps0; fperm hmOps0, ?_⟩
  by_cases hfn0 : pChk = 0#64 ∨ pDE = 0#64
  · rw [ite_eq_left hfn0]; exact hErr 13#32 m (by decide)
  rw [ite_eq_right hfn0]
  refine p1r_spec_to_lkCps (p1r_run_checkStruct hval hRun fun e0s m1 hRun1 => ?_)
  have hinv1 := gfNi_run_liveHeapInv hRun1
  refine p1r_expectOk_enter (fun he0s => hErr e0s m1 he0s) fun _ => ?_
  refine p1r_spec_to_lkCps (v2NonInd_checkNoMf hinv1 hval fun e0 => ?_)
  refine p1r_expectOk_enter (fun he0 => hErr e0 m1 he0) fun _ => ?_
  refine p1r_spec_to_lkCps (v2NonInd_checkNoLb_lc hinv1 hval fun e1b _ => ?_)
  refine p1r_expectOk_enter (fun he1b => hErr e1b m1 he1b) fun _ => ?_
  refine p1r_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv1 hcvC 1 (by simp) ?_)
  refine p1r_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv1 hcvC 2 (by simp) ?_)
  obtain ⟨Rops1, hmOps1, hSet1⟩ := gfNi_run_ops_cells hRun1
  refine p1r_expVal_enter ?_
  refine ⟨pChk, ctxRaw, errSlot, _,
    by unfold lkAddDeclTcOpsMem at hmOps1; rw [BitVec.add_zero]; fperm hmOps1, fun mw1 hmw1 => ?_⟩
  have hRun1w := hSet1 mw1 0#32
    (by unfold lkAddDeclTcOpsMem; rw [BitVec.add_zero] at hmw1; fperm hmw1)
  intro _
  refine hSafeChk hval hRval hlps hRlp hRun1w
    fun valTy H1 ext1 ex1 hBag1 ed1 td1 err1 m2 hEd1 hle1 hRes1 hRun2 => ?_
  obtain ⟨Rops2, hmOps2, _⟩ := gfNi_run_ops_cells hRun2
  refine ⟨err1, _, by unfold lkAddDeclTcOpsMem at hmOps2; fperm hmOps2, ?_⟩
  by_cases hb1 : err1 ≠ 0#32 ∨ valTy = 0#64
  · rw [ite_eq_left hb1]
    have hecNe : (if err1 ≠ 0#32 then err1 else 13#32) ≠ 0#32 := by
      by_cases he : err1 ≠ 0#32
      · rwa [ite_eq_left he]
      · rw [ite_eq_right he]; decide
    by_cases hv1 : valTy ≠ 0#64
    · rw [ite_eq_left hv1]; rw [ite_eq_right hv1] at hRun2
      exact p1r_run_dec_step hnd hHkM hRun2 fun _ _ m3 _ _ => by
        simp only [↓reduceIte]; exact hErr _ m3 hecNe
    · rw [ite_eq_right hv1]; simp only [↓reduceIte]; exact hErr _ m2 hecNe
  rw [ite_eq_right hb1]; simp only [Bool.true_eq_false, ↓reduceIte]
  have hvNe : valTy ≠ 0#64 := fun h => hb1 (Or.inr h)
  rw [ite_eq_right hvNe] at hRun2
  obtain ⟨rE, hrE⟩ := hRes1 hvNe
  have hRvalTy : HeapReach H1 (fun q => 0 < bagAdd (bagSingle valTy) rest q) valTy :=
    TwoZoneReach.root (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega)
  have hle1R : LkHeapLeOn (HeapReach H (fun q => 0 < rest q)) H H1 :=
    hle1.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
  have hty1 : LiveExprIn H1 tp ty := liveExprIn_mono_on hle1R (heapClosed_reach _ _) hRtp hty
  have hRtp1 : HeapReach H1 (fun q => 0 < bagAdd (bagSingle valTy) rest q) tp :=
    heapReach_mono_roots (fun q hq => by dsimp only [bagAdd]; omega)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle1R
        (fun _ hq => TwoZoneReach.root hq) tp hRtp)
  obtain ⟨Rops2b, hmOps2b, hSet2b⟩ := gfNi_run_ops_cells hRun2
  refine p1r_expBool_enter ?_
  refine ⟨pDE, ctxRaw, err1, _, by unfold lkAddDeclTcOpsMem at hmOps2b; fperm hmOps2b,
    fun mw2 hmw2 => ?_⟩
  have hRun2w := hSet2b mw2 0#32 (by unfold lkAddDeclTcOpsMem; fperm hmw2)
  intro _
  refine hSafeDE hrE hRvalTy hty1 hRtp1 hRun2w
    fun deqRes H3 ext3 ex3 hBag3 ed3 td3 err3 m3 hEd3 hle3 hRun3 => ?_
  have hEd13 : ed3.bag = ed.bag ∧ ed3.es = ed.es ∧ ed3.slots = ed.slots ∧ ed3.tl = ed.tl ∧
      ed3.ver = ed.ver ∧ (ed3.qi &&& 1#32) = (ed.qi &&& 1#32) :=
    ⟨hEd3.1.trans hEd1.1, hEd3.2.1.trans hEd1.2.1, hEd3.2.2.1.trans hEd1.2.2.1,
     hEd3.2.2.2.1.trans hEd1.2.2.2.1, hEd3.2.2.2.2.1.trans hEd1.2.2.2.2.1,
     hEd3.2.2.2.2.2.trans hEd1.2.2.2.2.2⟩
  have hle03 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H3 :=
    p1r_le_trans_add1 hle1 (hEd1.1 ▸ hle3)
  obtain ⟨Rops3, hmOps3, _⟩ := gfNi_run_ops_cells hRun3
  refine ⟨err3, _, by unfold lkAddDeclTcOpsMem at hmOps3; fperm hmOps3, ?_⟩
  by_cases herr3 : err3 ≠ 0#32
  · rw [ite_eq_left herr3]; simp only [↓reduceIte]
    exact p1r_run_dec_step hnd hHkM hRun3 fun _ _ m4 _ _ => hErr _ m4 herr3
  rw [ite_eq_right herr3]; simp only [Bool.true_eq_false, ↓reduceIte]
  refine p1r_run_dec_step hnd hHkM hRun3 fun _ H4 m4 hle34 hRun4 => ?_
  have hle04 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H4 :=
    gfNi_le_trans hle03 (hEd13.1 ▸ hle34)
  by_cases hne0 : deqRes ≠ 0#32
  · rw [decide_eq_true hne0]; simp only [Bool.true_eq_false, ↓reduceIte]
    exact hOk H4 ext3 ex3 hBag3 ed3 td3 err3 m4 hEd13 hle04 hRun4
  · rw [decide_eq_false hne0]; simp only [↓reduceIte]; exact hErr 3#32 m4 (by decide)

/-! ## 2. PreDeclHooks & Free-CO Preservation Helpers -/

private def p1rStd3L1Callees : List SigEntry :=
  [ ("lk_sf_env_find_local", [i64, i64, i64], [i64]), ("lk_is_scalar", [i64], [i32])
  , ("lk_obj_tag", [i64], [i32]), ("lk_ctor_get", [i64, i32], [i64])
  , ("lk_ctor_get_uint8", [i64, i32], [i32]), ("lk_dec", [i64, i64], [i32])
  , ("lk_decl_kind", [i64], [i32]), ("lk_decl_is_unsafe_induct", [i64], [i32])
  , ("lk_decl_induct_types", [i64], [i64]), ("lk_indtype_name", [i64], [i64])
  , ("lk_indtype_ctors", [i64], [i64]), ("lk_ctor_decl_name", [i64], [i64])
  , ("lk_sc_name_is_str1", [i64, i64, i64, i64], [i32])
  , ("lk_sc_name_is_str2", [i64, i64, i64, i64, i64, i64], [i32])
  , ("lk_sc_lvl_is_param", [i64, i64, i64], [i32]), ("lk_sc_expr_is_bvar", [i64, i64], [i32])
  , ("lk_sc_expr_is_sort_zero", [i64], [i32])
  , ("lk_sc_expr_is_const1_lvl", [i64, i64, i64, i64, i32, i64], [i32])
  , ("lk_sc_std_quot_tag", [i64], [i32]), ("lk_sc_check_canon_std3_axiom", [i64, i64], [i32]) ]

private theorem p1r_preDeclHooks_has_std3_sound (ro : RoState) (Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64])) :
    (foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks).Has "lk_sf_v2_check_std3_decl"
      v2CheckStd3DeclSoundSpec := by
  have hndRt := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hFoldPrev : ∀ {Γ : Env} {fs : List Fn} {g : Sym} {as bs : List Ty} {S : Spec as bs},
      EnvXFree Γ → Γ.Has g S → g ∉ fs.map Fn.name → (foldFnEnv ro Ψ_ad Γ fs).Has g S := by
    intro Γ fs g as bs S hxf hG hnin
    induction fs generalizing Γ with
    | nil => exact fun xs m Q X hs => hxf _ _ _ _ _ _ _ _ (hG xs m Q X hs)
    | cons f fs ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hnin
      exact ih (extendFnEnv_xFree ro Ψ_ad Γ f)
        (fun xs m Q X hs => by
          dsimp only [extendFnEnv]; rw [ite_eq_right hnin.1]
          exact hxf _ _ _ _ _ _ _ _ (hG xs m Q X hs)) hnin.2
  have hL1xFree : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
    unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
  let preStd3 := lkAddDecl_fns ++ lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns
  let ΓpreStd3 := foldFnEnv ro Ψ_ad Γ0 preStd3
  have hShortPre := hFoldPrev hxb hShortNm (by decide : "lk_v2_ind_mk_short_name" ∉
    preStd3.map Fn.name)
  have hS3 : (foldFnEnv ro Ψ_ad ΓpreStd3 lkSfV2Std3Src_fns).Has "lk_sf_v2_check_std3_decl"
      v2CheckStd3DeclSoundSpec := by
    let ΓL := sfCanonΓL1 lkSfRtLiveMod ro
    let ΓG := foldFnEnv ro sfBotCodeSpec ΓL lkSfV2GuardSrc_fns
    let ΓSG := foldFnEnv ro sfBotCodeSpec ΓG [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
    have hStrWf : lk_v2_ind_mk_short_str.Wf :=
      lkSfV2SimpleInd_fns_wf lk_v2_ind_mk_short_str (by
        dsimp only [lkSfV2SimpleInd_fns, lkSfV2IndHelperSrc_fns]
        repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
                     | exact List.mem_append_left _ _ | exact List.mem_append_right _ _)
    have hNmWf : lk_v2_ind_mk_short_name.Wf :=
      lkSfV2SimpleInd_fns_wf lk_v2_ind_mk_short_name (by
        dsimp only [lkSfV2SimpleInd_fns, lkSfV2IndHelperSrc_fns]
        repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
                     | exact List.mem_append_left _ _ | exact List.mem_append_right _ _)
    have hStrLe : ∀ xs m Q X, extendFnEnv ro sfBotCodeSpec ΓG lk_v2_ind_mk_short_str
        "lk_v2_ind_mk_short_str" [i64, i64, i64] [i64] xs m Q X →
        extendFnEnv ro sfBotCodeSpec ΓL lk_v2_ind_mk_short_str
        "lk_v2_ind_mk_short_str" [i64, i64, i64] [i64] xs m Q X := by
      intro xs m Q X h; dsimp only [extendFnEnv] at h ⊢
      have hEqStr : "lk_v2_ind_mk_short_str" = lk_v2_ind_mk_short_str.name := rfl
      rw [ite_eq_left hEqStr] at h ⊢; obtain ⟨_, _, hw⟩ := h
      refine ⟨rfl, rfl, dt_func_wpRoInd_le_of_callsOk hStrWf
        (allowed := [("lk_alloc_string", [i64, i64, i64, i64], [i64])])
        (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) (fun g a b hm x m' P E hg => ?_)
        xs m Q _ hw⟩
      simp only [List.mem_singleton] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
      dsimp only [ΓG] at hg
      rw [foldFnEnv_eq_of_not_mem (by decide : "lk_alloc_string" ∉ lkSfV2GuardSrc_fns.map Fn.name)]
        at hg
      exact hL1xFree _ _ _ _ _ _ _ _ hg
    have hNmLe : ∀ xs m Q X, ΓSG "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64] xs m Q X →
        ΓpreStd3 "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64] xs m Q X := by
      intro xs m Q X h; apply hShortPre xs m Q X
      dsimp only [ΓSG, foldFnEnv, extendFnEnv] at h ⊢
      have hEqNm : "lk_v2_ind_mk_short_name" = lk_v2_ind_mk_short_name.name := rfl
      rw [ite_eq_left hEqNm] at h ⊢; obtain ⟨_, _, hw⟩ := h
      refine ⟨rfl, rfl, dt_func_wpRoInd_le_of_callsOk hNmWf
        (allowed := [lk_v2_ind_mk_short_str.sig, ("lk_name_anon", [], [i64]),
          ("lk_name_mk_str", [i64, i64, i64], [i64])])
        (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) (fun g a b hm x m' P E hg => ?_)
        xs m Q _ hw⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact hStrLe x m' P E hg
      · dsimp only [extendFnEnv, ΓG] at hg ⊢
        rw [ite_eq_right (by decide : "lk_name_anon" ≠ lk_v2_ind_mk_short_str.name)] at hg ⊢
        rw [foldFnEnv_eq_of_not_mem (by decide : "lk_name_anon" ∉ lkSfV2GuardSrc_fns.map Fn.name)]
          at hg; exact hg
      · dsimp only [extendFnEnv, ΓG] at hg ⊢
        rw [ite_eq_right (by decide : "lk_name_mk_str" ≠ lk_v2_ind_mk_short_str.name)] at hg ⊢
        rw [foldFnEnv_eq_of_not_mem (by decide : "lk_name_mk_str" ∉ lkSfV2GuardSrc_fns.map Fn.name)]
          at hg; exact hg
    have hPreAgree : ∀ g a b,
        (g, a, b) ∈ p1rStd3L1Callees ++ [lk_v2_ind_mk_short_name.sig] →
        ∀ xs m P E, ΓSG g a b xs m P E → ΓpreStd3 g a b xs m P E := by
      intro g a b hm xs m P E hg
      rcases List.mem_append.mp hm with hmL | hmN
      · have hninG : g ∉ (lkSfV2GuardSrc_fns ++ [lk_v2_ind_mk_short_str,
            lk_v2_ind_mk_short_name]).map Fn.name := by
          intro hbad
          have hD : p1rStd3L1Callees.all (fun s =>
              !((lkSfV2GuardSrc_fns ++ [lk_v2_ind_mk_short_str,
                lk_v2_ind_mk_short_name]).map Fn.name).contains s.1) = true := by decide
          have h1 := List.all_eq_true.mp hD (g, a, b) hmL
          rw [Bool.not_eq_true', List.contains_iff_mem.mpr hbad] at h1; cases h1
        have hninP : g ∉ preStd3.map Fn.name := by
          intro hbad
          have hD : p1rStd3L1Callees.all (fun s => !(preStd3.map Fn.name).contains s.1) = true := by
            decide
          have h1 := List.all_eq_true.mp hD (g, a, b) hmL
          rw [Bool.not_eq_true', List.contains_iff_mem.mpr hbad] at h1; cases h1
        have hEqG : ΓSG = foldFnEnv ro sfBotCodeSpec ΓL
            (lkSfV2GuardSrc_fns ++ [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]) := by
          dsimp only [ΓSG, ΓG]; rw [foldFnEnv_append ro sfBotCodeSpec hL1xFree]
        rw [hEqG, foldFnEnv_eq_of_not_mem hninG] at hg
        exact hFoldPrev hxb (fun x m' Q' X' h => hL1Ro _ _ _ x m' Q' X' h) hninP
          xs m P E (hL1xFree g a b xs m P _ E hg)
      · simp only [List.mem_singleton] at hmN; rcases hmN with ⟨rfl, rfl, rfl⟩
        exact hNmLe xs m P E hg
    have hStep1 : ∀ (allowed : List SigEntry) (f : Fn) (Γ1 Γ2 : Env),
        f.Wf → f.callsOk allowed [] →
        (∀ g a b, (g, a, b) ∈ allowed → ∀ xs m P E, Γ1 g a b xs m P E → Γ2 g a b xs m P E) →
        ∀ g a b, (g, a, b) ∈ f.sig :: allowed →
          ∀ xs m P E, extendFnEnv ro sfBotCodeSpec Γ1 f g a b xs m P E →
            extendFnEnv ro Ψ_ad Γ2 f g a b xs m P E := by
      intro allowed f Γ1 Γ2 hwf hc hA g a b hm xs m P E hg
      by_cases hgf : g = f.name
      · subst hgf; dsimp only [extendFnEnv] at hg ⊢; rw [ite_eq_left rfl] at hg ⊢
        obtain ⟨rfl, rfl, hw⟩ := hg
        exact ⟨rfl, rfl, dt_func_wpRoInd_le_of_callsOk hwf hc hA xs m P _ hw⟩
      · dsimp only [extendFnEnv] at hg ⊢; rw [ite_eq_right hgf] at hg ⊢
        rcases List.mem_cons.mp hm with hEq | hIn
        · exact absurd (congrArg Prod.fst hEq) hgf
        · exact hA g a b hIn xs m P _ hg
    let A0 := p1rStd3L1Callees ++ [lk_v2_ind_mk_short_name.sig]
    have h1 := hStep1 A0 lk_sf_v2_env_has_canon_eq ΓSG ΓpreStd3
      (lkSfV2Std3Src_fns_wf _ (by simp [lkSfV2Std3Src_fns]))
      (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) hPreAgree
    have h2 := hStep1 _ lk_sf_v2_env_has_canon_iff _ _
      (lkSfV2Std3Src_fns_wf _ (by simp [lkSfV2Std3Src_fns]))
      (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) h1
    have h3 := hStep1 _ lk_sf_v2_env_has_canon_nonempty _ _
      (lkSfV2Std3Src_fns_wf _ (by simp [lkSfV2Std3Src_fns]))
      (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) h2
    have h4 := hStep1 _ lk_sf_v2_env_has_canon_quot_types _ _
      (lkSfV2Std3Src_fns_wf _ (by simp [lkSfV2Std3Src_fns]))
      (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) h3
    have h5 := hStep1 _ lk_sf_v2_check_std3_decl _ _
      (lkSfV2Std3Src_fns_wf _ (by simp [lkSfV2Std3Src_fns]))
      (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl)) h4
    intro xs m Q X hs
    have hGate := sfV2Std3GateEnv_has_v2_check_std3_decl_sound ro sfBotCodeSpec hndRt xs m Q X hs
    have hGateEq : sfV2Std3GateEnv ro sfBotCodeSpec =
        foldFnEnv ro sfBotCodeSpec ΓSG lkSfV2Std3Src_fns := by
      unfold sfV2Std3GateEnv sfV2Std3GateFns; dsimp only [ΓSG, ΓG, ΓL]
      rw [foldFnEnv_append ro sfBotCodeSpec hL1xFree, foldFnEnv_append ro sfBotCodeSpec hL1xFree]
    rw [hGateEq] at hGate
    exact h5 "lk_sf_v2_check_std3_decl" [i64, i64, i64, i64] [i32] List.mem_cons_self
      xs m Q X hGate
  have hSp : lkSfV2AdPostPreDeclHooks = preStd3 ++ lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb] := rfl
  rw [hSp, foldFnEnv_append ro Ψ_ad hxb, foldFnEnv_append ro Ψ_ad hxb]
  exact hFoldPrev (fs := [lk_sf_v2_accel_cb]) (foldFnEnv_xFree _ _ _ _) hS3 (by decide)

private theorem p1r_preDeclHooks_wf : ∀ f ∈ lkSfV2AdPostPreDeclHooks, f.Wf := fun f hf =>
  lkSfV2AdLayer_fns_wf f (by
    have hSp : lkSfV2AdLayer_fns =
        lkSfV2AdPreFns ++ (lkSfV2AdPostPreDeclHooks ++ lkSfV2EntrySrc_fns.drop 1) := by
      dsimp only [lkSfV2AdLayer_fns, lkSfV2AdPreFns, lkSfV2AdPostPreDeclHooks,
        lkSfV2EntrySrc_fns, List.drop]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hSp]; exact List.mem_append_right _ (List.mem_append_left _ hf))

private theorem p1r_hmCells0_of_tz {rt envRaw stRaw : BitVec 64} {H_i : LkHeapMap}
    {ext_i : AllocMap} {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData} {mH_i m_i : Mem 64}
    (hm : (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
      ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i) :
    ∃ R0, (cell64 (stRaw + 16#64) envRaw ⋆ cell64 (envRaw + 48#64) 0#64 ⋆ R0) m_i := by
  obtain ⟨mT, mR, huT, hdT, hT0, hR0⟩ := sep_iff.mp (by fperm hm :
    (td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ _) m_i)
  obtain ⟨Ru, hmu⟩ := ed_i.upEnv_zero (by fperm hR0 : (ed_i.mem (H_i, ext_i) envRaw ⋆ _) mR)
  unfold LkDecodeTcStateData.mem at hT0
  exact ⟨_, by have h2 := sep_iff.mpr ⟨mT, mR, huT, hdT, hT0, hmu⟩; fperm h2⟩

private theorem p1r_split_ctx_ops_m2 {rt envRaw stRaw ctxRaw opsRaw : BitVec 64} {cCap oCap : Nat}
    {H1 : LkHeapMap} {extCO ext_i : AllocMap} {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData}
    {mH_i m2 : Mem 64} (hc40 : 40 ≤ cCap) (hcFit : ctxRaw.toNat + cCap ≤ 2 ^ 64)
    (ho56 : 56 ≤ oCap) (hoFit : opsRaw.toNat + oCap ≤ 2 ^ 64)
    (hm2 : (region opsRaw oCap ⋆ region ctxRaw cCap ⋆
      LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆ ed_i.mem (H1, ext_i) envRaw ⋆
      td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m2) :
    ∃ c0 c1 c2 c3 c4 c5 o0 o1 o2 o3 o4 o5 o6 o7 mRest2,
      ((lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
        lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7) ⋆ Eq mRest2) m2 ∧
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆ ed_i.mem (H1, ext_i) envRaw ⋆
       td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i ⋆
       region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) mRest2 := by
  have hm2a := dl_region_split (p := ctxRaw) (n1 := 40) (n2 := cCap - 40) (n := cCap)
    (by omega) (by omega) (by fperm hm2 : (region ctxRaw cCap ⋆ _) m2)
  have hm2b := dl_region_split (p := opsRaw) (n1 := 56) (n2 := oCap - 56) (n := oCap)
    (by omega) (by omega) (by fperm hm2a : (region opsRaw oCap ⋆ _) m2)
  obtain ⟨mC40, mRC40, huC40, hdC40, hC40, hRC40⟩ :=
    sep_iff.mp (by fperm hm2b : (region ctxRaw 40 ⋆ _) m2)
  obtain ⟨c0, c1, c2, c3, c4, c5, hmC40⟩ := dl_region40_to_ctx hC40
  obtain ⟨mO56, mRO56, huO56, hdO56, hO56, hRO56⟩ := sep_iff.mp
    (by fperm (sep_iff.mpr ⟨mC40, mRC40, huC40, hdC40, hmC40, hRC40⟩) : (region opsRaw 56 ⋆ _) m2)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, hmO56⟩ := dl_region56_to_ops hO56
  obtain ⟨mCO2, mRest2, huCO2, hdCO2, hCO2, hRest2⟩ := sep_iff.mp
    (by fperm (sep_iff.mpr ⟨mO56, mRO56, huO56, hdO56, hmO56, hRO56⟩) :
      ((lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
        lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7) ⋆
       (LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆ ed_i.mem (H1, ext_i) envRaw ⋆
        td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i ⋆
        region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56))) m2)
  exact ⟨c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, o7, mRest2,
    sep_iff.mpr ⟨mCO2, mRest2, huCO2, hdCO2, hCO2, rfl⟩, hRest2⟩

private theorem p1r_write_ctx_ops_disj {roMem m2 m3 mRest2 : Mem 64}
    {ctxRaw opsRaw c0 c1 c2 c3 o0 o1 o2 o3 o4 o5
      c0' c1' c2' c3' o0' o1' o2' o3' o4' o5' : BitVec 64}
    {c4 c5 o6 o7 c4' c5' o6' o7' : BitVec 32}
    (hDisj2 : m2.inter roMem = ∅)
    (hm2 : ((lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
      lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7) ⋆ Eq mRest2) m2)
    (hm3 : ((lkSfCtxMem ctxRaw c0' c1' c2' c3' c4' c5' ⋆
      lkAddDeclTcOpsMem opsRaw o0' o1' o2' o3' o4' o5' o6' o7') ⋆ Eq mRest2) m3) :
    m3.inter roMem = ∅ := by
  have hDom : ∀ k, k ∈ m3 → k ∈ m2 := by
    intro k hk
    obtain ⟨mCO3, mR3, hu3, _, hCO3, hR3⟩ := sep_iff.mp hm3; subst hR3
    obtain ⟨mCO2, mR2, hu2, _, hCO2, hR2⟩ := sep_iff.mp hm2; subst hR2
    rw [← hu3, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk
    rw [← hu2, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
    rcases hk with hco | hr
    · left
      obtain ⟨mC3, mO3, hu3', _, hC3, hO3⟩ := sep_iff.mp hCO3
      obtain ⟨mC2, mO2, hu2', _, hC2, hO2⟩ := sep_iff.mp hCO2
      rw [← hu3', ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hco
      rw [← hu2', ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
      rcases hco with hc | ho
      · exact Or.inl ((region_mem_iff (dl_ctx_to_region40 hC2) k).mpr
          ((region_mem_iff (dl_ctx_to_region40 hC3) k).mp hc))
      · exact Or.inr ((region_mem_iff (dl_ops_to_region56 hO2) k).mpr
          ((region_mem_iff (dl_ops_to_region56 hO3) k).mp ho))
    · exact Or.inr hr
  apply ExtHashMap.ext_getElem?; intro k
  rw [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
  by_cases hkr : k ∈ roMem
  · rw [ite_eq_left hkr]
    exact ExtHashMap.getElem?_eq_none fun hkm3 => by
      have hi : k ∈ m2.inter roMem := by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hDom k hkm3, hkr⟩
      rw [hDisj2] at hi; exact ExtHashMap.not_mem_empty hi
  · rw [ite_eq_right hkr]

private theorem p1r_mpzClosed_anti {H : LkHeapMap} {S1 S2 : BitVec 64 → Prop}
    (hsub : ∀ q, S1 q → S2 q) (h : LkMpzAllocClosedOn H S2) : LkMpzAllocClosedOn H S1 := by
  obtain ⟨S_ok, h1, h2, h3⟩ := h
  exact ⟨fun p => S_ok p ∧ HeapReach H S1 p, fun _ hp => hp.2,
    fun p hp => let ⟨o, ho, hm, he⟩ := h2 p hp.1
      ⟨o, ho, hm, fun q hq => (he q hq).imp_right fun hq' => hq'.imp_right fun hs =>
        ⟨hs, TwoZoneReach.step hp.2 hq⟩⟩,
    fun q hq => (h3 q (hsub q hq)).imp_right fun hq' => hq'.imp_right fun hs =>
      ⟨hs, TwoZoneReach.root hq⟩⟩

private theorem p1r_free_co_preserve_noEqRefl
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {cCap oCap : Nat} {H2 : LkHeapMap} {ext2 : AllocMap} {ex2 hBag2 rest_i : Bag}
    {ed2 : LkDecodeEnvData} {td2 : LkDecodeTcStateData} {le2 es2 : BitVec 32}
    {mH2 m4 : Mem 64} {rc : BitVec 32}
    (hCtxNe : ctxRaw ≠ 0#64) (hOpsNe : opsRaw ≠ 0#64)
    (hc40 : 40 ≤ cCap) (hcFit : ctxRaw.toNat + cCap < 2 ^ 64)
    (ho56 : 56 ≤ oCap) (hoFit : opsRaw.toNat + oCap < 2 ^ 64)
    (hCtxE2 : ext2 ctxRaw = some cCap) (hOpsE2 : ext2 opsRaw = some oCap)
    (hEnv2 : v2AlignEnvInv (H2, ext2) envRaw ed2)
    (hTc2 : v2AlignTcInv (H2, ext2) stRaw envRaw td2)
    (hInv2 : v2HeapInv H2 (bagAdd ex2 (bagAdd ed2.bag (bagAdd td2.bag (bagAdd hBag2 rest_i)))))
    (hSp2 : ∀ q c, ext2 q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed2.es ≠ 0#64 ∧ q = ed2.es) ∨
      v2TcCacheBufs td2 q = some c ∨ q ∈ mH2 ∨ q = ctxRaw ∨ q = opsRaw ∨
      (∀ mF, (region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) mF →
        q ∈ mF))
    (hm4 : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆ ed2.mem (H2, ext2) envRaw ⋆
      td2.mem (H2, ext2) stRaw rt 0#64 envRaw ⋆ Eq mH2 ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le2 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw es2 0#32 ⋆
      (region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56))) m4)
    (hSnd4 : rc = 0#32 → ∃ lkenv' H4 F4,
      lkenv'.find? (lkStrName2 "Eq" "refl") = none ∧ (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4) :
    lkCps c0MheapFreeSpec (rt, opsRaw, ())
      (fun () m5 => lkCps c0MheapFreeSpec (rt, ctxRaw, ())
        (fun () m6 => rc = 0#32 → ∃ lkenv' H6 F6,
          lkenv'.find? (lkStrName2 "Eq" "refl") = none ∧
          (SfEnvLiveCore rt H6 envRaw lkenv' ⋆ F6) m6) m5) m4 := by
  have hmReg4 : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆
      (region ctxRaw cCap ⋆ region opsRaw oCap ⋆
       ed2.mem (H2, ext2) envRaw ⋆ td2.mem (H2, ext2) stRaw rt 0#64 envRaw ⋆ Eq mH2)) m4 := by
    have h1 := sep_mono (P := lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le2 0#32)
      (fun _ h => dl_ctx_to_region40 h) (by fperm hm4)
    have h2 := sep_mono (P := lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw es2 0#32)
      (fun _ h => dl_ops_to_region56 h) (by fperm h1)
    have h3 := dl_reg_join (a := ctxRaw) (n1 := 40) (n2 := cCap - 40) (by omega) (by fperm h2)
    rw [show 40 + (cCap - 40) = cCap by omega] at h3
    have h4 := dl_reg_join (a := opsRaw) (n1 := 56) (n2 := oCap - 56) (by omega) (by fperm h3)
    rw [show 56 + (oCap - 56) = oCap by omega] at h4; fperm h4
  have hSp2' : ∀ q c, ext2 q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed2.es ≠ 0#64 ∧ q = ed2.es) ∨
      v2TcCacheBufs td2 q = some c ∨ q = ctxRaw ∨ q = opsRaw ∨ q ∈ mH2 := by
    intro q c hq
    rcases hSp2 q c hq with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7)))))
    · obtain ⟨mF4, _, _, _, hmF4, _⟩ := sep_iff.mp (by fperm hm4 :
        ((region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) ⋆ _) m4)
      have hqF4 : q ∈ mF4 := h8 mF4 hmF4
      obtain ⟨mCs, mOs, huF, _, hCs, hOs⟩ := sep_iff.mp hmF4
      rw [← huF, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hqF4
      rcases hqF4 with hqC | hqO
      · obtain ⟨mC, _, _, _, hC, _⟩ := sep_iff.mp (by fperm hmReg4 : (region ctxRaw cCap ⋆ _) m4)
        have hqInC : q ∈ mC := by
          have h0 := dl_region_split (p := ctxRaw) (n1 := 40) (n2 := cCap - 40) (n := cCap)
            (by omega) (by omega) (R := emp) (by rw [sep_emp]; exact hC)
          rw [sep_emp] at h0; obtain ⟨_, mCs', hu', _, _, hCs'⟩ := sep_iff.mp h0
          rw [← hu', ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; right
          exact (region_mem_iff hCs' q).mpr ((region_mem_iff hCs q).mp hqC)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (dl_live_in_region_eq hmReg4 hCtxE2 hq ⟨mC, hC, hqInC⟩).1))))
      · obtain ⟨mO, _, _, _, hO, _⟩ := sep_iff.mp (by fperm hmReg4 : (region opsRaw oCap ⋆ _) m4)
        have hqInO : q ∈ mO := by
          have h0 := dl_region_split (p := opsRaw) (n1 := 56) (n2 := oCap - 56) (n := oCap)
            (by omega) (by omega) (R := emp) (by rw [sep_emp]; exact hO)
          rw [sep_emp] at h0; obtain ⟨_, mOs', hu', _, _, hOs'⟩ := sep_iff.mp h0
          rw [← hu', ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; right
          exact (region_mem_iff hOs' q).mpr ((region_mem_iff hOs q).mp hqO)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (dl_live_in_region_eq hmReg4 hOpsE2 hq ⟨mO, hO, hqInO⟩).1)))))
  refine dl_free_co_generic (F_extra := emp) hCtxNe hOpsNe hc40 hcFit ho56 hoFit hCtxE2 hOpsE2
    hSp2' hEnv2 hTc2 (by rw [sep_emp]; fperm hm4) fun m6 _ hEnv6 _ _ hm6 hrc0 => ?_
  obtain ⟨lkenv', H4, F4, hNoRf', hCore4⟩ := hSnd4 hrc0
  have hLh4 : LkLiveHeapInv rt H2 m4 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm4) hInv2.1.2.2.2.2.2.1
  obtain ⟨⟨hQi', hTl', hSnd', hCmp'⟩, _⟩ := p1r_slots_of_liveCore hEnv2 hLh4 (by fperm hm4) hCore4
  have hInv2E : v2HeapInv H2 (bagAdd ed2.bag (bagAdd ex2 (bagAdd td2.bag (bagAdd hBag2 rest_i)))) :=
    v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv2
  have hm6' : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ((ext2.erase opsRaw).erase ctxRaw) ⋆
      ed2.mem (H2, (ext2.erase opsRaw).erase ctxRaw) envRaw ⋆
      (td2.mem (H2, (ext2.erase opsRaw).erase ctxRaw) stRaw rt 0#64 envRaw ⋆ Eq mH2)) m6 := by
    rw [sep_emp] at hm6; fperm hm6
  obtain ⟨F6, hCore6⟩ := gfNi_twoZone_to_sfEnvLiveCore
    (F := td2.mem (H2, (ext2.erase opsRaw).erase ctxRaw) stRaw rt 0#64 envRaw ⋆ Eq mH2)
    hEnv6 hInv2E hQi' hTl' hSnd' hCmp' hm6'
  exact ⟨lkenv', H2, F6, hNoRf', hCore6⟩

private theorem p1r_addDecl_noEqRefl
    (ro : RoState) (Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (hxb : EnvXFree Γ0)
    (hΨm : CodeSpecMono Ψ_ad) (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hM0 : v2ObsEnvPostMono Γ0)
    (hPresΓ0 : ∀ g a b xs m P E, m.inter ro.mem = ∅ → Γ0 g a b xs m P E →
      Γ0 g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hPresΨad : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_ad p a b xs m P E →
      Ψ_ad p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI dP : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {d : LkDecl} {lkenv : LkEnv} {H1 : LkHeapMap} {extCO : AllocMap}
    {ex_i hBag_i rest_i : Bag} {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData} {m3 : Mem 64}
    (hOpsNe : opsRaw ≠ 0#64) (hOpsAl8 : opsRaw.toNat % 8 = 0)
    (hni : ∀ lps np0 tys iu, d ≠ .inductDecl lps np0 tys iu)
    (hDeclNoRf : v2MiqDeclDeclaresEqRefl d = false)
    (hNoEq : lkenv.find? (lkStrName1 "Eq") = none ∧ lkenv.quotInit = false)
    (hNoRf : lkenv.find? (lkStrName2 "Eq" "refl") = none)
    (hGate : UnivV2Std3GateWpTop.LkDeclStd3GateOk H1 ed_i d)
    (hRef1 : LkEnvDataReflectsLkEnv H1 ed_i lkenv)
    (hMatch1 : qi_envMatches H1 ed_i lkenv)
    (hDecl1 : LiveDeclIn H1 dP d) (hrtD : 0 < rest_i dP)
    (hDisj3 : m3.inter ro.mem = ∅)
    (hRun3 : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest_i F_out H1 extCO ex_i hBag_i ed_i td_i 0#32 0#32 m3)
    (hHkM : ∀ {HA HB extA hB mH}, LkHeapLeOn (HeapReach HA (rcSupp hB)) HA HB →
      HookInv (HA, extA) hB mH → HookInv (HB, extA) hB mH)
    (hSafeChk : ∀ {restA : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA e eV → HeapReach HA (fun q => 0 < restA q) e →
      LiveLpsIn HA lp lpsV → HeapReach HA (fun q => 0 < restA q) lp →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' → QA (r, ()) m') →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hSafeES : ∀ {restA : Bag} {se oe : BitVec 64} {seV : LkExpr}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA se seV → HeapReach HA (fun q => 0 < restA q) se →
      (oe = 0#64 ∨ (∃ oeV, LiveExprIn HA oe oeV) ∧ HeapReach HA (fun q => 0 < restA q) oe) →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' → QA (r, ()) m') →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, se, oe, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hSafeIP : ∀ {restA : Bag} {ty : BitVec 64} {tyV : LkExpr}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i32]},
      LiveExprIn HA ty tyV → HeapReach HA (fun q => 0 < restA q) ty →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ res H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv restA F_out H' ext' ex' hB' ed' td' le errOut m' → QA (res, ()) m') →
      Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envRaw, safety, ty, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hSafeDE : ∀ {restA : Bag} {t s : BitVec 64} {tV sV : LkExpr}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i32]},
      LiveExprIn HA t tV → HeapReach HA (fun q => 0 < restA q) t →
      LiveExprIn HA s sV → HeapReach HA (fun q => 0 < restA q) s →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ res H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv restA F_out H' ext' ex' hB' ed' td' le errOut m' → QA (res, ()) m') →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envRaw, safety, t, s, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False)) :
    foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envRaw, dP, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 => rc = 0#32 → ∃ lkenv' H4 F4,
        lkenv'.find? (lkStrName2 "Eq" "refl") = none ∧ (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4)
      (fun _ _ _ _ => False) := by
  let addrs : LkTcCallbackAddrs :=
    ⟨pChk, pES, pIP, pDE, pAI, ctxRaw, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩
  have hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  let Roots : BitVec 64 → Prop := Eq dP
  have hRootsSub : ∀ q, Roots q → 0 < rest_i q := fun q hq => hq ▸ hrtD
  have hInv3 := gfNi_run_liveHeapInv hRun3
  have hLift : ∀ Q : Post [i32],
      foldFnEnv ro (fun p a b x mx Qx Xx => mx.inter ro.mem = ∅ → Ψ_ad p a b x mx Qx Xx)
        Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
        [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envRaw, dP, 1#32, opsRaw, ()) m3
        Q (fun _ _ _ _ => False) →
      foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
        [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envRaw, dP, 1#32, opsRaw, ()) m3
        Q (fun _ _ _ _ => False) := fun Q h0 =>
    v2Drv_foldFnEnv_post_mono ro Ψ_ad lkSfV2AdPostPreDeclHooks Γ0
      (fun g a b x mx P Q0 E hp hi => hM0 g a b x mx P Q0 E hi hp)
      "lk_env_add_decl" [i64, i64, i64, i64, i32, i64] [i32]
      (rt, 0#64, envRaw, dP, 1#32, opsRaw, ()) m3 _ Q (fun _ _ _ _ => False)
      (v2Drv_foldFnEnv_roDisj_lift hPresΓ0
        (fun p a b x mx P E hdm hx => hPresΨad p a b x mx P E hdm (hx hdm))
        lkSfV2AdPostPreDeclHooks p1r_preDeclHooks_wf "lk_env_add_decl"
        [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envRaw, dP, 1#32, opsRaw, ()) m3
        Q (fun _ _ _ _ => False) hDisj3 h0)
      fun _ _ hq => hq.2
  refine hLift _ ?_
  refine v2PreDeclHooks_has_addDecl_real ro
    (fun p a b x mx Qx Xx => mx.inter ro.mem = ∅ → Ψ_ad p a b x mx Qx Xx) hxb
    (fun p a b x mx Q1 Q2 h hi hd => hΨm p a b x mx Q1 Q2 (h hd) hi) hL1
    (S_quot := fun _ _ _ _ => False) (fun _ _ _ _ _ _ h _ => False.elim h)
    (fun _ _ _ _ h => False.elim h) _ m3 _ (fun _ _ _ _ => False) ?_
  cases d with
  | inductDecl lps np0 tys iu => exact absurd rfl (hni lps np0 tys iu)
  | opaqueDecl _ => exact False.elim hGate
  | mutualDefnDecl _ => exact False.elim hGate
  | quotDecl =>
    obtain ⟨⟨_, hIvE, _⟩, _⟩ := hGate
    have hf := hRef1 _ _ hIvE; rw [hNoEq.1] at hf; cases hf
  | axDecl av =>
    have hneRf : av.toConstantVal.name ≠ lkStrName2 "Eq" "refl" := fun hEq => by
      simp only [v2MiqDeclDeclaresEqRefl] at hDeclNoRf; rw [hEq] at hDeclNoRf
      have ht : v2All5ZeroHypNameEq (lkStrName2 "Eq" "refl") (lkStrName2 "Eq" "refl") = true := by
        t_kernel_rfl
      rw [ht] at hDeclNoRf; cases hDeclNoRf
    rcases hDecl1 with ⟨vp, hc0, cvp, hc1, hcv⟩
    dsimp only [lkCWrapVoidSpec]; refine p1r_spec_to_lkCps ?_
    dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec]
    rw [ite_eq_right (not_or.mpr ⟨hRun3.1, not_or.mpr ⟨hRun3.2.2.2.2.1.1.1, hc0.1⟩⟩)]
    refine p1r_spec_to_lkCps (v2NonInd_liveCtor_objTag hInv3 hc0 (by decide) ?_)
    simp only [show (0#32 : BitVec 32) ≠ 4#32 by decide, hc0.2.1, Bool.false_eq_true, ↓reduceIte]
    refine p1r_spec_to_lkCps ?_; dsimp only [sfLeanAddAxiomGenRealSpec]
    rw [ite_eq_right (not_or.mpr ⟨hRun3.1, not_or.mpr ⟨hRun3.2.2.2.2.1.1.1,
      not_or.mpr ⟨hc0.1, by rw [hc0.2.1]; decide⟩⟩⟩)]
    refine p1r_spec_to_lkCps (v2NonInd_liveCtor_objTag hInv3 hc0 (by decide) ?_)
    rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
    refine p1r_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hInv3 hc0 0 (by simp) ?_)
    rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    refine p1r_spec_to_lkCps (v2NonInd_liveCtor_ctorGet0 hInv3 hc1 ?_)
    refine p1r_spec_to_lkCps (v2NonInd_liveCtor_scalarU8 hInv3 hc1 ?_)
    rw [hGate.1.1]; simp only [Bool.false_eq_true, ↓reduceIte,
      show ((0 : UInt8).toBitVec.setWidth 32) = 0#32 by decide]
    have hRvp : HeapReach H1 (fun q => 0 < rest_i q) vp :=
      TwoZoneReach.step (TwoZoneReach.root hrtD) (Or.inl ⟨0, [vp], [], hc0, List.mem_cons_self⟩)
    have hRcv : HeapReach H1 (fun q => 0 < rest_i q) cvp :=
      TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp], _, hc1, List.mem_cons_self⟩)
    have hRcvR : HeapReach H1 Roots cvp :=
      TwoZoneReach.step (TwoZoneReach.step (TwoZoneReach.root rfl)
        (Or.inl ⟨0, [vp], [], hc0, List.mem_cons_self⟩))
        (Or.inl ⟨0, [cvp], _, hc1, List.mem_cons_self⟩)
    refine p1r_expVoid_enter (p1r_checkConstantVal_slots ro Ψ_ad hnd hHkM hSafeChk hSafeES
      hOpsNe hOpsAl8 hAddrs hRootsSub hMatch1.1 hMatch1.2.1 hMatch1.2.2.1 hMatch1.2.2.2
      hcv hRcvR hRcv hRun3 (fun e _ he h0 => absurd h0 he)
      fun H5 ext5 ex5 hBag5 ed5 td5 err5 m5 hEd5 hle5 hRun5 hFresh => ?_)
    simp only [Bool.true_eq_false, ↓reduceIte]
    have hleR5 : LkHeapLeOn (HeapReach H1 (fun q => 0 < rest_i q)) H1 H5 :=
      hle5.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
    have hci0 : LiveCInfoIn H1 dP (.axInfo av) := ⟨vp, hc0, cvp, hc1, hcv⟩
    have hci5 : LiveCInfoIn H5 dP (.axInfo av) :=
      liveCInfoIn_mono_on hleR5 (heapClosed_reach _ _) (TwoZoneReach.root hrtD) hci0
    have hQi5 : ((ed5.qi &&& 1#32) != 0#32) = lkenv.quotInit := by
      rw [hEd5.2.2.2.2.2]; exact hMatch1.1
    have hTl5 : ed5.tl.toNat = lkenv.trustLevel := by rw [hEd5.2.2.2.1]; exact hMatch1.2.1
    refine p1r_spec_to_lkCps (v2NonInd_storeConst0_walk_wf (ci := .axInfo av) (Roots := Roots)
      (p1r_kmf_nil rt) hci0 rfl
      (p1r_wf_km_map (fun _ _ _ h => nomatch h)
        (gfNi_run_to_wf hAddrs hRootsSub hle5 hEd5.2.2.1 hQi5 hTl5 hMatch1.2.2.1
          hMatch1.2.2.2 hRun5))
      hFresh (fun e _ he _ h0 => absurd h0 he)
      (fun lkenv' m4 hDen' hAdd _ _ =>
        let ⟨H4d, F4d, hCore4d⟩ := p1r_den_to_sfEnvLiveCore hDen'
        ⟨lkenv', H4d, F4d, p1r_addConst_pres_noEqRefl hAdd hneRf hNoRf, hCore4d⟩)
      (gfNi_storeConst0_true (fun _ h => by cases h) hci5 (TwoZoneReach.root hrtD) hRun5))
  | defnDecl dv =>
    have hneRf : dv.toConstantVal.name ≠ lkStrName2 "Eq" "refl" := fun hEq => by
      simp only [v2MiqDeclDeclaresEqRefl] at hDeclNoRf; rw [hEq] at hDeclNoRf
      have ht : v2All5ZeroHypNameEq (lkStrName2 "Eq" "refl") (lkStrName2 "Eq" "refl") = true := by
        t_kernel_rfl
      rw [ht] at hDeclNoRf; cases hDeclNoRf
    rcases hDecl1 with ⟨vp, hc0, cvp, valp, hp, ap, hc1, hcv, hval, hhints, hall⟩
    dsimp only [lkCWrapVoidSpec]; refine p1r_spec_to_lkCps ?_
    dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec]
    rw [ite_eq_right (not_or.mpr ⟨hRun3.1, not_or.mpr ⟨hRun3.2.2.2.2.1.1.1, hc0.1⟩⟩)]
    refine p1r_spec_to_lkCps (v2NonInd_liveCtor_objTag hInv3 hc0 (by decide) ?_)
    simp only [show (1#32 : BitVec 32) ≠ 4#32 by decide, show (1#32 : BitVec 32) ≠ 0#32 by decide,
      hc0.2.1, Bool.false_eq_true, ↓reduceIte]
    refine p1r_spec_to_lkCps ?_; dsimp only [sfLeanAddDefnGenRealSpec]
    rw [ite_eq_right (not_or.mpr ⟨hRun3.1, not_or.mpr ⟨hRun3.2.2.2.2.1.1.1,
      not_or.mpr ⟨hc0.1, by rw [hc0.2.1]; decide⟩⟩⟩)]
    refine p1r_spec_to_lkCps (v2NonInd_liveCtor_objTag hInv3 hc0 (by decide) ?_)
    rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) ≠ 1#32)]
    refine p1r_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hInv3 hc0 0 (by simp) ?_)
    refine p1r_spec_to_lkCps (v2NonInd_liveCtor_ctorGet0 hInv3 hc1 ?_)
    refine p1r_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hInv3 hc1 1 (by simp) ?_)
    refine p1r_spec_to_lkCps (v2NonInd_liveCtor_scalarU8 hInv3 hc1 ?_)
    rw [hGate.1]; dsimp only
    rw [ite_eq_right (by decide :
      ¬ BitVec.setWidth 32 LkDefSafety.safeDef.toU8.toNat.toUInt8.toBitVec = 0#32),
      ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    have hRvp : HeapReach H1 (fun q => 0 < rest_i q) vp :=
      TwoZoneReach.step (TwoZoneReach.root hrtD) (Or.inl ⟨1, [vp], [], hc0, List.mem_cons_self⟩)
    have hRcv : HeapReach H1 (fun q => 0 < rest_i q) cvp :=
      TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, hp, ap], _, hc1, List.mem_cons_self⟩)
    have hRval : HeapReach H1 (fun q => 0 < rest_i q) valp :=
      TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, hp, ap], _, hc1,
        List.mem_cons_of_mem _ List.mem_cons_self⟩)
    have hRcvR : HeapReach H1 Roots cvp :=
      TwoZoneReach.step (TwoZoneReach.step (TwoZoneReach.root rfl)
        (Or.inl ⟨1, [vp], [], hc0, List.mem_cons_self⟩))
        (Or.inl ⟨0, [cvp, valp, hp, ap], _, hc1, List.mem_cons_self⟩)
    refine p1r_expVoid_enter (p1r_checkConstantVal_slots ro Ψ_ad hnd hHkM hSafeChk hSafeES
      hOpsNe hOpsAl8 hAddrs hRootsSub hMatch1.1 hMatch1.2.1 hMatch1.2.2.1 hMatch1.2.2.2
      hcv hRcvR hRcv hRun3 (fun e _ he h0 => absurd h0 he)
      fun H5 ext5 ex5 hBag5 ed5 td5 err5 m5 hEd5 hle5 hRun5 hFresh => ?_)
    simp only [Bool.true_eq_false, ↓reduceIte]
    have hleR5 : LkHeapLeOn (HeapReach H1 (fun q => 0 < rest_i q)) H1 H5 :=
      hle5.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
    have hcv5 := liveCValIn_mono_on hleR5 (heapClosed_reach _ _) hRcv hcv
    have hval5 := liveExprIn_mono_on hleR5 (heapClosed_reach _ _) hRval hval
    have hRcv5 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR5
      (fun _ hq => TwoZoneReach.root hq) cvp hRcv
    have hRval5 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR5
      (fun _ hq => TwoZoneReach.root hq) valp hRval
    refine p1r_expVoid_enter (p1r_checkValHasType_slots ro Ψ_ad hnd hHkM hSafeChk hSafeDE
      hOpsNe hcv5 hRcv5 hval5 hRval5 hRun5 (fun e _ he h0 => absurd h0 he)
      fun H6 ext6 ex6 hBag6 ed6 td6 err6 m6 hEd6 hle6 hRun6 => ?_)
    simp only [Bool.true_eq_false, ↓reduceIte]
    have hEd56 : ed6.bag = ed_i.bag ∧ ed6.es = ed_i.es ∧ ed6.slots = ed_i.slots ∧
        ed6.tl = ed_i.tl ∧ ed6.ver = ed_i.ver ∧ (ed6.qi &&& 1#32) = (ed_i.qi &&& 1#32) :=
      ⟨hEd6.1.trans hEd5.1, hEd6.2.1.trans hEd5.2.1, hEd6.2.2.1.trans hEd5.2.2.1,
       hEd6.2.2.2.1.trans hEd5.2.2.2.1, hEd6.2.2.2.2.1.trans hEd5.2.2.2.2.1,
       hEd6.2.2.2.2.2.trans hEd5.2.2.2.2.2⟩
    have hle06 := gfNi_le_trans hle5 (hEd5.1 ▸ hle6)
    have hleR6 : LkHeapLeOn (HeapReach H1 (fun q => 0 < rest_i q)) H1 H6 :=
      hle06.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
    have hci0 : LiveCInfoIn H1 dP (.defnInfo dv) :=
      ⟨vp, hc0, cvp, valp, hp, ap, hc1, hcv, hval, hhints, hall⟩
    have hci6 : LiveCInfoIn H6 dP (.defnInfo dv) :=
      liveCInfoIn_mono_on hleR6 (heapClosed_reach _ _) (TwoZoneReach.root hrtD) hci0
    have hQi6 : ((ed6.qi &&& 1#32) != 0#32) = lkenv.quotInit := by
      rw [hEd56.2.2.2.2.2]; exact hMatch1.1
    have hTl6 : ed6.tl.toNat = lkenv.trustLevel := by rw [hEd56.2.2.2.1]; exact hMatch1.2.1
    refine p1r_spec_to_lkCps (v2NonInd_storeConst0_walk_wf (ci := .defnInfo dv) (Roots := Roots)
      (p1r_kmf_nil rt) hci0 rfl
      (p1r_wf_km_map (fun _ _ _ h => nomatch h)
        (gfNi_run_to_wf hAddrs hRootsSub hle06 hEd56.2.2.1 hQi6 hTl6 hMatch1.2.2.1
          hMatch1.2.2.2 hRun6))
      hFresh (fun e _ he _ h0 => absurd h0 he)
      (fun lkenv' m4 hDen' hAdd _ _ =>
        let ⟨H4d, F4d, hCore4d⟩ := p1r_den_to_sfEnvLiveCore hDen'
        ⟨lkenv', H4d, F4d, p1r_addConst_pres_noEqRefl hAdd hneRf hNoRf, hCore4d⟩)
      (gfNi_storeConst0_true (fun _ h => by cases h) hci6 (TwoZoneReach.root hrtD) hRun6))
  | thmDecl tv =>
    have hneRf : tv.toConstantVal.name ≠ lkStrName2 "Eq" "refl" := fun hEq => by
      simp only [v2MiqDeclDeclaresEqRefl] at hDeclNoRf; rw [hEq] at hDeclNoRf
      have ht : v2All5ZeroHypNameEq (lkStrName2 "Eq" "refl") (lkStrName2 "Eq" "refl") = true := by
        t_kernel_rfl
      rw [ht] at hDeclNoRf; cases hDeclNoRf
    rcases hDecl1 with ⟨vp, hc0, cvp, valp, ap, hc1, hcv, hval, hall⟩
    obtain ⟨np0, lp0, tp0, hcvC0, hnm0, hlps0, hty0⟩ := hcv
    have hcv0 : tv.toConstantVal.Realizes H1 LkPersistMap.empty cvp :=
      ⟨np0, lp0, tp0, hcvC0, hnm0, hlps0, hty0⟩
    dsimp only [lkCWrapVoidSpec]; refine p1r_spec_to_lkCps ?_
    dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec]
    rw [ite_eq_right (not_or.mpr ⟨hRun3.1, not_or.mpr ⟨hRun3.2.2.2.2.1.1.1, hc0.1⟩⟩)]
    refine p1r_spec_to_lkCps (v2NonInd_liveCtor_objTag hInv3 hc0 (by decide) ?_)
    simp only [show (2#32 : BitVec 32) ≠ 4#32 by decide, show (2#32 : BitVec 32) ≠ 0#32 by decide,
      show (2#32 : BitVec 32) ≠ 1#32 by decide, hc0.2.1, Bool.false_eq_true, ↓reduceIte]
    refine p1r_spec_to_lkCps ?_; dsimp only [sfLeanAddThmGenRealSpec]
    rw [ite_eq_right (not_or.mpr ⟨hRun3.1, not_or.mpr ⟨hRun3.2.2.2.2.1.1.1,
      not_or.mpr ⟨hc0.1, by rw [hc0.2.1]; decide⟩⟩⟩)]
    refine p1r_spec_to_lkCps (v2NonInd_liveCtor_objTag hInv3 hc0 (by decide) ?_)
    rw [ite_eq_right (by decide : ¬ (2#32 : BitVec 32) ≠ 2#32)]
    refine p1r_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hInv3 hc0 0 (by simp) ?_)
    rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32), ite_eq_right hOpsNe]
    obtain ⟨Rops0, hmOps0, _⟩ := gfNi_run_ops_cells hRun3
    refine ⟨pIP, _, by unfold lkAddDeclTcOpsMem at hmOps0; fperm hmOps0, ?_⟩
    by_cases hip0 : pIP = 0#64
    · rw [ite_eq_left hip0]; intro h0; cases h0
    rw [ite_eq_right hip0]
    refine p1r_spec_to_lkCps (v2NonInd_liveCtor_ctorGet0 hInv3 hc1 ?_)
    refine p1r_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hInv3 hcvC0 2 (by simp) ?_)
    refine p1r_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hInv3 hc1 1 (by simp) ?_)
    have hRvp : HeapReach H1 (fun q => 0 < rest_i q) vp :=
      TwoZoneReach.step (TwoZoneReach.root hrtD) (Or.inl ⟨2, [vp], [], hc0, List.mem_cons_self⟩)
    have hRcv : HeapReach H1 (fun q => 0 < rest_i q) cvp :=
      TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, ap], [], hc1, List.mem_cons_self⟩)
    have hRval : HeapReach H1 (fun q => 0 < rest_i q) valp :=
      TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, ap], [], hc1,
        List.mem_cons_of_mem _ List.mem_cons_self⟩)
    have hRtp0 : HeapReach H1 (fun q => 0 < rest_i q) tp0 :=
      TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp0, tp0], [], hcvC0,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
    have hRcvR : HeapReach H1 Roots cvp :=
      TwoZoneReach.step (TwoZoneReach.step (TwoZoneReach.root rfl)
        (Or.inl ⟨2, [vp], [], hc0, List.mem_cons_self⟩))
        (Or.inl ⟨0, [cvp, valp, ap], [], hc1, List.mem_cons_self⟩)
    refine p1r_expVoid_enter (p1r_checkConstantVal_slots ro Ψ_ad hnd hHkM hSafeChk hSafeES
      hOpsNe hOpsAl8 hAddrs hRootsSub hMatch1.1 hMatch1.2.1 hMatch1.2.2.1 hMatch1.2.2.2
      hcv0 hRcvR hRcv hRun3 (fun e _ he h0 => absurd h0 he)
      fun H5 ext5 ex5 hBag5 ed5 td5 err5 m5 hEd5 hle5 hRun5 hFresh => ?_)
    simp only [Bool.true_eq_false, ↓reduceIte]
    have hleR5 : LkHeapLeOn (HeapReach H1 (fun q => 0 < rest_i q)) H1 H5 :=
      hle5.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
    have hty5 := liveExprIn_mono_on hleR5 (heapClosed_reach _ _) hRtp0 hty0
    have hRtp5 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR5
      (fun _ hq => TwoZoneReach.root hq) tp0 hRtp0
    obtain ⟨Rops5, hmOps5, hSet5⟩ := gfNi_run_ops_cells hRun5
    refine p1r_expBool_enter ⟨pIP, ctxRaw, err5, _,
      by unfold lkAddDeclTcOpsMem at hmOps5; fperm hmOps5, fun mw5 hmw5 => ?_⟩
    have hRun5w := hSet5 mw5 0#32 (by unfold lkAddDeclTcOpsMem; fperm hmw5)
    intro _
    refine hSafeIP hty5 hRtp5 hRun5w
      fun ipRes H5b ext5b ex5b hBag5b ed5b td5b err5b m5b hEd5b hle5b hRun5b => ?_
    obtain ⟨Rops5b, hmOps5b, _⟩ := gfNi_run_ops_cells hRun5b
    refine ⟨err5b, _, by unfold lkAddDeclTcOpsMem at hmOps5b; fperm hmOps5b, ?_⟩
    by_cases herr5b : err5b ≠ 0#32
    · rw [ite_eq_left herr5b]; simp only [↓reduceIte]; intro h0; exact absurd h0 herr5b
    rw [ite_eq_right herr5b]; simp only [Bool.true_eq_false, ↓reduceIte]
    by_cases hip : ipRes ≠ 0#32
    · rw [decide_eq_true hip]; simp only [Bool.true_eq_false, ↓reduceIte]
      have hEd05b : ed5b.bag = ed_i.bag ∧ ed5b.es = ed_i.es ∧ ed5b.slots = ed_i.slots ∧
          ed5b.tl = ed_i.tl ∧ ed5b.ver = ed_i.ver ∧ (ed5b.qi &&& 1#32) = (ed_i.qi &&& 1#32) :=
        ⟨hEd5b.1.trans hEd5.1, hEd5b.2.1.trans hEd5.2.1, hEd5b.2.2.1.trans hEd5.2.2.1,
         hEd5b.2.2.2.1.trans hEd5.2.2.2.1, hEd5b.2.2.2.2.1.trans hEd5.2.2.2.2.1,
         hEd5b.2.2.2.2.2.trans hEd5.2.2.2.2.2⟩
      have hle05b : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed_i.bag rest_i))) H1 H5b :=
        gfNi_le_trans hle5 (hEd5.1 ▸ hle5b)
      have hleR5b : LkHeapLeOn (HeapReach H1 (fun q => 0 < rest_i q)) H1 H5b :=
        hle05b.anti fun _ => heapReach_mono_roots fun q hq => by
          dsimp only [rcSupp, bagAdd]; omega
      have hcv5b := liveCValIn_mono_on hleR5b (heapClosed_reach _ _) hRcv hcv0
      have hval5b := liveExprIn_mono_on hleR5b (heapClosed_reach _ _) hRval hval
      have hRcv5b := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR5b
        (fun _ hq => TwoZoneReach.root hq) cvp hRcv
      have hRval5b := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR5b
        (fun _ hq => TwoZoneReach.root hq) valp hRval
      refine p1r_expVoid_enter (p1r_checkValHasType_slots ro Ψ_ad hnd hHkM hSafeChk hSafeDE
        hOpsNe hcv5b hRcv5b hval5b hRval5b hRun5b (fun e _ he h0 => absurd h0 he)
        fun H6 ext6 ex6 hBag6 ed6 td6 err6 m6 hEd6 hle6 hRun6 => ?_)
      simp only [Bool.true_eq_false, ↓reduceIte]
      have hEd06 : ed6.bag = ed_i.bag ∧ ed6.es = ed_i.es ∧ ed6.slots = ed_i.slots ∧
          ed6.tl = ed_i.tl ∧ ed6.ver = ed_i.ver ∧ (ed6.qi &&& 1#32) = (ed_i.qi &&& 1#32) :=
        ⟨hEd6.1.trans hEd05b.1, hEd6.2.1.trans hEd05b.2.1, hEd6.2.2.1.trans hEd05b.2.2.1,
         hEd6.2.2.2.1.trans hEd05b.2.2.2.1, hEd6.2.2.2.2.1.trans hEd05b.2.2.2.2.1,
         hEd6.2.2.2.2.2.trans hEd05b.2.2.2.2.2⟩
      have hle06 := gfNi_le_trans hle05b (hEd05b.1 ▸ hle6)
      have hleR6 : LkHeapLeOn (HeapReach H1 (fun q => 0 < rest_i q)) H1 H6 :=
        hle06.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
      have hci0 : LiveCInfoIn H1 dP (.thmInfo tv) :=
        ⟨vp, hc0, cvp, valp, ap, hc1, hcv0, hval, hall⟩
      have hci6 : LiveCInfoIn H6 dP (.thmInfo tv) :=
        liveCInfoIn_mono_on hleR6 (heapClosed_reach _ _) (TwoZoneReach.root hrtD) hci0
      have hQi6 : ((ed6.qi &&& 1#32) != 0#32) = lkenv.quotInit := by
        rw [hEd06.2.2.2.2.2]; exact hMatch1.1
      have hTl6 : ed6.tl.toNat = lkenv.trustLevel := by rw [hEd06.2.2.2.1]; exact hMatch1.2.1
      refine p1r_spec_to_lkCps (v2NonInd_storeConst0_walk_wf (ci := .thmInfo tv) (Roots := Roots)
        (p1r_kmf_nil rt) hci0 rfl
        (p1r_wf_km_map (fun _ _ _ h => nomatch h)
          (gfNi_run_to_wf hAddrs hRootsSub hle06 hEd06.2.2.1 hQi6 hTl6 hMatch1.2.2.1
            hMatch1.2.2.2 hRun6))
        hFresh (fun e _ he _ h0 => absurd h0 he)
        (fun lkenv' m4 hDen' hAdd _ _ =>
          let ⟨H4d, F4d, hCore4d⟩ := p1r_den_to_sfEnvLiveCore hDen'
          ⟨lkenv', H4d, F4d, p1r_addConst_pres_noEqRefl hAdd hneRf hNoRf, hCore4d⟩)
        (gfNi_storeConst0_true (fun _ h => by cases h) hci6 (TwoZoneReach.root hrtD) hRun6))
    · rw [decide_eq_false hip]; simp only [↓reduceIte]; intro h0; exact absurd h0 (by decide)

/-! ## 3. Public Phase-1 `"Eq.refl"` Absence Observer & Transfer Lemma -/

public section

/-- Transfers `lkenv_d.find? "Eq.refl" = none` across any two `SfEnvLiveCore` views of the same
memory `m` (with `v2AlignEnvInv` + `LkLiveHeapInv` witness)! -/
theorem v2Miq_liveCore_noEqRefl_transfer {rt envRaw : BitVec 64} {lkenv lkenv_d : LkEnv}
    {H H_s H_d : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData}
    {R F_s F_d : Mem 64 → Prop} {m : Mem 64}
    (hEnv : v2AlignEnvInv (H, ext) envRaw ed) (hInv : LkLiveHeapInv rt H m)
    (hmEd : (ed.mem (H, ext) envRaw ⋆ R) m)
    (hCore : (SfEnvLiveCore rt H_s envRaw lkenv ⋆ F_s) m)
    (hCoreD : (SfEnvLiveCore rt H_d envRaw lkenv_d ⋆ F_d) m)
    (hNoRfD : lkenv_d.find? (lkStrName2 "Eq" "refl") = none) :
    lkenv.find? (lkStrName2 "Eq" "refl") = none := by
  obtain ⟨⟨_, _, hSnd, hCmp⟩, _⟩ := p1r_slots_of_liveCore hEnv hInv hmEd hCore
  obtain ⟨_, hRefD⟩ := p1r_slots_of_liveCore hEnv hInv hmEd hCoreD
  cases hf : lkenv.find? (lkStrName2 "Eq" "refl") with
  | none => rfl
  | some ci =>
    obtain ⟨ent, hent, hu, hnm, _, hci⟩ := hCmp _ _ hf
    have hcn : ci.name = lkStrName2 "Eq" "refl" := by
      obtain ⟨nm0, ci0, hnm0, _, hci0, hcn0, _⟩ := hSnd ent hent hu
      have e1 := v2ObsWire_liveHeapInv_name_det hInv hInv hnm hnm0
      have e2 := v2ObsWire_liveHeapInv_cinfo_det hInv hInv hci hci0
      rw [e2, hcn0, ← e1]
    have hfd := hRefD _ _ ⟨ent, hent, hu, hnm, hci, hcn⟩
    rw [hNoRfD] at hfd; cases hfd

/-- **Phase-1 Non-Inductive `"Eq.refl"` Absence Observer (`v2Miq_checkDeclHooks_nonInd_noEqRefl`)**:
proves on compiled LIVE Kissat Mode-V `lk_sf_v2_check_decl_hooks` (ZERO TC soundness, ZERO `hTc4`!)
that across ANY non-inductive `d` with `v2MiqDeclDeclaresEqRefl d = false`, starting from
`lkenv.find? "Eq" = none ∧ lkenv.quotInit = false` and `lkenv.find? "Eq.refl" = none`, if
`rc = 0#32`, the resulting live environment still satisfies `lkenv'.find? "Eq.refl" = none`! -/
theorem v2Miq_checkDeclHooks_nonInd_noEqRefl
    {semL2 semL2Plain : Env → Env} {stepCost minFloor maxB stepCostP minFloorP maxBP : Nat}
    {semAt semAtP : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_inner Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64]))
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec)
    (hΨAdM : v2ObsCodeSpecMono Ψ_ad) (hΨAdA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (hPresΓ0 : ∀ g a b xs m P E, m.inter ro.mem = ∅ → Γ0 g a b xs m P E →
      Γ0 g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hPresΨad : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_ad p a b xs m P E →
      Ψ_ad p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b)) (hΨM1 : ∀ p a b, SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    {pCb pExec nbTbl : BitVec 64} {mTbl : Mem 64}
    (hTbl : SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧ ∃ Rro, (Eq mTbl ⋆ Rro) ro.mem)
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
    (hCb0 : pCb ≠ 0#64)
    (hCb : ∀ xs m Q X,
      (m.inter ro.mem = ∅ →
        sfV2AccelCbEnv ro Ψ_inner (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro)
          "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X) →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hAdRo : ∀ {pChk pES pIP pDE pAI : BitVec 64},
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      ∀ {g as bs p xs m Q X},
        ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
         (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
        sfV2AdTcEnv ro Ψ_tc semL2
          (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
          g as bs xs m Q (fun _ _ _ _ => False) →
        Ψ_ad p as bs xs m Q X)
    (hAdOps : ∃ pChk pES pIP pDE pAI, lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    {rt blk envRaw stRaw dP pins np rsl ev csH : BitVec 64} {blkCap pinCap : Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {d : LkDecl}
    {lkenv : LkEnv} {H_i H_s : LkHeapMap} {ext_i ext_out : AllocMap}
    {ex_i hBag_i rest_i : Bag} {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData}
    {F_s : Mem 64 → Prop} {mOut_i mH_i m_i : Mem 64}
    (hni : ∀ lps np0 tys iu, d ≠ .inductDecl lps np0 tys iu)
    (hDeclNoRf : v2MiqDeclDeclaresEqRefl d = false)
    (hNoEq : lkenv.find? (lkStrName1 "Eq") = none ∧ lkenv.quotInit = false)
    (hNoRf : lkenv.find? (lkStrName2 "Eq" "refl") = none)
    (hrt : rt ≠ 0#64) (hne : dP ≠ 0#64) (hld : LiveDeclIn H_i dP d) (hrtD : 0 < rest_i dP)
    (hE : v2AlignEnvInv (H_i, ext_i) envRaw ed_i)
    (hT : v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i)
    (hI : v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i)))))
    (hCl : LkMpzAllocClosedOn H_i (rcSupp rest_i))
    (hBlk : v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out
      mOut_i (H_i, ext_i) hBag_i mH_i)
    (hSp : v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i))
    (hDisj_i : m_i.inter ro.mem = ∅)
    (hCore : (SfEnvLiveCore rt H_s envRaw lkenv ⋆ F_s) m_i)
    (hm : (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
      ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i) :
    sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0
      (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
      (fun (rc, ()) m_j => rc = 0#32 →
        ∃ (lkenv' : LkEnv) (H_j : LkHeapMap) (F_j : Mem 64 → Prop),
          lkenv'.find? (lkStrName2 "Eq" "refl") = none ∧
          (SfEnvLiveCore rt H_j envRaw lkenv' ⋆ F_j) m_j)
      (fun _ _ _ _ => False) := by
  let ΓpreDH := foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks
  have hΨm : CodeSpecMono Ψ_ad := fun p as bs xs mx Q1 Q2 h hi =>
    hΨAdM p as bs xs mx Q1 Q2 _ _ h hi (fun _ _ _ _ hx => hx)
  have hConjDH : v2ObsEnvConj ΓpreDH :=
    v2PreDeclHooks_conj ro hΨAdM hΨAdA hM0 (v2Obs_envXFree_to_xMono hxb) hA0
  have hPresPreDH : ∀ g a b xs m P E, m.inter ro.mem = ∅ → ΓpreDH g a b xs m P E →
      ΓpreDH g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E :=
    v2Drv_foldFnEnv_roDisj_lift hPresΓ0 hPresΨad lkSfV2AdPostPreDeclHooks p1r_preDeclHooks_wf
  have hMonoPreDH : ∀ g a b xs m P Q E, ΓpreDH g a b xs m P E → (∀ r m', P r m' → Q r m') →
      ΓpreDH g a b xs m Q E :=
    v2Drv_foldFnEnv_post_mono ro Ψ_ad lkSfV2AdPostPreDeclHooks Γ0
      (fun g a b x mx P Q E hp hi => hM0 g a b x mx P Q E hi hp)
  have hFoldL1 : ∀ {g as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod ro).Has g S → g ∉ lkSfV2AdPostPreDeclHooks.map Fn.name →
      ΓpreDH.Has g S := fun h hnin xs m Q X hs => by
    dsimp only [ΓpreDH]; rw [foldFnEnv_eq_of_not_mem hnin]
    exact hxb _ _ _ _ _ _ _ _ (hL1Ro _ _ _ xs m Q X (h xs m Q X hs))
  have hGdPre : ΓpreDH.Has "lk_sf_v2_decl_depth_no_mdata"
      (lkSfV2RoDisjSpec ro.mem v2DeclDepthNoMDataSpec) :=
    v2Drv_has_roDisj_of_pres hPresPreDH hMonoPreDH fun xs m Q X hs => by
      dsimp only [ΓpreDH]
      rw [foldFnEnv_eq_of_not_mem (by decide :
        "lk_sf_v2_decl_depth_no_mdata" ∉ lkSfV2AdPostPreDeclHooks.map Fn.name)]
      exact hxb _ _ _ _ _ _ _ _ (hGd xs m Q X hs)
  have hS3Pre : ΓpreDH.Has "lk_sf_v2_check_std3_decl"
      (lkSfV2RoDisjSpec ro.mem v2CheckStd3DeclSoundSpec) :=
    v2Drv_has_roDisj_of_pres hPresPreDH hMonoPreDH
      (p1r_preDeclHooks_has_std3_sound ro Ψ_ad hxb hL1Ro hShortNm)
  have hMalPre : ΓpreDH.Has "c0_mheap_malloc" (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) :=
    v2Drv_has_roDisj_of_pres hPresPreDH hMonoPreDH
      (hFoldL1 (sfCanonΓL1_has_mheap_malloc ro hnd) (by decide))
  have hFreePre : ΓpreDH.Has "c0_mheap_free" c0MheapFreeSpec :=
    hFoldL1 (sfCanonΓL1_has_mheap_free ro hnd) (by decide)
  have hAdSafePre : ΓpreDH.Has "lk_env_add_decl" (v2EnvAddDeclNonIndSpec Ψ_ad) :=
    UnivV2LoopAlignPostLeavesNonInd.v2AdPost_has_env_add_decl_v2 ro Ψ_ad hxb hL1
  let S_ad : Spec [i64, i64, i64, i64, i32, i64] [i32] := fun xs m Q _ =>
    ΓpreDH "lk_env_add_decl" [i64, i64, i64, i64, i32, i64] [i32] xs m Q (fun _ _ _ _ => False)
  have hAdM : SpecMono S_ad := fun xs m Q1 Q2 _ _ h hi =>
    UnivV2CapstoneSoundStepBase.v2PreDeclHooks_postMono ro Ψ_ad hM0 _ _ _ xs m Q1 Q2 _ hi h
  have hAdHas : ΓpreDH.Has "lk_env_add_decl" S_ad := fun xs m Q X hs =>
    foldFnEnv_xFree ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks _ _ _ _ _ _ _ X hs
  refine sfV2CapstoneDeclOutSpec_of_preDeclHooks ro Ψ_ad hxb
    (lk_sf_v2_check_decl_hooks_wp ro ΓpreDH Ψ_ad
      (lkSfV2RoDisjSpec_mono ro.mem v2DeclDepthNoMDataSpec_mono)
      (lkSfV2RoDisjSpec_mono ro.mem v2CheckStd3DeclSoundSpec_mono)
      (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2) c0MheapFreeSpec_mono_d2 hAdM
      hGdPre hS3Pre hMalPre hFreePre hAdHas _ m_i _ _ ?_)
  have hInv_i : LkLiveHeapInv rt H_i m_i :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm) hI.1.2.2.2.2.2.1
  obtain ⟨hMatch_i, hRef_i⟩ := p1r_slots_of_liveCore hE hInv_i (by fperm hm) hCore
  dsimp only [lkSfV2CheckDeclHooksSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrt, hT.1.1⟩)]
  obtain ⟨R0, hmR0⟩ := p1r_hmCells0_of_tz hm
  refine ⟨envRaw, 0#64, R0, by rw [ite_eq_right hE.1.1]; exact hmR0, ?_⟩
  rw [ite_eq_right (not_or.mpr ⟨hE.1.1, not_or.mpr ⟨hne, by decide⟩⟩)]
  refine ⟨hDisj_i, ?_⟩
  dsimp only [v2DeclDepthNoMDataSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrt, not_or.mpr ⟨hne, by decide⟩⟩)]
  have hClD : LkMpzAllocClosedOn H_i (Eq dP) :=
    p1r_mpzClosed_anti (fun q hq => by subst hq; exact hrtD) hCl
  refine ⟨H_i, ext_i, bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i))), d,
    ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i,
    hI, hld, hClD, by fperm hm, fun gd m0a _ _ hm0a hDisj0a => ?_⟩
  by_cases hgd2 : gd = 2#32; · rw [ite_eq_left hgd2]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hgd2]
  by_cases hgd0 : gd = 0#32; · rw [ite_eq_left hgd0]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hgd0]
  refine ⟨hDisj0a, ?_⟩
  dsimp only [v2CheckStd3DeclSoundSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrt, not_or.mpr ⟨hE.1.1, hne⟩⟩)]
  let restS3 := bagAdd ex_i (bagAdd td_i.bag (bagAdd hBag_i rest_i))
  have hInvS3 : v2HeapInv H_i (bagAdd ed_i.bag restS3) :=
    v2HeapInv_weaken (fun q => by dsimp only [restS3, bagAdd]; omega) hI
  have hFrS3 : LkExtFramed ext_i (ed_i.mem (H_i, ext_i) envRaw ⋆
      (td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i)) :=
    fun q c hqc mx hmx => v2ExtFramed_of_split (H := H_i) (rt := rt) (pool := 0#64) hSp q c hqc mx
      (by fperm hmx)
  refine ⟨H_i, ext_i, restS3, ed_i, d, td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i,
    hE, hld, hInvS3, hFrS3, fun _ => hClD, by fperm hm0a,
    fun s3 H1 m0b hS3Rc _ _ hGate1 hleS3 hEnv1 hInvS3' hm0b hDisj0b => ?_⟩
  by_cases hs3_2 : s3 = 2#32; · rw [ite_eq_left hs3_2]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hs3_2]
  by_cases hs3_0 : s3 = 0#32; · rw [ite_eq_left hs3_0]; intro h; exact absurd h (by decide)
  rw [ite_eq_right hs3_0]
  have hs3_1 : s3 = 1#32 := hS3Rc.elim (fun h => absurd h hs3_0)
    (fun h => h.elim id (fun h => absurd h hs3_2))
  have hGate := hGate1 hs3_1
  have hleEd1 : LkHeapLeOn (HeapReach H_i (rcSupp ed_i.bag)) H_i H1 := hleS3.anti fun _ =>
    heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  have hleRest1 : LkHeapLeOn (HeapReach H_i (rcSupp rest_i)) H_i H1 := hleS3.anti fun _ =>
    heapReach_mono_roots fun q hq => by dsimp only [rcSupp, restS3, bagAdd] at hq ⊢; omega
  have hleH1 : LkHeapLeOn (HeapReach H_i (rcSupp hBag_i)) H_i H1 := hleS3.anti fun _ =>
    heapReach_mono_roots fun q hq => by dsimp only [rcSupp, restS3, bagAdd] at hq ⊢; omega
  have hleTd1 : LkHeapLeOn (HeapReach H_i (rcSupp td_i.bag)) H_i H1 := hleS3.anti fun _ =>
    heapReach_mono_roots fun q hq => by dsimp only [rcSupp, restS3, bagAdd] at hq ⊢; omega
  have hTc1 : v2AlignTcInv (H1, ext_i) stRaw envRaw td_i := dl_alignTc_heap_mono hleTd1 hT
  have hBlk1 := dl_mvBlkMem_mono hleH1 (fun _ _ _ h => h) hBlk
  have hInv1 :
      v2HeapInv H1 (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i)))) :=
    v2HeapInv_weaken (fun q => by dsimp only [restS3, bagAdd]; omega) hInvS3'
  have hDecl1 : LiveDeclIn H1 dP d :=
    liveDeclIn_mono_on hleRest1 (heapClosed_reach _ _) (TwoZoneReach.root hrtD) hld
  have hMatch1 : qi_envMatches H1 ed_i lkenv := qi_envMatches_mono_on hleEd1 hMatch_i
  have hRef1 : LkEnvDataReflectsLkEnv H1 ed_i lkenv :=
    p1r_reflects_mono hInv1.1.1 hleEd1
      (fun s hs hu => let ⟨nm, ci, hn, _, hc, hcn, _⟩ := hMatch_i.2.2.1 s hs hu
        ⟨nm, ci, hn, hc, hcn⟩) hRef_i
  -- Reject `.inductDecl`, `.opaqueDecl`, `.mutualDefnDecl`, and `.quotDecl` (since `Eq` absent)!
  have hSupD : UnivAddDeclIndWp.SfSupportedDecl d := by
    cases d with
    | inductDecl lps np0 tys iu => exact absurd rfl (hni lps np0 tys iu)
    | opaqueDecl _ => exact False.elim hGate
    | mutualDefnDecl _ => exact False.elim hGate
    | quotDecl =>
      obtain ⟨⟨_, hIvE, _⟩, _⟩ := hGate
      have hf := hRef1 _ _ hIvE; rw [hNoEq.1] at hf; cases hf
    | axDecl _ => trivial
    | defnDecl _ => trivial
    | thmDecl _ => trivial
  have hm0b' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext_i ⋆
      ed_i.mem (H1, ext_i) envRaw ⋆ td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m0b := by
    have h1 := sep_mono (P := td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw)
      (fun _ hx => lkDecodeTcStateData_preserve_on (stA := (H_i, ext_i)) (stB := (H1, ext_i)) hx
        fun _ _ _ _ h => h) (by fperm hm0b)
    fperm h1
  refine ⟨hDisj0b, lkTwoZoneExt_malloc_buf (by fperm hm0b') fun ctxRaw m1 hresC hDisj1 => ?_⟩
  rcases hresC with ⟨rfl, _⟩ | ⟨cCap, hCtxNe, _, hc40, _, _, _, hcFit, hCtxNone, _, hm1⟩
  · dsimp only; rw [ite_eq_left rfl]; intro h; exact absurd h (by decide)
  dsimp only; rw [ite_eq_right hCtxNe]; rw [show (40#64 : BitVec 64).toNat = 40 from rfl] at hc40
  let extC := ext_i.insert ctxRaw cCap
  refine ⟨hDisj1, lkTwoZoneExt_malloc_buf (by fperm hm1) fun opsRaw m2 hresO hDisj2 => ?_⟩
  rcases hresO with ⟨rfl, hm2⟩ | ⟨oCap, hOpsNe, hOpsAl16, ho56, _, _, _, hoFit, hOpsNone, _, hm2⟩
  · dsimp only; rw [ite_eq_left rfl]
    have hEraseC : extC.erase ctxRaw = ext_i := by
      funext q; by_cases hq : q = ctxRaw <;> simp [extC, AllocMap.erase, hq, hCtxNone]
    have hFrFreeC : LkExtFramed ext_i (ed_i.mem (H1, ext_i) envRaw ⋆
        (td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i)) := fun q c hq mx hmx =>
      v2ExtFramed_of_split (H := H1) (rt := rt) (pool := 0#64) hSp q c hq mx (by fperm hmx)
    refine lkTwoZoneExt_free_buf (ext := extC) (cap := cCap) hCtxNe (by omega)
      (AllocMap.insert_self ext_i ctxRaw cCap) (by rw [hEraseC]; exact hFrFreeC)
      (by dsimp only [extC]; fperm hm2) fun _ _ h => absurd h (by decide)
  dsimp only; rw [ite_eq_right hOpsNe]; rw [show (56#64 : BitVec 64).toNat = 56 from rfl] at ho56
  have hOpsAl8 : opsRaw.toNat % 8 = 0 := by omega
  let extCO := extC.insert opsRaw oCap
  have hOps48 : opsRaw + 48#64 ≠ 0#64 := fun h => by
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, show (48#64 : BitVec 64).toNat = 48 from rfl,
      Nat.mod_eq_of_lt (by omega)] at h1; simp at h1
  obtain ⟨pChk, pES, pIP, pDE, pAI, hRoMatch⟩ := hAdOps
  have hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0 := fun hCase hg => hAdRo hRoMatch hCase hg
  obtain ⟨c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, o7, mRest2, hm2Eq, hRest2⟩ :=
    p1r_split_ctx_ops_m2 hc40 (Nat.le_of_lt hcFit) ho56 (Nat.le_of_lt hoFit) (by fperm hm2)
  refine ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, o7,
    Eq mRest2, hRoMatch, by fperm hm2Eq, fun m3 hm3Eq => ?_⟩
  have hDisj3 : m3.inter ro.mem = ∅ := p1r_write_ctx_ops_disj hDisj2 hm2Eq (by fperm hm3Eq)
  have hm3 : (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆ ed_i.mem (H1, ext_i) envRaw ⋆
      td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i ⋆
      region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) m3 := by
    have t := sep_mono_r (fun _ he => he ▸ hRest2) (by fperm hm3Eq :
      ((lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32) ⋆ Eq mRest2) m3)
    fperm t
  let HookInv : DecodeSt → Bag → Mem 64 → Prop := fun st hB mHx =>
    v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut_i
      st hB mHx ∧ st.2 ctxRaw = some cCap ∧ st.2 opsRaw = some oCap ∧
    (∀ q c, (q = stRaw ∨ q = envRaw) → ext_i q = some c → st.2 q = some c)
  let F_out : Mem 64 → Prop :=
    region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)
  have hKeepCO : ∀ q c, ext_i q = some c → extCO q = some c := fun q c hq => by
    have hne1 : q ≠ ctxRaw := fun he => by rw [he, hCtxNone] at hq; cases hq
    have h1 : extC q = some c := by dsimp only [extC]; rw [AllocMap.insert_ne _ hne1]; exact hq
    have hne2 : q ≠ opsRaw := fun he => by
      dsimp only [extC] at h1; rw [he, hOpsNone] at h1; cases h1
    dsimp only [extCO]; rw [AllocMap.insert_ne _ hne2]; exact h1
  have hCtxE_CO : extCO ctxRaw = some cCap := by
    have hco : ctxRaw ≠ opsRaw := fun h => by
      have h1 : extC opsRaw = some cCap := by rw [← h]; exact AllocMap.insert_self ext_i ctxRaw cCap
      dsimp only [extC] at h1; rw [hOpsNone] at h1; cases h1
    dsimp only [extCO]; rw [AllocMap.insert_ne _ hco]; exact AllocMap.insert_self ext_i ctxRaw cCap
  have hOpsE_CO : extCO opsRaw = some oCap := AllocMap.insert_self extC opsRaw oCap
  have hEnvCO : v2AlignEnvInv (H1, extCO) envRaw ed_i :=
    ⟨UnivDeclStepTotalSafeBase.sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv1.1
      (lkDecodePreservesOn_of_heapLeOn (LkHeapLeOn.refl _ H1) fun q c _ h => hKeepCO q c h)
      hInv1.1.1,
     hEnv1.2⟩
  have hTcCO : v2AlignTcInv (H1, extCO) stRaw envRaw td_i :=
    ⟨sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc1.1
      (lkDecodePreservesOn_of_heapLeOn (LkHeapLeOn.refl _ H1) fun q c _ h => hKeepCO q c h),
     hTc1.2⟩
  have hSpCO : ∀ q c, extCO q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed_i.es ≠ 0#64 ∧ q = ed_i.es) ∨
      v2TcCacheBufs td_i q = some c ∨ q ∈ mH_i ∨ q = ctxRaw ∨ q = opsRaw ∨
      (∀ mF, F_out mF → q ∈ mF) := by
    intro q c hq
    by_cases hqo : q = opsRaw
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hqo))))))
    dsimp only [extCO] at hq; rw [AllocMap.insert_ne _ hqo] at hq
    by_cases hqc : q = ctxRaw; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hqc)))))
    dsimp only [extC] at hq; rw [AllocMap.insert_ne _ hqc] at hq
    rcases hSp q c hq with ⟨h0, _⟩ | rfl | rfl | ⟨hne', rfl⟩ | hT' | hF'
    · exact absurd rfl h0
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨hne', rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hT')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hF' mH_i rfl)))))
  have hm3' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆
      ed_i.mem (H1, extCO) envRaw ⋆ td_i.mem (H1, extCO) stRaw rt 0#64 envRaw ⋆ Eq mH_i ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_out) m3 := by
    have hE' := sep_mono (P := ed_i.mem (H1, ext_i) envRaw)
      (fun _ h => lkDecodeEnvData_preserve_on (stA := (H1, ext_i)) (stB := (H1, extCO)) h
        fun q _ tk _ hl => ⟨hKeepCO q tk hl.1, hl.2⟩) (by fperm hm3)
    have hT' := sep_mono (P := td_i.mem (H1, ext_i) stRaw rt 0#64 envRaw)
      (fun _ h => lkDecodeTcStateData_preserve_on (stA := (H1, ext_i)) (stB := (H1, extCO)) h
        fun q _ tk _ hl => ⟨hKeepCO q tk hl.1, hl.2⟩) (by fperm hE')
    dsimp only [F_out]; fperm hT'
  have hRun3 : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest_i F_out H1 extCO ex_i hBag_i ed_i td_i 0#32 0#32 m3 :=
    ⟨hrt, hCtxNe, hOpsNe, hOps48, hEnvCO, hTcCO, hInv1, mH_i,
     ⟨dl_mvBlkMem_mono (LkHeapLeOn.refl _ H1) (fun q c _ h => hKeepCO q c h) hBlk1,
      hCtxE_CO, hOpsE_CO, fun q c _ h => hKeepCO q c h⟩, hSpCO, hm3'⟩
  have hHookMono : ∀ {HA HB : LkHeapMap} {extA extB : AllocMap} {hB : Bag} {mHx : Mem 64},
      LkHeapLeOn (HeapReach HA (rcSupp (bagAdd hB bagEmpty))) HA HB →
      (∀ q c, (q ∈ mHx ∨ q = ctxRaw ∨ q = opsRaw ∨ q = stRaw ∨ q = envRaw) →
        extA q = some c → extB q = some c) →
      (∀ q c, q ∈ mHx → extB q = some c → extA q = some c) →
      HookInv (HA, extA) hB mHx → HookInv (HB, extB) hB mHx := by
    intro HA HB extA extB hB mHx hle hK _ ⟨hM, hC, hO, hSE⟩
    exact ⟨dl_mvBlkMem_mono (hle.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega) (fun q c hq => hK q c (Or.inl hq)) hM,
      hK ctxRaw cCap (Or.inr (Or.inl rfl)) hC, hK opsRaw oCap (Or.inr (Or.inr (Or.inl rfl))) hO,
      fun q c hq h0 => hK q c (Or.inr (Or.inr (Or.inr hq))) (hSE q c hq h0)⟩
  have hTc4Pin := gfNi_mv_tc4_safe_pin (ext0 := ext_out) (extSE := ext_i) (mOut := mOut_i)
    (rt := rt) (blk := blk) (envRaw := envRaw) (stRaw := stRaw) (ctxRaw := ctxRaw)
    (opsRaw := opsRaw) (pChk := pChk) (pES := pES) (pIP := pIP) (pDE := pDE) (pAI := pAI)
    (pCb := pCb) (pExec := pExec) (nbTbl := nbTbl) (pins := pins) (np := np) (rsl := rsl)
    (ev := ev) (csH := csH) (blkCap := blkCap) (pinCap := pinCap) (pes := pes) (mvM := mvM)
    api apiPlain ro Ψ_inner Ψ_tc Ψ1b Ψ_ad hnd hΨM hΨM1 hΨLe hΨNb hCkM hDqM hTbl hB hBP
    hPresPlain hMonoPlain hPresΨ hCb0 hc40 hcFit ho56 hoFit hCb hΨAd
  have hA : ∀ {HA HB : LkHeapMap} {edB rB : Bag},
      LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edB rB))) HA HB →
      LkHeapLeOn (HeapReach HA (rcSupp rB)) HA HB := fun h =>
    h.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  have hTc4Safe : UnivV2LoopAlignPostLeavesNonInd.v2AdAlignTc4Safe Ψ_ad rt (blk + 400#64)
      envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv bagEmpty F_out :=
    ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he hRe hlp hRlp hR hC =>
      hTc4Pin.1 he hRe hlp hRlp hR fun r H' ext' ex' hB' ed' td' eo m' _ hle hL hR' =>
        hC r H' ext' ex' hB' ed' td' _ eo m' (hA hle) hL hR',
     fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hse hRse hoe hR hC =>
      hTc4Pin.2.1 hse hRse hoe hR fun r H' ext' ex' hB' ed' td' eo m' _ hle hL hR' =>
        hC r H' ext' ex' hB' ed' td' _ eo m' (hA hle) hL hR',
     fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hty hRty hR hC =>
      hTc4Pin.2.2.1 hty hRty hR fun res H' ext' ex' hB' ed' td' eo m' _ hle hR' =>
        hC res H' ext' ex' hB' ed' td' _ eo m' (hA hle) hR',
     fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht hRt hs hRs hR hC =>
      hTc4Pin.2.2.2 ht hRt hs hRs hR fun res H' ext' ex' hB' ed' td' eo m' _ hle hR' =>
        hC res H' ext' ex' hB' ed' td' _ eo m' (hA hle) hR'⟩
  have hSafeAd : ΓpreDH "lk_env_add_decl" [i64, i64, i64, i64, i32, i64] [i32]
      (rt, 0#64, envRaw, dP, 1#32, opsRaw, ()) m3
      (fun (_, ()) m4 =>
        ∃ (H2 : LkHeapMap) (ext2 : AllocMap) (ex2 hBag2 : Bag) (ed2 : LkDecodeEnvData)
          (td2 : LkDecodeTcStateData) (le2 es2 : BitVec 32),
          LkHeapLeOn (HeapReach H1 (rcSupp rest_i)) H1 H2 ∧
          v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
            HookInv rest_i F_out H2 ext2 ex2 hBag2 ed2 td2 le2 es2 m4)
      (fun _ _ _ _ => False) :=
    hAdSafePre _ m3 _ _
      (UnivV2LoopAlignPostLeavesNonInd.v2AddDeclNonInd_preserves_align hHookMono hSupD
        (fun _ h => by simp [bagEmpty] at h) ⟨hne, hDecl1⟩ hrtD hTc4Safe
        (fun lps np0 tys iu hEq => absurd hEq (hni lps np0 tys iu)) hRun3)
  have hHkM : ∀ {HA HB extA hB mH}, LkHeapLeOn (HeapReach HA (rcSupp hB)) HA HB →
      HookInv (HA, extA) hB mH → HookInv (HB, extA) hB mH :=
    fun hle ⟨hM, hC, hO, hSE⟩ => ⟨dl_mvBlkMem_mono hle (fun _ _ _ h => h) hM, hC, hO, hSE⟩
  have hNoRfAd := p1r_addDecl_noEqRefl ro Ψ_ad hnd hxb hΨm hL1 hM0 hPresΓ0 hPresΨad hOpsNe hOpsAl8
    hni hDeclNoRf hNoEq hNoRf hGate hRef1 hMatch1 hDecl1 hrtD hDisj3 hRun3 hHkM
    (fun he hRe hlp hRlp hR hC => hTc4Pin.1 he hRe hlp hRlp hR hC)
    (fun hse hRse hoe hR hC => hTc4Pin.2.1 hse hRse hoe hR hC)
    (fun hty hRty hR hC => hTc4Pin.2.2.1 hty hRty hR hC)
    (fun ht hRt hs hRs hR hC => hTc4Pin.2.2.2 ht hRt hs hRs hR hC)
  refine hAdM _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) (hConjDH hSafeAd hNoRfAd)
    fun ⟨rc, ⟨⟩⟩ m4 ⟨⟨H2, ext2, ex2, hBag2, ed2, td2, le2, es2, _, hRun4⟩, hSnd4⟩ => ?_
  rcases hRun4 with ⟨_, _, _, _, hEnv2, hTc2, hInv2, mH2, ⟨_, hCtxE2, hOpsE2, _⟩, hSp2, hm4⟩
  exact p1r_free_co_preserve_noEqRefl hCtxNe hOpsNe hc40 hcFit ho56 hoFit hCtxE2 hOpsE2
    hEnv2 hTc2 hInv2 hSp2 hm4 hSnd4

end

#assert_std3 v2Miq_liveCore_noEqRefl_transfer
#assert_std3 v2Miq_checkDeclHooks_nonInd_noEqRefl

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2MultiIndQuotP1Refl
