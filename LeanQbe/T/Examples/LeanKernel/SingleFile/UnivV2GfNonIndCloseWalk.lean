/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCanonAxiomsWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpSc
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndCloseAd4
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeStore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeHelpers
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundPlainAddDecl
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpExprBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafePos
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseDet
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseAddDeclBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Grand Fusion Non-Inductive Closure — Shard 2a: Aligned Mode-V Walkers
(`SingleFile/UnivV2GfNonIndCloseWalk`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Constructively proves the shared aligned-run helpers (`gfNi_le_trans`, `gfNi_run_*`,
`gfNi_init_slots_of_loopInv`, `gfNi_run_to_wf`, `gfNi_storeConst0_true`, `gfNi_addConst_cic_step`)
and the `checkConstantVal` / `checkValHasType` walkers directly on MR 201's aligned real-driver
Mode-V state `v2AdAlignRunMem` (arbitrary stale `td.envVer`, arbitrary `cCap ≥ 40` / `oCap ≥ 56`,
REAL LIVE `hooks = blk + 400#64 ≠ 0#64`, **ZERO `SfScratchOwned`**, **ZERO `v2NonIndTcBridge`**,
**ZERO `hDet`**):
1. Positive-branch walkers (`gfNi_checkConstantVal_sound`, `gfNi_checkValHasType_sound`) via
   Shard 1's fused LIVE Mode-V 4-adapter bridge (`gfNi_ad{Check,EnsureSort,IsDefEq}_sound`) on all
   `Sort 0..6` / coherent declarations;
2. Sound non-vacuous fallback walkers (`gfNi_checkConstantVal_fallback`,
   `gfNi_checkValHasType_fallback`) via `hChkTr` for out-of-budget / high-universe declarations
   (`okVal := fun _ => False`)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndCloseWalk

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Decl Env.Spec Env.Quot Env.ProofsEnv Env.ProofsEnvMut Env.ProofsUpstreamBase
open Env.AddDecl Env.AddDeclProofs Env.AddDeclFullCert Env.InductiveWp5 Env.DeclCicBridge
open Env.InductiveCicBridge
open Env.QuotProofs (SpecMono lkCps lkExpVoidCps lkExpValCps)
open TypeChecker.Spec TypeChecker.EngineProofs
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open Accel.Hook.Spec
open Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpCanon FullWpL1Env FullWpL1Check FullWpL2Api
open FullWpL3Plain
open NativeBinCb NativeBinMulti NativeBinWpCore NativeBinWp
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase (DecodeSt lkDecodeModel)
open UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase (sfSafeTcInv sfSafeTcInv_preserve lkDecodePreservesOn_of_heapLeOn)
open UnivDeclStepTotalSafeDec (heapReach_mono_roots)
open UnivAddDeclOwned UnivAddDeclCoreWpBase UnivAddDeclCoreWp UnivAddDeclCoreWpEnv
open UnivAddDeclIndWpBase (SfLiveEnvCore)
open UnivArenaSnapWpBase UnivArenaSnapWpExprBase UnivArenaSnapWpCleanCore UnivArenaSnapWpZone
  UnivArenaSnapWpZoneOps UnivArenaSnapWpZoneWalk
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivTcDefEqDeltaWpBase (LiveFootprint)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcBudgetStepSoundLift (sfTcCompiledExtEnv)
open UnivTcFullCicBase UnivTcFullCicCic UnivTcFullCicCic2 UnivTcFullCicCic3 UnivTcFullCicCastEnv
open UnivSingleFileDeclLoop (SfDeclLoopInvCastB)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken)
open UnivV2SimpleIndSafeSpecs (v2EnvExtSplit v2TcCacheBufs)
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignTcInv v2AlignEnvInv_mono)
open UnivV2LoopAlignPostLeavesNonInd (v2AdAlignRunMem)
open UnivV2LoopAlignDriverLoopStepBase
open UnivCanonAxiomsWpBase (LkExprIsQuotSoundType)
open UnivV2Std3GateWpSc (LkExprIsQuotSoundTypeAny)
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv LkDeclStd3GateOk)
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivV2IndObsBase (v2ObsCodeSpecAll)
open UnivV2CapstoneSoundStepGates (lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook)
open UnivV2SoundStepLeafCloseDet (lkLiveHeapInvCore_iff_at lkLiveHeapInvCoreAt_split_mObj
  sameMem_name_det)
open UnivV2SoundStepLeafCloseAddDeclBase (ad_checkName_to_local ad_addDeclCastB_defn8)
open UnivV2QuotAndNonIndSoundDeclContains
  (LkEnvContainsDecl VEnvContainsDecl lkEnvContainsDecl_to_vEnv
   lkEnvContainsDecl_ax_of_addConst lkEnvContainsDecl_defn_of_addConst
   lkEnvContainsDecl_thm_of_addConst)
open UnivV2QuotAndNonIndSoundPlainAddDecl
  (sfV2Plain_lkCheckNameSpec_of_align sfV2Plain_sfEnvAddConst0Spec_of_align
   sfV2Plain_sfExprCheckStructuralGenSpec_of_align sfV2Plain_sfEnvUpdateCleanSingleGenSpec_of_align
   sfV2Plain_sfDecRealSpec_of_align)
open UnivV2NonIndTcBridgeBase
open UnivV2NonIndTcBridgeHelpers (v2NonInd_liveCtor_fieldGet
  v2NonInd_checkNoMf v2NonInd_checkNoLb_lc v2NonInd_checkDupUnivParams_nodup)
open UnivV2GfNonIndCloseAd4
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfL1WpEnv sfDecRealSpec
  sfV2AdTcEnv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2GfNonIndCloseWalk leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers: CPS Combinators, Framing, Env Reflection, & `storeConst0` -/

private theorem st_sep_mem_of_left {P Q : Mem 64 → Prop} {m : Mem 64} {q : BitVec 64}
    (hm : (P ⋆ Q) m) (hP : ∀ m1, P m1 → q ∈ m1) : q ∈ m := by
  obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp hm
  rw [← hu, union_eq, mem_union_iff]; exact Or.inl (hP m1 h1)

private theorem st_spec_to_lkCps {as bs : List Ty} {S : Spec as bs} {xs : Tup Val as}
    {k : Post bs} {m : Mem 64} (h : S xs m k (fun _ _ _ _ => False)) : lkCps S xs k m := h

private theorem st_expVoid_enter {as : List Ty} {S : Spec as [.bool, i32]} {xs : Tup Val as}
    {onErr : BitVec 32 → Mem 64 → Prop} {k : Mem 64 → Prop} {m : Mem 64}
    (h : S xs m (fun (ok, err, ()) m' => if ok = false then onErr err m' else k m')
      (fun _ _ _ _ => False)) : lkExpVoidCps S xs onErr k m := h

private theorem st_expVal_enter {as : List Ty} {S : Spec as [.bool, i64, i32]} {xs : Tup Val as}
    {onErr : BitVec 32 → Mem 64 → Prop} {k : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (h : S xs m (fun (ok, v, err, ()) m' => if ok = false then onErr err m' else k v m')
      (fun _ _ _ _ => False)) : lkExpValCps S xs onErr k m := h

private theorem st_expBool_enter {as : List Ty} {S : Spec as [.bool, .bool, i32]}
    {xs : Tup Val as} {onErr : BitVec 32 → Mem 64 → Prop} {k : Bool → Mem 64 → Prop}
    {m : Mem 64}
    (h : S xs m (fun (ok, b, err, ()) m' => if ok = false then onErr err m' else k b m')
      (fun _ _ _ _ => False)) : lkExpBoolCps S xs onErr k m := h

private theorem st_expectOk_enter {rt : BitVec 64} {rc : BitVec 32}
    {onErr : BitVec 32 → Mem 64 → Prop} {k : Mem 64 → Prop} {m : Mem 64}
    (hErr : rc ≠ 0#32 → onErr rc m) (hOk : rc = 0#32 → k m) :
    lkExpVoidCps lkExpectOkRcSpec (rt, rc, ()) onErr k m := by
  refine st_expVoid_enter ?_; dsimp only [lkExpectOkRcSpec]
  by_cases h : rc ≠ 0#32
  · rw [ite_eq_left h]; simp only [↓reduceIte]; exact hErr h
  · rw [ite_eq_right h]; simp only [Bool.true_eq_false, ↓reduceIte]
    exact hOk (Classical.not_not.mp h)

private theorem st_persistEmp : LkPersistMem LkPersistMap.empty = emp := by
  funext mx; apply propext
  exact ⟨fun ⟨a, _, hdA, hE⟩ => by
      have ha : a = [] := by
        cases a with
        | nil => rfl
        | cons p _ => obtain ⟨_, h⟩ := (hdA p).mpr List.mem_cons_self; cases h
      subst ha; exact hE.2,
    fun h => ⟨[], List.nodup_nil, fun _ => ⟨(fun ⟨_, h⟩ => nomatch h), (fun h => nomatch h)⟩,
      ⟨(fun _ _ h => nomatch h), h⟩⟩⟩

private theorem st_edBag_slot_pos {ed : LkDecodeEnvData} {ent : LkEnvSlot}
    (hent : ent ∈ ed.slots) (hu : (ent.state &&& 3#64) = 1#64) :
    0 < ed.bag ent.name ∧ 0 < ed.bag ent.cinfo := by
  unfold LkDecodeEnvData.bag; generalize ed.slots = xs at hent ⊢
  induction xs with
  | nil => cases hent
  | cons s ss ih =>
    unfold bagOfEnvSlots
    rcases List.mem_cons.mp hent with rfl | htl
    · rw [ite_eq_left hu]; dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega
    · obtain ⟨h1, h2⟩ := ih htl
      by_cases hs : (s.state &&& 3#64) = 1#64
      · rw [ite_eq_left hs]; dsimp only [bagAdd]; omega
      · rw [ite_eq_right hs]; exact ⟨h1, h2⟩

private theorem st_liveCtor_mono_on {S : BitVec 64 → Prop} {H1 H2 : LkHeapMap} {p : BitVec 64}
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hle : LkHeapLeOn S H1 H2) (hp : S p) (hc : LkTwoZoneCtor H1 LkPersistMap.empty p tag objs sc) :
    LkTwoZoneCtor H2 LkPersistMap.empty p tag objs sc := by
  rcases hc with ⟨h1, h2, ⟨o, ho, ht, hot, hpay⟩ | ⟨_, hp0, _⟩⟩
  · obtain ⟨o2, ho2, hpay2, ht2, hot2, _⟩ := hle p o hp ho
    exact ⟨h1, h2, Or.inl ⟨o2, ho2, (congrArg BitVec.toNat ht2).trans ht,
      (congrArg BitVec.toNat hot2).trans hot, hpay2.trans hpay⟩⟩
  · cases hp0

public theorem gfNi_le_trans {H0 H1 H2 : LkHeapMap} {ed : LkDecodeEnvData} {rest : Bag}
    (h01 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag rest))) H0 H1)
    (h12 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed.bag rest))) H1 H2) :
    LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag rest))) H0 H2 :=
  LkHeapLeOn.trans h01 fun p o hp ho =>
    h12 p o (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) h01
      (fun _ hq => TwoZoneReach.root hq) p hp) ho

private theorem st_le_trans_add1 {H0 H1 H2 : LkHeapMap} {ed : LkDecodeEnvData} {rest : Bag}
    {r : BitVec 64}
    (h01 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag rest))) H0 H1)
    (h12 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed.bag (bagAdd (bagSingle r) rest)))) H1 H2) :
    LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag rest))) H0 H2 :=
  gfNi_le_trans h01 (h12.anti fun _ => heapReach_mono_roots fun q hq => by
    dsimp only [rcSupp, bagAdd] at hq ⊢; omega)

private theorem st_sameMem_name_det {rt : BitVec 64} {H1 H2 : LkHeapMap} {m : Mem 64}
    {p : BitVec 64} {n1 n2 : LkName}
    (h1 : LkLiveHeapInv rt H1 m) (h2 : LkLiveHeapInv rt H2 m)
    (hn1 : LiveNameIn H1 p n1) (hn2 : LiveNameIn H2 p n2) : n1 = n2 := by
  obtain ⟨F1, hm1⟩ := h1; obtain ⟨F2, hm2⟩ := h2
  have hm1' : ∃ live1, (UnivV2SoundStepLeafCloseDet.LkLiveHeapInvCoreAt rt H1 live1 ⋆ F1) m := by
    obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp hm1
    obtain ⟨lv1, hA'⟩ := lkLiveHeapInvCore_iff_at.mp hA
    exact ⟨lv1, sep_iff.mpr ⟨mA, mB, hu, hd, hA', hB⟩⟩
  have hm2' : ∃ live2, (UnivV2SoundStepLeafCloseDet.LkLiveHeapInvCoreAt rt H2 live2 ⋆ F2) m := by
    obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp hm2
    obtain ⟨lv2, hA'⟩ := lkLiveHeapInvCore_iff_at.mp hA
    exact ⟨lv2, sep_iff.mpr ⟨mA, mB, hu, hd, hA', hB⟩⟩
  obtain ⟨_, hm1At⟩ := hm1'; obtain ⟨_, hm2At⟩ := hm2'
  obtain ⟨_, _, mObj1, hRo1, hmSp1, _⟩ := lkLiveHeapInvCoreAt_split_mObj hm1At
  obtain ⟨_, _, mObj2, hRo2, hmSp2, _⟩ := lkLiveHeapInvCoreAt_split_mObj hm2At
  exact sameMem_name_det hRo1 hRo2 (by fperm hmSp1) (by fperm hmSp2) hn1 hn2

private theorem st_envData_mem_es {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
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
    refine st_sep_mem_of_left hS fun _ hA => ?_
    have hreg := sep_mono (P := lkEnvSlots ed.es ed.slots) (fun _ hs => by
      have hle := hlv.2.2.1; have hnw := hlv.2.2.2.2
      have hr := lkEnvSlots_to_region ed.es ed.slots (by omega) hs
      rwa [hslen] at hr) hA
    exact lkDecodeRawLive_region_mem_base hlv hreg

public theorem gfNi_run_liveHeapInv
    {rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {rest : Bag} {F_out : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hRun : v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest
      F_out H ext ex hBag ed td le errSlot m) : LkLiveHeapInv rt H m := by
  rcases hRun with ⟨_, _, _, _, _, _, hInv, _, _, _, hm⟩
  exact lkTwoZoneExt_to_liveHeapInv (by fperm hm) hInv.1.2.2.2.2.2.1

public theorem gfNi_run_edMem
    {rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {rest : Bag} {F_out : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hRun : v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest
      F_out H ext ex hBag ed td le errSlot m) :
    ∃ R : Mem 64 → Prop, (ed.mem (H, ext) envRaw ⋆ R) m := by
  rcases hRun with ⟨_, _, _, _, _, _, _, _, _, _, hm⟩; exact ⟨_, by fperm hm⟩

public theorem gfNi_run_ops_cells
    {rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {rest : Bag} {F_out : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hRun : v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest
      F_out H ext ex hBag ed td le errSlot m) :
    ∃ R : Mem 64 → Prop,
      (lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ R) m ∧
      ∀ m' err', (lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw err' 0#32 ⋆ R) m' →
        v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest
          F_out H ext ex hBag ed td le err' m' := by
  rcases hRun with ⟨h1, h2, h3, h4, hE, hT, hI, mH, hHk, hSp, hm⟩
  refine ⟨LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ ed.mem (H, ext) envRaw ⋆
    td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ Eq mH ⋆
    lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆ F_out,
    by fperm hm, fun m' err' hm' => ⟨h1, h2, h3, h4, hE, hT, hI, mH, hHk, hSp, by fperm hm'⟩⟩

private theorem st_run_checkStruct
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

public theorem gfNi_ed_reflect_mono {H H1 : LkHeapMap} {ed ed1 : LkDecodeEnvData} {rest : Bag}
    {lkenv : LkEnv} (hwf1 : LkHeapWf H1)
    (hEd : ed1.bag = ed.bag ∧ ed1.es = ed.es ∧ ed1.slots = ed.slots ∧ ed1.tl = ed.tl ∧
      ed1.ver = ed.ver ∧ (ed1.qi &&& 1#32) = (ed.qi &&& 1#32))
    (hle : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H1)
    (hRef : LkEnvDataReflectsLkEnv H ed lkenv)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci) :
    LkEnvDataReflectsLkEnv H1 ed1 lkenv ∧
    ((ed1.qi &&& 1#32) != 0#32) = lkenv.quotInit ∧ ed1.tl.toNat = lkenv.trustLevel ∧
    (∀ ent ∈ ed1.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H1 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) ∧
    (∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed1.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H1 ent.cinfo ci) := by
  have hSnd1 : ∀ ent ∈ ed1.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H1 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci := by
    intro ent hent hu; rw [hEd.2.2.1] at hent
    obtain ⟨nm, ci, hn, hh, hc, hcn, hf⟩ := hSnd0 ent hent hu
    obtain ⟨hPosN, hPosC⟩ := st_edBag_slot_pos hent hu
    exact ⟨nm, ci,
      liveNameIn_mono_on hle (heapClosed_reach _ _)
        (TwoZoneReach.root (by dsimp only [rcSupp, bagAdd]; omega)) hn, hh,
      liveCInfoIn_mono_on hle (heapClosed_reach _ _)
        (TwoZoneReach.root (by dsimp only [rcSupp, bagAdd]; omega)) hc, hcn, hf⟩
  have hCmp1 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed1.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H1 ent.cinfo ci := by
    intro nm ci hf; obtain ⟨ent, hent, hu, hn, hh, hc⟩ := hCmp0 nm ci hf
    obtain ⟨hPosN, hPosC⟩ := st_edBag_slot_pos hent hu
    exact ⟨ent, hEd.2.2.1.symm ▸ hent, hu,
      liveNameIn_mono_on hle (heapClosed_reach _ _)
        (TwoZoneReach.root (by dsimp only [rcSupp, bagAdd]; omega)) hn, hh,
      liveCInfoIn_mono_on hle (heapClosed_reach _ _)
        (TwoZoneReach.root (by dsimp only [rcSupp, bagAdd]; omega)) hc⟩
  refine ⟨fun nm ci ⟨s, hs, hu, hnm1, hci1, _⟩ => ?_, by rw [hEd.2.2.2.2.2]; exact hQi,
    by rw [hEd.2.2.2.1]; exact hTl, hSnd1, hCmp1⟩
  rw [hEd.2.2.1] at hs; obtain ⟨nm0, ci0, hnm0, _, hci0, hcn0, _⟩ := hSnd0 s hs hu
  obtain ⟨hPosN, hPosC⟩ := st_edBag_slot_pos hs hu
  have hnm0_1 := liveNameIn_mono_on hle (heapClosed_reach _ _)
    (TwoZoneReach.root (by dsimp only [rcSupp, bagAdd]; omega)) hnm0
  have hci0_1 := liveCInfoIn_mono_on hle (heapClosed_reach _ _)
    (TwoZoneReach.root (by dsimp only [rcSupp, bagAdd]; omega)) hci0
  have heqN := liveNameIn_func hwf1 hnm1 hnm0_1; subst heqN
  have heqC := liveCInfoIn_func hwf1 hci1 hci0_1; subst heqC
  exact hRef nm ci ⟨s, hs, hu, hnm0, hci0, hcn0⟩

public theorem gfNi_run_envExtSplit
    {rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {F_out : Mem 64 → Prop} {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {mH : Mem 64}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hSp : ∀ q c, ext q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
      v2TcCacheBufs td q = some c ∨ q ∈ mH ∨ q = ctxRaw ∨ q = opsRaw ∨
      (∀ mF, F_out mF → q ∈ mF)) :
    v2EnvExtSplit ext envRaw ed
      (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ Eq mH ⋆
       lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out) := by
  intro q c hqc
  rcases hSp q c hqc with rfl | rfl | hEs | hBuf | hInH | rfl | rfl | hInF
  · exact Or.inr (Or.inr fun mx hmF => st_sep_mem_of_left
      (by fperm hmF : (td.mem (H, ext) q rt 0#64 envRaw ⋆
        (Eq mH ⋆ lkSfCtxMem ctxRaw q hooks 64#64 128#64 le 0#32 ⋆
         lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out)) mx)
      fun _ hT => dl_tc_mem_base hT)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hEs)
  · exact Or.inr (Or.inr fun mx hmF => st_sep_mem_of_left
      (by fperm hmF : (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
        (Eq mH ⋆ lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
         lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out)) mx)
      fun _ hT => dl_tc_cacheBufs_mem hTc hBuf hT)
  · exact Or.inr (Or.inr fun mx hmF => st_sep_mem_of_left
      (by fperm hmF : (Eq mH ⋆ (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
        lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out)) mx)
      fun _ he => he ▸ hInH)
  · exact Or.inr (Or.inr fun mx hmF => st_sep_mem_of_left
      (by fperm hmF : (lkSfCtxMem q stRaw hooks 64#64 128#64 le 0#32 ⋆
        (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ Eq mH ⋆
         lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI q errSlot 0#32 ⋆ F_out)) mx)
      fun _ hC => by unfold lkSfCtxMem at hC
                     exact st_sep_mem_of_left (by fperm hC : (cell64 q stRaw ⋆ _) _)
                       fun _ hc => dl_cell64_base hc)
  · exact Or.inr (Or.inr fun mx hmF => st_sep_mem_of_left
      (by fperm hmF : (lkAddDeclTcOpsMem q pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆
        (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ Eq mH ⋆
         lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆ F_out)) mx)
      fun _ hO => by unfold lkAddDeclTcOpsMem at hO
                     exact st_sep_mem_of_left (by fperm hO : (cell64 q pChk ⋆ _) _)
                       fun _ hc => dl_cell64_base hc)
  · exact Or.inr (Or.inr fun mx hmF => st_sep_mem_of_left
      (by fperm hmF : (F_out ⋆ (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ Eq mH ⋆
        lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32)) mx) hInF)

private theorem st_run_extFramed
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
  intro q c hqc mx hmx
  rcases gfNi_run_envExtSplit (rt := rt) (hooks := hooks) (ctxRaw := ctxRaw) (opsRaw := opsRaw)
    (pChk := pChk) (pES := pES) (pIP := pIP) (pDE := pDE) (pAI := pAI) (le := le)
    (errSlot := errSlot) hTc hSp q c hqc with rfl | ⟨hes, rfl⟩ | hF
  · exact st_sep_mem_of_left (by fperm hmx : (ed.mem (H, ext) q ⋆ _) mx)
      fun _ hE => dl_env_mem_base hE
  · exact st_sep_mem_of_left (by fperm hmx : (ed.mem (H, ext) envRaw ⋆ _) mx)
      fun _ hE => st_envData_mem_es hes hE
  · exact st_sep_mem_of_left (by fperm hmx : ((td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ Eq mH ⋆
      lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out) ⋆
      ed.mem (H, ext) envRaw) mx) hF

public theorem gfNi_init_slots_of_loopInv {rt envRaw : BitVec 64} {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv} {env : Spec.VEnv}
    {H_i H_s : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {F : Mem 64 → Prop} {m : Mem 64}
    (hEnv : v2AlignEnvInv (H_i, ext) envRaw ed)
    (hInvH : LkLiveHeapInv rt H_i m)
    (hRef : LkEnvDataReflectsLkEnv H_i ed lkenv)
    (hLoop : SfDeclLoopInvCastB rt envRaw budSub bud oc lkenv env H_s m)
    (hm : (ed.mem (H_i, ext) envRaw ⋆ F) m) :
    ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit ∧ ed.tl.toNat = lkenv.trustLevel ∧
    (∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H_i ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H_i ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) ∧
    (∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H_i ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H_i ent.cinfo ci) := by
  obtain ⟨Fs, hmFs⟩ := hLoop.2.2.2.2.2
  have hInvS : LkLiveHeapInv rt H_s m := hLoop.2.2.2.2.1
  obtain ⟨mEL, mREL, huEL, hdEL, hEL, _⟩ := sep_iff.mp (by
    fperm [SfLiveEnvCore, lkConcreteHeapDen] hmFs :
    (lkEnvLiveMem H_s envRaw lkenv ⋆ (LkLiveHeapInvCore rt H_s ⋆ Fs)) m)
  rcases hEL with ⟨_, es', cap', len', tm', ver', ug', qi', tl', slots',
    hqi', htl', hsl', _, _, hcmp', hmEL0⟩
  have hmEL : (lkEnvStructMem envRaw es' cap' len' tm' qi' tl' ⋆
      cell64 (envRaw + 40#64) ver' ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
      cell64 (envRaw + 56#64) ug' ⋆
      (if cap' = 0#64 then emp else lkEnvEntriesMem es' slots') ⋆ Eq mREL) m :=
    by have t := sep_iff.mpr ⟨mEL, mREL, huEL, hdEL, hmEL0, rfl⟩; fperm t
  have hFullD : ∃ RF, (lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64
      ed.upGen ⋆ (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆ RF) m := by
    obtain ⟨mED, mRD, huD, hdD, hED, hRD⟩ := sep_iff.mp hm
    unfold LkDecodeEnvData.mem at hED; by_cases hes : ed.es = 0#64
    · rw [ite_eq_left hes] at hED
      have hcap0 := (hEnv.1.2.1 hes).1
      rw [hcap0] at hED; rw [hcap0, ite_eq_left rfl, sep_emp, hes]
      exact ⟨F, sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, hRD⟩⟩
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
      (cell64 a v1 ⋆ P1) m → (cell64 a v2 ⋆ P2) m → v1 = v2 := fun ha hb =>
    Option.some.inj ((loadVal_cell64 ha).symm.trans (loadVal_cell64 hb))
  have eq32 : ∀ {a v1 v2} {P1 P2 : Mem 64 → Prop},
      (cell (t := i32) a v1 ⋆ P1) m → (cell (t := i32) a v2 ⋆ P2) m → v1 = v2 := fun ha hb =>
    Option.some.inj ((loadVal_cell (by decide) ha).symm.trans (loadVal_cell (by decide) hb))
  unfold lkEnvFullMem lkEnvStructMem at hRF; unfold lkEnvStructMem at hmEL
  have hEs : ed.es = es' := eq64 (by fperm hRF) (by fperm hmEL)
  have hCap : ed.cap = cap' := eq64 (by fperm hRF) (by fperm hmEL)
  have hQi : ed.qi = qi' := eq32 (by fperm hRF) (by fperm hmEL)
  have hTl : ed.tl = tl' := eq32 (by fperm hRF) (by fperm hmEL)
  have hSlEq : slots' = ed.slots.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩ := by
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
          (lkEnvSlots base s1 ⋆ R1) m → (lkEnvEntriesMem base s2 ⋆ R2) m →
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
            have e0 := eq64 (a := base) (by fperm h2) (by fperm h1)
            have e1 := eq64 (a := base + 8#64) (by fperm h2) (by fperm h1)
            have e2 := eq64 (a := base + 16#64) (by fperm h2) (by fperm h1)
            have e3 := eq64 (a := base + 24#64) (by fperm h2) (by fperm h1)
            subst e0 e1 e2 e3
            exact congrArg _ (ih (Nat.succ.inj hl) (by fperm h1) (by fperm h2))
      exact hDetS (by rw [hSlLen, hCap, hsl']) (by fperm hRF) (by fperm hmEL)
  have hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H_i ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H_i ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci := by
    intro ent hent hu
    have hes : ed.es ≠ 0#64 := fun h0 => by rw [(hEnv.1.2.1 h0).2.2.2.1] at hent; cases hent
    obtain ⟨nm, ci, hnm, hh, hci, hcn⟩ := (hEnv.1.2.2 hes).2.2.2.2.2.2.2.2.2.2.1 ent hent hu
    exact ⟨nm, ci, hnm, hh, hci, hcn, hRef nm ci ⟨ent, hent, hu, hnm, hci, hcn⟩⟩
  refine ⟨hQi ▸ hqi', hTl ▸ htl', hSnd0, fun nm ci hf => ?_⟩
  obtain ⟨ent, hent, hu, hnmS, _, _⟩ := hcmp' nm ci hf
  rw [hSlEq] at hent; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hent
  obtain ⟨nm0, ci0, hnm0, hh0, hci0, _, hf0⟩ := hSnd0 s hs hu
  have hnmEq := st_sameMem_name_det hInvH hInvS hnm0 hnmS; subst hnmEq
  have hciEq := Option.some.inj (hf0.symm.trans hf); subst hciEq
  exact ⟨s, hs, hu, hnm0, hh0, hci0⟩

public theorem gfNi_run_to_wf
    {rt hooks envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {addrs : LkTcCallbackAddrs} {lkenv : LkEnv}
    {H2 H : LkHeapMap} {ext : AllocMap} {ex hBag rest : Bag}
    {ed0 ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {le errSlot : BitVec 32}
    {Roots : BitVec 64 → Prop} {m : Mem 64}
    (hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw)
    (hRootsSub : ∀ q, Roots q → 0 < rest q)
    (hLe : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed0.bag rest))) H2 H)
    (hEdSl : ed.slots = ed0.slots)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed0.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H2 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H2 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed0.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H2 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H2 ent.cinfo ci)
    (hRun : v2AdAlignRunMem rt hooks envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest
      F_out H ext ex hBag ed td le errSlot m) :
    sfOpsDenEnvFramedWf rt addrs opsRaw H2 Roots emp (fun _ => True) false m envPtr lkenv := by
  rcases hRun with ⟨_, _, _, _, hEnv, _, hV2, mH, _, _, hm⟩
  have hLeRoots : LkHeapLeOn (HeapReach H2 Roots) H2 H :=
    hLe.anti fun _ => heapReach_mono_roots fun q hq => by
      have := hRootsSub q hq; dsimp only [rcSupp, bagAdd]; omega
  obtain ⟨mZ, mRest, huZ, hdZ, ⟨_, hZ0⟩, hRest⟩ := sep_iff.mp (by fperm hm :
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m)
  rw [st_persistEmp, sep_emp] at hZ0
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
    intro ent hent hu; rw [hEdSl] at hent
    obtain ⟨nm, ci, hnm2, hh, hci2, hcn, hf⟩ := hSnd0 ent hent hu
    obtain ⟨hPosN, hPosC⟩ := st_edBag_slot_pos hent hu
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
    obtain ⟨hPosN, hPosC⟩ := st_edBag_slot_pos hent hu
    exact ⟨ent, hEdSl.symm ▸ hent, hu,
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
      dsimp only [lkDecodeModel] at hmE
      unfold UnivDecodeBridgeWpBase.lkDecodeRawSlack at hmE; fperm hmE.2.2
  have hDelIdle :
      ∀ mx, lkDelStackMem rm [] dsRest dsCapBytes mx → LkDelStackIdleMem rm live mx := by
    intro mx hmx
    refine ⟨hdelLen, fun hc0 => ⟨(hcap0 hc0).1, by
      unfold lkDelStackMem at hmx; rwa [ite_eq_left hc0] at hmx⟩, fun hcp => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hcapPos hcp
    refine ⟨dsRest, dsCapBytes, h1, h2, h3, h4, by simpa using h5, ?_⟩
    unfold lkDelStackMem at hmx; rw [ite_eq_right (by omega)] at hmx
    simpa only [List.nil_append] using hmx
  have hFull0 : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
      lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      td.mem (H, ext) stRaw rt 0#64 envPtr ⋆ ed.mem (H, ext) envPtr ⋆ Eq mH ⋆
      lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out) m := by
    have t := sep_iff.mpr ⟨mZ, mRest, huZ, hdZ, hmZ, hRest⟩; fperm t
  have hFull2 := sep_mono (P := ed.mem (H, ext) envPtr) hEnvPart (by fperm hFull0)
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
  rcases hAddrs with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨H, errSlot, 0#32, lkHeapObjsMem LkHeapMap.empty [] ⋆
    td.mem (H, ext) stRaw rt 0#64 envPtr ⋆ Eq mH ⋆
    lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆ F_out,
    ed.es, ed.cap, ed.len, ed.tombs, ed.ver, ed.upGen, ed.qi, ed.tl, ed.slots,
    hLeRoots, trivial, ?_, fun h => by cases h⟩
  rw [h1, h2, h3, h4, h5, h6]; fperm hFull3

private theorem st_run_dec_step (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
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
  have hFr := st_run_extFramed (rt := rt) (hooks := blk + 400#64) (pChk := pChk) (pES := pES)
    (pIP := pIP) (pDE := pDE) (pAI := pAI) (le := le) (errSlot := errSlot) hTc.1 hSp
  let Frest := Eq mH ⋆ lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
    lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out
  refine st_spec_to_lkCps (S := sfDecRealSpec) (sfV2Plain_sfDecRealSpec_of_align (Q := Q)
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

public theorem gfNi_storeConst0_true
    {rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI ciPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {ci : LkConstInfo} {rest : Bag}
    {F_out : Mem 64 → Prop} {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hRecAr : ∀ rv, ci = .recInfo rv →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hci : LiveCInfoIn H ciPtr ci) (hciR : HeapReach H (fun q => 0 < rest q) ciPtr)
    (hRun : v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest
      F_out H ext ex hBag ed td le errSlot m) :
    sfEnvStoreConst0Spec (rt, 0#64, envRaw, ciPtr, 1#32, ()) m (fun _ _ => True)
      (fun _ _ _ _ => False) := by
  rcases hRun with ⟨hrtNe, _, _, _, hEnv, hTc, hInv, mH, _, hSp, hm⟩
  dsimp only [sfEnvStoreConst0Spec, lkEnvStoreConstSpec, lkCps]
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  let Rfull := bagAdd ex (bagAdd td.bag (bagAdd hBag rest))
  have hInvE : v2HeapInv H (bagAdd ed.bag Rfull) :=
    v2HeapInv_weaken (fun q => by dsimp only [Rfull, bagAdd]; omega) hInv
  have hciRF : HeapReach H (rcSupp Rfull) ciPtr :=
    heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, Rfull, bagAdd]; omega) hciR
  refine sfV2Plain_sfEnvAddConst0Spec_of_align hrtNe hEnv hRecAr hci hciRF hInvE
    (gfNi_run_envExtSplit hTc.1 hSp) (by fperm hm)
    fun rc H1 ext1 ed1 m1 hle1 _ _ _ hEnv1 hI1 hm1 => ?_
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc]; trivial
  · rw [ite_eq_right hrc, ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    have hci1 : LiveCInfoIn H1 ciPtr ci := liveCInfoIn_mono_on hle1 (heapClosed_reach _ _) hciRF hci
    exact sfV2Plain_sfEnvUpdateCleanSingleGenSpec_of_align hrtNe hI1.1.2.2.2.2.2.1 hEnv1 hci1 hm1

private theorem st_checkName_local_sound
    {rt hooks envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI cvalPtr nmPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv} {cv : LkConstantVal}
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
    (envPtr := envPtr) (addrs := addrs) (env := env) (lkenv := lkenv)
    sfRealC0AddDeclCoreExtEnvGen_compat hKmF hOpsAl hcv hRcv
  rcases hRun with ⟨_, _, _, _, hEnv, _, hV2, mH, _, _, hm⟩
  have hDenNm : (sfOpsLkHeapDenFramedWf rt addrs opsRaw H2 Roots emp (fun _ => True) env lkenv
      cv.levelParams false).denName m nmPtr cv.name := by
    refine ⟨H2, ?_, hnm⟩
    obtain ⟨mZ, mRest, huZ, hdZ, ⟨_, hZ0⟩, hRest⟩ := sep_iff.mp
      (by fperm hm : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ _) m)
    rw [st_persistEmp, sep_emp] at hZ0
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

public theorem gfNi_addConst_cic_step
    {rt envPtr opsRaw : BitVec 64} {addrs : LkTcCallbackAddrs}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv lkenv' : LkEnv} {env : Spec.VEnv} {H2 : LkHeapMap} {ed : LkDecodeEnvData}
    {decl : LkDecl} {ci : LkConstInfo} {okVal : List Nat → Prop}
    {Roots : BitVec 64 → Prop} {m4 : Mem 64}
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hal : EnvFreshAligned lkenv env)
    (hGate : LkDeclStd3GateOk H2 ed decl)
    (hRef : LkEnvDataReflectsLkEnv H2 ed lkenv)
    (hFresh : lkenv.find? ci.name = none)
    (hAdd : lkenv.addConst ci = some lkenv')
    (hDen' :
      sfOpsDenEnvFramedWf rt addrs opsRaw H2 Roots emp (fun _ => True) false m4 envPtr lkenv')
    (hKind :
      (∃ av ty', decl = .axDecl av ∧ ci = .axInfo av ∧
        av.toConstantVal.levelParams.Nodup ∧
        TrExprS env lkenv av.toConstantVal.levelParams .empty av.toConstantVal.type ty' ∧
        ty'.hasConst (fun n => (env.constants n).isNone) = false ∧
        Std3DeclPolicy env lkenv (.axDecl av)) ∨
      (∃ dv ty' val', decl = .defnDecl dv ∧ ci = .defnInfo dv ∧
        dv.toConstantVal.levelParams.Nodup ∧
        TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.toConstantVal.type ty' ∧
        TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.value val' ∧
        ty'.WF dv.toConstantVal.levelParams.length 0 ∧
        val'.WF dv.toConstantVal.levelParams.length 0 ∧
        ty'.hasConst (fun n => (env.constants n).isNone) = false ∧
        val'.hasConst (fun n => (env.constants n).isNone) = false ∧
        (∀ us, us.length = dv.toConstantVal.levelParams.length → okVal us →
          HasTypeCastB (fun k => k ≤ 8) bud env oc dv.toConstantVal.levelParams.length
            (fun i => us.getD i 0) [] val' ty')) ∨
      (∃ tv ty' val', decl = .thmDecl tv ∧ ci = .thmInfo tv ∧
        tv.toConstantVal.levelParams.Nodup ∧
        TrExprS env lkenv tv.toConstantVal.levelParams .empty tv.toConstantVal.type ty' ∧
        TrExprS env lkenv tv.toConstantVal.levelParams .empty tv.value val' ∧
        ty'.WF tv.toConstantVal.levelParams.length 0 ∧
        val'.WF tv.toConstantVal.levelParams.length 0 ∧
        ty'.hasConst (fun n => (env.constants n).isNone) = false ∧
        val'.hasConst (fun n => (env.constants n).isNone) = false ∧
        (∀ us, us.length = tv.toConstantVal.levelParams.length → okVal us →
          HasTypeCastB (fun k => k ≤ 8) bud env oc tv.toConstantVal.levelParams.length
            (fun i => us.getD i 0) [] val' ty'))) :
    ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (lkenv'' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
      WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
      TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv'' ∧
      EnvFreshAligned lkenv'' env' ∧ env.LE env' ∧
      LkEnvContainsDecl lkenv'' decl ∧ VEnvContainsDecl env' decl ∧
      (SfEnvLiveCore rt H4 envPtr lkenv'' ⋆ F4) m4 := by
  have hSubLE := htr.wf_cast.sub_le
  rcases hDen' with ⟨H4, _, _, F4, es4, cap4, len4, tomb4, ver4, up4, qi4, tl4, sl4, _, _, hC4, _⟩
  have hCoreS : (SfEnvLiveCore rt H4 envPtr lkenv' ⋆
      (lkAddDeclTcOpsMem opsRaw addrs.checkFn addrs.ensureSortFn addrs.isPropFn addrs.isDefEqFn
        addrs.addIndFn addrs.tcCtx _ _ ⋆ emp ⋆ F4)) m4 :=
    sep_mono (P := SfEnvLiveCoreAt rt H4 envPtr lkenv' es4 cap4 len4 tomb4 ver4 up4 qi4 tl4 sl4)
      (fun _ hx => ⟨es4, cap4, len4, tomb4, ver4, up4, qi4, tl4, sl4, hx⟩) (by fperm hC4)
  rcases hKind with ⟨av, ty', rfl, rfl, hnd, htrTy, hTyUses, hPolAx⟩ |
    ⟨dv, ty', val', rfl, rfl, hnd, htrTy, htrVal, hTyWf, hValWf, hTyUses, hValUses, hHasVal⟩ |
    ⟨tv, ty', val', rfl, rfl, hnd, htrTy, htrVal, hTyWf, hValWf, hTyUses, hValUses, hHasVal⟩
  · have hFreshV : env.constants (lkNameToVName av.toConstantVal.name) = none := hal _ hFresh
    have hSafe3 := hPolAx.2 ty' htrTy
    have hstepCast : AddDeclCastB (fun k => k ≤ 8) budSub bud env oc
        (.ax (lkNameToVName av.toConstantVal.name) av.toConstantVal.levelParams.length ty')
        (budAx8 budSub (lkNameToVName av.toConstantVal.name))
        (budAx8 bud (lkNameToVName av.toConstantVal.name))
        (env.addConstRaw (lkNameToVName av.toConstantVal.name)
          ⟨av.toConstantVal.levelParams.length, ty'⟩) := by
      simp only [VDecl.IsStd3Safe] at hSafe3
      rcases hSafe3 with ⟨hnm, huv, hty⟩ | ⟨hnm, huv, hty⟩ | ⟨hnm, huv, hty⟩
      · rw [hnm] at hFreshV ⊢; rw [hty] at hTyUses ⊢; rw [huv]
        exact .axPropext hFreshV
          (fun h0 => by simp [vPropextType, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
          (fun h0 => by simp [vPropextType, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
          (by funext c us; simp only [budAx8, hSubLE.1]) hSubLE.2
          (fun c us hne hok => by dsimp only [budAx8] at hok; rwa [ite_eq_right hne] at hok)
          (fun _ _ h => h) (fun _ _ h => h)
      · rw [hnm] at hFreshV ⊢; rw [hty] at hTyUses ⊢; rw [huv]
        exact .axQuotSound hFreshV
          (fun h0 => by
            simp [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
          (fun h0 => by
            simp [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
          (fun h0 => by
            simp [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
          (by funext c us; simp only [budAx8, hSubLE.1]) hSubLE.2
          (fun c us hne hok => by dsimp only [budAx8] at hok; rwa [ite_eq_right hne] at hok)
          (fun _ _ h => h) (fun _ _ h => h)
          (fun u hok => by
            dsimp only [budAx8] at hok; rw [ite_eq_left rfl] at hok; exact hok u List.mem_cons_self)
      · rw [hnm] at hFreshV ⊢; rw [hty] at hTyUses ⊢; rw [huv]
        exact .axClassicalChoice hFreshV
          (fun h0 => by simp [vClassicalChoiceType, VExpr.hasConst, h0] at hTyUses)
          (by funext c us; simp only [budAx8, hSubLE.1]) hSubLE.2
          (fun c us hne hok => by dsimp only [budAx8] at hok; rwa [ite_eq_right hne] at hok)
          (fun _ _ h => h) (fun _ _ h => h)
          (fun u hok => by
            dsimp only [budAx8] at hok; rw [ite_eq_left rfl] at hok; exact hok u List.mem_cons_self)
    have hwf' := WFStd3CastB.decl htr.wf_cast hstepCast
    have hle := hstepCast.le
    have htr' := trEnvCastB_addConst_cic htr hwf' hle hAdd hnd htrTy
      (by simp [Spec.VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal])
      (fun _ hc => by cases hc)
    have hContLk := lkEnvContainsDecl_ax_of_addConst hAdd
    exact ⟨_, _, _, lkenv', _, H4, _, hwf', htr', envFreshAligned_addConstRaw hal hAdd, hle,
      hContLk, lkEnvContainsDecl_to_vEnv htr' hContLk, hCoreS⟩
  · have hpol : Std3DeclPolicy env lkenv (.defnDecl dv) :=
      lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook hGate hRef (fun _ _ h => by cases h)
    have hFreshV : env.constants (lkNameToVName dv.toConstantVal.name) = none := hal _ hFresh
    have hstepCast := ad_addDeclCastB_defn8 (budSub := budSub) (bud := bud) (env := env) (oc := oc)
      (nm := lkNameToVName dv.toConstantVal.name) (uv := dv.toConstantVal.levelParams.length)
      (ty' := ty') (val' := val') (okVal := okVal) hSubLE hFreshV (hpol.2 ty' val')
      hTyWf hValWf hTyUses hValUses hHasVal
    have hwf' := WFStd3CastB.decl htr.wf_cast hstepCast
    have hle := hstepCast.le
    have htr' := trEnvCastB_addConst_cic htr hwf' hle hAdd hnd htrTy
      (by simp [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, LkConstInfo.name,
        LkConstInfo.toConstantVal])
      (fun dv0 hci _ => by injection hci with hEq; subst hEq; exact ⟨val', htrVal, Or.inr rfl⟩)
    have hContLk := lkEnvContainsDecl_defn_of_addConst hAdd
    exact ⟨_, _, _, lkenv', _, H4, _, hwf', htr', envFreshAligned_addDefn hal hAdd, hle,
      hContLk, lkEnvContainsDecl_to_vEnv htr' hContLk, hCoreS⟩
  · have hpol : Std3DeclPolicy env lkenv (.thmDecl tv) :=
      lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook hGate hRef (fun _ _ h => by cases h)
    have hFreshV : env.constants (lkNameToVName tv.toConstantVal.name) = none := hal _ hFresh
    let nm := lkNameToVName tv.toConstantVal.name
    let uv := tv.toConstantVal.levelParams.length
    have hstepCast : AddDeclCastB (fun k => k ≤ 8) budSub bud env oc (.thm nm uv ty' val')
        (budThm8 budSub nm okVal) (budThm8 bud nm okVal) (env.addConstRaw nm ⟨uv, ty'⟩) :=
      .thm hFreshV (hpol ty' val') hTyWf hValWf hTyUses hValUses
        (by funext c us; simp only [budThm8, hSubLE.1]) hSubLE.2
        (fun c us hne hok => by dsimp only [budThm8] at hok; rwa [ite_eq_right hne] at hok)
        (fun _ _ h => h) (fun _ _ h => h)
        (fun us hlen hok => by
          dsimp only [budThm8] at hok; rw [ite_eq_left rfl] at hok; exact hHasVal us hlen hok)
    have hwf' := WFStd3CastB.decl htr.wf_cast hstepCast
    have hle := hstepCast.le
    have htr' := trEnvCastB_addConst_cic htr hwf' hle hAdd hnd htrTy
      (by simp [nm, uv, Spec.VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal])
      (fun _ hc => by cases hc)
    have hContLk := lkEnvContainsDecl_thm_of_addConst hAdd
    exact ⟨_, _, _, lkenv', _, H4, _, hwf', htr', envFreshAligned_addConstRaw hal hAdd, hle,
      hContLk, lkEnvContainsDecl_to_vEnv htr' hContLk, hCoreS⟩

/-! ## 1. Positive-Branch (`hIn8`) `checkConstantVal` & `checkValHasType` on `v2AdAlignRunMem` -/

public theorem gfNi_checkConstantVal_sound
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    {Frame : Type} (ro : RoState) (Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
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
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI cvalPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {addrs : LkTcCallbackAddrs} {bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {cv : LkConstantVal} {okVal : List Nat → Prop}
    {H2 : LkHeapMap} {ext : AllocMap} {ex hBag rest : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {Roots : BitVec 64 → Prop}
    {m : Mem 64} {Q : Post [.bool, i32]}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hHkMv : ∀ st hB mH, HookInv st hB mH →
      ∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          st hB mH)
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
    (hRef : LkEnvDataReflectsLkEnv H2 ed lkenv)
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
    (hNonEmpty : ∀ lps0 : List LkName, ∃ us, us.length = lps0.length ∧ okVal us)
    (hCohLvl : ∀ us, us.length = cv.levelParams.length → okVal us →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv cv.levelParams (fun i => us.getD i 0) .empty
        cv.type ∧
      LkExprLevelsBound (fun k => k ≤ 8) bud env cv.levelParams (fun i => us.getD i 0) cv.type)
    (hTriad : ∀ (v : Nat → Nat) (tc : BitVec 64), tc ≠ 0#64 →
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc))
    (hEnterInv : ∀ {tc H0 ext0 ex0 hBag0 rest0 ed0 mH0 F_out0 lps0 m1}
        {le0 err0 : BitVec 32} {us : List Nat},
      let R_keep := bagAdd ex0 (bagAdd ed0.bag (bagAdd hBag0 rest0))
      tc ≠ 0#64 → us.length = lps0.length → okVal us →
      v2AlignEnvInv (H0, ext0) envRaw ed0 →
      LkEnvDataReflectsLkEnv H0 ed0 lkenv →
      ((ed0.qi &&& 1#32) != 0#32) = lkenv.quotInit → ed0.tl.toNat = lkenv.trustLevel →
      (∀ ent ∈ ed0.slots, (ent.state &&& 3#64) = 1#64 →
        ∃ (nm : LkName) (ci : LkConstInfo),
          LiveNameIn H0 ent.name nm ∧ ent.hash = nm.hash ∧
          LiveCInfoIn H0 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) →
      (∀ nm ci, lkenv.find? nm = some ci →
        ∃ ent ∈ ed0.slots, (ent.state &&& 3#64) = 1#64 ∧
          LiveNameIn H0 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H0 ent.cinfo ci) →
      (∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          (H0, ext0) hBag0 mH0) →
      m1.inter ro.mem = ∅ →
      v2NonIndTcAllocPostMem rt envRaw stRaw (blk + 400#64) tc H0 ext0 R_keep
        (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
         cell (t := i32) (opsRaw + 48#64) err0 ⋆
         (ed0.mem (H0, ext0) envRaw ⋆ Eq mH0 ⋆
          cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
          cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
          cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0)) m1 →
      ∃ (H1 : LkHeapMap) (Fr : Frame),
        LkHeapLeOn (HeapReach H0 (rcSupp R_keep)) H0 H1 ∧
        invH (fun i => us.getD i 0) tc H1 Fr .empty lps0 128 m1 ∧
        LiveFootprint H1 (HeapReach H1 (rcSupp R_keep)))
    (hExitInv : ∀ {tc H_tc Fr lps0 m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps0.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps0 128 m2 →
      v2NonIndTcFreePreMem rt stRaw (blk + 400#64) tc (opsRaw + 48#64) 0#64 H_tc m2)
    (hcv : cv.Realizes H2 LkPersistMap.empty cvalPtr)
    (hRcvR : HeapReach H2 Roots cvalPtr)
    (hRcv : HeapReach H2 (fun q => 0 < rest q) cvalPtr)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H2 ext ex hBag ed td 0#32 0#32 m)
    (hErr : ∀ e m', e ≠ 0#32 → Q (false, e, ()) m')
    (hOk : ∀ (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag) (ed' : LkDecodeEnvData)
        (td' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64)
        (ty' : VExpr) (u : VLevel),
      (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
       ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) →
      LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed.bag rest))) H2 H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H' ext' ex' hBag' ed' td' 0#32 errOut m' →
      lkenv.find? cv.name = none → cv.levelParams.Nodup → lkExprLC cv.type →
      TrExprS env lkenv cv.levelParams .empty cv.type ty' →
      ty'.WF cv.levelParams.length 0 →
      ty'.hasConst (fun n => (env.constants n).isNone) = false →
      (∀ us, us.length = cv.levelParams.length → okVal us →
        u.eval (fun i => us.getD i 0) ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env oc cv.levelParams.length (fun i => us.getD i 0) []
          ty' (.sort u)) →
      Q (true, 0#32, ()) m') :
    sfLeanCheckConstantValRealSpec
      (fun p a b xs mx Qx Xx => mx.inter ro.mem = ∅ → Ψ_ad p a b xs mx Qx Xx)
      sfCheckNameLocalSpec (rt, 0#64, envRaw, cvalPtr, 1#32, opsRaw, ()) m Q
      (fun _ _ _ _ => False) := by
  have hB26 : minFloor + 26 * 129 * stepCost ≤ maxB := by
    have hEq : tcMemSafeDagConst 0 = 26 := by decide
    rwa [hEq] at hB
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
  refine st_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hcvC 0 (by simp) ?_)
  refine st_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hcvC 1 (by simp) ?_)
  refine st_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hcvC 2 (by simp) ?_)
  refine st_spec_to_lkCps (st_checkName_local_sound (cv := ⟨nm, lps, ty⟩) (env := env) hOpsAl
    hAddrs hRootsSub hQi hTl hSnd0 hCmp0 ⟨np0, lp, tp, hcvC, hnm, hlps, hty⟩ hRcvR hnm hRnp
    hRun fun e1 hFreshFn => ?_)
  refine st_expectOk_enter (fun he1 => hErr e1 m he1) fun h10 => ?_
  have hFresh := hFreshFn h10
  refine st_spec_to_lkCps (v2NonInd_checkDupUnivParams_nodup hRun.2.2.2.2.2.2.1 hinv0
    (heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, bagAdd]; omega) hRlp) hlps
    fun e2 hNdFn => ?_)
  refine st_expectOk_enter (fun he2 => hErr e2 m he2) fun h20 => ?_
  have hNd := hNdFn h20
  refine st_spec_to_lkCps (st_run_checkStruct hty hRun fun e0s m1 hRun1 => ?_)
  have hinv1 := gfNi_run_liveHeapInv hRun1
  refine st_expectOk_enter (fun he0s => hErr e0s m1 he0s) fun _ => ?_
  refine st_spec_to_lkCps (v2NonInd_checkNoMf hinv1 hty fun e0 => ?_)
  refine st_expectOk_enter (fun he0 => hErr e0 m1 he0) fun _ => ?_
  refine st_spec_to_lkCps (v2NonInd_checkNoLb_lc hinv1 hty fun e1b hLcFn => ?_)
  refine st_expectOk_enter (fun he1b => hErr e1b m1 he1b) fun h1b0 => ?_
  have hLcTy := hLcFn h1b0
  -- Step 1: `check(ty, lps)` via `gfNi_adCheck_sound`!
  obtain ⟨Rops1, hmOps1, hSet1⟩ := gfNi_run_ops_cells hRun1
  refine st_expVal_enter ?_
  refine ⟨pChk, ctxRaw, 0#32, _,
    by unfold lkAddDeclTcOpsMem at hmOps1; rw [BitVec.add_zero]; fperm hmOps1, fun mw1 hmw1 => ?_⟩
  have hRun1w := hSet1 mw1 0#32
    (by unfold lkAddDeclTcOpsMem; rw [BitVec.add_zero] at hmw1; fperm hmw1)
  intro hDisj1
  refine gfNi_adCheck_sound deps api hL2Sub Ψ_tc Ψ1b ro Ψ_ad hΨm hΨA hΨtcM hΨ1bLe hPresL2 hMonoL2
    hB26 (fun h => hΨAd (Or.inl ⟨rfl, rfl⟩) h) hHkMv
    (fun hCont => hSafeChk hty hRtp hlps hRlp hRun1w hCont)
    hUses hmE hNonEmpty hRef hQi hTl hSnd0 hCmp0 hTriad hEnterInv hExitInv hty hRtp hlps hRlp
    hCohLvl hDisj1 hRun1w
    fun tyOfTy H1 ext1 ex1 hBag1 ed1 td1 err1 m2 hEd1 hle1 hRun2 hCic1 => ?_
  obtain ⟨Rops2, hmOps2, hSet2⟩ := gfNi_run_ops_cells hRun2
  refine ⟨err1, _, by unfold lkAddDeclTcOpsMem at hmOps2; fperm hmOps2, ?_⟩
  by_cases hb1 : err1 ≠ 0#32 ∨ tyOfTy = 0#64
  · rw [ite_eq_left hb1]
    have hecNe : (if err1 ≠ 0#32 then err1 else 13#32) ≠ 0#32 := by
      by_cases he : err1 ≠ 0#32
      · rwa [ite_eq_left he]
      · rw [ite_eq_right he]; decide
    by_cases ht1 : tyOfTy ≠ 0#64
    · rw [ite_eq_left ht1]; rw [ite_eq_right ht1] at hRun2
      exact st_run_dec_step hnd hHkM hRun2 fun _ _ m3 _ _ => by
        simp only [↓reduceIte]; exact hErr _ m3 hecNe
    · rw [ite_eq_right ht1]; simp only [↓reduceIte]; exact hErr _ m2 hecNe
  rw [ite_eq_right hb1]; simp only [Bool.true_eq_false, ↓reduceIte]
  have htNe : tyOfTy ≠ 0#64 := fun h => hb1 (Or.inr h)
  rw [ite_eq_right htNe] at hRun2
  obtain ⟨rE, ty', sortTy', hrE, hlcR, htrTy, htrSort, hwfTy, _, huseTy, _, hAllTy⟩ := hCic1 htNe
  have hRtyOf : HeapReach H1 (fun q => 0 < bagAdd (bagSingle tyOfTy) rest q) tyOfTy :=
    TwoZoneReach.root (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega)
  have hle1R : LkHeapLeOn (HeapReach H2 (fun q => 0 < rest q)) H2 H1 :=
    hle1.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
  have hty1 : LiveExprIn H1 tp ty := liveExprIn_mono_on hle1R (heapClosed_reach _ _) hRtp hty
  have hRtp1 : HeapReach H1 (fun q => 0 < bagAdd (bagSingle tyOfTy) rest q) tp :=
    heapReach_mono_roots (fun q hq => by dsimp only [bagAdd]; omega)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle1R
        (fun _ hq => TwoZoneReach.root hq) tp hRtp)
  -- Step 2: `ensure_sort(tyOfTy, ty)` via `gfNi_adEnsureSort_sound`!
  obtain ⟨Rops2b, hmOps2b, hSet2b⟩ := gfNi_run_ops_cells hRun2
  refine st_expVal_enter ?_
  refine ⟨pES, ctxRaw, err1, _, by unfold lkAddDeclTcOpsMem at hmOps2b; fperm hmOps2b,
    fun mw2 hmw2 => ?_⟩
  have hRun2w := hSet2b mw2 0#32 (by unfold lkAddDeclTcOpsMem; fperm hmw2)
  have ⟨hRef1, hQi1, hTl1, hSnd1, hCmp1⟩ := gfNi_ed_reflect_mono hRun2w.2.2.2.2.2.2.1.1.1 hEd1 hle1
    hRef hQi hTl hSnd0 hCmp0
  intro hDisj2
  refine gfNi_adEnsureSort_sound deps api hL2Sub Ψ_tc Ψ1b ro Ψ_ad hΨm hΨA hΨtcM hΨ1bLe hPresL2
    hMonoL2 hB26 (fun h => hΨAd (Or.inr ⟨rfl, rfl⟩) h) hHkMv
    (fun hCont => hSafeES hrE hRtyOf (Or.inr ⟨⟨ty, hty1⟩, hRtp1⟩) hRun2w hCont)
    hmE hNonEmpty hRef1 hQi1 hTl1 hSnd1 hCmp1 hTriad hEnterInv hExitInv hrE hRtyOf
    (Or.inr ⟨⟨ty, hty1⟩, hRtp1⟩) hlcR htrSort hAllTy hDisj2 hRun2w
    fun sRes H3 ext3 ex3 hBag3 ed3 td3 err3 m3 hEd3 hle3 hRun3 hEs3 => ?_
  have hEd13 : ed3.bag = ed.bag ∧ ed3.es = ed.es ∧ ed3.slots = ed.slots ∧ ed3.tl = ed.tl ∧
      ed3.ver = ed.ver ∧ (ed3.qi &&& 1#32) = (ed.qi &&& 1#32) :=
    ⟨hEd3.1.trans hEd1.1, hEd3.2.1.trans hEd1.2.1, hEd3.2.2.1.trans hEd1.2.2.1,
     hEd3.2.2.2.1.trans hEd1.2.2.2.1, hEd3.2.2.2.2.1.trans hEd1.2.2.2.2.1,
     hEd3.2.2.2.2.2.trans hEd1.2.2.2.2.2⟩
  have hle03 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed.bag rest))) H2 H3 :=
    st_le_trans_add1 hle1 (hEd1.1 ▸ hle3)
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
      refine st_run_dec_step hnd hHkM hRun3 fun _ _ m4 _ hRun4 => ?_
      simp only [↓reduceIte]
      exact st_run_dec_step hnd hHkM hRun4 fun _ _ m5 _ _ => hErr _ m5 hecNe
    · rw [ite_eq_right hs0]; simp only [↓reduceIte]
      have hsE : sRes = 0#64 := Classical.not_not.mp hs0
      rw [ite_eq_left hsE] at hRun3
      exact st_run_dec_step hnd hHkM hRun3 fun _ _ m4 _ _ => hErr _ m4 hecNe
  rw [ite_eq_right hb2]; simp only [Bool.true_eq_false, ↓reduceIte]
  have hsNe : sRes ≠ 0#64 := fun h => hb2 (Or.inr h)
  rw [ite_eq_right hsNe] at hRun3
  obtain ⟨_, u, _, _, _, hHasTy⟩ := hEs3 hsNe
  refine st_run_dec_step hnd hHkM hRun3 fun _ H4 m4 hle34 hRun4 => ?_
  refine st_run_dec_step hnd hHkM hRun4 fun _ H5 m5 hle45 hRun5 => ?_
  have hle05 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed.bag rest))) H2 H5 :=
    gfNi_le_trans (st_le_trans_add1 hle03 (hEd13.1 ▸ hle34)) (hEd13.1 ▸ hle45)
  exact hOk H5 ext3 ex3 hBag3 ed3 td3 err3 m5 ty' u hEd13 hle05 hRun5 hFresh hNd hLcTy
    htrTy hwfTy huseTy hHasTy

public theorem gfNi_checkValHasType_sound
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    {Frame : Type} (ro : RoState) (Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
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
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI cvalPtr valPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {cv : LkConstantVal} {valE : LkExpr}
    {ty' : VExpr} {u : VLevel} {okVal : List Nat → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag rest : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {errSlot : BitVec 32}
    {m : Mem 64} {Q : Post [.bool, i32]}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hHkMv : ∀ st hB mH, HookInv st hB mH →
      ∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          st hB mH)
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
    (hopsNe : opsRaw ≠ 0#64) (hUses : EnvUsesOnlyDeclared env)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hNonEmpty : ∀ lps0 : List LkName, ∃ us, us.length = lps0.length ∧ okVal us)
    (hRef : LkEnvDataReflectsLkEnv H ed lkenv)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci)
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
        (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc))
    (hEnterInv : ∀ {tc H0 ext0 ex0 hBag0 rest0 ed0 mH0 F_out0 lps0 m1}
        {le0 err0 : BitVec 32} {us : List Nat},
      let R_keep := bagAdd ex0 (bagAdd ed0.bag (bagAdd hBag0 rest0))
      tc ≠ 0#64 → us.length = lps0.length → okVal us →
      v2AlignEnvInv (H0, ext0) envRaw ed0 →
      LkEnvDataReflectsLkEnv H0 ed0 lkenv →
      ((ed0.qi &&& 1#32) != 0#32) = lkenv.quotInit → ed0.tl.toNat = lkenv.trustLevel →
      (∀ ent ∈ ed0.slots, (ent.state &&& 3#64) = 1#64 →
        ∃ (nm : LkName) (ci : LkConstInfo),
          LiveNameIn H0 ent.name nm ∧ ent.hash = nm.hash ∧
          LiveCInfoIn H0 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) →
      (∀ nm ci, lkenv.find? nm = some ci →
        ∃ ent ∈ ed0.slots, (ent.state &&& 3#64) = 1#64 ∧
          LiveNameIn H0 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H0 ent.cinfo ci) →
      (∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          (H0, ext0) hBag0 mH0) →
      m1.inter ro.mem = ∅ →
      v2NonIndTcAllocPostMem rt envRaw stRaw (blk + 400#64) tc H0 ext0 R_keep
        (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
         cell (t := i32) (opsRaw + 48#64) err0 ⋆
         (ed0.mem (H0, ext0) envRaw ⋆ Eq mH0 ⋆
          cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
          cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
          cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0)) m1 →
      ∃ (H1 : LkHeapMap) (Fr : Frame),
        LkHeapLeOn (HeapReach H0 (rcSupp R_keep)) H0 H1 ∧
        invH (fun i => us.getD i 0) tc H1 Fr .empty lps0 128 m1 ∧
        LiveFootprint H1 (HeapReach H1 (rcSupp R_keep)))
    (hExitInv : ∀ {tc H_tc Fr lps0 m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps0.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps0 128 m2 →
      v2NonIndTcFreePreMem rt stRaw (blk + 400#64) tc (opsRaw + 48#64) 0#64 H_tc m2)
    (hcv : cv.Realizes H LkPersistMap.empty cvalPtr)
    (hRcv : HeapReach H (fun q => 0 < rest q) cvalPtr)
    (hval : LiveExprIn H valPtr valE) (hRval : HeapReach H (fun q => 0 < rest q) valPtr)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H ext ex hBag ed td 0#32 errSlot m)
    (hErr : ∀ e m', e ≠ 0#32 → Q (false, e, ()) m')
    (hOk : ∀ (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag) (ed' : LkDecodeEnvData)
        (td' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64)
        (val' : VExpr),
      (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
       ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H' ext' ex' hBag' ed' td' 0#32 errOut m' →
      TrExprS env lkenv cv.levelParams .empty valE val' →
      val'.WF cv.levelParams.length 0 →
      val'.hasConst (fun n => (env.constants n).isNone) = false →
      (∀ us, us.length = cv.levelParams.length → okVal us →
        HasTypeCastB (fun k => k ≤ 8) bud env oc cv.levelParams.length (fun i => us.getD i 0) []
          val' ty') →
      Q (true, 0#32, ()) m') :
    sfLeanCheckValHasTypeRealSpec
      (fun p a b xs mx Qx Xx => mx.inter ro.mem = ∅ → Ψ_ad p a b xs mx Qx Xx)
      (rt, envRaw, cvalPtr, valPtr, 1#32, opsRaw, ()) m Q (fun _ _ _ _ => False) := by
  have hB26 : minFloor + 26 * 129 * stepCost ≤ maxB := by
    have hEq : tcMemSafeDagConst 0 = 26 := by decide
    rwa [hEq] at hB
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
  refine st_spec_to_lkCps (st_run_checkStruct hval hRun fun e0s m1 hRun1 => ?_)
  have hinv1 := gfNi_run_liveHeapInv hRun1
  refine st_expectOk_enter (fun he0s => hErr e0s m1 he0s) fun _ => ?_
  refine st_spec_to_lkCps (v2NonInd_checkNoMf hinv1 hval fun e0 => ?_)
  refine st_expectOk_enter (fun he0 => hErr e0 m1 he0) fun _ => ?_
  refine st_spec_to_lkCps (v2NonInd_checkNoLb_lc hinv1 hval fun e1b _ => ?_)
  refine st_expectOk_enter (fun he1b => hErr e1b m1 he1b) fun _ => ?_
  refine st_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv1 hcvC 1 (by simp) ?_)
  refine st_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv1 hcvC 2 (by simp) ?_)
  -- Step 1: `check(val, lps)` via `gfNi_adCheck_sound`!
  obtain ⟨Rops1, hmOps1, hSet1⟩ := gfNi_run_ops_cells hRun1
  refine st_expVal_enter ?_
  refine ⟨pChk, ctxRaw, errSlot, _,
    by unfold lkAddDeclTcOpsMem at hmOps1; rw [BitVec.add_zero]; fperm hmOps1, fun mw1 hmw1 => ?_⟩
  have hRun1w := hSet1 mw1 0#32
    (by unfold lkAddDeclTcOpsMem; rw [BitVec.add_zero] at hmw1; fperm hmw1)
  intro hDisj1
  refine gfNi_adCheck_sound deps api hL2Sub Ψ_tc Ψ1b ro Ψ_ad hΨm hΨA hΨtcM hΨ1bLe hPresL2 hMonoL2
    hB26 (fun h => hΨAd (Or.inl ⟨rfl, rfl⟩) h) hHkMv
    (fun hCont => hSafeChk hval hRval hlps hRlp hRun1w hCont)
    hUses hmE hNonEmpty hRef hQi hTl hSnd0 hCmp0 hTriad hEnterInv hExitInv hval hRval hlps hRlp
    hCohLvlVal hDisj1 hRun1w
    fun valTy H1 ext1 ex1 hBag1 ed1 td1 err1 m2 hEd1 hle1 hRun2 hCic1 => ?_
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
      exact st_run_dec_step hnd hHkM hRun2 fun _ _ m3 _ _ => by
        simp only [↓reduceIte]; exact hErr _ m3 hecNe
    · rw [ite_eq_right hv1]; simp only [↓reduceIte]; exact hErr _ m2 hecNe
  rw [ite_eq_right hb1]; simp only [Bool.true_eq_false, ↓reduceIte]
  have hvNe : valTy ≠ 0#64 := fun h => hb1 (Or.inr h)
  rw [ite_eq_right hvNe] at hRun2
  obtain ⟨rE, val', valTy', hrE, hlcR, htrVal, htrValTy, hwfVal, _, huseVal, _, hAllVal⟩ :=
    hCic1 hvNe
  have hRvalTy : HeapReach H1 (fun q => 0 < bagAdd (bagSingle valTy) rest q) valTy :=
    TwoZoneReach.root (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega)
  have hle1R : LkHeapLeOn (HeapReach H (fun q => 0 < rest q)) H H1 :=
    hle1.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
  have hty1 : LiveExprIn H1 tp ty := liveExprIn_mono_on hle1R (heapClosed_reach _ _) hRtp hty
  have hRtp1 : HeapReach H1 (fun q => 0 < bagAdd (bagSingle valTy) rest q) tp :=
    heapReach_mono_roots (fun q hq => by dsimp only [bagAdd]; omega)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle1R
        (fun _ hq => TwoZoneReach.root hq) tp hRtp)
  -- Step 2: `is_def_eq(valTy, ty)` via `gfNi_adIsDefEq_sound`!
  obtain ⟨Rops2b, hmOps2b, hSet2b⟩ := gfNi_run_ops_cells hRun2
  refine st_expBool_enter ?_
  refine ⟨pDE, ctxRaw, err1, _, by unfold lkAddDeclTcOpsMem at hmOps2b; fperm hmOps2b,
    fun mw2 hmw2 => ?_⟩
  have hRun2w := hSet2b mw2 0#32 (by unfold lkAddDeclTcOpsMem; fperm hmw2)
  have ⟨hRef1, hQi1, hTl1, hSnd1, hCmp1⟩ := gfNi_ed_reflect_mono hRun2w.2.2.2.2.2.2.1.1.1 hEd1 hle1
    hRef hQi hTl hSnd0 hCmp0
  intro hDisj2
  refine gfNi_adIsDefEq_sound deps api hL2Sub Ψ_tc Ψ1b ro Ψ_ad hΨm hΨA hΨtcM hΨ1bLe hPresL2
    hMonoL2 hB26 (fun h => hΨAd (Or.inr ⟨rfl, rfl⟩) h) hHkMv
    (fun hCont => hSafeDE hrE hRvalTy hty1 hRtp1 hRun2w hCont)
    hmE hRef1 hQi1 hTl1 hSnd1 hCmp1 hTriad hEnterInv hExitInv hrE hRvalTy hty1 hRtp1 hlcR hlcTy
    htrValTy htrTy
    (fun us hlen hok =>
      let ⟨hcohR, _, w, hBw, hVT⟩ := hAllVal us hlen hok
      let ⟨hcohT, _, hTS⟩ := hCohTy us hlen hok
      ⟨hcohR, hcohT, w, u, hBw, hVT, hTS⟩)
    hDisj2 hRun2w fun deqRes H3 ext3 ex3 hBag3 ed3 td3 err3 m3 hEd3 hle3 hRun3 hDeq3 => ?_
  have hEd13 : ed3.bag = ed.bag ∧ ed3.es = ed.es ∧ ed3.slots = ed.slots ∧ ed3.tl = ed.tl ∧
      ed3.ver = ed.ver ∧ (ed3.qi &&& 1#32) = (ed.qi &&& 1#32) :=
    ⟨hEd3.1.trans hEd1.1, hEd3.2.1.trans hEd1.2.1, hEd3.2.2.1.trans hEd1.2.2.1,
     hEd3.2.2.2.1.trans hEd1.2.2.2.1, hEd3.2.2.2.2.1.trans hEd1.2.2.2.2.1,
     hEd3.2.2.2.2.2.trans hEd1.2.2.2.2.2⟩
  have hle03 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H3 :=
    st_le_trans_add1 hle1 (hEd1.1 ▸ hle3)
  obtain ⟨Rops3, hmOps3, _⟩ := gfNi_run_ops_cells hRun3
  refine ⟨err3, _, by unfold lkAddDeclTcOpsMem at hmOps3; fperm hmOps3, ?_⟩
  by_cases herr3 : err3 ≠ 0#32
  · rw [ite_eq_left herr3]; simp only [↓reduceIte]
    exact st_run_dec_step hnd hHkM hRun3 fun _ _ m4 _ _ => hErr _ m4 herr3
  rw [ite_eq_right herr3]; simp only [Bool.true_eq_false, ↓reduceIte]
  refine st_run_dec_step hnd hHkM hRun3 fun _ H4 m4 hle34 hRun4 => ?_
  have hle04 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H4 :=
    gfNi_le_trans hle03 (hEd13.1 ▸ hle34)
  by_cases hne0 : deqRes ≠ 0#32
  · rw [decide_eq_true hne0]; simp only [Bool.true_eq_false, ↓reduceIte]
    exact hOk H4 ext3 ex3 hBag3 ed3 td3 err3 m4 val' hEd13 hle04 hRun4 htrVal hwfVal huseVal
      fun us hlen hok =>
        let ⟨_, hValT, _⟩ := hAllVal us hlen hok
        let ⟨_, hBu', hDeq⟩ := hDeq3 hne0 us hlen hok
        .defeq hBu' hDeq hValT
  · rw [decide_eq_false hne0]; simp only [↓reduceIte]; exact hErr 3#32 m4 (by decide)

/-! ## 2. Fallback-Branch (`¬ hIn8`) `checkConstantVal` & `checkValHasType` on `v2AdAlignRunMem` -/

public theorem gfNi_checkConstantVal_fallback
    (ro : RoState) (Ψ_ad : CodeSpecEnv)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI cvalPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {addrs : LkTcCallbackAddrs} {lkenv : LkEnv} {env : Spec.VEnv} {cv : LkConstantVal}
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
    (hChkTr : ∀ {ePtr lpPtr : BitVec 64} {eE : LkExpr} {m0 : Mem 64},
      LiveExprIn H2 ePtr eE → HeapReach H2 (fun q => 0 < rest q) ePtr →
      LiveLpsIn H2 lpPtr cv.levelParams → HeapReach H2 (fun q => 0 < rest q) lpPtr →
      cv.levelParams.Nodup → lkExprLC eE → m0.inter ro.mem = ∅ →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv rest F_out H2 ext ex hBag ed td 0#32 0#32 m0 →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, 1#32, ePtr, lpPtr, opsRaw + 48#64, ()) m0
        (fun (r, ()) _ => r ≠ 0#64 →
          (∃ e', TrExprS env lkenv cv.levelParams .empty eE e' ∧
            e'.WF cv.levelParams.length 0 ∧
            e'.hasConst (fun n => (env.constants n).isNone) = false) ∧
          (∀ u, cv.levelParams = [u] → env.constants vNameEq = some ⟨1, vEqType⟩ →
            env.constants vNameQuot ≠ none → LkExprIsQuotSoundTypeAny u eE →
            LkExprIsQuotSoundType u eE))
        (fun _ _ _ _ => False))
    (hcv : cv.Realizes H2 LkPersistMap.empty cvalPtr)
    (hRcvR : HeapReach H2 Roots cvalPtr)
    (hRcv : HeapReach H2 (fun q => 0 < rest q) cvalPtr)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H2 ext ex hBag ed td 0#32 0#32 m)
    (hErr : ∀ e m', e ≠ 0#32 → Q (false, e, ()) m')
    (hOk : ∀ (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag) (ed' : LkDecodeEnvData)
        (td' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64)
        (ty' : VExpr),
      (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
       ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) →
      LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed.bag rest))) H2 H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H' ext' ex' hBag' ed' td' 0#32 errOut m' →
      lkenv.find? cv.name = none → cv.levelParams.Nodup →
      TrExprS env lkenv cv.levelParams .empty cv.type ty' →
      ty'.WF cv.levelParams.length 0 →
      ty'.hasConst (fun n => (env.constants n).isNone) = false →
      (∀ u, cv.levelParams = [u] → env.constants vNameEq = some ⟨1, vEqType⟩ →
        env.constants vNameQuot ≠ none → LkExprIsQuotSoundTypeAny u cv.type →
        LkExprIsQuotSoundType u cv.type) →
      Q (true, 0#32, ()) m') :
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
  refine st_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hcvC 0 (by simp) ?_)
  refine st_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hcvC 1 (by simp) ?_)
  refine st_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hcvC 2 (by simp) ?_)
  refine st_spec_to_lkCps (st_checkName_local_sound (cv := ⟨nm, lps, ty⟩) (env := env) hOpsAl
    hAddrs hRootsSub hQi hTl hSnd0 hCmp0 ⟨np0, lp, tp, hcvC, hnm, hlps, hty⟩ hRcvR hnm hRnp
    hRun fun e1 hFreshFn => ?_)
  refine st_expectOk_enter (fun he1 => hErr e1 m he1) fun h10 => ?_
  have hFresh := hFreshFn h10
  refine st_spec_to_lkCps (v2NonInd_checkDupUnivParams_nodup hRun.2.2.2.2.2.2.1 hinv0
    (heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, bagAdd]; omega) hRlp) hlps
    fun e2 hNdFn => ?_)
  refine st_expectOk_enter (fun he2 => hErr e2 m he2) fun h20 => ?_
  have hNd := hNdFn h20
  refine st_spec_to_lkCps (st_run_checkStruct hty hRun fun e0s m1 hRun1 => ?_)
  have hinv1 := gfNi_run_liveHeapInv hRun1
  refine st_expectOk_enter (fun he0s => hErr e0s m1 he0s) fun _ => ?_
  refine st_spec_to_lkCps (v2NonInd_checkNoMf hinv1 hty fun e0 => ?_)
  refine st_expectOk_enter (fun he0 => hErr e0 m1 he0) fun _ => ?_
  refine st_spec_to_lkCps (v2NonInd_checkNoLb_lc hinv1 hty fun e1b hLcFn => ?_)
  refine st_expectOk_enter (fun he1b => hErr e1b m1 he1b) fun h1b0 => ?_
  have hLcTy := hLcFn h1b0
  obtain ⟨Rops1, hmOps1, hSet1⟩ := gfNi_run_ops_cells hRun1
  refine st_expVal_enter ?_
  refine ⟨pChk, ctxRaw, 0#32, _,
    by unfold lkAddDeclTcOpsMem at hmOps1; rw [BitVec.add_zero]; fperm hmOps1, fun mw1 hmw1 => ?_⟩
  have hRun1w := hSet1 mw1 0#32
    (by unfold lkAddDeclTcOpsMem; rw [BitVec.add_zero] at hmw1; fperm hmw1)
  intro hDisj1
  let Qs : Bool → Post [i64] := fun
    | false => fun (r, ()) m2 =>
      ∃ H1 ext1 ex1 hBag1 ed1 td1 err1,
        (ed1.bag = ed.bag ∧ ed1.es = ed.es ∧ ed1.slots = ed.slots ∧ ed1.tl = ed.tl ∧
         ed1.ver = ed.ver ∧ (ed1.qi &&& 1#32) = (ed.qi &&& 1#32)) ∧
        LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed.bag rest))) H2 H1 ∧
        (r ≠ 0#64 → ∃ rE, LiveExprIn H1 r rE) ∧
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H1 ext1 ex1 hBag1
          ed1 td1 0#32 err1 m2
    | true => fun (r, ()) _ => r ≠ 0#64 →
      (∃ e', TrExprS env lkenv lps .empty ty e' ∧ e'.WF lps.length 0 ∧
        e'.hasConst (fun n => (env.constants n).isNone) = false) ∧
      (∀ u, lps = [u] → env.constants vNameEq = some ⟨1, vEqType⟩ →
        env.constants vNameQuot ≠ none → LkExprIsQuotSoundTypeAny u ty →
        LkExprIsQuotSoundType u ty)
  have hAll : ∀ b : Bool, Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
      (ctxRaw, envRaw, 1#32, tp, lp, opsRaw + 48#64, ()) mw1 (Qs b) (fun _ _ _ _ => False) := by
    intro b; cases b with
    | false =>
      exact hSafeChk hty hRtp hlps hRlp hRun1w fun r H1 ext1 ex1 hBag1 ed1 td1 err1 m2 hEd1
        hle1 hRes hRun2 => ⟨H1, ext1, ex1, hBag1, ed1, td1, err1, hEd1, hle1, hRes, hRun2⟩
    | true => exact hChkTr hty hRtp hlps hRlp hNd hLcTy hDisj1 hRun1w
  refine hΨm _ _ _ _ _ _ _ (hΨA hAll) fun ⟨tyOfTy, ⟨⟩⟩ m2 hall => ?_
  obtain ⟨H1, ext1, ex1, hBag1, ed1, td1, err1, hEd1, hle1, hRes1, hRun2⟩ := hall false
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
      exact st_run_dec_step hnd hHkM hRun2 fun _ _ m3 _ _ => by
        simp only [↓reduceIte]; exact hErr _ m3 hecNe
    · rw [ite_eq_right ht1]; simp only [↓reduceIte]; exact hErr _ m2 hecNe
  rw [ite_eq_right hb1]; simp only [Bool.true_eq_false, ↓reduceIte]
  have htNe : tyOfTy ≠ 0#64 := fun h => hb1 (Or.inr h)
  rw [ite_eq_right htNe] at hRun2
  obtain ⟨⟨ty', htrTy, hwfTy, huseTy⟩, hQs438⟩ := hall true htNe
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
  refine st_expVal_enter ?_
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
    st_le_trans_add1 hle1 (hEd1.1 ▸ hle3)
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
      refine st_run_dec_step hnd hHkM hRun3 fun _ _ m4 _ hRun4 => ?_
      simp only [↓reduceIte]
      exact st_run_dec_step hnd hHkM hRun4 fun _ _ m5 _ _ => hErr _ m5 hecNe
    · rw [ite_eq_right hs0]; simp only [↓reduceIte]
      have hsE : sRes = 0#64 := Classical.not_not.mp hs0
      rw [ite_eq_left hsE] at hRun3
      exact st_run_dec_step hnd hHkM hRun3 fun _ _ m4 _ _ => hErr _ m4 hecNe
  rw [ite_eq_right hb2]; simp only [Bool.true_eq_false, ↓reduceIte]
  have hsNe : sRes ≠ 0#64 := fun h => hb2 (Or.inr h)
  rw [ite_eq_right hsNe] at hRun3
  refine st_run_dec_step hnd hHkM hRun3 fun _ H4 m4 hle34 hRun4 => ?_
  refine st_run_dec_step hnd hHkM hRun4 fun _ H5 m5 hle45 hRun5 => ?_
  have hle05 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed.bag rest))) H2 H5 :=
    gfNi_le_trans (st_le_trans_add1 hle03 (hEd13.1 ▸ hle34)) (hEd13.1 ▸ hle45)
  exact hOk H5 ext3 ex3 hBag3 ed3 td3 err3 m5 ty' hEd13 hle05 hRun5 hFresh hNd htrTy hwfTy
    huseTy hQs438

public theorem gfNi_checkValHasType_fallback
    (ro : RoState) (Ψ_ad : CodeSpecEnv)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI cvalPtr valPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {cv : LkConstantVal} {valE : LkExpr}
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
    (hopsNe : opsRaw ≠ 0#64) (hNd : cv.levelParams.Nodup)
    (hChkTr : ∀ {ePtr lpPtr : BitVec 64} {eE : LkExpr} {m0 : Mem 64},
      LiveExprIn H ePtr eE → HeapReach H (fun q => 0 < rest q) ePtr →
      LiveLpsIn H lpPtr cv.levelParams → HeapReach H (fun q => 0 < rest q) lpPtr →
      cv.levelParams.Nodup → lkExprLC eE → m0.inter ro.mem = ∅ →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv rest F_out H ext ex hBag ed td 0#32 0#32 m0 →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, 1#32, ePtr, lpPtr, opsRaw + 48#64, ()) m0
        (fun (r, ()) _ => r ≠ 0#64 →
          (∃ e', TrExprS env lkenv cv.levelParams .empty eE e' ∧
            e'.WF cv.levelParams.length 0 ∧
            e'.hasConst (fun n => (env.constants n).isNone) = false) ∧
          (∀ u, cv.levelParams = [u] → env.constants vNameEq = some ⟨1, vEqType⟩ →
            env.constants vNameQuot ≠ none → LkExprIsQuotSoundTypeAny u eE →
            LkExprIsQuotSoundType u eE))
        (fun _ _ _ _ => False))
    (hcv : cv.Realizes H LkPersistMap.empty cvalPtr)
    (hRcv : HeapReach H (fun q => 0 < rest q) cvalPtr)
    (hval : LiveExprIn H valPtr valE) (hRval : HeapReach H (fun q => 0 < rest q) valPtr)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H ext ex hBag ed td 0#32 errSlot m)
    (hErr : ∀ e m', e ≠ 0#32 → Q (false, e, ()) m')
    (hOk : ∀ (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag) (ed' : LkDecodeEnvData)
        (td' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64)
        (val' : VExpr),
      (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
       ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H' ext' ex' hBag' ed' td' 0#32 errOut m' →
      TrExprS env lkenv cv.levelParams .empty valE val' →
      val'.WF cv.levelParams.length 0 →
      val'.hasConst (fun n => (env.constants n).isNone) = false →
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
  refine st_spec_to_lkCps (st_run_checkStruct hval hRun fun e0s m1 hRun1 => ?_)
  have hinv1 := gfNi_run_liveHeapInv hRun1
  refine st_expectOk_enter (fun he0s => hErr e0s m1 he0s) fun _ => ?_
  refine st_spec_to_lkCps (v2NonInd_checkNoMf hinv1 hval fun e0 => ?_)
  refine st_expectOk_enter (fun he0 => hErr e0 m1 he0) fun _ => ?_
  refine st_spec_to_lkCps (v2NonInd_checkNoLb_lc hinv1 hval fun e1b hLcFn => ?_)
  refine st_expectOk_enter (fun he1b => hErr e1b m1 he1b) fun h1b0 => ?_
  have hLcVal := hLcFn h1b0
  refine st_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv1 hcvC 1 (by simp) ?_)
  refine st_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv1 hcvC 2 (by simp) ?_)
  obtain ⟨Rops1, hmOps1, hSet1⟩ := gfNi_run_ops_cells hRun1
  refine st_expVal_enter ?_
  refine ⟨pChk, ctxRaw, errSlot, _,
    by unfold lkAddDeclTcOpsMem at hmOps1; rw [BitVec.add_zero]; fperm hmOps1, fun mw1 hmw1 => ?_⟩
  have hRun1w := hSet1 mw1 0#32
    (by unfold lkAddDeclTcOpsMem; rw [BitVec.add_zero] at hmw1; fperm hmw1)
  intro hDisj1
  let Qs : Bool → Post [i64] := fun
    | false => fun (r, ()) m2 =>
      ∃ H1 ext1 ex1 hBag1 ed1 td1 err1,
        (ed1.bag = ed.bag ∧ ed1.es = ed.es ∧ ed1.slots = ed.slots ∧ ed1.tl = ed.tl ∧
         ed1.ver = ed.ver ∧ (ed1.qi &&& 1#32) = (ed.qi &&& 1#32)) ∧
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H1 ∧
        (r ≠ 0#64 → ∃ rE, LiveExprIn H1 r rE) ∧
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H1 ext1 ex1 hBag1
          ed1 td1 0#32 err1 m2
    | true => fun (r, ()) _ => r ≠ 0#64 →
      (∃ e', TrExprS env lkenv lps .empty valE e' ∧ e'.WF lps.length 0 ∧
        e'.hasConst (fun n => (env.constants n).isNone) = false) ∧
      (∀ u, lps = [u] → env.constants vNameEq = some ⟨1, vEqType⟩ →
        env.constants vNameQuot ≠ none → LkExprIsQuotSoundTypeAny u valE →
        LkExprIsQuotSoundType u valE)
  have hAll : ∀ b : Bool, Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
      (ctxRaw, envRaw, 1#32, valPtr, lp, opsRaw + 48#64, ()) mw1 (Qs b) (fun _ _ _ _ => False) := by
    intro b; cases b with
    | false =>
      exact hSafeChk hval hRval hlps hRlp hRun1w fun r H1 ext1 ex1 hBag1 ed1 td1 err1 m2 hEd1
        hle1 hRes hRun2 => ⟨H1, ext1, ex1, hBag1, ed1, td1, err1, hEd1, hle1, hRes, hRun2⟩
    | true => exact hChkTr hval hRval hlps hRlp hNd hLcVal hDisj1 hRun1w
  refine hΨm _ _ _ _ _ _ _ (hΨA hAll) fun ⟨valTy, ⟨⟩⟩ m2 hall => ?_
  obtain ⟨H1, ext1, ex1, hBag1, ed1, td1, err1, hEd1, hle1, hRes1, hRun2⟩ := hall false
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
      exact st_run_dec_step hnd hHkM hRun2 fun _ _ m3 _ _ => by
        simp only [↓reduceIte]; exact hErr _ m3 hecNe
    · rw [ite_eq_right hv1]; simp only [↓reduceIte]; exact hErr _ m2 hecNe
  rw [ite_eq_right hb1]; simp only [Bool.true_eq_false, ↓reduceIte]
  have hvNe : valTy ≠ 0#64 := fun h => hb1 (Or.inr h)
  rw [ite_eq_right hvNe] at hRun2
  obtain ⟨⟨val', htrVal, hwfVal, huseVal⟩, _⟩ := hall true hvNe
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
  refine st_expBool_enter ?_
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
    st_le_trans_add1 hle1 (hEd1.1 ▸ hle3)
  obtain ⟨Rops3, hmOps3, _⟩ := gfNi_run_ops_cells hRun3
  refine ⟨err3, _, by unfold lkAddDeclTcOpsMem at hmOps3; fperm hmOps3, ?_⟩
  by_cases herr3 : err3 ≠ 0#32
  · rw [ite_eq_left herr3]; simp only [↓reduceIte]
    exact st_run_dec_step hnd hHkM hRun3 fun _ _ m4 _ _ => hErr _ m4 herr3
  rw [ite_eq_right herr3]; simp only [Bool.true_eq_false, ↓reduceIte]
  refine st_run_dec_step hnd hHkM hRun3 fun _ H4 m4 hle34 hRun4 => ?_
  have hle04 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H4 :=
    gfNi_le_trans hle03 (hEd13.1 ▸ hle34)
  by_cases hne0 : deqRes ≠ 0#32
  · rw [decide_eq_true hne0]; simp only [Bool.true_eq_false, ↓reduceIte]
    exact hOk H4 ext3 ex3 hBag3 ed3 td3 err3 m4 val' hEd13 hle04 hRun4 htrVal hwfVal huseVal
  · rw [decide_eq_false hne0]; simp only [↓reduceIte]; exact hErr 3#32 m4 (by decide)


#assert_std3 gfNi_le_trans
#assert_std3 gfNi_run_liveHeapInv
#assert_std3 gfNi_run_edMem
#assert_std3 gfNi_run_ops_cells
#assert_std3 gfNi_ed_reflect_mono
#assert_std3 gfNi_run_envExtSplit
#assert_std3 gfNi_init_slots_of_loopInv
#assert_std3 gfNi_run_to_wf
#assert_std3 gfNi_storeConst0_true
#assert_std3 gfNi_addConst_cic_step
#assert_std3 gfNi_checkConstantVal_sound
#assert_std3 gfNi_checkValHasType_sound
#assert_std3 gfNi_checkConstantVal_fallback
#assert_std3 gfNi_checkValHasType_fallback

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndCloseWalk
