/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksCache
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatFileOps
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitDefEqOps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3a
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3b
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3c
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart4
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2PolyRel
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arbitrary-Circuit Live Kissat `lk_sf_v2_check_decl_hooks` — Shard 3: Sound `AkfTcInv` Ops
(`SingleFile/UnivV2ArbCircuitDeclHooksOps`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option framecalc.check true`, `set_option autoImplicit false`, `XPost := False`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Provides:
1. `akf_psetInsert_defEq_ok`: arbitrary-capacity (rehash + insert) sound `.defEq` pset insert.
2. `AkfTcInv` runtime/state primitives: `akf_setErr_ok`, `akf_scopedEnter_ok`, `akf_recExit_ok`,
   `akf_tcErrCode_ok`, `akf_ensureErr_ok`, `akf_failOom_ok`, `akf_fail_ok`, `akf_inc_ok`,
   `akf_dec_ok`, `akf_decObj_ok`, `akf_clean_ok`, `akf_adoptErrNe0_zero`,
   `akf_adoptErrNe0_nz` (reusing `kf_dec1N_ok` from `UnivV2LiveKissatFileOps`).
3. `AkfTcInv` expr/level/vec primitives: `akf_litType_ok`, `akf_inst1_ok`,
   `akf_instRev_ok`, `akf_instLParams_ok`, `akf_u64VecAlloc_ok`, `akf_u64VecFill_exact_ok`,
   `akf_u64VecFree_ok`, `akf_exprEqv_ok`, `akf_normZero_ok`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksOps

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap (MultiHeapInv RegionEntry SameRegionsGeom
  MultiMayOom)
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Runtime.ProofsLeanObj2 (lkMkStringHdr)
open Runtime.ProofsLeanObjDec Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Core.ProofsCoreAlgReplace (lkExprAppNumArgs)
open Core.ProofsCoreAlgExprHelpers (lkLitTypeBytes lkFreshAsciiStrObj)
open Core.ProofsCoreAlgExprMap (LkExprPairEntryVal lkExprPsetHdrMem lkExprPsetBufFoot)
open Core.ProofsCoreAlgExprMap2 (lkExprPsetCanonPair)
open Env.Spec
open Env.QuotProofs (lkCps)
open Spec Spec.Model Spec.TcEnvMetaCastCore
open TypeChecker.Spec
open TypeChecker.LocalCtxProofs (lkLocalCtxMem lkNameGenMem)
open TypeChecker.EngineProofs (lkTypeCheckerMem lkKernelDiagMem)
open TypeChecker.EngineWpState (lkTcEnvVerTag lkTcU64VecAllocSpec lkTcU64VecFillFwdSpec
  lkTcU64VecFillRevSpec lkTcU64VecFreeSpec)
open TypeChecker.EngineWpCore
  (scopedRecDepthEnter scopedRecDepthExit mTcErrCode mTcEnsureErr mTcFail mTcFailOom
   mAdoptTcRes cDec)
open TypeChecker.EngineWpDefEq3 (leanTcDefEqCoreClean)
open TypeChecker.EngineWpFullRec (lkTcFullRecMod lkTcFullRecExterns)
open TypeChecker.EngineWpFullCic (lkMDataDepth)
open Kernel FullWpCanon FullWpL2Api
open UnivHeapDen hiding LkHeapDen
open UnivTcCicRuntimeWpBase (LkExprEmptyMData lkHeapObjsMem_to_levelMemAt)
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpCtors (lkNameMkStrExtSpec lkExprMkConstExtSpec)
open UnivTcCicEnvWpMaps (lkLitTypeLiveSpec)
open UnivTcCicEnvWpInv (SfTcDyn SfTcCaches SfPsetState SfPsetSlot SfPsetSemOk)
open UnivTcCicEnvWpCacheBase
  (sfGetPset sfSetPset sfRestPsetMem sfTcCaches_pset_focus sfTcCaches_pset_unfocus
   sfTcCaches_bufLive_same_pset psetBufFoot_to_region psetCountUsed_set_empty
   lkZoneCore_swap_ext)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf
  lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_unpack_mh)
open UnivTcCicEnvWpFreshRc (LkFreshRcOk lkFreshRcOk_init lkFreshRcOk_to_heapLe
  lkFreshRcOk_alloc lkFreshRcOk_add_scalar lkFresh_nameMkStr_step lkFresh_exprMkConst_step
  lkFreshRcOk_to_csSzWf)
open UnivTcCicUnifiedWpBase (rcUnit sfTcCachesMapRc sfPsetSlotRc SfPsetState01 SfPsetSlabWf)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull heapReach_mono_root heapReach_of_heapLeOn
  LkRcInv LkHeapMpzWf bufA bufF BufTok u64VecMem)
open UnivAlgExprWpInstCore (lkExprMaxSubMDataDepth lkListMaxMDataDepth LkExprListLiveBvr)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcDefEqDeltaWpBase (LkHeapNoDanglingH LkLiveObjAtH LiveFootprint liveFootprint_reach
  liveExprIn_liveObjAtH lkLiveObjAtH_mono_on LiveLevelsIn liveLevelsIn_mono)
open UnivTcTotalTermBase (MsStep msStep_refl msStep_of_heapExt msStep_weaken_add1 RcReachMs
  lkExprGetAppFn SfMemSafeCachesWf SfMemSafePairOk sfMemSafeCachesWf_mono_on LiveLctxChainMemSafe
  liveLctxChainMemSafe_mono_on)
open UnivTcTotalTermEnv (msLocRc AllocFramedIn)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe LkHeapMpzBoundLe)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_compiledCalleeEnv
  sfAssemblyCore_whnfRecCompiledSpecs)
open UnivMpzBoundLeBase
open UnivMpzBoundLeCache (lkLiveHeapInv_of_sub)
open UnivMpzBoundLeNats (LkExprNatsBound LkNameNatsBound LkLevelNatsBound
  liveNameIn_to_natsBound liveLevelsIn_to_natsBound
  liveExprIn_to_natsBound liveExprIn_natsBound_mpzOnReach lkHeapMpzBoundWfOnReach_rcAdd1)
open UnivMpzBoundLeReach
open UnivMpzBoundLeMapRc (LkMapHeapRcWfLe lkExprPsetInsertRcLeSpec)
open UnivMpzBoundLeInstCore (lkExprInstantiate1LeSpec lkExprInstantiateRevLeSpec)
open UnivMpzBoundLeCoreOps (lkAlgLe_inc lkAlgLe_freshRcOk_to_algLe lkAlgLe_split_multiHeap_sub)
open UnivMpzBoundLePin (lkAlgLe_dec)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_asm sfMpzBoundLe_lift_extra
  sfMpzBoundLeExtraSpecs)
open UnivMpzBoundLePart1Cache
  (lkExprSubHeap lkExprSubHeap_sub lkExprSubHeap_liveExpr lkExprSubHeap_tcWf
   liveExprIn_of_strictSub)
open UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckDisj5)
open UnivV2Tc4Part2PolyRel (v2ExprInstRel v2ExprInstRel_natsBound)
open UnivV2Tc4Part2PolyExprBase (lkExprInstantiateLParamsPinLeSpec)
open UnivV2Tc4Part2PolyInst (v2Tc4_sfCanonΓL1_has_expr_inst_lparams_pin)
open UnivV2LiveKissatHitDefEqBase
open UnivV2LiveKissatHitDefEqOps
open UnivV2LiveKissatFileCache
open UnivV2LiveKissatFileOps (kfLitTyExpr kf_dec1N_ok)
open UnivV2ArbCircuitDeclHooksBase
open UnivV2ArbCircuitDeclHooksCache
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2ArbCircuitDeclHooksOps leaked arch imports: {arch.toList}"

local macro "mfn" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

local macro "mext" : tactic =>
  `(tactic| (dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mfn))

local macro "mem_extra_idx_kfo" n:num : tactic =>
  `(tactic| (unfold sfMpzBoundLeExtraSpecs
             iterate $n apply List.mem_cons_of_mem
             exact List.mem_cons_self))

/-! ## 1. Arbitrary-Capacity Sound `.defEq` Pset Insertion (`akf_psetInsert_defEq_ok`) -/

private theorem kfo_psetInsert_step_ok {progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv
    H R A F d k
    a aE b bE a' b' T} {Q : Post [i32]}
    {mF mExt mEnv : Mem 64} {H_real : LkHeapMap} {dyn : SfTcDyn} {cs : SfTcCaches}
    {R_pin R_ext : BitVec 64 → Nat} {A_ext : AllocMap}
    {ngPfx ngIdx : BitVec 64} {pfxNm : LkName} {lctxNodes : List (BitVec 64)}
    (hC : AkfCacheInv progNat fuelNat workCap bud env oc lkenv H_real cs)
    (hmF : F mF) (hAF : AllocFramedIn A mF) (hFr : LkExtFramed A (Eq mF))
    (hmExt : extInv H_real R_ext A_ext mExt) (hmEnv : SfEnvCovPinned cfg H_real mEnv)
    (hRaw : RawBaseFramedIn cfg rawBase mEnv)
    (hSub : LkHeapStrictSub H H_real
      (rcSupp (fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p)))
    (hdisjRE : ∀ p, rawBase p = none ∨ A_ext p = none)
    (hwf : LkHeapWf H_real) (hnd : LkHeapNoDanglingH H_real)
    (hmd : ∀ p ex, LiveExprIn H_real p ex → lkMDataDepth ex ≤ cfg.M ∧ LkExprEmptyMData ex)
    (hmpz : LkHeapMpzWf H_real) (hmpzLe : LkHeapMpzBoundLe H_real)
    (hcsSz : ∀ p o, H_real p = some o → LkObjCsSzWf o)
    (hrc : LkRcInv H_real
      (fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p))
    (hLive : ∀ p, rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) +
        rcFull cfg.R_env R q) p → LkLiveObjAtH H_real p)
    (hcsWf : SfMemSafeCachesWf H_real R_pin cs) (hfl : dyn.fl.toNat ≤ k)
    (herr0 : dyn.err = 0#32 → dyn.d1 = 0#64 ∧ dyn.d2 = 0#64 ∧ dyn.dn = 0#64)
    (hd1 : LkLiveObjAtH H_real dyn.d1) (hd2 : LkLiveObjAtH H_real dyn.d2)
    (hd3 : LkLiveObjAtH H_real dyn.dn) (hlen : lctxNodes.length = d)
    (hch : LiveLctxChainMemSafe H_real lctxNodes dyn.head)
    (hlp : dyn.lpP = 0#64 ∨ (∃ lps, LiveLpsIn H_real dyn.lpP lps ∧
      (dyn.lpP = 1#64 ∨ HeapReach H_real (rcSupp cfg.R_env) dyn.lpP)))
    (hng : LiveNameIn H_real ngPfx pfxNm) (hngIdx : ngIdx.toNat ≤ 0xFFFFFFFF)
    (hpayWf : ∀ p o, H_real p = some o → o.pay.Wf o.hdr o.cap)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (haLive : LiveExprIn H a aE) (hbLive : LiveExprIn H b bE)
    (hta : TrExprS env lkenv [] .empty aE a') (htb : TrExprS env lkenv [] .empty bE b')
    (hDef : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] a' b' T)
    (hQ : ∀ r H' m', MsStep cfg.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H' R A F d k m' → Q (r,
        ()) m')
    (regs1 : List RegionEntry) (live1 : AllocMap)
    (entries1 cap1 : BitVec 64) (es1 : List LkExprPairEntryVal) (allocCap1 : Nat) (m1 : Mem 64)
    (he1 : entries1 ≠ 0#64) (_hc1 : cap1 ≠ 0#64)
    (hlenLt1 : cs.pDefEq.len.toNat < cap1.toNat)
    (hdisjRC1 : ∀ p, rawBase p = none ∨
      (sfSetPset cs .defEq ⟨entries1, cap1, cs.pDefEq.len, es1, allocCap1⟩).bufLive p = none)
    (hdisjEC1 : ∀ p, A_ext p = none ∨
      (sfSetPset cs .defEq ⟨entries1, cap1, cs.pDefEq.len, es1, allocCap1⟩).bufLive p = none)
    (hdisjBA1 : ∀ p, allocMapUnion rawBase (allocMapUnion A_ext
      (sfSetPset cs .defEq ⟨entries1, cap1, cs.pDefEq.len, es1, allocCap1⟩).bufLive) p = none ∨
      A p = none)
    (hW1 : (⟨entries1, cap1, cs.pDefEq.len, es1, allocCap1⟩ : SfPsetState).Wf)
    (hst1 : SfPsetState01 es1) (hSl1 : SfPsetSlabWf ⟨entries1, cap1, cs.pDefEq.len, es1, allocCap1⟩)
    (hrcEq1 : ∀ q, sfPsetSlotRc es1 q = sfPsetSlotRc cs.pDefEq.es q)
    (hsub1 : ∀ e ∈ es1, e.state ≠ 0#64 →
      ∃ e0 ∈ cs.pDefEq.es, e0.state ≠ 0#64 ∧ e0.a = e.a ∧ e0.b = e.b)
    (w1 : LkZoneCoreData cfg.rt H_real [] LkHeapMap.empty 0
      (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext
        (sfSetPset cs .defEq ⟨entries1, cap1, cs.pDefEq.len, es1, allocCap1⟩).bufLive)) A) 0)
    (hw1R : w1.regs = regs1) (hw1L : w1.live = live1)
    (hm1W : (MultiHeapInv cfg.rt regs1 live1 ⋆ lkRtMetaMem cfg.rt w1.rm ⋆
      lkDelStackMem w1.rm [] w1.dsRest w1.dsCapBytes ⋆ lkHeapObjsMem H_real w1.addrs ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆
      (⟨entries1, cap1, cs.pDefEq.len, es1, allocCap1⟩ : SfPsetState).mem
        (SfPsetSlot.defEq.addr cfg.st) ⋆
      (sfRestPsetMem cs .defEq cfg.st ⋆
        (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF))) m1) :
    Q (2#32, ()) m1 ∧
    let (pa, pb, pha, phb) := lkExprPsetCanonPair a b (lkDataHash aE.data) (lkDataHash bE.data)
    ∀ (dst : Nat) (hdst : dst < es1.length), (es1[dst]'hdst).state = 0#64 →
      lkCps lkIncSpec (pa, ()) (fun () m2 =>
        ∃ R2 : Mem 64 → Prop,
          (MultiHeapInv cfg.rt regs1 live1 ⋆
           lkExprPsetHdrMem (SfPsetSlot.defEq.addr cfg.st) entries1 cap1 cs.pDefEq.len ⋆
           lkExprPsetBufFoot entries1 cap1 es1 allocCap1 ⋆ R2) m2 ∧
          lkCps lkIncSpec (pb, ()) (fun () m3 =>
            ∃ R3 : Mem 64 → Prop,
              (MultiHeapInv cfg.rt regs1 live1 ⋆
               lkExprPsetHdrMem (SfPsetSlot.defEq.addr cfg.st) entries1 cap1 cs.pDefEq.len ⋆
               lkExprPsetBufFoot entries1 cap1 es1 allocCap1 ⋆ R3) m3 ∧
              ∀ m4, (MultiHeapInv cfg.rt regs1 live1 ⋆
                lkExprPsetHdrMem (SfPsetSlot.defEq.addr cfg.st) entries1 cap1
                  (cs.pDefEq.len + 1#64) ⋆
                lkExprPsetBufFoot entries1 cap1
                  (es1.set dst ⟨pa, pb, pha, phb, 1#64⟩) allocCap1 ⋆ R3) m4 →
                Q (1#32, ()) m4) m2) m1 := by
  let slot : SfPsetSlot := .defEq
  let extOf (b : AllocMap) : AllocMap :=
    allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext b)) A
  let ps1 : SfPsetState := ⟨entries1, cap1, cs.pDefEq.len, es1, allocCap1⟩
  let cs1 := sfSetPset cs slot ps1
  let Ftc : Mem 64 → Prop := msTcFixedMem cfg dyn ngPfx ngIdx ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF
  let TcTail : Mem 64 → Prop := sfRestPsetMem cs slot cfg.st ⋆ Ftc
  have hpsS : SfPsetSemOk (SfMemSafePairOk H_real) cs.pDefEq.es := by
    rcases hcsWf with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s6, _⟩; exact s6
  have hpsR : ∀ e ∈ cs.pDefEq.es, e.state ≠ 0#64 →
      HeapReach H_real (rcSupp R_pin) e.a ∧ HeapReach H_real (rcSupp R_pin) e.b := by
    rcases hcsWf with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r6, _⟩; exact r6
  have hpsRc0 : ∀ p, sfPsetSlotRc cs.pDefEq.es p + sfPsetSlotRc cs.pFail.es p ≤ R_pin p := by
    rcases hcsWf with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, hrcP⟩; exact hrcP
  have hMapRcSet : ∀ psB, sfTcCachesMapRc (sfSetPset cs slot psB) = sfTcCachesMapRc cs :=
    fun _ => rfl
  have hS1 : SfPsetSemOk (SfMemSafePairOk H_real) es1 := fun e he hs => by
    obtain ⟨e0, he0, hs0, ha0, hb0⟩ := hsub1 e he hs; rw [← ha0, ← hb0]; exact hpsS e0 he0 hs0
  have hC1 : AkfCacheInv progNat fuelNat workCap bud env oc lkenv H_real cs1 :=
    ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, fun e he hs => by
      obtain ⟨e0, he0, hs0, ha0, hb0⟩ := hsub1 e he hs
      rw [← ha0, ← hb0]; exact hC.2.2.2.2 e0 he0 hs0⟩
  have hR1 : ∀ e ∈ es1, e.state ≠ 0#64 →
      HeapReach H_real (rcSupp R_pin) e.a ∧ HeapReach H_real (rcSupp R_pin) e.b := fun e he hs => by
    obtain ⟨e0, he0, hs0, ha0, hb0⟩ := hsub1 e he hs; rw [← ha0, ← hb0]; exact hpsR e0 he0 hs0
  have hPsetRc1 : ∀ p, sfPsetSlotRc cs1.pDefEq.es p + sfPsetSlotRc cs1.pFail.es p ≤ R_pin p := by
    intro p; have h0 := hpsRc0 p; dsimp only [cs1, slot, sfSetPset, ps1]; rw [hrcEq1 p]; exact h0
  have hcs1 : SfMemSafeCachesWf H_real R_pin cs1 :=
    kfc_wf_setPset slot ps1 hcsWf hW1 hst1 hS1 hR1 hSl1 hPsetRc1
  have hPack0 : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (extOf cs1.bufLive) ⋆
      (ps1.mem (slot.addr cfg.st) ⋆ TcTail)) m1 := by
    have hcore := lkZoneCore_pack w1
      (F := LkPersistMem LkPersistMap.empty ⋆ ps1.mem (slot.addr cfg.st) ⋆ TcTail)
      (by dsimp only [LkZoneCoreData.mem, TcTail, Ftc, slot, ps1]; rw [hw1R, hw1L]; fperm hm1W)
    exact sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore)⟩
  have hSub10 : LkHeapStrictSub H H_real
      (rcSupp (fun q => (msLocRc dyn cs1 R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q)) := by
    have hEq : (fun q => (msLocRc dyn cs1 R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q) =
        fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q := by
      funext q; simp only [msLocRc, cs1, hMapRcSet]
    rw [hEq]; exact hSub
  have hSt10 : LkAlgHeapInvLe cfg.M H_real
      (fun q => (msLocRc dyn cs1 R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q) := by
    have hEq : (fun q => (msLocRc dyn cs1 R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q) =
        fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q := by
      funext q; simp only [msLocRc, cs1, hMapRcSet]
    rw [hEq]; exact ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
  refine ⟨?_, ?_⟩
  · have hmCs1 := sfTcCaches_pset_unfocus slot (by dsimp only [TcTail] at hPack0 ⊢; fperm hPack0)
    exact hQ 2#32 H m1 (msStep_refl _ _ _)
      ⟨mF, mExt, mEnv, H_real, dyn, cs1, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes,
       hC1, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub10, hdisjRE, hdisjRC1, hdisjEC1, hdisjBA1,
       hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, by unfold msLocRc; rw [hMapRcSet]; exact hrc,
       by unfold msLocRc; rw [hMapRcSet]; exact hLive, hcs1, hfl, herr0, hd1, hd2, hd3, hlen,
       hch, hlp, hng, hngIdx, by dsimp only [Ftc, extOf] at hmCs1 ⊢; fperm hmCs1⟩
  · let pC := lkExprPsetCanonPair a b (lkDataHash aE.data) (lkDataHash bE.data)
    have hpC : ∃ e1 e2 v1 v2, LiveExprIn H pC.1 e1 ∧ LiveExprIn H pC.2.1 e2 ∧
        TrExprS env lkenv [] .empty e1 v1 ∧ TrExprS env lkenv [] .empty e2 v2 ∧
        IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] v1 v2 T := by
      dsimp only [pC, lkExprPsetCanonPair]; split
      · exact ⟨aE, bE, a', b', haLive, hbLive, hta, htb, hDef⟩
      · exact ⟨bE, aE, b', a', hbLive, haLive, htb, hta, .symm hDef⟩
    obtain ⟨e1C, e2C, v1C, v2C, h1Live, h2Live, htv1, htv2, hDefC⟩ := hpC
    have h1LiveR : LiveExprIn H_real pC.1 e1C := liveExprIn_mono (lkHeapStrictSub_le hSub) h1Live
    have h2LiveR : LiveExprIn H_real pC.2.1 e2C :=
      liveExprIn_mono (lkHeapStrictSub_le hSub) h2Live
    dsimp only [lkExprPsetCanonPair] at h1Live h2Live h1LiveR h2LiveR ⊢
    intro dst hdst hst0
    let H1 := H_real.incAtN pC.1 1
    let H2 := H1.incAtN pC.2.1 1
    let RestObj (Hx : LkHeapMap) : Mem 64 → Prop :=
      lkRtMetaMem cfg.rt w1.rm ⋆ lkDelStackMem w1.rm [] w1.dsRest w1.dsCapBytes ⋆
      lkHeapObjsMem Hx w1.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem LkPersistMap.empty ⋆ TcTail
    have hrcW1 : ∀ q o, H_real q = some o → o.hdr.rc ≠ 0#32 :=
      fun q o hq => (w1.objWf q o (Or.inl hq)).2.2.2.1
    have hwfW1 : ∀ q o, H_real q = some o →
        q ≠ 0#64 ∧ isTaggedScalar q = false ∧ o.hdr.rc ≠ 0#32 := fun q o hq =>
      let hw := w1.objWf q o (Or.inl hq); ⟨hw.1, hw.2.1, hw.2.2.2.1⟩
    obtain ⟨hle1, hdom1, hsame1, hSt1⟩ := kfc_incAtN_state pC.1 hSt10 hrcW1
      (liveExprIn_liveObjAtH h1LiveR)
    have hrc1 : ∀ q o, H1 q = some o → o.hdr.rc ≠ 0#32 :=
      fun q o hq => let ⟨_, _, _, _, _, _, _, hr⟩ := hsame1 q o hq; hr
    have hwf1 : ∀ q o, H1 q = some o →
        q ≠ 0#64 ∧ isTaggedScalar q = false ∧ o.hdr.rc ≠ 0#32 := fun q o hq =>
      ⟨(hSt1.1 q o hq).1, (hSt1.1 q o hq).2, hrc1 q o hq⟩
    obtain ⟨hle12, hdom12, hsame12, hSt2⟩ := kfc_incAtN_state pC.2.1 hSt1 hrc1
      (liveExprIn_liveObjAtH (liveExprIn_mono hle1 h2LiveR))
    have hle2 : H_real ⊆_heap H2 := hle1.trans hle12
    have hdom2 : ∀ q, (∃ o, H2 q = some o) ↔ (∃ o, H_real q = some o) :=
      fun q => (hdom12 q).trans (hdom1 q)
    have hsame2 : ∀ q o, H2 q = some o → ∃ o0, H_real q = some o0 ∧ o.cap = o0.cap ∧
        o.pay = o0.pay ∧ o.hdr.tag = o0.hdr.tag ∧ o.hdr.other = o0.hdr.other ∧
        o.hdr.csSz = o0.hdr.csSz ∧ o.hdr.rc ≠ 0#32 := fun q o hq => by
      obtain ⟨o1, h1, hc1, hp1, ht1, ho1, hs1, hr1⟩ := hsame12 q o hq
      obtain ⟨o0, h0, hc0, hp0, ht0, ho0, hs0, _⟩ := hsame1 q o1 h1
      exact ⟨o0, h0, hc1.trans hc0, hp1.trans hp0, ht1.trans ht0, ho1.trans ho0,
        hs1.trans hs0, hr1⟩
    refine kfc_inc_objs_step w1.nd w1.domH hwfW1 (liveExprIn_liveObjAtH h1LiveR)
      (by unfold SfPsetState.mem at hm1W; dsimp only [TcTail, Ftc, slot]; fperm hm1W :
        (lkHeapObjsMem H_real w1.addrs ⋆ (MultiHeapInv cfg.rt regs1 live1 ⋆
          lkExprPsetHdrMem (SfPsetSlot.defEq.addr cfg.st) entries1 cap1 cs.pDefEq.len ⋆
          lkExprPsetBufFoot entries1 cap1 es1 allocCap1 ⋆ lkRtMetaMem cfg.rt w1.rm ⋆
          lkDelStackMem w1.rm [] w1.dsRest w1.dsCapBytes ⋆
          lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ TcTail)) m1)
      fun m2 hm2 => ?_
    refine ⟨RestObj H1, by dsimp only [RestObj]; fperm hm2,
      kfc_inc_objs_step w1.nd (fun q => (hdom1 q).trans (w1.domH q)) hwf1
        (liveExprIn_liveObjAtH (liveExprIn_mono hle1 h2LiveR))
        (by fperm hm2 :
          (lkHeapObjsMem H1 w1.addrs ⋆ (MultiHeapInv cfg.rt regs1 live1 ⋆
            lkExprPsetHdrMem (SfPsetSlot.defEq.addr cfg.st) entries1 cap1 cs.pDefEq.len ⋆
            lkExprPsetBufFoot entries1 cap1 es1 allocCap1 ⋆ lkRtMetaMem cfg.rt w1.rm ⋆
            lkDelStackMem w1.rm [] w1.dsRest w1.dsCapBytes ⋆
            lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ TcTail)) m2)
        fun m3 hm3 => ?_⟩
    refine ⟨RestObj H2, by dsimp only [RestObj]; fperm hm3, fun m4 hm4 => ?_⟩
    let psNew : SfPsetState :=
      { ps1 with len := cs.pDefEq.len + 1#64,
                 es := es1.set dst ⟨pC.1, pC.2.1, pC.2.2.1, pC.2.2.2, 1#64⟩ }
    let csNew := sfSetPset cs slot psNew
    let R_pin' : BitVec 64 → Nat := fun q => R_pin q + rcUnit pC.1 q + rcUnit pC.2.1 q
    have hblNew : csNew.bufLive = cs1.bufLive := by
      have hcsEq : csNew = sfSetPset cs1 slot psNew := rfl
      rw [hcsEq]; exact sfTcCaches_bufLive_same_pset rfl rfl
    have hlen1 : (cs.pDefEq.len + 1#64).toNat = cs.pDefEq.len.toNat + 1 := by
      have hcapLt := (hW1.2.2.2 he1).2.1
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hWNew : psNew.Wf := by
      obtain ⟨x1, x2, x3, x4, x5, x6⟩ := hW1.2.2.2 he1
      refine ⟨by dsimp only [psNew, ps1]; rw [hlen1]; omega, hW1.2.1, fun h => absurd h he1,
        fun _ => ⟨by simp [psNew, ps1, x1], x2, by
          dsimp only [psNew]; rw [hlen1]
          exact Nat.le_trans (psetCountUsed_set_empty es1 dst hdst _ hst0)
            (Nat.succ_le_succ x3), x4, x5, x6⟩⟩
    have hZNew : SfPsetState01 psNew.es := fun e he => by
      rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
      by_cases hjd : j = dst
      · subst hjd; simp [psNew]
      · simp only [psNew, List.getElem_set_ne (Ne.symm hjd)]
        exact hst1 (es1[j]'(by simp [psNew] at hj; omega)) (List.getElem_mem _)
    have hSNew : SfPsetSemOk (SfMemSafePairOk H2) psNew.es := fun e he hst => by
      rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
      by_cases hjd : j = dst
      · subst hjd; simp only [psNew, List.getElem_set_self]
        exact ⟨e1C, e2C, liveExprIn_mono hle2 h1LiveR, liveExprIn_mono hle2 h2LiveR⟩
      · simp only [psNew, List.getElem_set_ne (Ne.symm hjd)] at hst ⊢
        obtain ⟨ea', eb', ha', hb'⟩ := hS1 (es1[j]'(by simp [psNew] at hj; omega))
          (List.getElem_mem _) hst
        exact ⟨ea', eb', liveExprIn_mono hle2 ha', liveExprIn_mono hle2 hb'⟩
    have hCNew : AkfCacheInv progNat fuelNat workCap bud env oc lkenv H2 csNew := by
      have hC1_2 : AkfCacheInv progNat fuelNat workCap bud env oc lkenv H2 cs1 :=
        akf_cacheInv_mono_on (R_tot := fun q => (msLocRc dyn cs1 R_pin ngPfx q + R_ext q) +
            rcFull cfg.R_env R q)
          (fun q hq => by dsimp only [msLocRc]; omega)
          (fun q hq => by dsimp only [msLocRc]; omega) hcs1 hle2.to_on hC1
      refine ⟨hC1_2.1, hC1_2.2.1, hC1_2.2.2.1, hC1_2.2.2.2.1, fun e he hst => ?_⟩
      rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
      by_cases hjd : j = dst
      · subst hjd; simp only [sfGetPset, csNew, sfSetPset, slot, psNew, List.getElem_set_self]
        exact ⟨e1C, e2C, v1C, v2C, T, liveExprIn_mono hle2 h1LiveR, liveExprIn_mono hle2 h2LiveR,
          htv1, htv2, hDefC⟩
      · simp only [sfGetPset, csNew, sfSetPset, slot, psNew,
          List.getElem_set_ne (Ne.symm hjd)] at hst ⊢
        exact hC1_2.2.2.2.2
          (es1[j]'(by simp [sfGetPset, csNew, sfSetPset, slot, psNew] at hj; omega))
          (List.getElem_mem _) hst
    have hRNew : ∀ e ∈ psNew.es, e.state ≠ 0#64 →
        HeapReach H2 (rcSupp R_pin') e.a ∧ HeapReach H2 (rcSupp R_pin') e.b := fun e he hst => by
      rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
      by_cases hjd : j = dst
      · subst hjd; simp only [psNew, List.getElem_set_self]
        refine ⟨TwoZoneReach.root ?_, TwoZoneReach.root ?_⟩
        · dsimp only [rcSupp, R_pin', rcUnit]; rw [ite_eq_left rfl]; omega
        · dsimp only [rcSupp, R_pin', rcUnit]; rw [ite_eq_left rfl]; omega
      · simp only [psNew, List.getElem_set_ne (Ne.symm hjd)] at hst ⊢
        obtain ⟨hra, hrb⟩ := hR1 (es1[j]'(by simp [psNew] at hj; omega)) (List.getElem_mem _) hst
        exact ⟨heapReach_mono_root
            (fun q hq => by unfold rcSupp at hq ⊢; dsimp only [R_pin']; omega)
            _ (heapReach_mono_le_sub hle2 _ hra),
          heapReach_mono_root
            (fun q hq => by unfold rcSupp at hq ⊢; dsimp only [R_pin']; omega)
            _ (heapReach_mono_le_sub hle2 _ hrb)⟩
    have hcs1_2 : SfMemSafeCachesWf H2 R_pin cs1 :=
      sfMemSafeCachesWf_mono_on hnd (fun q hq => hLive q (by
        simp only [rcSupp, msLocRc, rcFull, cs1, hMapRcSet] at hq ⊢; omega)) hle2.to_on hcs1
    have hcsNew : SfMemSafeCachesWf H2 R_pin' csNew := by
      have hcsEq : csNew = sfSetPset cs1 slot psNew := rfl
      rw [hcsEq]
      refine kfc_wf_setPset slot psNew
        (kfc_caches_pin_mono (fun q => by dsimp only [R_pin']; omega) hcs1_2)
        hWNew hZNew hSNew hRNew hSl1 fun p => ?_
      have h0 := hPsetRc1 p
      dsimp only [sfSetPset, slot, cs1, psNew, ps1, R_pin'] at h0 ⊢
      rw [kfc_psetSlotRc_set_empty hdst hst0]; omega
    have hSt2Eq : rcAdd1 (rcAdd1 (fun q => (msLocRc dyn cs1 R_pin ngPfx q + R_ext q) +
          rcFull cfg.R_env R q) pC.1) pC.2.1 =
        fun q => (msLocRc dyn csNew R_pin' ngPfx q + R_ext q) + rcFull cfg.R_env R q := by
      funext q; simp only [msLocRc, csNew, cs1, hMapRcSet, R_pin', rcAdd1, rcUnit]
      by_cases h1 : q = pC.1 <;> by_cases h2 : q = pC.2.1 <;>
        simp only [h1, h2, ↓reduceIte] <;> omega
    have hSt2' : LkAlgHeapInvLe cfg.M H2
        (fun q => (msLocRc dyn csNew R_pin' ngPfx q + R_ext q) + rcFull cfg.R_env R q) :=
      hSt2Eq ▸ hSt2
    have hB2Raw := kfc_mpzOnReach_incAtN_pair_real hSub10 hwf hpayWf hmpzLe
      (liveExprIn_liveObjAtH h1Live) (liveExprIn_liveObjAtH h2Live)
    have hB2 : LkHeapMpzBoundWfOnReach H2
        (rcSupp (fun q => (msLocRc dyn csNew R_pin' ngPfx q + R_ext q) +
          rcFull cfg.R_env R q)) :=
      kfc_mpzOnReach_mono_roots hB2Raw fun q hq => by
        rw [← hSt2Eq] at hq
        by_cases hq2 : q = pC.2.1
        · exact Or.inr (Or.inr hq2)
        · by_cases hq1 : q = pC.1
          · exact Or.inr (Or.inl hq1)
          · left; unfold rcSupp at hq ⊢; unfold rcAdd1 at hq
            rw [ite_eq_right hq2, ite_eq_right hq1] at hq; exact hq
    let H2_sub := lkHeapReachPart H2
      (rcSupp (fun q => (msLocRc dyn csNew R_pin' ngPfx q + R_ext q) + rcFull cfg.R_env R q))
    have hSub2 := lkHeapReachPart_strictSub hB2
    have hst2 : MsStep cfg.R_env R H H2_sub :=
      kfc_strictSub_msStep hSub10 hle2.to_on
        (fun q hq => by dsimp only [rcSupp] at hq ⊢; omega)
        (fun q hq => by
          rw [← hSt2Eq]; unfold rcSupp at hq ⊢; unfold rcAdd1; dsimp only
          split <;> split <;> omega)
    have hm4Pack : (LkTwoZoneExtInv cfg.rt H2 LkPersistMap.empty (extOf cs1.bufLive) ⋆
        (psNew.mem (slot.addr cfg.st) ⋆ TcTail)) m4 :=
      kfc_zoneCore_pack_same w1 hdom2 hsame2 (by
        rw [hw1R, hw1L]; dsimp only [RestObj] at hm4
        unfold SfPsetState.mem; dsimp only [psNew, pC, lkExprPsetCanonPair, slot]; fperm hm4)
    have hmCs4 : (LkTwoZoneExtInv cfg.rt H2 LkPersistMap.empty (extOf csNew.bufLive) ⋆
        (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ csNew.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m4 := by
      rw [hblNew]
      have h1 := sfTcCaches_pset_unfocus slot (by dsimp only [TcTail] at hm4Pack; fperm hm4Pack)
      dsimp only [csNew, Ftc, extOf] at h1 ⊢; fperm h1
    have hLiveEnv0 : ∀ q, rcSupp cfg.R_env q → LkLiveObjAtH H_real q := fun q hq =>
      hLive q (by simp only [rcSupp, rcFull] at hq ⊢; omega)
    have hfpEnv : LiveFootprint H_real (HeapReach H_real (rcSupp cfg.R_env)) :=
      liveFootprint_reach hnd hLiveEnv0
    have hlp2 : dyn.lpP = 0#64 ∨ (∃ lps, LiveLpsIn H2 dyn.lpP lps ∧
        (dyn.lpP = 1#64 ∨ HeapReach H2 (rcSupp cfg.R_env) dyn.lpP)) := by
      rcases hlp with h0 | ⟨lps, hlps, h1 | hR⟩
      · exact Or.inl h0
      · exact Or.inr ⟨lps, liveLpsIn_mono hle2 hlps, Or.inl h1⟩
      · exact Or.inr ⟨lps, liveLpsIn_mono hle2 hlps, Or.inr (heapReach_of_heapLeOn
          ⟨hfpEnv.2, hfpEnv.1⟩ hle2.to_on (fun _ h => TwoZoneReach.root h) _ hR)⟩
    have hup2 : ∀ q, LkLiveObjAtH H_real q → LkLiveObjAtH H2 q := fun q hq =>
      lkLiveObjAtH_mono_on (S := fun _ => True) hle2.to_on trivial hq
    exact hQ 1#32 H2_sub m4 (msStep_mask hst2)
      ⟨mF, mExt, mEnv, H2, dyn, csNew, R_pin', R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes,
       hCNew, hmF, hAF, hFr, extMono hle2.to_on hmExt,
       sfEnvCovPinned_mono_on hnd hLiveEnv0 hle2.to_on hmEnv, hRaw, hSub2, hdisjRE,
       hblNew.symm ▸ hdisjRC1, hblNew.symm ▸ hdisjEC1, hblNew.symm ▸ hdisjBA1,
       hSt2'.1, hSt2'.2.1, hSt2'.2.2.1, hSt2'.2.2.2.1, hSt2'.2.2.2.2.1, hSt2'.2.2.2.2.2.1,
       hSt2'.2.2.2.2.2.2.1, hSt2'.2.2.2.2.2.2.2, hcsNew, hfl, herr0,
       hup2 _ hd1, hup2 _ hd2, hup2 _ hd3, hlen,
       liveLctxChainMemSafe_mono_on hle2.to_on (fun _ _ _ _ => trivial) trivial hch,
       hlp2, liveNameIn_mono hle2 hng, hngIdx, by dsimp only [extOf] at hmCs4 ⊢; fperm hmCs4⟩

public section

/-- General arbitrary-capacity (rehash + insert) sound `lk_expr_pset_insert` on `.defEq`,
preserving `AkfTcInv` whenever `TrExprS ... ∧ IsDefEqCastB ... a' b' T`! -/
theorem akf_psetInsert_defEq_ok {progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R A F
    d k a aE b bE a' b' T m}
    {Q : Post [i32]}
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (haLive : LiveExprIn H a aE) (hbLive : LiveExprIn H b bE)
    (hta : TrExprS env lkenv [] .empty aE a') (htb : TrExprS env lkenv [] .empty bE b')
    (hDef : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] a' b' T)
    (hQ : ∀ r H' m', MsStep cfg.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H' R A F d k m' → Q (r,
        ()) m') :
    lkExprPsetInsertRcLeSpec (cfg.rt, cfg.pool, SfPsetSlot.defEq.addr cfg.st, a, b, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let slot : SfPsetSlot := .defEq
  let extOf (b : AllocMap) : AllocMap :=
    allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext b)) A
  let ps := sfGetPset cs slot
  have hpsW : ps.Wf := by
    rcases hcsWf with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, w6, _⟩; exact w6
  have hpsZ : SfPsetState01 ps.es := by
    rcases hcsWf with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, z6, _⟩; exact z6
  have hpsS : SfPsetSemOk (SfMemSafePairOk H_real) ps.es := by
    rcases hcsWf with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s6, _⟩; exact s6
  have hpsR : ∀ e ∈ ps.es, e.state ≠ 0#64 →
      HeapReach H_real (rcSupp R_pin) e.a ∧ HeapReach H_real (rcSupp R_pin) e.b := by
    rcases hcsWf with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r6, _⟩; exact r6
  have hpsSl : SfPsetSlabWf ps := by
    rcases hcsWf with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, sl6, _⟩; exact sl6
  let Ftc : Mem 64 → Prop := msTcFixedMem cfg dyn ngPfx ngIdx ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF
  let TcTail : Mem 64 → Prop := sfRestPsetMem cs slot cfg.st ⋆ Ftc
  have hcsMem : (cs.mem cfg.st ⋆
      (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (extOf cs.bufLive) ⋆ Ftc)) m := by
    dsimp only [Ftc, extOf]; fperm hmem
  have hmFocus : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (extOf cs.bufLive) ⋆
      (ps.mem (slot.addr cfg.st) ⋆ TcTail)) m := by
    have h1 := sfTcCaches_pset_focus slot hcsMem; dsimp only [TcTail, ps]; fperm h1
  rcases sep_pure_l.mp hmFocus with ⟨_, hmFocus1⟩
  obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack (by fperm hmFocus1 :
    (LkZoneCoreInv cfg.rt H_real [] LkHeapMap.empty 0 (extOf cs.bufLive) 0 ⋆
     (LkPersistMem LkPersistMap.empty ⋆ ps.mem (slot.addr cfg.st) ⋆ TcTail)) m)
  let Ftail : Mem 64 → Prop :=
    lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ TcTail
  obtain ⟨mMH, mR, hu0, hd0, hmMH, hmR0⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmW0; dsimp only [Ftail]; fperm hmW0 :
    (MultiHeapInv cfg.rt w0.regs w0.live ⋆
     (ps.mem (slot.addr cfg.st) ⋆
      (lkRtMetaMem cfg.rt w0.rm ⋆ lkHeapObjsMem H_real w0.addrs ⋆ Ftail))) m)
  obtain ⟨mPs, mObj, hu1, hd1', hmPs, hmObj⟩ := sep_iff.mp hmR0
  have hmR : (lkExprPsetHdrMem (slot.addr cfg.st) ps.entries ps.cap ps.len ⋆
      lkExprPsetBufFoot ps.entries ps.cap ps.es ps.allocCap ⋆ Eq mObj) mR := by
    unfold SfPsetState.mem at hmPs
    have h := sep_iff.mpr ⟨mPs, mObj, hu1, hd1', hmPs, rfl⟩; fperm h
  have hpayWf : ∀ p o, H_real p = some o → o.pay.Wf o.hdr o.cap :=
    fun p o hp => (w0.objWf p o (Or.inl hp)).2.2.2.2.2.1
  have hwf0 : LkMapHeapRcWfLe cfg.M w0.live (lkExprSubHeap H) H_real w0.addrs :=
    ⟨w0.nd, w0.domH, fun p o hp => hSub.1 p o (lkExprSubHeap_sub p o hp),
     lkExprSubHeap_tcWf hSub hwf hnd hpayWf hmd, fun p o hp =>
      let hw := w0.objWf p o (Or.inl hp)
      ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hcsSz p o hp,
       hw.2.2.2.2.2.2⟩⟩
  have hOldDisj : ps.entries ≠ 0#64 →
      ps.entries ∉ w0.addrs ∧ (0 < w0.rm.delCap → ps.entries ≠ w0.rm.delStack) ∧
      (∀ q o lc, H_real q = some o → o.pay.mpzBuf? = some (ps.entries, lc) → False) ∧
      extOf cs.bufLive ps.entries = some ps.allocCap := fun hne => by
    have hbl := kfc_bufLive_get_defEq hcsWf hcsMem hne
    have hrb0 : rawBase ps.entries = none := by
      rcases hdisjRC ps.entries with h1 | h1; exact h1
      dsimp only [ps, slot, sfGetPset] at h1; rw [hbl] at h1; cases h1
    have hae0 : A_ext ps.entries = none := by
      rcases hdisjEC ps.entries with h1 | h1; exact h1
      dsimp only [ps, slot, sfGetPset] at h1; rw [hbl] at h1; cases h1
    have hblU : extOf cs.bufLive ps.entries = some ps.allocCap := by
      dsimp only [extOf, ps, slot, sfGetPset] at hrb0 hae0 ⊢; unfold allocMapUnion
      rw [hrb0, hae0, hbl]
    have hreg : (region ps.entries ps.allocCap ⋆ w0.mem ⋆
        (lkExprPsetHdrMem (slot.addr cfg.st) ps.entries ps.cap ps.len ⋆
         LkPersistMem LkPersistMap.empty ⋆ TcTail)) m := by
      have h0 := sep_mono (P' := region ps.entries ps.allocCap)
        (fun _ hx => psetBufFoot_to_region hpsW hne hx)
        (by unfold SfPsetState.mem at hmW0; fperm hmW0 :
          (lkExprPsetBufFoot ps.entries ps.cap ps.es ps.allocCap ⋆
            (w0.mem ⋆ lkExprPsetHdrMem (slot.addr cfg.st) ps.entries ps.cap ps.len ⋆
             LkPersistMem LkPersistMap.empty ⋆ TcTail)) m)
      fperm h0
    obtain ⟨h1, _, h2, h3⟩ := lkZoneCore_disjoint_of_region w0 (hpsW.2.2.2 hne).2.2.2.2.2 hreg
    exact ⟨h1, h2, fun q o lc hq hm => h3 q o lc (Or.inl hq) hm, hblU⟩
  let exprOf : BitVec 64 → LkExpr := open Classical in fun p =>
    if h : ∃ e, LiveExprIn (lkExprSubHeap H) p e then Classical.choose h else .bvar 0
  have hPinToTot : ∀ p, HeapReach H_real (rcSupp R_pin) p →
      HeapReach H_real (rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) +
        rcFull cfg.R_env R q)) p := fun p hp =>
    heapReach_mono_root (fun q hq => by unfold rcSupp at hq ⊢; unfold msLocRc; dsimp only; omega)
      p hp
  refine ⟨cfg.M, lkExprSubHeap H, H_real, exprOf, aE, bE, w0.regs, w0.live, w0.rm, w0.addrs,
    ps.entries, ps.cap, ps.len, ps.es, ps.allocCap, Ftail, mObj, mR, hwf0, hpsW.2.1,
    fun h => let x := hpsW.2.2.2 h; let d := hOldDisj h
      ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, w0.extra _ _ d.2.2.2,
       fun _ => ⟨by cases hH : H_real ps.entries with
                   | none => rfl | some o => exact absurd ((w0.domH _).mp ⟨o, hH⟩) d.1,
                 fun q o hq lc hmp => d.2.2.1 q o lc hq hmp⟩⟩,
    sep_iff.mpr ⟨mMH, mR, hu0, hd0, hmMH, rfl⟩, hmR, hmObj,
    lkExprSubHeap_liveExpr haLive, lkExprSubHeap_liveExpr hbLive,
    fun _ _ e hmE hsE _ _ => by
      obtain ⟨ea', eb', ha'R, hb'R⟩ := hpsS e hmE hsE
      obtain ⟨hra, hrb⟩ := hpsR e hmE hsE
      have ha' := lkExprSubHeap_liveExpr (liveExprIn_of_strictSub hSub (hPinToTot _ hra) ha'R)
      have hb' := lkExprSubHeap_liveExpr (liveExprIn_of_strictSub hSub (hPinToTot _ hrb) hb'R)
      have h1 : ∃ e0, LiveExprIn (lkExprSubHeap H) e.a e0 := ⟨ea', ha'⟩
      have h2 : ∃ e0, LiveExprIn (lkExprSubHeap H) e.b e0 := ⟨eb', hb'⟩
      dsimp only [exprOf]; rw [dite_eq_left h1, dite_eq_left h2]
      exact ⟨Classical.choose_spec h1, Classical.choose_spec h2⟩,
    fun r regs' m' _ _ hm' => ?_,
    fun regs1 live1 entries1 cap1 es1 allocCap1 m1 hSt => ?_⟩
  · have h1 := sep_mono (fun _ hx => by subst hx; exact hmObj) (by fperm hm' : (Eq mObj ⋆ _) m')
    have hcore' := lkZoneCore_pack { w0 with regs := regs' }
      (F := LkPersistMem LkPersistMap.empty ⋆ ps.mem (slot.addr cfg.st) ⋆ TcTail)
      (by dsimp only [LkZoneCoreData.mem, Ftail] at h1 ⊢; unfold SfPsetState.mem; fperm h1)
    have hmExt' : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (extOf cs.bufLive) ⋆
        (ps.mem (slot.addr cfg.st) ⋆ TcTail)) m' :=
      sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore')⟩
    have hmCs := sfTcCaches_pset_unfocus slot (by dsimp only [TcTail] at hmExt'; fperm hmExt')
    exact hQ r H m' (msStep_refl _ _ _)
      ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes,
       hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
       hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch,
       hlp, hng, hngIdx, by dsimp only [Ftc, extOf] at hmCs ⊢; fperm hmCs⟩
  · rcases hSt with
      ⟨⟨_, he1, hc1, hes1, hcapLt1, hle1, hfit1, hlive1, hcnt1, hmem1, hnoReh, hReh, hm1⟩, hRehRc⟩
    let ps1 : SfPsetState := ⟨entries1, cap1, ps.len, es1, allocCap1⟩
    let cs1 := sfSetPset cs slot ps1
    have hcap1Pos : 0 < cap1.toNat := Nat.pos_of_ne_zero fun h0 => hc1 (BitVec.eq_of_toNat_eq h0)
    have hm1Full := sep_mono (fun _ hx => by subst hx; exact hmObj)
      (by fperm hm1 : (Eq mObj ⋆ _) m1)
    have hsubAndW : ps.len.toNat < cap1.toNat ∧
        (∀ p, rawBase p = none ∨ cs1.bufLive p = none) ∧
        (∀ p, A_ext p = none ∨ cs1.bufLive p = none) ∧
        (∀ p, allocMapUnion rawBase (allocMapUnion A_ext cs1.bufLive) p = none ∨ A p = none) ∧
        SfPsetState01 es1 ∧ SfPsetSlabWf ps1 ∧
        (∀ q, sfPsetSlotRc es1 q = sfPsetSlotRc ps.es q) ∧
        (∀ e ∈ es1, e.state ≠ 0#64 → ∃ e0 ∈ ps.es, e0.state ≠ 0#64 ∧ e0.a = e.a ∧ e0.b = e.b) ∧
        ∃ (w1 : LkZoneCoreData cfg.rt H_real [] LkHeapMap.empty 0 (extOf cs1.bufLive) 0),
          w1.regs = regs1 ∧ w1.live = live1 ∧
          (MultiHeapInv cfg.rt regs1 live1 ⋆ lkRtMetaMem cfg.rt w1.rm ⋆
           lkDelStackMem w1.rm [] w1.dsRest w1.dsCapBytes ⋆ lkHeapObjsMem H_real w1.addrs ⋆
           lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆
           ps1.mem (slot.addr cfg.st) ⋆ TcTail) m1 := by
      by_cases hrg : ps.cap = 0#64 ∨ ps.cap.ult ((ps.len + 1#64) * 2#64) = true
      · obtain ⟨hnone1, hlenLt1, hst1, hliveEq⟩ := hReh hrg
        obtain ⟨hpow1, hac1, hrc1⟩ := hRehRc hrg
        have hrcEq1 : ∀ q, sfPsetSlotRc es1 q = sfPsetSlotRc ps.es q := fun q => by
          rw [hrc1 q]; by_cases h0 : ps.entries = 0#64
          · rw [ite_eq_left h0, hpsW.2.2.1 h0]; rfl
          · rw [ite_eq_right h0]
        have hsub1 : ∀ e ∈ es1, e.state ≠ 0#64 →
            ∃ e0 ∈ ps.es, e0.state ≠ 0#64 ∧ e0.a = e.a ∧ e0.b = e.b := fun e he hst => by
          have hs1 : e.state = 1#64 := (hst1 e he).elim (fun h0 => absurd h0 hst) id
          obtain ⟨_, e0, he0, hs0, ha0, hb0, _, _⟩ := (hmem1 e.a e.b e.ha e.hb).mp
            ⟨e, he, hs1, rfl, rfl, rfl, rfl⟩
          exact ⟨e0, he0, by rw [hs0]; decide, ha0, hb0⟩
        have hNotInU : extOf cs.bufLive entries1 = none := by
          cases h : extOf cs.bufLive entries1 with
          | none => rfl | some c => rw [w0.extra entries1 c h] at hnone1; cases hnone1
        have hNotInCs : cs.bufLive entries1 = none := by
          dsimp only [extOf] at hNotInU
          rw [kfc_allocMapUnion_none_iff, kfc_allocMapUnion_none_iff,
            kfc_allocMapUnion_none_iff] at hNotInU
          exact hNotInU.1.2.2
        have hbl1 := kfc_bufLive_swap_defEq ps1 hcsWf hcsMem he1 hNotInCs
        obtain ⟨hdisjRC1, hdisjEC1, hdisjBA1, hblU1⟩ := kfc_allocMapUnion_swap_cs hdisjRC hdisjEC
          hdisjBA hNotInU (fun h => ⟨_, kfc_bufLive_get_defEq hcsWf hcsMem h⟩) hbl1
        have hlive1Eq : live1 =
            (if ps.entries = 0#64 then w0.live.insert entries1 allocCap1
             else (w0.live.insert entries1 allocCap1).erase ps.entries) := by rw [hliveEq]
        let w1Raw := lkZoneCore_swap_ext w0 regs1 ps.entries entries1 ps.allocCap allocCap1 hnone1
          hOldDisj (F' := ps1.mem (slot.addr cfg.st) ⋆ TcTail)
          (by rw [← hlive1Eq]; dsimp only [Ftail] at hm1Full ⊢
              unfold SfPsetState.mem; dsimp only [ps1]; fperm hm1Full)
        let w1 := kfc_zoneCore_cast_ext hblU1.symm w1Raw
        obtain ⟨hR1, hL1, hRm1, hA1, hDs1, hDc1⟩ := kfc_zoneCore_cast_ext_fields hblU1.symm w1Raw
        refine ⟨hlenLt1, hdisjRC1, hdisjEC1, hdisjBA1, hst1, (fun _ => ⟨hpow1, hac1⟩), hrcEq1,
          hsub1, w1, hR1, hL1.trans hlive1Eq.symm, ?_⟩
        rw [hRm1, hA1, hDs1, hDc1]
        dsimp only [w1Raw, lkZoneCore_swap_ext, Ftail] at hm1Full ⊢
        unfold SfPsetState.mem; dsimp only [ps1]; fperm hm1Full
      · have hc0 : ps.cap ≠ 0#64 := fun h => hrg (Or.inl h)
        have hgf : ps.cap.ult ((ps.len + 1#64) * 2#64) = false :=
          Bool.eq_false_iff.mpr fun h => hrg (Or.inr h)
        obtain ⟨hlEq, heEq, hcEq, hesEq⟩ := hnoReh hc0 hgf
        subst hlEq; subst heEq; subst hcEq; subst hesEq
        have hlenLt1 : ps.len.toNat < ps.cap.toNat := by
          have hle := hpsW.1; have hlt := (hpsW.2.2.2 he1).2.1
          dsimp only [ps] at hle hlt ⊢
          unfold BitVec.ult at hgf; simp only [decide_eq_false_iff_not, Nat.not_lt] at hgf
          dsimp only [ps] at hgf
          have ha1 : ((sfGetPset cs slot).len + 1#64).toNat = (sfGetPset cs slot).len.toNat + 1 :=
            by rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have h1' : (((sfGetPset cs slot).len + 1#64) * 2#64).toNat =
              ((sfGetPset cs slot).len.toNat + 1) * 2 := by
            rw [BitVec.toNat_mul, ha1, show (2#64 : BitVec 64).toNat = 2 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          omega
        have hAllocEq : allocCap1 = ps.allocCap :=
          Option.some.inj (hlive1.symm.trans (w0.extra _ _ (hOldDisj he1).2.2.2))
        have hblEq : cs1.bufLive = cs.bufLive := sfTcCaches_bufLive_same_pset rfl hAllocEq
        have hblUEq : extOf cs1.bufLive = extOf cs.bufLive := by rw [hblEq]
        let w1Raw : LkZoneCoreData cfg.rt H_real [] LkHeapMap.empty 0 (extOf cs.bufLive) 0 :=
          { w0 with regs := regs1 }
        let w1 := kfc_zoneCore_cast_ext hblUEq.symm w1Raw
        obtain ⟨hR1, hL1, hRm1, hA1, hDs1, hDc1⟩ := kfc_zoneCore_cast_ext_fields hblUEq.symm w1Raw
        refine ⟨hlenLt1, hblEq.symm ▸ hdisjRC, hblEq.symm ▸ hdisjEC, hblEq.symm ▸ hdisjBA,
          hpsZ, (fun h => by dsimp only [ps1]; rw [hAllocEq]; exact hpsSl h), (fun _ => rfl),
          (fun e he hs => ⟨e, he, hs, rfl, rfl⟩), w1, hR1, hL1, ?_⟩
        rw [hRm1, hA1, hDs1, hDc1]
        dsimp only [w1Raw, Ftail] at hm1Full ⊢
        unfold SfPsetState.mem; dsimp only [ps1]; fperm hm1Full
    obtain ⟨hlenLt1, hdisjRC1, hdisjEC1, hdisjBA1, hst1, hSl1, hrcEq1, hsub1, w1, hw1R, hw1L,
      hm1W⟩ := hsubAndW
    have hW1 : ps1.Wf :=
      ⟨Nat.le_of_lt hlenLt1, ⟨fun h => absurd h he1, fun h => absurd h hc1⟩,
       fun h => absurd h he1, fun _ =>
        ⟨hes1, hcapLt1, by
          rw [hcnt1]; by_cases h0 : ps.entries = 0#64
          · rw [ite_eq_left h0]; exact Nat.zero_le _
          · rw [ite_eq_right h0]; exact (hpsW.2.2.2 h0).2.2.1, hle1, hfit1,
          by dsimp only [ps1]; omega⟩⟩
    exact kfo_psetInsert_step_ok hC hmF hAF hFr hmExt hmEnv hRaw hSub hdisjRE hwf hnd hmd hmpz
      hmpzLe hcsSz hrc hLive hcsWf hfl herr0 hd1 hd2 hd3 hlen hch hlp hng hngIdx hpayWf extMono
      haLive hbLive hta htb hDef hQ regs1 live1 entries1 cap1 es1 allocCap1 m1 he1 hc1 hlenLt1
      hdisjRC1 hdisjEC1 hdisjBA1 hW1 hst1 hSl1 hrcEq1 hsub1 w1 hw1R hw1L hm1W

/-! ## 2. `AkfTcInv` Runtime, Diagnostics, & Rec-Depth Primitives -/

theorem akf_setErr_ok {progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv Ψ H R A F d k
    code m} {Q : Post []}
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R A F d k m) (hcode
      : code ≠ 0#32)
    (hQ : ∀ m', AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R A F d k m'
      → Q () m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_set_err" [i64, i32, i64, i64, i64] []
      (cfg.tc, code, 0#64, 0#64, 0#64, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hSetErr
  have hmF0 := hm
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  have hTcUnf : (lkKernelDiagMem (cfg.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
      (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
       cell64 cfg.tc cfg.st ⋆ lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
       cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆ cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆
       cell64 (cfg.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.tc + 48#64) dyn.recD ⋆
       cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆ cell64 (cfg.tc + 64#64) dyn.fl ⋆
       cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
       cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
       cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
       cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
       Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m := by
    unfold msTcFixedMem lkTypeCheckerMem at hmem; fperm hmem
  refine ⟨dyn.err, dyn.pad, dyn.d1, dyn.d2, dyn.dn, _, hTcUnf, ?_⟩
  by_cases herr : dyn.err ≠ 0#32
  · rw [ite_eq_left herr]; exact hQ m hmF0
  · rw [ite_eq_right herr]; intro m1 hm1
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    obtain ⟨hd10, hd20, hd30⟩ := herr0 (Decidable.of_not_not herr)
    let dyn' : SfTcDyn := { dyn with err := code, d1 := 0#64, d2 := 0#64, dn := 0#64 }
    have hEq1 : (fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p) =
        fun p => (msLocRc dyn' cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p := by
      funext p; simp only [dyn', msLocRc, UnivTcTotalTermBase.diagRc, hd10, hd20, hd30]
    exact hQ m1 ⟨mF, mExt, mEnv, H_real, dyn', cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
      lctxNodes, hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hEq1 ▸ hSub, hdisjRE, hdisjRC, hdisjEC,
      hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hEq1 ▸ hrc, hEq1 ▸ hLive, hcsWf, hfl,
      fun h => absurd h hcode, Or.inl rfl, Or.inl rfl, Or.inl rfl, hlen, hch, hlp, hng, hngIdx,
      by unfold msTcFixedMem lkTypeCheckerMem; rw [hd10, hd20, hd30] at hm1; fperm hm1⟩

theorem akf_scopedEnter_ok {progNat fuelNat workCap bud env oc lkenv Γext Ψ cfgMs rawBase extInv H0
    R0 A F d kf m0
    onFail onOk}
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m1 Q1}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False))
    (hI0 : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H0 R0 A F d kf m0)
    (hFail : ∀ m1, AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H0 R0 A F
      d kf m1 → onFail m1)
    (hOk : ∀ kf' m1, kf' + 1 ≤ kf →
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H0 R0 A F d kf' m1 →
        onOk m1) :
    scopedRecDepthEnter Γext cfgMs.tc onFail onOk m0 := by
  have hI0' := hI0
  rcases hI0 with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hC, hmF, hAF, hFr, hPlug, hmEnv, hRaw, hSub, hDisjRE, hDisjRC, hDisjEC,
    hDisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3,
    hlen, hch, hlp, hng, hngIdx, hm⟩
  refine ⟨dyn.err, _, by unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm; fperm hm, ?_⟩
  dsimp only
  by_cases he0 : dyn.err ≠ 0#32
  · rw [ite_eq_left he0]; exact hFail m0 hI0'
  · rw [ite_eq_right he0]
    refine ⟨dyn.recD, dyn.maxRecD, dyn.fl, _,
      by unfold msTcFixedMem lkTypeCheckerMem at hm; fperm hm, ?_⟩
    by_cases hrd : dyn.recD.ult dyn.maxRecD = false
    · rw [ite_eq_left hrd]
      exact ⟨_, hLiftExt (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
        (by mext) (by decide) (by decide) (akf_setErr_ok hI0' (by decide) hFail),
        fun _ _ hp => hp⟩
    · rw [ite_eq_right hrd]
      by_cases hfl0 : dyn.fl = 0#64
      · rw [ite_eq_left hfl0]
        exact ⟨_, hLiftExt (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
          (by mext) (by decide) (by decide) (akf_setErr_ok hI0' (by decide) hFail),
          fun _ _ hp => hp⟩
      · rw [ite_eq_right hfl0]; intro m1 hm1
        have hflPos : 0 < dyn.fl.toNat := Nat.pos_of_ne_zero fun h => hfl0 (BitVec.eq_of_toNat_eq h)
        have hflSub : (dyn.fl - 1#64).toNat = dyn.fl.toNat - 1 := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ dyn.fl.toNat; omega),
            show (1#64 : BitVec 64).toNat = 1 from rfl]
        let dyn1 : SfTcDyn := { dyn with recD := dyn.recD + 1#64, fl := dyn.fl - 1#64 }
        refine hOk (kf - 1) m1 (by omega)
          ⟨mF, mExt, mEnv, H_real, dyn1, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes,
           hC, hmF, hAF, hFr, hPlug, hmEnv, hRaw, hSub, hDisjRE, hDisjRC, hDisjEC, hDisjBA,
           hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, by dsimp [dyn1]; omega, herr0,
           hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx,
           by dsimp only [dyn1]; unfold msTcFixedMem lkTypeCheckerMem; fperm hm1⟩

theorem akf_recExit_ok {progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m
    Q0}
    (hI0 : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m)
    (hK : ∀ m1, AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf
      m1 → Q0 m1) :
    scopedRecDepthExit cfgMs.tc Q0 m := by
  rcases hI0 with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hC, hmF, hAF, hFrF, hPlug, hmEnv, hRawFr, hSub, hDisjRE, hDisjRC, hDisjEC, hDisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hm⟩
  refine ⟨dyn.recD, _, by unfold msTcFixedMem lkTypeCheckerMem at hm; fperm hm, fun m1 hm1 => ?_⟩
  exact hK m1 ⟨mF, mExt, mEnv, H_real, { dyn with recD := dyn.recD - 1#64 }, cs, R_pin, R_ext,
    A_ext, ngPfx, ngIdx, pfxNm, lctxNodes, hC, hmF, hAF, hFrF, hPlug, hmEnv, hRawFr, hSub,
    hDisjRE, hDisjRC, hDisjEC, hDisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf,
    hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx,
    by unfold msTcFixedMem lkTypeCheckerMem; fperm hm1⟩

theorem akf_tcErrCode_ok {progNat fuelNat workCap bud env oc lkenv Γext Ψ cfgMs rawBase extInv H0 R0
    A F d kf code m0 Q0}
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m1 Q1}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False))
    (hI0 : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H0 R0 A F d kf m0)
      (hcode : code ≠ 0#32)
    (hK : ∀ ec m1, AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H0 R0 A F
      d kf m1 → Q0 ec m1) :
    mTcErrCode Γext cfgMs.tc code Q0 m0 := by
  refine khd_rdErr (akf_inv_to_ms hI0) fun err0 => ?_
  by_cases he0 : err0 ≠ 0#32
  · rw [ite_eq_left he0]; exact hK err0 m0 hI0
  · rw [ite_eq_right he0]
    exact ⟨_, hLiftExt (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
      (by mext) (by decide) (by decide)
      (akf_setErr_ok hI0 hcode fun m1 hI1 => khd_rdErr (akf_inv_to_ms hI1) fun _ => hK _ m1 hI1),
      fun _ _ hp => hp⟩

theorem akf_ensureErr_ok {progNat fuelNat workCap bud env oc lkenv Γext Ψ cfgMs rawBase extInv H0 R0
    A F d kf err m0 Q0}
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m1 Q1}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False))
    (hI0 : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H0 R0 A F d kf m0)
    (hK : ∀ m1, AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H0 R0 A F d
      kf m1 → Q0 m1) :
    mTcEnsureErr Γext cfgMs.tc err Q0 m0 := by
  refine khd_rdErr (akf_inv_to_ms hI0) fun cur => ?_
  by_cases hc : cur = 0#32 ∧ err ≠ 0#32
  · rw [ite_eq_left hc]
    exact ⟨_, hLiftExt (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
      (by mext) (by decide) (by decide) (akf_setErr_ok hI0 hc.2 hK), fun _ _ hp => hp⟩
  · rw [ite_eq_right hc]; exact hK m0 hI0

theorem akf_failOom_ok {progNat fuelNat workCap bud env oc lkenv Γext Ψ cfgMs rawBase extInv H0 R0 A
    F d kf m0 Q0}
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m1 Q1}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False))
    (hI0 : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H0 R0 A F d kf m0)
    (hK : ∀ ec m1, AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H0 R0 A F
      d kf m1 → Q0 ec m1) :
    mTcFailOom Γext cfgMs.tc Q0 m0 :=
  ⟨_, hLiftExt (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
    (by mext) (by decide) (by decide)
    (akf_setErr_ok hI0 (by decide) fun m1 hI1 => khd_rdErr (akf_inv_to_ms hI1) fun _ => hK _ m1
      hI1),
    fun _ _ hp => hp⟩

theorem akf_fail_ok {progNat fuelNat workCap bud env oc lkenv Γext Ψ cfgMs rawBase extInv H0 R0 A F
    d kf code e1 e2 nm m0 Q0}
    (extMono : ∀ {H1 H2 R1 A1 m1}, LkHeapLeOn (HeapReach H1 (rcSupp R1)) H1 H2 →
      extInv H1 R1 A1 m1 → extInv H2 R1 A1 m1)
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m1 Q1}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False))
    (hI0 : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H0 R0 A F d kf m0)
      (hcode : code ≠ 0#32)
    (he1 : LkLiveObjAtH H0 e1) (he2 : LkLiveObjAtH H0 e2) (hnm : LkLiveObjAtH H0 nm)
    (hK : ∀ ec H1 m1, MsStep cfgMs.R_env R0 (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1) →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R0 A F d kf m1 → Q0 ec m1) :
    mTcFail Γext cfgMs.tc code e1 e2 nm Q0 m0 :=
  ⟨_, hLiftExt (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
    (by mext) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hSetErr _ _ _ _
      (msReach_setErr_spec (extInv := extInv) (akf_inv_to_ms hI0) (fun hle h => extMono hle h)
        hcode he1 he2 hnm fun H1 m1 hext hI1 => khd_rdErr hI1 fun _ =>
          hK _ H1 m1 (msStep_mask (msStep_of_heapExt hext)) hI1)),
    fun _ _ hp => hp⟩

theorem akf_inc_ok {progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv Ψ H R A F d k x m}
    {Q : Post []}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R A F d k m) (hx :
      LkLiveObjAtH H x)
    (hQ : ∀ H' m', MsStep cfg.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H' (rcAdd1 R x) A F d k
        m' → Q () m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_inc" [i64] [] (x, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.inc_has
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let R_loc := fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  have hRc0 : LkAlgHeapInvLe cfg.M H_real R_tot0 :=
    ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
  have hxR : LkLiveObjAtH H_real x :=
    hx.elim Or.inl fun h => h.elim (Or.inr ∘ Or.inl) fun ⟨o, ho⟩ =>
      Or.inr (Or.inr ⟨o, hSub.1 _ _ ho⟩)
  have hpayWf := khd_twoZoneExt_payWf hmem
  refine lkAlgLe_inc hRc0 hxR hmem fun m' hle hRc' hm' => ?_
  have hEqR := khd_rcAdd1_eq R_loc cfg.R_env R x
  have hB' : LkHeapMpzBoundWfOnReach (H_real.incAtN x 1)
      (rcSupp (fun q => R_loc q + rcFull cfg.R_env (rcAdd1 R x) q)) :=
    kfc_mpzOnReach_mono_roots (lkHeapMpzBoundWfOnReach_of_incAtN hSub hwf hpayWf hmpzLe hx)
      fun q hq => by
        by_cases hqx : q = x
        · exact Or.inr hqx
        · left; rw [← hEqR] at hq; unfold rcSupp rcAdd1 at hq; simp only [hqx, ↓reduceIte] at hq
          exact hq
  let H'_sub := lkHeapReachPart (H_real.incAtN x 1)
    (rcSupp (fun q => R_loc q + rcFull cfg.R_env (rcAdd1 R x) q))
  have hSub' := lkHeapReachPart_strictSub hB'
  have hst' : MsStep cfg.R_env R H H'_sub :=
    kfc_strictSub_msStep hSub hle.to_on
      (fun q hq => by dsimp only [rcSupp, R_tot0] at hq ⊢; omega)
      (fun q hq => by dsimp only [rcSupp, rcFull, rcAdd1] at hq ⊢; split <;> omega)
  exact hQ H'_sub m' (msStep_mask hst')
    (akf_repack_sameCs_direct extMono hC hmF hAF hFr hmExt hmEnv hRaw hdisjRE hdisjRC hdisjEC
      hdisjBA hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx hle.to_on (hEqR ▸ hRc') hSub' hm')

theorem akf_dec_ok {progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv Ψ H R A F d k x m}
    {Q : Post [i32]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H (rcAdd1 R x) A F d
      k m)
    (hQ : ∀ r H' m', MsStep cfg.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H' R A F d k m' → Q (r,
        ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_dec" [i64, i64] [i32] (cfg.rt, x, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hDecExt
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let R_loc := fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q
  have hFrRest := msReachEx_extFramed (dyn := dyn) (ngPfx := ngPfx) (ngIdx := ngIdx)
    hRaw (extFramed hmExt) hcsWf hFr
  have hEq := khd_rcAdd1_eq R_loc cfg.R_env R x
  have hpayWf := khd_twoZoneExt_payWf hmem
  have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hmpzLe
  have hRc0 : LkAlgHeapInvLe cfg.M H_real (rcAdd1 (fun q => R_loc q + rcFull cfg.R_env R q) x) :=
    hEq ▸ ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
  refine lkAlgLe_dec hFrRest hRc0 hmem fun r H_real' m' hle hsub hRc' hm' => ?_
  have hB' : LkHeapMpzBoundWfOnReach H_real' (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q)) :=
    lkHeapMpzBoundWfOnReach_of_subPay hwf hpayWf hB0 hRc'.2.2.2.2.1 hsub fun q hq => by
      dsimp only [rcSupp, rcFull, rcAdd1] at hq ⊢; split <;> omega
  let H'_sub := lkHeapReachPart H_real' (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q))
  have hSub' := lkHeapReachPart_strictSub hB'
  have hSubR : LkHeapStrictSub H H_real (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q)) :=
    ⟨hSub.1, hSub.2.1, hSub.2.2.1, fun p o hr ho =>
      hSub.2.2.2 p o (heapReach_mono_root (fun q hq => by
        dsimp only [rcSupp, R_loc, rcFull, rcAdd1] at hq ⊢; split <;> omega) p hr) ho⟩
  have hst' : MsStep cfg.R_env R H H'_sub :=
    kfc_strictSub_msStep hSubR hle
      (fun q hq => by dsimp only [rcSupp] at hq ⊢; omega)
      (fun q hq => by dsimp only [rcSupp] at hq ⊢; omega)
  have hLiveR : ∀ p, rcSupp (fun q => R_loc q + rcFull cfg.R_env R q) p → LkLiveObjAtH H_real p :=
    fun p hp => hLive p (by dsimp only [rcSupp, R_loc, rcFull, rcAdd1] at hp ⊢; split <;> omega)
  exact hQ r H'_sub m' (msStep_mask hst')
    (akf_repack_sameCs_direct extMono hC hmF hAF hFr hmExt hmEnv hRaw hdisjRE hdisjRC hdisjEC
      hdisjBA hnd hLiveR hcsWf hfl herr0 hlen hch hlp hng hngIdx hle hRc' hSub' hm')

theorem akf_decObj_ok {progNat fuelNat workCap bud env oc lkenv Γext Ψ cfgMs rawBase extInv H0 R0 A
    F d kf x m0 Q0}
    (extMono : ∀ {H1 H2 R1 A1 m1}, LkHeapLeOn (HeapReach H1 (rcSupp R1)) H1 H2 →
      extInv H1 R1 A1 m1 → extInv H2 R1 A1 m1)
    (extFramed : ∀ {H1 R1 A1 m1}, extInv H1 R1 A1 m1 → LkExtFramed A1 (Eq m1))
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m1 Q1}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False))
    (hI0 : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H0 (rcAdd1 R0 x) A
      F d kf m0)
    (hK : ∀ H1 m1, MsStep cfgMs.R_env R0 (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1) →
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H1 R0 A F d kf m1 → Q0
        m1) :
    cDec Γext cfgMs.rt x Q0 m0 :=
  ⟨_, hLiftExt (ex := Extern.mk "lk_dec" [i64, i64] [i32]) (by mext) (by decide) (by decide)
    (akf_dec_ok (extInv := extInv) (fun hle h => extMono hle h) (fun h => extFramed h) hI0
      fun _ H1 m1 hMs1 hI1 => hK H1 m1 hMs1 hI1),
    fun _ _ hp => hp⟩

theorem akf_clean_ok {progNat fuelNat workCap bud env oc lkenv Γext Ψ cfgMs rawBase extInv H0 R A F
    d kf tN sN m0 res}
    {Q : Post [.bool, .bool, i32]}
    (extMono : ∀ {H1 H2 R1 A1 m1}, LkHeapLeOn (HeapReach H1 (rcSupp R1)) H1 H2 →
      extInv H1 R1 A1 m1 → extInv H2 R1 A1 m1)
    (extFramed : ∀ {H1 R1 A1 m1}, extInv H1 R1 A1 m1 → LkExtFramed A1 (Eq m1))
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m1 Q1}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False))
    (hI0 : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H0 (rcAdd1 (rcAdd1
      R sN) tN) A F d kf m0)
    (hK : ∀ H2 m2, MsStep cfgMs.R_env R (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H2) →
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H2 R A F d kf m2 → Q
        res m2) :
    leanTcDefEqCoreClean Γext cfgMs.rt cfgMs.tc tN sN Q res m0 := by
  dsimp only [leanTcDefEqCoreClean]
  refine kf_dec1N_ok hLiftExt 2 ?_
  refine akf_decObj_ok (extInv := extInv) (fun hle h => extMono hle h) (fun h => extFramed h)
    hLiftExt hI0 fun H1 m1 hMs1 hI1 => ?_
  refine akf_decObj_ok (extInv := extInv) (fun hle h => extMono hle h) (fun h => extFramed h)
    hLiftExt hI1 fun H2 m2 hMs2 hI2 => ?_
  refine kf_dec1N_ok hLiftExt 2 ?_
  exact akf_recExit_ok hI2 fun m3 hI3 =>
    let ⟨hnd, hL⟩ := khd_msReach_live_mask (akf_inv_to_ms hI0)
    hK H2 m3 (UnivTcTotalTermBase.msStep_trans hnd
      (fun p hp => hL p (by dsimp only [rcSupp, rcFull, rcAdd1] at hp ⊢; split <;> split <;> omega))
      (msStep_weaken_add1 hMs1) hMs2) hI3

theorem akf_adoptErrNe0_zero {progNat fuelNat workCap bud env oc lkenv Γext Ψ cfgMs rawBase extInv
    H0 R0 A F d kf m0
    onErr onOk}
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m1 Q1}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False))
    (hI0 : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H0 R0 A F d kf m0)
    (hErr : ∀ ec m1, ec ≠ 0#32 →
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H0 R0 A F d kf m1 →
        onErr ec m1) :
    mAdoptTcRes Γext cfgMs.rt cfgMs.tc 0#64 onErr onOk m0 := by
  dsimp only [mAdoptTcRes]
  refine khd_rdErr (akf_inv_to_ms hI0) fun err0 => ?_
  by_cases he0 : err0 ≠ 0#32
  · rw [ite_eq_left he0, ite_eq_right (by decide)]; exact hErr err0 m0 he0 hI0
  · rw [ite_eq_right he0, ite_eq_left rfl]
    refine ⟨_, hLiftExt (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
      (by mext) (by decide) (by decide)
      (akf_setErr_ok hI0 (by decide) fun m1 hI1 => khd_rdErr (akf_inv_to_ms hI1) fun err1 =>
        hErr (if err1 ≠ 0#32 then err1 else 15#32) m1 (by split <;> first | assumption | decide)
          hI1),
      fun _ _ hp => hp⟩

theorem akf_adoptErrNe0_nz {progNat fuelNat workCap bud env oc lkenv Γext Ψ cfgMs rawBase extInv H0
    R0 A F d kf raw m0
    onErr onOk}
    (extMono : ∀ {H1 H2 R1 A1 m1}, LkHeapLeOn (HeapReach H1 (rcSupp R1)) H1 H2 →
      extInv H1 R1 A1 m1 → extInv H2 R1 A1 m1)
    (extFramed : ∀ {H1 R1 A1 m1}, extInv H1 R1 A1 m1 → LkExtFramed A1 (Eq m1))
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m1 Q1}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False))
    (hraw : raw ≠ 0#64)
    (hI0 : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H0 (rcAdd1 R0 raw)
      A F d kf m0)
    (hErr : ∀ ec H1 m1, ec ≠ 0#32 →
      MsStep cfgMs.R_env R0 (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1) →
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H1 R0 A F d kf m1 →
        onErr ec m1)
    (hOk : onOk raw m0) :
    mAdoptTcRes Γext cfgMs.rt cfgMs.tc raw onErr onOk m0 := by
  dsimp only [mAdoptTcRes]
  rcases hI0 with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  refine ⟨dyn.err, _, by unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hmem; fperm hmem,
    ?_⟩
  dsimp only
  by_cases he0 : dyn.err ≠ 0#32
  · rw [ite_eq_left he0, ite_eq_left hraw]
    let R_loc := fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q
    have hFrRest := msReachEx_extFramed (dyn := dyn) (ngPfx := ngPfx) (ngIdx := ngIdx)
      hRaw (extFramed hmExt) hcsWf hFr
    have hEq := khd_rcAdd1_eq R_loc cfgMs.R_env R0 raw
    have hpayWf := khd_twoZoneExt_payWf hmem
    have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hmpzLe
    have hRc0 : LkAlgHeapInvLe cfgMs.M H_real
        (rcAdd1 (fun q => R_loc q + rcFull cfgMs.R_env R0 q) raw) :=
      hEq ▸ ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
    refine ⟨_, hLiftExt (ex := Extern.mk "lk_dec" [i64, i64] [i32]) (by mext) (by decide)
      (by decide) (sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hDecExt _ _ _ _
        (lkAlgLe_dec hFrRest hRc0 hmem fun _ Hr1 m1 hle hsub hRc1 hm1 => ?_)),
      fun _ _ hp => hp⟩
    have hB1 : LkHeapMpzBoundWfOnReach Hr1
        (rcSupp (fun q => R_loc q + rcFull cfgMs.R_env R0 q)) :=
      lkHeapMpzBoundWfOnReach_of_subPay hwf hpayWf hB0 hRc1.2.2.2.2.1 hsub fun q hq => by
        dsimp only [rcSupp, rcFull, rcAdd1] at hq ⊢; split <;> omega
    let H1_sub := lkHeapReachPart Hr1 (rcSupp (fun q => R_loc q + rcFull cfgMs.R_env R0 q))
    have hSub1 := lkHeapReachPart_strictSub hB1
    have hSubR : LkHeapStrictSub H0 H_real (rcSupp (fun q => R_loc q + rcFull cfgMs.R_env R0 q)) :=
      ⟨hSub.1, hSub.2.1, hSub.2.2.1, fun p o hr ho =>
        hSub.2.2.2 p o (heapReach_mono_root (fun q hq => by
          dsimp only [rcSupp, R_loc, rcFull, rcAdd1] at hq ⊢; split <;> omega) p hr) ho⟩
    have hst1 : MsStep cfgMs.R_env R0 H0 H1_sub :=
      kfc_strictSub_msStep hSubR hle
        (fun q hq => by dsimp only [rcSupp] at hq ⊢; omega)
        (fun q hq => by dsimp only [rcSupp] at hq ⊢; omega)
    have hLiveR : ∀ p, rcSupp (fun q => R_loc q + rcFull cfgMs.R_env R0 q) p →
        LkLiveObjAtH H_real p := fun p hp =>
      hLive p (by dsimp only [rcSupp, R_loc, rcFull, rcAdd1] at hp ⊢; split <;> omega)
    have hI1 := akf_repack_sameCs_direct (extInv := extInv) (fun hle0 h => extMono hle0 h) hC
      hmF hAF hFr hmExt hmEnv hRaw hdisjRE hdisjRC hdisjEC hdisjBA hnd hLiveR hcsWf hfl herr0
      hlen hch hlp hng hngIdx hle hRc1 hSub1 hm1
    exact ⟨dyn.err, _, by unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm1; fperm hm1,
      hErr dyn.err H1_sub m1 he0 (msStep_mask hst1) hI1⟩
  · rw [ite_eq_right he0, ite_eq_right hraw]; exact hOk

/-! ## 3. `AkfTcInv` Literal-Type, Instantiation, & Vector Primitives -/

/-- Exact `lk_lit_type` on `AkfTcInv`: returns `.const "Nat" []` / `.const "String" []`! -/
theorem akf_litType_ok {progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv Ψ H R A F d k l
    lit m} {Q : Post [i64]}
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hl : LiveLitIn H l lit)
    (hQ : ∀ r H' m', MsStep cfg.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H' (if r = 0#64 then R
        else rcAdd1 R r)
        A F d k m' →
      (r ≠ 0#64 → LiveExprIn H' r (kfLitTyExpr lit)) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_lit_type" [i64, i64] [i64] (cfg.rt, l, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hLitTy
  dsimp only [lkLitTypeLiveSpec, TypeChecker.EngineWpState.lkCps]
  have hinv := msReach_to_liveHeapInv (akf_inv_to_ms hm)
  refine akf_algLe_add1 hm (fun hle h => extMono hle h) (fun h => extFramed h)
    fun H_real ext R_loc F_rest hSub hFr hSt hmTZ hRep => ?_
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
  have hFr0 : LkFreshRcOk H_real H_real [] := lkFreshRcOk_init hmTZ
  have hRepFresh : ∀ (roots : List (BitVec 64)) (r : BitVec 64) {H' : LkHeapMap} {m' : Mem 64}
      (hrE : r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧ LkExprNatsBound rE),
      LkFreshRcOk H_real H' roots →
      (∀ p, (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r) p = R_tot0 p + roots.count p) →
      (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty ext ⋆ F_rest) m' →
      ∃ H'_sub, MsStep cfg.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H'_sub) ∧
        LkHeapStrictSub H'_sub H' (rcSupp (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r)) ∧
        AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H'_sub
          (if r = 0#64 then R else rcAdd1 R r) A F d k m' := by
    intro roots r H' m' hrE hFrOk hEqR hm'
    have hle := lkFreshRcOk_to_heapLe hFrOk
    have hEqFn : (fun p => R_tot0 p + roots.count p) =
        (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r) := (funext hEqR).symm
    have hSt' : LkAlgHeapInvLe cfg.M H' (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r) :=
      hEqFn ▸ lkAlgLe_freshRcOk_to_algLe hSt hFrOk
    have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hSt.2.2.2.2.2.2.2 hB0
      (fun _ h => h) hle.to_on hSt'.2.2.2.2.1
    have hB' : LkHeapMpzBoundWfOnReach H'
        (rcSupp (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r)) := by
      by_cases hr0 : r = 0#64
      · rw [ite_eq_left hr0]; exact hBbase
      · rw [ite_eq_right hr0]
        obtain ⟨rE, hlive, hnb⟩ := hrE hr0
        exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
          (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 hlive
            (hSt'.2.2.1 r rE hlive).2 hnb)
    exact hRep r H' m' hle.to_on hSt' hB' hm'
  have mkPost : ∀ (tag : BitVec 32),
      ((∃ n, lit = .natVal n ∧ tag = 0#32) ∨ (∃ sbs, lit = .strVal sbs ∧ tag = 1#32)) →
      let bs := lkLitTypeBytes tag; let total := 32 + (bs.length + 1)
      ∃ (regs0 : List RegionEntry) (live0 : AllocMap) (rm0 : LkRtMeta) (R0 : Mem 64 → Prop),
        (MultiHeapInv cfg.rt regs0 live0 ⋆ lkRtMetaMem cfg.rt rm0 ⋆ R0) m ∧
        (∀ m1, MultiMayOom regs0 total →
          (MultiHeapInv cfg.rt regs0 live0 ⋆ lkRtMetaMem cfg.rt rm0 ⋆ R0) m1 → Q (0#64, ()) m1) ∧
        (∀ s regs1 capS m2, SameRegionsGeom regs0 regs1 → s ≠ 0#64 → s.toNat % 16 = 0 →
          isTaggedScalar s = false → total ≤ capS → capS = allocCap total → 16 ≤ capS →
          capS % 16 = 0 → s.toNat + capS < 2 ^ 64 → live0 s = none →
          (MultiHeapInv cfg.rt regs1 (live0.insert s capS) ⋆
           lkRtMetaMem cfg.rt { rm0 with liveObjs := (BitVec.ofNat 64 rm0.liveObjs + 1#64).toNat } ⋆
           LkHeapObj.atPtr s (lkFreshAsciiStrObj bs capS) ⋆ R0) m2 →
          lkCps lkNameMkStrExtSpec (cfg.rt, 1#64, s, ()) (fun (nm, ()) m3 =>
            if nm = 0#64 then Q (0#64, ()) m3
            else lkCps lkExprMkConstExtSpec (cfg.rt, nm, 1#64, ()) Q m3) m2) := by
    intro tag hlt; dsimp only
    obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hmTZ
    refine ⟨regs, live, rm, R0, hmU, fun m1 _ hm1 => ?_,
      fun s regs1 capS m2 hgeom hsNe hsAl hsNs hleCap _ _ _ hfit hnone hm2 => ?_⟩
    · obtain ⟨H'_sub, hst, _, hm'⟩ := hRepFresh [] 0#64 (fun h => absurd rfl h) hFr0
        (fun _ => by simp)
        (hKeep regs m1 (by exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩) hm1)
      exact hQ 0#64 H'_sub m1 hst hm' (fun h => absurd rfl h)
    · let bs := lkLitTypeBytes tag
      let strObj := lkFreshAsciiStrObj bs capS
      have hpayWf : strObj.pay.Wf strObj.hdr capS := by
        dsimp only [strObj, lkFreshAsciiStrObj, LkObjPayload.Wf, lkMkStringHdr]
        exact ⟨rfl, Nat.succ_pos _, Nat.le_refl _, by simp, hleCap, by omega⟩
      have hm2' : (MultiHeapInv cfg.rt regs1 (live.insert s capS) ⋆
          lkRtMetaMem cfg.rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
          LeanObjHdr.bytesRep.atPtr s strObj.hdr ⋆ strObj.pay.atPtr s capS ⋆ R0) m2 := by
        dsimp only [strObj, LkHeapObj.atPtr] at hm2 ⊢; fperm hm2
      obtain ⟨hHs, hm2Ext⟩ := hIns s capS regs1 m2 strObj.hdr strObj.pay hgeom hsNe hsAl hsNs
        (by dsimp only [strObj, lkFreshAsciiStrObj, lkMkStringHdr]; decide) hnone hpayWf rfl hm2'
      have hFrS : LkFreshRcOk H_real (H_real.insert s strObj) [s] :=
        lkFreshRcOk_alloc (eo := strObj)
          (by simpa [strObj, lkFreshAsciiStrObj, LkObjPayload.children] using hFr0)
          hHs hsNe hsNs rfl (by dsimp only [strObj, lkFreshAsciiStrObj, lkMkStringHdr]; decide)
          (fun _ _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
      have hStrLive : LiveStrIn (H_real.insert s strObj) s bs :=
        ⟨hsNe, hsNs, by rcases hlt with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide,
          Or.inl ⟨strObj, bs.length + 1, bs.length + 1, bs.length,
            by simp [LkHeapMap.insert], rfl, rfl, rfl⟩⟩
      have hFrS' : LkFreshRcOk H_real (H_real.insert s strObj) [1#64, s] :=
        lkFreshRcOk_add_scalar (Or.inr (by decide)) hFrS
      refine lkFresh_nameMkStr_step hFr hFrS' (pre := .anonymous) rfl hStrLive hm2Ext
        fun nm H1 m3 hres1 => ?_; dsimp only
      rcases hres1 with ⟨rfl, hFr1, hm3⟩ | ⟨hnm0, _, hFr1, hNm1, hm3⟩
      · rw [ite_eq_left rfl]
        obtain ⟨H1_sub, hst, _, hm'⟩ := hRepFresh [] 0#64 (fun h => absurd rfl h) hFr1
          (fun _ => by simp) hm3
        exact hQ 0#64 H1_sub m3 hst hm' (fun h => absurd rfl h)
      · rw [ite_eq_right hnm0]
        have hFr1' : LkFreshRcOk H_real H1 [nm, 1#64] := by
          rcases lkFreshRcOk_add_scalar (s := 1#64) (Or.inr (by decide)) hFr1 with
            ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, addrs, hnd, hdom, hrc⟩
          refine ⟨h1, h2, h3, h4, h5, h6, h7, h8,
            (fun r hr => h9 r (by
              rcases List.mem_cons.mp hr with rfl | hr
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rcases List.mem_cons.mp hr with rfl | h
                · exact List.mem_cons_self
                · cases h)),
            addrs, hnd, hdom, fun q o hq h0 => ?_⟩
          simpa [List.count_cons, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
            hrc q o hq h0
        refine lkFresh_exprMkConst_step hFr (lkFreshRcOk_to_csSzWf hSt.2.2.2.2.2.1 hFr1) hFr1'
          hNm1 (us := []) rfl (fun _ h => nomatch h) hm3 fun ty H2 m4 hres2 => ?_
        rcases hres2 with ⟨rfl, hFr2, hm4⟩ | ⟨hty0, _, hFr2, hTy2, _, hm4⟩
        · obtain ⟨H2_sub, hst, _, hm'⟩ := hRepFresh [] 0#64 (fun h => absurd rfl h) hFr2
            (fun _ => by simp) hm4
          exact hQ 0#64 H2_sub m4 hst hm' (fun h => absurd rfl h)
        · have hTyNb : LkExprNatsBound (.const (.str .anonymous bs) []) :=
            ⟨trivial, fun _ h => nomatch h⟩
          obtain ⟨H2_sub, hst, hSub2, hm'⟩ := hRepFresh [ty] ty
            (fun _ => ⟨.const (.str .anonymous bs) [], hTy2, hTyNb⟩) hFr2 (fun p => by
              rw [ite_eq_right hty0]; unfold rcAdd1; by_cases hp : p = ty
              · subst hp; simp
              · simp [hp, Ne.symm hp]) hm4
          have hResE : LkExpr.const (.str .anonymous bs) [] = kfLitTyExpr lit := by
            have hNatB : lkLitTypeBytes 0#32 = "Nat".toUTF8.toList := by t_kernel_rfl
            have hStrB : lkLitTypeBytes 1#32 = "String".toUTF8.toList := by t_kernel_rfl
            rcases hlt with ⟨_, hlitEq, rfl⟩ | ⟨_, hlitEq, rfl⟩
            · rw [hlitEq]; exact congrArg (fun x => LkExpr.const (.str .anonymous x) []) hNatB
            · rw [hlitEq]; exact congrArg (fun x => LkExpr.const (.str .anonymous x) []) hStrB
          rw [hResE] at hTy2
          exact hQ ty H2_sub m4 hst hm' fun _ =>
            liveExprIn_of_strictSub hSub2
              (TwoZoneReach.root (by
                rw [ite_eq_right hty0]; dsimp only [rcSupp, rcAdd1]; rw [ite_eq_left rfl]; omega))
              hTy2
  dsimp only [lkObjTagSpec]
  cases lit with
  | natVal n =>
    rcases hl with ⟨_, hc, _⟩
    obtain ⟨hdr, _, htag, _, _, hmC⟩ := liveCtor_sep hinv hc
    rw [ite_eq_right (by rw [hc.2.1]; decide)]
    have htag0 : hdr.tag.setWidth 32 = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr.tag.isLt; omega)]; exact htag
    exact ⟨hdr, _, by fperm hmC, mkPost _ (Or.inl ⟨n, rfl, htag0⟩)⟩
  | strVal sbs =>
    rcases hl with ⟨_, hc, _⟩
    obtain ⟨hdr, _, htag, _, _, hmC⟩ := liveCtor_sep hinv hc
    rw [ite_eq_right (by rw [hc.2.1]; decide)]
    have htag1 : hdr.tag.setWidth 32 = 1#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr.tag.isLt; omega)]; exact htag
    exact ⟨hdr, _, by fperm hmC, mkPost _ (Or.inr ⟨sbs, rfl, htag1⟩)⟩

end

private theorem kfo_maxSubMData_le_M {M : Nat} {H : LkHeapMap}
    (hmd : ∀ p e, LiveExprIn H p e → lkMDataDepth e ≤ M) :
    ∀ {p : BitVec 64} {e : LkExpr}, LiveExprIn H p e → lkExprMaxSubMDataDepth e ≤ M
  | _, .app _ _, ⟨_, _, _, hf, ha⟩ =>
    Nat.max_le.mpr ⟨kfo_maxSubMData_le_M hmd hf, kfo_maxSubMData_le_M hmd ha⟩
  | _, .lam _ _ _ _, ⟨_, _, _, _, _, ht, hb⟩
  | _, .forallE _ _ _ _, ⟨_, _, _, _, _, ht, hb⟩ =>
    Nat.max_le.mpr ⟨kfo_maxSubMData_le_M hmd ht, kfo_maxSubMData_le_M hmd hb⟩
  | _, .letE _ _ _ _ _, ⟨_, _, _, _, _, _, ht, hv, hb⟩ =>
    Nat.max_le.mpr ⟨kfo_maxSubMData_le_M hmd ht,
      Nat.max_le.mpr ⟨kfo_maxSubMData_le_M hmd hv, kfo_maxSubMData_le_M hmd hb⟩⟩
  | _, .mdata _ _, he => by
    have h1 := hmd _ _ he
    rcases he with ⟨_, _, _, _, he'⟩
    exact Nat.max_le.mpr ⟨h1, kfo_maxSubMData_le_M hmd he'⟩
  | _, .proj _ _ e', ⟨_, _, _, _, _, _, he'⟩ =>
    kfo_maxSubMData_le_M (e := e') hmd he'
  | _, .bvar _, _ | _, .fvar _, _ | _, .mvar _, _
  | _, .sort _, _ | _, .const _ _, _ | _, .lit _, _ => Nat.zero_le _

private theorem kfo_sfCanonΓL1_le_Γ1b (ro : RoState) (Ψ1b : CodeSpecEnv) :
    Env.le (sfCanonΓL1 lkSfRtLiveMod ro)
      (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) := by
  have hD := sfBudSccCovers_b.2; simp only [sfCheckDisj5, Bool.and_eq_true] at hD
  have hdom1 : EnvDomSub (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfRtLiveMod.fns.map Fn.name) := by
    unfold sfCanonΓL1
    simpa only [List.append_nil] using
      envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := lkSfRtLiveMod.fns) envDomSub_bot
  have hx1 : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
    unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
  have hNotLive : ∀ nm ∈ lkSfAccHookMod.fns.map Fn.name, nm ∉ lkSfRtLiveMod.fns.map Fn.name := by
    intro nm hnm hlive
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hlive
    have h1 := List.all_eq_true.mp hD.1.1.1.2 f.name hnm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    have h2 := List.all_eq_true.mp hD.1.1.1.1.1.1.1 f.name
      (List.contains_iff_mem.mp (List.mem_filter.mp hf).2)
    rw [h1.1] at h2; cases h2
  exact foldFnEnv_le hx1 hdom1 (listNodup_nodup hD.1.1.1.1.1.2) hNotLive

private theorem kfo_liveLpsIn_to_natsBound {H : LkHeapMap}
    (hmpzB : UnivTcWhnfDeepWpInstBase.LkHeapMpzBoundWf H) :
    ∀ {p : BitVec 64} {lps : List LkName}, LiveLpsIn H p lps → ∀ n ∈ lps, LkNameNatsBound n
  | _, [], _, _, h => nomatch h
  | _, x :: xs, ⟨_, _, _, hx, htl⟩, n, hn => by
    rcases List.mem_cons.mp hn with rfl | hmem
    · exact liveNameIn_to_natsBound hmpzB hx
    · exact kfo_liveLpsIn_to_natsBound hmpzB htl n hmem

private theorem kfo_region_to_u64Vec {p : BitVec 64} {n capB : Nat} {m : Mem 64}
    (hle : 8 * n ≤ capB) (hlt : capB < 2 ^ 64) (hr : region p capB m) :
    ∃ ptrs : List (BitVec 64), ptrs.length = n ∧ u64VecMem p capB ptrs m := by
  have hsp := region_split_at (p := p) (a := 8 * n) (b := capB) hle (by omega)
  rw [hsp] at hr
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hr
  obtain ⟨ptrs, hlen, harr⟩ := region_to_array64 n (by omega) hm1
  refine ⟨ptrs, hlen, ?_⟩
  unfold u64VecMem; rw [hlen]; exact sep_iff.mpr ⟨m1, m2, hu, hd, harr, hm2⟩

private theorem kfo_u64Vec_to_region {p : BitVec 64} {capB : Nat} {ptrs : List (BitVec 64)}
    {m : Mem 64} (h8 : 8 * ptrs.length ≤ capB) (hlt : capB < 2 ^ 64)
    (hv : u64VecMem p capB ptrs m) : region p capB m := by
  unfold u64VecMem at hv
  rw [RegionBytes.array64_eq_bytes p ptrs (by omega)] at hv
  obtain ⟨m1, m2, hu, hd, hm1, tail, htl, hm2Eq⟩ := sep_iff.mp hv
  have hlenB : (bytesOf (t := i64) ptrs).length = 8 * ptrs.length := by rw [bytesOf_length]; rfl
  have hbs : bytes p (bytesOf (t := i64) ptrs ++ tail) m :=
    bytes_append_imp_len p _ tail (8 * ptrs.length) hlenB (by omega) m
      (sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2Eq.symm⟩)
  exact ⟨bytesOf (t := i64) ptrs ++ tail, by rw [List.length_append, hlenB, htl]; omega, hbs.symm⟩

public section

/-- Exact `lk_expr_instantiate1` on `AkfTcInv`: returns `eE.instantiatePure 0 [sE] false`! -/
theorem akf_inst1_ok {progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv Ψ H R A F d k e eE
    s sE m} {Q : Post [i64]}
    (hM0 : cfg.M = 0)
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (he : LiveExprIn H e eE) (hs : LiveExprIn H s sE)
    (hQ : ∀ r H' m', MsStep cfg.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H' (if r = 0#64 then R
        else rcAdd1 R r)
        A F d k m' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiatePure 0 [sE] false)) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_instantiate1" [i64, i64, i64] [i64]
      (cfg.rt, e, s, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_extra (S := lkExprInstantiate1LeSpec) (by mem_extra_idx_kfo 23)
  refine akf_algLe_add1 hm (fun hle h => extMono hle h) (fun h => extFramed h)
    fun H_real ext R_loc F_rest hSub hFr hSt hmTZ hRep => ?_
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
  have heR := liveExprIn_mono (lkHeapStrictSub_le hSub) he
  have hsR := liveExprIn_mono (lkHeapStrictSub_le hSub) hs
  have heNb := liveExprIn_to_natsBound hSub.2.1 he
  have hsNb := liveExprIn_to_natsBound hSub.2.1 hs
  have hMdE : lkExprMaxSubMDataDepth eE + lkMDataDepth sE ≤ cfg.M := by
    have h1 := kfo_maxSubMData_le_M (fun _ _ h => (hSt.2.2.1 _ _ h).1) heR
    have h2 := (hSt.2.2.1 _ _ hsR).1; omega
  refine ⟨cfg.M, cfg.M, H_real, R_tot0, ext, eE, sE, F_rest, Nat.le_refl _,
    hMdE, hFr, hSt, heR, hsR, hmTZ,
    fun r H' m' hle hSt' hm' hres => ?_⟩
  have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hSt.2.2.2.2.2.2.2 hB0
    (fun _ h => h) hle.to_on hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H'
      (rcSupp (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r)) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; exact hBbase
    · rw [ite_eq_right hr0]
      have hnb := UnivMpzBoundLePart3b.lkExprNatsBound_instantiatePure_live heNb
        (fun a ha => by simp at ha; subst ha; exact hsNb) (hres hr0)
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
        (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0)
          (hSt'.2.2.1 r _ (hres hr0)).2 hnb)
  obtain ⟨H'_sub, hst, hSub', hm'⟩ := hRep r H' m' hle.to_on hSt' hB' hm'
  exact hQ r H'_sub m' hst hm' fun hr0 =>
    liveExprIn_of_strictSub hSub'
      (TwoZoneReach.root (by
        rw [ite_eq_right hr0]; dsimp only [rcSupp, rcAdd1]; rw [ite_eq_left rfl]; omega)) (hres hr0)

end

private theorem kfo_array64_dom_eq :
    ∀ {p : BitVec 64} {xs ys : List (BitVec 64)} {m1 m2 : Mem 64},
      xs.length = ys.length → array64 p xs m1 → array64 p ys m2 → ∀ q, q ∈ m1 ↔ q ∈ m2
  | _, [], [], m1, m2, _, h1, h2 => by
    simp only [array64_nil] at h1 h2; rw [emp_iff.mp h1, emp_iff.mp h2]; exact fun _ => Iff.rfl
  | _, _ :: _, [], _, _, hl, _, _ => by simp at hl
  | _, [], _ :: _, _, _, hl, _, _ => by simp at hl
  | p, _ :: xs, _ :: ys, _, _, hl, h1, h2 => by
    simp only [array64_cons] at h1 h2
    obtain ⟨a1, b1, rfl, _, ha1, hb1⟩ := sep_iff.mp h1
    obtain ⟨a2, b2, rfl, _, ha2, hb2⟩ := sep_iff.mp h2
    have hdomA : ∀ z, z ∈ a1 ↔ z ∈ a2 := fun z => by
      have e1 : a1 = (scalarToBytes i64 _).At p := ha1.symm
      have e2 : a2 = (scalarToBytes i64 _).At p := ha2.symm
      rw [e1, e2, mem_At_iff, mem_At_iff, scalarToBytes_length, scalarToBytes_length]
    have hdomB := kfo_array64_dom_eq (by simpa using hl) hb1 hb2
    intro q
    exact Std.ExtHashMap.mem_union_iff.trans ((or_congr (hdomA q) (hdomB q)).trans
      Std.ExtHashMap.mem_union_iff.symm)

private theorem kfo_array64_det :
    ∀ {p : BitVec 64} {xs : List (BitVec 64)} {m1 m2 : Mem 64},
      array64 p xs m1 → array64 p xs m2 → m1 = m2
  | _, [], m1, m2, h1, h2 => by
    simp only [array64_nil] at h1 h2; rw [emp_iff.mp h1, emp_iff.mp h2]
  | p, _ :: xs, _, _, h1, h2 => by
    simp only [array64_cons] at h1 h2
    obtain ⟨a1, b1, rfl, _, ha1, hb1⟩ := sep_iff.mp h1
    obtain ⟨a2, b2, rfl, _, ha2, hb2⟩ := sep_iff.mp h2
    have hA : a1 = a2 := ha1.symm.trans ha2
    have hB : b1 = b2 := kfo_array64_det hb1 hb2
    rw [hA, hB]

public section

/-- Exact `lk_expr_instantiate_rev` on `AkfTcInv` for closed body `eE` (`hasLooseBVars = false`)
or arbitrary `argEs` matching `ptrs`. -/
theorem akf_instRev_ok {progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv Ψ H R A F d k e
    eE
    data capB ptrs argEs cnt m} {Q : Post [i64]}
    (hM0 : cfg.M = 0)
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R
      (bufA A data capB) (bufF data capB ptrs F) d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hd0 : data ≠ 0#64) (hplen : ptrs.length ≤ 0x01000000)
    (he : LiveExprIn H e eE) (hzip : LkExprListLiveBvr H argEs ptrs)
    (hcnt : cnt.toNat = ptrs.length)
    (hQ : ∀ r H' m', MsStep cfg.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H' (if r = 0#64 then R
        else rcAdd1 R r)
        (bufA A data capB) (bufF data capB ptrs F) d k m' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiatePure 0 argEs true)) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_instantiate_rev" [i64, i64, i64, i64] [i64]
      (cfg.rt, e, cnt, data + 0#64 * 8#64, ()) m Q (fun _ _ _ _ => False) := by
  have hZ : data + 0#64 * 8#64 = data := by simp
  rw [hZ]
  apply sfMpzBoundLe_lift_extra (S := lkExprInstantiateRevLeSpec) (by mem_extra_idx_kfo 22)
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let R_loc := fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  let ext := allocMapUnion A_base (bufA A data capB)
  have hSt : LkAlgHeapInvLe cfg.M H_real R_tot0 :=
    ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
  have hFrAll := msReachEx_extFramed (dyn := dyn) (ngPfx := ngPfx) (ngIdx := ngIdx)
    hRaw (extFramed hmExt) hcsWf hFr
  rw [bufF, ite_eq_right hd0] at hmF
  obtain ⟨mV, mB0, huF, hdF, hmV, hmB0⟩ := sep_iff.mp hmF
  unfold u64VecMem at hmV
  obtain ⟨mArr, mTail, huV, hdV, hmArr, hmTail⟩ := sep_iff.mp hmV
  let Frest : Mem 64 → Prop :=
    Eq mTail ⋆ Eq mB0 ⋆
    (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt)
  have hmF3 : (array64 data ptrs ⋆ Eq mTail ⋆ Eq mB0) mF := by
    have h1 := sep_iff.mpr ⟨mV, mB0, huF, hdF, sep_iff.mpr ⟨mArr, mTail, huV, hdV, hmArr, rfl⟩, rfl⟩
    fperm h1
  have hmSplit : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty ext ⋆
      array64 data ptrs ⋆ Frest) m := by
    have h0 := sep_mono (P := Eq mF) (fun _ h => h ▸ hmF3) (by
      dsimp only [ext, A_base]; fperm hmem :
      (Eq mF ⋆ (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty ext ⋆
        (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt))) m)
    dsimp only [Frest]; fperm h0
  have hFrSplit : LkExtFramed ext (array64 data ptrs ⋆ Frest) := by
    intro q c hq mx hmx
    have hdomA : ∀ m1, array64 data ptrs m1 → ∀ p, p ∈ m1 ↔ p ∈ mArr := fun m1 hm1 p =>
      kfo_array64_dom_eq rfl hm1 hmArr p
    obtain ⟨mA1, mR1, rfl, hd1', hmA1, hmR1⟩ := sep_iff.mp hmx
    obtain ⟨mT1, mR2, rfl, hd2', hmT1, hmR2⟩ := sep_iff.mp (by
      dsimp only [Frest] at hmR1; fperm hmR1 :
      (Eq mTail ⋆ (Eq mB0 ⋆
        (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt))) mR1)
    obtain ⟨mB1, mR3, rfl, hd3', hmB1, hmR3⟩ := sep_iff.mp hmR2
    have hT1 : mT1 = mTail := hmT1.symm; subst hT1
    have hB1 : mB1 = mB0 := hmB1.symm; subst hB1
    have hF1 : mV ∪ mB1 = mF := huF
    have hV1 : mArr ∪ mT1 = mV := huV
    have hd1 : mA1 ∩ (mT1 ∪ (mB1 ∪ mR3)) = ∅ := hd1'
    have hd2 : mT1 ∩ (mB1 ∪ mR3) = ∅ := hd2'
    have hd3 : mB1 ∩ mR3 = ∅ := hd3'
    have hmemF : q ∈ (mA1 ∪ (mT1 ∪ mB1)) ∪ mR3 → q ∈ mA1 ∪ (mT1 ∪ (mB1 ∪ mR3)) := by
      simp [Std.ExtHashMap.mem_union_iff, or_assoc]
    apply hmemF
    have hmemEq : ∀ p, p ∈ (mA1 ∪ (mT1 ∪ mB1)) ↔ p ∈ mF := fun p => by
      rw [← hF1, ← hV1]; simp only [Std.ExtHashMap.mem_union_iff, hdomA mA1 hmA1 p, or_assoc]
    have hmFake : (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)
        (mF ∪ mR3) := by
      have hdFake : mF ∩ mR3 = ∅ := by
        rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]
        intro p hp; rw [Std.ExtHashMap.mem_inter_iff] at hp
        have hp' := (hmemEq p).mpr hp.1
        rw [Std.ExtHashMap.mem_union_iff, Std.ExtHashMap.mem_union_iff] at hp'
        rcases hp' with h1 | h2 | h3
        · have : p ∈ mA1 ∩ (mT1 ∪ (mB1 ∪ mR3)) := Std.ExtHashMap.mem_inter_iff.mpr
            ⟨h1, Std.ExtHashMap.mem_union_iff.mpr (Or.inr (Std.ExtHashMap.mem_union_iff.mpr
              (Or.inr hp.2)))⟩
          rw [hd1] at this; simp at this
        · have : p ∈ mT1 ∩ (mB1 ∪ mR3) := Std.ExtHashMap.mem_inter_iff.mpr
            ⟨h2, Std.ExtHashMap.mem_union_iff.mpr (Or.inr hp.2)⟩
          rw [hd2] at this; simp at this
        · have : p ∈ mB1 ∩ mR3 := Std.ExtHashMap.mem_inter_iff.mpr ⟨h3, hp.2⟩
          rw [hd3] at this; simp at this
      have h0 := sep_iff.mpr ⟨mF, mR3, rfl, hdFake, rfl, hmR3⟩; fperm h0
    have hqIn := hFrAll q c hq _ hmFake
    rw [Std.ExtHashMap.mem_union_iff] at hqIn ⊢
    exact hqIn.imp (hmemEq q).mpr id
  have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hmpzLe
  have heR := liveExprIn_mono (lkHeapStrictSub_le hSub) he
  have heNb := liveExprIn_to_natsBound hSub.2.1 he
  have hzipHelp : ∀ {es : List LkExpr} {ps : List (BitVec 64)},
      LkExprListLiveBvr H es ps →
      es.length = ps.length ∧ LkExprListLiveBvr H_real es ps ∧
      (∀ a ∈ es, LkExprNatsBound a) ∧
      (∀ a ∈ es, ∃ p, LiveExprIn H_real p a) := by
    intro es; induction es with
    | nil =>
      intro ps h; cases ps with
      | nil => exact ⟨rfl, trivial, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
      | cons _ _ => exact False.elim h
    | cons x xt ih =>
      intro ps h; cases ps with
      | nil => exact False.elim h
      | cons p pt =>
        dsimp only [LkExprListLiveBvr] at h ⊢
        obtain ⟨hx, htl⟩ := h
        obtain ⟨hl, hr, hnb, hliv⟩ := ih htl
        have hxR := liveExprIn_mono (lkHeapStrictSub_le hSub) hx
        refine ⟨by simp [hl], ⟨hxR, hr⟩, fun a ha => ?_, fun a ha => ?_⟩
        · rcases List.mem_cons.mp ha with rfl | hm
          · exact liveExprIn_to_natsBound hSub.2.1 hx
          · exact hnb a hm
        · rcases List.mem_cons.mp ha with rfl | hm
          · exact ⟨p, hxR⟩
          · exact hliv a hm
  obtain ⟨hzipLen, hzipR, hargNb, hargLive⟩ := hzipHelp hzip
  have hMdBound : lkExprMaxSubMDataDepth eE + lkListMaxMDataDepth argEs ≤ cfg.M := by
    have h1 := kfo_maxSubMData_le_M (fun _ _ h => (hmd _ _ h).1) heR
    have h2 : ∀ es : List LkExpr, (∀ a ∈ es, ∃ p, LiveExprIn H_real p a) →
        lkListMaxMDataDepth es ≤ cfg.M := by
      intro es; induction es with
      | nil => intro _; exact Nat.zero_le _
      | cons x xt ih =>
        intro hall
        have ⟨p, hp⟩ := hall x List.mem_cons_self
        have hx := (hmd _ _ hp).1
        have htl := ih fun a ha => hall a (List.mem_cons_of_mem _ ha)
        simp only [lkListMaxMDataDepth]; exact Nat.max_le.mpr ⟨hx, htl⟩
    have h2e := h2 argEs hargLive; omega
  refine ⟨cfg.M, cfg.M, H_real, R_tot0, ext, eE, argEs, ptrs, Frest, Nat.le_refl _,
    hMdBound, hFrSplit, hSt, heR, hzipR,
    hzipLen.trans hcnt.symm, by omega, hmSplit, fun r H' m' hle hSt' hm' hres => ?_⟩
  have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hnd hLive hB0
    (fun _ h => h) hle.to_on hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H'
      (rcSupp (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r)) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; exact hBbase
    · rw [ite_eq_right hr0]
      have hnb := UnivMpzBoundLePart3b.lkExprNatsBound_instantiatePure_live heNb hargNb (hres hr0)
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
        (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0)
          (hSt'.2.2.1 r _ (hres hr0)).2 hnb)
  have hEqR : (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r) =
      fun q => R_loc q + rcFull cfg.R_env (if r = 0#64 then R else rcAdd1 R r) q := by
    by_cases hr0 : r = 0#64
    · simp only [hr0, ↓reduceIte, R_tot0]
    · simp only [hr0, ↓reduceIte]; exact khd_rcAdd1_eq R_loc cfg.R_env R r
  let H'_sub := lkHeapReachPart H'
    (rcSupp (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r))
  have hSub' := lkHeapReachPart_strictSub hB'
  have hst' : MsStep cfg.R_env R H H'_sub :=
    kfc_strictSub_msStep hSub hle.to_on
      (fun q hq => by dsimp only [rcSupp, R_tot0] at hq ⊢; omega)
      (fun q hq => by
        by_cases hr0 : r = 0#64
        · simp only [hr0, ↓reduceIte, rcSupp, R_tot0]; dsimp only [rcSupp] at hq; omega
        · simp only [hr0, ↓reduceIte, rcSupp, rcAdd1, R_tot0]; dsimp only [rcSupp] at hq
          split <;> omega)
  have hmBack : (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty ext ⋆
      (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m' := by
    obtain ⟨mT, mRest, hu1, hd1', hmT, hmRest⟩ := sep_iff.mp (by
      dsimp only [Frest] at hm'; fperm hm' :
      ((array64 data ptrs ⋆ (Eq mTail ⋆ Eq mB0)) ⋆
       (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty ext ⋆
        (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt))) m')
    obtain ⟨mA1, mTB, hu2, hd2', hmA1, hmTB⟩ := sep_iff.mp hmT
    obtain ⟨mT1, mB1, hu3, hd3', hmT1, hmB1⟩ := sep_iff.mp hmTB
    have hT1 : mT1 = mTail := hmT1.symm; subst hT1
    have hB1 : mB1 = mB0 := hmB1.symm; subst hB1
    have hEqA : mA1 = mArr := kfo_array64_det hmA1 hmArr
    subst hEqA
    have hEqF : mT = mF := by
      have h1 : mV ∪ mB1 = mF := huF
      have h2 : mA1 ∪ mT1 = mV := huV
      have h3 : mA1 ∪ mTB = mT := hu2
      have h4 : mT1 ∪ mB1 = mTB := hu3
      rw [← h1, ← h2, ← h3, ← h4]
      apply Std.ExtHashMap.ext_getElem?; intro p
      simp only [Std.ExtHashMap.getElem?_union]
      cases mA1[p]? <;> cases mT1[p]? <;> cases mB1[p]? <;> rfl
    subst hEqF
    have h0 := sep_iff.mpr ⟨mT, mRest, hu1, hd1', rfl, hmRest⟩; fperm h0
  exact hQ r H'_sub m' (msStep_mask hst')
    (akf_repack_sameCs_direct extMono hC (by
        rw [bufF, ite_eq_right hd0]; exact sep_iff.mpr
          ⟨mV, mB0, huF, hdF,
            by unfold u64VecMem; exact sep_iff.mpr ⟨mArr, mTail, huV, hdV, hmArr, hmTail⟩, hmB0⟩)
      hAF hFr hmExt hmEnv hRaw hdisjRE hdisjRC hdisjEC hdisjBA hnd hLive hcsWf hfl herr0
      hlen hch hlp hng hngIdx hle.to_on (hEqR ▸ hSt') (hEqR ▸ hSub') hmBack)
    fun hr0 => liveExprIn_of_strictSub hSub'
      (TwoZoneReach.root (by
        rw [ite_eq_right hr0]; dsimp only [rcSupp, rcAdd1]; rw [ite_eq_left rfl]; omega)) (hres hr0)

/-- General `lk_expr_instantiate_lparams` on `AkfTcInv` for arbitrary `(psL, vsL)` (covering both
`[]` and `["u"] ↦ [1]` for `Eq.{1}` / `Eq.refl.{1}`)! -/
theorem akf_instLParams_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ1b : CodeSpecEnv} {kB : Nat} {progNat fuelNat workCap : Nat}
    {bud env oc lkenv cfg rawBase extInv H R A F d kf e eE ps psL vs vsL m} {Q : Post [i64]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R A F d kf m)
    (he : LiveExprIn H e eE) (hps : LiveLpsIn H ps psL) (hvs : LiveLevelsIn H vs vsL)
    (hvDb : ∀ v ∈ vsL, v.DepthBounded)
    (hQ : ∀ r H' m', MsStep cfg.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H' (if r = 0#64 then R
        else rcAdd1 R r)
        A F d kf m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧ v2ExprInstRel psL vsL eE rE) → Q (r, ()) m') :
    semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) kB
      "lk_expr_instantiate_lparams" [i64, i64, i64, i64, i64] [i64]
      (cfg.rt, cfg.pool, e, ps, vs, ()) m Q (fun _ _ _ _ => False) := by
  have hExtMem : ("lk_expr_instantiate_lparams", [i64, i64, i64, i64, i64], [i64]) ∈
      lkSfTcEngineSccMod.externs.map Extern.sig := List.mem_of_elem_eq_true (by t_kernel_rfl)
  have hNotScc : "lk_expr_instantiate_lparams" ∉ lkSfTcEngineSccMod.fns.map Fn.name := by
    have hchk : (lkSfTcEngineSccMod.fns.map Fn.name).elem "lk_expr_instantiate_lparams" = false :=
      by t_kernel_rfl
    intro hm0; rw [List.elem_eq_true_of_mem hm0] at hchk; cases hchk
  have hHas : (semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) kB).Has
      "lk_expr_instantiate_lparams" lkExprInstantiateLParamsPinLeSpec :=
    api.has_ext hExtMem hNotScc fun xs m0 Q0 X0 hs =>
      kfo_sfCanonΓL1_le_Γ1b ro Ψ1b _ _ _ xs m0 Q0 X0
        (v2Tc4_sfCanonΓL1_has_expr_inst_lparams_pin ro xs m0 Q0 X0 hs)
  refine hHas _ _ _ _ ?_
  refine akf_algLe_add1 hm (fun hle h => extMono hle h) (fun h => extFramed h)
    fun H_real ext R_loc F_rest hSub hFr hSt hmTZ hRep => ?_
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
  have heR := liveExprIn_mono (lkHeapStrictSub_le hSub) he
  have hpsR := liveLpsIn_mono (lkHeapStrictSub_le hSub) hps
  have hvsR := liveLevelsIn_mono (lkHeapStrictSub_le hSub) hvs
  have heNb := liveExprIn_to_natsBound hSub.2.1 he
  have hpsNb : ∀ n ∈ psL, LkNameNatsBound n := kfo_liveLpsIn_to_natsBound hSub.2.1 hps
  have hvsNb : ∀ v ∈ vsL, LkLevelNatsBound v := liveLevelsIn_to_natsBound hSub.2.1 hvs
  refine ⟨cfg.M, H_real, R_tot0, ext, F_rest, eE, psL, vsL, hFr, hSt, heR, hpsR, hvsR, hvDb,
    heNb, hpsNb, hvsNb, hmTZ, fun r H' m' hpin hSt' hm' hr => ?_⟩
  have hle : LkHeapLeOn (HeapReach H_real (rcSupp R_tot0)) H_real H' := hpin.1.to_on
  have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hSt.2.2.2.2.2.2.2 hB0
    (fun _ h => h) hle hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H'
      (rcSupp (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r)) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; exact hBbase
    · rw [ite_eq_right hr0]
      obtain ⟨rE, hrE, hrel⟩ := hr hr0
      have hrNb := v2ExprInstRel_natsBound hvsNb heNb hrel
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
        (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 hrE
          (hSt'.2.2.1 r _ hrE).2 hrNb)
  obtain ⟨H'_sub, hst, hSub', hm'⟩ := hRep r H' m' hle hSt' hB' hm'
  refine hQ r H'_sub m' hst hm' fun hr0 => ?_
  obtain ⟨rE, hrE, hrel⟩ := hr hr0
  exact ⟨rE, liveExprIn_of_strictSub hSub'
    (TwoZoneReach.root (by rw [ite_eq_right hr0]; unfold rcSupp rcAdd1; simp)) hrE, hrel⟩

theorem akf_u64VecAlloc_ok {progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv Ψ H R A F d
    k n m} {Q : Post [i64]}
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R A F d k m) (_hn0
      : n ≠ 0#64)
    (hQ : ∀ raw m',
      ((raw = 0#64 ∧ AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R A F d
        k m') ∨
       (∃ capB ptrs, raw ≠ 0#64 ∧ ptrs.length = n.toNat ∧ n.toNat ≤ 0x01000000 ∧
         BufTok A raw capB ptrs ∧
         AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R
           (bufA A raw capB) (bufF raw capB ptrs F) d k m')) → Q (raw, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_u64_vec_alloc" [i64, i64, i64] [i64]
      (cfg.rt, 0#64, n, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecAlloc
  dsimp only [lkTcU64VecAllocSpec, TypeChecker.EngineWpState.lkCps]
  by_cases hovf : (0x01000000#64 : BitVec 64).ult n = true
  · rw [ite_eq_left hovf]; exact hQ 0#64 m (Or.inl ⟨rfl, hm⟩)
  · rw [ite_eq_right hovf, ite_eq_left rfl]
    have hnLe : n.toNat ≤ 0x01000000 := by
      have h := mt BitVec.ult_iff_toNat_lt.mpr hovf
      change ¬ ((0x01000000#64 : BitVec 64).toNat < n.toNat) at h
      have hM : (0x01000000#64 : BitVec 64).toNat = 0x01000000 := by decide
      omega
    have hshl : (n <<< (3 : Nat)).toNat = 8 * n.toNat := by
      rw [BitVec.toNat_shiftLeft]; have h8 : 2 ^ 3 = 8 := rfl
      rw [Nat.shiftLeft_eq, h8, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
    rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
      nodes, hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
      hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
      hch, hlp, hng, hngIdx, hmem⟩
    let A_b := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
    refine lkTwoZoneExt_malloc_buf hmem fun p m' hres => ?_
    rcases hres with ⟨rfl, hm'⟩ | ⟨capB, hp0, _, hszLe, _, h16, _, hfitC, hExtNone, _, hm'⟩
    · exact hQ 0#64 m' (Or.inl ⟨rfl, ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx,
        ngIdx, pfxNm, nodes, hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC,
        hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1,
        hd2, hd3, hlen, hch, hlp, hng, hngIdx, hm'⟩⟩)
    · have hBNone : A_b p = none := (kfc_allocMapUnion_none_iff.mp hExtNone).1
      have hANone : A p = none := (kfc_allocMapUnion_none_iff.mp hExtNone).2
      have hDisj' : ∀ q, A_b q = none ∨ (A.insert p capB) q = none := fun q => by
        by_cases hqp : q = p
        · subst hqp; exact Or.inl hBNone
        · rw [AllocMap.insert_ne _ hqp]; exact hdisjBA q
      have hUnionEq : allocMapUnion A_b (A.insert p capB) =
          (allocMapUnion A_b A).insert p capB := by
        funext q; unfold allocMapUnion; by_cases hqp : q = p
        · subst hqp; rw [hBNone, AllocMap.insert_self, AllocMap.insert_self]
        · rw [AllocMap.insert_ne _ hqp, AllocMap.insert_ne _ hqp]
      have h8nLe : 8 * n.toNat ≤ capB := by rw [← hshl]; exact hszLe
      obtain ⟨m1, m2, hu1, hd1', hmReg, hm2⟩ := sep_iff.mp (by fperm hm' :
        ((region p capB ⋆ Eq mF) ⋆ _) m')
      obtain ⟨mB, mF0, hu2, hd2', hregB, hmF0⟩ := sep_iff.mp hmReg
      have hmF0Eq : mF0 = mF := hmF0.symm; subst hmF0Eq
      obtain ⟨ptrs, hptrsLen, hvecB⟩ := kfo_region_to_u64Vec h8nLe (by omega) hregB
      have hAF' : AllocFramedIn (bufA A p capB) (mB.union mF0) := by
        rw [bufA, ite_eq_right hp0]
        exact UnivTcTotalTermEnv.allocFramedIn_insert (by omega) (by omega) hregB
          (by simpa only [Std.ExtHashMap.eq_empty_iff_forall_not_mem, Std.ExtHashMap.inter_eq,
                Std.ExtHashMap.mem_inter_iff] using hd2') hAF
      have hTok : BufTok A p capB ptrs := fun _ => ⟨hANone, by omega, by omega, by omega⟩
      have hbufF : bufF p capB ptrs F (mB.union mF0) := by
        rw [bufF, ite_eq_right hp0]; exact sep_iff.mpr ⟨mB, mF0, rfl, hd2', hvecB, hmF⟩
      have hDisjBuf : ∀ q, A_b q = none ∨ (bufA A p capB) q = none := by
        rw [bufA, ite_eq_right hp0]; exact hDisj'
      have hmFin : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
          (allocMapUnion A_b (bufA A p capB)) ⋆
          (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆
           Eq (mB.union mF0))) m' := by
        rw [bufA, ite_eq_right hp0, hUnionEq]
        have h0 : (Eq (mB.union mF0) ⋆ _) m' :=
          sep_iff.mpr ⟨mB.union mF0, m2, by rw [hu2]; exact hu1, by rw [hu2]; exact hd1', rfl, hm2⟩
        fperm h0
      exact hQ p m' (Or.inr ⟨capB, ptrs, hp0, hptrsLen, hnLe, hTok,
        ⟨mB.union mF0, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
         hC, hbufF, hAF', UnivTcTotalTermEnv.allocFramedIn_to_extFramed hAF', hmExt, hmEnv,
         hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hDisjBuf, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz,
         hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx, hmFin⟩⟩)

end

private theorem kfo_appSpine_exact {rt : BitVec 64} {H : LkHeapMap} {R_env R_src : BitVec 64 → Nat}
    {mSp : Mem 64} (hinv : LkLiveHeapInv rt H mSp) :
    ∀ {e : BitVec 64} {eE : LkExpr}, LiveExprIn H e eE → RcReachMs R_env R_src H e →
      ∃ (hd : BitVec 64) (revArgs : List (BitVec 64)),
        revArgs.length = lkExprAppNumArgs eE ∧
        TypeChecker.EngineWpState.lkAppRevArgsMem mSp e hd revArgs ∧
        LiveExprIn H hd (lkExprGetAppFn eE) ∧ RcReachMs R_env R_src H hd ∧
        (∀ p ∈ revArgs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs R_env R_src H p)
  | e, .app fE aE, he, hRe => by
    obtain ⟨fp, ap, hc, hf, ha⟩ := he
    have hRf : RcReachMs R_env R_src H fp :=
      UnivTcTotalTermBase.rcReachMs_child_ctor hRe hc (by simp)
    have hRa : RcReachMs R_env R_src H ap :=
      UnivTcTotalTermBase.rcReachMs_child_ctor hRe hc (by simp)
    obtain ⟨hd, rest, hlen, hsp, hhd, hRhd, hall⟩ := kfo_appSpine_exact hinv hf hRf
    obtain ⟨_, _, _, _, _, hmC⟩ := liveCtor_sep hinv hc
    rw [array64_cons, array64_cons, array64_nil,
      show e + 8#64 + 8 = e + 16#64 by rw [BitVec.add_assoc]; rfl] at hmC
    refine ⟨hd, ap :: rest, by simp [lkExprAppNumArgs, hlen],
      ⟨fp, _, _, by fperm hmC, by fperm hmC, hsp⟩, hhd, hRhd, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | htl
    · exact ⟨aE, ha, hRa⟩
    · exact hall p htl
  | e, .bvar _, he, hRe => ⟨e, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .fvar _, he, hRe => ⟨e, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .mvar _, he, hRe => ⟨e, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .sort _, he, hRe => ⟨e, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .const _ _, he, hRe => ⟨e, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .lam _ _ _ _, he, hRe => ⟨e, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .forallE _ _ _ _, he, hRe => ⟨e, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .letE _ _ _ _ _, he, hRe => ⟨e, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .lit _, he, hRe => ⟨e, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .mdata _ _, he, hRe => ⟨e, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩
  | e, .proj _ _ _, he, hRe => ⟨e, [], rfl, rfl, he, hRe, fun _ h => nomatch h⟩

public section

theorem akf_u64VecFill_exact_ok (isRev : Bool) {progNat fuelNat workCap bud env oc lkenv cfg rawBase
    extInv Ψ H R R_src
    A F d k e eE data capB old n m} {Q : Post [i64]}
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R
      (bufA A data capB) (bufF data capB old F) d k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R_src H e)
    (hd0 : data ≠ 0#64) (hold : old.length = n.toNat)
    (hnApp : n.toNat = lkExprAppNumArgs eE) (hnLe : n.toNat ≤ 0x01000000)
    (hQ : ∀ hd ptrs m', ptrs.length = n.toNat →
      LiveExprIn H hd (lkExprGetAppFn eE) → RcReachMs cfg.R_env R_src H hd →
      (∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs cfg.R_env R_src H p) →
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R
        (bufA A data capB) (bufF data capB ptrs F) d k m' → Q (hd, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ
      (if isRev then "lk_tc_u64_vec_fill_rev" else "lk_tc_u64_vec_fill_fwd")
      [i64, i64, i64] [i64] (e, data, n, ()) m Q (fun _ _ _ _ => False) := by
  have hLift : (if isRev then lkTcU64VecFillRevSpec else lkTcU64VecFillFwdSpec) (e, data, n, ()) m
      Q (fun _ _ _ _ => False) →
      sfMpzBoundLeCompiledEnv Ψ
        (if isRev then "lk_tc_u64_vec_fill_rev" else "lk_tc_u64_vec_fill_fwd")
        [i64, i64, i64] [i64] (e, data, n, ()) m Q (fun _ _ _ _ => False) := by
    cases isRev
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact sfMpzBoundLe_lift_asm (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFillFwd _ _ _ _
    · simp only [↓reduceIte]
      exact sfMpzBoundLe_lift_asm (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFillRev _ _ _ _
  apply hLift
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
    hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let A_b := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  rw [bufF, ite_eq_right hd0] at hmF
  obtain ⟨mV, mB0, huF, hdF, hmV, hmB0⟩ := sep_iff.mp hmF
  unfold u64VecMem at hmV
  obtain ⟨mArr, mTail, huV, hdV, hmArr, hmTail⟩ := sep_iff.mp hmV
  let Core : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_b (bufA A data capB)) ⋆
    msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt
  have hmCoreF : (Eq mF ⋆ Core) m := by dsimp only [Core, A_b]; fperm hmem
  have hmF3 : ((Eq mArr ⋆ Eq mTail) ⋆ Eq mB0) mF :=
    sep_iff.mpr ⟨mV, mB0, huF, hdF, sep_iff.mpr ⟨mArr, mTail, huV, hdV, rfl, rfl⟩, rfl⟩
  have hmAll3 : (Eq mArr ⋆ (Eq mTail ⋆ Eq mB0 ⋆ Core)) m := by
    have h0 := sep_mono (P := Eq mF) (fun _ h => h ▸ hmF3) hmCoreF; fperm h0
  obtain ⟨mArr0, mSp, huSp, hdSp, hmArr0, hmSp⟩ := sep_iff.mp hmAll3
  have hmArr0Eq : mArr0 = mArr := hmArr0.symm; subst hmArr0Eq
  have hinvSp : LkLiveHeapInv cfg.rt H mSp :=
    lkLiveHeapInv_of_sub (lkTwoZoneExt_to_liveHeapInv (by dsimp only [Core] at hmSp; fperm hmSp)
      hcsSz) hSub.1
  obtain ⟨hd, revArgs, hrevLen, hsp, hhd, hRhd, hall⟩ := kfo_appSpine_exact hinvSp he hRe
  have hmSplit : (array64 data old ⋆ Eq mSp) m := sep_iff.mpr ⟨mArr0, mSp, huSp, hdSp, hmArr, rfl⟩
  have hFinish : ∀ (ptrs : List (BitVec 64)) (m' : Mem 64), ptrs.length = n.toNat →
      (∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs cfg.R_env R_src H p) →
      (array64 data ptrs ⋆ Eq mSp) m' → Q (hd, ()) m' := by
    intro ptrs m' hptrsLen hallP hm'
    obtain ⟨mArr', mSp', hu', hd', hmArr', hmSp'⟩ := sep_iff.mp hm'
    have hmSpEq : mSp' = mSp := hmSp'.symm; subst hmSpEq
    have hdomArr := kfo_array64_dom_eq (hold.trans hptrsLen.symm) hmArr hmArr'
    have hm'3 : (((Eq mArr' ⋆ Eq mTail) ⋆ Eq mB0) ⋆ Core) m' := by
      have h0 : (Eq mArr' ⋆ (Eq mTail ⋆ Eq mB0 ⋆ Core)) m' :=
        sep_iff.mpr ⟨mArr', mSp', hu', hd', rfl, hmSp⟩
      fperm h0
    obtain ⟨mFNew, mCore', huNew, hdNew, hmFNew, hmCore'⟩ := sep_iff.mp hm'3
    obtain ⟨mVNew, mB0', huF', hdF', hmVNew, hmB0'⟩ := sep_iff.mp hmFNew
    have hmB0Eq : mB0' = mB0 := hmB0'.symm; subst hmB0Eq
    obtain ⟨mArr'', mTail', huV', hdV', hmArr'', hmTail'⟩ := sep_iff.mp hmVNew
    have hmArr''Eq : mArr'' = mArr' := hmArr''.symm; subst hmArr''Eq
    have hmTail'Eq : mTail' = mTail := hmTail'.symm; subst hmTail'Eq
    have hdomF : ∀ q, q ∈ mF ↔ q ∈ mFNew := fun q => by
      have h1 : mV ∪ mB0' = mF := huF; have h2 : mArr0 ∪ mTail' = mV := huV
      have h3 : mVNew ∪ mB0' = mFNew := huF'; have h4 : mArr'' ∪ mTail' = mVNew := huV'
      rw [← h1, ← h2, ← h3, ← h4]
      simp only [Std.ExtHashMap.mem_union_iff, hdomArr q]
    have hAF' : AllocFramedIn (bufA A data capB) mFNew :=
      UnivTcTotalTermEnv.allocFramedIn_dom_eq hdomF hAF
    have hmVNew' : u64VecMem data capB ptrs mVNew := by
      unfold u64VecMem; rw [hptrsLen, ← hold]
      exact sep_iff.mpr ⟨mArr'', mTail', huV', hdV', hmArr', hmTail⟩
    have hmFNew' : bufF data capB ptrs F mFNew := by
      rw [bufF, ite_eq_right hd0]; exact sep_iff.mpr ⟨mVNew, mB0', huF', hdF', hmVNew', hmB0⟩
    have hmFin : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
        (allocMapUnion A_b (bufA A data capB)) ⋆
        (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mFNew)) m' := by
      have h0 : (Eq mFNew ⋆ Core) m' := sep_iff.mpr ⟨mFNew, mCore', huNew, hdNew, rfl, hmCore'⟩
      dsimp only [Core] at h0; fperm h0
    exact hQ hd ptrs m' hptrsLen hhd hRhd hallP
      ⟨mFNew, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
       hC, hmFNew', hAF', UnivTcTotalTermEnv.allocFramedIn_to_extFramed hAF', hmExt, hmEnv,
       hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc,
       hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx, hmFin⟩
  cases isRev
  · simp only [Bool.false_eq_true, ↓reduceIte]; unfold lkTcU64VecFillFwdSpec
    exact ⟨hd, revArgs, old, mSp, Eq mSp, hrevLen.trans hnApp.symm, hold, by omega, hsp,
      rfl, hmSplit, fun m' hm' => hFinish revArgs.reverse m'
        (by rw [List.length_reverse, hrevLen, hnApp])
        (fun p hp => hall p (List.mem_reverse.mp hp)) hm'⟩
  · simp only [↓reduceIte]; unfold lkTcU64VecFillRevSpec
    exact ⟨hd, revArgs, old, mSp, Eq mSp, hrevLen.trans hnApp.symm, hold, by omega, hsp,
      rfl, hmSplit, fun m' hm' => hFinish revArgs m' (hrevLen.trans hnApp.symm) hall hm'⟩

theorem akf_u64VecFree_ok {progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv Ψ H R A F d k
    data capB ptrs m}
    {Q : Post []}
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (htok : BufTok A data capB ptrs)
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R
      (bufA A data capB) (bufF data capB ptrs F) d k m)
    (hQ : ∀ m', AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R A F d k m'
      → Q () m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_u64_vec_free" [i64, i64] [] (cfg.rt, data, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFree
  dsimp only [lkTcU64VecFreeSpec]
  by_cases hd0 : data = 0#64
  · rw [ite_eq_left hd0]; subst hd0
    rw [bufA, ite_eq_left rfl, bufF, ite_eq_left rfl] at hm; exact hQ m hm
  · rw [ite_eq_right hd0]
    obtain ⟨hANone, hcap16, h8len, hcapLt⟩ := htok hd0
    rw [bufA, ite_eq_right hd0, bufF, ite_eq_right hd0] at hm
    rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
      nodes, hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
      hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
      hch, hlp, hng, hngIdx, hmem⟩
    let A_b := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
    have hBNone : A_b data = none := by
      rcases hdisjBA data with h1 | h2
      · exact h1
      · rw [AllocMap.insert_self] at h2; cases h2
    have hDisjBase : ∀ q, A_b q = none ∨ A q = none := fun q => by
      by_cases hqd : q = data
      · subst hqd; exact Or.inl hBNone
      · rcases hdisjBA q with h1 | h2
        · exact Or.inl h1
        · rw [AllocMap.insert_ne _ hqd] at h2; exact Or.inr h2
    have hUnionEq : allocMapUnion A_b (A.insert data capB) =
        (allocMapUnion A_b A).insert data capB := by
      funext q; unfold allocMapUnion; by_cases hqd : q = data
      · subst hqd; rw [hBNone, AllocMap.insert_self, AllocMap.insert_self]
      · rw [AllocMap.insert_ne _ hqd, AllocMap.insert_ne _ hqd]
    have hExtNone : allocMapUnion A_b A data = none := by unfold allocMapUnion; rw [hBNone, hANone]
    have hEraseEq : ((allocMapUnion A_b A).insert data capB).erase data = allocMapUnion A_b A := by
      funext q; by_cases hqd : q = data
      · subst hqd; simp [AllocMap.erase, hExtNone]
      · simp [AllocMap.erase, AllocMap.insert, hqd]
    obtain ⟨mV, mB0, huF, hdF, hmV, hmB0⟩ := sep_iff.mp hmF
    have hregV : region data capB mV := kfo_u64Vec_to_region h8len hcapLt hmV
    have hAFbase : AllocFramedIn A mB0 :=
      UnivTcTotalTermEnv.allocFramedIn_erase hANone hregV (by
        have heq : mV ∪ mB0 = mF := huF; rw [heq]; exact hAF)
    have hFrBase : LkExtFramed A (Eq mB0) := UnivTcTotalTermEnv.allocFramedIn_to_extFramed hAFbase
    have hExtFrBase := msReachEx_extFramed (dyn := dyn) (ngPfx := ngPfx) (ngIdx := ngIdx)
      hRaw (extFramed hmExt) hcsWf hFrBase
    have hmFree : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
        ((allocMapUnion A_b A).insert data capB) ⋆ region data capB ⋆
        (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mB0)) m := by
      rw [← hUnionEq]
      obtain ⟨m1, m2, hu1, hd1', hm1, hm2⟩ := sep_iff.mp (by fperm hmem : (Eq mF ⋆ _) m)
      have hm1Eq : m1 = mF := hm1.symm; subst hm1Eq
      have h0 : ((region data capB ⋆ Eq mB0) ⋆ _) m :=
        sep_iff.mpr ⟨m1, m2, hu1, hd1', sep_iff.mpr ⟨mV, mB0, huF, hdF, hregV, rfl⟩, hm2⟩
      fperm h0
    refine lkTwoZoneExt_free_buf hd0 (by omega) (AllocMap.insert_self _ data capB)
      (hEraseEq.symm ▸ hExtFrBase) hmFree fun m' hm' => ?_
    rw [hEraseEq] at hm'
    exact hQ m' ⟨mB0, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
      hC, hmB0, hAFbase, hFrBase, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC,
      hDisjBase, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2,
      hd3, hlen, hch, hlp, hng, hngIdx, hm'⟩

theorem akf_exprEqv_ok {progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv Ψ H R A F d k a
    aE b bE m}
    {Q : Post [i32]}
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R A F d k m)
    (ha : LiveExprIn H a aE) (hb : LiveExprIn H b bE)
    (hQ : ∀ r m', (r = 0#32 ∨ r = 1#32 ∨ r = 2#32) → (r = 1#32 → aE.eqv bE = true) →
      (r = 0#32 → aE.eqv bE = false) →
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R A F d k m' → Q (r,
        ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_eqv" [i64, i64, i64, i64] [i32]
      (cfg.rt, cfg.pool, a, b, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hExprEqvHeap
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let H_e := lkExprSubHeap H
  have hSubER : ∀ p o, H_e p = some o → H_real p = some o := fun p o hp =>
    hSub.1 p o (lkExprSubHeap_sub p o hp)
  have hmpzE : UnivTcWhnfDeepWpInstBase.LkHeapMpzBoundWf H_e := fun p o a0 s d ls c hp hpay =>
    hSub.2.1 p o a0 s d ls c (lkExprSubHeap_sub p o hp) hpay
  obtain ⟨regs, live, addrsH, mR, Fsub, hndH, hdomH, hwfH, hwfOH, hmMH, hmSub, _, hRep⟩ :=
    lkAlgLe_split_multiHeap_sub hwf hSubER hmpzE hmem
  have hPayR := khd_twoZoneExt_payWf hmem
  have htcSub : UnivTcCicRuntimeWpCore.LkHeapTcWf cfg.M H_e :=
    lkExprSubHeap_tcWf hSub hwf hnd hPayR hmd
  refine ⟨cfg.M, H_e, addrsH, Fsub, aE, bE, regs, live, mR, hndH, hdomH, hwfH, hwfOH, htcSub,
    hmMH, hmSub, lkExprSubHeap_liveExpr ha, lkExprSubHeap_liveExpr hb,
    fun res regs' m' _ hm' hres => ?_⟩
  refine hQ res m' ?_ ?_ ?_
    ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
     hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
     hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
     hch, hlp, hng, hngIdx, hRep regs' m' hm'⟩
  · rcases hres with rfl | rfl
    · cases aE.eqv bE <;> simp
    · exact Or.inr (Or.inr rfl)
  · intro hr1; rcases hres with hEq | rfl
    · rw [hr1] at hEq; cases h : aE.eqv bE <;> simp [h] at hEq; rfl
    · cases hr1
  · intro hr0; rcases hres with hEq | rfl
    · rw [hr0] at hEq; cases h : aE.eqv bE <;> simp [h] at hEq; rfl
    · cases hr0

theorem akf_normZero_ok {progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv Ψ H R A F d k u
    uE m} {Q : Post [i32]}
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R A F d k m) (hu :
      LiveLevelIn H u uE)
    (hQ : ∀ r m', (r = 1#32 → uE.isAlwaysZero = true) →
      (r = 0#32 → uE.isAlwaysZero = false) →
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R A F d k m' → Q (r,
        ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_level_normalizes_to_zero" [i64, i64] [i32]
      (cfg.rt, u, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.normZero_has
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  obtain ⟨regs, live, addrsH, mR, Fsub, _, hdomH, _, hwfOH, hmMH, hmSub, _, hRep⟩ :=
    lkAlgLe_split_multiHeap_sub hwf hSub.1 hSub.2.1 hmem
  exact ⟨LiveNatIn H, uE, regs, live, mR, hmMH,
    lkHeapObjsMem_to_levelMemAt hdomH hwfOH hmSub hu,
    fun res regs' m' _ hm' hres => hQ res m'
      (fun h1 => by rw [h1] at hres; cases h : uE.isAlwaysZero <;> simp [h] at hres; rfl)
      (fun h0 => by rw [h0] at hres; cases h : uE.isAlwaysZero <;> simp [h] at hres; rfl)
      ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
       hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
       hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
       hch, hlp, hng, hngIdx, hRep regs' m' hm'⟩⟩

end

#assert_std3 akf_psetInsert_defEq_ok
#assert_std3 akf_setErr_ok
#assert_std3 akf_scopedEnter_ok
#assert_std3 akf_recExit_ok
#assert_std3 akf_tcErrCode_ok
#assert_std3 akf_ensureErr_ok
#assert_std3 akf_failOom_ok
#assert_std3 akf_fail_ok
#assert_std3 akf_inc_ok
#assert_std3 akf_dec_ok
#assert_std3 akf_decObj_ok
#assert_std3 akf_clean_ok
#assert_std3 akf_adoptErrNe0_zero
#assert_std3 akf_adoptErrNe0_nz
#assert_std3 akf_litType_ok
#assert_std3 akf_inst1_ok
#assert_std3 akf_instRev_ok
#assert_std3 akf_instLParams_ok
#assert_std3 akf_u64VecAlloc_ok
#assert_std3 akf_u64VecFill_exact_ok
#assert_std3 akf_u64VecFree_ok
#assert_std3 akf_exprEqv_ok
#assert_std3 akf_normZero_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksOps
