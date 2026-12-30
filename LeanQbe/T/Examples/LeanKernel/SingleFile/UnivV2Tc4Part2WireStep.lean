/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2WireInv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2TcTriadCloseStep
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpCleanCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneOps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepGates
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeStore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeHelpers
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseAddDeclBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundPlainAddDecl
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverRoDisj
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionAlignBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndCloseStep
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatMvNonIndQuotInitCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Wiring Shard 2b: Non-Inductive `addDecl` over
`v2Tc4CastBEntrySoundLe`
(`SingleFile/UnivV2Tc4Part2WireStep`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Proves **`v2Part2_addDecl_bound8_fullCic_sound`**: discharges
`foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"` across all non-inductive
declaration kinds (`.axDecl`, `.defnDecl`, `.thmDecl`, plus safe rejection of `.quotDecl` when
`Eq` is absent & `quotInit = false`, `.opaqueDecl`, and `.mutualDefnDecl`) directly on LIVE Mode-V
`v2AdAlignRunMem` (`hooks = blk + 400#64 ≠ 0#64`), preserving **`v2Part2EnvInv`**,
`SfBudAll3ArityOk`, `SfBudAll3DefEqOk`, `SfQuotUvarsOk`, `v2TcEnvNoKernelHookShadow`,
`v2TcLkEnvNonIndBound8`, and `v2TcTriadDeclCacheHandoff` using ONLY `v2Tc4CastBEntrySoundLe ro Γ2`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2WireStep

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.ProofsEnvMut Env.AddDecl Env.AddDeclProofs
  Env.InductiveCicBridge Env.DeclCicBridge
open Env.QuotProofs (SpecMono lkCps lkCps_mono lkQuotCheckEqTypePure lkEnvAddQuotPure)
open TypeChecker.Spec
open TypeChecker.EngineWpState (lkTcEnvVerTag)
open UnivDeclStepTotalSafeBase (sfSafeTcInv)
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open Kernel KernelV2 SimpleInductV2 Wp Wp2 KissatWitness FullWpCanon FullWpL1Env FullWpL1Check
  FullWpL2Api
open NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp
open UnivArenaDriverWpBase (sfScratchOwn)
open UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeDec (heapReach_mono_roots)
open UnivAddDeclOwned UnivAddDeclCoreWpBase UnivAddDeclCoreWp UnivAddDeclCoreWpEnv
open UnivAddDeclIndWp (SfSupportedDecl)
open UnivAddDeclIndWpBase (SfScratchOwned)
open UnivArenaSnapWpZoneOps (sfLeanAddAxiomGenRealSpec sfLeanAddDefnGenRealSpec
  sfLeanAddThmGenRealSpec sfEnvAddConst0Spec sfEnvStoreConst0Spec)
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcFullCicBase UnivTcFullCicCastEnv
open UnivSingleFileDeclLoop (SfDeclLoopInvCastB)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken)
open UnivV2LoopInvAlignState (v2AlignEnvInv)
open UnivV2LoopAlignDriverLoopStepBase (v2MvBlkMem)
open UnivV2LoopAlignDriverRoDisj (v2Drv_foldFnEnv_roDisj_lift v2Drv_foldFnEnv_post_mono)
open UnivV2LoopAlignPostLeavesNonInd (v2AdAlignRunMem)
open UnivV2DriverWpDeclStep (lkSfV2AdOpsRoMatch)
open UnivV2IndObsBase (v2ObsEnvPostMono v2ObsCodeSpecAll)
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv LkDeclStd3GateOk)
open UnivV2CapstoneSoundStepBase (lkSfV2AdPostPreDeclHooks)
open UnivV2CapstoneSoundStepCore (sfV2Capstone_ax_policy_of_gate_and_type)
open UnivV2SoundStepLeafCloseAddDeclBase (v2PreDeclHooks_has_addDecl_real)
open UnivV2QuotAndNonIndSoundDeclContains (LkEnvContainsDecl VEnvContainsDecl)
open UnivV2NonIndTcBridgeStore (v2NonInd_storeConst0_walk_wf)
open UnivV2NonIndTcBridgeHelpers (v2NonInd_liveCtor_objTag v2NonInd_liveCtor_fieldGet
  v2NonInd_liveCtor_ctorGet0 v2NonInd_liveCtor_scalarU8)
open UnivV2GfNonIndCloseWalk
open UnivV2GfNonIndCloseStep (gfNi_twoZone_to_sfEnvLiveCore)
open UnivV2GrandFusionAlignBase (gfa_sfEnvLiveCore_to_loopInv)
open UnivV2KissatMvNonIndQuotInitCore (sfV2Align_envAddQuot_sound_uncond)
open UnivV2TcTriadCloseInv
open UnivV2TcTriadCloseWalk
open UnivV2TcTriadCloseStep (v2TcTriadDeclCacheHandoff)
open UnivV2Tc4DischargeMeta
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2BridgeB
open UnivV2Tc4Part2WireAdapters
open UnivV2Tc4Part2WireInv
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfV2AdTcEnv UnivArenaSnapWpBase.sfL1WpEnv
  v2Tc4CastBEntrySoundLe

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2WireStep leaked arch imports: {arch.toList}"

/-! ## 1. Private Helpers for `lk_env_add_decl` Step -/

private abbrev wsL2Ok (semL2 : Env → Env) (ro : RoState) (Ψ1b : CodeSpecEnv) : Prop :=
  (∀ g a b xs m P E, m.inter ro.mem = ∅ →
    extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
      (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
    extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
      (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m
      (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E) ∧
  (∀ g a b xs m P Q E,
    extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
      (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
    (∀ r m', P r m' → Q r m') →
    extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
      (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m Q E)

private abbrev wsHkMvOk (ro : RoState) (rt blk : BitVec 64)
    (HookInv : DecodeSt → Bag → Mem 64 → Prop) : Prop :=
  ∀ st hB mH, HookInv st hB mH →
    ∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
      univDecodeModeVBlobPure mv_kissat = some mvM ∧
      ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
      ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
      ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
      SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
      (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
        st hB mH

private abbrev wsSafeChkTy (Ψ_ad : CodeSpecEnv)
    (rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64)
    (HookInv : DecodeSt → Bag → Mem 64 → Prop) (F_out : Mem 64 → Prop) : Prop :=
  ∀ {restA : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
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
      (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False)

private abbrev wsSafeESTy (Ψ_ad : CodeSpecEnv)
    (rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64)
    (HookInv : DecodeSt → Bag → Mem 64 → Prop) (F_out : Mem 64 → Prop) : Prop :=
  ∀ {restA : Bag} {se oe : BitVec 64} {seV : LkExpr}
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
      (ctxRaw, envRaw, safety, se, oe, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False)

private abbrev wsSafeIPTy (Ψ_ad : CodeSpecEnv)
    (rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64)
    (HookInv : DecodeSt → Bag → Mem 64 → Prop) (F_out : Mem 64 → Prop) : Prop :=
  ∀ {restA : Bag} {ty : BitVec 64} {tyV : LkExpr}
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
        HookInv restA F_out H' ext' ex' hB' ed' td' le errOut m' →
      QA (res, ()) m') →
    Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
      (ctxRaw, envRaw, safety, ty, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False)

private abbrev wsSafeDETy (Ψ_ad : CodeSpecEnv)
    (rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64)
    (HookInv : DecodeSt → Bag → Mem 64 → Prop) (F_out : Mem 64 → Prop) : Prop :=
  ∀ {restA : Bag} {t s : BitVec 64} {tV sV : LkExpr}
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
        HookInv restA F_out H' ext' ex' hB' ed' td' le errOut m' →
      QA (res, ()) m') →
    Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
      (ctxRaw, envRaw, safety, t, s, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False)

private theorem ws_preDeclHooks_wf : ∀ f ∈ lkSfV2AdPostPreDeclHooks, f.Wf := by
  have hSub : lkSfV2AdLayer_fns =
      (lkSfV2SimpleInd_fns ++ lkSfV2GuardSrc_fns ++ lkSfV2AdCbSrc_fns) ++
      lkSfV2AdPostPreDeclHooks ++ lkSfV2EntrySrc_fns.drop 1 := by
    dsimp only [lkSfV2AdLayer_fns, lkSfV2AdPostPreDeclHooks, lkSfV2EntrySrc_fns, List.drop]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  intro f hf
  exact lkSfV2AdLayer_fns_wf f
    (hSub ▸ List.mem_append_left _ (List.mem_append_right _ hf))

private theorem ws_preDeclHooks_roDisj_lift (ro : RoState) (Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hM0 : v2ObsEnvPostMono Γ0)
    (hPresΓ0 : ∀ g a b xs m P E, m.inter ro.mem = ∅ → Γ0 g a b xs m P E →
      Γ0 g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hPresΨad : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_ad p a b xs m P E →
      Ψ_ad p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    {g : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs}
    (hd : m.inter ro.mem = ∅)
    (h : foldFnEnv ro (fun p a b x mx Qx Xx => mx.inter ro.mem = ∅ → Ψ_ad p a b x mx Qx Xx)
      Γ0 lkSfV2AdPostPreDeclHooks g as bs xs m Q (fun _ _ _ _ => False)) :
    foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks g as bs xs m Q (fun _ _ _ _ => False) :=
  v2Drv_foldFnEnv_post_mono ro Ψ_ad lkSfV2AdPostPreDeclHooks Γ0
    (fun g a b x mx P Q0 E hp hi => hM0 g a b x mx P Q0 E hi hp)
    g as bs xs m _ Q (fun _ _ _ _ => False)
    (v2Drv_foldFnEnv_roDisj_lift hPresΓ0
      (fun p a b x mx P E hdm hx => hPresΨad p a b x mx P E hdm (hx hdm))
      lkSfV2AdPostPreDeclHooks ws_preDeclHooks_wf g as bs xs m Q (fun _ _ _ _ => False) hd h)
    fun _ _ hq => hq.2

private theorem ws_wf_km_map {rt opsPtr envPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame K1 K2 : Mem 64 → Prop}
    {pinOn : Bool} {m : Mem 64} {lkenv : LkEnv}
    (hImp : ∀ mx, K1 mx → K2 mx)
    (h : sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame K1 pinOn m envPtr lkenv) :
    sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame K2 pinOn m envPtr lkenv := by
  rcases h with ⟨H, e, p, F, es, cap, len, tm, ver, ug, qi, tl, sl, hle, hK, hm, hp⟩
  exact ⟨H, e, p, F, es, cap, len, tm, ver, ug, qi, tl, sl, hle, hImp m hK, hm, hp⟩

private theorem ws_kmf_nil (rt : BitVec 64) :
    KeepMetaOnFrame rt emp (SfScratchOwned (sfScratchOwn rt) []) :=
  fun _ _ _ _ _ _ h => nomatch h

private theorem ws_addConst_pres_noEq_qi {lkenv lkenv' : LkEnv} {ci : LkConstInfo}
    (hAdd : lkenv.addConst ci = some lkenv') (hneEq : ci.name ≠ lkStrName1 "Eq") :
    lkenv.find? (lkStrName1 "Eq") = none ∧ lkenv.quotInit = false →
    lkenv'.find? (lkStrName1 "Eq") = none ∧ lkenv'.quotInit = false := by
  unfold LkEnv.addConst at hAdd
  by_cases hc : lkenv.contains ci.name
  · rw [ite_eq_left hc] at hAdd; cases hAdd
  rw [ite_eq_right hc] at hAdd; injection hAdd with hEq; subst hEq
  rintro ⟨hF, hQ⟩; refine ⟨?_, hQ⟩
  dsimp only [LkEnv.find?]; rw [List.find?_cons]
  rw [beq_eq_false_iff_ne.mpr hneEq]; exact hF

private theorem ws_handoff_of_edEq {rt blk envRaw stRaw : BitVec 64} {lkenv : LkEnv}
    {env : Spec.VEnv} {ed ed' : LkDecodeEnvData} {d : LkDecl} {m4 : Mem 64}
    (hVerEq : ed'.ver = ed.ver) (hneQ : d ≠ .quotDecl)
    (hHo : (∃ ver' Rv, (cell64 (envRaw + 40#64) ver' ⋆ Rv) m4 ∧
        (ver' = ed'.ver + 1#64 ∨ ver' = ed'.ver + 2#64)) ∧
      (∃ Rtd, (cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed'.ver) ⋆ Rtd) m4) ∧
      (∃ (H_m : LkHeapMap) (ext_m : AllocMap) (mvEnv_m : BitVec 64)
        (mvTc_m : LkDecodeTcStateData) (Rmv : Mem 64 → Prop),
        LkLiveHeapInv rt H_m m4 ∧ sfSafeTcInv (H_m, ext_m) blk mvEnv_m mvTc_m ∧
        (mvTc_m.mem (H_m, ext_m) blk rt 0#64 mvEnv_m ⋆ Rmv) m4 ∧
        (mvEnv_m ≠ envRaw ∨ v2TdClearedOrStale envRaw ed' mvTc_m ∨
          mvTc_m.envVer = lkTcEnvVerTag envRaw ed'.ver)))
    {lkenv' : LkEnv} {H4d : LkHeapMap} {F4d : Mem 64 → Prop}
    (hNoEq : lkenv.find? (lkStrName1 "Eq") = none ∧ lkenv.quotInit = false →
      lkenv'.find? (lkStrName1 "Eq") = none ∧ lkenv'.quotInit = false)
    (hCore4d : (SfEnvLiveCore rt H4d envRaw lkenv' ⋆ F4d) m4) :
    v2TcTriadDeclCacheHandoff rt blk envRaw stRaw lkenv env ed d m4 := by
  obtain ⟨hB4, hT4, Hm, extm, mvEm, mvTm, Rmv, hIm, hTcm, hmM, hSm⟩ := hHo
  rw [hVerEq] at hB4 hT4
  exact Or.inr ⟨hneQ, hB4, hT4, ⟨Hm, extm, mvEm, mvTm, Rmv, hIm, hTcm, hmM, by
    rcases hSm with hNe | (hE0 | ⟨v0, hv0, hEq⟩) | hVeq
    · exact Or.inl hNe
    · exact Or.inr (Or.inl (Or.inl hE0))
    · exact Or.inr (Or.inl (Or.inr ⟨v0, hVerEq ▸ hv0, hEq⟩))
    · exact Or.inr (Or.inr (hVerEq ▸ hVeq))⟩, ⟨lkenv', H4d, F4d, hNoEq, hCore4d⟩⟩

private theorem ws_den_to_sfEnvLiveCore {rt envPtr opsRaw : BitVec 64} {addrs : LkTcCallbackAddrs}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {lkenv' : LkEnv} {m4 : Mem 64}
    (hDen' : sfOpsDenEnvFramedWf rt addrs opsRaw H0 Roots ExtFrame
      (SfScratchOwned (sfScratchOwn rt) kept) false m4 envPtr lkenv') :
    ∃ H4 F4, (SfEnvLiveCore rt H4 envPtr lkenv' ⋆ F4) m4 := by
  rcases hDen' with ⟨H4, _, _, F4, es4, cap4, len4, tomb4, ver4, up4, qi4, tl4, sl4, _, _, hC4, _⟩
  exact ⟨H4, _, sep_mono (P := SfEnvLiveCoreAt rt H4 envPtr lkenv' es4 cap4 len4 tomb4 ver4 up4
    qi4 tl4 sl4) (fun _ hx => ⟨es4, cap4, len4, tomb4, ver4, up4, qi4, tl4, sl4, hx⟩)
    (by fperm hC4)⟩

private theorem ws_envFull_ver {e es cap len tm ver up ug : BitVec 64} {qi tl : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (lkEnvFullMem e es cap len tm qi tl ver up ug ⋆ R) m) :
    ∃ Rv, (cell64 (e + 40#64) ver ⋆ Rv) m := by
  unfold lkEnvFullMem lkEnvStructMem at h; exact ⟨_, by fperm h⟩

private theorem ws_preDeclHooks_has_addDecl_quot (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    {S_quot : Spec [i64, i64, i64] [i32]} (hQM : SpecMono S_quot)
    (hQuot : (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has "lk_env_add_quot" S_quot) :
    (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks).Has "lk_env_add_decl"
      (lkCWrapVoidSpec (lkLeanAddDeclSpec Ψ S_quot
        (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
        (fun _ _ _ _ => False) (fun _ _ _ _ => False))) := by
  have hndRt := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hL1Has : ∀ {g as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has g S → Γ0.Has g S :=
    fun h xs m Q X hs => hL1 _ _ _ xs m Q X (h xs m Q X hs)
  have hBotM : SpecMono (fun (_ : Tup Val [i64, i64, i64, i64, i32, i64]) (_ : Mem 64)
      (_ : Post [.bool, i32]) (_ : XPost) => False) := fun _ _ _ _ _ _ h _ => False.elim h
  have hObjTagM : SpecMono lkObjTagSpec := fun _ _ _ _ _ _ h hi => lkCinfoKindSpec_mono h hi
  have hIndM : SpecMono (lkTcAddInductiveSpec Ψ) := by
    rintro ⟨rt, ops, env, decl, safety, ⟨⟩⟩ m Q1 Q2 _ _ h hi
    dsimp only [lkTcAddInductiveSpec] at h ⊢
    by_cases hops : ops = 0#64; · rw [ite_eq_left hops] at h ⊢; exact hi _ _ h
    rw [ite_eq_right hops] at h ⊢; rcases h with ⟨pA, RA, hmA, h2⟩; refine ⟨pA, RA, hmA, ?_⟩
    by_cases hp0 : pA = 0#64; · rw [ite_eq_left hp0] at h2 ⊢; exact hi _ _ h2
    rw [ite_eq_right hp0] at h2 ⊢; rcases h2 with ⟨ctx, oe, RC, hmC, hkC⟩
    refine ⟨ctx, oe, RC, hmC, fun mw hmw => hΨm _ _ _ _ _ _ _ (hkC mw hmw) fun ⟨rc, ⟨⟩⟩ m2 h3 => ?_⟩
    by_cases hrc : rc ≠ 0#32; · rw [ite_eq_left hrc] at h3 ⊢; exact hi _ _ h3
    rw [ite_eq_right hrc] at h3 ⊢; rcases h3 with ⟨eb, Re, hme, h4'⟩; refine ⟨eb, Re, hme, ?_⟩
    by_cases heb : eb ≠ 0#32; · rw [ite_eq_left heb] at h4' ⊢; exact hi _ _ h4'
    rw [ite_eq_right heb] at h4' ⊢; exact hi _ _ h4'
  have hLDM : SpecMono (lkLeanAddDeclSpec Ψ S_quot
      (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
      (fun _ _ _ _ => False) (fun _ _ _ _ => False)) := by
    rintro ⟨rt, pool, env, decl, chk, ops, ⟨⟩⟩ m Q1 Q2 _ _ h hi
    dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec] at h ⊢
    by_cases h0 : rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64
    · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
    rw [ite_eq_right h0] at h ⊢
    refine lkCps_mono hObjTagM h fun ⟨k, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
    by_cases h4 : k = 4#32
    · rw [ite_eq_left h4] at h1 ⊢
      by_cases h9 : decl ≠ 9#64
      · rw [ite_eq_left h9] at h1 ⊢; exact hi _ _ h1
      rw [ite_eq_right h9] at h1 ⊢
      exact lkCps_mono hQM h1 fun ⟨rc, ⟨⟩⟩ m2 h2 =>
        lkCps_mono (fun ⟨_, rc0, ⟨⟩⟩ _ _ _ _ _ hx hxi => by
          dsimp only [lkExpectOkRcSpec] at hx ⊢
          by_cases hrc : rc0 ≠ 0#32
          · rw [ite_eq_left hrc] at hx ⊢; exact hxi _ _ hx
          · rw [ite_eq_right hrc] at hx ⊢; exact hxi _ _ hx) h2 hi
    rw [ite_eq_right h4] at h1 ⊢
    by_cases hsc : isTaggedScalar decl = true
    · repeat (split at h1 ⊢; · (rw [ite_eq_left hsc] at h1 ⊢; exact hi _ _ h1))
      rw [ite_eq_left hsc] at h1 ⊢; exact hi _ _ h1
    · by_cases h0k : k = 0#32; · rw [ite_eq_left h0k, ite_eq_right hsc] at h1; exact False.elim h1
      rw [ite_eq_right h0k] at h1 ⊢
      by_cases h1k : k = 1#32; · rw [ite_eq_left h1k, ite_eq_right hsc] at h1; exact False.elim h1
      rw [ite_eq_right h1k] at h1 ⊢
      by_cases h2k : k = 2#32; · rw [ite_eq_left h2k, ite_eq_right hsc] at h1; exact False.elim h1
      rw [ite_eq_right h2k] at h1 ⊢
      by_cases h3k : k = 3#32; · rw [ite_eq_left h3k, ite_eq_right hsc] at h1; exact False.elim h1
      rw [ite_eq_right h3k] at h1 ⊢
      by_cases h5k : k = 5#32; · rw [ite_eq_left h5k, ite_eq_right hsc] at h1; exact False.elim h1
      rw [ite_eq_right h5k] at h1 ⊢
      by_cases h6k : k = 6#32
      · rw [ite_eq_left h6k, ite_eq_right hsc] at h1 ⊢; exact hIndM _ _ _ _ _ _ h1 hi
      rw [ite_eq_right h6k, ite_eq_right hsc] at h1 ⊢; exact hi _ _ h1
  let pre10 : List Fn :=
    [lk_check_name, lk_check_dup_univ_params, lk_check_no_mvar_no_fvar, lk_check_no_loose_bvars,
     lk_name_list_eq, lk_env_rollback_mutual, lean__add_decl_tc_check,
     lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop, lean__add_decl_tc_is_def_eq]
  let mid8 : List Fn :=
    [lean__env_store_const, lean__check_constant_val, lean__check_val_has_type, lean__add_axiom,
     lean__add_defn, lean__add_thm, lean__add_opaque, lean__add_mutual]
  let skip7 : List Fn :=
    [lk_check_constant_val, lk_check_val_has_type, lk_env_add_axiom,
     lk_env_add_defn, lk_env_add_thm, lk_env_add_opaque, lk_env_add_mutual]
  have hSplit : lkAddDecl_fns =
      pre10 ++ [lean__add_decl_tc_add_inductive, lean__expect_ok_rc] ++ mid8 ++
      [lean__add_decl] ++ skip7 ++ [lk_env_add_decl] := by t_kernel_rfl
  let Γ10 := foldFnEnv ro Ψ Γ0 pre10
  let Γ11 := extendFnEnv ro Ψ Γ10 lean__add_decl_tc_add_inductive
  let Γ12 := extendFnEnv ro Ψ Γ11 lean__expect_ok_rc
  let Γ20 := foldFnEnv ro Ψ Γ12 mid8
  let Γ21 := extendFnEnv ro Ψ Γ20 lean__add_decl
  have hInd11 : Γ11.Has "lean__add_decl_tc_add_inductive" (lkTcAddInductiveSpec Ψ) := by
    intro xs m Q X h; dsimp only [Γ11, extendFnEnv]; rw [ite_eq_left (by rfl)]
    exact ⟨rfl, rfl, lean__add_decl_tc_add_inductive_wp ro Γ10 Ψ xs m Q _
      (hIndM _ _ _ _ _ _ h fun _ _ hr => hr)⟩
  have hOk12 : Γ12.Has "lean__expect_ok_rc" lkExpectOkRcSpec := by
    intro xs m Q X h; dsimp only [Γ12, extendFnEnv]; rw [ite_eq_left (by rfl)]
    exact ⟨rfl, rfl, lean__expect_ok_rc_wp ro Γ11 Ψ xs m Q _ h⟩
  have hNotMemOf (s : Sym) (fs : List Fn)
      (h : (fs.map Fn.name).contains s = false) : s ∉ fs.map Fn.name := fun hm => by
    have ht : (fs.map Fn.name).contains s = true := List.contains_iff_mem.mpr hm
    rw [h] at ht; cases ht
  have hInd20 : Γ20.Has "lean__add_decl_tc_add_inductive" (lkTcAddInductiveSpec Ψ) := by
    intro xs m Q X h
    have hEq : Γ20 = foldFnEnv ro Ψ Γ11 (lean__expect_ok_rc :: mid8) := rfl
    rw [hEq, foldFnEnv_eq_of_not_mem (hNotMemOf _ _ (by t_kernel_rfl))]
    exact extendFnEnv_xFree ro Ψ Γ10 lean__add_decl_tc_add_inductive _ _ _ _ _ _ _ _
      (hInd11 xs m Q X h)
  have hOk20 : Γ20.Has "lean__expect_ok_rc" lkExpectOkRcSpec := by
    intro xs m Q X h; dsimp only [Γ20]
    rw [foldFnEnv_eq_of_not_mem (hNotMemOf _ _ (by t_kernel_rfl))]
    exact extendFnEnv_xFree ro Ψ Γ11 lean__expect_ok_rc _ _ _ _ _ _ _ _ (hOk12 xs m Q X h)
  have hPre20Eq : Γ20 = foldFnEnv ro Ψ Γ0
      (pre10 ++ [lean__add_decl_tc_add_inductive, lean__expect_ok_rc] ++ mid8) := by
    rw [foldFnEnv_append ro Ψ hxb, foldFnEnv_append ro Ψ hxb]; rfl
  have hKind20 : Γ20.Has "lk_decl_kind" lkObjTagSpec := by
    intro xs m Q X h; rw [hPre20Eq, foldFnEnv_eq_of_not_mem (hNotMemOf _ _ (by t_kernel_rfl))]
    exact hxb _ _ _ _ _ _ _ _ (hL1Has (sfCanonΓL1_has_decl_kind RoState.empty hndRt) xs m Q X h)
  have hQuot20 : Γ20.Has "lk_env_add_quot" S_quot := by
    intro xs m Q X h; rw [hPre20Eq, foldFnEnv_eq_of_not_mem (hNotMemOf _ _ (by t_kernel_rfl))]
    exact hxb _ _ _ _ _ _ _ _ (hL1Has hQuot xs m Q X h)
  have hLd21 : Γ21.Has "lean__add_decl" (lkLeanAddDeclSpec Ψ S_quot
      (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
      (fun _ _ _ _ => False) (fun _ _ _ _ => False)) := by
    intro xs m Q X h; dsimp only [Γ21, extendFnEnv]; rw [ite_eq_left (by rfl)]
    exact ⟨rfl, rfl,
      lean__add_decl_wp ro Γ20 Ψ hΨm S_quot _ _ _ _ _ hQM hBotM hBotM hBotM hBotM hBotM
      hKind20 hOk20 hQuot20 (fun _ _ _ _ hf => False.elim hf) (fun _ _ _ _ hf => False.elim hf)
      (fun _ _ _ _ hf => False.elim hf) (fun _ _ _ _ hf => False.elim hf)
      (fun _ _ _ _ hf => False.elim hf) hInd20 xs m Q _ (hLDM _ _ _ _ _ _ h fun _ _ hr => hr)⟩
  have hAdIn : (foldFnEnv ro Ψ Γ0 lkAddDecl_fns).Has "lk_env_add_decl"
      (lkCWrapVoidSpec (lkLeanAddDeclSpec Ψ S_quot
        (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
        (fun _ _ _ _ => False) (fun _ _ _ _ => False))) := by
    rw [hSplit, foldFnEnv_append ro Ψ hxb, foldFnEnv_append ro Ψ hxb,
      foldFnEnv_append ro Ψ hxb, ← hPre20Eq]
    have hEq21 : foldFnEnv ro Ψ Γ20 [lean__add_decl] = Γ21 := rfl
    rw [hEq21]
    have hLdSkip : (foldFnEnv ro Ψ Γ21 skip7).Has "lean__add_decl"
        (lkLeanAddDeclSpec Ψ S_quot
          (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ _ _ => False)
          (fun _ _ _ _ => False) (fun _ _ _ _ => False)) := by
      intro xs m Q X h
      rw [foldFnEnv_eq_of_not_mem (hNotMemOf _ _ (by t_kernel_rfl))]
      exact extendFnEnv_xFree ro Ψ Γ20 lean__add_decl _ _ _ _ _ _ _ _ (hLd21 xs m Q X h)
    intro xs m Q X h
    dsimp only [foldFnEnv, extendFnEnv]; rw [ite_eq_left (by rfl)]
    exact ⟨rfl, rfl, lk_env_add_decl_wp ro (foldFnEnv ro Ψ Γ21 skip7) Ψ _ hLDM hLdSkip xs m Q _ h⟩
  have hPostSplit : lkSfV2AdPostPreDeclHooks = lkAddDecl_fns ++
      (lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns ++
       lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb]) := by
    dsimp only [lkSfV2AdPostPreDeclHooks]; simp only [List.append_assoc]
  rw [hPostSplit, foldFnEnv_append ro Ψ hxb]
  intro xs m Q X h
  rw [foldFnEnv_eq_of_not_mem (hNotMemOf _ _ (by t_kernel_rfl))]
  exact foldFnEnv_xFree ro Ψ Γ0 lkAddDecl_fns _ _ _ _ _ _ _ _ (hAdIn xs m Q X h)

private theorem ws_storeConst0_ver_and_frame_pres {ro : RoState}
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI ciPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {ci : LkConstInfo} {rest : Bag}
    {F_out : Mem 64 → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv} {lps : List LkName}
    {v : Nat → Nat} {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hHkMv : wsHkMvOk ro rt blk HookInv)
    (hRecAr : ∀ rv, ci = .recInfo rv →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hci : LiveCInfoIn H ciPtr ci) (hciR : HeapReach H (fun q => 0 < rest q) ciPtr)
    (hVerTd : td.envVer = lkTcEnvVerTag envRaw ed.ver)
    (hMvC : v2MvBlkCacheAt bud env oc lkenv lps v envRaw blk rt ed H ext m)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H ext ex hBag ed td le errSlot m) :
    sfEnvStoreConst0Spec (rt, 0#64, envRaw, ciPtr, 1#32, ()) m
      (fun (ok, _, ()) m' => ok = true →
        (∃ ver' Rv, (cell64 (envRaw + 40#64) ver' ⋆ Rv) m' ∧
          (ver' = ed.ver + 1#64 ∨ ver' = ed.ver + 2#64)) ∧
        (∃ Rtd, (cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed.ver) ⋆ Rtd) m') ∧
        (∃ (H_m : LkHeapMap) (ext_m : AllocMap) (mvEnv_m : BitVec 64)
          (mvTc_m : LkDecodeTcStateData) (Rmv : Mem 64 → Prop),
          LkLiveHeapInv rt H_m m' ∧ sfSafeTcInv (H_m, ext_m) blk mvEnv_m mvTc_m ∧
          (mvTc_m.mem (H_m, ext_m) blk rt 0#64 mvEnv_m ⋆ Rmv) m' ∧
          (mvEnv_m ≠ envRaw ∨ v2TdClearedOrStale envRaw ed mvTc_m ∨
            mvTc_m.envVer = lkTcEnvVerTag envRaw ed.ver)))
      (fun _ _ _ _ => False) := by
  have hInv0 := gfNi_run_liveHeapInv hRun
  rcases hRun with ⟨hrtNe, _, _, _, hEnv, hTc, hInv, mH, hHk, hSp, hm⟩
  obtain ⟨pCb, pExec, nbTbl, pins, np, rsl, ev, csH, blkCap, pinCap, pes, mvM, ext_out, mOut,
    _, _, _, _, _, _, _, hBlk⟩ := hHkMv _ _ _ hHk
  have hmH_m : (Eq mH ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ ed.mem (H, ext) envRaw ⋆
      td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out)) m := by fperm hm
  have hMvH : v2MvBlkCacheAt bud env oc lkenv lps v envRaw blk rt ed H ext mH :=
    tc_mvBlkCacheAt_to_mH hInv0 hmH_m
      ⟨pCb, pExec, nbTbl, pins, np, rsl, ev, csH, blkCap, pinCap, pes, mvM, ext_out, mOut,
        hBlk⟩ hMvC
  have hVer0 : ∃ Rv0, (cell64 (envRaw + 40#64) ed.ver ⋆ Rv0) m := by
    have hEdM0 : ∃ Red, (ed.mem (H, ext) envRaw ⋆ Red) m := ⟨_, by fperm hm⟩
    obtain ⟨Red, hEdM0⟩ := hEdM0
    obtain ⟨mE, mR, hu, hd, hE, _⟩ := sep_iff.mp hEdM0
    unfold LkDecodeEnvData.mem at hE; by_cases hes : ed.es = 0#64
    · rw [ite_eq_left hes] at hE; unfold lkEnvFullMem lkEnvStructMem at hE
      have t := sep_iff.mpr ⟨mE, mR, hu, hd, hE.2.2, rfl⟩; exact ⟨_, by fperm t⟩
    · rw [ite_eq_right hes] at hE; cases htk : ed.tokEs with
      | none => rw [htk] at hE; exact False.elim hE
      | some _ => rw [htk] at hE; unfold lkEnvFullMem lkEnvStructMem at hE
                  have t := sep_iff.mpr ⟨mE, mR, hu, hd, hE.2.2, rfl⟩; exact ⟨_, by fperm t⟩
  have hInsBump : ∀ {m0 : Mem 64} {Q0 Q1 : Post [i32]},
      (∃ Rv0, (cell64 (envRaw + 40#64) ed.ver ⋆ Rv0) m0) →
      sfEnvAddConst0Spec (rt, 0#64, envRaw, ciPtr, ()) m0 Q0 (fun _ _ _ _ => False) →
      (∀ rc m1, Q0 (rc, ()) m1 →
        (rc = 0#32 → ∃ ver' Rv, (cell64 (envRaw + 40#64) ver' ⋆ Rv) m1 ∧
          (ver' = ed.ver + 1#64 ∨ ver' = ed.ver + 2#64)) → Q1 (rc, ()) m1) →
      sfEnvAddConst0Spec (rt, 0#64, envRaw, ciPtr, ()) m0 Q1 (fun _ _ _ _ => False) := by
    intro m0 Q0 Q1 ⟨Rv0, hV0⟩ hSpec hImp
    have hPhase2 : ∀ {e c n h0 es cap len tm qi tl ver up ug sl R mx P P1}
        (hVer : ver = ed.ver ∨ ver = ed.ver + 1#64),
        lkEnvInsertPhase2Spec e c n h0 es cap len tm qi tl ver up ug sl R mx P →
        (∀ rc m1, P (rc, ()) m1 →
          (rc = 0#32 → ∃ ver' Rv, (cell64 (e + 40#64) ver' ⋆ Rv) m1 ∧
            (ver' = ed.ver + 1#64 ∨ ver' = ed.ver + 2#64)) → P1 (rc, ()) m1) →
        lkEnvInsertPhase2Spec e c n h0 es cap len tm qi tl ver up ug sl R mx P1 := by
      intro e c n h0 es cap len tm qi tl ver up ug sl R mx P P1 hVer hp hI
      rcases hp with ⟨hp1, hp2, hp3, hp4, hmP, hbr⟩; refine ⟨hp1, hp2, hp3, hp4, hmP, ?_⟩
      cases hst : lkEnvFindInsertSlot sl (cap - 1#64) (h0 &&& (cap - 1#64)) cap cap cap.toNat with
      | none => rw [hst] at hbr; exact hI _ _ hbr fun h => by cases h
      | some p =>
        rw [hst] at hbr; intro m0a hm0a
        refine TypeChecker.EngineWpState.lkIncSpec_mono _ _ _ _ _ _ (hbr m0a hm0a) fun ⟨⟩ m1 h1 =>
          TypeChecker.EngineWpState.lkIncSpec_mono _ _ _ _ _ _ h1 fun ⟨⟩ m2 ⟨R2, hm2, hk2⟩ =>
            ⟨R2, hm2, fun m3 hm3 => hI _ _ (hk2 m3 hm3) fun _ =>
              let ⟨Rv, hRv⟩ := ws_envFull_ver (by rw [sep_assoc] at hm3; exact hm3)
              ⟨ver + 1#64, Rv, hRv,
                hVer.elim (fun h => Or.inl (by rw [h])) (fun h => Or.inr (by rw [h]; bv_omega))⟩⟩
    have hWrap : ∀ {e c n h0 es cap len tm qi tl ver up ug sl R mx P P1}
        (hVer : ver = ed.ver ∨ ver = ed.ver + 1#64),
        lkEnvInsertSlotWrap e c n h0 0#32 es cap len tm qi tl ver up ug sl R mx P →
        (∀ rc m1, P (rc, ()) m1 →
          (rc = 0#32 → ∃ ver' Rv, (cell64 (e + 40#64) ver' ⋆ Rv) m1 ∧
            (ver' = ed.ver + 1#64 ∨ ver' = ed.ver + 2#64)) → P1 (rc, ()) m1) →
        lkEnvInsertSlotWrap e c n h0 0#32 es cap len tm qi tl ver up ug sl R mx P1 := by
      intro e c n h0 es cap len tm qi tl ver up ug sl R mx P P1 hVer hw hI
      dsimp only [lkEnvInsertSlotWrap] at hw ⊢; rw [ite_eq_left rfl] at hw ⊢
      exact hPhase2 hVer hw hI
    have hReh : ∀ {mh e nc mx} {P P1 : Post [i64]},
        (∃ R0, (cell64 (e + 40#64) ed.ver ⋆ R0) mx) →
        lkEnvRehashSpec (mh, e, nc, ()) mx P (fun _ _ _ _ => False) →
        (∀ ok m1, P (ok, ()) m1 →
          (ok ≠ 0#64 → ∃ R1, (cell64 (e + 40#64) (ed.ver + 1#64) ⋆ R1) m1) → P1 (ok, ()) m1) →
        lkEnvRehashSpec (mh, e, nc, ()) mx P1 (fun _ _ _ _ => False) := by
      rintro mh e nc mx P P1 ⟨R0, hR0⟩ ⟨oe, oc, len, tm, qi, tl, ver, up, ug, R, hbr⟩ hIr
      refine ⟨oe, oc, len, tm, qi, tl, ver, up, ug, R, ?_⟩
      by_cases hbad : nc = 0#64 ∨ (nc &&& (nc - 1#64)) ≠ 0#64 ∨
          0x04000000 < nc.toNat ∨ nc.toNat ≤ len.toNat
      · rw [ite_eq_left hbad] at hbr ⊢; exact ⟨hbr.1, hIr _ _ hbr.2 fun h => absurd rfl h⟩
      rw [ite_eq_right hbad] at hbr ⊢
      rcases hbr with ⟨regs, live, oSl, oAl, hOk, hmR, hOom, hPost⟩
      have hVeq : ver = ed.ver := Option.some.inj
        ((loadVal_cell64 (by unfold lkEnvFullMem lkEnvStructMem at hmR; fperm hmR)).symm.trans
          (loadVal_cell64 hR0))
      subst hVeq
      exact ⟨regs, live, oSl, oAl, hOk, hmR,
        fun m1 h1 hm1 => hIr _ _ (hOom m1 h1 hm1) fun h => absurd rfl h,
        fun ne regs' na m1 h1 h2 h3 h4 h5 h6 h7 hm1 =>
          hIr _ _ (hPost ne regs' na m1 h1 h2 h3 h4 h5 h6 h7 hm1) fun _ => by
            have h1m : (lkEnvFullMem e ne nc len 0#64 qi tl (ed.ver + 1#64) up ug ⋆
                (MultiHeapInv mh regs' (if oe = 0#64 then live.insert ne na else
                  (live.insert ne na).erase oe) ⋆
                 lkEnvSlots ne (if oe = 0#64 then List.replicate nc.toNat LkEnvSlot.empty else
                  lkEnvRehashFold nc (List.replicate nc.toNat LkEnvSlot.empty) oSl) ⋆
                 region (ne + BitVec.ofNat 64 (nc.toNat * 32)) (na - nc.toNat * 32) ⋆ R)) m1 := by
              fperm hm1
            exact ws_envFull_ver h1m⟩
    have hAfterUp : ∀ {r e c n h0 es cap len tm qi tl ver up ug sl R mx P P1},
        ver = ed.ver → (∃ R0, (cell64 (e + 40#64) ed.ver ⋆ R0) mx) →
        lkEnvInsertAfterUpSpec r e c n h0 0#32 es cap len tm qi tl ver up ug sl R mx P →
        (∀ rc m1, P (rc, ()) m1 →
          (rc = 0#32 → ∃ ver' Rv, (cell64 (e + 40#64) ver' ⋆ Rv) m1 ∧
            (ver' = ed.ver + 1#64 ∨ ver' = ed.ver + 2#64)) → P1 (rc, ()) m1) →
        lkEnvInsertAfterUpSpec r e c n h0 0#32 es cap len tm qi tl ver up ug sl R mx P1 := by
      intro r e c n h0 es cap len tm qi tl ver up ug sl R mx P P1 hVeq hR0 ha hI
      dsimp only [lkEnvInsertAfterUpSpec] at ha ⊢
      by_cases hc : cap = 0#64
      · rw [ite_eq_left hc] at ha ⊢
        refine hReh hR0 ha fun ok m1 h1 hV1 => ?_
        dsimp only at h1 ⊢; by_cases ho : ok = 0#64
        · rw [ite_eq_left ho] at h1 ⊢; exact hI _ _ h1 fun h => by cases h
        rw [ite_eq_right ho] at h1 ⊢
        obtain ⟨es1, c1, l1, t1, q1, tl1, v1, u1, g1, s1, R1, hw⟩ := h1
        obtain ⟨R1v, hR1v⟩ := hV1 ho
        have hv1Eq : v1 = ed.ver + 1#64 := by
          dsimp only [lkEnvInsertSlotWrap] at hw; rw [ite_eq_left rfl] at hw
          obtain ⟨Rv2, hRv2⟩ := ws_envFull_ver (by fperm hw.2.2.2.2.1)
          exact Option.some.inj ((loadVal_cell64 hRv2).symm.trans (loadVal_cell64 hR1v))
        exact ⟨es1, c1, l1, t1, q1, tl1, v1, u1, g1, s1, R1, hWrap (Or.inr hv1Eq) hw hI⟩
      rw [ite_eq_right hc] at ha ⊢
      by_cases hg : (cap * 3#64).ult ((len + tm + 1#64) * 4#64) = true
      · rw [ite_eq_left hg] at ha ⊢
        refine hReh hR0 ha fun ok m1 h1 hV1 => ?_
        dsimp only at h1 ⊢; by_cases ho : ok = 0#64
        · rw [ite_eq_left ho] at h1 ⊢; exact hI _ _ h1 fun h => by cases h
        rw [ite_eq_right ho] at h1 ⊢
        obtain ⟨es1, c1, l1, t1, q1, tl1, v1, u1, g1, s1, R1, hw⟩ := h1
        obtain ⟨R1v, hR1v⟩ := hV1 ho
        have hv1Eq : v1 = ed.ver + 1#64 := by
          dsimp only [lkEnvInsertSlotWrap] at hw; rw [ite_eq_left rfl] at hw
          obtain ⟨Rv2, hRv2⟩ := ws_envFull_ver (by fperm hw.2.2.2.2.1)
          exact Option.some.inj ((loadVal_cell64 hRv2).symm.trans (loadVal_cell64 hR1v))
        exact ⟨es1, c1, l1, t1, q1, tl1, v1, u1, g1, s1, R1, hWrap (Or.inr hv1Eq) hw hI⟩
      rw [ite_eq_right hg] at ha ⊢; exact hWrap (Or.inl hVeq) ha hI
    rcases hSpec with ⟨h1, h2, hup, hCore⟩; refine ⟨h1, h2, hup, ?_⟩
    dsimp only [lkEnvInsertCoreSpec] at hCore ⊢
    by_cases hci0 : ciPtr = 0#64 ∨ isTaggedScalar ciPtr = true
    · rw [ite_eq_left hci0] at hCore ⊢; exact hImp _ _ hCore fun h => by cases h
    rw [ite_eq_right hci0] at hCore ⊢
    have hNs : isTaggedScalar ciPtr = false := Bool.eq_false_iff.mpr fun h => hci0 (Or.inr h)
    dsimp only [lkCinfoKindSpec, lkObjTagSpec] at hCore ⊢
    rw [ite_eq_right (by rw [hNs]; decide)] at hCore ⊢
    rcases hCore with ⟨hdr, Rh, hmH0, hbr0⟩; refine ⟨hdr, Rh, hmH0, ?_⟩
    by_cases hk7 : 7 < (hdr.tag.setWidth 32).toNat
    · rw [ite_eq_left hk7] at hbr0 ⊢; exact hImp _ _ hbr0 fun h => by cases h
    rw [ite_eq_right hk7] at hbr0 ⊢
    dsimp only [lkCinfoCValFieldSpec] at hbr0 ⊢
    rcases hbr0 with ⟨vp, cv, nm, R1, R2, R3, hm1, hm2, hm3, hbr1⟩
    refine ⟨vp, cv, nm, R1, R2, R3, hm1, hm2, hm3, ?_⟩
    by_cases hnm : nm = 0#64
    · rw [ite_eq_left hnm] at hbr1 ⊢; exact hImp _ _ hbr1 fun h => by cases h
    rw [ite_eq_right hnm] at hbr1 ⊢
    rcases hbr1 with ⟨qnm, es, cap, len, tm, qi, tl, ver, upEnv, upGen, slots, R, hUp, hmEnv, hBr⟩
    have hVeq : ver = ed.ver := Option.some.inj
      ((loadVal_cell64 (by unfold lkEnvFullMem lkEnvStructMem at hmEnv; fperm hmEnv)).symm.trans
        (loadVal_cell64 hV0))
    have hUp0 : upEnv = 0#64 := Option.some.inj
      ((loadVal_cell64 (by unfold lkEnvFullMem at hmEnv; fperm hmEnv)).symm.trans
        (loadVal_cell64 hup.choose_spec))
    have hAfterLoc :
        lkEnvInsertAfterLocalSpec rt envRaw ciPtr nm qnm.hash 0#32 es cap len tm qi tl ver
          upEnv upGen slots R m0 Q0 →
        lkEnvInsertAfterLocalSpec rt envRaw ciPtr nm qnm.hash 0#32 es cap len tm qi tl ver
          upEnv upGen slots R m0 Q1 := by
      intro ha; dsimp only [lkEnvInsertAfterLocalSpec] at ha ⊢
      rw [ite_eq_right (fun h => h.2 hUp0)] at ha ⊢; exact hAfterUp hVeq ⟨Rv0, hV0⟩ ha hImp
    refine ⟨qnm, es, cap, len, tm, qi, tl, ver, upEnv, upGen, slots, R, hUp, hmEnv, ?_⟩
    by_cases hc : cap ≠ 0#64 ∧ es ≠ 0#64
    · rw [ite_eq_left hc] at hBr ⊢
      rcases hBr with ⟨kns, hpow, hlt, hsl, hms, hpr⟩
      refine ⟨kns, hpow, hlt, hsl, hms, ?_⟩
      cases hfs : lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64)
          (qnm.hash &&& (cap - 1#64)) cap.toNat with
      | some j =>
        rw [hfs] at hpr; dsimp only at hpr ⊢; rw [ite_eq_left rfl] at hpr ⊢
        exact hImp _ _ hpr fun h => by cases h
      | none => rw [hfs] at hpr; exact hAfterLoc hpr
    · rw [ite_eq_right hc] at hBr ⊢; exact hAfterLoc hBr
  let Rfull := bagAdd ex (bagAdd td.bag (bagAdd hBag rest))
  have hInvE : v2HeapInv H (bagAdd ed.bag Rfull) :=
    v2HeapInv_weaken (fun q => by dsimp only [Rfull, bagAdd]; omega) hInv
  have hciRF : HeapReach H (rcSupp Rfull) ciPtr :=
    heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, Rfull, bagAdd]; omega) hciR
  let F_fr : Mem 64 → Prop := td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ Eq mH ⋆
    lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
    lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out
  have hAdd0 : sfEnvAddConst0Spec (rt, 0#64, envRaw, ciPtr, ()) m
      (fun (rc, ()) m1 =>
        ∃ H1 ext1 ed1,
          LkHeapLeOn (HeapReach H (rcSupp Rfull)) H H1 ∧
          (∀ q c, (∀ mF, F_fr mF → q ∈ mF) → ext q = some c → ext1 q = some c) ∧
          v2AlignEnvInv (H1, ext1) envRaw ed1 ∧ v2HeapInv H1 (bagAdd ed1.bag Rfull) ∧
          (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆ ed1.mem (H1, ext1) envRaw ⋆ F_fr) m1)
      (fun _ _ _ _ => False) :=
    UnivV2QuotAndNonIndSoundPlainAddDecl.sfV2Plain_sfEnvAddConst0Spec_of_align hrtNe hEnv hRecAr
      hci hciRF hInvE (gfNi_run_envExtSplit hTc.1 hSp) (by fperm hm)
      fun rc H1 ext1 ed1 m1 hle1 hK1 _ _ hEnv1 hI1 hm1 =>
        ⟨H1, ext1, ed1, hle1, hK1, hEnv1, hI1, hm1⟩
  dsimp only [sfEnvStoreConst0Spec, lkEnvStoreConstSpec]
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  refine hInsBump hVer0 hAdd0 fun rc m1 ⟨H1, ext1, ed1, hle1, hK1, hEnv1, hI1, hm1⟩ hVer1 => ?_
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc]; intro hf; cases hf
  rw [ite_eq_right hrc, ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  obtain ⟨ver', Rv, hRv, hBump⟩ := hVer1 (Classical.not_not.mp hrc)
  have hci1 : LiveCInfoIn H1 ciPtr ci := liveCInfoIn_mono_on hle1 (heapClosed_reach _ _) hciRF hci
  have hInv1 := UnivTcCicEnvWpZoneEx.lkTwoZoneExt_to_liveHeapInv (by fperm hm1) hI1.1.2.2.2.2.2.1
  rcases hBlk with ⟨h1b, h2b, h3b, h4b, h5b, h6b, h7b, h8b, h9b, h10b, hBlkE, h11b, h12b, h13b,
    h14b, h15b, h16b, hPinE, h17b, hOutE, hClb, hDenb, hCsDb,
    mvEnv, mvTc, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hBagEq, hMvTc, hmH⟩
  have hleHb : LkHeapLeOn (HeapReach H (rcSupp hBag)) H H1 :=
    hle1.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, Rfull, bagAdd] at hq ⊢; omega
  have hleMv : LkHeapLeOn (HeapReach H (rcSupp mvTc.bag)) H H1 :=
    hleHb.anti fun _ => heapReach_mono_roots fun q hq => by
      rw [hBagEq]; dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  have hMvTc1 : sfSafeTcInv (H1, ext1) blk mvEnv mvTc :=
    (UnivV2LoopAlignDriverLoopStepBase.dl_alignTc_heap_mono hleMv hMvTc).1
  have hKeepM : ∀ q c, q ∈ mH → ext q = some c → ext1 q = some c := fun q c hq hqc =>
    hK1 q c (fun mF hmF => sep_mem_of_left (by
      dsimp only [F_fr] at hmF; fperm hmF :
        (Eq mH ⋆ (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
          lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
          lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out)) mF)
      fun _ he => he ▸ hq) hqc
  have hmH_split : ∃ R_mv, (mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆ R_mv) mH := ⟨_, by fperm hmH⟩
  have hmH1 : ∃ R_mv, (mvTc.mem (H1, ext1) blk rt 0#64 mvEnv ⋆ R_mv) mH := by
    obtain ⟨R_mv, hmH_s⟩ := hmH_split
    obtain ⟨mM, mRM, huM, hdM, hmM, hmRM⟩ := sep_iff.mp hmH_s
    have hmM' : mvTc.mem (H1, ext1) blk rt 0#64 mvEnv mM :=
      UnivAddIndTotalSafeBase.lkDecodeTcStateData_preserve_on hmM fun q _ tk hq hl =>
        ⟨hKeepM q tk (by rw [← huM, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl hq)
          hl.1, hl.2⟩
    exact ⟨R_mv, sep_iff.mpr ⟨mM, mRM, huM, hdM, hmM', hmRM⟩⟩
  obtain ⟨R_mv1, hmH1⟩ := hmH1
  obtain ⟨mvEnv1, mvTc1, Rmv1, hTc1', hmH1', hS1'⟩ := hMvH
  have hLift0 := sep_mono (P := Eq mH) (fun _ he => he ▸ hmH) hmH_m
  have hLift1 := sep_mono (P := Eq mH) (fun _ he => he ▸ hmH1') hmH_m
  obtain ⟨hEnvEq, hTdVerEq, hEmpTr, _⟩ :=
    tc_sameMem_tcState_transfer hInv0 hInv0 hTc1' hMvTc.1 (by fperm hLift1) (by fperm hLift0)
  have hMvS1 : mvEnv ≠ envRaw ∨ v2TdClearedOrStale envRaw ed mvTc ∨
      mvTc.envVer = lkTcEnvVerTag envRaw ed.ver := by
    rcases hS1' with hNe | (hE0 | ⟨v0, hv0, hEq⟩) | ⟨hVeq, _⟩
    · exact Or.inl (hEnvEq ▸ hNe)
    · exact Or.inr (Or.inl (Or.inl (hEmpTr hE0)))
    · exact Or.inr (Or.inl (Or.inr ⟨v0, hv0, hTdVerEq ▸ hEq⟩))
    · exact Or.inr (Or.inr (hTdVerEq ▸ hVeq))
  obtain ⟨mZ, mRestZ, huZ, hdZ, ⟨_, hZ0⟩, hRestZ⟩ := sep_iff.mp (by fperm hm1 :
    (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆ (ed1.mem (H1, ext1) envRaw ⋆ F_fr)) m1)
  have hPersistEmp : LkPersistMem LkPersistMap.empty = emp := by
    funext mx; apply propext
    exact ⟨fun ⟨a, _, hdA, _, hE⟩ => by
        cases a with
        | nil => exact hE
        | cons x _ => exact (by simpa [LkPersistMap.empty] using (hdA x).mpr List.mem_cons_self),
      fun h => ⟨[], List.nodup_nil, (fun _ => by simp [LkPersistMap.empty]),
        (fun _ _ h0 => by cases h0), h⟩⟩
  rw [hPersistEmp, sep_emp] at hZ0
  rcases hZ0 with ⟨regs0, live0, rm0, addrsH, dsRest, dsCapBytes, hndH, _, _, hdomH, _, _, _, _,
    _, _, _, _, hobjWf, _, hmZ⟩
  obtain ⟨mEd1, mFfr, huEF, hdEF, hEd1m, hFfrm⟩ := sep_iff.mp hRestZ
  have hEdSp : ∃ Fsl, (lkEnvFullMem envRaw ed1.es ed1.cap ed1.len ed1.tombs ed1.qi ed1.tl ed1.ver
      0#64 ed1.upGen ⋆ (if ed1.cap = 0#64 then emp else lkEnvSlots ed1.es ed1.slots) ⋆ Fsl) mEd1 ∧
      ed1.slots.length = ed1.cap.toNat ∧
      (ed1.cap ≠ 0#64 → ed1.es ≠ 0#64 ∧ (ed1.cap &&& (ed1.cap - 1#64)) = 0#64 ∧
        ed1.cap.toNat < 2 ^ 59) ∧
      (∀ ent ∈ ed1.slots, (ent.state &&& 3#64) = 1#64 → ∃ nm, LiveNameIn H1 ent.name nm) := by
    unfold LkDecodeEnvData.mem at hEd1m; by_cases hes : ed1.es = 0#64
    · rw [ite_eq_left hes] at hEd1m; have h0 := hEnv1.1.2.1 hes
      refine ⟨emp, by
        rw [h0.1] at hEd1m; rw [h0.1, ite_eq_left rfl, sep_emp, sep_emp, hes]; exact hEd1m.2.2,
        by rw [h0.1, h0.2.2.2.1]; rfl, fun hc => absurd h0.1 hc,
        fun _ hm => by rw [h0.2.2.2.1] at hm; cases hm⟩
    · rw [ite_eq_right hes] at hEd1m; have h1e := hEnv1.1.2.2 hes
      rw [h1e.2.2.2.2.2.1] at hEd1m
      have hcne : ed1.cap ≠ 0#64 := fun hc0 => by have := h1e.1; rw [hc0] at this; simp at this
      refine ⟨lkDecodeModel.rawSlack ed1.es (ed1.cap.toNat * 32) (allocCap (ed1.cap.toNat * 32)),
        by rw [ite_eq_right hcne]; fperm hEd1m.2.2, h1e.2.2.2.2.2.2.1,
        fun _ => ⟨hes, h1e.2.1, h1e.2.2.1⟩,
        fun ent hent hu => let ⟨nm, _, hnm, _⟩ := h1e.2.2.2.2.2.2.2.2.2.2.1 ent hent hu; ⟨nm, hnm⟩⟩
  obtain ⟨Fsl, hmEd1, hsl1, hcp1, hks1⟩ := hEdSp
  have hm1Pack : (MultiHeapInv rt regs0 live0 ⋆
      (lkEnvFullMem envRaw ed1.es ed1.cap ed1.len ed1.tombs ed1.qi ed1.tl ed1.ver 0#64 ed1.upGen ⋆
       (if ed1.cap = 0#64 then emp else lkEnvSlots ed1.es ed1.slots)) ⋆
      (lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H1 addrsH ⋆ lkDelStackMem rm0 [] dsRest dsCapBytes ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ Fsl ⋆ Eq mFfr)) m1 := by
    have h0 := sep_iff.mpr ⟨mZ, mRestZ, huZ, hdZ, hmZ,
      sep_iff.mpr ⟨mEd1, mFfr, huEF, hdEF, hmEd1, rfl⟩⟩
    fperm h0
  obtain ⟨mA1, mR, huR, hdR, hA1, hRm⟩ := sep_iff.mp (by fperm hm1Pack :
    ((MultiHeapInv rt regs0 live0 ⋆
      (lkEnvFullMem envRaw ed1.es ed1.cap ed1.len ed1.tombs ed1.qi ed1.tl ed1.ver 0#64 ed1.upGen ⋆
       (if ed1.cap = 0#64 then emp else lkEnvSlots ed1.es ed1.slots))) ⋆
     (lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H1 addrsH ⋆ lkDelStackMem rm0 [] dsRest dsCapBytes ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ Fsl ⋆ Eq mFfr)) m1)
  have hVer1Eq : ed1.ver = ver' := Option.some.inj
    ((loadVal_cell64 (by unfold lkEnvFullMem lkEnvStructMem at hm1Pack; fperm hm1Pack)).symm.trans
      (loadVal_cell64 hRv))
  refine ⟨hrtNe, hEnv1.1.1, H1, ci, ed1.es, ed1.cap, ed1.len, ed1.tombs, ed1.ver, ed1.upGen,
    ed1.qi, ed1.tl, ed1.slots, regs0, live0, mR, hInv1, hci1, hsl1, hcp1, hks1,
    by have t := sep_iff.mpr ⟨mA1, mR, huR, hdR, hA1, rfl⟩; fperm t,
    fun rc2 regs' sl' m2 _ _ hm2 => ?_⟩
  dsimp only; intro _
  have hm2Full : (MultiHeapInv rt regs' live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H1 addrsH ⋆
      lkEnvFullMem envRaw ed1.es ed1.cap ed1.len ed1.tombs ed1.qi ed1.tl ed1.ver 0#64 ed1.upGen ⋆
      Eq mFfr ⋆ (if ed1.cap = 0#64 then emp else lkEnvSlots ed1.es sl') ⋆
      lkDelStackMem rm0 [] dsRest dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ Fsl) m2 := by
    have t := sep_mono (P := Eq mR) (fun _ he => he ▸ hRm) (by fperm hm2); fperm t
  have hInv2 : LkLiveHeapInv rt H1 m2 :=
    ⟨_, sep_mono (P := MultiHeapInv rt regs' live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H1 addrsH)
      (P' := LkLiveHeapInvCore rt H1)
      (fun _ hx => ⟨regs', live0, rm0, addrsH, hndH, hdomH, fun p o hp => by
        have hw := hobjWf p o (Or.inl hp)
        exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
          hI1.1.2.2.2.2.2.1 p o hp, hw.2.2.2.2.2.2⟩, hx⟩) (by fperm hm2Full)⟩
  have hm2Ffr : ∃ Rf, (F_fr ⋆ Rf) m2 := by
    have t := sep_mono (P := Eq mFfr) (fun _ he => he ▸ hFfrm) (by fperm hm2Full)
    exact ⟨_, by fperm t⟩
  obtain ⟨Rf2, hm2Ffr⟩ := hm2Ffr
  have hm2Td : ∃ Rtd, (cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed.ver) ⋆ Rtd) m2 := by
    rw [← hVerTd]; dsimp only [F_fr] at hm2Ffr; unfold LkDecodeTcStateData.mem at hm2Ffr
    exact ⟨_, by fperm hm2Ffr⟩
  have hm2Mv : ∃ Rmv, (mvTc.mem (H1, ext1) blk rt 0#64 mvEnv ⋆ Rmv) m2 := by
    dsimp only [F_fr] at hm2Ffr
    have t := sep_mono (P := Eq mH) (fun _ he => he ▸ hmH1) (by fperm hm2Ffr)
    exact ⟨_, by fperm t⟩
  exact ⟨⟨ed1.ver, _, by unfold lkEnvFullMem lkEnvStructMem at hm2Full; fperm hm2Full,
      hVer1Eq ▸ hBump⟩,
    hm2Td,
    let ⟨Rmv2, hRmv2⟩ := hm2Mv
    ⟨H1, ext1, mvEnv, mvTc, Rmv2, hInv2, hMvTc1, hRmv2, hMvS1⟩⟩

private theorem ws_addDecl_quot_reject (ro : RoState) (Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI declPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv} {H1 : LkHeapMap} {ext : AllocMap}
    {ex hBag rest : Bag} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {m3 : Mem 64}
    (hwf : WFStd3CastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False))
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hal : EnvFreshAligned lkenv env) (hLeEmp : Spec.VEnv.empty.LE env)
    (hNoEq : lkenv.find? (lkStrName1 "Eq") = none ∧ lkenv.quotInit = false)
    (hRef : LkEnvDataReflectsLkEnv H1 ed lkenv)
    (hDecl : LiveDeclIn H1 declPtr .quotDecl)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H1 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H1 ent.cinfo ci)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H1 ext ex hBag ed td 0#32 0#32 m3)
    {P : Post [i32]} :
    foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envRaw, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 => rc = 0#32 → P (rc, ()) m4) (fun _ _ _ _ => False) := by
  have hqPtr : declPtr = 9#64 := hDecl; subst hqPtr
  rcases hRun with ⟨hrtNe, _, _, _, hEnv, hTc, hInv, mH, _, hSp, hm⟩
  let F_ctx : Mem 64 → Prop :=
    td.mem (H1, ext) stRaw rt 0#64 envRaw ⋆ Eq mH ⋆
    lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
    lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_out
  have hSpQ := gfNi_run_envExtSplit (rt := rt) (hooks := blk + 400#64) (pChk := pChk) (pES := pES)
    (pIP := pIP) (pDE := pDE) (pAI := pAI) (le := 0#32) (errSlot := 0#32) hTc.1 hSp
  have hV2Full : v2HeapInv H1 (bagAdd ed.bag (bagAdd ex (bagAdd td.bag (bagAdd hBag rest)))) :=
    v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv
  obtain ⟨F_c1, hCore1⟩ := gfNi_twoZone_to_sfEnvLiveCore (F := F_ctx) hEnv hV2Full hQi hTl hSnd0
    hCmp0 (by dsimp only [F_ctx]; fperm hm)
  have hLoopH1 : SfDeclLoopInvCastB rt envRaw budSub bud (fun _ _ _ _ _ _ => False) lkenv env
      H1 m3 :=
    gfa_sfEnvLiveCore_to_loopInv hwf htr hal hLeEmp hCore1
  let S_q : Spec [i64, i64, i64] [i32] := fun xs mx Px _ =>
    xs = (rt, 0#64, envRaw, ()) ∧ mx = m3 ∧
    ∀ (rc : BitVec 32) m'', (rc = 0#32 → ∃ lkenv', lkEnvAddQuotPure lkenv = .ok lkenv') →
      Px (rc, ()) m''
  have hSqM : SpecMono S_q := fun _ _ _ _ _ _ ⟨h1, h2, hk⟩ hi =>
    ⟨h1, h2, fun rc m'' hr => hi _ _ (hk rc m'' hr)⟩
  have hSqL1 : (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has "lk_env_add_quot" S_q := by
    rintro _ _ Px Xx ⟨rfl, rfl, hk⟩
    have hCall := sfV2Align_envAddQuot_sound_uncond RoState.empty hnd hrtNe hEnv hRef hV2Full
      hSpQ hLoopH1 (by fperm hm)
      fun rc _ _ _ m4 _ _ _ _ _ _ hOk _ => hk rc m4 fun hrc0 =>
        let ⟨lkenv', _, hPure, _⟩ := hOk hrc0; ⟨lkenv', hPure⟩
    have hXFree : EnvXFree (sfCanonΓL1 lkSfRtLiveMod RoState.empty) := by
      unfold sfCanonΓL1
      exact foldFnEnv_xFree RoState.empty sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) _
    exact hXFree _ _ _ _ _ _ _ Xx hCall
  refine ws_preDeclHooks_has_addDecl_quot ro Ψ_ad hxb hΨm hL1 hSqM hSqL1 _ m3 _
    (fun _ _ _ _ => False) ?_
  dsimp only [lkCWrapVoidSpec, lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec, lkCps]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨hEnv.1.1, by decide⟩⟩)]
  dsimp only [lkObjTagSpec]
  simp only [show isTaggedScalar 9#64 = true by decide, ↓reduceIte,
    show (lkUnbox 9#64).setWidth 32 = 4#32 by decide]
  refine ⟨rfl, rfl, fun rc m4 hRes => ?_⟩
  dsimp only [lkExpectOkRcSpec, lkCps]
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc]; intro h; exact absurd h hrc
  rw [ite_eq_right hrc]; have hrc0 : rc = 0#32 := Classical.not_not.mp hrc; subst hrc0
  intro _
  obtain ⟨lkenv', hqOk⟩ := hRes rfl
  unfold lkEnvAddQuotPure lkQuotCheckEqTypePure at hqOk
  simp only [hNoEq.1, hNoEq.2, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hqOk
  cases hqOk

private theorem ws_addDecl_ax
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL2Ok : wsL2Ok semL2 ro Ψ1b)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI declPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv} {av : LkAxiomVal}
    {H1 : LkHeapMap} {ext : AllocMap} {ex hBag rest : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {m3 : Mem 64}
    (h2step : minFloor + 2 * stepCost ≤ maxB)
    (hOpsAl : opsRaw.toNat % 8 = 0)
    (hRoMatch : lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hHkMv : wsHkMvOk ro rt blk HookInv)
    (hHkM : ∀ {HA HB extA hB mH},
      LkHeapLeOn (HeapReach HA (rcSupp hB)) HA HB →
      HookInv (HA, extA) hB mH → HookInv (HB, extA) hB mH)
    (hSafeChk : wsSafeChkTy Ψ_ad rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv F_out)
    (hSafeES : wsSafeESTy Ψ_ad rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv F_out)
    (hwf : WFStd3CastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False))
    (hEnvInv : v2Part2EnvInv budSub bud lkenv env)
    (hBud : SfBudAll3ArityOk bud env) (hBudDe : SfBudAll3DefEqOk bud env)
    (hQUv : SfQuotUvarsOk env) (hNoSh : v2TcEnvNoKernelHookShadow lkenv env)
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hal : EnvFreshAligned lkenv env) (hGate : LkDeclStd3GateOk H1 ed (.axDecl av))
    (hRef : LkEnvDataReflectsLkEnv H1 ed lkenv) (hDecl : LiveDeclIn H1 declPtr (.axDecl av))
    (hRootD : 0 < rest declPtr)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H1 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H1 ent.cinfo ci)
    (hTdStale : v2TdClearedOrStale envRaw ed td)
    (hMvStale : v2MvBlkCacheClearedOrStale envRaw blk rt ed H1 ext m3)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H1 ext ex hBag ed td 0#32 0#32 m3)
    (hTc4 : v2Tc4CastBEntrySoundLe ro
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns))) :
    foldFnEnv ro (fun p a b x mx Qx Xx => mx.inter ro.mem = ∅ → Ψ_ad p a b x mx Qx Xx)
      Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envRaw, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 => rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
          (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' (fun _ _ _ _ _ _ => False) ∧
          v2Part2EnvInv budSub' bud' lkenv' env' ∧
          SfBudAll3ArityOk bud' env' ∧ SfBudAll3DefEqOk bud' env' ∧ SfQuotUvarsOk env' ∧
          v2TcEnvNoKernelHookShadow lkenv' env' ∧ v2TcLkEnvNonIndBound8 lkenv' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' (fun _ _ _ _ _ _ => False) lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
          LkEnvContainsDecl lkenv' (.axDecl av) ∧ VEnvContainsDecl env' (.axDecl av) ∧
          (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4 ∧
          v2TcTriadDeclCacheHandoff rt blk envRaw stRaw lkenv env ed (.axDecl av) m4)
      (fun _ _ _ _ => False) := by
  let addrs : LkTcCallbackAddrs :=
    ⟨pChk, pES, pIP, pDE, pAI, ctxRaw, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩
  have hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  let Roots : BitVec 64 → Prop := Eq declPtr
  have hRootsSub : ∀ q, Roots q → 0 < rest q := fun q hq => hq ▸ hRootD
  have hInv1 := gfNi_run_liveHeapInv hRun
  refine v2PreDeclHooks_has_addDecl_real ro
    (fun p a b x mx Qx Xx => mx.inter ro.mem = ∅ → Ψ_ad p a b x mx Qx Xx) hxb
    (fun p a b x mx Q1 Q2 h hi hd => hΨm p a b x mx Q1 Q2 (h hd) hi) hL1
    (S_quot := fun _ _ _ _ => False) (fun _ _ _ _ _ _ h _ => False.elim h)
    (fun _ _ _ _ h => False.elim h) _ m3 _ (fun _ _ _ _ => False) ?_
  rcases hDecl with ⟨vp, hc0, cvp, hc1, hcv⟩
  dsimp only [lkCWrapVoidSpec]; refine tc_spec_to_lkCps ?_
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.2.1.1.1, hc0.1⟩⟩)]
  refine tc_spec_to_lkCps (v2NonInd_liveCtor_objTag hInv1 hc0 (by decide) ?_)
  simp only [show (0#32 : BitVec 32) ≠ 4#32 by decide, hc0.2.1, Bool.false_eq_true, ↓reduceIte]
  refine tc_spec_to_lkCps ?_; dsimp only [sfLeanAddAxiomGenRealSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.2.1.1.1,
    not_or.mpr ⟨hc0.1, by rw [hc0.2.1]; decide⟩⟩⟩)]
  refine tc_spec_to_lkCps (v2NonInd_liveCtor_objTag hInv1 hc0 (by decide) ?_)
  rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
  refine tc_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hInv1 hc0 0 (by simp) ?_)
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  refine tc_spec_to_lkCps (v2NonInd_liveCtor_ctorGet0 hInv1 hc1 ?_)
  refine tc_spec_to_lkCps (v2NonInd_liveCtor_scalarU8 hInv1 hc1 ?_)
  rw [hGate.1.1]; simp only [Bool.false_eq_true, ↓reduceIte,
    show ((0 : UInt8).toBitVec.setWidth 32) = 0#32 by decide]
  have hRvp : HeapReach H1 (fun q => 0 < rest q) vp :=
    TwoZoneReach.step (TwoZoneReach.root hRootD) (Or.inl ⟨0, [vp], [], hc0, List.mem_cons_self⟩)
  have hRcv : HeapReach H1 (fun q => 0 < rest q) cvp :=
    TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp], _, hc1, List.mem_cons_self⟩)
  have hRcvR : HeapReach H1 Roots cvp :=
    TwoZoneReach.step (TwoZoneReach.step (TwoZoneReach.root rfl)
      (Or.inl ⟨0, [vp], [], hc0, List.mem_cons_self⟩))
      (Or.inl ⟨0, [cvp], _, hc1, List.mem_cons_self⟩)
  refine tc_expVoid_enter (v2Part2_checkConstantVal_sound api ro Ψ_tc Ψ1b Ψ_ad hnd hΨm hΨA
    hL2Ok.1 hL2Ok.2 h2step hRoMatch hΨAd hHkMv hHkM hSafeChk hSafeES hRun.2.2.1 hOpsAl hAddrs
    hRootsSub hwf hEnvInv hBud hBudDe hal hNoSh hLkNi hRef hQi hTl hSnd0 hCmp0
    (fun _ _ _ => v2Part2_tdClearedOrStale_to_cacheSoundB hRun.2.2.2.2.1.1.1
      hRun.2.2.2.2.2.1.1 hTdStale)
    (fun _ _ _ => v2MvBlkCacheClearedOrStale_to_at (R := emp) (by rw [sep_emp]) hMvStale) hTc4
    (tc_bound8Expr_of_canonStd3Ax hGate) hcv hRcvR hRcv hRun (fun e _ he h0 => absurd h0 he)
    fun H5 ext5 ex5 hBag5 ed5 td5 err5 m5 ty' u hEd5 hle5 hRun5 hVer5 _ hMvC5 hFresh hNd hLcTy
      htrTy hcbTy hwfTy huseTy hHasTy => ?_)
  simp only [Bool.true_eq_false, ↓reduceIte]
  have hDown := hEnvInv.2.2.2.2.2.2.1
  have hNi := hEnvInv.2.2.2.2.2.1
  have hHasTy3 : ∀ us, us.length = av.toConstantVal.levelParams.length → tcOkVal3 us →
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
        av.toConstantVal.levelParams.length (fun i => us.getD i 0) [] ty' (.sort u) :=
    tcOkValPos3_down_castB hDown fun us hus hok => (hHasTy us hus hok).2
  have hTy0 : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      av.toConstantVal.levelParams.length (fun _ => 0) [] ty' (.sort u) := by
    have h := hHasTy3 (List.replicate av.toConstantVal.levelParams.length 0) (by simp)
      (fun x hx => by have := List.eq_of_mem_replicate hx; omega)
    have hEqFn : (fun i => (List.replicate av.toConstantVal.levelParams.length 0).getD i 0) =
        fun _ => 0 := by funext i; simp [List.getD, List.getElem?_replicate]; split <;> rfl
    rwa [hEqFn] at h
  have hTrTyCB := v2Part2_tcOkValPos3_down_trExprCastB hDown hLkNi hcbTy
  have hTySortB := v2Part2_tcOkValPos3_down_hasTypeB_sort hNi hDown
    (fun us hus hok => ⟨u, (hHasTy us hus hok).1, (hHasTy us hus hok).2⟩)
  have hleR5 : LkHeapLeOn (HeapReach H1 (fun q => 0 < rest q)) H1 H5 :=
    hle5.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
  have hci0 : LiveCInfoIn H1 declPtr (.axInfo av) := ⟨vp, hc0, cvp, hc1, hcv⟩
  have hci5 : LiveCInfoIn H5 declPtr (.axInfo av) :=
    liveCInfoIn_mono_on hleR5 (heapClosed_reach _ _) (TwoZoneReach.root hRootD) hci0
  have hQi5 : ((ed5.qi &&& 1#32) != 0#32) = lkenv.quotInit := by rw [hEd5.2.2.2.2.2]; exact hQi
  have hTl5 : ed5.tl.toNat = lkenv.trustLevel := by rw [hEd5.2.2.2.1]; exact hTl
  obtain ⟨us0, hus0, hok0⟩ := tcOkValPos3_nonEmpty av.toConstantVal.levelParams
  refine tc_spec_to_lkCps (v2NonInd_storeConst0_walk_wf (ci := .axInfo av) (Roots := Roots)
    (ws_kmf_nil rt) hci0 rfl
    (ws_wf_km_map (fun _ _ _ h => nomatch h)
      (gfNi_run_to_wf hAddrs hRootsSub hle5 hEd5.2.2.1 hQi5 hTl5 hSnd0 hCmp0 hRun5))
    hFresh (fun e _ he _ h0 => absurd h0 he)
    (fun lkenv' m4 hDen' hAdd hHo _ => by
      have hPolAx := sfV2Capstone_ax_policy_of_gate_and_type hEnvInv.1.1 hGate hRef htrTy hTy0
      have hneEqAx : av.toConstantVal.name ≠ lkStrName1 "Eq" := fun heq => by
        have hs3 := hPolAx.2 ty' htrTy; simp only [VDecl.IsStd3Safe] at hs3
        rw [heq, lkNameToVName_lkStrName1] at hs3
        rcases hs3 with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
        · simp [vNamePropext, VName.mkStr1] at h1
          exact absurd (String.toUTF8_toList_inj h1) (by decide)
        · simp [vNameQuotSound, VName.mkStr1, VName.mkStr2] at h1
        · simp [vNameClassicalChoice, VName.mkStr1, VName.mkStr2] at h1
      obtain ⟨bS', b', le', e', H4', F4', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
        h13⟩ := v2Part2_addConst_fullCic_step (ci := .axInfo av) hwf hEnvInv hBud hBudDe hQUv
        hNoSh hLkNi hal hGate hRef hFresh hAdd (ws_wf_km_map (fun _ _ => trivial) hDen')
        (Or.inl ⟨av, ty', rfl, rfl, hNd, hLcTy, htrTy, hTrTyCB, hwfTy, huseTy, hTySortB, hPolAx⟩)
      obtain ⟨H4d, F4d, hCore4d⟩ := ws_den_to_sfEnvLiveCore hDen'
      exact ⟨bS', b', le', e', H4', F4', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
        ws_handoff_of_edEq hEd5.2.2.2.2.1 (fun h => by cases h) (hHo rfl)
          (ws_addConst_pres_noEq_qi hAdd hneEqAx) hCore4d⟩)
    (ws_storeConst0_ver_and_frame_pres hHkMv (fun _ h => by cases h) hci5 (TwoZoneReach.root hRootD)
      hVer5 (hMvC5 us0 hus0 hok0) hRun5))

private theorem ws_addDecl_defn
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL2Ok : wsL2Ok semL2 ro Ψ1b)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI declPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv} {dv : LkDefinitionVal}
    {H1 : LkHeapMap} {ext : AllocMap} {ex hBag rest : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {m3 : Mem 64}
    (h2step : minFloor + 2 * stepCost ≤ maxB)
    (hOpsAl : opsRaw.toNat % 8 = 0)
    (hRoMatch : lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hHkMv : wsHkMvOk ro rt blk HookInv)
    (hHkM : ∀ {HA HB extA hB mH},
      LkHeapLeOn (HeapReach HA (rcSupp hB)) HA HB →
      HookInv (HA, extA) hB mH → HookInv (HB, extA) hB mH)
    (hSafeChk : wsSafeChkTy Ψ_ad rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv F_out)
    (hSafeES : wsSafeESTy Ψ_ad rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv F_out)
    (hSafeDE : wsSafeDETy Ψ_ad rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv F_out)
    (hNmSh : tcNameNoKernelHookShadow dv.toConstantVal.name = true)
    (hTyB8 : tcBound8Expr dv.toConstantVal.type = true) (hValB8 : tcBound8Expr dv.value = true)
    (hwf : WFStd3CastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False))
    (hEnvInv : v2Part2EnvInv budSub bud lkenv env)
    (hBud : SfBudAll3ArityOk bud env) (hBudDe : SfBudAll3DefEqOk bud env)
    (hQUv : SfQuotUvarsOk env) (hNoSh : v2TcEnvNoKernelHookShadow lkenv env)
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hal : EnvFreshAligned lkenv env) (hGate : LkDeclStd3GateOk H1 ed (.defnDecl dv))
    (hRef : LkEnvDataReflectsLkEnv H1 ed lkenv) (hDecl : LiveDeclIn H1 declPtr (.defnDecl dv))
    (hRootD : 0 < rest declPtr)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H1 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H1 ent.cinfo ci)
    (hTdStale : v2TdClearedOrStale envRaw ed td)
    (hMvStale : v2MvBlkCacheClearedOrStale envRaw blk rt ed H1 ext m3)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H1 ext ex hBag ed td 0#32 0#32 m3)
    (hTc4 : v2Tc4CastBEntrySoundLe ro
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns))) :
    foldFnEnv ro (fun p a b x mx Qx Xx => mx.inter ro.mem = ∅ → Ψ_ad p a b x mx Qx Xx)
      Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envRaw, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 => rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
          (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' (fun _ _ _ _ _ _ => False) ∧
          v2Part2EnvInv budSub' bud' lkenv' env' ∧
          SfBudAll3ArityOk bud' env' ∧ SfBudAll3DefEqOk bud' env' ∧ SfQuotUvarsOk env' ∧
          v2TcEnvNoKernelHookShadow lkenv' env' ∧ v2TcLkEnvNonIndBound8 lkenv' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' (fun _ _ _ _ _ _ => False) lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
          LkEnvContainsDecl lkenv' (.defnDecl dv) ∧ VEnvContainsDecl env' (.defnDecl dv) ∧
          (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4 ∧
          v2TcTriadDeclCacheHandoff rt blk envRaw stRaw lkenv env ed (.defnDecl dv) m4)
      (fun _ _ _ _ => False) := by
  let addrs : LkTcCallbackAddrs :=
    ⟨pChk, pES, pIP, pDE, pAI, ctxRaw, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩
  have hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  let Roots : BitVec 64 → Prop := Eq declPtr
  have hRootsSub : ∀ q, Roots q → 0 < rest q := fun q hq => hq ▸ hRootD
  have hInv1 := gfNi_run_liveHeapInv hRun
  refine v2PreDeclHooks_has_addDecl_real ro
    (fun p a b x mx Qx Xx => mx.inter ro.mem = ∅ → Ψ_ad p a b x mx Qx Xx) hxb
    (fun p a b x mx Q1 Q2 h hi hd => hΨm p a b x mx Q1 Q2 (h hd) hi) hL1
    (S_quot := fun _ _ _ _ => False) (fun _ _ _ _ _ _ h _ => False.elim h)
    (fun _ _ _ _ h => False.elim h) _ m3 _ (fun _ _ _ _ => False) ?_
  rcases hDecl with ⟨vp, hc0, cvp, valp, hp, ap, hc1, hcv, hval, hhints, hall⟩
  dsimp only [lkCWrapVoidSpec]; refine tc_spec_to_lkCps ?_
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.2.1.1.1, hc0.1⟩⟩)]
  refine tc_spec_to_lkCps (v2NonInd_liveCtor_objTag hInv1 hc0 (by decide) ?_)
  simp only [show (1#32 : BitVec 32) ≠ 4#32 by decide, show (1#32 : BitVec 32) ≠ 0#32 by decide,
    hc0.2.1, Bool.false_eq_true, ↓reduceIte]
  refine tc_spec_to_lkCps ?_; dsimp only [sfLeanAddDefnGenRealSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.2.1.1.1,
    not_or.mpr ⟨hc0.1, by rw [hc0.2.1]; decide⟩⟩⟩)]
  refine tc_spec_to_lkCps (v2NonInd_liveCtor_objTag hInv1 hc0 (by decide) ?_)
  rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) ≠ 1#32)]
  refine tc_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hInv1 hc0 0 (by simp) ?_)
  refine tc_spec_to_lkCps (v2NonInd_liveCtor_ctorGet0 hInv1 hc1 ?_)
  refine tc_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hInv1 hc1 1 (by simp) ?_)
  refine tc_spec_to_lkCps (v2NonInd_liveCtor_scalarU8 hInv1 hc1 ?_)
  rw [hGate.1]; dsimp only
  rw [ite_eq_right (by decide :
    ¬ BitVec.setWidth 32 LkDefSafety.safeDef.toU8.toNat.toUInt8.toBitVec = 0#32),
    ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  have hRvp : HeapReach H1 (fun q => 0 < rest q) vp :=
    TwoZoneReach.step (TwoZoneReach.root hRootD) (Or.inl ⟨1, [vp], [], hc0, List.mem_cons_self⟩)
  have hRcv : HeapReach H1 (fun q => 0 < rest q) cvp :=
    TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, hp, ap], _, hc1, List.mem_cons_self⟩)
  have hRval : HeapReach H1 (fun q => 0 < rest q) valp :=
    TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, hp, ap], _, hc1,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have hRcvR : HeapReach H1 Roots cvp :=
    TwoZoneReach.step (TwoZoneReach.step (TwoZoneReach.root rfl)
      (Or.inl ⟨1, [vp], [], hc0, List.mem_cons_self⟩))
      (Or.inl ⟨0, [cvp, valp, hp, ap], _, hc1, List.mem_cons_self⟩)
  refine tc_expVoid_enter (v2Part2_checkConstantVal_sound api ro Ψ_tc Ψ1b Ψ_ad hnd hΨm hΨA
    hL2Ok.1 hL2Ok.2 h2step hRoMatch (fun h => hΨAd (h.imp id Or.inl)) hHkMv hHkM hSafeChk hSafeES
    hRun.2.2.1 hOpsAl hAddrs hRootsSub hwf hEnvInv hBud hBudDe hal hNoSh hLkNi hRef hQi hTl hSnd0
    hCmp0
    (fun _ _ _ => v2Part2_tdClearedOrStale_to_cacheSoundB hRun.2.2.2.2.1.1.1
      hRun.2.2.2.2.2.1.1 hTdStale)
    (fun _ _ _ => v2MvBlkCacheClearedOrStale_to_at (R := emp) (by rw [sep_emp]) hMvStale) hTc4
    hTyB8 hcv hRcvR hRcv hRun (fun e _ he h0 => absurd h0 he)
    fun H5 ext5 ex5 hBag5 ed5 td5 err5 m5 ty' u hEd5 hle5 hRun5 _ hTdC5 hMvC5 hFresh hNd hLcTy
      htrTy hcbTy hwfTy huseTy hHasTy => ?_)
  simp only [Bool.true_eq_false, ↓reduceIte]
  have hleR5 : LkHeapLeOn (HeapReach H1 (fun q => 0 < rest q)) H1 H5 :=
    hle5.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
  have hcv5 := liveCValIn_mono_on hleR5 (heapClosed_reach _ _) hRcv hcv
  have hval5 := liveExprIn_mono_on hleR5 (heapClosed_reach _ _) hRval hval
  have hRcv5 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR5
    (fun _ hq => TwoZoneReach.root hq) cvp hRcv
  have hRval5 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR5
    (fun _ hq => TwoZoneReach.root hq) valp hRval
  have ⟨hRef5, hQi5, hTl5, hSnd5, hCmp5⟩ := gfNi_ed_reflect_mono hRun5.2.2.2.2.2.2.1.1.1 hEd5
    hle5 hRef hQi hTl hSnd0 hCmp0
  refine tc_expVoid_enter (v2Part2_checkValHasType_sound api ro Ψ_tc Ψ1b Ψ_ad hnd hΨm hΨA
    hL2Ok.1 hL2Ok.2 h2step hRoMatch (fun h => hΨAd (h.imp id Or.inr)) hHkMv hHkM hSafeChk hSafeDE
    hRun.2.2.1 hwf hEnvInv hBud hBudDe hal hNoSh hLkNi hRef5 hQi5 hTl5 hSnd5 hCmp5 hTdC5 hMvC5
    hNd hTyB8 hValB8 hLcTy htrTy hcbTy hHasTy hTc4 hcv5 hRcv5 hval5 hRval5 hRun5
    (fun e _ he h0 => absurd h0 he)
    fun H6 ext6 ex6 hBag6 ed6 td6 err6 m6 val' hEd6 hle6 hRun6 hVer6 _ hMvC6 hLcVal htrVal
      hcbVal hwfVal huseVal hHasValPos => ?_)
  simp only [Bool.true_eq_false, ↓reduceIte]
  have hDown := hEnvInv.2.2.2.2.2.2.1
  have hNi := hEnvInv.2.2.2.2.2.1
  have hTrTyCB := v2Part2_tcOkValPos3_down_trExprCastB hDown hLkNi hcbTy
  have hTrValCB := v2Part2_tcOkValPos3_down_trExprCastB hDown hLkNi hcbVal
  have hHasVal3 := tcOkValPos3_down_castB hDown hHasValPos
  have hHasValB := v2Part2_tcOkValPos3_down_hasTypeB hNi hDown
    (fun us hus hok => ⟨u, (hHasTy us hus hok).1, (hHasTy us hus hok).2⟩) hHasValPos
  have hTySortB := v2Part2_tcOkValPos3_down_hasTypeB_sort hNi hDown
    (fun us hus hok => ⟨u, (hHasTy us hus hok).1, (hHasTy us hus hok).2⟩)
  have hEd56 : ed6.bag = ed.bag ∧ ed6.es = ed.es ∧ ed6.slots = ed.slots ∧ ed6.tl = ed.tl ∧
      ed6.ver = ed.ver ∧ (ed6.qi &&& 1#32) = (ed.qi &&& 1#32) :=
    ⟨hEd6.1.trans hEd5.1, hEd6.2.1.trans hEd5.2.1, hEd6.2.2.1.trans hEd5.2.2.1,
     hEd6.2.2.2.1.trans hEd5.2.2.2.1, hEd6.2.2.2.2.1.trans hEd5.2.2.2.2.1,
     hEd6.2.2.2.2.2.trans hEd5.2.2.2.2.2⟩
  have hle06 := gfNi_le_trans hle5 (hEd5.1 ▸ hle6)
  have hleR6 : LkHeapLeOn (HeapReach H1 (fun q => 0 < rest q)) H1 H6 :=
    hle06.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
  have hci0 : LiveCInfoIn H1 declPtr (.defnInfo dv) :=
    ⟨vp, hc0, cvp, valp, hp, ap, hc1, hcv, hval, hhints, hall⟩
  have hci6 : LiveCInfoIn H6 declPtr (.defnInfo dv) :=
    liveCInfoIn_mono_on hleR6 (heapClosed_reach _ _) (TwoZoneReach.root hRootD) hci0
  have hQi6 : ((ed6.qi &&& 1#32) != 0#32) = lkenv.quotInit := by rw [hEd56.2.2.2.2.2]; exact hQi
  have hTl6 : ed6.tl.toNat = lkenv.trustLevel := by rw [hEd56.2.2.2.1]; exact hTl
  obtain ⟨us0, hus0, hok0⟩ := tcOkValPos3_nonEmpty dv.toConstantVal.levelParams
  refine tc_spec_to_lkCps (v2NonInd_storeConst0_walk_wf (ci := .defnInfo dv) (Roots := Roots)
    (ws_kmf_nil rt) hci0 rfl
    (ws_wf_km_map (fun _ _ _ h => nomatch h)
      (gfNi_run_to_wf hAddrs hRootsSub hle06 hEd56.2.2.1 hQi6 hTl6 hSnd0 hCmp0 hRun6))
    hFresh (fun e _ he _ h0 => absurd h0 he)
    (fun lkenv' m4 hDen' hAdd hHo _ => by
      obtain ⟨bS', b', le', e', H4', F4', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
        h13⟩ := v2Part2_addConst_fullCic_step (ci := .defnInfo dv) hwf hEnvInv hBud hBudDe hQUv
        hNoSh hLkNi hal hGate hRef hFresh hAdd (ws_wf_km_map (fun _ _ => trivial) hDen')
        (Or.inr (Or.inl ⟨dv, ty', val', rfl, rfl, hNmSh, hTyB8, hLcTy, hValB8, hLcVal, hNd, htrTy,
          htrVal, hTrTyCB, hTrValCB, hwfTy, hwfVal, huseTy, huseVal, hHasVal3, hHasValB,
          hTySortB⟩))
      obtain ⟨H4d, F4d, hCore4d⟩ := ws_den_to_sfEnvLiveCore hDen'
      exact ⟨bS', b', le', e', H4', F4', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
        ws_handoff_of_edEq hEd56.2.2.2.2.1 (fun h => by cases h) (hHo rfl)
          (ws_addConst_pres_noEq_qi hAdd hGate.2.2.1) hCore4d⟩)
    (ws_storeConst0_ver_and_frame_pres hHkMv (fun _ h => by cases h) hci6 (TwoZoneReach.root hRootD)
      hVer6 (hMvC6 us0 hus0 hok0) hRun6))

private theorem ws_addDecl_thm
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL2Ok : wsL2Ok semL2 ro Ψ1b)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI declPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv} {tv : LkTheoremVal}
    {H1 : LkHeapMap} {ext : AllocMap} {ex hBag rest : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {m3 : Mem 64}
    (h2step : minFloor + 2 * stepCost ≤ maxB)
    (hOpsAl : opsRaw.toNat % 8 = 0)
    (hRoMatch : lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hHkMv : wsHkMvOk ro rt blk HookInv)
    (hHkM : ∀ {HA HB extA hB mH},
      LkHeapLeOn (HeapReach HA (rcSupp hB)) HA HB →
      HookInv (HA, extA) hB mH → HookInv (HB, extA) hB mH)
    (hSafeChk : wsSafeChkTy Ψ_ad rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv F_out)
    (hSafeES : wsSafeESTy Ψ_ad rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv F_out)
    (hSafeIP : wsSafeIPTy Ψ_ad rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv F_out)
    (hSafeDE : wsSafeDETy Ψ_ad rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv F_out)
    (hNmSh : tcNameNoKernelHookShadow tv.toConstantVal.name = true)
    (hTyB8 : tcBound8Expr tv.toConstantVal.type = true) (hValB8 : tcBound8Expr tv.value = true)
    (hwf : WFStd3CastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False))
    (hEnvInv : v2Part2EnvInv budSub bud lkenv env)
    (hBud : SfBudAll3ArityOk bud env) (hBudDe : SfBudAll3DefEqOk bud env)
    (hQUv : SfQuotUvarsOk env) (hNoSh : v2TcEnvNoKernelHookShadow lkenv env)
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hal : EnvFreshAligned lkenv env) (hGate : LkDeclStd3GateOk H1 ed (.thmDecl tv))
    (hRef : LkEnvDataReflectsLkEnv H1 ed lkenv) (hDecl : LiveDeclIn H1 declPtr (.thmDecl tv))
    (hRootD : 0 < rest declPtr)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H1 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H1 ent.cinfo ci)
    (hTdStale : v2TdClearedOrStale envRaw ed td)
    (hMvStale : v2MvBlkCacheClearedOrStale envRaw blk rt ed H1 ext m3)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H1 ext ex hBag ed td 0#32 0#32 m3)
    (hTc4 : v2Tc4CastBEntrySoundLe ro
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns))) :
    foldFnEnv ro (fun p a b x mx Qx Xx => mx.inter ro.mem = ∅ → Ψ_ad p a b x mx Qx Xx)
      Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envRaw, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 => rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
          (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' (fun _ _ _ _ _ _ => False) ∧
          v2Part2EnvInv budSub' bud' lkenv' env' ∧
          SfBudAll3ArityOk bud' env' ∧ SfBudAll3DefEqOk bud' env' ∧ SfQuotUvarsOk env' ∧
          v2TcEnvNoKernelHookShadow lkenv' env' ∧ v2TcLkEnvNonIndBound8 lkenv' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' (fun _ _ _ _ _ _ => False) lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
          LkEnvContainsDecl lkenv' (.thmDecl tv) ∧ VEnvContainsDecl env' (.thmDecl tv) ∧
          (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4 ∧
          v2TcTriadDeclCacheHandoff rt blk envRaw stRaw lkenv env ed (.thmDecl tv) m4)
      (fun _ _ _ _ => False) := by
  have hmE := v2Part2EnvInv_tcCastMeta hwf hEnvInv
  let addrs : LkTcCallbackAddrs :=
    ⟨pChk, pES, pIP, pDE, pAI, ctxRaw, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩
  have hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  let Roots : BitVec 64 → Prop := Eq declPtr
  have hRootsSub : ∀ q, Roots q → 0 < rest q := fun q hq => hq ▸ hRootD
  have hInv1 := gfNi_run_liveHeapInv hRun
  refine v2PreDeclHooks_has_addDecl_real ro
    (fun p a b x mx Qx Xx => mx.inter ro.mem = ∅ → Ψ_ad p a b x mx Qx Xx) hxb
    (fun p a b x mx Q1 Q2 h hi hd => hΨm p a b x mx Q1 Q2 (h hd) hi) hL1
    (S_quot := fun _ _ _ _ => False) (fun _ _ _ _ _ _ h _ => False.elim h)
    (fun _ _ _ _ h => False.elim h) _ m3 _ (fun _ _ _ _ => False) ?_
  rcases hDecl with ⟨vp, hc0, cvp, valp, ap, hc1, hcv, hval, hall⟩
  obtain ⟨np0, lp0, tp0, hcvC0, _, _, hty0⟩ := hcv
  dsimp only [lkCWrapVoidSpec]; refine tc_spec_to_lkCps ?_
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.2.1.1.1, hc0.1⟩⟩)]
  refine tc_spec_to_lkCps (v2NonInd_liveCtor_objTag hInv1 hc0 (by decide) ?_)
  simp only [show (2#32 : BitVec 32) ≠ 4#32 by decide, show (2#32 : BitVec 32) ≠ 0#32 by decide,
    show (2#32 : BitVec 32) ≠ 1#32 by decide, hc0.2.1, Bool.false_eq_true, ↓reduceIte]
  refine tc_spec_to_lkCps ?_; dsimp only [sfLeanAddThmGenRealSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.2.1.1.1,
    not_or.mpr ⟨hc0.1, by rw [hc0.2.1]; decide⟩⟩⟩)]
  refine tc_spec_to_lkCps (v2NonInd_liveCtor_objTag hInv1 hc0 (by decide) ?_)
  rw [ite_eq_right (by decide : ¬ (2#32 : BitVec 32) ≠ 2#32)]
  refine tc_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hInv1 hc0 0 (by simp) ?_)
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32), ite_eq_right hRun.2.2.1]
  obtain ⟨Rops0, hmOps0, _⟩ := gfNi_run_ops_cells hRun
  refine ⟨pIP, _, by unfold lkAddDeclTcOpsMem at hmOps0; fperm hmOps0, ?_⟩
  by_cases hip0 : pIP = 0#64
  · rw [ite_eq_left hip0]; intro h0; cases h0
  rw [ite_eq_right hip0]
  refine tc_spec_to_lkCps (v2NonInd_liveCtor_ctorGet0 hInv1 hc1 ?_)
  refine tc_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hInv1 hcvC0 2 (by simp) ?_)
  refine tc_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hInv1 hc1 1 (by simp) ?_)
  have hRvp : HeapReach H1 (fun q => 0 < rest q) vp :=
    TwoZoneReach.step (TwoZoneReach.root hRootD) (Or.inl ⟨2, [vp], [], hc0, List.mem_cons_self⟩)
  have hRcv : HeapReach H1 (fun q => 0 < rest q) cvp :=
    TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, ap], [], hc1, List.mem_cons_self⟩)
  have hRval : HeapReach H1 (fun q => 0 < rest q) valp :=
    TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, ap], [], hc1,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have hRtp0 : HeapReach H1 (fun q => 0 < rest q) tp0 :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp0, tp0], [], hcvC0,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
  have hRcvR : HeapReach H1 Roots cvp :=
    TwoZoneReach.step (TwoZoneReach.step (TwoZoneReach.root rfl)
      (Or.inl ⟨2, [vp], [], hc0, List.mem_cons_self⟩))
      (Or.inl ⟨0, [cvp, valp, ap], [], hc1, List.mem_cons_self⟩)
  have hcv0 : tv.toConstantVal.Realizes H1 LkPersistMap.empty cvp :=
    ⟨np0, lp0, tp0, hcvC0, ‹_›, ‹_›, hty0⟩
  refine tc_expVoid_enter (v2Part2_checkConstantVal_sound api ro Ψ_tc Ψ1b Ψ_ad hnd hΨm hΨA
    hL2Ok.1 hL2Ok.2 h2step hRoMatch (fun h => hΨAd (h.imp id Or.inl)) hHkMv hHkM hSafeChk hSafeES
    hRun.2.2.1 hOpsAl hAddrs hRootsSub hwf hEnvInv hBud hBudDe hal hNoSh hLkNi hRef hQi hTl hSnd0
    hCmp0
    (fun _ _ _ => v2Part2_tdClearedOrStale_to_cacheSoundB hRun.2.2.2.2.1.1.1
      hRun.2.2.2.2.2.1.1 hTdStale)
    (fun _ _ _ => v2MvBlkCacheClearedOrStale_to_at (R := emp) (by rw [sep_emp]) hMvStale) hTc4
    hTyB8 hcv0 hRcvR hRcv hRun (fun e _ he h0 => absurd h0 he)
    fun H5 ext5 ex5 hBag5 ed5 td5 err5 m5 ty' u hEd5 hle5 hRun5 _ hTdC5 hMvC5 hFresh hNd hLcTy
      htrTy hcbTy hwfTy huseTy hHasTy => ?_)
  simp only [Bool.true_eq_false, ↓reduceIte]
  have hleR5 : LkHeapLeOn (HeapReach H1 (fun q => 0 < rest q)) H1 H5 :=
    hle5.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
  have hty5 := liveExprIn_mono_on hleR5 (heapClosed_reach _ _) hRtp0 hty0
  have hRtp5 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR5
    (fun _ hq => TwoZoneReach.root hq) tp0 hRtp0
  obtain ⟨Rops5, hmOps5, hSet5⟩ := tc_run_ops_cells_pres hHkMv hMvC5 hRun5
  refine tc_expBool_enter ⟨pIP, ctxRaw, err5, _,
    by unfold lkAddDeclTcOpsMem at hmOps5; fperm hmOps5, fun mw5 hmw5 => ?_⟩
  obtain ⟨hRun5w, hMvC5w⟩ := hSet5 mw5 0#32 (by unfold lkAddDeclTcOpsMem; fperm hmw5)
  have ⟨hRef5, hQi5, hTl5, hSnd5, hCmp5⟩ := gfNi_ed_reflect_mono hRun5w.2.2.2.2.2.2.1.1.1 hEd5
    hle5 hRef hQi hTl hSnd0 hCmp0
  intro hDisj5
  refine v2Part2_adIsProp_cic_sound api Ψ_tc Ψ1b ro Ψ_ad hΨm hΨA hL2Ok.1 hL2Ok.2 h2step hRoMatch
    (fun h => hΨAd (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) h) hHkMv
    (fun hCont => hSafeIP hty5 hRtp5 hRun5w hCont) hwf hEnvInv.1 hEnvInv.2.2.2.1
    hEnvInv.2.2.2.2.2.1 hEnvInv.2.2.2.2.2.2.1 hBud hBudDe hEnvInv.2.2.2.2.2.2.2.1
    hEnvInv.2.2.2.2.2.2.2.2.1 hal hEnvInv.2.2.2.2.2.1.2.1 hNoSh hLkNi
    hEnvInv.2.2.2.2.2.2.2.2.2 hmE hRef5 hQi5 hTl5 hSnd5 hCmp5 hTdC5 hMvC5w hTc4 hDisj5 hty5 hRtp5
    hTyB8 (tc_bound8Expr_noMData hTyB8) hLcTy hNd htrTy
    (fun us hus hok => ⟨u, hcbTy us hus hok, (hHasTy us hus hok).2⟩) hRun5w
    fun ipRes H5b ext5b ex5b hBag5b ed5b td5b err5b m5b hEd5b hle5b hRun5b hIpPost => ?_
  obtain ⟨Rops5b, hmOps5b, _⟩ := gfNi_run_ops_cells hRun5b
  refine ⟨err5b, _, by unfold lkAddDeclTcOpsMem at hmOps5b; fperm hmOps5b, ?_⟩
  by_cases herr5b : err5b ≠ 0#32
  · rw [ite_eq_left herr5b]; simp only [↓reduceIte]; intro h0; exact absurd h0 herr5b
  rw [ite_eq_right herr5b]; simp only [Bool.true_eq_false, ↓reduceIte]
  by_cases hip : ipRes ≠ 0#32
  · rw [decide_eq_true hip]; simp only [Bool.true_eq_false, ↓reduceIte]
    obtain ⟨_, hTdC5b, hMvC5b, _⟩ := hIpPost hip
    have hEd05b : ed5b.bag = ed.bag ∧ ed5b.es = ed.es ∧ ed5b.slots = ed.slots ∧
        ed5b.tl = ed.tl ∧ ed5b.ver = ed.ver ∧ (ed5b.qi &&& 1#32) = (ed.qi &&& 1#32) :=
      ⟨hEd5b.1.trans hEd5.1, hEd5b.2.1.trans hEd5.2.1, hEd5b.2.2.1.trans hEd5.2.2.1,
       hEd5b.2.2.2.1.trans hEd5.2.2.2.1, hEd5b.2.2.2.2.1.trans hEd5.2.2.2.2.1,
       hEd5b.2.2.2.2.2.trans hEd5.2.2.2.2.2⟩
    have hle05b : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed.bag rest))) H1 H5b :=
      gfNi_le_trans hle5 (hEd5.1 ▸ hle5b)
    have hleR5b : LkHeapLeOn (HeapReach H1 (fun q => 0 < rest q)) H1 H5b :=
      hle05b.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
    have hcv5b := liveCValIn_mono_on hleR5b (heapClosed_reach _ _) hRcv hcv0
    have hval5b := liveExprIn_mono_on hleR5b (heapClosed_reach _ _) hRval hval
    have hRcv5b := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR5b
      (fun _ hq => TwoZoneReach.root hq) cvp hRcv
    have hRval5b := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR5b
      (fun _ hq => TwoZoneReach.root hq) valp hRval
    have ⟨hRef5b, hQi5b, hTl5b, hSnd5b, hCmp5b⟩ := gfNi_ed_reflect_mono
      hRun5b.2.2.2.2.2.2.1.1.1 hEd05b hle05b hRef hQi hTl hSnd0 hCmp0
    refine tc_expVoid_enter (v2Part2_checkValHasType_sound api ro Ψ_tc Ψ1b Ψ_ad hnd hΨm hΨA
      hL2Ok.1 hL2Ok.2 h2step hRoMatch (fun h => hΨAd (h.imp id (fun h2 => Or.inr (Or.inr h2))))
      hHkMv hHkM hSafeChk hSafeDE hRun.2.2.1 hwf hEnvInv hBud hBudDe hal hNoSh hLkNi hRef5b hQi5b
      hTl5b hSnd5b hCmp5b hTdC5b hMvC5b hNd hTyB8 hValB8 hLcTy htrTy hcbTy hHasTy hTc4 hcv5b hRcv5b
      hval5b hRval5b hRun5b (fun e _ he h0 => absurd h0 he)
      fun H6 ext6 ex6 hBag6 ed6 td6 err6 m6 val' hEd6 hle6 hRun6 hVer6 _ hMvC6 hLcVal htrVal _
        hwfVal huseVal hHasValPos => ?_)
    simp only [Bool.true_eq_false, ↓reduceIte]
    have hDown := hEnvInv.2.2.2.2.2.2.1
    have hNi := hEnvInv.2.2.2.2.2.1
    have hTrTyCB := v2Part2_tcOkValPos3_down_trExprCastB hDown hLkNi hcbTy
    have hHasVal3 := tcOkValPos3_down_castB hDown hHasValPos
    have hTySortB := v2Part2_tcOkValPos3_down_hasTypeB_sort hNi hDown
      (fun us hus hok => ⟨u, (hHasTy us hus hok).1, (hHasTy us hus hok).2⟩)
    have hEd06 : ed6.bag = ed.bag ∧ ed6.es = ed.es ∧ ed6.slots = ed.slots ∧ ed6.tl = ed.tl ∧
        ed6.ver = ed.ver ∧ (ed6.qi &&& 1#32) = (ed.qi &&& 1#32) :=
      ⟨hEd6.1.trans hEd05b.1, hEd6.2.1.trans hEd05b.2.1, hEd6.2.2.1.trans hEd05b.2.2.1,
       hEd6.2.2.2.1.trans hEd05b.2.2.2.1, hEd6.2.2.2.2.1.trans hEd05b.2.2.2.2.1,
       hEd6.2.2.2.2.2.trans hEd05b.2.2.2.2.2⟩
    have hle06 := gfNi_le_trans hle05b (hEd05b.1 ▸ hle6)
    have hleR6 : LkHeapLeOn (HeapReach H1 (fun q => 0 < rest q)) H1 H6 :=
      hle06.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
    have hci0 : LiveCInfoIn H1 declPtr (.thmInfo tv) :=
      ⟨vp, hc0, cvp, valp, ap, hc1, hcv0, hval, hall⟩
    have hci6 : LiveCInfoIn H6 declPtr (.thmInfo tv) :=
      liveCInfoIn_mono_on hleR6 (heapClosed_reach _ _) (TwoZoneReach.root hRootD) hci0
    have hQi6 : ((ed6.qi &&& 1#32) != 0#32) = lkenv.quotInit := by
      rw [hEd06.2.2.2.2.2]; exact hQi
    have hTl6 : ed6.tl.toNat = lkenv.trustLevel := by rw [hEd06.2.2.2.1]; exact hTl
    obtain ⟨us0, hus0, hok0⟩ := tcOkValPos3_nonEmpty tv.toConstantVal.levelParams
    refine tc_spec_to_lkCps (v2NonInd_storeConst0_walk_wf (ci := .thmInfo tv) (Roots := Roots)
      (ws_kmf_nil rt) hci0 rfl
      (ws_wf_km_map (fun _ _ _ h => nomatch h)
        (gfNi_run_to_wf hAddrs hRootsSub hle06 hEd06.2.2.1 hQi6 hTl6 hSnd0 hCmp0 hRun6))
      hFresh (fun e _ he _ h0 => absurd h0 he)
      (fun lkenv' m4 hDen' hAdd hHo _ => by
        obtain ⟨bS', b', le', e', H4', F4', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
          h13⟩ := v2Part2_addConst_fullCic_step (ci := .thmInfo tv) hwf hEnvInv hBud hBudDe hQUv
          hNoSh hLkNi hal hGate hRef hFresh hAdd (ws_wf_km_map (fun _ _ => trivial) hDen')
          (Or.inr (Or.inr ⟨tv, ty', val', rfl, rfl, hNmSh, hTyB8, hLcTy, hValB8, hLcVal, hNd,
            htrTy, htrVal, hTrTyCB, hwfTy, hwfVal, huseTy, huseVal, hHasVal3, hTySortB⟩))
        obtain ⟨H4d, F4d, hCore4d⟩ := ws_den_to_sfEnvLiveCore hDen'
        exact ⟨bS', b', le', e', H4', F4', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
          ws_handoff_of_edEq hEd06.2.2.2.2.1 (fun h => by cases h) (hHo rfl)
            (ws_addConst_pres_noEq_qi hAdd hGate.2.1) hCore4d⟩)
      (ws_storeConst0_ver_and_frame_pres hHkMv (fun _ h => by cases h) hci6
        (TwoZoneReach.root hRootD) hVer6 (hMvC6 us0 hus0 hok0) hRun6))
  · rw [decide_eq_false hip]; simp only [↓reduceIte]; intro h0; exact absurd h0 (by decide)

/-! ## 2. Headline Non-Inductive Full-CIC `lk_env_add_decl` Closure over `v2Tc4CastBEntrySoundLe` -/

public section

theorem v2Part2_addDecl_bound8_fullCic_sound
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0)
    (hPresΓ0 : ∀ g a b xs m P E, m.inter ro.mem = ∅ → Γ0 g a b xs m P E →
      Γ0 g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hPresΨad : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_ad p a b xs m P E →
      Ψ_ad p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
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
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI declPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv} {d : LkDecl}
    {H1 H_s : LkHeapMap} {ext : AllocMap} {ex hBag rest : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {m3 : Mem 64}
    (h2step : minFloor + 2 * stepCost ≤ maxB)
    (hOpsAl : opsRaw.toNat % 8 = 0)
    (hRoMatch : lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hHkMv : ∀ st hB mH, HookInv st hB mH →
      ∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        univDecodeModeVBlobPure mv_kissat = some mvM ∧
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
          HookInv restA F_out H' ext' ex' hB' ed' td' le errOut m' →
        QA (res, ()) m') →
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
          HookInv restA F_out H' ext' ex' hB' ed' td' le errOut m' →
        QA (res, ()) m') →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envRaw, safety, t, s, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hB8 : tcBound8NonIndDecl d = true) (hSup : SfSupportedDecl d)
    (hGate : LkDeclStd3GateOk H1 ed d) (hRef : LkEnvDataReflectsLkEnv H1 ed lkenv)
    (hDecl : LiveDeclIn H1 declPtr d) (hRootD : 0 < rest declPtr)
    (hDisj : m3.inter ro.mem = ∅)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H1 ext ex hBag ed td 0#32 0#32 m3)
    (hLoop : SfDeclLoopInvCastB rt envRaw budSub bud (fun _ _ _ _ _ _ => False) lkenv env H_s m3)
    (hEnvInv : v2Part2EnvInv budSub bud lkenv env)
    (hBud : SfBudAll3ArityOk bud env) (hBudDe : SfBudAll3DefEqOk bud env)
    (hQUv : SfQuotUvarsOk env) (hNoSh : v2TcEnvNoKernelHookShadow lkenv env)
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hNoEq : lkenv.find? (lkStrName1 "Eq") = none ∧ lkenv.quotInit = false)
    (hTdStale : v2TdClearedOrStale envRaw ed td)
    (hMvStale : v2MvBlkCacheClearedOrStale envRaw blk rt ed H1 ext m3)
    (hTc4 : v2Tc4CastBEntrySoundLe ro
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns))) :
    foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envRaw, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 => rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
          (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' (fun _ _ _ _ _ _ => False) ∧
          v2Part2EnvInv budSub' bud' lkenv' env' ∧
          SfBudAll3ArityOk bud' env' ∧ SfBudAll3DefEqOk bud' env' ∧ SfQuotUvarsOk env' ∧
          v2TcEnvNoKernelHookShadow lkenv' env' ∧ v2TcLkEnvNonIndBound8 lkenv' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' (fun _ _ _ _ _ _ => False) lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
          LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d ∧
          (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4 ∧
          v2TcTriadDeclCacheHandoff rt blk envRaw stRaw lkenv env ed d m4)
      (fun _ _ _ _ => False) := by
  have ⟨hwf, htr, hal, hLeEmp, _⟩ := hLoop
  have hInv1 := gfNi_run_liveHeapInv hRun
  have ⟨hQi, hTl, hSnd0, hCmp0⟩ :=
    let ⟨_, hEdM⟩ := gfNi_run_edMem hRun
    gfNi_init_slots_of_loopInv hRun.2.2.2.2.1 hInv1 hRef hLoop hEdM
  cases d with
  | inductDecl _ _ _ _ => cases hB8
  | opaqueDecl _ => simp [SfSupportedDecl] at hSup
  | mutualDefnDecl _ => simp [SfSupportedDecl] at hSup
  | quotDecl =>
    exact ws_addDecl_quot_reject (P := fun _ m4 =>
      ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
        (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
        WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' (fun _ _ _ _ _ _ => False) ∧
        v2Part2EnvInv budSub' bud' lkenv' env' ∧
        SfBudAll3ArityOk bud' env' ∧ SfBudAll3DefEqOk bud' env' ∧ SfQuotUvarsOk env' ∧
        v2TcEnvNoKernelHookShadow lkenv' env' ∧ v2TcLkEnvNonIndBound8 lkenv' ∧
        TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' (fun _ _ _ _ _ _ => False) lkenv' ∧
        EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
        LkEnvContainsDecl lkenv' .quotDecl ∧ VEnvContainsDecl env' .quotDecl ∧
        (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4 ∧
        v2TcTriadDeclCacheHandoff rt blk envRaw stRaw lkenv env ed .quotDecl m4)
      ro Ψ_ad hnd hxb hΨm hL1 hwf htr hal hLeEmp hNoEq hRef hDecl hQi hTl hSnd0 hCmp0 hRun
  | axDecl av =>
    exact ws_preDeclHooks_roDisj_lift ro Ψ_ad hM0 hPresΓ0 hPresΨad hDisj
      (ws_addDecl_ax api ro Ψ_tc Ψ1b Ψ_ad hnd hxb hΨm hΨA hL1 ⟨hPresL2, hMonoL2⟩ h2step hOpsAl
        hRoMatch (fun h => hΨAd (h.imp id Or.inl)) hHkMv hHkM hSafeChk hSafeES hwf hEnvInv hBud
        hBudDe hQUv hNoSh hLkNi hal hGate hRef hDecl hRootD hQi hTl hSnd0 hCmp0 hTdStale hMvStale
        hRun hTc4)
  | defnDecl dv =>
    simp only [tcBound8NonIndDecl, Bool.and_eq_true] at hB8
    exact ws_preDeclHooks_roDisj_lift ro Ψ_ad hM0 hPresΓ0 hPresΨad hDisj
      (ws_addDecl_defn api ro Ψ_tc Ψ1b Ψ_ad hnd hxb hΨm hΨA hL1 ⟨hPresL2, hMonoL2⟩ h2step hOpsAl
        hRoMatch (fun h => hΨAd (h.imp id (fun h2 => h2.imp id (fun h3 => Or.inr h3))))
        hHkMv hHkM hSafeChk hSafeES hSafeDE hB8.1.1 hB8.1.2 hB8.2 hwf hEnvInv hBud hBudDe hQUv
        hNoSh hLkNi hal hGate hRef hDecl hRootD hQi hTl hSnd0 hCmp0 hTdStale hMvStale hRun hTc4)
  | thmDecl tv =>
    simp only [tcBound8NonIndDecl, Bool.and_eq_true] at hB8
    exact ws_preDeclHooks_roDisj_lift ro Ψ_ad hM0 hPresΓ0 hPresΨad hDisj
      (ws_addDecl_thm api ro Ψ_tc Ψ1b Ψ_ad hnd hxb hΨm hΨA hL1 ⟨hPresL2, hMonoL2⟩ h2step hOpsAl
        hRoMatch hΨAd hHkMv hHkM hSafeChk hSafeES hSafeIP hSafeDE hB8.1.1 hB8.1.2 hB8.2 hwf
        hEnvInv hBud hBudDe hQUv hNoSh hLkNi hal hGate hRef hDecl hRootD hQi hTl hSnd0 hCmp0
        hTdStale hMvStale hRun hTc4)

end

#assert_std3 v2Part2_addDecl_bound8_fullCic_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2WireStep
