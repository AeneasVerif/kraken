/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatFileAd
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatToCicDefEq
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesNonInd
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeSpecs
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundDeclContains
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
public import LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridgeCore
public import LeanQbe.T.Examples.LeanKernel.Env.AddDecl
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeEnvBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeAddDeclBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5Tc4FuseHooks
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeState
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugRo
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitDefEqBase
import LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
import LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
import LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
import LeanQbe.T.Examples.LeanKernel.Spec.Consistency
import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-`hToCic` Live Kissat Single-File Theorem Checking — Shard 5b (Arch-Free Capstone):
  Real Compiled `lk_env_add_decl` (`.thmDecl`) with REAL LIVE Kissat Mode-V `bv_solve_bytes_buf`
  HIT → Full-CIC `claimRet = 20 ∧ WFStd3CastB ∧ TrEnvCastB ∧ LkEnvContainsDecl ∧
  VEnvContainsDecl ∧ kissatUnsatExpr.Unsat` (`SingleFile/UnivV2LiveKissatFileDecl`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option framecalc.check true`, `set_option autoImplicit false`, `XPost := False`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**), and compile-time
`MetaM` guard verifying BOTH raw `ci.type.isForall = false` AND
`(← Lean.Meta.whnf ci.type).isForall = false` (every whnf conjunct non-trivial!) on
`kf_liveKissatFile_archFree_zero_hyp_witness`!

Wires ALL 5 real compiled `lk_sf_v2_ad_*` TC calls (Calls 1–4 in `TcApps` + Call 5 REAL LIVE
Kissat Mode-V `bv_solve_bytes_buf` HIT in `Call5` + `Ad`) directly into:
1. **`kf_envAddDecl_thm_liveKissat_sound`**: real compiled `foldFnEnv ro Ψ_ad Γ0 lkAddDecl_fns
   "lk_env_add_decl"` on `kfUnsatThmDecl thmNm claimRet` (including concrete
   `kfKissatUnsatOkDecl`) under LIVE Kissat Mode-V hooks (`hooks ≠ 0#64`), with **ZERO `hToCic`,
   ZERO `hHitToDyn`, ZERO `hPrfTy`, ZERO `hJitExec`, ZERO `TcLower*InvH`** (taking arch-free
   `hCbBind` / `hΨAd` / `hStore` bindings; `Lk4fSfV2LiveKissatFileX64Test` discharges `hCbBind`
   and `hΨAd`, leaving `hStore` as an explicit parameter):
   `rc = 0#32 → claimRet = 20 ∧ WFStd3CastB ∧ TrEnvCastB ∧ EnvFreshAligned ∧ env.LE env' ∧
   LkEnvContainsDecl ∧ VEnvContainsDecl ∧ kissatUnsatExpr.Unsat`!
2. **`kf_liveKissatFile_archFree_zero_hyp_witness`**: compile-time `MetaM`-verified `0`-hyp
   arch-free constructive master witness!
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
    throwError "SingleFile.UnivV2LiveKissatFileDecl leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatFileDecl

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.Native.NatBytes
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap (MultiHeapInv)
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsWhnf Env.ProofsUpstreamBase Env.AddDecl Env.AddDeclProofs
  Env.DeclCicBridge
open Env.ProofsEnv (LkEnvSlotsMeta lkEnvFindSlot)
open Spec Spec.Model Spec.TcEnvMetaCastCore
open TypeChecker.Spec TypeChecker.EngineProofs
open TypeChecker.LocalCtxProofs (lkNameGenMem)
open TypeChecker.EngineWpState (SpecMono lkCps lkTcEnvVerTag)
open Kernel KernelV2 Wp Wp2 FullWpCanon FullWpL2Api NativeBinWp NativeBinMulti KissatWitness
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp (UnivModeVBlob Bag)
open UnivDecodeHelpersWp7 (PinEntryTuple)
open UnivAddDeclOwned (LkEnvProbeWf)
open UnivDeclStepTotalSafeEnvBase (lkEnvFindSlot_none_not_in)
open UnivDeclStepTotalSafeAddDeclBase (lkCheckNameLocalSpec lkLeanAddDeclExtSpec
  lkLeanAddThmGenSpec lkTcIsPropExtSpec lkTcIsDefEqExtSpec)
open UnivTcCicEnvWpBase (liveCtor_sep lkEnvEntryToSlot lkEnvEntriesMem_eq_slots)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_to_liveHeapInv)
open UnivTcCicRuntimeWpBase (lkLiveHeapInv_extract_expr_data)
open UnivTcCicUnifiedWpBase (rcUnit sfTcCachesMapRc lkEnvLiveMemVerCov
  lkEnvLiveMemVerCov_mono_on)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull heapReach_mono_root)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcDefEqDeltaWpBase (LkLiveObjAtH)
open UnivTcTotalTermBase (MsStep msStep_weaken_add1 RcReachMs
  SfMemSafeCachesWf sfMemSafeCachesWf_mono_on liveExprIn_msStep)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivMpzBoundLeBase (LkHeapStrictSub LkHeapMpzBoundWfOnReach lkHeapReachPart
  lkHeapReachPart_strictSub lkHeapStrictSub_to_mpzOnReach)
open UnivMpzBoundLePin (lkAlgLe_dec)
open UnivMpzBoundLeReach (lkHeapMaskTwoZone liveExprIn_mask_iff liveLpsIn_mask_iff
  liveNameIn_mask_iff rcReachMs_mask_iff msStep_mask)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcFullCicBase (WFStd3CastB TcCastMeta)
open UnivTcFullCicCastEnv (TrEnvCastB)
open FullWpL3Plain (sfCtxMem)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2AccelTcSafeTopBridgeBase (SfV2AdPreInv sfV2AdBridge_extFramed_pre)
open UnivV2SimpleIndSafeState (v2HeapInv)
open UnivV2SimpleIndSafeSpecs (v2EnvAddConstSpec v2ExprCheckStructSpec)
open UnivV2LoopAlignPostLeavesBase (v2EnvUpdateCleanSingleSpec)
open UnivV2LoopAlignPostLeavesNonInd (v2EnvAddDeclNonIndSpec v2LeanCheckConstantValSpec
  v2LeanCheckValHasTypeSpec v2TcExprCallSpec v2AdPost_has_env_add_decl_v2)
open UnivV2QuotAndNonIndSoundDeclContains (LkEnvContainsDecl VEnvContainsDecl)
open UnivV2PinDynSem UnivV2PinDynKissat UnivV2KissatSoundCb
open UnivV2KissatSoundCbExec (lkEnvCovPinsCacheSound)
open UnivV2LiveKissatHitDefEqBase (khd_extInv_mono khd_extInv_framed)
open UnivV2LiveKissatToCicBase (V2KissatPinnedEnvRecsOk)
open UnivV2LiveKissatToCicDefEq (v2KissatToCic_archFree_zero_hyp_witness)
open UnivV2LiveKissatFileBase
open UnivV2LiveKissatFileCache
open UnivV2LiveKissatFileAd
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

/-! ## 1. `KfAdPreInv` Helpers (`dec`, `checkName`, Read-Only Structural Checks) -/

private theorem kfd_dec_kfPre
    {bud env oc} {rt envP envVer stRaw ctxRaw hooks mrd fuel : BitVec 64}
    {le pad : BitVec 32} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {rawBase : AllocMap} {envPin : Mem 64 → Prop}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F F_extra : Mem 64 → Prop}
    {x : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hPre : (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
      rawBase envPin extInv H (rcAdd1 R x) A F ⋆ F_extra) m)
    (hQ : ∀ (H' : LkHeapMap) (m' : Mem 64), MsStep R_env R H H' →
      (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase envPin extInv H' R A F ⋆ F_extra) m' →
      ∀ rv, Q (rv, ()) m') :
    lkDecExtCoreSpec (rt, x, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨mPre, mEx, huE, hdE, hPre0, hmEx⟩ := sep_iff.mp hPre
  rcases hPre0 with ⟨hCtxNe, hStNe, hrtNe, henvNe, hRecAr,
    mF, mExt, mEnv, H_sub, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    hHeq, hCache, hmF, hAF, hFrA, hmExt, hmEnv, hPinE, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC,
    hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hng, hngIdx, hm0⟩
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  let R_loc : BitVec 64 → Nat := fun p =>
    (rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) + R_ext p
  let R_tot0 : BitVec 64 → Nat := fun p => R_loc p + rcFull R_env R p
  have hReq : (fun p => R_loc p + rcFull R_env (rcAdd1 R x) p) = rcAdd1 R_tot0 x := by
    funext p; dsimp only [R_tot0, rcAdd1, rcFull]; split <;> omega
  have hAlg0 : LkAlgHeapInvLe 0 H_real (rcAdd1 R_tot0 x) :=
    hReq ▸ ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
  have hFrAll : LkExtFramed (allocMapUnion A_base A)
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆
       cell64 (stRaw + 16#64) envP ⋆ lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
       cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF ⋆
       (sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆ Eq mEx)) :=
    sfV2AdBridge_extFramed_pre (stRaw := stRaw) (rt := rt) (pool := 0#64) (envP := envP)
      (envVer := envVer) (ngPfx := ngPfx) (ngIdx := ngIdx)
      (R_rest := sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆ Eq mEx)
      hRaw (extFramed hmExt) hcsWf hFrA
  have hmFull : (LkTwoZoneExtInv rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆
       cell64 (stRaw + 16#64) envP ⋆ lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
       cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF ⋆
       (sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆ Eq mEx))) m := by
    have h0 := sep_iff.mpr ⟨mPre, mEx, huE, hdE, hm0, rfl⟩; fperm h0
  refine lkAlgLe_dec hFrAll hAlg0 hmFull fun rv H1 m1 hle hsub hAlg1 hm1 => ?_
  have hLive0 : ∀ q, rcSupp R_tot0 q → LkLiveObjAtH H_real q := fun q hq =>
    hLive q (by rw [hReq]; dsimp only [rcSupp, rcAdd1] at hq ⊢; omega)
  have hEnv1 : lkEnvLiveMemVerCov H1 R_env envP envVer lkenv mEnv :=
    lkEnvLiveMemVerCov_mono_on hnd
      (fun q hq => hLive0 q (by dsimp only [rcSupp, R_tot0, rcFull] at hq ⊢; omega))
      (fun p o hp ho => hle p o
        (heapReach_mono_root (fun q hq => by
          dsimp only [rcSupp, R_tot0, rcFull] at hq ⊢; omega) p hp) ho) hmEnv
  have hExt1 : extInv H1 R_ext A_ext mExt :=
    extMono (fun p o hp ho => hle p o
      (heapReach_mono_root (fun q hq => by dsimp only [rcSupp, R_tot0, R_loc] at hq ⊢; omega) p hp)
      ho) hmExt
  have hcsWf1 : SfMemSafeCachesWf H1 R_pin cs :=
    sfMemSafeCachesWf_mono_on hnd
      (fun q hq => hLive0 q (by dsimp only [rcSupp, R_tot0, R_loc] at hq ⊢; omega))
      (fun p o hp ho => hle p o
        (heapReach_mono_root (fun q hq => by
          dsimp only [rcSupp, R_tot0, R_loc] at hq ⊢; omega) p hp) ho) hcsWf
  have hCache1 : KfCacheInv bud env oc lkenv H1 cs :=
    kfc_cacheInv_mono_on (R_tot := R_tot0)
      (fun q hq => by dsimp only [R_tot0, R_loc]; omega)
      (fun q hq => by dsimp only [R_tot0, R_loc]; omega) hcsWf hle hCache
  have hng1 : LiveNameIn H1 ngPfx pfxNm :=
    liveNameIn_mono_on (fun p o hp ho => hle p o
      (heapReach_mono_root (fun q hq => by
        dsimp only [rcSupp, R_tot0, R_loc, rcUnit] at hq ⊢; omega) p hp) ho)
      (heapClosed_reach _ _)
      (TwoZoneReach.root (by rw [ite_eq_left rfl]; omega)) hng
  have hB1 : LkHeapMpzBoundWfOnReach H1 (rcSupp R_tot0) := by
    refine ⟨hAlg1.2.2.2.2.1, fun p o a s d ls c hr hp hpay => ?_⟩
    obtain ⟨o0, h0, heqP⟩ := hsub p o hp
    have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hmpzLe
    have hBackAll : ∀ q, HeapReach H1 (rcSupp R_tot0) q → HeapReach H_real (rcSupp R_tot0) q := by
      intro q hq
      induction hq with
      | root hrt => exact TwoZoneReach.root hrt
      | step _ hedge ih =>
        refine TwoZoneReach.step ih ?_
        rcases hedge with ⟨t, objs, sc, ⟨hx0, hns, ⟨ox, hox, ht, hot, hpx⟩ | ⟨_, hpe, _⟩⟩, hmem⟩ |
          ⟨es, ⟨hx0, hns, ⟨ox, ac, hox, ht, hpx⟩ | ⟨_, _, _, hpe, _⟩⟩, hmem⟩
        · obtain ⟨ox0, hox0, heqPx⟩ := hsub _ ox hox
          obtain ⟨ox', hox', _, ht', hot', _⟩ := hle _ ox0 ih hox0
          rw [hox] at hox'; cases hox'
          exact Or.inl ⟨t, objs, sc, ⟨hx0, hns, Or.inl ⟨ox0, hox0, ht' ▸ ht, hot' ▸ hot,
            heqPx.symm.trans hpx⟩⟩, hmem⟩
        · cases hpe
        · obtain ⟨ox0, hox0, heqPx⟩ := hsub _ ox hox
          obtain ⟨ox', hox', _, ht', _, _⟩ := hle _ ox0 ih hox0
          rw [hox] at hox'; cases hox'
          exact Or.inr ⟨es, ⟨hx0, hns, Or.inl ⟨ox0, ac, hox0, ht' ▸ ht,
            heqPx.symm.trans hpx⟩⟩, hmem⟩
        · cases hpe
    have hr0 : HeapReach H_real (rcSupp (fun q => R_loc q + rcFull R_env (rcAdd1 R x) q)) p :=
      heapReach_mono_root (fun q hq => by rw [hReq]; dsimp only [rcSupp, rcAdd1] at hq ⊢; omega)
        p (hBackAll p hr)
    exact hB0.2 p o0 a s d ls c hr0 h0 (heqP.symm.trans hpay)
  let H1_sub := lkHeapReachPart H1 (rcSupp R_tot0)
  have hSub1 := lkHeapReachPart_strictSub hB1
  have hSub0 : LkHeapStrictSub H_sub H_real (rcSupp R_tot0) :=
    ⟨hSub.1, hSub.2.1, hSub.2.2.1, fun q o hq ho =>
      hSub.2.2.2 q o (heapReach_mono_root (fun p hp => by
        rw [hReq]; dsimp only [rcSupp, rcAdd1] at hp ⊢; omega) q hq) ho⟩
  have hStep1 : MsStep R_env R H (lkHeapMaskTwoZone H1_sub) := by
    rw [hHeq]
    exact msStep_mask (kfc_strictSub_msStep hSub0 hle
      (fun q hq => by dsimp only [rcSupp, R_tot0] at hq ⊢; omega)
      (fun q hq => by dsimp only [rcSupp, R_tot0] at hq ⊢; omega))
  obtain ⟨m1A, m1E, hu1, hd1, hm1A, hm1E⟩ := sep_iff.mp (by fperm hm1 :
    ((LkTwoZoneExtInv rt H1 LkPersistMap.empty (allocMapUnion A_base A) ⋆
      sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
      cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envP ⋆
      lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
      cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      Eq mEnv ⋆ Eq mExt ⋆ Eq mF) ⋆ Eq mEx) m1)
  exact hQ (lkHeapMaskTwoZone H1_sub) m1 hStep1
    (sep_iff.mpr ⟨m1A, m1E, hu1, hd1,
      ⟨hCtxNe, hStNe, hrtNe, henvNe, hRecAr,
       mF, mExt, mEnv, H1_sub, H1, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
       rfl, hCache1, hmF, hAF, hFrA, hExt1, hEnv1, hPinE, hRaw, hSub1, hdisjRE, hdisjRC, hdisjEC,
       hdisjBA, hAlg1.1, hAlg1.2.1, hAlg1.2.2.1, hAlg1.2.2.2.1, hAlg1.2.2.2.2.1, hAlg1.2.2.2.2.2.1,
       hAlg1.2.2.2.2.2.2.1, hAlg1.2.2.2.2.2.2.2, hcsWf1, hng1, hngIdx, hm1A⟩, hm1E ▸ hmEx⟩) rv

private theorem kfd_checkName_thm_ok
    {bud env oc} {rt envP envVer stRaw ctxRaw hooks mrd fuel : BitVec 64}
    {le pad : BitVec 32} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {rawBase : AllocMap} {envPin : Mem 64 → Prop}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F F_extra : Mem 64 → Prop}
    {nmPtr : BitVec 64} {thmNm : LkName} {m : Mem 64} {Q : Post [i32]}
    (hEnvProbe : ∀ mEnv, envPin mEnv →
      ∀ es cap slots R0, (cell64 envP es ⋆ cell64 (envP + 8#64) cap ⋆
        Env.Spec.lkEnvEntriesMem es slots ⋆ R0) mEnv →
        slots.length = cap.toNat → LkEnvProbeWf (slots.map lkEnvEntryToSlot))
    (hPre : (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
      rawBase envPin extInv H R A F ⋆ F_extra) m)
    (hnm : LiveNameIn H nmPtr thmNm)
    (hQ : ∀ rc, (rc = 0#32 → lkenv.find? thmNm = none) → Q (rc, ()) m) :
    lkCheckNameLocalSpec (0#64, envP, nmPtr, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨mPre, mEx, huE, hdE, hPre0, hmEx⟩ := sep_iff.mp hPre
  rcases hPre0 with ⟨_, _, _, henvNe, _,
    mF, mExt, mEnv, H_sub, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    hHeq, _, _, _, _, _, hmEnv, hPinE, _, hSub, _, _, _, _,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, _, _, _, hm0⟩
  have hAlg : LkAlgHeapInvLe 0 H_real (fun p =>
      ((rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) + R_ext p) +
      rcFull R_env R p) :=
    ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
  let Rtail : Mem 64 → Prop :=
    sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆ cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆
    cell64 (stRaw + 16#64) envP ⋆ lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
    cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF ⋆ Eq mEx
  obtain ⟨w, mObjOk, mObjBad, hRoOk, hBad, hmSp, _⟩ :=
    UnivV2AccelTcPlugRo.plug_twoZoneExt_split_goodMpz hAlg
      (by have h0 := sep_iff.mpr ⟨mPre, mEx, huE, hdE, hm0, rfl⟩
          dsimp only [Rtail]; fperm h0 : (LkTwoZoneExtInv rt H_real LkPersistMap.empty _ ⋆ Rtail) m)
  let Rsp : Mem 64 → Prop :=
    MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
    lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ Rtail
  have hmSp' : (Eq mObjOk ⋆ Eq mObjBad ⋆ Rsp) m := by dsimp only [Rsp]; fperm hmSp
  have hUpOf : ∀ {q : BitVec 64} {qn : LkName}, LiveNameIn H_real q qn → UpNameAt m q qn :=
    fun hq => UnivV2AccelTcPlugRo.plug_liveName_to_upNameAt hRoOk hBad hmpzLe hmSp' hq
  have hnmR : LiveNameIn H_real nmPtr thmNm :=
    liveNameIn_mono (UnivMpzBoundLeBase.lkHeapStrictSub_le hSub)
      (liveNameIn_mask_iff.mp (hHeq ▸ hnm))
  have hUpQ := hUpOf hnmR
  dsimp only [lkCheckNameLocalSpec, Env.QuotProofs.lkCps, lkCps, lkSfEnvContainsLocalSpec,
    lkSfEnvFindLocalSpec]
  rw [ite_eq_right (fun h => h.elim henvNe hUpQ.ne_zero),
    ite_eq_right (fun h => h.elim henvNe hUpQ.ne_zero)]
  rcases hmEnv.1 with ⟨_, es, cap, len, tomb, ver, upGen, qi, tl, slots, _, _, hsl, hcn,
    hsnd, hcmp, hmE⟩
  let RenvF : Mem 64 → Prop :=
    LkTwoZoneExtInv rt H_real LkPersistMap.empty
      (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A) ⋆
    sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆ cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆
    cell64 (stRaw + 16#64) envP ⋆ lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
    cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆ Eq mExt ⋆ Eq mF ⋆ Eq mEx
  have hmFull : ((lkEnvStructMem envP es cap len tomb qi tl ⋆
      cell64 (envP + 40#64) ver ⋆ cell64 (envP + 48#64) 0#64 ⋆
      cell64 (envP + 56#64) upGen ⋆
      (if cap = 0#64 then emp else lkEnvEntriesMem es slots)) ⋆ RenvF) m := by
    have h0 := sep_iff.mpr ⟨mPre, mEx, huE, hdE, hm0, rfl⟩
    exact sep_mono (P := Eq mEnv) (fun _ h => h ▸ hmE)
      (by dsimp only [RenvF]; fperm h0 : (Eq mEnv ⋆ RenvF) m)
  unfold lkEnvStructMem at hmFull
  refine ⟨es, cap, _, by fperm hmFull, ?_⟩
  by_cases hloc : cap ≠ 0#64 ∧ es ≠ 0#64
  · rw [ite_eq_left hloc]
    rw [ite_eq_right hloc.1] at hmE hmFull
    have hPow : (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 := by
      unfold lkEnvStructMem at hmE; exact hmEnv.2.2 cap _ (by fperm hmE) hloc.1
    have hPwf : LkEnvProbeWf (slots.map lkEnvEntryToSlot) := by
      unfold lkEnvStructMem at hmE; exact hEnvProbe mEnv hPinE es cap slots _ (by fperm hmE) hsl
    rw [lkEnvEntriesMem_eq_slots] at hmFull
    let mslots := slots.map lkEnvEntryToSlot
    let kns : Nat → Option LkName := fun i =>
      if h : i < slots.length then
        if hst : (slots[i].state &&& 3#64) = 1#64 then
          some (hsnd slots[i] (List.getElem_mem h) hst).2.2.choose
        else none
      else none
    have hMeta : LkEnvSlotsMeta m mslots kns := by
      intro i hi hst
      have hi' : i < slots.length := by simpa [mslots] using hi
      have hst' : (slots[i].state &&& 3#64) = 1#64 := by
        simpa [mslots, lkEnvEntryToSlot] using hst
      obtain ⟨_, hnmI, _, _, _, _⟩ := (hsnd slots[i] (List.getElem_mem hi') hst').2.2.choose_spec
      have hUpI := hUpOf hnmI
      refine ⟨(hsnd slots[i] (List.getElem_mem hi') hst').2.2.choose, by simp [kns, hi', hst'],
        by simpa [mslots, lkEnvEntryToSlot] using hUpI.ne_zero,
        by simpa [mslots, lkEnvEntryToSlot] using hUpI⟩
    refine ⟨mslots, kns, thmNm, _, hPow.1, hPow.2, by simp [mslots, hsl], by fperm hmFull, hUpQ,
      hMeta, ?_⟩
    cases hfs : lkEnvFindSlot mslots kns thmNm.hash thmNm (cap - 1#64)
        (thmNm.hash &&& (cap - 1#64)) cap.toNat with
    | some j =>
      dsimp only
      obtain ⟨hj, hstj, _, _⟩ := UnivTcCicEnvWpBase.lkEnvFindSlot_some_props mslots kns
        thmNm.hash thmNm (cap - 1#64) cap.toNat (thmNm.hash &&& (cap - 1#64)) j hfs
      have hj' : j < slots.length := by simpa [mslots] using hj
      have hstj' : (slots[j].state &&& 3#64) = 1#64 := by
        simpa [mslots, lkEnvEntryToSlot] using hstj
      obtain ⟨_, _, _, ci, _, _, hciL, _, _⟩ := hsnd slots[j] (List.getElem_mem hj') hstj'
      have hciNe : slots[j].cinfo ≠ 0#64 := by
        cases ci <;> rcases hciL with ⟨_, hc, _⟩ <;> exact hc.1
      have hciNe' : mslots[j]!.cinfo ≠ 0#64 := by
        rw [getElem!_pos mslots j hj]; simpa [mslots, lkEnvEntryToSlot] using hciNe
      rw [ite_eq_left hciNe', ite_eq_left (by decide)]
      exact hQ 2#32 fun h => by cases h
    | none =>
      dsimp only; rw [ite_eq_right (by decide)]
      refine hQ 0#32 fun _ => ?_
      cases hfnd : lkenv.find? thmNm with
      | none => rfl
      | some ci0 =>
        exfalso
        obtain ⟨ent0, hent0, hst0, hnm0, _, _⟩ := hcmp thmNm ci0 hfnd
        have hNo := lkEnvFindSlot_none_not_in hloc.1 hPow.1 (by simp [hsl]) hPwf
          (fun s hs hst => by
            obtain ⟨ent, hent, rfl⟩ := List.mem_map.mp hs
            have hst' : (ent.state &&& 3#64) = 1#64 := by simpa [lkEnvEntryToSlot] using hst
            obtain ⟨_, _, nm', _, hnm', hh', _, _, _⟩ := hsnd ent hent hst'
            exact ⟨nm', by simpa [lkEnvEntryToSlot] using hnm',
              by simpa [lkEnvEntryToSlot] using hh'⟩)
          (fun i hi hst => by
            have hi' : i < slots.length := by simpa [mslots] using hi
            have hst' : (slots[i].state &&& 3#64) = 1#64 := by
              simpa [mslots, lkEnvEntryToSlot] using hst
            obtain ⟨_, hnmI, _, _, _, _⟩ :=
              (hsnd slots[i] (List.getElem_mem hi') hst').2.2.choose_spec
            exact ⟨(hsnd slots[i] (List.getElem_mem hi') hst').2.2.choose,
              by simp [kns, hi', hst'], by simpa [lkEnvEntryToSlot] using hnmI⟩)
          hwf hfs (lkEnvEntryToSlot ent0) (List.mem_map.mpr ⟨ent0, hent0, rfl⟩)
          (by simpa [lkEnvEntryToSlot] using hst0)
        exact hNo (by simpa [lkEnvEntryToSlot] using hnm0)
  · rw [ite_eq_right hloc, ite_eq_right (by decide)]
    refine hQ 0#32 fun _ => ?_
    cases hfnd : lkenv.find? thmNm with
    | none => rfl
    | some ci0 =>
      exfalso
      obtain ⟨ent0, hent0, _, _, _, _⟩ := hcmp thmNm ci0 hfnd
      have hpos : 0 < cap.toNat := by rw [← hsl]; exact List.length_pos_of_mem hent0
      have hc0 : cap ≠ 0#64 := fun h => by rw [h] at hpos; simp at hpos
      exact hloc ⟨hc0, hcn hc0⟩

private theorem kfd_pre_liveHeapInv
    {bud env oc} {rt envP envVer stRaw ctxRaw hooks mrd fuel : BitVec 64}
    {le pad : BitVec 32} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {rawBase : AllocMap} {envPin : Mem 64 → Prop}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F F_extra : Mem 64 → Prop} {m : Mem 64}
    (hPre : (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
      rawBase envPin extInv H R A F ⋆ F_extra) m) :
    ∃ H_real, LkLiveHeapInv rt H_real m ∧
      (∀ p e, LiveExprIn H p e → LiveExprIn H_real p e) ∧
      (∀ p n, LiveNameIn H p n → LiveNameIn H_real p n) ∧
      (∀ p l, LiveLpsIn H p l → LiveLpsIn H_real p l) ∧
      (∀ p tag objs sc, LkTwoZoneCtor H LkPersistMap.empty p tag objs sc →
        LkTwoZoneCtor H_real LkPersistMap.empty p tag objs sc) := by
  obtain ⟨mPre, mEx, huE, hdE, hPre0, hmEx⟩ := sep_iff.mp hPre
  rcases hPre0 with ⟨_, _, _, _, _, _, _, _, H_sub, H_real, _, _, _, _, _, _, _, hHeq, _, _, _, _,
    _, _, _, _, hSub, _, _, _, _, _, _, _, _, _, hcsSz, _, _, _, _, _, hm0⟩
  have hle := UnivMpzBoundLeBase.lkHeapStrictSub_le hSub
  refine ⟨H_real, lkTwoZoneExt_to_liveHeapInv (by
      have h0 := sep_iff.mpr ⟨mPre, mEx, huE, hdE, hm0, hmEx⟩; fperm h0) hcsSz,
    fun p e h => liveExprIn_mono hle (liveExprIn_mask_iff.mp (hHeq ▸ h)),
    fun p n h => liveNameIn_mono hle (liveNameIn_mask_iff.mp (hHeq ▸ h)),
    fun p l h => liveLpsIn_mono hle (liveLpsIn_mask_iff.mp (hHeq ▸ h)),
    fun p t o s h => by
      rcases UnivMpzBoundLeReach.lkTwoZoneCtor_mask_iff.mp (hHeq ▸ h) with
        ⟨h1, h2, ⟨ob, hob, ht, ho, hp⟩ | ⟨_, hpe, _⟩⟩
      · obtain ⟨ob', hob', hp', ht', ho', _⟩ := hle p ob trivial hob
        exact ⟨h1, h2, Or.inl ⟨ob', hob', by rw [ht', ht], by rw [ho', ho], by rw [hp', hp]⟩⟩
      · cases hpe⟩

private theorem kfd_pre_exprStruct_ok
    {bud env oc} {rt envP envVer stRaw ctxRaw hooks mrd fuel : BitVec 64}
    {le pad : BitVec 32} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {rawBase : AllocMap} {envPin : Mem 64 → Prop}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F F_extra : Mem 64 → Prop}
    {e : BitVec 64} {eE : LkExpr} {m : Mem 64} {Q : Post [i32]}
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hPre : (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
      rawBase envPin extInv H R A F ⋆ F_extra) m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hQ : ∀ rc m', (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv
      R_env rawBase envPin extInv H R A F ⋆ F_extra) m' → Q (rc, ()) m') :
    v2ExprCheckStructSpec (rt, e, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨mPre, mEx, huE, hdE, hPre0, hmEx⟩ := sep_iff.mp hPre
  rcases hPre0 with ⟨hCtxNe, hStNe, hrtNe, henvNe, hRecAr,
    mF, mExt, mEnv, H_sub, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    hHeq, hCache, hmF, hAF, hFrA, hmExt, hmEnv, hPinE, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC,
    hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hng, hngIdx, hm0⟩
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  let R_tot : BitVec 64 → Nat := fun p =>
    ((rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) + R_ext p) + rcFull R_env R p
  have hv2 : v2HeapInv H_real R_tot :=
    ⟨⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩, lkHeapStrictSub_to_mpzOnReach hSub hmpzLe⟩
  have heR : LiveExprIn H_real e eE :=
    liveExprIn_mono (UnivMpzBoundLeBase.lkHeapStrictSub_le hSub)
      (liveExprIn_mask_iff.mp (hHeq ▸ he))
  have hReR : HeapReach H_real (rcSupp R_tot) e :=
    heapReach_mono_root (fun q hq => by dsimp only [rcSupp, R_tot] at hq ⊢; omega) e
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _)
        (UnivMpzBoundLeBase.lkHeapStrictSub_le hSub).to_on (fun _ h => TwoZoneReach.root h) e
        (rcReachMs_mask_iff.mp (hHeq ▸ hRe)))
  let Tail : Mem 64 → Prop :=
    cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆
    cell64 (stRaw + 16#64) envP ⋆ lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
    cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF ⋆
    (sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆ Eq mEx)
  have hFr : LkExtFramed (allocMapUnion A_base A) Tail :=
    sfV2AdBridge_extFramed_pre (stRaw := stRaw) (rt := rt) (pool := 0#64) (envP := envP)
      (envVer := envVer) (ngPfx := ngPfx) (ngIdx := ngIdx)
      (R_rest := sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆ Eq mEx)
      hRaw (extFramed hmExt) hcsWf hFrA
  refine ⟨H_real, allocMapUnion A_base A, R_tot, eE, Tail, hv2, heR, hReR, hFr,
    (by have h0 := sep_iff.mpr ⟨mPre, mEx, huE, hdE, hm0, rfl⟩; dsimp only [Tail]; fperm h0),
    fun rc m' hm' => ?_⟩
  obtain ⟨m1A, m1E, hu1, hd1, hm1A, hm1E⟩ := sep_iff.mp (by
    dsimp only [Tail] at hm'
    fperm hm' : ((LkTwoZoneExtInv rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
      sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆ cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆
      cell64 (stRaw + 16#64) envP ⋆ lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
      cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      Eq mEnv ⋆ Eq mExt ⋆ Eq mF) ⋆ Eq mEx) m')
  exact hQ rc m' (sep_iff.mpr ⟨m1A, m1E, hu1, hd1,
    ⟨hCtxNe, hStNe, hrtNe, henvNe, hRecAr, mF, mExt, mEnv, H_sub, H_real, cs, R_pin, R_ext, A_ext,
     ngPfx, ngIdx, pfxNm, hHeq, hCache, hmF, hAF, hFrA, hmExt, hmEnv, hPinE, hRaw, hSub, hdisjRE,
     hdisjRC, hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hng,
     hngIdx, hm1A⟩, hm1E ▸ hmEx⟩)

private theorem kfd_pre_noMVarFVar_ok
    {bud env oc} {rt envP envVer stRaw ctxRaw hooks mrd fuel : BitVec 64}
    {le pad : BitVec 32} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {rawBase : AllocMap} {envPin : Mem 64 → Prop}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F F_extra : Mem 64 → Prop}
    {e : BitVec 64} {eE : LkExpr} {m : Mem 64} {Q : Post [i32]}
    (hPre : (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
      rawBase envPin extInv H R A F ⋆ F_extra) m)
    (he : LiveExprIn H e eE) (hQ : ∀ rc, Q (rc, ()) m) :
    lkCheckNoMVarNoFVarSpec (e, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨H_real, hinv, hEx, _, _, _⟩ := kfd_pre_liveHeapInv hPre
  obtain ⟨hdr, R0, hda⟩ := lkLiveHeapInv_extract_expr_data hinv (hEx _ _ he)
  dsimp only [lkCheckNoMVarNoFVarSpec]
  by_cases h0 : e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left h0]; exact hQ _
  · rw [ite_eq_right h0]; refine ⟨hdr, _, by fperm hda, ?_⟩
    by_cases h2 : hdr.tag.setWidth 32 = 2#32
    · rw [ite_eq_left h2]; exact hQ _
    · rw [ite_eq_right h2]
      by_cases h11 : (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
      · rw [ite_eq_left h11]; exact hQ _
      · rw [ite_eq_right h11]
        by_cases hcs : hdr.csSz.toNat < 16 + hdr.other.toNat * 8
        · rw [ite_eq_left hcs]; exact hQ _
        · rw [ite_eq_right hcs]; exact ⟨eE.data, _, by fperm hda, hQ _⟩

private theorem kfd_pre_noLooseBVars_ok
    {bud env oc} {rt envP envVer stRaw ctxRaw hooks mrd fuel : BitVec 64}
    {le pad : BitVec 32} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {rawBase : AllocMap} {envPin : Mem 64 → Prop}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F F_extra : Mem 64 → Prop}
    {e : BitVec 64} {eE : LkExpr} {m : Mem 64} {Q : Post [i32]}
    (hPre : (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
      rawBase envPin extInv H R A F ⋆ F_extra) m)
    (he : LiveExprIn H e eE) (hQ : ∀ rc, Q (rc, ()) m) :
    lkCheckNoLooseBVarsSpec (e, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨H_real, hinv, hEx, _, _, _⟩ := kfd_pre_liveHeapInv hPre
  obtain ⟨hdr, R0, hda⟩ := lkLiveHeapInv_extract_expr_data hinv (hEx _ _ he)
  dsimp only [lkCheckNoLooseBVarsSpec]
  by_cases h0 : e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left h0]; exact hQ _
  · rw [ite_eq_right h0]; refine ⟨hdr, _, by fperm hda, ?_⟩
    by_cases h2 : hdr.tag.setWidth 32 = 0#32 ∨ (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
    · rw [ite_eq_left h2]; exact hQ _
    · rw [ite_eq_right h2]
      by_cases hcs : hdr.csSz.toNat < 16 + hdr.other.toNat * 8
      · rw [ite_eq_left hcs]; exact hQ _
      · rw [ite_eq_right hcs]; exact ⟨eE.data, _, by fperm hda, hQ _⟩

/-! ## 2. Real Compiled `lk_env_add_decl` (`.thmDecl`) With REAL LIVE Kissat Mode-V HIT -/

/-- Derives `claimRet = 20` directly from Full-CIC
`IsDefEqCastB ... (kfUnsatValTyV claimRet) (kfUnsatThmTypeV claimRet) (.sort .zero)` via
`HasCanonicalEq` inside `boundedHierarchy8`! -/
private theorem kfd_claimRet_eq_20_of_defEq {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv} {claimRet : Nat}
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20))
    (hRecs : V2KissatPinnedEnvRecsOk bud env) (hEqEnv : KfEqEnvOk bud lkenv)
    (hDefEq : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (kfUnsatValTyV claimRet) (kfUnsatThmTypeV claimRet) (.sort .zero)) :
    claimRet = 20 := by
  have hT := kfThm_tr_and_types hTr hPins hRecs hEqEnv claimRet
  have hReflIn : Spec.TcEnvMetaCastCore.HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (kfUnsatThmValV claimRet) (kfUnsatThmTypeV claimRet) :=
    .defeq (u := .zero) (by decide) hDefEq hT.2.2.2.2.2.2.1
  obtain ⟨hcl, huses, _, M, hM, _, hStdH, hDefSem, h1c⟩ :=
    UnivTcFullCicBase.wfStd3CastB_model_exists_cast Spec.Consistency.boundedHierarchy8 hTr.wf_cast
  obtain ⟨vcEq, hEqC, _, _, _⟩ := hTr.consts_tr _ _ hEqEnv.1
  have hCanEq : Spec.Model.HasCanonicalEq Spec.Consistency.boundedHierarchy8 M :=
    (hStdH.1 (by rw [show vNameEq = lkNameToVName (lkStrName1 "Eq") from rfl, hEqC]; rfl)).1
  have hU64Ty : Spec.TcEnvMetaCastCore.HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (.const UnivMetaIndPreserveWitness.vNameUInt64W []) (.sort (.succ .zero)) := by
    have h0 : Spec.TcEnvMetaCastCore.HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
        (.const UnivMetaIndPreserveWitness.vNameUInt64W []) ((VExpr.sort (.succ .zero)).instL []) :=
      .constDF hRecs.2.2.2.1.2.2.1 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
        (VLevel.listEquiv_refl []) hRecs.2.2.2.1.2.2.2.2.2.2.2.2.1
    simpa [VExpr.instL, VLevel.inst] using h0
  have hClaimTy : Spec.TcEnvMetaCastCore.HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (trNatLit claimRet) (.const UnivMetaIndPreserveWitness.vNameUInt64W []) := by
    have hU64Nat : Spec.TcEnvMetaCastCore.IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
        (.const UnivMetaIndPreserveWitness.vNameUInt64W []) (.const Spec.vNameNat [])
        (.sort (.succ .zero)) :=
      .extra (ls := []) hRecs.2.2.2.1.2.2.2.1 rfl (fun _ h => nomatch h)
        hRecs.2.2.2.1.2.2.2.2.2.2.2.2.2.1
    have hNatTy : ∀ k : Nat, Spec.TcEnvMetaCastCore.HasTypeCastB (fun k => k ≤ 8) bud env oc
        0 (fun _ => 0) [] (trNatLit k) (.const Spec.vNameNat []) := fun k => by
      induction k with
      | zero =>
        exact .constDF (ls1 := []) (ls2 := []) hRecs.2.1.2.1 rfl rfl (fun _ h => nomatch h)
          (fun _ h => nomatch h) (VLevel.listEquiv_refl []) hRecs.2.1.2.2.2.2.2.2.2.1
      | succ k ih =>
        exact .appDF (.constDF (ls1 := []) (ls2 := []) hRecs.2.1.2.2.1 rfl rfl
          (fun _ h => nomatch h) (fun _ h => nomatch h) (VLevel.listEquiv_refl [])
          hRecs.2.1.2.2.2.2.2.2.2.2.1) ih
    exact .defeq (u := .succ .zero) (by decide) (.symm hU64Nat) (hNatTy claimRet)
  have hMemU64 : Spec.Consistency.boundedHierarchy8.mem
      (M.val UnivMetaIndPreserveWitness.vNameUInt64W [])
      (Spec.Consistency.boundedHierarchy8.car
        (Spec.Consistency.boundedHierarchy8.USetoid 1 (by decide))) := by
    have hs := hU64Ty.sound hcl huses hM hDefSem h1c
      (fun _ hm => False.elim (List.not_mem_nil hm)) .nil
    simpa [Spec.Model.evalExpr, Spec.Model.evalSort_inBound, VLevel.eval] using
      hs.2.1.sEq_mem_left hs.2.2.1
  have hMemCall : Spec.Consistency.boundedHierarchy8.mem
      (Spec.Model.evalExpr Spec.Consistency.boundedHierarchy8 M (fun _ => 0) [] kfUnsatCallVExpr)
      (Spec.Consistency.boundedHierarchy8.car
        (M.val UnivMetaIndPreserveWitness.vNameUInt64W [])) := by
    have hs := hT.2.2.2.2.1.sound hcl huses hM hDefSem h1c
      (fun _ hm => False.elim (List.not_mem_nil hm)) .nil
    simpa [Spec.Model.evalExpr] using hs.2.1.sEq_mem_left hs.2.2.1
  have hMemClaim : Spec.Consistency.boundedHierarchy8.mem
      (Spec.Model.evalExpr Spec.Consistency.boundedHierarchy8 M (fun _ => 0) [] (trNatLit claimRet))
      (Spec.Consistency.boundedHierarchy8.car
        (M.val UnivMetaIndPreserveWitness.vNameUInt64W [])) := by
    have hs := hClaimTy.sound hcl huses hM hDefSem h1c
      (fun _ hm => False.elim (List.not_mem_nil hm)) .nil
    simpa [Spec.Model.evalExpr] using hs.2.1.sEq_mem_left hs.2.2.1
  have hReflSem := hReflIn.sound hcl huses hM hDefSem h1c
    (fun _ hm => False.elim (List.not_mem_nil hm)) .nil
  have hEvalEq : Spec.Model.evalExpr Spec.Consistency.boundedHierarchy8 M (fun _ => 0) []
      (kfUnsatThmTypeV claimRet) =
      @dite _ (Spec.Consistency.boundedHierarchy8.sEq
        (M.val UnivMetaIndPreserveWitness.vNameUInt64W [])
        (Spec.Model.evalExpr Spec.Consistency.boundedHierarchy8 M (fun _ => 0) [] kfUnsatCallVExpr)
        (Spec.Model.evalExpr Spec.Consistency.boundedHierarchy8 M (fun _ => 0) []
          (trNatLit claimRet)))
        (Classical.propDecidable _)
        (fun _ => Spec.Consistency.boundedHierarchy8.propTrue)
        (fun _ => Spec.Consistency.boundedHierarchy8.propFalse) := by
    have hEq := hCanEq 1 (by decide) (M.val UnivMetaIndPreserveWitness.vNameUInt64W [])
      (Spec.Model.evalExpr Spec.Consistency.boundedHierarchy8 M (fun _ => 0) [] kfUnsatCallVExpr)
      (Spec.Model.evalExpr Spec.Consistency.boundedHierarchy8 M (fun _ => 0) [] (trNatLit claimRet))
      hMemU64 hMemCall hMemClaim
    simpa [kfUnsatThmTypeV, VExpr.apps, Spec.Model.evalExpr, VLevel.eval] using hEq
  have hSEqU64 : Spec.Consistency.boundedHierarchy8.sEq
      (M.val UnivMetaIndPreserveWitness.vNameUInt64W [])
      (Spec.Model.evalExpr Spec.Consistency.boundedHierarchy8 M (fun _ => 0) [] kfUnsatCallVExpr)
      (Spec.Model.evalExpr Spec.Consistency.boundedHierarchy8 M (fun _ => 0) []
        (trNatLit claimRet)) :=
    Classical.byContradiction fun hne => by
      have hm1 := hReflSem.2.1.sEq_mem_left hReflSem.2.2.1
      rw [hEvalEq, dite_eq_right hne, Spec.Model.SemHierarchy.propFalse,
        Spec.Model.SemHierarchy.sDisc, Spec.Consistency.boundedHierarchy8.car_mkSetoid] at hm1
      exact Spec.Consistency.boundedHierarchy8.not_mem_empty _ hm1
  have hU64EqNat : Spec.TcEnvMetaCastCore.IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (.const UnivMetaIndPreserveWitness.vNameUInt64W []) (.const Spec.vNameNat [])
      (.sort (.succ .zero)) :=
    .extra (ls := []) hRecs.2.2.2.1.2.2.2.1 rfl (fun _ h => nomatch h)
      hRecs.2.2.2.1.2.2.2.2.2.2.2.2.2.1
  have hU64EqM : M.val UnivMetaIndPreserveWitness.vNameUInt64W [] = M.val Spec.vNameNat [] := by
    have hs := hU64EqNat.sound hcl huses hM hDefSem h1c
      (fun _ hm => False.elim (List.not_mem_nil hm)) .nil
    have hEq := (Spec.Consistency.boundedHierarchy8.sEq_USetoid.mp
      (by simpa [Spec.Model.evalExpr, Spec.Model.evalSort_inBound, VLevel.eval] using
        hs.2.2.1)).2
    simpa [Spec.Model.evalExpr] using hEq
  have hCall20M : Spec.Consistency.boundedHierarchy8.sEq (M.val Spec.vNameNat [])
      (Spec.Model.evalExpr Spec.Consistency.boundedHierarchy8 M (fun _ => 0) [] kfUnsatCallVExpr)
      (Spec.Model.evalExpr Spec.Consistency.boundedHierarchy8 M (fun _ => 0) [] (trNatLit 20)) := by
    have h20 : Spec.TcEnvMetaCastCore.IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
        kfUnsatCallVExpr (trNatLit 20) (.const Spec.vNameNat []) :=
      .defeq (u := .succ .zero) (by decide) hU64EqNat hT.2.2.2.2.2.2.2.2.1
    have hs := h20.sound hcl huses hM hDefSem h1c
      (fun _ hm => False.elim (List.not_mem_nil hm)) .nil
    simpa [Spec.Model.evalExpr] using hs.2.2.1
  rw [hU64EqM] at hSEqU64
  have hNatS := Spec.Consistency.boundedHierarchy8.isSetoid_of_mem_USetoid
    (hU64EqM ▸ hMemU64)
  exact trNatLit_inj_of_envModel hM hRecs.2.1
    (hNatS.sEq_trans (hNatS.sEq_symm hSEqU64) hCall20M)

private theorem kfd_rcReachMs_step_pre_star
    {bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env rawBase envPin
     extInv H H1 R A F P m p}
    (h : (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
      rawBase envPin extInv H R A F ⋆ P) m)
    (hst : MsStep R_env R H H1) (hp : RcReachMs R_env R H p) :
    RcReachMs R_env R H1 p := by
  obtain ⟨_, _, _, _, hPre, _⟩ := sep_iff.mp h; exact kfa_rcReachMs_step_pre hPre hst hp

/-- Step C of `kf_envAddDecl_thm_liveKissat_sound`: `v2LeanCheckValHasTypeSpec` (Calls 4–5
including REAL LIVE Kissat Mode-V HIT) + `lkEnvStoreConstSpec` + Full-CIC theorem addition! -/
private theorem kfd_checkValHasType_and_store_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {semL2P : Env → Env} {stepCostP minFloorP maxBP : Nat} {semAtP : Env → Nat → Env}
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_in Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv)
    (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΨtcM : ∀ p a b, SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (hB26 : minFloor + 26 * stepCost ≤ maxB)
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt envP envVer stRaw ctxRaw opsRaw hooks mrd fuel declPtr cvP nmP lpP tyP valP : BitVec 64}
    {pChk pES pIP pDE pAI : BitVec 64}
    {le pad oldErr : BitVec 32} {R_env : BitVec 64 → Nat}
    {rawBase rawOuter : AllocMap} {envPin : Mem 64 → Prop}
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {rest : Bag} {F_outer F_rest : Mem 64 → Prop}
    {H H5 : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {thmNm : LkName} {claimRet : Nat}
    {m m6 : Mem 64} {Q : Post [i32]}
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hAl : EnvFreshAligned lkenv env)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hrtNe : rt ≠ 0#64) (henvNe : envP ≠ 0#64)
    (hHooksNe : hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64) (hFuel : fuel.toNat ≤ 128)
    (hOpsNe : opsRaw ≠ 0#64) (hOps48Ne : opsRaw + 48#64 ≠ 0#64)
    (hNotFound : lkenv.find? thmNm = none) (hlp1 : lpP = 1#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
        "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ_tc pAccelCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hEnvPin : ∀ mEnv, envPin mEnv →
      lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins mEnv)
    (hEnvProbe : ∀ mEnv, envPin mEnv →
      ∀ es cap slots R0, (cell64 envP es ⋆ cell64 (envP + 8#64) cap ⋆
        Env.Spec.lkEnvEntriesMem es slots ⋆ R0) mEnv →
        slots.length = cap.toNat → LkEnvProbeWf (slots.map lkEnvEntryToSlot))
    (hPinsEq : mvM.pins =
      ((kwPinSpecs kissatWorkCap8K 20).map fun p => ⟨p.name, p.expected, p.pinKind⟩))
    (hEvEq : mvM.evalWpName = some (lkStrName1 "evalNativeBinRc"))
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20))
    (hRecs : V2KissatPinnedEnvRecsOk bud env) (hEqEnv : KfEqEnvOk bud lkenv)
    (hHook : RespectsStdHooks
      (.thm (lkNameToVName thmNm) 0 (kfUnsatThmTypeV claimRet) (kfUnsatThmValV claimRet)))
    (hRawOrig : ∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
      lkEnvLiveMemVerCov Hx R_env envP envVer lkenv mE → q ∈ mE)
    (hStore : ∀ (H' : LkHeapMap) (m' : Mem 64) (errS : BitVec 32),
      MsStep R_env R H H' →
      (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase (lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins)
        (SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
          pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32)
        H' R A
        (cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
         cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
         cell64 (opsRaw + 40#64) ctxRaw ⋆ F_rest) ⋆
        cell (t := i32) (opsRaw + 48#64) errS) m' →
      ∀ (P_st : Post [i32]),
        (∀ rc m'', P_st (rc, ()) m'') →
        lkCps v2EnvAddConstSpec (rt, 0#64, envP, declPtr, ())
          (fun (rc, ()) m1 =>
            if rc ≠ 0#32 then P_st (Env.QuotProofs.lkQuotErrOfEnvRc rc, ()) m1
            else lkCps v2EnvUpdateCleanSingleSpec (rt, 0#64, envP, declPtr, ())
              (fun _ m2 => P_st (0#32, ()) m2) m1) m')
    (hPre : (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
      rawBase envPin
      (SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32)
      H R A
      (cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
       cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
       cell64 (opsRaw + 40#64) ctxRaw ⋆ F_rest) ⋆
      cell (t := i32) (opsRaw + 48#64) oldErr) m)
    (hcCv : LkTwoZoneCtor H LkPersistMap.empty cvP 0 [nmP, lpP, tyP] [])
    (hRcv : RcReachMs R_env R H cvP)
    (htyL : LiveExprIn H tyP (kfUnsatThmType claimRet)) (hRty : RcReachMs R_env R H tyP)
    (hMs05 : MsStep R_env R H H5)
    (hPre6 : (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
      rawBase envPin
      (SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32)
      H5 R A
      (cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
       cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
       cell64 (opsRaw + 40#64) ctxRaw ⋆ F_rest) ⋆
      cell (t := i32) (opsRaw + 48#64) 0#32) m6)
    (hval5 : LiveExprIn H5 valP (kfUnsatThmVal claimRet)) (hRval5 : RcReachMs R_env R H5 valP)
    (hOpsCells : ∀ {H' R' errS m'},
      (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env rawBase
        envPin (SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig
          nbCtx pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32)
        H' R' A
        (cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
         cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
         cell64 (opsRaw + 40#64) ctxRaw ⋆ F_rest) ⋆ cell (t := i32) (opsRaw + 48#64) errS) m' →
      ∃ Ro, (cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
        cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
        cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 48#64) errS ⋆ Ro) m')
    (hOpsUpdErr : ∀ {H' R' err0 err1 m'},
      (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env rawBase
        envPin (SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig
          nbCtx pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32)
        H' R' A
        (cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
         cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
         cell64 (opsRaw + 40#64) ctxRaw ⋆ F_rest) ⋆ cell (t := i32) (opsRaw + 48#64) err0) m' →
      ∃ R1, (cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
        cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
        cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 48#64) err0 ⋆ R1) m' ∧
        ∀ m'', (cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
          cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
          cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 48#64) err1 ⋆ R1) m'' →
          (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
            rawBase envPin (SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig
              mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter
              F_outer 0#32) H' R' A
            (cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
             cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
             cell64 (opsRaw + 40#64) ctxRaw ⋆ F_rest) ⋆ cell (t := i32) (opsRaw + 48#64) err1) m'')
    (hQ : ∀ (rc : BitVec 32) (m' : Mem 64),
      (rc = 0#32 →
        claimRet = 20 ∧
        ∃ (budSub' bud' : VBudget) (env' : Spec.VEnv) (lkenv' : LkEnv),
          lkenv.addConst (.thmInfo (kfUnsatThm thmNm claimRet)) = some lkenv' ∧
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
          LkEnvContainsDecl lkenv' (kfUnsatThmDecl thmNm claimRet) ∧
          VEnvContainsDecl env' (kfUnsatThmDecl thmNm claimRet) ∧
          kissatUnsatExpr.Unsat) →
      Q (rc, ()) m') :
    Env.QuotProofs.lkExpVoidCps (v2LeanCheckValHasTypeSpec Ψ_ad)
      (rt, envP, cvP, valP, 1#32, opsRaw, ())
      (fun e m' => Q (if false = true then 0#32 else e, ()) m')
      (fun m9 => Env.QuotProofs.lkCps
        (lkEnvStoreConstSpec v2EnvAddConstSpec (fun _ _ _ _ => False) v2EnvUpdateCleanSingleSpec)
        (rt, 0#64, envP, declPtr, 1#32, ())
        (fun (ok, e, ()) m' => Q (if ok = true then 0#32 else e, ()) m') m9) m6 := by
  let extInv := SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig
    nbCtx pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32
  let F_ops : Mem 64 → Prop :=
    cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
    cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
    cell64 (opsRaw + 40#64) ctxRaw ⋆ F_rest
  have hExtM : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0 := fun hle h => khd_extInv_mono hle h
  have hExtF : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0) :=
    fun h => khd_extInv_framed h
  have hErrQ : ∀ (e : BitVec 32) (m' : Mem 64), e ≠ 0#32 → Q (e, ()) m' := fun e m' he =>
    hQ e m' (fun h => absurd h he)
  have hcvNe : cvP ≠ 0#64 := hcCv.1
  have hcvNs : isTaggedScalar cvP = false := hcCv.2.1
  -- === Step C: `v2LeanCheckValHasTypeSpec` (Calls 4 & 5 — LIVE KISSAT HIT!) ===
  dsimp only [Env.QuotProofs.lkExpVoidCps, Env.QuotProofs.lkCps, v2LeanCheckValHasTypeSpec]
  rw [ite_eq_right (by simp [hrtNe, henvNe, hcvNe, hcvNs]), ite_eq_right hOpsNe]
  obtain ⟨Ro6, hmo6⟩ := hOpsCells hPre6
  refine ⟨pChk, pDE, _, by fperm hmo6, ?_⟩
  by_cases hfn4 : pChk = 0#64 ∨ pDE = 0#64
  · rw [ite_eq_left hfn4]; simp only [↓reduceIte]; exact hErrQ 13#32 m6 (by decide)
  rw [ite_eq_right hfn4]
  refine kfd_pre_exprStruct_ok hExtF hPre6 hval5 hRval5 fun e1s m6a hPre6a => ?_
  dsimp only [Env.QuotProofs.lkExpVoidCps, Env.QuotProofs.lkCps, lkExpectOkRcSpec]
  by_cases he1s : e1s ≠ 0#32
  · rw [ite_eq_left he1s]; simp only [↓reduceIte]; exact hErrQ e1s m6a he1s
  rw [ite_eq_right he1s]; simp only [Bool.true_eq_false, ↓reduceIte]
  refine kfd_pre_noMVarFVar_ok hPre6a hval5 fun e1v => ?_
  dsimp only [Env.QuotProofs.lkExpVoidCps, Env.QuotProofs.lkCps, lkExpectOkRcSpec]
  by_cases he1v : e1v ≠ 0#32
  · rw [ite_eq_left he1v]; simp only [↓reduceIte]; exact hErrQ e1v m6a he1v
  rw [ite_eq_right he1v]; simp only [Bool.true_eq_false, ↓reduceIte]
  refine kfd_pre_noLooseBVars_ok hPre6a hval5 fun e2v => ?_
  dsimp only [Env.QuotProofs.lkExpVoidCps, Env.QuotProofs.lkCps, lkExpectOkRcSpec]
  by_cases he2v : e2v ≠ 0#32
  · rw [ite_eq_left he2v]; simp only [↓reduceIte]; exact hErrQ e2v m6a he2v
  rw [ite_eq_right he2v]; simp only [Bool.true_eq_false, ↓reduceIte]
  -- Field gets on `cvP` in `H5` (`lpP`, `tyP`)
  obtain ⟨H_real6, hinv6, _, _, _, hCtor6⟩ := kfd_pre_liveHeapInv hPre6a
  have hcCv5 : LkTwoZoneCtor H5 LkPersistMap.empty cvP 0 [nmP, lpP, tyP] [] := by
    rcases hcCv with ⟨h1, h2, ⟨ob, hob, ht, ho, hp⟩ | ⟨_, hpe, _⟩⟩
    · obtain ⟨ob', hob', hp', ht', ho', _⟩ := hMs05 cvP ob hRcv hob
      exact ⟨h1, h2, Or.inl ⟨ob', hob', by rw [ht', ht], by rw [ho', ho], by rw [hp', hp]⟩⟩
    · cases hpe
  obtain ⟨_, _, _, _, _, hmCv6⟩ := liveCtor_sep hinv6 (hCtor6 _ _ _ _ hcCv5)
  rw [array64_cons, array64_cons, array64_cons, array64_nil] at hmCv6
  dsimp only [Env.QuotProofs.lkCps, lkFieldGetSpec]
  refine ⟨lpP, _, by
    rw [show cvP + BitVec.ofNat 64 (8 + 1 * 8) = cvP + 8#64 + 8 by rw [BitVec.add_assoc]; rfl]
    fperm hmCv6, ?_⟩
  refine ⟨tyP, _, by
    rw [show cvP + BitVec.ofNat 64 (8 + 2 * 8) = cvP + 8#64 + 8 + 8 by
      rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
    fperm hmCv6, ?_⟩
  -- **CALL 4 (`lk_sf_v2_ad_check(val, [])`)**
  dsimp only [Env.QuotProofs.lkExpValCps, Env.QuotProofs.lkCps, v2TcExprCallSpec]
  obtain ⟨Rop4, hmop4, hUpd4⟩ := hOpsUpdErr (err1 := 0#32) hPre6a
  refine ⟨pChk, ctxRaw, 0#32, _, by rw [show opsRaw + 0#64 = opsRaw by simp]; fperm hmop4,
    fun mw4 hmw4 => ?_⟩
  have hPre6z := hUpd4 mw4 (by rw [show opsRaw + 0#64 = opsRaw by simp] at hmw4; fperm hmw4)
  have hlp5 : LiveLpsIn H5 lpP [] := by rw [hlp1]; rfl
  let Q4 : Post [i64] := fun (valTy, ()) m7 => ∃ err4 H6,
    MsStep R_env R H5 H6 ∧
    (valTy = 0#64 → (SfV2AdPreInv 0 rt 0#64 envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv
      R_env rawBase extInv H6 R A F_ops ⋆ cell (t := i32) (opsRaw + 48#64) err4) m7) ∧
    (valTy ≠ 0#64 → LiveExprIn H6 valTy (kfUnsatValTy claimRet) ∧
      (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env rawBase
        envPin extInv H6 (rcAdd1 R valTy) A F_ops ⋆ cell (t := i32) (opsRaw + 48#64) err4) m7)
  refine ⟨Q4, hΨAd (Or.inl ⟨rfl, rfl⟩)
    (kf_adCheck_thmVal_ok api ro hΨtcM hΨLe (by omega) hHooksNe hCb0 hFuel hPins hRecs hEqEnv
      hRawOrig (by rw [ite_eq_right hOps48Ne]; exact hPre6z) hval5 hRval5 hlp5
      fun valTy err4 H6 m7 hMs6 hT6 hF6 =>
        ⟨err4, H6, hMs6, fun h0 => by have := hF6 h0; rwa [ite_eq_right hOps48Ne] at this,
         fun hnz => ⟨(hT6 hnz).1, by have hp := (hT6 hnz).2; rwa [ite_eq_right hOps48Ne] at hp⟩⟩),
    fun valTy m7 ⟨err4, H6, hMs6, hF6, hT6⟩ => ?_⟩
  by_cases hv0 : valTy = 0#64
  · subst hv0
    refine ⟨err4, _, by fperm (hF6 rfl), ?_⟩
    rw [ite_eq_left (Or.inr rfl), ite_eq_right (by decide)]; simp only [↓reduceIte]
    exact hErrQ _ m7 (by
      by_cases he : err4 ≠ 0#32
      · rw [ite_eq_left he]; exact he
      · rw [ite_eq_right he]; decide)
  obtain ⟨hvtL, hPre7⟩ := hT6 hv0
  refine ⟨err4, _, by fperm hPre7, ?_⟩
  by_cases herr4 : err4 ≠ 0#32
  · rw [ite_eq_left (Or.inl herr4), ite_eq_left hv0]
    exact kfd_dec_kfPre (extInv := extInv) hExtM hExtF hPre7 fun _ m7' _ _ _ => by
      simp only [↓reduceIte]; exact hErrQ _ m7' (by rw [ite_eq_left herr4]; exact herr4)
  have herr40 : err4 = 0#32 := Decidable.of_not_not herr4; subst herr40
  rw [ite_eq_right (by simp [hv0])]; simp only [Bool.true_eq_false, ↓reduceIte]
  have hMs06 : MsStep R_env R H H6 := kfa_msStep_trans_pre_star hPre hMs05 hMs6
  have hty6 : LiveExprIn H6 tyP (kfUnsatThmType claimRet) := liveExprIn_msStep hMs06 hRty htyL
  have hRty6 : RcReachMs R_env (rcAdd1 R valTy) H6 tyP :=
    UnivTcTotalTermBase.rcReachMs_add1 (kfd_rcReachMs_step_pre_star hPre hMs06 hRty)
  have hRvt6 : RcReachMs R_env (rcAdd1 R valTy) H6 valTy :=
    TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
  -- **CALL 5 (`lk_sf_v2_ad_is_def_eq(valTy, ty)` — REAL LIVE KISSAT MODE-V HIT!!)**
  dsimp only [lkExpBoolCps, Env.QuotProofs.lkCps, lkTcIsDefEqExtSpec]
  obtain ⟨Rop5, hmop5, hUpd5⟩ := hOpsUpdErr (err1 := 0#32) hPre7
  refine ⟨pDE, ctxRaw, 0#32, _, by fperm hmop5, fun mw5 hmw5 => ?_⟩
  have hPre7z := hUpd5 mw5 (by fperm hmw5)
  let Q5 : Post [i32] := fun (res, ()) m8 => ∃ err5 H7,
    MsStep R_env (rcAdd1 R valTy) H6 H7 ∧
    (res = 1#32 →
      IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
        (kfUnsatValTyV claimRet) (kfUnsatThmTypeV claimRet) (.sort .zero) ∧
      (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env rawBase
        (lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins) extInv H7 (rcAdd1 R valTy) A
        F_ops ⋆ cell (t := i32) (opsRaw + 48#64) err5) m8) ∧
    (res ≠ 1#32 → res = 0#32 ∧
      (SfV2AdPreInv 0 rt 0#64 envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env rawBase
        extInv H7 (rcAdd1 R valTy) A F_ops ⋆ cell (t := i32) (opsRaw + 48#64) err5) m8)
  refine ⟨Q5, hΨAd (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    (kf_adIsDefEq_valTy_thmType_liveHit_ok (okV := fun _ => True) api apiP ro Ψ_in Ψ_tc Ψ1b
      hΨinM hΨtcM hΨLe hΨNb hCkM hDqM (by omega) hTr hmE hBP hHooksNe hCb0 hFuel hCbBind
      hEnvPin hEnvProbe hPinsEq hEvEq hPins hRecs hEqEnv hRawOrig
      (by rw [ite_eq_right hOps48Ne]; exact hPre7z) hvtL hty6 hRvt6 hRty6
      fun res err5 H7 m8 hMs7 hT7 hF7 =>
        ⟨err5, H7, hMs7,
         fun h1 => ⟨(hT7 h1).1, by have hp := (hT7 h1).2; rwa [ite_eq_right hOps48Ne] at hp⟩,
         fun hn1 => ⟨(hF7 hn1).1, by have hp := (hF7 hn1).2; rwa [ite_eq_right hOps48Ne] at hp⟩⟩),
    fun res m8 ⟨err5, H7, hMs7, hT7, hF7⟩ => ?_⟩
  by_cases hr5 : res = 1#32
  · subst hr5
    obtain ⟨hDefEq, hPre8⟩ := hT7 rfl
    refine ⟨err5, _, by fperm hPre8, ?_⟩
    by_cases herr5 : err5 ≠ 0#32
    · rw [ite_eq_left herr5]; simp only [↓reduceIte]
      exact kfd_dec_kfPre (extInv := extInv) hExtM hExtF hPre8 fun _ m8' _ _ _ =>
        hErrQ err5 m8' herr5
    have herr50 : err5 = 0#32 := Decidable.of_not_not herr5; subst herr50
    rw [ite_eq_right (by decide)]; simp only [Bool.true_eq_false, ↓reduceIte]
    -- Drop `valTy` → `H8`, `m9`, `KfAdPreInv`, then store + Full-CIC extension!
    refine kfd_dec_kfPre (extInv := extInv) hExtM hExtF hPre8 fun H8 m9 hMs8 hPre9 _ => ?_
    have hMs08 : MsStep R_env R H H8 :=
      kfa_msStep_trans_pre_star hPre hMs06
        (kfa_msStep_trans_pre_star_add1 hPre7 (msStep_weaken_add1 hMs7) hMs8)
    -- Full-CIC theorem addition from `hDefEq` (`claimRet = 20`, `WFStd3CastB`, `Unsat`)!
    let lkenv' : LkEnv := LkEnv.mk ((thmNm, .thmInfo (kfUnsatThm thmNm claimRet)) ::
      lkenv.constants) lkenv.quotInit lkenv.trustLevel
    have hAdd : lkenv.addConst (.thmInfo (kfUnsatThm thmNm claimRet)) = some lkenv' := by
      unfold LkEnv.addConst LkEnv.contains
      simp [LkConstInfo.name, LkConstInfo.toConstantVal, kfUnsatThm, hNotFound, lkenv']
    have hEq20 : claimRet = 20 := kfd_claimRet_eq_20_of_defEq hTr hPins hRecs hEqEnv hDefEq
    have hCic := kfThm_addConst_fullCic hTr hAl hPins hRecs hEqEnv hHook hAdd hDefEq
    dsimp only [Env.QuotProofs.lkCps, lkEnvStoreConstSpec]
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hStore H8 m9 0#32 hMs08 hPre9 (fun (rc, ()) m10 => Q (rc, ()) m10)
      fun rc m10 => by
        by_cases hrc0 : rc = 0#32
        · subst hrc0
          exact hQ 0#32 m10 fun _ =>
            ⟨hEq20, _, _, _, lkenv', hAdd,
              hCic.1, hCic.2.1, hCic.2.2.1, hCic.2.2.2.1,
              hCic.2.2.2.2.1, hCic.2.2.2.2.2.1, hCic.2.2.2.2.2.2⟩
        · exact hErrQ rc m10 hrc0
  · -- `res ≠ 1#32` (`false` or `error`): `lk_env_add_decl` rejects with non-zero rc!
    obtain ⟨hres0, hSf8⟩ := hF7 hr5; subst hres0
    refine ⟨err5, _, by fperm hSf8, ?_⟩
    have hDecMs : ∀ {errCode : BitVec 32}, errCode ≠ 0#32 →
        lkDecExtCoreSpec (rt, valTy, ()) m8 (fun _ m8' => Q (errCode, ()) m8')
          (fun _ _ _ _ => False) := fun {errCode} hec => by
      obtain ⟨mA, mE, hu, hd, hSf, hmE⟩ := sep_iff.mp hSf8
      rcases hSf with ⟨_, _, _, _, _, _, mF, mExt, mEnv, H_sub, H_real, cs, R_pin, R_ext, A_ext,
        ngPfx, ngIdx, pfxNm, _, hmF, _, hFrA, hmExt, _, hRaw, _, _, _, _, _, hwf, hnd, hmd, hmpz,
        hmpzLe, hcsSz, hrc, hLive, hcsWf, _, _, hm0⟩
      let R_t0 : BitVec 64 → Nat := fun p =>
        ((rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) + R_ext p) +
        rcFull R_env R p
      have hReq : (fun p => ((rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) +
          R_ext p) + rcFull R_env (rcAdd1 R valTy) p) = rcAdd1 R_t0 valTy := by
        funext p; dsimp only [R_t0, rcAdd1, rcFull]; split <;> omega
      exact lkAlgLe_dec
        (sfV2AdBridge_extFramed_pre (stRaw := stRaw) (rt := rt) (pool := 0#64) (envP := envP)
          (envVer := envVer) (ngPfx := ngPfx) (ngIdx := ngIdx)
          (R_rest := sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆ Eq mE) hRaw (hExtF hmExt)
          hcsWf hFrA)
        (hReq ▸ (⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩ : LkAlgHeapInvLe 0 H_real _))
        (by have h0 := sep_iff.mpr ⟨mA, mE, hu, hd, hm0, rfl⟩; fperm h0)
        fun _ _ m8' _ _ _ _ => hErrQ errCode m8' hec
    by_cases herr5 : err5 ≠ 0#32
    · rw [ite_eq_left herr5]; simp only [↓reduceIte]; exact hDecMs herr5
    · rw [ite_eq_right herr5]; simp only [Bool.true_eq_false, ↓reduceIte, ne_eq,
        not_true_eq_false, decide_false]
      exact hDecMs (by decide)

private theorem kfd_opsUpdErr
    {bud env oc lkenv}
    {rt envP envVer stRaw ctxRaw opsRaw hooks mrd fuel pChk pES pIP pDE pAI : BitVec 64}
    {le pad err0 err1 : BitVec 32} {R_env : BitVec 64 → Nat}
    {rawBase : AllocMap} {envPin : Mem 64 → Prop}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {H' : LkHeapMap} {R' : BitVec 64 → Nat} {A : AllocMap} {F_rest : Mem 64 → Prop} {m' : Mem 64}
    (hP : (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
      rawBase envPin extInv H' R' A
      (cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
       cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
       cell64 (opsRaw + 40#64) ctxRaw ⋆ F_rest) ⋆ cell (t := i32) (opsRaw + 48#64) err0) m') :
    ∃ R1, (cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
      cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
      cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 48#64) err0 ⋆ R1) m' ∧
      ∀ m'', (cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
        cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
        cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 48#64) err1 ⋆ R1) m'' →
        (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
          rawBase envPin extInv H' R' A
          (cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
           cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
           cell64 (opsRaw + 40#64) ctxRaw ⋆ F_rest) ⋆
          cell (t := i32) (opsRaw + 48#64) err1) m'' := by
  have hCell64Uniq : ∀ {a v m1 m2}, cell64 a v m1 → cell64 a v m2 → m1 = m2 :=
    fun h1 h2 => h1.symm.trans h2
  obtain ⟨mA, mE, hu, hd, hP0, hmE⟩ := sep_iff.mp hP
  rcases hP0 with ⟨h1, h2, h3, h4, h5, mF, mExt, mEnv, H_sub, H_real, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, hHeq, hC, hmF, hAF, hFrA, hmExt, hmEnv, hPinE, hRaw, hSub, h11, h12,
    h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, hm0⟩
  have h0 := sep_iff.mpr ⟨mA, mE, hu, hd, hm0, hmE⟩
  have hmFr : (cell64 opsRaw pChk ⋆ (cell64 (opsRaw + 8#64) pES ⋆
      (cell64 (opsRaw + 16#64) pIP ⋆ (cell64 (opsRaw + 24#64) pDE ⋆
      (cell64 (opsRaw + 32#64) pAI ⋆ (cell64 (opsRaw + 40#64) ctxRaw ⋆ F_rest)))))) mF := by
    fperm hmF
  obtain ⟨m0, m1, hu0, hd0, h0c, hm1⟩ := sep_iff.mp hmFr
  obtain ⟨m2, m3, hu2, hd2, h2c, hm3⟩ := sep_iff.mp hm1
  obtain ⟨m4, m5, hu4, hd4, h4c, hm5⟩ := sep_iff.mp hm3
  obtain ⟨m6, m7, hu6, hd6, h6c, hm7⟩ := sep_iff.mp hm5
  obtain ⟨m8, m9, hu8, hd8, h8c, hm9⟩ := sep_iff.mp hm7
  obtain ⟨m10, mRestF, hu10, hd10, h10c, hmRestF⟩ := sep_iff.mp hm9
  have hmFsp : (cell64 opsRaw pChk ⋆ (cell64 (opsRaw + 8#64) pES ⋆
      (cell64 (opsRaw + 16#64) pIP ⋆ (cell64 (opsRaw + 24#64) pDE ⋆
      (cell64 (opsRaw + 32#64) pAI ⋆ (cell64 (opsRaw + 40#64) ctxRaw ⋆ Eq mRestF)))))) mF :=
    sep_iff.mpr ⟨m0, m1, hu0, hd0, h0c, sep_iff.mpr ⟨m2, m3, hu2, hd2, h2c,
      sep_iff.mpr ⟨m4, m5, hu4, hd4, h4c, sep_iff.mpr ⟨m6, m7, hu6, hd6, h6c,
        sep_iff.mpr ⟨m8, m9, hu8, hd8, h8c, sep_iff.mpr ⟨m10, mRestF, hu10, hd10, h10c, rfl⟩⟩⟩⟩⟩⟩
  have hComb := sep_mono (P := Eq mF) (fun _ hx => hx ▸ hmFsp) (by fperm h0 : (Eq mF ⋆ _) m')
  refine ⟨Eq mRestF ⋆ LkTwoZoneExtInv rt H_real LkPersistMap.empty
    (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A) ⋆
    sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆ cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆
    cell64 (stRaw + 16#64) envP ⋆ lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
    cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆ Eq mEnv ⋆ Eq mExt,
    by fperm hComb, fun m'' hm'' => ?_⟩
  obtain ⟨mF', mTail', huT, hdT, hmF'sp, hmTail'⟩ := sep_iff.mp (by fperm hm'' :
    ((cell64 opsRaw pChk ⋆ (cell64 (opsRaw + 8#64) pES ⋆ (cell64 (opsRaw + 16#64) pIP ⋆
      (cell64 (opsRaw + 24#64) pDE ⋆ (cell64 (opsRaw + 32#64) pAI ⋆
      (cell64 (opsRaw + 40#64) ctxRaw ⋆ Eq mRestF)))))) ⋆ _) m'')
  have hmF'Eq : mF' = mF := by
    obtain ⟨a0, a1, ha0, _, ha0c, ha1⟩ := sep_iff.mp hmF'sp
    obtain ⟨a2, a3, ha2, _, ha2c, ha3⟩ := sep_iff.mp ha1
    obtain ⟨a4, a5, ha4, _, ha4c, ha5⟩ := sep_iff.mp ha3
    obtain ⟨a6, a7, ha6, _, ha6c, ha7⟩ := sep_iff.mp ha5
    obtain ⟨a8, a9, ha8, _, ha8c, ha9⟩ := sep_iff.mp ha7
    obtain ⟨a10, aR, ha10, _, ha10c, haR⟩ := sep_iff.mp ha9
    rw [hCell64Uniq ha0c h0c] at ha0; rw [hCell64Uniq ha2c h2c] at ha2
    rw [hCell64Uniq ha4c h4c] at ha4; rw [hCell64Uniq ha6c h6c] at ha6
    rw [hCell64Uniq ha8c h8c] at ha8; rw [hCell64Uniq ha10c h10c] at ha10
    rw [← haR, hu10] at ha10; rw [← ha10, hu8] at ha8
    rw [← ha8, hu6] at ha6; rw [← ha6, hu4] at ha4; rw [← ha4, hu2] at ha2
    rw [← ha2, hu0] at ha0; exact ha0.symm
  have hPack : ((LkTwoZoneExtInv rt H_real LkPersistMap.empty
      (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A) ⋆
    sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆ cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆
    cell64 (stRaw + 16#64) envP ⋆ lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
    cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF) ⋆
    cell (t := i32) (opsRaw + 48#64) err1) m'' := by
    have h0' := sep_iff.mpr ⟨mF', mTail', huT, hdT, hmF'Eq.symm, hmTail'⟩; fperm h0'
  obtain ⟨mA', mE', hu', hd', hmA', hmE'⟩ := sep_iff.mp hPack
  exact sep_iff.mpr ⟨mA', mE', hu', hd',
    ⟨h1, h2, h3, h4, h5, mF, mExt, mEnv, H_sub, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx,
     pfxNm, hHeq, hC, hmF, hAF, hFrA, hmExt, hmEnv, hPinE, hRaw, hSub, h11, h12, h13, h14, h15,
     h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, hmA'⟩, hmE'⟩

/-- **ZERO-`hToCic` Real Compiled `lk_env_add_decl` (`.thmDecl`) on `kfUnsatThmDecl thmNm claimRet`
With REAL LIVE Kissat Mode-V `bv_solve_bytes_buf` HIT (`kf_envAddDecl_thm_liveKissat_sound`):**

Executes the REAL compiled `foldFnEnv ro Ψ_ad Γ0 lkAddDecl_fns "lk_env_add_decl"` on
`kfUnsatThmDecl thmNm claimRet` (for ARBITRARY `thmNm`, ARBITRARY `claimRet : Nat` — including
both valid `claimRet = 20` AND forged `claimRet ≠ 20`!), under LIVE Kissat Mode-V hooks
(`hooks ≠ 0#64`), with **ZERO `hToCic`, ZERO `hHitToDyn`, ZERO `hPrfTy`, ZERO `hJitExec`,
ZERO `TcLower*InvH`** (taking arch-free `hCbBind` / `hΨAd` / `hStore` bindings):
- Calls 1–4 (`lk_sf_v2_ad_check(ty)`, `lk_sf_v2_ad_ensure_sort`, `lk_sf_v2_ad_is_prop(ty)`,
  `lk_sf_v2_ad_check(val)`) run in REAL compiled `semL2 Γ1b`,
- Call 5 (`lk_sf_v2_ad_is_def_eq(valTy, ty)`) runs REAL LIVE Kissat Mode-V `bv_solve_bytes_buf`
  HIT at unrestricted `kf` (`128`),
- Whenever `lk_env_add_decl` returns `rc = 0#32`:
  - **`claimRet = 20`** is forced (forged claims are mathematically impossible to accept!),
  - **`∃ budSub' bud' env' lkenv'`** extending `(env, lkenv)` with `kfUnsatThmDecl thmNm claimRet`
    satisfying Full-CIC **`WFStd3CastB ∧ TrEnvCastB ∧ EnvFreshAligned ∧ env.LE env' ∧
    LkEnvContainsDecl ∧ VEnvContainsDecl ∧ kissatUnsatExpr.Unsat`**! -/
public theorem kf_envAddDecl_thm_liveKissat_sound
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {semL2P : Env → Env} {stepCostP minFloorP maxBP : Nat} {semAtP : Env → Nat → Env}
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_in Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΨtcM : ∀ p a b, SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (hB26 : minFloor + 26 * stepCost ≤ maxB)
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt envP envVer stRaw ctxRaw opsRaw hooks mrd fuel declPtr : BitVec 64}
    {pChk pES pIP pDE pAI : BitVec 64}
    {le pad oldErr : BitVec 32} {R_env : BitVec 64 → Nat}
    {rawBase rawOuter : AllocMap} {envPin : Mem 64 → Prop}
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {rest : Bag} {F_outer F_rest : Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {thmNm : LkName} {claimRet : Nat}
    {m : Mem 64} {Q : Post [i32]}
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hAl : EnvFreshAligned lkenv env)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hHooksNe : hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64) (hFuel : fuel.toNat ≤ 128)
    (hOpsNe : opsRaw ≠ 0#64) (hOps48Ne : opsRaw + 48#64 ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
        "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ_tc pAccelCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hEnvPin : ∀ mEnv, envPin mEnv →
      lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins mEnv)
    (hEnvProbe : ∀ mEnv, envPin mEnv →
      ∀ es cap slots R0, (cell64 envP es ⋆ cell64 (envP + 8#64) cap ⋆
        Env.Spec.lkEnvEntriesMem es slots ⋆ R0) mEnv →
        slots.length = cap.toNat → LkEnvProbeWf (slots.map lkEnvEntryToSlot))
    (hPinsEq : mvM.pins =
      ((kwPinSpecs kissatWorkCap8K 20).map fun p => ⟨p.name, p.expected, p.pinKind⟩))
    (hEvEq : mvM.evalWpName = some (lkStrName1 "evalNativeBinRc"))
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20))
    (hRecs : V2KissatPinnedEnvRecsOk bud env) (hEqEnv : KfEqEnvOk bud lkenv)
    (hHook : RespectsStdHooks
      (.thm (lkNameToVName thmNm) 0 (kfUnsatThmTypeV claimRet) (kfUnsatThmValV claimRet)))
    (hRawOrig : ∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
      lkEnvLiveMemVerCov Hx R_env envP envVer lkenv mE → q ∈ mE)
    (hStore : ∀ (H' : LkHeapMap) (m' : Mem 64) (errS : BitVec 32),
      MsStep R_env R H H' →
      (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase (lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins)
        (SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
          pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32)
        H' R A
        (cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
         cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
         cell64 (opsRaw + 40#64) ctxRaw ⋆ F_rest) ⋆
        cell (t := i32) (opsRaw + 48#64) errS) m' →
      ∀ (P_st : Post [i32]),
        (∀ rc m'', P_st (rc, ()) m'') →
        lkCps v2EnvAddConstSpec (rt, 0#64, envP, declPtr, ())
          (fun (rc, ()) m1 =>
            if rc ≠ 0#32 then P_st (Env.QuotProofs.lkQuotErrOfEnvRc rc, ()) m1
            else lkCps v2EnvUpdateCleanSingleSpec (rt, 0#64, envP, declPtr, ())
              (fun _ m2 => P_st (0#32, ()) m2) m1) m')
    (hPre : (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
      rawBase envPin
      (SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32)
      H R A
      (cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
       cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
       cell64 (opsRaw + 40#64) ctxRaw ⋆ F_rest) ⋆
      cell (t := i32) (opsRaw + 48#64) oldErr) m)
    (hDecl : LiveDeclIn H declPtr (kfUnsatThmDecl thmNm claimRet))
    (hRdecl : RcReachMs R_env R H declPtr)
    (hQ : ∀ (rc : BitVec 32) (m' : Mem 64),
      (rc = 0#32 →
        claimRet = 20 ∧
        ∃ (budSub' bud' : VBudget) (env' : Spec.VEnv) (lkenv' : LkEnv),
          lkenv.addConst (.thmInfo (kfUnsatThm thmNm claimRet)) = some lkenv' ∧
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
          LkEnvContainsDecl lkenv' (kfUnsatThmDecl thmNm claimRet) ∧
          VEnvContainsDecl env' (kfUnsatThmDecl thmNm claimRet) ∧
          kissatUnsatExpr.Unsat) →
      Q (rc, ()) m') :
    foldFnEnv ro Ψ_ad Γ0 lkAddDecl_fns "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, 0#64, envP, declPtr, 1#32, opsRaw, ()) m Q (fun _ _ _ _ => False) := by
  let extInv := SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig
    nbCtx pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32
  let F_ops : Mem 64 → Prop :=
    cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
    cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
    cell64 (opsRaw + 40#64) ctxRaw ⋆ F_rest
  have hExtM : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0 := fun hle h => khd_extInv_mono hle h
  have hExtF : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0) :=
    fun h => khd_extInv_framed h
  have hErrQ : ∀ (e : BitVec 32) (m' : Mem 64), e ≠ 0#32 → Q (e, ()) m' := fun e m' he =>
    hQ e m' (fun h => absurd h he)
  have hOpsCells : ∀ {H' R' errS m'},
      (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env rawBase
        envPin extInv H' R' A F_ops ⋆ cell (t := i32) (opsRaw + 48#64) errS) m' →
      ∃ Ro, (cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
        cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
        cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 48#64) errS ⋆ Ro) m' :=
    fun hP => let ⟨R1, h1, _⟩ := kfd_opsUpdErr (err1 := 0#32) hP; ⟨R1, h1⟩
  have hOpsUpdErr : ∀ {H' R' err0 err1 m'},
      (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env rawBase
        envPin extInv H' R' A F_ops ⋆ cell (t := i32) (opsRaw + 48#64) err0) m' →
      ∃ R1, (cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
        cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
        cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 48#64) err0 ⋆ R1) m' ∧
        ∀ m'', (cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
          cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
          cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 48#64) err1 ⋆ R1) m'' →
          (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
            rawBase envPin extInv H' R' A F_ops ⋆ cell (t := i32) (opsRaw + 48#64) err1) m'' :=
    fun hP => kfd_opsUpdErr hP
  apply v2AdPost_has_env_add_decl_v2 ro Ψ_ad hxb hL1
  dsimp only [v2EnvAddDeclNonIndSpec, lkCWrapVoidSpec, Env.QuotProofs.lkCps, lkCps,
    lkLeanAddDeclExtSpec]
  have ⟨hrtNe, henvNe⟩ : rt ≠ 0#64 ∧ envP ≠ 0#64 := by
    obtain ⟨_, _, _, _, hP, _⟩ := sep_iff.mp hPre; exact ⟨hP.2.2.1, hP.2.2.2.1⟩
  rcases hDecl with ⟨tvP, hcDecl, ⟨cvP, valP, _, hcTv,
    ⟨nmP, lpP, tyP, hcCv, hnmL, hlpL, htyL⟩, hvalL, _⟩⟩
  have hdeclNe : declPtr ≠ 0#64 := hcDecl.1
  have hdeclNs : isTaggedScalar declPtr = false := hcDecl.2.1
  rw [ite_eq_right (by simp [hrtNe, henvNe, hdeclNe])]
  obtain ⟨H_real0, hinv0, _, _, _, hCtor0⟩ := kfd_pre_liveHeapInv hPre
  have hHdrDecl := liveCtor_sep hinv0 (hCtor0 _ _ _ _ hcDecl)
  obtain ⟨hdrD, _, htgD, _, _, hmD⟩ := hHdrDecl
  have htgD2 : hdrD.tag.setWidth 32 = 2#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdrD.tag.isLt; omega), htgD]; decide
  dsimp only [lkObjTagSpec]; rw [ite_eq_right (by simp [hdeclNs])]
  refine ⟨hdrD, _, by fperm hmD, ?_⟩
  rw [htgD2, ite_eq_right (by decide), ite_eq_right (by simp [hdeclNs]), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_left rfl]
  -- Now inside `lkLeanAddThmGenSpec`:
  dsimp only [lkLeanAddThmGenSpec]
  rw [ite_eq_right (by simp [hrtNe, henvNe, hdeclNe, hdeclNs])]
  dsimp only [Env.QuotProofs.lkCps, lkObjTagSpec]; rw [ite_eq_right (by simp [hdeclNs])]
  refine ⟨hdrD, _, by fperm hmD, ?_⟩
  rw [htgD2, ite_eq_right (by decide)]
  -- `lkFieldGetSpec 0` on `declPtr` → `tvP`
  dsimp only [lkFieldGetSpec]
  rw [array64_cons, array64_nil] at hmD
  refine ⟨tvP, _, by fperm hmD, ?_⟩
  rw [ite_eq_left (by decide), ite_eq_right hOpsNe]
  obtain ⟨Ro0, hmo0⟩ := hOpsCells hPre
  refine ⟨pIP, _, by fperm hmo0, ?_⟩
  by_cases hpIP0 : pIP = 0#64
  · rw [ite_eq_left hpIP0]; exact hErrQ 13#32 m (by decide)
  rw [ite_eq_right hpIP0]
  -- Extract `cvP`, `tyP`, `valP` from `tvP` and `cvP`
  obtain ⟨_, _, _, _, _, hmTv⟩ := liveCtor_sep hinv0 (hCtor0 _ _ _ _ hcTv)
  obtain ⟨_, _, _, _, _, hmCv⟩ := liveCtor_sep hinv0 (hCtor0 _ _ _ _ hcCv)
  rw [array64_cons, array64_cons, array64_cons, array64_nil] at hmTv
  rw [array64_cons, array64_cons, array64_cons, array64_nil] at hmCv
  -- `lkCtorGetSpec(tvP, 0)` → `cvP`
  dsimp only [lkCtorGetSpec]
  refine ⟨cvP, _, by
    rw [show tvP + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< 3) = tvP + 8#64 by simp]
    fperm hmTv, ?_⟩
  -- `lkFieldGetSpec 2 (cvP)` → `tyP`
  dsimp only [Env.QuotProofs.lkCps, lkFieldGetSpec]
  refine ⟨tyP, _, by
    rw [show cvP + BitVec.ofNat 64 (8 + 2 * 8) = cvP + 8#64 + 8 + 8 by
      rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
    fperm hmCv, ?_⟩
  -- `lkFieldGetSpec 1 (tvP)` → `valP`
  refine ⟨valP, _, by
    rw [show tvP + BitVec.ofNat 64 (8 + 1 * 8) = tvP + 8#64 + 8 by rw [BitVec.add_assoc]; rfl]
    fperm hmTv, ?_⟩
  -- Reachability of `tvP`, `cvP`, `nmP`, `lpP`, `tyP`, `valP`:
  have hRtv : RcReachMs R_env R H tvP :=
    TwoZoneReach.step hRdecl (Or.inl ⟨_, _, _, hcDecl, by simp⟩)
  have hRcv : RcReachMs R_env R H cvP := TwoZoneReach.step hRtv (Or.inl ⟨_, _, _, hcTv, by simp⟩)
  have hRval : RcReachMs R_env R H valP :=
    TwoZoneReach.step hRtv (Or.inl ⟨_, _, _, hcTv, by simp⟩)
  have hRty : RcReachMs R_env R H tyP := TwoZoneReach.step hRcv (Or.inl ⟨_, _, _, hcCv, by simp⟩)
  -- === Step A: `v2LeanCheckConstantValSpec` (Name check + Calls 1 & 2) ===
  dsimp only [Env.QuotProofs.lkExpVoidCps, Env.QuotProofs.lkCps, v2LeanCheckConstantValSpec]
  have hcvNe : cvP ≠ 0#64 := hcCv.1
  have hcvNs : isTaggedScalar cvP = false := hcCv.2.1
  rw [ite_eq_right (by simp [hrtNe, henvNe, hcvNe, hcvNs]), ite_eq_right hOpsNe]
  refine ⟨pChk, pES, _, by fperm hmo0, ?_⟩
  by_cases hfn0 : pChk = 0#64 ∨ pES = 0#64
  · rw [ite_eq_left hfn0]; simp only [↓reduceIte]; exact hErrQ 13#32 m (by decide)
  rw [ite_eq_right hfn0]
  dsimp only [lkFieldGetSpec]
  refine ⟨nmP, _, by fperm hmCv, ?_⟩
  refine ⟨lpP, _, by
    rw [show cvP + BitVec.ofNat 64 (8 + 1 * 8) = cvP + 8#64 + 8 by rw [BitVec.add_assoc]; rfl]
    fperm hmCv, ?_⟩
  refine ⟨tyP, _, by
    rw [show cvP + BitVec.ofNat 64 (8 + 2 * 8) = cvP + 8#64 + 8 + 8 by
      rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
    fperm hmCv, ?_⟩
  -- `lkCheckNameLocalSpec`: proves `lkenv.find? thmNm = none` on `e1 = 0#32`!
  refine kfd_checkName_thm_ok hEnvProbe hPre hnmL fun e1 hFresh => ?_
  dsimp only [Env.QuotProofs.lkExpVoidCps, Env.QuotProofs.lkCps, lkExpectOkRcSpec]
  by_cases he1 : e1 ≠ 0#32
  · rw [ite_eq_left he1]; simp only [↓reduceIte]; exact hErrQ e1 m he1
  have he10 : e1 = 0#32 := Decidable.of_not_not he1; subst he10
  rw [ite_eq_right (by decide)]; simp only [Bool.true_eq_false, ↓reduceIte]
  have hNotFound : lkenv.find? thmNm = none := hFresh rfl
  -- `lkCheckDupUnivParamsSpec` on `lpP = 1#64` (`[]`) → `0#32`
  have hlp1 : lpP = 1#64 := hlpL
  dsimp only [lkCheckDupUnivParamsSpec]
  rw [hlp1, ite_eq_right (by decide)]
  refine ⟨[], by unfold lkUpNameListAt; decide, ?_⟩
  dsimp only [Env.QuotProofs.lkExpVoidCps, Env.QuotProofs.lkCps, lkExpectOkRcSpec]
  rw [ite_eq_left (List.nodup_nil), ite_eq_right (by decide)]
  simp only [Bool.true_eq_false, ↓reduceIte]
  -- `v2ExprCheckStructSpec(ty)`
  refine kfd_pre_exprStruct_ok hExtF hPre htyL hRty fun e3s m1 hPre1 => ?_
  dsimp only [Env.QuotProofs.lkExpVoidCps, Env.QuotProofs.lkCps, lkExpectOkRcSpec]
  by_cases he3s : e3s ≠ 0#32
  · rw [ite_eq_left he3s]; simp only [↓reduceIte]; exact hErrQ e3s m1 he3s
  rw [ite_eq_right he3s]; simp only [Bool.true_eq_false, ↓reduceIte]
  -- `lkCheckNoMVarNoFVarSpec(ty)` & `lkCheckNoLooseBVarsSpec(ty)`
  refine kfd_pre_noMVarFVar_ok hPre1 htyL fun e3 => ?_
  dsimp only [Env.QuotProofs.lkExpVoidCps, Env.QuotProofs.lkCps, lkExpectOkRcSpec]
  by_cases he3 : e3 ≠ 0#32
  · rw [ite_eq_left he3]; simp only [↓reduceIte]; exact hErrQ e3 m1 he3
  rw [ite_eq_right he3]; simp only [Bool.true_eq_false, ↓reduceIte]
  refine kfd_pre_noLooseBVars_ok hPre1 htyL fun e4 => ?_
  dsimp only [Env.QuotProofs.lkExpVoidCps, Env.QuotProofs.lkCps, lkExpectOkRcSpec]
  by_cases he4 : e4 ≠ 0#32
  · rw [ite_eq_left he4]; simp only [↓reduceIte]; exact hErrQ e4 m1 he4
  rw [ite_eq_right he4]; simp only [Bool.true_eq_false, ↓reduceIte]
  -- **CALL 1 (`lk_sf_v2_ad_check(ty, [])`)**
  dsimp only [Env.QuotProofs.lkExpValCps, Env.QuotProofs.lkCps, v2TcExprCallSpec]
  obtain ⟨Rop1, hmop1, hUpd1⟩ := hOpsUpdErr (err1 := 0#32) hPre1
  refine ⟨pChk, ctxRaw, oldErr, _, by rw [show opsRaw + 0#64 = opsRaw by simp]; fperm hmop1,
    fun mw1 hmw1 => ?_⟩
  have hPre1z := hUpd1 mw1 (by rw [show opsRaw + 0#64 = opsRaw by simp] at hmw1; fperm hmw1)
  let Q1 : Post [i64] := fun (sortE, ()) m2 => ∃ err1 H1,
    MsStep R_env R H H1 ∧
    (sortE = 0#64 → (SfV2AdPreInv 0 rt 0#64 envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv
      R_env rawBase extInv H1 R A F_ops ⋆ cell (t := i32) (opsRaw + 48#64) err1) m2) ∧
    (sortE ≠ 0#64 → LiveExprIn H1 sortE (.sort .zero) ∧
      (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env rawBase
        envPin extInv H1 (rcAdd1 R sortE) A F_ops ⋆ cell (t := i32) (opsRaw + 48#64) err1) m2)
  refine ⟨Q1, hΨAd (Or.inl ⟨rfl, rfl⟩)
    (kf_adCheck_thmType_ok api ro hΨtcM hΨLe hB26 hHooksNe hCb0 hFuel hPins hRecs hEqEnv hRawOrig
      (by rw [ite_eq_right hOps48Ne]; exact hPre1z) htyL hRty (by rw [← hlp1]; exact hlpL)
      fun sortE err1 H1 m2 hMs1 hT1 hF1 =>
        ⟨err1, H1, hMs1, fun h0 => by have := hF1 h0; rwa [ite_eq_right hOps48Ne] at this,
         fun hnz => ⟨(hT1 hnz).1, by have hp := (hT1 hnz).2; rwa [ite_eq_right hOps48Ne] at hp⟩⟩),
    fun sortE m2 ⟨err1, H1, hMs1, hF1, hT1⟩ => ?_⟩
  by_cases hs0 : sortE = 0#64
  · subst hs0
    refine ⟨err1, _, by fperm (hF1 rfl), ?_⟩
    rw [ite_eq_left (Or.inr rfl), ite_eq_right (by decide)]; simp only [↓reduceIte]
    exact hErrQ _ m2 (by
      by_cases he : err1 ≠ 0#32
      · rw [ite_eq_left he]; exact he
      · rw [ite_eq_right he]; decide)
  obtain ⟨hsortL, hPre2⟩ := hT1 hs0
  refine ⟨err1, _, by fperm hPre2, ?_⟩
  by_cases herr1 : err1 ≠ 0#32
  · rw [ite_eq_left (Or.inl herr1), ite_eq_left hs0]
    exact kfd_dec_kfPre (extInv := extInv) hExtM hExtF hPre2 fun _ m2' _ _ _ => by
      simp only [↓reduceIte]; exact hErrQ _ m2' (by rw [ite_eq_left herr1]; exact herr1)
  have herr10 : err1 = 0#32 := Decidable.of_not_not herr1; subst herr10
  rw [ite_eq_right (by simp [hs0])]; simp only [Bool.true_eq_false, ↓reduceIte]
  -- **CALL 2 (`lk_sf_v2_ad_ensure_sort(sortE, ty)`)**
  obtain ⟨Rop2, hmop2, hUpd2⟩ := hOpsUpdErr (err1 := 0#32) hPre2
  refine ⟨pES, ctxRaw, 0#32, _, by fperm hmop2, fun mw2 hmw2 => ?_⟩
  have hPre2z := hUpd2 mw2 (by fperm hmw2)
  let Q2 : Post [i64] := fun (ens, ()) m3 => ∃ err2 H2,
    MsStep R_env (rcAdd1 R sortE) H1 H2 ∧
    (ens = 0#64 → (SfV2AdPreInv 0 rt 0#64 envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv
      R_env rawBase extInv H2 (rcAdd1 R sortE) A F_ops ⋆
      cell (t := i32) (opsRaw + 48#64) err2) m3) ∧
    (ens ≠ 0#64 → ens = sortE ∧ LiveExprIn H2 ens (.sort .zero) ∧
      (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env rawBase
        envPin extInv H2 (rcAdd1 (rcAdd1 R sortE) ens) A F_ops ⋆
        cell (t := i32) (opsRaw + 48#64) err2) m3)
  refine ⟨Q2, hΨAd (Or.inr (Or.inl ⟨rfl, rfl⟩))
    (kf_adEnsureSort_prop_ok (extInv := extInv) api ro hΨtcM hΨLe (by omega) hExtM hExtF hFuel
      hRawOrig (by rw [ite_eq_right hOps48Ne]; exact hPre2z) hsortL
      (TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))
      fun ens err2 H2 m3 hMs2 hT2 hF2 =>
        ⟨err2, H2, hMs2, fun h0 => by have := hF2 h0; rwa [ite_eq_right hOps48Ne] at this,
         fun hnz => ⟨(hT2 hnz).1, (hT2 hnz).2.1,
           by have hp := (hT2 hnz).2.2; rwa [ite_eq_right hOps48Ne] at hp⟩⟩),
    fun ens m3 ⟨err2, H2, hMs2, hF2, hT2⟩ => ?_⟩
  by_cases he0 : ens = 0#64
  · subst he0
    refine ⟨err2, _, by fperm (hF2 rfl), ?_⟩
    rw [ite_eq_left (Or.inr rfl), ite_eq_right (by decide)]
    -- `lkDecExtCoreSpec` drops `sortE` using `SfV2AdPreInv`!
    obtain ⟨mA, mE, hu, hd, hSf, hmE⟩ := sep_iff.mp (hF2 rfl)
    rcases hSf with ⟨_, _, _, _, _, _, mF, mExt, mEnv, H_sub, H_real, cs, R_pin, R_ext, A_ext,
      ngPfx, ngIdx, pfxNm, _, hmF, _, hFrA, hmExt, _, hRaw, _, _, _, _, _, hwf, hnd, hmd, hmpz,
      hmpzLe, hcsSz, hrc, hLive, hcsWf, _, _, hm0⟩
    let R_t0 : BitVec 64 → Nat := fun p =>
      ((rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) + R_ext p) +
      rcFull R_env R p
    have hReq : (fun p => ((rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) +
        R_ext p) + rcFull R_env (rcAdd1 R sortE) p) = rcAdd1 R_t0 sortE := by
      funext p; dsimp only [R_t0, rcAdd1, rcFull]; split <;> omega
    exact lkAlgLe_dec
      (sfV2AdBridge_extFramed_pre (stRaw := stRaw) (rt := rt) (pool := 0#64) (envP := envP)
        (envVer := envVer) (ngPfx := ngPfx) (ngIdx := ngIdx)
        (R_rest := sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆ Eq mE) hRaw (hExtF hmExt) hcsWf
        hFrA)
      (hReq ▸ (⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩ : LkAlgHeapInvLe 0 H_real _))
      (by have h0 := sep_iff.mpr ⟨mA, mE, hu, hd, hm0, rfl⟩; fperm h0)
      fun _ _ m3' _ _ _ _ => hErrQ _ m3' (by
        by_cases he : err2 ≠ 0#32
        · rw [ite_eq_left he]; exact he
        · rw [ite_eq_right he]; decide)
  obtain ⟨_, _, hPre3⟩ := hT2 he0
  refine ⟨err2, _, by fperm hPre3, ?_⟩
  by_cases herr2 : err2 ≠ 0#32
  · rw [ite_eq_left (Or.inl herr2), ite_eq_left he0]
    exact kfd_dec_kfPre (extInv := extInv) hExtM hExtF hPre3 fun _ m3a _ hPre3a _ =>
      kfd_dec_kfPre (extInv := extInv) hExtM hExtF hPre3a fun _ m3b _ _ _ =>
        hErrQ _ m3b (by rw [ite_eq_left herr2]; exact herr2)
  have herr20 : err2 = 0#32 := Decidable.of_not_not herr2; subst herr20
  rw [ite_eq_right (by simp [he0])]
  -- Drop `ens` and `sortE` cleanly via `kfd_dec_kfPre` × 2!
  refine kfd_dec_kfPre (extInv := extInv) hExtM hExtF hPre3 fun H3 m4 hMs3 hPre4 _ =>
    kfd_dec_kfPre (extInv := extInv) hExtM hExtF hPre4 fun H4 m5 hMs4 hPre5 _ => ?_
  have hMs13 : MsStep R_env (rcAdd1 R sortE) H1 H3 :=
    kfa_msStep_trans_pre_star hPre2 hMs2 hMs3
  have hMs04 : MsStep R_env R H H4 :=
    kfa_msStep_trans_pre_star hPre hMs1
      (kfa_msStep_trans_pre_star_add1 hPre2 (msStep_weaken_add1 hMs13) hMs4)
  have hty4 : LiveExprIn H4 tyP (kfUnsatThmType claimRet) := liveExprIn_msStep hMs04 hRty htyL
  have hRty4 : RcReachMs R_env R H4 tyP := kfd_rcReachMs_step_pre_star hPre hMs04 hRty
  -- === Step B: **CALL 3 (`lk_sf_v2_ad_is_prop(ty)`)** ===
  dsimp only [lkExpBoolCps, Env.QuotProofs.lkCps, lkTcIsPropExtSpec]
  obtain ⟨Rop3, hmop3, hUpd3⟩ := hOpsUpdErr (err1 := 0#32) hPre5
  refine ⟨pIP, ctxRaw, 0#32, _, by fperm hmop3, fun mw3 hmw3 => ?_⟩
  have hPre5z := hUpd3 mw3 (by fperm hmw3)
  let Q3 : Post [i32] := fun (res, ()) m6 => ∃ err3 H5,
    MsStep R_env R H4 H5 ∧
    (res = 1#32 → (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv
      R_env rawBase envPin extInv H5 R A F_ops ⋆ cell (t := i32) (opsRaw + 48#64) err3) m6) ∧
    (res ≠ 1#32 → res = 0#32 ∧ (SfV2AdPreInv 0 rt 0#64 envP envVer stRaw ctxRaw hooks mrd fuel
      le pad lkenv R_env rawBase extInv H5 R A F_ops ⋆ cell (t := i32) (opsRaw + 48#64) err3) m6)
  refine ⟨Q3, hΨAd (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    (kf_adIsProp_thmType_ok (extInv := extInv) api ro hΨtcM hΨLe (by omega) hExtM hExtF hFuel
      hPins hEqEnv hRawOrig (by rw [ite_eq_right hOps48Ne]; exact hPre5z) hty4 hRty4
      fun res err3 H5 m6 hMs5 hT5 hF5 =>
        ⟨err3, H5, hMs5, fun h1 => by have := hT5 h1; rwa [ite_eq_right hOps48Ne] at this,
         fun hn1 => ⟨(hF5 hn1).1, by have hp := (hF5 hn1).2; rwa [ite_eq_right hOps48Ne] at hp⟩⟩),
    fun res m6 ⟨err3, H5, hMs5, hT5, hF5⟩ => ?_⟩
  by_cases hr1 : res = 1#32
  · subst hr1
    refine ⟨err3, _, by fperm (hT5 rfl), ?_⟩
    by_cases herr3 : err3 ≠ 0#32
    · rw [ite_eq_left herr3]; simp only [↓reduceIte]; exact hErrQ err3 m6 herr3
    have herr30 : err3 = 0#32 := Decidable.of_not_not herr3; subst herr30
    rw [ite_eq_right (by decide)]; simp only [Bool.true_eq_false, ↓reduceIte]
    have hPre6 := hT5 rfl
    have hMs05 : MsStep R_env R H H5 := kfa_msStep_trans_pre_star hPre hMs04 hMs5
    have hval5 : LiveExprIn H5 valP (kfUnsatThmVal claimRet) := liveExprIn_msStep hMs05 hRval hvalL
    have hRval5 : RcReachMs R_env R H5 valP := kfd_rcReachMs_step_pre_star hPre hMs05 hRval
    exact kfd_checkValHasType_and_store_ok api apiP ro Ψ_in Ψ_tc Ψ1b Ψ_ad hΨinM hΨtcM hΨLe hΨNb
      hCkM hDqM hB26 hBP hTr hAl hmE hrtNe henvNe hHooksNe hCb0 hFuel hOpsNe hOps48Ne hNotFound
      hlp1 hCbBind hΨAd hEnvPin hEnvProbe hPinsEq hEvEq hPins hRecs hEqEnv hHook
      hRawOrig hStore hPre hcCv hRcv htyL hRty hMs05 hPre6 hval5 hRval5 hOpsCells hOpsUpdErr hQ
  · obtain ⟨hres0, hSf6⟩ := hF5 hr1; subst hres0
    refine ⟨err3, _, by fperm hSf6, ?_⟩
    by_cases herr3 : err3 ≠ 0#32
    · rw [ite_eq_left herr3]; simp only [↓reduceIte]; exact hErrQ err3 m6 herr3
    · rw [ite_eq_right herr3]; simp only [Bool.true_eq_false, ↓reduceIte, ne_eq,
        not_true_eq_false, decide_false]
      exact hErrQ 12#32 m6 (by decide)

/-! ## 3. Anti-Vacuity Concrete `(envPin, mEnv)` Witness & `MetaM`-Verified 0-Hyp Master Witness -/

/-- Constructive `0`-hyp anti-vacuity witness on `lkenvKissatStrLit`: exhibits a concrete non-empty
`LkEnv` + 2-slot open-addressed table `mEnv` (one `USED` slot at its home hash bucket `0 % 2 = 0`
and one `EMPTY` slot at index `1`) and predicate `envPin : Mem 64 → Prop` simultaneously satisfying
`envPin mEnv` AND BOTH environment hypotheses (`hEnvPin` and `hEnvProbe`) of
`kf_envAddDecl_thm_liveKissat_sound` and `lkSfV2LiveKissatFileX64_envAddDecl_thm_canonΓ_sound`! -/
private theorem kfd_envPin_probe_inhabit :
    ∃ (envP pins np envVer es cap : BitVec 64) (pes : List PinEntryTuple)
      (slots : List LkEnvEntryVal) (envPin : Mem 64 → Prop) (mEnv : Mem 64),
      envP ≠ 0#64 ∧ es ≠ 0#64 ∧ cap ≠ 0#64 ∧ slots.length = cap.toNat ∧
      (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 ∧
      (∃ R0, (lkEnvStructMem envP es cap 1#64 0#64 0#32 0#32 ⋆
        cell64 (envP + 40#64) envVer ⋆ cell64 (envP + 48#64) 0#64 ⋆
        cell64 (envP + 56#64) 0#64 ⋆ lkEnvEntriesMem es slots ⋆ R0) mEnv) ∧
      envPin mEnv ∧
      (∀ mE, envPin mE →
        lkEnvCovPinsCacheSound UnivV2LiveKissatToCicWitEnv.lkenvKissatStrLit envP pins np pes
          ((kwPinSpecs kissatWorkCap8K 20).map fun p => ⟨p.name, p.expected, p.pinKind⟩) mE) ∧
      (∀ mE, envPin mE →
        ∀ es' cap' slots' R0, (cell64 envP es' ⋆ cell64 (envP + 8#64) cap' ⋆
          lkEnvEntriesMem es' slots' ⋆ R0) mE →
          slots'.length = cap'.toNat → LkEnvProbeWf (slots'.map lkEnvEntryToSlot)) := by
  let envP : BitVec 64 := 0x1000#64
  let es : BitVec 64 := 0x1040#64
  let cap : BitVec 64 := 2#64
  let envVer : BitVec 64 := 1#64
  let s0 : LkEnvEntryVal := ⟨0x3000#64, 0#64, 0x3100#64, 1#64⟩
  let s1 : LkEnvEntryVal := ⟨0#64, 0#64, 0#64, 0#64⟩
  let slots : List LkEnvEntryVal := [s0, s1]
  let words : List (BitVec 64) :=
    [es, cap, 1#64, 0#64, 0#64, envVer, 0#64, 0#64,
     s0.name, s0.hash, s0.cinfo, s0.state,
     s1.name, s1.hash, s1.cinfo, s1.state]
  let mEnv : Mem 64 := (bytes64 words).At envP
  let mvPins : List UnivDecodeHelpersWp.UnivPinSpec :=
    (kwPinSpecs kissatWorkCap8K 20).map fun p => ⟨p.name, p.expected, p.pinKind⟩
  let envPin : Mem 64 → Prop := fun mE =>
    lkEnvCovPinsCacheSound UnivV2LiveKissatToCicWitEnv.lkenvKissatStrLit envP 0#64 0#64 [] mvPins
      mE ∧
    ∀ es' cap' slots' R0, (cell64 envP es' ⋆ cell64 (envP + 8#64) cap' ⋆
      lkEnvEntriesMem es' slots' ⋆ R0) mE →
      slots'.length = cap'.toNat → LkEnvProbeWf (slots'.map lkEnvEntryToSlot)
  have hArr : array64 envP words mEnv := array64_bytes envP words (by decide)
  have hZeroSplit : ∀ m0, cell64 (envP + 32#64) 0#64 m0 →
      (cell (t := i32) (envP + 32#64) 0#32 ⋆ cell (t := i32) (envP + 36#64) 0#32) m0 := by
    intro m0 hm0
    have hEqB : Int.toBytes 8 (0#64 : BitVec 64).toInt = bytesOf (t := i32) [0#32, 0#32] := by
      decide
    have hA : array (t := i32) (envP + 32#64) [0#32, 0#32] m0 := by
      have hm0' : (Int.toBytes 8 (0#64 : BitVec 64).toInt).At (envP + 32#64) = m0 := hm0
      rw [← hm0', hEqB]; exact array_bytes (t := i32) (envP + 32#64) [0#32, 0#32] (by decide)
    simp only [array, Ty.bytes, BitVec.add_assoc, sep_emp] at hA
    exact hA
  have hmLayout : (lkEnvStructMem envP es cap 1#64 0#64 0#32 0#32 ⋆
      cell64 (envP + 40#64) envVer ⋆ cell64 (envP + 48#64) 0#64 ⋆
      cell64 (envP + 56#64) 0#64 ⋆ lkEnvEntriesMem es slots ⋆ emp) mEnv := by
    dsimp only [words] at hArr
    simp only [array64_cons, array64_nil] at hArr
    have hArr' : (cell64 (envP + 32#64) 0#64 ⋆
        (cell64 envP es ⋆ cell64 (envP + 8#64) cap ⋆ cell64 (envP + 16#64) 1#64 ⋆
         cell64 (envP + 24#64) 0#64 ⋆ cell64 (envP + 40#64) envVer ⋆
         cell64 (envP + 48#64) 0#64 ⋆ cell64 (envP + 56#64) 0#64 ⋆
         cell64 es s0.name ⋆ cell64 (es + 8#64) s0.hash ⋆ cell64 (es + 16#64) s0.cinfo ⋆
         cell64 (es + 24#64) s0.state ⋆
         cell64 (es + 32#64) s1.name ⋆ cell64 (es + 32#64 + 8#64) s1.hash ⋆
         cell64 (es + 32#64 + 16#64) s1.cinfo ⋆ cell64 (es + 32#64 + 24#64) s1.state)) mEnv := by
      dsimp only [envP, es] at hArr ⊢
      fperm hArr
    have hSp := sep_mono hZeroSplit hArr'
    simp only [lkEnvStructMem, slots, lkEnvEntriesMem, LkEnvEntryVal.atPtr]
    fperm hSp
  have hPinM : envPin mEnv := by
    refine ⟨?_, ?_⟩
    · intro qi _ R1 _ hqi _ h100 _ _ _
      have hL1 := loadVal_cell (by decide)
        (by fperm hqi : (cell (t := i32) (envP + 32#64) qi ⋆ R1) mEnv)
      have hL0 := loadVal_cell (by decide) (by
        unfold lkEnvStructMem at hmLayout
        fperm hmLayout : (cell (t := i32) (envP + 32#64) 0#32 ⋆ _) mEnv)
      have hEq : qi = 0#32 := Option.some.inj (hL1.symm.trans hL0)
      subst hEq; exact absurd rfl h100
    · intro es' cap' slots' R0 hm0 hsl
      have hEsEq : es' = es := Option.some.inj
        ((loadVal_cell64 (by fperm hm0 : (cell64 envP es' ⋆ _) mEnv)).symm.trans
         (loadVal_cell64 (by unfold lkEnvStructMem at hmLayout; fperm hmLayout)))
      have hCapEq : cap' = cap := Option.some.inj
        ((loadVal_cell64 (by fperm hm0 : (cell64 (envP + 8#64) cap' ⋆ _) mEnv)).symm.trans
         (loadVal_cell64 (by unfold lkEnvStructMem at hmLayout; fperm hmLayout)))
      subst hEsEq; subst hCapEq
      rcases slots' with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [cap] at hsl)
      simp only [slots, lkEnvEntriesMem, LkEnvEntryVal.atPtr] at hm0 hmLayout
      have haH : a.hash = 0#64 := Option.some.inj
        ((loadVal_cell64 (by fperm hm0 : (cell64 (es + 8#64) a.hash ⋆ _) mEnv)).symm.trans
         (loadVal_cell64 (by dsimp only [s0] at hmLayout; fperm hmLayout)))
      have hbS : b.state = 0#64 := Option.some.inj
        ((loadVal_cell64 (by fperm hm0 : (cell64 (es + 32#64 + 24#64) b.state ⋆ _) mEnv)).symm.trans
         (loadVal_cell64 (by dsimp only [s1] at hmLayout; fperm hmLayout)))
      intro j hj hst
      dsimp only
      intro d hd
      cases j with
      | zero =>
        simp only [List.length_map, List.length_cons, List.length_nil, List.getElem_map,
          List.getElem_cons_zero, lkEnvEntryToSlot, haH, UnivAddDeclOwned.probeDist] at hd
        rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at hd
        omega
      | succ j' =>
        cases j' with
        | zero =>
          simp only [List.getElem_map, List.getElem_cons_succ, List.getElem_cons_zero,
            lkEnvEntryToSlot, hbS] at hst
          exact absurd hst (by decide)
        | succ _ =>
          simp only [List.length_map, List.length_cons, List.length_nil] at hj
          omega
  exact ⟨envP, 0#64, 0#64, envVer, es, cap, [], slots, envPin, mEnv,
    by decide, by decide, by decide, rfl, by decide, by decide,
    ⟨emp, hmLayout⟩, hPinM, fun _ h => h.1, fun _ h => h.2⟩

/-- **Compile-Time `MetaM`-Verified ZERO-Hypothesis (`raw & whnf isForall = false`) Arch-Free
Master Witness (`kf_liveKissatFile_archFree_zero_hyp_witness`):**
unconditionally certifies (ZERO binders!):
1. Concrete 12-pin `(envKissatStrLit, lkenvKissatStrLit)` + `kissat_unsat_ok` (`claimRet = 20`)
   Full-CIC theorem addition (`WFStd3CastB ∧ TrEnvCastB ∧ EnvFreshAligned ∧ env.LE env' ∧
   LkEnvContainsDecl ∧ VEnvContainsDecl ∧ ¬ ∃ t, HasTypeCastB ... False ∧ kissatUnsatExpr.Unsat`)
   + forged `claimRet = 99` negative control (`kfKissatUnsatOk_concrete_ext_witness`),
2. UNSAT & SAT concrete byte-program parse & semantics (`BVProg.parse kissatUnsatProgBytes = some
   kissatUnsatExpr`, `kissatUnsatExpr.Unsat`, `BVProg.parse kissatSatProgBytes = some
   kissatSatExpr`, `¬ kissatSatExpr.Unsat`),
3. Constructive anti-vacuity inhabitation witness on `lkenvKissatStrLit`: exhibits a concrete
   non-empty `LkEnv` + 2-slot open-addressed table `(envPin, mEnv)` simultaneously satisfying
   `envPin mEnv`, `hEnvPin`, AND `hEnvProbe` of `kf_envAddDecl_thm_liveKissat_sound`! -/
public theorem kf_liveKissatFile_archFree_zero_hyp_witness :
    (∃ (budSub' bud' : VBudget) (env' : Spec.VEnv) (lkenv' : LkEnv),
      UnivV2LiveKissatToCicWitEnv.lkenvKissatStrLit.addConst
        (.thmInfo (kfUnsatThm (lkStrName1 "kissat_unsat_ok") 20)) = some lkenv' ∧
      WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' UnivKissatGEnvEnv.ocKissat10 ∧
      TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' UnivKissatGEnvEnv.ocKissat10 lkenv' ∧
      EnvFreshAligned lkenv' env' ∧
      UnivV2LiveKissatToCicWitEnv.envKissatStrLit.LE env' ∧
      LkEnvContainsDecl lkenv' kfKissatUnsatOkDecl ∧
      VEnvContainsDecl env' kfKissatUnsatOkDecl ∧
      (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' UnivKissatGEnvEnv.ocKissat10 0 (fun _ => 0) []
        t (.const stdFalseName [])) ∧
      kissatUnsatExpr.Unsat ∧
      (∀ Aty, Aty = .const UnivMetaIndPreserveWitness.vNameUInt64W [] ∨
          Aty = .const Spec.vNameNat [] →
        ¬ IsDefEqCastB (fun k => k ≤ 8) bud' env' UnivKissatGEnvEnv.ocKissat10 0 (fun _ => 0) []
            (trNatLit 99) kfUnsatCallVExpr Aty)) ∧
    (LeanQbe.T.Examples.Bitblast.Ref.BVProg.parse kissatUnsatProgBytes = some kissatUnsatExpr ∧
     kissatUnsatExpr.Unsat ∧
     LeanQbe.T.Examples.Bitblast.Ref.BVProg.parse kissatSatProgBytes = some kissatSatExpr ∧
     ¬ kissatSatExpr.Unsat) ∧
    (∃ (envP pins np envVer es cap : BitVec 64) (pes : List PinEntryTuple)
      (slots : List LkEnvEntryVal) (envPin : Mem 64 → Prop) (mEnv : Mem 64),
      envP ≠ 0#64 ∧ es ≠ 0#64 ∧ cap ≠ 0#64 ∧ slots.length = cap.toNat ∧
      (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 ∧
      (∃ R0, (lkEnvStructMem envP es cap 1#64 0#64 0#32 0#32 ⋆
        cell64 (envP + 40#64) envVer ⋆ cell64 (envP + 48#64) 0#64 ⋆
        cell64 (envP + 56#64) 0#64 ⋆ lkEnvEntriesMem es slots ⋆ R0) mEnv) ∧
      envPin mEnv ∧
      (∀ mE, envPin mE →
        lkEnvCovPinsCacheSound UnivV2LiveKissatToCicWitEnv.lkenvKissatStrLit envP pins np pes
          ((kwPinSpecs kissatWorkCap8K 20).map fun p => ⟨p.name, p.expected, p.pinKind⟩) mE) ∧
      (∀ mE, envPin mE →
        ∀ es' cap' slots' R0, (cell64 envP es' ⋆ cell64 (envP + 8#64) cap' ⋆
          lkEnvEntriesMem es' slots' ⋆ R0) mE →
          slots'.length = cap'.toNat → LkEnvProbeWf (slots'.map lkEnvEntryToSlot))) :=
  ⟨kfKissatUnsatOk_concrete_ext_witness,
   ⟨kissatUnsatProgBytes_parse, kissatUnsatExpr_unsat,
    v2KissatToCic_archFree_zero_hyp_witness.2.2.2.1.1,
    v2KissatToCic_archFree_zero_hyp_witness.2.2.2.1.2.1⟩,
   kfd_envPin_probe_inhabit⟩

-- Compile-time `MetaM` zero-hyp (`isForall = false` raw & `Meta.whnf`) + non-triviality guard!
#eval show Lean.Meta.MetaM Unit from do
  let ci ← Lean.getConstInfo ``kf_liveKissatFile_archFree_zero_hyp_witness
  let raw := ci.type
  let wh ← Lean.Meta.whnf raw
  if raw.isForall || wh.isForall then
    throwError "kf_liveKissatFile_archFree_zero_hyp_witness must have 0 binders!"
  let rec checkConj (e : Lean.Expr) : Lean.Meta.MetaM Unit := do
    let w ← Lean.Meta.whnf e
    if w.isConstOf ``True || w.isConstOf ``False then
      throwError "kf_liveKissatFile_archFree_zero_hyp_witness has trivial conjunct: {w}"
    if w.isAppOfArity ``And 2 then
      checkConj (w.getArg! 0)
      checkConj (w.getArg! 1)
  checkConj wh
  Lean.logInfo "UnivV2LiveKissatFileDecl OK: 0-hyp (raw & whnf, non-trivial) verified!"

#assert_std3 kf_envAddDecl_thm_liveKissat_sound
#assert_std3 kf_liveKissatFile_archFree_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatFileDecl
