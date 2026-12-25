/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeWhnf2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeInfer
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFullyClosedTcEasy
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireIndLast2Lctx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart2Fresh
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFreshCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart2Fresh
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsHeader
import LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
import LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
import LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Field Bridge — `c1`-Freshness, Cache-Ready WHNF/Infer, & Exact Fresh-FVar Steppers
  (`SingleFile/UnivV2IndObsFieldBridgeC1`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`v2ObsC1FreshAt` & `v2ObsTcCachesReadyAt`:**
   pure-`Prop` name-generator freshness invariant on `td.c1` slots (`k < ng.toNat`) preserved
   across `lk_v2_ind_tc_whnf`, `lk_v2_ind_tc_infer`, `lk_lctx_mk_cdecl_fresh`,
   `lk_v2_ind_mk_local_for`, and `lctx` restores!
2. **`v2Obs_whnfInertAt_of_canon` & `v2Obs_inferFvarAt_of_canon`:**
   `c1`-freshness-preserving compiled WHNF-inert and `.fvar`-infer discharges on
   `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` (`0` semantic TC hyps!).
3. **`v2Obs_lctxMkCdeclExact_of_canon` & `v2Obs_mkLocalForExact_of_canon`:**
   exact fresh-fvar-name discharges proving `fid = .num pfxNm ngIdx.toNat ∧ ng' = ngIdx + 1#64`
   and `v2ObsLctxAllCdecl` preservation directly on real compiled `sfV2IndCanonPreEnv`!
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsFieldBridgeC1 leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeC1

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
  Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv
open TypeChecker.State TypeChecker.LocalCtxProofs TypeChecker.Whnf TypeChecker.Infer
  TypeChecker.Engine TypeChecker.EngineWpState TypeChecker.EngineWpCore2
  TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL2Plain
open FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_to_liveHeapInv
  lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf lkTwoZoneExt_unpack_mh)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp liveExprIn_ne_zero
  liveExprIn_liveObjAtH)
open UnivTcTotalTermBase (LiveLctxChainMemSafe LiveLctxEntryMemSafe liveLctxChainMemSafe_mono_on
  liveLctxEntryMemSafe_mono_on)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivAlgExprWpBase (rcAddList)
open UnivMpzBoundLeBase (LkHeapMpzBoundWfOnReach heapReach_mono_leOn_sub)
open UnivMpzBoundLeCoreOps (lkAlgLe_inc lkAlgLe_add_scalar lkAlgLe_insert_fresh_steal)
open UnivMpzBoundLePart2Fresh (lkAlgLe_name_mk_num_box lkAlgLe_expr_mk_fvar
  lkAlgLe_ldecl_mk_cdecl lkHeapMpzBoundWfOnReach_insert_nonMpz)
open UnivAlgLctxWpBase (lkCtorObj_wf_cs_lctx not_liveExprIn_of_other_ne)
open UnivTcMemSafeLowerPart2Fresh (liveNameIn_hashAt_l lkBox_isTaggedScalar_l)
open UnivAlgLctxWpFreshCore (lkLctxMkCdeclExtSpec lkLctxMkCdeclFreshExtSpec)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivV2CapstoneWireIndLast2Lctx (sfCanonΓL1_has_lctx_mk_cdecl_fresh_ext)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeState UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeChecksBase
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1
open UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseSafe
open UnivV2IndObsDischargePass5Base (v2ObsLctxMkCdeclValSpec)
open UnivV2IndObsFullyClosedTcEasy (v2Obs_lctxMkCdeclVal_of_canon v2Obs_mkLocalForVal_of_canon)
open UnivV2IndObsFinalCloseTcBridge (v2Obs_liveHeapInv_expr_det v2Obs_canon_has_alloc_free_err_dec)
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeWhnfCore UnivV2IndObsFieldBridgeWhnf
open UnivV2IndObsFieldBridgeWhnf2a UnivV2IndObsFieldBridgeWhnf2 UnivV2IndObsFieldBridgeInfer
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. `v2ObsC1FreshAt` & `v2ObsTcCachesReadyAt` Pure Lemmas -/

public section

/-- Every occupied `td.c1` key of the form `.fvar (.num pfxNm k)` has `k < ng.toNat`. -/
@[expose] def v2ObsC1FreshAt (pfxNm : LkName) (ng : BitVec 64)
    (H : LkHeapMap) (td : LkDecodeTcStateData) : Prop :=
  ∀ s ∈ td.c1.slots, s.st = 1#32 → ∀ k : Nat,
    LiveExprIn H s.key (.fvar (.num pfxNm k)) → k < ng.toNat

/-- Either `td.envVer` is stale (cleared on next `alloc_tc`) OR both `v2ObsTcCachesOk` and
`v2ObsC1FreshAt pfxNm ng` hold. -/
@[expose] def v2ObsTcCachesReadyAt (pfxNm : LkName) (ng : BitVec 64) (H : LkHeapMap)
    (envRaw : BitVec 64) (ed : LkDecodeEnvData) (lctxN : List (BitVec 64))
    (td : LkDecodeTcStateData) : Prop :=
  td.envVer ≠ lkTcEnvVerTag envRaw ed.ver ∨
    (v2ObsTcCachesOk H ed lctxN td ∧ v2ObsC1FreshAt pfxNm ng H td)

theorem v2Obs_c1FreshAt_of_cleared {pfxNm : LkName} {ng : BitVec 64} {H : LkHeapMap}
    {td : LkDecodeTcStateData} (hc1 : ∀ s ∈ td.c1.slots, s.st = 0#32) :
    v2ObsC1FreshAt pfxNm ng H td :=
  fun s hs hst => absurd ((hc1 s hs).symm.trans hst) (by decide)

theorem v2Obs_c1FreshAt_mono_ng {pfxNm : LkName} {ng ng' : BitVec 64} {H : LkHeapMap}
    {td : LkDecodeTcStateData} (hle : ng.toNat ≤ ng'.toNat)
    (h : v2ObsC1FreshAt pfxNm ng H td) : v2ObsC1FreshAt pfxNm ng' H td :=
  fun s hs hst k hk => Nat.lt_of_lt_of_le (h s hs hst k hk) hle

theorem v2Obs_c1FreshAt_mono_heap {pfxNm : LkName} {ng : BitVec 64} {H H' : LkHeapMap}
    {ext : AllocMap} {envRaw stRaw : BitVec 64} {td : LkDecodeTcStateData} {R : Bag}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td) (hWf' : LkHeapWf H')
    (hle : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag R))) H H')
    (h : v2ObsC1FreshAt pfxNm ng H td) : v2ObsC1FreshAt pfxNm ng H' td := by
  intro s hs hst k hk'
  by_cases hes : td.c1.es = 0#64
  · rw [(hTc.2.2.2.2.1.1 hes).2.2.1] at hs; cases hs
  · obtain ⟨⟨k0, hk0⟩, _⟩ := (hTc.2.2.2.2.1.2 hes).2.2.2.2.2.2.2.2.2.2 s hs hst
    have hbk := (v2Obs_fb2_bagOfMapSlots_pos hs hst).1
    have hRk : HeapReach H (rcSupp (bagAdd td.bag R)) s.key :=
      TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, LkDecodeTcStateData.bag, LkDecodeExprMapData.bag]; omega)
    have hEq := liveExprIn_func hWf' (liveExprIn_mono_on hle (heapClosed_reach H _) hRk hk0) hk'
    subst hEq; exact h s hs hst k hk0

theorem v2Obs_tcCachesReadyAt_to_ready {pfxNm : LkName} {ng : BitVec 64} {H : LkHeapMap}
    {envRaw : BitVec 64} {ed : LkDecodeEnvData} {lctxN : List (BitVec 64)}
    {td : LkDecodeTcStateData}
    (h : v2ObsTcCachesReadyAt pfxNm ng H envRaw ed lctxN td) :
    v2ObsTcCachesReady H envRaw ed lctxN td :=
  h.imp id And.left

theorem v2Obs_tcCachesReadyAt_mono {pfxNm : LkName} {ng ng' : BitVec 64}
    {H H' : LkHeapMap} {ext : AllocMap} {envRaw stRaw lh : BitVec 64}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)} {R : Bag}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hLctx : LiveLctxChainMemSafe H lctxN lh) (hWf' : LkHeapWf H')
    (hle : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) R))))) H H')
    (hng : ng.toNat ≤ ng'.toNat)
    (h : v2ObsTcCachesReadyAt pfxNm ng H envRaw ed lctxN td) :
    v2ObsTcCachesReadyAt pfxNm ng' H' envRaw ed lctxN td :=
  h.imp id fun ⟨hOk, hFr⟩ =>
    ⟨v2Obs_tcCachesOk_mono hTc hLctx hWf' hle hOk,
     v2Obs_c1FreshAt_mono_ng hng (v2Obs_c1FreshAt_mono_heap hTc hWf' hle hFr)⟩

theorem v2Obs_tcCachesReadyAt_sub {pfxNm : LkName} {ng ng' : BitVec 64} {H : LkHeapMap}
    {envRaw : BitVec 64} {ed : LkDecodeEnvData} {lctx0 lctxN : List (BitVec 64)}
    {td : LkDecodeTcStateData}
    (hSub : ∀ p ∈ lctx0, p ∈ lctxN) (hng : ng.toNat ≤ ng'.toNat)
    (h : v2ObsTcCachesReadyAt pfxNm ng H envRaw ed lctxN td) :
    v2ObsTcCachesReadyAt pfxNm ng' H envRaw ed lctx0 td :=
  h.imp id fun ⟨hOk, hFr⟩ =>
    ⟨v2Obs_tcCachesOk_sub hSub hOk, v2Obs_c1FreshAt_mono_ng hng hFr⟩

theorem v2Obs_tcCachesReadyAt_push_fresh {pfxNm : LkName} {ng ng' : BitVec 64}
    {H : LkHeapMap} {envRaw : BitVec 64} {ed : LkDecodeEnvData}
    {lctxN : List (BitVec 64)} {lh' : BitVec 64} {td : LkDecodeTcStateData}
    (hng : ng.toNat ≤ ng'.toNat)
    (hHead : ∀ fid tyE, v2ObsLctxFvarTy H [lh'] fid tyE → fid = .num pfxNm ng.toNat)
    (h : v2ObsTcCachesReadyAt pfxNm ng H envRaw ed lctxN td) :
    v2ObsTcCachesReadyAt pfxNm ng' H envRaw ed (lh' :: lctxN) td :=
  h.imp id fun ⟨hOk, hFr⟩ =>
    ⟨v2Obs_tcCachesOk_push_fresh hHead
      (fun s hs hst hk => Nat.lt_irrefl _ (hFr s hs hst ng.toNat hk)) hOk,
     v2Obs_c1FreshAt_mono_ng hng hFr⟩

/-- Pushing a fresh `cdecl` node `lh'` with `v2ObsLctxFvarTy H (lh' :: lctxN) fid tyE` preserves
`v2ObsLctxAllCdecl` (assuming `v2ObsLctxNoDup` or `fid` not in `lctxN`). -/
theorem v2Obs_lctxAllCdecl_of_fvarTy {H : LkHeapMap} {lh' : BitVec 64}
    {lctxN : List (BitVec 64)} {fid : LkName} {tyE : LkExpr}
    (hTy : v2ObsLctxFvarTy H (lh' :: lctxN) fid tyE)
    (hNotOld : ∀ ty', ¬ v2ObsLctxFvarTy H lctxN fid ty')
    (hRest : v2ObsLctxAllCdecl H lctxN) :
    v2ObsLctxAllCdecl H (lh' :: lctxN) := by
  obtain ⟨p, dp, np, ip, fp, up, tp, idx, un, bi, hp, hcP, hcD, hIdx, hFp, hUp, hTp⟩ := hTy
  rcases List.mem_cons.mp hp with rfl | htl
  · exact v2Obs_lctxAllCdecl_push ⟨dp, np, _, hcP, ip, fp, up, tp, _, hcD⟩ hRest
  · exact absurd ⟨p, dp, np, ip, fp, up, tp, idx, un, bi, htl, hcP, hcD, hIdx, hFp, hUp, hTp⟩
      (hNotOld tyE)

end

/-! ## 2. `c1`-Tracking `alloc_tc` Stepper & Compiled WHNF / Infer Discharges -/

private theorem c1_ext_some_ne0 {rt p : BitVec 64} {c : Nat} {H : LkHeapMap} {ext : AllocMap}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ R) m)
    (hp : ext p = some c) : p ≠ 0#64 := by
  have hRegs : ∀ {rs : List RegionEntry} {mR : Mem 64},
      regionsMem rs mR → multiLive rs p = some c → p ≠ 0#64 := by
    intro rs; induction rs with
    | nil => intro _ _ h; simp [multiLive, AllocMap.empty] at h
    | cons r tl ih =>
      intro mR hmR hL
      obtain ⟨mr, mtl, _, _, hmr, hmtl⟩ := sep_iff.mp hmR
      unfold multiLive at hL
      cases hrl : r.live p with
      | some c' =>
        rw [hrl] at hL; cases hL
        rcases hmr with ⟨_, hawf, hliveEq, _⟩
        rw [← hliveEq] at hrl
        exact (LeanQbe.T.Std.Alloc.Proofs.Lib.liveAt_some_bounds hawf.1 hrl).1
      | none => rw [hrl] at hL; exact ih hmtl hL
  obtain ⟨mZ, _, _, _, ⟨_, hmCore⟩, _⟩ := sep_iff.mp hm
  obtain ⟨mC, _, _, _, hCore, _⟩ := sep_iff.mp hmCore
  rcases hCore with ⟨regs, live, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hExtLive, _, _, hmC⟩
  obtain ⟨mMH, _, _, _, hmMH, _⟩ := sep_iff.mp (by fperm hmC : (MultiHeapInv rt regs live ⋆ _) mC)
  rcases hmMH with ⟨st, _, rfl, rfl, hmSt⟩
  obtain ⟨mRegs, _, _, _, hmRegs, _⟩ :=
    sep_iff.mp (by unfold mheapMem at hmSt; fperm hmSt : (regionsMem st.regs ⋆ _) mMH)
  exact hRegs hmRegs (hExtLive p c hp)

private theorem c1_allocTc_clean_step {Γ : Env} {st rt pool envRaw stRaw lh ln : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {pfxNm : LkName} {ng : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hAlloc : Γ.Has "lk_sf_v2_alloc_tc"
      (UnivV2SimpleIndSafeBase.lkSfV2AllocTcSpec
        (Wp.lkSfSyncCtxEnvSpec v2ObsClearCachesCleanSpec) c0MheapMallocSpec
        sfTcInitSpec lkIncSpec))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln 0#32 H ext ed td lctxN rest F m)
    (hReady : v2ObsTcCachesReadyAt pfxNm ng H envRaw ed lctxN td)
    (hOom : ∀ (H' : LkHeapMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
      v2IndTcPost st rt pool envRaw stRaw lh ln 0#64 0#32 H H' ext ext ed td' lctxN
        rest F m' → v2ObsTcCachesReadyAt pfxNm ng H' envRaw ed lctxN td' → Q (0#64, ()) m')
    (hOk : ∀ (tcRaw : BitVec 64) (tcCap : Nat) (H' : LkHeapMap) (td' : LkDecodeTcStateData)
        (m' : Mem 64),
      let ext1 := AllocMap.insert ext tcRaw tcCap
      tcRaw ≠ 0#64 → tcRaw + 8#64 ≠ 0#64 → 120 ≤ tcCap → tcRaw.toNat + tcCap < 2 ^ 64 →
      ext tcRaw = none →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) H H' →
      sfSafeEnvInv (H', ext1) envRaw ed → sfSafeTcInv (H', ext1) stRaw envRaw td' →
      td'.envVer = lkTcEnvVerTag envRaw ed.ver → v2EnvRecArityOk (H', ext1) ed →
      td'.ngIdx.toNat ≤ 0xFFFFFFFF → LiveLctxChainMemSafe H' lctxN lh →
      v2ObsTcCachesOk H' ed lctxN td' → v2ObsC1FreshAt pfxNm ng H' td' →
      v2HeapInv H' (bagAdd (v2BagOfOptPtr lh) (bagAdd td'.bag
        (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) →
      v2ExtFramedSplit ext1 tcRaw stRaw envRaw ed td'
        (v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) →
      LkExtFramed ext1
        (sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
           0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
         td'.mem (H', ext1) stRaw rt pool envRaw ⋆ ed.mem (H', ext1) envRaw ⋆
         region (tcRaw + 120#64) (tcCap - 120) ⋆
         v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext1 ⋆
       sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
         0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
       td'.mem (H', ext1) stRaw rt pool envRaw ⋆ ed.mem (H', ext1) envRaw ⋆
       region (tcRaw + 120#64) (tcCap - 120) ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m' →
      Q (tcRaw, ()) m') :
    Γ "lk_sf_v2_alloc_tc" [i64, i64, i64, i32] [i64]
      (st + 4912#64, envRaw, st + 168#64, 1#32, ()) m Q (fun _ _ _ _ => False) := by
  have ⟨_, hCtxNe, hLctxNe, hEnv, hTc, hAr, hNg, hLctx, hInv, hSplit, hFr, hm⟩ := hPre
  refine hAlloc (st + 4912#64, envRaw, st + 168#64, 1#32, ()) m Q (fun _ _ _ _ => False) ?_
  dsimp only [UnivV2SimpleIndSafeBase.lkSfV2AllocTcSpec]; rw [ite_eq_right hCtxNe]
  refine ⟨stRaw, _, by unfold v2IndTcSliceMem v2IndTcOuterMem sfCtxMem at hm; fperm hm, ?_⟩
  rw [ite_eq_right hTc.1]
  have hEnvSep : ∃ Re, (cell64 (stRaw + 16#64) envRaw ⋆ cell64 (stRaw + 208#64) td.envVer ⋆
      cell64 (envRaw + 40#64) ed.ver ⋆ Re) m := by
    obtain ⟨mT, mER, hu1, hd1, hTm, hER⟩ := sep_iff.mp (by
      unfold v2IndTcSliceMem at hm
      fperm hm : (td.mem (H, ext) stRaw rt pool envRaw ⋆ (ed.mem (H, ext) envRaw ⋆ _)) m)
    obtain ⟨mE, mR, hu2, hd2, hEm, _⟩ := sep_iff.mp hER
    unfold LkDecodeEnvData.mem at hEm
    by_cases hes : ed.es = 0#64
    · rw [ite_eq_left hes] at hEm
      have t := sep_iff.mpr ⟨mT, mER, hu1, hd1, hTm,
        sep_iff.mpr ⟨mE, mR, hu2, hd2, hEm.2.2, rfl⟩⟩
      unfold LkDecodeTcStateData.mem lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
    · rw [ite_eq_right hes, (hEnv.2.2 hes).2.2.2.2.2.1] at hEm
      have t := sep_iff.mpr ⟨mT, mER, hu1, hd1, hTm,
        sep_iff.mpr ⟨mE, mR, hu2, hd2, hEm.2.2, rfl⟩⟩
      unfold LkDecodeTcStateData.mem lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
  obtain ⟨Re, hRe⟩ := hEnvSep
  have hLctxMono : ∀ {H1 H2 : LkHeapMap} {S : BitVec 64 → Prop},
      LkHeapLeOn (HeapReach H1 S) H1 H2 → LiveLctxChainMemSafe H1 lctxN lh →
      (lh = 1#64 ∨ HeapReach H1 S lh) → LiveLctxChainMemSafe H2 lctxN lh := by
    intro H1 H2 S hle hL hR
    cases hL with
    | nil => exact .nil
    | cons h1 hc hent htl =>
      rcases hR with h1' | hr
      · exact absurd (h1' ▸ hc.2.1) (by decide)
      · exact liveLctxChainMemSafe_mono_on hle (heapClosed_reach H1 _) hr (.cons h1 hc hent htl)
  have hSyncCont : ∀ (H1 : LkHeapMap) (td1 : LkDecodeTcStateData) (m1 : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) H H1 →
      v2TcCacheBufs td1 = v2TcCacheBufs td → td1.ngIdx.toNat ≤ 0xFFFFFFFF →
      td1.envVer = lkTcEnvVerTag envRaw ed.ver →
      sfSafeEnvInv (H1, ext) envRaw ed → sfSafeTcInv (H1, ext) stRaw envRaw td1 →
      v2EnvRecArityOk (H1, ext) ed →
      v2ObsTcCachesOk H1 ed lctxN td1 → v2ObsC1FreshAt pfxNm ng H1 td1 →
      v2HeapInv H1 (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) →
      LkExtFramed ext (td1.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H1, ext) envRaw ⋆
        v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) →
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
       td1.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H1, ext) envRaw ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m1 →
      ∃ (rt0 : BitVec 64) (Rrt : Mem 64 → Prop), (cell64 stRaw rt0 ⋆ Rrt) m1 ∧
      c0MheapMallocSpec (rt0, 120#64, ()) m1 (fun r_tc m2 =>
        if r_tc.1 = 0#64 then Q (0#64, ()) m2
        else
          ∃ (h0 mrd0 fuel0 : BitVec 64) (Rc : Mem 64 → Prop),
            (cell64 (st + 4912#64 + 8#64) h0 ⋆ cell64 (st + 4912#64 + 16#64) mrd0 ⋆
             cell64 (st + 4912#64 + 24#64) fuel0 ⋆ Rc) m2 ∧
            sfTcInitSpec (r_tc.1, stRaw, 1#32, v2ClampMaxRd mrd0, v2ClampFuel fuel0, h0, ()) m2
              (fun _ m3 =>
                if st + 168#64 = 0#64 then Q (r_tc.1, ()) m3
                else
                  ∃ (lh0 ln0 lp0 dlh dln dlp : BitVec 64) (Rl : Mem 64 → Prop),
                    (sfLocalCtxMem (st + 168#64) lh0 ln0 lp0 ⋆
                     sfLocalCtxMem (r_tc.1 + 8#64) dlh dln dlp ⋆ Rl) m3 ∧
                    lkIncSpec (lh0, ()) m3 (fun _ m4 =>
                      ∃ (lh1 ln1 lp1 dlh1 dln1 dlp1 : BitVec 64) (Rl1 : Mem 64 → Prop),
                        (sfLocalCtxMem (st + 168#64) lh1 ln1 lp1 ⋆
                         sfLocalCtxMem (r_tc.1 + 8#64) dlh1 dln1 dlp1 ⋆ Rl1) m4 ∧
                        ∀ m5, (sfLocalCtxMem (st + 168#64) lh1 ln1 lp1 ⋆
                               sfLocalCtxMem (r_tc.1 + 8#64) lh1 ln1 lp1 ⋆ Rl1) m5 →
                          Q (r_tc.1, ()) m5) (fun _ _ _ _ => False)) (fun _ _ _ _ => False))
        (fun _ _ _ _ => False) := by
    intro H1 td1 m1 hle1 hBuf1 hNg1 hVer1 hEnv1 hTc1 hAr1 hCok1 hFrC1 hInv1 hFr1 hm1
    have hLctx1 : LiveLctxChainMemSafe H1 lctxN lh := hLctxMono hle1 hLctx (by
      by_cases h1 : lh = 1#64
      · exact Or.inl h1
      · right; refine TwoZoneReach.root ?_
        have h0 : lh ≠ 0#64 := by cases hLctx with | nil => decide | cons _ hc _ _ => exact hc.1
        unfold rcSupp bagAdd v2BagOfOptPtr bagSingle; rw [ite_eq_right h0]
        simp only [↓reduceIte]; omega)
    have hSplit1 : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td1
        (v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) := by
      intro q c hq; rw [hBuf1]; exact hSplit q c hq
    have hFr1S : LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw lh ln 0#32 H1 ext ed td1
        F) := fun q c hq m0 hm0 => hFr1 q c hq m0 (by unfold v2IndTcSliceMem at hm0; fperm hm0)
    refine ⟨rt, _, by unfold LkDecodeTcStateData.mem at hm1; fperm hm1, ?_⟩
    refine lkTwoZoneExt_malloc_buf (by fperm hm1) fun tcRaw m2 hres => ?_
    rcases hres with ⟨rfl, hm2⟩ |
      ⟨tcCap, htcNe, _, hcapGe, _, _, _, htcFit, hextNone, _, hm2⟩
    · dsimp only; rw [ite_eq_left rfl]
      exact hOom H1 td1 m2 ⟨⟨lkDecodePreservesOn_of_heapLeOn hle1 (fun _ _ _ h => h), hle1⟩,
        hEnv1, hTc1, hAr1, hNg1, hLctx1, by simpa [v2BagOfOptPtr, bagAdd_empty_left] using hInv1,
        hSplit1, hFr1S, by unfold v2IndTcSliceMem; fperm hm2⟩ (Or.inr ⟨hCok1, hFrC1⟩)
    · dsimp only; rw [ite_eq_right htcNe]
      have hcap120 : 120 ≤ tcCap := by simpa using hcapGe
      have htc8Ne : tcRaw + 8#64 ≠ 0#64 := fun h => by
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega)] at this
        simp at this
      refine ⟨0#64, 64#64, 128#64, _, by unfold v2IndTcOuterMem sfCtxMem at hm2; fperm hm2, ?_⟩
      rw [show v2ClampMaxRd 64#64 = 64#64 by decide, show v2ClampFuel 128#64 = 128#64 by decide]
      rw [region_split_at (p := tcRaw) (a := 120) (b := tcCap) hcap120 (by omega)] at hm2
      obtain ⟨st0, lh0, ln0, lp0, ds0, er0, lps0, rd0, mrd0, fuel0, err0, pad0,
        de10, de20, dnm0, hooks0, nms0, hmTc0⟩ :=
        sf_region120_to_tc (by fperm hm2 : (region tcRaw 120 ⋆ _) m2)
      refine ⟨st0, lh0, ln0, lp0, ds0, er0, lps0, rd0, mrd0, fuel0, err0, pad0,
        de10, de20, dnm0, hooks0, nms0, pool, _,
        by unfold LkDecodeTcStateData.mem at hmTc0; fperm hmTc0, fun m3 hm3 => ?_⟩
      dsimp only; rw [ite_eq_right hLctxNe]
      refine ⟨lh, ln, pool, 1#64, 0#64, pool, _,
        by unfold v2IndTcOuterMem sfTcMem at hm3; fperm hm3, ?_⟩
      have hLhLive : LkLiveObjAtH H1 lh := by
        cases hLctx1 with
        | nil => exact Or.inr (Or.inl (by decide))
        | cons _ hc _ _ =>
          rcases hc with ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩
          · exact Or.inr (Or.inr ⟨o, ho⟩)
          · cases hp
      have hLhReach : lh = 0#64 ∨ isTaggedScalar lh = true ∨
          HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
            (bagAdd (v2BagOfOptPtr lh) rest)))) lh := by
        cases hLctx1 with
        | nil => exact Or.inr (Or.inl (by decide))
        | cons _ hc _ _ =>
          right; right; refine TwoZoneReach.root ?_
          unfold rcSupp bagAdd v2BagOfOptPtr bagSingle; rw [ite_eq_right hc.1]
          simp only [↓reduceIte]; omega
      refine v2HeapInv_inc hInv1 hLhLive hLhReach (by fperm hm3) fun m4 hleInc hInv4 hm4 => ?_
      refine ⟨lh, ln, pool, 1#64, 0#64, pool, _,
        by unfold v2IndTcOuterMem sfTcMem at hm4; fperm hm4, fun m5 hm5 => ?_⟩
      let ext1 := AllocMap.insert ext tcRaw tcCap
      have hleIncAll : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
          (bagAdd (v2BagOfOptPtr lh) rest))))) H1 (H1.incAtN lh 1) :=
        hleInc.anti fun _ _ => trivial
      have hRawMono : ∀ q c, ext q = some c → ext1 q = some c := fun q c hq => by
        by_cases hqt : q = tcRaw
        · subst hqt; rw [hextNone] at hq; cases hq
        · simp [ext1, hqt, hq]
      have hEnv4 : sfSafeEnvInv (H1.incAtN lh 1, ext1) envRaw ed :=
        sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv1
          (lkDecodePreservesOn_of_heapLeOn
            (hleIncAll.anti fun _ => heapReach_mono_roots fun q hq => by
              simp only [rcSupp, bagAdd] at hq ⊢; omega)
            (fun q c _ h => hRawMono q c h)) hInv4.1.1
      have hTc4 : sfSafeTcInv (H1.incAtN lh 1, ext1) stRaw envRaw td1 :=
        sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc1
          (lkDecodePreservesOn_of_heapLeOn
            (hleIncAll.anti fun _ => heapReach_mono_roots fun q hq => by
              simp only [rcSupp, bagAdd] at hq ⊢; omega)
            (fun q c _ h => hRawMono q c h))
      have hAr4 : v2EnvRecArityOk (H1.incAtN lh 1, ext1) ed :=
        v2Obs_fb2_envRecArityOk_mono (R := bagAdd td1.bag (bagAdd (v2BagOfOptPtr lh) rest))
          hEnv1 hAr1 hInv4.1.1 (hleIncAll.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega)
      have hLctx4 : LiveLctxChainMemSafe (H1.incAtN lh 1) lctxN lh := hLctxMono hleIncAll hLctx1 (by
        by_cases h1 : lh = 1#64
        · exact Or.inl h1
        · right; refine TwoZoneReach.root ?_
          have h0 : lh ≠ 0#64 := by cases hLctx1 with | nil => decide | cons _ hc _ _ => exact hc.1
          unfold rcSupp bagAdd v2BagOfOptPtr bagSingle; rw [ite_eq_right h0]
          simp only [↓reduceIte]; omega)
      have hCok4 : v2ObsTcCachesOk (H1.incAtN lh 1) ed lctxN td1 :=
        v2Obs_tcCachesOk_mono hTc1 hLctx1 hInv4.1.1 hleIncAll hCok1
      have hFrC4 : v2ObsC1FreshAt pfxNm ng (H1.incAtN lh 1) td1 :=
        v2Obs_c1FreshAt_mono_heap hTc1 hInv4.1.1 hleIncAll hFrC1
      have hBagEq4 : rcAdd1 (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))
          lh = bagAdd (v2BagOfOptPtr lh) (bagAdd td1.bag
            (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) := by
        have hne0 : lh ≠ 0#64 := by
          cases hLctx1 with | nil => decide | cons _ hc _ _ => exact hc.1
        funext q; unfold rcAdd1 bagAdd v2BagOfOptPtr bagSingle; rw [ite_eq_right hne0]
        split <;> omega
      have hSplit4 := v2ExtFramedSplit_insert_tc (cap := tcCap) htcNe hSplit1
      have hFr4 : LkExtFramed ext1
          (sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
             0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
           td1.mem (H1.incAtN lh 1, ext1) stRaw rt pool envRaw ⋆
           ed.mem (H1.incAtN lh 1, ext1) envRaw ⋆
           region (tcRaw + 120#64) (tcCap - 120) ⋆
           v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) := by
        intro q c hqc mx hmx
        rcases hSplit4 q c hqc with ⟨_, rfl⟩ | rfl | rfl | ⟨hne, rfl⟩ | hbuf | hF
        · exact sep_mem_of_left (by unfold sfTcMem at hmx; fperm hmx)
            fun _ => v2Obs_fb2_cell64_mem_base
        · exact sep_mem_of_left (by unfold LkDecodeTcStateData.mem at hmx; fperm hmx)
            fun _ => v2Obs_fb2_cell64_mem_base
        · exact sep_mem_of_left (by fperm hmx : (ed.mem (H1.incAtN lh 1, ext1) q ⋆ _) mx)
            fun _ => v2Obs_fb2_env_base_in_mem hEnv4
        · exact sep_mem_of_left (by fperm hmx : (ed.mem (H1.incAtN lh 1, ext1) envRaw ⋆ _) mx)
            fun _ => v2Obs_fb2_env_es_in_mem hEnv4 hne
        · exact sep_mem_of_left
            (by fperm hmx : (td1.mem (H1.incAtN lh 1, ext1) stRaw rt pool envRaw ⋆ _) mx)
            fun _ => v2_cacheBufs_mem_td hbuf
        · exact sep_mem_of_left
            (by fperm hmx : (v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F ⋆ _) mx) hF
      have hMem5 : (LkTwoZoneExtInv rt (H1.incAtN lh 1) LkPersistMap.empty ext1 ⋆
          sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
            0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
          td1.mem (H1.incAtN lh 1, ext1) stRaw rt pool envRaw ⋆
          ed.mem (H1.incAtN lh 1, ext1) envRaw ⋆
          region (tcRaw + 120#64) (tcCap - 120) ⋆
          v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m5 := by
        have hm5a : (LkTwoZoneExtInv rt (H1.incAtN lh 1) LkPersistMap.empty ext1 ⋆
            sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
              0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
            td1.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H1, ext) envRaw ⋆
            region (tcRaw + 120#64) (tcCap - 120) ⋆
            v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m5 := by
          unfold sfTcMem sfLocalCtxMem at hm5 ⊢
          unfold v2IndTcOuterMem LkDecodeTcStateData.mem sfLocalCtxMem; fperm hm5
        have h1 := sep_mono (fun _ => v2Obs_fb2_td_mem_mono (HB := H1.incAtN lh 1)
          (fun p cp _ _ hp => hRawMono p cp hp)) (by fperm hm5a)
        have h2 := sep_mono (fun _ => v2Obs_fb2_env_mem_mono (HB := H1.incAtN lh 1)
          (fun cp _ hp => hRawMono _ cp hp)) (by fperm h1)
        fperm h2
      exact hOk tcRaw tcCap (H1.incAtN lh 1) td1 m5 htcNe htc8Ne hcap120 htcFit hextNone
        (lkHeapLeOn_reach_trans hle1 (hleInc.anti fun _ _ => trivial))
        hEnv4 hTc4 hVer1 hAr4 hNg1 hLctx4 hCok4 hFrC4 (hBagEq4 ▸ hInv4) hSplit4 hFr4 hMem5
  refine ⟨envRaw, td.envVer, ed.ver, Re, by rw [ite_eq_right hEnv.1]; exact hRe, ?_⟩
  dsimp only; rw [show lkSfMixEnvVer envRaw ed.ver = lkTcEnvVerTag envRaw ed.ver from rfl,
    ite_eq_right (fun h : envRaw ≠ envRaw => h rfl)]
  by_cases hv : td.envVer ≠ lkTcEnvVerTag envRaw ed.ver
  · rw [ite_eq_left hv]
    refine ⟨rt, pool, envRaw, H, ext, bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest), td,
      ed.mem (H, ext) envRaw ⋆ v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F,
      hTc, hInv,
      fun q c hq mx hmx => hFr q c hq mx (by unfold v2IndTcSliceMem; fperm hmx),
      by unfold v2IndTcSliceMem at hm; fperm hm,
      fun H1 td1 m1 hle1 hBuf1 hNg1 _ hc1z hc2z hc3z ⟨hTc1, hInv1, hFr1⟩ hm1 => ?_⟩
    have hEnvM1 : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        td1.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H1, ext) envRaw ⋆
        v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m1 := by
      have h1 := sep_mono (fun _ => v2Obs_fb2_env_mem_mono (HA := H) (HB := H1) (fun _ _ hp => hp))
        (by fperm hm1)
      fperm h1
    have hEnv1 : sfSafeEnvInv (H1, ext) envRaw ed :=
      sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
        (lkDecodePreservesOn_of_heapLeOn
          (hle1.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega) (fun _ _ _ h => h)) hInv1.1.1
    have hAr1 : v2EnvRecArityOk (H1, ext) ed :=
      v2Obs_fb2_envRecArityOk_mono hEnv hAr hInv1.1.1
        (hle1.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega)
    let td2 : LkDecodeTcStateData := { td1 with envVer := lkTcEnvVerTag envRaw ed.ver }
    have hTc2 : sfSafeTcInv (H1, ext) stRaw envRaw td2 := hTc1
    have hBuf2 : v2TcCacheBufs td2 = v2TcCacheBufs td := hBuf1
    refine ⟨td1.envVer, _, by unfold LkDecodeTcStateData.mem at hEnvM1; fperm hEnvM1,
      fun m2 hm2 => ?_⟩
    have hEnvM2 : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        td2.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H1, ext) envRaw ⋆
        v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m2 := by
      unfold LkDecodeTcStateData.mem; dsimp only [td2]; fperm hm2
    have hFr2 : LkExtFramed ext (td2.mem (H1, ext) stRaw rt pool envRaw ⋆
        ed.mem (H1, ext) envRaw ⋆ v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) := by
      intro q c hq mx hmx
      exact v2Obs_cell64_dom_eq (stRaw + 208#64) td1.envVer (lkTcEnvVerTag envRaw ed.ver)
        (F := cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
          lkNameGenMem (stRaw + 24#64) td1.ngPfx td1.ngIdx ⋆
          td1.c0.mem (H1, ext) (stRaw + 40#64) ⋆ td1.c1.mem (H1, ext) (stRaw + 64#64) ⋆
          td1.c2.mem (H1, ext) (stRaw + 88#64) ⋆ td1.c3.mem (H1, ext) (stRaw + 112#64) ⋆
          td1.c4.mem (H1, ext) (stRaw + 136#64) ⋆ td1.s0.mem (H1, ext) (stRaw + 160#64) ⋆
          td1.s1.mem (H1, ext) (stRaw + 184#64) ⋆ ed.mem (H1, ext) envRaw ⋆
          v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) mx
        (by unfold LkDecodeTcStateData.mem at hmx; dsimp only [td2] at hmx; fperm hmx)
        fun m0 hm0 => hFr1 q c hq m0 (by
          unfold LkDecodeTcStateData.mem
          exact sep_mono (fun _ => v2Obs_fb2_env_mem_mono (HA := H1) (HB := H) (fun _ _ hp => hp))
            (by fperm hm0 : (ed.mem (H1, ext) envRaw ⋆ _) m0) |> fun h => by fperm h)
    exact hSyncCont H1 td2 m2 hle1 hBuf2 (hNg1 ▸ hNg) rfl hEnv1 hTc2 hAr1
      (v2Obs_tcCachesOk_of_cleared hc1z hc2z hc3z) (v2Obs_c1FreshAt_of_cleared hc1z)
      hInv1 hFr2 hEnvM2
  · rw [ite_eq_right hv]
    have hVerEq : td.envVer = lkTcEnvVerTag envRaw ed.ver := Classical.not_not.mp hv
    have ⟨hCok, hFrC⟩ := hReady.resolve_left hv
    exact hSyncCont H td m (LkHeapLeOn.refl _ H) rfl hNg hVerEq hEnv hTc hAr hCok hFrC hInv
      (fun q c hq mx hmx => hFr q c hq mx (by unfold v2IndTcSliceMem; fperm hmx))
      (by unfold v2IndTcSliceMem at hm; fperm hm)

public section

/-- `c1`-freshness-preserving compiled WHNF-inert spec for `lk_v2_ind_tc_whnf(st, e)`. -/
@[expose] def v2ObsWhnfInertAtSpec (pfxNm : LkName) (ng : BitVec 64) (rt pool : BitVec 64) :
    Spec [i64, i64] [i64] :=
  fun (st, e, ()) m Q _ =>
    ∃ (envRaw stRaw lh ln : BitVec 64) (tmpErr : BitVec 32)
      (H : LkHeapMap) (ext : AllocMap) (ed : LkDecodeEnvData) (td : LkDecodeTcStateData)
      (lctxN : List (BitVec 64)) (rest : Bag) (eE : LkExpr) (F : Mem 64 → Prop),
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m ∧
      LiveExprIn H e eE ∧ v2ObsWhnfInert H ed eE ∧
      v2ObsLctxAllCdecl H lctxN ∧ v2ObsTcCachesReadyAt pfxNm ng H envRaw ed lctxN td ∧
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) e ∧
      ∀ (r : BitVec 64) (tmpErr' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
        v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td' lctxN rest F m' →
        v2ObsTcCachesReadyAt pfxNm ng H' envRaw ed lctxN td' →
        (r = 0#64 → tmpErr' ≠ 0#32) →
        (r ≠ 0#64 → tmpErr' = 0#32 ∧ ∃ rE, LiveExprIn H' r rE ∧ eE.eqv rE = true) →
        Q (r, ()) m'

/-- `c1`-freshness-preserving compiled `.fvar`-infer spec for `lk_v2_ind_tc_infer(st, e)`. -/
@[expose] def v2ObsInferFvarAtSpec (pfxNm : LkName) (ng : BitVec 64) (rt pool : BitVec 64) :
    Spec [i64, i64] [i64] :=
  fun (st, e, ()) m Q _ =>
    ∃ (envRaw stRaw lh ln : BitVec 64) (tmpErr : BitVec 32)
      (H : LkHeapMap) (ext : AllocMap) (ed : LkDecodeEnvData) (td : LkDecodeTcStateData)
      (lctxN : List (BitVec 64)) (rest : Bag) (fid : LkName) (tyE : LkExpr) (F : Mem 64 → Prop),
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m ∧
      LiveExprIn H e (.fvar fid) ∧ v2ObsLctxNoDup H lctxN ∧ v2ObsLctxFvarTy H lctxN fid tyE ∧
      v2ObsLctxFreshAt pfxNm ng H lctxN ∧ v2ObsTcCachesReadyAt pfxNm ng H envRaw ed lctxN td ∧
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) e ∧
      ∀ (r : BitVec 64) (tmpErr' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
        v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td' lctxN rest F m' →
        v2ObsTcCachesReadyAt pfxNm ng H' envRaw ed lctxN td' →
        (r = 0#64 → tmpErr' ≠ 0#32) →
        (r ≠ 0#64 → tmpErr' = 0#32 ∧ ∃ rE, LiveExprIn H' r rE ∧ tyE.eqv rE = true) →
        Q (r, ()) m'

/-- **Compiled `c1`-Fresh WHNF-Inert Discharge (`v2Obs_whnfInertAt_of_canon`):**
discharges `v2ObsWhnfInertAtSpec` on `sfV2IndCanonPreEnv` with `0` semantic TC hypotheses! -/
theorem v2Obs_whnfInertAt_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (pfxNm : LkName) (ng rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_tc_whnf"
      (v2ObsWhnfInertAtSpec pfxNm ng rt pool) := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hSound := (v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro).1
  have hAlloc := v2Obs_canon_has_allocTc_clean deps api hL2Sub ro hL1Le hB128
  have hAf := v2Obs_canon_has_alloc_free_err_dec deps api hL2Sub ro hL1Le hB128
  have hFree := hAf.2.1; have hErrMap := hAf.2.2.1
  have hMemLk : lk_tc_whnf ∈ lkSfTcEngineSccMod.fns := v2Obs_fb2_mem_core_fns (by
    dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem))
  have hk14 : minFloor + 14 * stepCost ≤ maxB := by
    have h1 : 14 * stepCost ≤ sfTcSoundBudgetC 0 * (128 + 1) * stepCost :=
      Nat.mul_le_mul_right stepCost (by decide)
    omega
  rintro ⟨st, e, ⟨⟩⟩ m Q X
    ⟨envRaw, stRaw, lh, ln, te, H, ext, ed, td, lctxN, rest, eE, F,
     hPre, he, hIn, hAllCd, hRdy, heR, hQ⟩
  refine hSound (st, e, ()) m Q X ?_
  dsimp only [v2IndTcWhnfSpec, v2IndTcExprWrapSpec]
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨te, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0, fun m0 hm0' => ?_⟩
  refine ⟨envRaw, _, by fperm hm0', ?_⟩
  have hPre0 : v2IndTcPre st rt pool envRaw stRaw lh ln 0#32 H ext ed td lctxN rest F m0 := by
    rcases hPre with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, _⟩
    have hDom : ∀ q mx, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F mx →
        (∀ mA, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te F mA → q ∈ mA) → q ∈ mx :=
      fun q mx hmx h0 =>
        v2Obs_fb2_cell32_dom_eq (st + 164#64) te 0#32
          (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
            sfLocalCtxMem (st + 168#64) lh ln pool ⋆
            sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)
          (by unfold v2IndTcOuterMem at hmx; fperm hmx)
          (fun mA hmA => h0 mA (by unfold v2IndTcOuterMem; fperm hmA))
    have h10' := v2Obs_extSplit_dom_eq h10 hDom
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10',
      fun q c hq mx hmx => v2ExtFramed_of_split (H := H) (rt := rt) (pool := pool) h10' q c hq mx
        (by unfold v2IndTcSliceMem at hmx; fperm hmx),
      by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hm0'⟩
  refine ⟨_, c1_allocTc_clean_step hAlloc hPre0 hRdy
    (fun H1 td1 m1 hPost1 hRdy1 => ?_)
    (fun tcRaw tcCap H1 td1 m1 htcNe htc8 hcap120 htcFit hextNone hle01 hEnv1 hTc1 hVer1 hAr1 hNg1
        hLctx1 hCok1 hFrC1 hInv1 hSplit1 hFr1 hm1 => ?_),
    fun _ _ h => h⟩
  · dsimp only; rw [ite_eq_left rfl]
    have hm1 := hPost1.2.2.2.2.2.2.2.2.2
    refine ⟨0#32, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm1; fperm hm1, fun m2 hm2 => ?_⟩
    have hPost2 : v2IndTcPost st rt pool envRaw stRaw lh ln 0#64 15#32 H H1 ext ext ed td1 lctxN
        rest F m2 := by
      rcases hPost1 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, _⟩
      have hDom : ∀ q mx, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 15#32 F mx →
          (∀ m0, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F m0 → q ∈ m0) → q ∈ mx :=
        fun q mx hmx h0 =>
          v2Obs_fb2_cell32_dom_eq (st + 164#64) 0#32 15#32
            (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
              sfLocalCtxMem (st + 168#64) lh ln pool ⋆
              sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)
            (by unfold v2IndTcOuterMem at hmx; fperm hmx)
            (fun m0 hm0 => h0 m0 (by unfold v2IndTcOuterMem; fperm hm0))
      have h8' := v2Obs_extSplit_dom_eq h8 hDom
      have h1' : LkDecodePreservesReach (H, ext) (H1, ext)
          (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
          (fun q => q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
            ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 15#32 F mF → q ∈ mF) :=
        ⟨⟨h1.1.1, fun q sz tok hK hr => h1.1.2 q sz tok
          (hK.imp id (fun h => h.imp id (fun h => h.imp id (fun hF mF hmF =>
            v2Obs_fb2_cell32_dom_eq (st + 164#64) 15#32 0#32
              (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
                sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)
              (by unfold v2IndTcOuterMem at hmF; fperm hmF)
              (fun m0 hm0 => hF m0 (by unfold v2IndTcOuterMem; fperm hm0)))))) hr⟩, h1.2⟩
      exact ⟨h1', h2, h3, h4, h5, h6, h7, h8',
        fun q c hq mx hmx => v2ExtFramed_of_split (H := H1) (rt := rt) (pool := pool) h8' q c hq mx
          (by unfold v2IndTcSliceMem at hmx; fperm hmx),
        by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hm2⟩
    exact hQ 0#64 15#32 H1 ext td1 m2 hPost2 hRdy1 (fun _ => by decide) (fun h => absurd rfl h)
  · dsimp only; rw [ite_eq_right htcNe]
    let ext1 := AllocMap.insert ext tcRaw tcCap
    let Rbase := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)
    have hAllCd1 : v2ObsLctxAllCdecl H1 lctxN :=
      v2Obs_lctxAllCdecl_mono hle01 hPre0.2.2.2.2.2.2.2.1
        (fun hne => by
          cases hPre0.2.2.2.2.2.2.2.1 with
          | nil => exact absurd rfl hne
          | cons _ hc _ _ =>
            exact TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
              simp only [bagSingle, ↓reduceIte]; omega)) hAllCd
    have he1 : LiveExprIn H1 e eE := liveExprIn_mono_on hle01 (heapClosed_reach H _) heR he
    have hIn1 : v2ObsWhnfInert H1 ed eE :=
      v2Obs_whnfInert_mono (R := bagAdd (v2BagOfOptPtr lh) rest) hPre0.2.2.2.1 hInv1.1.1 hle01 hIn
    have heR1 : HeapReach H1 (rcSupp Rbase) e :=
      heapReach_mono_leOn_sub (heapClosed_reach H _) hle01 (fun _ hx => TwoZoneReach.root hx) e heR
    have hInv1' : v2HeapInv H1 (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr lh) rest)))) := by
      have hEq : bagAdd (v2BagOfOptPtr lh) (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        rest))) =
          bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr lh)
            rest))) := by
        funext q; unfold bagAdd; omega
      exact hEq ▸ hInv1
    have hInL2 : "lk_tc_whnf" ∈ lkSfTcEngineSccMod.fns.map Fn.name := List.mem_map_of_mem hMemLk
    have hNotPre : "lk_tc_whnf" ∉ sfV2IndPreFns.map Fn.name := by decide
    have hWhnfCall : Γc "lk_tc_whnf" [i64, i64] [i64] (tcRaw, e, ()) m1
        (fun r m2 => ∃ err2 fuel2 H2 ext2 td2,
          LkHeapLeOn (HeapReach H1 (rcSupp Rbase)) H1 H2 ∧
          (∀ q c, ext1 q = some c → q ≠ td1.c3.es → ext2 q = some c) ∧
          v2ExtFramedSplit ext2 tcRaw stRaw envRaw ed td2
            (v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) ∧
          sfSafeEnvInv (H2, ext2) envRaw ed ∧ sfSafeTcInv (H2, ext2) stRaw envRaw td2 ∧
          td2.ngIdx = td1.ngIdx ∧
          (td2.c1 = td1.c1 ∧ LkHeapLeOn (HeapReach H1 (rcSupp td1.c1.bag)) H1 H2) ∧
          v2ObsTcCachesOk H2 ed lctxN td2 ∧
          v2HeapInv H2 (bagAdd (v2BagOfOptPtr r.1) (bagAdd td2.bag (bagAdd ed.bag
            (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr lh) rest))))) ∧
          LkExtFramed ext2
            (sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 fuel2
               err2 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
             td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ ed.mem (H2, ext2) envRaw ⋆
             region (tcRaw + 120#64) (tcCap - 120) ⋆
             v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) ∧
          (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆
            sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 fuel2
              err2 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
            td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ ed.mem (H2, ext2) envRaw ⋆
            region (tcRaw + 120#64) (tcCap - 120) ⋆
            v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m2 ∧
          ((r.1 ≠ 0#64 ∧ err2 = 0#32 ∧ ∃ rE, LiveExprIn H2 r.1 rE ∧ eE.eqv rE = true) ∨
           (r.1 = 0#64 ∧ err2 ≠ 0#32))) (fun _ _ _ _ => False) := by
      refine v2Obs_fb2_lift_l2_to_canon (as := [i64, i64]) (bs := [i64])
        (S := fun xs m' Q' _ => semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
          lkSfAccHookMod.fns) (minFloor + 14 * stepCost) "lk_tc_whnf" [i64, i64] [i64] xs m' Q'
          (fun _ _ _ _ => False))
        deps hL2Sub ro hL1Le hInL2 hNotPre (fun _ _ _ _ h => h)
        (fun xs m' Q' _ hs => deps.hSemPlainXMono _
          (v2Obs_envXFree_to_xMono (foldFnEnv_xFree _ _ _ _)) _ _ _ _ _ _ _ _
          (fun _ _ _ _ h => h.elim) (api.hsem _ _ _ _ _ _ _ _
            (api.hbmono _ (minFloor + 14 * stepCost) maxB hk14 _ _ _ _ _ _ _ hs)))
        (tcRaw, e, ()) m1 _ _ ?_
      refine v2Obs_fb2_lkTcWhnf_inert (R := bagAdd (v2BagOfOptPtr lh) rest)
        (Freg := region (tcRaw + 120#64) (tcCap - 120))
        (Fout := v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)
        api ro (Nat.le_refl _) hk14
        hEnv1 hTc1 hVer1 hLctx1 hAllCd1 hCok1 hInv1' hSplit1
        (fun q c hq mx hmx => hFr1 q c hq mx (by fperm hmx))
        htc8 (by decide)
        he1 hIn1 (heapReach_mono_roots (fun q hq => by
          simp only [Rbase, rcSupp, bagAdd] at hq ⊢; omega) heR1)
        (by fperm hm1)
        fun r err2 fuel2 H2 ext2 td2 m2 hle12 hKeep12 hSpl2 hEnv2 hTc2 hNg2 hc1Eq hCok2 hInv2 hFr2
          hm2 hRes =>
          ⟨err2, fuel2, H2, ext2, td2,
           hle12.anti fun q hq => heapReach_mono_roots (fun x hx => by
             simp only [Rbase, rcSupp, bagAdd] at hx ⊢; omega) hq,
           hKeep12, hSpl2, hEnv2, hTc2, hNg2, hc1Eq, hCok2, hInv2,
           fun q c hq mx hmx => hFr2 q c hq mx (by fperm hmx), by fperm hm2, hRes⟩
    refine ⟨_, hWhnfCall, fun r m2 ⟨err2, fuel2, H2, ext2, td2, hle12, hKeep12, hSpl2, hEnv2, hTc2,
      hNg2,
        ⟨hc1Eq, hleC1⟩, hCok2, hInv2, hFr2, hm2, hRes⟩ => ?_⟩
    refine ⟨err2, _, by unfold sfTcMem sfKernelDiagMem at hm2; fperm hm2, ?_⟩
    have hKeepRaw12 : ∀ q c,
        (q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
          ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F mF → q ∈ mF) →
        ext1 q = some c → ext2 q = some c := by
      intro q c hK hq1
      by_cases hqc3 : q = td1.c3.es
      · subst hqc3
        by_cases h0 : td1.c3.es = 0#64
        · exact absurd h0 (c1_ext_some_ne0 (by fperm hm1) hq1)
        · exfalso
          obtain ⟨mC, mRest, _, hdj, hmC, hmRest⟩ := sep_iff.mp (by
            unfold LkDecodeTcStateData.mem at hm1
            fperm hm1 : (td1.c3.mem (H1, ext1) (stRaw + 112#64) ⋆
              (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
                sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
                  0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
                cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
                lkNameGenMem (stRaw + 24#64) td1.ngPfx td1.ngIdx ⋆
                td1.c0.mem (H1, ext1) (stRaw + 40#64) ⋆ td1.c1.mem (H1, ext1) (stRaw + 64#64) ⋆
                td1.c2.mem (H1, ext1) (stRaw + 88#64) ⋆ td1.c4.mem (H1, ext1) (stRaw + 136#64) ⋆
                td1.s0.mem (H1, ext1) (stRaw + 160#64) ⋆ td1.s1.mem (H1, ext1) (stRaw + 184#64) ⋆
                cell64 (stRaw + 208#64) td1.envVer ⋆ ed.mem (H1, ext1) envRaw ⋆
                region (tcRaw + 120#64) (tcCap - 120) ⋆
                v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) m1)
          have hInC : td1.c3.es ∈ mC := v2Obs_fb2_map_es_in_mem hTc1.2.2.2.2.2.2.1 h0 hmC
          have hInR : td1.c3.es ∈ mRest := by
            rcases hK with hEq | hEq | hEq | ⟨hneE, hEq⟩ | hF'
            · rw [hEq]; exact sep_mem_of_left (by
                unfold sfTcMem at hmRest; fperm hmRest) fun _ => v2Obs_fb2_cell64_mem_base
            · rw [hEq]; exact sep_mem_of_left (by fperm hmRest) fun _ => v2Obs_fb2_cell64_mem_base
            · rw [hEq]; obtain ⟨mE, _, huE, _, hmE, _⟩ := sep_iff.mp (by
                fperm hmRest : (ed.mem (H1, ext1) envRaw ⋆ _) mRest)
              rw [← huE, ExtHashMap.union_eq,
                ExtHashMap.mem_union_iff]; exact Or.inl (v2Obs_fb2_env_base_in_mem hEnv1 hmE)
            · rw [hEq]; obtain ⟨mE, _, huE, _, hmE, _⟩ := sep_iff.mp (by
                fperm hmRest : (ed.mem (H1, ext1) envRaw ⋆ _) mRest)
              rw [← huE, ExtHashMap.union_eq,
                ExtHashMap.mem_union_iff]; exact Or.inl (v2Obs_fb2_env_es_in_mem hEnv1 hneE hmE)
            · obtain ⟨mO, _, huO, _, hmO, _⟩ := sep_iff.mp (by fperm hmRest :
                (v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F ⋆ _) mRest)
              rw [← huO, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl (hF' mO hmO)
          exact sep_disjoint_mem_ne (sep_iff.mpr ⟨mC, mRest, rfl, hdj, rfl, rfl⟩)
            (fun _ h => h ▸ hInC) (fun _ h => h ▸ hInR) rfl
      · exact hKeep12 q c hq1 hqc3
    have hPres12 : LkDecodePreservesReach (H1, ext1) (H2, ext2) Rbase
        (fun q => q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
          ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F mF → q ∈ mF) :=
      ⟨⟨fun p v hp hden => lkDecodeDenNz_mono_on hle12 (heapClosed_reach H1 _)
          (TwoZoneReach.root hp) hden,
        fun q sz tok hK hraw1 => ⟨hKeepRaw12 q tok hK hraw1.1, hraw1.2⟩⟩, hle12⟩
    have hAr2 : v2EnvRecArityOk (H2, ext2) ed :=
      v2Obs_fb2_envRecArityOk_mono hEnv1 hAr1 hInv2.1.1 hle12
    have hBag2Swap : bagAdd (v2BagOfOptPtr r.1) (bagAdd td2.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr lh) rest)))) =
        bagAdd (v2BagOfOptPtr r.1) (bagAdd (v2BagOfTcTmp lh 0#64 0#64 0#64)
          (bagAdd td2.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) := by
      funext q; simp only [v2BagOfTcTmp, v2BagOfOptPtr, bagAdd, bagEmpty, ↓reduceIte]; omega
    have hFrC2 : v2ObsC1FreshAt pfxNm ng H2 td2 := by
      intro s hs hst k hk2
      rw [hc1Eq] at hs
      have hne1 : td1.c1.es ≠ 0#64 := fun h0 => by rw [(hTc1.2.2.2.2.1.1 h0).2.2.1] at hs; cases hs
      obtain ⟨⟨k0, hk0⟩, _⟩ := (hTc1.2.2.2.2.1.2 hne1).2.2.2.2.2.2.2.2.2.2 s hs hst
      have hbk := (v2Obs_fb2_bagOfMapSlots_pos hs hst).1
      have hRk : HeapReach H1 (rcSupp td1.c1.bag) s.key :=
        TwoZoneReach.root (by unfold rcSupp LkDecodeExprMapData.bag; exact hbk)
      have hEq := liveExprIn_func hInv2.1.1
        (liveExprIn_mono_on hleC1 (heapClosed_reach H1 _) hRk hk0) hk2
      subst hEq; exact hFrC1 s hs hst k hk0
    refine ⟨_, v2Obs_fb_freeTc_post_step hFree htcNe hcap120 htcFit hextNone rfl hle01 hPres12
      hSpl2 hEnv2 hTc2 hAr2 (by rw [hNg2]; exact hNg1) hPre0.2.2.2.2.2.2.2.1 hCok2
      (hBag2Swap ▸ hInv2) hFr2 hm2
      (fun H3 m3 hle23 hPost3 hRdy3 => ?_), fun _ _ h => h⟩
    have hFrC3 : v2ObsC1FreshAt pfxNm ng H3 td2 :=
      v2Obs_c1FreshAt_mono_heap (R := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
        hTc2 hPost3.2.2.2.2.2.2.1.1.1
        (hle23.anti fun q hq => heapReach_mono_roots
          (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq) hFrC2
    refine v2Obs_fb2_exprTail_step hErrMap hPost3 hRdy3
      (hRes.imp (fun h => ⟨h.1, h.2.1⟩) id)
      (fun rOut teOut m4 hPost4 hRdy4 h0 hne => ?_)
    have hRdyAt4 : v2ObsTcCachesReadyAt pfxNm ng H3 envRaw ed lctxN td2 :=
      hRdy4.imp id fun hOk => ⟨hOk, hFrC3⟩
    refine hQ rOut teOut H3 (AllocMap.erase ext2 tcRaw) td2 m4 hPost4 hRdyAt4 h0 fun hrNe => ?_
    obtain ⟨rfl, rfl⟩ := hne hrNe
    rcases hRes with ⟨_, _, rE, hrL2, hEqv⟩ | ⟨hr0, _⟩
    · refine ⟨rfl, rE, liveExprIn_mono_on hle23 (heapClosed_reach H2 _)
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hrNe]
          simp only [bagSingle, ↓reduceIte]; omega)) hrL2, hEqv⟩
    · exact absurd hr0 hrNe

/-- **Compiled `c1`-Fresh `.fvar`-Infer Discharge (`v2Obs_inferFvarAt_of_canon`):**
discharges `v2ObsInferFvarAtSpec` on `sfV2IndCanonPreEnv` with `0` semantic TC hypotheses! -/
theorem v2Obs_inferFvarAt_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (pfxNm : LkName) (ng rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_tc_infer"
      (v2ObsInferFvarAtSpec pfxNm ng rt pool) := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hSound := (v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro).2.1
  have hAlloc := v2Obs_canon_has_allocTc_clean deps api hL2Sub ro hL1Le hB128
  have hAf := v2Obs_canon_has_alloc_free_err_dec deps api hL2Sub ro hL1Le hB128
  have hFree := hAf.2.1; have hErrMap := hAf.2.2.1
  have hMemLk : lk_tc_infer ∈ lkSfTcEngineSccMod.fns := v2Obs_fb2_mem_core_fns (by
    dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem))
  have hk8 : minFloor + 8 * stepCost ≤ maxB := by
    have h1 : 8 * stepCost ≤ sfTcSoundBudgetC 0 * (128 + 1) * stepCost :=
      Nat.mul_le_mul_right stepCost (by decide)
    omega
  rintro ⟨st, e, ⟨⟩⟩ m Q X
    ⟨envRaw, stRaw, lh, ln, te, H, ext, ed, td, lctxN, rest, fid, tyE, F,
     hPre, he, hNoDup, hFvarTy, hFreshL, hRdy, heR, hQ⟩
  refine hSound (st, e, ()) m Q X ?_
  dsimp only [v2IndTcInferSpec, v2IndTcExprWrapSpec]
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨te, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0, fun m0 hm0' => ?_⟩
  refine ⟨envRaw, _, by fperm hm0', ?_⟩
  have hPre0 : v2IndTcPre st rt pool envRaw stRaw lh ln 0#32 H ext ed td lctxN rest F m0 := by
    rcases hPre with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, _⟩
    have hDom : ∀ q mx, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F mx →
        (∀ mA, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te F mA → q ∈ mA) → q ∈ mx :=
      fun q mx hmx h0 =>
        v2Obs_fb2_cell32_dom_eq (st + 164#64) te 0#32
          (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
            sfLocalCtxMem (st + 168#64) lh ln pool ⋆
            sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)
          (by unfold v2IndTcOuterMem at hmx; fperm hmx)
          (fun mA hmA => h0 mA (by unfold v2IndTcOuterMem; fperm hmA))
    have h10' := v2Obs_extSplit_dom_eq h10 hDom
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10',
      fun q c hq mx hmx => v2ExtFramed_of_split (H := H) (rt := rt) (pool := pool) h10' q c hq mx
        (by unfold v2IndTcSliceMem at hmx; fperm hmx),
      by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hm0'⟩
  have hFidFresh : ∀ k, fid = .num pfxNm k → k < ng.toNat := by
    intro k hk
    obtain ⟨p, dp, np, ip, fp, up, tp, idx, un, bi, hp, hcP, hcD, hIdx, hFp, hUp, hTp⟩ := hFvarTy
    exact hFreshL p hp dp np _ fid hcP
      (Or.inl ⟨ip, fp, up, tp, idx, un, tyE, bi, hcD, hIdx, hFp, hUp, hTp⟩) k hk
  refine ⟨_, c1_allocTc_clean_step hAlloc hPre0 hRdy
    (fun H1 td1 m1 hPost1 hRdy1 => ?_)
    (fun tcRaw tcCap H1 td1 m1 htcNe htc8 hcap120 htcFit hextNone hle01 hEnv1 hTc1 hVer1 hAr1 hNg1
        hLctx1 hCok1 hFrC1 hInv1 hSplit1 hFr1 hm1 => ?_),
    fun _ _ h => h⟩
  · dsimp only; rw [ite_eq_left rfl]
    have hm1 := hPost1.2.2.2.2.2.2.2.2.2
    refine ⟨0#32, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm1; fperm hm1, fun m2 hm2 => ?_⟩
    have hPost2 : v2IndTcPost st rt pool envRaw stRaw lh ln 0#64 15#32 H H1 ext ext ed td1 lctxN
        rest F m2 := by
      rcases hPost1 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, _⟩
      have hDom : ∀ q mx, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 15#32 F mx →
          (∀ m0, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F m0 → q ∈ m0) → q ∈ mx :=
        fun q mx hmx h0 =>
          v2Obs_fb2_cell32_dom_eq (st + 164#64) 0#32 15#32
            (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
              sfLocalCtxMem (st + 168#64) lh ln pool ⋆
              sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)
            (by unfold v2IndTcOuterMem at hmx; fperm hmx)
            (fun m0 hm0 => h0 m0 (by unfold v2IndTcOuterMem; fperm hm0))
      have h8' := v2Obs_extSplit_dom_eq h8 hDom
      have h1' : LkDecodePreservesReach (H, ext) (H1, ext)
          (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
          (fun q => q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
            ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 15#32 F mF → q ∈ mF) :=
        ⟨⟨h1.1.1, fun q sz tok hK hr => h1.1.2 q sz tok
          (hK.imp id (fun h => h.imp id (fun h => h.imp id (fun hF mF hmF =>
            v2Obs_fb2_cell32_dom_eq (st + 164#64) 15#32 0#32
              (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
                sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)
              (by unfold v2IndTcOuterMem at hmF; fperm hmF)
              (fun m0 hm0 => hF m0 (by unfold v2IndTcOuterMem; fperm hm0)))))) hr⟩, h1.2⟩
      exact ⟨h1', h2, h3, h4, h5, h6, h7, h8',
        fun q c hq mx hmx => v2ExtFramed_of_split (H := H1) (rt := rt) (pool := pool) h8' q c hq mx
          (by unfold v2IndTcSliceMem at hmx; fperm hmx),
        by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hm2⟩
    exact hQ 0#64 15#32 H1 ext td1 m2 hPost2 hRdy1 (fun _ => by decide) (fun h => absurd rfl h)
  · dsimp only; rw [ite_eq_right htcNe]
    let ext1 := AllocMap.insert ext tcRaw tcCap
    let Rbase := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)
    have hLhR0 : lh ≠ 1#64 → HeapReach H (rcSupp Rbase) lh := fun hne => by
      cases hPre0.2.2.2.2.2.2.2.1 with
      | nil => exact absurd rfl hne
      | cons _ hc _ _ =>
        exact TwoZoneReach.root (by
          simp only [Rbase, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
          simp only [bagSingle, ↓reduceIte]; omega)
    have hNoDup1 : v2ObsLctxNoDup H1 lctxN :=
      v2ObsLctxNoDup_mono hle01 hInv1.1.1 hPre0.2.2.2.2.2.2.2.1 hLhR0 hNoDup
    have hFvarTy1 : v2ObsLctxFvarTy H1 lctxN fid tyE :=
      v2ObsLctxFvarTy_mono hle01 hPre0.2.2.2.2.2.2.2.1 hLhR0 hFvarTy
    have he1 : LiveExprIn H1 e (.fvar fid) := liveExprIn_mono_on hle01 (heapClosed_reach H _) heR he
    have heR1 : HeapReach H1 (rcSupp Rbase) e :=
      heapReach_mono_leOn_sub (heapClosed_reach H _) hle01 (fun _ hx => TwoZoneReach.root hx) e heR
    have hInv1' : v2HeapInv H1 (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr lh) rest)))) := by
      have hEq : bagAdd (v2BagOfOptPtr lh) (bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        rest))) =
          bagAdd td1.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr lh)
            rest))) := by
        funext q; unfold bagAdd; omega
      exact hEq ▸ hInv1
    have hInL2 : "lk_tc_infer" ∈ lkSfTcEngineSccMod.fns.map Fn.name := List.mem_map_of_mem hMemLk
    have hNotPre : "lk_tc_infer" ∉ sfV2IndPreFns.map Fn.name := by decide
    have hInfCall : Γc "lk_tc_infer" [i64, i64] [i64] (tcRaw, e, ()) m1
        (fun r m2 => ∃ err2 fuel2 H2 ext2 td2,
          LkHeapLeOn (HeapReach H1 (rcSupp Rbase)) H1 H2 ∧
          (∀ q c, ext1 q = some c → q ≠ td1.c1.es → ext2 q = some c) ∧
          v2ExtFramedSplit ext2 tcRaw stRaw envRaw ed td2
            (v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) ∧
          sfSafeEnvInv (H2, ext2) envRaw ed ∧ sfSafeTcInv (H2, ext2) stRaw envRaw td2 ∧
          td2.ngIdx = td1.ngIdx ∧
          (∀ s ∈ td2.c1.slots, s.st = 1#32 → ∀ fid', LiveExprIn H2 s.key (.fvar fid') →
            (∃ s0 ∈ td1.c1.slots, s0.st = 1#32 ∧ LiveExprIn H1 s0.key (.fvar fid')) ∨ fid' = fid) ∧
          v2ObsTcCachesOk H2 ed lctxN td2 ∧
          v2HeapInv H2 (bagAdd (v2BagOfOptPtr r.1) (bagAdd td2.bag (bagAdd ed.bag
            (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr lh) rest))))) ∧
          LkExtFramed ext2
            (sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 fuel2
               err2 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
             td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ ed.mem (H2, ext2) envRaw ⋆
             region (tcRaw + 120#64) (tcCap - 120) ⋆
             v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) ∧
          (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆
            sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 fuel2
              err2 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
            td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ ed.mem (H2, ext2) envRaw ⋆
            region (tcRaw + 120#64) (tcCap - 120) ⋆
            v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m2 ∧
          ((r.1 ≠ 0#64 ∧ err2 = 0#32 ∧ ∃ rE, LiveExprIn H2 r.1 rE ∧ tyE.eqv rE = true) ∨
           (r.1 = 0#64 ∧ err2 ≠ 0#32))) (fun _ _ _ _ => False) := by
      refine v2Obs_fb2_lift_l2_to_canon (as := [i64, i64]) (bs := [i64])
        (S := fun xs m' Q' _ => semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
          lkSfAccHookMod.fns) (minFloor + 8 * stepCost) "lk_tc_infer" [i64, i64] [i64] xs m' Q'
          (fun _ _ _ _ => False))
        deps hL2Sub ro hL1Le hInL2 hNotPre (fun _ _ _ _ h => h)
        (fun xs m' Q' _ hs => deps.hSemPlainXMono _
          (v2Obs_envXFree_to_xMono (foldFnEnv_xFree _ _ _ _)) _ _ _ _ _ _ _ _
          (fun _ _ _ _ h => h.elim) (api.hsem _ _ _ _ _ _ _ _
            (api.hbmono _ (minFloor + 8 * stepCost) maxB hk8 _ _ _ _ _ _ _ hs)))
        (tcRaw, e, ()) m1 _ _ ?_
      refine v2Obs_fi_lkTcInfer_fvar (R := bagAdd (v2BagOfOptPtr lh) rest)
        (Freg := region (tcRaw + 120#64) (tcCap - 120))
        (Fout := v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)
        api ro (Nat.le_refl _) hk8
        hEnv1 hTc1 hVer1 hLctx1 hNoDup1 hFvarTy1 hCok1 hInv1' hSplit1
        (fun q c hq mx hmx => hFr1 q c hq mx (by fperm hmx))
        htc8 (by decide)
        he1 (heapReach_mono_roots (fun q hq => by
          simp only [Rbase, rcSupp, bagAdd] at hq ⊢; omega) heR1)
        (by fperm hm1)
        fun r err2 fuel2 H2 ext2 td2 m2 hle12 hKeep12 hSpl2 hEnv2 hTc2 hNg2 hc1p hCok2 hInv2 hFr2
          hm2 hRes =>
          ⟨err2, fuel2, H2, ext2, td2,
           hle12.anti fun q hq => heapReach_mono_roots (fun x hx => by
             simp only [Rbase, rcSupp, bagAdd] at hx ⊢; omega) hq,
           hKeep12, hSpl2, hEnv2, hTc2, hNg2, hc1p, hCok2, hInv2,
           fun q c hq mx hmx => hFr2 q c hq mx (by fperm hmx), by fperm hm2, hRes⟩
    refine ⟨_, hInfCall, fun r m2 ⟨err2, fuel2, H2, ext2, td2, hle12, hKeep12, hSpl2, hEnv2, hTc2,
      hNg2,
        hc1p, hCok2, hInv2, hFr2, hm2, hRes⟩ => ?_⟩
    refine ⟨err2, _, by unfold sfTcMem sfKernelDiagMem at hm2; fperm hm2, ?_⟩
    have hKeepRaw12 : ∀ q c,
        (q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
          ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F mF → q ∈ mF) →
        ext1 q = some c → ext2 q = some c := by
      intro q c hK hq1
      by_cases hqc1 : q = td1.c1.es
      · subst hqc1
        by_cases h0 : td1.c1.es = 0#64
        · exact absurd h0 (c1_ext_some_ne0 (by fperm hm1) hq1)
        · exfalso
          obtain ⟨mC, mRest, _, hdj, hmC, hmRest⟩ := sep_iff.mp (by
            unfold LkDecodeTcStateData.mem at hm1
            fperm hm1 : (td1.c1.mem (H1, ext1) (stRaw + 64#64) ⋆
              (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
                sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
                  0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
                cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
                lkNameGenMem (stRaw + 24#64) td1.ngPfx td1.ngIdx ⋆
                td1.c0.mem (H1, ext1) (stRaw + 40#64) ⋆ td1.c2.mem (H1, ext1) (stRaw + 88#64) ⋆
                td1.c3.mem (H1, ext1) (stRaw + 112#64) ⋆ td1.c4.mem (H1, ext1) (stRaw + 136#64) ⋆
                td1.s0.mem (H1, ext1) (stRaw + 160#64) ⋆ td1.s1.mem (H1, ext1) (stRaw + 184#64) ⋆
                cell64 (stRaw + 208#64) td1.envVer ⋆ ed.mem (H1, ext1) envRaw ⋆
                region (tcRaw + 120#64) (tcCap - 120) ⋆
                v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) m1)
          have hInC : td1.c1.es ∈ mC := v2Obs_fb2_map_es_in_mem hTc1.2.2.2.2.1 h0 hmC
          have hInR : td1.c1.es ∈ mRest := by
            rcases hK with hEq | hEq | hEq | ⟨hneE, hEq⟩ | hF'
            · rw [hEq]; exact sep_mem_of_left (by
                unfold sfTcMem at hmRest; fperm hmRest) fun _ => v2Obs_fb2_cell64_mem_base
            · rw [hEq]; exact sep_mem_of_left (by fperm hmRest) fun _ => v2Obs_fb2_cell64_mem_base
            · rw [hEq]; obtain ⟨mE, _, huE, _, hmE, _⟩ := sep_iff.mp (by
                fperm hmRest : (ed.mem (H1, ext1) envRaw ⋆ _) mRest)
              rw [← huE, ExtHashMap.union_eq,
                ExtHashMap.mem_union_iff]; exact Or.inl (v2Obs_fb2_env_base_in_mem hEnv1 hmE)
            · rw [hEq]; obtain ⟨mE, _, huE, _, hmE, _⟩ := sep_iff.mp (by
                fperm hmRest : (ed.mem (H1, ext1) envRaw ⋆ _) mRest)
              rw [← huE, ExtHashMap.union_eq,
                ExtHashMap.mem_union_iff]; exact Or.inl (v2Obs_fb2_env_es_in_mem hEnv1 hneE hmE)
            · obtain ⟨mO, _, huO, _, hmO, _⟩ := sep_iff.mp (by fperm hmRest :
                (v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F ⋆ _) mRest)
              rw [← huO, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl (hF' mO hmO)
          exact sep_disjoint_mem_ne (sep_iff.mpr ⟨mC, mRest, rfl, hdj, rfl, rfl⟩)
            (fun _ h => h ▸ hInC) (fun _ h => h ▸ hInR) rfl
      · exact hKeep12 q c hq1 hqc1
    have hPres12 : LkDecodePreservesReach (H1, ext1) (H2, ext2) Rbase
        (fun q => q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
          ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F mF → q ∈ mF) :=
      ⟨⟨fun p v hp hden => lkDecodeDenNz_mono_on hle12 (heapClosed_reach H1 _)
          (TwoZoneReach.root hp) hden,
        fun q sz tok hK hraw1 => ⟨hKeepRaw12 q tok hK hraw1.1, hraw1.2⟩⟩, hle12⟩
    have hAr2 : v2EnvRecArityOk (H2, ext2) ed :=
      v2Obs_fb2_envRecArityOk_mono hEnv1 hAr1 hInv2.1.1 hle12
    have hBag2Swap : bagAdd (v2BagOfOptPtr r.1) (bagAdd td2.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr lh) rest)))) =
        bagAdd (v2BagOfOptPtr r.1) (bagAdd (v2BagOfTcTmp lh 0#64 0#64 0#64)
          (bagAdd td2.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) := by
      funext q; simp only [v2BagOfTcTmp, v2BagOfOptPtr, bagAdd, bagEmpty, ↓reduceIte]; omega
    have hFrC2 : v2ObsC1FreshAt pfxNm ng H2 td2 := by
      intro s hs hst k hk2
      rcases hc1p s hs hst (.num pfxNm k) hk2 with ⟨s0, hs0, hst0, hk1⟩ | hEq
      · exact hFrC1 s0 hs0 hst0 k hk1
      · exact hFidFresh k hEq.symm
    refine ⟨_, v2Obs_fb_freeTc_post_step hFree htcNe hcap120 htcFit hextNone rfl hle01 hPres12
      hSpl2 hEnv2 hTc2 hAr2 (by rw [hNg2]; exact hNg1) hPre0.2.2.2.2.2.2.2.1 hCok2
      (hBag2Swap ▸ hInv2) hFr2 hm2
      (fun H3 m3 hle23 hPost3 hRdy3 => ?_), fun _ _ h => h⟩
    have hFrC3 : v2ObsC1FreshAt pfxNm ng H3 td2 :=
      v2Obs_c1FreshAt_mono_heap (R := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
        hTc2 hPost3.2.2.2.2.2.2.1.1.1
        (hle23.anti fun q hq => heapReach_mono_roots
          (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq) hFrC2
    refine v2Obs_fb2_exprTail_step hErrMap hPost3 hRdy3
      (hRes.imp (fun h => ⟨h.1, h.2.1⟩) id)
      (fun rOut teOut m4 hPost4 hRdy4 h0 hne => ?_)
    have hRdyAt4 : v2ObsTcCachesReadyAt pfxNm ng H3 envRaw ed lctxN td2 :=
      hRdy4.imp id fun hOk => ⟨hOk, hFrC3⟩
    refine hQ rOut teOut H3 (AllocMap.erase ext2 tcRaw) td2 m4 hPost4 hRdyAt4 h0 fun hrNe => ?_
    obtain ⟨rfl, rfl⟩ := hne hrNe
    rcases hRes with ⟨_, _, rE, hrL2, hEqv⟩ | ⟨hr0, _⟩
    · refine ⟨rfl, rE, liveExprIn_mono_on hle23 (heapClosed_reach H2 _)
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hrNe]
          simp only [bagSingle, ↓reduceIte]; omega)) hrL2, hEqv⟩
    · exact absurd hr0 hrNe

end

/-! ## 3. Exact Fresh-FVar Specs & Discharges (`lk_lctx_mk_cdecl_fresh` & `lk_v2_ind_mk_local_for`)
  -/

private theorem c1_liveName_ne0 {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : p ≠ 0#64 := by
  cases nm with
  | anonymous => rw [show p = 1#64 from h]; decide
  | str _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1
  | num _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1

private theorem c1_liveName_liveObj {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : LkLiveObjAtH H p := by
  cases nm with
  | anonymous => rw [show p = 1#64 from h]; exact Or.inr (Or.inl (by decide))
  | str _ _ | num _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

private theorem c1_ctor_atPtr_2_u64 (p a b v : BitVec 64) (cap : Nat) :
    LkObjPayload.atPtr p cap (.ctor [a, b] (scalarToBytes i64 v)) =
      ((cell64 (p + 8#64) a ⋆ (cell64 (p + 16#64) b ⋆ emp)) ⋆
        cell64 (p + 24#64) v ⋆ region (p + 32#64) (cap - 32)) := by
  dsimp only [LkObjPayload.atPtr, array64]
  rw [show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    scalarToBytes_length, show i64.bytes = 8 from rfl]
  rfl

private theorem c1_lctx_push_node_step {rt lctx lh ln lp decl fidp : BitVec 64}
    {fid : LkName} {H : LkHeapMap} {ext : AllocMap} {R : Bag}
    {lctxNodes : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hFr : LkExtFramed ext (sfLocalCtxMem lctx lh ln lp ⋆ F))
    (hLctx : LiveLctxChainMemSafe H lctxNodes lh)
    (hfid : LiveNameIn H fidp fid) (hdecl : LiveLctxEntryMemSafe H decl fid)
    (hInv : v2HeapInv H (rcAdd1 (bagAdd (v2BagOfOptPtr lh) R) decl))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ sfLocalCtxMem lctx lh ln lp ⋆ F) m)
    (hOom : ∀ H' m', LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) R))) H H' →
      v2HeapInv H' (bagAdd (v2BagOfOptPtr lh) R) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ sfLocalCtxMem lctx lh ln lp ⋆ F) m' →
      Q (0#64, ()) m')
    (hOk : ∀ node H' m', node ≠ 0#64 → H ⊆_heap H' →
      v2HeapInv H' (rcAdd1 (bagAdd (v2BagOfOptPtr node) R) decl) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
       sfLocalCtxMem lctx node (ln + 1#64) lp ⋆ F) m' →
      Q (decl, ()) m') :
    lkAllocCtorRegionSpec (rt, 0#32, 2#32, 8#32, ()) m
      (fun (node, ()) m5 =>
        if node = 0#64 then
          lkDecExtCoreSpec (rt, decl, ()) m5 (fun _ m6 => Q (0#64, ()) m6) (fun _ _ _ _ => False)
        else
          lkNameHashSpec (fidp, ()) m5
            (fun (hh, ()) m6 =>
              lkIncSpec (decl, ()) m6
                (fun () m7 =>
                  lkCtorSetSpec (node, 0#32, decl, ()) m7
                    (fun () m8 =>
                      ∃ (head : BitVec 64) (R8 : Mem 64 → Prop),
                        (cell64 lctx head ⋆ R8) m8 ∧
                        lkCtorSetSpec (node, 1#32, head, ()) m8
                          (fun () m9 =>
                            lkCtorSetU64Spec (node, 16#32, hh, ()) m9
                              (fun () m10 =>
                                ∃ (head10 idx10 pool10 : BitVec 64) (R10 : Mem 64 → Prop),
                                  (lkLocalCtxMem lctx head10 idx10 pool10 ⋆ R10) m10 ∧
                                  ∀ m11,
                                    (lkLocalCtxMem lctx node (ln + 1#64) pool10 ⋆ R10) m11 →
                                    Q (decl, ()) m11)
                              (fun _ _ _ _ => False))
                          (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False))
                (fun _ _ _ _ => False))
            (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  dsimp only [lkAllocCtorRegionSpec]; rw [ite_eq_right (by decide)]
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh
    (by fperm hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      (sfLocalCtxMem lctx lh ln lp ⋆ F)) m)
  refine ⟨regs, live, rm, R0, hmU, fun node m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨regs', cap, hgeom, hn0, hal, hns, h32, hcapEq, _, _, _, hliveNone, hm1⟩
  · rw [ite_eq_left rfl]
    have hm1' := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    exact v2HeapInv_dec hFr hInv hm1' fun _ H' m' hle _ hInv' hm' => hOom H' m' hle hInv'
      (by fperm hm')
  · rw [ite_eq_right hn0]
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    have h32' : 32 ≤ cap := by simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h32
    simp only [show (0#32 : BitVec 32).toNat = 0 from rfl,
      show (2#32 : BitVec 32).toNat = 2 from rfl,
      show (8#32 : BitVec 32).toNat = 8 from rfl,
      List.replicate, array64_cons, array64_nil] at hm1
    rw [show node + 8#64 + 8 = node + 16#64 by rw [BitVec.add_assoc]; rfl,
      show node + BitVec.ofNat 64 (8 + 2 * 8) = node + 24#64 from rfl,
      show cap - (8 + 2 * 8) = cap - 24 from rfl] at hm1
    have hregSp : region (node + 24#64) (cap - 24) =
        (region (node + 24#64) 8 ⋆ region (node + 32#64) (cap - 32)) := by
      have hsp := region_split_at (p := node + 24#64) (a := 8) (b := cap - 24)
        (by omega) (by omega)
      rw [show node + 24#64 + BitVec.ofNat 64 8 = node + 32#64 by rw [BitVec.add_assoc]; rfl]
        at hsp
      exact hsp
    rw [hregSp] at hm1
    obtain ⟨mW, mRestW, huW, hdW, hmW, hmRestW⟩ := sep_iff.mp
      (by fperm hm1 : (region (node + 24#64) 8 ⋆ _) m1)
    obtain ⟨ws, hwsLen, hws⟩ := region_to_array64 1 (by decide) hmW
    have ⟨w2, hwsEq⟩ : ∃ w2, ws = [w2] := by
      rcases ws with _ | ⟨w2, _ | _⟩
      · simp at hwsLen
      · exact ⟨w2, rfl⟩
      · simp at hwsLen
    subst hwsEq; simp only [array64, sep_emp] at hws
    have hm1W : (MultiHeapInv rt regs' (live.insert node cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr node (lkMkCtorHdr 0 2 8) ⋆
        cell64 (node + 8#64) 1#64 ⋆ cell64 (node + 16#64) 1#64 ⋆
        cell64 (node + 24#64) w2 ⋆ region (node + 32#64) (cap - 32) ⋆ R0) m1 := by
      have h0 := sep_iff.mpr ⟨mW, mRestW, huW, hdW, hws, hmRestW⟩; fperm h0
    let eoTmp : LkHeapObj :=
      LkHeapObj.mk (lkMkCtorHdr 0 [1#64, 1#64].length (scalarToBytes i64 w2).length) cap
        (.ctor [1#64, 1#64] (scalarToBytes i64 w2))
    have hszLe : lkCtorAlignedSize [1#64, 1#64].length (scalarToBytes i64 w2).length ≤ cap := by
      rw [scalarToBytes_length, show i64.bytes = 8 from rfl]
      simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h32'
    have hcsCap : lkCtorAlignedSize [1#64, 1#64].length (scalarToBytes i64 w2).length < 65536 := by
      rw [scalarToBytes_length, show i64.bytes = 8 from rfl]
      change lkCtorAlignedSize 2 8 < 65536; decide
    obtain ⟨heoTmpWf, _, heoTmpRc, heoTmpTag, heoTmpOth⟩ :=
      lkCtorObj_wf_cs_lctx 0 [1#64, 1#64] (scalarToBytes i64 w2) cap (by decide)
      (by simp [lkMaxCtorNumObjs])
      (by rw [scalarToBytes_length, show i64.bytes = 8 from rfl]; decide) hszLe hcapLt hcsCap
    have hmTmpPay : (MultiHeapInv rt regs' (live.insert node cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr node eoTmp.hdr ⋆ eoTmp.pay.atPtr node cap ⋆ R0) m1 := by
      dsimp only [eoTmp]; rw [c1_ctor_atPtr_2_u64,
        show [1#64, 1#64].length = 2 from rfl,
        show (scalarToBytes i64 w2).length = 8 by rw [scalarToBytes_length]; rfl]
      fperm hm1W
    obtain ⟨hfr, hm1Ext⟩ := hIns node cap regs' m1 eoTmp.hdr eoTmp.pay hgeom hn0 hal hns heoTmpRc
      hliveNone heoTmpWf rfl hmTmpPay
    let H1 : LkHeapMap := H.insert node eoTmp
    have hch1 : ∀ c ∈ [1#64, 1#64], LkLiveObjAtH H c := fun c hc => by
      simp at hc; rcases hc with rfl | rfl <;> exact Or.inr (Or.inl (by decide))
    have hMd1 : ∀ e, LiveExprIn H1 node e → lkMDataDepth e ≤ 0 ∧ LkExprEmptyMData e :=
      fun e he =>
        (not_liveExprIn_of_other_ne (H := H1) (eo := eoTmp) (by simp [H1, LkHeapMap.insert])
          (fun e' ht => by
            dsimp only [eoTmp] at ht ⊢; rw [heoTmpTag] at ht; rw [heoTmpOth]
            cases e' <;> simp [Core.ProofsCoreAlgCommon.lkExprTag,
              UnivTcFullCicBase.lkExprNumObjFields] at ht ⊢) e he).elim
    let R0bag := rcAdd1 (bagAdd (v2BagOfOptPtr lh) R) decl
    have hSt0Sc : LkAlgHeapInvLe 0 H (rcAddList R0bag [1#64, 1#64]) :=
      lkAlgLe_add_scalar (Or.inr (by decide)) (lkAlgLe_add_scalar (Or.inr (by decide)) hInv.1)
    obtain ⟨hle01, hSt1⟩ := lkAlgLe_insert_fresh_steal hSt0Sc hn0 hns hfr rfl rfl
      (fun _ _ _ _ _ h => by cases h) (lkObjCsSzWf_mkCtor hcsCap hszLe) hch1 hMd1
    have hinv1 := lkTwoZoneExt_to_liveHeapInv hm1Ext hSt1.2.2.2.2.2.1
    have hfid1 : LiveNameIn H1 fidp fid :=
      liveNameIn_mono_on hle01.to_on (fun _ _ _ _ => trivial) trivial hfid
    have hHash1 := liveNameIn_hashAt_l hinv1 hfid1
    have hHashWrap : ∀ {K : Post [i64]}, K (fid.hash, ()) m1 →
        lkNameHashSpec (fidp, ()) m1 K (fun _ _ _ _ => False) := by
      intro K hK; dsimp only [lkNameHashSpec]; dsimp only [lkNameHashAt] at hHash1
      by_cases hsc : isTaggedScalar fidp = true
      · rw [ite_eq_left hsc] at hHash1 ⊢; exact hHash1 ▸ hK
      · rw [ite_eq_right hsc] at hHash1 ⊢
        obtain ⟨Rf, hRf⟩ := hHash1; exact ⟨fid.hash, Rf, hRf, hK⟩
    refine hHashWrap ?_
    have hdeclLive1 : LkLiveObjAtH H1 decl := hSt1.2.2.2.2.2.2.2 decl (by
      unfold rcSupp rcAdd1; dsimp only [R0bag]; unfold rcAdd1; simp only [↓reduceIte]; omega)
    refine lkAlgLe_inc hSt1 hdeclLive1 hm1Ext fun m3 _ _ hm3 => ?_
    let H2 : LkHeapMap := H1.incAtN decl 1
    have hdeclLive0 : LkLiveObjAtH H decl := hInv.1.2.2.2.2.2.2.2 decl (by
      unfold rcSupp rcAdd1; simp only [↓reduceIte]; omega)
    have hndN : node ≠ decl := fun heq => by
      subst heq
      rcases hdeclLive0 with rfl | hscD | ⟨od, hod⟩
      · exact hn0 rfl
      · exact absurd hscD (by rw [hns]; decide)
      · rw [hfr] at hod; cases hod
    have hH2node : H2 node = some eoTmp := by
      dsimp only [H2, LkHeapMap.incAtN]
      cases hdd : H1 decl with
      | none => simp [H1, LkHeapMap.insert]
      | some od => simp [LkHeapMap.insert, hndN, H1]
    have hheadLive0 : LkLiveObjAtH H lh := by
      by_cases hlh0 : lh = 0#64
      · exact Or.inl hlh0
      · exact hInv.1.2.2.2.2.2.2.2 lh (by
          unfold rcSupp rcAdd1 bagAdd v2BagOfOptPtr bagSingle
          rw [ite_eq_right hlh0]; simp only [↓reduceIte]; omega)
    rcases sep_pure_l.mp hm3 with ⟨_, hm3'⟩
    obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm3' :
      (LkZoneCoreInv rt H2 [] LkHeapMap.empty 0 ext 0 ⋆
       (LkPersistMem LkPersistMap.empty ⋆ sfLocalCtxMem lctx lh ln lp ⋆ F)) m3)
    have hnodeMem : node ∈ w.addrs := (w.domH node).mp ⟨eoTmp, hH2node⟩
    have hObjsSp := lkHeapObjsMem_split_mem H2 w.nd hnodeMem hH2node
    let RwBase : Mem 64 → Prop :=
      LeanObjHdr.bytesRep.atPtr node eoTmp.hdr ⋆ region (node + 32#64) (cap - 32) ⋆
      MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H2 (w.addrs.erase node) ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem LkPersistMap.empty ⋆ sfLocalCtxMem lctx lh ln lp ⋆ F
    have hm3Node : (cell64 (node + 8#64) 1#64 ⋆ cell64 (node + 16#64) 1#64 ⋆
        cell64 (node + 24#64) w2 ⋆ RwBase) m3 := by
      dsimp only [LkZoneCoreData.mem] at hmW; rw [hObjsSp] at hmW
      dsimp only [LkHeapObj.atPtr, eoTmp] at hmW; rw [c1_ctor_atPtr_2_u64] at hmW
      dsimp only [RwBase, eoTmp]; fperm hmW
    have hnO0 : node + 8#64 + ((0#32).setWidth 64 <<< 3) = node + 8#64 := by simp
    have hnO1 : node + 8#64 + ((1#32).setWidth 64 <<< 3) = node + 16#64 := by
      rw [BitVec.add_assoc]; rfl
    have hnO2 : node + 8#64 + (16#32).setWidth 64 = node + 24#64 := by rw [BitVec.add_assoc]; rfl
    refine ⟨1#64, cell64 (node + 16#64) 1#64 ⋆ cell64 (node + 24#64) w2 ⋆ RwBase,
      by rw [hnO0]; fperm hm3Node, fun m4 hm4 => ?_⟩
    rw [hnO0] at hm4
    obtain ⟨R4, hm4Ctx⟩ : ∃ R4, (cell64 lctx lh ⋆ R4) m4 := by
      dsimp only [RwBase] at hm4; unfold sfLocalCtxMem at hm4; exact ⟨_, by fperm hm4⟩
    refine ⟨lh, R4, hm4Ctx, 1#64,
      cell64 (node + 8#64) decl ⋆ cell64 (node + 24#64) w2 ⋆ RwBase,
      by rw [hnO1]; fperm hm4, fun m5 hm5 => ?_⟩
    rw [hnO1] at hm5
    refine ⟨w2, cell64 (node + 8#64) decl ⋆ cell64 (node + 16#64) lh ⋆ RwBase,
      by rw [hnO2]; fperm hm5, fun m6 hm6 => ?_⟩
    rw [hnO2] at hm6
    let Rlctx : Mem 64 → Prop :=
      cell64 (node + 8#64) decl ⋆ cell64 (node + 16#64) lh ⋆
      cell64 (node + 24#64) fid.hash ⋆ LeanObjHdr.bytesRep.atPtr node eoTmp.hdr ⋆
      region (node + 32#64) (cap - 32) ⋆ MultiHeapInv rt w.regs w.live ⋆
      lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H2 (w.addrs.erase node) ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem LkPersistMap.empty ⋆ F
    have hm6Lctx : (lkLocalCtxMem lctx lh ln lp ⋆ Rlctx) m6 := by
      dsimp only [RwBase, Rlctx] at hm6 ⊢; unfold sfLocalCtxMem at hm6; unfold lkLocalCtxMem
      fperm hm6
    refine ⟨lh, ln, lp, Rlctx, hm6Lctx, fun m7 hm7 => ?_⟩
    let eoFin : LkHeapObj :=
      LkHeapObj.mk (lkMkCtorHdr 0 [decl, lh].length (scalarToBytes i64 fid.hash).length) cap
        (.ctor [decl, lh] (scalarToBytes i64 fid.hash))
    let H3 : LkHeapMap := H2.insert node eoFin
    have hszFin : lkCtorAlignedSize [decl, lh].length (scalarToBytes i64 fid.hash).length ≤ cap :=
      by
      rw [scalarToBytes_length, show i64.bytes = 8 from rfl]
      simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h32'
    have hcsCapFin : lkCtorAlignedSize [decl, lh].length
        (scalarToBytes i64 fid.hash).length < 65536 := by
      rw [scalarToBytes_length, show i64.bytes = 8 from rfl]
      change lkCtorAlignedSize 2 8 < 65536; decide
    obtain ⟨heoFinWf, _, heoFinRc, heoFinTag, heoFinOth⟩ := lkCtorObj_wf_cs_lctx 0
      [decl, lh] (scalarToBytes i64 fid.hash) cap (by decide) (by simp [lkMaxCtorNumObjs])
      (by rw [scalarToBytes_length, show i64.bytes = 8 from rfl]; decide) hszFin hcapLt hcsCapFin
    have hH3eq : H3 = (H.incAtN decl 1).insert node eoFin := by
      funext q; dsimp only [H3, H2, H1, LkHeapMap.incAtN]
      by_cases hqn : q = node
      · subst hqn; simp [LkHeapMap.insert]
      · cases hdd : H decl with
        | none =>
          have h1d : (H.insert node eoTmp) decl = none := by simp [LkHeapMap.insert, Ne.symm hndN,
            hdd]
          rw [h1d]; simp [LkHeapMap.insert, hqn]
        | some od =>
          have h1d : (H.insert node eoTmp) decl = some od := by simp [LkHeapMap.insert,
            Ne.symm hndN, hdd]
          rw [h1d]; by_cases hqd : q = decl
          · subst hqd; simp [LkHeapMap.insert, hqn]
          · simp [LkHeapMap.insert, hqn, hqd]
    have hfrInc : (H.incAtN decl 1) node = none := by
      dsimp only [LkHeapMap.incAtN]; cases hdd : H decl with
      | none => exact hfr
      | some od => simp [LkHeapMap.insert, hndN, hfr]
    have hleInc := lkHeapLe_of_incAtN H decl 1
    have hle03 : H ⊆_heap H3 := hH3eq.symm ▸ hleInc.trans (lkHeapLe_of_alloc (obj := eoFin) hfrInc)
    have hObjsFin : lkHeapObjsMem H3 w.addrs =
        (eoFin.atPtr node ⋆ lkHeapObjsMem H2 (w.addrs.erase node)) := by
      rw [lkHeapObjsMem_split_mem H3 w.nd hnodeMem
        (by simp only [H3, LkHeapMap.insert, ↓reduceIte]; rfl)]
      congr 1; exact lkHeapObjsMem_congr (w.addrs.erase node) (fun q hq => by
        have hqn : q ≠ node := fun h => by subst h; exact List.Nodup.not_mem_erase w.nd hq
        simp [H3, LkHeapMap.insert, hqn])
    let w' : LkZoneCoreData rt H3 [] LkHeapMap.empty 0 ext 0 :=
      { regs := w.regs, live := w.live, rm := w.rm, addrs := w.addrs,
        dsRest := w.dsRest, dsCapBytes := w.dsCapBytes, nd := w.nd, qnd := w.qnd,
        disjHQ := fun _ => Or.inr rfl, domQ := w.domQ,
        delLen := w.delLen, delLe := w.delLe, hMinCap := w.hMinCap,
        liveObjs := w.liveObjs, cap0 := w.cap0, capPos := w.capPos, extra := w.extra,
        domH := (fun p => by
          by_cases hpn : p = node
          · subst hpn
            exact ⟨fun _ => hnodeMem, fun _ => ⟨eoFin, by simp only [H3, LkHeapMap.insert,
              ↓reduceIte]⟩⟩
          · simp only [H3, LkHeapMap.insert, hpn, ↓reduceIte]; exact w.domH p),
        objWf := (fun p o hp => by
          rcases hp with hp | hp
          · by_cases hpn : p = node
            · subst hpn; simp only [H3, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp
              subst hp; have hprev := w.objWf p eoTmp (Or.inl hH2node)
              exact ⟨hn0, hns, hal, heoFinRc, hprev.2.2.2.2.1, heoFinWf, fun _ _ h => by cases h⟩
            · simp only [H3, LkHeapMap.insert, hpn, ↓reduceIte] at hp; exact w.objWf p o (Or.inl hp)
          · cases hp),
        liveDom := (fun p => by
          rw [w.liveDom p]
          have hmpzEq : (∃ q o lc, (H2 q = some o ∨ LkHeapMap.empty q = some o) ∧
                o.pay.mpzBuf? = some (p, lc)) ↔
              (∃ q o lc, (H3 q = some o ∨ LkHeapMap.empty q = some o) ∧
                o.pay.mpzBuf? = some (p, lc)) := by
            constructor <;> rintro ⟨q, o, lc, hq | hq, hmp⟩
            · by_cases hqn : q = node
              · subst hqn; rw [hH2node] at hq; cases hq; cases hmp
              · exact ⟨q, o, lc, Or.inl (by simp [H3, LkHeapMap.insert, hqn, hq]), hmp⟩
            · cases hq
            · by_cases hqn : q = node
              · subst hqn; simp only [H3, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
                subst hq; cases hmp
              · simp only [H3, LkHeapMap.insert, hqn, ↓reduceIte] at hq; exact ⟨q, o, lc, Or.inl hq,
                  hmp⟩
            · cases hq
          simp only [hmpzEq]) }
    have hhdrEq : eoTmp.hdr = eoFin.hdr := by
      dsimp only [eoTmp, eoFin]
      rw [show [1#64, 1#64].length = 2 from rfl, show [decl, lh].length = 2 from rfl,
        scalarToBytes_length, scalarToBytes_length]
    have hm7Node : (LkZoneCoreData.mem w' ⋆
        (LkPersistMem LkPersistMap.empty ⋆ sfLocalCtxMem lctx node (ln + 1#64) lp ⋆ F)) m7 := by
      dsimp only [LkZoneCoreData.mem, w']; rw [hObjsFin]
      dsimp only [LkHeapObj.atPtr, eoFin]; rw [c1_ctor_atPtr_2_u64]
      dsimp only [Rlctx] at hm7; rw [hhdrEq] at hm7; dsimp only [eoFin] at hm7
      unfold lkLocalCtxMem at hm7; unfold sfLocalCtxMem; fperm hm7
    have hm7TZ : (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆
        sfLocalCtxMem lctx node (ln + 1#64) lp ⋆ F) m7 := by
      have hcore := lkZoneCore_pack w' hm7Node
      have htz : (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆
          (sfLocalCtxMem lctx node (ln + 1#64) lp ⋆ F)) m7 :=
        sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by fperm hcore⟩
      fperm htz
    have hInvInc : v2HeapInv (H.incAtN decl 1) (rcAdd1 R0bag decl) := by
      have hDecReach : HeapReach H (rcSupp R0bag) decl := TwoZoneReach.root (by
        unfold rcSupp; dsimp only [R0bag]; unfold rcAdd1; simp only [↓reduceIte]; omega)
      have hDummy : lkIncSpec (decl, ()) m (fun () _ => v2HeapInv (H.incAtN decl 1) (rcAdd1 R0bag
          decl)) (fun _ _ _ _ => False) :=
        v2HeapInv_inc hInv hdeclLive0 (Or.inr (Or.inr hDecReach))
          (by fperm hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
            (sfLocalCtxMem lctx lh ln lp ⋆ F)) m) (fun _ _ hI _ => hI)
      dsimp only [lkIncSpec] at hDummy
      rcases hdeclLive0 with rfl | hsc | ⟨od, hod⟩
      · rw [ite_eq_left (Or.inl rfl)] at hDummy; exact hDummy
      · rw [ite_eq_left (Or.inr hsc)] at hDummy; exact hDummy
      · have hwfD := hInv.1.1 decl od hod
        rw [ite_eq_right (not_or.mpr ⟨hwfD.1, by rw [hwfD.2]; decide⟩)] at hDummy
        rcases hDummy with ⟨hdr0, Rinc, hmInc, hCont⟩
        obtain ⟨m1, mR, _, hd, hm1, hmR⟩ := sep_iff.mp hmInc
        let bs0 := LeanObjHdr.bytesRep.toBytes hdr0
        let bs1 := LeanObjHdr.bytesRep.toBytes (lkIncRcN hdr0 1)
        have hlen0 : bs0.length = 8 := LeanObjHdr.bytesRep.toBytes_length hdr0
        have hlen1 : bs1.length = 8 := LeanObjHdr.bytesRep.toBytes_length _
        have hEq1 : m1 = bs0.At decl := by
          rw [LeanObjHdr.bytesRep.atPtr_eq_bytes] at hm1; exact hm1.symm
        have hd' : (bs1.At decl).inter mR = ∅ := by
          simp only [ExtHashMap.eq_empty_iff_forall_not_mem, ExtHashMap.inter_eq,
            ExtHashMap.mem_inter_iff] at hd ⊢
          intro k ⟨hk1, hk2⟩; refine hd k ⟨?_, hk2⟩
          rw [hEq1, ExtHashMap.mem_iff_isSome_getElem?, get?_At _ _ _ (by omega)]
          rw [ExtHashMap.mem_iff_isSome_getElem?, get?_At _ _ _ (by omega)] at hk1
          simp only [Option.isSome_iff_exists, List.getElem?_eq_some_iff, hlen0, hlen1] at hk1 ⊢
          exact let ⟨_, h, _⟩ := hk1; ⟨_, h, rfl⟩
        exact hCont ((bs1.At decl).union mR) (sep_iff.mpr ⟨bs1.At decl, mR, rfl, hd', by
          rw [LeanObjHdr.bytesRep.atPtr_eq_bytes]; rfl, hmR⟩)
    let Rpre : Bag := rcAdd1 R decl
    have hEqPre : rcAddList Rpre [decl, lh] =
        if lh = 0#64 then rcAdd1 (rcAdd1 R0bag decl) 0#64 else rcAdd1 R0bag decl := by
      funext p; by_cases hl0 : lh = 0#64
      · rw [ite_eq_left hl0]; subst hl0
        simp only [rcAddList, Rpre, R0bag, rcAdd1, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]
        by_cases h1 : p = decl <;> by_cases h2 : p = 0#64 <;> simp [h1, h2] <;> omega
      · rw [ite_eq_right hl0]
        simp only [rcAddList, Rpre, R0bag, rcAdd1, bagAdd, v2BagOfOptPtr, hl0, ↓reduceIte,
          bagSingle]
        by_cases h1 : p = decl <;> by_cases h2 : p = lh <;> simp [h1, h2] <;> omega
    have hInvPre : v2HeapInv (H.incAtN decl 1) (rcAddList Rpre [decl, lh]) := by
      rw [hEqPre]; by_cases hl0 : lh = 0#64
      · rw [ite_eq_left hl0]; exact v2HeapInv_add_scalar hInvInc (Or.inl rfl)
      · rw [ite_eq_right hl0]; exact hInvInc
    have hchFin : ∀ c ∈ [decl, lh], LkLiveObjAtH (H.incAtN decl 1) c := fun c hc => by
      have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.incAtN decl 1) q := fun q hq =>
        hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
          let ⟨oq', hoq', _⟩ := hleInc q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hup c hdeclLive0
      · exact hup c hheadLive0
    have hMdFin : ∀ e, LiveExprIn ((H.incAtN decl 1).insert node eoFin) node e →
        lkMDataDepth e ≤ 0 ∧ LkExprEmptyMData e := fun e he =>
      (not_liveExprIn_of_other_ne (H := (H.incAtN decl 1).insert node eoFin) (eo := eoFin)
        (by simp [LkHeapMap.insert]) (fun e' ht => by
          dsimp only [eoFin] at ht ⊢; rw [heoFinTag] at ht; rw [heoFinOth]
          cases e' <;> simp [Core.ProofsCoreAlgCommon.lkExprTag,
            UnivTcFullCicBase.lkExprNumObjFields] at ht ⊢) e he).elim
    obtain ⟨_, hSt3'⟩ := lkAlgLe_insert_fresh_steal hInvPre.1 hn0 hns hfrInc rfl rfl
      (fun _ _ _ _ _ h => by cases h) (lkObjCsSzWf_mkCtor hcsCapFin hszFin) hchFin hMdFin
    have hB3' := lkHeapMpzBoundWfOnReach_insert_nonMpz hInvPre.2 (p := node) (eo := eoFin)
      rfl (fun _ _ _ _ _ h => by cases h)
    have hEqR3 : rcAdd1 Rpre node = rcAdd1 (bagAdd (v2BagOfOptPtr node) R) decl := by
      funext p; simp only [Rpre, rcAdd1, bagAdd, v2BagOfOptPtr, hn0, ↓reduceIte, bagSingle]
      by_cases h1 : p = node <;> by_cases h2 : p = decl <;> simp [h1, h2] <;> omega
    have hInv3 : v2HeapInv H3 (rcAdd1 (bagAdd (v2BagOfOptPtr node) R) decl) :=
      hH3eq.symm ▸ (hEqR3 ▸ ⟨hSt3', hB3'⟩)
    exact hOk node H3 m7 hn0 hle03 hInv3 hm7TZ

private theorem c1_lctxMkCdeclFid_of_ext {rt lctx ng unP tyP lh ln lp ngPfx ngIdx : BitVec 64}
    {bi : BitVec 32} {H0 : LkHeapMap} {ext : AllocMap} {R : Bag} {lctxNodes : List (BitVec 64)}
    {pfxNm un : LkName} {tyE : LkExpr} {F : Mem 64 → Prop} {m0 : Mem 64}
    (hLctxNe : lctx ≠ 0#64) (hNgNe : ng ≠ 0#64) (hNgLt : ngIdx.toNat < 0xFFFFFFFF)
    (hLctx : LiveLctxChainMemSafe H0 lctxNodes lh) (hPfx : LiveNameIn H0 ngPfx pfxNm)
    (hun : LiveNameIn H0 unP un) (hRun : HeapReach H0 (rcSupp R) unP)
    (hty : LiveExprIn H0 tyP tyE) (hRty : HeapReach H0 (rcSupp R) tyP)
    (hInv0 : v2HeapInv H0 (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) R)))
    (hFr0 : LkExtFramed ext (sfLocalCtxMem lctx lh ln lp ⋆ sfNameGenMem ng ngPfx ngIdx ⋆ F))
    (hm0 : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ sfLocalCtxMem lctx lh ln lp ⋆
      sfNameGenMem ng ngPfx ngIdx ⋆ F) m0) :
    lkLctxMkCdeclFreshExtSpec (rt, lctx, ng, unP, tyP, bi, ()) m0
      (fun r m' => r.1 ≠ 0#64 → ∃ H', LkLiveHeapInv rt H' m' ∧
        LiveExprIn H' r.1 (.fvar (.num pfxNm ngIdx.toNat))) (fun _ _ _ _ => False) := by
  dsimp only [lkLctxMkCdeclFreshExtSpec]
  rw [ite_eq_right (not_or.mpr ⟨hLctxNe, hNgNe⟩)]
  let R0 := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) R)
  have hNgNeMax : ngIdx ≠ 0xFFFFFFFF#64 := fun heq => by
    rw [heq] at hNgLt; exact absurd hNgLt (by decide)
  have hNgLt63 : ngIdx.toNat < 2 ^ 63 := lt_trans hNgLt (by decide)
  have hPfxReach0 : ngPfx = 0#64 ∨ isTaggedScalar ngPfx = true ∨ HeapReach H0 (rcSupp R0) ngPfx :=
    Or.inr (Or.inr (TwoZoneReach.root (by
      have hne := c1_liveName_ne0 hPfx
      unfold rcSupp; dsimp only [R0]; unfold bagAdd v2BagOfOptPtr
      rw [ite_eq_right hne]; simp only [bagSingle, ↓reduceIte]; omega)))
  refine ⟨ngPfx, ngIdx, LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
      sfLocalCtxMem lctx lh ln lp ⋆ F,
    by unfold sfNameGenMem at hm0; unfold lkNameGenMem; fperm hm0, ?_⟩
  rw [ite_eq_right hNgNeMax]
  refine v2HeapInv_inc hInv0 (c1_liveName_liveObj hPfx) hPfxReach0
    (by fperm hm0 : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
      (sfLocalCtxMem lctx lh ln lp ⋆ sfNameGenMem ng ngPfx ngIdx ⋆ F)) m0)
    fun m1 hle01 hInv1 hm1 => ?_
  have hPfx1 : LiveNameIn (H0.incAtN ngPfx 1) ngPfx pfxNm :=
    liveNameIn_mono_on hle01.to_on (fun _ _ _ _ => trivial) trivial hPfx
  refine lkAlgLe_name_mk_num_box hFr0 hInv1.1 hInv1.2 hPfx1 hNgLt63 hm1
    fun fid H1 m2 _ hSt1 hB1 hm2 hfid1 => ?_
  dsimp only
  by_cases hfid0 : fid = 0#64
  · rw [ite_eq_left hfid0, ite_eq_left rfl]; exact fun h => absurd rfl h
  · rw [ite_eq_right hfid0]; rw [ite_eq_right hfid0] at hSt1 hB1
    obtain ⟨hle12Full, hfidNm1⟩ := hfid1 hfid0
    let fidNm : LkName := .num pfxNm ngIdx.toNat
    have hle02Full : H0 ⊆_heap H1 := hle01.trans hle12Full
    refine ⟨ngPfx, ngIdx, LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        sfLocalCtxMem lctx lh ln lp ⋆ F,
      by unfold sfNameGenMem at hm2; unfold lkNameGenMem; fperm hm2, fun m3 hm3 => ?_⟩
    rw [ite_eq_right hfid0]
    have hFr3 : LkExtFramed ext (sfLocalCtxMem lctx lh ln lp ⋆
        sfNameGenMem ng ngPfx (ngIdx + 1#64) ⋆ F) := by
      have h1 : LkExtFramed ext (cell64 (ng + 8#64) ngIdx ⋆
          (cell64 ng ngPfx ⋆ sfLocalCtxMem lctx lh ln lp ⋆ F)) :=
        fun q c hq mx hmx => hFr0 q c hq mx (by unfold sfNameGenMem; fperm hmx)
      have h2 := v2_extFramed_cell64_upd (v2 := ngIdx + 1#64) h1
      exact fun q c hq mx hmx => h2 q c hq mx (by unfold sfNameGenMem at hmx; fperm hmx)
    have hm3' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        (sfLocalCtxMem lctx lh ln lp ⋆ sfNameGenMem ng ngPfx (ngIdx + 1#64) ⋆ F)) m3 := by
      unfold lkNameGenMem at hm3; unfold sfNameGenMem; fperm hm3
    refine v2HeapInv_inc ⟨hSt1, hB1⟩ (c1_liveName_liveObj hfidNm1)
      (Or.inr (Or.inr (TwoZoneReach.root (by unfold rcSupp rcAdd1; simp only [↓reduceIte]; omega))))
      hm3' fun m4 hle23 hInv3 hm4 => ?_
    have hfid3 : LiveNameIn (H1.incAtN fid 1) fid fidNm :=
      liveNameIn_mono_on hle23.to_on (fun _ _ _ _ => trivial) trivial hfidNm1
    refine lkAlgLe_expr_mk_fvar hFr3 hInv3.1 hInv3.2 hfid3 hm4
      fun fv H3 m5 _ hSt3 hB3 hm5 hfv3 => ?_
    by_cases hfv0 : fv = 0#64
    · rw [ite_eq_left hfv0]; rw [ite_eq_left hfv0] at hSt3 hB3
      exact v2HeapInv_dec hFr3 ⟨hSt3, hB3⟩ hm5 fun _ _ _ _ _ _ _ h => absurd rfl h
    · rw [ite_eq_right hfv0]; rw [ite_eq_right hfv0] at hSt3 hB3
      obtain ⟨hle34Full, hfvE3⟩ := hfv3 hfv0
      have hle03Full : H0 ⊆_heap H3 := (hle02Full.trans hle23).trans hle34Full
      have hInv3' : v2HeapInv H3 (rcAdd1 (rcAdd1 R0 fid) fv) := ⟨hSt3, hB3⟩
      dsimp only [lkLctxMkCdeclExtSpec]
      rw [ite_eq_right (not_or.mpr ⟨hLctxNe, not_or.mpr ⟨hfid0,
        not_or.mpr ⟨c1_liveName_ne0 hun, liveExprIn_ne_zero hty⟩⟩⟩)]
      refine ⟨ln, LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆ cell64 lctx lh ⋆
          cell64 (lctx + 16#64) lp ⋆ sfNameGenMem ng ngPfx (ngIdx + 1#64) ⋆ F,
        by unfold sfLocalCtxMem at hm5; fperm hm5, ?_⟩
      by_cases hovf : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).ult ln = true
      · rw [ite_eq_left hovf, ite_eq_left rfl]
        refine v2HeapInv_dec hFr3 hInv3' hm5 fun _ _ _ _ _ hInv4 hm6 => ?_
        exact v2HeapInv_dec hFr3 hInv4 hm6 fun _ _ _ _ _ _ _ h => absurd rfl h
      · rw [ite_eq_right hovf]
        have hlnLt : ln.toNat < 2 ^ 63 := by
          have h1 := mt BitVec.ult_iff_toNat_lt.mpr hovf
          change ¬ ((0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat < ln.toNat) at h1
          have h2 : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 := by decide
          omega
        have hfid3' : LiveNameIn H3 fid fidNm :=
          liveNameIn_mono_on (hle23.trans hle34Full).to_on (fun _ _ _ _ => trivial) trivial hfidNm1
        have hun3 : LiveNameIn H3 unP un :=
          liveNameIn_mono_on hle03Full.to_on (fun _ _ _ _ => trivial) trivial hun
        have hty3 : LiveExprIn H3 tyP tyE :=
          liveExprIn_mono_on hle03Full.to_on (fun _ _ _ _ => trivial) trivial hty
        have hRun3 : HeapReach H3 (rcSupp (rcAdd1 (rcAdd1 R0 fid) fv)) unP :=
          heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, rcAdd1, R0, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H0 _) (hle03Full.to_on.anti fun _ _ =>
              trivial)
              (fun _ hx => TwoZoneReach.root hx) unP hRun)
        have hRty3 : HeapReach H3 (rcSupp (rcAdd1 (rcAdd1 R0 fid) fv)) tyP :=
          heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, rcAdd1, R0, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H0 _) (hle03Full.to_on.anti fun _ _ =>
              trivial)
              (fun _ hx => TwoZoneReach.root hx) tyP hRty)
        refine v2HeapInv_inc hInv3' (c1_liveName_liveObj hfid3')
          (Or.inr (Or.inr (TwoZoneReach.root (by
            unfold rcSupp rcAdd1; simp only [↓reduceIte]; omega))))
          hm5 fun m6 hle34a hInv4a hm6 => ?_
        have hun4a : LiveNameIn (H3.incAtN fid 1) unP un :=
          liveNameIn_mono_on hle34a.to_on (fun _ _ _ _ => trivial) trivial hun3
        refine v2HeapInv_inc hInv4a (c1_liveName_liveObj hun4a)
          (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, rcAdd1] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H3 _) (hle34a.to_on.anti fun _ _ => trivial)
              (fun _ hx => TwoZoneReach.root hx) unP hRun3)))) hm6
          fun m7 hle45a hInv5a hm7 => ?_
        have hle35a := hle34a.trans hle45a
        have hty5a : LiveExprIn ((H3.incAtN fid 1).incAtN unP 1) tyP tyE :=
          liveExprIn_mono_on hle35a.to_on (fun _ _ _ _ => trivial) trivial hty3
        refine v2HeapInv_inc hInv5a (liveExprIn_liveObjAtH hty5a)
          (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, rcAdd1] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H3 _) (hle35a.to_on.anti fun _ _ => trivial)
              (fun _ hx => TwoZoneReach.root hx) tyP hRty3)))) hm7
          fun m8 hle56a hInv6a hm8 => ?_
        have hle36a := hle35a.trans hle56a
        have hle06a := hle03Full.trans hle36a
        let H6a := ((H3.incAtN fid 1).incAtN unP 1).incAtN tyP 1
        let Rbase := rcAdd1 (rcAdd1 R0 fid) fv
        have hEqL : rcAddList Rbase [lkBox ln, fid, unP, tyP] =
            rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 Rbase fid) unP) tyP) (lkBox ln) := by
          funext q; simp only [rcAddList, rcAdd1]; omega
        have hInv6List : v2HeapInv H6a (rcAddList Rbase [lkBox ln, fid, unP, tyP]) :=
          hEqL ▸ v2HeapInv_add_scalar hInv6a (Or.inr (lkBox_isTaggedScalar_l ln))
        have hfid6a : LiveNameIn H6a fid fidNm :=
          liveNameIn_mono_on hle36a.to_on (fun _ _ _ _ => trivial) trivial hfid3'
        have hun6a : LiveNameIn H6a unP un :=
          liveNameIn_mono_on hle36a.to_on (fun _ _ _ _ => trivial) trivial hun3
        have hty6a : LiveExprIn H6a tyP tyE :=
          liveExprIn_mono_on hle36a.to_on (fun _ _ _ _ => trivial) trivial hty3
        refine lkAlgLe_ldecl_mk_cdecl hFr3 hInv6List.1 hInv6List.2 hlnLt hfid6a hun6a hty6a hm8
          fun decl H7 m9 _ hSt7 hB7 hm9 hdecl7 => ?_
        by_cases hd0 : decl = 0#64
        · rw [ite_eq_left hd0, ite_eq_left rfl]; rw [ite_eq_left hd0] at hSt7 hB7
          refine v2HeapInv_dec hFr3 ⟨hSt7, hB7⟩ hm9 fun _ _ _ _ _ hInv8 hm10 => ?_
          exact v2HeapInv_dec hFr3 hInv8 hm10 fun _ _ _ _ _ _ _ h => absurd rfl h
        · rw [ite_eq_right hd0]; rw [ite_eq_right hd0] at hSt7 hB7
          obtain ⟨hle67Full, hEnt7⟩ := hdecl7 hd0
          have hle07Full : H0 ⊆_heap H7 := hle06a.trans hle67Full
          have hfid7 : LiveNameIn H7 fid fidNm :=
            liveNameIn_mono_on hle67Full.to_on (fun _ _ _ _ => trivial) trivial hfid6a
          have hfvE7 : LiveExprIn H7 fv (.fvar fidNm) :=
            liveExprIn_mono_on (hle36a.trans hle67Full).to_on (fun _ _ _ _ => trivial) trivial hfvE3
          have hLctx7 : LiveLctxChainMemSafe H7 lctxNodes lh :=
            liveLctxChainMemSafe_mono_on hle07Full.to_on (fun _ _ _ _ => trivial) trivial hLctx
          let Rrest := rcAdd1 (rcAdd1 (bagAdd (v2BagOfOptPtr ngPfx) R) fid) fv
          have hEqR7 : rcAdd1 Rbase decl = rcAdd1 (bagAdd (v2BagOfOptPtr lh) Rrest) decl := by
            funext q; simp only [Rbase, R0, Rrest, rcAdd1, bagAdd]; omega
          refine c1_lctx_push_node_step (F := sfNameGenMem ng ngPfx (ngIdx + 1#64) ⋆ F)
            (Q := fun (res, ()) m10 =>
              if res = 0#64 then
                lkDecExtCoreSpec (rt, fv, ()) m10
                  (fun _ m11 => lkDecExtCoreSpec (rt, fid, ()) m11
                    (fun _ m12 => (0#64 : BitVec 64) ≠ 0#64 → ∃ H', LkLiveHeapInv rt H' m12 ∧
                      LiveExprIn H' 0#64 (.fvar fidNm)) (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False)
              else
                lkDecExtCoreSpec (rt, res, ()) m10
                  (fun _ m11 => lkDecExtCoreSpec (rt, fid, ()) m11
                    (fun _ m12 => fv ≠ 0#64 → ∃ H', LkLiveHeapInv rt H' m12 ∧
                      LiveExprIn H' fv (.fvar fidNm)) (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
            (fun q c hq mx hmx => hFr3 q c hq mx (by fperm hmx)) hLctx7 hfid7 hEnt7
            (hEqR7 ▸ (⟨hSt7, hB7⟩ : v2HeapInv H7 (rcAdd1 Rbase decl))) (by fperm hm9)
            (fun H8 m10 _ hInv8 hm10 => by
              dsimp only; rw [ite_eq_left rfl]
              have hEq8 : bagAdd (v2BagOfOptPtr lh) Rrest = rcAdd1 (rcAdd1 R0 fid) fv := by
                funext q; simp only [Rrest, R0, rcAdd1, bagAdd]
                by_cases h1 : q = fv <;> by_cases h2 : q = fid <;> simp [h1, h2] <;> omega
              refine v2HeapInv_dec hFr3 (hEq8 ▸ hInv8) (by fperm hm10)
                fun _ _ _ _ _ hInv9 hm11 => ?_
              exact v2HeapInv_dec hFr3 hInv9 hm11 fun _ _ _ _ _ _ _ h => absurd rfl h)
            fun node H8 m10 hnode0 hle78Full hInv8 hm10 => by
              dsimp only; rw [ite_eq_right hd0]
              have hFr8 : LkExtFramed ext (sfLocalCtxMem lctx node (ln + 1#64) lp ⋆
                  sfNameGenMem ng ngPfx (ngIdx + 1#64) ⋆ F) := by
                have h1 : LkExtFramed ext (cell64 lctx lh ⋆ (cell64 (lctx + 8#64) ln ⋆
                    cell64 (lctx + 16#64) lp ⋆ sfNameGenMem ng ngPfx (ngIdx + 1#64) ⋆ F)) :=
                  fun q c hq mx hmx => hFr3 q c hq mx (by unfold sfLocalCtxMem; fperm hmx)
                have h2 := v2_extFramed_cell64_upd (v2 := node) h1
                have h3 : LkExtFramed ext (cell64 (lctx + 8#64) ln ⋆ (cell64 lctx node ⋆
                    cell64 (lctx + 16#64) lp ⋆ sfNameGenMem ng ngPfx (ngIdx + 1#64) ⋆ F)) :=
                  fun q c hq mx hmx => h2 q c hq mx (by fperm hmx)
                have h4 := v2_extFramed_cell64_upd (v2 := ln + 1#64) h3
                exact fun q c hq mx hmx => h4 q c hq mx (by unfold sfLocalCtxMem at hmx; fperm hmx)
              refine v2HeapInv_dec hFr8 hInv8 (by fperm hm10) fun _ H9 m11 hle89 _ hInv9 hm11 => ?_
              let Rfin := bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr node)
                (bagAdd (v2BagOfOptPtr ngPfx) R))
              have hEq9 : bagAdd (v2BagOfOptPtr node) Rrest = rcAdd1 Rfin fid := by
                funext q
                simp only [Rrest, Rfin, rcAdd1, bagAdd, v2BagOfOptPtr, hfv0, hnode0, ↓reduceIte,
                  bagSingle]
                by_cases h1 : q = fid <;> by_cases h2 : q = fv <;> simp [h1, h2] <;> omega
              refine v2HeapInv_dec hFr8 (hEq9 ▸ hInv9) hm11 fun _ H10 m12 hle910 _ hInv10 hm12 _ =>
                ?_
              have hFvE8 : LiveExprIn H8 fv (.fvar fidNm) :=
                liveExprIn_mono_on hle78Full.to_on (fun _ _ _ _ => trivial) trivial hfvE7
              have hFvR8 : HeapReach H8 (rcSupp (bagAdd (v2BagOfOptPtr node) Rrest)) fv :=
                TwoZoneReach.root (by
                  simp only [Rrest, rcSupp, rcAdd1, bagAdd]; simp only [↓reduceIte]; omega)
              have hFvE9 : LiveExprIn H9 fv (.fvar fidNm) :=
                liveExprIn_mono_on hle89 (heapClosed_reach H8 _) hFvR8 hFvE8
              have hFvR9 : HeapReach H9 (rcSupp Rfin) fv :=
                TwoZoneReach.root (by
                  simp only [Rfin, rcSupp, bagAdd, v2BagOfOptPtr, hfv0, ↓reduceIte,
                    bagSingle]; omega)
              exact ⟨H10, lkTwoZoneExt_to_liveHeapInv (by fperm hm12) hInv10.1.2.2.2.2.2.1,
                liveExprIn_mono_on hle910 (heapClosed_reach H9 _) hFvR9 hFvE9⟩

private theorem c1_lift_l1_to_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hNot1b : nm ∉ lkSfAccHookMod.fns.map Fn.name)
    (hNotL2 : nm ∉ lkSfTcEngineSccMod.fns.map Fn.name)
    (hNotPre : nm ∉ sfV2IndPreFns.map Fn.name)
    (hXFree : ∀ xs m Q X, S xs m Q X → S xs m Q (fun _ _ _ _ => False))
    (hL1 : (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has nm S := by
  let Γ1b := foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let G0 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2Plain Γ1b
  have hG0 : G0.Has nm S := fun xs m Q X hs => by
    dsimp only [G0, extendSemEnv]; rw [ite_eq_right hNotL2]
    dsimp only [Γ1b]
    rw [foldFnEnv_eq_of_not_mem hNot1b]
    exact hL1 xs m Q (fun _ _ _ _ => False) (hXFree xs m Q X hs)
  have hPre : (sfV2IndPreEnv ro sfBotCodeSpec G0).Has nm S := fun xs m Q X hs => by
    unfold sfV2IndPreEnv
    generalize sfV2IndPreFns = pf at hNotPre ⊢
    rw [foldFnEnv_eq_of_not_mem hNotPre]; exact hG0 xs m Q X hs
  exact fun xs m Q X hs =>
    v2Obs_preEnv_wired86_le_canon deps hL2Sub ro hL1Le _ _ _ xs m Q X (hPre xs m Q X hs)

public section

/-- Exact fresh-fvar `lk_lctx_mk_cdecl_fresh` spec: extends `v2ObsLctxMkCdeclValSpec` with
`fid = .num pfxNm ngIdx.toNat ∧ ng' = ngIdx + 1#64` on non-null return! -/
@[expose] def v2ObsLctxMkCdeclExactSpec : Spec [i64, i64, i64, i64, i64, i32] [i64] :=
  fun (rt, lctx, ng, userName, typeP, _, ()) m Q _ =>
    ∃ (lh ln lp ngPfx ngIdx : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag)
      (lctxNodes : List (BitVec 64)) (pfxNm uNm : LkName) (tyE : LkExpr) (F : Mem 64 → Prop),
      lctx ≠ 0#64 ∧ ng ≠ 0#64 ∧ ngIdx.toNat < 0xFFFFFFFF ∧
      LiveLctxChainMemSafe H lctxNodes lh ∧ LiveNameIn H ngPfx pfxNm ∧
      v2ObsLctxFreshAt pfxNm ngIdx H lctxNodes ∧ v2ObsLctxNoDup H lctxNodes ∧
      LiveNameIn H userName uNm ∧ HeapReach H (rcSupp R) userName ∧
      LiveExprIn H typeP tyE ∧ HeapReach H (rcSupp R) typeP ∧
      v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) R)) ∧
      LkExtFramed ext (sfLocalCtxMem lctx lh ln lp ⋆ sfNameGenMem ng ngPfx ngIdx ⋆ F) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       sfLocalCtxMem lctx lh ln lp ⋆ sfNameGenMem ng ngPfx ngIdx ⋆ F) m ∧
      ∀ (fv lh' ln' ng' : BitVec 64) (H' : LkHeapMap) (lctxN' : List (BitVec 64)) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) R)))) H H' →
        (ng' = ngIdx ∨ ng' = ngIdx + 1#64) →
        LiveLctxChainMemSafe H' lctxN' lh' →
        v2ObsLctxFreshAt pfxNm ng' H' lctxN' → v2ObsLctxNoDup H' lctxN' →
        v2HeapInv H' (bagAdd (v2BagOfOptPtr fv)
          (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) R))) →
        (fv = 0#64 → lh' = lh ∧ lctxN' = lctxNodes) →
        (fv ≠ 0#64 → ng' = ngIdx + 1#64 ∧
          LiveExprIn H' fv (.fvar (.num pfxNm ngIdx.toNat)) ∧ lctxN' = lh' :: lctxNodes ∧
          v2FvarInLctx H' lctxN' (.num pfxNm ngIdx.toNat) ∧
          v2ObsLctxFvarTy H' lctxN' (.num pfxNm ngIdx.toNat) tyE ∧
          (∀ fid' ty', v2ObsLctxFvarTy H lctxNodes fid' ty' → fid' ≠ .num pfxNm ngIdx.toNat)) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
         sfLocalCtxMem lctx lh' ln' lp ⋆ sfNameGenMem ng ngPfx ng' ⋆ F) m' →
        Q (fv, ()) m'

/-- Exact fresh-fvar `lk_v2_ind_mk_local_for` spec: extends `v2ObsMkLocalForValSpec` with
`fid = .num pfxNm ngIdx.toNat ∧ ng' = ngIdx + 1#64` on non-null return! -/
@[expose] def v2ObsMkLocalForExactSpec : Spec [i64, i64] [i64] :=
  fun (st, piP, ()) m Q _ =>
    ∃ (rt lh ln pool ngPfx ngIdx : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag)
      (lctxNodes : List (BitVec 64)) (pfxNm un : LkName) (dom body : LkExpr) (bi : LkBinderInfo)
      (F : Mem 64 → Prop),
      st + 168#64 ≠ 0#64 ∧ st + 192#64 ≠ 0#64 ∧ ngIdx.toNat < 0xFFFFFFFF ∧
      LiveLctxChainMemSafe H lctxNodes lh ∧ LiveNameIn H ngPfx pfxNm ∧
      v2ObsLctxFreshAt pfxNm ngIdx H lctxNodes ∧ v2ObsLctxNoDup H lctxNodes ∧
      LiveExprIn H piP (.forallE un dom body bi) ∧ HeapReach H (rcSupp R) piP ∧
      v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) R)) ∧
      LkExtFramed ext (cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
        sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
       sfLocalCtxMem (st + 168#64) lh ln pool ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) m ∧
      ∀ (fv lh' ln' ng' : BitVec 64) (H' : LkHeapMap) (lctxN' : List (BitVec 64)) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) R)))) H H' →
        (ng' = ngIdx ∨ ng' = ngIdx + 1#64) →
        LiveLctxChainMemSafe H' lctxN' lh' →
        v2ObsLctxFreshAt pfxNm ng' H' lctxN' → v2ObsLctxNoDup H' lctxN' →
        v2HeapInv H' (bagAdd (v2BagOfOptPtr fv)
          (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) R))) →
        (fv = 0#64 → lh' = lh ∧ lctxN' = lctxNodes) →
        (fv ≠ 0#64 → ng' = ngIdx + 1#64 ∧
          LiveExprIn H' fv (.fvar (.num pfxNm ngIdx.toNat)) ∧ lctxN' = lh' :: lctxNodes ∧
          v2FvarInLctx H' lctxN' (.num pfxNm ngIdx.toNat) ∧
          v2ObsLctxFvarTy H' lctxN' (.num pfxNm ngIdx.toNat) dom ∧
          (∀ fid' ty', v2ObsLctxFvarTy H lctxNodes fid' ty' → fid' ≠ .num pfxNm ngIdx.toNat)) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ cell64 st rt ⋆
         sfLocalCtxMem (st + 168#64) lh' ln' pool ⋆ sfNameGenMem (st + 192#64) ngPfx ng' ⋆ F) m' →
        Q (fv, ()) m'

/-- **Compiled Exact `lk_lctx_mk_cdecl_fresh` Discharge (`v2Obs_lctxMkCdeclExact_of_canon`):**
proves `fid = .num pfxNm ngIdx.toNat ∧ ng' = ngIdx + 1#64` directly on `sfV2IndCanonPreEnv`! -/
theorem v2Obs_lctxMkCdeclExact_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro))) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_lctx_mk_cdecl_fresh" v2ObsLctxMkCdeclExactSpec := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hMono : v2ObsEnvPostMono Γc :=
    sfV2IndCanonPreEnv_postMono L1Mod L2PlainMod semL2Plain ro hSemM
  have hConj : v2ObsEnvConj Γc :=
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA
  have hVal := v2Obs_lctxMkCdeclVal_of_canon deps api hL2Sub ro hL1Le hB128
  have hExt : Γc.Has "lk_lctx_mk_cdecl_fresh" lkLctxMkCdeclFreshExtSpec :=
    c1_lift_l1_to_canon deps hL2Sub ro hL1Le (by decide) (by decide) (by decide)
      (fun _ _ _ _ h => h)
      (sfCanonΓL1_has_lctx_mk_cdecl_fresh_ext ro UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup)
  rintro ⟨rt, lctx, ng, unP, tyP, bi, ⟨⟩⟩ m Q X
    ⟨lh, ln, lp, ngPfx, ngIdx, H0, ext, R, lctxNodes, pfxNm, un, tyE, F,
     hLctxNe, hNgNe, hNgLt, hLctx, hPfx, hFr0, hNd0, hun, hRun, hty, hRty, hInv0, hFr0m, hm0, hQ⟩
  let P1 : Post [i64] := fun r m' =>
    ∃ (lh' ln' ng' : BitVec 64) (H' : LkHeapMap) (lctxN' : List (BitVec 64)),
      LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) R)))) H0 H' ∧
      (ng' = ngIdx ∨ ng' = ngIdx + 1#64) ∧
      LiveLctxChainMemSafe H' lctxN' lh' ∧
      v2ObsLctxFreshAt pfxNm ng' H' lctxN' ∧ v2ObsLctxNoDup H' lctxN' ∧
      v2HeapInv H' (bagAdd (v2BagOfOptPtr r.1)
        (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) R))) ∧
      (r.1 = 0#64 → lh' = lh ∧ lctxN' = lctxNodes) ∧
      (r.1 ≠ 0#64 → ∃ fid, LiveExprIn H' r.1 (.fvar fid) ∧ lctxN' = lh' :: lctxNodes ∧
        v2FvarInLctx H' lctxN' fid ∧ v2ObsLctxFvarTy H' lctxN' fid tyE ∧
        (∀ fid' ty', v2ObsLctxFvarTy H0 lctxNodes fid' ty' → fid' ≠ fid)) ∧
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
       sfLocalCtxMem lctx lh' ln' lp ⋆ sfNameGenMem ng ngPfx ng' ⋆ F) m'
  let P2 : Post [i64] := fun r m' =>
    r.1 ≠ 0#64 → ∃ H', LkLiveHeapInv rt H' m' ∧
      LiveExprIn H' r.1 (.fvar (.num pfxNm ngIdx.toNat))
  have h1 : Γc "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] [i64]
      (rt, lctx, ng, unP, tyP, bi, ()) m P1 X :=
    hVal (rt, lctx, ng, unP, tyP, bi, ()) m P1 X
      ⟨lh, ln, lp, ngPfx, ngIdx, H0, ext, R, lctxNodes, pfxNm, un, tyE, F,
       hLctxNe, hNgNe, hNgLt, hLctx, hPfx, hFr0, hNd0, hun, hRun, hty, hRty, hInv0, hFr0m, hm0,
       fun fv lh' ln' ng' H' lctxN' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
         ⟨lh', ln', ng', H', lctxN', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩
  have h2 : Γc "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] [i64]
      (rt, lctx, ng, unP, tyP, bi, ()) m P2 X :=
    hExt (rt, lctx, ng, unP, tyP, bi, ()) m P2 X
      (c1_lctxMkCdeclFid_of_ext hLctxNe hNgNe hNgLt hLctx hPfx hun hRun hty hRty hInv0 hFr0m hm0)
  refine hMono _ _ _ _ _ _ _ _ (fun r m' ⟨hp1, hp2⟩ => ?_) (hConj h1 h2)
  obtain ⟨lh', ln', ng', H', lctxN', hle, hng, hCh, hFr', hNd', hInv', h0, hne, hm'⟩ := hp1
  refine hQ r.1 lh' ln' ng' H' lctxN' m' hle hng hCh hFr' hNd' hInv' h0 (fun hr0 => ?_) hm'
  obtain ⟨fid, hFv, hlEq, hInL, hTy, hNotOld⟩ := hne hr0
  obtain ⟨H2, hLh2, hFv2⟩ := hp2 hr0
  have hLh1 := lkTwoZoneExt_to_liveHeapInv (by fperm hm') hInv'.1.2.2.2.2.2.1
  cases v2Obs_liveHeapInv_expr_det hLh1 hLh2 hFv hFv2
  have hng1 : ng' = ngIdx + 1#64 := by
    rcases hng with hEq | hEq
    · exfalso
      rw [hEq] at hFr'
      obtain ⟨p, dp, np, ip, fp, up, tp, idx, un', bi', hp, hcP, hcD, hIdx, hFp, hUp, hTp⟩ := hTy
      have hlt := hFr' p hp dp np _ (.num pfxNm ngIdx.toNat) hcP
        (Or.inl ⟨ip, fp, up, tp, idx, un', tyE, bi', hcD, hIdx, hFp, hUp, hTp⟩) ngIdx.toNat rfl
      exact Nat.lt_irrefl _ hlt
    · exact hEq
  exact ⟨hng1, hFv, hlEq, hInL, hTy, hNotOld⟩

/-- **Compiled Exact `lk_v2_ind_mk_local_for` Discharge (`v2Obs_mkLocalForExact_of_canon`):**
proves `fid = .num pfxNm ngIdx.toNat ∧ ng' = ngIdx + 1#64` directly on `sfV2IndCanonPreEnv`! -/
theorem v2Obs_mkLocalForExact_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro))) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_v2_ind_mk_local_for" v2ObsMkLocalForExactSpec := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hMkLocSound : Γc.Has "lk_v2_ind_mk_local_for" (v2IndMkLocalForSpec Γc) := by
    let Γ2 := sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro
    have hx2 : EnvXFree Γ2 := by unfold Γ2 sfCanonΓ2Plain; exact extendSemEnv_xFree _ _ _
    let pre17 := sfV2IndPreFns.take 17
    let suf17 := sfV2IndPreFns.drop 18
    have hsp : sfV2IndPreFns = pre17 ++ lk_v2_ind_mk_local_for :: suf17 := by
      dsimp only [pre17, suf17, sfV2IndPreFns]; rfl
    have hPreEq : Γc = foldFnEnv ro sfBotCodeSpec Γ2 (pre17 ++ lk_v2_ind_mk_local_for :: suf17) :=
      by
      dsimp only [Γc]; unfold sfV2IndCanonPreEnv sfV2IndPreEnv; rw [← hsp]
    rw [hPreEq]
    intro xs m Q X hs
    rw [foldFnEnv_append _ _ hx2]
    have hNotSuf : "lk_v2_ind_mk_local_for" ∉ suf17.map Fn.name := by decide
    rw [show foldFnEnv ro sfBotCodeSpec (foldFnEnv ro sfBotCodeSpec Γ2 pre17)
        (lk_v2_ind_mk_local_for :: suf17) =
        foldFnEnv ro sfBotCodeSpec
          (extendFnEnv ro sfBotCodeSpec (foldFnEnv ro sfBotCodeSpec Γ2 pre17)
            lk_v2_ind_mk_local_for) suf17 from rfl]
    rw [foldFnEnv_eq_of_not_mem hNotSuf]
    dsimp only [extendFnEnv]
    rw [show lk_v2_ind_mk_local_for.name = "lk_v2_ind_mk_local_for" from rfl, ite_eq_left rfl]
    refine ⟨rfl, rfl, ?_⟩
    have hAg : ∀ g ∈ (["lk_ctor_get", "lk_expr_binder_info", "lk_lctx_mk_cdecl_fresh"] : List Sym),
        ∀ as bs ys my P E,
        foldFnEnv ro sfBotCodeSpec Γ2 (pre17 ++ lk_v2_ind_mk_local_for :: suf17) g as bs ys my P E →
        foldFnEnv ro sfBotCodeSpec Γ2 pre17 g as bs ys my P E := by
      intro g hg as bs ys my P E h
      have hnin : g ∉ (lk_v2_ind_mk_local_for :: suf17).map Fn.name := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl <;> decide
      rw [foldFnEnv_append _ _ hx2, foldFnEnv_eq_of_not_mem hnin] at h
      exact foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ _ E h
    have hs' : v2IndMkLocalForSpec (foldFnEnv ro sfBotCodeSpec Γ2 pre17) xs m Q
        (fun _ _ _ _ => False) := by
      rcases xs with ⟨st, piP, ⟨⟩⟩
      dsimp only [v2IndMkLocalForSpec] at hs ⊢
      obtain ⟨R1, hc1, hk1⟩ := hs
      refine ⟨R1, hAg "lk_ctor_get" (by simp) _ _ _ _ _ _ hc1, fun r1 m1 hr1 => ?_⟩
      obtain ⟨R2, hc2, hk2⟩ := hk1 r1 m1 hr1
      refine ⟨R2, hAg "lk_ctor_get" (by simp) _ _ _ _ _ _ hc2, fun r2 m2 hr2 => ?_⟩
      obtain ⟨R3, hc3, hk3⟩ := hk2 r2 m2 hr2
      refine ⟨R3, hAg "lk_expr_binder_info" (by simp) _ _ _ _ _ _ hc3, fun r3 m3 hr3 => ?_⟩
      refine v2Rd64_mono (hk3 r3 m3 hr3) fun rt _ ⟨R4, hc4, hk4⟩ =>
        ⟨R4, hAg "lk_lctx_mk_cdecl_fresh" (by simp) _ _ _ _ _ _ hc4, hk4⟩
    exact func_wp_to_wpRoInd (UnivV2SimpleIndSoundHelpers.lk_v2_ind_mk_local_for_wp
      (v2EnvSub_refl _) xs m Q _ hs')
  obtain ⟨hRt, hEL, _, _⟩ := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hGet := hRt.2.2.2.2.1
  have hBi := hEL.2.2.2.2.2.2.2.2.2.1
  have hMkCd := v2Obs_lctxMkCdeclExact_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  rintro ⟨st, piP, ⟨⟩⟩ m0 Q X
    ⟨rt, lh, ln, pool, ngPfx, ngIdx, H0, ext, R, lctxNodes, pfxNm, un, dom, body, bi, F,
     hLctxNe, hNgNe, hNgLt, hLctx, hPfx, hFr0, hNd0, hPi, hPiR, hInv0, hFr0m, hm0, hQ⟩
  refine hMkLocSound (st, piP, ()) m0 Q X ?_
  dsimp only [v2IndMkLocalForSpec]
  have hLh0 := lkTwoZoneExt_to_liveHeapInv (by fperm hm0) hInv0.1.2.2.2.2.2.1
  rcases hPi with ⟨unP, domP, bodyP, hcPi, hUn, hDom, _⟩
  have ⟨eUn, _, _, hGetUn⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi (k := 0) (by simp) (by simp)
  have ⟨eDom, _, _, hGetDom⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi (k := 1) (by simp) (by simp)
  have hUnR : HeapReach H0 (rcSupp R) unP := TwoZoneReach.step hPiR eUn
  have hDomR : HeapReach H0 (rcSupp R) domP := TwoZoneReach.step hPiR eDom
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun u mx => u = unP ∧ mx = m0) hGet
    (hGetUn (by decide) m0 hLh0 _ _ ⟨rfl, rfl⟩)) fun u mx ⟨hu, hmx⟩ => ?_
  cases hu; cases hmx
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun d mx => d = domP ∧ mx = m0) hGet
    (hGetDom (by decide) m0 hLh0 _ _ ⟨rfl, rfl⟩)) fun d mx ⟨hd, hmx⟩ => ?_
  cases hd; cases hmx
  have hBiStep : lkExprBinderInfoSpec (piP, ()) m0 (fun r mx => r.1 = bi.toU8.setWidth 32 ∧ mx = m0)
      (fun _ _ _ _ => False) := by
    dsimp only [lkExprBinderInfoSpec]
    rcases hcPi with ⟨hp0, hns, ⟨o, ho, htg, hch, hpay⟩ | ⟨_, hpe, _⟩⟩
    · obtain ⟨Fo, hmo⟩ := lkLiveHeapInv_obj_sep hLh0 ho
      refine ⟨hns, o.hdr, ?_⟩
      have htg7 : o.hdr.tag = 7#8 := BitVec.eq_of_toNat_eq htg
      dsimp only [LkHeapObj.atPtr, LkObjPayload.atPtr] at hmo
      rw [hpay] at hmo; simp only [List.length_cons, List.length_nil] at hmo
      have hlen8 : (scalarToBytes i64 (LkExpr.forallE un dom body bi).data).length = 8 := by
        rw [scalarToBytes_length]; rfl
      have hscI8 : scalarToBytes i8 bi.toU8 = [bi.toU8.toNat.toUInt8] := by
        cases bi <;> decide
      have hbytesI8 : bytes (piP + 40#64) [bi.toU8.toNat.toUInt8] =
          cell (t := i8) (piP + 40#64) bi.toU8 := by
        funext mx; apply propext; unfold bytes cell; rw [← hscI8]; rfl
      have hscBytes : bytes (piP + BitVec.ofNat 64 (8 + (0 + 1 + 1 + 1) * 8))
          (scalarToBytes i64 (LkExpr.forallE un dom body bi).data ++ [bi.toU8.toNat.toUInt8]) =
          (bytes (piP + 32#64) (scalarToBytes i64 (LkExpr.forallE un dom body bi).data) ⋆
           cell (t := i8) (piP + 40#64) bi.toU8) := by
        rw [show BitVec.ofNat 64 (8 + (0 + 1 + 1 + 1) * 8) = 32#64 from rfl]
        have hApp := Mem.At_append_sep (scalarToBytes i64 (LkExpr.forallE un dom body bi).data)
          [bi.toU8.toNat.toUInt8] (piP + 32#64) (by rw [hlen8]; show 8 + 1 ≤ 2 ^ 64; decide)
        rw [hlen8] at hApp
        change bytes (piP + 32#64) _ = _
        unfold bytes; rw [hApp]
        change (bytes (piP + 32#64) _ ⋆ bytes (piP + 32#64 + BitVec.ofNat 64 8) _) = _
        rw [show piP + 32#64 + BitVec.ofNat 64 8 = piP + 40#64 by
          rw [BitVec.add_assoc]; rfl, hbytesI8]
        rfl
      rw [hscBytes] at hmo
      refine ⟨array64 (piP + 8#64) [unP, domP, bodyP] ⋆
          bytes (piP + 32#64) (scalarToBytes i64 (LkExpr.forallE un dom body bi).data) ⋆
          region (piP + BitVec.ofNat 64 (8 + (0 + 1 + 1 + 1) * 8 +
            (scalarToBytes i64 (LkExpr.forallE un dom body bi).data ++
              [bi.toU8.toNat.toUInt8]).length))
            (o.cap - (8 + (0 + 1 + 1 + 1) * 8 +
              (scalarToBytes i64 (LkExpr.forallE un dom body bi).data ++
                [bi.toU8.toNat.toUInt8]).length)) ⋆ Fo, ?_⟩
      rw [ite_eq_left (Or.inr htg7)]
      exact ⟨bi.toU8, by fperm hmo, ⟨rfl, rfl⟩⟩
    · cases hpe
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun biW mx => biW = bi.toU8.setWidth 32 ∧ mx = m0)
    hBi hBiStep) fun biW mx ⟨hbiW, hmx⟩ => ?_
  cases hbiW; cases hmx
  refine ⟨rt, _, by fperm hm0, ?_⟩
  exact v2Obs_call1_of_has hMkCd
    ⟨lh, ln, pool, ngPfx, ngIdx, H0, ext, R, lctxNodes, pfxNm, un, dom, cell64 st rt ⋆ F,
     hLctxNe, hNgNe, hNgLt, hLctx, hPfx, hFr0, hNd0, hUn, hUnR, hDom, hDomR, hInv0,
     fun q c hq my hmy => hFr0m q c hq my (by fperm hmy), by fperm hm0,
     fun fv lh' ln' ng' H' lctxN' m' h1 h2 h3 h4 h5 h6 h7 h8 hm' =>
       hQ fv lh' ln' ng' H' lctxN' m' h1 h2 h3 h4 h5 h6 h7 h8 (by fperm hm')⟩

end

#assert_std3 v2ObsC1FreshAt
#assert_std3 v2ObsTcCachesReadyAt
#assert_std3 v2Obs_c1FreshAt_of_cleared
#assert_std3 v2Obs_c1FreshAt_mono_ng
#assert_std3 v2Obs_c1FreshAt_mono_heap
#assert_std3 v2Obs_tcCachesReadyAt_to_ready
#assert_std3 v2Obs_tcCachesReadyAt_mono
#assert_std3 v2Obs_tcCachesReadyAt_sub
#assert_std3 v2Obs_tcCachesReadyAt_push_fresh
#assert_std3 v2Obs_lctxAllCdecl_of_fvarTy
#assert_std3 v2ObsWhnfInertAtSpec
#assert_std3 v2ObsInferFvarAtSpec
#assert_std3 v2Obs_whnfInertAt_of_canon
#assert_std3 v2Obs_inferFvarAt_of_canon
#assert_std3 v2ObsLctxMkCdeclExactSpec
#assert_std3 v2ObsMkLocalForExactSpec
#assert_std3 v2Obs_lctxMkCdeclExact_of_canon
#assert_std3 v2Obs_mkLocalForExact_of_canon

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeC1
