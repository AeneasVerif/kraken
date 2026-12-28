/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCacheExitBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CacheDriverPlug
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapTcTotalBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart1Cache
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart2Bind
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpRec
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Field Bridge — Cache-Clean `alloc_tc`/`free_tc`, `SfTcCaches` Value Bridges, &
  Lctx/Nat/Quot Helpers (`SingleFile/UnivV2IndObsFieldBridgeWhnfCore`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Cache-Clearing `lk_tc_state_clear_caches` & `lk_sf_v2_alloc_tc` / `lk_sf_v2_free_tc`:**
   - `v2ObsClearCachesCleanSpec` & `v2Obs_clearCachesClean_of_ext2`: discharges cleared-slot
     postcondition (`∀ s ∈ td'.c1/c2/c3.slots, s.st = 0#32`) directly from
     `UnivTcCacheExitBase.v2_exprMap_clear_step` + `v2_exprPset_clear_step`.
   - `v2Obs_canon_has_allocTc_clean`: upgrades `lk_sf_v2_alloc_tc` inside `sfV2IndCanonPreEnv`
     to `v2ObsClearCachesCleanSpec`.
   - `v2Obs_fb_allocTc_clean_step` & `v2Obs_fb_freeTc_post_step`: thread `v2ObsTcCachesReady` →
     `v2ObsTcCachesOk` across `lk_sf_v2_alloc_tc` and back across `lk_sf_v2_free_tc`.
2. **`SfTcCaches` Value Invariant & Map Bridges:**
   - `v2ObsCsCachesOk`, `v2Obs_tcCachesOk_to_cs`, `v2Obs_csCachesOk_to_tc`.
3. **Exact Read-Only Lctx & Nat-Op / Quot-Name Value Helpers:**
   - `v2Obs_lctxAllCdecl_isLet0`, `v2Obs_lctxFindDeclFvar_ty`,
     `v2Obs_liveName_isNatOp0`, `v2Obs_liveName_isQuotOp0`.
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
    throwError "SingleFile.UnivV2IndObsFieldBridgeWhnfCore leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeWhnfCore

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.QuotProofs
open TypeChecker.LocalCtxProofs TypeChecker.EngineWpState TypeChecker.EngineWpState2
open TypeChecker.EngineWpFullCic
open Spec
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL2Plain
open FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpBase (liveCtor_sep lkLctxIsLetFvarSpec)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf)
open UnivTcCicEnvWpInv (SfTcCaches)
open UnivTcTotalTermBase (LiveLctxChainMemSafe LiveLctxEntryMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcCacheExitBase (sfCachesToLkDecodeTc v2_exprMap_clear_step
  v2_exprPset_clear_step lkTcStateClearCachesExt2Spec)
open UnivSafeSnapTcTotalBase (lkDecodeTcToSfCaches)
open UnivV2CacheDriverPlug (sfL2_has_tc_state_clear_caches_ext2)
open UnivAlgNatRecWpBase (lkAlg_liveName_isStr1)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeTop
open UnivV2CapstoneMemSafe
open UnivV2IndObsBase UnivV2IndObsStage1 UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseSafe
open UnivV2IndObsFinalCloseTcBridge UnivV2IndObsFieldBridgeBase
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

/-! ## 1. Cache-Clearing `lk_tc_state_clear_caches` & Clean `lk_sf_v2_alloc_tc` -/

public section

/-- Cache-lookup WHNF-inertness predicate (the exact non-fastpath cases that consult
`td.c2` / `td.c3`: non-def `.const`, `.lam`, and non-def/rec/quot/nat `.app`). -/
@[expose] def v2ObsWhnfCacheInert (H : LkHeapMap) (ed : LkDecodeEnvData) : LkExpr → Prop
  | .const nm _ => v2ObsEnvNoDef H ed nm
  | .lam _ _ _ _ => True
  | .app f a =>
    match (UnivTcDefEqDeltaWpBase.lkExprAppDecomp (.app f a)).1 with
    | .fvar _ => True
    | .const nm _ =>
      v2ObsIsNatOpName nm = false ∧ v2ObsIsQuotOpName nm = false ∧ v2ObsEnvNoDefRec H ed nm
    | _ => False
  | _ => False

/-- `c2`/`c3`-only WHNF cache soundness (independent of `td.c1`, `lctxN`, `pfxNm`, `ng`!). -/
@[expose] def v2ObsTcWhnfOk (H : LkHeapMap) (ed : LkDecodeEnvData)
    (td : LkDecodeTcStateData) : Prop :=
  (∀ s ∈ td.c2.slots, s.st = 1#32 → ∀ kE, LiveExprIn H s.key kE →
    v2ObsWhnfCacheInert H ed kE → ∃ vE, LiveExprIn H s.val vE ∧ kE.eqv vE = true) ∧
  (∀ s ∈ td.c3.slots, s.st = 1#32 → ∀ kE, LiveExprIn H s.key kE →
    v2ObsWhnfCacheInert H ed kE → ∃ vE, LiveExprIn H s.val vE ∧ kE.eqv vE = true)

/-- Either `td.envVer` is stale (cleared on next `alloc_tc`) OR `v2ObsTcWhnfOk` holds. -/
@[expose] def v2ObsTcWhnfReady (H : LkHeapMap) (envRaw : BitVec 64) (ed : LkDecodeEnvData)
    (td : LkDecodeTcStateData) : Prop :=
  td.envVer ≠ lkTcEnvVerTag envRaw ed.ver ∨ v2ObsTcWhnfOk H ed td

/-- Decidable check that `e` contains NO `.letE` subexpression anywhere. -/
@[expose] def v2ObsExprNoLet : LkExpr → Bool
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => true
  | .app f a => v2ObsExprNoLet f && v2ObsExprNoLet a
  | .lam _ d b _ | .forallE _ d b _ => v2ObsExprNoLet d && v2ObsExprNoLet b
  | .letE _ _ _ _ _ => false
  | .mdata _ e | .proj _ _ e => v2ObsExprNoLet e

/-- All 5 expression-map caches in `td` (`c0`..`c4`) hold only `.letE`-free cached values. -/
@[expose] def v2ObsTcCachesNoLet (H : LkHeapMap) (td : LkDecodeTcStateData) : Prop :=
  (∀ s ∈ td.c0.slots, s.st = 1#32 → ∀ vE, LiveExprIn H s.val vE → v2ObsExprNoLet vE = true) ∧
  (∀ s ∈ td.c1.slots, s.st = 1#32 → ∀ vE, LiveExprIn H s.val vE → v2ObsExprNoLet vE = true) ∧
  (∀ s ∈ td.c2.slots, s.st = 1#32 → ∀ vE, LiveExprIn H s.val vE → v2ObsExprNoLet vE = true) ∧
  (∀ s ∈ td.c3.slots, s.st = 1#32 → ∀ vE, LiveExprIn H s.val vE → v2ObsExprNoLet vE = true) ∧
  (∀ s ∈ td.c4.slots, s.st = 1#32 → ∀ vE, LiveExprIn H s.val vE → v2ObsExprNoLet vE = true)

/-- Combined `c2`/`c3` WHNF soundness + all-5-cache `.letE`-freedom. -/
@[expose] def v2ObsTcWhnfNoLetOk (H : LkHeapMap) (ed : LkDecodeEnvData)
    (td : LkDecodeTcStateData) : Prop :=
  v2ObsTcWhnfOk H ed td ∧ v2ObsTcCachesNoLet H td

/-- Either `td.envVer` is stale (cleared on next `alloc_tc`) OR `v2ObsTcWhnfNoLetOk` holds. -/
@[expose] def v2ObsTcWhnfNoLetReady (H : LkHeapMap) (envRaw : BitVec 64) (ed : LkDecodeEnvData)
    (td : LkDecodeTcStateData) : Prop :=
  td.envVer ≠ lkTcEnvVerTag envRaw ed.ver ∨ v2ObsTcWhnfNoLetOk H ed td

theorem v2Obs_exprNoLet_of_eqv : ∀ {e1 e2 : LkExpr},
    e1.eqv e2 = true → v2ObsExprNoLet e1 = true → v2ObsExprNoLet e2 = true := by
  intro e1; induction e1 with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro e2 h _; cases e2 <;> first | rfl | (simp [LkExpr.eqv, LkExpr.eqWith] at h)
  | app _ _ ihf iha =>
    intro e2 h h1; cases e2 with
    | app _ _ =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at h
      simp only [v2ObsExprNoLet, Bool.and_eq_true] at h1 ⊢
      exact ⟨ihf h.1 h1.1, iha h.2 h1.2⟩
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at h
  | lam _ _ _ _ ihd ihb =>
    intro e2 h h1; cases e2 with
    | lam _ _ _ _ =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
        Bool.and_eq_true] at h
      simp only [v2ObsExprNoLet, Bool.and_eq_true] at h1 ⊢
      exact ⟨ihd h.1 h1.1, ihb h.2 h1.2⟩
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at h
  | forallE _ _ _ _ ihd ihb =>
    intro e2 h h1; cases e2 with
    | forallE _ _ _ _ =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
        Bool.and_eq_true] at h
      simp only [v2ObsExprNoLet, Bool.and_eq_true] at h1 ⊢
      exact ⟨ihd h.1 h1.1, ihb h.2 h1.2⟩
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at h
  | mdata _ _ ihe =>
    intro e2 h h1; cases e2 with
    | mdata _ e2' =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at h
      exact ihe (e2 := e2') h.2 h1
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at h
  | proj _ _ _ ihe =>
    intro e2 h h1; cases e2 with
    | proj _ _ e2' =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at h
      exact ihe (e2 := e2') h.2 h1
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at h
  | letE _ _ _ _ _ => intro _ _ h1; cases h1

theorem v2Obs_exprNoLet_inst1_fvar (fid : LkName) :
    ∀ (e : LkExpr) (k : Nat),
      v2ObsExprNoLet e = true →
      v2ObsExprNoLet (e.instantiatePure k [.fvar fid] false) = true := by
  intro e; induction e with
  | bvar i =>
    intro k _
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · split
      · rename_i hge hlt; simp only [List.length_singleton] at hlt
        have h0 : i - k = 0 := by omega
        split
        · simp [h0, v2ObsExprNoLet]
        · simp [h0, LkExpr.liftLooseBVarsPure, v2ObsExprNoLet]
      · rfl
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro _ _; simp [LkExpr.instantiatePure, List.isEmpty_cons, v2ObsExprNoLet]
  | app f a ihf iha =>
    intro k h; simp only [v2ObsExprNoLet, Bool.and_eq_true] at h
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      v2ObsExprNoLet, Bool.and_eq_true]
    exact ⟨ihf k h.1, iha k h.2⟩
  | lam _ d b _ ihd ihb | forallE _ d b _ ihd ihb =>
    intro k h; simp only [v2ObsExprNoLet, Bool.and_eq_true] at h
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      v2ObsExprNoLet, Bool.and_eq_true]
    exact ⟨ihd k h.1, ihb (k + 1) h.2⟩
  | mdata _ e ihe | proj _ _ e ihe =>
    intro k h
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      v2ObsExprNoLet]
    exact ihe k h
  | letE _ _ _ _ _ => intro _ h; cases h

theorem v2Obs_tcCachesNoLet_of_cleared {H : LkHeapMap} {td : LkDecodeTcStateData}
    (hc0 : ∀ s ∈ td.c0.slots, s.st = 0#32) (hc1 : ∀ s ∈ td.c1.slots, s.st = 0#32)
    (hc2 : ∀ s ∈ td.c2.slots, s.st = 0#32) (hc3 : ∀ s ∈ td.c3.slots, s.st = 0#32)
    (hc4 : ∀ s ∈ td.c4.slots, s.st = 0#32) : v2ObsTcCachesNoLet H td :=
  ⟨fun s hs h1 => absurd ((hc0 s hs).symm.trans h1) (by decide),
   fun s hs h1 => absurd ((hc1 s hs).symm.trans h1) (by decide),
   fun s hs h1 => absurd ((hc2 s hs).symm.trans h1) (by decide),
   fun s hs h1 => absurd ((hc3 s hs).symm.trans h1) (by decide),
   fun s hs h1 => absurd ((hc4 s hs).symm.trans h1) (by decide)⟩

theorem v2Obs_tcWhnfNoLetReady_to_whnfReady {H : LkHeapMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    (h : v2ObsTcWhnfNoLetReady H envRaw ed td) : v2ObsTcWhnfReady H envRaw ed td :=
  h.imp id And.left

theorem v2Obs_tcCachesNoLet_mono {H H' : LkHeapMap} {ext : AllocMap} {envRaw stRaw : BitVec 64}
    {td : LkDecodeTcStateData} {R : Bag}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td) (hWf' : LkHeapWf H')
    (hle : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag R))) H H')
    (hOk : v2ObsTcCachesNoLet H td) : v2ObsTcCachesNoLet H' td := by
  have hMapPos : ∀ {slots : List LkExprMapSlot} {s : LkExprMapSlot},
      s ∈ slots → s.st = 1#32 → 0 < bagOfExprMapSlots slots s.val := by
    intro slots s hs hst; induction slots with
    | nil => cases hs
    | cons a as ih =>
      simp only [bagOfExprMapSlots]
      rcases List.mem_cons.mp hs with rfl | htl
      · simp only [hst, ↓reduceIte, bagAdd, bagSingle]; omega
      · have := ih htl; split <;> (try simp only [bagAdd]) <;> omega
  have hOne : ∀ {d : LkDecodeExprMapData}, sfSafeExprMapInv (H, ext) d →
      (∀ q, d.bag q ≤ td.bag q) →
      (∀ s ∈ d.slots, s.st = 1#32 → ∀ vE, LiveExprIn H s.val vE → v2ObsExprNoLet vE = true) →
      ∀ s ∈ d.slots, s.st = 1#32 → ∀ vE, LiveExprIn H' s.val vE → v2ObsExprNoLet vE = true := by
    intro d hd hsub hnl s hs hst vE hv'
    by_cases hes : d.es = 0#64
    · rw [(hd.1 hes).2.2.1] at hs; cases hs
    · obtain ⟨_, ⟨v0, hv0⟩⟩ := (hd.2 hes).2.2.2.2.2.2.2.2.2.2 s hs hst
      have hbv := hMapPos hs hst
      have hRv : HeapReach H (rcSupp (bagAdd td.bag R)) s.val := TwoZoneReach.root (by
        have := hsub s.val; unfold LkDecodeExprMapData.bag at this; unfold rcSupp bagAdd; omega)
      have hEq := liveExprIn_func hWf' (liveExprIn_mono_on hle (heapClosed_reach H _) hRv hv0) hv'
      exact hEq ▸ hnl s hs hst v0 hv0
  exact ⟨hOne hTc.2.2.2.1 (fun q => by unfold LkDecodeTcStateData.bag bagAdd; omega) hOk.1,
    hOne hTc.2.2.2.2.1 (fun q => by unfold LkDecodeTcStateData.bag bagAdd; omega) hOk.2.1,
    hOne hTc.2.2.2.2.2.1 (fun q => by unfold LkDecodeTcStateData.bag bagAdd; omega) hOk.2.2.1,
    hOne hTc.2.2.2.2.2.2.1 (fun q => by unfold LkDecodeTcStateData.bag bagAdd; omega) hOk.2.2.2.1,
    hOne hTc.2.2.2.2.2.2.2.1 (fun q => by unfold LkDecodeTcStateData.bag bagAdd; omega)
      hOk.2.2.2.2⟩

theorem v2Obs_whnfCacheInert_to_inert {H : LkHeapMap} {ed : LkDecodeEnvData} {e : LkExpr}
    (h : v2ObsWhnfCacheInert H ed e) : v2ObsWhnfInert H ed e := by
  cases e <;> first | exact h | exact h.elim

theorem v2Obs_eqv_whnfCacheInert {H : LkHeapMap} {ed : LkDecodeEnvData} {e1 e2 : LkExpr}
    (heqv : e1.eqv e2 = true) (h1 : v2ObsWhnfCacheInert H ed e1) :
    v2ObsWhnfCacheInert H ed e2 := by
  have hIn := v2Obs_eqv_whnfInert heqv (v2Obs_whnfCacheInert_to_inert h1)
  cases e1 <;> cases e2 <;>
    first
    | exact hIn
    | exact h1.elim
    | (simp [LkExpr.eqv, LkExpr.eqWith] at heqv)

theorem v2Obs_tcCachesOk_to_whnfOk {H : LkHeapMap} {ed : LkDecodeEnvData}
    {lctxN : List (BitVec 64)} {td : LkDecodeTcStateData}
    (h : v2ObsTcCachesOk H ed lctxN td) : v2ObsTcWhnfOk H ed td :=
  ⟨fun s hs hst kE hk hIn => h.1 s hs hst kE hk (v2Obs_whnfCacheInert_to_inert hIn),
   fun s hs hst kE hk hIn => h.2.1 s hs hst kE hk (v2Obs_whnfCacheInert_to_inert hIn)⟩

theorem v2Obs_tcCachesReady_to_whnfReady {H : LkHeapMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {lctxN : List (BitVec 64)} {td : LkDecodeTcStateData}
    (h : v2ObsTcCachesReady H envRaw ed lctxN td) : v2ObsTcWhnfReady H envRaw ed td :=
  h.imp id v2Obs_tcCachesOk_to_whnfOk

theorem v2Obs_tcWhnfOk_of_cleared {H : LkHeapMap} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData}
    (hc2 : ∀ s ∈ td.c2.slots, s.st = 0#32) (hc3 : ∀ s ∈ td.c3.slots, s.st = 0#32) :
    v2ObsTcWhnfOk H ed td :=
  ⟨fun s hs h1 => absurd ((hc2 s hs).symm.trans h1) (by decide),
   fun s hs h1 => absurd ((hc3 s hs).symm.trans h1) (by decide)⟩

theorem v2Obs_tcWhnfOk_mono {H H' : LkHeapMap} {ext : AllocMap} {envRaw stRaw : BitVec 64}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {R : Bag}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td) (hWf' : LkHeapWf H')
    (hle : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag R)))) H H')
    (hOk : v2ObsTcWhnfOk H ed td) : v2ObsTcWhnfOk H' ed td := by
  let Rall := bagAdd td.bag (bagAdd ed.bag R)
  have hMapPos : ∀ {slots : List LkExprMapSlot} {s : LkExprMapSlot},
      s ∈ slots → s.st = 1#32 →
      0 < bagOfExprMapSlots slots s.key ∧ 0 < bagOfExprMapSlots slots s.val := by
    intro slots s hs hst; induction slots with
    | nil => cases hs
    | cons a as ih =>
      simp only [bagOfExprMapSlots]
      rcases List.mem_cons.mp hs with rfl | htl
      · simp only [hst, ↓reduceIte, bagAdd, bagSingle]; omega
      · obtain ⟨h1, h2⟩ := ih htl
        split <;> (try simp only [bagAdd]) <;> omega
  have hEnvPos : ∀ {slots : List LkEnvSlot} {s : LkEnvSlot},
      s ∈ slots → (s.state &&& 3#64) = 1#64 →
      0 < bagOfEnvSlots slots s.name ∧ 0 < bagOfEnvSlots slots s.cinfo := by
    intro slots s hs hst; induction slots with
    | nil => cases hs
    | cons a as ih =>
      simp only [bagOfEnvSlots]
      rcases List.mem_cons.mp hs with rfl | htl
      · simp only [hst, ↓reduceIte, bagAdd, bagSingle]; omega
      · obtain ⟨h1, h2⟩ := ih htl
        split <;> (try simp only [bagAdd]) <;> omega
  have hMapLift : ∀ {d : LkDecodeExprMapData}, sfSafeExprMapInv (H, ext) d →
      (∀ q, d.bag q ≤ td.bag q) → ∀ s ∈ d.slots, s.st = 1#32 →
        ∃ k0 v0, LiveExprIn H s.key k0 ∧ LiveExprIn H s.val v0 ∧
          HeapReach H (rcSupp Rall) s.key ∧ HeapReach H (rcSupp Rall) s.val := by
    intro d hd hsub s hs hst
    by_cases hes : d.es = 0#64
    · rw [(hd.1 hes).2.2.1] at hs; cases hs
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, hsnd⟩ := hd.2 hes
      obtain ⟨⟨k0, hk0⟩, ⟨v0, hv0⟩⟩ := hsnd s hs hst
      obtain ⟨hbk, hbv⟩ := hMapPos hs hst
      exact ⟨k0, v0, hk0, hv0,
        TwoZoneReach.root (by
          have := hsub s.key; unfold LkDecodeExprMapData.bag at this
          unfold Rall rcSupp bagAdd; omega),
        TwoZoneReach.root (by
          have := hsub s.val; unfold LkDecodeExprMapData.bag at this
          unfold Rall rcSupp bagAdd; omega)⟩
  have hBackInert : ∀ {e : LkExpr}, v2ObsWhnfCacheInert H' ed e → v2ObsWhnfCacheInert H ed e := by
    intro e hIn; cases e with
    | bvar _ | mvar _ | sort _ | forallE _ _ _ _ | lit _ | fvar _ | lam _ _ _ _
      | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ => exact hIn
    | const nm _ =>
      intro s hs hst hnm0 ci0 hci0 dv heq
      obtain ⟨hbn, hbc⟩ := hEnvPos hs hst
      have hRn : HeapReach H (rcSupp Rall) s.name :=
        TwoZoneReach.root (by unfold Rall rcSupp bagAdd LkDecodeEnvData.bag; omega)
      have hRc : HeapReach H (rcSupp Rall) s.cinfo :=
        TwoZoneReach.root (by unfold Rall rcSupp bagAdd LkDecodeEnvData.bag; omega)
      exact hIn s hs hst (liveNameIn_mono_on hle (heapClosed_reach H _) hRn hnm0) ci0
        (liveCInfoIn_mono_on hle (heapClosed_reach H _) hRc hci0) dv heq
    | app f a =>
      dsimp only [v2ObsWhnfCacheInert] at hIn ⊢
      cases hhd : (UnivTcDefEqDeltaWpBase.lkExprAppDecomp (.app f a)).1 <;> rw [hhd] at hIn
      all_goals try exact hIn
      refine ⟨hIn.1, hIn.2.1, fun s hs hst hnm0 ci0 hci0 => ?_⟩
      obtain ⟨hbn, hbc⟩ := hEnvPos hs hst
      have hRn : HeapReach H (rcSupp Rall) s.name :=
        TwoZoneReach.root (by unfold Rall rcSupp bagAdd LkDecodeEnvData.bag; omega)
      have hRc : HeapReach H (rcSupp Rall) s.cinfo :=
        TwoZoneReach.root (by unfold Rall rcSupp bagAdd LkDecodeEnvData.bag; omega)
      exact hIn.2.2 s hs hst (liveNameIn_mono_on hle (heapClosed_reach H _) hRn hnm0) ci0
        (liveCInfoIn_mono_on hle (heapClosed_reach H _) hRc hci0)
  refine ⟨fun s hs hst kE hk' hIn' => ?_, fun s hs hst kE hk' hIn' => ?_⟩
  · obtain ⟨k0, _, hk0, _, hRk, hRv⟩ := hMapLift hTc.2.2.2.2.2.1
      (fun q => by unfold LkDecodeTcStateData.bag bagAdd; omega) s hs hst
    have hEq := liveExprIn_func hWf' (liveExprIn_mono_on hle (heapClosed_reach H _) hRk hk0) hk'
    subst hEq
    obtain ⟨vE, hv0, heqv⟩ := hOk.1 s hs hst k0 hk0 (hBackInert hIn')
    exact ⟨vE, liveExprIn_mono_on hle (heapClosed_reach H _) hRv hv0, heqv⟩
  · obtain ⟨k0, _, hk0, _, hRk, hRv⟩ := hMapLift hTc.2.2.2.2.2.2.1
      (fun q => by unfold LkDecodeTcStateData.bag bagAdd; omega) s hs hst
    have hEq := liveExprIn_func hWf' (liveExprIn_mono_on hle (heapClosed_reach H _) hRk hk0) hk'
    subst hEq
    obtain ⟨vE, hv0, heqv⟩ := hOk.2 s hs hst k0 hk0 (hBackInert hIn')
    exact ⟨vE, liveExprIn_mono_on hle (heapClosed_reach H _) hRv hv0, heqv⟩

theorem v2Obs_tcWhnfReady_mono {H H' : LkHeapMap} {ext : AllocMap} {envRaw stRaw : BitVec 64}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {R : Bag}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td) (hWf' : LkHeapWf H')
    (hle : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag R)))) H H')
    (h : v2ObsTcWhnfReady H envRaw ed td) : v2ObsTcWhnfReady H' envRaw ed td :=
  h.imp id (v2Obs_tcWhnfOk_mono hTc hWf' hle)

theorem v2Obs_tcWhnfNoLetOk_of_cleared {H : LkHeapMap} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData}
    (hc0 : ∀ s ∈ td.c0.slots, s.st = 0#32) (hc1 : ∀ s ∈ td.c1.slots, s.st = 0#32)
    (hc2 : ∀ s ∈ td.c2.slots, s.st = 0#32) (hc3 : ∀ s ∈ td.c3.slots, s.st = 0#32)
    (hc4 : ∀ s ∈ td.c4.slots, s.st = 0#32) : v2ObsTcWhnfNoLetOk H ed td :=
  ⟨v2Obs_tcWhnfOk_of_cleared hc2 hc3, v2Obs_tcCachesNoLet_of_cleared hc0 hc1 hc2 hc3 hc4⟩

theorem v2Obs_tcWhnfNoLetOk_mono {H H' : LkHeapMap} {ext : AllocMap} {envRaw stRaw : BitVec 64}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {R : Bag}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td) (hWf' : LkHeapWf H')
    (hle : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag R)))) H H')
    (hOk : v2ObsTcWhnfNoLetOk H ed td) : v2ObsTcWhnfNoLetOk H' ed td :=
  ⟨v2Obs_tcWhnfOk_mono hTc hWf' hle hOk.1, v2Obs_tcCachesNoLet_mono hTc hWf' hle hOk.2⟩

theorem v2Obs_tcWhnfNoLetReady_mono {H H' : LkHeapMap} {ext : AllocMap} {envRaw stRaw : BitVec 64}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {R : Bag}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td) (hWf' : LkHeapWf H')
    (hle : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag R)))) H H')
    (h : v2ObsTcWhnfNoLetReady H envRaw ed td) : v2ObsTcWhnfNoLetReady H' envRaw ed td :=
  h.imp id (v2Obs_tcWhnfNoLetOk_mono hTc hWf' hle)

/-- Strengthened `lk_tc_state_clear_caches` spec exposing that all slots of `c1`, `c2`, `c3`
have `s.st = 0#32` after clearing (so `v2ObsTcCachesOk` holds unconditionally!). -/
@[expose] def v2ObsClearCachesCleanSpec : Spec [i64] [] :=
  fun (stRaw, ()) m Q _ =>
    ∃ (rt pool envRaw : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag)
      (td : LkDecodeTcStateData) (F : Mem 64 → Prop),
      sfSafeTcInv (H, ext) stRaw envRaw td ∧
      v2HeapInv H (bagAdd td.bag R) ∧
      LkExtFramed ext (td.mem (H, ext) stRaw rt pool envRaw ⋆ F) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       td.mem (H, ext) stRaw rt pool envRaw ⋆ F) m ∧
      ∀ (H' : LkHeapMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2TcCacheBufs td' = v2TcCacheBufs td →
        td'.ngIdx = td.ngIdx → td'.envVer = td.envVer →
        (∀ s ∈ td'.c1.slots, s.st = 0#32) →
        (∀ s ∈ td'.c2.slots, s.st = 0#32) →
        (∀ s ∈ td'.c3.slots, s.st = 0#32) →
        sfSafeTcInv (H', ext) stRaw envRaw td' ∧
        v2HeapInv H' (bagAdd td'.bag R) ∧
        LkExtFramed ext (td'.mem (H', ext) stRaw rt pool envRaw ⋆ F) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
         td'.mem (H', ext) stRaw rt pool envRaw ⋆ F) m' →
        Q () m'

/-- Strengthened `lk_tc_state_clear_caches` spec exposing that all slots of `c0`..`c4`
have `s.st = 0#32` after clearing (so both `v2ObsTcCachesOk` and `v2ObsTcCachesNoLet` hold!). -/
@[expose] def v2ObsClearCachesAll5Spec : Spec [i64] [] :=
  fun (stRaw, ()) m Q _ =>
    ∃ (rt pool envRaw : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag)
      (td : LkDecodeTcStateData) (F : Mem 64 → Prop),
      sfSafeTcInv (H, ext) stRaw envRaw td ∧
      v2HeapInv H (bagAdd td.bag R) ∧
      LkExtFramed ext (td.mem (H, ext) stRaw rt pool envRaw ⋆ F) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       td.mem (H, ext) stRaw rt pool envRaw ⋆ F) m ∧
      ∀ (H' : LkHeapMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd (bagSingle td.ngPfx) R))) H H' →
        v2TcCacheBufs td' = v2TcCacheBufs td →
        td'.ngPfx = td.ngPfx → td'.ngIdx = td.ngIdx → td'.envVer = td.envVer →
        (∀ s ∈ td'.c0.slots, s.st = 0#32) → (∀ s ∈ td'.c1.slots, s.st = 0#32) →
        (∀ s ∈ td'.c2.slots, s.st = 0#32) → (∀ s ∈ td'.c3.slots, s.st = 0#32) →
        (∀ s ∈ td'.c4.slots, s.st = 0#32) → (∀ s ∈ td'.s0.slots, s.st = 0#64) →
        (∀ s ∈ td'.s1.slots, s.st = 0#64) →
        sfSafeTcInv (H', ext) stRaw envRaw td' ∧
        v2HeapInv H' (bagAdd td'.bag R) ∧
        LkExtFramed ext (td'.mem (H', ext) stRaw rt pool envRaw ⋆ F) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
         td'.mem (H', ext) stRaw rt pool envRaw ⋆ F) m' →
        Q () m'

end

private def fbClearMap (d : LkDecodeExprMapData) : LkDecodeExprMapData :=
  { d with len := 0#64,
           slots := d.slots.map fun s => if s.st = 1#32 then LkExprMapSlot.empty else s }

private def fbClearPset (d : LkDecodeExprPsetData) : LkDecodeExprPsetData :=
  { d with len := 0#64,
           slots := d.slots.map fun s => if s.st = 1#64 then LkExprPsetSlot.empty else s }

private theorem fb_cleared_map_slots0 {st : LkHeapMap × AllocMap} {d : LkDecodeExprMapData}
    (hd : sfSafeExprMapInv st d) : ∀ s ∈ (fbClearMap d).slots, s.st = 0#32 := by
  intro s hs
  obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs
  by_cases hes : d.es = 0#64
  · rw [(hd.1 hes).2.2.1] at hs0; cases hs0
  · have h01 := (hd.2 hes).2.2.2.2.2.2.2.2.2.1 s0 hs0
    rcases h01 with h0 | h1
    · rw [ite_eq_right (by rw [h0]; decide)]; exact h0
    · rw [ite_eq_left h1]; rfl

private theorem fb_cleared_pset_slots0 {st : LkHeapMap × AllocMap} {d : LkDecodeExprPsetData}
    (hd : sfSafeExprPsetInv st d) : ∀ s ∈ (fbClearPset d).slots, s.st = 0#64 := by
  intro s hs; obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs
  by_cases hes : d.es = 0#64
  · rw [(hd.1 hes).2.2.1] at hs0; cases hs0
  · rcases (hd.2 hes).2.2.2.2.2.2.2.2.2.1 s0 hs0 with h0 | h1
    · rw [ite_eq_right (by rw [h0]; decide)]; exact h0
    · rw [ite_eq_left h1]; rfl

private theorem fb_mapInv_mono {ext : AllocMap} {H1 H2 : LkHeapMap}
    {d : LkDecodeExprMapData} {Rsub : Bag} (hleB : ∀ q, d.bag q ≤ Rsub q)
    (hle : LkHeapLeOn (HeapReach H1 (rcSupp Rsub)) H1 H2)
    (h : sfSafeExprMapInv (H1, ext) d) : sfSafeExprMapInv (H2, ext) d :=
  ⟨h.1, fun hne => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, hlive⟩ := h.2 hne
    refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, fun s hs hs1 => ?_⟩
    obtain ⟨⟨ek, hek⟩, ⟨ev, hev⟩⟩ := hlive s hs hs1
    have hpos : 0 < d.bag s.key ∧ 0 < d.bag s.val := by
      unfold LkDecodeExprMapData.bag; generalize d.slots = ss at hs ⊢
      induction ss with
      | nil => cases hs
      | cons x xs ih =>
        dsimp only [bagOfExprMapSlots]
        rcases List.mem_cons.mp hs with rfl | htl
        · rw [ite_eq_left hs1]
          exact ⟨by unfold bagAdd bagSingle; simp only [↓reduceIte]; omega,
                 by unfold bagAdd bagSingle; simp only [↓reduceIte]; omega⟩
        · have ⟨h1, h2⟩ := ih htl
          by_cases hx : x.st = 1#32
          · rw [ite_eq_left hx]; exact ⟨by unfold bagAdd; omega, by unfold bagAdd; omega⟩
          · rw [ite_eq_right hx]; exact ⟨h1, h2⟩
    exact ⟨⟨ek, liveExprIn_mono_on hle (heapClosed_reach _ _)
        (TwoZoneReach.root (Nat.lt_of_lt_of_le hpos.1 (hleB _))) hek⟩,
      ⟨ev, liveExprIn_mono_on hle (heapClosed_reach _ _)
        (TwoZoneReach.root (Nat.lt_of_lt_of_le hpos.2 (hleB _))) hev⟩⟩⟩

private theorem fb_psetInv_mono {ext : AllocMap} {H1 H2 : LkHeapMap}
    {d : LkDecodeExprPsetData} {Rsub : Bag} (hleB : ∀ q, d.bag q ≤ Rsub q)
    (hle : LkHeapLeOn (HeapReach H1 (rcSupp Rsub)) H1 H2)
    (h : sfSafeExprPsetInv (H1, ext) d) : sfSafeExprPsetInv (H2, ext) d :=
  ⟨h.1, fun hne => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, hlive⟩ := h.2 hne
    refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, fun s hs hs1 => ?_⟩
    obtain ⟨⟨ea, hea⟩, ⟨eb, heb⟩⟩ := hlive s hs hs1
    have hpos : 0 < d.bag s.a ∧ 0 < d.bag s.b := by
      unfold LkDecodeExprPsetData.bag; generalize d.slots = ss at hs ⊢
      induction ss with
      | nil => cases hs
      | cons x xs ih =>
        dsimp only [bagOfExprPsetSlots]
        rcases List.mem_cons.mp hs with rfl | htl
        · rw [ite_eq_left hs1]
          exact ⟨by unfold bagAdd bagSingle; simp only [↓reduceIte]; omega,
                 by unfold bagAdd bagSingle; simp only [↓reduceIte]; omega⟩
        · have ⟨h1, h2⟩ := ih htl
          by_cases hx : x.st = 1#64
          · rw [ite_eq_left hx]; exact ⟨by unfold bagAdd; omega, by unfold bagAdd; omega⟩
          · rw [ite_eq_right hx]; exact ⟨h1, h2⟩
    exact ⟨⟨ea, liveExprIn_mono_on hle (heapClosed_reach _ _)
        (TwoZoneReach.root (Nat.lt_of_lt_of_le hpos.1 (hleB _))) hea⟩,
      ⟨eb, liveExprIn_mono_on hle (heapClosed_reach _ _)
        (TwoZoneReach.root (Nat.lt_of_lt_of_le hpos.2 (hleB _))) heb⟩⟩⟩

private theorem fb_cleared_mapInv_any {H1 H2 : LkHeapMap} {ext : AllocMap}
    {d : LkDecodeExprMapData} (h : sfSafeExprMapInv (H1, ext) (fbClearMap d)) :
    sfSafeExprMapInv (H2, ext) (fbClearMap d) :=
  ⟨h.1, fun hne => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, _⟩ := h.2 hne
    refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, fun s hs hs1 => ?_⟩
    obtain ⟨s0, _, rfl⟩ := List.mem_map.mp hs
    by_cases h1 : s0.st = 1#32
    · rw [ite_eq_left h1] at hs1; cases hs1
    · rw [ite_eq_right h1] at hs1; exact absurd hs1 h1⟩

private theorem fb_cleared_psetInv_any {H1 H2 : LkHeapMap} {ext : AllocMap}
    {d : LkDecodeExprPsetData} (h : sfSafeExprPsetInv (H1, ext) (fbClearPset d)) :
    sfSafeExprPsetInv (H2, ext) (fbClearPset d) :=
  ⟨h.1, fun hne => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, _⟩ := h.2 hne
    refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, fun s hs hs1 => ?_⟩
    obtain ⟨s0, _, rfl⟩ := List.mem_map.mp hs
    by_cases h1 : s0.st = 1#64
    · rw [ite_eq_left h1] at hs1; cases hs1
    · rw [ite_eq_right h1] at hs1; exact absurd hs1 h1⟩

private theorem fb_mapMem_heap_eq {H1 H2 : LkHeapMap} {ext : AllocMap}
    {d : LkDecodeExprMapData} {p : BitVec 64} : d.mem (H1, ext) p = d.mem (H2, ext) p := by
  funext m; unfold LkDecodeExprMapData.mem
  by_cases h0 : d.es = 0#64
  · rw [ite_eq_left h0, ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_right h0]; cases d.tokEs <;> rfl

private theorem fb_psetMem_heap_eq {H1 H2 : LkHeapMap} {ext : AllocMap}
    {d : LkDecodeExprPsetData} {p : BitVec 64} : d.mem (H1, ext) p = d.mem (H2, ext) p := by
  funext m; unfold LkDecodeExprPsetData.mem
  by_cases h0 : d.es = 0#64
  · rw [ite_eq_left h0, ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_right h0]; cases d.tokEs <;> rfl

public section

/-- Discharges `v2ObsClearCachesAll5Spec` directly from `lkTcStateClearCachesExt2Spec`! -/
theorem v2Obs_clearCachesAll5_of_ext2 {stRaw : BitVec 64} {m : Mem 64} {Q : Post []} {X : XPost}
    (hs : v2ObsClearCachesAll5Spec (stRaw, ()) m Q X) :
    lkTcStateClearCachesExt2Spec (stRaw, ()) m Q (fun _ _ _ _ => False) := by
  rcases hs with ⟨rt, pool, envRaw, H, ext, R, td, F, hTc, hInv, hFr, hm, hQ⟩
  rcases hTc with ⟨hstNe, hngNe, ⟨pfxNm, _, hng⟩, hc0, hc1, hc2, hc3, hc4, hs0, hs1⟩
  have hBagSplit : bagAdd td.bag R =
      bagAdd td.c0.bag (bagAdd td.c1.bag (bagAdd td.c2.bag (bagAdd td.c3.bag
        (bagAdd td.c4.bag (bagAdd td.s0.bag (bagAdd td.s1.bag
          (bagAdd (bagSingle td.ngPfx) R))))))) := by
    funext q; unfold LkDecodeTcStateData.bag bagAdd; omega
  rw [hBagSplit] at hInv
  refine ⟨rt, _, by unfold LkDecodeTcStateData.mem at hm; fperm hm, ?_⟩
  let Fhdr := cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
    lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆ cell64 (stRaw + 208#64) td.envVer ⋆ F
  have hFr0 : LkExtFramed ext (td.c0.mem (H, ext) (stRaw + 40#64) ⋆
      (td.c1.mem (H, ext) (stRaw + 64#64) ⋆ td.c2.mem (H, ext) (stRaw + 88#64) ⋆
       td.c3.mem (H, ext) (stRaw + 112#64) ⋆ td.c4.mem (H, ext) (stRaw + 136#64) ⋆
       td.s0.mem (H, ext) (stRaw + 160#64) ⋆ td.s1.mem (H, ext) (stRaw + 184#64) ⋆ Fhdr)) :=
    fun q c hqc mx hmx => hFr q c hqc mx
      (by unfold LkDecodeTcStateData.mem; dsimp only [Fhdr] at hmx; fperm hmx)
  refine v2_exprMap_clear_step hc0 hInv hFr0
    (by unfold LkDecodeTcStateData.mem at hm; dsimp only [Fhdr]; fperm hm)
    fun H1 m1 hle1 _ ⟨hc0', hb0', hInv1, hFr1, hm1⟩ => ?_
  have hc1_1 := fb_mapInv_mono (fun q => by dsimp only [bagAdd]; omega) hle1 hc1
  have hc2_1 := fb_mapInv_mono (fun q => by dsimp only [bagAdd]; omega) hle1 hc2
  have hc3_1 := fb_mapInv_mono (fun q => by dsimp only [bagAdd]; omega) hle1 hc3
  have hc4_1 := fb_mapInv_mono (fun q => by dsimp only [bagAdd]; omega) hle1 hc4
  have hs0_1 := fb_psetInv_mono (fun q => by dsimp only [bagAdd]; omega) hle1 hs0
  have hs1_1 := fb_psetInv_mono (fun q => by dsimp only [bagAdd]; omega) hle1 hs1
  have hng_1 : LiveNameIn H1 td.ngPfx pfxNm := liveNameIn_mono_on hle1 (heapClosed_reach _ _)
    (TwoZoneReach.root (by dsimp only [rcSupp, bagAdd, bagSingle]; simp only [↓reduceIte]; omega))
    hng
  simp only [fb_mapMem_heap_eq (H1 := H) (H2 := H1),
    fb_psetMem_heap_eq (H1 := H) (H2 := H1)] at hFr1 hm1
  refine v2_exprMap_clear_step
    (F := (fbClearMap td.c0).mem (H1, ext) (stRaw + 40#64) ⋆ td.c2.mem (H1, ext) (stRaw + 88#64) ⋆
      td.c3.mem (H1, ext) (stRaw + 112#64) ⋆ td.c4.mem (H1, ext) (stRaw + 136#64) ⋆
      td.s0.mem (H1, ext) (stRaw + 160#64) ⋆ td.s1.mem (H1, ext) (stRaw + 184#64) ⋆ Fhdr)
    hc1_1 hInv1
    (fun q c hqc mx hmx => hFr1 q c hqc mx (by dsimp only [fbClearMap] at hmx; fperm hmx))
    (by dsimp only [fbClearMap]; fperm hm1)
    fun H2 m2 hle2 _ ⟨hc1', hb1', hInv2, hFr2, hm2⟩ => ?_
  have hc2_2 := fb_mapInv_mono (fun q => by dsimp only [bagAdd]; omega) hle2 hc2_1
  have hc3_2 := fb_mapInv_mono (fun q => by dsimp only [bagAdd]; omega) hle2 hc3_1
  have hc4_2 := fb_mapInv_mono (fun q => by dsimp only [bagAdd]; omega) hle2 hc4_1
  have hs0_2 := fb_psetInv_mono (fun q => by dsimp only [bagAdd]; omega) hle2 hs0_1
  have hs1_2 := fb_psetInv_mono (fun q => by dsimp only [bagAdd]; omega) hle2 hs1_1
  have hng_2 : LiveNameIn H2 td.ngPfx pfxNm := liveNameIn_mono_on hle2 (heapClosed_reach _ _)
    (TwoZoneReach.root (by dsimp only [rcSupp, bagAdd, bagSingle]; simp only [↓reduceIte]; omega))
    hng_1
  simp only [fb_mapMem_heap_eq (H1 := H1) (H2 := H2),
    fb_psetMem_heap_eq (H1 := H1) (H2 := H2)] at hFr2 hm2
  refine v2_exprMap_clear_step
    (F := (fbClearMap td.c0).mem (H2, ext) (stRaw + 40#64) ⋆
      (fbClearMap td.c1).mem (H2, ext) (stRaw + 64#64) ⋆ td.c3.mem (H2, ext) (stRaw + 112#64) ⋆
      td.c4.mem (H2, ext) (stRaw + 136#64) ⋆ td.s0.mem (H2, ext) (stRaw + 160#64) ⋆
      td.s1.mem (H2, ext) (stRaw + 184#64) ⋆ Fhdr)
    hc2_2 hInv2
    (fun q c hqc mx hmx => hFr2 q c hqc mx (by dsimp only [fbClearMap] at hmx; fperm hmx))
    (by dsimp only [fbClearMap]; fperm hm2)
    fun H3 m3 hle3 _ ⟨hc2', hb2', hInv3, hFr3, hm3⟩ => ?_
  have hc3_3 := fb_mapInv_mono (fun q => by dsimp only [bagAdd]; omega) hle3 hc3_2
  have hc4_3 := fb_mapInv_mono (fun q => by dsimp only [bagAdd]; omega) hle3 hc4_2
  have hs0_3 := fb_psetInv_mono (fun q => by dsimp only [bagAdd]; omega) hle3 hs0_2
  have hs1_3 := fb_psetInv_mono (fun q => by dsimp only [bagAdd]; omega) hle3 hs1_2
  have hng_3 : LiveNameIn H3 td.ngPfx pfxNm := liveNameIn_mono_on hle3 (heapClosed_reach _ _)
    (TwoZoneReach.root (by dsimp only [rcSupp, bagAdd, bagSingle]; simp only [↓reduceIte]; omega))
    hng_2
  simp only [fb_mapMem_heap_eq (H1 := H2) (H2 := H3),
    fb_psetMem_heap_eq (H1 := H2) (H2 := H3)] at hFr3 hm3
  refine v2_exprMap_clear_step
    (F := (fbClearMap td.c0).mem (H3, ext) (stRaw + 40#64) ⋆
      (fbClearMap td.c1).mem (H3, ext) (stRaw + 64#64) ⋆
      (fbClearMap td.c2).mem (H3, ext) (stRaw + 88#64) ⋆ td.c4.mem (H3, ext) (stRaw + 136#64) ⋆
      td.s0.mem (H3, ext) (stRaw + 160#64) ⋆ td.s1.mem (H3, ext) (stRaw + 184#64) ⋆ Fhdr)
    hc3_3 hInv3
    (fun q c hqc mx hmx => hFr3 q c hqc mx (by dsimp only [fbClearMap] at hmx; fperm hmx))
    (by dsimp only [fbClearMap]; fperm hm3)
    fun H4 m4 hle4 _ ⟨hc3', hb3', hInv4, hFr4, hm4⟩ => ?_
  have hc4_4 := fb_mapInv_mono (fun q => by dsimp only [bagAdd]; omega) hle4 hc4_3
  have hs0_4 := fb_psetInv_mono (fun q => by dsimp only [bagAdd]; omega) hle4 hs0_3
  have hs1_4 := fb_psetInv_mono (fun q => by dsimp only [bagAdd]; omega) hle4 hs1_3
  have hng_4 : LiveNameIn H4 td.ngPfx pfxNm := liveNameIn_mono_on hle4 (heapClosed_reach _ _)
    (TwoZoneReach.root (by dsimp only [rcSupp, bagAdd, bagSingle]; simp only [↓reduceIte]; omega))
    hng_3
  simp only [fb_mapMem_heap_eq (H1 := H3) (H2 := H4),
    fb_psetMem_heap_eq (H1 := H3) (H2 := H4)] at hFr4 hm4
  refine v2_exprMap_clear_step
    (F := (fbClearMap td.c0).mem (H4, ext) (stRaw + 40#64) ⋆
      (fbClearMap td.c1).mem (H4, ext) (stRaw + 64#64) ⋆
      (fbClearMap td.c2).mem (H4, ext) (stRaw + 88#64) ⋆
      (fbClearMap td.c3).mem (H4, ext) (stRaw + 112#64) ⋆
      td.s0.mem (H4, ext) (stRaw + 160#64) ⋆ td.s1.mem (H4, ext) (stRaw + 184#64) ⋆ Fhdr)
    hc4_4 hInv4
    (fun q c hqc mx hmx => hFr4 q c hqc mx (by dsimp only [fbClearMap] at hmx; fperm hmx))
    (by dsimp only [fbClearMap]; fperm hm4)
    fun H5 m5 hle5 _ ⟨hc4', hb4', hInv5, hFr5, hm5⟩ => ?_
  have hs0_5 := fb_psetInv_mono (fun q => by dsimp only [bagAdd]; omega) hle5 hs0_4
  have hs1_5 := fb_psetInv_mono (fun q => by dsimp only [bagAdd]; omega) hle5 hs1_4
  have hng_5 : LiveNameIn H5 td.ngPfx pfxNm := liveNameIn_mono_on hle5 (heapClosed_reach _ _)
    (TwoZoneReach.root (by dsimp only [rcSupp, bagAdd, bagSingle]; simp only [↓reduceIte]; omega))
    hng_4
  simp only [fb_mapMem_heap_eq (H1 := H4) (H2 := H5),
    fb_psetMem_heap_eq (H1 := H4) (H2 := H5)] at hFr5 hm5
  refine v2_exprPset_clear_step
    (F := (fbClearMap td.c0).mem (H5, ext) (stRaw + 40#64) ⋆
      (fbClearMap td.c1).mem (H5, ext) (stRaw + 64#64) ⋆
      (fbClearMap td.c2).mem (H5, ext) (stRaw + 88#64) ⋆
      (fbClearMap td.c3).mem (H5, ext) (stRaw + 112#64) ⋆
      (fbClearMap td.c4).mem (H5, ext) (stRaw + 136#64) ⋆
      td.s1.mem (H5, ext) (stRaw + 184#64) ⋆ Fhdr)
    hs0_5 hInv5
    (fun q c hqc mx hmx => hFr5 q c hqc mx (by dsimp only [fbClearMap] at hmx; fperm hmx))
    (by dsimp only [fbClearMap]; fperm hm5)
    fun H6 m6 hle6 _ ⟨hs0', hsb0', hInv6, hFr6, hm6⟩ => ?_
  have hs1_6 := fb_psetInv_mono (fun q => by dsimp only [bagAdd]; omega) hle6 hs1_5
  have hng_6 : LiveNameIn H6 td.ngPfx pfxNm := liveNameIn_mono_on hle6 (heapClosed_reach _ _)
    (TwoZoneReach.root (by dsimp only [rcSupp, bagAdd, bagSingle]; simp only [↓reduceIte]; omega))
    hng_5
  simp only [fb_mapMem_heap_eq (H1 := H5) (H2 := H6),
    fb_psetMem_heap_eq (H1 := H5) (H2 := H6)] at hFr6 hm6
  refine v2_exprPset_clear_step
    (F := (fbClearMap td.c0).mem (H6, ext) (stRaw + 40#64) ⋆
      (fbClearMap td.c1).mem (H6, ext) (stRaw + 64#64) ⋆
      (fbClearMap td.c2).mem (H6, ext) (stRaw + 88#64) ⋆
      (fbClearMap td.c3).mem (H6, ext) (stRaw + 112#64) ⋆
      (fbClearMap td.c4).mem (H6, ext) (stRaw + 136#64) ⋆
      (fbClearPset td.s0).mem (H6, ext) (stRaw + 160#64) ⋆ Fhdr)
    hs1_6 hInv6
    (fun q c hqc mx hmx => hFr6 q c hqc mx (by dsimp only [fbClearPset] at hmx; fperm hmx))
    (by dsimp only [fbClearPset]; fperm hm6)
    fun H7 m7 hle7 _ ⟨hs1', hsb1', hInv7, hFr7, hm7⟩ => ?_
  have hng_7 : LiveNameIn H7 td.ngPfx pfxNm := liveNameIn_mono_on hle7 (heapClosed_reach _ _)
    (TwoZoneReach.root (by dsimp only [rcSupp, bagAdd, bagSingle]; simp only [↓reduceIte]; omega))
    hng_6
  let td' : LkDecodeTcStateData :=
    { td with c0 := fbClearMap td.c0, c1 := fbClearMap td.c1, c2 := fbClearMap td.c2,
              c3 := fbClearMap td.c3, c4 := fbClearMap td.c4,
              s0 := fbClearPset td.s0, s1 := fbClearPset td.s1 }
  have hTc' : sfSafeTcInv (H7, ext) stRaw envRaw td' :=
    ⟨hstNe, hngNe, ⟨pfxNm, hngNe, hng_7⟩,
     fb_cleared_mapInv_any hc0', fb_cleared_mapInv_any hc1', fb_cleared_mapInv_any hc2',
     fb_cleared_mapInv_any hc3', fb_cleared_mapInv_any hc4',
     fb_cleared_psetInv_any hs0', fb_cleared_psetInv_any hs1'⟩
  have hTd'Bag : td'.bag = bagSingle td.ngPfx := by
    unfold LkDecodeTcStateData.bag; dsimp only [td']
    change (fbClearMap td.c0).bag = bagEmpty at hb0'
    change (fbClearMap td.c1).bag = bagEmpty at hb1'
    change (fbClearMap td.c2).bag = bagEmpty at hb2'
    change (fbClearMap td.c3).bag = bagEmpty at hb3'
    change (fbClearMap td.c4).bag = bagEmpty at hb4'
    change (fbClearPset td.s0).bag = bagEmpty at hsb0'
    change (fbClearPset td.s1).bag = bagEmpty at hsb1'
    rw [hb0', hb1', hb2', hb3', hb4', hsb0', hsb1']
    funext q; simp [bagAdd, bagEmpty]
  have hW : ∀ {Ha Hb : LkHeapMap} {B : Bag}, (∀ q, bagAdd (bagSingle td.ngPfx) R q ≤ B q) →
      LkHeapLeOn (HeapReach Ha (rcSupp B)) Ha Hb →
      LkHeapLeOn (HeapReach Ha (rcSupp (bagAdd (bagSingle td.ngPfx) R))) Ha Hb := fun hS h =>
    h.anti fun _ => heapReach_mono_roots fun q hq => by
      have := hS q; dsimp only [rcSupp] at hq ⊢; omega
  have hle07 := lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans
    (lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans
      (hW (fun _ => by dsimp only [bagAdd]; omega) hle1)
      (hW (fun _ => by dsimp only [bagAdd]; omega) hle2))
      (hW (fun _ => by dsimp only [bagAdd]; omega) hle3))
      (hW (fun _ => by dsimp only [bagAdd]; omega) hle4))
      (hW (fun _ => by dsimp only [bagAdd]; omega) hle5))
      (hW (fun _ => by dsimp only [bagAdd]; omega) hle6)) hle7
  simp only [fb_mapMem_heap_eq (H1 := H6) (H2 := H7),
    fb_psetMem_heap_eq (H1 := H6) (H2 := H7)] at hFr7 hm7
  have hFr' : LkExtFramed ext (td'.mem (H7, ext) stRaw rt pool envRaw ⋆ F) := fun q c hqc mx hmx =>
    hFr7 q c hqc mx (by
      unfold LkDecodeTcStateData.mem at hmx; dsimp only [td', Fhdr] at hmx ⊢; fperm hmx)
  have hm7' : (LkTwoZoneExtInv rt H7 LkPersistMap.empty ext ⋆
      td'.mem (H7, ext) stRaw rt pool envRaw ⋆ F) m7 := by
    unfold LkDecodeTcStateData.mem; dsimp only [td', Fhdr] at hm7 ⊢; fperm hm7
  exact hQ H7 td' m7 hle07 rfl rfl rfl rfl (fb_cleared_map_slots0 hc0) (fb_cleared_map_slots0 hc1)
    (fb_cleared_map_slots0 hc2) (fb_cleared_map_slots0 hc3) (fb_cleared_map_slots0 hc4)
    (fb_cleared_pset_slots0 hs0) (fb_cleared_pset_slots0 hs1)
    ⟨hTc', hTd'Bag ▸ hInv7, hFr'⟩ hm7'

/-- Discharges `v2ObsClearCachesCleanSpec` directly from `v2Obs_clearCachesAll5_of_ext2`! -/
theorem v2Obs_clearCachesClean_of_ext2 {stRaw : BitVec 64} {m : Mem 64} {Q : Post []} {X : XPost}
    (hs : v2ObsClearCachesCleanSpec (stRaw, ()) m Q X) :
    lkTcStateClearCachesExt2Spec (stRaw, ()) m Q (fun _ _ _ _ => False) := by
  rcases hs with ⟨rt, pool, envRaw, H, ext, R, td, F, h1, h2, h3, h4, hQ⟩
  exact v2Obs_clearCachesAll5_of_ext2 (X := X)
    ⟨rt, pool, envRaw, H, ext, R, td, F, h1, h2, h3, h4,
     fun H' td' m' a b _ c d _ e1 e2 e3 _ _ _ f g =>
       hQ H' td' m' (a.anti fun _ => heapReach_mono_roots fun q hq => by
         dsimp only [rcSupp, bagAdd] at hq ⊢; omega) b c d e1 e2 e3 f g⟩

end

private theorem fb_clearCachesAll5_mono : Env.QuotProofs.SpecMono v2ObsClearCachesAll5Spec := by
  rintro ⟨stRaw, ⟨⟩⟩ m Q1 Q2 _ _ ⟨rt, pool, envRaw, H, ext, R, td, F, h1, h2, h3, h4, hQ⟩ himp
  exact ⟨rt, pool, envRaw, H, ext, R, td, F, h1, h2, h3, h4,
    fun H' td' m' a b p c d e0 e1 e2 e3 e4 s0 s1 f g =>
      himp _ _ (hQ H' td' m' a b p c d e0 e1 e2 e3 e4 s0 s1 f g)⟩

private theorem fb_syncCtxEnvAll5_mono :
    Env.QuotProofs.SpecMono (Wp.lkSfSyncCtxEnvSpec v2ObsClearCachesAll5Spec) := by
  rintro ⟨ctx, env, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [Wp.lkSfSyncCtxEnvSpec] at h ⊢
  rcases h with ⟨curEnv, curVer, envVer, R2, h3, h4⟩; refine ⟨curEnv, curVer, envVer, R2, h3, ?_⟩
  by_cases he : curEnv ≠ env
  · rw [ite_eq_left he] at h4 ⊢
    exact fb_clearCachesAll5_mono _ _ _ _ _ _ h4 fun _ m' hm' => by
      rcases hm' with ⟨v1, v2, R3, h5, hk⟩
      exact ⟨v1, v2, R3, h5, fun m2 hm2 => himp _ _ (hk m2 hm2)⟩
  · rw [ite_eq_right he] at h4 ⊢
    by_cases hv : curVer ≠ lkSfMixEnvVer env envVer
    · rw [ite_eq_left hv] at h4 ⊢
      exact fb_clearCachesAll5_mono _ _ _ _ _ _ h4 fun _ m' hm' => by
        rcases hm' with ⟨v1, R3, h5, hk⟩; exact ⟨v1, R3, h5, fun m2 hm2 => himp _ _ (hk m2 hm2)⟩
    · rw [ite_eq_right hv] at h4 ⊢; exact himp _ _ h4

private theorem fb_clearCachesClean_mono : Env.QuotProofs.SpecMono v2ObsClearCachesCleanSpec := by
  rintro ⟨stRaw, ⟨⟩⟩ m Q1 Q2 _ _ ⟨rt, pool, envRaw, H, ext, R, td, F, h1, h2, h3, h4, hQ⟩ himp
  exact ⟨rt, pool, envRaw, H, ext, R, td, F, h1, h2, h3, h4,
    fun H' td' m' a b c d e1 e2 e3 f g => himp _ _ (hQ H' td' m' a b c d e1 e2 e3 f g)⟩

private theorem fb_syncCtxEnvClean_mono :
    Env.QuotProofs.SpecMono (Wp.lkSfSyncCtxEnvSpec v2ObsClearCachesCleanSpec) := by
  rintro ⟨ctx, env, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [Wp.lkSfSyncCtxEnvSpec] at h ⊢
  rcases h with ⟨curEnv, curVer, envVer, R2, h3, h4⟩; refine ⟨curEnv, curVer, envVer, R2, h3, ?_⟩
  by_cases he : curEnv ≠ env
  · rw [ite_eq_left he] at h4 ⊢
    exact fb_clearCachesClean_mono _ _ _ _ _ _ h4 fun _ m' hm' => by
      rcases hm' with ⟨v1, v2, R3, h5, hk⟩
      exact ⟨v1, v2, R3, h5, fun m2 hm2 => himp _ _ (hk m2 hm2)⟩
  · rw [ite_eq_right he] at h4 ⊢
    by_cases hv : curVer ≠ lkSfMixEnvVer env envVer
    · rw [ite_eq_left hv] at h4 ⊢
      exact fb_clearCachesClean_mono _ _ _ _ _ _ h4 fun _ m' hm' => by
        rcases hm' with ⟨v1, R3, h5, hk⟩; exact ⟨v1, R3, h5, fun m2 hm2 => himp _ _ (hk m2 hm2)⟩
    · rw [ite_eq_right hv] at h4 ⊢; exact himp _ _ h4

private theorem fb_malloc_mono : Env.QuotProofs.SpecMono c0MheapMallocSpec := by
  rintro ⟨rt, sz, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, F, hm, hQ⟩ himp
  exact ⟨regs, live, F, hm, fun p m' hr => himp _ _ (hQ p m' hr)⟩

private theorem fb_tcInit_mono : Env.QuotProofs.SpecMono sfTcInitSpec := by
  rintro ⟨tc, st, ds, mrd, fl, hks, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, F, hm, hQ⟩
    himp
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, F, hm,
    fun m' hm' => himp _ _ (hQ m' hm')⟩

private theorem fb_inc_mono : Env.QuotProofs.SpecMono lkIncSpec := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkIncSpec] at h ⊢
  by_cases h0 : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left h0] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right h0] at h ⊢
    rcases h with ⟨hdr, F, hm, hk⟩
    exact ⟨hdr, F, hm, fun m' hm' => himp _ _ (hk m' hm')⟩

private theorem fb_wp_to_wpRoInd {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as rs : List Ty} {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wp Γ f xs m Q X) : Func.wpRoInd ro Γ Ψ f xs m Q X :=
  wpRoInd_conseq
    ⟨⟨fun _ _ h0 => by simp [RoState.empty] at h0,
      fun _ _ h0 => by simp [RoState.empty] at h0⟩,
     fun _ _ h0 => by simp [RoState.empty] at h0⟩
    (fun _ _ _ _ _ _ _ hg => hg) (fun _ _ _ _ _ _ _ hp => False.elim hp)
    (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m ((wp_iff_wpRoInd_empty _ m).mp h)

private theorem fb_ext_self {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {f : Fn}
    {S : Spec f.as f.rs} (hxf : S.XFree)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp Γ f.body xs m Q (fun _ _ _ _ => False)) :
    (extendFnEnv ro Ψ Γ f).Has f.name S := fun xs m Q X hs => by
  dsimp only [extendFnEnv]; rw [ite_eq_left rfl]
  exact ⟨rfl, rfl, fb_wp_to_wpRoInd (hwp xs m Q (hxf xs m Q X (fun _ _ _ _ => False) hs))⟩

private theorem fb_ext_prev {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {f : Fn}
    {g : Sym} {as rs : List Ty} {S : Spec as rs} (hxf : S.XFree)
    (h : Γ.Has g S) (hne : g ≠ f.name) :
    (extendFnEnv ro Ψ Γ f).Has g S := fun xs m Q X hs => by
  dsimp only [extendFnEnv]; rw [ite_eq_right hne]
  exact h xs m Q (fun _ _ _ _ => False) (hxf xs m Q X (fun _ _ _ _ => False) hs)

private theorem fb_ext_fn_many {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {fs : List Fn}
    {g : Sym} {as rs : List Ty} {S : Spec as rs} (hxf : S.XFree)
    (h : Γ.Has g S) (hnot : (fs.map Fn.name).contains g = false) :
    (fs.foldl (extendFnEnv ro Ψ) Γ).Has g S := by
  induction fs generalizing Γ with
  | nil => exact h
  | cons f fs ih =>
    simp only [List.map_cons, List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnot
    exact ih (fb_ext_prev hxf h hnot.1) hnot.2

private theorem fb_foldFnEnv_eq_foldl (ro : RoState) (Ψ : CodeSpecEnv) (Γ : Env)
    (fs : List Fn) (g : Sym) (as rs : List Ty) (xs : Tup Val as) (m : Mem 64)
    (Q : Post rs) (X : XPost) (hne : fs ≠ []) :
    foldFnEnv ro Ψ Γ fs g as rs xs m Q X =
      (fs.foldl (extendFnEnv ro Ψ) Γ) g as rs xs m Q X := by
  cases fs with
  | nil => exact absurd rfl hne
  | cons f rest =>
    suffices ∀ (G : Env) (l : List Fn), EnvXFree G →
        foldFnEnv ro Ψ G l g as rs xs m Q X = (l.foldl (extendFnEnv ro Ψ) G) g as rs xs m Q X by
      exact this (extendFnEnv ro Ψ Γ f) rest (extendFnEnv_xFree ro Ψ Γ f)
    intro G l hxf
    induction l generalizing G with
    | nil =>
      dsimp only [foldFnEnv, List.foldl]
      exact propext ⟨fun h => hxf _ _ _ _ _ _ _ _ h, fun h => hxf _ _ _ _ _ _ _ _ h⟩
    | cons a as' ih =>
      exact ih (extendFnEnv ro Ψ G a) (extendFnEnv_xFree ro Ψ G a)

public section

/-- Compiled `lk_sf_v2_alloc_tc` inside `sfV2IndCanonPreEnv` upgraded with
`v2ObsClearCachesAll5Spec` (`0` extern hypotheses!). -/
theorem v2Obs_canon_has_allocTc_all5Clean
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_sf_v2_alloc_tc"
      (UnivV2SimpleIndSafeBase.lkSfV2AllocTcSpec
        (Wp.lkSfSyncCtxEnvSpec v2ObsClearCachesAll5Spec) c0MheapMallocSpec
        sfTcInitSpec lkIncSpec) := by
  have hnd := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB := hB128
  let Γ1b := foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let G0 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2Plain Γ1b
  have hExt : v2SimpleIndL12ExternsOk G0 :=
    v2SimpleIndL12ExternsOk_wired86_Γ1b api ro sfBotCodeSpec hnd hB
  have hL1To1b : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ1b := by
    intro nm as bs xs m Q X h0
    have hDom : EnvDomSub (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfRtLiveMod.fns.map Fn.name) := by
      unfold sfCanonΓL1; generalize lkSfRtLiveMod.fns = fns
      simpa only [List.append_nil] using
        envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := fns) envDomSub_bot
    have hMem := hDom nm as bs xs m Q X h0
    have hNot1b : nm ∉ lkSfAccHookMod.fns.map Fn.name := fun h1b => by
      have hD := UnivTcBudgetStepSoundScc.sfBudSccCovers_b.2
      simp only [UnivTcBudgetStepSoundScc.sfCheckDisj5, Bool.and_eq_true] at hD
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hMem
      have h1 := List.all_eq_true.mp hD.1.1.1.1.1.1.1 f.name
        (List.contains_iff_mem.mp (List.mem_filter.mp hf).2)
      have h2 := List.all_eq_true.mp hD.1.1.1.2 f.name h1b
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
      rw [h1] at h2; cases h2.1
    dsimp only [Γ1b]; rw [foldFnEnv_eq_of_not_mem hNot1b]
    unfold sfCanonΓL1 at h0 ⊢; generalize lkSfRtLiveMod.fns = fns at h0 ⊢
    exact foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ _ _ h0
  have h1step : minFloor + stepCost ≤ maxB := by
    have h1 : 1 * stepCost ≤ sfTcSoundBudgetC 0 * (128 + 1) * stepCost :=
      Nat.mul_le_mul_right stepCost (by decide)
    omega
  have hClrL2 : (semL2Plain Γ1b).Has "lk_tc_state_clear_caches" v2ObsClearCachesAll5Spec := by
    have hAt := sfL2_has_tc_state_clear_caches_ext2 api hL1To1b hnd
      (k := minFloor + stepCost) (Nat.le_add_right _ _) (Nat.le_add_left _ _) h1step
    rintro ⟨stRaw, ⟨⟩⟩ m Q X hs
    exact api.hsem Γ1b _ _ _ _ _ _ _ (api.hbmono Γ1b _ _ h1step _ _ _ _ _ _ _
      (hAt (stRaw, ()) m Q X (v2Obs_clearCachesAll5_of_ext2 hs)))
  have hClrG0 : G0.Has "lk_tc_state_clear_caches" v2ObsClearCachesAll5Spec := by
    intro xs m Q X hs
    dsimp only [G0, extendSemEnv]
    have hIn : "lk_tc_state_clear_caches" ∈ lkSfTcEngineSccMod.fns.map Fn.name :=
      List.contains_iff_mem.mp (by
        change (lkSfTcEngineSccMod.fns.map Fn.name).contains "lk_tc_state_clear_caches" = true
        t_kernel_rfl)
    rw [ite_eq_left hIn]
    exact hClrL2 xs m Q (fun _ _ _ _ => False) hs
  let e := extendFnEnv ro sfBotCodeSpec
  let G1 := e G0 lk_sf_v2_tc_err_to_ad_err
  let G2 := e G1 lk_sf_v2_sync_ctx_env
  let G3 := e G2 lk_sf_v2_alloc_tc
  let suf3 : List Fn := sfV2IndPreFns.drop 3
  have hFnsEq : sfV2IndPreFns =
      [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env, lk_sf_v2_alloc_tc] ++ suf3 := rfl
  have hPreNe : sfV2IndPreFns ≠ [] := by rw [hFnsEq]; simp
  have hF2 : G2.Has "lk_sf_v2_sync_ctx_env"
      (Wp.lkSfSyncCtxEnvSpec v2ObsClearCachesAll5Spec) :=
    fb_ext_self (fun _ _ _ _ _ h => h) (fun a b c h =>
      UnivV2SimpleIndSafeBase.lk_sf_v2_sync_ctx_env_wp G1 fb_clearCachesAll5_mono
        (fb_ext_prev (fun _ _ _ _ _ h => h) hClrG0 (by decide)) a b c _ h)
  have hF3 : G3.Has "lk_sf_v2_alloc_tc"
      (UnivV2SimpleIndSafeBase.lkSfV2AllocTcSpec
        (Wp.lkSfSyncCtxEnvSpec v2ObsClearCachesAll5Spec) c0MheapMallocSpec
        sfTcInitSpec lkIncSpec) :=
    fb_ext_self (fun _ _ _ _ _ h => h) (fun a b c h =>
      UnivV2SimpleIndSafeBase.lk_sf_v2_alloc_tc_wp G2 fb_syncCtxEnvAll5_mono fb_malloc_mono
        fb_tcInit_mono fb_inc_mono hF2
        (fb_ext_prev (fun _ _ _ _ _ h => h)
          (fb_ext_prev (fun _ _ _ _ _ h => h) hExt.1.1 (by decide)) (by decide))
        (fb_ext_prev (fun _ _ _ _ _ h => h)
          (fb_ext_prev (fun _ _ _ _ _ h => h) hExt.2.2.2.2.2.2.2.2.2.1 (by decide)) (by decide))
        (fb_ext_prev (fun _ _ _ _ _ h => h)
          (fb_ext_prev (fun _ _ _ _ _ h => h) hExt.1.2.2.2.2.2.1 (by decide)) (by decide))
        a b c _ h)
  have hLe := v2Obs_preEnv_wired86_le_canon deps hL2Sub ro hL1Le
  intro xs m Q X hs
  refine hLe _ _ _ xs m Q X ?_
  unfold sfV2IndPreEnv
  rw [fb_foldFnEnv_eq_foldl ro sfBotCodeSpec G0 sfV2IndPreFns _ _ _ _ _ _ _ hPreNe,
    hFnsEq, List.foldl_append]
  have hNot : (suf3.map Fn.name).contains "lk_sf_v2_alloc_tc" = false := by
    dsimp only [suf3, sfV2IndPreFns]; decide
  exact fb_ext_fn_many (fun _ _ _ _ _ h => h) hF3 hNot xs m Q X hs

/-- Compiled `lk_sf_v2_alloc_tc` inside `sfV2IndCanonPreEnv` upgraded with
`v2ObsClearCachesCleanSpec` (`0` extern hypotheses!). -/
theorem v2Obs_canon_has_allocTc_clean
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_sf_v2_alloc_tc"
      (UnivV2SimpleIndSafeBase.lkSfV2AllocTcSpec
        (Wp.lkSfSyncCtxEnvSpec v2ObsClearCachesCleanSpec) c0MheapMallocSpec
        sfTcInitSpec lkIncSpec) := by
  have hAll5 := v2Obs_canon_has_allocTc_all5Clean deps api hL2Sub ro hL1Le hB128
  rintro ⟨ctx, env, lctx, safety, ⟨⟩⟩ m Q X hs
  refine hAll5 (ctx, env, lctx, safety, ()) m Q X ?_
  dsimp only [UnivV2SimpleIndSafeBase.lkSfV2AllocTcSpec] at hs ⊢
  by_cases hc : ctx = 0#64
  · rw [ite_eq_left hc] at hs ⊢; exact hs
  · rw [ite_eq_right hc] at hs ⊢
    rcases hs with ⟨st, R0, hm0, hbr0⟩; refine ⟨st, R0, hm0, ?_⟩
    by_cases hs0 : st = 0#64
    · rw [ite_eq_left hs0] at hbr0 ⊢; exact hbr0
    · rw [ite_eq_right hs0] at hbr0 ⊢
      dsimp only [Wp.lkSfSyncCtxEnvSpec] at hbr0 ⊢
      rcases hbr0 with ⟨ce, cv, ev, R2, hm2, hbr2⟩; refine ⟨ce, cv, ev, R2, hm2, ?_⟩
      have hLift : ∀ {m0 Q0 X0}, v2ObsClearCachesCleanSpec (st, ()) m0 Q0 X0 →
          v2ObsClearCachesAll5Spec (st, ()) m0 Q0 X0 :=
        fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, hQ⟩ =>
        ⟨a, b, c, d, e, f, g, h, i, j, k, l,
         fun H' td' m' u1 u2 _ u3 u4 _ e1 e2 e3 _ _ _ u5 u6 =>
           hQ H' td' m' (u1.anti fun _ => heapReach_mono_roots fun q hq => by
             dsimp only [rcSupp, bagAdd] at hq ⊢; omega) u2 u3 u4 e1 e2 e3 u5 u6⟩
      by_cases he : ce ≠ env
      · rw [ite_eq_left he] at hbr2 ⊢; exact hLift hbr2
      · rw [ite_eq_right he] at hbr2 ⊢
        by_cases hv : cv ≠ lkSfMixEnvVer env ev
        · rw [ite_eq_left hv] at hbr2 ⊢; exact hLift hbr2
        · rw [ite_eq_right hv] at hbr2 ⊢; exact hbr2

/-! ## 2. `SfTcCaches` Value Invariant & Conversion Lemmas -/

/-- Exact `SfTcCaches` counterpart of `v2ObsTcCachesOk` (over `cs.mWhnf`, `cs.mWhnfCore`,
and `cs.mInferOnly`). -/
@[expose] def v2ObsCsCachesOk (H : LkHeapMap) (ed : LkDecodeEnvData) (lctxN : List (BitVec 64))
    (cs : SfTcCaches) : Prop :=
  (∀ e ∈ cs.mWhnf.es, e.state = 1#32 → ∀ kE, LiveExprIn H e.key kE → v2ObsWhnfInert H ed kE →
    ∃ vE, LiveExprIn H e.val vE ∧ kE.eqv vE = true) ∧
  (∀ e ∈ cs.mWhnfCore.es, e.state = 1#32 → ∀ kE, LiveExprIn H e.key kE → v2ObsWhnfInert H ed kE →
    ∃ vE, LiveExprIn H e.val vE ∧ kE.eqv vE = true) ∧
  (∀ e ∈ cs.mInferOnly.es, e.state = 1#32 → ∀ fid tyE, LiveExprIn H e.key (.fvar fid) →
    v2ObsLctxFvarTy H lctxN fid tyE → ∃ vE, LiveExprIn H e.val vE ∧ tyE.eqv vE = true)

theorem v2Obs_tcCachesOk_to_cs {H : LkHeapMap} {ed : LkDecodeEnvData}
    {lctxN : List (BitVec 64)} {td : LkDecodeTcStateData}
    (h : v2ObsTcCachesOk H ed lctxN td) :
    v2ObsCsCachesOk H ed lctxN (lkDecodeTcToSfCaches td) := by
  refine ⟨fun e he hst kE hk hIn => ?_, fun e he hst kE hk hIn => ?_,
    fun e he hst fid tyE hk hTy => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
    exact h.1 s hs hst kE hk hIn
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
    exact h.2.1 s hs hst kE hk hIn
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
    exact h.2.2 s hs hst fid tyE hk hTy

theorem v2Obs_csCachesOk_to_tc {H : LkHeapMap} {ed : LkDecodeEnvData}
    {lctxN : List (BitVec 64)} {cs : SfTcCaches} {ngPfx ngIdx envVer : BitVec 64}
    (h : v2ObsCsCachesOk H ed lctxN cs) :
    v2ObsTcCachesOk H ed lctxN (sfCachesToLkDecodeTc cs ngPfx ngIdx envVer) := by
  refine ⟨fun s hs hst kE hk hIn => ?_, fun s hs hst kE hk hIn => ?_,
    fun s hs hst fid tyE hk hTy => ?_⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
    exact h.1 e he hst kE hk hIn
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
    exact h.2.1 e he hst kE hk hIn
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
    exact h.2.2 e he hst fid tyE hk hTy

/-! ## 3. Read-Only Lctx / Nat-Op / Quot-Name Value Helpers -/

private theorem fb_not_scalar_and1 {p : BitVec 64} (h : isTaggedScalar p = false) :
    (p &&& 1#64) = 0#64 := by
  unfold isTaggedScalar at h
  exact Classical.byContradiction fun hne => by simp [hne] at h

private theorem fb_ctor_objTag {rt p : BitVec 64} {H : LkHeapMap} {t : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64} {Q : Post [i32]}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p t objs sc)
    (ht256 : t < 256) (hQ : Q (BitVec.ofNat 32 t, ()) m) :
    Env.QuotProofs.lkCps lkObjTagSpec (p, ()) Q m := by
  obtain ⟨hdr, _, htg, _, _, hmH⟩ := liveCtor_sep hinv hc
  dsimp only [Env.QuotProofs.lkCps, lkObjTagSpec]
  rw [ite_eq_right (by rw [hc.2.1]; decide)]
  refine ⟨hdr, _, by fperm hmH, ?_⟩
  have hEq : hdr.tag.setWidth 32 = BitVec.ofNat 32 t :=
    BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_setWidth, htg,
      Nat.mod_eq_of_lt (by omega : t < 2 ^ 32)])
  rwa [hEq]

private theorem fb_ctor_get0 {rt p a b : BitVec 64} {H : LkHeapMap} {t : Nat}
    {sc : List UInt8} {m : Mem 64} {Q : Post [i64]}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p t [a, b] sc)
    (hQ : Q (a, ()) m) :
    Env.QuotProofs.lkCps lkCtorGetSpec (p, 0#32, ()) Q m := by
  have ⟨_, _, _, hG0⟩ := UnivV2SimpleIndSafeChecksBase.v2_ctor_obj_cell64 (rt := rt) hc
    (k := 0) (by simp) (by simp)
  exact hG0 (by decide) m hinv Q (fun _ _ _ _ => False) hQ

private theorem fb_lctxChain_to_nodes {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hwf : LkHeapWf H) :
    ∀ {addrs : List (BitVec 64)} {head : BitVec 64},
      LiveLctxChainMemSafe H addrs head →
      ∃ nds : List LkLctxNode,
        lkLctxChainAt (LiveNatIn H) m nds head ∧
        (∀ nd ∈ nds, nd.hashVal = nd.fvarName.hash ∧ nd.declPtr ≠ 0#64 ∧
          ∃ p ∈ addrs, ∃ np, LkTwoZoneCtor H LkPersistMap.empty p 0 [nd.declPtr, np]
            (scalarToBytes i64 nd.fvarName.hash) ∧ LiveLctxEntryMemSafe H nd.declPtr nd.fvarName) ∧
        (∀ p ∈ addrs, ∀ dp np fid,
          LkTwoZoneCtor H LkPersistMap.empty p 0 [dp, np] (scalarToBytes i64 fid.hash) →
          LiveLctxEntryMemSafe H dp fid →
          ∃ nd ∈ nds, nd.declPtr = dp ∧ nd.fvarName = fid) := by
  intro addrs head hLctx; induction hLctx with
  | nil =>
    exact ⟨[], Or.inr (by decide), fun _ h => by simp at h, fun _ h => by simp at h⟩
  | @cons p dp np rest fid _ hc hent hrest ih =>
    obtain ⟨nds, hChAt, hNdMem, hAddrMem⟩ := ih
    obtain ⟨_, _, _, _, _, hmNode⟩ := liveCtor_sep hinv hc
    have h24 : p + BitVec.ofNat 64 (8 + [dp, np].length * 8) = p + 24#64 := rfl
    rw [array64_cons, array64_cons, array64_nil,
      show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl, h24,
      show bytes (p + 24#64) (scalarToBytes i64 fid.hash) = cell64 (p + 24#64) fid.hash
        from rfl] at hmNode
    have hfidM : ∃ fidp, LiveNameIn H fidp fid ∧
        (∃ Rf, (cell64 (dp + 16#64) fidp ⋆ Rf) m) ∧ dp ≠ 0#64 := by
      rcases hent with ⟨idxp, fidp, unp, typ, _, _, _, _, hcd, _, hfid, _, _⟩ |
          ⟨idxp, fidp, unp, typ, valp, _, _, _, _, hcd, _, hfid, _, _, _⟩
      · obtain ⟨_, _, _, _, _, hmD⟩ := liveCtor_sep hinv hcd
        rw [array64_cons, array64_cons,
          show dp + 8#64 + 8 = dp + 16#64 by rw [BitVec.add_assoc]; rfl] at hmD
        exact ⟨fidp, hfid, ⟨_, by fperm hmD⟩, hcd.1⟩
      · obtain ⟨_, _, _, _, _, hmD⟩ := liveCtor_sep hinv hcd
        rw [array64_cons, array64_cons,
          show dp + 8#64 + 8 = dp + 16#64 by rw [BitVec.add_assoc]; rfl] at hmD
        exact ⟨fidp, hfid, ⟨_, by fperm hmD⟩, hcd.1⟩
    obtain ⟨fidp, hfidL, ⟨Rf, hmF⟩, hdpNe⟩ := hfidM
    let nd0 : LkLctxNode := ⟨dp, fid.hash, fidp, fid⟩
    refine ⟨nd0 :: nds, ?_, fun nd hnd => ?_, fun q hq dp' np' fid' hc' hent' => ?_⟩
    · exact ⟨hc.1, hc.2.1, ⟨_, by fperm hmNode⟩, ⟨_, by fperm hmNode⟩, ⟨Rf, hmF⟩,
        UnivTcCicEnvWpBase.liveNameIn_to_lkNameMemAt hinv hfidL,
        np, _, by fperm hmNode, hChAt⟩
    · rcases List.mem_cons.mp hnd with rfl | htl
      · exact ⟨rfl, hdpNe, p, List.mem_cons_self, np, hc, hent⟩
      · obtain ⟨h1, h2, p0, hp0, np0, hc0, he0⟩ := hNdMem nd htl
        exact ⟨h1, h2, p0, List.mem_cons_of_mem p hp0, np0, hc0, he0⟩
    · rcases List.mem_cons.mp hq with rfl | htl
      · have hdpEq : dp' = dp := by
          rcases hc.2.2 with ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hpe, _⟩
          · rcases hc'.2.2 with ⟨o2, ho2, _, _, hp2⟩ | ⟨_, hpe, _⟩
            · rw [ho1] at ho2; cases ho2; rw [hp1] at hp2
              injection hp2 with hobs _; injection hobs with h1 _; exact h1.symm
            · cases hpe
          · cases hpe
        have hfidEq : fid' = fid := by
          rcases hent with ⟨_, fp1, _, _, _, _, _, _, hcd1, _, hf1, _, _⟩ |
              ⟨_, fp1, _, _, _, _, _, _, _, hcd1, _, hf1, _, _, _⟩ <;>
          rcases (hdpEq ▸ hent') with ⟨_, fp2, _, _, _, _, _, _, hcd2, _, hf2, _, _⟩ |
              ⟨_, fp2, _, _, _, _, _, _, _, hcd2, _, hf2, _, _, _⟩
          all_goals
            rcases hcd1.2.2 with ⟨o1, ho1, ht1, _, hp1⟩ | ⟨_, hpe, _⟩
            · rcases hcd2.2.2 with ⟨o2, ho2, ht2, _, hp2⟩ | ⟨_, hpe, _⟩
              · rw [ho1] at ho2; cases ho2
                first | omega | (rw [hp1] at hp2; injection hp2 with hobs _
                                 injection hobs with _ htl; injection htl with hfp _
                                 exact (liveNameIn_func hwf hf1 (hfp ▸ hf2)).symm)
              · cases hpe
            · cases hpe
        exact ⟨nd0, List.mem_cons_self, hdpEq.symm, hfidEq.symm⟩
      · obtain ⟨nd, hnd, h1, h2⟩ := hAddrMem q htl dp' np' fid' hc' hent'
        exact ⟨nd, List.mem_cons_of_mem nd0 hnd, h1, h2⟩

theorem v2Obs_lctxAllCdecl_isLet0 {rt lctx lh ln lp e : BitVec 64}
    {H : LkHeapMap} {lctxN : List (BitVec 64)} {eE : LkExpr} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hlctxNe : lctx ≠ 0#64) (hinv : LkLiveHeapInv rt H m) (hwf : LkHeapWf H)
    (hmpz : UnivTcWhnfDeepWpInstBase.LkHeapMpzBoundWf H)
    (hLctx : LiveLctxChainMemSafe H lctxN lh) (hAll : v2ObsLctxAllCdecl H lctxN)
    (hMemCtx : ∃ R, (lkLocalCtxMem lctx lh ln lp ⋆ R) m) (he : LiveExprIn H e eE)
    (hQ : Q (0#32, ()) m) :
    lkLctxIsLetFvarSpec (lctx, e, ()) m Q X := by
  dsimp only [lkLctxIsLetFvarSpec, TypeChecker.EngineWpState.lkCps, lkLctxFindDeclFvarSpec]
  obtain ⟨he0, hns, tg, _, _, hcE⟩ := v2Obs_liveExpr_ctor_s1 he
  obtain ⟨hdrE, _, htgE, _, _, hmHdrE⟩ := liveCtor_sep hinv hcE
  rw [ite_eq_right (by intro h; rcases h with h | h | h; exact hlctxNe h; exact he0 h;
                        rw [hns] at h; cases h)]
  refine ⟨hdrE, _, by fperm hmHdrE, ?_⟩
  by_cases ht1 : hdrE.tag ≠ 1#8
  · rw [ite_eq_left ht1]; exact hQ
  · rw [ite_eq_right ht1]
    have htag1 : tg = 1 := by
      have h1 : hdrE.tag = 1#8 := Classical.not_not.mp ht1
      rw [← htgE, h1]; decide
    have hfvar : ∃ fid, eE = .fvar fid := by
      have hTE : ∀ t0 obs0 sc0, LkTwoZoneCtor H LkPersistMap.empty e t0 obs0 sc0 → tg = t0 := by
        intro t0 obs0 sc0 hc0
        rcases hcE.2.2 with ⟨o1, ho1, ht1, _, _⟩ | ⟨_, hp1, _⟩
        · rcases hc0.2.2 with ⟨o2, ho2, ht2, _, _⟩ | ⟨_, hp2, _⟩
          · rw [ho1] at ho2; cases ho2; omega
          · cases hp2
        · cases hp1
      cases eE with
      | fvar fid => exact ⟨fid, rfl⟩
      | bvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
        | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
        first
        | (rcases he with ⟨_, hc0, _⟩; have := hTE _ _ _ hc0; omega)
        | (rcases he with ⟨_, _, hc0, _⟩; have := hTE _ _ _ hc0; omega)
        | (rcases he with ⟨_, _, _, hc0, _⟩; have := hTE _ _ _ hc0; omega)
        | (rcases he with ⟨_, _, _, _, hc0, _⟩; have := hTE _ _ _ hc0; omega)
    obtain ⟨fid, rfl⟩ := hfvar
    rcases he with ⟨fidP, hcFv, hFidL⟩
    have ⟨_, _, _, hGet0⟩ := UnivV2SimpleIndSafeChecksBase.v2_ctor_obj_cell64 (rt := rt) hcFv
      (k := 0) (by simp) (by simp)
    have hmFid : ∃ Rf, (cell64 (e + 8#64) fidP ⋆ Rf) m := by
      have h0 := hGet0 (by decide) m hinv (fun r m' => r = (fidP, ()) ∧ m' = m)
        (fun _ _ _ _ => False) ⟨rfl, rfl⟩
      dsimp only [lkCtorGetSpec] at h0
      obtain ⟨v, Rf, hmF, hEq, _⟩ := h0
      have hv : v = fidP := (Prod.mk.inj hEq).1; subst hv
      exact ⟨Rf, by simpa using hmF⟩
    obtain ⟨Rf, hmF⟩ := hmFid
    refine ⟨fidP, Rf, hmF, ?_⟩
    obtain ⟨nodes, hChAt, hNdMem, _⟩ := fb_lctxChain_to_nodes hinv hwf hLctx
    obtain ⟨Rctx, hmCtx⟩ := hMemCtx
    have hFidNe : fidP ≠ 0#64 := by
      cases fid with
      | anonymous => rw [hFidL]; decide
      | str _ _ | num _ _ => rcases hFidL with ⟨_, _, hc, _⟩; exact hc.1
    dsimp only [lkLctxFindDeclSpec]
    rw [ite_eq_right (by intro h; rcases h with h | h; exact hlctxNe h; exact hFidNe h)]
    refine ⟨LiveNatIn H, fid, lh, ln, lp, nodes, Rctx,
      UnivTcCicEnvWpBase.lkNatPairCompat_of_liveHeapInv hinv hmpz,
      UnivTcCicEnvWpBase.lkNameMemAt_det_of_wf hwf,
      UnivTcCicEnvWpBase.liveNameIn_to_lkNameMemAt hinv hFidL,
      hmCtx, hChAt, ?_⟩
    let dp := lkLctxChainLookup fid.hash fid nodes
    by_cases hdp0 : dp = 0#64
    · rw [ite_eq_left hdp0]; exact hQ
    · rw [ite_eq_right hdp0]
      have hMemNd : ∃ nd ∈ nodes, nd.declPtr = dp := by
        have go : ∀ (ns : List LkLctxNode), lkLctxChainLookup fid.hash fid ns ≠ 0#64 →
            ∃ nd ∈ ns, nd.declPtr = lkLctxChainLookup fid.hash fid ns := by
          intro ns; induction ns with
          | nil => intro h; exact absurd rfl h
          | cons nd rest ih =>
            intro h; dsimp only [lkLctxChainLookup] at h ⊢
            split at h
            · split at h
              · rename_i h1 h2; rw [ite_eq_left h1, ite_eq_left h2]
                exact ⟨nd, List.mem_cons_self, rfl⟩
              · rename_i h1 h2; rw [ite_eq_left h1, ite_eq_right h2]
                obtain ⟨x, hx, heq⟩ := ih h; exact ⟨x, List.mem_cons_of_mem nd hx, heq⟩
            · rename_i h1; rw [ite_eq_right h1]
              obtain ⟨x, hx, heq⟩ := ih h; exact ⟨x, List.mem_cons_of_mem nd hx, heq⟩
        exact go nodes hdp0
      obtain ⟨nd, hndM, hdpEq⟩ := hMemNd
      obtain ⟨_, _, pNd, hpM, npNd, hCtorNd, _⟩ := hNdMem nd hndM
      obtain ⟨dp0, np0, sc0, hc0, ip, fp, up, tp, scD, hcD⟩ := hAll pNd hpM
      have hEqDp : dp = dp0 := by
        rw [← hdpEq]
        rcases hCtorNd.2.2 with ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hpe, _⟩
        · rcases hc0.2.2 with ⟨o2, ho2, _, _, hp2⟩ | ⟨_, hpe, _⟩
          · rw [ho1] at ho2; cases ho2; rw [hp1] at hp2
            injection hp2 with hobs _; injection hobs with h1 _
          · cases hpe
        · cases hpe
      subst hEqDp
      obtain ⟨hdrD, _, htag0, _, _, hmD⟩ := liveCtor_sep hinv hcD
      dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hcD.2.1]; decide)]
      refine ⟨hdrD, _, by fperm hmD, ?_⟩
      have hne1 : hdrD.tag.setWidth 32 ≠ 1#32 := by
        intro h; have htn := congrArg BitVec.toNat h
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdrD.tag.isLt; omega), htag0] at htn
        exact absurd htn (by decide)
      rw [ite_eq_right hne1]; exact hQ

/-- When `v2ObsIsNatOpName nm = false`, `lk_name_is_nat_op(nmP)` ALWAYS returns `0#32`! -/
theorem v2Obs_liveName_isNatOp0 {rt nmP : BitVec 64} {H : LkHeapMap} {nm : LkName}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hnm : LiveNameIn H nmP nm)
    (hNotNat : v2ObsIsNatOpName nm = false) (hQ : Q (0#32, ()) m) :
    lkNameIsNatOpSpec (nmP, ()) m Q X := by
  dsimp only [lkNameIsNatOpSpec]
  cases nm with
  | anonymous => rw [hnm, ite_eq_left (by decide)]; exact hQ
  | num _ _ =>
    rcases hnm with ⟨_, _, hc, _, _⟩
    rw [ite_eq_right (by rw [fb_not_scalar_and1 hc.2.1]; decide)]
    exact fb_ctor_objTag hinv hc (by decide) (by dsimp only; rw [ite_eq_left (by decide)]; exact hQ)
  | str pre bs =>
    rcases hnm with ⟨pp, sp, hc, hpre, _⟩
    rw [ite_eq_right (by rw [fb_not_scalar_and1 hc.2.1]; decide)]
    refine fb_ctor_objTag hinv hc (by decide) (by
      dsimp only; rw [ite_eq_right (by decide)]
      refine fb_ctor_get0 hinv hc (by
        refine lkAlg_liveName_isStr1 hinv hpre (len := 3#64) (w0 := 0x000000000074614E#64)
          (by decide) fun isN hN => ?_
        dsimp only
        have hZero : isN = 0#32 := by
          by_cases hz : isN = 0#32
          · exact hz
          · obtain ⟨bs0, rfl, hBm⟩ := hN hz
            have hBsEq : bs0 = "Nat".toUTF8.toList := UnivTcCicEnvWpBase.lkBytesMatchU64Le_nat hBm
            rw [hBsEq] at hNotNat
            simp [v2ObsIsNatOpName] at hNotNat
        rw [ite_eq_left hZero]; exact hQ))

/-- When `v2ObsIsQuotOpName nm = false`, `lk_tc_is_quot_name(nmP)` ALWAYS returns `0#32`! -/
theorem v2Obs_liveName_isQuotOp0 {rt nmP : BitVec 64} {H : LkHeapMap} {nm : LkName}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hnm : LiveNameIn H nmP nm)
    (hNotQ : v2ObsIsQuotOpName nm = false) (hQ : Q (0#32, ()) m) :
    lkTcIsQuotNameSpec (nmP, ()) m Q X := by
  dsimp only [lkTcIsQuotNameSpec]
  cases nm with
  | anonymous => rw [hnm, ite_eq_left (by decide)]; exact hQ
  | num _ _ =>
    rcases hnm with ⟨_, _, hc, _, _⟩
    rw [ite_eq_right (by rw [fb_not_scalar_and1 hc.2.1]; decide)]
    exact fb_ctor_objTag hinv hc (by decide) (by dsimp only; rw [ite_eq_left (by decide)]; exact hQ)
  | str pre bs =>
    rcases hnm with ⟨pp, sp, hc, hpre, _⟩
    rw [ite_eq_right (by rw [fb_not_scalar_and1 hc.2.1]; decide)]
    refine fb_ctor_objTag hinv hc (by decide) (by
      dsimp only; rw [ite_eq_right (by decide)]
      refine fb_ctor_get0 hinv hc (by
        refine lkAlg_liveName_isStr1 hinv hpre (len := 4#64) (w0 := 0x00000000746F7551#64)
          (by decide) fun isQ hQ1 => ?_
        dsimp only
        have hZero : isQ = 0#32 := by
          by_cases hz : isQ = 0#32
          · exact hz
          · obtain ⟨bs0, rfl, hBm⟩ := hQ1 hz
            have hBsEq : bs0 = "Quot".toUTF8.toList :=
              UnivAlgNatRecWpBase.lkBytesMatchU64Le_quot hBm
            rw [hBsEq] at hNotQ
            simp [v2ObsIsQuotOpName] at hNotQ
        rw [ite_eq_left hZero]; exact hQ))

/-- When `v2ObsLctxNoDup H lctxN`, `v2ObsLctxFvarTy H lctxN fid tyE`, and `LiveExprIn H e (.fvar
fid)`, `lk_lctx_find_decl_fvar(lctx, e)` returns the exact `cdecl` `dp ≠ 0#64` whose field `3`
realizes `tyE`! -/
theorem v2Obs_lctxFindDeclFvar_ty {rt lctx lh ln lp e : BitVec 64}
    {H : LkHeapMap} {lctxN : List (BitVec 64)} {fid : LkName} {tyE : LkExpr} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hlctxNe : lctx ≠ 0#64) (hinv : LkLiveHeapInv rt H m) (hwf : LkHeapWf H)
    (hmpz : UnivTcWhnfDeepWpInstBase.LkHeapMpzBoundWf H)
    (hLctx : LiveLctxChainMemSafe H lctxN lh) (hNd : v2ObsLctxNoDup H lctxN)
    (hTy : v2ObsLctxFvarTy H lctxN fid tyE)
    (hMemCtx : ∃ R, (lkLocalCtxMem lctx lh ln lp ⋆ R) m)
    (he : LiveExprIn H e (.fvar fid))
    (hQ : ∀ dp ip fp up tp scD, dp ≠ 0#64 →
      LkTwoZoneCtor H LkPersistMap.empty dp 0 [ip, fp, up, tp] scD →
      LiveExprIn H tp tyE → Q (dp, ()) m) :
    lkLctxFindDeclFvarSpec (lctx, e, ()) m Q X := by
  dsimp only [lkLctxFindDeclFvarSpec]
  rcases he with ⟨fidP, hcFv, hFidL⟩
  obtain ⟨hdr, _, htg, _, _, hmH⟩ := liveCtor_sep hinv hcFv
  rw [ite_eq_right (by intro h; rcases h with h | h | h; exact hlctxNe h; exact hcFv.1 h;
                        rw [hcFv.2.1] at h; cases h)]
  have htag1 : hdr.tag = 1#8 := BitVec.eq_of_toNat_eq (by simpa using htg)
  refine ⟨hdr, _, by fperm hmH, ?_⟩
  rw [ite_eq_right (by rw [htag1]; decide)]
  have ⟨_, _, _, hGet0⟩ := UnivV2SimpleIndSafeChecksBase.v2_ctor_obj_cell64 (rt := rt) hcFv
    (k := 0) (by simp) (by simp)
  have hmFid : ∃ Rf, (cell64 (e + 8#64) fidP ⋆ Rf) m := by
    have h0 := hGet0 (by decide) m hinv (fun r m' => r = (fidP, ()) ∧ m' = m)
      (fun _ _ _ _ => False) ⟨rfl, rfl⟩
    dsimp only [lkCtorGetSpec] at h0
    obtain ⟨v, Rf, hmF, hEq, _⟩ := h0
    have hv : v = fidP := (Prod.mk.inj hEq).1; subst hv
    exact ⟨Rf, by simpa using hmF⟩
  obtain ⟨Rf, hmF⟩ := hmFid
  refine ⟨fidP, Rf, hmF, ?_⟩
  obtain ⟨nodes, hChAt, hNdMem, hAddrMem⟩ := fb_lctxChain_to_nodes hinv hwf hLctx
  obtain ⟨Rctx, hmCtx⟩ := hMemCtx
  have hFidNe : fidP ≠ 0#64 := by
    cases fid with
    | anonymous => rw [hFidL]; decide
    | str _ _ | num _ _ => rcases hFidL with ⟨_, _, hc, _⟩; exact hc.1
  dsimp only [lkLctxFindDeclSpec]
  rw [ite_eq_right (by intro h; rcases h with h | h; exact hlctxNe h; exact hFidNe h)]
  refine ⟨LiveNatIn H, fid, lh, ln, lp, nodes, Rctx,
    UnivTcCicEnvWpBase.lkNatPairCompat_of_liveHeapInv hinv hmpz,
    UnivTcCicEnvWpBase.lkNameMemAt_det_of_wf hwf,
    UnivTcCicEnvWpBase.liveNameIn_to_lkNameMemAt hinv hFidL,
    hmCtx, hChAt, ?_⟩
  obtain ⟨pT, dpT, npT, ipT, fpT, upT, tpT, idxT, unT, biT, hpTM, hcT, hcDT,
    hiT, hfpT, huT, htpT⟩ := hTy
  have hEntT : LiveLctxEntryMemSafe H dpT fid :=
    Or.inl ⟨ipT, fpT, upT, tpT, idxT, unT, tyE, biT, hcDT, hiT, hfpT, huT, htpT⟩
  have hFindEx : ∃ nd ∈ nodes, nd.fvarName = fid := by
    obtain ⟨nd, hndM, _, hnf⟩ := hAddrMem pT hpTM dpT npT fid hcT hEntT
    exact ⟨nd, hndM, hnf⟩
  have hdpNe : lkLctxChainLookup fid.hash fid nodes ≠ 0#64 :=
    (lkLctxChainLookup_ne_zero_iff fid nodes
      (fun nd hnd => ⟨(hNdMem nd hnd).1, (hNdMem nd hnd).2.1⟩)).mpr hFindEx
  have hMemRes : ∃ nd ∈ nodes, nd.fvarName = fid ∧
      nd.declPtr = lkLctxChainLookup fid.hash fid nodes := by
    have go : ∀ (ns : List LkLctxNode), lkLctxChainLookup fid.hash fid ns ≠ 0#64 →
        ∃ nd ∈ ns, nd.fvarName = fid ∧ nd.declPtr = lkLctxChainLookup fid.hash fid ns := by
      intro ns; induction ns with
      | nil => intro h; exact absurd rfl h
      | cons nd rest ih =>
        intro h; dsimp only [lkLctxChainLookup] at h ⊢
        split at h
        · split at h
          · rename_i h1 h2; rw [ite_eq_left h1, ite_eq_left h2]
            exact ⟨nd, List.mem_cons_self, eq_of_beq h2, rfl⟩
          · rename_i h1 h2; rw [ite_eq_left h1, ite_eq_right h2]
            obtain ⟨x, hx, hf, hd⟩ := ih h; exact ⟨x, List.mem_cons_of_mem nd hx, hf, hd⟩
        · rename_i h1; rw [ite_eq_right h1]
          obtain ⟨x, hx, hf, hd⟩ := ih h; exact ⟨x, List.mem_cons_of_mem nd hx, hf, hd⟩
    exact go nodes hdpNe
  obtain ⟨nd, hndM, hndFid, hndPtr⟩ := hMemRes
  obtain ⟨_, _, pNd, hpNdM, npNd, hcNd, hEntNd⟩ := hNdMem nd hndM
  have hpEq : pNd = pT := hNd pNd hpNdM pT hpTM nd.declPtr npNd
    (scalarToBytes i64 nd.fvarName.hash) dpT npT (scalarToBytes i64 fid.hash) fid
    hcNd (hndFid ▸ hEntNd) hcT hEntT
  have hdpEq : nd.declPtr = dpT := by
    subst hpEq
    rcases hcNd.2.2 with ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hpe, _⟩
    · rcases hcT.2.2 with ⟨o2, ho2, _, _, hp2⟩ | ⟨_, hpe, _⟩
      · rw [ho1] at ho2; cases ho2; rw [hp1] at hp2
        injection hp2 with hobs _; injection hobs with h1 _
      · cases hpe
    · cases hpe
  rw [← hndPtr, hdpEq]
  exact hQ dpT ipT fpT upT tpT [biT.toU8.toNat.toUInt8] hcDT.1 hcDT htpT

/-! ## 4. Cache-Clean `lk_sf_v2_alloc_tc` & `lk_sf_v2_free_tc` Steppers -/

private theorem fb_envRecArityOk_mono {H H' : LkHeapMap} {ext ext' : AllocMap}
    {envRaw : BitVec 64} {ed : LkDecodeEnvData} {R : Bag}
    (hEnv : sfSafeEnvInv (H, ext) envRaw ed) (hAr : v2EnvRecArityOk (H, ext) ed)
    (hwf' : LkHeapWf H') (hle : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag R))) H H') :
    v2EnvRecArityOk (H', ext') ed := by
  intro s rv hmem hst hci'
  by_cases hes : ed.es = 0#64
  · rw [(hEnv.2.1 hes).2.2.2.1] at hmem; cases hmem
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, hsnd, _, _⟩ := hEnv.2.2 hes
    obtain ⟨_, ci0, _, _, hci0, _⟩ := hsnd s hmem hst
    have hcPos : 0 < ed.bag s.cinfo := by
      unfold LkDecodeEnvData.bag; generalize ed.slots = ss at hmem ⊢
      induction ss with
      | nil => cases hmem
      | cons x xs ih =>
        dsimp only [bagOfEnvSlots]
        rcases List.mem_cons.mp hmem with rfl | htl
        · rw [ite_eq_left hst]; unfold bagAdd bagSingle; simp only [↓reduceIte]; omega
        · by_cases hx : (x.state &&& 3#64) = 1#64
          · rw [ite_eq_left hx]; have := ih htl; unfold bagAdd; omega
          · rw [ite_eq_right hx]; exact ih htl
    have hci0' : LiveCInfoIn H' s.cinfo ci0 :=
      liveCInfoIn_mono_on hle (heapClosed_reach _ _)
        (TwoZoneReach.root (by unfold rcSupp bagAdd; omega)) hci0
    exact hAr s rv hmem hst (liveCInfoIn_func hwf' hci0' hci' ▸ hci0)

private theorem fb_exprMap_mem_mono {d : LkDecodeExprMapData} {p : BitVec 64}
    {HA HB : LkHeapMap} {extA extB : AllocMap}
    (hRaw : ∀ c, d.es ≠ 0#64 → extA d.es = some c → extB d.es = some c) {m : Mem 64}
    (h : d.mem (HA, extA) p m) : d.mem (HB, extB) p m := by
  unfold LkDecodeExprMapData.mem at h ⊢
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at h ⊢; exact h
  · rw [ite_eq_right hes] at h ⊢
    cases htok : d.tokEs with
    | none => simp only [htok] at h ⊢
    | some c => simp only [htok] at h ⊢; exact ⟨h.1, h.2.1, ⟨hRaw c hes h.2.2.1.1, h.2.2.1.2⟩,
        h.2.2.2⟩

private theorem fb_exprPset_mem_mono {d : LkDecodeExprPsetData} {p : BitVec 64}
    {HA HB : LkHeapMap} {extA extB : AllocMap}
    (hRaw : ∀ c, d.es ≠ 0#64 → extA d.es = some c → extB d.es = some c) {m : Mem 64}
    (h : d.mem (HA, extA) p m) : d.mem (HB, extB) p m := by
  unfold LkDecodeExprPsetData.mem at h ⊢
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at h ⊢; exact h
  · rw [ite_eq_right hes] at h ⊢
    cases htok : d.tokEs with
    | none => simp only [htok] at h ⊢
    | some c => simp only [htok] at h ⊢; exact ⟨h.1, h.2.1, ⟨hRaw c hes h.2.2.1.1, h.2.2.1.2⟩,
        h.2.2.2⟩

private theorem fb_td_mem_mono {td : LkDecodeTcStateData} {stRaw rt pool envRaw : BitVec 64}
    {HA HB : LkHeapMap} {extA extB : AllocMap}
    (hRaw : ∀ q c, (q = td.c0.es ∨ q = td.c1.es ∨ q = td.c2.es ∨ q = td.c3.es ∨
      q = td.c4.es ∨ q = td.s0.es ∨ q = td.s1.es) → q ≠ 0#64 → extA q = some c → extB q = some c)
    {m : Mem 64} (h : td.mem (HA, extA) stRaw rt pool envRaw m) :
    td.mem (HB, extB) stRaw rt pool envRaw m := by
  unfold LkDecodeTcStateData.mem at h ⊢
  have h0 := sep_mono (fun _ => fb_exprMap_mem_mono (HB := HB)
    (fun c hne hp => hRaw _ c (Or.inl rfl) hne hp)) (by fperm h)
  have h1 := sep_mono (fun _ => fb_exprMap_mem_mono (HB := HB)
    (fun c hne hp => hRaw _ c (Or.inr (Or.inl rfl)) hne hp)) (by fperm h0)
  have h2 := sep_mono (fun _ => fb_exprMap_mem_mono (HB := HB)
    (fun c hne hp => hRaw _ c (Or.inr (Or.inr (Or.inl rfl))) hne hp)) (by fperm h1)
  have h3 := sep_mono (fun _ => fb_exprMap_mem_mono (HB := HB)
    (fun c hne hp => hRaw _ c (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hne hp)) (by fperm h2)
  have h4 := sep_mono (fun _ => fb_exprMap_mem_mono (HB := HB)
    (fun c hne hp => hRaw _ c (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hne hp)) (by
      fperm h3)
  have h5 := sep_mono (fun _ => fb_exprPset_mem_mono (HB := HB)
    (fun c hne hp => hRaw _ c (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hne hp)) (by
      fperm h4)
  have h6 := sep_mono (fun _ => fb_exprPset_mem_mono (HB := HB)
    (fun c hne hp => hRaw _ c (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) hne hp)) (by
      fperm h5)
  fperm h6

private theorem fb_env_mem_mono {ed : LkDecodeEnvData} {envRaw : BitVec 64}
    {HA HB : LkHeapMap} {extA extB : AllocMap}
    (hRaw : ∀ c, ed.es ≠ 0#64 → extA ed.es = some c → extB ed.es = some c)
    {m : Mem 64} (h : ed.mem (HA, extA) envRaw m) : ed.mem (HB, extB) envRaw m := by
  unfold LkDecodeEnvData.mem at h ⊢
  by_cases hes : ed.es = 0#64
  · rw [ite_eq_left hes] at h ⊢; exact h
  · rw [ite_eq_right hes] at h ⊢
    cases htok : ed.tokEs with
    | none => simp only [htok] at h ⊢
    | some c => simp only [htok] at h ⊢; exact ⟨h.1, ⟨hRaw c hes h.2.1.1, h.2.1.2⟩, h.2.2⟩

private theorem fb_lctxChain_mono {H H' : LkHeapMap} {P : BitVec 64 → Prop}
    (hle : LkHeapLeOn P H H') (hcl : HeapClosed H P) {nodes : List (BitVec 64)} {lh : BitVec 64}
    (hch : LiveLctxChainMemSafe H nodes lh) (hP : lh = 1#64 ∨ P lh) :
    LiveLctxChainMemSafe H' nodes lh := by
  cases hch with
  | nil => exact .nil
  | cons hnot hc hent hrest =>
    have hpP : P lh := hP.resolve_left (fun h => by subst h; exact absurd hc.2.1 (by decide))
    exact liveLctxChainMemSafe_mono_on hle hcl hpP (.cons hnot hc hent hrest)

private theorem fb_cell64_mem_base {a v : BitVec 64} {m : Mem 64} (hm : cell64 a v m) : a ∈ m := by
  have h1 : m = (Int.toBytes 8 v.toInt).At a := hm.symm
  rw [h1, ExtHashMap.mem_iff_isSome_getElem?,
    get?_At _ _ _ (by rw [Int.toBytes_length]; decide)]
  simp [BitVec.sub_self, Int.toBytes_length]

private theorem fb_td_es_ext_some {rt stRaw pool envRaw : BitVec 64} {H : LkHeapMap}
    {ext : AllocMap} {td : LkDecodeTcStateData} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (td.mem (H, ext) stRaw rt pool envRaw ⋆ R) m)
    {p : BitVec 64} (hp : p = td.c0.es ∨ p = td.c1.es ∨ p = td.c2.es ∨ p = td.c3.es ∨
      p = td.c4.es ∨ p = td.s0.es ∨ p = td.s1.es) (hp0 : p ≠ 0#64) :
    ∃ cp, ext p = some cp := by
  obtain ⟨mT, _, _, _, hTm, _⟩ := sep_iff.mp hm
  have hMapE : ∀ {d : LkDecodeExprMapData} {mp : BitVec 64} {Rx : Mem 64 → Prop},
      (d.mem (H, ext) mp ⋆ Rx) mT → d.es ≠ 0#64 → ∃ cp, ext d.es = some cp := by
    intro d mp Rx hmD hne
    obtain ⟨mD, _, _, _, hDm, _⟩ := sep_iff.mp hmD
    unfold LkDecodeExprMapData.mem at hDm; rw [ite_eq_right hne] at hDm
    cases htk : d.tokEs with
    | none => simp [htk] at hDm
    | some cp => simp [htk] at hDm; exact ⟨cp, hDm.2.2.1.1⟩
  have hPsetE : ∀ {d : LkDecodeExprPsetData} {mp : BitVec 64} {Rx : Mem 64 → Prop},
      (d.mem (H, ext) mp ⋆ Rx) mT → d.es ≠ 0#64 → ∃ cp, ext d.es = some cp := by
    intro d mp Rx hmD hne
    obtain ⟨mD, _, _, _, hDm, _⟩ := sep_iff.mp hmD
    unfold LkDecodeExprPsetData.mem at hDm; rw [ite_eq_right hne] at hDm
    cases htk : d.tokEs with
    | none => simp [htk] at hDm
    | some cp => simp [htk] at hDm; exact ⟨cp, hDm.2.2.1.1⟩
  unfold LkDecodeTcStateData.mem at hTm
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hMapE (by fperm hTm) hp0
  · exact hMapE (by fperm hTm) hp0
  · exact hMapE (by fperm hTm) hp0
  · exact hMapE (by fperm hTm) hp0
  · exact hMapE (by fperm hTm) hp0
  · exact hPsetE (by fperm hTm) hp0
  · exact hPsetE (by fperm hTm) hp0

/-- Internal parameterized `lk_sf_v2_alloc_tc` stepper shared by both `c1`..`c3` and `c0`..`c4`
cache-clean specs. -/
private theorem fb_allocTc_clean_step_core {Γ : Env} {SClr : Spec [i64] []}
    {ClP : LkHeapMap → LkDecodeTcStateData → Prop}
    {st rt pool envRaw stRaw lh ln : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    {P : LkHeapMap → LkDecodeTcStateData → Prop}
    (hAlloc : Γ.Has "lk_sf_v2_alloc_tc"
      (UnivV2SimpleIndSafeBase.lkSfV2AllocTcSpec
        (Wp.lkSfSyncCtxEnvSpec SClr) c0MheapMallocSpec
        sfTcInitSpec lkIncSpec))
    (hClrLift : ∀ (Q' : Post []),
      (∀ (H' : LkHeapMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) H H' →
        v2TcCacheBufs td' = v2TcCacheBufs td → td'.ngIdx = td.ngIdx → td'.envVer = td.envVer →
        ClP H' td' →
        sfSafeTcInv (H', ext) stRaw envRaw td' ∧
        v2HeapInv H' (bagAdd td'.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) ∧
        LkExtFramed ext (td'.mem (H', ext) stRaw rt pool envRaw ⋆
          (ed.mem (H, ext) envRaw ⋆ v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
         td'.mem (H', ext) stRaw rt pool envRaw ⋆
         (ed.mem (H, ext) envRaw ⋆ v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) m' →
        Q' () m') →
      SClr (stRaw, ()) m Q' (fun _ _ _ _ => False))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln 0#32 H ext ed td lctxN rest F m)
    (hReady : td.envVer ≠ lkTcEnvVerTag envRaw ed.ver ∨ P H td)
    (hPcl : ∀ (H1 : LkHeapMap) (td1 : LkDecodeTcStateData) (v : BitVec 64),
      ClP H1 td1 → P H1 { td1 with envVer := v })
    (hPmono : ∀ (H1 H2 : LkHeapMap) (td1 : LkDecodeTcStateData),
      sfSafeTcInv (H1, ext) stRaw envRaw td1 → LiveLctxChainMemSafe H1 lctxN lh → LkHeapWf H2 →
      LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) rest))))) H1 H2 → P H1 td1 → P H2 td1)
    (hOom : ∀ (H' : LkHeapMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
      v2IndTcPost st rt pool envRaw stRaw lh ln 0#64 0#32 H H' ext ext ed td' lctxN
        rest F m' → P H' td' → Q (0#64, ()) m')
    (hOk : ∀ (tcRaw : BitVec 64) (tcCap : Nat) (H' : LkHeapMap) (td' : LkDecodeTcStateData)
        (m' : Mem 64),
      let ext1 := AllocMap.insert ext tcRaw tcCap
      tcRaw ≠ 0#64 → tcRaw + 8#64 ≠ 0#64 → 120 ≤ tcCap → tcRaw.toNat + tcCap < 2 ^ 64 →
      ext tcRaw = none →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) H H' →
      sfSafeEnvInv (H', ext1) envRaw ed → sfSafeTcInv (H', ext1) stRaw envRaw td' →
      td'.envVer = lkTcEnvVerTag envRaw ed.ver → v2EnvRecArityOk (H', ext1) ed →
      td'.ngIdx.toNat ≤ 0xFFFFFFFF → LiveLctxChainMemSafe H' lctxN lh →
      P H' td' →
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
  have hSyncCont : ∀ (H1 : LkHeapMap) (td1 : LkDecodeTcStateData) (m1 : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) H H1 →
      v2TcCacheBufs td1 = v2TcCacheBufs td → td1.ngIdx.toNat ≤ 0xFFFFFFFF →
      td1.envVer = lkTcEnvVerTag envRaw ed.ver →
      sfSafeEnvInv (H1, ext) envRaw ed → sfSafeTcInv (H1, ext) stRaw envRaw td1 →
      v2EnvRecArityOk (H1, ext) ed →
      P H1 td1 →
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
    intro H1 td1 m1 hle1 hBuf1 hNg1 hVer1 hEnv1 hTc1 hAr1 hCok1 hInv1 hFr1 hm1
    have hLctx1 : LiveLctxChainMemSafe H1 lctxN lh :=
      fb_lctxChain_mono hle1 (heapClosed_reach _ _) hLctx
        (by by_cases h1 : lh = 1#64
            · exact Or.inl h1
            · right; refine TwoZoneReach.root ?_
              have h0 : lh ≠ 0#64 := by cases hLctx with | nil => decide | cons _ hc _ _ =>
                exact hc.1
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
        hSplit1, hFr1S, by unfold v2IndTcSliceMem; fperm hm2⟩ hCok1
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
        fb_envRecArityOk_mono (R := bagAdd td1.bag (bagAdd (v2BagOfOptPtr lh) rest)) hEnv1 hAr1
          hInv4.1.1 (hleIncAll.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega)
      have hLctx4 : LiveLctxChainMemSafe (H1.incAtN lh 1) lctxN lh :=
        fb_lctxChain_mono hleIncAll (heapClosed_reach _ _) hLctx1
          (by by_cases h1 : lh = 1#64
              · exact Or.inl h1
              · right; refine TwoZoneReach.root ?_
                have h0 : lh ≠ 0#64 := by cases hLctx1 with | nil => decide | cons _ hc _ _ =>
                  exact hc.1
                unfold rcSupp bagAdd v2BagOfOptPtr bagSingle; rw [ite_eq_right h0]
                simp only [↓reduceIte]; omega)
      have hCok4 : P (H1.incAtN lh 1) td1 :=
        hPmono H1 (H1.incAtN lh 1) td1 hTc1 hLctx1 hInv4.1.1 hleIncAll hCok1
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
        by_cases hqt : q = tcRaw
        · subst hqt
          exact sep_mem_of_left (P := cell64 q stRaw)
            (by unfold sfTcMem at hmx; fperm hmx) fun _ => fb_cell64_mem_base
        · simp only [ext1, AllocMap.insert, hqt, ↓reduceIte] at hqc
          have hTdNeTc : ∀ p, (p = td1.c0.es ∨ p = td1.c1.es ∨ p = td1.c2.es ∨ p = td1.c3.es ∨
              p = td1.c4.es ∨ p = td1.s0.es ∨ p = td1.s1.es) → p ≠ 0#64 → p ≠ tcRaw := by
            intro p hp hp0 heq
            obtain ⟨cp, hcp⟩ := fb_td_es_ext_some (by fperm hm1) hp hp0
            rw [heq, hextNone] at hcp; cases hcp
          have hEnvNeTc : ed.es ≠ 0#64 → ed.es ≠ tcRaw := fun hne heq => by
            obtain ⟨mE, _, _, _, hEm, _⟩ := sep_iff.mp (by fperm hm1 :
              (ed.mem (H1, ext) envRaw ⋆ _) m1)
            unfold LkDecodeEnvData.mem at hEm; rw [ite_eq_right hne] at hEm
            cases htk : ed.tokEs with
            | none => simp [htk] at hEm
            | some cp =>
              simp [htk] at hEm; have h1 := hEm.2.1.1; dsimp only at h1; rw [heq, hextNone] at h1
              cases h1
          have hTdBack := sep_mono (fun _ => fb_td_mem_mono (HA := H1.incAtN lh 1) (HB := H1)
            (extA := ext1) (extB := ext) (fun p cp hp hp0 h1 => by
              have hpne := hTdNeTc p hp hp0; simpa [ext1, AllocMap.insert, hpne] using h1))
            (by fperm hmx)
          have hEnvBack := sep_mono (fun _ => fb_env_mem_mono (HA := H1.incAtN lh 1) (HB := H1)
            (extA := ext1) (extB := ext) (fun cp hne h1 => by
              have hpne := hEnvNeTc hne; simpa [ext1, AllocMap.insert, hpne] using h1))
            (by fperm hTdBack)
          have hSl : (v2IndTcSliceMem st rt pool envRaw stRaw lh ln 0#32 H1 ext ed td1 F ⋆
              (sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
                 0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
               region (tcRaw + 120#64) (tcCap - 120))) mx := by
            unfold v2IndTcSliceMem; fperm hEnvBack
          obtain ⟨mS, _, hu, _, hmS, _⟩ := sep_iff.mp hSl
          rw [← hu, ExtHashMap.union_eq,
            ExtHashMap.mem_union_iff]; exact Or.inl (hFr1S q c hqc mS hmS)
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
        have h1 := sep_mono
          (fun _ => fb_td_mem_mono (HB := H1.incAtN lh 1) (fun p cp _ _ hp => hRawMono p cp hp))
          (by fperm hm5a)
        have h2 := sep_mono
          (fun _ => fb_env_mem_mono (HB := H1.incAtN lh 1) (fun cp _ hp => hRawMono _ cp hp))
          (by fperm h1)
        fperm h2
      exact hOk tcRaw tcCap (H1.incAtN lh 1) td1 m5 htcNe htc8Ne hcap120 htcFit hextNone
        (lkHeapLeOn_reach_trans hle1 (hleInc.anti fun _ _ => trivial))
        hEnv4 hTc4 hVer1 hAr4 hNg1 hLctx4 hCok4 (hBagEq4 ▸ hInv4) hSplit4 hFr4 hMem5
  refine ⟨envRaw, td.envVer, ed.ver, Re, by rw [ite_eq_right hEnv.1]; exact hRe, ?_⟩
  dsimp only; rw [show lkSfMixEnvVer envRaw ed.ver = lkTcEnvVerTag envRaw ed.ver from rfl,
    ite_eq_right (fun h : envRaw ≠ envRaw => h rfl)]
  by_cases hv : td.envVer ≠ lkTcEnvVerTag envRaw ed.ver
  · rw [ite_eq_left hv]
    refine hClrLift _ fun H1 td1 m1 hle1 hBuf1 hNg1 _ hCl1 ⟨hTc1, hInv1, hFr1⟩ hm1 => ?_
    have hEnvM1 : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        td1.mem (H1, ext) stRaw rt pool envRaw ⋆ ed.mem (H1, ext) envRaw ⋆
        v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m1 := by
      have h1 := sep_mono (fun _ => fb_env_mem_mono (HA := H) (HB := H1) (fun _ _ hp => hp))
        (by fperm hm1)
      fperm h1
    have hEnv1 : sfSafeEnvInv (H1, ext) envRaw ed :=
      sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
        (lkDecodePreservesOn_of_heapLeOn
          (hle1.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega) (fun _ _ _ h => h)) hInv1.1.1
    have hAr1 : v2EnvRecArityOk (H1, ext) ed := fb_envRecArityOk_mono hEnv hAr hInv1.1.1 hle1
    refine ⟨td1.envVer, _, by unfold LkDecodeTcStateData.mem at hEnvM1; fperm hEnvM1,
      fun m2 hm2 => ?_⟩
    let td2 : LkDecodeTcStateData := { td1 with envVer := lkTcEnvVerTag envRaw ed.ver }
    have hFr2 : LkExtFramed ext (td2.mem (H1, ext) stRaw rt pool envRaw ⋆
        ed.mem (H1, ext) envRaw ⋆ v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) := by
      intro q c hq mx hmx
      have h1 : LkExtFramed ext (cell64 (stRaw + 208#64) td1.envVer ⋆
          (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
           lkNameGenMem (stRaw + 24#64) td1.ngPfx td1.ngIdx ⋆
           td1.c0.mem (H1, ext) (stRaw + 40#64) ⋆ td1.c1.mem (H1, ext) (stRaw + 64#64) ⋆
           td1.c2.mem (H1, ext) (stRaw + 88#64) ⋆ td1.c3.mem (H1, ext) (stRaw + 112#64) ⋆
           td1.c4.mem (H1, ext) (stRaw + 136#64) ⋆ td1.s0.mem (H1, ext) (stRaw + 160#64) ⋆
           td1.s1.mem (H1, ext) (stRaw + 184#64) ⋆ ed.mem (H1, ext) envRaw ⋆
           v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) := fun p cp hp m0 hm0 =>
        hFr1 p cp hp m0 (by
          have h0 := sep_mono (fun _ => fb_env_mem_mono (HA := H1) (HB := H) (fun _ _ h => h))
            (by fperm hm0)
          unfold LkDecodeTcStateData.mem; fperm h0)
      exact v2_extFramed_cell64_upd (v2 := lkTcEnvVerTag envRaw ed.ver) h1 q c hq mx
        (by unfold LkDecodeTcStateData.mem at hmx; dsimp only [td2] at hmx; fperm hmx)
    exact hSyncCont H1 td2 m2 hle1 hBuf1 (by rw [hNg1]; exact hNg) rfl hEnv1 hTc1 hAr1
      (hPcl H1 td1 (lkTcEnvVerTag envRaw ed.ver) hCl1) hInv1 hFr2
      (by unfold LkDecodeTcStateData.mem; dsimp only [td2]; fperm hm2)
  · rw [ite_eq_right hv]
    have hCok0 : P H td := hReady.resolve_left hv
    exact hSyncCont H td m (LkHeapLeOn.refl _ H) rfl hNg (Classical.not_not.mp hv) hEnv hTc hAr
      hCok0 hInv (fun q c hq mx hmx => hFr q c hq mx (by unfold v2IndTcSliceMem; fperm hmx))
      (by unfold v2IndTcSliceMem at hm; fperm hm)

/-- Generic all-5-cache-clean `lk_sf_v2_alloc_tc` stepper parameterized by any cache invariant `P`
satisfied by cleared `c0`..`c4` caches and preserved under heap extension. -/
theorem v2Obs_fb_allocTc_all5Clean_step_gen {Γ : Env} {st rt pool envRaw stRaw lh ln : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    {P : LkHeapMap → LkDecodeTcStateData → Prop}
    (hAlloc : Γ.Has "lk_sf_v2_alloc_tc"
      (UnivV2SimpleIndSafeBase.lkSfV2AllocTcSpec
        (Wp.lkSfSyncCtxEnvSpec v2ObsClearCachesAll5Spec) c0MheapMallocSpec
        sfTcInitSpec lkIncSpec))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln 0#32 H ext ed td lctxN rest F m)
    (hReady : td.envVer ≠ lkTcEnvVerTag envRaw ed.ver ∨ P H td)
    (hPcl : ∀ (H1 : LkHeapMap) (td1 : LkDecodeTcStateData),
      td1.ngPfx = td.ngPfx → LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H H1 →
      (∀ s ∈ td1.c0.slots, s.st = 0#32) → (∀ s ∈ td1.c1.slots, s.st = 0#32) →
      (∀ s ∈ td1.c2.slots, s.st = 0#32) → (∀ s ∈ td1.c3.slots, s.st = 0#32) →
      (∀ s ∈ td1.c4.slots, s.st = 0#32) → (∀ s ∈ td1.s0.slots, s.st = 0#64) →
      (∀ s ∈ td1.s1.slots, s.st = 0#64) → P H1 td1)
    (hPmono : ∀ (H1 H2 : LkHeapMap) (td1 : LkDecodeTcStateData),
      sfSafeTcInv (H1, ext) stRaw envRaw td1 → LiveLctxChainMemSafe H1 lctxN lh → LkHeapWf H2 →
      LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) rest))))) H1 H2 → P H1 td1 → P H2 td1)
    (hOom : ∀ (H' : LkHeapMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
      v2IndTcPost st rt pool envRaw stRaw lh ln 0#64 0#32 H H' ext ext ed td' lctxN
        rest F m' → P H' td' → Q (0#64, ()) m')
    (hOk : ∀ (tcRaw : BitVec 64) (tcCap : Nat) (H' : LkHeapMap) (td' : LkDecodeTcStateData)
        (m' : Mem 64),
      let ext1 := AllocMap.insert ext tcRaw tcCap
      tcRaw ≠ 0#64 → tcRaw + 8#64 ≠ 0#64 → 120 ≤ tcCap → tcRaw.toNat + tcCap < 2 ^ 64 →
      ext tcRaw = none →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) H H' →
      sfSafeEnvInv (H', ext1) envRaw ed → sfSafeTcInv (H', ext1) stRaw envRaw td' →
      td'.envVer = lkTcEnvVerTag envRaw ed.ver → v2EnvRecArityOk (H', ext1) ed →
      td'.ngIdx.toNat ≤ 0xFFFFFFFF → LiveLctxChainMemSafe H' lctxN lh →
      P H' td' →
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
      (st + 4912#64, envRaw, st + 168#64, 1#32, ()) m Q (fun _ _ _ _ => False) :=
  fb_allocTc_clean_step_core
    (ClP := fun H1 td1 => td1.ngPfx = td.ngPfx ∧
      LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H H1 ∧
      (∀ s ∈ td1.c0.slots, s.st = 0#32) ∧ (∀ s ∈ td1.c1.slots, s.st = 0#32) ∧
      (∀ s ∈ td1.c2.slots, s.st = 0#32) ∧ (∀ s ∈ td1.c3.slots, s.st = 0#32) ∧
      (∀ s ∈ td1.c4.slots, s.st = 0#32) ∧ (∀ s ∈ td1.s0.slots, s.st = 0#64) ∧
      (∀ s ∈ td1.s1.slots, s.st = 0#64))
    hAlloc
    (fun _ hQ => ⟨rt, pool, envRaw, H, ext, bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest), td,
      ed.mem (H, ext) envRaw ⋆ v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F,
      hPre.2.2.2.2.1, hPre.2.2.2.2.2.2.2.2.1,
      fun q c hq mx hmx => hPre.2.2.2.2.2.2.2.2.2.2.1 q c hq mx (by unfold v2IndTcSliceMem
                                                                    fperm hmx),
      by have hm := hPre.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm; fperm hm,
      fun H1 td1 m1 a b p c d e0 e1 e2 e3 e4 s0 s1 f g =>
        hQ H1 td1 m1 (a.anti fun _ => heapReach_mono_roots fun q hq => by
            dsimp only [rcSupp, bagAdd] at hq ⊢; omega) b c d
          ⟨p, a.anti fun _ => heapReach_mono_roots fun q hq => by
            dsimp only [rcSupp, bagAdd] at hq ⊢; omega, e0, e1, e2, e3, e4, s0, s1⟩ f g⟩)
    hPre hReady
    (fun H1 _ _ ⟨p, hleN, e0, e1, e2, e3, e4, s0, s1⟩ => hPcl H1 _ p hleN e0 e1 e2 e3 e4 s0 s1)
    hPmono hOom hOk

/-- Generic cache-clean `lk_sf_v2_alloc_tc` stepper parameterized by any cache invariant `P`
satisfied by cleared `c1`..`c3` caches and preserved under heap extension. -/
theorem v2Obs_fb_allocTc_clean_step_gen {Γ : Env} {st rt pool envRaw stRaw lh ln : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    {P : LkHeapMap → LkDecodeTcStateData → Prop}
    (hAlloc : Γ.Has "lk_sf_v2_alloc_tc"
      (UnivV2SimpleIndSafeBase.lkSfV2AllocTcSpec
        (Wp.lkSfSyncCtxEnvSpec v2ObsClearCachesCleanSpec) c0MheapMallocSpec
        sfTcInitSpec lkIncSpec))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln 0#32 H ext ed td lctxN rest F m)
    (hReady : td.envVer ≠ lkTcEnvVerTag envRaw ed.ver ∨ P H td)
    (hPcl : ∀ (H1 : LkHeapMap) (td1 : LkDecodeTcStateData),
      (∀ s ∈ td1.c1.slots, s.st = 0#32) → (∀ s ∈ td1.c2.slots, s.st = 0#32) →
      (∀ s ∈ td1.c3.slots, s.st = 0#32) → P H1 td1)
    (hPmono : ∀ (H1 H2 : LkHeapMap) (td1 : LkDecodeTcStateData),
      sfSafeTcInv (H1, ext) stRaw envRaw td1 → LiveLctxChainMemSafe H1 lctxN lh → LkHeapWf H2 →
      LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) rest))))) H1 H2 → P H1 td1 → P H2 td1)
    (hOom : ∀ (H' : LkHeapMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
      v2IndTcPost st rt pool envRaw stRaw lh ln 0#64 0#32 H H' ext ext ed td' lctxN
        rest F m' → (td'.envVer ≠ lkTcEnvVerTag envRaw ed.ver ∨ P H' td') → Q (0#64, ()) m')
    (hOk : ∀ (tcRaw : BitVec 64) (tcCap : Nat) (H' : LkHeapMap) (td' : LkDecodeTcStateData)
        (m' : Mem 64),
      let ext1 := AllocMap.insert ext tcRaw tcCap
      tcRaw ≠ 0#64 → tcRaw + 8#64 ≠ 0#64 → 120 ≤ tcCap → tcRaw.toNat + tcCap < 2 ^ 64 →
      ext tcRaw = none →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) H H' →
      sfSafeEnvInv (H', ext1) envRaw ed → sfSafeTcInv (H', ext1) stRaw envRaw td' →
      td'.envVer = lkTcEnvVerTag envRaw ed.ver → v2EnvRecArityOk (H', ext1) ed →
      td'.ngIdx.toNat ≤ 0xFFFFFFFF → LiveLctxChainMemSafe H' lctxN lh →
      P H' td' →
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
      (st + 4912#64, envRaw, st + 168#64, 1#32, ()) m Q (fun _ _ _ _ => False) :=
  fb_allocTc_clean_step_core
    (ClP := fun _ td1 =>
      (∀ s ∈ td1.c1.slots, s.st = 0#32) ∧ (∀ s ∈ td1.c2.slots, s.st = 0#32) ∧
      (∀ s ∈ td1.c3.slots, s.st = 0#32))
    hAlloc
    (fun _ hQ => ⟨rt, pool, envRaw, H, ext, bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest), td,
      ed.mem (H, ext) envRaw ⋆ v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F,
      hPre.2.2.2.2.1, hPre.2.2.2.2.2.2.2.2.1,
      fun q c hq mx hmx => hPre.2.2.2.2.2.2.2.2.2.2.1 q c hq mx (by unfold v2IndTcSliceMem
                                                                    fperm hmx),
      by have hm := hPre.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm; fperm hm,
      fun H1 td1 m1 a b c d e1 e2 e3 f g => hQ H1 td1 m1 a b c d ⟨e1, e2, e3⟩ f g⟩)
    hPre hReady (fun H1 _ _ ⟨e1, e2, e3⟩ => hPcl H1 _ e1 e2 e3) hPmono
    (fun H' td' m' hp hc => hOom H' td' m' hp (Or.inr hc)) hOk

/-- Cache-clean `lk_sf_v2_alloc_tc` stepper: turns `v2ObsTcCachesReady H envRaw ed lctxN td` into
`v2ObsTcCachesOk H' ed lctxN td'` on non-null `tcRaw` (and preserves `v2ObsTcCachesReady` on
OOM)! -/
theorem v2Obs_fb_allocTc_clean_step {Γ : Env} {st rt pool envRaw stRaw lh ln : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hAlloc : Γ.Has "lk_sf_v2_alloc_tc"
      (UnivV2SimpleIndSafeBase.lkSfV2AllocTcSpec
        (Wp.lkSfSyncCtxEnvSpec v2ObsClearCachesCleanSpec) c0MheapMallocSpec
        sfTcInitSpec lkIncSpec))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln 0#32 H ext ed td lctxN rest F m)
    (hReady : v2ObsTcCachesReady H envRaw ed lctxN td)
    (hOom : ∀ (H' : LkHeapMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
      v2IndTcPost st rt pool envRaw stRaw lh ln 0#64 0#32 H H' ext ext ed td' lctxN
        rest F m' → v2ObsTcCachesReady H' envRaw ed lctxN td' → Q (0#64, ()) m')
    (hOk : ∀ (tcRaw : BitVec 64) (tcCap : Nat) (H' : LkHeapMap) (td' : LkDecodeTcStateData)
        (m' : Mem 64),
      let ext1 := AllocMap.insert ext tcRaw tcCap
      tcRaw ≠ 0#64 → tcRaw + 8#64 ≠ 0#64 → 120 ≤ tcCap → tcRaw.toNat + tcCap < 2 ^ 64 →
      ext tcRaw = none →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) H H' →
      sfSafeEnvInv (H', ext1) envRaw ed → sfSafeTcInv (H', ext1) stRaw envRaw td' →
      td'.envVer = lkTcEnvVerTag envRaw ed.ver → v2EnvRecArityOk (H', ext1) ed →
      td'.ngIdx.toNat ≤ 0xFFFFFFFF → LiveLctxChainMemSafe H' lctxN lh →
      v2ObsTcCachesOk H' ed lctxN td' →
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
      (st + 4912#64, envRaw, st + 168#64, 1#32, ()) m Q (fun _ _ _ _ => False) :=
  v2Obs_fb_allocTc_clean_step_gen (P := fun H' td' => v2ObsTcCachesOk H' ed lctxN td') hAlloc hPre
    hReady (fun _ _ hc1 hc2 hc3 => v2Obs_tcCachesOk_of_cleared hc1 hc2 hc3)
    (fun _ _ _ hTc hLc hWf hle hCok => v2Obs_tcCachesOk_mono hTc hLc hWf hle hCok) hOom hOk

/-- Generic cache-preserving `lk_sf_v2_free_tc` stepper parameterized by any heap-monotone cache
invariant `P`. -/
theorem v2Obs_fb_freeTc_post_step_gen {Γ : Env} {st rt pool envRaw stRaw tcRaw lh ln : BitVec 64}
    {lh' ln' lp' : BitVec 64} {ds' er' : BitVec 32} {lps' rd' mrd' fuel' : BitVec 64}
    {err' pad' : BitVec 32} {de1' de2' dnm' hooks' nms' r : BitVec 64} {tcCap : Nat}
    {H0 H1 H2 : LkHeapMap} {ext0 ext1 ext2 : AllocMap} {ed : LkDecodeEnvData}
    {td2 : LkDecodeTcStateData} {lctxN : List (BitVec 64)} {rest : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    {P : LkHeapMap → LkDecodeTcStateData → Prop}
    (hFree : Γ.Has "lk_sf_v2_free_tc" (lkSfFreeTcSpec v2TcDestroySpec c0MheapFreeSpec))
    (htcNe : tcRaw ≠ 0#64) (hcap120 : 120 ≤ tcCap) (htcFit : tcRaw.toNat + tcCap < 2 ^ 64)
    (hext0None : ext0 tcRaw = none) (hExt1Eq : ext1 = AllocMap.insert ext0 tcRaw tcCap)
    (hle01 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))))
      H0 H1)
    (hPres12 : LkDecodePreservesReach (H1, ext1) (H2, ext2)
      (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
      (fun q => q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
        ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F mF → q ∈ mF))
    (hSplit2 : v2ExtFramedSplit ext2 tcRaw stRaw envRaw ed td2
      (v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F))
    (hEnv2 : sfSafeEnvInv (H2, ext2) envRaw ed) (hTc2 : sfSafeTcInv (H2, ext2) stRaw envRaw td2)
    (hAr2 : v2EnvRecArityOk (H2, ext2) ed) (hNg2 : td2.ngIdx.toNat ≤ 0xFFFFFFFF)
    (hLctx0 : LiveLctxChainMemSafe H0 lctxN lh)
    (hCok2 : P H2 td2)
    (hPmono : ∀ (H3 : LkHeapMap), LiveLctxChainMemSafe H2 lctxN lh → LkHeapWf H3 →
      LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd td2.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr r) rest)))))) H2 H3 →
      P H2 td2 → P H3 td2)
    (hInv2 : v2HeapInv H2 (bagAdd (v2BagOfOptPtr r) (bagAdd (v2BagOfTcTmp lh' de1' de2' dnm')
      (bagAdd td2.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))))))
    (hFr2 : LkExtFramed ext2
      (sfTcMem tcRaw stRaw lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad'
         de1' de2' dnm' hooks' nms' ⋆
       td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ ed.mem (H2, ext2) envRaw ⋆
       region (tcRaw + 120#64) (tcCap - 120) ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F))
    (hm : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆
       sfTcMem tcRaw stRaw lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad'
         de1' de2' dnm' hooks' nms' ⋆
       td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ ed.mem (H2, ext2) envRaw ⋆
       region (tcRaw + 120#64) (tcCap - 120) ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m)
    (hQ : ∀ (H3 : LkHeapMap) (m3 : Mem 64),
      LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr r)
        (bagAdd td2.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))))) H2 H3 →
      v2IndTcPost st rt pool envRaw stRaw lh ln r 0#32 H0 H3 ext0 (AllocMap.erase ext2 tcRaw)
        ed td2 lctxN rest F m3 →
      P H3 td2 → Q () m3) :
    Γ "lk_sf_v2_free_tc" [i64] [] (tcRaw, ()) m Q (fun _ _ _ _ => False) := by
  refine hFree (tcRaw, ()) m Q _ ?_
  dsimp only [lkSfFreeTcSpec]; rw [ite_eq_right htcNe]
  refine ⟨stRaw, rt, _, by unfold sfTcMem LkDecodeTcStateData.mem at hm; fperm hm, ?_⟩
  let R2 := bagAdd (v2BagOfOptPtr r)
    (bagAdd td2.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))
  have hBagSwap : bagAdd (v2BagOfOptPtr r) (bagAdd (v2BagOfTcTmp lh' de1' de2' dnm')
      (bagAdd td2.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) =
      bagAdd (v2BagOfTcTmp lh' de1' de2' dnm') R2 := by
    funext q; unfold R2 bagAdd; omega
  have hFrD : LkExtFramed ext2
      (sfTcMem tcRaw stRaw lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad'
         de1' de2' dnm' hooks' nms' ⋆ cell64 stRaw rt ⋆
       (cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
        lkNameGenMem (stRaw + 24#64) td2.ngPfx td2.ngIdx ⋆
        td2.c0.mem (H2, ext2) (stRaw + 40#64) ⋆ td2.c1.mem (H2, ext2) (stRaw + 64#64) ⋆
        td2.c2.mem (H2, ext2) (stRaw + 88#64) ⋆ td2.c3.mem (H2, ext2) (stRaw + 112#64) ⋆
        td2.c4.mem (H2, ext2) (stRaw + 136#64) ⋆ td2.s0.mem (H2, ext2) (stRaw + 160#64) ⋆
        td2.s1.mem (H2, ext2) (stRaw + 184#64) ⋆ cell64 (stRaw + 208#64) td2.envVer ⋆
        ed.mem (H2, ext2) envRaw ⋆ region (tcRaw + 120#64) (tcCap - 120) ⋆
        v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) :=
    fun q c hq mx hmx => hFr2 q c hq mx (by unfold LkDecodeTcStateData.mem; fperm hmx)
  refine ⟨rt, stRaw, lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
    de1', de2', dnm', hooks', nms', H2, ext2, R2, _, hBagSwap ▸ hInv2, hFrD,
    by unfold LkDecodeTcStateData.mem at hm; fperm hm, fun H3 m3 hle23 _ hInv3 hm3 => ?_⟩
  have hExt2Tc : ext2 tcRaw = some tcCap :=
    (hPres12.1.2 tcRaw tcCap tcCap (Or.inl rfl)
      ⟨by rw [hExt1Eq]; exact AllocMap.insert_self ext0 tcRaw tcCap, htcNe, Nat.le_refl _,
       by omega, htcFit⟩).1
  have hReg1 := sf_tc_to_region120 (by unfold LkDecodeTcStateData.mem; fperm hm3 :
    (sfTcMem tcRaw stRaw 1#64 0#64 lp' ds' er' 0#64 rd' mrd' fuel' 0#32 pad'
      0#64 0#64 0#64 0#64 nms' ⋆
     (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext2 ⋆
      td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ ed.mem (H2, ext2) envRaw ⋆
      region (tcRaw + 120#64) (tcCap - 120) ⋆
      v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) m3)
  have hReg2 : ((region tcRaw 120 ⋆ region (tcRaw + 120#64) (tcCap - 120)) ⋆
      (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext2 ⋆
       td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ ed.mem (H2, ext2) envRaw ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) m3 := by fperm hReg1
  rw [region_merge_eq (n := tcCap) (by omega) (by omega)] at hReg2
  let ext3 := AllocMap.erase ext2 tcRaw
  have hSplit3 : v2ExtFramedSplit ext3 0#64 stRaw envRaw ed td2
      (v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) := by
    intro q c hq
    by_cases hqt : q = tcRaw
    · subst hqt; simp [ext3] at hq
    · simp only [ext3, AllocMap.erase, hqt, ↓reduceIte] at hq
      rcases hSplit2 q c hq with ⟨_, hEq⟩ | h2 | h3 | h4 | h5 | h6
      · exact absurd hEq hqt
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))
  have hRawErase : ∀ q c, q ≠ tcRaw → ext2 q = some c → ext3 q = some c := fun q c hq he => by
    simp [ext3, hq, he]
  have hTdNeTc : ∀ q, (q = td2.c0.es ∨ q = td2.c1.es ∨ q = td2.c2.es ∨ q = td2.c3.es ∨
      q = td2.c4.es ∨ q = td2.s0.es ∨ q = td2.s1.es) → q ≠ 0#64 → q ≠ tcRaw := fun q hq hq0 heq =>
        by
    have hqBuf : ∃ c, v2TcCacheBufs td2 q = some c := by
      have hmT : ∃ Rx, (td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ Rx) m := ⟨_, by fperm hm⟩
      obtain ⟨_, hmT⟩ := hmT
      obtain ⟨mT, _, _, _, hTm, _⟩ := sep_iff.mp hmT
      have hM : ∀ {d : LkDecodeExprMapData} {mp : BitVec 64} {Rx : Mem 64 → Prop},
          (d.mem (H2, ext2) mp ⋆ Rx) mT → d.es ≠ 0#64 → ∃ cp, d.tokEs = some cp := by
        intro d mp Rx hmD hne
        obtain ⟨mD, _, _, _, hDm, _⟩ := sep_iff.mp hmD
        unfold LkDecodeExprMapData.mem at hDm; rw [ite_eq_right hne] at hDm
        cases htk : d.tokEs with
        | none => simp [htk] at hDm
        | some cp => exact ⟨cp, rfl⟩
      have hP : ∀ {d : LkDecodeExprPsetData} {mp : BitVec 64} {Rx : Mem 64 → Prop},
          (d.mem (H2, ext2) mp ⋆ Rx) mT → d.es ≠ 0#64 → ∃ cp, d.tokEs = some cp := by
        intro d mp Rx hmD hne
        obtain ⟨mD, _, _, _, hDm, _⟩ := sep_iff.mp hmD
        unfold LkDecodeExprPsetData.mem at hDm; rw [ite_eq_right hne] at hDm
        cases htk : d.tokEs with
        | none => simp [htk] at hDm
        | some cp => exact ⟨cp, rfl⟩
      have hIns : ∀ (a : AllocMap) (es : BitVec 64) (tok : Option Nat),
          (∃ cp, a q = some cp) ∨ (es = q ∧ ∃ cp, tok = some cp) →
          q ≠ 0#64 →
          ∃ cp, (if es = 0#64 then a else
            (match tok with | some k => AllocMap.insert a es k | none => a)) q = some cp := by
        intro a es tok h hqne
        by_cases hes : es = 0#64
        · rw [ite_eq_left hes]
          rcases h with h1 | ⟨rfl, _⟩; exact h1; exact absurd hes hqne
        · rw [ite_eq_right hes]
          cases htk : tok with
          | none =>
            rcases h with h1 | ⟨_, cp, hc⟩; exact h1; rw [htk] at hc; cases hc
          | some k =>
            by_cases hqe : q = es
            · subst hqe; exact ⟨k, AllocMap.insert_self a q k⟩
            · simp only [AllocMap.insert, hqe, ↓reduceIte]
              rcases h with h1 | ⟨rfl, _⟩; exact h1; exact absurd rfl hqe
      unfold LkDecodeTcStateData.mem at hTm; unfold v2TcCacheBufs
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨cp, hcp⟩ := hM (by fperm hTm) hq0
        exact hIns _ _ _ (Or.inl (hIns _ _ _ (Or.inl (hIns _ _ _ (Or.inl (hIns _ _ _ (Or.inl
          (hIns _ _ _ (Or.inl (hIns _ _ _ (Or.inl (hIns _ _ _ (Or.inr ⟨rfl, cp, hcp⟩) hq0)) hq0))
            hq0)) hq0)) hq0)) hq0)) hq0
      · obtain ⟨cp, hcp⟩ := hM (by fperm hTm) hq0
        exact hIns _ _ _ (Or.inl (hIns _ _ _ (Or.inl (hIns _ _ _ (Or.inl (hIns _ _ _ (Or.inl
          (hIns _ _ _ (Or.inl (hIns _ _ _ (Or.inr ⟨rfl, cp, hcp⟩) hq0)) hq0)) hq0)) hq0)) hq0)) hq0
      · obtain ⟨cp, hcp⟩ := hM (by fperm hTm) hq0
        exact hIns _ _ _ (Or.inl (hIns _ _ _ (Or.inl (hIns _ _ _ (Or.inl (hIns _ _ _ (Or.inl
          (hIns _ _ _ (Or.inr ⟨rfl, cp, hcp⟩) hq0)) hq0)) hq0)) hq0)) hq0
      · obtain ⟨cp, hcp⟩ := hM (by fperm hTm) hq0
        exact hIns _ _ _ (Or.inl (hIns _ _ _ (Or.inl (hIns _ _ _ (Or.inl (hIns _ _ _
          (Or.inr ⟨rfl, cp, hcp⟩) hq0)) hq0)) hq0)) hq0
      · obtain ⟨cp, hcp⟩ := hM (by fperm hTm) hq0
        exact hIns _ _ _ (Or.inl (hIns _ _ _ (Or.inl (hIns _ _ _ (Or.inr ⟨rfl, cp, hcp⟩) hq0)) hq0))
          hq0
      · obtain ⟨cp, hcp⟩ := hP (by fperm hTm) hq0
        exact hIns _ _ _ (Or.inl (hIns _ _ _ (Or.inr ⟨rfl, cp, hcp⟩) hq0)) hq0
      · obtain ⟨cp, hcp⟩ := hP (by fperm hTm) hq0
        exact hIns _ _ _ (Or.inr ⟨rfl, cp, hcp⟩) hq0
    obtain ⟨c, hc⟩ := hqBuf
    obtain ⟨mTc, mTdR, _, hd1, hmTc, hmTdR⟩ := sep_iff.mp (by fperm hm :
      (sfTcMem tcRaw stRaw lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad'
        de1' de2' dnm' hooks' nms' ⋆ (td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ _)) m)
    obtain ⟨mTd, _, hu2, _, hmTd, _⟩ := sep_iff.mp hmTdR
    have hInTc : q ∈ mTc := by
      rw [heq]; exact sep_mem_of_left (by unfold sfTcMem at hmTc; fperm hmTc)
        fun _ => fb_cell64_mem_base
    have hInTdR : q ∈ mTdR := by
      rw [← hu2, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
      exact Or.inl (v2_cacheBufs_mem_td hc hmTd)
    exact sep_disjoint_mem_ne (sep_iff.mpr ⟨mTc, mTdR, rfl, hd1, rfl, rfl⟩)
      (fun _ h => h ▸ hInTc) (fun _ h => h ▸ hInTdR) rfl
  have hEnvNeTc : ed.es ≠ 0#64 → ed.es ≠ tcRaw := fun hne heq => by
    obtain ⟨mTc, mER, _, hd1, hmTc, hmER⟩ := sep_iff.mp (by fperm hm :
      (sfTcMem tcRaw stRaw lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad'
        de1' de2' dnm' hooks' nms' ⋆ (ed.mem (H2, ext2) envRaw ⋆ _)) m)
    obtain ⟨mE, _, hu2, _, hmE, _⟩ := sep_iff.mp hmER
    have hInTc : ed.es ∈ mTc := by
      rw [heq]; exact sep_mem_of_left (by unfold sfTcMem at hmTc; fperm hmTc)
        fun _ => fb_cell64_mem_base
    have hInE : ed.es ∈ mE := by
      unfold LkDecodeEnvData.mem at hmE; rw [ite_eq_right hne] at hmE
      obtain ⟨hcapPos, _, _, _, _, htok, hslen, _⟩ := hEnv2.2.2 hne
      rw [htok] at hmE
      have hneSl : ed.slots ≠ [] := fun hnil => by rw [hnil] at hslen; simp at hslen; omega
      exact sep_mem_of_left (by fperm hmE.2.2 : (lkEnvSlots ed.es ed.slots ⋆ _) mE)
        fun _ hS => by
          cases hsl : ed.slots with
          | nil => exact absurd hsl hneSl
          | cons s ss =>
            rw [hsl] at hS; unfold lkEnvSlots LkEnvSlot.atPtr at hS
            exact sep_mem_of_left (by fperm hS : (cell64 ed.es s.name ⋆ _) _)
              fun _ => fb_cell64_mem_base
    have hInER : ed.es ∈ mER := by
      rw [← hu2, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl hInE
    exact sep_disjoint_mem_ne (sep_iff.mpr ⟨mTc, mER, rfl, hd1, rfl, rfl⟩)
      (fun _ h => h ▸ hInTc) (fun _ h => h ▸ hInER) rfl
  have hFr3 : LkExtFramed ext3 (td2.mem (H3, ext3) stRaw rt pool envRaw ⋆
      ed.mem (H3, ext3) envRaw ⋆ v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) :=
    v2ExtFramed_of_split hSplit3
  have hReg3 : (region tcRaw tcCap ⋆ LkTwoZoneExtInv rt H3 LkPersistMap.empty ext2 ⋆
      (td2.mem (H3, ext3) stRaw rt pool envRaw ⋆ ed.mem (H3, ext3) envRaw ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F)) m3 := by
    have h1 := sep_mono (fun _ => fb_td_mem_mono (HB := H3)
      (fun q c hq hq0 he => hRawErase q c (hTdNeTc q hq hq0) he)) (by fperm hReg2)
    have h2 := sep_mono (fun _ => fb_env_mem_mono (HB := H3)
      (fun c hne he => hRawErase _ c (hEnvNeTc hne) he)) (by fperm h1)
    fperm h2
  refine lkTwoZoneExt_free_buf htcNe (by omega) hExt2Tc hFr3 (by fperm hReg3) fun m4 hm4 => ?_
  have hle02 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))))
      H0 H2 := lkHeapLeOn_reach_trans hle01 hPres12.2
  have hle03 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))))
      H0 H3 := lkHeapLeOn_reach_trans hle02
    (hle23.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [R2, rcSupp, bagAdd] at hq ⊢; omega)
  have hPres03 : LkDecodePreservesReach (H0, ext0) (H3, ext3)
      (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
      (fun q => q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
        ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F mF → q ∈ mF) := by
    refine ⟨⟨fun p v hp hden =>
        lkDecodeDenNz_mono_on hle03 (heapClosed_reach _ _) (TwoZoneReach.root hp) hden,
      fun q sz tok hK hraw0 => ?_⟩, hle03⟩
    have hneTc : q ≠ tcRaw := fun heq => by
      subst heq; have h1 := hraw0.1; dsimp only at h1; rw [hext0None] at h1; cases h1
    have hraw1 : lkDecodeModel.rawLive (H1, ext1) q sz tok :=
      ⟨by rw [hExt1Eq]; simp [AllocMap.insert, hneTc]; exact hraw0.1, hraw0.2⟩
    have hraw2 := hPres12.1.2 q sz tok (Or.inr hK) hraw1
    exact ⟨hRawErase q tok hneTc hraw2.1, hraw2.2⟩
  have hEnv3 : sfSafeEnvInv (H3, ext3) envRaw ed :=
    sfSafeEnvInv_preserve (KeepRaw := fun q => q ≠ tcRaw) hEnv2
      (lkDecodePreservesOn_of_heapLeOn
        (hle23.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [R2, rcSupp, bagAdd] at hq ⊢; omega)
        (fun p c hne he => hRawErase p c hne he)) hInv3.1.1
  have hTc3 : sfSafeTcInv (H3, ext3) stRaw envRaw td2 :=
    sfSafeTcInv_preserve (KeepRaw := fun q => q ≠ tcRaw) hTc2
      (lkDecodePreservesOn_of_heapLeOn
        (hle23.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [R2, rcSupp, bagAdd] at hq ⊢; omega)
        (fun p c hne he => hRawErase p c hne he))
  have hAr3 : v2EnvRecArityOk (H3, ext3) ed :=
    fb_envRecArityOk_mono (R := bagAdd (v2BagOfOptPtr r) (bagAdd td2.bag
        (bagAdd (v2BagOfOptPtr lh) rest))) hEnv2 hAr2 hInv3.1.1
      (hle23.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [R2, rcSupp, bagAdd] at hq ⊢; omega)
  have hLctx2 : LiveLctxChainMemSafe H2 lctxN lh :=
    fb_lctxChain_mono hle02 (heapClosed_reach _ _) hLctx0
      (by by_cases h1 : lh = 1#64
          · exact Or.inl h1
          · right; refine TwoZoneReach.root ?_
            have h0 : lh ≠ 0#64 := by cases hLctx0 with | nil => decide | cons _ hc _ _ =>
              exact hc.1
            unfold rcSupp bagAdd v2BagOfOptPtr bagSingle; rw [ite_eq_right h0]
            simp only [↓reduceIte]; omega)
  have hLctx3 : LiveLctxChainMemSafe H3 lctxN lh :=
    fb_lctxChain_mono hle03 (heapClosed_reach _ _) hLctx0
      (by by_cases h1 : lh = 1#64
          · exact Or.inl h1
          · right; refine TwoZoneReach.root ?_
            have h0 : lh ≠ 0#64 := by cases hLctx0 with | nil => decide | cons _ hc _ _ =>
              exact hc.1
            unfold rcSupp bagAdd v2BagOfOptPtr bagSingle; rw [ite_eq_right h0]
            simp only [↓reduceIte]; omega)
  have hCok3 : P H3 td2 :=
    hPmono H3 hLctx2 hInv3.1.1
      (hle23.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [R2, rcSupp, bagAdd] at hq ⊢; omega) hCok2
  exact hQ H3 m4 hle23
    ⟨hPres03, hEnv3, hTc3, hAr3, hNg2, hLctx3, hInv3, hSplit3,
     fun q c hq mx hmx => hFr3 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
     by unfold v2IndTcSliceMem; fperm hm4⟩
    hCok3

/-- Cache-preserving `lk_sf_v2_free_tc` stepper: preserves `v2ObsTcCachesReady` across
`lk_sf_v2_free_tc` and produces `v2IndTcPost`! -/
theorem v2Obs_fb_freeTc_post_step {Γ : Env} {st rt pool envRaw stRaw tcRaw lh ln : BitVec 64}
    {lh' ln' lp' : BitVec 64} {ds' er' : BitVec 32} {lps' rd' mrd' fuel' : BitVec 64}
    {err' pad' : BitVec 32} {de1' de2' dnm' hooks' nms' r : BitVec 64} {tcCap : Nat}
    {H0 H1 H2 : LkHeapMap} {ext0 ext1 ext2 : AllocMap} {ed : LkDecodeEnvData}
    {td2 : LkDecodeTcStateData} {lctxN : List (BitVec 64)} {rest : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hFree : Γ.Has "lk_sf_v2_free_tc" (lkSfFreeTcSpec v2TcDestroySpec c0MheapFreeSpec))
    (htcNe : tcRaw ≠ 0#64) (hcap120 : 120 ≤ tcCap) (htcFit : tcRaw.toNat + tcCap < 2 ^ 64)
    (hext0None : ext0 tcRaw = none) (hExt1Eq : ext1 = AllocMap.insert ext0 tcRaw tcCap)
    (hle01 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))))
      H0 H1)
    (hPres12 : LkDecodePreservesReach (H1, ext1) (H2, ext2)
      (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
      (fun q => q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
        ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F mF → q ∈ mF))
    (hSplit2 : v2ExtFramedSplit ext2 tcRaw stRaw envRaw ed td2
      (v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F))
    (hEnv2 : sfSafeEnvInv (H2, ext2) envRaw ed) (hTc2 : sfSafeTcInv (H2, ext2) stRaw envRaw td2)
    (hAr2 : v2EnvRecArityOk (H2, ext2) ed) (hNg2 : td2.ngIdx.toNat ≤ 0xFFFFFFFF)
    (hLctx0 : LiveLctxChainMemSafe H0 lctxN lh)
    (hCok2 : v2ObsTcCachesOk H2 ed lctxN td2)
    (hInv2 : v2HeapInv H2 (bagAdd (v2BagOfOptPtr r) (bagAdd (v2BagOfTcTmp lh' de1' de2' dnm')
      (bagAdd td2.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))))))
    (hFr2 : LkExtFramed ext2
      (sfTcMem tcRaw stRaw lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad'
         de1' de2' dnm' hooks' nms' ⋆
       td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ ed.mem (H2, ext2) envRaw ⋆
       region (tcRaw + 120#64) (tcCap - 120) ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F))
    (hm : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆
       sfTcMem tcRaw stRaw lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad'
         de1' de2' dnm' hooks' nms' ⋆
       td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ ed.mem (H2, ext2) envRaw ⋆
       region (tcRaw + 120#64) (tcCap - 120) ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m)
    (hQ : ∀ (H3 : LkHeapMap) (m3 : Mem 64),
      LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr r)
        (bagAdd td2.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))))) H2 H3 →
      v2IndTcPost st rt pool envRaw stRaw lh ln r 0#32 H0 H3 ext0 (AllocMap.erase ext2 tcRaw)
        ed td2 lctxN rest F m3 →
      v2ObsTcCachesReady H3 envRaw ed lctxN td2 → Q () m3) :
    Γ "lk_sf_v2_free_tc" [i64] [] (tcRaw, ()) m Q (fun _ _ _ _ => False) :=
  v2Obs_fb_freeTc_post_step_gen (P := fun H' td' => v2ObsTcCachesOk H' ed lctxN td') hFree htcNe
    hcap120 htcFit hext0None hExt1Eq hle01 hPres12 hSplit2 hEnv2 hTc2 hAr2 hNg2 hLctx0 hCok2
    (fun _ hLc hWf hle hCok => v2Obs_tcCachesOk_mono hTc2 hLc hWf hle hCok) hInv2 hFr2 hm
    (fun H3 m3 hle hp hc => hQ H3 m3 hle hp (Or.inr hc))

end

#assert_std3 v2ObsWhnfCacheInert
#assert_std3 v2ObsTcWhnfOk
#assert_std3 v2ObsTcWhnfReady
#assert_std3 v2ObsExprNoLet
#assert_std3 v2ObsTcCachesNoLet
#assert_std3 v2ObsTcWhnfNoLetOk
#assert_std3 v2ObsTcWhnfNoLetReady
#assert_std3 v2Obs_exprNoLet_of_eqv
#assert_std3 v2Obs_exprNoLet_inst1_fvar
#assert_std3 v2Obs_tcCachesNoLet_of_cleared
#assert_std3 v2Obs_tcWhnfNoLetOk_of_cleared
#assert_std3 v2Obs_tcWhnfNoLetReady_to_whnfReady
#assert_std3 v2Obs_tcCachesNoLet_mono
#assert_std3 v2Obs_tcWhnfNoLetOk_mono
#assert_std3 v2Obs_tcWhnfNoLetReady_mono
#assert_std3 v2Obs_whnfCacheInert_to_inert
#assert_std3 v2Obs_eqv_whnfCacheInert
#assert_std3 v2Obs_tcCachesOk_to_whnfOk
#assert_std3 v2Obs_tcCachesReady_to_whnfReady
#assert_std3 v2Obs_tcWhnfOk_of_cleared
#assert_std3 v2Obs_tcWhnfOk_mono
#assert_std3 v2Obs_tcWhnfReady_mono
#assert_std3 v2ObsClearCachesCleanSpec
#assert_std3 v2ObsClearCachesAll5Spec
#assert_std3 v2Obs_clearCachesAll5_of_ext2
#assert_std3 v2Obs_clearCachesClean_of_ext2
#assert_std3 v2Obs_canon_has_allocTc_all5Clean
#assert_std3 v2Obs_canon_has_allocTc_clean
#assert_std3 v2ObsCsCachesOk
#assert_std3 v2Obs_tcCachesOk_to_cs
#assert_std3 v2Obs_csCachesOk_to_tc
#assert_std3 v2Obs_lctxAllCdecl_isLet0
#assert_std3 v2Obs_liveName_isNatOp0
#assert_std3 v2Obs_liveName_isQuotOp0
#assert_std3 v2Obs_lctxFindDeclFvar_ty
#assert_std3 v2Obs_fb_allocTc_all5Clean_step_gen
#assert_std3 v2Obs_fb_allocTc_clean_step_gen
#assert_std3 v2Obs_fb_allocTc_clean_step
#assert_std3 v2Obs_fb_freeTc_post_step_gen
#assert_std3 v2Obs_fb_freeTc_post_step

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeWhnfCore
