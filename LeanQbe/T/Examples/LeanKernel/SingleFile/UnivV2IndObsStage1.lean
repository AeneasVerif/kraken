/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsHeader
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` Compiled Stage 1 Observation Walk
(`SingleFile/UnivV2IndObsStage1`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`,
`0` `maxHeartbeats`, `0` new `structure`/`inductive`/`class`/`abbrev .*Hyp`) compiled observation
extraction for **Stage 1 (`lk_v2_ind_check_type`)** of `SimpleInductV2`:

1. **Cell, Level, Env-Table, & Telescope Helpers**:
   - `v2Obs_rd32_step`: deterministic `v2Rd32` stepping.
   - `v2Obs_twoZoneExt_level_norm_zero` & `v2Obs_twoZoneExt_level_is_never_zero`: exact
     `LkTwoZoneExtInv` bridges into `lkLevelNormalizesToZeroSpec` and `lkLevelIsNeverZeroSpec`.
   - `v2Obs_env_contains_aligned`: exact `lkSfEnvContainsLocalSpec` bridge from
     `V2IndObsEnvTableAligned` proving `r.1 = 0#32 → lkenv.find? nm = none`.
   - `v2Obs_teleWFCastB_append` & `v2Obs_teleWFCastB_pi_step`: extend `V2IndObsTeleWFCastB` via
     `TcCastMeta.metaCast.pi_inv` and `pi_inv_cod`.
2. **Compiled TC Wrapper Extraction (`v2Obs_tcExprWrap_extract` / `v2Obs_tcExprWrap_build`)**:
   - General `MR 130` `v2IndTcExprWrapSpec` + `MR 123` `V2IndObsTcFamily` extraction combinators
     driving `lk_v2_ind_tc_check`, `lk_v2_ind_tc_whnf`, and `lk_v2_ind_tc_ensure_sort` across ALL
     valuations `us` in `okInd` simultaneously via `v2ObsEnvAll`.
3. **Compiled Stage-1 Tail & Finish (`v2Obs_checkTypeTail_err`, `v2Obs_checkTypeFinish_ok`)**:
   - Domain-preservation & env-table helpers (`v2Obs_cell_dom_eq`, `v2Obs_array64_split_idx`,
     `v2Obs_extSplit_dom_eq`, `v2Obs_tcPre_of_heapStep_s1`, `v2Obs_envTableAligned_of_leOn`).
   - Exact `v2IndCheckTypeFinish` walk (`v2Obs_checkTypeFinish_ok`) producing BOTH
     `v2Stage1CheckOkCastB` and full Stage-3-ready `V2IndObsSt1` for `UnivV2IndObsStage1Walk`.
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "LeanQbe.T.Arm64" || s.startsWith "Kraken.AArch64" ||
    s.startsWith "LeanQbe.T.X86" || s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "architecture-specific import leaked into UnivV2IndObsStage1: {arch}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage1

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsData Core.ProofsTwoZone Core.ProofsCoreAlgName
open Core.ProofsCoreAlgLevel Core.ProofsCoreAlgLevel2
open Env.Spec Env.ProofsUpstreamBase Env.ProofsEnv Env.ProofsDeclCtors
open Env.QuotProofs Env.AddDeclProofs Env.InductiveCicBridge Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound (VLCtxDefEqCastB)
open TypeChecker.EngineProofs
open Kernel SimpleInductV2 Wp
open FullWpCanon FullWpL1Env2 FullWpL2Api FullWpL3Plain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivAddDeclIndWpBase
open UnivAlgLevelWpBase (lkTwoZoneExt_split_ro lkTwoZoneExt_level_is_never_zero)
open UnivTcCicRuntimeWpBase (lkHeapObjsMem_to_levelMemAt)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn LiveFootprint BorrowStepH FreshOwnedH
  liveFootprint_reach liveFootprint_mono_on liveExprIn_liveObjAtH)
open UnivTcDefEqStructWpBase (vLCtxFreshFVar trExprS_open_fvar lc_of_open_fvar)
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcFullCicBase (TcCastMeta TcInferPostCastB TrExprCohSub denVOfHC denVOfHC_mono_on
  lkExprLC LkExprLevelsBound lkExprLC_of_live_data_zero)
open UnivTcFullCicCastEnv (TrEnvCastB)
open UnivTcCicEnvWpBase (liveNameIn_to_upNameAt liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivMpzBoundLeBase (LkHeapStrictSub lkHeapReachPart lkHeapStrictSub_le heapReach_mono_le_sub
  heapReach_mono_leOn_sub lkNatPairCompat_of_liveHeapInv_sub)
open UnivMpzBoundLeCache (lkLiveHeapInv_of_sub)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivTcBudgetStepSoundBase UnivTcBudgetStepSoundTop
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundChecks
open UnivV2SimpleIndSoundTop
open UnivV2SimpleIndExtractTop
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeState
open UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeStOps
open UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeChecks1
open UnivV2SimpleIndSafeTop
open UnivV2IndObsBase UnivV2IndObsHeader

/-! ## 1. Cell, Level, Env-Table, & Telescope Extraction Helpers -/

public section

/-- Deterministic `v2Rd32` step: reading `a` when `(cell (t := i32) a v0 ⋆ F0) m` yields
`v = v0`. -/
theorem v2Obs_rd32_step {a : BitVec 64} {v0 : BitVec 32} {F0 : Mem 64 → Prop}
    {k1 k2 : BitVec 32 → Mem 64 → Prop} {m : Mem 64}
    (hm : (cell (t := i32) a v0 ⋆ F0) m) (h : v2Rd32 a k1 m)
    (himp : k1 v0 m → k2 v0 m) : v2Rd32 a k2 m := by
  obtain ⟨v, F, hmF, hk⟩ := h
  have hv : v = v0 := v2Obs_cell_eq_of_sep (t := i32) hmF hm (by decide) fun x y hxy => by
    have h1 := congrArg (scalarFromBytes i32) hxy
    rwa [scalarFromBytes_toBytes i32 rfl, scalarFromBytes_toBytes i32 rfl] at h1
  subst hv; exact ⟨v, F, hmF, himp hk⟩

/-- Exact `LkTwoZoneExtInv` bridge for `lk_level_normalizes_to_zero`:
returns `1#32` iff `u.isAlwaysZero = true`, `0#32` iff `false`, or `2#32` on OOM, preserving
`(LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)`. -/
theorem v2Obs_twoZoneExt_level_norm_zero {rt p : BitVec 64} {H : LkHeapMap} {u : LkLevel}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) (hu : LiveLevelIn H p u)
    (hQ : ∀ res m', (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' →
      (res = (if u.isAlwaysZero then 1#32 else 0#32) ∨ res = 2#32) → Q (res, ()) m') :
    lkLevelNormalizesToZeroSpec (rt, p, ()) m Q X := by
  obtain ⟨regs, live, addrs, mR, _, hdom, hwfO, hLift, hObjs, hRep⟩ := lkTwoZoneExt_split_ro hm
  exact ⟨LiveNatIn H, u, regs, live, mR, hLift,
    lkHeapObjsMem_to_levelMemAt hdom hwfO hObjs hu,
    fun res regs' m' hgeom hm' hres => hQ res m' (hRep regs' m' hgeom hm') hres⟩

/-- Exact `LkTwoZoneExtInv` bridge for `lk_level_is_never_zero`:
returns `1#32` iff `u.isNeverZero = true`, `0#32` iff `false`, or `2#32` on OOM, preserving
`(LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)`. -/
theorem v2Obs_twoZoneExt_level_is_never_zero {rt p : BitVec 64} {H : LkHeapMap} {u : LkLevel}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) (hu : LiveLevelIn H p u)
    (hQ : ∀ res m', (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' →
      (res = (if u.isNeverZero then 1#32 else 0#32) ∨ res = 2#32) → Q (res, ()) m') :
    lkLevelIsNeverZeroSpec (rt, p, ()) m Q X := by
  obtain ⟨regs, live, addrs, mR, _, hdom, hwfO, hLift, hObjs, hRep⟩ := lkTwoZoneExt_split_ro hm
  exact ⟨LiveNatIn H, u, regs, live, mR, hLift,
    lkHeapObjsMem_to_levelMemAt hdom hwfO hObjs hu,
    fun res regs' m' hgeom hm' hres => hQ res m' (hRep regs' m' hgeom hm') hres⟩

/-- Exact `lkSfEnvContainsLocalSpec` bridge from `sfSafeEnvInv` + `V2IndObsEnvTableAligned` +
`UpNameAt`: proves `m' = m ∧ (r.1 = 0#32 → lkenv.find? nm = none)`. -/
theorem v2Obs_env_contains_aligned {pool envRaw nmPtr : BitVec 64} {nm : LkName}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {lkenv : LkEnv}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hEnv : sfSafeEnvInv (H, ext) envRaw ed)
    (hm : (ed.mem (H, ext) envRaw ⋆ F) m)
    (hUp : UpNameAt m nmPtr nm)
    (hAl : V2IndObsEnvTableAligned m ed lkenv) :
    lkSfEnvContainsLocalSpec (pool, envRaw, nmPtr, ()) m
      (fun r m' => m' = m ∧ (r.1 = 0#32 → lkenv.find? nm = none))
      (fun _ _ _ _ => False) := by
  dsimp only [lkSfEnvContainsLocalSpec, TypeChecker.EngineWpState.lkCps, lkSfEnvFindLocalSpec]
  rw [ite_eq_right (not_or.mpr ⟨hEnv.1, hUp.ne_zero⟩)]
  obtain ⟨mE, mRest, hu, hd, hEm, _⟩ := sep_iff.mp hm
  unfold LkDecodeEnvData.mem at hEm
  unfold V2IndObsEnvTableAligned at hAl
  by_cases hes : ed.es = 0#64
  · rw [ite_eq_left hes] at hEm
    have hcap0 := (hEnv.2.1 hes).1
    have hlocF : ¬ (ed.cap ≠ 0#64 ∧ ed.es ≠ 0#64) := fun hc => hc.2 hes
    rw [ite_eq_right hlocF] at hAl
    have hM0 : (lkEnvFullMem envRaw 0#64 0#64 ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen ⋆
        Eq mRest) m := by
      have t := sep_iff.mpr ⟨mE, mRest, hu, hd, hEm.2.2, rfl⟩; rwa [hcap0] at t
    refine ⟨0#64, 0#64, _, by unfold lkEnvFullMem lkEnvStructMem at hM0; fperm hM0, ?_⟩
    rw [ite_eq_right (by decide : ¬ ((0#64 : BitVec 64) ≠ 0#64 ∧ (0#64 : BitVec 64) ≠ 0#64))]
    exact ⟨rfl, fun _ => hAl nm⟩
  · rw [ite_eq_right hes] at hEm
    obtain ⟨hcapPos, _, _, _, _, htok, _, _, _, _, _, _, _⟩ := hEnv.2.2 hes
    rw [htok] at hEm; rcases hEm with ⟨_, _, hMemE⟩
    have hcapNe : ed.cap ≠ 0#64 := fun h => by rw [h] at hcapPos; simp at hcapPos
    rw [ite_eq_left ⟨hcapNe, hes⟩] at hAl
    obtain ⟨kns, Rs, hpow, hclt, hsl, hSlots, hMeta, hIff⟩ := hAl
    have hAll := sep_iff.mpr ⟨mE, mRest, hu, hd, hMemE, rfl⟩
    refine ⟨ed.es, ed.cap, _, by unfold lkEnvFullMem lkEnvStructMem at hAll; fperm hAll, ?_⟩
    rw [ite_eq_left ⟨hcapNe, hes⟩]
    refine ⟨ed.slots, kns, nm, Rs, hpow, hclt, hsl, hSlots, hUp, hMeta, ?_⟩
    have hIffNm := hIff nm
    cases hfs : lkEnvFindSlot ed.slots kns nm.hash nm (ed.cap - 1#64)
        (nm.hash &&& (ed.cap - 1#64)) ed.cap.toNat with
    | none =>
      rw [hfs] at hIffNm
      refine ⟨rfl, fun _ => ?_⟩
      cases hf : lkenv.find? nm with
      | none => rfl
      | some _ => rw [hf] at hIffNm; exact False.elim (hIffNm.mpr rfl)
    | some j =>
      rw [hfs] at hIffNm
      refine ⟨rfl, fun h0 => ?_⟩
      by_cases hci : (ed.slots[j]!).cinfo ≠ 0#64
      · rw [ite_eq_left hci] at h0; cases h0
      · cases hf : lkenv.find? nm with
        | none => rfl
        | some _ => rw [hf] at hIffNm; exact False.elim (hci (hIffNm.mpr rfl))

/-- Append a single well-typed binder `A` onto the right end of `V2IndObsTeleWFCastB`. -/
theorem v2Obs_teleWFCastB_append {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat} :
    ∀ {Γ tele : List VExpr} {A : VExpr} {u : VLevel},
      V2IndObsTeleWFCastB InBound bud env oc U v Γ tele →
      InBound (u.eval v) →
      HasTypeCastB InBound bud env oc U v (tele.reverse ++ Γ) A (.sort u) →
      V2IndObsTeleWFCastB InBound bud env oc U v Γ (tele ++ [A])
  | _, [], _, _, _, hBu, hTy => ⟨⟨_, hBu, hTy⟩, trivial⟩
  | Γ, B :: rest, A, u, ⟨hB, hRest⟩, hBu, hTy => by
    refine ⟨hB, v2Obs_teleWFCastB_append hRest hBu ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using hTy

/-- One binder-peeling step on a `HasTypeCastB`-typed `.forallE A B` via `TcCastMeta.metaCast`:
extracts BOTH domain well-formedness (`InBound ∧ HasTypeCastB ... A (.sort uA)`) AND codomain
well-typedness (`InBound ∧ HasTypeCastB ... B (.sort uB)`). -/
theorem v2Obs_teleWFCastB_pi_step {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {A B T : VExpr}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hPi : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (.forallE A B) T) :
    (∃ uA, InBound (uA.eval v) ∧
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx A (.sort uA)) ∧
    (∃ uB, InBound (uB.eval v) ∧
      HasTypeCastB InBound bud env oc lps.length v (A :: Δ.toVCtx) B (.sort uB)) :=
  ⟨hmE.metaCast.pi_inv hPi, hmE.metaCast.pi_inv_cod hPi⟩

/-! ## 2. Stage-1 CastB Predicate & General TC-Wrapper Extraction -/

/-- Direct `HasTypeCastB` Stage-1 extraction predicate (exact analog of `v2Stage1CheckOk` using
`V2IndObsTeleWFCastB` before cast elimination). -/
@[expose] def v2Stage1CheckOkCastB (InBound : Nat → Prop) (budSub : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (lps : List LkName) (lkIt : LkInductiveType)
    (params indices : List VExpr) (resLvl : VLevel) (okInd : List Nat → Prop) : Prop :=
  (∃ us0, us0.length = lps.length ∧ okInd us0) ∧
  resLvl.WF lps.length ∧
  lkenv.find? lkIt.name = none ∧
  lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none ∧
  (lkNameToVName lkIt.name ≠ vNameQuot ∧ lkNameToVName lkIt.name ≠ vNameQuotMk) ∧
  ∀ us, us.length = lps.length → okInd us →
    let v := fun i => us.getD i 0
    InBound (resLvl.eval v) ∧
    V2IndObsTeleWFCastB InBound budSub env oc lps.length v [] params ∧
    V2IndObsTeleWFCastB InBound budSub env oc lps.length v params.reverse indices

/-- Lift `v2Stage1CheckOkCastB` to exact `UnivV2SimpleIndExtractTop.v2Stage1CheckOk` under a
cast-to-`HasTypeB` bridge on sorts. -/
theorem v2Stage1CheckOkCastB_to_checkOk {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {okInd : List Nat → Prop}
    (hCast : ∀ us, us.length = lps.length → okInd us →
      let v := fun i => us.getD i 0
      ∀ {Γ A u}, InBound (u.eval v) →
        HasTypeCastB InBound budSub env oc lps.length v Γ A (.sort u) →
        HasTypeB InBound budSub env lps.length v Γ A (.sort u))
    (h : v2Stage1CheckOkCastB InBound budSub env oc lkenv lps lkIt params indices resLvl okInd) :
    v2Stage1CheckOk InBound budSub env lkenv lps lkIt params indices resLvl okInd := by
  obtain ⟨hNe, hWf, hFr1, hFr2, hNoQ, hAll⟩ := h
  refine ⟨hNe, hWf, hFr1, hFr2, hNoQ, fun us hlen hok => ?_⟩
  obtain ⟨hBr, hP, hI⟩ := hAll us hlen hok
  exact ⟨hBr,
    v2IndObsTeleWFCastB_to_teleWFB (hCast us hlen hok) hP,
    v2IndObsTeleWFCastB_to_teleWFB (hCast us hlen hok) hI⟩

/-- General `MR 130` `v2IndTcExprWrapSpec` + `MR 123` `V2IndObsTcFamily` extraction theorem:
conjoins any compiled `lk_v2_ind_tc_{check,whnf,ensure_sort}` wrapper run with an arbitrary
`tcFn` postcondition `P_tc`, automatically closing all error paths (`tc = 0`, `r = 0`, `te ≠ 0`)
and delivering `P_tc r` on every non-null return `r ≠ 0#64`! -/
theorem v2Obs_tcExprWrap_extract {Γc : Env} {as : List Ty} {tcFn : Sym}
    {mkArgs : BitVec 64 → Tup Val as} {errFallback : BitVec 32} {st : BitVec 64}
    {m : Mem 64} {Q : Post [i64]} {P_tc : BitVec 64 → Prop}
    (hConj : v2ObsEnvConj Γc)
    (hTcStep : ∀ (tc : BitVec 64) (m1 : Mem 64), tc ≠ 0#64 →
      v2Call1 Γc tcFn as i64 (mkArgs tc) (fun r _ => r ≠ 0#64 → P_tc r) m1)
    (hWrap : v2IndTcExprWrapSpec Γc tcFn mkArgs errFallback st Q m) :
    v2IndTcExprWrapSpec Γc tcFn mkArgs errFallback st
      (fun r m' => Q r m' ∧ (r.1 ≠ 0#64 → P_tc r.1)) m := by
  unfold v2IndTcExprWrapSpec at hWrap ⊢
  refine v2Wr32_mono hWrap fun m0 h0 => ?_
  refine v2Rd64_mono h0 fun _ _ h1 => ?_
  refine v2Call1_mono h1 fun tc m1 h2 => ?_
  refine v2Obs_if_mono h2
    (fun _ h => v2Wr32_mono h fun _ hq => ⟨hq, fun hne => absurd rfl hne⟩)
    (fun htcNe h3 => ?_)
  refine v2Call1_mono (v2Obs_call1_conj hConj h3 (hTcStep tc m1 htcNe))
    fun r m2 ⟨h4, hPr⟩ => ?_
  refine v2Rd32_mono h4 fun te _ h5 => ?_
  refine v2Call_mono h5 fun _ _ h6 => ?_
  unfold v2IndTcExprTail at h6 ⊢
  refine v2Obs_if_mono h6
    (fun _ herr => by
      refine v2Obs_if_mono herr
        (fun _ h => v2Obs_if_mono h
          (fun _ h1 => v2Call1_mono h1 fun _ _ h2 =>
            v2Wr32_mono h2 fun _ hq => ⟨hq, fun hne => absurd rfl hne⟩)
          (fun _ h1 => v2Wr32_mono h1 fun _ hq => ⟨hq, fun hne => absurd rfl hne⟩))
        (fun _ h => v2Rd64_mono h fun _ _ h1 => v2Call_mono h1 fun _ _ h2 =>
          v2Obs_if_mono h2
            (fun _ h3 => v2Call1_mono h3 fun _ _ h4 =>
              v2Wr32_mono h4 fun _ hq => ⟨hq, fun hne => absurd rfl hne⟩)
            (fun _ h3 => v2Wr32_mono h3 fun _ hq => ⟨hq, fun hne => absurd rfl hne⟩)))
    (fun _ hq => ⟨hq, fun hrNe => hPr hrNe⟩)

/-- Constructive `v2IndTcExprWrapSpec` builder threading `P_res r m'` through `lk_sf_v2_alloc_tc`
→ `tcFn` → `lk_sf_v2_free_tc` directly from a `v2IndTcPre` state without any external `hSpecTriv`!
-/
theorem v2Obs_tcExprWrap_build {Γc : Env} {as : List Ty} {tcFn : Sym}
    {mkArgs : BitVec 64 → Tup Val as} {errFallback : BitVec 32} {st envRaw : BitVec 64}
    {tmpErr0 : BitVec 32} {F0 : Mem 64 → Prop} {m : Mem 64}
    {P_res : BitVec 64 → Mem 64 → Prop}
    (hm : (cell (t := i32) (st + 164#64) tmpErr0 ⋆ cell64 (st + 16#64) envRaw ⋆ F0) m)
    (hAlloc : ∀ m0, (cell (t := i32) (st + 164#64) 0#32 ⋆ cell64 (st + 16#64) envRaw ⋆ F0) m0 →
      v2Call1 Γc "lk_sf_v2_alloc_tc" [i64, i64, i64, i32] i64
        (st + 4912#64, envRaw, st + 168#64, 1#32, ())
        (fun tc m1 =>
          (tc = 0#64 → ∃ v1 R1, (cell (t := i32) (st + 164#64) v1 ⋆ R1) m1) ∧
          (tc ≠ 0#64 → v2Call1 Γc tcFn as i64 (mkArgs tc) (fun r m2 =>
            ∃ te R2, (cell (t := i32) (tc + 72#64) te ⋆ R2) m2 ∧
            v2Call0 Γc "lk_sf_v2_free_tc" [i64] (tc, ()) (fun m3 =>
              ((r = 0#64 ∨ te ≠ 0#32) →
                v2IndTcExprTail Γc st r te errFallback (fun r' _ => r'.1 = 0#64) m3) ∧
              (¬ (r = 0#64 ∨ te ≠ 0#32) → P_res r m3)) m2) m1)) m0) :
    v2IndTcExprWrapSpec Γc tcFn mkArgs errFallback st
      (fun r m' => r.1 ≠ 0#64 → P_res r.1 m') m := by
  unfold v2IndTcExprWrapSpec
  refine ⟨tmpErr0, cell64 (st + 16#64) envRaw ⋆ F0, by fperm hm, fun m0 hm0' => ?_⟩
  refine ⟨envRaw, cell (t := i32) (st + 164#64) 0#32 ⋆ F0, by fperm hm0', ?_⟩
  refine v2Call1_mono (hAlloc m0 (by fperm hm0')) fun tc m1 ⟨hTc0, hTcNe⟩ => ?_
  by_cases htc : tc = 0#64
  · rw [ite_eq_left htc]
    obtain ⟨v1, R1, hm1⟩ := hTc0 htc
    exact ⟨v1, R1, hm1, fun _ _ hne => absurd rfl hne⟩
  · rw [ite_eq_right htc]
    refine v2Call1_mono (hTcNe htc) fun r m2 ⟨te, R2, hm2, hFree⟩ => ?_
    refine ⟨te, R2, hm2, v2Call_mono hFree fun _ m3 ⟨hBad, hGood⟩ => ?_⟩
    unfold v2IndTcExprTail
    by_cases herr : r = 0#64 ∨ te ≠ 0#32
    · rw [ite_eq_left herr]
      have hb := hBad herr
      unfold v2IndTcExprTail at hb; rw [ite_eq_left herr] at hb
      refine v2Obs_if_mono hb
        (fun _ h => v2Obs_if_mono h
          (fun _ h1 => v2Call1_mono h1 fun _ _ h2 =>
            v2Wr32_mono h2 fun _ h0 hne => absurd h0 hne)
          (fun _ h1 => v2Wr32_mono h1 fun _ h0 hne => absurd h0 hne))
        (fun _ h => v2Rd64_mono h fun _ _ h1 => v2Call_mono h1 fun _ _ h2 =>
          v2Obs_if_mono h2
            (fun _ h3 => v2Call1_mono h3 fun _ _ h4 =>
              v2Wr32_mono h4 fun _ h0 hne => absurd h0 hne)
            (fun _ h3 => v2Wr32_mono h3 fun _ h0 hne => absurd h0 hne))
    · rw [ite_eq_right herr]
      exact fun _ => hGood herr

/-! ## 3. Pure-`Prop` Stage-1 Callees & TC-Wrapper Allocation Bridge -/

/-- Pure-`Prop` Stage-1 callee + `MR 123` `V2IndObsTcFamily` allocation bridge for
`lk_v2_ind_check_type(st)`: connects `v2IndTcPre` across `lk_sf_v2_alloc_tc` / `lk_sf_v2_free_tc`
into `V2IndObsTcFamily`'s `invH v tc` so `v2Obs_tcExprWrap_build` fires at `lk_v2_ind_tc_check`,
`lk_v2_ind_tc_whnf`, and `lk_v2_ind_tc_ensure_sort` with ZERO `hSpecTriv`! -/
@[expose] def V2IndObsStage1Callees {Frame : Type} (InBound : Nat → Prop) (budSub : VBudget)
    (env : Spec.VEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (rt pool : BitVec 64) (lps : List LkName) (okInd : List Nat → Prop)
    (okV : List LkName → Prop)
    (invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop)
    (lctxOk : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop)
    (Γc : Env) : Prop :=
  v2ObsEnvPostMono Γc ∧ v2ObsEnvAll Γc ∧
  V2IndObsTcFamily InBound budSub env oc lkenv lps okInd okV invH Γc ∧
  Γc.Has "lk_v2_ind_check_type" (v2IndCheckTypeSpec Γc) ∧
  Γc.Has "lk_v2_ind_check_type" (lkV2IndCheckTypeSpec rt pool) ∧
  Γc.Has "lk_env_contains" lkSfEnvContainsLocalSpec ∧
  Γc.Has "lk_mk_rec_name" v2MkRecNameSpec ∧
  (∀ (m : Mem 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag) (indName : BitVec 64)
      (indNm : LkName) (F : Mem 64 → Prop),
    v2HeapInv H R → LkExtFramed ext F →
    LiveNameIn H indName indNm → HeapReach H (rcSupp R) indName →
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m →
    v2Call1 Γc "lk_mk_rec_name" [i64, i64] i64 (rt, indName, ())
      (fun rnm m' => rnm ≠ 0#64 → ∃ H', H ⊆_heap H' ∧ v2HeapInv H' (rcAdd1 R rnm) ∧
        LiveNameIn H' rnm (LkName.str indNm "rec".toUTF8.toList) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') m) ∧
  Γc.Has "lk_expr_check_structural" v2ExprCheckStructSpec ∧
  Γc.Has "lk_expr_has_loose_bvars" lkExprHasLooseBVarsSpec ∧
  Γc.Has "lk_v2_ind_check_no_mvar_fvar" lkV2IndCheckNoMvarFvarSpec ∧
  Γc.Has "lk_v2_ind_tc_check" (v2IndTcCheckSpec Γc) ∧
  Γc.Has "lk_v2_ind_tc_check" (lkV2IndTcCheckSpec rt pool) ∧
  Γc.Has "lk_v2_ind_tc_whnf" (v2IndTcWhnfSpec Γc) ∧
  Γc.Has "lk_v2_ind_tc_whnf" (lkV2IndTcWhnfSpec rt pool) ∧
  Γc.Has "lk_v2_ind_tc_ensure_sort" (v2IndTcEnsureSortSpec Γc) ∧
  Γc.Has "lk_v2_ind_tc_ensure_sort" (lkV2IndTcEnsureSortSpec rt pool) ∧
  Γc.Has "lk_level_lparams_to_levels" v2LparamsToLevelsSpec ∧
  Γc.Has "lk_obj_tag" lkObjTagSpec ∧
  Γc.Has "lk_ctor_get" lkCtorGetSpec ∧
  (Γc.Has "lk_v2_ind_mk_local_for" lkV2IndMkLocalForSpec ∧
   Γc.Has "lk_v2_ind_mk_local_for" v2ObsMkLocalForValSpec ∧
   Γc.Has "lk_v2_ind_tc_whnf" (v2ObsWhnfEasySpec rt pool) ∧
   Γc.Has "lk_v2_ind_tc_ensure_sort" (v2ObsEnsureSortEasySpec rt pool)) ∧
  Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec ∧
  Γc.Has "lk_inc" lkIncSpec ∧
  Γc.Has "lk_dec" lkDecExtCoreSpec ∧
  Γc.Has "lk_level_is_never_zero" lkLevelIsNeverZeroSpec ∧
  Γc.Has "lk_expr_mk_const" v2ExprMkConstSpec ∧
  -- `TrExprCohSub` across valuations `us ∈ okInd` (e.g. `TcDefEqStructCastBMetaCore.cohSub`):
  (∀ us, us.length = lps.length → okInd us →
    ∀ Δ e, TrExprCohSub InBound budSub env oc lkenv lps (fun i => us.getD i 0) Δ e) ∧
  -- `lctxOk` invariants across empty lctx, heap extensions, and `lk_v2_ind_mk_local_for`:
  (∀ H, lctxOk H [] 1#64 .empty) ∧
  (∀ {S H H' lctxN lh Δ}, LkHeapLeOn S H H' → HeapClosed H S → S lh →
    lctxOk H lctxN lh Δ → lctxOk H' lctxN lh Δ) ∧
  (∀ {st piExpr lh ln ngPfx ngIdx H ext R lctxN pfxNm un domE bdE bi Δ A F m},
    st + 168#64 ≠ 0#64 → st + 192#64 ≠ 0#64 → ngIdx.toNat ≤ 0xFFFFFFFF →
    LiveLctxChainMemSafe H lctxN lh → lctxOk H lctxN lh Δ →
    LiveNameIn H ngPfx pfxNm → LiveExprIn H piExpr (.forallE un domE bdE bi) →
    HeapReach H (rcSupp R) piExpr →
    v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) R)) →
    LkExtFramed ext (cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
      sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) →
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
     sfLocalCtxMem (st + 168#64) lh ln pool ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) m →
    v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, piExpr, ())
      (fun fv m' => fv ≠ 0#64 →
        ∀ H' lh' lctxN' fid, LiveExprIn H' fv (.fvar fid) →
          LiveLctxChainMemSafe H' lctxN' lh' →
          (∃ R', (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
            cell64 (st + 168#64) lh' ⋆ R') m') →
          vLCtxFreshFVar Δ fid ∧ lctxOk H' lctxN' lh' (Δ.pushLam (some fid) A)) m) ∧
  -- `lk_sf_v2_alloc_tc` / `lk_sf_v2_free_tc` bridge into `invH v tc`:
  (∀ {st envRaw stRaw lh ln H ext envData td lctxN rest Δ F m0},
    v2IndTcPre st rt pool envRaw stRaw lh ln 0#32 H ext envData td lctxN rest F m0 →
    lctxOk H lctxN lh Δ →
    v2Call1 Γc "lk_sf_v2_alloc_tc" [i64, i64, i64, i32] i64
      (st + 4912#64, envRaw, st + 168#64, 1#32, ())
      (fun tc m1 =>
        (tc = 0#64 → ∃ v1 R1, (cell (t := i32) (st + 164#64) v1 ⋆ R1) m1) ∧
        (tc ≠ 0#64 →
          (∀ us, us.length = lps.length → okInd us →
            ∃ Fr, invH (fun i => us.getD i 0) tc H Fr Δ lps 128 m1) ∧
          ∀ (r : BitVec 64) (m2 : Mem 64) (errFallback : BitVec 32),
            (∃ us H_tc Fr, us.length = lps.length ∧ okInd us ∧
              invH (fun i => us.getD i 0) tc H_tc Fr Δ lps 128 m2) →
            ∃ te R2, (cell (t := i32) (tc + 72#64) te ⋆ R2) m2 ∧
            v2Call0 Γc "lk_sf_v2_free_tc" [i64] (tc, ()) (fun m3 =>
              ((r = 0#64 ∨ te ≠ 0#32) →
                v2IndTcExprTail Γc st r te errFallback (fun r' _ => r'.1 = 0#64) m3) ∧
              (¬ (r = 0#64 ∨ te ≠ 0#32) →
                ∀ (us : List Nat) (H_tc : LkHeapMap) (Fr : Frame),
                  us.length = lps.length → okInd us →
                  invH (fun i => us.getD i 0) tc H_tc Fr Δ lps 128 m2 →
                  ∀ (rE : LkExpr), LiveExprIn H_tc r rE →
                    ∀ (H' : LkHeapMap) (rE' : LkExpr),
                      LkLiveHeapInv rt H' m3 → LiveExprIn H' r rE' → rE' = rE)) m2)) m0)

end

/-! ## 4. Private Helper Lemmas for Stage-1 Compiled Walk -/

private theorem v2Obs_twoZoneCtor_monoOn_s1 {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    {p : BitVec 64} {tg : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hLe : LkHeapLeOn S H H') (hp : S p)
    (h : LkTwoZoneCtor H LkPersistMap.empty p tg objs sc) :
    LkTwoZoneCtor H' LkPersistMap.empty p tg objs sc := by
  refine ⟨h.1, h.2.1, ?_⟩
  rcases h.2.2 with ⟨o, ho, htg, hch, hpay⟩ | ⟨_, hp0, _⟩
  · obtain ⟨o', ho', hp', ht', ho2, _⟩ := hLe p o hp ho
    exact Or.inl ⟨o', ho', ht'.symm ▸ htg, ho2.symm ▸ hch, hp'.symm ▸ hpay⟩
  · cases hp0

/-- Monotonicity of `LkListRealizes` over a closed heap-extension slice `S`. -/
public theorem v2Obs_listRealizes_monoOn_s1 {α : Type} {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    {P : LkHeapMap → α → BitVec 64 → Prop}
    (hLe : LkHeapLeOn S H H') (hcl : HeapClosed H S)
    (hP : ∀ x q, S q → P H x q → P H' x q) :
    ∀ {xs : List α} {p : BitVec 64}, S p →
      LkListRealizes H LkPersistMap.empty (P H) xs p →
      LkListRealizes H' LkPersistMap.empty (P H') xs p
  | [], _, _, h => h
  | _ :: _, _, hp, ⟨hp0, tp, hc, hx, hrest⟩ => by
    have hS0 : S hp0 := hcl _ _ hp (Or.inl ⟨_, _, _, hc, List.mem_cons_self ..⟩)
    have hStp : S tp :=
      hcl _ _ hp (Or.inl ⟨_, _, _, hc, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩)
    exact ⟨hp0, tp, v2Obs_twoZoneCtor_monoOn_s1 hLe hp hc, hP _ _ hS0 hx,
      v2Obs_listRealizes_monoOn_s1 hLe hcl hP hStp hrest⟩

/-- Monotonicity of `LkConstructor.Realizes` over a closed heap-extension slice `S`. -/
public theorem v2Obs_ctor_realizes_monoOn_s1 {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    {c : LkConstructor} {p : BitVec 64}
    (hLe : LkHeapLeOn S H H') (hcl : HeapClosed H S) (hp : S p)
    (h : LkConstructor.Realizes H LkPersistMap.empty c p) :
    LkConstructor.Realizes H' LkPersistMap.empty c p := by
  rcases h with ⟨np, tp, hc, hnm, hty⟩
  have hSnp : S np := hcl _ _ hp (Or.inl ⟨_, _, _, hc, List.mem_cons_self ..⟩)
  have hStp : S tp :=
    hcl _ _ hp (Or.inl ⟨_, _, _, hc, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩)
  exact ⟨np, tp, v2Obs_twoZoneCtor_monoOn_s1 hLe hp hc,
    liveNameIn_mono_on hLe hcl hSnp hnm, liveExprIn_mono_on hLe hcl hStp hty⟩

/-- Monotonicity of `LkInductiveType.Realizes` over a closed heap-extension slice `S`. -/
public theorem v2Obs_indType_realizes_monoOn_s1 {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    {it : LkInductiveType} {p : BitVec 64}
    (hLe : LkHeapLeOn S H H') (hcl : HeapClosed H S) (hp : S p)
    (h : LkInductiveType.Realizes H LkPersistMap.empty it p) :
    LkInductiveType.Realizes H' LkPersistMap.empty it p := by
  rcases h with ⟨np, tp, cp, hc, hnm, hty, hcs⟩
  have hSnp : S np := hcl _ _ hp (Or.inl ⟨_, _, _, hc, List.mem_cons_self ..⟩)
  have hStp : S tp :=
    hcl _ _ hp (Or.inl ⟨_, _, _, hc, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩)
  have hScp : S cp := hcl _ _ hp (Or.inl ⟨_, _, _, hc,
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩)
  exact ⟨np, tp, cp, v2Obs_twoZoneCtor_monoOn_s1 hLe hp hc,
    liveNameIn_mono_on hLe hcl hSnp hnm, liveExprIn_mono_on hLe hcl hStp hty,
    v2Obs_listRealizes_monoOn_s1 (P := fun H => LkConstructor.Realizes H LkPersistMap.empty)
      hLe hcl (fun _ _ hq => v2Obs_ctor_realizes_monoOn_s1 hLe hcl hq) hScp hcs⟩

/-- A live expression heap node with constructor tag `7` (`LK_EXPR_FORALL`) is a `.forallE`. -/
public theorem v2Obs_liveExprIn_tag7_s1 {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (he : LiveExprIn H p e) (hc : LkTwoZoneCtor H LkPersistMap.empty p 7 objs sc) :
    ∃ nm dom bd bi, e = .forallE nm dom bd bi := by
  have hTagEq : ∀ {t1 t2 : Nat} {o1 o2 : List (BitVec 64)} {s1 s2 : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty p t1 o1 s1 →
      LkTwoZoneCtor H LkPersistMap.empty p t2 o2 s2 → t1 = t2 := by
    intro t1 t2 o1 o2 s1 s2 h1 h2
    rcases h1 with ⟨_, _, ⟨x1, hx1, ht1, _, _⟩ | ⟨_, hp1, _⟩⟩
    · rcases h2 with ⟨_, _, ⟨x2, hx2, ht2, _, _⟩ | ⟨_, hp2, _⟩⟩
      · rw [hx1] at hx2; cases hx2; omega
      · cases hp2
    · cases hp1
  cases e with
  | forallE nm dom bd bi => exact ⟨nm, dom, bd, bi, rfl⟩
  | bvar _ => rcases he with ⟨_, hc2, _⟩; exact absurd (hTagEq hc hc2) (by decide)
  | fvar _ => rcases he with ⟨_, hc2, _⟩; exact absurd (hTagEq hc hc2) (by decide)
  | mvar _ => rcases he with ⟨_, hc2, _⟩; exact absurd (hTagEq hc hc2) (by decide)
  | sort _ => rcases he with ⟨_, hc2, _⟩; exact absurd (hTagEq hc hc2) (by decide)
  | const _ _ => rcases he with ⟨_, _, hc2, _⟩; exact absurd (hTagEq hc hc2) (by decide)
  | app _ _ => rcases he with ⟨_, _, hc2, _⟩; exact absurd (hTagEq hc hc2) (by decide)
  | lam _ _ _ _ => rcases he with ⟨_, _, _, hc2, _⟩; exact absurd (hTagEq hc hc2) (by decide)
  | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc2, _⟩; exact absurd (hTagEq hc hc2) (by decide)
  | lit _ => rcases he with ⟨_, hc2, _⟩; exact absurd (hTagEq hc hc2) (by decide)
  | mdata _ _ => rcases he with ⟨_, _, hc2, _⟩; exact absurd (hTagEq hc hc2) (by decide)
  | proj _ _ _ => rcases he with ⟨_, _, _, hc2, _⟩; exact absurd (hTagEq hc hc2) (by decide)

/-- Every `LiveExprIn H p e` is a non-null, non-scalar two-zone constructor object. -/
public theorem v2Obs_liveExpr_ctor_s1 {p : BitVec 64} {H : LkHeapMap} {e : LkExpr}
    (he : LiveExprIn H p e) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ (tag : Nat) (objs : List (BitVec 64)) (sc : List UInt8),
      LkTwoZoneCtor H LkPersistMap.empty p tag objs sc := by
  cases e with
  | bvar _ => rcases he with ⟨_, hc, _⟩; exact ⟨hc.1, hc.2.1, _, _, _, hc⟩
  | fvar _ => rcases he with ⟨_, hc, _⟩; exact ⟨hc.1, hc.2.1, _, _, _, hc⟩
  | mvar _ => rcases he with ⟨_, hc, _⟩; exact ⟨hc.1, hc.2.1, _, _, _, hc⟩
  | sort _ => rcases he with ⟨_, hc, _⟩; exact ⟨hc.1, hc.2.1, _, _, _, hc⟩
  | const _ _ => rcases he with ⟨_, _, hc, _⟩; exact ⟨hc.1, hc.2.1, _, _, _, hc⟩
  | app _ _ => rcases he with ⟨_, _, hc, _⟩; exact ⟨hc.1, hc.2.1, _, _, _, hc⟩
  | lam _ _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact ⟨hc.1, hc.2.1, _, _, _, hc⟩
  | forallE _ _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact ⟨hc.1, hc.2.1, _, _, _, hc⟩
  | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _⟩; exact ⟨hc.1, hc.2.1, _, _, _, hc⟩
  | lit _ => rcases he with ⟨_, hc, _⟩; exact ⟨hc.1, hc.2.1, _, _, _, hc⟩
  | mdata _ _ => rcases he with ⟨_, _, hc, _⟩; exact ⟨hc.1, hc.2.1, _, _, _, hc⟩
  | proj _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact ⟨hc.1, hc.2.1, _, _, _, hc⟩

/-- Overwriting a typed scalar cell at `a` preserves memory-domain membership. -/
public theorem v2Obs_cell_dom_eq {t : Ty} (a : BitVec 64) (v1 v2 : Val t) :
    ∀ {F : Mem 64 → Prop} {q : BitVec 64} (m : Mem 64),
      (cell (t := t) a v2 ⋆ F) m →
      (∀ m0, (cell (t := t) a v1 ⋆ F) m0 → q ∈ m0) → q ∈ m := by
  intro F q m hm h1
  obtain ⟨m1, m2, hu, hd, hc2, hF⟩ := sep_iff.mp hm
  have hc1 : cell (t := t) a v1 ((scalarToBytes t v1).At a) := rfl
  have hdisj : ((scalarToBytes t v1).At a).inter m2 = ∅ := by
    change (scalarToBytes t v2).At a = m1 at hc2; subst hc2
    ext k x; simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
    by_cases hk : k ∈ (scalarToBytes t v1).At a
    · have hk2 : k ∈ (scalarToBytes t v2).At a := by
        rw [mem_At_iff, scalarToBytes_length] at hk ⊢; exact hk
      by_cases hm2 : k ∈ m2
      · exfalso
        have h0 := congrArg (fun M => M[k]?) hd
        simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty,
          hm2, ↓reduceIte] at h0
        have hSome := ExtHashMap.mem_iff_isSome_getElem?.mp hk2
        rw [h0] at hSome; exact Bool.noConfusion hSome
      · simp [hm2]
    · simp [ExtHashMap.getElem?_eq_none hk]
  have hq0 := h1 (((scalarToBytes t v1).At a).union m2) (sep_iff.mpr ⟨_, m2, rfl, hdisj, hc1, hF⟩)
  rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hq0
  rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
  rcases hq0 with hL | hR
  · left; change (scalarToBytes t v2).At a = m1 at hc2; subst hc2
    rw [mem_At_iff, scalarToBytes_length] at hL ⊢; exact hL
  · exact Or.inr hR

/-- Overwriting a `64`-bit cell at `a` preserves memory-domain membership. -/
public theorem v2Obs_cell64_dom_eq (a v1 v2 : BitVec 64) :
    ∀ {F : Mem 64 → Prop} {q : BitVec 64} (m : Mem 64),
      (cell64 a v2 ⋆ F) m → (∀ m0, (cell64 a v1 ⋆ F) m0 → q ∈ m0) → q ∈ m :=
  v2Obs_cell_dom_eq (t := i64) a v1 v2

/-- Transport `v2ExtFramedSplit` across any domain-preserving frame update `F1 → F2`. -/
public theorem v2Obs_extSplit_dom_eq {ext : AllocMap} {tcRaw stRaw envRaw : BitVec 64}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {F1 F2 : Mem 64 → Prop}
    (hSp : v2ExtFramedSplit ext tcRaw stRaw envRaw envData td F1)
    (hDom : ∀ q m2, F2 m2 → (∀ m1, F1 m1 → q ∈ m1) → q ∈ m2) :
    v2ExtFramedSplit ext tcRaw stRaw envRaw envData td F2 := fun q c hq => by
  rcases hSp q c hq with h | h | h | h | h | hF
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun m2 hm2 => hDom q m2 hm2 hF))))

/-- Transport `v2ExtFramedSplit` across a `st->tmp_err` (`st + 164#64`) `i32` cell update. -/
public theorem v2Obs_extSplit_tmpErr_upd {ext : AllocMap}
    {st rt pool envRaw stRaw lh ln : BitVec 64} {te1 te2 : BitVec 32}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {F : Mem 64 → Prop}
    (hSp : v2ExtFramedSplit ext 0#64 stRaw envRaw envData td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh ln te1 F)) :
    v2ExtFramedSplit ext 0#64 stRaw envRaw envData td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh ln te2 F) :=
  v2Obs_extSplit_dom_eq hSp fun q m2 hm2 h1 =>
    v2Obs_cell_dom_eq (t := i32) (st + 164#64) te1 te2
      (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
        sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F) m2
      (by unfold v2IndTcOuterMem at hm2; fperm hm2)
      fun m0 hm0 => h1 m0 (by unfold v2IndTcOuterMem; fperm hm0)

/-- Transport `v2IndTcPre` across a heap-extension step preserving `td`, `envData`, and `lh`. -/
public theorem v2Obs_tcPre_of_heapStep_s1 {st rt pool envRaw stRaw lh ln : BitVec 64}
    {te : BitVec 32} {H H' : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)} {rest rest' : Bag}
    {F : Mem 64 → Prop} {m m' : Mem 64}
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN rest F m)
    (hle : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
      (v2BagOfOptPtr lh))))) H H')
    (hInv' : v2HeapInv H' (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest'))))
    (hm' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext envData td F) m') :
    v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext envData td lctxN rest' F m' := by
  obtain ⟨hrtNe, hCtxNe, hLctxNe, hEnv, hTc, hAr, hNg, hLctx, _, hSp, _, _⟩ := hPre
  have hSubTd : ∀ p, HeapReach H (rcSupp td.bag) p →
      HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag (v2BagOfOptPtr lh)))) p :=
    fun _ hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
  have hSubEd : ∀ p, HeapReach H (rcSupp envData.bag) p →
      HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag (v2BagOfOptPtr lh)))) p :=
    fun _ hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
  have hEnv' : sfSafeEnvInv (H', ext) envRaw envData :=
    sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
      (lkDecodePreservesOn_of_heapLeOn (hle.anti hSubEd) fun _ _ _ h => h) hInv'.1.1
  have hTc' : sfSafeTcInv (H', ext) stRaw envRaw td :=
    sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc
      (lkDecodePreservesOn_of_heapLeOn (hle.anti hSubTd) fun _ _ _ h => h)
  have hAr' : v2EnvRecArityOk (H', ext) envData :=
    v2_pos_envRecArityOk_mono (R := bagEmpty) hEnv hAr hInv'.1.1
      (hle.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega) hp)
  have hLctx' : LiveLctxChainMemSafe H' lctxN lh := by
    cases hLctx with
    | nil => exact .nil
    | cons hnin hc hEnt hRest =>
      have hS : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag (v2BagOfOptPtr lh)))) lh :=
        TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
          simp only [bagSingle, ↓reduceIte]; omega)
      exact liveLctxChainMemSafe_mono_on hle (heapClosed_reach H _) hS (.cons hnin hc hEnt hRest)
  have hFr' : LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H' ext envData td
      F) :=
    fun q cc hq mx hmx => v2ExtFramed_of_split (H := H') (rt := rt) (pool := pool)
      hSp q cc hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx)
  have hm'' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H' ext envData td F) m' := by
    have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H) (HB := H'))
      (by unfold v2IndTcSliceMem at hm'; fperm hm')
    have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H) (HB := H')) (by fperm h1)
    unfold v2IndTcSliceMem; fperm h2
  exact ⟨hrtNe, hCtxNe, hLctxNe, hEnv', hTc', hAr', hNg, hLctx', hInv', hSp, hFr', hm''⟩

/-- Repackage `v2IndTcPost` back into `v2IndTcPre` with the returned pointer added to `rest`. -/
public theorem v2Obs_tcPost_to_tcPre {st rt pool envRaw stRaw lh ln r : BitVec 64}
    {te' : BitVec 32} {H H' : LkHeapMap} {ext ext' : AllocMap} {envData : LkDecodeEnvData}
    {td' : LkDecodeTcStateData} {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop}
    {m' : Mem 64}
    (hrtNe : rt ≠ 0#64) (hCtxNe : st + 4912#64 ≠ 0#64) (hLctxNe : st + 168#64 ≠ 0#64)
    (hPost : v2IndTcPost st rt pool envRaw stRaw lh ln r te' H H' ext ext' envData td'
      lctxN rest F m') :
    v2IndTcPre st rt pool envRaw stRaw lh ln te' H' ext' envData td' lctxN
      (bagAdd (v2BagOfOptPtr r) rest) F m' := by
  obtain ⟨_, hEnv, hTc, hAr, hNg, hLctx, hInv, hSp, hFr, hm⟩ := hPost
  have hInv' : v2HeapInv H' (bagAdd td'.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr r) rest)))) := by
    have hEq : bagAdd td'.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr r) rest))) =
        bagAdd (v2BagOfOptPtr r) (bagAdd td'.bag (bagAdd envData.bag
          (bagAdd (v2BagOfOptPtr lh) rest))) := by
      funext q; simp only [bagAdd]; omega
    exact hEq ▸ hInv
  exact ⟨hrtNe, hCtxNe, hLctxNe, hEnv, hTc, hAr, hNg, hLctx, hInv', hSp, hFr, hm⟩

private theorem v2Obs_liveFootprint_of_v2HeapInv {H : LkHeapMap} {R : Bag}
    (hInv : v2HeapInv H R) : LiveFootprint H (HeapReach H (rcSupp R)) :=
  liveFootprint_reach hInv.1.2.1 hInv.1.2.2.2.2.2.2.2

/-- Conjoin `lk_v2_ind_tc_check` (`MR 159` `lkV2IndTcCheckSpec` + `MR 130` `v2IndTcCheckSpec` +
`MR 123` `sfTcAll7CicIn.4`) across ALL valuations `us` in `okInd` via `v2ObsEnvAll`. -/
public theorem v2Obs_indTcCheck_step {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st envRaw stRaw lh ln origTy lparams : BitVec 64} {tmpErr : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {lps : List LkName} {origTyE : LkExpr}
    {okInd : List Nat → Prop} {okV : List LkName → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {lctxOk : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop}
    {F : Mem 64 → Prop} {m : Mem 64} {Γc : Env}
    (hCal : V2IndObsStage1Callees InBound budSub env oc lkenv rt pool lps okInd okV invH lctxOk Γc)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext envData td lctxN rest F m)
    (hLctx : lctxOk H lctxN lh .empty)
    (hOrig : LiveExprIn H origTy origTyE)
    (hOrigR : HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))) origTy)
    (hLps : LiveLpsIn H lparams lps)
    (hLpsR : HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))) lparams)
    (hLvlsB : ∀ us, us.length = lps.length → okInd us →
      LkExprLevelsBound InBound budSub env lps (fun i => us.getD i 0) origTyE) :
    v2Call1 Γc "lk_v2_ind_tc_check" [i64, i64, i64] i64 (st, origTy, lparams, ())
      (fun chk m' =>
        ∃ tmpErr' H' ext' td',
          v2IndTcPost st rt pool envRaw stRaw lh ln chk tmpErr' H H' ext ext' envData td'
            lctxN rest F m' ∧
          (chk = 0#64 → tmpErr' ≠ 0#32) ∧
          (chk ≠ 0#64 → tmpErr' = 0#32 ∧ (∃ rE, LiveExprIn H' chk rE) ∧
            ∃ origTyV : VExpr,
              TrExprS env lkenv lps .empty origTyE origTyV ∧
              ∀ us, us.length = lps.length → okInd us →
                let v := fun i => us.getD i 0
                ∃ ty0, HasTypeCastB InBound budSub env oc lps.length v [] origTyV ty0)) m := by
  have hCal' := hCal
  obtain ⟨hMono, hAll, ⟨⟨us0, hus0L, hus0Ok⟩, hOkV, hTcAll⟩,
    _, _, _, _, _, _, _, _, hWrapChk, hSafeChk, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hCohAll, _, _, _, hAllocBr⟩ := hCal'
  have hConj : v2ObsEnvConj Γc := v2ObsEnvAll_to_conj hMono hAll
  have hSafe : Γc "lk_v2_ind_tc_check" [i64, i64, i64] [i64] (st, origTy, lparams, ()) m
      (fun r m' => ∃ tmpErr' H' ext' td',
        v2IndTcPost st rt pool envRaw stRaw lh ln r.1 tmpErr' H H' ext ext' envData td'
          lctxN rest F m' ∧
        (r.1 = 0#64 → tmpErr' ≠ 0#32) ∧
        (r.1 ≠ 0#64 → tmpErr' = 0#32 ∧ ∃ rE, LiveExprIn H' r.1 rE))
      (fun _ _ _ _ => False) :=
    hSafeChk (st, origTy, lparams, ()) m _ _
      ⟨envRaw, stRaw, lh, ln, tmpErr, H, ext, envData, td, lctxN, rest, origTyE, lps, F,
       hPre, hOrig, hOrigR, hLps, hLpsR,
       fun r te' H' ext' td' m' hp h0 hne => ⟨te', H', ext', td', hp, h0, hne⟩⟩
  let Rall := bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))
  have hfp : LiveFootprint H (HeapReach H (rcSupp Rall)) :=
    v2Obs_liveFootprint_of_v2HeapInv hPre.2.2.2.2.2.2.2.2.1
  have hOrigRall : HeapReach H (rcSupp Rall) origTy :=
    heapReach_mono_roots (fun q hq => by simp only [Rall, rcSupp, bagAdd] at hq ⊢; omega) hOrigR
  have hSem : Γc "lk_v2_ind_tc_check" [i64, i64, i64] [i64] (st, origTy, lparams, ()) m
      (fun r _ => r.1 ≠ 0#64 →
        ∀ us, us.length = lps.length → okInd us →
          let v := fun i => us.getD i 0
          ∃ e' ty0, TrExprS env lkenv lps .empty origTyE e' ∧
            HasTypeCastB InBound budSub env oc lps.length v [] e' ty0)
      (fun _ _ _ _ => False) := by
    have hmCells : (cell (t := i32) (st + 164#64) tmpErr ⋆ cell64 (st + 16#64) envRaw ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
         td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw ⋆
         cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)) m := by
      have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm
    refine hWrapChk (st, origTy, lparams, ()) m _ _ (by
      dsimp only [v2IndTcCheckSpec]
      refine v2Obs_tcExprWrap_build (P_res := fun _ _ =>
        ∀ us, us.length = lps.length → okInd us →
          let v := fun i => us.getD i 0
          ∃ e' ty0, TrExprS env lkenv lps .empty origTyE e' ∧
            HasTypeCastB InBound budSub env oc lps.length v [] e' ty0) hmCells fun m0 hm0 => ?_
      have hPre0 : v2IndTcPre st rt pool envRaw stRaw lh ln 0#32 H ext envData td lctxN rest F
          m0 := by
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, _, _⟩ := hPre
        have hSp0 := v2Obs_extSplit_tmpErr_upd (te2 := 0#32) a10
        refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, hSp0,
          fun q c hq mx hmx => v2ExtFramed_of_split (H := H) (rt := rt) (pool := pool)
            hSp0 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
          by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hm0⟩
      refine v2Call1_mono (hAllocBr hPre0 hLctx) fun tc m1 ⟨hTc0, hTcNe⟩ => ⟨hTc0, fun htcNe => ?_⟩
      obtain ⟨hInvUs, hFreeOf⟩ := hTcNe htcNe
      let ι := { us : List Nat // us.length = lps.length ∧ okInd us }
      haveI : Nonempty ι := ⟨⟨us0, hus0L, hus0Ok⟩⟩
      have hEach : ∀ i : ι,
          Γc "lk_tc_check" [i64, i64, i64] [i64] (tc, origTy, lparams, ()) m1
            (fun (r, ()) m2 =>
              ∃ H_tc Fr, invH (fun j => i.1.getD j 0) tc H_tc Fr .empty lps 128 m2 ∧
                (r ≠ 0#64 → TcInferPostCastB InBound budSub env oc lkenv lps
                  (fun j => i.1.getD j 0) H_tc .empty origTyE r))
            (fun _ _ _ _ => False) := fun i => by
        obtain ⟨Fr, hInvI⟩ := hInvUs i.1 i.2.1 i.2.2
        refine hMono _ _ _ _ _ _ _ _ ?_
          (((hTcAll i.1 i.2.1 i.2.2).2 tc).1.2.2.2.1 (Nat.le_refl 128) hOkV hInvI hfp hOrigRall
            hOrig hLps rfl (hLvlsB i.1 i.2.1 i.2.2))
        rintro ⟨r, ⟨⟩⟩ m2 ⟨H_tc, _, hm2, hr⟩
        exact ⟨H_tc, Fr, hm2, fun hne => (hr hne).2⟩
      refine ⟨_, hAll (ι := ι) hEach, fun ⟨r, ⟨⟩⟩ m2 hAll2 => ?_⟩
      obtain ⟨H_tc0, Fr0, hInv0, _⟩ := hAll2 ⟨us0, hus0L, hus0Ok⟩
      obtain ⟨te, R2, hm2, hFree⟩ := hFreeOf r m2 13#32 ⟨us0, H_tc0, Fr0, hus0L, hus0Ok, hInv0⟩
      refine ⟨te, R2, hm2, v2Call_mono hFree fun _ m3 ⟨hBad, _⟩ =>
        ⟨hBad, fun hGood us hlen hok => ?_⟩⟩
      have hrNe : r ≠ 0#64 := fun h0 => hGood (Or.inl h0)
      obtain ⟨_, _, _, hPost⟩ := hAll2 ⟨us, hlen, hok⟩
      obtain ⟨_, e', ty0, _, _, _, _, _, htrE, _, hHasTy, _, _⟩ := hPost hrNe
      exact ⟨e', ty0, htrE, hHasTy⟩)
  refine ⟨_, hConj hSafe hSem, fun r m' ⟨⟨te', H', ext', td', hPost, h0, hne⟩, hSemOk⟩ => ?_⟩
  refine ⟨te', H', ext', td', hPost, h0, fun hrNe => ?_⟩
  obtain ⟨hte0, hrE⟩ := hne hrNe
  have hAllUs := hSemOk hrNe
  obtain ⟨origTyV, _, htr0, _⟩ := hAllUs us0 hus0L hus0Ok
  refine ⟨hte0, hrE, origTyV, htr0, fun us hlen hok => ?_⟩
  obtain ⟨e', ty0, htr', hHasTy⟩ := hAllUs us hlen hok
  have hmE := (hTcAll us hlen hok).1
  have hDeq := hmE.metaCast.tr_defeq (p := 0#64) trivial (VLCtxDefEqCastB.refl .empty) htr' htr0
    ((hCohAll us hlen hok .empty origTyE).top e' origTyV htr' htr0) hHasTy
  exact ⟨ty0, IsDefEqCastB.trans (.symm hDeq) hDeq⟩

/-- Conjoin `lk_v2_ind_tc_whnf` (`MR 159` `lkV2IndTcWhnfSpec` + `MR 130` `v2IndTcWhnfSpec` +
`MR 123` `sfTcAll7CicIn.1`) across ALL valuations `us` in `okInd` via `v2ObsEnvAll`! -/
public theorem v2Obs_indTcWhnf_step {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st envRaw stRaw lh ln e : BitVec 64} {tmpErr : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {lps : List LkName} {Δ : VLCtx}
    {eE : LkExpr} {eV : VExpr}
    {okInd : List Nat → Prop} {okV : List LkName → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {lctxOk : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop}
    {F : Mem 64 → Prop} {m : Mem 64} {Γc : Env}
    (hCal : V2IndObsStage1Callees InBound budSub env oc lkenv rt pool lps okInd okV invH lctxOk Γc)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext envData td lctxN rest F m)
    (hLctx : lctxOk H lctxN lh Δ)
    (hLive : LiveExprIn H e eE)
    (hReach : HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))) e)
    (hLc : lkExprLC eE) (hTr : TrExprS env lkenv lps Δ eE eV)
    (hTyped : ∀ us, us.length = lps.length → okInd us →
      let v := fun i => us.getD i 0
      ∃ A, HasTypeCastB InBound budSub env oc lps.length v Δ.toVCtx eV A) :
    v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, e, ())
      (fun r m' =>
        ∃ tmpErr' H' ext' td',
          v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' envData td'
            lctxN rest F m' ∧
          (r = 0#64 → tmpErr' ≠ 0#32) ∧
          (r ≠ 0#64 → tmpErr' = 0#32 ∧
            ∃ (rE : LkExpr) (rV : VExpr),
              LiveExprIn H' r rE ∧ lkExprLC rE ∧ TrExprS env lkenv lps Δ rE rV ∧
              ∀ us, us.length = lps.length → okInd us →
                let v := fun i => us.getD i 0
                ∃ A, HasTypeCastB InBound budSub env oc lps.length v Δ.toVCtx rV A)) m := by
  have hCal' := hCal
  obtain ⟨hMono, hAll, ⟨⟨us0, hus0L, hus0Ok⟩, hOkV, hTcAll⟩,
    _, _, _, _, _, _, _, _, _, _, hWrapW, hSafeW, _, _, _, _, _, _, _, _, _, _, _,
    hCohAll, _, _, _, hAllocBr⟩ := hCal'
  have hConj : v2ObsEnvConj Γc := v2ObsEnvAll_to_conj hMono hAll
  have hSafe : Γc "lk_v2_ind_tc_whnf" [i64, i64] [i64] (st, e, ()) m
      (fun r m' => ∃ tmpErr' H' ext' td',
        v2IndTcPost st rt pool envRaw stRaw lh ln r.1 tmpErr' H H' ext ext' envData td'
          lctxN rest F m' ∧
        (r.1 = 0#64 → tmpErr' ≠ 0#32) ∧
        (r.1 ≠ 0#64 → tmpErr' = 0#32 ∧ ∃ rE, LiveExprIn H' r.1 rE))
      (fun _ _ _ _ => False) :=
    hSafeW (st, e, ()) m _ _
      ⟨envRaw, stRaw, lh, ln, tmpErr, H, ext, envData, td, lctxN, rest, eE, F,
       hPre, hLive, hReach,
       fun r te' H' ext' td' m' hp h0 hne => ⟨te', H', ext', td', hp, h0, hne⟩⟩
  let Rall := bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))
  have hfp : LiveFootprint H (HeapReach H (rcSupp Rall)) :=
    v2Obs_liveFootprint_of_v2HeapInv hPre.2.2.2.2.2.2.2.2.1
  have hReachAll : HeapReach H (rcSupp Rall) e :=
    heapReach_mono_roots (fun q hq => by simp only [Rall, rcSupp, bagAdd] at hq ⊢; omega) hReach
  have hSem : Γc "lk_v2_ind_tc_whnf" [i64, i64] [i64] (st, e, ()) m
      (fun r m' => r.1 ≠ 0#64 →
        ∀ (H' : LkHeapMap) (rE : LkExpr), LkLiveHeapInv rt H' m' → LiveExprIn H' r.1 rE →
          lkExprLC rE ∧ ∃ rV, TrExprS env lkenv lps Δ rE rV ∧
            ∀ us, us.length = lps.length → okInd us →
              let v := fun i => us.getD i 0
              ∃ A, HasTypeCastB InBound budSub env oc lps.length v Δ.toVCtx rV A)
      (fun _ _ _ _ => False) := by
    have hmCells : (cell (t := i32) (st + 164#64) tmpErr ⋆ cell64 (st + 16#64) envRaw ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
         td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw ⋆
         cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)) m := by
      have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm
    refine hWrapW (st, e, ()) m _ _ (by
      dsimp only [v2IndTcWhnfSpec]
      refine v2Obs_tcExprWrap_build (P_res := fun r m' =>
        ∀ (H' : LkHeapMap) (rE : LkExpr), LkLiveHeapInv rt H' m' → LiveExprIn H' r rE →
          lkExprLC rE ∧ ∃ rV, TrExprS env lkenv lps Δ rE rV ∧
            ∀ us, us.length = lps.length → okInd us →
              let v := fun i => us.getD i 0
              ∃ A, HasTypeCastB InBound budSub env oc lps.length v Δ.toVCtx rV A)
        hmCells fun m0 hm0 => ?_
      have hPre0 : v2IndTcPre st rt pool envRaw stRaw lh ln 0#32 H ext envData td lctxN rest F
          m0 := by
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, _, _⟩ := hPre
        have hSp0 := v2Obs_extSplit_tmpErr_upd (te2 := 0#32) a10
        refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, hSp0,
          fun q c hq mx hmx => v2ExtFramed_of_split (H := H) (rt := rt) (pool := pool)
            hSp0 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
          by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hm0⟩
      refine v2Call1_mono (hAllocBr hPre0 hLctx) fun tc m1 ⟨hTc0, hTcNe⟩ => ⟨hTc0, fun htcNe => ?_⟩
      obtain ⟨hInvUs, hFreeOf⟩ := hTcNe htcNe
      let ι := { us : List Nat // us.length = lps.length ∧ okInd us }
      haveI : Nonempty ι := ⟨⟨us0, hus0L, hus0Ok⟩⟩
      have hEach : ∀ i : ι,
          Γc "lk_tc_whnf" [i64, i64] [i64] (tc, e, ()) m1
            (fun (r, ()) m2 =>
              ∃ H_tc Fr, invH (fun j => i.1.getD j 0) tc H_tc Fr Δ lps 128 m2 ∧
                (r ≠ 0#64 → ∃ rE rV A, LiveExprIn H_tc r rE ∧ lkExprLC rE ∧
                  TrExprS env lkenv lps Δ rE rV ∧
                  IsDefEqCastB InBound budSub env oc lps.length (fun j => i.1.getD j 0)
                    Δ.toVCtx eV rV A))
            (fun _ _ _ _ => False) := fun i => by
        obtain ⟨Fr, hInvI⟩ := hInvUs i.1 i.2.1 i.2.2
        obtain ⟨A, hA⟩ := hTyped i.1 i.2.1 i.2.2
        refine hMono _ _ _ _ _ _ _ _ ?_
          (((hTcAll i.1 i.2.1 i.2.2).2 tc).1.1 (Nat.le_refl 128) hOkV hInvI hfp hReachAll
            ⟨eE, hLive, hLc, hCohAll i.1 i.2.1 i.2.2 Δ eE, hTr⟩ hA)
        rintro ⟨r, ⟨⟩⟩ m2 ⟨H_tc, _, hm2, hr⟩
        refine ⟨H_tc, Fr, hm2, fun hne => ?_⟩
        obtain ⟨_, rV, ⟨rE, hrE, hlcR, _, htrR⟩, hdeq⟩ := hr hne
        exact ⟨rE, rV, A, hrE, hlcR, htrR, hdeq⟩
      refine ⟨_, hAll (ι := ι) hEach, fun ⟨r, ⟨⟩⟩ m2 hAll2 => ?_⟩
      obtain ⟨H_tc0, Fr0, hInv0, hRes0⟩ := hAll2 ⟨us0, hus0L, hus0Ok⟩
      obtain ⟨te, R2, hm2, hFree⟩ := hFreeOf r m2 13#32 ⟨us0, H_tc0, Fr0, hus0L, hus0Ok, hInv0⟩
      refine ⟨te, R2, hm2, v2Call_mono hFree fun _ m3 ⟨hBad, hPres⟩ =>
        ⟨hBad, fun hGood H' rE' hLh' hLive' => ?_⟩⟩
      have hrNe : r ≠ 0#64 := fun h0 => hGood (Or.inl h0)
      obtain ⟨rE0, rV0, _, hLive0, hlc0, htr0, _⟩ := hRes0 hrNe
      have hEq0 : rE' = rE0 :=
        hPres hGood us0 H_tc0 Fr0 hus0L hus0Ok hInv0 rE0 hLive0 H' rE' hLh' hLive'
      subst hEq0
      refine ⟨hlc0, rV0, htr0, fun us hlen hok => ?_⟩
      obtain ⟨H_tcU, FrU, hInvU, hResU⟩ := hAll2 ⟨us, hlen, hok⟩
      obtain ⟨rEU, rVU, AU, hLiveU, _, htrU, hdeqU⟩ := hResU hrNe
      have hEqU : rE' = rEU :=
        hPres hGood us H_tcU FrU hlen hok hInvU rEU hLiveU H' rE' hLh' hLive'
      subst hEqU
      have hmE := (hTcAll us hlen hok).1
      have hCoh := hmE.metaCast.tr_defeq (p := 0#64) trivial (VLCtxDefEqCastB.refl Δ) htrU htr0
        ((hCohAll us hlen hok Δ rE').top rVU rV0 htrU htr0)
        (IsDefEqCastB.trans (.symm hdeqU) hdeqU)
      exact ⟨AU, IsDefEqCastB.trans (.symm hCoh) hCoh⟩)
  refine ⟨_, hConj hSafe hSem, fun r m' ⟨⟨te', H', ext', td', hPost, h0, hne⟩, hSemOk⟩ => ?_⟩
  refine ⟨te', H', ext', td', hPost, h0, fun hrNe => ?_⟩
  obtain ⟨hte0, rE, hLive'⟩ := hne hrNe
  have hPre' := v2Obs_tcPost_to_tcPre hPre.1 hPre.2.1 hPre.2.2.1 hPost
  have hLh' : LkLiveHeapInv rt H' m' :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hPre'.2.2.2.2.2.2.2.2.2.2.2)
      hPre'.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  obtain ⟨hlcR, rV, htrR, hTyAll⟩ := hSemOk hrNe H' rE hLh' hLive'
  exact ⟨hte0, rE, rV, hLive', hlcR, htrR, hTyAll⟩

/-- Conjoin `lk_v2_ind_tc_ensure_sort` (`MR 159` `lkV2IndTcEnsureSortSpec` + `MR 130`
`v2IndTcEnsureSortSpec` + `MR 123` `V2IndObsEnsureSortSound`) across ALL valuations `us` in
`okInd` via `v2ObsEnvAll`! -/
public theorem v2Obs_indTcEnsureSort_step {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st envRaw stRaw lh ln cur : BitVec 64} {tmpErr : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {lps : List LkName} {Δ : VLCtx}
    {curE : LkExpr} {curV : VExpr}
    {okInd : List Nat → Prop} {okV : List LkName → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {lctxOk : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop}
    {F : Mem 64 → Prop} {m : Mem 64} {Γc : Env}
    (hCal : V2IndObsStage1Callees InBound budSub env oc lkenv rt pool lps okInd okV invH lctxOk Γc)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext envData td lctxN rest F m)
    (hLctx : lctxOk H lctxN lh Δ)
    (hLive : LiveExprIn H cur curE)
    (hReach : HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))) cur)
    (hLc : lkExprLC curE) (hTr : TrExprS env lkenv lps Δ curE curV)
    (hTyped : ∀ us, us.length = lps.length → okInd us →
      let v := fun i => us.getD i 0
      ∃ A, HasTypeCastB InBound budSub env oc lps.length v Δ.toVCtx curV A) :
    v2Call1 Γc "lk_v2_ind_tc_ensure_sort" [i64, i64] i64 (st, cur, ())
      (fun se m' =>
        ∃ tmpErr' H' ext' td',
          v2IndTcPost st rt pool envRaw stRaw lh ln se tmpErr' H H' ext ext' envData td'
            lctxN rest F m' ∧
          (se = 0#64 → tmpErr' ≠ 0#32) ∧
          (se ≠ 0#64 → tmpErr' = 0#32 ∧
            ∃ (uE : LkLevel) (resLvl : VLevel),
              LiveExprIn H' se (.sort uE) ∧ lkLevelToVLevel lps uE = some resLvl ∧
              resLvl.WF lps.length ∧
              ∀ us, us.length = lps.length → okInd us →
                InBound (resLvl.eval (fun i => us.getD i 0)))) m := by
  have hCal' := hCal
  obtain ⟨hMono, hAll, ⟨⟨us0, hus0L, hus0Ok⟩, hOkV, hTcAll⟩,
    _, _, _, _, _, _, _, _, _, _, _, _, hWrapES, hSafeES, _, _, _, _, _, _, _, _, _,
    hCohAll, _, _, _, hAllocBr⟩ := hCal'
  have hConj : v2ObsEnvConj Γc := v2ObsEnvAll_to_conj hMono hAll
  have hSafe : Γc "lk_v2_ind_tc_ensure_sort" [i64, i64] [i64] (st, cur, ()) m
      (fun r m' => ∃ tmpErr' H' ext' td',
        v2IndTcPost st rt pool envRaw stRaw lh ln r.1 tmpErr' H H' ext ext' envData td'
          lctxN rest F m' ∧
        (r.1 = 0#64 → tmpErr' ≠ 0#32) ∧
        (r.1 ≠ 0#64 → tmpErr' = 0#32 ∧ ∃ uE, LiveExprIn H' r.1 (.sort uE)))
      (fun _ _ _ _ => False) :=
    hSafeES (st, cur, ()) m _ _
      ⟨envRaw, stRaw, lh, ln, tmpErr, H, ext, envData, td, lctxN, rest, curE, F,
       hPre, hLive, hReach,
       fun r te' H' ext' td' m' hp h0 hne => ⟨te', H', ext', td', hp, h0, hne⟩⟩
  let Rall := bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))
  have hfp : LiveFootprint H (HeapReach H (rcSupp Rall)) :=
    v2Obs_liveFootprint_of_v2HeapInv hPre.2.2.2.2.2.2.2.2.1
  have hReachAll : HeapReach H (rcSupp Rall) cur :=
    heapReach_mono_roots (fun q hq => by simp only [Rall, rcSupp, bagAdd] at hq ⊢; omega) hReach
  have hSem : Γc "lk_v2_ind_tc_ensure_sort" [i64, i64] [i64] (st, cur, ()) m
      (fun se m' => se.1 ≠ 0#64 →
        ∀ (H' : LkHeapMap) (uE : LkLevel),
          LkLiveHeapInv rt H' m' → LiveExprIn H' se.1 (.sort uE) →
          ∃ resLvl : VLevel, lkLevelToVLevel lps uE = some resLvl ∧ resLvl.WF lps.length ∧
            ∀ us, us.length = lps.length → okInd us →
              InBound (resLvl.eval (fun i => us.getD i 0)))
      (fun _ _ _ _ => False) := by
    have hmCells : (cell (t := i32) (st + 164#64) tmpErr ⋆ cell64 (st + 16#64) envRaw ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
         td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw ⋆
         cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)) m := by
      have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm
    refine hWrapES (st, cur, ()) m _ _ (by
      dsimp only [v2IndTcEnsureSortSpec]
      refine v2Obs_tcExprWrap_build (P_res := fun se m' =>
        ∀ (H' : LkHeapMap) (uE : LkLevel),
          LkLiveHeapInv rt H' m' → LiveExprIn H' se (.sort uE) →
          ∃ resLvl : VLevel, lkLevelToVLevel lps uE = some resLvl ∧ resLvl.WF lps.length ∧
            ∀ us, us.length = lps.length → okInd us →
              InBound (resLvl.eval (fun i => us.getD i 0))) hmCells fun m0 hm0 => ?_
      have hPre0 : v2IndTcPre st rt pool envRaw stRaw lh ln 0#32 H ext envData td lctxN rest F
          m0 := by
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, _, _⟩ := hPre
        have hSp0 := v2Obs_extSplit_tmpErr_upd (te2 := 0#32) a10
        refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, hSp0,
          fun q c hq mx hmx => v2ExtFramed_of_split (H := H) (rt := rt) (pool := pool)
            hSp0 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
          by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hm0⟩
      refine v2Call1_mono (hAllocBr hPre0 hLctx) fun tc m1 ⟨hTc0, hTcNe⟩ => ⟨hTc0, fun htcNe => ?_⟩
      obtain ⟨hInvUs, hFreeOf⟩ := hTcNe htcNe
      let ι := { us : List Nat // us.length = lps.length ∧ okInd us }
      haveI : Nonempty ι := ⟨⟨us0, hus0L, hus0Ok⟩⟩
      have hEach : ∀ i : ι,
          Γc "lk_tc_ensure_sort" [i64, i64, i64] [i64] (tc, cur, cur, ()) m1
            (fun (r, ()) m2 =>
              ∃ H_tc Fr, invH (fun j => i.1.getD j 0) tc H_tc Fr Δ lps 128 m2 ∧
                (r ≠ 0#64 → ∃ uE u', u'.WF lps.length ∧ LiveExprIn H_tc r (.sort uE) ∧
                  lkLevelToVLevel lps uE = some u' ∧
                  InBound (u'.eval (fun j => i.1.getD j 0))))
            (fun _ _ _ _ => False) := fun i => by
        obtain ⟨Fr, hInvI⟩ := hInvUs i.1 i.2.1 i.2.2
        obtain ⟨A, hA⟩ := hTyped i.1 i.2.1 i.2.2
        refine hMono _ _ _ _ _ _ _ _ ?_
          (((hTcAll i.1 i.2.1 i.2.2).2 tc).2 (Nat.le_refl 128) hOkV hInvI hfp hReachAll
            (Or.inr hReachAll) ⟨curE, hLive, hLc, hCohAll i.1 i.2.1 i.2.2 Δ curE, hTr⟩ hA)
        rintro ⟨r, ⟨⟩⟩ m2 ⟨H_tc, _, hm2, hr⟩
        refine ⟨H_tc, Fr, hm2, fun hne => ?_⟩
        obtain ⟨_, uE, u', hwf, hdu, huL, hBu, _⟩ := hr hne
        exact ⟨uE, u', hwf, hdu, huL, hBu⟩
      refine ⟨_, hAll (ι := ι) hEach, fun ⟨r, ⟨⟩⟩ m2 hAll2 => ?_⟩
      obtain ⟨H_tc0, Fr0, hInv0, hRes0⟩ := hAll2 ⟨us0, hus0L, hus0Ok⟩
      obtain ⟨te, R2, hm2, hFree⟩ := hFreeOf r m2 7#32 ⟨us0, H_tc0, Fr0, hus0L, hus0Ok, hInv0⟩
      refine ⟨te, R2, hm2, v2Call_mono hFree fun _ m3 ⟨hBad, hPres⟩ =>
        ⟨hBad, fun hGood H' uE' hLh' hLive' => ?_⟩⟩
      have hrNe : r ≠ 0#64 := fun h0 => hGood (Or.inl h0)
      obtain ⟨uE0, resLvl, hwf0, hLive0, huL0, _⟩ := hRes0 hrNe
      have hEq0 : LkExpr.sort uE' = .sort uE0 :=
        hPres hGood us0 H_tc0 Fr0 hus0L hus0Ok hInv0 (.sort uE0) hLive0 H' (.sort uE') hLh' hLive'
      injection hEq0 with hUEq; subst hUEq
      refine ⟨resLvl, huL0, hwf0, fun us hlen hok => ?_⟩
      obtain ⟨H_tcU, FrU, hInvU, hResU⟩ := hAll2 ⟨us, hlen, hok⟩
      obtain ⟨uEU, uU, _, hLiveU, huLU, hBuU⟩ := hResU hrNe
      have hEqU : LkExpr.sort uE' = .sort uEU :=
        hPres hGood us H_tcU FrU hlen hok hInvU (.sort uEU) hLiveU H' (.sort uE') hLh' hLive'
      injection hEqU with hUEqU; subst hUEqU
      rw [huL0] at huLU; cases huLU; exact hBuU)
  refine ⟨_, hConj hSafe hSem, fun se m' ⟨⟨te', H', ext', td', hPost, h0, hne⟩, hSemOk⟩ => ?_⟩
  refine ⟨te', H', ext', td', hPost, h0, fun hseNe => ?_⟩
  obtain ⟨hte0, uE, hLive'⟩ := hne hseNe
  have hPre' := v2Obs_tcPost_to_tcPre hPre.1 hPre.2.1 hPre.2.2.1 hPost
  have hLh' : LkLiveHeapInv rt H' m' :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hPre'.2.2.2.2.2.2.2.2.2.2.2)
      hPre'.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  obtain ⟨resLvl, huL, hwf, hBAll⟩ := hSemOk hseNe H' uE hLh' hLive'
  exact ⟨hte0, uE, resLvl, hLive', huL, hwf, hBAll⟩

/-- Fast-path `lk_v2_ind_tc_ensure_sort` stepper when `curE = .sort u0` (`v2ObsEnsureSortEasySpec`
+ `TcCastMeta.sort_inv`): preserves `u0` and `curV = .sort resLvl` identically! -/
public theorem v2Obs_indTcEnsureSort_sort_step {Frame : Type} {InBound : Nat → Prop}
    {budSub : VBudget} {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {rt pool st envRaw stRaw lh ln cur : BitVec 64} {tmpErr : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {lps : List LkName} {Δ : VLCtx}
    {u0 : LkLevel} {curV : VExpr}
    {okInd : List Nat → Prop} {okV : List LkName → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {lctxOk : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop}
    {F : Mem 64 → Prop} {m : Mem 64} {Γc : Env}
    (hCal : V2IndObsStage1Callees InBound budSub env oc lkenv rt pool lps okInd okV invH lctxOk Γc)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext envData td lctxN rest F m)
    (hLive : LiveExprIn H cur (.sort u0))
    (hReach : HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))) cur)
    (hTr : TrExprS env lkenv lps Δ (.sort u0) curV)
    (hTyped : ∀ us, us.length = lps.length → okInd us →
      let v := fun i => us.getD i 0
      ∃ A, HasTypeCastB InBound budSub env oc lps.length v Δ.toVCtx curV A) :
    v2Call1 Γc "lk_v2_ind_tc_ensure_sort" [i64, i64] i64 (st, cur, ())
      (fun se m' =>
        ∃ tmpErr' H' ext' td',
          v2IndTcPost st rt pool envRaw stRaw lh ln se tmpErr' H H' ext ext' envData td'
            lctxN rest F m' ∧
          (se = 0#64 → tmpErr' ≠ 0#32) ∧
          (se ≠ 0#64 → tmpErr' = 0#32 ∧
            ∃ resLvl : VLevel,
              curV = .sort resLvl ∧
              LiveExprIn H' se (.sort u0) ∧ lkLevelToVLevel lps u0 = some resLvl ∧
              resLvl.WF lps.length ∧
              ∀ us, us.length = lps.length → okInd us →
                InBound (resLvl.eval (fun i => us.getD i 0)))) m := by
  have hCal' := hCal
  obtain ⟨_, _, ⟨_, _, hTcAll⟩, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, hMkL, _, _, _, _, _, _, _, _, _, _⟩ := hCal'
  cases hTr with
  | @sort _ _ resLvl huL =>
    refine v2Obs_call1_of_has hMkL.2.2.2
      ⟨envRaw, stRaw, lh, ln, tmpErr, H, ext, envData, td, lctxN, rest, u0, F,
       hPre, hLive, hReach, fun se te' H' ext' td' m' hp h0 hne =>
         ⟨te', H', ext', td', hp, h0, fun hseNe =>
           let ⟨hte0, _, hL'⟩ := hne hseNe
           ⟨hte0, resLvl, rfl, hL', huL, lkLevelToVLevel_wf huL, fun us hlen hok => by
             obtain ⟨_, hA⟩ := hTyped us hlen hok
             have hmE := (hTcAll us hlen hok).1
             exact hmE.inBound_wf.2.2 (Nat.le_succ _) (hmE.sort_inv hA)⟩⟩⟩

/-! ## 5. Domain-Preservation, Env-Table, & Full Compiled Stage-1 Walk -/

/-- Split a `64`-bit array `array64 p xs` at index `i < xs.length` for read/write updates. -/
public theorem v2Obs_array64_split_idx : ∀ (xs : List (BitVec 64)) (p : BitVec 64) (i : Nat)
    (hi : i < xs.length) (v : BitVec 64),
    ∃ R : Mem 64 → Prop,
      array64 p xs = (cell64 (p + BitVec.ofNat 64 (i * 8)) (xs[i]'hi) ⋆ R) ∧
      array64 p (xs.set i v) = (cell64 (p + BitVec.ofNat 64 (i * 8)) v ⋆ R)
  | [], _, _, hi, _ => False.elim (Nat.not_lt_zero _ hi)
  | x :: xs, p, 0, _, v => by
    refine ⟨array64 (p + 8#64) xs, ?_, ?_⟩ <;>
      · funext m; simp [array64_cons, List.set]
  | x :: xs, p, i + 1, hi, v => by
    obtain ⟨R, h1, h2⟩ := v2Obs_array64_split_idx xs (p + 8#64) i (by simp at hi; omega) v
    have hOff : p + 8#64 + BitVec.ofNat 64 (i * 8) = p + BitVec.ofNat 64 ((i + 1) * 8) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    refine ⟨cell64 p x ⋆ R, ?_, ?_⟩
    · funext m; apply propext
      simp only [array64_cons, List.getElem_cons_succ, show (8 : BitVec 64) = 8#64 from rfl,
        h1, hOff]
      constructor <;> intro h <;> fperm h
    · funext m; apply propext
      simp only [List.set, array64_cons, show (8 : BitVec 64) = 8#64 from rfl, h2, hOff]
      constructor <;> intro h <;> fperm h

private theorem v2Obs_bagOfEnvSlots_pos_s1 {es : List LkEnvSlot} {e : LkEnvSlot}
    (hm : e ∈ es) (hu : (e.state &&& 3#64) = 1#64) : 0 < bagOfEnvSlots es e.name := by
  induction es with
  | nil => cases hm
  | cons x xs ih =>
    simp only [List.mem_cons] at hm; dsimp only [bagOfEnvSlots]
    rcases hm with rfl | hm'
    · rw [ite_eq_left hu]; dsimp only [bagAdd, bagSingle]; simp only [ite_true]; omega
    · have hih := ih hm'
      by_cases hx : (x.state &&& 3#64) = 1#64
      · rw [ite_eq_left hx]; dsimp only [bagAdd, bagSingle]; omega
      · rw [ite_eq_right hx]; exact hih

/-- Preserve `V2IndObsEnvTableAligned` across any heap step extending `envData.bag`. -/
public theorem v2Obs_envTableAligned_of_leOn {rt envRaw : BitVec 64} {H0 H' : LkHeapMap}
    {ext0 ext' : AllocMap} {R0 R' : Bag} {ed : LkDecodeEnvData} {lkenv : LkEnv}
    {F0 F' : Mem 64 → Prop} {m m' : Mem 64}
    (hEnv0 : sfSafeEnvInv (H0, ext0) envRaw ed)
    (hLe : LkHeapLeOn (HeapReach H0 (rcSupp ed.bag)) H0 H')
    (hInv0 : v2HeapInv H0 (bagAdd ed.bag R0))
    (hInv' : v2HeapInv H' (bagAdd ed.bag R'))
    (hm0 : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆ ed.mem (H0, ext0) envRaw ⋆ F0) m)
    (hm' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ ed.mem (H', ext') envRaw ⋆ F') m')
    (hAl : V2IndObsEnvTableAligned m ed lkenv) :
    V2IndObsEnvTableAligned m' ed lkenv := by
  unfold V2IndObsEnvTableAligned at hAl ⊢
  by_cases hloc : ed.cap ≠ 0#64 ∧ ed.es ≠ 0#64
  · rw [ite_eq_left hloc] at hAl ⊢
    obtain ⟨kns, _, hpow, hclt, hsl, _, hMeta0, hIff⟩ := hAl
    obtain ⟨_, _, _, _, _, htok, _, _, _, _, hOcc, _, _⟩ := hEnv0.2.2 hloc.2
    have hSlots' : ∃ Rs', (lkEnvSlots ed.es ed.slots ⋆ Rs') m' := by
      obtain ⟨mE, mRest, hu, hd, hEm, _⟩ := sep_iff.mp (by fperm hm' :
        (ed.mem (H', ext') envRaw ⋆ (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ F')) m')
      unfold LkDecodeEnvData.mem at hEm; rw [ite_eq_right hloc.2, htok] at hEm
      rcases hEm with ⟨_, _, hMemE⟩
      refine ⟨_, by have hComb := sep_iff.mpr ⟨mE, mRest, hu, hd, hMemE, rfl⟩; fperm hComb⟩
    obtain ⟨Rs', hRs'⟩ := hSlots'
    refine ⟨kns, Rs', hpow, hclt, hsl, hRs', ?_, hIff⟩
    intro i hi hused
    obtain ⟨nm, hkns, hne, hUp0⟩ := hMeta0 i hi hused
    have hMemS : ed.slots[i]'hi ∈ ed.slots := List.getElem_mem hi
    obtain ⟨nm0, _, hNm0, _, _, _⟩ := hOcc _ hMemS hused
    have hEdPos : 0 < ed.bag (ed.slots[i]'hi).name := v2Obs_bagOfEnvSlots_pos_s1 hMemS hused
    have hBagPos : 0 < bagAdd ed.bag R0 (ed.slots[i]'hi).name := by dsimp only [bagAdd]; omega
    have hBagPos' : 0 < bagAdd ed.bag R' (ed.slots[i]'hi).name := by dsimp only [bagAdd]; omega
    have hUp0' : UpNameAt m (ed.slots[i]'hi).name nm0 :=
      v2Obs_upNameAt_of_twoZone hInv0 (by fperm hm0) hNm0 (TwoZoneReach.root hBagPos)
    have hNmEq : nm0 = nm := upNameAt_det hUp0' hUp0
    subst hNmEq
    have hNm' : LiveNameIn H' (ed.slots[i]'hi).name nm0 :=
      liveNameIn_mono_on hLe (heapClosed_reach H0 _) (TwoZoneReach.root hEdPos) hNm0
    have hUp' : UpNameAt m' (ed.slots[i]'hi).name nm0 :=
      v2Obs_upNameAt_of_twoZone hInv' (by fperm hm') hNm' (TwoZoneReach.root hBagPos')
    exact ⟨nm0, hkns, hne, hUp'⟩
  · rw [ite_eq_right hloc] at hAl ⊢; exact hAl

/-- Exact Stage-1 target postcondition: on `r.1 = 0#32`, exports `params`, `indices`, `resLvl`
satisfying BOTH `v2Stage1CheckOkCastB` AND full Stage-3-ready `V2IndObsSt1`. -/
@[expose] public def v2ObsStage1TargetPost (InBound : Nat → Prop) (budSub : VBudget)
    (env : Spec.VEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (rt pool st : BitVec 64) (lps : List LkName) (lkIt : LkInductiveType)
    (okInd : List Nat → Prop) : Post [i32] :=
  fun r m1 => r.1 = 0#32 →
    ∃ (params indices : List VExpr) (resLvl : VLevel),
      v2Stage1CheckOkCastB InBound budSub env oc lkenv lps lkIt params indices resLvl okInd ∧
      V2IndObsSt1 env lkenv rt pool st lps lkIt params indices resLvl okInd m1

/-- Build `v2IndCheckTypeTail` for ANY nonzero error code `rc0 ≠ 0#32` (cleaning up `cur` and
saved `lctx` if needed, returning `rc0 ≠ 0#32` so `v2ObsStage1TargetPost` closes vacuously). -/
public theorem v2Obs_checkTypeTail_err {Γc : Env} {st rt pool envRaw stRaw lh ln : BitVec 64}
    {cur i sh sn nidx : BitVec 64} {hs rc0 te : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]}
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hrc0 : rc0 ≠ 0#32)
    (hQerr : ∀ m', Q (rc0, ()) m')
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN
      (bagAdd (v2BagOfOptPtr cur) (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) rest else rest))
      F m) :
    v2IndCheckTypeTail Γc st rt Q cur i nidx sh sn hs rc0 m := by
  unfold v2IndCheckTypeTail; dsimp only; rw [ite_eq_right hrc0, ite_eq_right hrc0]
  have hAfterDec : ∀ (H1 : LkHeapMap) (m1 : Mem 64),
      v2IndTcPre st rt pool envRaw stRaw lh ln te H1 ext envData td lctxN
        (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) rest else rest) F m1 →
      (if hs ≠ 0#32 then
        v2Rd64 (st + 168#64) (fun oldH =>
          v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
            (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ())
              (fun _ => v2IndCheckTypeFinish Γc st rt nidx rc0 Q)))) m1
      else v2IndCheckTypeFinish Γc st rt nidx rc0 Q m1) := fun H1 m1 hP1 => by
    by_cases hhs : hs ≠ 0#32
    · rw [ite_eq_left hhs] at hP1 ⊢
      obtain ⟨_, _, _, _, _, _, _, hLctx1, hInv1, hSp1, _, hm1⟩ := hP1
      have hm1Sp : (cell64 (st + 168#64) lh ⋆ cell64 (st + 176#64) ln ⋆
          (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
           td.mem (H1, ext) stRaw rt pool envRaw ⋆ envData.mem (H1, ext) envRaw ⋆
           cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
           cell64 (st + 184#64) pool ⋆
           sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)) m1 := by
        unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm1
        rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
          show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
          show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hm1
        fperm hm1
      refine ⟨lh, _, by fperm hm1Sp, ?_⟩
      refine ⟨lh, _, by fperm hm1Sp, fun m2 hm2 => ?_⟩
      refine ⟨ln, _, by fperm hm2, fun m3 hm3 => ?_⟩
      have hSp3 : v2ExtFramedSplit ext 0#64 stRaw envRaw envData td
          (v2IndTcOuterMem st rt pool envRaw stRaw sh sn te F) :=
        v2Obs_extSplit_dom_eq hSp1 fun q mx hmx h1 => by
          refine v2Obs_cell64_dom_eq (st + 168#64) lh sh
            (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
              cell64 (st + 176#64) sn ⋆ cell64 (st + 184#64) pool ⋆
              sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F) mx
            (by unfold v2IndTcOuterMem sfLocalCtxMem at hmx
                rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                  show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                  show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hmx
                fperm hmx) fun mA hmA => ?_
          exact v2Obs_cell64_dom_eq (st + 176#64) ln sn
            (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
              cell64 (st + 168#64) lh ⋆ cell64 (st + 184#64) pool ⋆
              sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F) mA (by fperm hmA)
            fun mB hmB => h1 mB (by
              unfold v2IndTcOuterMem sfLocalCtxMem
              rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                show (168#64 : BitVec 64) + 16#64 = 184#64 by decide]; fperm hmB)
      have hFr3 : LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw sh sn te H1 ext envData
          td F) :=
        fun q c hq mx hmx => v2ExtFramed_of_split (H := H1) (rt := rt) (pool := pool)
          hSp3 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx)
      have hm3Tz : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
          v2IndTcSliceMem st rt pool envRaw stRaw sh sn te H1 ext envData td F) m3 := by
        unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem
        rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
          show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
          show (168#64 : BitVec 64) + 16#64 = 184#64 by decide]; fperm hm3
      have hLhNe : lh ≠ 0#64 := by
        cases hLctx1 with
        | nil => decide
        | cons _ hc _ _ => exact hc.1
      have hInv1' : v2HeapInv H1 (rcAdd1 (bagAdd td.bag (bagAdd envData.bag
          (bagAdd (v2BagOfOptPtr sh) rest))) lh) := by
        have hEq : rcAdd1 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr sh) rest)))
            lh = bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr sh) rest))) := by
          funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLhNe]
          simp only [bagSingle]; split <;> omega
        exact hEq ▸ hInv1
      refine ⟨_, hDec (rt, lh, ()) m3 _ _ (v2HeapInv_dec hFr3 hInv1' hm3Tz
        fun _ _ m4 _ _ _ _ => by
          unfold v2IndCheckTypeFinish; rw [ite_eq_left hrc0]; exact hQerr m4),
        fun _ _ h => h⟩
    · rw [ite_eq_right hhs]; unfold v2IndCheckTypeFinish; rw [ite_eq_left hrc0]; exact hQerr m1
  by_cases hcur0 : cur ≠ 0#64
  · rw [ite_eq_left hcur0]
    have hPre' := hPre
    obtain ⟨hrtNe, hCtxNe, hLctxNe, hEnv, hTc, hAr, hNg, hLctx, hInv, hSp, hFr, hm⟩ := hPre'
    have hInvC : v2HeapInv H (rcAdd1 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) rest else rest)))) cur) := by
      have hEq : rcAdd1 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
          (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) rest else rest)))) cur =
          bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr cur)
              (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) rest else rest)))) := by
        funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcur0]
        simp only [bagSingle]; split <;> omega
      exact hEq ▸ hInv
    refine ⟨_, hDec (rt, cur, ()) m _ _ (v2HeapInv_dec hFr hInvC hm fun _ H1 m1 hle _ hInv1 hm1 =>
      hAfterDec H1 m1 (v2Obs_tcPre_of_heapStep_s1 hPre
        (hle.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
        hInv1 hm1)), fun _ _ h => h⟩
  · rw [ite_eq_right hcur0]
    have hcurEq : cur = 0#64 := Classical.not_not.mp hcur0
    subst hcurEq
    have hPre' : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN
        (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) rest else rest) F m := by
      have hEq : bagAdd (v2BagOfOptPtr 0#64)
          (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) rest else rest) =
          (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) rest else rest) := by
        funext q; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
      exact hEq ▸ hPre
    exact hAfterDec H m hPre'

/-- Any non-null entry `arr[k]` within the first `n` slots has positive count in
`v2BagOfArrPrefix n arr`. -/
public theorem v2Obs_bagOfArrPrefix_pos : ∀ {n k : Nat} {arr : List (BitVec 64)},
    k < n → ∀ (hkl : k < arr.length), arr[k]'hkl ≠ 0#64 →
    0 < v2BagOfArrPrefix n arr (arr[k]'hkl)
  | 0, _, _, hk, _, _ => False.elim (Nat.not_lt_zero _ hk)
  | _ + 1, _, [], _, hkl, _ => False.elim (Nat.not_lt_zero _ hkl)
  | _ + 1, 0, x :: _, _, _, hne => by
    simp only [v2BagOfArrPrefix, bagAdd, v2BagOfOptPtr, List.getElem_cons_zero] at hne ⊢
    rw [ite_eq_right hne]; simp only [bagSingle, ↓reduceIte]; omega
  | n + 1, k + 1, _ :: xs, hk, hkl, hne => by
    simp only [v2BagOfArrPrefix, bagAdd, List.getElem_cons_succ] at hne ⊢
    have ih := v2Obs_bagOfArrPrefix_pos (n := n) (k := k) (arr := xs)
      (by omega) (by simp at hkl; omega) hne
    omega

private theorem v2Obs_checkTypeFinish_pack {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx ngIdx :
      BitVec 64}
    {lhF lnF lvls rnm rlP ic nidx : BitVec 64}
    {nz isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 te2 : BitVec 32}
    {par ta seen0 added0 idx0 min0 : List (BitVec 64)} {H H5 H14 : LkHeapMap} {ext2 : AllocMap}
    {envData : LkDecodeEnvData} {td2 : LkDecodeTcStateData} {lctxNSav : List (BitVec 64)}
    {pfxNm : LkName} {parFids : List LkName} {Δpar : VLCtx}
    {rest : Bag} {lps : List LkName} {lkIt : LkInductiveType}
    {uE : LkLevel} {resLvl : VLevel} {params indices : List VExpr}
    {okInd : List Nat → Prop} {F : Mem 64 → Prop} {m m15 : Mem 64}
    (hNonEmpty : ∃ us0, us0.length = lps.length ∧ okInd us0)
    (hLpsNd : lps.Nodup) (hPiSort : v2ObsIsPiSort lkIt.type = true)
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64)
    (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hncEq : nctors.toNat = lkIt.ctors.length)
    (hncLe : lkIt.ctors.length ≤ 64) (hniLe : nidx.toNat ≤ 16)
    (hparL : par.length = 16) (htaL : ta.length = 32)
    (hseenL : seen0.length = 64) (haddL : added0.length = 68)
    (hidxL : idx0.length = 16) (hminL : min0.length = 64)
    (hngLe : ngIdx.toNat + 5000000 ≤ 0xFFFFFFFF)
    (hFr1 : lkenv.find? lkIt.name = none)
    (hFr2 : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none)
    (hHook : V2IndObsHookGuard env lkenv lps nparams.toNat lkIt)
    (hParLen : nparams.toNat = params.length) (hIdxLen : nidx.toNat = indices.length)
    (hParFidsLen : parFids.length = nparams.toNat)
    (hΔparCtx : Δpar.toVCtx = params.reverse)
    (hΔparLu : ∀ k (_hk : k < nparams.toNat) (hkf : k < parFids.length),
      Δpar.lookupFVar (parFids[k]'hkf) = some (.bvar (nparams.toNat - 1 - k)))
    (hΔparLam : ∀ entry ∈ Δpar.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False)
    (hResWf : resLvl.WF lps.length) (hResTr : lkLevelToVLevel lps uE = some resLvl)
    (hResBAll : ∀ us, us.length = lps.length → okInd us →
      InBound (resLvl.eval (fun j => us.getD j 0)))
    (hNzSound : nz ≠ 0#32 → resLvl.IsNotZero)
    (hIndTr : TrExprS env lkenv lps .empty lkIt.type
      (VExpr.foralls (params ++ indices) (.sort resLvl)))
    (hTeleAll : ∀ us, us.length = lps.length → okInd us →
      let v := fun j => us.getD j 0
      V2IndObsTeleWFCastB InBound budSub env oc lps.length v [] params ∧
      V2IndObsTeleWFCastB InBound budSub env oc lps.length v params.reverse indices)
    (hSavLctx : LiveLctxChainMemSafe H lctxNSav lhF)
    (hParFvars : ∀ k (_hk : k < nparams.toNat) (hkl : k < par.length) (hkf : k < parFids.length),
      LiveExprIn H (par[k]'hkl) (.fvar (parFids[k]'hkf)) ∧
      v2FvarInLctx H lctxNSav (parFids[k]'hkf))
    (hParLctx : V2IndObsParLctxOk env lkenv lps params H lctxNSav par)
    (hFreshAt : v2ObsLctxFreshAt pfxNm ngIdx H lctxNSav)
    (hLctxNd : v2ObsLctxNoDup H lctxNSav)
    (hLps : LiveLpsIn H lparams lps)
    (hIndT : LkInductiveType.Realizes H LkPersistMap.empty lkIt indType)
    (hIndNm : LiveNameIn H indName lkIt.name)
    (hOrig : LiveExprIn H origTy lkIt.type)
    (hCtors : LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty)
      lkIt.ctors ctors)
    (hPfx : LiveNameIn H ngPfx pfxNm)
    (hRnm : LiveNameIn H rnm (LkName.str lkIt.name "rec".toUTF8.toList)) (hRnmNe : rnm ≠ 0#64)
    (hLvls : LiveLevelsIn H lvls (lps.map LkLevel.param)) (hLvlsNe : lvls ≠ 0#64)
    (hRlLive5 : LiveLevelIn H5 rlP uE)
    (hic0 : ic ≠ 0#64)
    (hicL : LiveExprIn H14 ic (.const lkIt.name (lps.map LkLevel.param)))
    (hRkeepReach : let Rk := bagAdd (v2BagOfOptPtr ngPfx) rest
      HeapReach H (rcSupp Rk) lparams ∧ HeapReach H (rcSupp Rk) indType ∧
      HeapReach H (rcSupp Rk) indName ∧ HeapReach H (rcSupp Rk) origTy ∧
      HeapReach H (rcSupp Rk) ctors)
    (hAlH : ∃ ext0 R0 F0, sfSafeEnvInv (H, ext0) envRaw envData ∧
      v2HeapInv H (bagAdd envData.bag R0) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext0 ⋆ envData.mem (H, ext0) envRaw ⋆ F0) m ∧
      V2IndObsEnvTableAligned m envData lkenv)
    (hLe014 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF)
        (bagAdd (v2BagOfArrPrefix nparams.toNat par)
          (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
            (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))) H H14)
    (hLe514 : LkHeapLeOn (HeapReach H5 (rcSupp (bagAdd (v2BagOfOptPtr rlP)
        (bagAdd (v2BagOfArrPrefix nparams.toNat par)
          (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
            (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) H5 H14)
    (hPre15 : v2IndTcPre st rt pool envRaw stRaw lhF lnF te2 H14 ext2 envData td2 lctxNSav
        (bagAdd (v2CtOwnedBag par nparams rnm rlP ic lvls ngPfx) rest)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngIdx nidx par ta
          (v2CtExtraMem st lparams origTy lvls rlP rnm nz nparams
            (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
             cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
             cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
             cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
             cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
             v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F)))
        m15) :
    v2ObsStage1TargetPost InBound budSub env oc lkenv rt pool st lps lkIt okInd (0#32, ())
      m15 := by
  intro _
  let Rown := bagAdd (v2BagOfArrPrefix nparams.toNat par)
    (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))
  let Rk0 := bagAdd (v2BagOfOptPtr ngPfx) rest
  have hRlNe : rlP ≠ 0#64 := (v2_liveLevel_liveObj hRlLive5).1
  have hRkSub : ∀ p, HeapReach H (rcSupp Rk0) p →
      HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF) Rown))) p :=
    fun _ hp => heapReach_mono_roots
      (fun q hq => by simp only [Rk0, Rown, rcSupp, bagAdd] at hq ⊢; omega) hp
  have hLeRk0 : LkHeapLeOn (HeapReach H (rcSupp Rk0)) H H14 :=
    hLe014.anti fun p hp => hRkSub p hp
  have hAl15 : V2IndObsEnvTableAligned m15 envData lkenv := by
    obtain ⟨ext0, R0, F0, hEnvA, hInvA, hmA, hAlA⟩ := hAlH
    obtain ⟨_, _, _, _, _, _, _, _, hInv14', _, _, hm15'⟩ := hPre15
    have hLeEd : LkHeapLeOn (HeapReach H (rcSupp envData.bag)) H H14 :=
      hLe014.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
    have hInv14Swap : v2HeapInv H14 (bagAdd envData.bag (bagAdd td2.bag
        (bagAdd (v2BagOfOptPtr lhF)
          (bagAdd (v2CtOwnedBag par nparams rnm rlP ic lvls ngPfx) rest)))) := by
      have hEq : bagAdd envData.bag (bagAdd td2.bag (bagAdd (v2BagOfOptPtr lhF)
          (bagAdd (v2CtOwnedBag par nparams rnm rlP ic lvls ngPfx) rest))) =
          bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF)
            (bagAdd (v2CtOwnedBag par nparams rnm rlP ic lvls ngPfx) rest))) := by
        funext q; simp only [bagAdd]; omega
      exact hEq ▸ hInv14'
    exact v2Obs_envTableAligned_of_leOn hEnvA hLeEd hInvA hInv14Swap hmA
      (by unfold v2IndTcSliceMem at hm15'; fperm hm15') hAlA
  have hRkeepSub : ∀ q, rcSupp Rk0 q →
      rcSupp (bagAdd (v2BagOfOptPtr lhF)
        (bagAdd (v2CtOwnedBag par nparams rnm rlP ic lvls ngPfx) rest)) q := fun q hq => by
    unfold v2CtOwnedBag; simp only [Rk0, rcSupp, bagAdd] at hq ⊢; omega
  have hLhR0 : lhF ≠ 1#64 → HeapReach H (rcSupp (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lhF) Rown))) lhF := fun hne => by
    cases hSavLctx with
    | nil => exact absurd rfl hne
    | cons _ hc _ _ =>
      exact TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
        simp only [bagSingle, ↓reduceIte]; omega)
  have hParFvars14 : ∀ k (hk : k < nparams.toNat) (hkl : k < par.length) (hkf : k < parFids.length),
      LiveExprIn H14 (par[k]'hkl) (.fvar (parFids[k]'hkf)) ∧
      v2FvarInLctx H14 lctxNSav (parFids[k]'hkf) := by
    intro k hk hkl hkf
    obtain ⟨hfv, hmem⟩ := hParFvars k hk hkl hkf
    have hpkNe : par[k]'hkl ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hfv).1
    have hpkR : HeapReach H (rcSupp (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr lhF) Rown))) (par[k]'hkl) :=
      TwoZoneReach.root (by
        have hpos : 0 < v2BagOfArrPrefix nparams.toNat par (par[k]'hkl) :=
          v2Obs_bagOfArrPrefix_pos hk hkl hpkNe
        simp only [Rown, rcSupp, bagAdd]; omega)
    refine ⟨liveExprIn_mono_on hLe014 (heapClosed_reach H _) hpkR hfv, ?_⟩
    exact v2FvarInLctx_mono (hLe014.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
      hSavLctx (fun hne => by
        cases hSavLctx with
        | nil => exact absurd rfl hne
        | cons _ hc _ _ =>
          exact TwoZoneReach.root (by
            simp only [v2BagOfOptPtr]; rw [ite_eq_right hc.1]
            simp only [bagSingle, ↓reduceIte]; omega)) hmem
  have hParLctx14 : V2IndObsParLctxOk env lkenv lps params H14 lctxNSav par :=
    v2Obs_parLctxOk_mono hLe014 hSavLctx hLhR0 (fun k hk hkl => by
      obtain ⟨hfv, _⟩ := hParFvars k (by omega) hkl (by omega)
      exact TwoZoneReach.root (by
        have hpos := v2Obs_bagOfArrPrefix_pos (n := nparams.toNat) (by omega) hkl
          (v2Obs_liveExpr_ctor_s1 hfv).1
        simp only [rcSupp, bagAdd]; omega)) hParLctx
  have hWf14 : LkHeapWf H14 := hPre15.2.2.2.2.2.2.2.2.1.1.1
  have hFreshAt14 : v2ObsLctxFreshAt pfxNm ngIdx H14 lctxNSav :=
    v2ObsLctxFreshAt_mono hLe014 hWf14 hSavLctx hLhR0 (Nat.le_refl _) hFreshAt
  have hLctxNd14 : v2ObsLctxNoDup H14 lctxNSav :=
    v2ObsLctxNoDup_mono hLe014 hWf14 hSavLctx hLhR0 hLctxNd
  refine ⟨params, indices, resLvl,
    ⟨hNonEmpty, hResWf, hFr1, hFr2, ⟨hHook.1, hHook.2.1⟩, fun us hlen hok =>
      ⟨hResBAll us hlen hok, (hTeleAll us hlen hok).1, (hTeleAll us hlen hok).2⟩⟩,
    hLpsNd, hPiSort, envRaw, stRaw, lparams, nparams, indType, indName, origTy, ctors, nctors,
    ngPfx, ngIdx, lhF, lnF, ic, nidx, lvls, rlP, rnm,
    nz, isImp0, isK0, hasPrj0, hasEta0, hasLE0, isRec0, te2, par, ta, seen0, added0, idx0, min0,
    H14, ext2, envData, td2, lctxNSav, pfxNm, uE, parFids, Δpar, rest, F,
    hst192, hst2352, hst2480, hnpLe, hParLen, hncEq, hncLe, hIdxLen, hniLe, hparL, htaL,
    hseenL, haddL, hidxL, hminL, hngLe, hParFidsLen, hΔparCtx, hΔparLu, hΔparLam,
    liveLpsIn_mono_on hLeRk0 (heapClosed_reach H _) hRkeepReach.1 hLps,
    heapReach_mono_roots hRkeepSub (heapReach_mono_leOn_sub (heapClosed_reach H _) hLeRk0
      (fun _ hq => TwoZoneReach.root hq) lparams hRkeepReach.1),
    v2Obs_indType_realizes_monoOn_s1 hLeRk0 (heapClosed_reach H _)
      hRkeepReach.2.1 hIndT,
    heapReach_mono_roots hRkeepSub (heapReach_mono_leOn_sub (heapClosed_reach H _) hLeRk0
      (fun _ hq => TwoZoneReach.root hq) indType hRkeepReach.2.1),
    liveNameIn_mono_on hLeRk0 (heapClosed_reach H _) hRkeepReach.2.2.1 hIndNm,
    heapReach_mono_roots hRkeepSub (heapReach_mono_leOn_sub (heapClosed_reach H _) hLeRk0
      (fun _ hq => TwoZoneReach.root hq) indName hRkeepReach.2.2.1),
    liveExprIn_mono_on hLeRk0 (heapClosed_reach H _) hRkeepReach.2.2.2.1 hOrig,
    heapReach_mono_roots hRkeepSub (heapReach_mono_leOn_sub (heapClosed_reach H _) hLeRk0
      (fun _ hq => TwoZoneReach.root hq) origTy hRkeepReach.2.2.2.1),
    v2Obs_listRealizes_monoOn_s1
      (P := fun H => LkConstructor.Realizes H LkPersistMap.empty)
      hLeRk0 (heapClosed_reach H _)
      (fun _ _ hq => v2Obs_ctor_realizes_monoOn_s1 hLeRk0 (heapClosed_reach H _) hq)
      hRkeepReach.2.2.2.2 hCtors,
    heapReach_mono_roots hRkeepSub (heapReach_mono_leOn_sub (heapClosed_reach H _) hLeRk0
      (fun _ hq => TwoZoneReach.root hq) ctors hRkeepReach.2.2.2.2),
    liveNameIn_mono_on hLe014 (heapClosed_reach H _)
      (by have hPfxNe : ngPfx ≠ 0#64 := by
            cases pfxNm with
            | anonymous => rw [hPfx]; decide
            | str _ _ => rcases hPfx with ⟨_, _, hc, _, _⟩; exact hc.1
            | num _ _ => rcases hPfx with ⟨_, _, hc, _, _⟩; exact hc.1
          exact TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hPfxNe]
            simp only [bagSingle, ↓reduceIte]; omega)) hPfx,
    hRnmNe,
    liveNameIn_mono_on hLe014 (heapClosed_reach H _)
      (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hRnmNe]
        simp only [bagSingle, ↓reduceIte]; omega)) hRnm,
    hLvlsNe,
    v2Obs_listRealizes_monoOn_s1 (P := fun H p u => LiveLevelIn H u p)
      hLe014 (heapClosed_reach H _)
      (fun _ _ hS hl => liveLevelIn_mono_on hLe014 (heapClosed_reach H _) hS hl)
      (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLvlsNe]
        simp only [bagSingle, ↓reduceIte]; omega)) hLvls,
    hRlNe,
    liveLevelIn_mono_on hLe514 (heapClosed_reach H5 _)
      (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hRlNe]
        simp only [bagSingle, ↓reduceIte]; omega)) hRlLive5,
    TwoZoneReach.root (by
      unfold v2CtOwnedBag; simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hRlNe]
      simp only [bagSingle, ↓reduceIte]; omega),
    hResTr, hic0, hicL, hParFvars14, hParLctx14, hFreshAt14, hLctxNd14, hNzSound, hIndTr,
    hPre15, hAl15, hHook⟩

/-- Step `v2IndCheckTypeFinish` on `rc2 = 0#32` once `lctx` is restored to `(lhF, lnF)`:
writes `st->nindices = nidx`, runs `lk_inc(indName)`, `lk_inc(lvls)`, and `lk_expr_mk_const`,
and builds BOTH `v2Stage1CheckOkCastB` AND full Stage-3-ready `V2IndObsSt1`. -/
public theorem v2Obs_checkTypeFinish_ok {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx ngIdx :
      BitVec 64}
    {lhF lnF lvls rnm rlP nidx : BitVec 64}
    {nz isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 te2 : BitVec 32}
    {par ta seen0 added0 idx0 min0 : List (BitVec 64)} {H H5 H10 : LkHeapMap} {ext2 : AllocMap}
    {envData : LkDecodeEnvData} {td2 : LkDecodeTcStateData} {lctxNSav : List (BitVec 64)}
    {pfxNm : LkName} {parFids : List LkName} {Δpar : VLCtx}
    {rest : Bag} {lps : List LkName} {lkIt : LkInductiveType}
    {uE : LkLevel} {resLvl : VLevel} {params indices : List VExpr}
    {okInd : List Nat → Prop} {F : Mem 64 → Prop} {m m10 : Mem 64} {Γc : Env}
    (hInc : Γc.Has "lk_inc" lkIncSpec)
    (hMkConst : Γc.Has "lk_expr_mk_const" v2ExprMkConstSpec)
    (hNonEmpty : ∃ us0, us0.length = lps.length ∧ okInd us0)
    (hLpsNd : lps.Nodup) (hPiSort : v2ObsIsPiSort lkIt.type = true)
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64)
    (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hncEq : nctors.toNat = lkIt.ctors.length)
    (hncLe : lkIt.ctors.length ≤ 64) (hniLe : nidx.toNat ≤ 16)
    (hparL : par.length = 16) (htaL : ta.length = 32)
    (hseenL : seen0.length = 64) (haddL : added0.length = 68)
    (hidxL : idx0.length = 16) (hminL : min0.length = 64)
    (hngLe : ngIdx.toNat + 5000000 ≤ 0xFFFFFFFF)
    (hFr1 : lkenv.find? lkIt.name = none)
    (hFr2 : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none)
    (hHook : V2IndObsHookGuard env lkenv lps nparams.toNat lkIt)
    (hParLen : nparams.toNat = params.length) (hIdxLen : nidx.toNat = indices.length)
    (hParFidsLen : parFids.length = nparams.toNat)
    (hΔparCtx : Δpar.toVCtx = params.reverse)
    (hΔparLu : ∀ k (_hk : k < nparams.toNat) (hkf : k < parFids.length),
      Δpar.lookupFVar (parFids[k]'hkf) = some (.bvar (nparams.toNat - 1 - k)))
    (hΔparLam : ∀ entry ∈ Δpar.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False)
    (hResWf : resLvl.WF lps.length) (hResTr : lkLevelToVLevel lps uE = some resLvl)
    (hResBAll : ∀ us, us.length = lps.length → okInd us →
      InBound (resLvl.eval (fun j => us.getD j 0)))
    (hNzSound : nz ≠ 0#32 → resLvl.IsNotZero)
    (hIndTr : TrExprS env lkenv lps .empty lkIt.type
      (VExpr.foralls (params ++ indices) (.sort resLvl)))
    (hTeleAll : ∀ us, us.length = lps.length → okInd us →
      let v := fun j => us.getD j 0
      V2IndObsTeleWFCastB InBound budSub env oc lps.length v [] params ∧
      V2IndObsTeleWFCastB InBound budSub env oc lps.length v params.reverse indices)
    (hSavLctx : LiveLctxChainMemSafe H lctxNSav lhF)
    (hParFvars : ∀ k (_hk : k < nparams.toNat) (hkl : k < par.length) (hkf : k < parFids.length),
      LiveExprIn H (par[k]'hkl) (.fvar (parFids[k]'hkf)) ∧
      v2FvarInLctx H lctxNSav (parFids[k]'hkf))
    (hParLctx : V2IndObsParLctxOk env lkenv lps params H lctxNSav par)
    (hFreshAt : v2ObsLctxFreshAt pfxNm ngIdx H lctxNSav)
    (hLctxNd : v2ObsLctxNoDup H lctxNSav)
    (hLps : LiveLpsIn H lparams lps)
    (hIndT : LkInductiveType.Realizes H LkPersistMap.empty lkIt indType)
    (hIndNm : LiveNameIn H indName lkIt.name)
    (hOrig : LiveExprIn H origTy lkIt.type)
    (hCtors : LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty)
      lkIt.ctors ctors)
    (hPfx : LiveNameIn H ngPfx pfxNm)
    (hRnm : LiveNameIn H rnm (LkName.str lkIt.name "rec".toUTF8.toList)) (hRnmNe : rnm ≠ 0#64)
    (hLvls : LiveLevelsIn H lvls (lps.map LkLevel.param)) (hLvlsNe : lvls ≠ 0#64)
    (hRlLive5 : LiveLevelIn H5 rlP uE)
    (hRkeepReach : let Rk := bagAdd (v2BagOfOptPtr ngPfx) rest
      HeapReach H (rcSupp Rk) lparams ∧ HeapReach H (rcSupp Rk) indType ∧
      HeapReach H (rcSupp Rk) indName ∧ HeapReach H (rcSupp Rk) origTy ∧
      HeapReach H (rcSupp Rk) ctors)
    (hAlH : ∃ ext0 R0 F0, sfSafeEnvInv (H, ext0) envRaw envData ∧
      v2HeapInv H (bagAdd envData.bag R0) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext0 ⋆ envData.mem (H, ext0) envRaw ⋆ F0) m ∧
      V2IndObsEnvTableAligned m envData lkenv)
    (hLe010 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF)
        (bagAdd (v2BagOfArrPrefix nparams.toNat par)
          (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
            (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))) H H10)
    (hLe510 : LkHeapLeOn (HeapReach H5 (rcSupp (bagAdd (v2BagOfOptPtr rlP)
        (bagAdd (v2BagOfArrPrefix nparams.toNat par)
          (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
            (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) H5 H10)
    (hPre10 : v2IndTcPre st rt pool envRaw stRaw lhF lnF te2 H10 ext2 envData td2 lctxNSav
        (bagAdd (v2BagOfOptPtr rlP)
          (bagAdd (v2BagOfArrPrefix nparams.toNat par)
            (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
              (bagAdd (v2BagOfOptPtr ngPfx) rest)))))
        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
          (v2CtExtraMem st lparams origTy lvls rlP rnm nz nparams
            (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
             cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
             cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
             cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
             cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
             v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F)))
        m10) :
    v2IndCheckTypeFinish Γc st rt nidx 0#32
      (v2ObsStage1TargetPost InBound budSub env oc lkenv rt pool st lps lkIt okInd) m10 := by
  let Rown := bagAdd (v2BagOfArrPrefix nparams.toNat par)
    (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))
  let Frest := cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
    cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
    cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
    cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
    cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
    v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
  let Ftail (icV niV : BitVec 64) :=
    v2IndPosExtraMem st pool nparams indName icV ngPfx ngIdx niV par ta
      (v2CtExtraMem st lparams origTy lvls rlP rnm nz nparams Frest)
  obtain ⟨hrt10, hCtx10, hLctx10, hEnv10, hTc10, hAr10, hNg10, hLctxC10, hInv10, hSp10, hFr10,
    hm10⟩ := hPre10
  unfold v2IndCheckTypeFinish; rw [ite_eq_right (by decide : ¬ ((0#32 : BitVec 32) ≠ 0#32))]
  have hm10Ni : (cell64 (st + 216#64) 0#64 ⋆
      (LkTwoZoneExtInv rt H10 LkPersistMap.empty ext2 ⋆
       td2.mem (H10, ext2) stRaw rt pool envRaw ⋆ envData.mem (H10, ext2) envRaw ⋆
       cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te2 ⋆
       sfLocalCtxMem (st + 168#64) lhF lnF pool ⋆
       sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
       cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
       cell64 (st + 104#64) 0#64 ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆
       array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
       v2CtExtraMem st lparams origTy lvls rlP rnm nz nparams Frest)) m10 := by
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm10; fperm hm10
  refine ⟨0#64, _, hm10Ni, fun m11 hm11 => ?_⟩
  refine ⟨indName, _, by fperm hm11, ?_⟩
  dsimp only
  have hSp11 : v2ExtFramedSplit ext2 0#64 stRaw envRaw envData td2
      (v2IndTcOuterMem st rt pool envRaw stRaw lhF lnF te2 (Ftail 0#64 nidx)) :=
    v2Obs_extSplit_dom_eq hSp10 fun q mx hmx h1 =>
      v2Obs_cell64_dom_eq (st + 216#64) 0#64 nidx
        (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te2 ⋆
          sfLocalCtxMem (st + 168#64) lhF lnF pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
          cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
          cell64 (st + 104#64) 0#64 ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆
          array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
          v2CtExtraMem st lparams origTy lvls rlP rnm nz nparams Frest) mx
        (by unfold Ftail v2IndTcOuterMem v2IndPosExtraMem at hmx; fperm hmx)
        fun m0 hm0 => h1 m0 (by unfold v2IndTcOuterMem v2IndPosExtraMem; fperm hm0)
  have hFr11 : LkExtFramed ext2 (v2IndTcSliceMem st rt pool envRaw stRaw lhF lnF te2 H10
      ext2 envData td2 (Ftail 0#64 nidx)) :=
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H10) (rt := rt) (pool := pool)
      hSp11 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx)
  have hRkSub : ∀ p, HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) p →
      HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF) Rown))) p :=
    fun _ hp => heapReach_mono_roots
      (fun q hq => by simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega) hp
  have hInm10 : LiveNameIn H10 indName lkIt.name :=
    liveNameIn_mono_on hLe010 (heapClosed_reach H _) (hRkSub _ hRkeepReach.2.2.1) hIndNm
  have hLvls10 : LiveLevelsIn H10 lvls (lps.map LkLevel.param) :=
    v2Obs_listRealizes_monoOn_s1 (P := fun H p u => LiveLevelIn H u p)
      hLe010 (heapClosed_reach H _)
      (fun _ _ hS hl => liveLevelIn_mono_on hLe010 (heapClosed_reach H _) hS hl)
      (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLvlsNe]
        simp only [bagSingle, ↓reduceIte]; omega)) hLvls
  have hm11Tz : (LkTwoZoneExtInv rt H10 LkPersistMap.empty ext2 ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lhF lnF te2 H10 ext2 envData td2
        (Ftail 0#64 nidx)) m11 := by
    unfold Ftail v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; fperm hm11
  have hInmR10 : HeapReach H10 (rcSupp (bagAdd td2.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lhF) (bagAdd (v2BagOfOptPtr rlP) Rown))))) indName :=
    heapReach_mono_roots (fun q hq => by simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe010
        (fun _ hq => TwoZoneReach.root hq) indName (hRkSub _ hRkeepReach.2.2.1))
  refine v2Call_mono (v2Obs_call0_of_has hInc
    (v2HeapInv_inc hInv10 (v2_liveName_liveObj hInm10) (Or.inr (Or.inr hInmR10)) hm11Tz
      (fun m12 hle11 hInv12 hm12 => And.intro hle11 (And.intro hInv12 hm12))))
    fun _ m12 ⟨hle11, hInv12, hm12⟩ => ?_
  have hle11On : LkHeapLeOn (HeapReach H10 (rcSupp (bagAdd td2.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lhF) (bagAdd (v2BagOfOptPtr rlP) Rown))))))
      H10 (H10.incAtN indName 1) :=
    hle11.anti fun _ _ => trivial
  refine ⟨lvls, _, by
    unfold Ftail v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm12
    fperm hm12, ?_⟩
  dsimp only
  have hLvls12 : LiveLevelsIn (H10.incAtN indName 1) lvls (lps.map LkLevel.param) :=
    v2Obs_listRealizes_monoOn_s1 (P := fun H p u => LiveLevelIn H u p)
      hle11On (heapClosed_reach H10 _)
      (fun _ _ hS hl => liveLevelIn_mono_on hle11On (heapClosed_reach H10 _) hS hl)
      (TwoZoneReach.root (by
        simp only [Rown, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLvlsNe]
        simp only [bagSingle, ↓reduceIte]; omega)) hLvls10
  have hLvlsR12 : HeapReach (H10.incAtN indName 1) (rcSupp (rcAdd1 (bagAdd td2.bag
      (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF) (bagAdd (v2BagOfOptPtr rlP) Rown))))
      indName)) lvls :=
    TwoZoneReach.root (by
      simp only [Rown, rcSupp, rcAdd1, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLvlsNe]
      simp only [bagSingle, ↓reduceIte]; split <;> omega)
  refine v2Call_mono (v2Obs_call0_of_has hInc
    (v2HeapInv_inc hInv12 (v2_liveLevels_liveObj hLvls12).2 (Or.inr (Or.inr hLvlsR12)) hm12
      (fun m13 hle12 hInv13 hm13 => And.intro hle12 (And.intro hInv13 hm13))))
    fun _ m13 ⟨hle12, hInv13, hm13⟩ => ?_
  have hle12On : LkHeapLeOn (HeapReach (H10.incAtN indName 1) (rcSupp (rcAdd1 (bagAdd td2.bag
      (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF) (bagAdd (v2BagOfOptPtr rlP) Rown))))
      indName))) (H10.incAtN indName 1) ((H10.incAtN indName 1).incAtN lvls 1) :=
    hle12.anti fun _ _ => trivial
  have hm13Sp : (cell64 (st + 64#64) indName ⋆ cell64 (st + 96#64) lvls ⋆
      (LkTwoZoneExtInv rt ((H10.incAtN indName 1).incAtN lvls 1) LkPersistMap.empty ext2 ⋆
       td2.mem (H10, ext2) stRaw rt pool envRaw ⋆ envData.mem (H10, ext2) envRaw ⋆
       cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te2 ⋆
       sfLocalCtxMem (st + 168#64) lhF lnF pool ⋆
       sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
       cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 104#64) 0#64 ⋆
       sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ cell64 (st + 216#64) nidx ⋆
       array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
       cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆
       cell64 (st + 112#64) rlP ⋆ cell64 (st + 128#64) rnm ⋆
       cell (t := i32) (st + 136#64) nz ⋆ cell64 (st + 208#64) nparams ⋆ Frest)) m13 := by
    unfold Ftail v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm13
    fperm hm13
  refine ⟨indName, _, by fperm hm13Sp, ⟨lvls, _, by fperm hm13Sp, ?_⟩⟩
  dsimp only
  have hLe1013 := LkHeapLeOn.trans hle11On
    (hle12On.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, rcAdd1] at hq ⊢; split <;> omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H10 _) hle11On
        (fun _ hq => TwoZoneReach.root hq) p hp))
  have hInm13 : LiveNameIn ((H10.incAtN indName 1).incAtN lvls 1) indName lkIt.name :=
    liveNameIn_mono_on hLe1013 (heapClosed_reach H10 _) hInmR10 hInm10
  have hLvls13 : LiveLevelsIn ((H10.incAtN indName 1).incAtN lvls 1) lvls
      (lps.map LkLevel.param) :=
    v2Obs_listRealizes_monoOn_s1 (P := fun H p u => LiveLevelIn H u p)
      hLe1013 (heapClosed_reach H10 _)
      (fun _ _ hS hl => liveLevelIn_mono_on hLe1013 (heapClosed_reach H10 _) hS hl)
      (TwoZoneReach.root (by
        simp only [Rown, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLvlsNe]
        simp only [bagSingle, ↓reduceIte]; omega)) hLvls10
  have hDep : ∀ u ∈ lps.map LkLevel.param, u.DepthBounded := fun u hu => by
    rcases List.mem_map.mp hu with ⟨_, _, rfl⟩
    simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]
  refine v2Call1_mono (v2Obs_call1_of_has
    (k := fun ic m14 => ∃ H14,
      LkHeapLeOn (HeapReach ((H10.incAtN indName 1).incAtN lvls 1)
        (rcSupp (bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF)
          (bagAdd (v2BagOfOptPtr rlP) Rown))))))
        ((H10.incAtN indName 1).incAtN lvls 1) H14 ∧
      v2HeapInv H14 (if ic = 0#64 then
        bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF)
          (bagAdd (v2BagOfOptPtr rlP) Rown)))
        else rcAdd1 (bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF)
          (bagAdd (v2BagOfOptPtr rlP) Rown)))) ic) ∧
      (ic ≠ 0#64 → LiveExprIn H14 ic (.const lkIt.name (lps.map LkLevel.param))) ∧
      (LkTwoZoneExtInv rt H14 LkPersistMap.empty ext2 ⋆
       v2IndTcSliceMem st rt pool envRaw stRaw lhF lnF te2 H10 ext2 envData td2
         (Ftail 0#64 nidx)) m14)
    hMkConst
    ⟨_, ext2, _, lkIt.name, lps.map LkLevel.param, _, hInv13, hFr11, hInm13, hLvls13,
      hDep, hm13, fun ic H14 m14 hle13 hInv14 hicL hm14 =>
        ⟨H14, hle13, hInv14, hicL, hm14⟩⟩)
    fun ic m14 ⟨H14, hle13, hInv14, hicL, hm14⟩ => ?_
  by_cases hic0 : ic = 0#64
  · rw [ite_eq_left hic0]; intro h0; exact absurd h0 (by decide)
  · rw [ite_eq_right hic0]
    have hm14Wr : (cell64 (st + 104#64) 0#64 ⋆
        (LkTwoZoneExtInv rt H14 LkPersistMap.empty ext2 ⋆
         td2.mem (H10, ext2) stRaw rt pool envRaw ⋆ envData.mem (H10, ext2) envRaw ⋆
         cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te2 ⋆
         sfLocalCtxMem (st + 168#64) lhF lnF pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
         cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
         sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ cell64 (st + 216#64) nidx ⋆
         array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
         v2CtExtraMem st lparams origTy lvls rlP rnm nz nparams Frest)) m14 := by
      unfold Ftail v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm14; fperm hm14
    refine ⟨0#64, _, hm14Wr, fun m15 hm15 => ?_⟩
    have hLe1014 := LkHeapLeOn.trans hLe1013
      (hle13.anti fun p hp => heapReach_mono_leOn_sub (heapClosed_reach H10 _) hLe1013
        (fun _ hq => TwoZoneReach.root hq) p hp)
    have hLe014 := LkHeapLeOn.trans hLe010
      (hLe1014.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe010
          (fun _ hq => TwoZoneReach.root hq) p hp))
    have hLe514 := LkHeapLeOn.trans hLe510
      (hLe1014.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H5 _) hLe510
          (fun _ hq => TwoZoneReach.root hq) p hp))
    have hInv14' : v2HeapInv H14 (bagAdd td2.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr lhF)
          (bagAdd (v2CtOwnedBag par nparams rnm rlP ic lvls ngPfx) rest)))) := by
      rw [ite_eq_right hic0] at hInv14
      have hEq : rcAdd1 (bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF)
          (bagAdd (v2BagOfOptPtr rlP) Rown)))) ic =
          bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF)
            (bagAdd (v2CtOwnedBag par nparams rnm rlP ic lvls ngPfx) rest))) := by
        funext q; unfold v2CtOwnedBag; simp only [Rown, rcAdd1, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hic0]; simp only [bagSingle]; split <;> omega
      exact hEq ▸ hInv14
    have hPre15 : v2IndTcPre st rt pool envRaw stRaw lhF lnF te2 H14 ext2 envData td2
        lctxNSav (bagAdd (v2CtOwnedBag par nparams rnm rlP ic lvls ngPfx) rest)
        (Ftail ic nidx) m15 := by
      have hP11 : v2IndTcPre st rt pool envRaw stRaw lhF lnF te2 H10 ext2 envData td2
          lctxNSav (bagAdd (v2BagOfOptPtr rlP) Rown) (Ftail 0#64 nidx) m11 :=
        ⟨hrt10, hCtx10, hLctx10, hEnv10, hTc10, hAr10, hNg10, hLctxC10, hInv10, hSp11, hFr11,
         hm11Tz⟩
      have hP14 := v2Obs_tcPre_of_heapStep_s1 hP11
        (hLe1014.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hInv14' hm14
      obtain ⟨hrt14, hCtx14, hLctx14, hEnv14, hTc14, hAr14, hNg14, hLctxC14, _, hSp14, _, _⟩ := hP14
      have hSp15 : v2ExtFramedSplit ext2 0#64 stRaw envRaw envData td2
          (v2IndTcOuterMem st rt pool envRaw stRaw lhF lnF te2 (Ftail ic nidx)) :=
        v2Obs_extSplit_dom_eq hSp14 fun q mx hmx h1 =>
          v2Obs_cell64_dom_eq (st + 104#64) 0#64 ic
            (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te2 ⋆
              sfLocalCtxMem (st + 168#64) lhF lnF pool ⋆
              sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
              cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
              sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ cell64 (st + 216#64) nidx ⋆
              array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
              v2CtExtraMem st lparams origTy lvls rlP rnm nz nparams Frest) mx
            (by unfold Ftail v2IndTcOuterMem v2IndPosExtraMem at hmx; fperm hmx)
            fun m0 hm0 => h1 m0 (by unfold Ftail v2IndTcOuterMem v2IndPosExtraMem; fperm hm0)
      have hm15' : (LkTwoZoneExtInv rt H14 LkPersistMap.empty ext2 ⋆
          v2IndTcSliceMem st rt pool envRaw stRaw lhF lnF te2 H14 ext2 envData td2
            (Ftail ic nidx)) m15 := by
        have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H10) (HB := H14))
          (by fperm hm15 : (td2.mem (H10, ext2) stRaw rt pool envRaw ⋆ _) m15)
        have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H10) (HB := H14))
          (by fperm h1 : (envData.mem (H10, ext2) envRaw ⋆ _) m15)
        unfold Ftail v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; fperm h2
      exact ⟨hrt14, hCtx14, hLctx14, hEnv14, hTc14, hAr14, hNg14, hLctxC14, hInv14', hSp15,
        fun q c hq mx hmx => v2ExtFramed_of_split (H := H14) (rt := rt) (pool := pool)
          hSp15 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm15'⟩
    exact v2Obs_checkTypeFinish_pack hNonEmpty hLpsNd hPiSort hst192 hst2352 hst2480 hnpLe
      hncEq hncLe hniLe hparL htaL hseenL haddL hidxL hminL hngLe hFr1 hFr2 hHook hParLen hIdxLen
      hParFidsLen hΔparCtx hΔparLu hΔparLam hResWf hResTr hResBAll hNzSound hIndTr hTeleAll
      hSavLctx hParFvars hParLctx hFreshAt hLctxNd hLps hIndT hIndNm hOrig hCtors hPfx hRnm
      hRnmNe hLvls hLvlsNe hRlLive5 hic0 (hicL hic0) hRkeepReach hAlH hLe014 hLe514 hPre15

#assert_std3 v2Obs_rd32_step
#assert_std3 v2Obs_twoZoneExt_level_norm_zero
#assert_std3 v2Obs_twoZoneExt_level_is_never_zero
#assert_std3 v2Obs_env_contains_aligned
#assert_std3 v2Obs_teleWFCastB_append
#assert_std3 v2Obs_teleWFCastB_pi_step
#assert_std3 v2Stage1CheckOkCastB
#assert_std3 v2Stage1CheckOkCastB_to_checkOk
#assert_std3 v2Obs_tcExprWrap_extract
#assert_std3 v2Obs_tcExprWrap_build
#assert_std3 V2IndObsStage1Callees

#assert_std3 v2Obs_listRealizes_monoOn_s1
#assert_std3 v2Obs_ctor_realizes_monoOn_s1
#assert_std3 v2Obs_indType_realizes_monoOn_s1
#assert_std3 v2Obs_liveExprIn_tag7_s1
#assert_std3 v2Obs_liveExpr_ctor_s1
#assert_std3 v2Obs_cell_dom_eq
#assert_std3 v2Obs_cell64_dom_eq
#assert_std3 v2Obs_extSplit_dom_eq
#assert_std3 v2Obs_extSplit_tmpErr_upd
#assert_std3 v2Obs_tcPre_of_heapStep_s1
#assert_std3 v2Obs_tcPost_to_tcPre
#assert_std3 v2Obs_indTcCheck_step
#assert_std3 v2Obs_indTcWhnf_step
#assert_std3 v2Obs_indTcEnsureSort_step
#assert_std3 v2Obs_indTcEnsureSort_sort_step
#assert_std3 v2Obs_array64_split_idx
#assert_std3 v2Obs_envTableAligned_of_leOn
#assert_std3 v2ObsStage1TargetPost
#assert_std3 v2Obs_checkTypeTail_err
#assert_std3 v2Obs_bagOfArrPrefix_pos
#assert_std3 v2Obs_checkTypeFinish_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage1
