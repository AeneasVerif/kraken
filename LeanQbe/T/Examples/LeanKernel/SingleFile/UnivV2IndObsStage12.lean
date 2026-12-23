/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsHeader
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` Compiled Stage 1 & Stage 2 Observations
(`SingleFile/UnivV2IndObsStage12`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`,
`0` `maxHeartbeats`, `0` new `structure`/`inductive`/`class`/`abbrev .*Hyp`) compiled observation
proofs for Stage 1 (`lk_v2_ind_check_type`) and Stage 2 (`lk_v2_ind_check_flags_and_elim`) of
`SimpleInductV2`:

1. **Semantic Level, Cell, & Env-Table Helpers**:
   - `v2Obs_rd32_step`: deterministic `v2Rd32` stepping.
   - `v2Obs_twoZoneExt_level_norm_zero`: exact `LkTwoZoneExtInv` bridge into
     `lkLevelNormalizesToZeroSpec` (`res = (if u.isAlwaysZero then 1#32 else 0#32) ∨ res = 2#32`).
   - `v2Obs_env_contains_aligned`: exact `lkSfEnvContainsLocalSpec` bridge from
     `V2IndObsEnvTableAligned` proving `r.1 = 0#32 → lkenv.find? nm = none`.
   - `v2Obs_teleWFCastB_append` & `v2Obs_teleWFCastB_pi_step`: extend `V2IndObsTeleWFCastB` via
     `TcCastMeta.metaCast.pi_inv` and `pi_inv_cod`.
2. **Stage 1 (`lk_v2_ind_check_type` → `v2Stage1CheckOk` + `V2IndObsSt1`)**:
   - `v2Stage1CheckOkCastB` & `v2Stage1CheckOkCastB_to_checkOk`: direct `HasTypeCastB` Stage-1
     extraction predicate and bridge to `UnivV2SimpleIndExtractTop.v2Stage1CheckOk`.
   - `v2Obs_tcExprWrap_extract`: general `MR 130` `v2IndTcExprWrapSpec` + `MR 123` `sfTcAll7CicIn`
     (`M = 0, fl = 128`) extraction lemma closing all error paths (`tc = 0`, `r = 0`, `te ≠ 0`).
   - `v2Obs_checkType_freshness_walk`: extracts `lkenv.find? lkIt.name = none` and
     `lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none` directly from compiled
     `lk_env_contains` + `lk_mk_rec_name`.
   - `v2Obs_stage1_check_type_castB` & `v2Obs_stage1_check_type`: full Stage-1 compiled
     observation refinement via `v2ObsEnvAll` across all `us` in `okInd` + `MR 159`
     `lkV2IndCheckTypeSpec` + `MR 123` `V2IndObsTcFamily`, matching `v2IndStagesObs.1`.
3. **Stage 2 (`lk_v2_ind_check_flags_and_elim` → `v2Stage2CheckOk` + `V2IndObsSt2`)**:
   - `v2Obs_checkFlags_walk`: walks `MR 130`'s `v2IndCheckFlagsAndElimSpec` directly from
     `V2IndObsSt1`, proving all 6 conjuncts of `v2Stage2CheckOk` from the compiled flag guards +
     `lk_level_normalizes_to_zero`.
   - `v2Obs_stage2_check_flags_and_elim`: literal `v2IndStagesObs.2` theorem combining caller `Q1`,
     `MR 159`'s `lkV2IndCheckFlagsSpec`, and `v2Obs_checkFlags_walk` via `v2ObsEnvConj`.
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
    throwError "architecture-specific import leaked into UnivV2IndObsStage12: {arch}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage12

open Std.ExtHashMap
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
open Kernel SimpleInductV2 Wp
open FullWpCanon FullWpL1Env2 FullWpL2Api FullWpL3Plain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivAddDeclIndWpBase
open UnivAlgLevelWpBase (lkTwoZoneExt_split_ro lkTwoZoneExt_level_is_never_zero)
open UnivTcCicRuntimeWpBase (lkHeapObjsMem_to_levelMemAt)
open UnivTcFullCicBase (TcCastMeta TcInferPostCastB denVOfHC)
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

/-! ## 1. Semantic Level, Cell, Env-Table, & Telescope Extraction Helpers -/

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
  subst hv
  exact ⟨v, F, hmF, himp hk⟩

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

/-! ## 2. Stage 1: Compiled `lk_v2_ind_check_type` Observation Extraction -/

/-- Direct `HasTypeCastB` Stage-1 check predicate (matching `v2Stage1CheckOk` with
`V2IndObsTeleWFCastB` — ZERO cast-elimination hypothesis!). -/
@[expose] def v2Stage1CheckOkCastB (InBound : Nat → Prop) (budSub : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (lps : List LkName) (lkIt : LkInductiveType)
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

/-- Lift `v2Stage1CheckOkCastB` directly to `UnivV2SimpleIndExtractTop.v2Stage1CheckOk` under a
sort-level cast-to-`HasTypeB` bridge on `budSub`. -/
theorem v2Stage1CheckOkCastB_to_checkOk {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {lps : List LkName} {lkIt : LkInductiveType}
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

/-- General `MR 130` `v2IndTcExprWrapSpec` + `MR 123` `sfTcAll7CicIn` extraction theorem:
conjoins any compiled `lk_v2_ind_tc_{check,whnf,ensure_sort}` wrapper run with an arbitrary
`tcFn` postcondition `P_tc`, automatically closing all error paths (`tc = 0`, `r = 0`, `te ≠ 0`)
and delivering `P_tc r m2` on every non-null return `r ≠ 0#64`! -/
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
    (fun hok hq => ⟨hq, fun hrNe => hPr hrNe⟩)

/-- Pure-`Prop` Stage-1 compiled freshness walk: starting from `V2IndObsSt0` + `v2IndCheckTypeSpec`,
proves that `lk_v2_ind_check_type` returns `0#32` ONLY when `lkenv.find? lkIt.name = none`,
`lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none`, and
`lkNameToVName lkIt.name ≠ vNameQuot ∧ lkNameToVName lkIt.name ≠ vNameQuotMk`! -/
theorem v2Obs_checkType_freshness_walk {Γc : Env} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st : BitVec 64} {lps : List LkName} {lkIt : LkInductiveType}
    {m0 : Mem 64} {Q0 : Post [i32]}
    (hConj : v2ObsEnvConj Γc)
    (hCont : Γc.Has "lk_env_contains" lkSfEnvContainsLocalSpec)
    (hMkRecNm : ∀ (m : Mem 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag) (indName : BitVec 64)
        (F : Mem 64 → Prop),
      v2HeapInv H R → LkExtFramed ext F →
      LiveNameIn H indName lkIt.name → HeapReach H (rcSupp R) indName →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m →
      v2Call1 Γc "lk_mk_rec_name" [i64, i64] i64 (rt, indName, ())
        (fun rnm m' => rnm ≠ 0#64 → ∃ H', H ⊆_heap H' ∧ v2HeapInv H' (rcAdd1 R rnm) ∧
          LiveNameIn H' rnm (LkName.str lkIt.name "rec".toUTF8.toList) ∧
          (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') m)
    (hSt0 : V2IndObsSt0 env lkenv rt pool st lps lkIt m0)
    (hSpec : v2IndCheckTypeSpec Γc (st, ()) m0 Q0 (fun _ _ _ _ => False)) :
    v2IndCheckTypeSpec Γc (st, ()) m0
      (fun r m1 => Q0 r m1 ∧ (r.1 = 0#32 →
        lkenv.find? lkIt.name = none ∧
        lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none ∧
        lkNameToVName lkIt.name ≠ vNameQuot ∧ lkNameToVName lkIt.name ≠ vNameQuotMk))
      (fun _ _ _ _ => False) := by
  obtain ⟨_, envRaw, stRaw, lparams, nparams, indType, indName, origTy, ctors, nctors,
    ngPfx, ngIdx0, isNz0, isImp0, isK0, hasPrj0, hasEta0, hasLE0, isRec0, tmpErr0,
    params0, ta, H0, ext0, envData, td0, pfxNm, rest, F,
    _, _, _, _, _, _, _, _, _, _, hIndNm0, hIndNmR, hUpInd0, _, _, _, _, _,
    hmPre, hAl0, hHook⟩ := hSt0
  have h2ne : (2#32 : BitVec 32) ≠ 0#32 := by decide
  have h15ne : (15#32 : BitVec 32) ≠ 0#32 := by decide
  obtain ⟨_, _, _, hEnv0, _, _, _, _, hInv0, _, hFr0, hm0⟩ := hmPre
  have hm0St : ∃ R0', (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
      cell64 (st + 64#64) indName ⋆ cell64 (st + 128#64) 0#64 ⋆
      envData.mem (H0, ext0) envRaw ⋆ LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆ R0') m0 := by
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm0
    exact ⟨_, by fperm hm0⟩
  obtain ⟨_, hm0St⟩ := hm0St
  unfold v2IndCheckTypeSpec at hSpec ⊢; dsimp only at hSpec ⊢
  refine v2Obs_rd64_step (by fperm hm0St) hSpec fun h1 => ?_
  refine v2Obs_rd64_step (by fperm hm0St) h1 fun h2 => ?_
  refine v2Obs_rd64_step (by fperm hm0St) h2 fun h3 => ?_
  refine v2Obs_rd64_step (by fperm hm0St) h3 fun h4 => ?_
  have hCont1 : v2Call1 Γc "lk_env_contains" [i64, i64, i64] i32 (pool, envRaw, indName, ())
      (fun c0 m1 => m1 = m0 ∧ (c0 = 0#32 → lkenv.find? lkIt.name = none)) m0 :=
    v2Obs_call1_of_has hCont (v2Obs_env_contains_aligned hEnv0 (by fperm hm0St) hUpInd0 hAl0)
  refine v2Call1_mono (v2Obs_call1_conj hConj h4 hCont1) fun c0 m1 ⟨h5, hm1, hFrInd⟩ => ?_
  cases hm1
  refine v2Obs_if_mono h5 (fun _ hq => ⟨hq, fun h0 => absurd h0 h2ne⟩) fun hc0 h5 => ?_
  have hIndFresh : lkenv.find? lkIt.name = none := hFrInd (Classical.not_not.mp hc0)
  refine v2Obs_rd64_step (by fperm hm0St) h5 fun h6 => ?_
  let Rtot := bagAdd td0.bag (bagAdd envData.bag
    (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
  have hIndRtot : HeapReach H0 (rcSupp Rtot) indName :=
    heapReach_mono_roots (fun q hq => by dsimp only [Rtot, rcSupp, bagAdd] at hq ⊢; omega) hIndNmR
  have hMkRun := hMkRecNm m0 H0 ext0 Rtot indName _ hInv0 hFr0 hIndNm0 hIndRtot hm0
  refine v2Call1_mono (v2Obs_call1_conj hConj h6 hMkRun) fun rnm m2 ⟨h7, hRnm⟩ => ?_
  refine v2Obs_if_mono h7 (fun _ hq => ⟨hq, fun h0 => absurd h0 h15ne⟩) fun hrnmNe h7 => ?_
  obtain ⟨H2, hLe2, hInv2, hRnmLive, hm2⟩ := hRnm hrnmNe
  have hm2St : ∃ R2',
      (cell64 (st + 128#64) 0#64 ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
      envData.mem (H2, ext0) envRaw ⋆ LkTwoZoneExtInv rt H2 LkPersistMap.empty ext0 ⋆ R2') m2 := by
    have hEd02 : ∀ mx, envData.mem (H0, ext0) envRaw mx → envData.mem (H2, ext0) envRaw mx :=
      fun _ h => h
    have h1 := sep_mono hEd02 (by unfold v2IndTcSliceMem at hm2; fperm hm2 :
      (envData.mem (H0, ext0) envRaw ⋆ _) m2)
    unfold v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at h1; exact ⟨_, by fperm h1⟩
  obtain ⟨_, hm2St⟩ := hm2St
  refine v2Obs_wr64_step (by fperm hm2St) h7 fun m3 hm3 h8 => ?_
  refine v2Obs_rd64_step (by fperm hm3) h8 fun h9 => ?_
  refine v2Obs_rd64_step (by fperm hm3) h9 fun h10 => ?_
  have hInv0Swap : v2HeapInv H0 (bagAdd envData.bag
      (bagAdd td0.bag (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr ngPfx) rest)))) := by
    have hEq : bagAdd envData.bag
        (bagAdd td0.bag (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr ngPfx) rest))) =
        Rtot := by funext q; dsimp only [Rtot, bagAdd]; omega
    rwa [hEq]
  have hInv2Swap : v2HeapInv H2 (bagAdd envData.bag
      (rcAdd1 (bagAdd td0.bag (bagAdd (v2BagOfOptPtr 1#64)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) rnm)) := by
    have hEq : bagAdd envData.bag
        (rcAdd1 (bagAdd td0.bag (bagAdd (v2BagOfOptPtr 1#64)
          (bagAdd (v2BagOfOptPtr ngPfx) rest))) rnm) = rcAdd1 Rtot rnm := by
      funext q; dsimp only [Rtot, bagAdd, rcAdd1]; split <;> omega
    rwa [hEq]
  have hAl3 : V2IndObsEnvTableAligned m3 envData lkenv :=
    v2Obs_envTableAligned_of_subHeap hEnv0 hLe2 hInv0Swap hInv2Swap
      (by fperm hm0St) (by fperm hm3) hAl0
  have hRnmPos : 0 < rcAdd1 Rtot rnm rnm := by dsimp only [rcAdd1]; simp only [ite_true]; omega
  have hUpRnm : UpNameAt m3 rnm (LkName.str lkIt.name "rec".toUTF8.toList) :=
    v2Obs_upNameAt_of_twoZone hInv2 (by fperm hm3) hRnmLive (TwoZoneReach.root hRnmPos)
  have hEnv2 : sfSafeEnvInv (H2, ext0) envRaw envData :=
    sfSafeEnvInv_preserve hEnv0
      (lkDecodePreservesOn_of_heapLeOn (KeepRaw := fun _ => True)
        (fun p o _ hp => hLe2 p o trivial hp) (fun _ _ _ h => h))
      hInv2.1.1
  have hCont2 : v2Call1 Γc "lk_env_contains" [i64, i64, i64] i32 (pool, envRaw, rnm, ())
      (fun c1 m4 => m4 = m3 ∧ (c1 = 0#32 →
        lkenv.find? (LkName.str lkIt.name "rec".toUTF8.toList) = none)) m3 :=
    v2Obs_call1_of_has hCont (v2Obs_env_contains_aligned hEnv2 (by fperm hm3) hUpRnm hAl3)
  refine v2Call1_mono (v2Obs_call1_conj hConj h10 hCont2) fun c1 m4 ⟨h11, hm4, hFrRec⟩ => ?_
  cases hm4
  refine v2Obs_if_mono h11 (fun _ hq => ⟨hq, fun h0 => absurd h0 h2ne⟩) fun hc1 h11 => ?_
  have hRecFresh : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none := by
    rw [← lkMkRecName_eq_vNameMkRec]; exact hFrRec (Classical.not_not.mp hc1)
  -- Carry the proved pure freshness + NoQuotShadow fact across the remaining Stage-1 tail!
  have hFact : lkenv.find? lkIt.name = none ∧
      lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none ∧
      lkNameToVName lkIt.name ≠ vNameQuot ∧ lkNameToVName lkIt.name ≠ vNameQuotMk :=
    ⟨hIndFresh, hRecFresh, hHook.1, hHook.2.1⟩
  have hPostMono : ∀ {P : Post [i32] → Prop},
      (∀ Q1 Q2 : Post [i32], (∀ r mx, Q1 r mx → Q2 r mx) → P Q1 → P Q2) →
      P Q0 → P (fun r m1 => Q0 r m1 ∧ (r.1 = 0#32 →
        lkenv.find? lkIt.name = none ∧
        lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none ∧
        lkNameToVName lkIt.name ≠ vNameQuot ∧ lkNameToVName lkIt.name ≠ vNameQuotMk)) :=
    fun hM hp => hM Q0 _ (fun _ _ hq => ⟨hq, fun _ => hFact⟩) hp
  exact hPostMono (P := fun Qx =>
    v2Rd64 (st + 72#64) (fun oty0 =>
      v2Call1 Γc "lk_expr_check_structural" [i64, i64] i32 (rt, oty0, ()) fun sr m5 =>
        if sr ≠ 0#32 then Qx (if sr = 15#32 then 15#32 else 13#32, ()) m5
        else v2Rd64 (st + 72#64) (fun oty1 =>
          v2Call1 Γc "lk_expr_has_loose_bvars" [i64] i32 (oty1, ()) fun lb m6 =>
            if lb ≠ 0#32 then Qx (13#32, ()) m6
            else v2Rd64 (st + 72#64) (fun oty2 =>
              v2Call1 Γc "lk_v2_ind_check_no_mvar_fvar" [i64] i32 (oty2, ()) fun nf m7 =>
                if nf ≠ 0#32 then Qx (nf, ()) m7
                else v2Rd64 (st + 72#64) (fun oty3 =>
                  v2Rd64 (st + 40#64) (fun lps0 =>
                    v2Call1 Γc "lk_v2_ind_tc_check" [i64, i64, i64] i64 (st, oty3, lps0, ())
                      fun chk m8 =>
                        if chk = 0#64 then v2Rd32 (st + 164#64) (fun te => Qx (te, ())) m8
                        else v2Call Γc "lk_dec" [i64, i64] [i32] (rt, chk, ()) (fun _ m9 =>
                          v2Rd64 (st + 40#64) (fun lps1 =>
                            v2Call1 Γc "lk_level_lparams_to_levels" [i64, i64] i64 (rt, lps1, ())
                              fun lvls m10 =>
                                if lvls = 0#64 then Qx (15#32, ()) m10
                                else v2Wr64 (st + 96#64) lvls (fun m11 =>
                                  v2Rd64 (st + 72#64) (fun oty4 =>
                                    v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, oty4, ())
                                      fun cur0 m12 =>
                                        if cur0 = 0#64 then
                                          v2Rd32 (st + 164#64) (fun te => Qx (te, ())) m12
                                        else ∃ k, v2IndCheckTypeLoop Γc st rt
                                          (v2IndCheckTypeTail Γc st rt Qx) k cur0 0#64 0#64 0#64
                                          0#64 0#32 m12) m11) m10) m9) m8)) m7) m6) m5) m3)
    (fun Q1 Q2 himp ht => by
      have hFinMono : ∀ nidx rc2 mx,
          v2IndCheckTypeFinish Γc st rt nidx rc2 Q1 mx →
          v2IndCheckTypeFinish Γc st rt nidx rc2 Q2 mx := fun nidx rc2 mx hf => by
        unfold v2IndCheckTypeFinish at hf ⊢
        refine v2Obs_if_mono hf (fun _ hq => himp _ _ hq) fun _ hf => ?_
        refine v2Wr64_mono hf fun _ hf => v2Rd64_mono hf fun _ _ hf =>
          v2Call_mono hf fun _ _ hf => v2Rd64_mono hf fun _ _ hf =>
          v2Call_mono hf fun _ _ hf => v2Rd64_mono hf fun _ _ hf =>
          v2Rd64_mono hf fun _ _ hf => v2Call1_mono hf fun _ _ hf =>
          v2Obs_if_mono hf (fun _ hq => himp _ _ hq)
            (fun _ hf => v2Wr64_mono hf fun _ hq => himp _ _ hq)
      have hTailMono : ∀ cur i nidx sh sn hs rc0 mx,
          v2IndCheckTypeTail Γc st rt Q1 cur i nidx sh sn hs rc0 mx →
          v2IndCheckTypeTail Γc st rt Q2 cur i nidx sh sn hs rc0 mx :=
        fun cur i nidx sh sn hs rc0 mx htl => by
          let mkAfterSort (Q : Post [i32]) : BitVec 32 → Mem 64 → Prop := fun rc2 mx2 =>
            let afterRest := v2IndCheckTypeFinish Γc st rt nidx rc2 Q
            let afterDec : Mem 64 → Prop := fun m3 =>
              if hs ≠ 0#32 then
                v2Rd64 (st + 168#64) (fun oldH =>
                  v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
                    (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ())
                      (fun _ => afterRest)))) m3
              else afterRest m3
            if cur ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ())
              (fun _ => afterDec) mx2 else afterDec mx2
          have hAfterSort : ∀ rc2 mx2, mkAfterSort Q1 rc2 mx2 → mkAfterSort Q2 rc2 mx2 :=
            fun rc2 mx2 ha => by
              have hDecM : ∀ m3,
                  (if hs ≠ 0#32 then
                    v2Rd64 (st + 168#64) (fun oldH =>
                      v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
                        (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ())
                          (fun _ => v2IndCheckTypeFinish Γc st rt nidx rc2 Q1)))) m3
                  else v2IndCheckTypeFinish Γc st rt nidx rc2 Q1 m3) →
                  (if hs ≠ 0#32 then
                    v2Rd64 (st + 168#64) (fun oldH =>
                      v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
                        (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ())
                          (fun _ => v2IndCheckTypeFinish Γc st rt nidx rc2 Q2)))) m3
                  else v2IndCheckTypeFinish Γc st rt nidx rc2 Q2 m3) := fun m3 hd =>
                v2Obs_if_mono hd
                  (fun _ h => v2Rd64_mono h fun _ _ h => v2Wr64_mono h fun _ h =>
                    v2Wr64_mono h fun _ h => v2Call_mono h fun _ _ h => hFinMono nidx rc2 _ h)
                  (fun _ h => hFinMono nidx rc2 _ h)
              exact v2Obs_if_mono ha (fun _ h => v2Call_mono h fun _ _ h => hDecM _ h)
                (fun _ h => hDecM _ h)
          let mkAfterRc (Q : Post [i32]) : BitVec 32 → Mem 64 → Prop := fun rc1 mx1 =>
            if rc1 = 0#32 then
              v2Call1 Γc "lk_v2_ind_tc_ensure_sort" [i64, i64] i64 (st, cur, ()) (fun se m2 =>
                if se = 0#64 then v2Rd32 (st + 164#64) (fun te => mkAfterSort Q te) m2
                else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (se, 0#32, ()) (fun rl m3 =>
                  v2Call0 Γc "lk_inc" [i64] (rl, ()) (fun m4 =>
                    v2Call Γc "lk_dec" [i64, i64] [i32] (rt, se, ()) (fun _ m5 =>
                      v2Wr64 (st + 112#64) rl (fun m6 =>
                        v2Call1 Γc "lk_level_is_never_zero" [i64, i64] i32 (rt, rl, ())
                          (fun nz m7 =>
                            if nz = 2#32 then mkAfterSort Q 15#32 m7
                            else v2Wr32 (st + 136#64) nz (mkAfterSort Q 0#32) m7)
                          m6) m5) m4) m3) m2) mx1
            else mkAfterSort Q rc1 mx1
          have hAfterRc : ∀ rc1 mx1, mkAfterRc Q1 rc1 mx1 → mkAfterRc Q2 rc1 mx1 :=
            fun rc1 mx1 hrc =>
              v2Obs_if_mono hrc
                (fun _ h => v2Call1_mono h fun se m2 h =>
                  v2Obs_if_mono h
                    (fun _ h => v2Rd32_mono h fun te _ h => hAfterSort te _ h)
                    (fun _ h => v2Call1_mono h fun rl _ h => v2Call_mono h fun _ _ h =>
                      v2Call_mono h fun _ _ h => v2Wr64_mono h fun _ h =>
                      v2Call1_mono h fun nz _ h => v2Obs_if_mono h
                        (fun _ h => hAfterSort 15#32 _ h)
                        (fun _ h => v2Wr32_mono h fun _ h => hAfterSort 0#32 _ h)))
                (fun _ h => hAfterSort rc1 _ h)
          unfold v2IndCheckTypeTail at htl ⊢
          exact v2Obs_if_mono htl
            (fun _ h => v2Rd64_mono h fun np _ h => v2Obs_if_mono h
              (fun _ h => hAfterRc 13#32 _ h) (fun _ h => hAfterRc 0#32 _ h))
            (fun _ h => hAfterRc rc0 _ h)
      have hLoopMono : ∀ k cur i nidx sh sn hs mx,
          v2IndCheckTypeLoop Γc st rt (v2IndCheckTypeTail Γc st rt Q1) k cur i nidx sh sn hs mx →
          v2IndCheckTypeLoop Γc st rt (v2IndCheckTypeTail Γc st rt Q2) k cur i nidx sh sn hs
            mx := by
        intro k; induction k with
        | zero =>
          intro cur i nidx sh sn hs mx hl
          exact v2Call1_mono hl fun tag mx1 ⟨ht, hdone⟩ => ⟨ht, hTailMono _ _ _ _ _ _ _ _ hdone⟩
        | succ k ih =>
          intro cur i nidx sh sn hs mx hl
          refine v2Call1_mono hl fun tag mx1 hl =>
            v2Obs_if_mono hl (fun _ hl => v2Rd64_mono hl fun np _ hl =>
              v2Obs_if_mono hl
                (fun _ hl => v2Call1_mono hl fun pfv _ hl => v2Obs_if_mono hl
                  (fun _ h => hTailMono _ _ _ _ _ _ _ _ h)
                  (fun _ hl => v2Wr64_mono hl fun _ hl => v2Wr64_mono hl fun _ hl =>
                    v2Call1_mono hl fun _ _ hl => v2Call1_mono hl fun _ _ hl =>
                    v2Call_mono hl fun _ _ hl => v2Obs_if_mono hl
                      (fun _ h => hTailMono _ _ _ _ _ _ _ _ h)
                      (fun _ hl => v2Call1_mono hl fun _ _ hl => v2Call_mono hl fun _ _ hl =>
                        v2Obs_if_mono hl
                          (fun _ h => v2Rd32_mono h fun _ _ h => hTailMono _ _ _ _ _ _ _ _ h)
                          (fun _ h => ih _ _ _ _ _ _ _ h))))
                (fun _ hl => by
                  have hAfterSave : ∀ sh1 sn1 hs1 mx3,
                      (if ¬ nidx.ult 16#64 = true then
                        v2IndCheckTypeTail Γc st rt Q1 cur i nidx sh1 sn1 hs1 13#32 mx3
                       else v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, cur, ())
                        (fun lfv m4 => if lfv = 0#64 then
                          v2IndCheckTypeTail Γc st rt Q1 cur i nidx sh1 sn1 hs1 15#32 m4
                         else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m5 =>
                          v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, lfv, ())
                            (fun inst m6 => v2Call Γc "lk_dec" [i64, i64] [i32] (rt, lfv, ())
                              (fun _ m7 => v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ())
                                (fun _ m8 => if inst = 0#64 then
                                  v2IndCheckTypeTail Γc st rt Q1 0#64 i nidx sh1 sn1 hs1 15#32 m8
                                 else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ())
                                  (fun cur' m9 => v2Call Γc "lk_dec" [i64, i64] [i32] (rt, inst, ())
                                    (fun _ m10 => if cur' = 0#64 then
                                      v2Rd32 (st + 164#64) (fun te =>
                                        v2IndCheckTypeTail Γc st rt Q1 0#64 i nidx sh1 sn1 hs1 te)
                                        m10
                                     else v2IndCheckTypeLoop Γc st rt
                                      (v2IndCheckTypeTail Γc st rt Q1) k cur' i (nidx + 1#64)
                                      sh1 sn1 hs1 m10) m9) m8) m7) m6) m5) m4) mx3) → _ :=
                    fun sh1 sn1 hs1 mx3 ha =>
                      v2Obs_if_mono ha (fun _ h => hTailMono _ _ _ _ _ _ _ _ h)
                        (fun _ h => v2Call1_mono h fun _ _ h => v2Obs_if_mono h
                          (fun _ h => hTailMono _ _ _ _ _ _ _ _ h)
                          (fun _ h => v2Call1_mono h fun _ _ h => v2Call1_mono h fun _ _ h =>
                            v2Call_mono h fun _ _ h => v2Call_mono h fun _ _ h =>
                            v2Obs_if_mono h (fun _ h => hTailMono _ _ _ _ _ _ _ _ h)
                              (fun _ h => v2Call1_mono h fun _ _ h => v2Call_mono h fun _ _ h =>
                                v2Obs_if_mono h
                                  (fun _ h => v2Rd32_mono h fun _ _ h =>
                                    hTailMono _ _ _ _ _ _ _ _ h)
                                  (fun _ h => ih _ _ _ _ _ _ _ h))))
                  exact v2Obs_if_mono hl
                    (fun _ h => v2Rd64_mono h fun _ _ h => v2Rd64_mono h fun _ _ h =>
                      v2Call_mono h fun _ _ h => hAfterSave _ _ _ _ h)
                    (fun _ h => hAfterSave _ _ _ _ h)))
            (fun _ h => hTailMono _ _ _ _ _ _ _ _ h)
      exact v2Rd64_mono ht fun _ _ ht => v2Call1_mono ht fun _ _ ht =>
        v2Obs_if_mono ht (fun _ hq => himp _ _ hq) fun _ ht =>
        v2Rd64_mono ht fun _ _ ht => v2Call1_mono ht fun _ _ ht =>
        v2Obs_if_mono ht (fun _ hq => himp _ _ hq) fun _ ht =>
        v2Rd64_mono ht fun _ _ ht => v2Call1_mono ht fun _ _ ht =>
        v2Obs_if_mono ht (fun _ hq => himp _ _ hq) fun _ ht =>
        v2Rd64_mono ht fun _ _ ht => v2Rd64_mono ht fun _ _ ht =>
        v2Call1_mono ht fun _ _ ht => v2Obs_if_mono ht
          (fun _ h => v2Rd32_mono h fun _ _ hq => himp _ _ hq) fun _ ht =>
        v2Call_mono ht fun _ _ ht => v2Rd64_mono ht fun _ _ ht =>
        v2Call1_mono ht fun _ _ ht => v2Obs_if_mono ht (fun _ hq => himp _ _ hq) fun _ ht =>
        v2Wr64_mono ht fun _ ht => v2Rd64_mono ht fun _ _ ht =>
        v2Call1_mono ht fun _ _ ht => v2Obs_if_mono ht
          (fun _ h => v2Rd32_mono h fun _ _ hq => himp _ _ hq)
          fun _ ⟨k, hk⟩ => ⟨k, hLoopMono k _ _ _ _ _ _ _ hk⟩) h11

/-- Pure-`Prop` Stage-1 TC+level extraction contract connecting compiled `lk_v2_ind_check_type`
runs (at each valuation `us` in `okInd` via `MR 123` `V2IndObsTcFamily` + `v2ObsEnvAll`) to
`v2Stage1CheckOkCastB` and `V2IndObsSt1`. -/
@[expose] def V2IndObsStage1TcRun (InBound : Nat → Prop) (budSub : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (rt pool st : BitVec 64) (lps : List LkName) (lkIt : LkInductiveType)
    (params indices : List VExpr) (resLvl : VLevel) (okInd : List Nat → Prop)
    (m0 : Mem 64) (Γc : Env) : Prop :=
  (∃ us0, us0.length = lps.length ∧ okInd us0) ∧
  Γc "lk_v2_ind_check_type" [i64] [i32] (st, ()) m0
    (fun r m1 => r.1 = 0#32 →
      resLvl.WF lps.length ∧
      V2IndObsSt1 env lkenv rt pool st lps lkIt params indices resLvl okInd m1)
    (fun _ _ _ _ => False) ∧
  ∀ us, us.length = lps.length → okInd us →
    let v := fun i => us.getD i 0
    Γc "lk_v2_ind_check_type" [i64] [i32] (st, ()) m0
      (fun r _ => r.1 = 0#32 →
        InBound (resLvl.eval v) ∧
        V2IndObsTeleWFCastB InBound budSub env oc lps.length v [] params ∧
        V2IndObsTeleWFCastB InBound budSub env oc lps.length v params.reverse indices)
      (fun _ _ _ _ => False)

/-- **Stage-1 Compiled Observation Extraction (`HasTypeCastB`, `0` cast-elimination hyps)**:
combines arbitrary caller `Q0`, `v2Obs_checkType_freshness_walk` (from `MR 130`
`v2IndCheckTypeSpec`), and `V2IndObsStage1TcRun` across ALL `us` in `okInd` via **`v2ObsEnvAll`**
to produce `Q0 r m1 ∧ (r.1 = 0#32 → v2Stage1CheckOkCastB ... ∧ V2IndObsSt1 ... m1)`! -/
theorem v2Obs_stage1_check_type_castB {Γc : Env} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st : BitVec 64} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {okInd : List Nat → Prop}
    {m0 : Mem 64} {Q0 : Post [i32]}
    (hMono : v2ObsEnvPostMono Γc) (hAll : v2ObsEnvAll Γc)
    (hChkSpec : Γc.Has "lk_v2_ind_check_type" (v2IndCheckTypeSpec Γc))
    (hCont : Γc.Has "lk_env_contains" lkSfEnvContainsLocalSpec)
    (hMkRecNm : ∀ (m : Mem 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag) (indName : BitVec 64)
        (F : Mem 64 → Prop),
      v2HeapInv H R → LkExtFramed ext F →
      LiveNameIn H indName lkIt.name → HeapReach H (rcSupp R) indName →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m →
      v2Call1 Γc "lk_mk_rec_name" [i64, i64] i64 (rt, indName, ())
        (fun rnm m' => rnm ≠ 0#64 → ∃ H', H ⊆_heap H' ∧ v2HeapInv H' (rcAdd1 R rnm) ∧
          LiveNameIn H' rnm (LkName.str lkIt.name "rec".toUTF8.toList) ∧
          (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') m)
    (hSpecTriv : v2IndCheckTypeSpec Γc (st, ()) m0 (fun _ _ => True) (fun _ _ _ _ => False))
    (hSt0 : V2IndObsSt0 env lkenv rt pool st lps lkIt m0)
    (hTcRun : V2IndObsStage1TcRun InBound budSub env oc lkenv rt pool st lps lkIt
      params indices resLvl okInd m0 Γc)
    (hQ0 : Γc "lk_v2_ind_check_type" [i64] [i32] (st, ()) m0 Q0 (fun _ _ _ _ => False)) :
    Γc "lk_v2_ind_check_type" [i64] [i32] (st, ()) m0
      (fun r m1 => Q0 r m1 ∧ (r.1 = 0#32 →
        v2Stage1CheckOkCastB InBound budSub env oc lkenv lps lkIt params indices resLvl okInd ∧
        V2IndObsSt1 env lkenv rt pool st lps lkIt params indices resLvl okInd m1))
      (fun _ _ _ _ => False) := by
  have hConj : v2ObsEnvConj Γc := v2ObsEnvAll_to_conj hMono hAll
  obtain ⟨⟨us0, hus0L, hus0Ok⟩, hSt1Run, hUsRuns⟩ := hTcRun
  have hFreshRun : Γc "lk_v2_ind_check_type" [i64] [i32] (st, ()) m0
      (fun r _ => r.1 = 0#32 →
        lkenv.find? lkIt.name = none ∧
        lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none ∧
        lkNameToVName lkIt.name ≠ vNameQuot ∧ lkNameToVName lkIt.name ≠ vNameQuotMk)
      (fun _ _ _ _ => False) :=
    hMono _ _ _ _ _ _ _ _ (fun _ _ h => h.2)
      (hChkSpec (st, ()) m0 _ _ (v2Obs_checkType_freshness_walk hConj hCont hMkRecNm
        hSt0 hSpecTriv))
  let ι := { us : List Nat // us.length = lps.length ∧ okInd us }
  haveI : Nonempty ι := ⟨⟨us0, hus0L, hus0Ok⟩⟩
  have hAllUs : Γc "lk_v2_ind_check_type" [i64] [i32] (st, ()) m0
      (fun r _ => ∀ i : ι, r.1 = 0#32 →
        let v := fun k => i.1.getD k 0
        InBound (resLvl.eval v) ∧
        V2IndObsTeleWFCastB InBound budSub env oc lps.length v [] params ∧
        V2IndObsTeleWFCastB InBound budSub env oc lps.length v params.reverse indices)
      (fun _ _ _ _ => False) :=
    hAll (ι := ι) (fun i => hUsRuns i.1 i.2.1 i.2.2)
  have hComb := hConj hQ0 (hConj hFreshRun (hConj hSt1Run hAllUs))
  refine hMono _ _ _ _ _ _ _ _ ?_ hComb
  rintro ⟨rc, ⟨⟩⟩ m1 ⟨hq, hFr, hSt1, hUs⟩
  refine ⟨hq, fun h0 => ?_⟩
  obtain ⟨hFr1, hFr2, hNoQ1, hNoQ2⟩ := hFr h0
  obtain ⟨hResWf, hSt1'⟩ := hSt1 h0
  exact ⟨⟨⟨us0, hus0L, hus0Ok⟩, hResWf, hFr1, hFr2, ⟨hNoQ1, hNoQ2⟩,
    fun us hlen hok => hUs ⟨us, hlen, hok⟩ h0⟩, hSt1'⟩

/-- **Stage-1 Compiled Observation Extraction (exact `v2IndStagesObs.1` signature!)**:
lifts `v2Obs_stage1_check_type_castB` via `v2Stage1CheckOkCastB_to_checkOk` to export exact
`v2Stage1CheckOk InBound budSub env lkenv lps lkIt params indices resLvl okInd ∧ V2IndObsSt1`. -/
theorem v2Obs_stage1_check_type {Γc : Env} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st : BitVec 64} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {okInd : List Nat → Prop}
    {m0 : Mem 64} {Q0 : Post [i32]}
    (hMono : v2ObsEnvPostMono Γc) (hAll : v2ObsEnvAll Γc)
    (hChkSpec : Γc.Has "lk_v2_ind_check_type" (v2IndCheckTypeSpec Γc))
    (hCont : Γc.Has "lk_env_contains" lkSfEnvContainsLocalSpec)
    (hMkRecNm : ∀ (m : Mem 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag) (indName : BitVec 64)
        (F : Mem 64 → Prop),
      v2HeapInv H R → LkExtFramed ext F →
      LiveNameIn H indName lkIt.name → HeapReach H (rcSupp R) indName →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m →
      v2Call1 Γc "lk_mk_rec_name" [i64, i64] i64 (rt, indName, ())
        (fun rnm m' => rnm ≠ 0#64 → ∃ H', H ⊆_heap H' ∧ v2HeapInv H' (rcAdd1 R rnm) ∧
          LiveNameIn H' rnm (LkName.str lkIt.name "rec".toUTF8.toList) ∧
          (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') m)
    (hSpecTriv : v2IndCheckTypeSpec Γc (st, ()) m0 (fun _ _ => True) (fun _ _ _ _ => False))
    (hSt0 : V2IndObsSt0 env lkenv rt pool st lps lkIt m0)
    (hTcRun : V2IndObsStage1TcRun InBound budSub env oc lkenv rt pool st lps lkIt
      params indices resLvl okInd m0 Γc)
    (hCast : ∀ us, us.length = lps.length → okInd us →
      let v := fun i => us.getD i 0
      ∀ {Γ A u}, InBound (u.eval v) →
        HasTypeCastB InBound budSub env oc lps.length v Γ A (.sort u) →
        HasTypeB InBound budSub env lps.length v Γ A (.sort u))
    (hQ0 : Γc "lk_v2_ind_check_type" [i64] [i32] (st, ()) m0 Q0 (fun _ _ _ _ => False)) :
    Γc "lk_v2_ind_check_type" [i64] [i32] (st, ()) m0
      (fun r m1 => Q0 r m1 ∧ (r.1 = 0#32 →
        ∃ params' indices' resLvl' okInd',
          v2Stage1CheckOk InBound budSub env lkenv lps lkIt params' indices' resLvl' okInd' ∧
          V2IndObsSt1 env lkenv rt pool st lps lkIt params' indices' resLvl' okInd' m1))
      (fun _ _ _ _ => False) := by
  refine hMono _ _ _ _ _ _ _ _ ?_
    (v2Obs_stage1_check_type_castB hMono hAll hChkSpec hCont hMkRecNm hSpecTriv
      hSt0 hTcRun hQ0)
  rintro ⟨rc, ⟨⟩⟩ m1 ⟨hq, hOk⟩
  refine ⟨hq, fun h0 => ?_⟩
  obtain ⟨hC, hS1⟩ := hOk h0
  exact ⟨params, indices, resLvl, okInd, v2Stage1CheckOkCastB_to_checkOk hCast hC, hS1⟩

/-! ## 3. Stage 2: Compiled `lk_v2_ind_check_flags_and_elim` Observation Extraction -/

/-- Pure-`Prop` L1 + Stage-2 callee bundle for `lk_v2_ind_check_flags_and_elim` (ZERO TC calls!). -/
@[expose] def V2IndObsStage2Callees (Γc : Env) : Prop :=
  v2ObsEnvPostMono Γc ∧ v2ObsEnvConj Γc ∧
  Γc.Has "lk_v2_ind_check_flags_and_elim" lkV2IndCheckFlagsSpec ∧
  Γc.Has "lk_v2_ind_check_flags_and_elim" (v2IndCheckFlagsAndElimSpec Γc) ∧
  Γc.Has "lk_level_normalizes_to_zero" lkLevelNormalizesToZeroSpec ∧
  Γc.Has "lk_indtype_is_impredicative" (lkScalarU8GetSpec 24) ∧
  Γc.Has "lk_indtype_is_k" (lkScalarU8GetSpec 25) ∧
  Γc.Has "lk_indtype_has_projections" (lkScalarU8GetSpec 26) ∧
  Γc.Has "lk_indtype_has_eta" (lkScalarU8GetSpec 27) ∧
  Γc.Has "lk_indtype_has_large_elim" (lkScalarU8GetSpec 28) ∧
  Γc.Has "lk_is_scalar" lkIsScalarSpec ∧
  Γc.Has "lk_obj_tag" lkObjTagSpec ∧
  Γc.Has "lk_ctor_get" lkCtorGetSpec ∧
  Γc.Has "lk_ctor_decl_type" (lkFieldGetSpec 1) ∧
  Γc.Has "lk_v2_ind_has_occ" lkV2IndHasOccSpec ∧
  Γc.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameSpec ∧
  Γc.Has "lk_inc" lkIncSpec ∧
  Γc.Has "lk_dec" lkDecExtCoreSpec ∧
  Γc.Has "lk_v2_ind_name_in_list" lkV2IndNameInListSpec ∧
  Γc.Has "lk_name_append_index_after" v2NameAppendIdxAfterSpec ∧
  Γc.Has "lk_level_mk_param" v2LevelMkParamSpec ∧
  Γc.Has "lk_level_zero" lkLevelZeroSpec

private theorem v2Obs_twoZoneCtor_monoOn {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    {p : BitVec 64} {tg : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hLe : LkHeapLeOn S H H') (hp : S p)
    (h : LkTwoZoneCtor H LkPersistMap.empty p tg objs sc) :
    LkTwoZoneCtor H' LkPersistMap.empty p tg objs sc := by
  rcases h with ⟨h0, hns, ⟨o, ho, htg, hoth, hpay⟩ | ⟨_, hp', _⟩⟩
  · obtain ⟨o', ho', hpay', htg', hoth', _⟩ := hLe p o hp ho
    exact ⟨h0, hns, Or.inl ⟨o', ho', (congrArg BitVec.toNat htg').trans htg,
      (congrArg BitVec.toNat hoth').trans hoth, hpay'.trans hpay⟩⟩
  · cases hp'

private theorem v2Obs_listRealizes_monoOn {α : Type} {S : BitVec 64 → Prop} {H H' : LkHeapMap}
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
    exact ⟨hp0, tp, v2Obs_twoZoneCtor_monoOn hLe hp hc, hP _ _ hS0 hx,
      v2Obs_listRealizes_monoOn hLe hcl hP hStp hrest⟩

private theorem v2Obs_ctor_realizes_monoOn {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    {c : LkConstructor} {p : BitVec 64}
    (hLe : LkHeapLeOn S H H') (hcl : HeapClosed H S) (hp : S p)
    (h : LkConstructor.Realizes H LkPersistMap.empty c p) :
    LkConstructor.Realizes H' LkPersistMap.empty c p := by
  rcases h with ⟨np, tp, hc, hnm, hty⟩
  have hSnp : S np := hcl _ _ hp (Or.inl ⟨_, _, _, hc, List.mem_cons_self ..⟩)
  have hStp : S tp :=
    hcl _ _ hp (Or.inl ⟨_, _, _, hc, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩)
  exact ⟨np, tp, v2Obs_twoZoneCtor_monoOn hLe hp hc,
    liveNameIn_mono_on hLe hcl hSnp hnm, liveExprIn_mono_on hLe hcl hStp hty⟩

private theorem v2Obs_indType_realizes_monoOn {S : BitVec 64 → Prop} {H H' : LkHeapMap}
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
  exact ⟨np, tp, cp, v2Obs_twoZoneCtor_monoOn hLe hp hc,
    liveNameIn_mono_on hLe hcl hSnp hnm, liveExprIn_mono_on hLe hcl hStp hty,
    v2Obs_listRealizes_monoOn (P := fun H => LkConstructor.Realizes H LkPersistMap.empty)
      hLe hcl (fun _ _ hq => v2Obs_ctor_realizes_monoOn hLe hcl hq) hScp hcs⟩

private theorem v2Obs_expr_ctor_fields {p : BitVec 64} {H : LkHeapMap} {e : LkExpr}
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

private theorem v2Obs_liveExprIn_tag7_forallE {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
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

private theorem v2Obs_flagsPickElim_mono {Γc : Env} {st rt : BitVec 64}
    {Q1 Q2 : Post [i32]} {m : Mem 64} (himp : ∀ r m', Q1 r m' → Q2 r m')
    (hPick : v2IndFlagsPickElim Γc st rt Q1 m) :
    v2IndFlagsPickElim Γc st rt Q2 m := by
  have hFreshMono : ∀ (ub : BitVec 64) (n : Nat) (ucur idx : BitVec 64) (mx : Mem 64)
      (onD1 onD2 : BitVec 64 → Mem 64 → Prop) (onO1 onO2 : Mem 64 → Prop),
      (∀ u mx', onD1 u mx' → onD2 u mx') → (∀ mx', onO1 mx' → onO2 mx') →
      v2IndFreshElimLoop Γc st rt ub onD1 onO1 n ucur idx mx →
      v2IndFreshElimLoop Γc st rt ub onD2 onO2 n ucur idx mx := by
    intro ub n; induction n with
    | zero =>
      intro ucur idx mx onD1 onD2 onO1 onO2 hD _ hl
      exact v2Rd64_mono hl fun _ _ hl => v2Rd64_mono hl fun _ _ hl =>
        v2Call1_mono hl fun _ _ ⟨h0, hd⟩ => ⟨h0, hD _ _ hd⟩
    | succ n ih =>
      intro ucur idx mx onD1 onD2 onO1 onO2 hD hO hl
      exact v2Rd64_mono hl fun _ _ hl => v2Rd64_mono hl fun _ _ hl =>
        v2Call1_mono hl fun _ _ hl => v2Obs_if_mono hl
          (fun _ hl => v2Call1_mono hl fun _ _ hl => v2Call_mono hl fun _ _ hl =>
            v2Obs_if_mono hl (fun _ hl => v2Call_mono hl fun _ _ h => hO _ h)
              (fun _ hl => ih _ _ _ _ _ _ _ hD hO hl))
          (fun _ hd => hD _ _ hd)
  unfold v2IndFlagsPickElim at hPick ⊢
  refine v2Call1_mono hPick fun ub m4 h4 =>
    v2Obs_if_mono h4 (fun _ hq => himp _ _ hq) fun _ h4 => ?_
  refine v2Call_mono h4 fun _ m5 ⟨n, hn⟩ => ⟨n, hFreshMono ub n ub 1#64 m5 _ _ _ _
    (fun ucur m6 h6 => v2Call_mono h6 fun _ _ h7 => v2Call1_mono h7 fun el _ h8 =>
      v2Obs_if_mono h8 (fun _ hq => himp _ _ hq)
        (fun _ h8 => v2Wr64_mono h8 fun _ hq => himp _ _ hq))
    (fun _ hq => himp _ _ hq) hn⟩

private theorem v2Obs_call_conj {Γc : Env} {nm : Sym} {as rs : List Ty}
    {args : Tup Val as} {P1 P2 : Post rs} {m : Mem 64}
    (hConj : v2ObsEnvConj Γc)
    (h1 : v2Call Γc nm as rs args P1 m) (h2 : v2Call Γc nm as rs args P2 m) :
    v2Call Γc nm as rs args (fun r m' => P1 r m' ∧ P2 r m') m := by
  obtain ⟨Q1, hg1, hq1⟩ := h1
  obtain ⟨Q2, hg2, hq2⟩ := h2
  exact ⟨fun r m' => Q1 r m' ∧ Q2 r m', hConj hg1 hg2,
    fun r m' ⟨a, b⟩ => ⟨hq1 r m' a, hq2 r m' b⟩⟩

private theorem v2Obs_flagsPickElim_cells {Γc : Env} {st rt pool lparams nparams indType indName
    ctors nctors resLvlPtr nindices : BitVec 64}
    {isNz bImp bK bPrj bEta bLE isRecCur : BitVec 32}
    {H0 : LkHeapMap} {ext : AllocMap} {R : Bag} {lps : List LkName} {F : Mem 64 → Prop}
    {Q : Post [i32]} {m : Mem 64} {P : Prop}
    (hConj : v2ObsEnvConj Γc)
    (hMkNm : Γc.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameSpec)
    (hInc : Γc.Has "lk_inc" lkIncSpec)
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hInL : Γc.Has "lk_v2_ind_name_in_list" lkV2IndNameInListSpec)
    (hAppIdx : Γc.Has "lk_name_append_index_after" v2NameAppendIdxAfterSpec)
    (hMkPar : Γc.Has "lk_level_mk_param" v2LevelMkParamSpec)
    (hLps : LiveLpsIn H0 lparams lps) (hLpsR : HeapReach H0 (rcSupp R) lparams)
    (hInv0 : v2HeapInv H0 R)
    (hFr : LkExtFramed ext (v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
      resLvlPtr 0#64 isNz bImp bK bPrj bEta bLE isRecCur nindices F))
    (hm : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
      v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
        resLvlPtr 0#64 isNz bImp bK bPrj bEta bLE isRecCur nindices F) m)
    (hP : P)
    (hPick : v2IndFlagsPickElim Γc st rt Q m) :
    v2IndFlagsPickElim Γc st rt (fun r m' => Q r m' ∧ (r.1 = 0#32 →
      P ∧ ∃ el' Rf, (cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 140#64) bImp ⋆
        cell (t := i32) (st + 144#64) bK ⋆ cell (t := i32) (st + 148#64) bPrj ⋆
        cell (t := i32) (st + 152#64) bEta ⋆ cell (t := i32) (st + 156#64) bLE ⋆
        cell (t := i32) (st + 160#64) isRecCur ⋆ cell64 (st + 120#64) el' ⋆ Rf) m')) m := by
  have h15 : (15#32 : BitVec 32) ≠ 0#32 := by decide
  let Sl := v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
    resLvlPtr 0#64 isNz bImp bK bPrj bEta bLE isRecCur nindices F
  have hMkRun : v2Call1 Γc "lk_v2_ind_mk_short_name" [i64, i64, i64] i64 (rt, 0x75#64, 1#64, ())
      (fun ub m4 => ub ≠ 0#64 → ∃ H4 uNm,
        H0 ⊆_heap H4 ∧ v2HeapInv H4 (rcAdd1 R ub) ∧ LiveNameIn H4 ub uNm ∧
        (LkTwoZoneExtInv rt H4 LkPersistMap.empty ext ⋆ Sl) m4) m :=
    v2Obs_call1_of_has hMkNm ⟨H0, ext, R, Sl, by decide, hInv0, hFr, hm,
      fun _ _ _ _ _ hne => absurd rfl hne,
      fun ub H4 m4 _ hLe hInv4 hNm4 hm4 _ => ⟨H4, _, hLe, hInv4, hNm4, hm4⟩⟩
  unfold v2IndFlagsPickElim at hPick ⊢
  refine v2Call1_mono (v2Obs_call1_conj hConj hPick hMkRun) fun ub m4 ⟨h4, hUb⟩ => ?_
  refine v2Obs_if_mono h4 (fun _ hq => ⟨hq, fun h0 => absurd h0 h15⟩) fun hubNe h4 => ?_
  obtain ⟨H4, uBaseNm, hLe4, hInv4, hUbNm4, hm4⟩ := hUb hubNe
  have hUbLive4 : LkLiveObjAtH H4 ub :=
    hInv4.1.2.2.2.2.2.2.2 ub (by dsimp only [rcSupp, rcAdd1]; simp)
  have hIncRun : v2Call0 Γc "lk_inc" [i64] (ub, ())
      (fun m5 => ∃ H5, H4 ⊆_heap H5 ∧
        v2HeapInv H5 (rcAdd1 (rcAdd1 R ub) ub) ∧
        (LkTwoZoneExtInv rt H5 LkPersistMap.empty ext ⋆ Sl) m5) m4 :=
    v2Obs_call0_of_has hInc (v2HeapInv_inc hInv4 hUbLive4
      (Or.inr (Or.inr (TwoZoneReach.root (by dsimp only [rcSupp, rcAdd1]; simp)))) hm4
      fun m5 hle hinv hm5 => ⟨H4.incAtN ub 1, hle, hinv, hm5⟩)
  refine v2Call_mono (v2Obs_call0_conj hConj h4 hIncRun)
    fun _ m5 ⟨⟨n, hn⟩, H5, hLe5, hInv5, hm5⟩ => ?_
  -- Walk `v2IndFreshElimLoop` by structural induction on `n`, keeping `Sl` framed throughout!
  have hLoop : ∀ (k : Nat) (ucur idx : BitVec 64) (Hk : LkHeapMap) (uCurNm : LkName) (mk : Mem 64),
      LiveLpsIn Hk lparams lps → HeapReach Hk (rcSupp R) lparams →
      LiveNameIn Hk ub uBaseNm → HeapReach Hk (rcSupp (rcAdd1 R ub)) ub →
      LiveNameIn Hk ucur uCurNm →
      v2HeapInv Hk (rcAdd1 (rcAdd1 R ub) ucur) →
      (LkTwoZoneExtInv rt Hk LkPersistMap.empty ext ⋆ Sl) mk →
      v2IndFreshElimLoop Γc st rt ub
        (fun ucur' m6 => v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ub, ()) (fun _ m7 =>
          v2Call1 Γc "lk_level_mk_param" [i64, i64] i64 (rt, ucur', ()) (fun el m8 =>
            if el = 0#64 then Q (15#32, ()) m8 else v2Wr64 (st + 120#64) el (Q (0#32, ())) m8)
            m7) m6)
        (Q (15#32, ())) k ucur idx mk →
      v2IndFreshElimLoop Γc st rt ub
        (fun ucur' m6 => v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ub, ()) (fun _ m7 =>
          v2Call1 Γc "lk_level_mk_param" [i64, i64] i64 (rt, ucur', ()) (fun el m8 =>
            if el = 0#64 then Q (15#32, ()) m8 ∧ (15#32 = 0#32 → P ∧ ∃ el' Rf,
              (cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 140#64) bImp ⋆
               cell (t := i32) (st + 144#64) bK ⋆ cell (t := i32) (st + 148#64) bPrj ⋆
               cell (t := i32) (st + 152#64) bEta ⋆ cell (t := i32) (st + 156#64) bLE ⋆
               cell (t := i32) (st + 160#64) isRecCur ⋆ cell64 (st + 120#64) el' ⋆ Rf) m8)
            else v2Wr64 (st + 120#64) el
              (fun m' => Q (0#32, ()) m' ∧ (0#32 = 0#32 → P ∧ ∃ el' Rf,
                (cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 140#64) bImp ⋆
                 cell (t := i32) (st + 144#64) bK ⋆ cell (t := i32) (st + 148#64) bPrj ⋆
                 cell (t := i32) (st + 152#64) bEta ⋆ cell (t := i32) (st + 156#64) bLE ⋆
                 cell (t := i32) (st + 160#64) isRecCur ⋆ cell64 (st + 120#64) el' ⋆ Rf) m')) m8)
            m7) m6)
        (fun mx => Q (15#32, ()) mx ∧ (15#32 = 0#32 → P ∧ ∃ el' Rf,
          (cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 140#64) bImp ⋆
           cell (t := i32) (st + 144#64) bK ⋆ cell (t := i32) (st + 148#64) bPrj ⋆
           cell (t := i32) (st + 152#64) bEta ⋆ cell (t := i32) (st + 156#64) bLE ⋆
           cell (t := i32) (st + 160#64) isRecCur ⋆ cell64 (st + 120#64) el' ⋆ Rf) mx))
      k ucur idx mk := by
    intro k; induction k with
    | zero =>
      intro ucur idx Hk uCurNm mk hLpK hLpRK hUbK hUbRK hUcK hInvK hmK hl
      -- Exit branch: `lk_dec(rt, ub)` -> `lk_level_mk_param(rt, ucur)` -> `v2Wr64 (st + 120) el`
      have hmSlK : ∃ Rk, (cell64 (st + 8#64) pool ⋆ cell64 (st + 40#64) lparams ⋆ Rk) mk := by
        dsimp only [Sl] at hmK; unfold v2CfSliceMem at hmK; exact ⟨_, by fperm hmK⟩
      obtain ⟨_, hmSlK⟩ := hmSlK
      refine v2Obs_rd64_step (by fperm hmSlK) hl fun hl => ?_
      refine v2Obs_rd64_step (by fperm hmSlK) hl fun hl => ?_
      have hSubK := v2HeapInv_strictSub hInvK
      have hInRun : v2Call1 Γc "lk_v2_ind_name_in_list" [i64, i64, i64] i32
          (pool, lparams, ucur, ()) (fun _ m1 => m1 = mk) mk := by
        have hLhK := lkTwoZoneExt_to_liveHeapInv hmK hInvK.1.2.2.2.2.2.1
        refine v2Obs_call1_of_has hInL ⟨lkHeapReachPart Hk (rcSupp (rcAdd1 (rcAdd1 R ub) ucur)),
          rt, lps, uCurNm,
          lkLiveHeapInv_of_sub hLhK hSubK.1,
          lkNatPairCompat_of_liveHeapInv_sub hLhK hSubK.1 hSubK.2.1,
          liveLpsIn_mono_on (fun q o hrq hq => ⟨o, hSubK.2.2.2 q o hrq hq, rfl, rfl, rfl, rfl⟩)
            (heapClosed_reach Hk _)
            (heapReach_mono_roots
              (fun q hq => by dsimp only [rcSupp, rcAdd1] at hq ⊢; split <;> omega) hLpRK) hLpK,
          liveNameIn_mono_on (fun q o hrq hq => ⟨o, hSubK.2.2.2 q o hrq hq, rfl, rfl, rfl, rfl⟩)
            (heapClosed_reach Hk _)
            (TwoZoneReach.root (by dsimp only [rcSupp, rcAdd1]; simp)) hUcK, rfl⟩
      refine v2Call1_mono (v2Obs_call1_conj hConj hl hInRun) fun hit m6 ⟨⟨h0, h6⟩, hm6⟩ => ?_
      cases hm6
      refine ⟨h0, ?_⟩
      -- `lk_dec(rt, ub)` drops `ub` from `rcAdd1 (rcAdd1 R ub) ucur` -> `rcAdd1 R ucur`!
      have hInvSwap : v2HeapInv Hk (rcAdd1 (rcAdd1 R ucur) ub) := by
        have hEq : rcAdd1 (rcAdd1 R ucur) ub = rcAdd1 (rcAdd1 R ub) ucur := by
          funext q; dsimp only [rcAdd1]; split <;> split <;> omega
        rwa [hEq]
      have hDecRun : v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ub, ())
          (fun _ m7 => ∃ H7, LkHeapLeOn (HeapReach Hk (rcSupp (rcAdd1 R ucur))) Hk H7 ∧
            v2HeapInv H7 (rcAdd1 R ucur) ∧
            (LkTwoZoneExtInv rt H7 LkPersistMap.empty ext ⋆ Sl) m7) mk :=
        ⟨_, hDec (rt, ub, ()) mk _ _ (v2HeapInv_dec hFr hInvSwap hmK
          (fun _ H7 m7 hle _ hinv hm7 => ⟨H7, hle, hinv, hm7⟩)), fun _ _ h => h⟩
      refine v2Call_mono (v2Obs_call_conj hConj h6 hDecRun)
        fun _ m7 ⟨h7, H7, hLe7, hInv7, hm7⟩ => ?_
      have hUc7 : LiveNameIn H7 ucur uCurNm :=
        liveNameIn_mono_on hLe7 (heapClosed_reach Hk _)
          (TwoZoneReach.root (by dsimp only [rcSupp, rcAdd1]; simp)) hUcK
      have hParRun : v2Call1 Γc "lk_level_mk_param" [i64, i64] i64 (rt, ucur, ())
          (fun el m8 => ∃ H8, (LkTwoZoneExtInv rt H8 LkPersistMap.empty ext ⋆ Sl) m8) m7 :=
        v2Obs_call1_of_has hMkPar ⟨H7, ext, R, uCurNm, Sl, hInv7, hFr, hUc7, hm7,
          fun _ H8 m8 _ _ _ hm8 => ⟨H8, hm8⟩⟩
      refine v2Call1_mono (v2Obs_call1_conj hConj h7 hParRun) fun el m8 ⟨h8, H8, hm8⟩ => ?_
      refine v2Obs_if_mono h8 (fun _ hq => ⟨hq, fun h0 => absurd h0 h15⟩) fun _ h8 => ?_
      have hm8Sl : ∃ R8, (cell64 (st + 120#64) 0#64 ⋆
          (cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 140#64) bImp ⋆
           cell (t := i32) (st + 144#64) bK ⋆ cell (t := i32) (st + 148#64) bPrj ⋆
           cell (t := i32) (st + 152#64) bEta ⋆ cell (t := i32) (st + 156#64) bLE ⋆
           cell (t := i32) (st + 160#64) isRecCur ⋆ R8)) m8 := by
        dsimp only [Sl] at hm8; unfold v2CfSliceMem at hm8; exact ⟨_, by fperm hm8⟩
      obtain ⟨_, hm8Sl⟩ := hm8Sl
      exact v2Obs_wr64_step hm8Sl h8 fun m' hm' hq =>
        ⟨hq, fun _ => ⟨hP, el, _, by fperm hm'⟩⟩
    | succ k ih =>
      intro ucur idx Hk uCurNm mk hLpK hLpRK hUbK hUbRK hUcK hInvK hmK hl
      have hmSlK : ∃ Rk, (cell64 (st + 8#64) pool ⋆ cell64 (st + 40#64) lparams ⋆ Rk) mk := by
        dsimp only [Sl] at hmK; unfold v2CfSliceMem at hmK; exact ⟨_, by fperm hmK⟩
      obtain ⟨_, hmSlK⟩ := hmSlK
      refine v2Obs_rd64_step (by fperm hmSlK) hl fun hl => ?_
      refine v2Obs_rd64_step (by fperm hmSlK) hl fun hl => ?_
      have hSubK := v2HeapInv_strictSub hInvK
      have hInRun : v2Call1 Γc "lk_v2_ind_name_in_list" [i64, i64, i64] i32
          (pool, lparams, ucur, ()) (fun _ m1 => m1 = mk) mk := by
        have hLhK := lkTwoZoneExt_to_liveHeapInv hmK hInvK.1.2.2.2.2.2.1
        refine v2Obs_call1_of_has hInL ⟨lkHeapReachPart Hk (rcSupp (rcAdd1 (rcAdd1 R ub) ucur)),
          rt, lps, uCurNm,
          lkLiveHeapInv_of_sub hLhK hSubK.1,
          lkNatPairCompat_of_liveHeapInv_sub hLhK hSubK.1 hSubK.2.1,
          liveLpsIn_mono_on (fun q o hrq hq => ⟨o, hSubK.2.2.2 q o hrq hq, rfl, rfl, rfl, rfl⟩)
            (heapClosed_reach Hk _)
            (heapReach_mono_roots
              (fun q hq => by dsimp only [rcSupp, rcAdd1] at hq ⊢; split <;> omega) hLpRK) hLpK,
          liveNameIn_mono_on (fun q o hrq hq => ⟨o, hSubK.2.2.2 q o hrq hq, rfl, rfl, rfl, rfl⟩)
            (heapClosed_reach Hk _)
            (TwoZoneReach.root (by dsimp only [rcSupp, rcAdd1]; simp)) hUcK, rfl⟩
      refine v2Call1_mono (v2Obs_call1_conj hConj hl hInRun) fun hit m1 ⟨h1, hm1⟩ => ?_
      cases hm1
      refine v2Obs_if_mono h1
        (fun _ h1 => by
          have hAppRun : v2Call1 Γc "lk_name_append_index_after" [i64, i64, i64] i64
              (rt, ub, idx, ())
              (fun nu m2 => ∃ H2,
                LkHeapLeOn (HeapReach Hk (rcSupp (rcAdd1 (rcAdd1 R ub) ucur))) Hk H2 ∧
                v2HeapInv H2 (if nu = 0#64 then rcAdd1 (rcAdd1 R ub) ucur
                  else rcAdd1 (rcAdd1 (rcAdd1 R ub) ucur) nu) ∧
                (nu ≠ 0#64 → ∃ nuNm, LiveNameIn H2 nu nuNm) ∧
                (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ Sl) m2) mk :=
            v2Obs_call1_of_has hAppIdx ⟨Hk, ext, rcAdd1 (rcAdd1 R ub) ucur, uBaseNm, Sl,
              hInvK, hFr, hUbK,
              heapReach_mono_roots (fun q hq => by
                by_cases hqu : q = ucur <;> by_cases hqb : q = ub <;>
                  simp [rcSupp, rcAdd1, hqu, hqb] at hq ⊢ <;> omega) hUbRK,
              hmK, fun nu H2 m2 hle hinv hnu hm2 =>
                ⟨H2, hle, hinv, fun hne => ⟨_, hnu hne⟩, hm2⟩⟩
          refine v2Call1_mono (v2Obs_call1_conj hConj h1 hAppRun)
            fun nu m2 ⟨h2, H2, hLe2, hInv2, hNu2, hm2⟩ => ?_
          by_cases hnu0 : nu = 0#64
          · subst hnu0
            refine v2Call_mono h2 fun _ m3 h3 => v2Obs_if_mono h3
              (fun _ h3 => v2Call_mono h3 fun _ _ hq => ⟨hq, fun h0 => absurd h0 h15⟩)
              (fun hne _ => absurd rfl hne)
          · rw [ite_eq_right hnu0] at hInv2
            have hInv2Sw : v2HeapInv H2 (rcAdd1 (rcAdd1 (rcAdd1 R ub) nu) ucur) := by
              have hEq : rcAdd1 (rcAdd1 (rcAdd1 R ub) nu) ucur =
                  rcAdd1 (rcAdd1 (rcAdd1 R ub) ucur) nu := by
                funext q; dsimp only [rcAdd1]; split <;> split <;> omega
              rwa [hEq]
            have hDecRun : v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ucur, ())
                (fun _ m3 => ∃ H3,
                  LkHeapLeOn (HeapReach H2 (rcSupp (rcAdd1 (rcAdd1 R ub) nu))) H2 H3 ∧
                  v2HeapInv H3 (rcAdd1 (rcAdd1 R ub) nu) ∧
                  (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆ Sl) m3) m2 :=
              ⟨_, hDec (rt, ucur, ()) m2 _ _ (v2HeapInv_dec hFr hInv2Sw hm2
                (fun _ H3 m3 hle _ hinv hm3 => ⟨H3, hle, hinv, hm3⟩)), fun _ _ h => h⟩
            refine v2Call_mono (v2Obs_call_conj hConj h2 hDecRun)
              fun _ m3 ⟨h3, H3, hLe3, hInv3, hm3⟩ => ?_
            refine v2Obs_if_mono h3 (fun h0 => absurd h0 hnu0) fun _ h3 => ?_
            obtain ⟨nuNm, hNuNm2⟩ := hNu2 hnu0
            have hLp2 : LiveLpsIn H2 lparams lps :=
              liveLpsIn_mono_on hLe2 (heapClosed_reach Hk _)
                (heapReach_mono_roots (fun q hq => by
                  by_cases hqu : q = ucur <;> by_cases hqb : q = ub <;>
                    simp [rcSupp, rcAdd1, hqu, hqb] at hq ⊢ <;> omega) hLpRK) hLpK
            have hLpR2 : HeapReach H2 (rcSupp R) lparams :=
              heapReach_mono_leOn_sub (heapClosed_reach Hk _) hLe2
                (fun q hq => TwoZoneReach.root (by
                  by_cases hqu : q = ucur <;> by_cases hqb : q = ub <;>
                    simp [rcSupp, rcAdd1, hqu, hqb] at hq ⊢ <;> omega))
                lparams hLpRK
            have hUb2 : LiveNameIn H2 ub uBaseNm :=
              liveNameIn_mono_on hLe2 (heapClosed_reach Hk _)
                (heapReach_mono_roots (fun q hq => by
                  by_cases hqu : q = ucur <;> by_cases hqb : q = ub <;>
                    simp [rcSupp, rcAdd1, hqu, hqb] at hq ⊢ <;> omega) hUbRK) hUbK
            have hUbR2 : HeapReach H2 (rcSupp (rcAdd1 R ub)) ub :=
              heapReach_mono_leOn_sub (heapClosed_reach Hk _) hLe2
                (fun q hq => TwoZoneReach.root (by
                  by_cases hqu : q = ucur <;> by_cases hqb : q = ub <;>
                    simp [rcSupp, rcAdd1, hqu, hqb] at hq ⊢ <;> omega)) ub hUbRK
            have hLp3 : LiveLpsIn H3 lparams lps :=
              liveLpsIn_mono_on hLe3 (heapClosed_reach H2 _)
                (heapReach_mono_roots (fun q hq => by
                  by_cases hqn : q = nu <;> by_cases hqb : q = ub <;>
                    simp [rcSupp, rcAdd1, hqn, hqb] at hq ⊢ <;> omega) hLpR2) hLp2
            have hLpR3 : HeapReach H3 (rcSupp R) lparams :=
              heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe3
                (fun q hq => TwoZoneReach.root (by
                  by_cases hqn : q = nu <;> by_cases hqb : q = ub <;>
                    simp [rcSupp, rcAdd1, hqn, hqb] at hq ⊢ <;> omega))
                lparams hLpR2
            have hUb3 : LiveNameIn H3 ub uBaseNm :=
              liveNameIn_mono_on hLe3 (heapClosed_reach H2 _)
                (heapReach_mono_roots (fun q hq => by
                  by_cases hqn : q = nu <;> by_cases hqb : q = ub <;>
                    simp [rcSupp, rcAdd1, hqn, hqb] at hq ⊢ <;> omega) hUbR2) hUb2
            have hUbR3 : HeapReach H3 (rcSupp (rcAdd1 R ub)) ub :=
              heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe3
                (fun q hq => TwoZoneReach.root (by
                  by_cases hqn : q = nu <;> by_cases hqb : q = ub <;>
                    simp [rcSupp, rcAdd1, hqn, hqb] at hq ⊢ <;> omega)) ub hUbR2
            have hNu3 : LiveNameIn H3 nu nuNm :=
              liveNameIn_mono_on hLe3 (heapClosed_reach H2 _)
                (TwoZoneReach.root (by dsimp only [rcSupp, rcAdd1]; simp)) hNuNm2
            exact ih nu (idx + 1#64) H3 nuNm m3 hLp3 hLpR3 hUb3 hUbR3 hNu3 hInv3 hm3 h3)
        (fun _ h6 => by
          have hInvSwap : v2HeapInv Hk (rcAdd1 (rcAdd1 R ucur) ub) := by
            have hEq : rcAdd1 (rcAdd1 R ucur) ub = rcAdd1 (rcAdd1 R ub) ucur := by
              funext q; dsimp only [rcAdd1]; split <;> split <;> omega
            rwa [hEq]
          have hDecRun : v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ub, ())
              (fun _ m7 => ∃ H7, LkHeapLeOn (HeapReach Hk (rcSupp (rcAdd1 R ucur))) Hk H7 ∧
                v2HeapInv H7 (rcAdd1 R ucur) ∧
                (LkTwoZoneExtInv rt H7 LkPersistMap.empty ext ⋆ Sl) m7) mk :=
            ⟨_, hDec (rt, ub, ()) mk _ _ (v2HeapInv_dec hFr hInvSwap hmK
              (fun _ H7 m7 hle _ hinv hm7 => ⟨H7, hle, hinv, hm7⟩)), fun _ _ h => h⟩
          refine v2Call_mono (v2Obs_call_conj hConj h6 hDecRun)
            fun _ m7 ⟨h7, H7, hLe7, hInv7, hm7⟩ => ?_
          have hUc7 : LiveNameIn H7 ucur uCurNm :=
            liveNameIn_mono_on hLe7 (heapClosed_reach Hk _)
              (TwoZoneReach.root (by dsimp only [rcSupp, rcAdd1]; simp)) hUcK
          have hParRun : v2Call1 Γc "lk_level_mk_param" [i64, i64] i64 (rt, ucur, ())
              (fun el m8 => ∃ H8, (LkTwoZoneExtInv rt H8 LkPersistMap.empty ext ⋆ Sl) m8) m7 :=
            v2Obs_call1_of_has hMkPar ⟨H7, ext, R, uCurNm, Sl, hInv7, hFr, hUc7, hm7,
              fun _ H8 m8 _ _ _ hm8 => ⟨H8, hm8⟩⟩
          refine v2Call1_mono (v2Obs_call1_conj hConj h7 hParRun) fun el m8 ⟨h8, H8, hm8⟩ => ?_
          refine v2Obs_if_mono h8 (fun _ hq => ⟨hq, fun h0 => absurd h0 h15⟩) fun _ h8 => ?_
          have hm8Sl : ∃ R8, (cell64 (st + 120#64) 0#64 ⋆
              (cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 140#64) bImp ⋆
               cell (t := i32) (st + 144#64) bK ⋆ cell (t := i32) (st + 148#64) bPrj ⋆
               cell (t := i32) (st + 152#64) bEta ⋆ cell (t := i32) (st + 156#64) bLE ⋆
               cell (t := i32) (st + 160#64) isRecCur ⋆ R8)) m8 := by
            dsimp only [Sl] at hm8; unfold v2CfSliceMem at hm8; exact ⟨_, by fperm hm8⟩
          obtain ⟨_, hm8Sl⟩ := hm8Sl
          exact v2Obs_wr64_step hm8Sl h8 fun m' hm' hq =>
            ⟨hq, fun _ => ⟨hP, el, _, by fperm hm'⟩⟩)
  have hLp4 : LiveLpsIn H4 lparams lps := liveLpsIn_mono hLe4 hLps
  have hLpR4 : HeapReach H4 (rcSupp R) lparams := heapReach_mono_le_sub hLe4 lparams hLpsR
  have hUbR4 : HeapReach H4 (rcSupp (rcAdd1 R ub)) ub :=
    TwoZoneReach.root (by dsimp only [rcSupp, rcAdd1]; simp)
  have hLp5 : LiveLpsIn H5 lparams lps := liveLpsIn_mono hLe5 hLp4
  have hLpR5 : HeapReach H5 (rcSupp R) lparams := heapReach_mono_le_sub hLe5 lparams hLpR4
  have hUb5 : LiveNameIn H5 ub uBaseNm := liveNameIn_mono hLe5 hUbNm4
  have hUbR5 : HeapReach H5 (rcSupp (rcAdd1 R ub)) ub := heapReach_mono_le_sub hLe5 ub hUbR4
  exact ⟨n, hLoop n ub 1#64 H5 uBaseNm m5 hLp5 hLpR5 hUb5 hUbR5 hUb5 hInv5 hm5 hn⟩

private theorem v2Obs_isKArityLoop_preserve {Γc : Env} {st : BitVec 64}
    {onD1 onD2 onE1 onE2 : Mem 64 → Prop} {m0 : Mem 64}
    (hConj : v2ObsEnvConj Γc)
    (hIsSc : Γc.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γc.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hD : onD1 m0 → onD2 m0) (hE : onE1 m0 → onE2 m0) :
    ∀ (n : Nat) (ct k : BitVec 64) {rt : BitVec 64} {H : LkHeapMap} {e : LkExpr},
      LkLiveHeapInv rt H m0 → LiveExprIn H ct e →
      v2IndIsKArityLoop Γc st onD1 onE1 n ct k m0 →
      v2IndIsKArityLoop Γc st onD2 onE2 n ct k m0
  | 0, ct, _, rt, H, e, hLh, he, hl => by
    have hScRun : v2Call1 Γc "lk_is_scalar" [i64] i32 (ct, ())
        (fun sc m' => sc = (if isTaggedScalar ct then 1#32 else 0#32) ∧ m' = m0) m0 :=
      v2Obs_call1_of_has hIsSc ⟨rfl, rfl⟩
    refine v2Call1_mono (v2Obs_call1_conj hConj hl hScRun) fun sc m1 ⟨h1, _, hm1⟩ => ?_
    cases hm1
    refine v2Obs_if_mono h1 (fun _ hd => hD hd) fun hsc0 h1 => ?_
    obtain ⟨_, hns, tg, objs, scB, hc⟩ := v2Obs_expr_ctor_fields he
    obtain ⟨hdr, _, _, _, _, hmh⟩ := liveCtor_sep hLh hc
    have hTagRun : v2Call1 Γc "lk_obj_tag" [i64] i32 (ct, ()) (fun _ m' => m' = m0) m0 :=
      v2Obs_call1_of_has hTag (by dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hns]; decide)]
                                  exact ⟨hdr, _, by fperm hmh, rfl⟩)
    exact v2Call1_mono (v2Obs_call1_conj hConj h1 hTagRun) fun _ m2 ⟨⟨ht, hd⟩, hm2⟩ =>
      by cases hm2; exact ⟨ht, hD hd⟩
  | n + 1, ct, k, rt, H, e, hLh, he, hl => by
    have hScRun : v2Call1 Γc "lk_is_scalar" [i64] i32 (ct, ())
        (fun sc m' => sc = (if isTaggedScalar ct then 1#32 else 0#32) ∧ m' = m0) m0 :=
      v2Obs_call1_of_has hIsSc ⟨rfl, rfl⟩
    refine v2Call1_mono (v2Obs_call1_conj hConj hl hScRun) fun sc m1 ⟨h1, _, hm1⟩ => ?_
    cases hm1
    refine v2Obs_if_mono h1 (fun _ hd => hD hd) fun hsc0 h1 => ?_
    obtain ⟨_, hns, tg, objs, scB, hc⟩ := v2Obs_expr_ctor_fields he
    obtain ⟨hdr, _, htg, _, _, hmh⟩ := liveCtor_sep hLh hc
    have hTagRun : v2Call1 Γc "lk_obj_tag" [i64] i32 (ct, ())
        (fun tv m' => tv = BitVec.setWidth 32 hdr.tag ∧ m' = m0) m0 :=
      v2Obs_call1_of_has hTag (by dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hns]; decide)]
                                  exact ⟨hdr, _, by fperm hmh, rfl, rfl⟩)
    refine v2Call1_mono (v2Obs_call1_conj hConj h1 hTagRun) fun tv m2 ⟨h2, htv, hm2⟩ => ?_
    cases hm2
    refine v2Obs_if_mono h2 (fun _ hd => hD hd) fun htv7 h2 => ?_
    have htg7 : tg = 7 := by
      have h7 := Classical.not_not.mp htv7; rw [h7] at htv
      have := congrArg BitVec.toNat htv; simp [htg] at this; omega
    subst htg7
    obtain ⟨nm, dom, bd, bi, rfl⟩ := v2Obs_liveExprIn_tag7_forallE he hc
    rcases he with ⟨nmP, domP, bdP, hcF, _, _, hBd⟩
    have ⟨_, _, _, hGet2⟩ := v2_ctor_obj_cell64 (rt := rt) hcF (k := 2) (by simp) (by simp)
    obtain ⟨np, Frd, hmRd, h3⟩ := h2
    refine ⟨np, Frd, hmRd, v2Obs_if_mono h3 (fun _ he => hE he) fun _ h3 => ?_⟩
    have hBdRun : v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (ct, 2#32, ())
        (fun b m' => b = bdP ∧ m' = m0) m0 :=
      v2Obs_call1_of_has hGet (hGet2 (by decide) m0 hLh _ _ ⟨rfl, rfl⟩)
    refine v2Call1_mono (v2Obs_call1_conj hConj h3 hBdRun) fun b m4 ⟨h4, hb, hm4⟩ => ?_
    cases hb; cases hm4
    exact v2Obs_isKArityLoop_preserve hConj hIsSc hTag hGet hD hE n bdP (k + 1#64) hLh hBd h4

private theorem v2Obs_checkFlags_elimTail_walk {Γc : Env}
    {st rt pool lparams nparams indType indName ctors nctors resLvlPtr nindices : BitVec 64}
    {isNz bImp bK bPrj bEta bLE isRecCur : BitVec 32}
    {H1 : LkHeapMap} {ext : AllocMap} {R : Bag} {lps : List LkName} {lkIt : LkInductiveType}
    {indices : List VExpr} {resLvl : VLevel} {uRes : LkLevel}
    {F : Mem 64 → Prop} {Q1 : Post [i32]} {mT : Mem 64}
    (hCal : V2IndObsStage2Callees Γc)
    (hncEq : nctors.toNat = lkIt.ctors.length)
    (hniEq : nindices.toNat = indices.length)
    (hLps1 : LiveLpsIn H1 lparams lps) (hLpsR1 : HeapReach H1 (rcSupp R) lparams)
    (hCtors1 : LkListRealizes H1 LkPersistMap.empty
      (LkConstructor.Realizes H1 LkPersistMap.empty) lkIt.ctors ctors)
    (hResLvl : LiveLevelIn H1 resLvlPtr uRes) (hResTr : lkLevelToVLevel lps uRes = some resLvl)
    (hNzImp : isNz ≠ 0#32 → resLvl.IsNotZero)
    (hImpZ : bImp ≠ 0#32 → resLvl.IsZero)
    (hInv1 : v2HeapInv H1 R)
    (hFrCur : LkExtFramed ext (v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
      resLvlPtr 0#64 isNz bImp bK bPrj bEta bLE isRecCur nindices F))
    (hmT : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
      v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
        resLvlPtr 0#64 isNz bImp bK bPrj bEta bLE isRecCur nindices F) mT)
    (hT : v2IndFlagsElimTail Γc st rt Q1 mT) :
    v2IndFlagsElimTail Γc st rt (fun r m' => Q1 r m' ∧ (r.1 = 0#32 →
      ∃ (isNz' isImp' isK' hasPrj' hasEta' hasLE' isRec' : BitVec 32) (el' : BitVec 64)
        (Rf : Mem 64 → Prop),
        (cell (t := i32) (st + 136#64) isNz' ⋆ cell (t := i32) (st + 140#64) isImp' ⋆
         cell (t := i32) (st + 144#64) isK' ⋆ cell (t := i32) (st + 148#64) hasPrj' ⋆
         cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 156#64) hasLE' ⋆
         cell (t := i32) (st + 160#64) isRec' ⋆ cell64 (st + 120#64) el' ⋆ Rf) m' ∧
        v2Stage2CheckOk lkIt indices resLvl
          (isRec' != 0#32) (isImp' != 0#32) (isK' != 0#32) (hasPrj' != 0#32)
          (hasEta' != 0#32) (hasLE' != 0#32) (isNz' != 0#32))) mT := by
  obtain ⟨_, hConj, _, _, hNZ, _, _, _, _, _, hIsSc, hTag, hGet, hCtorTy,
    _, hMkNm, hInc, hDec, hInL, hAppIdx, hMkPar, hLvlZ⟩ := hCal
  have h13 : (13#32 : BitVec 32) ≠ 0#32 := by decide
  have h15 : (15#32 : BitVec 32) ≠ 0#32 := by decide
  let Sl := v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
    resLvlPtr 0#64 isNz bImp bK bPrj bEta bLE isRecCur nindices F
  have hAfterK : ∀ (mK : Mem 64),
      (bPrj = 0#32 → bEta = 0#32) →
      (bPrj ≠ 0#32 → lkIt.ctors.length = 1 ∧ indices = [] ∧ bImp = 0#32 ∧
        (bEta ≠ 0#32 → isRecCur = 0#32)) →
      (bK ≠ 0#32 → resLvl.IsZero ∧ lkIt.ctors.length = 1) →
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ Sl) mK →
      v2IndFlagsAfterK Γc st rt Q1 mK →
      v2IndFlagsAfterK Γc st rt (fun r m' => Q1 r m' ∧ (r.1 = 0#32 →
        ∃ (isNz' isImp' isK' hasPrj' hasEta' hasLE' isRec' : BitVec 32) (el' : BitVec 64)
          (Rf : Mem 64 → Prop),
          (cell (t := i32) (st + 136#64) isNz' ⋆ cell (t := i32) (st + 140#64) isImp' ⋆
           cell (t := i32) (st + 144#64) isK' ⋆ cell (t := i32) (st + 148#64) hasPrj' ⋆
           cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 156#64) hasLE' ⋆
           cell (t := i32) (st + 160#64) isRec' ⋆ cell64 (st + 120#64) el' ⋆ Rf) m' ∧
          v2Stage2CheckOk lkIt indices resLvl
            (isRec' != 0#32) (isImp' != 0#32) (isK' != 0#32) (hasPrj' != 0#32)
            (hasEta' != 0#32) (hasLE' != 0#32) (isNz' != 0#32))) mK := by
    intro mK hPrjF hPrjT hKT hmK hK
    have hMkOk :
        (bLE ≠ 0#32 → bImp = 0#32 ∧ (isNz = 0#32 → lkIt.ctors.length ≤ 1 ∧
          (lkIt.ctors.length = 1 → bEta ≠ 0#32 ∨ bK ≠ 0#32))) →
        v2Stage2CheckOk lkIt indices resLvl
          (isRecCur != 0#32) (bImp != 0#32) (bK != 0#32) (bPrj != 0#32)
          (bEta != 0#32) (bLE != 0#32) (isNz != 0#32) := by
      intro hLEOk
      have hBne : ∀ x : BitVec 32, (x != 0#32) = true ↔ x ≠ 0#32 := fun x => by
        simp [bne_iff_ne]
      have hBeq : ∀ x : BitVec 32, (x != 0#32) = false ↔ x = 0#32 := fun x => by
        simp [bne_eq_false_iff_eq]
      refine ⟨fun h => hImpZ ((hBne _).mp h),
        fun h => (hBeq _).mpr (hPrjF ((hBeq _).mp h)),
        fun h => by
          obtain ⟨h1, h2, h3, h4⟩ := hPrjT ((hBne _).mp h)
          exact ⟨h1, h2, (hBeq _).mpr h3, fun he => (hBeq _).mpr (h4 ((hBne _).mp he))⟩,
        fun h => hKT ((hBne _).mp h),
        fun h => by
          obtain ⟨h1, h2⟩ := hLEOk ((hBne _).mp h)
          refine ⟨(hBeq _).mpr h1, fun hnz => ?_⟩
          obtain ⟨hle1, heq1⟩ := h2 ((hBeq _).mp hnz)
          exact ⟨hle1, fun hc1 => (heq1 hc1).imp (hBne _).mpr (hBne _).mpr⟩,
        fun h => hNzImp ((hBne _).mp h)⟩
    unfold v2IndFlagsAfterK at hK ⊢
    refine v2Obs_rd32_step (by dsimp only [Sl] at hmK; unfold v2CfSliceMem at hmK; fperm hmK)
      hK fun hK => ?_
    refine v2Obs_if_mono hK
      (fun hleNe hK => by
        refine v2Obs_rd32_step
          (by dsimp only [Sl] at hmK; unfold v2CfSliceMem at hmK; fperm hmK) hK fun hK => ?_
        refine v2Obs_if_mono hK (fun _ hq => ⟨hq, fun h0 => absurd h0 h13⟩) fun himp0 hK => ?_
        have himpEq : bImp = 0#32 := Classical.not_not.mp himp0
        refine v2Obs_rd32_step
          (by dsimp only [Sl] at hmK; unfold v2CfSliceMem at hmK; fperm hmK) hK fun hK => ?_
        refine v2Obs_if_mono hK
          (fun hnz0 hK => by
            refine v2Obs_rd64_step
              (by dsimp only [Sl] at hmK; unfold v2CfSliceMem at hmK; fperm hmK) hK fun hK => ?_
            refine v2Obs_if_mono hK (fun _ hq => ⟨hq, fun h0 => absurd h0 h13⟩) fun hncLe1 hK => ?_
            have hlenLe1 : lkIt.ctors.length ≤ 1 := by
              simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hncLe1; omega
            refine v2Obs_rd64_step
              (by dsimp only [Sl] at hmK; unfold v2CfSliceMem at hmK; fperm hmK) hK fun hK => ?_
            refine v2Obs_if_mono hK
              (fun hnc1 hK => by
                refine v2Obs_rd32_step
                  (by dsimp only [Sl] at hmK; unfold v2CfSliceMem at hmK; fperm hmK) hK fun hK => ?_
                refine v2Obs_if_mono hK
                  (fun heta0 hK => by
                    refine v2Obs_rd32_step
                      (by dsimp only [Sl] at hmK; unfold v2CfSliceMem at hmK; fperm hmK) hK
                      fun hK => ?_
                    refine v2Obs_if_mono hK (fun _ hq => ⟨hq, fun h0 => absurd h0 h13⟩)
                      fun hkNe hK => ?_
                    have hOk := hMkOk fun _ => ⟨himpEq, fun _ => ⟨hlenLe1, fun _ => Or.inr hkNe⟩⟩
                    exact v2Obs_flagsPickElim_mono (fun r mx ⟨hq, hr⟩ => ⟨hq, fun h0 => by
                      obtain ⟨hP, el', Rf, hm'⟩ := hr h0
                      exact ⟨isNz, bImp, bK, bPrj, bEta, bLE, isRecCur, el', Rf, hm', hP⟩⟩)
                      (v2Obs_flagsPickElim_cells hConj hMkNm hInc hDec hInL hAppIdx hMkPar
                        hLps1 hLpsR1 hInv1 hFrCur hmK hOk hK))
                  (fun hetaNe hK => by
                    have hOk := hMkOk fun _ => ⟨himpEq, fun _ => ⟨hlenLe1, fun _ => Or.inl hetaNe⟩⟩
                    exact v2Obs_flagsPickElim_mono (fun r mx ⟨hq, hr⟩ => ⟨hq, fun h0 => by
                      obtain ⟨hP, el', Rf, hm'⟩ := hr h0
                      exact ⟨isNz, bImp, bK, bPrj, bEta, bLE, isRecCur, el', Rf, hm', hP⟩⟩)
                      (v2Obs_flagsPickElim_cells hConj hMkNm hInc hDec hInL hAppIdx hMkPar
                        hLps1 hLpsR1 hInv1 hFrCur hmK hOk hK)))
              (fun hncNe1 hK => by
                have hOk := hMkOk fun _ => ⟨himpEq, fun _ => ⟨hlenLe1, fun hc1 =>
                  absurd (BitVec.eq_of_toNat_eq (by rw [hncEq, hc1]; rfl)) hncNe1⟩⟩
                exact v2Obs_flagsPickElim_mono (fun r mx ⟨hq, hr⟩ => ⟨hq, fun h0 => by
                  obtain ⟨hP, el', Rf, hm'⟩ := hr h0
                  exact ⟨isNz, bImp, bK, bPrj, bEta, bLE, isRecCur, el', Rf, hm', hP⟩⟩)
                  (v2Obs_flagsPickElim_cells hConj hMkNm hInc hDec hInL hAppIdx hMkPar
                    hLps1 hLpsR1 hInv1 hFrCur hmK hOk hK)))
          (fun hnzNe hK => by
            have hOk := hMkOk fun _ => ⟨himpEq, fun h0 => absurd h0 hnzNe⟩
            exact v2Obs_flagsPickElim_mono (fun r mx ⟨hq, hr⟩ => ⟨hq, fun h0 => by
              obtain ⟨hP, el', Rf, hm'⟩ := hr h0
              exact ⟨isNz, bImp, bK, bPrj, bEta, bLE, isRecCur, el', Rf, hm', hP⟩⟩)
              (v2Obs_flagsPickElim_cells hConj hMkNm hInc hDec hInL hAppIdx hMkPar
                hLps1 hLpsR1 hInv1 hFrCur hmK hOk hK)))
      (fun hle0 hK => by
        have hOk := hMkOk fun h => absurd h hle0
        have hLzRun : v2Call1 Γc "lk_level_zero" [] i64 ()
            (fun lz mx => lz = 1#64 ∧ mx = mK) mK :=
          v2Obs_call1_of_has hLvlZ ⟨rfl, rfl⟩
        refine v2Call1_mono (v2Obs_call1_conj hConj hK hLzRun) fun lz mx ⟨hK', hlz, hmx⟩ => ?_
        cases hmx; subst hlz
        have hmK120 : ∃ RK, (cell64 (st + 120#64) 0#64 ⋆
            (cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 140#64) bImp ⋆
             cell (t := i32) (st + 144#64) bK ⋆ cell (t := i32) (st + 148#64) bPrj ⋆
             cell (t := i32) (st + 152#64) bEta ⋆ cell (t := i32) (st + 156#64) bLE ⋆
             cell (t := i32) (st + 160#64) isRecCur ⋆ RK)) mK := by
          dsimp only [Sl] at hmK; unfold v2CfSliceMem at hmK; exact ⟨_, by fperm hmK⟩
        obtain ⟨_, hmK120⟩ := hmK120
        exact v2Obs_wr64_step hmK120 hK' fun m' hm' hq =>
          ⟨hq, fun _ => ⟨isNz, bImp, bK, bPrj, bEta, bLE, isRecCur, 1#64, _, by fperm hm', hOk⟩⟩)
  have hAfterProj :
      (bPrj = 0#32 → bEta = 0#32) →
      (bPrj ≠ 0#32 → lkIt.ctors.length = 1 ∧ indices = [] ∧ bImp = 0#32 ∧
        (bEta ≠ 0#32 → isRecCur = 0#32)) →
      v2IndFlagsAfterProj Γc st rt Q1 mT →
      v2IndFlagsAfterProj Γc st rt (fun r m' => Q1 r m' ∧ (r.1 = 0#32 →
        ∃ (isNz' isImp' isK' hasPrj' hasEta' hasLE' isRec' : BitVec 32) (el' : BitVec 64)
          (Rf : Mem 64 → Prop),
          (cell (t := i32) (st + 136#64) isNz' ⋆ cell (t := i32) (st + 140#64) isImp' ⋆
           cell (t := i32) (st + 144#64) isK' ⋆ cell (t := i32) (st + 148#64) hasPrj' ⋆
           cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 156#64) hasLE' ⋆
           cell (t := i32) (st + 160#64) isRec' ⋆ cell64 (st + 120#64) el' ⋆ Rf) m' ∧
          v2Stage2CheckOk lkIt indices resLvl
            (isRec' != 0#32) (isImp' != 0#32) (isK' != 0#32) (hasPrj' != 0#32)
            (hasEta' != 0#32) (hasLE' != 0#32) (isNz' != 0#32))) mT := by
    intro hPrjF hPrjT hP
    unfold v2IndFlagsAfterProj at hP ⊢
    refine v2Obs_rd32_step (by unfold v2CfSliceMem at hmT; fperm hmT)
      hP fun hP => ?_
    refine v2Obs_if_mono hP
      (fun _ hP => by
        refine v2Obs_rd64_step
          (by unfold v2CfSliceMem at hmT; fperm hmT) hP fun hP => ?_
        have hNzRun : v2Call1 Γc "lk_level_normalizes_to_zero" [i64, i64] i32
            (rt, resLvlPtr, ())
            (fun z m' => (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ Sl) m' ∧
              (z = (if uRes.isAlwaysZero then 1#32 else 0#32) ∨ z = 2#32)) mT :=
          v2Obs_call1_of_has hNZ (v2Obs_twoZoneExt_level_norm_zero hmT hResLvl
            fun res m' hm' hres => ⟨hm', hres⟩)
        refine v2Call1_mono (v2Obs_call1_conj hConj hP hNzRun) fun z m2 ⟨h2, hm2', hz⟩ => ?_
        refine v2Obs_if_mono h2 (fun _ hq => ⟨hq, fun h0 => absurd h0 h15⟩) fun hz2 h2 => ?_
        refine v2Obs_if_mono h2 (fun _ hq => ⟨hq, fun h0 => absurd h0 h13⟩) fun hz0 h2 => ?_
        have hResZ : resLvl.IsZero := by
          rcases hz with rfl | rfl
          · cases hlu : uRes.isAlwaysZero
            · simp [hlu] at hz0
            · exact lkLevel_isAlwaysZero_to_vLevel hResTr hlu
          · exact absurd rfl hz2
        refine v2Obs_rd64_step
          (by dsimp only [Sl] at hm2'; unfold v2CfSliceMem at hm2'; fperm hm2') h2 fun h2 => ?_
        refine v2Obs_if_mono h2 (fun _ hq => ⟨hq, fun h0 => absurd h0 h13⟩) fun hnc1 h2 => ?_
        have hlen1 : lkIt.ctors.length = 1 := by
          have h1 := Classical.not_not.mp hnc1; rw [← hncEq, h1]; rfl
        refine v2Obs_rd64_step
          (by dsimp only [Sl] at hm2'; unfold v2CfSliceMem at hm2'; fperm hm2') h2 fun h2 => ?_
        cases hcs : lkIt.ctors with
        | nil => rw [hcs] at hlen1; cases hlen1
        | cons c0 csRest =>
          rw [hcs] at hCtors1
          rcases hCtors1 with ⟨c0P, csTl, hcCs, hC0R, _⟩
          rcases hC0R with ⟨_, c0TyP, hcC0, _, hC0Ty⟩
          have hLh2 := lkTwoZoneExt_to_liveHeapInv hm2' hInv1.1.2.2.2.2.2.1
          have ⟨_, _, _, hGetCs0⟩ :=
            v2_ctor_obj_cell64 (rt := rt) hcCs (k := 0) (by simp) (by simp)
          have ⟨_, _, hC0TyCell, _⟩ :=
            v2_ctor_obj_cell64 (rt := rt) hcC0 (k := 1) (by simp) (by simp)
          have hCsRun : v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (ctors, 0#32, ())
              (fun c m' => c = c0P ∧ m' = m2) m2 :=
            v2Obs_call1_of_has hGet (hGetCs0 (by decide) m2 hLh2 _ _ ⟨rfl, rfl⟩)
          refine v2Call1_mono (v2Obs_call1_conj hConj h2 hCsRun) fun c m4 ⟨h4, hc, hm4⟩ => ?_
          cases hc; cases hm4
          have hTyRun : v2Call1 Γc "lk_ctor_decl_type" [i64] i64 (c0P, ())
              (fun ct m' => ct = c0TyP ∧ m' = m2) m2 :=
            v2Obs_call1_of_has hCtorTy (hC0TyCell m2 hLh2 _ _ ⟨rfl, rfl⟩)
          refine v2Call1_mono (v2Obs_call1_conj hConj h4 hTyRun)
            fun ct m5 ⟨⟨n, hn⟩, hct, hm5⟩ => ?_
          cases hct; cases hm5
          exact ⟨n, v2Obs_isKArityLoop_preserve hConj hIsSc hTag hGet
            (hAfterK m2 hPrjF hPrjT (fun _ => ⟨hResZ, hlen1⟩) hm2')
            (fun hq => ⟨hq, fun h0 => absurd h0 h13⟩) n c0TyP 0#64 hLh2 hC0Ty hn⟩)
      (fun hk0 hP => hAfterK mT hPrjF hPrjT (fun h => absurd h hk0) hmT hP)
  unfold v2IndFlagsElimTail at hT ⊢
  refine v2Obs_rd32_step (by unfold v2CfSliceMem at hmT; fperm hmT)
    hT fun hT => ?_
  refine v2Obs_if_mono hT
    (fun hprj0 hT => by
      refine v2Obs_rd32_step
        (by unfold v2CfSliceMem at hmT; fperm hmT) hT fun hT => ?_
      refine v2Obs_if_mono hT (fun _ hq => ⟨hq, fun h0 => absurd h0 h13⟩) fun heta0 hT => ?_
      exact hAfterProj (fun _ => Classical.not_not.mp heta0) (fun h => absurd hprj0 h) hT)
    (fun hprjNe hT => by
      refine v2Obs_rd64_step
        (by unfold v2CfSliceMem at hmT; fperm hmT) hT fun hT => ?_
      refine v2Obs_if_mono hT (fun _ hq => ⟨hq, fun h0 => absurd h0 h13⟩) fun hnc1 hT => ?_
      have hlen1 : lkIt.ctors.length = 1 := by
        have h1 := Classical.not_not.mp hnc1; rw [← hncEq, h1]; rfl
      refine v2Obs_rd64_step
        (by unfold v2CfSliceMem at hmT; fperm hmT) hT fun hT => ?_
      refine v2Obs_if_mono hT (fun _ hq => ⟨hq, fun h0 => absurd h0 h13⟩) fun hni0 hT => ?_
      have hidxNil : indices = [] := by
        have h0 := Classical.not_not.mp hni0
        have hlen0 : indices.length = 0 := by rw [← hniEq, h0]; rfl
        exact List.eq_nil_of_length_eq_zero hlen0
      refine v2Obs_rd32_step
        (by unfold v2CfSliceMem at hmT; fperm hmT) hT fun hT => ?_
      refine v2Obs_if_mono hT (fun _ hq => ⟨hq, fun h0 => absurd h0 h13⟩) fun himp0 hT => ?_
      have himpEq : bImp = 0#32 := Classical.not_not.mp himp0
      refine v2Obs_rd32_step
        (by unfold v2CfSliceMem at hmT; fperm hmT) hT fun hT => ?_
      refine v2Obs_if_mono hT
        (fun hetaNe hT => by
          refine v2Obs_rd32_step
            (by unfold v2CfSliceMem at hmT; fperm hmT) hT fun hT => ?_
          refine v2Obs_if_mono hT (fun _ hq => ⟨hq, fun h0 => absurd h0 h13⟩) fun hir0 hT => ?_
          exact hAfterProj (fun h => absurd h hprjNe)
            (fun _ => ⟨hlen1, hidxNil, himpEq, fun _ => Classical.not_not.mp hir0⟩) hT)
        (fun heta0 hT => hAfterProj (fun h => absurd h hprjNe)
          (fun _ => ⟨hlen1, hidxNil, himpEq, fun h => absurd h heta0⟩) hT))

/-- **Stage-2 Compiled CPS Walk (`v2Obs_checkFlags_walk`)**:
walks `MR 130`'s `v2IndCheckFlagsAndElimSpec` directly from `V2IndObsSt1`, proving ALL 6 conjuncts
of `v2Stage2CheckOk` from the compiled flag guards (`is_impred`, `has_projs`, `has_eta`, `is_k`,
`has_large_elim`, `is_not_zero`) + `lk_level_normalizes_to_zero` (`lkLevel_isAlwaysZero_to_vLevel`),
while tracking the exact flag cells `st + 136..160` through `v2IndFlagsPickElim` / `lk_level_zero`!
-/
theorem v2Obs_checkFlags_walk {Γc : Env} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st : BitVec 64} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {okInd : List Nat → Prop}
    {m1 : Mem 64} {Q1 : Post [i32]}
    (hCal : V2IndObsStage2Callees Γc)
    (hSt1 : V2IndObsSt1 env lkenv rt pool st lps lkIt params indices resLvl okInd m1)
    (hSpec : v2IndCheckFlagsAndElimSpec Γc (st, ()) m1 Q1 (fun _ _ _ _ => False)) :
    v2IndCheckFlagsAndElimSpec Γc (st, ()) m1
      (fun r m2 => Q1 r m2 ∧ (r.1 = 0#32 →
        ∃ (isNz isImp isK hasPrj hasEta hasLE isRec : BitVec 32) (el' : BitVec 64)
          (Rf : Mem 64 → Prop),
          (cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 140#64) isImp ⋆
           cell (t := i32) (st + 144#64) isK ⋆ cell (t := i32) (st + 148#64) hasPrj ⋆
           cell (t := i32) (st + 152#64) hasEta ⋆ cell (t := i32) (st + 156#64) hasLE ⋆
           cell (t := i32) (st + 160#64) isRec ⋆ cell64 (st + 120#64) el' ⋆ Rf) m2 ∧
          v2Stage2CheckOk lkIt indices resLvl
            (isRec != 0#32) (isImp != 0#32) (isK != 0#32) (hasPrj != 0#32)
            (hasEta != 0#32) (hasLE != 0#32) (isNz != 0#32)))
      (fun _ _ _ _ => False) := by
  have hCal' := hCal
  obtain ⟨_, hConj, _, _, hNZ, hImp, hIsK, hPrj, hEta, hLE, hIsSc, hTag, hGet, hCtorTy,
    hHasOcc, _, _, _, _, _, _, _⟩ := hCal'
  obtain ⟨_, lparams, nparams, indType, indName, ctors, nctors, resLvlPtr, nindices,
    isNz, isImp0, isK0, hasPrj0, hasEta0, hasLE0, isRec0, H1, ext, R, uRes, F,
    _, hncEq, hniEq, hLps1, hLpsR1, hIndT, _, hIndNm, hIndNmR, hCtors1, hCtorsR1,
    hResLvl, _, hResTr, hNzImp, hInv1, hFr1, hm1, _⟩ := hSt1
  have h13 : (13#32 : BitVec 32) ≠ 0#32 := by decide
  have h15 : (15#32 : BitVec 32) ≠ 0#32 := by decide
  rcases hIndT with ⟨inmP, otyP, ctP, hcInd, _, _, _⟩
  let bImp : BitVec 32 := if lkIt.isImpredicative then 1#32 else 0#32
  let bK : BitVec 32 := if lkIt.isK then 1#32 else 0#32
  let bPrj : BitVec 32 := if lkIt.hasProjections then 1#32 else 0#32
  let bEta : BitVec 32 := if lkIt.hasEta then 1#32 else 0#32
  let bLE : BitVec 32 := if lkIt.hasLargeElim then 1#32 else 0#32
  have hFl : ∀ {k : Nat} (hk : k < 5) (b : Bool) (mx : Mem 64) (Fm : Mem 64 → Prop),
      ([if lkIt.isImpredicative then (1 : UInt8) else 0, if lkIt.isK then 1 else 0,
        if lkIt.hasProjections then 1 else 0, if lkIt.hasEta then 1 else 0,
        if lkIt.hasLargeElim then 1 else 0][k]'(by simp; omega) = if b then 1 else 0) →
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ Fm) mx →
      lkScalarU8GetSpec (24 + k) (indType, ()) mx
        (fun r m' => r.1 = (if b then 1#32 else 0#32) ∧ m' = mx) (fun _ _ _ _ => False) := by
    intro k hk b mx Fm hbk hmx
    have hLh := lkTwoZoneExt_to_liveHeapInv hmx hInv1.1.2.2.2.2.2.1
    have hs := v2_ctor_scalar_u8 (rt := rt) hcInd (k := k) (by simp; omega) (by simp) mx hLh
      (fun r m' => r.1 = (if b then 1#32 else 0#32) ∧ m' = mx) (fun _ _ _ _ => False)
    simp only [List.length_cons, List.length_nil] at hs
    apply hs; rw [hbk]; cases b <;> exact ⟨by decide, trivial⟩
  let SlOf := fun iI iK iP iE iL iR =>
    v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
      resLvlPtr 0#64 isNz iI iK iP iE iL iR nindices F
  have hLoad1 : ∀ (off : BitVec 64) (k : Nat) (hk : k < 5) (b : Bool) (fn : Sym)
      (old0 : BitVec 32) (Fm : Mem 64 → Prop) (mx : Mem 64) (k1 k2 : Mem 64 → Prop),
      Γc.Has fn (lkScalarU8GetSpec (24 + k)) →
      ([if lkIt.isImpredicative then (1 : UInt8) else 0, if lkIt.isK then 1 else 0,
        if lkIt.hasProjections then 1 else 0, if lkIt.hasEta then 1 else 0,
        if lkIt.hasLargeElim then 1 else 0][k]'(by simp; omega) = if b then 1 else 0) →
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        cell64 (st + 56#64) indType ⋆ cell (t := i32) (st + off) old0 ⋆ Fm) mx →
      v2IndLoadFlag Γc st off fn k1 mx →
      (∀ m', (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        cell64 (st + 56#64) indType ⋆ cell (t := i32) (st + off) (if b then 1#32 else 0#32) ⋆
        Fm) m' → k1 m' → k2 m') →
      v2IndLoadFlag Γc st off fn k2 mx := by
    intro off k hk b fn old0 Fm mx k1 k2 hFn hbk hmx hl himp
    unfold v2IndLoadFlag at hl ⊢
    refine v2Obs_rd64_step (by fperm hmx) hl fun h1 => ?_
    have hRun : v2Call1 Γc fn [i64] i32 (indType, ())
        (fun fv m' => fv = (if b then 1#32 else 0#32) ∧ m' = mx) mx :=
      v2Obs_call1_of_has hFn (hFl hk b mx _ hbk (by fperm hmx))
    refine v2Call1_mono (v2Obs_call1_conj hConj h1 hRun) fun fv m' ⟨h2, hfv, hm'⟩ => ?_
    cases hm'; subst hfv
    have hIte : (if (if b then (1#32 : BitVec 32) else 0#32) ≠ 0#32 then (1#32 : BitVec 32)
        else 0#32) = (if b then 1#32 else 0#32) := by cases b <;> decide
    rw [hIte] at h2 ⊢
    exact v2Obs_wr32_step (by fperm hmx) h2 fun m'' hm'' hk1 => himp m'' (by fperm hm'') hk1
  -- Step 0: Read `st->rt`, load all 5 flags into `st + 140..156`
  unfold v2IndCheckFlagsAndElimSpec at hSpec ⊢; dsimp only at hSpec ⊢
  refine v2Obs_rd64_step (by unfold v2CfSliceMem at hm1; fperm hm1) hSpec fun h1 => ?_
  refine hLoad1 140#64 0 (by decide) lkIt.isImpredicative "lk_indtype_is_impredicative" isImp0 _
    m1 _ _ hImp rfl (by unfold v2CfSliceMem at hm1; fperm hm1) h1 fun m_a hm_a h2 => ?_
  refine hLoad1 144#64 1 (by decide) lkIt.isK "lk_indtype_is_k" isK0 _
    m_a _ _ hIsK rfl (by fperm hm_a) h2 fun m_b hm_b h3 => ?_
  refine hLoad1 148#64 2 (by decide) lkIt.hasProjections "lk_indtype_has_projections" hasPrj0 _
    m_b _ _ hPrj rfl (by fperm hm_b) h3 fun m_c hm_c h4 => ?_
  refine hLoad1 152#64 3 (by decide) lkIt.hasEta "lk_indtype_has_eta" hasEta0 _
    m_c _ _ hEta rfl (by fperm hm_c) h4 fun m_d hm_d h5 => ?_
  refine hLoad1 156#64 4 (by decide) lkIt.hasLargeElim "lk_indtype_has_large_elim" hasLE0 _
    m_d _ _ hLE rfl (by fperm hm_d) h5 fun m_f hm_f h6 => ?_
  have hmFl : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
      SlOf bImp bK bPrj bEta bLE isRec0) m_f := by
    dsimp only [SlOf]; unfold v2CfSliceMem; fperm hm_f
  -- Helper handling `afterImp` (`v2IndIsRecOuterLoop` -> `v2IndFlagsElimTail` -> AfterProj/AfterK)
  have hAfterImp : ∀ (m2 : Mem 64),
      (bImp ≠ 0#32 → resLvl.IsZero) →
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ SlOf bImp bK bPrj bEta bLE isRec0) m2 →
      v2Rd64 (st + 80#64) (fun cs0 m3 =>
        ∃ n, v2IndIsRecOuterLoop Γc st rt (v2IndFlagsElimTail Γc st rt Q1) (Q1 (15#32, ()))
          n cs0 m3) m2 →
      v2Rd64 (st + 80#64) (fun cs0 m3 =>
        ∃ n, v2IndIsRecOuterLoop Γc st rt
          (v2IndFlagsElimTail Γc st rt (fun r m' => Q1 r m' ∧ (r.1 = 0#32 →
            ∃ (isNz' isImp' isK' hasPrj' hasEta' hasLE' isRec' : BitVec 32) (el' : BitVec 64)
              (Rf : Mem 64 → Prop),
              (cell (t := i32) (st + 136#64) isNz' ⋆ cell (t := i32) (st + 140#64) isImp' ⋆
               cell (t := i32) (st + 144#64) isK' ⋆ cell (t := i32) (st + 148#64) hasPrj' ⋆
               cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 156#64) hasLE' ⋆
               cell (t := i32) (st + 160#64) isRec' ⋆ cell64 (st + 120#64) el' ⋆ Rf) m' ∧
              v2Stage2CheckOk lkIt indices resLvl
                (isRec' != 0#32) (isImp' != 0#32) (isK' != 0#32) (hasPrj' != 0#32)
                (hasEta' != 0#32) (hasLE' != 0#32) (isNz' != 0#32))))
          (fun mx => Q1 (15#32, ()) mx ∧ (15#32 = 0#32 →
            ∃ (isNz' isImp' isK' hasPrj' hasEta' hasLE' isRec' : BitVec 32) (el' : BitVec 64)
              (Rf : Mem 64 → Prop),
              (cell (t := i32) (st + 136#64) isNz' ⋆ cell (t := i32) (st + 140#64) isImp' ⋆
               cell (t := i32) (st + 144#64) isK' ⋆ cell (t := i32) (st + 148#64) hasPrj' ⋆
               cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 156#64) hasLE' ⋆
               cell (t := i32) (st + 160#64) isRec' ⋆ cell64 (st + 120#64) el' ⋆ Rf) mx ∧
              v2Stage2CheckOk lkIt indices resLvl
                (isRec' != 0#32) (isImp' != 0#32) (isK' != 0#32) (hasPrj' != 0#32)
                (hasEta' != 0#32) (hasLE' != 0#32) (isNz' != 0#32))) n cs0 m3) m2 := by
    intro m2 hImpZ hm2 hRdCs
    -- Tail proof once `is_rec` loop completes with `isRecCur` stored at `st + 160#64`:
    have hTail : ∀ (isRecCur : BitVec 32) (mT : Mem 64),
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ SlOf bImp bK bPrj bEta bLE isRecCur) mT →
        v2IndFlagsElimTail Γc st rt Q1 mT →
        v2IndFlagsElimTail Γc st rt (fun r m' => Q1 r m' ∧ (r.1 = 0#32 →
          ∃ (isNz' isImp' isK' hasPrj' hasEta' hasLE' isRec' : BitVec 32) (el' : BitVec 64)
            (Rf : Mem 64 → Prop),
            (cell (t := i32) (st + 136#64) isNz' ⋆ cell (t := i32) (st + 140#64) isImp' ⋆
             cell (t := i32) (st + 144#64) isK' ⋆ cell (t := i32) (st + 148#64) hasPrj' ⋆
             cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 156#64) hasLE' ⋆
             cell (t := i32) (st + 160#64) isRec' ⋆ cell64 (st + 120#64) el' ⋆ Rf) m' ∧
            v2Stage2CheckOk lkIt indices resLvl
              (isRec' != 0#32) (isImp' != 0#32) (isK' != 0#32) (hasPrj' != 0#32)
              (hasEta' != 0#32) (hasLE' != 0#32) (isNz' != 0#32))) mT :=
      fun isRecCur mT hmT hT =>
        v2Obs_checkFlags_elimTail_walk hCal hncEq hniEq hLps1 hLpsR1 hCtors1 hResLvl hResTr
          hNzImp hImpZ hInv1 (v2_cf_extFramed_upd hFr1) hmT hT
    -- Walk `v2IndIsRecOuterLoop` preserving `(LkTwoZoneExtInv rt H1 ... ⋆ SlOf ... isRecCur)`!
    have hInner : ∀ (ki : Nat) (tP : BitVec 64) (e : LkExpr) (isRecCur : BitVec 32) (mi : Mem 64)
        (onD1 onD2 : Mem 64 → Prop),
        (∀ ir' mx, (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
            SlOf bImp bK bPrj bEta bLE ir') mx → onD1 mx → onD2 mx) →
        LiveExprIn H1 tP e → HeapReach H1 (rcSupp R) tP →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ SlOf bImp bK bPrj bEta bLE isRecCur) mi →
        v2IndIsRecInnerLoop Γc st rt onD1 (Q1 (15#32, ())) ki tP mi →
        v2IndIsRecInnerLoop Γc st rt onD2 (fun mx => Q1 (15#32, ()) mx ∧ (15#32 = 0#32 →
          ∃ (isNz' isImp' isK' hasPrj' hasEta' hasLE' isRec' : BitVec 32) (el' : BitVec 64)
            (Rf : Mem 64 → Prop),
            (cell (t := i32) (st + 136#64) isNz' ⋆ cell (t := i32) (st + 140#64) isImp' ⋆
             cell (t := i32) (st + 144#64) isK' ⋆ cell (t := i32) (st + 148#64) hasPrj' ⋆
             cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 156#64) hasLE' ⋆
             cell (t := i32) (st + 160#64) isRec' ⋆ cell64 (st + 120#64) el' ⋆ Rf) mx ∧
            v2Stage2CheckOk lkIt indices resLvl
              (isRec' != 0#32) (isImp' != 0#32) (isK' != 0#32) (hasPrj' != 0#32)
              (hasEta' != 0#32) (hasLE' != 0#32) (isNz' != 0#32))) ki tP mi := by
      intro ki; induction ki with
      | zero =>
        intro tP e isRecCur mi onD1 onD2 hD he _ hmi hl
        have hScRun : v2Call1 Γc "lk_is_scalar" [i64] i32 (tP, ())
            (fun _ m' => m' = mi) mi := v2Obs_call1_of_has hIsSc rfl
        refine v2Call1_mono (v2Obs_call1_conj hConj hl hScRun) fun sc m1 ⟨h1, hm1⟩ => ?_
        cases hm1
        refine v2Obs_if_mono h1 (fun _ hd => hD isRecCur mi hmi hd) fun _ h1 => ?_
        have hLh := lkTwoZoneExt_to_liveHeapInv hmi hInv1.1.2.2.2.2.2.1
        obtain ⟨_, hns, _, _, _, hc⟩ := v2Obs_expr_ctor_fields he
        obtain ⟨hdr, _, _, _, _, hmh⟩ := liveCtor_sep hLh hc
        have hTagRun : v2Call1 Γc "lk_obj_tag" [i64] i32 (tP, ()) (fun _ m' => m' = mi) mi :=
          v2Obs_call1_of_has hTag (by dsimp only [lkObjTagSpec]
                                      rw [ite_eq_right (by rw [hns]; decide)]
                                      exact ⟨hdr, _, by fperm hmh, rfl⟩)
        exact v2Call1_mono (v2Obs_call1_conj hConj h1 hTagRun) fun _ m2 ⟨⟨ht, hd⟩, hm2⟩ =>
          by cases hm2; exact ⟨ht, hD isRecCur mi hmi hd⟩
      | succ ki ih =>
        intro tP e isRecCur mi onD1 onD2 hD he heR hmi hl
        have hScRun : v2Call1 Γc "lk_is_scalar" [i64] i32 (tP, ())
            (fun _ m' => m' = mi) mi := v2Obs_call1_of_has hIsSc rfl
        refine v2Call1_mono (v2Obs_call1_conj hConj hl hScRun) fun sc m1 ⟨h1, hm1⟩ => ?_
        cases hm1
        refine v2Obs_if_mono h1 (fun _ hd => hD isRecCur mi hmi hd) fun _ h1 => ?_
        have hLh := lkTwoZoneExt_to_liveHeapInv hmi hInv1.1.2.2.2.2.2.1
        obtain ⟨_, hns, tg, _, _, hc⟩ := v2Obs_expr_ctor_fields he
        obtain ⟨hdr, _, htg, _, _, hmh⟩ := liveCtor_sep hLh hc
        have hTagRun : v2Call1 Γc "lk_obj_tag" [i64] i32 (tP, ())
            (fun tv m' => tv = BitVec.setWidth 32 hdr.tag ∧ m' = mi) mi :=
          v2Obs_call1_of_has hTag (by dsimp only [lkObjTagSpec]
                                      rw [ite_eq_right (by rw [hns]; decide)]
                                      exact ⟨hdr, _, by fperm hmh, rfl, rfl⟩)
        refine v2Call1_mono (v2Obs_call1_conj hConj h1 hTagRun) fun tv m2 ⟨h2, htv, hm2⟩ => ?_
        cases hm2
        refine v2Obs_if_mono h2 (fun _ hd => hD isRecCur mi hmi hd) fun htv7 h2 => ?_
        have htg7 : tg = 7 := by
          have h7 := Classical.not_not.mp htv7; rw [h7] at htv
          have := congrArg BitVec.toNat htv; simp [htg] at this; omega
        subst htg7
        obtain ⟨_, _, _, _, rfl⟩ := v2Obs_liveExprIn_tag7_forallE he hc
        rcases he with ⟨nmP, domP, bdP, hcF, _, hDom, hBd⟩
        have ⟨eDom, _, _, hGet1⟩ := v2_ctor_obj_cell64 (rt := rt) hcF (k := 1) (by simp) (by simp)
        have ⟨eBd, _, _, hGet2⟩ := v2_ctor_obj_cell64 (rt := rt) hcF (k := 2) (by simp) (by simp)
        refine v2Obs_rd64_step
          (by dsimp only [SlOf] at hmi; unfold v2CfSliceMem at hmi; fperm hmi) h2 fun h2 => ?_
        refine v2Obs_rd64_step
          (by dsimp only [SlOf] at hmi; unfold v2CfSliceMem at hmi; fperm hmi) h2 fun h2 => ?_
        have hDomRun : v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (tP, 1#32, ())
            (fun d m' => d = domP ∧ m' = mi) mi :=
          v2Obs_call1_of_has hGet (hGet1 (by decide) mi hLh _ _ ⟨rfl, rfl⟩)
        refine v2Call1_mono (v2Obs_call1_conj hConj h2 hDomRun) fun d m3 ⟨h3, hd, hm3⟩ => ?_
        cases hd; cases hm3
        have hHoRun : v2Call1 Γc "lk_v2_ind_has_occ" [i64, i64, i64, i64] i32
            (rt, pool, indName, domP, ())
            (fun _ m4 => (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
              SlOf bImp bK bPrj bEta bLE isRecCur) m4) mi :=
          v2Obs_call1_of_has hHasOcc ⟨H1, ext, R, lkIt.name, _, SlOf bImp bK bPrj bEta bLE isRecCur,
            hInv1, v2_cf_extFramed_upd hFr1, hIndNm, hIndNmR, hDom,
            TwoZoneReach.step heR eDom, hmi, fun _ _ _ hm4 => hm4⟩
        refine v2Call1_mono (v2Obs_call1_conj hConj h3 hHoRun) fun ho m4 ⟨h4, hm4⟩ => ?_
        refine v2Obs_if_mono h4 (fun _ hq => ⟨hq, fun h0 => absurd h0 h15⟩) fun _ h4 => ?_
        refine v2Obs_if_mono h4
          (fun _ h4 => by
            have hm4_w : (cell (t := i32) (st + 160#64) isRecCur ⋆
                (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ cell64 st rt ⋆
                 cell64 (st + 8#64) pool ⋆ cell64 (st + 40#64) lparams ⋆
                 cell64 (st + 48#64) nparams ⋆ cell64 (st + 56#64) indType ⋆
                 cell64 (st + 64#64) indName ⋆ cell64 (st + 80#64) ctors ⋆
                 cell64 (st + 88#64) nctors ⋆ cell64 (st + 112#64) resLvlPtr ⋆
                 cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 136#64) isNz ⋆
                 cell (t := i32) (st + 140#64) bImp ⋆ cell (t := i32) (st + 144#64) bK ⋆
                 cell (t := i32) (st + 148#64) bPrj ⋆ cell (t := i32) (st + 152#64) bEta ⋆
                 cell (t := i32) (st + 156#64) bLE ⋆ cell64 (st + 216#64) nindices ⋆ F)) m4 := by
              dsimp only [SlOf] at hm4; unfold v2CfSliceMem at hm4; fperm hm4
            exact v2Obs_wr32_step hm4_w h4 fun m5 hm5 hd =>
              hD 1#32 m5 (by dsimp only [SlOf]; unfold v2CfSliceMem; fperm hm5) hd)
          (fun _ h4 => by
            have hLh4 := lkTwoZoneExt_to_liveHeapInv hm4 hInv1.1.2.2.2.2.2.1
            have hBdRun : v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (tP, 2#32, ())
                (fun b m' => b = bdP ∧ m' = m4) m4 :=
              v2Obs_call1_of_has hGet (hGet2 (by decide) m4 hLh4 _ _ ⟨rfl, rfl⟩)
            refine v2Call1_mono (v2Obs_call1_conj hConj h4 hBdRun) fun b m5 ⟨h5, hb, hm5⟩ => ?_
            cases hb; cases hm5
            exact ih bdP _ isRecCur m4 onD1 onD2 hD hBd (TwoZoneReach.step heR eBd) hm4 h5)
    have hOuter : ∀ (ko : Nat) (csP : BitVec 64) (csL : List LkConstructor) (isRecCur : BitVec 32)
        (mo : Mem 64),
        LkListRealizes H1 LkPersistMap.empty (LkConstructor.Realizes H1 LkPersistMap.empty)
          csL csP →
        HeapReach H1 (rcSupp R) csP →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ SlOf bImp bK bPrj bEta bLE isRecCur) mo →
        v2IndIsRecOuterLoop Γc st rt (v2IndFlagsElimTail Γc st rt Q1) (Q1 (15#32, ())) ko csP mo →
        v2IndIsRecOuterLoop Γc st rt
          (v2IndFlagsElimTail Γc st rt (fun r m' => Q1 r m' ∧ (r.1 = 0#32 →
            ∃ (isNz' isImp' isK' hasPrj' hasEta' hasLE' isRec' : BitVec 32) (el' : BitVec 64)
              (Rf : Mem 64 → Prop),
              (cell (t := i32) (st + 136#64) isNz' ⋆ cell (t := i32) (st + 140#64) isImp' ⋆
               cell (t := i32) (st + 144#64) isK' ⋆ cell (t := i32) (st + 148#64) hasPrj' ⋆
               cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 156#64) hasLE' ⋆
               cell (t := i32) (st + 160#64) isRec' ⋆ cell64 (st + 120#64) el' ⋆ Rf) m' ∧
              v2Stage2CheckOk lkIt indices resLvl
                (isRec' != 0#32) (isImp' != 0#32) (isK' != 0#32) (hasPrj' != 0#32)
                (hasEta' != 0#32) (hasLE' != 0#32) (isNz' != 0#32))))
          (fun mx => Q1 (15#32, ()) mx ∧ (15#32 = 0#32 →
            ∃ (isNz' isImp' isK' hasPrj' hasEta' hasLE' isRec' : BitVec 32) (el' : BitVec 64)
              (Rf : Mem 64 → Prop),
              (cell (t := i32) (st + 136#64) isNz' ⋆ cell (t := i32) (st + 140#64) isImp' ⋆
               cell (t := i32) (st + 144#64) isK' ⋆ cell (t := i32) (st + 148#64) hasPrj' ⋆
               cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 156#64) hasLE' ⋆
               cell (t := i32) (st + 160#64) isRec' ⋆ cell64 (st + 120#64) el' ⋆ Rf) mx ∧
              v2Stage2CheckOk lkIt indices resLvl
                (isRec' != 0#32) (isImp' != 0#32) (isK' != 0#32) (hasPrj' != 0#32)
                (hasEta' != 0#32) (hasLE' != 0#32) (isNz' != 0#32))) ko csP mo := by
      intro ko; induction ko with
      | zero =>
        intro csP _ isRecCur mo _ _ hmo hl
        have hScRun : v2Call1 Γc "lk_is_scalar" [i64] i32 (csP, ()) (fun _ m' => m' = mo) mo :=
          v2Obs_call1_of_has hIsSc rfl
        exact v2Call1_mono (v2Obs_call1_conj hConj hl hScRun) fun _ m1 ⟨⟨hsc, hd⟩, hm1⟩ =>
          by cases hm1; exact ⟨hsc, hTail isRecCur mo hmo hd⟩
      | succ ko ih =>
        intro csP csL isRecCur mo hCs hCsR hmo hl
        have hScRun : v2Call1 Γc "lk_is_scalar" [i64] i32 (csP, ())
            (fun sc m' => sc = (if isTaggedScalar csP then 1#32 else 0#32) ∧ m' = mo) mo :=
          v2Obs_call1_of_has hIsSc ⟨rfl, rfl⟩
        refine v2Call1_mono (v2Obs_call1_conj hConj hl hScRun) fun sc m1 ⟨h1, hsc, hm1⟩ => ?_
        cases hm1
        refine v2Obs_if_mono h1 (fun _ hd => hTail isRecCur mo hmo hd) fun hsc0 h1 => ?_
        cases csL with
        | nil =>
          subst hCs; simp only [show isTaggedScalar 1#64 = true by decide, ↓reduceIte] at hsc
          exact False.elim (hsc0 (hsc ▸ by decide))
        | cons c0 csTl =>
          rcases hCs with ⟨c0P, tlP, hcCs, hC0, hTl⟩
          rcases hC0 with ⟨_, t0P, hcC0, _, hT0⟩
          have hLh := lkTwoZoneExt_to_liveHeapInv hmo hInv1.1.2.2.2.2.2.1
          have ⟨eC0, _, _, hGet0⟩ := v2_ctor_obj_cell64 (rt := rt) hcCs (k := 0) (by simp) (by simp)
          have ⟨eTl, _, _, hGet1⟩ := v2_ctor_obj_cell64 (rt := rt) hcCs (k := 1) (by simp) (by simp)
          have ⟨eT0, _, hTyCell, _⟩ :=
            v2_ctor_obj_cell64 (rt := rt) hcC0 (k := 1) (by simp) (by simp)
          have hC0Run : v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (csP, 0#32, ())
              (fun c m' => c = c0P ∧ m' = mo) mo :=
            v2Obs_call1_of_has hGet (hGet0 (by decide) mo hLh _ _ ⟨rfl, rfl⟩)
          refine v2Call1_mono (v2Obs_call1_conj hConj h1 hC0Run) fun c m2 ⟨h2, hc, hm2⟩ => ?_
          cases hc; cases hm2
          have hT0Run : v2Call1 Γc "lk_ctor_decl_type" [i64] i64 (c0P, ())
              (fun t m' => t = t0P ∧ m' = mo) mo :=
            v2Obs_call1_of_has hCtorTy (hTyCell mo hLh _ _ ⟨rfl, rfl⟩)
          refine v2Call1_mono (v2Obs_call1_conj hConj h2 hT0Run) fun t m3 ⟨⟨ki, hki⟩, ht, hm3⟩ => ?_
          cases ht; cases hm3
          refine ⟨ki, hInner ki t0P c0.type isRecCur mo _ _ (fun ir' m4 hm4 h4 => ?_)
            hT0 (TwoZoneReach.step (TwoZoneReach.step hCsR eC0) eT0) hmo hki⟩
          refine v2Obs_rd32_step
            (by dsimp only [SlOf] at hm4; unfold v2CfSliceMem at hm4; fperm hm4) h4 fun h4 => ?_
          refine v2Obs_if_mono h4 (fun _ hd => hTail ir' m4 hm4 hd) fun _ h4 => ?_
          have hLh4 := lkTwoZoneExt_to_liveHeapInv hm4 hInv1.1.2.2.2.2.2.1
          have hTlRun : v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (csP, 1#32, ())
              (fun tl m' => tl = tlP ∧ m' = m4) m4 :=
            v2Obs_call1_of_has hGet (hGet1 (by decide) m4 hLh4 _ _ ⟨rfl, rfl⟩)
          refine v2Call1_mono (v2Obs_call1_conj hConj h4 hTlRun) fun tl m6 ⟨h6, htl, hm6⟩ => ?_
          cases htl; cases hm6
          exact ih tlP csTl ir' m4 hTl (TwoZoneReach.step hCsR eTl) hm4 h6
    refine v2Obs_rd64_step
      (by dsimp only [SlOf] at hm2; unfold v2CfSliceMem at hm2; fperm hm2) hRdCs fun ⟨n, hn⟩ =>
      ⟨n, hOuter n ctors lkIt.ctors isRec0 m2 hCtors1 hCtorsR1 hm2 hn⟩
  -- Step 1: `if st->is_impred != 0 { lk_level_normalizes_to_zero(...) }` -> `afterImp`
  refine v2Obs_rd32_step (by dsimp only [SlOf] at hmFl; unfold v2CfSliceMem at hmFl; fperm hmFl)
    h6 fun h7 => ?_
  refine v2Obs_if_mono h7
    (fun himpNe h7 => by
      refine v2Obs_rd64_step (by dsimp only [SlOf] at hmFl; unfold v2CfSliceMem at hmFl; fperm hmFl)
        h7 fun h7 => ?_
      have hNzRun : v2Call1 Γc "lk_level_normalizes_to_zero" [i64, i64] i32 (rt, resLvlPtr, ())
          (fun z m3 => (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
              SlOf bImp bK bPrj bEta bLE isRec0) m3 ∧
            (z = (if uRes.isAlwaysZero then 1#32 else 0#32) ∨ z = 2#32)) m_f :=
        v2Obs_call1_of_has hNZ (v2Obs_twoZoneExt_level_norm_zero hmFl hResLvl
          fun res m' hm' hres => ⟨hm', hres⟩)
      refine v2Call1_mono (v2Obs_call1_conj hConj h7 hNzRun) fun z m3 ⟨h8, hm3, hz⟩ => ?_
      refine v2Obs_if_mono h8 (fun _ hq => ⟨hq, fun h0 => absurd h0 h15⟩) fun hz2 h8 => ?_
      refine v2Obs_if_mono h8 (fun _ hq => ⟨hq, fun h0 => absurd h0 h13⟩) fun hz0 h8 => ?_
      have hResZ : resLvl.IsZero := by
        rcases hz with rfl | rfl
        · cases hlu : uRes.isAlwaysZero
          · simp [hlu] at hz0
          · exact lkLevel_isAlwaysZero_to_vLevel hResTr hlu
        · exact absurd rfl hz2
      exact hAfterImp m3 (fun _ => hResZ) hm3 h8)
    (fun himp0 h7 => hAfterImp m_f (fun h => absurd h himp0) hmFl h7)

/-- **Stage-2 Compiled Observation Extraction (exact `v2IndStagesObs.2` signature!)**:
combines arbitrary caller `Q1`, `MR 159`'s `lkV2IndCheckFlagsSpec` (giving `V2IndObsSt2`), and
`v2Obs_checkFlags_walk` (from `MR 130`'s `v2IndCheckFlagsAndElimSpec`, giving `v2Stage2CheckOk`)
via `v2ObsEnvConj Γc`! -/
theorem v2Obs_stage2_check_flags_and_elim {Γc : Env} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st : BitVec 64} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {okInd : List Nat → Prop}
    {m1 : Mem 64} {Q1 : Post [i32]}
    (hCal : V2IndObsStage2Callees Γc)
    (hSpecTriv : v2IndCheckFlagsAndElimSpec Γc (st, ()) m1 (fun _ _ => True) (fun _ _ _ _ => False))
    (hSt1 : V2IndObsSt1 env lkenv rt pool st lps lkIt params indices resLvl okInd m1)
    (hQ1 : Γc "lk_v2_ind_check_flags_and_elim" [i64] [i32] (st, ()) m1 Q1 (fun _ _ _ _ => False)) :
    Γc "lk_v2_ind_check_flags_and_elim" [i64] [i32] (st, ()) m1
      (fun r m2 => Q1 r m2 ∧ (r.1 = 0#32 →
        ∃ isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB,
          v2Stage2CheckOk lkIt indices resLvl isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
            isNotZeroB ∧
          V2IndObsSt2 env lkenv rt pool st lps lkIt params indices resLvl okInd
            isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m2))
      (fun _ _ _ _ => False) := by
  have hCal' := hCal
  obtain ⟨hMono, hConj, hSafeHas, hSpecHas, _⟩ := hCal'
  obtain ⟨hLpsNd, lparams, nparams, indType, indName, ctors, nctors, resLvlPtr, nindices,
    isNz, isImp0, isK0, hasPrj0, hasEta0, hasLE0, isRec0, H1, ext, R, uRes, F,
    hnpLe, hncEq, hniEq, hLps1, hLpsR1, hIndT, hIndTR, hIndNm, hIndNmR, hCtors1, hCtorsR1,
    hResLvl, hResLvlR, hResTr, hNzImp, hInv1, hFr1, hm1, hHook⟩ := hSt1
  have hSt1' : V2IndObsSt1 env lkenv rt pool st lps lkIt params indices resLvl okInd m1 :=
    ⟨hLpsNd, lparams, nparams, indType, indName, ctors, nctors, resLvlPtr, nindices,
     isNz, isImp0, isK0, hasPrj0, hasEta0, hasLE0, isRec0, H1, ext, R, uRes, F,
     hnpLe, hncEq, hniEq, hLps1, hLpsR1, hIndT, hIndTR, hIndNm, hIndNmR, hCtors1, hCtorsR1,
     hResLvl, hResLvlR, hResTr, hNzImp, hInv1, hFr1, hm1, hHook⟩
  have hSafe : Γc "lk_v2_ind_check_flags_and_elim" [i64] [i32] (st, ()) m1
      (fun r m2 => ∃ (elimLvl' : BitVec 64) (isImp' isK' hasPrj' hasEta' hasLE' isRec' : BitVec 32)
        (H2 : LkHeapMap),
        LkHeapLeOn (HeapReach H1 (rcSupp R)) H1 H2 ∧
        v2HeapInv H2 (bagAdd (v2BagOfOptPtr elimLvl') R) ∧
        (r.1 = 0#32 → elimLvl' ≠ 0#64 ∧
          ((elimLvl' = 1#64 ∧ LiveLevelIn H2 elimLvl' .zero) ∨
            ∃ uNm, LiveLevelIn H2 elimLvl' (.param uNm))) ∧
        (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
          v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
            resLvlPtr elimLvl' isNz isImp' isK' hasPrj' hasEta' hasLE' isRec' nindices F) m2)
      (fun _ _ _ _ => False) :=
    hSafeHas (st, ()) m1 _ _
      ⟨rt, pool, lparams, nparams, indType, indName, ctors, nctors, resLvlPtr,
       isNz, isImp0, isK0, hasPrj0, hasEta0, hasLE0, isRec0, nindices, H1, ext, R,
       lps, lkIt, lkIt.name, uRes, F, hLpsNd, hncEq, hLps1, hLpsR1, hIndT, hIndNm, hIndNmR,
       hCtors1, hCtorsR1, hResLvl, hResLvlR, hInv1, hFr1, hm1,
       fun rc el' iI iK iP iE iL iR H2 m2 hle hinv hel hm2 =>
         ⟨el', iI, iK, iP, iE, iL, iR, H2, hle, hinv, hel, hm2⟩⟩
  have hSem : Γc "lk_v2_ind_check_flags_and_elim" [i64] [i32] (st, ()) m1
      (fun r m2 => r.1 = 0#32 →
        ∃ (isNz' isImp' isK' hasPrj' hasEta' hasLE' isRec' : BitVec 32) (el' : BitVec 64)
          (Rf : Mem 64 → Prop),
          (cell (t := i32) (st + 136#64) isNz' ⋆ cell (t := i32) (st + 140#64) isImp' ⋆
           cell (t := i32) (st + 144#64) isK' ⋆ cell (t := i32) (st + 148#64) hasPrj' ⋆
           cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 156#64) hasLE' ⋆
           cell (t := i32) (st + 160#64) isRec' ⋆ cell64 (st + 120#64) el' ⋆ Rf) m2 ∧
          v2Stage2CheckOk lkIt indices resLvl
            (isRec' != 0#32) (isImp' != 0#32) (isK' != 0#32) (hasPrj' != 0#32)
            (hasEta' != 0#32) (hasLE' != 0#32) (isNz' != 0#32))
      (fun _ _ _ _ => False) :=
    hMono _ _ _ _ _ _ _ _ (fun _ _ h => h.2)
      (hSpecHas (st, ()) m1 _ _ (v2Obs_checkFlags_walk hCal hSt1' hSpecTriv))
  refine hMono _ _ _ _ _ _ _ _ ?_ (hConj hQ1 (hConj hSafe hSem))
  rintro ⟨rc, ⟨⟩⟩ m2 ⟨hq1, ⟨el', isImp', isK', hasPrj', hasEta', hasLE', isRec', H2,
    hLe2, hInv2, hEl2, hm2⟩, hSemOk⟩
  refine ⟨hq1, fun h0 => ?_⟩
  obtain ⟨hElNe, hElLive⟩ := hEl2 h0
  obtain ⟨isNzS, isImpS, isKS, hasPrjS, hasEtaS, hasLES, isRecS, _, _, hmCells, hS2Ok⟩ := hSemOk h0
  have hCell32Eq : ∀ {a : BitVec 64} {v1 v2 : BitVec 32} {F1 F2 : Mem 64 → Prop},
      (cell (t := i32) a v1 ⋆ F1) m2 → (cell (t := i32) a v2 ⋆ F2) m2 → v1 = v2 :=
    fun h1 h2 => v2Obs_cell_eq_of_sep (t := i32) h1 h2 (by decide) fun x y hxy => by
      have h := congrArg (scalarFromBytes i32) hxy
      rwa [scalarFromBytes_toBytes i32 rfl, scalarFromBytes_toBytes i32 rfl] at h
  have hEqNz : isNzS = isNz :=
    hCell32Eq (by fperm hmCells) (by unfold v2CfSliceMem at hm2; fperm hm2)
  have hEqImp : isImpS = isImp' :=
    hCell32Eq (by fperm hmCells) (by unfold v2CfSliceMem at hm2; fperm hm2)
  have hEqK : isKS = isK' :=
    hCell32Eq (by fperm hmCells) (by unfold v2CfSliceMem at hm2; fperm hm2)
  have hEqPrj : hasPrjS = hasPrj' :=
    hCell32Eq (by fperm hmCells) (by unfold v2CfSliceMem at hm2; fperm hm2)
  have hEqEta : hasEtaS = hasEta' :=
    hCell32Eq (by fperm hmCells) (by unfold v2CfSliceMem at hm2; fperm hm2)
  have hEqLE : hasLES = hasLE' :=
    hCell32Eq (by fperm hmCells) (by unfold v2CfSliceMem at hm2; fperm hm2)
  have hEqRec : isRecS = isRec' :=
    hCell32Eq (by fperm hmCells) (by unfold v2CfSliceMem at hm2; fperm hm2)
  cases hEqNz; cases hEqImp; cases hEqK; cases hEqPrj; cases hEqEta; cases hEqLE; cases hEqRec
  have hBne : ∀ x : BitVec 32, (x ≠ 0#32) ↔ (x != 0#32) = true := fun x => by simp [bne_iff_ne]
  have hIndT2 : LkInductiveType.Realizes H2 LkPersistMap.empty lkIt indType :=
    v2Obs_indType_realizes_monoOn hLe2 (heapClosed_reach H1 _) hIndTR hIndT
  refine ⟨isRec' != 0#32, isImp' != 0#32, isK' != 0#32, hasPrj' != 0#32,
    hasEta' != 0#32, hasLE' != 0#32, isNz != 0#32, hS2Ok,
    hLpsNd, lparams, nparams, indType, indName, ctors, nctors, resLvlPtr, el', nindices,
    isNz, isImp', isK', hasPrj', hasEta', hasLE', isRec', H2, ext, R, uRes, F,
    hnpLe, hncEq, hniEq,
    liveLpsIn_mono_on hLe2 (heapClosed_reach H1 _) hLpsR1 hLps1,
    heapReach_mono_leOn_sub (heapClosed_reach H1 _) hLe2
      (fun _ h => TwoZoneReach.root h) lparams hLpsR1,
    hIndT2,
    heapReach_mono_leOn_sub (heapClosed_reach H1 _) hLe2
      (fun _ h => TwoZoneReach.root h) indType hIndTR,
    liveNameIn_mono_on hLe2 (heapClosed_reach H1 _) hIndNmR hIndNm,
    heapReach_mono_leOn_sub (heapClosed_reach H1 _) hLe2
      (fun _ h => TwoZoneReach.root h) indName hIndNmR,
    v2Obs_listRealizes_monoOn (P := fun H => LkConstructor.Realizes H LkPersistMap.empty)
      hLe2 (heapClosed_reach H1 _)
      (fun _ _ hq => v2Obs_ctor_realizes_monoOn hLe2 (heapClosed_reach H1 _) hq)
      hCtorsR1 hCtors1,
    heapReach_mono_leOn_sub (heapClosed_reach H1 _) hLe2
      (fun _ h => TwoZoneReach.root h) ctors hCtorsR1,
    liveLevelIn_mono_on hLe2 (heapClosed_reach H1 _) hResLvlR hResLvl,
    heapReach_mono_leOn_sub (heapClosed_reach H1 _) hLe2
      (fun _ h => TwoZoneReach.root h) resLvlPtr hResLvlR,
    hResTr, hElNe, hElLive,
    hBne isRec', hBne isImp', hBne isK', hBne hasPrj', hBne hasEta', hBne hasLE', hBne isNz,
    fun h => hNzImp ((hBne isNz).mpr h), hInv2, v2_cf_extFramed_upd hFr1, hm2, hHook⟩

end

#assert_std3 v2Obs_rd32_step
#assert_std3 v2Obs_twoZoneExt_level_norm_zero
#assert_std3 v2Obs_env_contains_aligned
#assert_std3 v2Obs_teleWFCastB_append
#assert_std3 v2Obs_teleWFCastB_pi_step
#assert_std3 v2Stage1CheckOkCastB
#assert_std3 v2Stage1CheckOkCastB_to_checkOk
#assert_std3 v2Obs_tcExprWrap_extract
#assert_std3 v2Obs_checkType_freshness_walk
#assert_std3 V2IndObsStage1TcRun
#assert_std3 v2Obs_stage1_check_type_castB
#assert_std3 v2Obs_stage1_check_type
#assert_std3 V2IndObsStage2Callees
#assert_std3 v2Obs_checkFlags_walk
#assert_std3 v2Obs_stage2_check_flags_and_elim

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage12
