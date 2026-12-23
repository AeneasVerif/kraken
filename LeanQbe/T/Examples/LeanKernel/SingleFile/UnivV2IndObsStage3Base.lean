/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage12
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpCanonLoop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBridges
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlGeq
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` Stage-3 Observation Base (`SingleFile/UnivV2IndObsStage3Base`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`,
`0` `maxHeartbeats`, `0` new `structure`/`inductive`/`class`/`abbrev .*Hyp`) foundation for
Stage 3 (`lk_v2_ind_check_ctors`) compiled observation extraction:

1. **Pure Layer-1 Level, Occurrence, App-Spine, Positivity, & Hook Bridges**:
   - `v2Obs_lkLevelIsGeq_to_vLevel`: bridges `lkLevelIsGeqBool lu lv = true` directly to
     `VLevel.LE vv vu` across `lkLevelToVLevel` using `lkLevelIsGeqBool_sem`.
   - `v2Obs_lkExprHasOcc` & `v2Obs_hasIndOcc_of_noOcc`: structural occurrence check matching
     compiled `lk_v2_ind_has_occ`, bridging `v2Obs_lkExprHasOcc indNm e = false` into
     `vd.hasIndOcc e' = false` across `TrExprS`.
   - `v2Obs_lkMkAppN`, `v2Obs_trExprS_mkAppN`, `v2Obs_eqv_const_inv`, `v2Obs_eqv_fvar_inv`:
     exact app-spine translation and `LkExpr.eqv` inversion for `.const` and `.fvar`.
   - `v2Obs_parseValidIndApp_of_apps`, `v2Obs_isPosField_of_noOcc`,
     `v2Obs_isPosField_of_recTele`: direct Layer-1A `parseValidIndApp` / `IsPosField`
     constructors for Stage 3 positivity and return-app checks.
   - `V2IndObsCanonHooksOk` & `v2Obs_canonHooksOk_of_noShadow`: std3 hook guard bridging
     `LkInductNoHookShadow` / canonical prelude declarations into all 4 hook conjuncts of
     `v2Stage3CheckOk`.
2. **Stage-3 `CastB` Check Predicate & Lifting**:
   - `V2IndObsCtorFieldsWFCastB`, `v2Stage3CheckOkCastB`, and `v2Stage3CheckOkCastB_to_checkOk`:
     exact `HasTypeCastB` counterpart of `v2Stage3CheckOk` mirroring Stage 1's
     `v2Stage1CheckOkCastB`.
3. **Compiled Helper Walks (`v2Obs_hasOcc_walk`, `v2Obs_validApp_walk`)**:
   - Constructively walk compiled `v2IndHasOccSpec` and `v2IndIsValidAppSpec` (ZERO `hSpecTriv`!)
     to extract `v2Obs_lkExprHasOcc indNm e = false` and exact valid-app spines directly from
     compiled `lk_v2_ind_has_occ` and `lk_v2_ind_is_valid_app`.
4. **Two-Zone `lk_level_is_geq` & `lk_v2_ind_tc_infer` Steppers**:
   - `v2Obs_twoZoneExt_level_is_geq` and `v2Obs_indTcInfer_step`.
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
    throwError "architecture-specific import leaked into UnivV2IndObsStage3Base: {arch}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage3Base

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
open UnivAlgLevelWpBase (lkTwoZoneExt_split_ro)
open UnivAlgLevelWpCanonLoop (lkLevelIsGeqTwoZoneSpec)
open UnivTcCicRuntimeWpBase (lkLevelIsGeqBool_sem)
open UnivTcCicEnvWpBase (liveNameIn_to_upNameAt liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec lkTwoZoneExt_malloc_buf
  lkTwoZoneExt_free_buf)
open UnivTcCicEnvWpBridges (lkExprEqvExtSpec)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn LiveFootprint BorrowStepH FreshOwnedH
  liveFootprint_reach liveFootprint_mono_on liveExprIn_liveObjAtH)
open UnivTcDefEqStructWpBase (vLCtxFreshFVar trExprS_open_fvar lc_of_open_fvar)
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcFullCicBase (TcCastMeta TcInferPreCastB TcInferPostCastB TrExprCohSub denVOfHC
  denVOfHC_mono_on lkExprLC LkExprLevelsBound lkExprLC_of_live_data_zero)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundChecks
open UnivV2SimpleIndSoundCtors UnivV2SimpleIndSoundTop
open UnivV2SimpleIndExtractTop
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeState
open UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeStOps
open UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeChecks1
open UnivV2SimpleIndSafeCheckCtorsBase
open UnivV2SimpleIndSafeTop
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1
open UnivV2IndObsStage1Loop UnivV2IndObsStage1Walk UnivV2IndObsStage12

/-! ## 1. Pure Layer-1 Level, Occurrence, App-Spine, Positivity, & Hook Bridges -/

private theorem v2Obs_lookupParamIdx_of_nodup :
    ∀ {lps : List LkName}, lps.Nodup → ∀ {i : Nat} (hi : i < lps.length),
      lkLookupParamIdx lps (lps[i]'hi) = some i
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => by simp [lkLookupParamIdx]
  | p :: ps, hnd, i + 1, hi => by
    rw [List.nodup_cons] at hnd
    have hlt : i < ps.length := Nat.lt_of_succ_lt_succ hi
    have hne : (p == ps[i]'hlt) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      exact hnd.1 (heq ▸ List.getElem_mem hlt)
    simp only [List.getElem_cons_succ, lkLookupParamIdx, hne, Bool.false_eq_true, ↓reduceIte,
      v2Obs_lookupParamIdx_of_nodup hnd.2 hlt, Option.map_some]

private theorem v2Obs_vLevel_eval_congr {U : Nat} {v1 v2 : Nat → Nat}
    (heq : ∀ i < U, v1 i = v2 i) :
    ∀ {l : VLevel}, l.WF U → l.eval v1 = l.eval v2
  | .zero, _ => rfl
  | .succ _, h => congrArg (· + 1) (v2Obs_vLevel_eval_congr heq h)
  | .max _ _, ⟨ha, hb⟩ => by
    simp only [VLevel.eval, v2Obs_vLevel_eval_congr heq ha, v2Obs_vLevel_eval_congr heq hb]
  | .imax _ _, ⟨ha, hb⟩ => by
    simp only [VLevel.eval, v2Obs_vLevel_eval_congr heq ha, v2Obs_vLevel_eval_congr heq hb]
  | .param i, hi => heq i hi

public section

/-- Pure Lean 4.38.0 `lkLevelIsGeqBool` to `VLevel.LE` bridge across `lkLevelToVLevel`
(uses `UnivTcCicRuntimeWpBase.lkLevelIsGeqBool_sem` + `lkLevelToVLevel_eval`). -/
theorem v2Obs_lkLevelIsGeq_to_vLevel {lps : List LkName} (hnd : lps.Nodup)
    {lu lv : LkLevel} {vu vv : VLevel}
    (hu : lkLevelToVLevel lps lu = some vu) (hv : lkLevelToVLevel lps lv = some vv)
    (hgeq : Core.ProofsLevelCanonicalBase.lkLevelIsGeqBool lu lv = true) : vv.LE vu := by
  intro val
  let ρ : LkName → Nat := fun nm =>
    match lkLookupParamIdx lps nm with
    | some i => val i
    | none => 0
  have hsem := lkLevelIsGeqBool_sem ρ lu lv hgeq
  rw [lkLevelToVLevel_eval ρ hu, lkLevelToVLevel_eval ρ hv] at hsem
  have hcongr : ∀ i < lps.length,
      (match lps[i]? with | some nm => ρ nm | none => 0) = val i := fun i hi => by
    rw [List.getElem?_eq_getElem hi]
    dsimp only [ρ]
    rw [v2Obs_lookupParamIdx_of_nodup hnd hi]
  have heqU := v2Obs_vLevel_eval_congr hcongr (lkLevelToVLevel_wf hu)
  have heqV := v2Obs_vLevel_eval_congr hcongr (lkLevelToVLevel_wf hv)
  exact heqU ▸ heqV ▸ hsem

/-- Pure structural constant-occurrence predicate on `LkExpr` mirroring compiled
`lk_v2_ind_has_occ(rt, pool, ind_name, e)`. -/
@[expose] def v2Obs_lkExprHasOcc (nm : LkName) : LkExpr → Bool
  | .const cn _ => cn == nm
  | .app f a => v2Obs_lkExprHasOcc nm f || v2Obs_lkExprHasOcc nm a
  | .lam _ d b _ => v2Obs_lkExprHasOcc nm d || v2Obs_lkExprHasOcc nm b
  | .forallE _ d b _ => v2Obs_lkExprHasOcc nm d || v2Obs_lkExprHasOcc nm b
  | .letE _ t v b _ =>
      v2Obs_lkExprHasOcc nm t || v2Obs_lkExprHasOcc nm v || v2Obs_lkExprHasOcc nm b
  | .mdata _ e => v2Obs_lkExprHasOcc nm e
  | .proj _ _ e => v2Obs_lkExprHasOcc nm e
  | _ => false

/-- Left-nested `LkExpr.app` spine builder mirroring `lk_v2_ind_mk_app_n`. -/
@[expose] def v2Obs_lkMkAppN (fn : LkExpr) : List LkExpr → LkExpr
  | [] => fn
  | a :: as => v2Obs_lkMkAppN (.app fn a) as

/-- Append law for `v2Obs_lkMkAppN`. -/
theorem v2Obs_lkMkAppN_append (fn : LkExpr) (xs ys : List LkExpr) :
    v2Obs_lkMkAppN fn (xs ++ ys) = v2Obs_lkMkAppN (v2Obs_lkMkAppN fn xs) ys := by
  induction xs generalizing fn with
  | nil => rfl
  | cons x xs ih => exact ih (.app fn x)

/-- Structural `TrExprS` translation of `v2Obs_lkMkAppN` to `VExpr.apps`. -/
theorem v2Obs_trExprS_mkAppN {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {Δ : VLCtx} :
    ∀ {fn : LkExpr} {fnV : VExpr} {as : List LkExpr} {asV : List VExpr},
      TrExprS env lkenv lps Δ fn fnV →
      as.length = asV.length →
      (∀ (i : Nat) (h1 : i < as.length) (h2 : i < asV.length),
        TrExprS env lkenv lps Δ (as[i]'h1) (asV[i]'h2)) →
      TrExprS env lkenv lps Δ (v2Obs_lkMkAppN fn as) (VExpr.apps fnV asV)
  | _, _, [], [], hfn, _, _ => hfn
  | _, _, [], _ :: _, _, hlen, _ => by simp at hlen
  | _, _, _ :: _, [], _, hlen, _ => by simp at hlen
  | _, _, _ :: as, _ :: asV, hfn, hlen, hall =>
    v2Obs_trExprS_mkAppN (as := as) (asV := asV)
      (.app hfn (hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)))
      (by simpa using hlen)
      (fun i h1 h2 => hall (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))

/-- Exact `VLevel.params` translation of `lps.map LkLevel.param` under `lps.Nodup`. -/
theorem v2Obs_lkLevelsToVLevels_params {lps : List LkName} (hnd : lps.Nodup) :
    lkLevelsToVLevels lps (lps.map LkLevel.param) = some (VLevel.params lps.length) := by
  have hrem : ∀ (m : Nat) (k' : Nat), lps.length - k' = m → k' ≤ lps.length →
      lkLevelsToVLevels lps ((lps.drop k').map LkLevel.param) =
        some ((List.range m).map (fun i => VLevel.param (k' + i))) := by
    intro m; induction m with
    | zero =>
      intro k' hm hk'
      have hEq : k' = lps.length := by omega
      subst hEq; simp [lkLevelsToVLevels]
    | succ m ih =>
      intro k' hm hk'
      have hlt : k' < lps.length := by omega
      have hdrop : lps.drop k' = (lps[k']'hlt) :: lps.drop (k' + 1) :=
        List.drop_eq_getElem_cons hlt
      rw [hdrop, List.map_cons, lkLevelsToVLevels]
      have hlu : lkLevelToVLevel lps (.param (lps[k']'hlt)) = some (.param k') := by
        simp [lkLevelToVLevel, v2Obs_lookupParamIdx_of_nodup hnd hlt]
      rw [hlu, ih (k' + 1) (by omega) (by omega)]
      simp only [List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def,
        Nat.add_zero]
      congr 2; apply List.map_congr_left; intro i _
      congr 1; omega
  have h0 := hrem lps.length 0 (Nat.sub_zero _) (Nat.zero_le _)
  simp only [List.drop_zero, Nat.zero_add] at h0
  exact h0

/-- `VLCtx` non-occurrence invariant for `v2Obs_hasIndOcc_of_noOcc`: every `.vlet` value in `Δ`
avoids `decl.indNames`. -/
@[expose] def V2IndObsLCtxNoIndOcc (decl : VInductDecl) (Δ : VLCtx) : Prop :=
  ∀ entry ∈ Δ.entries, match entry.2 with
    | .vlam _ => True
    | .vlet _ val => decl.hasIndOcc val = false

end

private theorem v2Obs_hasConst_liftN (p : VName → Bool) :
    ∀ (e : VExpr) (d c : Nat), (e.liftN d c).hasConst p = e.hasConst p
  | .bvar _, _, _ => by unfold VExpr.liftN; split <;> rfl
  | .sort _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .app f a, d, c => by
    simp [VExpr.liftN, VExpr.hasConst, v2Obs_hasConst_liftN p f d c,
      v2Obs_hasConst_liftN p a d c]
  | .lam t b, d, c => by
    simp [VExpr.liftN, VExpr.hasConst, v2Obs_hasConst_liftN p t d c,
      v2Obs_hasConst_liftN p b d (c + 1)]
  | .forallE t b, d, c => by
    simp [VExpr.liftN, VExpr.hasConst, v2Obs_hasConst_liftN p t d c,
      v2Obs_hasConst_liftN p b d (c + 1)]

private theorem v2Obs_vLCtxLookupBVar_noOcc {decl : VInductDecl} :
    ∀ {es : List (Option LkName × VLocalDecl)} {i : Nat} {e' : VExpr},
      (∀ entry ∈ es, match entry.2 with
        | .vlam _ => True
        | .vlet _ val => decl.hasIndOcc val = false) →
      vLCtxLookupBVar es i = some e' → decl.hasIndOcc e' = false
  | [], _, _, _, h => by cases h
  | (_, .vlam _) :: _, 0, _, _, h => by cases h; rfl
  | (_, .vlam _) :: rest, i + 1, _, hno, h => by
    simp only [vLCtxLookupBVar] at h
    cases hm : vLCtxLookupBVar rest i with
    | none => rw [hm] at h; cases h
    | some r =>
      rw [hm] at h; cases h
      have hr := v2Obs_vLCtxLookupBVar_noOcc
        (fun x hx => hno x (List.mem_cons_of_mem _ hx)) hm
      simpa [VInductDecl.hasIndOcc, v2Obs_hasConst_liftN] using hr
  | (_, .vlet _ _) :: _, 0, _, hno, h => by
    cases h; exact hno _ List.mem_cons_self
  | (_, .vlet _ _) :: _, i + 1, _, hno, h =>
    v2Obs_vLCtxLookupBVar_noOcc (fun x hx => hno x (List.mem_cons_of_mem _ hx)) h

private theorem v2Obs_vLCtxLookupFVar_noOcc {decl : VInductDecl} :
    ∀ {es : List (Option LkName × VLocalDecl)} {id : LkName} {e' : VExpr},
      (∀ entry ∈ es, match entry.2 with
        | .vlam _ => True
        | .vlet _ val => decl.hasIndOcc val = false) →
      vLCtxLookupFVar es id = some e' → decl.hasIndOcc e' = false
  | [], _, _, _, h => by cases h
  | (none, .vlam _) :: rest, id, _, hno, h => by
    simp only [vLCtxLookupFVar] at h
    cases hm : vLCtxLookupFVar rest id with
    | none => rw [hm] at h; cases h
    | some r =>
      rw [hm] at h; cases h
      have hr := v2Obs_vLCtxLookupFVar_noOcc
        (fun x hx => hno x (List.mem_cons_of_mem _ hx)) hm
      simpa [VInductDecl.hasIndOcc, v2Obs_hasConst_liftN] using hr
  | (some fv, .vlam _) :: rest, id, _, hno, h => by
    simp only [vLCtxLookupFVar] at h
    split at h
    · cases h; rfl
    · cases hm : vLCtxLookupFVar rest id with
      | none => rw [hm] at h; cases h
      | some r =>
        rw [hm] at h; cases h
        have hr := v2Obs_vLCtxLookupFVar_noOcc
          (fun x hx => hno x (List.mem_cons_of_mem _ hx)) hm
        simpa [VInductDecl.hasIndOcc, v2Obs_hasConst_liftN] using hr
  | (none, .vlet _ _) :: _, _, _, hno, h =>
    v2Obs_vLCtxLookupFVar_noOcc (fun x hx => hno x (List.mem_cons_of_mem _ hx)) h
  | (some fv, .vlet _ _) :: _, _, _, hno, h => by
    simp only [vLCtxLookupFVar] at h
    split at h
    · cases h; exact hno _ List.mem_cons_self
    · exact v2Obs_vLCtxLookupFVar_noOcc (fun x hx => hno x (List.mem_cons_of_mem _ hx)) h

private theorem v2Obs_trNatLit_noOcc (indNm : VName) (hneZ : vNameNatZero ≠ indNm)
    (hneS : vNameNatSucc ≠ indNm) :
    ∀ n, (trNatLit n).hasConst (fun x => [indNm].contains x) = false
  | 0 => by simp [trNatLit, vNatZero, VExpr.hasConst, hneZ]
  | n + 1 => by
    have ih := v2Obs_trNatLit_noOcc indNm hneZ hneS n
    change (vNatSucc.hasConst (fun x => [indNm].contains x) ||
      (trNatLit n).hasConst (fun x => [indNm].contains x)) = false
    rw [ih, Bool.or_false]; simp [vNatSucc, VExpr.hasConst, hneS]

private theorem v2Obs_trLit_noOcc {decl : VInductDecl} {indNm : VName}
    (hInds : decl.indNames = [indNm])
    (hLitFresh : indNm ≠ vNameNatZero ∧ indNm ≠ vNameNatSucc ∧ indNm ≠ vNameChar ∧
      indNm ≠ vNameListNil ∧ indNm ≠ vNameListCons ∧ indNm ≠ vNameCharOfNat ∧
      indNm ≠ vNameStringOfList) :
    ∀ l : LkLiteral, decl.hasIndOcc (trLit l) = false
  | .natVal n => by
    unfold VInductDecl.hasIndOcc; rw [hInds]
    exact v2Obs_trNatLit_noOcc indNm hLitFresh.1.symm hLitFresh.2.1.symm n
  | .strVal bs => by
    unfold VInductDecl.hasIndOcc trLit trStrLit; rw [hInds]
    let p : VName → Bool := fun x => [indNm].contains x
    have hNe : ∀ a : VName, a ≠ indNm → p a = false := fun a h => by
      simp only [p, List.contains_cons, List.contains_nil, Bool.or_false, beq_eq_false_iff_ne]
      exact h
    have hfold : ∀ cps : List Nat,
        (cps.foldr (fun cp acc => VExpr.app (VExpr.app (VExpr.app (.const vNameListCons [.zero])
          (.const vNameChar [])) (VExpr.app (.const vNameCharOfNat []) (trNatLit cp))) acc)
          (VExpr.app (.const vNameListNil [.zero]) (.const vNameChar []))).hasConst p = false := by
      intro cps; induction cps with
      | nil =>
        simp only [List.foldr_nil, VExpr.hasConst, hNe _ hLitFresh.2.2.2.1.symm,
          hNe _ hLitFresh.2.2.1.symm, Bool.or_self]
      | cons cp rest ih =>
        have hnat : (trNatLit cp).hasConst p = false :=
          v2Obs_trNatLit_noOcc indNm hLitFresh.1.symm hLitFresh.2.1.symm cp
        simp only [List.foldr_cons, VExpr.hasConst, hNe _ hLitFresh.2.2.2.2.1.symm,
          hNe _ hLitFresh.2.2.1.symm, hNe _ hLitFresh.2.2.2.2.2.1.symm, hnat, ih, Bool.or_self]
    change (p vNameStringOfList || _) = false
    rw [hNe _ hLitFresh.2.2.2.2.2.2.symm, Bool.false_or]
    exact hfold (lkUtf8CodePoints bs)

public section

/-- Bridge `v2Obs_lkExprHasOcc indNm e = false` into `decl.hasIndOcc e' = false` across `TrExprS`
(when `decl` is a singleton inductive with `indNm` absent from literals & projections). -/
theorem v2Obs_hasIndOcc_of_noOcc {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {decl : VInductDecl} {indNm : LkName}
    (hInds : decl.indNames = [lkNameToVName indNm])
    (hLitFresh : lkNameToVName indNm ≠ vNameNatZero ∧ lkNameToVName indNm ≠ vNameNatSucc ∧
      lkNameToVName indNm ≠ vNameChar ∧ lkNameToVName indNm ≠ vNameListNil ∧
      lkNameToVName indNm ≠ vNameListCons ∧ lkNameToVName indNm ≠ vNameCharOfNat ∧
      lkNameToVName indNm ≠ vNameStringOfList)
    (hProjNoOcc : ∀ {Δ' sname idx e e' eTy projE projTy},
      TrExprS env lkenv lps Δ' e e' → decl.hasIndOcc e' = false →
      TrProj env lkenv lps.length Δ'.toVCtx sname idx e' eTy projE projTy →
      decl.hasIndOcc projE = false) :
    ∀ {Δ : VLCtx} {e : LkExpr} {e' : VExpr},
      V2IndObsLCtxNoIndOcc decl Δ →
      TrExprS env lkenv lps Δ e e' →
      v2Obs_lkExprHasOcc indNm e = false →
      decl.hasIndOcc e' = false
  | _, _, _, hΔ, .bvar hlu, _ => v2Obs_vLCtxLookupBVar_noOcc (es := _) hΔ hlu
  | _, _, _, hΔ, .fvar hlu, _ => v2Obs_vLCtxLookupFVar_noOcc (es := _) hΔ hlu
  | _, _, _, _, .sort _, _ => rfl
  | _, _, _, _, .const (nm := cn) _, hno => by
    simp only [v2Obs_lkExprHasOcc, beq_eq_false_iff_ne] at hno
    simp only [VInductDecl.hasIndOcc, hInds, VExpr.hasConst, List.contains_cons,
      List.contains_nil, Bool.or_false, beq_eq_false_iff_ne]
    exact fun h => hno (lkNameToVName_inj h)
  | _, _, _, hΔ, .app hf ha, hno => by
    simp only [v2Obs_lkExprHasOcc, Bool.or_eq_false_iff] at hno
    simp only [VInductDecl.hasIndOcc, VExpr.hasConst, Bool.or_eq_false_iff]
    exact ⟨v2Obs_hasIndOcc_of_noOcc hInds hLitFresh hProjNoOcc hΔ hf hno.1,
           v2Obs_hasIndOcc_of_noOcc hInds hLitFresh hProjNoOcc hΔ ha hno.2⟩
  | Δ, _, _, hΔ, .lam (ty' := ty') ht hb, hno => by
    simp only [v2Obs_lkExprHasOcc, Bool.or_eq_false_iff] at hno
    have hΔ' : V2IndObsLCtxNoIndOcc decl (Δ.pushLam none ty') := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · trivial
      · exact hΔ x hx'
    simp only [VInductDecl.hasIndOcc, VExpr.hasConst, Bool.or_eq_false_iff]
    exact ⟨v2Obs_hasIndOcc_of_noOcc hInds hLitFresh hProjNoOcc hΔ ht hno.1,
           v2Obs_hasIndOcc_of_noOcc hInds hLitFresh hProjNoOcc hΔ' hb hno.2⟩
  | Δ, _, _, hΔ, .forallE (ty' := ty') ht hb, hno => by
    simp only [v2Obs_lkExprHasOcc, Bool.or_eq_false_iff] at hno
    have hΔ' : V2IndObsLCtxNoIndOcc decl (Δ.pushLam none ty') := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · trivial
      · exact hΔ x hx'
    simp only [VInductDecl.hasIndOcc, VExpr.hasConst, Bool.or_eq_false_iff]
    exact ⟨v2Obs_hasIndOcc_of_noOcc hInds hLitFresh hProjNoOcc hΔ ht hno.1,
           v2Obs_hasIndOcc_of_noOcc hInds hLitFresh hProjNoOcc hΔ' hb hno.2⟩
  | Δ, _, _, hΔ, .letE (ty' := ty') (val' := val') _ hv _ _ hb, hno => by
    simp only [v2Obs_lkExprHasOcc, Bool.or_eq_false_iff] at hno
    have hvNo := v2Obs_hasIndOcc_of_noOcc hInds hLitFresh hProjNoOcc hΔ hv hno.1.2
    have hΔ' : V2IndObsLCtxNoIndOcc decl (Δ.pushLet none ty' val') := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hvNo
      · exact hΔ x hx'
    exact v2Obs_hasIndOcc_of_noOcc hInds hLitFresh hProjNoOcc hΔ' hb hno.2
  | _, _, _, _, .lit (l := l), _ => v2Obs_trLit_noOcc hInds hLitFresh l
  | _, _, _, hΔ, .mdata h, hno =>
    v2Obs_hasIndOcc_of_noOcc hInds hLitFresh hProjNoOcc hΔ h hno
  | _, _, _, hΔ, .proj he _ hp, hno =>
    hProjNoOcc he (v2Obs_hasIndOcc_of_noOcc hInds hLitFresh hProjNoOcc hΔ he hno) hp

/-- `LkExpr.eqv` inversion against `.const nm us`. -/
theorem v2Obs_eqv_const_inv {e : LkExpr} {nm : LkName} {us : List LkLevel}
    (h : e.eqv (.const nm us) = true) : e = .const nm us := by
  cases e with
  | const nm' us' =>
    simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, h.2]
  | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    simp [LkExpr.eqv, LkExpr.eqWith] at h

/-- `LkExpr.eqv` inversion against `.fvar fid`. -/
theorem v2Obs_eqv_fvar_inv {e : LkExpr} {fid : LkName}
    (h : e.eqv (.fvar fid) = true) : e = .fvar fid := by
  cases e with
  | fvar fid' =>
    simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at h; rw [h]
  | bvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    simp [LkExpr.eqv, LkExpr.eqWith] at h

end

private theorem v2Obs_getAppFn_apps (f : VExpr) (args : List VExpr) :
    (VExpr.apps f args).getAppFn = f.getAppFn := by
  induction args generalizing f with
  | nil => rfl
  | cons a rest ih => exact ih (.app f a)

private theorem v2Obs_getAppArgsAcc_app (f a : VExpr) (acc : List VExpr) :
    (VExpr.app f a).getAppArgsAcc acc = f.getAppArgsAcc (a :: acc) := rfl

private theorem v2Obs_getAppArgsAcc_shift (e : VExpr) (acc1 acc2 : List VExpr) :
    e.getAppArgsAcc (acc1 ++ acc2) = e.getAppArgsAcc acc1 ++ acc2 := by
  induction e generalizing acc1 with
  | app f a ihf _ =>
    simp only [VExpr.getAppArgsAcc]
    exact ihf (a :: acc1)
  | bvar _ | sort _ | const _ _ | lam _ _ | forallE _ _ => rfl

private theorem v2Obs_getAppArgs_apps (f : VExpr) (args : List VExpr) :
    (VExpr.apps f args).getAppArgs = f.getAppArgs ++ args := by
  induction args generalizing f with
  | nil => simp [VExpr.apps]
  | cons a rest ih =>
    have hStep : VExpr.apps f (a :: rest) = VExpr.apps (.app f a) rest := rfl
    rw [hStep, ih (.app f a)]
    have h1 : (VExpr.app f a).getAppArgs = f.getAppArgs ++ [a] := by
      unfold VExpr.getAppArgs
      rw [v2Obs_getAppArgsAcc_app]
      simpa using v2Obs_getAppArgsAcc_shift f [] [a]
    rw [h1, List.append_assoc, List.singleton_append]

public section

/-- Direct Layer-1A `parseValidIndApp` constructor for singleton inductive `vIt`. -/
theorem v2Obs_parseValidIndApp_of_apps {vd : VInductDecl} {vIt : VInductType} {depth : Nat}
    {idxs : List VExpr} (hSingle : vd.types = [vIt]) (hLen : idxs.length = vIt.indices.length)
    (hNoOcc : ∀ idx ∈ idxs, vd.hasIndOcc idx = false) :
    vd.parseValidIndApp depth
      (VExpr.apps (.const vIt.name vd.indLvls) (VExpr.bvars vd.numParams depth ++ idxs)) =
      some (0, idxs) := by
  have hP : (VExpr.bvars vd.numParams depth).length = vd.numParams := VExpr.bvars_length _ _
  have hAll : idxs.all (fun idx => !vd.hasIndOcc idx) = true :=
    List.all_eq_true.mpr fun idx hidx => by simp [hNoOcc idx hidx]
  unfold VInductDecl.parseValidIndApp
  rw [v2Obs_getAppFn_apps, v2Obs_getAppArgs_apps]
  have hFn : (VExpr.const vIt.name vd.indLvls).getAppFn = .const vIt.name vd.indLvls := rfl
  have hArgs : (VExpr.const vIt.name vd.indLvls).getAppArgs = [] := rfl
  rw [hFn, hArgs, List.nil_append]
  simp only [beq_self_eq_true, ↓reduceIte, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
    hSingle, List.getElem?_cons_zero, List.length_append, hP, hLen, List.take_left' hP,
    List.drop_left' hP, hAll, Bool.and_self]

/-- Direct `VInductDecl.IsPosField` from `vd.hasIndOcc e = false`. -/
theorem v2Obs_isPosField_of_noOcc {vd : VInductDecl} {fi : Nat} {e : VExpr}
    (h : vd.hasIndOcc e = false) : vd.IsPosField fi e :=
  Or.inl h

/-- Direct `VInductDecl.IsPosField` from a valid strictly-positive recursive telescope
`∀ (xs), I params recIdxs`. -/
theorem v2Obs_isPosField_of_recTele {vd : VInductDecl} {vIt : VInductType} {fi : Nat}
    {xs recIdxs : List VExpr} (hSingle : vd.types = [vIt])
    (hXsNoOcc : ∀ x ∈ xs, vd.hasIndOcc x = false)
    (hIdxLen : recIdxs.length = vIt.indices.length)
    (hIdxNoOcc : ∀ idx ∈ recIdxs, vd.hasIndOcc idx = false) :
    vd.IsPosField fi (VExpr.foralls xs (VExpr.apps (.const vIt.name vd.indLvls)
      (VExpr.bvars vd.numParams (fi + xs.length) ++ recIdxs))) := by
  right
  have hAux : ∀ (acc rem : List VExpr),
      (∀ x ∈ rem, vd.hasIndOcc x = false) →
      vd.parseRecFieldAux fi acc (VExpr.foralls rem (VExpr.apps (.const vIt.name vd.indLvls)
        (VExpr.bvars vd.numParams (fi + (acc.length + rem.length)) ++ recIdxs))) =
        some (acc ++ rem, 0, recIdxs) := by
    intro acc rem; induction rem generalizing acc with
    | nil =>
      intro _
      simp only [VExpr.foralls, List.length_nil, Nat.add_zero, List.append_nil]
      let t := VExpr.apps (.const vIt.name vd.indLvls)
        (VExpr.bvars vd.numParams (fi + acc.length) ++ recIdxs)
      have hpva : vd.parseValidIndApp (fi + acc.length) t = some (0, recIdxs) :=
        v2Obs_parseValidIndApp_of_apps hSingle hIdxLen hIdxNoOcc
      have hNotPi : ∀ a b, t ≠ .forallE a b := fun a b hEq => by
        have hFn := congrArg VExpr.getAppFn hEq
        dsimp only [t] at hFn; rw [v2Obs_getAppFn_apps] at hFn; cases hFn
      change vd.parseRecFieldAux fi acc t = some (acc, 0, recIdxs)
      cases ht : t with
      | forallE a b => exact absurd ht (hNotPi a b)
      | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ =>
        unfold VInductDecl.parseRecFieldAux; rw [← ht, hpva]
    | cons d rest ih =>
      intro hno
      have hd : vd.hasIndOcc d = false := hno d List.mem_cons_self
      have hStep : VExpr.foralls (d :: rest) (VExpr.apps (.const vIt.name vd.indLvls)
          (VExpr.bvars vd.numParams (fi + (acc.length + (d :: rest).length)) ++ recIdxs)) =
          .forallE d (VExpr.foralls rest (VExpr.apps (.const vIt.name vd.indLvls)
          (VExpr.bvars vd.numParams (fi + (acc.length + (d :: rest).length)) ++ recIdxs))) := rfl
      rw [hStep]
      simp only [VInductDecl.parseRecFieldAux, hd, Bool.false_eq_true, ↓reduceIte]
      have hRec := ih (acc ++ [d]) (fun x hx => hno x (List.mem_cons_of_mem _ hx))
      have hLenEq : fi + (acc.length + (d :: rest).length) =
          fi + ((acc ++ [d]).length + rest.length) := by simp; omega
      have hAppEq : (acc ++ [d]) ++ rest = acc ++ d :: rest := by simp
      rw [hAppEq] at hRec
      rw [hLenEq]; exact hRec
  have h0 := hAux [] xs hXsNoOcc
  simp only [List.length_nil, Nat.zero_add, List.nil_append] at h0
  simp [VInductDecl.parseRecField, h0]

/-- Pure-`Prop` canonical-hook guard for the 4 built-in std3 hooks (`Eq`, `Iff`, `Nonempty`,
`False`) matching `v2Stage3CheckOk`'s final 4 conjuncts. -/
@[expose] def V2IndObsCanonHooksOk (env : Spec.VEnv) (vd : VInductDecl) : Prop :=
  (vNameEq ∈ vd.allDeclaredNames →
    (env.constants vNameEq).isSome = true ∨
    { vd with largeElim := true, isK := true } = canonEqDecl) ∧
  (vNameIff ∈ vd.allDeclaredNames →
    (env.constants vNameIff).isSome = true ∨
    { vd with largeElim := true, isK := false } = canonIffDecl) ∧
  (vNameNonempty ∈ vd.allDeclaredNames →
    (env.constants vNameNonempty).isSome = true ∨ vd = canonNonemptyDecl) ∧
  (stdFalseName ∈ vd.allDeclaredNames →
    (env.constants stdFalseName).isSome = true ∨
    { vd with largeElim := true, isK := false } = canonFalseDecl)

/-- Every non-shadowing inductive (`LkInductNoHookShadow [lkIt]`) unconditionally satisfies
`V2IndObsCanonHooksOk env vd` with ZERO extra premises! -/
theorem v2Obs_canonHooksOk_of_noShadow {env : Spec.VEnv} {lkIt : LkInductiveType}
    {vd : VInductDecl} {vIt : VInductType}
    (hSingle : vd.types = [vIt]) (hNm : vIt.name = lkNameToVName lkIt.name)
    (hCtorNames : vIt.ctors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name))
    (hNoSh : LkInductNoHookShadow [lkIt]) :
    V2IndObsCanonHooksOk env vd := by
  have hAllEq : vd.allDeclaredNames = lkInductDeclaredNames [lkIt] := by
    simp [VInductDecl.allDeclaredNames, lkInductDeclaredNames, hSingle, hNm, hCtorNames]
  have hAbs : ∀ nm ∈ lkStdHookNames, nm ∉ vd.allDeclaredNames := fun nm hnm hmem =>
    hNoSh nm hnm (hAllEq ▸ hmem)
  refine ⟨fun hm => False.elim (hAbs vNameEq (by simp [lkStdHookNames]) hm),
    fun hm => False.elim (hAbs vNameIff (by simp [lkStdHookNames]) hm),
    fun hm => False.elim (hAbs vNameNonempty (by simp [lkStdHookNames]) hm),
    fun hm => False.elim (hAbs stdFalseName (by simp [lkStdHookNames]) hm)⟩

/-! ## 2. Stage-3 `CastB` Check Predicate & Lifting to `v2Stage3CheckOk` -/

/-- Universe-bounded `HasTypeCastB` constructor-field well-formedness at valuation `v`
(direct output of `MR 123` `sfTcAll7CicIn` + `V2IndObsEnsureSortSound` + `check_positivity`
before cast elimination). -/
@[expose] def V2IndObsCtorFieldsWFCastB (InBound : Nat → Prop) (bud : VBudget)
    (decl : VInductDecl) (envInd : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (v : Nat → Nat) :
    Nat → List VExpr → List VExpr → List VLevel → Prop
  | _, _, [], [] => True
  | fi, Γ, F :: Fs, u :: us =>
      u.WF decl.uvars ∧
      (u.LE decl.level ∨ decl.level.IsZero) ∧
      InBound (u.eval v) ∧
      HasTypeCastB InBound bud envInd oc decl.uvars v Γ F (.sort u) ∧
      decl.IsPosField fi F ∧
      V2IndObsCtorFieldsWFCastB InBound bud decl envInd oc v (fi + 1) (F :: Γ) Fs us
  | _, _, _, _ => False

/-- Append one validated constructor field `(F, u)` onto the right end of
`V2IndObsCtorFieldsWFCastB`. -/
theorem v2Obs_ctorFieldsWFCastB_append {InBound : Nat → Prop} {bud : VBudget}
    {decl : VInductDecl} {envInd : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {v : Nat → Nat} :
    ∀ {fi : Nat} {Γ fs : List VExpr} {us : List VLevel} {F : VExpr} {u : VLevel},
      V2IndObsCtorFieldsWFCastB InBound bud decl envInd oc v fi Γ fs us →
      u.WF decl.uvars → (u.LE decl.level ∨ decl.level.IsZero) → InBound (u.eval v) →
      HasTypeCastB InBound bud envInd oc decl.uvars v (fs.reverse ++ Γ) F (.sort u) →
      decl.IsPosField (fi + fs.length) F →
      V2IndObsCtorFieldsWFCastB InBound bud decl envInd oc v fi Γ (fs ++ [F]) (us ++ [u])
  | _, _, [], [], _, _, _, hu, hle, hBu, hTy, hPos =>
    ⟨hu, hle, hBu, hTy, hPos, trivial⟩
  | _, _, [], _ :: _, _, _, h, _, _, _, _, _ => False.elim h
  | _, _, _ :: _, [], _, _, h, _, _, _, _, _ => False.elim h
  | fi, Γ, F0 :: rest, u0 :: urest, F, u, ⟨h1, h2, h3, h4, h5, hRest⟩,
      hu, hle, hBu, hTy, hPos => by
    refine ⟨h1, h2, h3, h4, h5,
      v2Obs_ctorFieldsWFCastB_append hRest hu hle hBu ?_ ?_⟩
    · simpa [List.reverse_cons, List.append_assoc] using hTy
    · simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hPos

/-- Lift `V2IndObsCtorFieldsWFCastB` to `VCtorFieldsWFB` under a cast-to-`HasTypeB` bridge. -/
theorem v2Obs_ctorFieldsWFCastB_to_wfb {InBound : Nat → Prop} {bud : VBudget}
    {decl : VInductDecl} {envInd : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {v : Nat → Nat}
    (hCast : ∀ {Γ A u}, InBound (u.eval v) →
      HasTypeCastB InBound bud envInd oc decl.uvars v Γ A (.sort u) →
      HasTypeB InBound bud envInd decl.uvars v Γ A (.sort u)) :
    ∀ {fi : Nat} {Γ fs : List VExpr} {us : List VLevel},
      V2IndObsCtorFieldsWFCastB InBound bud decl envInd oc v fi Γ fs us →
      VCtorFieldsWFB InBound bud decl envInd v fi Γ fs us
  | _, _, [], [], _ => .nil
  | _, _, [], _ :: _, h => False.elim h
  | _, _, _ :: _, [], h => False.elim h
  | _, _, _ :: _, _ :: _, ⟨h1, h2, h3, h4, h5, hRest⟩ =>
    .cons h1 h2 h3 (hCast h3 h4) h5 (v2Obs_ctorFieldsWFCastB_to_wfb hCast hRest)

/-- Direct `HasTypeCastB` Stage-3 extraction predicate (exact analog of `v2Stage3CheckOk` before
cast elimination, app-telescope inversion, and non-recursive strengthening). -/
@[expose] def v2Stage3CheckOkCastB (InBound : Nat → Prop) (budSub : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (lps : List LkName) (lkIt : LkInductiveType)
    (params indices : List VExpr) (resLvl : VLevel) (vCtors : List VInductCtor)
    (okInd : List Nat → Prop) (isRecB isImpredB isKB hasProjsB hasLEB : Bool) : Prop :=
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name) ∧
  (lkIt.ctors.map (fun c => lkNameToVName c.name)).Nodup ∧
  (∀ c ∈ lkIt.ctors,
    lkenv.find? c.name = none ∧ lkNameToVName c.name ≠ lkNameToVName lkIt.name ∧
    lkNameToVName c.name ≠ (lkNameToVName lkIt.name).mkRec) ∧
  (∀ c ∈ vCtors, c.name ≠ vNameQuot ∧ c.name ≠ vNameQuotMk) ∧
  (isKB = true → ∀ c ∈ vCtors, c.fields = []) ∧
  (isRecB = false → vd.isRec = false) ∧
  (∀ c ∈ vCtors, ∀ idx ∈ c.indices, vd.hasIndOcc idx = false) ∧
  (∀ c ∈ vCtors, c.indices.length = indices.length) ∧
  (∀ c ∈ vCtors, ∀ i < c.fields.length,
    isImpredB = false →
      (c.fieldSorts.getD i .zero).LE resLvl ∨
      (hasLEB = false ∧ hasProjsB = false ∧ resLvl.IsZero)) ∧
  (∀ us, us.length = lps.length → okInd us →
    let v := fun i => us.getD i 0
    let budInd := addIndTypesBudget budSub vd okInd
    ∀ c ∈ vCtors,
      V2IndObsCtorFieldsWFCastB InBound budInd vd (vd.addIndTypes env) oc v 0 params.reverse
        c.fields c.fieldSorts ∧
      ∃ A, HasTypeCastB InBound budInd (vd.addIndTypes env) oc lps.length v
        (c.fields.reverse ++ params.reverse)
        (VExpr.apps (.const vIt.name vd.indLvls)
          (VExpr.bvars params.length c.fields.length ++ c.indices)) A) ∧
  V2IndObsCanonHooksOk env vd

/-- Lift `v2Stage3CheckOkCastB` directly to exact `UnivV2SimpleIndExtractTop.v2Stage3CheckOk`. -/
theorem v2Stage3CheckOkCastB_to_checkOk {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {okInd : List Nat → Prop} {isRecB isImpredB isKB hasProjsB hasLEB : Bool}
    (hCastInd :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ us, us.length = lps.length → okInd us →
        let v := fun i => us.getD i 0
        let budInd := addIndTypesBudget budSub vd okInd
        ∀ {Γ A u}, InBound (u.eval v) →
          HasTypeCastB InBound budInd (vd.addIndTypes env) oc lps.length v Γ A (.sort u) →
          HasTypeB InBound budInd (vd.addIndTypes env) lps.length v Γ A (.sort u))
    (hIdxArgs :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ us, us.length = lps.length → okInd us →
        let v := fun i => us.getD i 0
        let budInd := addIndTypesBudget budSub vd okInd
        ∀ c ∈ vCtors, ∀ A,
          HasTypeCastB InBound budInd (vd.addIndTypes env) oc lps.length v
            (c.fields.reverse ++ params.reverse)
            (VExpr.apps (.const vIt.name vd.indLvls)
              (VExpr.bvars params.length c.fields.length ++ c.indices)) A →
          VIndexArgsWFB InBound budInd (vd.addIndTypes env) lps.length params.length
            c.fields.length v (c.fields.reverse ++ params.reverse) [] c.indices indices)
    (hNonRecStr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      isRecB = false → vd.isRec = false →
      ∀ us, us.length = lps.length → okInd us →
        let v := fun i => us.getD i 0
        let budInd := addIndTypesBudget budSub vd okInd
        ∀ c ∈ vCtors,
          VCtorFieldsWFB InBound budInd vd (vd.addIndTypes env) v 0 params.reverse
            c.fields c.fieldSorts →
          VIndexArgsWFB InBound budInd (vd.addIndTypes env) lps.length params.length
            c.fields.length v (c.fields.reverse ++ params.reverse) [] c.indices indices →
          VCtorFieldsWFB InBound budSub vd env v 0 params.reverse c.fields c.fieldSorts ∧
          VIndexArgsWFB InBound budSub env lps.length params.length c.fields.length
            v (c.fields.reverse ++ params.reverse) [] c.indices indices)
    (h : v2Stage3CheckOkCastB InBound budSub env oc lkenv lps lkIt params indices resLvl vCtors
      okInd isRecB isImpredB isKB hasProjsB hasLEB) :
    v2Stage3CheckOk InBound budSub env lkenv lps lkIt params indices resLvl vCtors okInd
      isRecB isImpredB isKB hasProjsB hasLEB := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, _, h8, h9, hHooks⟩ := h
  have hWfb : ∀ us, us.length = lps.length → okInd us →
      let v := fun i => us.getD i 0
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      let budInd := addIndTypesBudget budSub vd okInd
      ∀ c ∈ vCtors,
        VCtorFieldsWFB InBound budInd vd (vd.addIndTypes env) v 0 params.reverse
          c.fields c.fieldSorts ∧
        VIndexArgsWFB InBound budInd (vd.addIndTypes env) lps.length params.length
          c.fields.length v (c.fields.reverse ++ params.reverse) [] c.indices indices := by
    intro us hlen hok
    dsimp only
    intro c hc
    obtain ⟨hfc, A, hret⟩ := h9 us hlen hok c hc
    exact ⟨v2Obs_ctorFieldsWFCastB_to_wfb (hCastInd us hlen hok) hfc,
           hIdxArgs us hlen hok c hc A hret⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, hWfb, fun hnr us hlen hok => ?_,
    hHooks.1, hHooks.2.1, hHooks.2.2.1, hHooks.2.2.2⟩
  dsimp only
  intro c hc
  obtain ⟨hfc, hidx⟩ := hWfb us hlen hok c hc
  exact hNonRecStr hnr (h6 hnr) us hlen hok c hc hfc hidx

/-! ## 3. Compiled `lk_v2_ind_has_occ` & `lk_v2_ind_is_valid_app` Observation Walks -/

/-- Pure-`Prop` L1 callee bundle for walking compiled `v2IndHasOccSpec` and
`v2IndIsValidAppSpec` (ZERO `hSpecTriv`!). -/
@[expose] def V2IndObsPosHelperCallees (Γc : Env) : Prop :=
  v2ObsEnvPostMono Γc ∧ v2ObsEnvConj Γc ∧
  Γc.Has "lk_v2_ind_has_occ" (v2IndHasOccSpec Γc) ∧
  Γc.Has "lk_v2_ind_has_occ" lkV2IndHasOccSpec ∧
  Γc.Has "lk_v2_ind_is_valid_app" (v2IndIsValidAppSpec Γc) ∧
  Γc.Has "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec ∧
  Γc.Has "lk_is_scalar" lkIsScalarSpec ∧
  Γc.Has "lk_obj_tag" lkObjTagSpec ∧
  Γc.Has "lk_ctor_get" lkCtorGetSpec ∧
  Γc.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec ∧
  Γc.Has "lk_expr_eqv" lkExprEqvExtSpec ∧
  Γc.Has "c0_mheap_malloc" c0MheapMallocSpec ∧
  Γc.Has "c0_mheap_free" c0MheapFreeSpec

end

private theorem v2Obs_twoZone_nameEq_call {Γc : Env} {rt pool p1 p2 : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {R : Bag} {nm1 nm2 : LkName}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hNameEq : Γc.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hInv : v2HeapInv H R)
    (h1 : LiveNameIn H p1 nm1) (hR1 : HeapReach H (rcSupp R) p1)
    (h2 : LiveNameIn H p2 nm2) (hR2 : HeapReach H (rcSupp R) p2)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    v2Call1 Γc "lk_name_eq" [i64, i64, i64] i32 (pool, p1, p2, ())
      (fun r m' => m' = m ∧ r = if nm1 == nm2 then 1#32 else 0#32) m := by
  have hUp1 := v2Obs_upNameAt_of_twoZone hInv hm h1 hR1
  have hUp2 := v2Obs_upNameAt_of_twoZone hInv hm h2 hR2
  exact v2Obs_call1_of_has hNameEq ⟨nm1, nm2, hUp1, hUp2, ⟨rfl, by simp⟩⟩

private theorem v2Obs_hasOcc_foldApp (xs : List LkExpr) (x : LkExpr) (a : Nat) :
    (xs ++ [x]).foldl (fun acc e => acc + sizeOf e) a =
      xs.foldl (fun acc e => acc + sizeOf e) a + sizeOf x := by
  simp [List.foldl_append]

private theorem v2Obs_hasOcc_foldShift (xs : List LkExpr) :
    ∀ a : Nat, xs.foldl (fun acc e => acc + sizeOf e) a =
      a + xs.foldl (fun acc e => acc + sizeOf e) 0 := by
  induction xs with
  | nil => intro a; simp
  | cons y ys ih =>
    intro a; simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + sizeOf y), ih (sizeOf y)]; omega

private theorem v2Obs_hasOcc_push1 {Γc : Env} {rt pool indName raw sp cP : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {R : Bag} {indNm : LkName}
    {stkArr : List (BitVec 64)} {esInit : List LkExpr} {curE cE : LkExpr}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : BitVec 32 → Mem 64 → Prop} {fuel : Nat}
    (hstkL : stkArr.length = 512) (hspPos : 0 < sp.toNat) (hspLe : sp.toNat ≤ 512)
    (hInitLen : esInit.length = sp.toNat - 1)
    (hFold : esInit.foldl (fun acc e => acc + sizeOf e) 0 + sizeOf curE ≤ fuel + 1)
    (hsz : sizeOf cE < sizeOf curE)
    (hInitLive : ∀ i (hi : i < esInit.length) (hl : i < stkArr.length),
      LiveExprIn H (stkArr[i]'hl) (esInit[i]'hi) ∧ HeapReach H (rcSupp R) (stkArr[i]'hl))
    (hcL : LiveExprIn H cP cE) (hcR : HeapReach H (rcSupp R) cP)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 raw stkArr ⋆ F) m)
    (hImp : v2Obs_lkExprHasOcc indNm cE = false → v2Obs_lkExprHasOcc indNm curE = false)
    (hQ : ∀ res stk' m', stk'.length = 512 →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 raw stk' ⋆ F) m' →
      (res = 0#32 → ∀ e ∈ esInit ++ [curE], v2Obs_lkExprHasOcc indNm e = false) → Q res m')
    (ih : ∀ (sp' : BitVec 64) (stk' : List (BitVec 64)) (es' : List LkExpr) (m' : Mem 64),
      es'.foldl (fun acc e => acc + sizeOf e) 0 ≤ fuel →
      stk'.length = 512 → sp'.toNat = es'.length → sp'.toNat ≤ 512 →
      (∀ i (hi : i < es'.length) (hl : i < stk'.length),
        LiveExprIn H (stk'[i]'hl) (es'[i]'hi) ∧ HeapReach H (rcSupp R) (stk'[i]'hl)) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 raw stk' ⋆ F) m' →
      (∀ res stk'' m'', stk''.length = 512 →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 raw stk'' ⋆ F) m'' →
        (res = 0#32 → ∀ e ∈ es', v2Obs_lkExprHasOcc indNm e = false) → Q res m'') →
      v2IndHasOccLoop Γc pool indName raw Q fuel sp' m') :
    v2Wr64 (raw + (sp - 1#64) * 8#64) cP
      (v2IndHasOccLoop Γc pool indName raw Q fuel ((sp - 1#64) + 1#64)) m := by
  have hSubNat : (sp - 1#64).toNat = sp.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; rfl
  have hIdxLt : sp.toNat - 1 < stkArr.length := by omega
  have hAddr0 : raw + (sp - 1#64) * 8#64 = raw + BitVec.ofNat 64 ((sp.toNat - 1) * 8) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_mul, hSubNat, Nat.mod_eq_of_lt (by omega : (sp.toNat - 1) * 8 < 2 ^ 64)]
  obtain ⟨R1, hA1, hA2⟩ := v2Obs_array64_split_idx stkArr raw (sp.toNat - 1) hIdxLt cP
  refine ⟨stkArr[sp.toNat - 1]'hIdxLt, LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ R1 ⋆ F,
    by rw [hAddr0]; have h1 := hm; rw [hA1] at h1; fperm h1, fun m1 hm1 => ?_⟩
  rw [hAddr0] at hm1
  have hm1' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      array64 raw (stkArr.set (sp.toNat - 1) cP) ⋆ F) m1 := by rw [hA2]; fperm hm1
  have hSp1 : ((sp - 1#64) + 1#64).toNat = sp.toNat := by
    rw [BitVec.toNat_add, hSubNat]
    simp [Nat.mod_eq_of_lt (by omega : sp.toNat - 1 + 1 < 2 ^ 64)]; omega
  refine ih ((sp - 1#64) + 1#64) (stkArr.set (sp.toNat - 1) cP) (esInit ++ [cE]) m1
    (by rw [v2Obs_hasOcc_foldApp]; omega) (by simp [hstkL]) (by simp [hInitLen, hSp1]; omega)
    (by omega) (fun i hi hl => ?_) hm1' (fun res stk' m' hl' hm' hno =>
      hQ res stk' m' hl' hm' fun h0 e he => by
        rw [List.mem_append, List.mem_singleton] at he
        rcases he with hi | rfl
        · exact hno h0 e (List.mem_append_left _ hi)
        · exact hImp (hno h0 cE (List.mem_append_right _ (List.mem_singleton.mpr rfl))))
  by_cases h1 : i = sp.toNat - 1
  · subst h1
    have hE : (esInit ++ [cE])[sp.toNat - 1]'hi = cE := by
      simp only [List.getElem_append_right (by omega : esInit.length ≤ sp.toNat - 1)]
      have hz : sp.toNat - 1 - esInit.length = 0 := by omega
      simp [hz]
    rw [hE, List.getElem_set_self]; exact ⟨hcL, hcR⟩
  · have hi0 : i < esInit.length := by simp at hi; omega
    rw [List.getElem_append_left hi0, List.getElem_set_ne (Ne.symm h1)]
    exact hInitLive i hi0 _

private theorem v2Obs_hasOcc_push2 {Γc : Env} {rt pool indName raw sp curP c1P c2P : BitVec 64}
    {k2 : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {R : Bag} {indNm : LkName}
    {stkArr : List (BitVec 64)} {esInit : List LkExpr} {curE c1E c2E : LkExpr}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : BitVec 32 → Mem 64 → Prop} {fuel : Nat}
    (hstkL : stkArr.length = 512) (hspPos : 0 < sp.toNat) (hspLe : sp.toNat ≤ 512)
    (hov : (512#64 : BitVec 64).ult ((sp - 1#64) + 2#64) = false)
    (hInitLen : esInit.length = sp.toNat - 1)
    (hFold : esInit.foldl (fun acc e => acc + sizeOf e) 0 + sizeOf curE ≤ fuel + 1)
    (hsz : sizeOf c1E + sizeOf c2E < sizeOf curE)
    (hInitLive : ∀ i (hi : i < esInit.length) (hl : i < stkArr.length),
      LiveExprIn H (stkArr[i]'hl) (esInit[i]'hi) ∧ HeapReach H (rcSupp R) (stkArr[i]'hl))
    (h1L : LiveExprIn H c1P c1E) (h1R : HeapReach H (rcSupp R) c1P)
    (h2L : LiveExprIn H c2P c2E) (h2R : HeapReach H (rcSupp R) c2P)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 raw stkArr ⋆ F) m)
    (hImp : v2Obs_lkExprHasOcc indNm c1E = false → v2Obs_lkExprHasOcc indNm c2E = false →
      v2Obs_lkExprHasOcc indNm curE = false)
    (hGet2 : ∀ m4, (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        array64 raw (stkArr.set (sp.toNat - 1) c1P) ⋆ F) m4 →
      v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (curP, k2, ())
        (fun a m5 => a = c2P ∧ m5 = m4) m4)
    (hQ : ∀ res stk' m', stk'.length = 512 →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 raw stk' ⋆ F) m' →
      (res = 0#32 → ∀ e ∈ esInit ++ [curE], v2Obs_lkExprHasOcc indNm e = false) → Q res m')
    (ih : ∀ (sp' : BitVec 64) (stk' : List (BitVec 64)) (es' : List LkExpr) (m' : Mem 64),
      es'.foldl (fun acc e => acc + sizeOf e) 0 ≤ fuel →
      stk'.length = 512 → sp'.toNat = es'.length → sp'.toNat ≤ 512 →
      (∀ i (hi : i < es'.length) (hl : i < stk'.length),
        LiveExprIn H (stk'[i]'hl) (es'[i]'hi) ∧ HeapReach H (rcSupp R) (stk'[i]'hl)) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 raw stk' ⋆ F) m' →
      (∀ res stk'' m'', stk''.length = 512 →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 raw stk'' ⋆ F) m'' →
        (res = 0#32 → ∀ e ∈ es', v2Obs_lkExprHasOcc indNm e = false) → Q res m'') →
      v2IndHasOccLoop Γc pool indName raw Q fuel sp' m') :
    v2Wr64 (raw + (sp - 1#64) * 8#64) c1P (fun m4 =>
      v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (curP, k2, ()) (fun a m5 =>
        v2Wr64 (raw + ((sp - 1#64) + 1#64) * 8#64) a
          (v2IndHasOccLoop Γc pool indName raw Q fuel ((sp - 1#64) + 2#64)) m5) m4) m := by
  have hSubNat : (sp - 1#64).toNat = sp.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; rfl
  have hIdxLt : sp.toNat - 1 < stkArr.length := by omega
  have hSp1Le : sp.toNat + 1 ≤ 512 := by
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_add, hSubNat] at hov
    have h2lt : sp.toNat - 1 + 2 < 2 ^ 64 := by omega
    simp [Nat.mod_eq_of_lt h2lt] at hov; omega
  have hSp1Nat : ((sp - 1#64) + 1#64).toNat = sp.toNat := by
    rw [BitVec.toNat_add, hSubNat]
    simp [Nat.mod_eq_of_lt (by omega : sp.toNat - 1 + 1 < 2 ^ 64)]; omega
  have hSp2Nat : ((sp - 1#64) + 2#64).toNat = sp.toNat + 1 := by
    rw [BitVec.toNat_add, hSubNat]
    simp [Nat.mod_eq_of_lt (by omega : sp.toNat - 1 + 2 < 2 ^ 64)]; omega
  have hAddr0 : raw + (sp - 1#64) * 8#64 = raw + BitVec.ofNat 64 ((sp.toNat - 1) * 8) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_mul, hSubNat, Nat.mod_eq_of_lt (by omega : (sp.toNat - 1) * 8 < 2 ^ 64)]
  have hAddr1 : raw + ((sp - 1#64) + 1#64) * 8#64 = raw + BitVec.ofNat 64 (sp.toNat * 8) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_mul, hSp1Nat, Nat.mod_eq_of_lt (by omega : sp.toNat * 8 < 2 ^ 64)]
  obtain ⟨R1, hA1, hA2⟩ := v2Obs_array64_split_idx stkArr raw (sp.toNat - 1) hIdxLt c1P
  refine ⟨stkArr[sp.toNat - 1]'hIdxLt, LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ R1 ⋆ F,
    by rw [hAddr0]; have h1 := hm; rw [hA1] at h1; fperm h1, fun m4 hm4 => ?_⟩
  rw [hAddr0] at hm4
  let stk1 := stkArr.set (sp.toNat - 1) c1P
  have hm4' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 raw stk1 ⋆ F) m4 := by
    dsimp only [stk1]; rw [hA2]; fperm hm4
  refine v2Call1_mono (hGet2 m4 hm4') fun a m5 ⟨ha, hm5⟩ => ?_
  cases ha; cases hm5
  have hSpLt1 : sp.toNat < stk1.length := by simp [stk1, hstkL]; omega
  obtain ⟨R2, hB1, hB2⟩ := v2Obs_array64_split_idx stk1 raw sp.toNat hSpLt1 c2P
  refine ⟨stk1[sp.toNat]'hSpLt1, LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ R2 ⋆ F,
    by rw [hAddr1]; have h1 := hm4'; rw [hB1] at h1; fperm h1, fun m6 hm6 => ?_⟩
  rw [hAddr1] at hm6
  let stk2 := stk1.set sp.toNat c2P
  have hm6' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 raw stk2 ⋆ F) m6 := by
    dsimp only [stk2]; rw [hB2]; fperm hm6
  let es2 := esInit ++ [c1E, c2E]
  have hFold2 : es2.foldl (fun acc e => acc + sizeOf e) 0 ≤ fuel := by
    have hEq : es2 = (esInit ++ [c1E]) ++ [c2E] := by simp [es2, List.append_assoc]
    rw [hEq, v2Obs_hasOcc_foldApp, v2Obs_hasOcc_foldApp]; omega
  refine ih ((sp - 1#64) + 2#64) stk2 es2 m6 hFold2 (by simp [stk2, stk1, hstkL])
    (by simp [es2, hInitLen, hSp2Nat]; omega) (by omega) (fun i hi hl => ?_) hm6'
    (fun res stk' m' hl' hm' hno => hQ res stk' m' hl' hm' fun h0 e he => by
      rw [List.mem_append, List.mem_singleton] at he
      rcases he with hi | rfl
      · exact hno h0 e (List.mem_append_left _ hi)
      · exact hImp (hno h0 c1E (List.mem_append_right _ (by simp)))
          (hno h0 c2E (List.mem_append_right _ (by simp))))
  by_cases h1 : i = sp.toNat
  · subst h1
    have hE : es2[sp.toNat]'hi = c2E := by
      simp only [es2, List.getElem_append_right (by omega : esInit.length ≤ sp.toNat)]
      have hz : sp.toNat - esInit.length = 1 := by omega
      simp [hz]
    rw [hE, List.getElem_set_self]; exact ⟨h2L, h2R⟩
  · by_cases h2 : i = sp.toNat - 1
    · subst h2
      have hE : es2[sp.toNat - 1]'hi = c1E := by
        simp only [es2, List.getElem_append_right (by omega : esInit.length ≤ sp.toNat - 1)]
        have hz : sp.toNat - 1 - esInit.length = 0 := by omega
        simp [hz]
      rw [hE, List.getElem_set_ne (by omega : sp.toNat ≠ sp.toNat - 1), List.getElem_set_self]
      exact ⟨h1L, h1R⟩
    · have hi0 : i < esInit.length := by simp [es2] at hi; omega
      rw [List.getElem_append_left hi0, List.getElem_set_ne (Ne.symm h1),
        List.getElem_set_ne (Ne.symm h2)]
      exact hInitLive i hi0 _

private theorem v2Obs_hasOcc_push3 {Γc : Env}
    {rt pool indName raw sp curP tyP valP bdP : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {R : Bag} {indNm : LkName}
    {stkArr : List (BitVec 64)} {esInit : List LkExpr} {curE tyE valE bdE : LkExpr}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : BitVec 32 → Mem 64 → Prop} {fuel : Nat}
    (hstkL : stkArr.length = 512) (hspPos : 0 < sp.toNat) (hspLe : sp.toNat ≤ 512)
    (hov : (512#64 : BitVec 64).ult ((sp - 1#64) + 3#64) = false)
    (hInitLen : esInit.length = sp.toNat - 1)
    (hFold : esInit.foldl (fun acc e => acc + sizeOf e) 0 + sizeOf curE ≤ fuel + 1)
    (hsz : sizeOf tyE + sizeOf valE + sizeOf bdE < sizeOf curE)
    (hInitLive : ∀ i (hi : i < esInit.length) (hl : i < stkArr.length),
      LiveExprIn H (stkArr[i]'hl) (esInit[i]'hi) ∧ HeapReach H (rcSupp R) (stkArr[i]'hl))
    (hTyL : LiveExprIn H tyP tyE) (hTyR : HeapReach H (rcSupp R) tyP)
    (hValL : LiveExprIn H valP valE) (hValR : HeapReach H (rcSupp R) valP)
    (hBdL : LiveExprIn H bdP bdE) (hBdR : HeapReach H (rcSupp R) bdP)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 raw stkArr ⋆ F) m)
    (hImp : v2Obs_lkExprHasOcc indNm tyE = false → v2Obs_lkExprHasOcc indNm valE = false →
      v2Obs_lkExprHasOcc indNm bdE = false → v2Obs_lkExprHasOcc indNm curE = false)
    (hGetV : ∀ m4, (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        array64 raw (stkArr.set (sp.toNat - 1) tyP) ⋆ F) m4 →
      v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (curP, 2#32, ())
        (fun v m5 => v = valP ∧ m5 = m4) m4)
    (hGetB : ∀ m6, (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        array64 raw ((stkArr.set (sp.toNat - 1) tyP).set sp.toNat valP) ⋆ F) m6 →
      v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (curP, 3#32, ())
        (fun b m7 => b = bdP ∧ m7 = m6) m6)
    (hQ : ∀ res stk' m', stk'.length = 512 →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 raw stk' ⋆ F) m' →
      (res = 0#32 → ∀ e ∈ esInit ++ [curE], v2Obs_lkExprHasOcc indNm e = false) → Q res m')
    (ih : ∀ (sp' : BitVec 64) (stk' : List (BitVec 64)) (es' : List LkExpr) (m' : Mem 64),
      es'.foldl (fun acc e => acc + sizeOf e) 0 ≤ fuel →
      stk'.length = 512 → sp'.toNat = es'.length → sp'.toNat ≤ 512 →
      (∀ i (hi : i < es'.length) (hl : i < stk'.length),
        LiveExprIn H (stk'[i]'hl) (es'[i]'hi) ∧ HeapReach H (rcSupp R) (stk'[i]'hl)) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 raw stk' ⋆ F) m' →
      (∀ res stk'' m'', stk''.length = 512 →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 raw stk'' ⋆ F) m'' →
        (res = 0#32 → ∀ e ∈ es', v2Obs_lkExprHasOcc indNm e = false) → Q res m'') →
      v2IndHasOccLoop Γc pool indName raw Q fuel sp' m') :
    v2Wr64 (raw + (sp - 1#64) * 8#64) tyP (fun m4 =>
      v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (curP, 2#32, ()) (fun v m5 =>
        v2Wr64 (raw + ((sp - 1#64) + 1#64) * 8#64) v (fun m6 =>
          v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (curP, 3#32, ()) (fun b m7 =>
            v2Wr64 (raw + ((sp - 1#64) + 2#64) * 8#64) b
              (v2IndHasOccLoop Γc pool indName raw Q fuel ((sp - 1#64) + 3#64)) m7) m6) m5) m4)
      m := by
  have hSubNat : (sp - 1#64).toNat = sp.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; rfl
  have hIdxLt : sp.toNat - 1 < stkArr.length := by omega
  have hSp2Le : sp.toNat + 2 ≤ 512 := by
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_add, hSubNat] at hov
    have h3lt : sp.toNat - 1 + 3 < 2 ^ 64 := by omega
    simp [Nat.mod_eq_of_lt h3lt] at hov; omega
  have hSp1Nat : ((sp - 1#64) + 1#64).toNat = sp.toNat := by
    rw [BitVec.toNat_add, hSubNat]
    simp [Nat.mod_eq_of_lt (by omega : sp.toNat - 1 + 1 < 2 ^ 64)]; omega
  have hSp2Nat : ((sp - 1#64) + 2#64).toNat = sp.toNat + 1 := by
    rw [BitVec.toNat_add, hSubNat]
    simp [Nat.mod_eq_of_lt (by omega : sp.toNat - 1 + 2 < 2 ^ 64)]; omega
  have hSp3Nat : ((sp - 1#64) + 3#64).toNat = sp.toNat + 2 := by
    rw [BitVec.toNat_add, hSubNat]
    simp [Nat.mod_eq_of_lt (by omega : sp.toNat - 1 + 3 < 2 ^ 64)]; omega
  have hAddr0 : raw + (sp - 1#64) * 8#64 = raw + BitVec.ofNat 64 ((sp.toNat - 1) * 8) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_mul, hSubNat, Nat.mod_eq_of_lt (by omega : (sp.toNat - 1) * 8 < 2 ^ 64)]
  have hAddr1 : raw + ((sp - 1#64) + 1#64) * 8#64 = raw + BitVec.ofNat 64 (sp.toNat * 8) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_mul, hSp1Nat, Nat.mod_eq_of_lt (by omega : sp.toNat * 8 < 2 ^ 64)]
  have hAddr2 : raw + ((sp - 1#64) + 2#64) * 8#64 =
      raw + BitVec.ofNat 64 ((sp.toNat + 1) * 8) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_mul, hSp2Nat, Nat.mod_eq_of_lt (by omega : (sp.toNat + 1) * 8 < 2 ^ 64)]
  obtain ⟨R1, hA1, hA2⟩ := v2Obs_array64_split_idx stkArr raw (sp.toNat - 1) hIdxLt tyP
  refine ⟨stkArr[sp.toNat - 1]'hIdxLt, LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ R1 ⋆ F,
    by rw [hAddr0]; have h1 := hm; rw [hA1] at h1; fperm h1, fun m4 hm4 => ?_⟩
  rw [hAddr0] at hm4
  let stk1 := stkArr.set (sp.toNat - 1) tyP
  have hm4' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 raw stk1 ⋆ F) m4 := by
    dsimp only [stk1]; rw [hA2]; fperm hm4
  refine v2Call1_mono (hGetV m4 hm4') fun v m5 ⟨hv, hm5⟩ => ?_
  cases hv; cases hm5
  have hSpLt1 : sp.toNat < stk1.length := by simp [stk1, hstkL]; omega
  obtain ⟨R2, hB1, hB2⟩ := v2Obs_array64_split_idx stk1 raw sp.toNat hSpLt1 valP
  refine ⟨stk1[sp.toNat]'hSpLt1, LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ R2 ⋆ F,
    by rw [hAddr1]; have h1 := hm4'; rw [hB1] at h1; fperm h1, fun m6 hm6 => ?_⟩
  rw [hAddr1] at hm6
  let stk2 := stk1.set sp.toNat valP
  have hm6' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 raw stk2 ⋆ F) m6 := by
    dsimp only [stk2]; rw [hB2]; fperm hm6
  refine v2Call1_mono (hGetB m6 hm6') fun b m7 ⟨hb, hm7⟩ => ?_
  cases hb; cases hm7
  have hSpLt2 : sp.toNat + 1 < stk2.length := by simp [stk2, stk1, hstkL]; omega
  obtain ⟨R3, hC1, hC2⟩ := v2Obs_array64_split_idx stk2 raw (sp.toNat + 1) hSpLt2 bdP
  refine ⟨stk2[sp.toNat + 1]'hSpLt2, LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ R3 ⋆ F,
    by rw [hAddr2]; have h1 := hm6'; rw [hC1] at h1; fperm h1, fun m8 hm8 => ?_⟩
  rw [hAddr2] at hm8
  let stk3 := stk2.set (sp.toNat + 1) bdP
  have hm8' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 raw stk3 ⋆ F) m8 := by
    dsimp only [stk3]; rw [hC2]; fperm hm8
  let es3 := esInit ++ [tyE, valE, bdE]
  have hFold3 : es3.foldl (fun acc e => acc + sizeOf e) 0 ≤ fuel := by
    have hEq : es3 = ((esInit ++ [tyE]) ++ [valE]) ++ [bdE] := by simp [es3, List.append_assoc]
    rw [hEq, v2Obs_hasOcc_foldApp, v2Obs_hasOcc_foldApp, v2Obs_hasOcc_foldApp]; omega
  refine ih ((sp - 1#64) + 3#64) stk3 es3 m8 hFold3 (by simp [stk3, stk2, stk1, hstkL])
    (by simp [es3, hInitLen, hSp3Nat]; omega) (by omega) (fun i hi hl => ?_) hm8'
    (fun res stk' m' hl' hm' hno => hQ res stk' m' hl' hm' fun h0 e he => by
      rw [List.mem_append, List.mem_singleton] at he
      rcases he with hi | rfl
      · exact hno h0 e (List.mem_append_left _ hi)
      · exact hImp (hno h0 tyE (List.mem_append_right _ (by simp)))
          (hno h0 valE (List.mem_append_right _ (by simp)))
          (hno h0 bdE (List.mem_append_right _ (by simp))))
  by_cases h1 : i = sp.toNat + 1
  · subst h1
    have hE : es3[sp.toNat + 1]'hi = bdE := by
      simp only [es3, List.getElem_append_right (by omega : esInit.length ≤ sp.toNat + 1)]
      have hz : sp.toNat + 1 - esInit.length = 2 := by omega
      simp [hz]
    rw [hE, List.getElem_set_self]; exact ⟨hBdL, hBdR⟩
  · by_cases h2 : i = sp.toNat
    · subst h2
      have hE : es3[sp.toNat]'hi = valE := by
        simp only [es3, List.getElem_append_right (by omega : esInit.length ≤ sp.toNat)]
        have hz : sp.toNat - esInit.length = 1 := by omega
        simp [hz]
      rw [hE, List.getElem_set_ne (by omega : sp.toNat + 1 ≠ sp.toNat), List.getElem_set_self]
      exact ⟨hValL, hValR⟩
    · by_cases h3 : i = sp.toNat - 1
      · subst h3
        have hE : es3[sp.toNat - 1]'hi = tyE := by
          simp only [es3, List.getElem_append_right (by omega : esInit.length ≤ sp.toNat - 1)]
          have hz : sp.toNat - 1 - esInit.length = 0 := by omega
          simp [hz]
        rw [hE, List.getElem_set_ne (by omega : sp.toNat + 1 ≠ sp.toNat - 1),
          List.getElem_set_ne (by omega : sp.toNat ≠ sp.toNat - 1), List.getElem_set_self]
        exact ⟨hTyL, hTyR⟩
      · have hi0 : i < esInit.length := by simp [es3] at hi; omega
        rw [List.getElem_append_left hi0, List.getElem_set_ne (Ne.symm h1),
          List.getElem_set_ne (Ne.symm h2), List.getElem_set_ne (Ne.symm h3)]
        exact hInitLive i hi0 _

private theorem v2Obs_hasOcc_stack_build {Γc : Env} {rt pool indName raw : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {R : Bag} {indNm : LkName}
    {F : Mem 64 → Prop}
    (hIsSc : Γc.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γc.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hNameEq : Γc.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hInv : v2HeapInv H R)
    (hIndNm : LiveNameIn H indName indNm) (hIndNmR : HeapReach H (rcSupp R) indName) :
    ∀ (fuel : Nat) (sp : BitVec 64) (stkArr : List (BitVec 64)) (es : List LkExpr) (m : Mem 64)
      (Q : BitVec 32 → Mem 64 → Prop),
      (es.foldl (fun acc e => acc + sizeOf e) 0) ≤ fuel →
      stkArr.length = 512 → sp.toNat = es.length → sp.toNat ≤ 512 →
      (∀ i (hi : i < es.length) (hl : i < stkArr.length),
        LiveExprIn H (stkArr[i]'hl) (es[i]'hi) ∧ HeapReach H (rcSupp R) (stkArr[i]'hl)) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 raw stkArr ⋆ F) m →
      (∀ res stk' m', stk'.length = 512 →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 raw stk' ⋆ F) m' →
        (res = 0#32 → ∀ e ∈ es, v2Obs_lkExprHasOcc indNm e = false) → Q res m') →
      v2IndHasOccLoop Γc pool indName raw Q fuel sp m := by
  intro fuel; induction fuel with
  | zero =>
    intro sp stkArr es m Q hfuel hstkL hspEq _ _ hm hQ
    have hnil : es = [] := by
      cases es with
      | nil => rfl
      | cons e0 rest =>
        simp only [List.foldl_cons, Nat.zero_add] at hfuel
        rw [v2Obs_hasOcc_foldShift] at hfuel
        have hpos : 0 < sizeOf e0 := by
          cases e0 <;> simp only [LkExpr.bvar.sizeOf_spec, LkExpr.fvar.sizeOf_spec,
            LkExpr.mvar.sizeOf_spec, LkExpr.sort.sizeOf_spec, LkExpr.const.sizeOf_spec,
            LkExpr.app.sizeOf_spec, LkExpr.lam.sizeOf_spec, LkExpr.forallE.sizeOf_spec,
            LkExpr.letE.sizeOf_spec, LkExpr.lit.sizeOf_spec, LkExpr.mdata.sizeOf_spec,
            LkExpr.proj.sizeOf_spec] <;> omega
        omega
    subst hnil
    exact ⟨BitVec.eq_of_toNat_eq (by simpa using hspEq),
      hQ 0#32 stkArr m hstkL hm fun _ _ he => nomatch he⟩
  | succ fuel ih =>
    intro sp stkArr es m Q hfuel hstkL hspEq hspLe hStkLive hm hQ
    unfold v2IndHasOccLoop
    by_cases hgt : (0#64 : BitVec 64).ult sp = true
    · rw [ite_eq_left hgt]
      have hspPos : 0 < sp.toNat := by simpa [BitVec.ult] using hgt
      have hSubNat : (sp - 1#64).toNat = sp.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; rfl
      have hIdxLt : sp.toNat - 1 < stkArr.length := by omega
      have hEsLt : sp.toNat - 1 < es.length := by omega
      let curP := stkArr[sp.toNat - 1]'hIdxLt
      let curE := es[sp.toNat - 1]'hEsLt
      let esInit := es.take (sp.toNat - 1)
      have hesSplit : es = esInit ++ [curE] := by
        have h1 := List.take_append_drop (sp.toNat - 1) es
        have h2 : es.drop (sp.toNat - 1) = [curE] := by
          rw [List.drop_eq_getElem_cons hEsLt, List.drop_eq_nil_of_le (by omega)]
        rw [h2] at h1; exact h1.symm
      have hInitLen : esInit.length = sp.toNat - 1 := by simp [esInit]; omega
      have hFoldSplit : esInit.foldl (fun acc e => acc + sizeOf e) 0 + sizeOf curE ≤ fuel + 1 := by
        rw [hesSplit, v2Obs_hasOcc_foldApp] at hfuel; exact hfuel
      have hInitLive : ∀ i (hi : i < esInit.length) (hl : i < stkArr.length),
          LiveExprIn H (stkArr[i]'hl) (esInit[i]'hi) ∧ HeapReach H (rcSupp R) (stkArr[i]'hl) := by
        intro i hi hl; have hiE : i < es.length := by omega
        have hEq : esInit[i]'hi = es[i]'hiE := List.getElem_take
        rw [hEq]; exact hStkLive i hiE hl
      obtain ⟨hcurL, hcurR⟩ := hStkLive (sp.toNat - 1) hEsLt hIdxLt
      change LiveExprIn H curP curE at hcurL; change HeapReach H (rcSupp R) curP at hcurR
      obtain ⟨hcurNe, hcurNs, tg, _, _, hcCur⟩ := v2Obs_liveExpr_ctor_s1 hcurL
      have hLh := lkTwoZoneExt_to_liveHeapInv (by fperm hm) hInv.1.2.2.2.2.2.1
      obtain ⟨hdr, _, htgEq, _, _, hmHdr⟩ := liveCtor_sep hLh hcCur
      have hTagVal : BitVec.setWidth 32 hdr.tag = BitVec.ofNat 32 tg := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, htgEq]
      have hAddr0 : raw + (sp - 1#64) * 8#64 = raw + BitVec.ofNat 64 ((sp.toNat - 1) * 8) := by
        congr 1; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_mul, hSubNat, Nat.mod_eq_of_lt (by omega : (sp.toNat - 1) * 8 < 2 ^ 64)]
      obtain ⟨Rarr, hArr1, _⟩ := v2Obs_array64_split_idx stkArr raw (sp.toNat - 1) hIdxLt curP
      have hArrRd : (cell64 (raw + (sp - 1#64) * 8#64) curP ⋆
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ Rarr ⋆ F)) m := by
        rw [hAddr0]; have h1 := hm; rw [hArr1] at h1; fperm h1
      have hTagEq : ∀ t0 objs0 sc0, LkTwoZoneCtor H LkPersistMap.empty curP t0 objs0 sc0 →
          tg = t0 := fun t0 objs0 sc0 hc0 => by
        rcases hcCur.2.2 with ⟨o1, ho1, ht1, _, _⟩ | ⟨_, hp, _⟩
        · rcases hc0.2.2 with ⟨o2, ho2, ht2, _, _⟩ | ⟨_, hp2, _⟩
          · rw [ho1] at ho2; cases ho2; omega
          · cases hp2
        · cases hp
      have hQ' : ∀ res stk' m', stk'.length = 512 →
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 raw stk' ⋆ F) m' →
          (res = 0#32 → ∀ e ∈ esInit ++ [curE], v2Obs_lkExprHasOcc indNm e = false) → Q res m' :=
        fun res stk' m' hl' hm' hno => hQ res stk' m' hl' hm' (hesSplit ▸ hno)
      have hPop : v2Obs_lkExprHasOcc indNm curE = false →
          v2IndHasOccLoop Γc pool indName raw Q fuel (sp - 1#64) m := fun hcurNo => by
        have hSzPos : 0 < sizeOf curE := by
          cases curE <;> simp only [LkExpr.bvar.sizeOf_spec, LkExpr.fvar.sizeOf_spec,
            LkExpr.mvar.sizeOf_spec, LkExpr.sort.sizeOf_spec, LkExpr.const.sizeOf_spec,
            LkExpr.app.sizeOf_spec, LkExpr.lam.sizeOf_spec, LkExpr.forallE.sizeOf_spec,
            LkExpr.letE.sizeOf_spec, LkExpr.lit.sizeOf_spec, LkExpr.mdata.sizeOf_spec,
            LkExpr.proj.sizeOf_spec] <;> omega
        exact ih (sp - 1#64) stkArr esInit m Q (by omega) hstkL (by omega) (by omega) hInitLive hm
          fun res stk' m' hl' hm' hno => hQ' res stk' m' hl' hm' fun h0 e he => by
            rw [List.mem_append, List.mem_singleton] at he
            rcases he with hi | rfl
            · exact hno h0 e hi
            · exact hcurNo
      refine ⟨curP, _, hArrRd, ?_⟩
      dsimp only; rw [ite_eq_right hcurNe]
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc' m' => sc' = 0#32 ∧ m' = m) hIsSc
        (by dsimp only [lkIsScalarSpec]; rw [hcurNs]; exact ⟨rfl, rfl⟩))
        fun sc' m1 ⟨hsc', hm1⟩ => ?_
      cases hsc'; cases hm1; rw [ite_eq_right (by decide)]
      refine v2Call1_mono (v2Obs_call1_of_has
        (k := fun t' m' => t' = BitVec.ofNat 32 tg ∧ m' = m) hTag
        (by dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hcurNs]; decide)]
            exact ⟨hdr, _, by fperm hmHdr, hTagVal, rfl⟩)) fun t' m2 ⟨ht', hm2⟩ => ?_
      cases ht'; cases hm2
      cases hCurDef : curE with
      | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
        have hNo : v2Obs_lkExprHasOcc indNm curE = false := by rw [hCurDef]; rfl
        have hTgNot : tg ≠ 4 ∧ tg ≠ 5 ∧ tg ≠ 6 ∧ tg ≠ 7 ∧ tg ≠ 8 ∧ tg ≠ 10 ∧ tg ≠ 11 := by
          rw [hCurDef] at hcurL
          rcases hcurL with ⟨_, hc0, _⟩; have := hTagEq _ _ _ hc0; omega
        have hlt256 : tg < 256 := by rw [← htgEq]; exact hdr.tag.isLt
        have hNeBv : ∀ n, n < 256 → tg ≠ n → BitVec.ofNat 32 tg ≠ BitVec.ofNat 32 n :=
          fun n hn hne h => hne (by
            have h1 := congrArg BitVec.toNat h
            simp [Nat.mod_eq_of_lt (by omega : tg < 2 ^ 32),
              Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)] at h1; exact h1)
        rw [ite_eq_right (hNeBv 4 (by decide) hTgNot.1),
            ite_eq_right (hNeBv 5 (by decide) hTgNot.2.1),
            ite_eq_right (not_or.mpr ⟨hNeBv 6 (by decide) hTgNot.2.2.1,
              hNeBv 7 (by decide) hTgNot.2.2.2.1⟩),
            ite_eq_right (hNeBv 8 (by decide) hTgNot.2.2.2.2.1),
            ite_eq_right (hNeBv 10 (by decide) hTgNot.2.2.2.2.2.1),
            ite_eq_right (hNeBv 11 (by decide) hTgNot.2.2.2.2.2.2)]
        exact hPop hNo
      | const cn _ =>
        rw [hCurDef] at hcurL; rcases hcurL with ⟨cnP, _, hcC, hCnL, _⟩
        have hTg4 : tg = 4 := hTagEq _ _ _ hcC; subst hTg4
        have ⟨eCn, _, _, hGetCn⟩ := v2_ctor_obj_cell64 (rt := rt) hcC (k := 0) (by simp) (by simp)
        rw [ite_eq_left rfl]
        refine v2Call1_mono (v2Obs_call1_of_has (k := fun c m' => c = cnP ∧ m' = m) hGet
          (hGetCn (by decide) m hLh _ _ ⟨rfl, rfl⟩)) fun c m3 ⟨hc, hm3⟩ => ?_
        cases hc; cases hm3
        refine v2Call1_mono (v2Obs_twoZone_nameEq_call hNameEq hInv hCnL
          (TwoZoneReach.step hcurR eCn) hIndNm hIndNmR (by fperm hm))
          fun eq m4 ⟨hm4, heq⟩ => ?_
        cases hm4
        by_cases hEqNm : cn == indNm
        · rw [hEqNm] at heq; subst heq; rw [ite_eq_left (by decide)]
          exact hQ 1#32 stkArr m hstkL hm fun h0 => absurd h0 (by decide)
        · rw [Bool.eq_false_iff.mpr hEqNm] at heq; subst heq; rw [ite_eq_right (by decide)]
          exact hPop (by rw [hCurDef]; simp [v2Obs_lkExprHasOcc, hEqNm])
      | app fnE argE =>
        rw [hCurDef] at hcurL; rcases hcurL with ⟨fnP, argP, hcA, hFnL, hArgL⟩
        have hTg5 : tg = 5 := hTagEq _ _ _ hcA; subst hTg5
        have ⟨eFn, _, _, hGetFn⟩ := v2_ctor_obj_cell64 (rt := rt) hcA (k := 0) (by simp) (by simp)
        have ⟨eArg, _, _, hGetArg⟩ := v2_ctor_obj_cell64 (rt := rt) hcA (k := 1) (by simp) (by simp)
        rw [ite_eq_right (by decide), ite_eq_left rfl]
        by_cases hov : (512#64 : BitVec 64).ult ((sp - 1#64) + 2#64) = true
        · rw [ite_eq_left hov]
          exact hQ 2#32 stkArr m hstkL hm fun h0 => absurd h0 (by decide)
        · rw [ite_eq_right hov]
          refine v2Call1_mono (v2Obs_call1_of_has (k := fun f m' => f = fnP ∧ m' = m) hGet
            (hGetFn (by decide) m hLh _ _ ⟨rfl, rfl⟩)) fun f m3 ⟨hf, hm3⟩ => ?_
          cases hf; cases hm3
          exact v2Obs_hasOcc_push2 hstkL hspPos hspLe (Bool.eq_false_iff.mpr hov) hInitLen
            hFoldSplit (by rw [hCurDef]; simp) hInitLive hFnL (TwoZoneReach.step hcurR eFn)
            hArgL (TwoZoneReach.step hcurR eArg) hm
            (fun h1 h2 => by rw [hCurDef]; simp [v2Obs_lkExprHasOcc, h1, h2])
            (fun m4 hm4 => v2Obs_call1_of_has hGet (hGetArg (by decide) m4
              (lkTwoZoneExt_to_liveHeapInv
                (by fperm hm4 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
                  (array64 raw _ ⋆ F)) m4) hInv.1.2.2.2.2.2.1) _ _ ⟨rfl, rfl⟩))
            hQ' (fun sp' stk' es' m' => ih sp' stk' es' m' Q)
      | lam _ domE bdE _ =>
        rw [hCurDef] at hcurL; rcases hcurL with ⟨_, domP, bdP, hcL, _, hDomL, hBdL⟩
        have hTg6 : tg = 6 := hTagEq _ _ _ hcL; subst hTg6
        have ⟨eD, _, _, hGetD⟩ := v2_ctor_obj_cell64 (rt := rt) hcL (k := 1) (by simp) (by simp)
        have ⟨eB, _, _, hGetB⟩ := v2_ctor_obj_cell64 (rt := rt) hcL (k := 2) (by simp) (by simp)
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (Or.inl rfl)]
        by_cases hov : (512#64 : BitVec 64).ult ((sp - 1#64) + 2#64) = true
        · rw [ite_eq_left hov]
          exact hQ 2#32 stkArr m hstkL hm fun h0 => absurd h0 (by decide)
        · rw [ite_eq_right hov]
          refine v2Call1_mono (v2Obs_call1_of_has (k := fun d m' => d = domP ∧ m' = m) hGet
            (hGetD (by decide) m hLh _ _ ⟨rfl, rfl⟩)) fun d m3 ⟨hd, hm3⟩ => ?_
          cases hd; cases hm3
          exact v2Obs_hasOcc_push2 hstkL hspPos hspLe (Bool.eq_false_iff.mpr hov) hInitLen
            hFoldSplit (by rw [hCurDef]; simp; omega) hInitLive hDomL (TwoZoneReach.step hcurR eD)
            hBdL (TwoZoneReach.step hcurR eB) hm
            (fun h1 h2 => by rw [hCurDef]; simp [v2Obs_lkExprHasOcc, h1, h2])
            (fun m4 hm4 => v2Obs_call1_of_has hGet (hGetB (by decide) m4
              (lkTwoZoneExt_to_liveHeapInv
                (by fperm hm4 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
                  (array64 raw _ ⋆ F)) m4) hInv.1.2.2.2.2.2.1) _ _ ⟨rfl, rfl⟩))
            hQ' (fun sp' stk' es' m' => ih sp' stk' es' m' Q)
      | forallE _ domE bdE _ =>
        rw [hCurDef] at hcurL; rcases hcurL with ⟨_, domP, bdP, hcF, _, hDomL, hBdL⟩
        have hTg7 : tg = 7 := hTagEq _ _ _ hcF; subst hTg7
        have ⟨eD, _, _, hGetD⟩ := v2_ctor_obj_cell64 (rt := rt) hcF (k := 1) (by simp) (by simp)
        have ⟨eB, _, _, hGetB⟩ := v2_ctor_obj_cell64 (rt := rt) hcF (k := 2) (by simp) (by simp)
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (Or.inr rfl)]
        by_cases hov : (512#64 : BitVec 64).ult ((sp - 1#64) + 2#64) = true
        · rw [ite_eq_left hov]
          exact hQ 2#32 stkArr m hstkL hm fun h0 => absurd h0 (by decide)
        · rw [ite_eq_right hov]
          refine v2Call1_mono (v2Obs_call1_of_has (k := fun d m' => d = domP ∧ m' = m) hGet
            (hGetD (by decide) m hLh _ _ ⟨rfl, rfl⟩)) fun d m3 ⟨hd, hm3⟩ => ?_
          cases hd; cases hm3
          exact v2Obs_hasOcc_push2 hstkL hspPos hspLe (Bool.eq_false_iff.mpr hov) hInitLen
            hFoldSplit (by rw [hCurDef]; simp; omega) hInitLive hDomL (TwoZoneReach.step hcurR eD)
            hBdL (TwoZoneReach.step hcurR eB) hm
            (fun h1 h2 => by rw [hCurDef]; simp [v2Obs_lkExprHasOcc, h1, h2])
            (fun m4 hm4 => v2Obs_call1_of_has hGet (hGetB (by decide) m4
              (lkTwoZoneExt_to_liveHeapInv
                (by fperm hm4 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
                  (array64 raw _ ⋆ F)) m4) hInv.1.2.2.2.2.2.1) _ _ ⟨rfl, rfl⟩))
            hQ' (fun sp' stk' es' m' => ih sp' stk' es' m' Q)
      | letE _ tyE valE bdE _ =>
        rw [hCurDef] at hcurL; rcases hcurL with ⟨_, tyP, valP, bdP, hcE, _, hTyL, hValL, hBdL⟩
        have hTg8 : tg = 8 := hTagEq _ _ _ hcE; subst hTg8
        have ⟨eT, _, _, hGetT⟩ := v2_ctor_obj_cell64 (rt := rt) hcE (k := 1) (by simp) (by simp)
        have ⟨eV, _, _, hGetV⟩ := v2_ctor_obj_cell64 (rt := rt) hcE (k := 2) (by simp) (by simp)
        have ⟨eB, _, _, hGetB⟩ := v2_ctor_obj_cell64 (rt := rt) hcE (k := 3) (by simp) (by simp)
        rw [ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_right (by decide), ite_eq_left rfl]
        by_cases hov : (512#64 : BitVec 64).ult ((sp - 1#64) + 3#64) = true
        · rw [ite_eq_left hov]
          exact hQ 2#32 stkArr m hstkL hm fun h0 => absurd h0 (by decide)
        · rw [ite_eq_right hov]
          refine v2Call1_mono (v2Obs_call1_of_has (k := fun t m' => t = tyP ∧ m' = m) hGet
            (hGetT (by decide) m hLh _ _ ⟨rfl, rfl⟩)) fun t m3 ⟨ht, hm3⟩ => ?_
          cases ht; cases hm3
          exact v2Obs_hasOcc_push3 hstkL hspPos hspLe (Bool.eq_false_iff.mpr hov) hInitLen
            hFoldSplit (by rw [hCurDef]; simp; omega) hInitLive hTyL (TwoZoneReach.step hcurR eT)
            hValL (TwoZoneReach.step hcurR eV) hBdL (TwoZoneReach.step hcurR eB) hm
            (fun h1 h2 h3 => by rw [hCurDef]; simp [v2Obs_lkExprHasOcc, h1, h2, h3])
            (fun m4 hm4 => v2Obs_call1_of_has hGet (hGetV (by decide) m4
              (lkTwoZoneExt_to_liveHeapInv
                (by fperm hm4 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
                  (array64 raw _ ⋆ F)) m4) hInv.1.2.2.2.2.2.1) _ _ ⟨rfl, rfl⟩))
            (fun m6 hm6 => v2Obs_call1_of_has hGet (hGetB (by decide) m6
              (lkTwoZoneExt_to_liveHeapInv
                (by fperm hm6 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
                  (array64 raw _ ⋆ F)) m6) hInv.1.2.2.2.2.2.1) _ _ ⟨rfl, rfl⟩))
            hQ' (fun sp' stk' es' m' => ih sp' stk' es' m' Q)
      | mdata _ innerE =>
        rw [hCurDef] at hcurL; rcases hcurL with ⟨_, inP, hcM, _, hInL⟩
        have hTg10 : tg = 10 := hTagEq _ _ _ hcM; subst hTg10
        have ⟨eIn, _, _, hGetIn⟩ := v2_ctor_obj_cell64 (rt := rt) hcM (k := 1) (by simp) (by simp)
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_right (by decide), ite_eq_left rfl]
        have hovF : ¬ ((512#64 : BitVec 64).ult ((sp - 1#64) + 1#64) = true) := by
          simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, hSubNat]
          have hlt : sp.toNat - 1 + 1 < 2 ^ 64 := by omega
          simp [Nat.mod_eq_of_lt hlt]; omega
        rw [ite_eq_right hovF]
        refine v2Call1_mono (v2Obs_call1_of_has (k := fun ch m' => ch = inP ∧ m' = m) hGet
          (hGetIn (by decide) m hLh _ _ ⟨rfl, rfl⟩)) fun ch m3 ⟨hch, hm3⟩ => ?_
        cases hch; cases hm3
        exact v2Obs_hasOcc_push1 hstkL hspPos hspLe hInitLen hFoldSplit
          (by rw [hCurDef]; simp; omega)
          hInitLive hInL (TwoZoneReach.step hcurR eIn) hm (fun h1 => by rw [hCurDef]; exact h1)
          hQ' (fun sp' stk' es' m' => ih sp' stk' es' m' Q)
      | proj _ _ innerE =>
        rw [hCurDef] at hcurL; rcases hcurL with ⟨_, _, inP, hcP, _, _, hInL⟩
        have hTg11 : tg = 11 := hTagEq _ _ _ hcP; subst hTg11
        have ⟨eIn, _, _, hGetIn⟩ := v2_ctor_obj_cell64 (rt := rt) hcP (k := 2) (by simp) (by simp)
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
        have hovF : ¬ ((512#64 : BitVec 64).ult ((sp - 1#64) + 1#64) = true) := by
          simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, hSubNat]
          have hlt : sp.toNat - 1 + 1 < 2 ^ 64 := by omega
          simp [Nat.mod_eq_of_lt hlt]; omega
        rw [ite_eq_right hovF]
        refine v2Call1_mono (v2Obs_call1_of_has (k := fun ch m' => ch = inP ∧ m' = m) hGet
          (hGetIn (by decide) m hLh _ _ ⟨rfl, rfl⟩)) fun ch m3 ⟨hch, hm3⟩ => ?_
        cases hch; cases hm3
        exact v2Obs_hasOcc_push1 hstkL hspPos hspLe hInitLen hFoldSplit
          (by rw [hCurDef]; simp; omega)
          hInitLive hInL (TwoZoneReach.step hcurR eIn) hm (fun h1 => by rw [hCurDef]; exact h1)
          hQ' (fun sp' stk' es' m' => ih sp' stk' es' m' Q)
    · rw [ite_eq_right hgt]
      have hsp0 : sp.toNat = 0 := by
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hgt; omega
      have hnil : es = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      exact hQ 0#32 stkArr m hstkL hm fun _ _ he => nomatch he

public section

/-- **Compiled `lk_v2_ind_has_occ` Observation Walk (`v2Obs_hasOcc_walk`) — ZERO `hSpecTriv`**:
constructively steps `v2IndHasOccSpec` from `V2IndObsPosHelperCallees`, proving BOTH
two-zone preservation (`LkTwoZoneExtInv ... ⋆ F`) AND exact `r.1 = 0#32 →
v2Obs_lkExprHasOcc indNm eE = false`! -/
theorem v2Obs_hasOcc_walk {Γc : Env} {rt pool indName e : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {R : Bag} {indNm : LkName} {eE : LkExpr}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hCal : V2IndObsPosHelperCallees Γc)
    (hInv : v2HeapInv H R) (hFr : LkExtFramed ext F)
    (hIndNm : LiveNameIn H indName indNm) (hIndNmR : HeapReach H (rcSupp R) indName)
    (he : LiveExprIn H e eE) (heR : HeapReach H (rcSupp R) e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    v2Call1 Γc "lk_v2_ind_has_occ" [i64, i64, i64, i64] i32 (rt, pool, indName, e, ())
      (fun res m' => (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' ∧
        (res = 0#32 ∨ res = 1#32 ∨ res = 2#32) ∧
        (res = 0#32 → v2Obs_lkExprHasOcc indNm eE = false)) m := by
  obtain ⟨hMono, hConj, hHasSpec, hHasSafe, _, _, hIsSc, hTag, hGet, hNameEq, _, hMal, hFree⟩ :=
    hCal
  have hSafe : Γc "lk_v2_ind_has_occ" [i64, i64, i64, i64] [i32] (rt, pool, indName, e, ()) m
      (fun r m' => (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' ∧
        (r.1 = 0#32 ∨ r.1 = 1#32 ∨ r.1 = 2#32)) (fun _ _ _ _ => False) :=
    hHasSafe (rt, pool, indName, e, ()) m _ _
      ⟨H, ext, R, indNm, eE, F, hInv, hFr, hIndNm, hIndNmR, he, heR, hm,
        fun res m' hres hm' => ⟨hm', hres⟩⟩
  have hSem : Γc "lk_v2_ind_has_occ" [i64, i64, i64, i64] [i32] (rt, pool, indName, e, ()) m
      (fun r _ => r.1 = 0#32 → v2Obs_lkExprHasOcc indNm eE = false) (fun _ _ _ _ => False) := by
    refine hHasSpec (rt, pool, indName, e, ()) m _ _ ?_
    obtain ⟨heNe, heNs, _, _, _, _⟩ := v2Obs_liveExpr_ctor_s1 he
    dsimp only [v2IndHasOccSpec]; rw [ite_eq_right heNe]
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc m1 => sc = 0#32 ∧ m1 = m) hIsSc
      (by dsimp only [lkIsScalarSpec]; rw [heNs]; exact ⟨rfl, rfl⟩)) fun sc m1 ⟨hsc, hm1⟩ => ?_
    cases hsc; cases hm1; rw [ite_eq_right (by decide)]
    refine v2Call1_mono (v2Obs_call1_of_has
      (k := fun raw m2 => raw = 0#64 ∨ ∃ cap, raw ≠ 0#64 ∧ 4096 ≤ cap ∧ raw.toNat + cap < 2 ^ 64 ∧
        ext raw = none ∧
        (LkTwoZoneExtInv rt H LkPersistMap.empty (ext.insert raw cap) ⋆ region raw cap ⋆ F) m2)
      hMal (lkTwoZoneExt_malloc_buf hm fun p mx hres => by
        rcases hres with ⟨h0, _⟩ | ⟨cap, hne, _, hsz, _, _, _, hfit, hnone, _, hmx⟩
        · exact Or.inl h0
        · exact Or.inr ⟨cap, hne, hsz, hfit, hnone, by fperm hmx⟩))
      fun raw m2 hmal => ?_
    by_cases hraw0 : raw = 0#64
    · rw [ite_eq_left hraw0]; intro h0; exact absurd h0 (by decide)
    · rw [ite_eq_right hraw0]
      rcases hmal with h0 | ⟨cap, _, hcap4096, hfit, hnone, hm2⟩
      · exact absurd h0 hraw0
      have hm2Sp : ((region raw 4096 ⋆ region (raw + 4096#64) (cap - 4096)) ⋆
          (LkTwoZoneExtInv rt H LkPersistMap.empty (ext.insert raw cap) ⋆ F)) m2 := by
        have h0 : (region raw cap ⋆
            (LkTwoZoneExtInv rt H LkPersistMap.empty (ext.insert raw cap) ⋆ F)) m2 := by fperm hm2
        rw [region_split_at (a := 4096) (b := cap) hcap4096 (by omega)] at h0; exact h0
      obtain ⟨mReg, mRest, hu, hd, hReg, hRest⟩ := sep_iff.mp (by fperm hm2Sp :
        (region raw 4096 ⋆ _) m2)
      obtain ⟨stk0, hstk0L, hArr0⟩ := region_to_array64 512 (by decide) hReg
      have hmArr0 : (array64 raw stk0 ⋆ (region (raw + 4096#64) (cap - 4096) ⋆
          (LkTwoZoneExtInv rt H LkPersistMap.empty (ext.insert raw cap) ⋆ F))) m2 :=
        sep_iff.mpr ⟨mReg, mRest, hu, hd, hArr0, hRest⟩
      obtain ⟨R0s, hA01, hA02⟩ := v2Obs_array64_split_idx stk0 raw 0 (by omega) e
      have hRaw0 : raw + BitVec.ofNat 64 (0 * 8) = raw := by simp
      rw [hRaw0] at hA01 hA02
      have hWr0 : (cell64 raw (stk0[0]'(by omega)) ⋆
          (R0s ⋆ region (raw + 4096#64) (cap - 4096) ⋆
           LkTwoZoneExtInv rt H LkPersistMap.empty (ext.insert raw cap) ⋆ F)) m2 := by
        have h1 := hmArr0; rw [hA01] at h1; fperm h1
      refine ⟨stk0[0]'(by omega), _, hWr0, fun m3 hm3 => ?_⟩
      have hm3' : (LkTwoZoneExtInv rt H LkPersistMap.empty (ext.insert raw cap) ⋆
          array64 raw (stk0.set 0 e) ⋆ (region (raw + 4096#64) (cap - 4096) ⋆ F)) m3 := by
        rw [hA02]; fperm hm3
      refine ⟨sizeOf eE, v2Obs_hasOcc_stack_build hIsSc hTag hGet hNameEq hInv hIndNm hIndNmR
        (sizeOf eE) 1#64 (stk0.set 0 e) [eE] m3 _ (by simp) (by simp [hstk0L]) rfl (by decide)
        (fun i hi hl => by
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0; simp only [List.getElem_cons_zero, List.getElem_set_self]
          exact ⟨he, heR⟩)
        hm3' fun res stk' m4 hstk'L hm4 hno => ?_⟩
      -- Free `raw` via `lkTwoZoneExt_free_buf`:
      have hm4Reg : (LkTwoZoneExtInv rt H LkPersistMap.empty (ext.insert raw cap) ⋆
          region raw cap ⋆ F) m4 := by
        have h4096 : (region raw 4096 ⋆
            (region (raw + 4096#64) (cap - 4096) ⋆
             LkTwoZoneExtInv rt H LkPersistMap.empty (ext.insert raw cap) ⋆ F)) m4 :=
          sep_mono (P := array64 raw stk') (fun _ ha => by
            have hr := array64_to_region (a := raw) (xs := stk') (by rw [hstk'L]; decide) ha
            simpa [hstk'L] using hr) (by fperm hm4)
        have hM : ((region raw 4096 ⋆ region (raw + 4096#64) (cap - 4096)) ⋆
            (LkTwoZoneExtInv rt H LkPersistMap.empty (ext.insert raw cap) ⋆ F)) m4 := by fperm h4096
        rw [region_merge_eq (n1 := 4096) (n2 := cap - 4096) (n := cap) (by omega) (by omega)] at hM
        fperm hM
      have hEraseEq : (ext.insert raw cap).erase raw = ext := by
        funext q; by_cases hqr : q = raw
        · subst hqr; simp [AllocMap.erase, hnone]
        · simp [AllocMap.erase, AllocMap.insert, hqr]
      refine v2Obs_call0_of_has hFree (lkTwoZoneExt_free_buf hraw0 (by omega)
        (by simp [AllocMap.insert]) (by rw [hEraseEq]; exact hFr) hm4Reg fun _ _ h0 =>
          hno h0 eE List.mem_cons_self)
  exact ⟨_, hConj hSafe hSem, fun _ _ ⟨⟨hm', hres⟩, hno⟩ => ⟨hm', hres, hno⟩⟩

end

/-! ## 4. Two-Zone `lk_level_is_geq` & Compiled `lk_v2_ind_tc_infer` Steppers -/

public section

/-- Exact `LkTwoZoneExtInv` + `v2HeapInv` step for `lk_level_is_geq` via `v2ObsEnvConj`:
combines `v2LevelIsGeqSpec` (preserving `v2HeapInv H' R`) with `lkLevelIsGeqLeSpec`
(delivering `res = (if lkLevelIsGeqBool lu lv then 1#32 else 0#32) ∨ res = 2#32`, with ZERO
global `LkHeapMpzBoundWf H` assumption!). -/
theorem v2Obs_twoZoneExt_level_is_geq {Γc : Env} {rt pool u v : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {R : Bag} {lu lv : LkLevel}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hConj : v2ObsEnvConj Γc)
    (hSafeGeq : Γc.Has "lk_level_is_geq" v2LevelIsGeqSpec)
    (hSemGeq : Γc.Has "lk_level_is_geq" UnivMpzBoundLeLvlGeq.lkLevelIsGeqLeSpec)
    (hInv : v2HeapInv H R)
    (hFr : LkExtFramed ext F)
    (hu : LiveLevelIn H u lu) (huR : HeapReach H (rcSupp R) u)
    (hv : LiveLevelIn H v lv) (hvR : HeapReach H (rcSupp R) v)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    v2Call1 Γc "lk_level_is_geq" [i64, i64, i64, i64] i32 (rt, pool, u, v, ())
      (fun res m' => (∃ H', LkHeapLeOn (HeapReach H (rcSupp R)) H H' ∧ v2HeapInv H' R ∧
          (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') ∧
        (res = (if Core.ProofsLevelCanonicalBase.lkLevelIsGeqBool lu lv then 1#32 else 0#32) ∨
          res = 2#32)) m := by
  have hSafe : Γc "lk_level_is_geq" [i64, i64, i64, i64] [i32] (rt, pool, u, v, ()) m
      (fun _ m' => ∃ H', LkHeapLeOn (HeapReach H (rcSupp R)) H H' ∧ v2HeapInv H' R ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') (fun _ _ _ _ => False) :=
    hSafeGeq (rt, pool, u, v, ()) m _ _
      ⟨H, ext, R, lu, lv, F, hInv, hFr, hu, huR, hv, hvR, hm,
        fun _ H' m' hle hinv' _ hm' => ⟨H', hle, hinv', hm'⟩⟩
  have hSub := v2HeapInv_strictSub hInv
  have hLeSub : LkHeapLeOn (HeapReach H (rcSupp R)) H
      (UnivMpzBoundLeBase.lkHeapReachPart H (rcSupp R)) :=
    fun p o hp ho => ⟨o, hSub.2.2.2 p o hp ho, rfl, rfl, rfl, rfl⟩
  have hcl : HeapClosed H (HeapReach H (rcSupp R)) := fun _ _ hx he => TwoZoneReach.step hx he
  have huNb : UnivMpzBoundLeNats.LkLevelNatsBound lu :=
    UnivMpzBoundLeNats.liveLevelIn_to_natsBound hSub.2.1 (liveLevelIn_mono_on hLeSub hcl huR hu)
  have hvNb : UnivMpzBoundLeNats.LkLevelNatsBound lv :=
    UnivMpzBoundLeNats.liveLevelIn_to_natsBound hSub.2.1 (liveLevelIn_mono_on hLeSub hcl hvR hv)
  have hLvl0 : UnivMpzBoundLeBase.LkAlgLevelHeapInvLe H R :=
    ⟨hInv.1.1, hInv.1.2.1, hInv.1.2.2.2.1, hInv.1.2.2.2.2.1, hInv.1.2.2.2.2.2.1,
     hInv.1.2.2.2.2.2.2.1, hInv.1.2.2.2.2.2.2.2⟩
  have hLiveOfReach : ∀ p, HeapReach H (rcSupp R) p → LkLiveObjAtH H p := fun p hp =>
    (liveFootprint_reach hInv.1.2.1 hInv.1.2.2.2.2.2.2.2).2 p hp
  have hSem : Γc "lk_level_is_geq" [i64, i64, i64, i64] [i32] (rt, pool, u, v, ()) m
      (fun r _ =>
        r.1 = (if Core.ProofsLevelCanonicalBase.lkLevelIsGeqBool lu lv then 1#32 else 0#32) ∨
        r.1 = 2#32) (fun _ _ _ _ => False) :=
    hSemGeq (rt, pool, u, v, ()) m _ _
      ⟨H, H, R, fun _ => 0, lu, lv, ext, F, UnivMpzBoundLeLvlBase.lkTempStateLe_init hLvl0, hFr,
        hu, hv, huNb, hvNb, Or.inl (hLiveOfReach u huR), Or.inl (hLiveOfReach v hvR), hm,
        fun _ _ _ _ _ _ hres => hres⟩
  exact ⟨_, hConj hSafe hSem, fun _ _ h => h⟩

/-- **Compiled `lk_v2_ind_tc_infer` Observation Stepper (`v2Obs_indTcInfer_step`) — ZERO
`hSpecTriv`**: mirrors `v2Obs_indTcWhnf_step`, stepping `lk_v2_ind_tc_infer(st, e)` through
`V2IndObsTcFamily` (`sfTcAll7CicIn.2.1`), delivering `rE`, `rV`, `LiveExprIn H' r rE`,
`TrExprS env lkenv lps Δ rE rV`, AND `HasTypeCastB ... Δ.toVCtx eV rV` across ALL valuations `us`
in `okInd` simultaneously! -/
theorem v2Obs_indTcInfer_step {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget}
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
    (hWrapInf : Γc.Has "lk_v2_ind_tc_infer" (v2IndTcInferSpec Γc))
    (hSafeInf : Γc.Has "lk_v2_ind_tc_infer" (lkV2IndTcInferSpec rt pool))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext envData td lctxN rest F m)
    (hLctx : lctxOk H lctxN lh Δ)
    (hLive : LiveExprIn H e eE)
    (hReach : HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))) e)
    (hLc : lkExprLC eE) (hTr : TrExprS env lkenv lps Δ eE eV)
    (hInfPre : ∀ us, us.length = lps.length → okInd us →
      TcInferPreCastB InBound budSub env oc lkenv lps (fun i => us.getD i 0) Δ true eE) :
    v2Call1 Γc "lk_v2_ind_tc_infer" [i64, i64] i64 (st, e, ())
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
                HasTypeCastB InBound budSub env oc lps.length v Δ.toVCtx eV rV ∧
                ∃ u, InBound (u.eval v) ∧
                  HasTypeCastB InBound budSub env oc lps.length v Δ.toVCtx rV (.sort u))) m := by
  have hCal' := hCal
  obtain ⟨hMono, hAll, ⟨⟨us0, hus0L, hus0Ok⟩, hOkV, hTcAll⟩,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hCohAll, _, _, _, hAllocBr⟩ := hCal'
  have hConj : v2ObsEnvConj Γc := v2ObsEnvAll_to_conj hMono hAll
  have hSafe : Γc "lk_v2_ind_tc_infer" [i64, i64] [i64] (st, e, ()) m
      (fun r m' => ∃ tmpErr' H' ext' td',
        v2IndTcPost st rt pool envRaw stRaw lh ln r.1 tmpErr' H H' ext ext' envData td'
          lctxN rest F m' ∧
        (r.1 = 0#64 → tmpErr' ≠ 0#32) ∧
        (r.1 ≠ 0#64 → tmpErr' = 0#32 ∧ ∃ rE, LiveExprIn H' r.1 rE))
      (fun _ _ _ _ => False) :=
    hSafeInf (st, e, ()) m _ _
      ⟨envRaw, stRaw, lh, ln, tmpErr, H, ext, envData, td, lctxN, rest, eE, F,
       hPre, hLive, hReach,
       fun r te' H' ext' td' m' hp h0 hne => ⟨te', H', ext', td', hp, h0, hne⟩⟩
  let Rall := bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))
  have hfp : LiveFootprint H (HeapReach H (rcSupp Rall)) :=
    liveFootprint_reach hPre.2.2.2.2.2.2.2.2.1.1.2.1 hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.2.2
  have hReachAll : HeapReach H (rcSupp Rall) e :=
    heapReach_mono_roots (fun q hq => by simp only [Rall, rcSupp, bagAdd] at hq ⊢; omega) hReach
  have hSem : Γc "lk_v2_ind_tc_infer" [i64, i64] [i64] (st, e, ()) m
      (fun r m' => r.1 ≠ 0#64 →
        ∀ (H' : LkHeapMap) (rE : LkExpr), LkLiveHeapInv rt H' m' → LiveExprIn H' r.1 rE →
          lkExprLC rE ∧ ∃ rV, TrExprS env lkenv lps Δ rE rV ∧
            ∀ us, us.length = lps.length → okInd us →
              let v := fun i => us.getD i 0
              HasTypeCastB InBound budSub env oc lps.length v Δ.toVCtx eV rV ∧
              ∃ u, InBound (u.eval v) ∧
                HasTypeCastB InBound budSub env oc lps.length v Δ.toVCtx rV (.sort u))
      (fun _ _ _ _ => False) := by
    have hmCells : (cell (t := i32) (st + 164#64) tmpErr ⋆ cell64 (st + 16#64) envRaw ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
         td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw ⋆
         cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)) m := by
      have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm
    refine hWrapInf (st, e, ()) m _ _ (by
      dsimp only [v2IndTcInferSpec]
      refine v2Obs_tcExprWrap_build (P_res := fun r m' =>
        ∀ (H' : LkHeapMap) (rE : LkExpr), LkLiveHeapInv rt H' m' → LiveExprIn H' r rE →
          lkExprLC rE ∧ ∃ rV, TrExprS env lkenv lps Δ rE rV ∧
            ∀ us, us.length = lps.length → okInd us →
              let v := fun i => us.getD i 0
              HasTypeCastB InBound budSub env oc lps.length v Δ.toVCtx eV rV ∧
              ∃ u, InBound (u.eval v) ∧
                HasTypeCastB InBound budSub env oc lps.length v Δ.toVCtx rV (.sort u))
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
          Γc "lk_tc_infer" [i64, i64] [i64] (tc, e, ()) m1
            (fun (r, ()) m2 =>
              ∃ H_tc Fr, invH (fun j => i.1.getD j 0) tc H_tc Fr Δ lps 128 m2 ∧
                (r ≠ 0#64 → ∃ rE rV u, LiveExprIn H_tc r rE ∧ lkExprLC rE ∧
                  TrExprS env lkenv lps Δ rE rV ∧
                  HasTypeCastB InBound budSub env oc lps.length (fun j => i.1.getD j 0)
                    Δ.toVCtx eV rV ∧
                  InBound (u.eval (fun j => i.1.getD j 0)) ∧
                  HasTypeCastB InBound budSub env oc lps.length (fun j => i.1.getD j 0)
                    Δ.toVCtx rV (.sort u)))
            (fun _ _ _ _ => False) := fun i => by
        obtain ⟨Fr, hInv0⟩ := hInvUs i.1 i.2.1 i.2.2
        obtain ⟨hmE, hTc⟩ := hTcAll i.1 i.2.1 i.2.2
        have hInf := (hTc tc).1.2.1 (X := fun _ _ _ _ => False) (Nat.le_refl 128) hOkV hInv0 hfp
          hReachAll hLive hLc (hInfPre i.1 i.2.1 i.2.2)
        refine hMono _ _ _ _ _ _ _ _ ?_ hInf
        rintro ⟨r, ⟨⟩⟩ m2 ⟨H_tc, _, hInv2, hrOk⟩
        refine ⟨H_tc, Fr, hInv2, fun hrNe => ?_⟩
        obtain ⟨_, rE, e', rV, u, hrL, hrLc, _, _, htrE', hrTr, hTy', hBu, hrS⟩ := hrOk hrNe
        have hEqE := hmE.metaCast.tr_defeq (p := 0#64) trivial (VLCtxDefEqCastB.refl Δ) htrE' hTr
          ((hCohAll i.1 i.2.1 i.2.2 Δ eE).top e' eV htrE' hTr) hTy'
        exact ⟨rE, rV, u, hrL, hrLc, hrTr, IsDefEqCastB.trans (.symm hEqE) hEqE, hBu, hrS⟩
      refine ⟨_, hAll (ι := ι) hEach, fun ⟨r, ⟨⟩⟩ m2 hall => ?_⟩
      obtain ⟨H_tc0, Fr0, hInv20, hOk0⟩ := hall ⟨us0, hus0L, hus0Ok⟩
      obtain ⟨te, R2, hmTe, hFree⟩ := hFreeOf r m2 13#32 ⟨us0, H_tc0, Fr0, hus0L, hus0Ok, hInv20⟩
      refine ⟨te, R2, hmTe, v2Call_mono hFree fun _ m3 ⟨hBad, hPres⟩ =>
        ⟨hBad, fun hGood H' rE hLh' hrL' => ?_⟩⟩
      have hrNe : r ≠ 0#64 := fun h => hGood (Or.inl h)
      obtain ⟨rE0, rV0, _, hrL0, hrLc0, hrTr0, _, _, _⟩ := hOk0 hrNe
      have hEqE : rE = rE0 := hPres hGood us0 _ _ hus0L hus0Ok hInv20 rE0 hrL0 H' rE hLh' hrL'
      subst hEqE
      refine ⟨hrLc0, rV0, hrTr0, fun us hlen hok => ?_⟩
      obtain ⟨H_tcI, FrI, hInv2I, hOkI⟩ := hall ⟨us, hlen, hok⟩
      obtain ⟨rEI, rVI, uI, hrLI, _, hrTrI, hTyI, hBuI, hrSI⟩ := hOkI hrNe
      have hEqI : rE = rEI := hPres hGood us _ _ hlen hok hInv2I rEI hrLI H' rE hLh' hrL'
      subst hEqI
      obtain ⟨hmE, _⟩ := hTcAll us hlen hok
      have hDeq := hmE.metaCast.tr_defeq (p := 0#64) trivial (VLCtxDefEqCastB.refl Δ) hrTrI hrTr0
        ((hCohAll us hlen hok Δ rE).top rVI rV0 hrTrI hrTr0) hrSI
      exact ⟨IsDefEqCastB.defeq hBuI hDeq hTyI,
        uI, hBuI, IsDefEqCastB.trans (.symm hDeq) hDeq⟩)
  refine ⟨_, hConj hSafe hSem, fun ⟨r, ⟨⟩⟩ m' ⟨⟨te', H', ext', td', hp, h0, hne⟩, hsem⟩ =>
    ⟨te', H', ext', td', hp, h0, fun hrNe => ?_⟩⟩
  obtain ⟨hte0, rE, hrL⟩ := hne hrNe
  have hPre' := v2Obs_tcPost_to_tcPre hPre.1 hPre.2.1 hPre.2.2.1 hp
  have hLh' : LkLiveHeapInv rt H' m' :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hPre'.2.2.2.2.2.2.2.2.2.2.2)
      hPre'.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  obtain ⟨hLc', rV, hTr', hTy'⟩ := hsem hrNe H' rE hLh' hrL
  exact ⟨hte0, rE, rV, hrL, hLc', hTr', hTy'⟩

end

#assert_std3 v2Obs_lkLevelIsGeq_to_vLevel
#assert_std3 v2Obs_lkExprHasOcc
#assert_std3 v2Obs_lkMkAppN
#assert_std3 v2Obs_lkMkAppN_append
#assert_std3 v2Obs_trExprS_mkAppN
#assert_std3 v2Obs_lkLevelsToVLevels_params
#assert_std3 V2IndObsLCtxNoIndOcc
#assert_std3 v2Obs_hasIndOcc_of_noOcc
#assert_std3 v2Obs_eqv_const_inv
#assert_std3 v2Obs_eqv_fvar_inv
#assert_std3 v2Obs_parseValidIndApp_of_apps
#assert_std3 v2Obs_isPosField_of_noOcc
#assert_std3 v2Obs_isPosField_of_recTele
#assert_std3 V2IndObsCanonHooksOk
#assert_std3 v2Obs_canonHooksOk_of_noShadow
#assert_std3 V2IndObsCtorFieldsWFCastB
#assert_std3 v2Obs_ctorFieldsWFCastB_append
#assert_std3 v2Obs_ctorFieldsWFCastB_to_wfb
#assert_std3 v2Stage3CheckOkCastB
#assert_std3 v2Stage3CheckOkCastB_to_checkOk
#assert_std3 V2IndObsPosHelperCallees
#assert_std3 v2Obs_hasOcc_walk
#assert_std3 v2Obs_twoZoneExt_level_is_geq
#assert_std3 v2Obs_indTcInfer_step

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage3Base
