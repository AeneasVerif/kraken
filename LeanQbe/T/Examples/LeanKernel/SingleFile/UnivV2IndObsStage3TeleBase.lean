/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage3Walk
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` Stage-3 Single-Constructor Telescope Walk
(`SingleFile/UnivV2IndObsStage3TeleBase`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`,
`0` `maxHeartbeats`, `0` new `structure`/`inductive`/`class`/`abbrev .*Hyp`) constructive
compiled observation walk of ONE constructor through `v2IndCtorOnFresh` -> `v2IndCtorTeleLoop` ->
`v2IndCtorAfterTele` inside **Stage 3 (`lk_v2_ind_check_ctors`)** (`ZERO hSpecTriv`, `ZERO`
assumed single-constructor wrappers!):

1. **`v2Obs_indTcEnsureSort_hasTy_step`**:
   - Conjoins `lkV2IndTcEnsureSortSpec`, `v2IndTcEnsureSortSpec`, and `MR 123`
     `sfTcAll7CicIn.1.2.2.2.2.1` across all valuations `us ∈ okInd`, producing BOTH the live
     `.sort uE` level AND `HasTypeCastB ... Δ.toVCtx x' (.sort u')`.
2. **`v2Obs_ctorAfterTele_walk`**:
   - Steps `v2IndCtorAfterTele`: verifies `nparams ≤ i`, walks `v2Obs_validApp_walk` to recover
     `curE = v2Obs_lkMkAppN (.const indNm (lps.map .param)) (parFids.map .fvar ++ idxEs)`,
     decodes `VExpr.apps (.const vIt0.name vd0.indLvls) (VExpr.bvars params.length fields.length ++
     idxVs)` via `v2Obs_trExprS_mkAppN_inv`, restores `lctx` to `sh/sn`, and assembles
     `V2IndObsCtorChecked`.
3. **`v2Obs_ctorTeleLoop_walk` & `v2Obs_ctorOnFresh_walk`**:
   - Walks parameter peeling (`i < nparams`), field checking (`i ≥ nparams`: `infer`,
     `ensure_sort`, `v2Obs_ctorFieldUniv_walk`, `check_positivity`, `mk_local_for`,
     `instantiate1`), and `v2IndCtorOnFresh` (`seen_ctors[seen_n] = cnm`, `check_structural`,
     `has_loose_bvars`, `check_no_mvar_fvar`, `v2Obs_indTcCheck_step`, `sh/sn` save).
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
    throwError "architecture-specific import leaked into UnivV2IndObsStage3TeleBase: {arch}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage3TeleBase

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
open TypeChecker.EngineProofs TypeChecker.LocalCtxProofs
open Kernel SimpleInductV2 Wp
open FullWpCanon FullWpL1Env2 FullWpL2Api FullWpL3Plain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivAddDeclIndWpBase
open UnivTcCicEnvWpBase (liveCtor_sep VLCtx.FVarsNodup
  liveNameIn_to_lkNameMemAt lkNameMemAt_det_of_wf)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcCicUnifiedWpExprEq (lkExprEqvHeapSpec)
open UnivTcDefEqDeltaWpBase (LiveFootprint liveFootprint_reach)
open UnivTcDefEqStructWpBase (vLCtxFreshFVar trExprS_open_fvar lc_of_open_fvar)
open UnivTcTotalTermBase (LiveLctxChainMemSafe LiveLctxEntryMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcFullCicBase (lkExprLC LkExprLevelsBound)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundChecks
open UnivV2SimpleIndSoundCtors UnivV2SimpleIndSoundTop
open UnivV2SimpleIndExtractTop
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeState
open UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeStOps
open UnivV2SimpleIndSafeL1 (lkLctxGetTypeSpec)
open UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeChecks1
open UnivV2SimpleIndSafeCheckCtorsBase
open UnivV2SimpleIndSafeRecBase
open UnivV2SimpleIndSafeTop
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1
open UnivV2IndObsStage1Loop UnivV2IndObsStage1Walk UnivV2IndObsStage12
open UnivV2IndObsStage3Base UnivV2IndObsStage3Pos UnivV2IndObsStage3Walk

/-! ## 1. Pure Predicates & De Bruijn / `VLCtx` Lemmas -/

public section

/-- Pure-`Prop` parameter-domain syntactic alignment predicate for Stage 3:
every constructor `c ∈ lkIt.ctors` translating to `t0V` starts with `VExpr.foralls params restV`.
-/
@[expose] def V2IndObsCtorParamAlign (env : Spec.VEnv) (lkenv : LkEnv) (lps : List LkName)
    (lkIt : LkInductiveType) (params indices : List VExpr) (resLvl : VLevel)
    (isKB hasLEB : Bool) : Prop :=
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
  let vd0 : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt0], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  let envInd := vd0.addIndTypes env
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  ∀ (c : LkConstructor), c ∈ lkIt.ctors →
    ∀ (t0V : VExpr), TrExprS envInd lkenvTmp lps .empty c.type t0V →
      ∃ restV, t0V = VExpr.foralls params restV

/-- Pure-`Prop` Stage-3 semantic-only extraction witness for a single constructor `lkC` walked
through `v2IndCtorOnFresh` -> `v2IndCtorTeleLoop` -> `v2IndCtorAfterTele`. -/
@[expose] def V2IndObsCtorChecked (InBound : Nat → Prop) (budSub : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (lps : List LkName) (lkIt : LkInductiveType)
    (params indices : List VExpr) (resLvl : VLevel) (okInd : List Nat → Prop)
    (isRecB isImpredB isKB hasProjsB hasLEB : Bool)
    (lkC : LkConstructor) (vC : VInductCtor) : Prop :=
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
  let vd0 : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt0], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  let envInd := vd0.addIndTypes env
  let budInd := addIndTypesBudget budSub vd0 okInd
  vC.name = lkNameToVName lkC.name ∧
  (isKB = true → vC.fields = []) ∧
  (isRecB = false → ∀ f ∈ vC.fields, vd0.hasIndOcc f = false) ∧
  (∀ idx ∈ vC.indices, vd0.hasIndOcc idx = false) ∧
  vC.indices.length = indices.length ∧
  (∀ i < vC.fields.length,
    isImpredB = false →
      (vC.fieldSorts.getD i .zero).LE resLvl ∨
      (hasLEB = false ∧ hasProjsB = false ∧ resLvl.IsZero)) ∧
  (∀ us, us.length = lps.length → okInd us →
    let v := fun i => us.getD i 0
    V2IndObsCtorFieldsWFCastB InBound budInd vd0 envInd oc v 0 params.reverse
      vC.fields vC.fieldSorts ∧
    ∃ A, HasTypeCastB InBound budInd envInd oc lps.length v
      (vC.fields.reverse ++ params.reverse)
      (VExpr.apps (.const vIt0.name vd0.indLvls)
        (VExpr.bvars params.length vC.fields.length ++ vC.indices)) A) ∧
  TrExprS envInd lkenv lps .empty lkC.type (vd0.ctorTypeExpr vIt0 vC) ∧
  (params.length ≤ v2ForallArity lkC.type ∧ v2ForallArity lkC.type ≤ params.length + 64)

end

/-- Append law for `VExpr.foralls`. -/
public theorem v2Obs_foralls_append (xs ys : List VExpr) (body : VExpr) :
    VExpr.foralls (xs ++ ys) body = VExpr.foralls xs (VExpr.foralls ys body) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [VExpr.foralls]

private theorem v2Obs_bvars_getElem (n off k : Nat) (hk : k < n) :
    (VExpr.bvars n off)[k]'(by rw [VExpr.bvars_length]; exact hk) = .bvar (off + (n - 1 - k)) := by
  induction n generalizing k with
  | zero => exact absurd hk (Nat.not_lt_zero _)
  | succ n ih =>
    cases k with
    | zero => simp [VExpr.bvars]
    | succ j =>
      have hj : j < n := Nat.lt_of_succ_lt_succ hk
      simp only [VExpr.bvars, List.getElem_cons_succ, ih j hj]
      congr 1; omega

/-- Pushing a distinct `.vlam` binder shifts existing `VLCtx.lookupFVar` indices by `+1`. -/
public theorem v2Obs_vLCtxLookupFVar_pushLam_ne {Δ : VLCtx} {fid nm : LkName} {ty : VExpr}
    {k : Nat} (hne : fid ≠ nm) (h : Δ.lookupFVar nm = some (.bvar k)) :
    (Δ.pushLam (some fid) ty).lookupFVar nm = some (.bvar (k + 1)) := by
  have hbeq : (fid == nm) = false := beq_eq_false_iff_ne.mpr hne
  simp only [VLCtx.lookupFVar, VLCtx.pushLam, vLCtxLookupFVar, hbeq, Bool.false_eq_true, ↓reduceIte]
  rw [VLCtx.lookupFVar] at h; rw [h]; rfl

/-- Parameter fvar IDs mapped to distinct bvar indices in `Δ` are `Nodup`. -/
public theorem v2Obs_parFids_nodup {Δ : VLCtx} {parFids : List LkName} {P : Nat}
    (hlen : parFids.length = P)
    (hLu : ∀ k (_hk : k < P) (hkf : k < parFids.length),
      Δ.lookupFVar (parFids[k]'hkf) = some (.bvar (P - 1 - k))) :
    parFids.Nodup := by
  change List.Pairwise (· ≠ ·) parFids
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij heq
  have h1 := hLu i (by omega) hi
  have h2 := hLu j (by omega) hj
  rw [heq, h2] at h1
  injection h1 with hb; injection hb with hbv; omega

/-- Every `.vlam`-only `VLCtx` satisfies `V2IndObsLCtxNoIndOcc`. -/
public theorem v2Obs_lctxNoIndOcc_of_allLam {decl : VInductDecl} {Δ : VLCtx}
    (hlam : ∀ entry ∈ Δ.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False) :
    V2IndObsLCtxNoIndOcc decl Δ := by
  intro entry he
  have h := hlam entry he
  cases hd : entry.2 with
  | vlam _ => trivial
  | vlet _ _ => rw [hd] at h; exact False.elim h

/-- A fresh fvar ID in `Δ` is distinct from every bound fvar ID in `Δ`. -/
public theorem v2Obs_fresh_ne_of_lookup {Δ : VLCtx} {fid nm : LkName} {v : VExpr}
    (hf : vLCtxFreshFVar Δ fid) (hlu : Δ.lookupFVar nm = some v) : fid ≠ nm := by
  intro heq; subst heq
  have hnone : ∀ (es : List (Option LkName × VLocalDecl)),
      (∀ entry ∈ es, entry.1 ≠ some fid) → vLCtxLookupFVar es fid = none := by
    intro es; induction es with
    | nil => intro _; rfl
    | cons e rest ih =>
      intro hall
      have hne := hall e List.mem_cons_self
      have hrest := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      rcases e with ⟨onm, decl⟩
      cases onm with
      | none => cases decl <;> simp [vLCtxLookupFVar, hrest]
      | some x =>
        have hne' : x ≠ fid := fun h => hne (congrArg some h)
        have hbeq : (x == fid) = false := beq_eq_false_iff_ne.mpr hne'
        cases decl <;> simp [vLCtxLookupFVar, hbeq, hrest]
  have h0 : Δ.lookupFVar fid = none := hnone Δ.entries hf
  rw [h0] at hlu; cases hlu

/-- Right-append lookup law for `List.getD`. -/
public theorem v2Obs_getD_append_right {α : Type} (xs : List α) (a d : α) (i : Nat)
    (hi : i < (xs ++ [a]).length) :
    (xs ++ [a]).getD i d = if i < xs.length then xs.getD i d else a := by
  by_cases hlt : i < xs.length
  · rw [ite_eq_left hlt]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
  · rw [ite_eq_right hlt]
    have heq : i = xs.length := by simp at hi; omega
    subst heq
    simp [List.getD_eq_getElem?_getD]

/-! ## 2. `lk_v2_ind_tc_ensure_sort` with `HasTypeCastB` Extraction -/

public section

/-- Conjoin `lk_v2_ind_tc_ensure_sort` (`MR 159` `lkV2IndTcEnsureSortSpec` + `MR 130`
`v2IndTcEnsureSortSpec` + `MR 123` `sfTcAll7CicIn.1.2.2.2.2.1`) across ALL valuations `us ∈ okInd`,
producing BOTH the live `.sort uE` level AND `HasTypeCastB ... Δ.toVCtx x' (.sort u')`! -/
theorem v2Obs_indTcEnsureSort_hasTy_step {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st envRaw stRaw lh ln dty : BitVec 64} {tmpErr : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {lps : List LkName} {Δ : VLCtx}
    {dtyE : LkExpr} {xV dtyV : VExpr}
    {okInd : List Nat → Prop} {okV : List LkName → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {lctxOk : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop}
    {F : Mem 64 → Prop} {m : Mem 64} {Γc : Env}
    (hCal : V2IndObsStage1Callees InBound budSub env oc lkenv rt pool lps okInd okV invH lctxOk Γc)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext envData td lctxN rest F m)
    (hLctx : lctxOk H lctxN lh Δ)
    (hLive : LiveExprIn H dty dtyE)
    (hReach : HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))) dty)
    (hLc : lkExprLC dtyE) (hTr : TrExprS env lkenv lps Δ dtyE dtyV)
    (hTyped : ∀ us, us.length = lps.length → okInd us →
      let v := fun i => us.getD i 0
      HasTypeCastB InBound budSub env oc lps.length v Δ.toVCtx xV dtyV ∧
      ∃ w, InBound (w.eval v) ∧
        HasTypeCastB InBound budSub env oc lps.length v Δ.toVCtx dtyV (.sort w)) :
    v2Call1 Γc "lk_v2_ind_tc_ensure_sort" [i64, i64] i64 (st, dty, ())
      (fun se m' =>
        ∃ tmpErr' H' ext' td',
          v2IndTcPost st rt pool envRaw stRaw lh ln se tmpErr' H H' ext ext' envData td'
            lctxN rest F m' ∧
          (se = 0#64 → tmpErr' ≠ 0#32) ∧
          (se ≠ 0#64 → tmpErr' = 0#32 ∧
            ∃ (uE : LkLevel) (uF : VLevel),
              LiveExprIn H' se (.sort uE) ∧ lkLevelToVLevel lps uE = some uF ∧
              uF.WF lps.length ∧
              ∀ us, us.length = lps.length → okInd us →
                let v := fun i => us.getD i 0
                InBound (uF.eval v) ∧
                HasTypeCastB InBound budSub env oc lps.length v Δ.toVCtx xV (.sort uF))) m := by
  have hCal' := hCal
  obtain ⟨hMono, hAll, ⟨⟨us0, hus0L, hus0Ok⟩, hOkV, hTcAll⟩,
    _, _, _, _, _, _, _, _, _, _, _, _, hWrapES, hSafeES, _, _, _, _, _, _, _, _, _,
    hCohAll, _, _, _, hAllocBr⟩ := hCal'
  have hConj : v2ObsEnvConj Γc := v2ObsEnvAll_to_conj hMono hAll
  have hSafe : Γc "lk_v2_ind_tc_ensure_sort" [i64, i64] [i64] (st, dty, ()) m
      (fun r m' => ∃ tmpErr' H' ext' td',
        v2IndTcPost st rt pool envRaw stRaw lh ln r.1 tmpErr' H H' ext ext' envData td'
          lctxN rest F m' ∧
        (r.1 = 0#64 → tmpErr' ≠ 0#32) ∧
        (r.1 ≠ 0#64 → tmpErr' = 0#32 ∧ ∃ uE, LiveExprIn H' r.1 (.sort uE)))
      (fun _ _ _ _ => False) :=
    hSafeES (st, dty, ()) m _ _
      ⟨envRaw, stRaw, lh, ln, tmpErr, H, ext, envData, td, lctxN, rest, dtyE, F,
       hPre, hLive, hReach,
       fun r te' H' ext' td' m' hp h0 hne => ⟨te', H', ext', td', hp, h0, hne⟩⟩
  let Rall := bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))
  have hfp : LiveFootprint H (HeapReach H (rcSupp Rall)) :=
    liveFootprint_reach hPre.2.2.2.2.2.2.2.2.1.1.2.1 hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.2.2
  have hReachAll : HeapReach H (rcSupp Rall) dty :=
    heapReach_mono_roots (fun q hq => by simp only [Rall, rcSupp, bagAdd] at hq ⊢; omega) hReach
  have hSem : Γc "lk_v2_ind_tc_ensure_sort" [i64, i64] [i64] (st, dty, ()) m
      (fun r m' => r.1 ≠ 0#64 →
        ∀ (H' : LkHeapMap) (uE : LkLevel), LkLiveHeapInv rt H' m' → LiveExprIn H' r.1 (.sort uE) →
          ∃ uF : VLevel, lkLevelToVLevel lps uE = some uF ∧ uF.WF lps.length ∧
            ∀ us, us.length = lps.length → okInd us →
              let v := fun i => us.getD i 0
              InBound (uF.eval v) ∧
              HasTypeCastB InBound budSub env oc lps.length v Δ.toVCtx xV (.sort uF))
      (fun _ _ _ _ => False) := by
    have hmCells : (cell (t := i32) (st + 164#64) tmpErr ⋆ cell64 (st + 16#64) envRaw ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
         td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw ⋆
         cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)) m := by
      have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm
    refine hWrapES (st, dty, ()) m _ _ (by
      dsimp only [v2IndTcEnsureSortSpec]
      refine v2Obs_tcExprWrap_build (P_res := fun r m' =>
        ∀ (H' : LkHeapMap) (uE : LkLevel), LkLiveHeapInv rt H' m' → LiveExprIn H' r (.sort uE) →
          ∃ uF : VLevel, lkLevelToVLevel lps uE = some uF ∧ uF.WF lps.length ∧
            ∀ us, us.length = lps.length → okInd us →
              let v := fun i => us.getD i 0
              InBound (uF.eval v) ∧
              HasTypeCastB InBound budSub env oc lps.length v Δ.toVCtx xV (.sort uF))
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
          Γc "lk_tc_ensure_sort" [i64, i64, i64] [i64] (tc, dty, dty, ()) m1
            (fun (r, ()) m2 =>
              ∃ H_tc Fr, invH (fun j => i.1.getD j 0) tc H_tc Fr Δ lps 128 m2 ∧
                (r ≠ 0#64 → ∃ uE uF, uF.WF lps.length ∧ LiveExprIn H_tc r (.sort uE) ∧
                  lkLevelToVLevel lps uE = some uF ∧
                  InBound (uF.eval (fun j => i.1.getD j 0)) ∧
                  HasTypeCastB InBound budSub env oc lps.length (fun j => i.1.getD j 0)
                    Δ.toVCtx xV (.sort uF)))
            (fun _ _ _ _ => False) := fun i => by
        obtain ⟨Fr, hInv0⟩ := hInvUs i.1 i.2.1 i.2.2
        obtain ⟨_, hTc⟩ := hTcAll i.1 i.2.1 i.2.2
        obtain ⟨hxTy, w, hBw, hdTy⟩ := hTyped i.1 i.2.1 i.2.2
        have hES := ((hTc tc).1.2.2.2.2.1 (X := fun _ _ _ _ => False) (Nat.le_refl 128) hOkV hInv0
          hfp hReachAll (Or.inr hReachAll) ⟨dtyE, hLive, hLc, hCohAll i.1 i.2.1 i.2.2 Δ dtyE, hTr⟩
          hBw hxTy hdTy).2
        refine hMono _ _ _ _ _ _ _ _ ?_ hES
        rintro ⟨r, ⟨⟩⟩ m2 ⟨H_tc, _, hInv2, hrOk⟩
        refine ⟨H_tc, Fr, hInv2, fun hrNe => ?_⟩
        obtain ⟨_, uE, uF, hwf, hL, htr, hBu, hxS⟩ := hrOk hrNe
        exact ⟨uE, uF, hwf, hL, htr, hBu, hxS⟩
      refine ⟨_, hAll (ι := ι) hEach, fun ⟨r, ⟨⟩⟩ m2 hall => ?_⟩
      obtain ⟨H_tc0, Fr0, hInv20, hOk0⟩ := hall ⟨us0, hus0L, hus0Ok⟩
      obtain ⟨te, R2, hmTe, hFree⟩ := hFreeOf r m2 7#32 ⟨us0, H_tc0, Fr0, hus0L, hus0Ok, hInv20⟩
      refine ⟨te, R2, hmTe, v2Call_mono hFree fun _ m3 ⟨hBad, hPres⟩ =>
        ⟨hBad, fun hGood H' uE hLh' hrL' => ?_⟩⟩
      have hrNe : r ≠ 0#64 := fun h => hGood (Or.inl h)
      obtain ⟨uE0, uF0, hwf0, hL0, htr0, _, _⟩ := hOk0 hrNe
      have hEq0 : LkExpr.sort uE = LkExpr.sort uE0 :=
        hPres hGood us0 _ _ hus0L hus0Ok hInv20 (.sort uE0) hL0 H' (.sort uE) hLh' hrL'
      injection hEq0 with huEq; subst huEq
      refine ⟨uF0, htr0, hwf0, fun us hlen hok => ?_⟩
      obtain ⟨H_tcI, FrI, hInv2I, hOkI⟩ := hall ⟨us, hlen, hok⟩
      obtain ⟨uEI, uFI, _, hLI, htrI, hBuI, hxSI⟩ := hOkI hrNe
      have hEqI : LkExpr.sort uE = LkExpr.sort uEI :=
        hPres hGood us _ _ hlen hok hInv2I (.sort uEI) hLI H' (.sort uE) hLh' hrL'
      injection hEqI with huEqI; subst huEqI
      rw [htr0] at htrI; injection htrI with hF; subst hF
      exact ⟨hBuI, hxSI⟩)
  refine ⟨_, hConj hSafe hSem, fun ⟨r, ⟨⟩⟩ m' ⟨⟨te', H', ext', td', hp, h0, hne⟩, hsem⟩ =>
    ⟨te', H', ext', td', hp, h0, fun hrNe => ?_⟩⟩
  obtain ⟨hte0, uE, hrL⟩ := hne hrNe
  have hPre' := v2Obs_tcPost_to_tcPre hPre.1 hPre.2.1 hPre.2.2.1 hp
  have hLh' : LkLiveHeapInv rt H' m' :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hPre'.2.2.2.2.2.2.2.2.2.2.2)
      hPre'.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  obtain ⟨uF, htrF, hwfF, hAllF⟩ := hsem hrNe H' uE hLh' hrL
  exact ⟨hte0, uE, uF, hrL, htrF, hwfF, hAllF⟩

end

/-! ## 3. Post-Telescope Return-App Walk (`v2IndCtorAfterTele`) -/

/-- Preserve `V2IndObsEnvTableAligned` across any two `v2IndTcPre` states related by
`LkHeapLeOn` on `envData.bag`. -/
public theorem v2Obs_al_of_tcPre {st rt pool envRaw stRaw lh1 lh2 ln1 ln2 : BitVec 64}
    {te1 te2 : BitVec 32} {H1 H2 : LkHeapMap} {ext1 ext2 : AllocMap}
    {envData : LkDecodeEnvData} {td1 td2 : LkDecodeTcStateData}
    {lctxN1 lctxN2 : List (BitVec 64)} {R1 R2 : Bag} {F1 F2 : Mem 64 → Prop}
    {m1 m2 : Mem 64} {lkenv : LkEnv}
    (hP1 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H1 ext1 envData td1 lctxN1 R1 F1 m1)
    (hP2 : v2IndTcPre st rt pool envRaw stRaw lh2 ln2 te2 H2 ext2 envData td2 lctxN2 R2 F2 m2)
    (hle : LkHeapLeOn (HeapReach H1 (rcSupp envData.bag)) H1 H2)
    (hAl : V2IndObsEnvTableAligned m1 envData lkenv) :
    V2IndObsEnvTableAligned m2 envData lkenv := by
  have hSw : ∀ (a b c : Bag), bagAdd a (bagAdd b c) = bagAdd b (bagAdd a c) := fun a b c => by
    funext q; simp only [bagAdd]; omega
  exact v2Obs_envTableAligned_of_leOn hP1.2.2.2.1 hle
    (hSw _ _ _ ▸ hP1.2.2.2.2.2.2.2.2.1) (hSw _ _ _ ▸ hP2.2.2.2.2.2.2.2.2.1)
    (by have hm := hP1.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm; fperm hm)
    (by have hm := hP2.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm; fperm hm) hAl

/-- Error-exit stepper for `v2IndCtorAfterTele`: decrements `cur`, restores `lctx` to `sh/sn`,
and fetches the tail constructor list pointer `tlP`, handing back full restored `v2IndTcPre`. -/
public theorem v2Obs_ctorAfterTele_err {Γc : Env}
    {st rt pool envRaw stRaw lh ln sh sn lparams nparams indName origTy ctors ic ngPfx ngCur
      nindices rl rn cur i cs c0P tlP : BitVec 64}
    {te isImp hasPrj hasLE rc0 : BitVec 32}
    {par ta seen lctxN lctxNSav : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {rest : Bag} {F : Mem 64 → Prop}
    {m : Mem 64} {onNext : BitVec 64 → BitVec 32 → Mem 64 → Prop}
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hRcNe : rc0 ≠ 0#32)
    (hSavLctx : LiveLctxChainMemSafe H lctxNSav sh)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngCur nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m)
    (hCsCons : LkTwoZoneCtor H LkPersistMap.empty cs 1 [c0P, tlP] [])
    (hCsR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest))) cs)
    (hOnErr : ∀ (H2 : LkHeapMap) (m2 : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))) H H2 →
      v2IndTcPre st rt pool envRaw stRaw sh sn te H2 ext envData td lctxNSav
        (bagAdd (v2BagOfOptPtr ngPfx) rest)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngCur nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m2 →
      onNext tlP rc0 m2) :
    v2IndCtorAfterTele Γc st rt sh sn
      (fun rc2 => v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl => onNext tl rc2)
      cur i rc0 m := by
  let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let Fext := v2IndPosExtraMem st pool nparams indName ic ngPfx ngCur nindices par ta
    (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)
  unfold v2IndCtorAfterTele; dsimp only
  rw [ite_eq_right hRcNe, ite_eq_right hRcNe]
  have hAfterDec : ∀ (H1 : LkHeapMap) (m1 : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H1 →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H1 ext envData td lctxN
        (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)) Fext m1 →
      v2Rd64 (st + 168#64) (fun oldH =>
        v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
          (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ =>
            v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl =>
              onNext tl rc0)))) m1 := by
    intro H1 m1 hle1 hPre1
    have hm1 := hPre1.2.2.2.2.2.2.2.2.2.2.2
    have hLhNe : lh ≠ 0#64 := (v2_pos_lctx_live_info hPre1.2.2.2.2.2.2.2.1).1
    have hmSp : (cell64 (st + 168#64) lh ⋆ cell64 (st + 176#64) ln ⋆
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
         td.mem (H1, ext) stRaw rt pool envRaw ⋆ envData.mem (H1, ext) envRaw ⋆
         cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
         cell64 (st + 184#64) pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ Fext)) m1 := by
      unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm1
      rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
        show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
        show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hm1; fperm hm1
    refine ⟨lh, _, by fperm hmSp, ⟨lh, _, by fperm hmSp, fun m1a hm1a => ?_⟩⟩
    have hm1a' : (cell64 (st + 176#64) ln ⋆
        (cell64 (st + 168#64) sh ⋆ LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
         td.mem (H1, ext) stRaw rt pool envRaw ⋆ envData.mem (H1, ext) envRaw ⋆
         cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
         cell64 (st + 184#64) pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ Fext)) m1a := by fperm hm1a
    refine ⟨ln, _, hm1a', fun m1b hm1b => ?_⟩
    have hInvD : v2HeapInv H1 (rcAdd1 (bagAdd td.bag (bagAdd envData.bag Rkeep)) lh) := by
      have hEq : rcAdd1 (bagAdd td.bag (bagAdd envData.bag Rkeep)) lh =
          bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) Rkeep)) := by
        funext q; simp only [Rkeep, rcAdd1, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLhNe]
        simp only [bagSingle]; split <;> omega
      exact hEq ▸ hPre1.2.2.2.2.2.2.2.2.1
    have hSp1b := v2_cc_split_upd (lh2 := sh) (ln2 := sn) (e2 := te) (ng2 := ngCur)
      (ta2 := ta) (seen2 := seen) rfl rfl hPre1.2.2.2.2.2.2.2.2.2.1
    have hFr1b : LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw sh sn te H1 ext
        envData td Fext) :=
      fun q c hq mx hmx => v2ExtFramed_of_split (H := H1) (rt := rt) (pool := pool)
        hSp1b q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx)
    have hm1bTz : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        v2IndTcSliceMem st rt pool envRaw stRaw sh sn te H1 ext envData td Fext) m1b := by
      unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem
      rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
        show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
        show (168#64 : BitVec 64) + 16#64 = 184#64 by decide]; fperm hm1b
    refine ⟨_, hDec (rt, lh, ()) m1b _ _ (v2HeapInv_dec hFr1b hInvD hm1bTz
      fun _ H2 m2 hle12 _ hInv2 hm2 => ?_), fun _ _ h => h⟩
    have hle12_k : LkHeapLeOn (HeapReach H1 (rcSupp Rkeep)) H1 H2 :=
      hle12.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
    have hle02 : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H2 :=
      LkHeapLeOn.trans hle1 (hle12_k.anti fun p hp =>
        heapReach_mono_leOn_sub (heapClosed_reach H _) hle1 (fun _ hq => TwoZoneReach.root hq) p hp)
    have hPre2 : v2IndTcPre st rt pool envRaw stRaw sh sn te H2 ext envData td lctxNSav
        (bagAdd (v2BagOfOptPtr ngPfx) rest) Fext m2 := by
      have hSav2 : LiveLctxChainMemSafe H2 lctxNSav sh := by
        cases hSavLctx with
        | nil => exact .nil
        | cons hnin hc hEnt hRest =>
          exact liveLctxChainMemSafe_mono_on hle02 (heapClosed_reach H _)
            (TwoZoneReach.root (by
              simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
              simp only [bagSingle, ↓reduceIte]; omega)) (.cons hnin hc hEnt hRest)
      have hEnv2 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hPre1.2.2.2.1
        (lkDecodePreservesOn_of_heapLeOn
          (hle12.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) fun _ _ _ h => h)
        hInv2.1.1
      have hTc2 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hPre1.2.2.2.2.1
        (lkDecodePreservesOn_of_heapLeOn
          (hle12.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) fun _ _ _ h => h)
      have hAr2 := v2_pos_envRecArityOk_mono (R := bagEmpty) hPre1.2.2.2.1 hPre1.2.2.2.2.2.1
        hInv2.1.1 (hle12.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega) hp)
      have hm2' : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
          v2IndTcSliceMem st rt pool envRaw stRaw sh sn te H2 ext envData td Fext) m2 := by
        have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H1) (HB := H2))
          (by unfold v2IndTcSliceMem at hm2; fperm hm2)
        have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H1) (HB := H2)) (by fperm h1)
        unfold v2IndTcSliceMem; fperm h2
      exact ⟨hPre1.1, hPre1.2.1, hPre1.2.2.1, hEnv2, hTc2, hAr2, hPre1.2.2.2.2.2.2.1, hSav2,
        hInv2, hSp1b,
        fun q c hq mx hmx => v2ExtFramed_of_split (H := H2) (rt := rt) (pool := pool)
          hSp1b q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm2'⟩
    have hLh2 : LkLiveHeapInv rt H2 m2 :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hm2) hInv2.1.2.2.2.2.2.1
    have hCs2 := lkTwoZoneCtor_monoOn hle02.to_lkHeapMonoOn hCsR hCsCons
    have ⟨_, _, _, hGetTl2⟩ := v2_ctor_obj_cell64 (rt := rt) hCs2 (k := 1) (by simp) (by simp)
    exact v2Obs_call1_of_has hGet (hGetTl2 (by decide) m2 hLh2 _ _ (hOnErr H2 m2 hle02 hPre2))
  by_cases hcur0 : cur = 0#64
  · rw [ite_eq_right (Classical.not_not.mpr hcur0)]
    have hPre' :
        v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN Rkeep Fext m := by
      have hBag : bagAdd (v2BagOfOptPtr cur) Rkeep = Rkeep := by
        funext q; simp only [hcur0, v2BagOfOptPtr, ↓reduceIte, bagAdd, bagEmpty]; omega
      exact hBag ▸ hPre
    exact hAfterDec H m (fun _ o _ h => ⟨o, h, rfl, rfl, rfl, rfl⟩) hPre'
  · rw [ite_eq_left hcur0]
    exact ⟨_, v2_pos_dec_extra_step hDec hcur0 hPre fun _ H1 m1 hle1 hPre1 =>
      hAfterDec H1 m1 (hle1.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp) hPre1,
      fun _ _ h => h⟩

/-- Constructive `v2IndCtorAfterTele` walk when `rc0 = 0#32`: verifies `nparams ≤ i`, walks
`v2Obs_validApp_walk` to recover the exact index expressions and build `vC : VInductCtor`,
proves `V2IndObsCtorChecked`, decrements `cur`, restores `lctx` to `sh/sn`, and fetches the tail
constructor pointer `tlP`! -/
public theorem v2Obs_ctorAfterTele_ok {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st envRaw stRaw lh ln sh sn lparams nparams indName origTy ctors ic ngPfx ngCur
      nindices rl rn cur i cs c0P tlP : BitVec 64}
    {te isImp hasPrj hasLE : BitVec 32}
    {par ta seen lctxN lctxNSav : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {rest : Bag}
    {lps : List LkName} {lkIt : LkInductiveType} {lkC : LkConstructor}
    {params indices fields : List VExpr} {sorts : List VLevel} {resLvl : VLevel}
    {okInd : List Nat → Prop} {isRecB isImpredB isKB hasProjsB hasLEB : Bool}
    {parFids : List LkName} {Δ : VLCtx} {curE : LkExpr} {curV : VExpr}
    {F : Mem 64 → Prop} {m : Mem 64} {Γc : Env}
    {onNext : BitVec 64 → BitVec 32 → Mem 64 → Prop}
    (hPosCal : V2IndObsPosHelperCallees Γc)
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hEqv : Γc.Has "lk_expr_eqv" lkExprEqvHeapSpec)
    (hNonLit :
      lkNameToVName lkIt.name ≠ vNameNatZero ∧ lkNameToVName lkIt.name ≠ vNameNatSucc ∧
      lkNameToVName lkIt.name ≠ vNameChar ∧ lkNameToVName lkIt.name ≠ vNameListNil ∧
      lkNameToVName lkIt.name ≠ vNameListCons ∧ lkNameToVName lkIt.name ≠ vNameCharOfNat ∧
      lkNameToVName lkIt.name ≠ vNameStringOfList)
    (hProjNoOcc :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      let envInd := vd0.addIndTypes env
      let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
      ∀ {Δ' sname idx e e' eTy projE projTy},
        TrExprS envInd lkenvTmp lps Δ' e e' → vd0.hasIndOcc e' = false →
        TrProj envInd lkenvTmp lps.length Δ'.toVCtx sname idx e' eTy projE projTy →
        vd0.hasIndOcc projE = false)
    (hNd : lps.Nodup) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParLen : nparams.toNat = params.length) (hIdxLen : nindices.toNat = indices.length)
    (hparL : par.length = 16) (htaL : ta.length = 32) (hFidsL : parFids.length = nparams.toNat)
    (hCurNe : cur ≠ 0#64) (hCurLive : LiveExprIn H cur curE)
    (hArityEq : i.toNat = v2ForallArity lkC.type) (hiBd : i.toNat ≤ nparams.toNat + 64)
    (hIsKArity : isKB = true → v2ForallArity lkC.type ≤ nparams.toNat)
    (hFieldLen : nparams.toNat ≤ i.toNat → fields.length = i.toNat - nparams.toNat)
    (hSortsLen : sorts.length = fields.length)
    (hCtxEq : nparams.toNat ≤ i.toNat → Δ.toVCtx = fields.reverse ++ params.reverse)
    (hAllLam : ∀ entry ∈ Δ.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False)
    (hParLu : nparams.toNat ≤ i.toNat →
      ∀ k (_hk : k < nparams.toNat) (hkf : k < parFids.length),
        Δ.lookupFVar (parFids[k]'hkf) = some (.bvar (fields.length + (nparams.toNat - 1 - k))))
    (hNoRecF : isRecB = false →
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ f ∈ fields, vd0.hasIndOcc f = false)
    (hFieldUniv : ∀ j < fields.length, isImpredB = false →
      (sorts.getD j .zero).LE resLvl ∨ (hasLEB = false ∧ hasProjsB = false ∧ resLvl.IsZero))
    (hFieldsWF : nparams.toNat ≤ i.toNat →
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      let envInd := vd0.addIndTypes env
      let budInd := addIndTypesBudget budSub vd0 okInd
      ∀ us, us.length = lps.length → okInd us →
        let v := fun j => us.getD j 0
        V2IndObsCtorFieldsWFCastB InBound budInd vd0 envInd oc v 0 params.reverse fields sorts ∧
        ∃ A, HasTypeCastB InBound budInd envInd oc lps.length v Δ.toVCtx curV A)
    (hCurTr :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      let envInd := vd0.addIndTypes env
      let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
      TrExprS envInd lkenvTmp lps Δ curE curV)
    (hFullTr : nparams.toNat ≤ i.toNat →
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      let envInd := vd0.addIndTypes env
      let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
      TrExprS envInd lkenvTmp lps .empty lkC.type (VExpr.foralls params (VExpr.foralls fields
        curV)))
    (hIndNm : LiveNameIn H indName lkIt.name)
    (hIndNmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indName)
    (hIc : LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) ic)
    (hParLive : ∀ k (_hk : k < nparams.toNat) (hkl : k < par.length) (hkf : k < parFids.length),
      LiveExprIn H (par[k]'hkl) (.fvar (parFids[k]'hkf)))
    (hParR : ∀ k (_hk : k < nparams.toNat) (hkl : k < par.length),
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) (par[k]'hkl))
    (hSavLctx : LiveLctxChainMemSafe H lctxNSav sh)
    (hCsCons : LkTwoZoneCtor H LkPersistMap.empty cs 1 [c0P, tlP] [])
    (hCsR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest))) cs)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngCur nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m)
    (hAl : V2IndObsEnvTableAligned m envData
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hOnErr : ∀ (rc2 : BitVec 32) (ta' : List (BitVec 64)) (H' : LkHeapMap) (m' : Mem 64),
      rc2 ≠ 0#32 → ta'.length = 32 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))) H H' →
      v2IndTcPre st rt pool envRaw stRaw sh sn te H' ext envData td lctxNSav
        (bagAdd (v2BagOfOptPtr ngPfx) rest)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngCur nindices par ta'
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
      onNext tlP rc2 m')
    (hOnOk : ∀ (vC : VInductCtor) (ta' : List (BitVec 64)) (H' : LkHeapMap) (m' : Mem 64),
      ta'.length = 32 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))) H H' →
      V2IndObsCtorChecked InBound budSub env oc lkenv lps lkIt params indices resLvl okInd
        isRecB isImpredB isKB hasProjsB hasLEB lkC vC →
      v2IndTcPre st rt pool envRaw stRaw sh sn te H' ext envData td lctxNSav
        (bagAdd (v2BagOfOptPtr ngPfx) rest)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngCur nindices par ta'
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
      V2IndObsEnvTableAligned m' envData
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) →
      onNext tlP 0#32 m') :
    v2IndCtorAfterTele Γc st rt sh sn
      (fun rc2 => v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl =>
        onNext tl rc2) cur i 0#32 m := by
  let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let Fext (taV : List (BitVec 64)) :=
    v2IndPosExtraMem st pool nparams indName ic ngPfx ngCur nindices par taV
      (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)
  let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
  let vd0 : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt0], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  let envInd := vd0.addIndTypes env
  let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
  unfold v2IndCtorAfterTele; dsimp only
  rw [ite_eq_left rfl]
  refine ⟨nparams, _, by
      have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; fperm hm, ?_⟩
  dsimp only
  by_cases hlt : i.ult nparams = true
  · rw [ite_eq_left hlt, ite_eq_right (by decide : (13#32 : BitVec 32) ≠ 0#32)]
    have hErr := v2Obs_ctorAfterTele_err (sn := sn) (i := i) (lctxNSav := lctxNSav)
      (onNext := onNext) hDec hPosCal.2.2.2.2.2.2.2.2.1
      (by decide : (13#32 : BitVec 32) ≠ 0#32) hSavLctx hPre hCsCons hCsR
      (fun H' m' hle' hPre' => hOnErr 13#32 ta H' m' (by decide) htaL hle' hPre')
    unfold v2IndCtorAfterTele at hErr; dsimp only at hErr
    rw [ite_eq_right (by decide : (13#32 : BitVec 32) ≠ 0#32),
        ite_eq_right (by decide : (13#32 : BitVec 32) ≠ 0#32)] at hErr
    exact hErr
  · rw [ite_eq_right hlt, ite_eq_left rfl]
    have hGe : nparams.toNat ≤ i.toNat := by
      have hfalse : i.ult nparams = false := Bool.eq_false_iff.mpr hlt
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hfalse; exact hfalse
    -- Step `lk_v2_ind_is_valid_app(st, cur, 0)` via `v2Obs_validApp_walk`!
    let Rall := bagAdd td.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur) Rkeep)))
    have hCurRall : HeapReach H (rcSupp Rall) cur := TwoZoneReach.root (by
      simp only [Rall, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
      simp only [bagSingle, ↓reduceIte]; omega)
    have hIndNmRall : HeapReach H (rcSupp Rall) indName :=
      heapReach_mono_roots (fun q hq => by simp only [Rall, Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
        hIndNmR
    have hIcRall : HeapReach H (rcSupp Rall) ic :=
      heapReach_mono_roots (fun q hq => by simp only [Rall, Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
        hIcR
    have hParRall : ∀ k (hk : k < nparams.toNat) (hkl : k < par.length),
        LiveExprIn H (par[k]'hkl) (.fvar (parFids[k]'(by omega))) ∧
        HeapReach H (rcSupp Rall) (par[k]'hkl) := fun k hk hkl =>
      ⟨hParLive k hk hkl (by omega),
       heapReach_mono_roots (fun q hq => by simp only [Rall, Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
         (hParR k hk hkl)⟩
    let Fva := td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw ⋆
      cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
      sfLocalCtxMem (st + 168#64) lh ln pool ⋆
      sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
      sfNameGenMem (st + 192#64) ngPfx ngCur ⋆
      v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F
    have hValStep := v2Obs_validApp_walk (R := Rall) (F := Fva)
      hPosCal hEqv hnpLe hniLe hparL htaL hFidsL hPre.2.2.2.2.2.2.2.2.1
      hCurLive hCurRall hIc hIcRall hIndNm hIndNmRall hParRall
      (fun ta' hta'L q c hq mx hmx => by
        have hSp' := v2_cc_split_upd (lh2 := lh) (ln2 := ln) (e2 := te) (ng2 := ngCur)
          (ta2 := ta') (seen2 := seen) (by omega) rfl hPre.2.2.2.2.2.2.2.2.2.1
        exact v2ExtFramed_of_split (H := H) (rt := rt) (pool := pool) hSp' q c hq mx (by
          unfold v2IndTcOuterMem v2IndPosExtraMem; dsimp only [Fva] at hmx; fperm hmx))
      (by have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; dsimp only [Fva]; fperm hm)
    refine v2Call1_mono hValStep fun vid m1 ⟨⟨ta1, hta1L, hm1Raw⟩, hVid3, hVidOk⟩ => ?_
    have hm1 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext envData td (Fext ta1)) m1 := by
      unfold v2IndTcSliceMem v2IndTcOuterMem
      dsimp only [Fext, Fva] at hm1Raw ⊢; unfold v2IndPosExtraMem; fperm hm1Raw
    have hSp1 := v2_cc_split_upd (lh2 := lh) (ln2 := ln) (e2 := te) (ng2 := ngCur)
      (ta2 := ta1) (seen2 := seen) (by omega) rfl hPre.2.2.2.2.2.2.2.2.2.1
    have hPre1 : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN
        (bagAdd (v2BagOfOptPtr cur) Rkeep) (Fext ta1) m1 :=
      ⟨hPre.1, hPre.2.1, hPre.2.2.1, hPre.2.2.2.1, hPre.2.2.2.2.1, hPre.2.2.2.2.2.1,
       hPre.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.2.1, hSp1,
       fun q c hq mx hmx => v2ExtFramed_of_split (H := H) (rt := rt) (pool := pool)
         hSp1 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm1⟩
    have hAl1 : V2IndObsEnvTableAligned m1 envData lkenvTmp := by
      have hSw : ∀ (a b c : Bag), bagAdd a (bagAdd b c) = bagAdd b (bagAdd a c) := fun a b c => by
        funext q; simp only [bagAdd]; omega
      exact v2Obs_envTableAligned_of_leOn hPre.2.2.2.1 (fun _ o _ h => ⟨o, h, rfl, rfl, rfl, rfl⟩)
        (hSw _ _ _ ▸ hPre.2.2.2.2.2.2.2.2.1) (hSw _ _ _ ▸ hPre1.2.2.2.2.2.2.2.2.1)
        (by have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm0; fperm hm0)
        (by unfold v2IndTcSliceMem at hm1; fperm hm1) hAl
    by_cases hv2 : vid = 2#32
    · rw [ite_eq_left hv2]
      have hErr := v2Obs_ctorAfterTele_err (sn := sn) (i := i) (lctxNSav := lctxNSav)
        (onNext := onNext) hDec hPosCal.2.2.2.2.2.2.2.2.1
        (by decide : (15#32 : BitVec 32) ≠ 0#32) hSavLctx hPre1 hCsCons hCsR
        (fun H' m' hle' hPre' => hOnErr 15#32 ta1 H' m' (by decide) hta1L hle' hPre')
      unfold v2IndCtorAfterTele at hErr; dsimp only at hErr
      rw [ite_eq_right (by decide : (15#32 : BitVec 32) ≠ 0#32),
          ite_eq_right (by decide : (15#32 : BitVec 32) ≠ 0#32)] at hErr
      exact hErr
    · rw [ite_eq_right hv2]
      by_cases hv0 : vid = 0#32
      · rw [ite_eq_left hv0]
        have hErr := v2Obs_ctorAfterTele_err (sn := sn) (i := i) (lctxNSav := lctxNSav)
          (onNext := onNext) hDec hPosCal.2.2.2.2.2.2.2.2.1
          (by decide : (13#32 : BitVec 32) ≠ 0#32) hSavLctx hPre1 hCsCons hCsR
          (fun H' m' hle' hPre' => hOnErr 13#32 ta1 H' m' (by decide) hta1L hle' hPre')
        unfold v2IndCtorAfterTele at hErr; dsimp only at hErr
        rw [ite_eq_right (by decide : (13#32 : BitVec 32) ≠ 0#32),
            ite_eq_right (by decide : (13#32 : BitVec 32) ≠ 0#32)] at hErr
        exact hErr
      · rw [ite_eq_right hv0]
        have hv1 : vid = 1#32 := by
          rcases hVid3 with rfl | rfl | rfl
          · exact absurd rfl hv0
          · rfl
          · exact absurd rfl hv2
        obtain ⟨idxEs, hIdxELen, hCurEq, hIdxENoOcc⟩ := hVidOk hv1
        -- Decode `curV = VExpr.apps (.const vIt0.name vd0.indLvls) (VExpr.bvars params.length
        -- fields.length ++ idxVs)`
        have hCurTr' : TrExprS envInd lkenvTmp lps Δ
            (v2Obs_lkMkAppN (.const lkIt.name (lps.map LkLevel.param))
              (parFids.map LkExpr.fvar ++ idxEs)) curV := hCurEq ▸ hCurTr
        obtain ⟨fnV, argsV, hCurVApps, hArgsLen, hFnTr, hArgsTr⟩ :=
          v2Obs_trExprS_mkAppN_inv hCurTr'
        have hFnEq : fnV = .const vIt0.name vd0.indLvls := by
          cases hFnTr with
          | const hLv =>
            rw [v2Obs_lkLevelsToVLevels_params hNd] at hLv
            injection hLv with hLvEq; subst hLvEq; rfl
        have hTakePar : argsV.take params.length = VExpr.bvars params.length fields.length := by
          apply List.ext_getElem (by
            rw [List.length_take, VExpr.bvars_length, hArgsLen, List.length_append,
              List.length_map, hFidsL, hParLen]; omega)
          intro k hk1 hk2
          rw [List.getElem_take]
          have hkP : k < params.length := by rw [VExpr.bvars_length] at hk2; exact hk2
          have hkA1 : k < (parFids.map LkExpr.fvar ++ idxEs).length := by
            rw [List.length_append, List.length_map, hFidsL, hParLen]; omega
          have hkA2 : k < argsV.length := by rw [hArgsLen]; exact hkA1
          have hArgK := hArgsTr k hkA1 hkA2
          rw [List.getElem_append_left (by rw [List.length_map, hFidsL, hParLen]; exact hkP),
            List.getElem_map] at hArgK
          cases hArgK with
          | fvar hLu =>
            have hLuEq := hParLu hGe k (hParLen ▸ hkP) (by omega)
            rw [hLuEq] at hLu; injection hLu with hvEq; rw [← hvEq]
            rw [v2Obs_bvars_getElem params.length fields.length k hkP, hParLen]
        let idxVs := argsV.drop params.length
        have hArgsSplit : argsV = VExpr.bvars params.length fields.length ++ idxVs := by
          rw [← hTakePar, List.take_append_drop]
        have hCurVEq : curV = VExpr.apps (.const vIt0.name vd0.indLvls)
            (VExpr.bvars params.length fields.length ++ idxVs) := by
          rw [hCurVApps, hFnEq, hArgsSplit]
        have hIdxVNoOcc : ∀ idx ∈ idxVs, vd0.hasIndOcc idx = false := by
          intro idx hidx
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hidx
          have hjI : j < idxEs.length := by
            simp only [idxVs, List.length_drop, hArgsLen, List.length_append, List.length_map,
              hFidsL, hParLen] at hj; omega
          have hkA1 : params.length + j < (parFids.map LkExpr.fvar ++ idxEs).length := by
            rw [List.length_append, List.length_map, hFidsL, hParLen]; omega
          have hkA2 : params.length + j < argsV.length := by rw [hArgsLen]; exact hkA1
          have hTrJ := hArgsTr (params.length + j) hkA1 hkA2
          have hIdxLeft : (parFids.map LkExpr.fvar ++ idxEs)[params.length + j]'hkA1 =
              idxEs[j]'hjI := by
            rw [List.getElem_append_right (by rw [List.length_map, hFidsL, hParLen]; omega)]
            congr 1; rw [List.length_map, hFidsL, hParLen]; omega
          rw [hIdxLeft] at hTrJ
          have hDropEq : idxVs[j]'hj = argsV[params.length + j]'hkA2 := by
            simp [idxVs, List.getElem_drop]
          rw [hDropEq]
          exact v2Obs_hasIndOcc_of_noOcc (decl := vd0) rfl hNonLit hProjNoOcc
            (v2Obs_lctxNoIndOcc_of_allLam hAllLam) hTrJ
            (hIdxENoOcc (idxEs[j]'hjI) (List.getElem_mem hjI))
        let vC : VInductCtor := ⟨lkNameToVName lkC.name, fields, sorts, idxVs⟩
        have hChecked : V2IndObsCtorChecked InBound budSub env oc lkenv lps lkIt params indices
            resLvl okInd isRecB isImpredB isKB hasProjsB hasLEB lkC vC := by
          refine ⟨rfl, fun hK => ?_, hNoRecF, hIdxVNoOcc, by
            simp only [vC, idxVs, List.length_drop, hArgsLen, List.length_append, List.length_map,
              hFidsL, hParLen, hIdxELen, hIdxLen]; omega,
            hFieldUniv, fun us hlen hok => ?_, ?_, by omega, by omega⟩
          · have hF0 : fields.length = 0 := by
              have h1 := hFieldLen hGe; have h2 := hIsKArity hK; omega
            exact List.eq_nil_of_length_eq_zero hF0
          · obtain ⟨hFWF, A, hRet⟩ := hFieldsWF hGe us hlen hok
            rw [hCtxEq hGe, hCurVEq] at hRet
            exact ⟨hFWF, A, hRet⟩
          · have hTrTmp :
            TrExprS envInd lkenvTmp lps .empty lkC.type (vd0.ctorTypeExpr vIt0 vC) := by
              have h1 := hFullTr hGe
              rw [hCurVEq] at h1
              simpa [VInductDecl.ctorTypeExpr, v2Obs_foralls_append, vC, vIt0, vd0,
                VInductDecl.numParams] using h1
            exact v2Obs_trExprS_of_setAx hTrTmp
        -- Step `lk_dec(rt, cur)`, restore `lctx` to `sh/sn`, `lk_dec(rt, oldH)`, `lk_ctor_get(cs,
        -- 1)`
        rw [ite_eq_left hCurNe]
        refine ⟨_, v2_pos_dec_extra_step hDec hCurNe hPre1 fun _ H2 m2 hle12 hPre2 => ?_,
          fun _ _ h => h⟩
        have hle12_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H2 :=
          hle12.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
        have hAl2 : V2IndObsEnvTableAligned m2 envData lkenvTmp := by
          have hSw : ∀ (a b c : Bag), bagAdd a (bagAdd b c) = bagAdd b (bagAdd a c) :=
            fun a b c => by funext q; simp only [bagAdd]; omega
          exact v2Obs_envTableAligned_of_leOn hPre1.2.2.2.1
            (hle12.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
            (hSw _ _ _ ▸ hPre1.2.2.2.2.2.2.2.2.1) (hSw _ _ _ ▸ hPre2.2.2.2.2.2.2.2.2.1)
            (by unfold v2IndTcSliceMem at hm1; fperm hm1)
            (by have hm2 :=
              hPre2.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm2; fperm hm2) hAl1
        have hLhNe : lh ≠ 0#64 := (v2_pos_lctx_live_info hPre2.2.2.2.2.2.2.2.1).1
        have hm2Sp : (cell64 (st + 168#64) lh ⋆ cell64 (st + 176#64) ln ⋆
            (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
             td.mem (H2, ext) stRaw rt pool envRaw ⋆ envData.mem (H2, ext) envRaw ⋆
             cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
             cell64 (st + 184#64) pool ⋆
             sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ Fext ta1)) m2 := by
          have hm2 := hPre2.2.2.2.2.2.2.2.2.2.2.2
          unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm2
          rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
            show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
            show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hm2; fperm hm2
        refine ⟨lh, _, by fperm hm2Sp, ⟨lh, _, by fperm hm2Sp, fun m2a hm2a => ?_⟩⟩
        have hm2a' : (cell64 (st + 176#64) ln ⋆
            (cell64 (st + 168#64) sh ⋆ LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
             td.mem (H2, ext) stRaw rt pool envRaw ⋆ envData.mem (H2, ext) envRaw ⋆
             cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
             cell64 (st + 184#64) pool ⋆
             sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ Fext ta1)) m2a := by
          fperm hm2a
        refine ⟨ln, _, hm2a', fun m2b hm2b => ?_⟩
        have hInv2D : v2HeapInv H2 (rcAdd1 (bagAdd td.bag (bagAdd envData.bag Rkeep)) lh) := by
          have hEq : rcAdd1 (bagAdd td.bag (bagAdd envData.bag Rkeep)) lh =
              bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) Rkeep)) := by
            funext q; simp only [Rkeep, rcAdd1, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLhNe]
            simp only [bagSingle]; split <;> omega
          exact hEq ▸ hPre2.2.2.2.2.2.2.2.2.1
        have hSp2b := v2_cc_split_upd (lh2 := sh) (ln2 := sn) (e2 := te) (ng2 := ngCur)
          (ta2 := ta1) (seen2 := seen) rfl rfl hPre2.2.2.2.2.2.2.2.2.2.1
        have hFr2b : LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw sh sn te H2 ext
            envData td (Fext ta1)) :=
          fun q c hq mx hmx => v2ExtFramed_of_split (H := H2) (rt := rt) (pool := pool)
            hSp2b q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx)
        have hm2bTz : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
            v2IndTcSliceMem st rt pool envRaw stRaw sh sn te H2 ext envData td (Fext ta1)) m2b := by
          unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem
          rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
            show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
            show (168#64 : BitVec 64) + 16#64 = 184#64 by decide]; fperm hm2b
        refine ⟨_, hDec (rt, lh, ()) m2b _ _ (v2HeapInv_dec hFr2b hInv2D hm2bTz
          fun _ H3 m3 hle23 _ hInv3 hm3 => ?_), fun _ _ h => h⟩
        have hle23_k : LkHeapLeOn (HeapReach H2 (rcSupp Rkeep)) H2 H3 :=
          hle23.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
        have hle03 : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H3 :=
          LkHeapLeOn.trans hle12_k (hle23_k.anti fun p hp =>
            heapReach_mono_leOn_sub (heapClosed_reach H _) hle12_k
              (fun _ hq => TwoZoneReach.root hq) p hp)
        have hPre3 : v2IndTcPre st rt pool envRaw stRaw sh sn te H3 ext envData td lctxNSav
            (bagAdd (v2BagOfOptPtr ngPfx) rest) (Fext ta1) m3 := by
          have hSav3 : LiveLctxChainMemSafe H3 lctxNSav sh := by
            cases hSavLctx with
            | nil => exact .nil
            | cons hnin hc hEnt hRest =>
              exact liveLctxChainMemSafe_mono_on hle03 (heapClosed_reach H _)
                (TwoZoneReach.root (by
                  simp only [Rkeep, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
                  simp only [bagSingle, ↓reduceIte]; omega)) (.cons hnin hc hEnt hRest)
          have hEnv3 : sfSafeEnvInv (H3, ext) envRaw envData :=
            sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hPre2.2.2.2.1
              (lkDecodePreservesOn_of_heapLeOn
                (hle23.anti fun p hp => heapReach_mono_roots
                  (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                fun _ _ _ h => h) hInv3.1.1
          have hTc3 : sfSafeTcInv (H3, ext) stRaw envRaw td :=
            sfSafeTcInv_preserve (KeepRaw := fun _ => True) hPre2.2.2.2.2.1
              (lkDecodePreservesOn_of_heapLeOn
                (hle23.anti fun p hp => heapReach_mono_roots
                  (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                fun _ _ _ h => h)
          have hAr3 : v2EnvRecArityOk (H3, ext) envData :=
            v2_pos_envRecArityOk_mono (R := bagEmpty) hPre2.2.2.2.1 hPre2.2.2.2.2.2.1 hInv3.1.1
              (hle23.anti fun p hp => heapReach_mono_roots
                (fun q hq => by simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega) hp)
          have hm3' : (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆
              v2IndTcSliceMem st rt pool envRaw stRaw sh sn te H3 ext envData td
                (Fext ta1)) m3 := by
            have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H2) (HB := H3))
              (by unfold v2IndTcSliceMem at hm3; fperm hm3)
            have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H2) (HB := H3)) (by fperm h1)
            unfold v2IndTcSliceMem; fperm h2
          exact ⟨hPre2.1, hPre2.2.1, hPre2.2.2.1, hEnv3, hTc3, hAr3, hPre2.2.2.2.2.2.2.1, hSav3,
            hInv3, hSp2b,
            fun q c hq mx hmx => v2ExtFramed_of_split (H := H3) (rt := rt) (pool := pool)
              hSp2b q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm3'⟩
        have hAl3 := v2Obs_al_of_tcPre hPre2 hPre3
          (hle23.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hAl2
        have hLh3 : LkLiveHeapInv rt H3 m3 :=
          lkTwoZoneExt_to_liveHeapInv (by fperm hm3) hInv3.1.2.2.2.2.2.1
        have hCs3 := lkTwoZoneCtor_monoOn hle03.to_lkHeapMonoOn hCsR hCsCons
        have ⟨_, _, _, hGetTl3⟩ := v2_ctor_obj_cell64 (rt := rt) hCs3 (k := 1) (by simp) (by simp)
        exact v2Obs_call1_of_has hPosCal.2.2.2.2.2.2.2.2.1
          (hGetTl3 (by decide) m3 hLh3 _ _ (hOnOk vC ta1 H3 m3 hta1L hle03 hChecked hPre3 hAl3))

/-! ## 4. Constructor Telescope Loop (`v2IndCtorTeleLoop`) & `v2IndCtorOnFresh` Walk -/

/-- `lk_obj_tag` returns `7#32` on a live `LkExpr` iff it is a `.forallE`. -/
public theorem v2Obs_ctor_tag_of_liveExpr {rt p : BitVec 64} {H : LkHeapMap} {e : LkExpr}
    {m : Mem 64} (hLh : LkLiveHeapInv rt H m) (he : LiveExprIn H p e) :
    ∃ tag : BitVec 32,
      lkObjTagSpec (p, ()) m (fun r m' => r.1 = tag ∧ m' = m) (fun _ _ _ _ => False) ∧
      (tag = 7#32 ↔ ∃ un d b bi, e = .forallE un d b bi) := by
  have hOfCtor : ∀ {t : Nat} {ptrs scs : List _},
      LkTwoZoneCtor H LkPersistMap.empty p t ptrs scs → t < 256 →
      lkObjTagSpec (p, ()) m (fun r m' => r.1 = BitVec.ofNat 32 t ∧ m' = m)
        (fun _ _ _ _ => False) := by
    intro t ptrs scs hc ht
    dsimp only [lkObjTagSpec]
    rw [ite_eq_right (by rw [hc.2.1]; decide)]
    obtain ⟨hdr, F, htag, _, _, hm⟩ := liveCtor_sep hLh hc
    refine ⟨hdr, _, by fperm hm, ?_, rfl⟩
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, htag]
  cases e with
  | forallE un d b bi =>
    rcases he with ⟨_, _, _, hc, _, _, _⟩
    exact ⟨7#32, hOfCtor hc (by decide), ⟨fun _ => ⟨un, d, b, bi, rfl⟩, fun _ => rfl⟩⟩
  | bvar _ =>
    rcases he with ⟨_, hc, _⟩
    exact ⟨0#32, hOfCtor hc (by decide), ⟨fun h => absurd h (by decide), fun ⟨_, _, _, _, h⟩ =>
      nomatch h⟩⟩
  | fvar _ =>
    rcases he with ⟨_, hc, _⟩
    exact ⟨1#32, hOfCtor hc (by decide), ⟨fun h => absurd h (by decide), fun ⟨_, _, _, _, h⟩ =>
      nomatch h⟩⟩
  | mvar _ =>
    rcases he with ⟨_, hc, _⟩
    exact ⟨2#32, hOfCtor hc (by decide), ⟨fun h => absurd h (by decide), fun ⟨_, _, _, _, h⟩ =>
      nomatch h⟩⟩
  | sort _ =>
    rcases he with ⟨_, hc, _⟩
    exact ⟨3#32, hOfCtor hc (by decide), ⟨fun h => absurd h (by decide), fun ⟨_, _, _, _, h⟩ =>
      nomatch h⟩⟩
  | const _ _ =>
    rcases he with ⟨_, _, hc, _, _⟩
    exact ⟨4#32, hOfCtor hc (by decide), ⟨fun h => absurd h (by decide), fun ⟨_, _, _, _, h⟩ =>
      nomatch h⟩⟩
  | app _ _ =>
    rcases he with ⟨_, _, hc, _, _⟩
    exact ⟨5#32, hOfCtor hc (by decide), ⟨fun h => absurd h (by decide), fun ⟨_, _, _, _, h⟩ =>
      nomatch h⟩⟩
  | lam _ _ _ _ =>
    rcases he with ⟨_, _, _, hc, _, _, _⟩
    exact ⟨6#32, hOfCtor hc (by decide), ⟨fun h => absurd h (by decide), fun ⟨_, _, _, _, h⟩ =>
      nomatch h⟩⟩
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _, _, _, _⟩
    exact ⟨8#32, hOfCtor hc (by decide), ⟨fun h => absurd h (by decide), fun ⟨_, _, _, _, h⟩ =>
      nomatch h⟩⟩
  | lit _ =>
    rcases he with ⟨_, hc, _⟩
    exact ⟨9#32, hOfCtor hc (by decide), ⟨fun h => absurd h (by decide), fun ⟨_, _, _, _, h⟩ =>
      nomatch h⟩⟩
  | mdata _ _ =>
    rcases he with ⟨_, _, hc, _, _⟩
    exact ⟨10#32, hOfCtor hc (by decide), ⟨fun h => absurd h (by decide), fun ⟨_, _, _, _, h⟩ =>
      nomatch h⟩⟩
  | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _, _, _⟩
    exact ⟨11#32, hOfCtor hc (by decide), ⟨fun h => absurd h (by decide), fun ⟨_, _, _, _, h⟩ =>
      nomatch h⟩⟩

/-- Constructive parameter-peeling step (`i < nparams`) of `v2IndCtorTeleStep`. -/
public theorem v2Obs_parEntries_split {xs : List LkName} {ys : List VExpr} :
    ∀ {n : Nat} (hnx : n ≤ xs.length) (hny : n ≤ ys.length)
      {pfx : List (Option LkName × VLocalDecl)} {fid : LkName} {A : VExpr}
      {tl : List (Option LkName × VLocalDecl)},
      ((xs.take n).zip (ys.take n)).reverse.map (fun p => (some p.1, VLocalDecl.vlam p.2)) =
        pfx ++ (some fid, .vlam A) :: tl →
      ∃ (k : Nat) (hk : k < n),
        fid = xs[k]'(by omega) ∧ A = ys[k]'(by omega) ∧
        tl = ((xs.take k).zip (ys.take k)).reverse.map (fun p => (some p.1, .vlam p.2))
  | 0, _, _, pfx, _, _, _, h => by cases pfx <;> cases h
  | n + 1, hnx, hny, pfx, fid, A, tl, h => by
    have hEq : ((xs.take (n + 1)).zip (ys.take (n + 1))).reverse.map
        (fun p => (some p.1, VLocalDecl.vlam p.2)) =
        (some (xs[n]'(by omega)), .vlam (ys[n]'(by omega))) ::
          ((xs.take n).zip (ys.take n)).reverse.map (fun p => (some p.1, .vlam p.2)) := by
      rw [List.take_succ_eq_append_getElem (by omega), List.take_succ_eq_append_getElem (by omega),
        List.zip_append (by simp [List.length_take]; omega), List.reverse_append]; simp
    rw [hEq] at h
    cases pfx with
    | nil =>
      injection h with hHd hTl; injection hHd with hF hD
      exact ⟨n, Nat.lt_succ_self n, (Option.some.inj hF).symm, (VLocalDecl.vlam.inj hD).symm,
        hTl.symm⟩
    | cons _ pfx' =>
      injection h with _ hTl
      obtain ⟨k, hk, h1, h2, h3⟩ := v2Obs_parEntries_split (by omega) (by omega) hTl
      exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2, h3⟩

public theorem v2Obs_parEntries_nodup {xs : List LkName} {ys : List VExpr} (hnd : xs.Nodup) :
    ∀ {n : Nat}, n ≤ xs.length → n ≤ ys.length →
      VLCtx.FVarsNodup (((xs.take n).zip (ys.take n)).reverse.map (fun p => (some p.1, .vlam p.2)))
  | 0, _, _ => trivial
  | n + 1, hnx, hny => by
    have hEq : ((xs.take (n + 1)).zip (ys.take (n + 1))).reverse.map
        (fun p => (some p.1, VLocalDecl.vlam p.2)) =
        (some (xs[n]'(by omega)), .vlam (ys[n]'(by omega))) ::
          ((xs.take n).zip (ys.take n)).reverse.map (fun p => (some p.1, .vlam p.2)) := by
      rw [List.take_succ_eq_append_getElem (by omega), List.take_succ_eq_append_getElem (by omega),
        List.zip_append (by simp [List.length_take]; omega), List.reverse_append]; simp
    rw [hEq]
    refine ⟨fun entry hm h1 => ?_, v2Obs_parEntries_nodup hnd (by omega) (by omega)⟩
    obtain ⟨⟨f, B⟩, hfz, rfl⟩ := List.mem_map.mp hm
    simp only [Option.some.injEq] at h1; subst h1
    have hfm : xs[n]'(by omega) ∈ xs.take n :=
      (List.of_mem_zip (List.mem_reverse.mp hfz)).1
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hfm
    have hkn : k < n := by simp [List.length_take] at hk; omega
    have hkx : xs[k]'(by omega) = xs[n]'(by omega) := by simpa [List.getElem_take] using hkeq
    exact (List.pairwise_iff_getElem.mp hnd) k n (by omega) (by omega) hkn hkx

private theorem v2Obs_lctxChainAt_mem_nodes {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hwf : LkHeapWf H) :
    ∀ {lctxN : List (BitVec 64)} {lh : BitVec 64} {lNodes : List LkLctxNode},
      LiveLctxChainMemSafe H lctxN lh → lkLctxChainAt (LiveNatIn H) m lNodes lh →
      ∀ nd ∈ lNodes, ∃ p np sc, p ∈ lctxN ∧
        LkTwoZoneCtor H LkPersistMap.empty p 0 [nd.declPtr, np] sc ∧
        LiveLctxEntryMemSafe H nd.declPtr nd.fvarName
  | [], _, [], .nil, _, _, h => nomatch h
  | [], _, _ :: _, .nil, hAt, _, _ => absurd hAt.2.1 (by decide)
  | _ :: _, _, [], .cons _ hc _ _, hAt, _, _ => by
    rcases hAt with rfl | hsc
    · exact absurd rfl hc.1
    · rw [hc.2.1] at hsc; cases hsc
  | p :: rest, _, nd0 :: ndRest, .cons (dp := dp0) (np := np0) (fid := fid0) _ hc hent hrest,
      hAt, nd, hmem => by
    obtain ⟨_, _, _, ⟨R0, hDpCell⟩, ⟨R1, hFpCell⟩, hFName, nxt, R4, hNpCell, hAtRest⟩ := hAt
    have ⟨_, hCell0, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hc (k := 0) (by simp) (by simp)
    have ⟨_, hCell1, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hc (k := 1) (by simp) (by simp)
    have hDpEq : nd0.declPtr = dp0 := Option.some.inj
      ((loadVal_cell64 hDpCell).symm.trans (loadVal_cell64 (hCell0 m hinv).choose_spec))
    have hNpEq : nxt = np0 := Option.some.inj
      ((loadVal_cell64 hNpCell).symm.trans (loadVal_cell64 (hCell1 m hinv).choose_spec))
    rcases List.mem_cons.mp hmem with rfl | htl
    · have hFidEq : nd.fvarName = fid0 := by
        rcases hent with ⟨ip, fp, up, tp, _, _, _, _, hcd, _, hfp, _, _⟩ |
          ⟨ip, fp, up, tp, vp, _, _, _, _, hcd, _, hfp, _, _, _⟩
        · have ⟨_, hC1, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcd (k := 1) (by simp) (by simp)
          have hFpEq : nd.fvarIdPtr = fp := Option.some.inj
            ((loadVal_cell64 (hDpEq ▸ hFpCell)).symm.trans
              (loadVal_cell64 (hC1 m hinv).choose_spec))
          exact lkNameMemAt_det_of_wf hwf _ _ _
            (hFpEq ▸ hFName) (liveNameIn_to_lkNameMemAt hinv hfp)
        · have ⟨_, hC1, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcd (k := 1) (by simp) (by simp)
          have hFpEq : nd.fvarIdPtr = fp := Option.some.inj
            ((loadVal_cell64 (hDpEq ▸ hFpCell)).symm.trans
              (loadVal_cell64 (hC1 m hinv).choose_spec))
          exact lkNameMemAt_det_of_wf hwf _ _ _
            (hFpEq ▸ hFName) (liveNameIn_to_lkNameMemAt hinv hfp)
      exact ⟨p, np0, _, List.mem_cons_self, hDpEq ▸ hc, hDpEq ▸ hFidEq ▸ hent⟩
    · obtain ⟨q, nq, sc, hq, hcq, heq⟩ :=
        v2Obs_lctxChainAt_mem_nodes hinv hwf hrest (hNpEq ▸ hAtRest) nd htl
      exact ⟨q, nq, sc, List.mem_cons_of_mem p hq, hcq, heq⟩

private theorem v2Obs_cc_lctx_get_type_exact {Γ : Env}
    {st rt pool envRaw stRaw lh ln fidP : BitVec 64}
    {te : BitVec 32} {fid : LkName} {tyE0 : LkExpr} {H : LkHeapMap} {ext : AllocMap}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)}
    {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hGetTy : Γ.Has "lk_lctx_get_type" lkLctxGetTypeSpec)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN rest F m)
    (hFid : LiveNameIn H fidP fid)
    (hFidR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lh) rest)))) fidP)
    (hNd : v2ObsLctxNoDup H lctxN) (hFvTy : v2ObsLctxFvarTy H lctxN fid tyE0)
    (hQ : ∀ tyP, LiveExprIn H tyP tyE0 →
      HeapReach H (rcSupp (v2BagOfOptPtr lh)) tyP → Q (tyP, ()) m) :
    Γ "lk_lctx_get_type" [i64, i64] [i64] (st + 168#64, fidP, ()) m Q (fun _ _ _ _ => False) := by
  let Rfull := bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))
  have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
  have hLh : LkLiveHeapInv rt H m :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm) hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  have hSub := v2HeapInv_strictSub hPre.2.2.2.2.2.2.2.2.1
  let Hsub := UnivMpzBoundLeBase.lkHeapReachPart H (rcSupp Rfull)
  have hLeP : LkHeapLeOn (HeapReach H (rcSupp Rfull)) H Hsub := fun p o hp hH =>
    ⟨o, by unfold Hsub UnivMpzBoundLeBase.lkHeapReachPart; rw [ite_eq_left hp]; exact hH,
      rfl, rfl, rfl, rfl⟩
  have hLeBack : LkHeapLeOn (fun _ => True) Hsub H := fun p o _ hS =>
    ⟨o, hSub.1 p o hS, rfl, rfl, rfl, rfl⟩
  have hLhS := UnivMpzBoundLeCache.lkLiveHeapInv_of_sub hLh hSub.1
  have hPairS := UnivMpzBoundLeBase.lkNatPairCompat_of_liveHeapInv_sub hLh hSub.1 hSub.2.1
  have hFidS := liveNameIn_mono_on hLeP (heapClosed_reach H _) hFidR hFid
  have hLctxS := v2_ct_lctx_mono_bag hLeP (fun q => by simp only [Rfull, bagAdd]; omega)
    hPre.2.2.2.2.2.2.2.1
  have hMem : v2FvarInLctx H lctxN fid := by
    obtain ⟨p, dp, np, ip, fp, up, tp, idx, un, bi, hp, hc, hcd, h1, h2, h3, h4⟩ := hFvTy
    exact ⟨p, dp, np, hp, hc, Or.inl ⟨ip, fp, up, tp, idx, un, tyE0, bi, hcd, h1, h2, h3, h4⟩⟩
  have hLhR : lh ≠ 1#64 → HeapReach H (rcSupp Rfull) lh := fun _ => TwoZoneReach.root (by
    have hne0 := (v2_pos_lctx_live_info hPre.2.2.2.2.2.2.2.1).1
    simp only [rcSupp, Rfull, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne0]
    simp only [bagSingle, ↓reduceIte]; omega)
  have hMemS := v2FvarInLctx_mono hLeP hPre.2.2.2.2.2.2.2.1 hLhR hMem
  apply hGetTy; dsimp only [lkLctxGetTypeSpec, lkLctxFindDeclSpec]
  have hFidNe : fidP ≠ 0#64 := v2_pos_liveName_ne_zero hFidS
  rw [ite_eq_right (by intro h; rcases h with h | h; exact hPre.2.2.1 h; exact hFidNe h)]
  have hWfSub : LkHeapWf Hsub := fun p o ho => by
    unfold Hsub UnivMpzBoundLeBase.lkHeapReachPart at ho; split at ho
    · exact hPre.2.2.2.2.2.2.2.2.1.1.1 p o ho
    · cases ho
  obtain ⟨lNodes, _, hAt, hAll, hHas⟩ := v2_lctxChain_to_at hLhS hLctxS
  refine ⟨LiveNatIn Hsub, fid, lh, ln, pool, lNodes, _, hPairS,
    lkNameMemAt_det_of_wf hWfSub, liveNameIn_to_lkNameMemAt hLhS hFidS,
    by unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm; unfold lkLocalCtxMem; fperm hm,
    hAt, ?_⟩
  have hLk : ∀ (ns : List LkLctxNode),
      (∀ nd ∈ ns, nd.hashVal = nd.fvarName.hash ∧ nd.declPtr ≠ 0#64 ∧
        LiveLctxEntryMemSafe Hsub nd.declPtr nd.fvarName ∧
        HeapReach Hsub (rcSupp (v2BagOfOptPtr lh)) nd.declPtr) →
      (∃ nd ∈ ns, nd.fvarName = fid) →
      ∃ nd ∈ ns, lkLctxChainLookup fid.hash fid ns = nd.declPtr ∧ nd.fvarName = fid := by
    intro ns; induction ns with
    | nil => intro _ ⟨_, h, _⟩; cases h
    | cons nd rest ih =>
      intro hall ⟨nd', hnd', hfn'⟩
      have hnd := hall nd List.mem_cons_self
      unfold lkLctxChainLookup
      by_cases hh : nd.hashVal = fid.hash
      · rw [ite_eq_left hh]
        by_cases heq : (nd.fvarName == fid) = true
        · rw [ite_eq_left heq]; exact ⟨nd, List.mem_cons_self, rfl, beq_iff_eq.mp heq⟩
        · rw [ite_eq_right heq]
          have hne : nd.fvarName ≠ fid := fun h => heq (beq_iff_eq.mpr h)
          rcases List.mem_cons.mp hnd' with rfl | hr
          · exact absurd hfn' hne
          · obtain ⟨nd2, h2, hlu2, hf2⟩ :=
              ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) ⟨nd', hr, hfn'⟩
            exact ⟨nd2, List.mem_cons_of_mem _ h2, hlu2, hf2⟩
      · rw [ite_eq_right hh]
        rcases List.mem_cons.mp hnd' with rfl | hr
        · rw [hnd.1, hfn'] at hh; exact absurd rfl hh
        · obtain ⟨nd2, h2, hlu2, hf2⟩ :=
            ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) ⟨nd', hr, hfn'⟩
          exact ⟨nd2, List.mem_cons_of_mem _ h2, hlu2, hf2⟩
  obtain ⟨nd, hndIn, hLuEq, hNdFid⟩ := hLk lNodes hAll (hHas fid hMemS)
  obtain ⟨_, hdpNe, hentS, hdpR⟩ := hAll nd hndIn
  rw [hLuEq, ite_eq_right hdpNe]
  obtain ⟨p, np, sc, hp, hcpS, hentNodeS⟩ := v2Obs_lctxChainAt_mem_nodes hLhS hWfSub hLctxS hAt nd
    hndIn
  have hcpH := lkTwoZoneCtor_monoOn hLeBack.to_lkHeapMonoOn trivial hcpS
  obtain ⟨p0, dp0, np0, ip0, fp0, up0, tp0, idx0, un0, bi0, hp0, hc0, hcd0, hi0, hf0, hu0, ht0⟩ :=
    hFvTy
  have hLiftEnt : ∀ {d f}, LiveLctxEntryMemSafe Hsub d f → LiveLctxEntryMemSafe H d f := by
    intro d f he; rcases he with ⟨i1, f1, u1, t1, idx1, un1, ty1, bi1, hcd1, h1, h2, h3, h4⟩ |
      ⟨i1, f1, u1, t1, v1, idx1, un1, ty1, val1, hcd1, h1, h2, h3, h4, h5⟩
    · exact Or.inl ⟨i1, f1, u1, t1, idx1, un1, ty1, bi1,
        lkTwoZoneCtor_monoOn hLeBack.to_lkHeapMonoOn trivial hcd1,
        liveNatIn_mono_on hLeBack trivial h1, liveNameIn_mono_on hLeBack (fun _ _ _ _ => trivial)
          trivial h2, liveNameIn_mono_on hLeBack (fun _ _ _ _ => trivial) trivial h3,
        liveExprIn_mono_on hLeBack (fun _ _ _ _ => trivial) trivial h4⟩
    · exact Or.inr ⟨i1, f1, u1, t1, v1, idx1, un1, ty1, val1,
        lkTwoZoneCtor_monoOn hLeBack.to_lkHeapMonoOn trivial hcd1,
        liveNatIn_mono_on hLeBack trivial h1, liveNameIn_mono_on hLeBack (fun _ _ _ _ => trivial)
          trivial h2, liveNameIn_mono_on hLeBack (fun _ _ _ _ => trivial) trivial h3,
        liveExprIn_mono_on hLeBack (fun _ _ _ _ => trivial) trivial h4,
        liveExprIn_mono_on hLeBack (fun _ _ _ _ => trivial) trivial h5⟩
  have hpEq : p = p0 := hNd p hp p0 hp0 nd.declPtr np sc dp0 np0 _ fid hcpH
    (hNdFid ▸ hLiftEnt hentNodeS) hc0
    (Or.inl ⟨ip0, fp0, up0, tp0, idx0, un0, tyE0, bi0, hcd0, hi0, hf0, hu0, ht0⟩)
  subst hpEq
  have hDpEq : nd.declPtr = dp0 := by
    rcases hcpH.2.2 with ⟨o1, ho1, _, _, hp1⟩ | ⟨_, h, _⟩
    · rcases hc0.2.2 with ⟨o2, ho2, _, _, hp2⟩ | ⟨_, h, _⟩
      · rw [ho1] at ho2; cases ho2; rw [hp1] at hp2; injection hp2 with hL _; cases hL; rfl
      · cases h
    · cases h
  rcases hentS with ⟨ip, fp, up, tp, _, _, tyE, _, hcd, _, _, _, hty⟩ |
    ⟨ip, fp, up, tp, vp, _, _, tyE, _, hcd, _, _, _, hty, _⟩
  · have hcdH := lkTwoZoneCtor_monoOn hLeBack.to_lkHeapMonoOn trivial hcd
    have hTpEq : tp = tp0 := by
      rw [hDpEq] at hcdH
      rcases hcdH.2.2 with ⟨o1, ho1, _, _, hp1⟩ | ⟨_, h, _⟩
      · rcases hcd0.2.2 with ⟨o2, ho2, _, _, hp2⟩ | ⟨_, h, _⟩
        · rw [ho1] at ho2; cases ho2; rw [hp1] at hp2
          injection hp2 with hL _; simp only [List.cons.injEq] at hL; exact hL.2.2.2.1
        · cases h
      · cases h
    have ⟨hed, _, _, hGet⟩ := v2_ctor_obj_cell64 (rt := rt) hcd (k := 3) (by simp) (by simp)
    exact hGet (by decide) m hLhS Q _ (hQ tp (hTpEq ▸ ht0)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (fun _ _ _ _ => trivial) hLeBack
        (fun _ _ => trivial) _ (TwoZoneReach.step hdpR hed)))
  · exfalso
    have hcdH := lkTwoZoneCtor_monoOn hLeBack.to_lkHeapMonoOn trivial hcd
    rw [hDpEq] at hcdH
    rcases hcdH.2.2 with ⟨o1, ho1, ht1, _, _⟩ | ⟨_, h, _⟩
    · rcases hcd0.2.2 with ⟨o2, ho2, ht2, _, _⟩ | ⟨_, h, _⟩
      · rw [ho1] at ho2; cases ho2; exact absurd (ht1.symm.trans ht2) (by decide)
      · cases h
    · cases h

private theorem v2Obs_parEntries_toVCtx :
    ∀ (xs : List LkName) (ys : List VExpr), xs.length = ys.length →
      (⟨(xs.zip ys).reverse.map (fun p => (some p.1, .vlam p.2))⟩ : VLCtx).toVCtx = ys.reverse
  | [], [], _ => rfl
  | _ :: xs, y :: ys, h => by
    simp only [List.zip_cons_cons, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    have hApp : ∀ (l : List (Option LkName × VLocalDecl)) (a : Option LkName × VLocalDecl),
        vLCtxToVCtx (l ++ [a]) = vLCtxToVCtx l ++ vLCtxToVCtx [a] := by
      intro l a; induction l with
      | nil => rfl
      | cons hd tl ih2 => rcases hd with ⟨_, d⟩; cases d <;> simp [vLCtxToVCtx, ih2]
    change vLCtxToVCtx _ = _
    rw [hApp]
    exact congrArg (· ++ [y]) (v2Obs_parEntries_toVCtx xs ys (Nat.succ.inj h))

private theorem v2Obs_ctorTele_param_push_ctx {params : List VExpr} {parFids : List LkName}
    {Δ : VLCtx} {i : Nat} (hiP : i < params.length) (hiF : i < parFids.length)
    (hParNd : parFids.Nodup) (hCtxEq : Δ.toVCtx = (params.take i).reverse)
    (hAllLam : ∀ entry ∈ Δ.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False)
    (hParLu : ∀ j (_hj : j < i) (hjf : j < parFids.length),
      Δ.lookupFVar (parFids[j]'hjf) = some (.bvar (i - 1 - j)))
    (hParFresh : ∀ entry ∈ Δ.entries,
      ∃ j, j < i ∧ ∃ hjf : j < parFids.length, entry.1 = some (parFids[j]'hjf)) :
    let fidI := parFids[i]'hiF
    let pI := params[i]'hiP
    let Δ' := Δ.pushLam (some fidI) pI
    vLCtxFreshFVar Δ fidI ∧
    Δ'.toVCtx = (params.take (i + 1)).reverse ∧
    (∀ entry ∈ Δ'.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False) ∧
    (∀ j (_hj : j < i + 1) (hjf : j < parFids.length),
      Δ'.lookupFVar (parFids[j]'hjf) = some (.bvar ((i + 1) - 1 - j))) ∧
    (∀ entry ∈ Δ'.entries,
      ∃ j, j < i + 1 ∧ ∃ hjf : j < parFids.length, entry.1 = some (parFids[j]'hjf)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro entry he heq
    obtain ⟨j, hjLt, hjf, hjEq⟩ := hParFresh entry he
    rw [hjEq] at heq; injection heq with hfidEq
    exact (List.pairwise_iff_getElem.mp hParNd) j i hjf hiF hjLt hfidEq
  · change (params[i]'hiP) :: Δ.toVCtx = _
    rw [hCtxEq, List.take_succ_eq_append_getElem hiP, List.reverse_append]; simp
  · intro entry he
    rcases List.mem_cons.mp he with rfl | he'
    · trivial
    · exact hAllLam entry he'
  · intro j hj hjf
    by_cases hji : j = i
    · subst hji; simp [VLCtx.lookupFVar, VLCtx.pushLam, vLCtxLookupFVar]
    · have hjLt : j < i := by omega
      have hne : parFids[i]'hiF ≠ parFids[j]'hjf := fun heq =>
        (List.pairwise_iff_getElem.mp hParNd) j i hjf hiF hjLt heq.symm
      have h1 := v2Obs_vLCtxLookupFVar_pushLam_ne (ty := params[i]'hiP) hne (hParLu j hjLt hjf)
      have hidx : i - 1 - j + 1 = i + 1 - 1 - j := by omega
      rwa [hidx] at h1
  · intro entry he
    rcases List.mem_cons.mp he with rfl | he'
    · exact ⟨i, Nat.lt_succ_self _, hiF, rfl⟩
    · obtain ⟨j, hj, hjf, hje⟩ := hParFresh entry he'
      exact ⟨j, Nat.lt_succ_of_lt hj, hjf, hje⟩

public theorem v2Obs_ctorTele_param_step {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st envRaw stRaw sh sn lparams nparams indName origTy ctors ic ngPfx ngCur
      nindices rl rn cur i cs c0P tlP : BitVec 64}
    {te isImp hasPrj hasLE : BitVec 32}
    {par ta seen lctxNSav : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {rest : Bag}
    {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel}
    {okInd : List Nat → Prop} {okV : List LkName → Prop}
    {isKB hasLEB : Bool}
    {parFids : List LkName} {Δ : VLCtx} {un : LkName} {domE bdE : LkExpr} {bi : LkBinderInfo}
    {restV : VExpr}
    {invHInd : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {lctxOkInd : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop}
    {F : Mem 64 → Prop} {m : Mem 64} {Γc : Env}
    {onNext : BitVec 64 → BitVec 32 → Mem 64 → Prop}
    {k : Nat}
    (hCal : V2IndObsStage3Callees InBound budSub env oc lkenv rt pool lps lkIt params indices
      resLvl okInd okV isKB hasLEB invHInd lctxOkInd Γc)
    (hnpLe : nparams.toNat ≤ 16) (hParLen : nparams.toNat = params.length)
    (hparL : par.length = 16) (hFidsL : parFids.length = nparams.toNat)
    (hParNd : parFids.Nodup) (hUlt : i.ult nparams = true)
    (hCurNe : cur ≠ 0#64) (hCurLive : LiveExprIn H cur (.forallE un domE bdE bi))
    (hCurLc : lkExprLC (.forallE un domE bdE bi))
    (hCtxEq : Δ.toVCtx = (params.take i.toNat).reverse)
    (hEntEq : Δ.entries = ((parFids.take i.toNat).zip (params.take i.toNat)).reverse.map
      (fun p => (some p.1, .vlam p.2)))
    (hAllLam : ∀ entry ∈ Δ.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False)
    (hParLu : ∀ j (_hj : j < i.toNat) (hjf : j < parFids.length),
      Δ.lookupFVar (parFids[j]'hjf) = some (.bvar (i.toNat - 1 - j)))
    (hParFresh : ∀ entry ∈ Δ.entries,
      ∃ j, j < i.toNat ∧ ∃ hjf : j < parFids.length, entry.1 = some (parFids[j]'hjf))
    (hCurTr :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      let envInd := vd0.addIndTypes env
      let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
      TrExprS envInd lkenvTmp lps Δ (.forallE un domE bdE bi)
        (VExpr.foralls (params.drop i.toNat) restV))
    (hCurLvls :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∀ us, us.length = lps.length → okInd us →
        LkExprLevelsBound InBound (addIndTypesBudget budSub vd0 okInd) (vd0.addIndTypes env) lps
          (fun j => us.getD j 0) (.forallE un domE bdE bi))
    (hCurTy :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      let envInd := vd0.addIndTypes env
      let budInd := addIndTypesBudget budSub vd0 okInd
      ∀ us, us.length = lps.length → okInd us →
        let v := fun j => us.getD j 0
        ∃ A, HasTypeCastB InBound budInd envInd oc lps.length v Δ.toVCtx
          (VExpr.foralls (params.drop i.toNat) restV) A)
    (hParLive : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length) (hjf : j < parFids.length),
      LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
      v2FvarInLctx H lctxNSav (parFids[j]'hjf) ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        (par[j]'hjl))
    (hParDom :
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      ∃ parDomEs : List LkExpr, parDomEs.length = params.length ∧
        ∀ k (hk : k < params.length) (hkf : k < parFids.length) (hkd : k < parDomEs.length),
          v2ObsLctxFvarTy H lctxNSav (parFids[k]'hkf) (parDomEs[k]'hkd) ∧
          TrExprS (vd0.addIndTypes env)
            (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps
            ⟨((parFids.take k).zip (params.take k)).reverse.map (fun p => (some p.1, .vlam p.2))⟩
            (parDomEs[k]'hkd) (params[k]'hk))
    (hSavNd : v2ObsLctxNoDup H lctxNSav)
    (hCsCons : LkTwoZoneCtor H LkPersistMap.empty cs 1 [c0P, tlP] [])
    (hCsR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest))) cs)
    (hPre : v2IndTcPre st rt pool envRaw stRaw sh sn te H ext envData td lctxNSav
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngCur nindices par ta
        (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m)
    (hAl : V2IndObsEnvTableAligned m envData
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)))
    (hOnErr : ∀ (rc2 te' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
      (td' : LkDecodeTcStateData) (m' : Mem 64),
      rc2 ≠ 0#32 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))) H H' →
      v2IndTcPre st rt pool envRaw stRaw sh sn te' H' ext' envData td' lctxNSav
        (bagAdd (v2BagOfOptPtr ngPfx) rest)
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngCur nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
      onNext tlP rc2 m')
    (hNext : ∀ (nxt : BitVec 64) (te' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
      (td' : LkDecodeTcStateData) (m' : Mem 64),
      let fidI := parFids[i.toNat]'(by rw [hFidsL]; simpa [BitVec.ult] using hUlt)
      let pI := params[i.toNat]'(by rw [← hParLen]; simpa [BitVec.ult] using hUlt)
      let Δ' := Δ.pushLam (some fidI) pI
      let nxtE := bdE.instantiatePure 0 [.fvar fidI] false
      nxt ≠ 0#64 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))) H H' →
      LiveExprIn H' nxt nxtE → lkExprLC nxtE →
      Δ'.toVCtx = (params.take (i.toNat + 1)).reverse →
      (∀ entry ∈ Δ'.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False) →
      (∀ j (_hj : j < i.toNat + 1) (hjf : j < parFids.length),
        Δ'.lookupFVar (parFids[j]'hjf) = some (.bvar ((i.toNat + 1) - 1 - j))) →
      (∀ entry ∈ Δ'.entries,
        ∃ j, j < i.toNat + 1 ∧ ∃ hjf : j < parFids.length, entry.1 = some (parFids[j]'hjf)) →
      (let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
       let vd0 : VInductDecl :=
         { uvars := lps.length, params := params, types := [vIt0], level := resLvl
         , largeElim := hasLEB, isK := isKB }
       let envInd := vd0.addIndTypes env
       let budInd := addIndTypesBudget budSub vd0 okInd
       let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
       TrExprS envInd lkenvTmp lps Δ' nxtE (VExpr.foralls (params.drop (i.toNat + 1)) restV) ∧
       ∀ us, us.length = lps.length → okInd us →
         let v := fun j => us.getD j 0
         ∃ A, HasTypeCastB InBound budInd envInd oc lps.length v Δ'.toVCtx
           (VExpr.foralls (params.drop (i.toNat + 1)) restV) A) →
      v2IndTcPre st rt pool envRaw stRaw sh sn te' H' ext' envData td' lctxNSav
        (bagAdd (v2BagOfOptPtr nxt) (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngCur nindices par ta
          (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)) m' →
      V2IndObsEnvTableAligned m' envData
        (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) →
      v2IndCtorTeleLoop Γc st rt
        (v2IndCtorAfterTele Γc st rt sh sn fun rc2 =>
          v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl => onNext tl rc2)
        k nxt (i + 1#64) m') :
    let Pafter := v2IndCtorAfterTele Γc st rt sh sn fun rc2 =>
      v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl => onNext tl rc2
    v2IndCtorTeleStep Γc st rt cur i Pafter
      (fun nxt => v2IndCtorTeleLoop Γc st rt Pafter k nxt (i + 1#64)) m := by
  have hCal' := hCal
  rcases hCal' with ⟨hPosCal, hS1Cal, _, _, _, _, hDefEq, _, _, _, _, _, _, _, _, _, _,
    hLctxTy, _, _, _, _, _, _, _, hLctxPar, _, _⟩
  have hTcFam := hS1Cal.2.2.1
  rcases hS1Cal with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hGet, _, hInst,
    _, hDec, _, _, _, _, _, _, _⟩
  let Rkeep := bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let Fext := v2IndPosExtraMem st pool nparams indName ic ngPfx ngCur nindices par ta
    (v2CcExtraMem st lparams origTy ctors rl rn isImp hasPrj hasLE seen F)
  let Pafter := v2IndCtorAfterTele Γc st rt sh sn fun rc2 =>
    v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cs, 1#32, ()) fun tl => onNext tl rc2
  have hiLt : i.toNat < nparams.toNat := by simpa [BitVec.ult] using hUlt
  have hiPar : i.toNat < par.length := by omega
  have hiF : i.toNat < parFids.length := by omega
  have hiP : i.toNat < params.length := by omega
  have hLh : LkLiveHeapInv rt H m :=
    lkTwoZoneExt_to_liveHeapInv (by have hm := hPre.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m) hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  rcases hCurLive with ⟨nmP, domP, bdP, hcPi, _, hDomL, hBdL⟩
  have ⟨hedDom, _, _, hGetDom⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi (k := 1) (by simp) (by simp)
  have ⟨hedBd, _, _, hGetBd⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi (k := 2) (by simp) (by simp)
  have hCurR : HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr sh)
      (bagAdd (v2BagOfOptPtr cur) Rkeep)))) cur := TwoZoneReach.root (by
    simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
    simp only [bagSingle, ↓reduceIte]; omega)
  have hDomR := TwoZoneReach.step hCurR hedDom
  have hBdR := TwoZoneReach.step hCurR hedBd
  unfold v2IndCtorTeleStep
  refine v2Obs_call1_of_has hGet (hGetDom (by decide) m hLh _ _ ?_)
  refine ⟨nparams, _, by
      have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; fperm hm, ?_⟩
  dsimp only
  rw [ite_eq_left hUlt]
  have hAddrP : st + 272#64 + i * 8#64 = st + 272#64 + BitVec.ofNat 64 (i.toNat * 8) :=
    congrArg (st + 272#64 + ·) (by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega : i.toNat * 8 < 2 ^ 64)])
  obtain ⟨Rpi, hPiEq, _⟩ := v2Obs_array64_split_idx par (st + 272#64) i.toNat hiPar 0#64
  refine ⟨par[i.toNat]'hiPar, _, by
      rw [hAddrP]; have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; rw [hPiEq] at hm; fperm hm, ?_⟩
  dsimp only
  obtain ⟨hPiL, hPiMem, hPiR⟩ := hParLive i.toNat hiLt hiPar hiF
  rcases hPiL with ⟨fidP, hcFv, hFidL⟩
  have ⟨hedFid, _, _, hGetFid⟩ := v2_ctor_obj_cell64 (rt := rt) hcFv (k := 0) (by simp) (by simp)
  have hFidR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr cur) Rkeep))))) fidP :=
    TwoZoneReach.step (heapReach_mono_roots
      (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hPiR) hedFid
  refine v2Obs_call1_of_has hGet (hGetFid (by decide) m hLh _ _ ?_)
  obtain ⟨parDomEs, hpdsL, hpd⟩ := hParDom
  obtain ⟨hFvTyI, hTrTyI⟩ := hpd i.toNat hiP hiF (by omega)
  let Δpar : VLCtx := ⟨(parFids.zip params).reverse.map (fun p => (some p.1, .vlam p.2))⟩
  let extL : List (Option LkName × VLocalDecl) :=
    ((parFids.drop i.toNat).zip (params.drop i.toNat)).reverse.map (fun p => (some p.1, .vlam p.2))
  have hParZipEq : (parFids.zip params) =
      (parFids.take i.toNat).zip (params.take i.toNat) ++
      (parFids.drop i.toNat).zip (params.drop i.toNat) :=
    calc parFids.zip params
        = (parFids.take i.toNat ++ parFids.drop i.toNat).zip
            (params.take i.toNat ++ params.drop i.toNat) := by
          rw [List.take_append_drop, List.take_append_drop]
      _ = _ := List.zip_append (by simp [List.length_take]; omega)
  have hΔparSpl : Δpar.entries = extL ++ Δ.entries := by
    dsimp only [Δpar, extL]; rw [hEntEq, hParZipEq, List.reverse_append, List.map_append]
  have hΔparCtx : Δpar.toVCtx = params.reverse := v2Obs_parEntries_toVCtx parFids params (by omega)
  have hTakePF : parFids.take params.length = parFids :=
    List.take_of_length_le (by omega)
  have hΔparNd : VLCtx.FVarsNodup Δpar.entries := by
    have h1 := v2Obs_parEntries_nodup (ys := params) hParNd (n := params.length) (by omega)
      (Nat.le_refl _)
    rw [hTakePF, List.take_length] at h1; exact h1
  have hΔparOk : lctxOkInd H lctxNSav sh Δpar :=
    hLctxPar hPre.2.2.2.2.2.2.2.1 hΔparCtx hΔparNd
      (fun entry hm => by obtain ⟨p, _, rfl⟩ := List.mem_map.mp hm; trivial) hSavNd
      fun pfx fid A tl hSpl => by
        have hEq1 : ((parFids.take params.length).zip (params.take params.length)).reverse.map
            (fun p => (some p.1, VLocalDecl.vlam p.2)) = pfx ++ (some fid, .vlam A) :: tl := by
          rw [hTakePF, List.take_length]; exact hSpl
        obtain ⟨k, hk, rfl, rfl, rfl⟩ := v2Obs_parEntries_split (by omega) (Nat.le_refl _) hEq1
        exact ⟨parDomEs[k]'(by omega), hpd k hk (by omega) (by omega)⟩
  let vd0 : VInductDecl :=
    { uvars := lps.length, params := params,
      types := [⟨lkNameToVName lkIt.name, indices, []⟩], level := resLvl,
      largeElim := hasLEB, isK := isKB }
  have hDomTr : TrExprS (vd0.addIndTypes env)
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps Δ domE
      (params[i.toNat]'hiP) := by
    have hDrop : params.drop i.toNat = (params[i.toNat]'hiP) :: params.drop (i.toNat + 1) :=
      List.drop_eq_getElem_cons hiP
    rw [hDrop, VExpr.foralls] at hCurTr
    cases hCurTr with | forallE hd _ => exact hd
  have hTyTr : TrExprS (vd0.addIndTypes env)
      (lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)) lps Δ
      (parDomEs[i.toNat]'(by omega)) (params[i.toNat]'hiP) := by
    have hΔEq : VLCtx.mk (((parFids.take i.toNat).zip (params.take i.toNat)).reverse.map
        (fun p => (some p.1, .vlam p.2))) = Δ := by cases Δ; simpa using hEntEq.symm
    exact hΔEq ▸ hTrTyI
  have hDomLc : lkExprLC domE := by
    simp [lkExprLC, LkExpr.structLooseBVarRange] at hCurLc ⊢; omega
  refine ⟨_, v2Obs_cc_lctx_get_type_exact hLctxTy hPre hFidL hFidR hSavNd hFvTyI
    fun tyP hTyL hTyR => ?_, fun _ _ h => h⟩
  refine v2Call1_mono (hDefEq hPre hAl hΔparOk hΔparSpl hΔparNd
    (fun entry hm => by obtain ⟨⟨f, A⟩, _, rfl⟩ := List.mem_map.mp hm; exact ⟨f, A, rfl⟩)
    hDomL hDomR hDomLc hDomTr hTyL
    (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hTyR)
    hTyTr fun us hlen hok => by
      have hDrop : params.drop i.toNat = (params[i.toNat]'hiP) :: params.drop (i.toNat + 1) :=
        List.drop_eq_getElem_cons hiP
      obtain ⟨A, hPi⟩ := hCurTy us hlen hok
      rw [hDrop, VExpr.foralls] at hPi
      obtain ⟨uA, hBuA, hDomS⟩ := (v2Obs_teleWFCastB_pi_step (hTcFam.2.2 us hlen hok).1 hPi).1
      exact ⟨(hCurLvls us hlen hok).1, uA, uA, hBuA, hBuA, hDomS, hDomS⟩)
    fun deq m1 ⟨te1, H1, ext1, td1, hPost1, _⟩ => ?_
  have hLe01 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr cur) Rkeep))))) H H1 := hPost1.1.2
  have hLe01_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H1 :=
    hLe01.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
  have hPre1 : v2IndTcPre st rt pool envRaw stRaw sh sn te1 H1 ext1 envData td1 lctxNSav
      (bagAdd (v2BagOfOptPtr cur) Rkeep) Fext m1 := by
    have h1 := v2Obs_tcPost_to_tcPre hPre.1 hPre.2.1 hPre.2.2.1 hPost1
    have hBag : bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfOptPtr cur) Rkeep) =
        bagAdd (v2BagOfOptPtr cur) Rkeep := by
      funext q; simp only [v2BagOfOptPtr, ↓reduceIte, bagAdd, bagEmpty]; omega
    exact hBag ▸ h1
  have hAl1 := v2Obs_al_of_tcPre hPre hPre1 (hLe01.anti fun p hp => heapReach_mono_roots
    (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hAl
  have hCs1 := lkTwoZoneCtor_monoOn hLe01_k.to_lkHeapMonoOn hCsR hCsCons
  have hCsR1 : HeapReach H1 (rcSupp Rkeep) cs :=
    heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01_k (fun _ hq =>
      TwoZoneReach.root hq) cs hCsR
  refine ⟨te1, _, by
      have hm := hPre1.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm, ?_⟩
  dsimp only
  by_cases hte1 : te1 ≠ 0#32
  · rw [ite_eq_left hte1]
    exact v2Obs_ctorAfterTele_err (sn := sn) (i := i) (lctxNSav := lctxNSav)
      (onNext := onNext) hDec hGet hte1 hPre1.2.2.2.2.2.2.2.1 hPre1 hCs1 hCsR1
      (fun H' m' hle' hPre' => hOnErr te1 te1 H' ext1 td1 m' hte1
        (LkHeapLeOn.trans hLe01_k (hle'.anti fun p hp =>
          heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01_k
            (fun _ hq => TwoZoneReach.root hq) p hp)) hPre')
  · rw [ite_eq_right hte1]
    by_cases hdeq0 : deq = 0#32
    · rw [ite_eq_left hdeq0]
      exact v2Obs_ctorAfterTele_err (sn := sn) (i := i) (lctxNSav := lctxNSav)
        (onNext := onNext) hDec hGet (by decide : (13#32 : BitVec 32) ≠ 0#32)
        hPre1.2.2.2.2.2.2.2.1 hPre1 hCs1 hCsR1
        (fun H' m' hle' hPre' => hOnErr 13#32 te1 H' ext1 td1 m' (by decide)
          (LkHeapLeOn.trans hLe01_k (hle'.anti fun p hp =>
            heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01_k
              (fun _ hq => TwoZoneReach.root hq) p hp)) hPre')
    · rw [ite_eq_right hdeq0]
      have hLh1 : LkLiveHeapInv rt H1 m1 :=
        lkTwoZoneExt_to_liveHeapInv (by have hm := hPre1.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
          (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆ _) m1)
          hPre1.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
      have hcPi1 := lkTwoZoneCtor_monoOn hLe01.to_lkHeapMonoOn hCurR hcPi
      have ⟨hedBd1, _, _, hGetBd1⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi1 (k :=
        2) (by simp) (by simp)
      refine v2Obs_call1_of_has hGet (hGetBd1 (by decide) m1 hLh1 _ _ ?_)
      refine ⟨par[i.toNat]'hiPar, _, by
          rw [hAddrP]; have hm := hPre1.2.2.2.2.2.2.2.2.2.2.2
          unfold v2IndTcSliceMem v2IndTcOuterMem at hm; dsimp only [Fext] at hm
          unfold v2IndPosExtraMem at hm; rw [hPiEq] at hm; fperm hm, ?_⟩
      dsimp only
      have hBdL1 : LiveExprIn H1 bdP bdE :=
        liveExprIn_mono_on hLe01 (heapClosed_reach H _) hBdR hBdL
      have hBdR1 : HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd envData.bag
          (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr cur) Rkeep))))) bdP :=
        TwoZoneReach.step (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
          simp only [bagSingle, ↓reduceIte]; omega)) hedBd1
      have hPiL1 : LiveExprIn H1 (par[i.toNat]'hiPar) (.fvar (parFids[i.toNat]'hiF)) :=
        liveExprIn_mono_on hLe01_k (heapClosed_reach H _) hPiR ⟨fidP, hcFv, hFidL⟩
      have hPiR1 : HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd envData.bag
          (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr cur) Rkeep))))) (par[i.toNat]'hiPar) :=
        heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01_k
            (fun _ hq => TwoZoneReach.root hq) _ hPiR)
      let R1all := bagAdd td1.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr cur) Rkeep)))
      refine v2Obs_call1_of_has hInst ⟨H1, ext1, R1all, bdE, .fvar (parFids[i.toNat]'hiF),
        v2IndTcSliceMem st rt pool envRaw stRaw sh sn te1 H1 ext1 envData td1 Fext,
        hPre1.2.2.2.2.2.2.2.2.1, hPre1.2.2.2.2.2.2.2.2.2.2.1, hBdL1, hBdR1, hPiL1, hPiR1,
        hPre1.2.2.2.2.2.2.2.2.2.2.2, fun nxt H2 m2 hSub12 hInv2 hNxtL hm2 => ?_⟩
      have hLe12 : LkHeapLeOn (HeapReach H1 (rcSupp R1all)) H1 H2 := hSub12.anti fun _ _ => trivial
      have hLe02_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H2 :=
        LkHeapLeOn.trans hLe01_k (hLe12.anti fun p hp =>
          heapReach_mono_roots (fun q hq =>
            by simp only [R1all, Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01_k
              (fun _ hq => TwoZoneReach.root hq) p hp))
      have hInv2' : v2HeapInv H2 (bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr nxt) Rkeep))))) := by
        by_cases hn0 : nxt = 0#64
        · subst hn0; rw [ite_eq_left rfl] at hInv2
          have hEq : R1all = bagAdd td1.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr sh)
              (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr 0#64) Rkeep)))) := by
            funext q; simp only [R1all, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
          exact hEq ▸ hInv2
        · rw [ite_eq_right hn0] at hInv2
          have hEq : rcAdd1 R1all nxt = bagAdd td1.bag (bagAdd envData.bag
              (bagAdd (v2BagOfOptPtr sh)
                (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr nxt) Rkeep)))) := by
            funext q; simp only [R1all, rcAdd1, bagAdd, v2BagOfOptPtr]
            rw [ite_eq_right hn0]; simp only [bagSingle]; split <;> omega
          exact hEq ▸ hInv2
      have hPre2 := v2_cc_tcPre_of_heapStep hPre1 hLe12 hInv2' hm2
      have hAl2 := v2Obs_al_of_tcPre hPre1 hPre2 (hLe12.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [R1all, rcSupp, bagAdd] at hq ⊢; omega) hp) hAl1
      -- Step `lk_dec(rt, cur)`
      refine ⟨_, v2_pos_dec_extra_step hDec hCurNe hPre2 fun _ H3 m3 hLe23 hPre3 => ?_,
        fun _ _ h => h⟩
      have hLe03_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H3 :=
        LkHeapLeOn.trans hLe02_k (hLe23.anti fun p hp =>
          heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02_k
              (fun _ hq => TwoZoneReach.root hq) p hp))
      have hAl3 := v2Obs_al_of_tcPre hPre2 hPre3 (hLe23.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hAl2
      by_cases hNxt0 : nxt = 0#64
      · rw [ite_eq_left hNxt0]
        have hCs3 := lkTwoZoneCtor_monoOn hLe03_k.to_lkHeapMonoOn hCsR hCsCons
        have hCsR3 : HeapReach H3 (rcSupp Rkeep) cs :=
          heapReach_mono_leOn_sub (heapClosed_reach H _) hLe03_k
            (fun _ hq => TwoZoneReach.root hq) cs hCsR
        exact v2Obs_ctorAfterTele_err (sn := sn) (i := i) (lctxNSav := lctxNSav)
          (onNext := onNext) hDec hGet (by decide : (15#32 : BitVec 32) ≠ 0#32)
          hPre3.2.2.2.2.2.2.2.1 (hNxt0 ▸ hPre3) hCs3 hCsR3
          (fun H' m' hle' hPre' => hOnErr 15#32 te1 H' ext1 td1 m' (by decide)
            (LkHeapLeOn.trans hLe03_k (hle'.anti fun p hp =>
              heapReach_mono_leOn_sub (heapClosed_reach H _) hLe03_k
                (fun _ hq => TwoZoneReach.root hq) p hp)) hPre')
      · rw [ite_eq_right hNxt0]
        have hNxtL3 :
            LiveExprIn H3 nxt (bdE.instantiatePure 0 [.fvar (parFids[i.toNat]'hiF)] false) :=
          liveExprIn_mono_on hLe23 (heapClosed_reach H2 _)
            (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hNxt0]
              simp only [bagSingle, ↓reduceIte]; omega)) (hNxtL hNxt0)
        have hDropStep : params.drop i.toNat =
            (params[i.toNat]'hiP) :: params.drop (i.toNat + 1) := List.drop_eq_getElem_cons hiP
        rw [hDropStep] at hCurTr hCurTy
        simp only [VExpr.foralls] at hCurTr hCurTy
        have hBdTr := by cases hCurTr with | forallE _ hbd => exact hbd
        obtain ⟨hFreshI, hCtx', hLam', hParLu', hParFr'⟩ :=
          v2Obs_ctorTele_param_push_ctx hiP hiF hParNd hCtxEq hAllLam hParLu hParFresh
        have hBdBv : bdE.structLooseBVarRange ≤ 1 := by
          simp [lkExprLC, LkExpr.structLooseBVarRange] at hCurLc; omega
        have hNxtTr := trExprS_open_fvar hFreshI hBdBv hBdTr
        have hNxtLc : lkExprLC (bdE.instantiatePure 0 [.fvar (parFids[i.toNat]'hiF)] false) :=
          Nat.eq_zero_of_le_zero (lc_of_open_fvar (off := 0) hBdBv)
        have hNxtTy : ∀ us, us.length = lps.length → okInd us →
            let v := fun j => us.getD j 0
            let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
            let vd0 : VInductDecl :=
              { uvars := lps.length, params := params, types := [vIt0], level := resLvl
              , largeElim := hasLEB, isK := isKB }
            ∃ A, HasTypeCastB InBound (addIndTypesBudget budSub vd0 okInd) (vd0.addIndTypes env)
              oc lps.length v
              (Δ.pushLam (some (parFids[i.toNat]'hiF)) (params[i.toNat]'hiP)).toVCtx
              (VExpr.foralls (params.drop (i.toNat + 1)) restV) A := by
          intro us hlen hok
          obtain ⟨A, hPi⟩ := hCurTy us hlen hok
          obtain ⟨uB, _, hCod⟩ := (v2Obs_teleWFCastB_pi_step (hTcFam.2.2 us hlen hok).1 hPi).2
          exact ⟨.sort uB, hCod⟩
        exact hNext nxt te1 H3 ext1 td1 m3 hNxt0 hLe03_k hNxtL3 hNxtLc hCtx' hLam' hParLu'
          hParFr' ⟨hNxtTr, hNxtTy⟩ hPre3 hAl3


#assert_std3 V2IndObsCtorParamAlign
#assert_std3 V2IndObsCtorChecked
#assert_std3 v2Obs_foralls_append
#assert_std3 v2Obs_vLCtxLookupFVar_pushLam_ne
#assert_std3 v2Obs_parFids_nodup
#assert_std3 v2Obs_lctxNoIndOcc_of_allLam
#assert_std3 v2Obs_fresh_ne_of_lookup
#assert_std3 v2Obs_getD_append_right
#assert_std3 v2Obs_indTcEnsureSort_hasTy_step
#assert_std3 v2Obs_al_of_tcPre
#assert_std3 v2Obs_ctorAfterTele_err
#assert_std3 v2Obs_ctorAfterTele_ok
#assert_std3 v2Obs_ctor_tag_of_liveExpr
#assert_std3 v2Obs_parEntries_split
#assert_std3 v2Obs_parEntries_nodup
#assert_std3 v2Obs_ctorTele_param_step

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage3TeleBase
