/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage1Loop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` Full Compiled Stage 1 Walk (`SingleFile/UnivV2IndObsStage1Walk`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`,
`0` `maxHeartbeats`, `0` new `structure`/`inductive`/`class`/`abbrev .*Hyp`) full compiled walk of
**Stage 1 (`lk_v2_ind_check_type`)** from `V2IndObsSt0` to `v2Stage1CheckOk ∧ V2IndObsSt1`:

1. **Zero `V2IndObsStage1TcRun` & Zero `hSpecTriv`**:
   - Steps EVERY operation of `v2IndCheckTypeSpec` directly from `V2IndObsStage1Callees` +
     `V2IndObsSt0`:
     `lk_env_contains(indName)` → `lk_mk_rec_name` → `lk_env_contains(rnm)` →
     `lk_expr_check_structural` → `lk_expr_has_loose_bvars` (`lkExprLC_of_live_data_zero`) →
     `lk_v2_ind_check_no_mvar_fvar` → `lk_v2_ind_tc_check` (`v2Obs_indTcCheck_step`) → `lk_dec` →
     `lk_level_lparams_to_levels` → `lk_v2_ind_tc_whnf` (`v2Obs_indTcWhnf_step`) →
     bounded `v2IndCheckTypeLoop` (`k = nparams.toNat + 16 + 1 ≤ 33`) Pi-peeling
     (`lk_obj_tag`, `lk_v2_ind_mk_local_for`, `lk_ctor_get`, `lk_expr_instantiate1`,
     `trExprS_open_fvar`, `lc_of_open_fvar`, `v2Obs_teleWFCastB_pi_step`,
     `v2Obs_teleWFCastB_append`, `v2Obs_indTcWhnf_step`) →
     `v2IndCheckTypeTail` (`lk_v2_ind_tc_ensure_sort` via `V2IndObsEnsureSortSound`,
     `lk_level_is_never_zero` via `lkLevel_isNeverZero_to_vLevel`, lctx restore,
     `v2IndCheckTypeFinish`).
2. **Direct Plug-in into `v2IndStagesObs.1`**:
   - `v2Obs_stage1_check_type_castB` & `v2Obs_stage1_check_type` conjoin the full compiled
     `v2IndCheckTypeSpec` walk with the caller's `Q0` via `v2ObsEnvConj`, matching
     `v2IndStagesObs.1` directly without any `hSpecTriv` or `V2IndObsStage1TcRun`.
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
    throwError "architecture-specific import leaked into UnivV2IndObsStage1Walk: {arch}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage1Walk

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
open UnivTcTotalTermBase (LiveLctxChainMemSafe LiveLctxEntryMemSafe liveLctxChainMemSafe_mono_on)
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
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage1Loop

/-! ## 3. Bounded `v2IndCheckTypeLoop` Walk (`k = (nparams - i) + (16 - nidx) + 1 ≤ 33`) -/

private theorem v2Obs_s1_lift_keep {H H' : LkHeapMap}
    {lparams indType indName origTy ctors ngPfx : BitVec 64} {rest : Bag}
    {lps : List LkName} {lkIt : LkInductiveType} {pfxNm : LkName}
    (hLe : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest))) H H')
    (hLps : LiveLpsIn H lparams lps)
    (hIndT : LkInductiveType.Realizes H LkPersistMap.empty lkIt indType)
    (hIndNm : LiveNameIn H indName lkIt.name)
    (hOrig : LiveExprIn H origTy lkIt.type)
    (hCtors : LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty)
      lkIt.ctors ctors)
    (hPfx : LiveNameIn H ngPfx pfxNm)
    (hRk : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) lparams ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indType ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indName ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) origTy ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) ctors) :
    LiveLpsIn H' lparams lps ∧
    LkInductiveType.Realizes H' LkPersistMap.empty lkIt indType ∧
    LiveNameIn H' indName lkIt.name ∧ LiveExprIn H' origTy lkIt.type ∧
    LkListRealizes H' LkPersistMap.empty (LkConstructor.Realizes H' LkPersistMap.empty)
      lkIt.ctors ctors ∧
    LiveNameIn H' ngPfx pfxNm ∧
    (HeapReach H' (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) lparams ∧
     HeapReach H' (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indType ∧
     HeapReach H' (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indName ∧
     HeapReach H' (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) origTy ∧
     HeapReach H' (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) ctors) := by
  have hPfxNe : ngPfx ≠ 0#64 := by
    cases pfxNm with
    | anonymous => rw [hPfx]; decide
    | str _ _ => rcases hPfx with ⟨_, _, hc, _, _⟩; exact hc.1
    | num _ _ => rcases hPfx with ⟨_, _, hc, _, _⟩; exact hc.1
  exact ⟨liveLpsIn_mono_on hLe (heapClosed_reach H _) hRk.1 hLps,
    v2Obs_indType_realizes_monoOn_s1 hLe (heapClosed_reach H _) hRk.2.1 hIndT,
    liveNameIn_mono_on hLe (heapClosed_reach H _) hRk.2.2.1 hIndNm,
    liveExprIn_mono_on hLe (heapClosed_reach H _) hRk.2.2.2.1 hOrig,
    v2Obs_listRealizes_monoOn_s1 (P := fun H => LkConstructor.Realizes H LkPersistMap.empty)
      hLe (heapClosed_reach H _)
      (fun _ _ hq => v2Obs_ctor_realizes_monoOn_s1 hLe (heapClosed_reach H _) hq)
      hRk.2.2.2.2 hCtors,
    liveNameIn_mono_on hLe (heapClosed_reach H _) (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hPfxNe]
      simp only [bagSingle, ↓reduceIte]; omega)) hPfx,
    ⟨heapReach_mono_leOn_sub (heapClosed_reach H _) hLe (fun _ hq => TwoZoneReach.root hq)
       lparams hRk.1,
     heapReach_mono_leOn_sub (heapClosed_reach H _) hLe (fun _ hq => TwoZoneReach.root hq)
       indType hRk.2.1,
     heapReach_mono_leOn_sub (heapClosed_reach H _) hLe (fun _ hq => TwoZoneReach.root hq)
       indName hRk.2.2.1,
     heapReach_mono_leOn_sub (heapClosed_reach H _) hLe (fun _ hq => TwoZoneReach.root hq)
       origTy hRk.2.2.2.1,
     heapReach_mono_leOn_sub (heapClosed_reach H _) hLe (fun _ hq => TwoZoneReach.root hq)
       ctors hRk.2.2.2.2⟩⟩

private theorem v2Obs_s1_lctx_lhR {H : LkHeapMap} {lctxN : List (BitVec 64)} {lh : BitVec 64}
    {R : Bag} (hLctx : LiveLctxChainMemSafe H lctxN lh)
    (hSub : ∀ q, rcSupp (v2BagOfOptPtr lh) q → rcSupp R q) :
    lh ≠ 1#64 → HeapReach H (rcSupp R) lh := fun hne => by
  cases hLctx with
  | nil => exact absurd rfl hne
  | cons _ hc _ _ =>
    exact TwoZoneReach.root (hSub lh (by
      simp only [rcSupp, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
      simp only [bagSingle, ↓reduceIte]; omega))

private theorem v2Obs_s1_param_fvars_step {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {H H1 H5 : LkHeapMap} {lh lh1 pfv ngPfx rnm lvls i i1 : BitVec 64}
    {par lctxN lctxN1 : List (BitVec 64)} {edBag tdBag rest Rrest0 Rown1 : Bag}
    {fid : LkName} {domE : LkExpr} {domV : VExpr}
    {parFids : List LkName} {parDomEs : List LkExpr} {params : List VExpr} {Δ : VLCtx}
    (hiPar : i.toNat < par.length) (hi1Nat : i1.toNat = i.toNat + 1)
    (hParLen : i.toNat = params.length) (hPfLen : parFids.length = params.length)
    (hPdLen : parDomEs.length = params.length)
    (hLctxN1Eq : lctxN1 = lh1 :: lctxN)
    (hΔEq : Δ = ⟨(parFids.zip params).reverse.map fun p => (some p.1, .vlam p.2)⟩)
    (hSavLctx : LiveLctxChainMemSafe H lctxN lh) (a8 : LiveLctxChainMemSafe H1 lctxN1 lh1)
    (hLe01 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd tdBag (bagAdd edBag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest0)))))) H H1)
    (hLe15 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd edBag
      (bagAdd (v2BagOfOptPtr lh1) Rown1)))) H1 H5)
    (hLe05R : LkHeapLeOn (HeapReach H (rcSupp (bagAdd edBag
      (bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
        (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) H H5)
    (hRown1Pfv : 0 < Rown1 pfv)
    (hFvL1 : LiveExprIn H1 pfv (.fvar fid)) (hFvMem1 : v2FvarInLctx H1 lctxN1 fid)
    (hTyDom1 : v2ObsLctxFvarTy H1 lctxN1 fid domE) (hTrDom : TrExprS env lkenv lps Δ domE domV)
    (hParFvars : ∀ j (_hj : j < i.toNat) (hjl : j < par.length)
      (hjf : j < parFids.length) (hjd : j < parDomEs.length) (hjp : j < params.length),
      LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
      v2FvarInLctx H lctxN (parFids[j]'hjf) ∧
      v2ObsLctxFvarTy H lctxN (parFids[j]'hjf) (parDomEs[j]'hjd) ∧
      TrExprS env lkenv lps
        ⟨((parFids.take j).zip (params.take j)).reverse.map (fun p => (some p.1, .vlam p.2))⟩
        (parDomEs[j]'hjd) (params[j]'hjp)) :
    let par1 := par.set i.toNat pfv
    ∀ j (_hj : j < i1.toNat) (hjl : j < par1.length)
      (hjf : j < (parFids ++ [fid]).length) (hjd : j < (parDomEs ++ [domE]).length)
      (hjp : j < (params ++ [domV]).length),
      LiveExprIn H5 (par1[j]'hjl) (.fvar ((parFids ++ [fid])[j]'hjf)) ∧
      v2FvarInLctx H5 lctxN1 ((parFids ++ [fid])[j]'hjf) ∧
      v2ObsLctxFvarTy H5 lctxN1 ((parFids ++ [fid])[j]'hjf) ((parDomEs ++ [domE])[j]'hjd) ∧
      TrExprS env lkenv lps
        ⟨(((parFids ++ [fid]).take j).zip ((params ++ [domV]).take j)).reverse.map
          (fun p => (some p.1, .vlam p.2))⟩
        ((parDomEs ++ [domE])[j]'hjd) ((params ++ [domV])[j]'hjp) := by
  intro par1 j hj hjl hjf hjd hjp
  have hLh1R := v2Obs_s1_lctx_lhR a8 (R := bagAdd edBag (bagAdd (v2BagOfOptPtr lh1) Rown1))
    (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
  by_cases hje : j = i.toNat
  · subst hje
    have hEqP : par1[i.toNat]'hjl = pfv := List.getElem_set_self (by simp [hiPar])
    have hEqF : (parFids ++ [fid])[i.toNat]'hjf = fid := by
      rw [List.getElem_append_right (by omega)]; simp [hPfLen, hParLen]
    have hEqD : (parDomEs ++ [domE])[i.toNat]'hjd = domE := by
      rw [List.getElem_append_right (by omega)]; simp [hPdLen, hParLen]
    have hEqV : (params ++ [domV])[i.toNat]'hjp = domV := by
      rw [List.getElem_append_right (by omega)]; simp [hParLen]
    have hTkF : (parFids ++ [fid]).take i.toNat = parFids := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hTkV : (params ++ [domV]).take i.toNat = params := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    rw [hEqP, hEqF, hEqD, hEqV, hTkF, hTkV]
    have hFvR1' : HeapReach H1 (rcSupp (bagAdd edBag (bagAdd (v2BagOfOptPtr lh1) Rown1))) pfv :=
      TwoZoneReach.root (by simp only [rcSupp, bagAdd]; omega)
    exact ⟨liveExprIn_mono_on hLe15 (heapClosed_reach H1 _) hFvR1' hFvL1,
      v2FvarInLctx_mono hLe15 a8 hLh1R hFvMem1,
      v2ObsLctxFvarTy_mono hLe15 a8 hLh1R hTyDom1, hΔEq ▸ hTrDom⟩
  · have hjLt : j < i.toNat := by omega
    have hjPar : j < par.length := by omega
    rw [List.getElem_set_ne (by omega) hjl, List.getElem_append_left (by omega),
      List.getElem_append_left (by omega), List.getElem_append_left (by omega),
      List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
    obtain ⟨hfv', hmem', hty', htr'⟩ := hParFvars j hjLt hjPar (by omega) (by omega) (by omega)
    have hNe' : par[j]'hjPar ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hfv').1
    have hR' : HeapReach H (rcSupp (bagAdd edBag
        (bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
          (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))
        (par[j]'hjPar) :=
      TwoZoneReach.root (by
        have hpos := v2Obs_bagOfArrPrefix_pos hjLt hjPar hNe'; simp only [rcSupp, bagAdd]; omega)
    have hLh0R := v2Obs_s1_lctx_lhR hSavLctx
      (R := bagAdd tdBag (bagAdd edBag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest0))))
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
    obtain ⟨p', dp', np', hIn', hc', he'⟩ := v2FvarInLctx_mono hLe01 hSavLctx hLh0R hmem'
    obtain ⟨p1, dp1, np1, ip1, fp1, up1, tp1, idx1, un1, bi1, hp1, hcP1, hcD1, hi1', hf1',
      hu1', ht1'⟩ := v2ObsLctxFvarTy_mono hLe01 hSavLctx hLh0R hty'
    exact ⟨liveExprIn_mono_on hLe05R (heapClosed_reach H _) hR' hfv',
      v2FvarInLctx_mono hLe15 a8 hLh1R
        ⟨p', dp', np', by rw [hLctxN1Eq]; exact List.mem_cons_of_mem _ hIn', hc', he'⟩,
      v2ObsLctxFvarTy_mono hLe15 a8 hLh1R
        ⟨p1, dp1, np1, ip1, fp1, up1, tp1, idx1, un1, bi1,
          by rw [hLctxN1Eq]; exact List.mem_cons_of_mem _ hp1, hcP1, hcD1, hi1', hf1', hu1', ht1'⟩,
      htr'⟩

private theorem v2Obs_foralls_snoc_w (xs : List VExpr) (d b : VExpr) :
    VExpr.foralls (xs ++ [d]) b = VExpr.foralls xs (.forallE d b) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [VExpr.foralls, List.cons_append, List.foldr_cons]; exact congrArg _ ih

private theorem v2Obs_parCtx_toVCtx : ∀ (fs : List LkName) (ps : List VExpr),
    fs.length = ps.length →
    (⟨(fs.zip ps).reverse.map fun p => (some p.1, .vlam p.2)⟩ : VLCtx).toVCtx = ps.reverse
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | f :: fs, p :: ps, h => by
    have ih := v2Obs_parCtx_toVCtx fs ps (by simpa using h)
    have hApp : ∀ a b : List (Option LkName × VLocalDecl),
        vLCtxToVCtx (a ++ b) = vLCtxToVCtx a ++ vLCtxToVCtx b := fun a b => by
      induction a with
      | nil => rfl
      | cons e _ iha => rcases e with ⟨_, d⟩; cases d <;> simp [vLCtxToVCtx, iha]
    simpa [VLCtx.toVCtx, List.reverse_cons, hApp, vLCtxToVCtx] using ih

private theorem v2Obs_parCtx_lookupFVar : ∀ (fs : List LkName) (ps : List VExpr),
    fs.length = ps.length → fs.Nodup →
    ∀ k (_hk : k < fs.length),
      (⟨(fs.zip ps).reverse.map fun p => (some p.1, .vlam p.2)⟩ : VLCtx).lookupFVar (fs[k]'_hk) =
        some (.bvar (fs.length - 1 - k))
  | [], [], _, _, _, hk => nomatch hk
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | f :: fs, p :: ps, h, hnd, k, hk => by
    rw [List.nodup_cons] at hnd
    have hOut : ∀ (es : List (Option LkName × VLocalDecl)) (x : LkName) (d : VExpr),
        (∀ e ∈ es, match e.2 with | .vlam _ => True | .vlet _ _ => False) →
        (∀ e ∈ es, e.1 ≠ some x) →
        vLCtxLookupFVar (es ++ [(some x, .vlam d)]) x = some (.bvar es.length) := by
      intro es x d hlam hne; induction es with
      | nil => simp [vLCtxLookupFVar]
      | cons e rest ihe =>
        rcases e with ⟨nm?, ld⟩
        have hl0 := hlam (nm?, ld) List.mem_cons_self
        cases ld with
        | vlet _ _ => cases hl0
        | vlam ty =>
          have ih' := ihe (fun z hz => hlam z (List.mem_cons_of_mem _ hz))
            (fun z hz => hne z (List.mem_cons_of_mem _ hz))
          cases nm? with
          | none => simp [vLCtxLookupFVar, ih', VExpr.liftN]
          | some g =>
            have hgx : (g == x) = false := beq_eq_false_iff_ne.mpr fun heq =>
              hne (some g, .vlam ty) List.mem_cons_self (by rw [heq])
            simp [vLCtxLookupFVar, hgx, ih', VExpr.liftN]
    have hSkip : ∀ (es : List (Option LkName × VLocalDecl)) (x : LkName) (d : VExpr) (v : VExpr),
        vLCtxLookupFVar es x = some v →
        vLCtxLookupFVar (es ++ [(some f, .vlam d)]) x = some v := by
      intro es x d v hlu; induction es generalizing v with
      | nil => simp [vLCtxLookupFVar] at hlu
      | cons e rest ihe =>
        rcases e with ⟨nm?, ld⟩
        cases nm? with
        | none =>
          cases ld with
          | vlam _ =>
            simp only [List.cons_append, vLCtxLookupFVar] at hlu ⊢
            cases hr : vLCtxLookupFVar rest x with
            | none => rw [hr] at hlu; cases hlu
            | some r => rw [hr] at hlu; rw [ihe r hr]; exact hlu
          | vlet _ _ => simp only [List.cons_append, vLCtxLookupFVar] at hlu ⊢; exact ihe v hlu
        | some g =>
          cases ld with
          | vlam _ =>
            simp only [List.cons_append, vLCtxLookupFVar] at hlu ⊢
            split at hlu <;> split
            · exact hlu
            · contradiction
            · contradiction
            · cases hr : vLCtxLookupFVar rest x with
              | none => rw [hr] at hlu; cases hlu
              | some r => rw [hr] at hlu; rw [ihe r hr]; exact hlu
          | vlet _ _ =>
            simp only [List.cons_append, vLCtxLookupFVar] at hlu ⊢
            split at hlu <;> split
            · exact hlu
            · contradiction
            · contradiction
            · exact ihe v hlu
    cases k with
    | zero =>
      simp only [VLCtx.lookupFVar, List.zip_cons_cons, List.reverse_cons, List.map_append,
        List.map_cons, List.map_nil, List.getElem_cons_zero, List.length_cons, Nat.add_sub_cancel,
        Nat.sub_zero]
      rw [hOut _ f p (fun e he => by
          rcases List.mem_map.mp he with ⟨_, _, rfl⟩; trivial)
        (fun e he hEq => by
          rcases List.mem_map.mp he with ⟨⟨g, _⟩, hg, rfl⟩
          injection hEq with hgEq; subst hgEq
          exact hnd.1 (List.of_mem_zip (List.mem_reverse.mp hg)).1)]
      simp [List.length_zip, show ps.length = fs.length by simpa using h.symm]
    | succ k' =>
      have hk' : k' < fs.length := Nat.lt_of_succ_lt_succ hk
      have ih := v2Obs_parCtx_lookupFVar fs ps (by simpa using h) hnd.2 k' hk'
      simp only [VLCtx.lookupFVar, List.zip_cons_cons, List.reverse_cons, List.map_append,
        List.map_cons, List.map_nil, List.getElem_cons_succ, List.length_cons]
      have hsub : fs.length + 1 - 1 - (k' + 1) = fs.length - 1 - k' := by omega
      rw [hsub]
      exact hSkip _ (fs[k']'hk') p (.bvar (fs.length - 1 - k')) ih

private def v2ObsLoopState (InBound : Nat → Prop) (budSub : VBudget)
    (env : Spec.VEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (rt pool st envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx :
      BitVec 64)
    (lvls rnm : BitVec 64)
    (isNz0 isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 : BitVec 32)
    (ta seen0 added0 idx0 min0 : List (BitVec 64)) (envData : LkDecodeEnvData) (pfxNm : LkName)
    (rest : Bag) (lps : List LkName) (lkIt : LkInductiveType) (okInd : List Nat → Prop)
    (lctxOk : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop)
    (F : Mem 64 → Prop) (k : Nat) (ngIdx lh ln cur i nidx sh : BitVec 64) (hs te : BitVec 32)
    (par : List (BitVec 64)) (H : LkHeapMap) (ext : AllocMap) (td : LkDecodeTcStateData)
    (lctxN lctxNSav : List (BitVec 64)) (Δ : VLCtx) (curE : LkExpr) (curV : VExpr)
    (parFids : List LkName) (parDomEs : List LkExpr)
    (params indices : List VExpr) (m : Mem 64) : Prop :=
  (nparams.toNat - i.toNat) + (16 - nidx.toNat) + 1 ≤ k ∧
  ngIdx.toNat + 5000000 + (nparams.toNat - i.toNat) + (16 - nidx.toNat) ≤ 0xFFFFFFFF ∧
  i.toNat ≤ nparams.toNat ∧ nidx.toNat ≤ 16 ∧ par.length = 16 ∧
  i.toNat = params.length ∧ nidx.toNat = indices.length ∧
  parFids.length = params.length ∧ parDomEs.length = params.length ∧ parFids.Nodup ∧
  Δ.toVCtx = indices.reverse ++ params.reverse ∧
  (hs = 0#32 → lctxNSav = lctxN ∧ nidx = 0#64 ∧ indices = [] ∧
    Δ = ⟨(parFids.zip params).reverse.map fun p => (some p.1, .vlam p.2)⟩) ∧
  (i.toNat < nparams.toNat → hs = 0#32) ∧
  LiveExprIn H cur curE ∧ lkExprLC curE ∧ v2ObsIsPiSort curE = true ∧
  TrExprS env lkenv lps Δ curE curV ∧ cur ≠ 0#64 ∧
  TrExprS env lkenv lps .empty lkIt.type (VExpr.foralls (params ++ indices) curV) ∧
  (∀ us, us.length = lps.length → okInd us →
    let v := fun j => us.getD j 0
    ∃ A, HasTypeCastB InBound budSub env oc lps.length v Δ.toVCtx curV A) ∧
  (∀ us, us.length = lps.length → okInd us →
    let v := fun j => us.getD j 0
    V2IndObsTeleWFCastB InBound budSub env oc lps.length v [] params ∧
    V2IndObsTeleWFCastB InBound budSub env oc lps.length v params.reverse indices) ∧
  LiveLctxChainMemSafe H lctxNSav (if hs ≠ 0#32 then sh else lh) ∧
  v2ObsLctxFreshAt pfxNm ngIdx H lctxN ∧ v2ObsLctxNoDup H lctxN ∧
  v2ObsLctxFreshAt pfxNm ngIdx H lctxNSav ∧ v2ObsLctxNoDup H lctxNSav ∧
  (∀ j (_hj : j < i.toNat) (hjl : j < par.length) (hjf : j < parFids.length)
      (hjd : j < parDomEs.length) (hjp : j < params.length),
    LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
    v2FvarInLctx H lctxNSav (parFids[j]'hjf) ∧
    v2ObsLctxFvarTy H lctxNSav (parFids[j]'hjf) (parDomEs[j]'hjd) ∧
    TrExprS env lkenv lps
      ⟨((parFids.take j).zip (params.take j)).reverse.map (fun p => (some p.1, .vlam p.2))⟩
      (parDomEs[j]'hjd) (params[j]'hjp)) ∧
  LiveLpsIn H lparams lps ∧
  LkInductiveType.Realizes H LkPersistMap.empty lkIt indType ∧
  LiveNameIn H indName lkIt.name ∧ LiveExprIn H origTy lkIt.type ∧
  LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty)
    lkIt.ctors ctors ∧
  LiveNameIn H ngPfx pfxNm ∧
  LiveNameIn H rnm (LkName.str lkIt.name "rec".toUTF8.toList) ∧
  LiveLevelsIn H lvls (lps.map LkLevel.param) ∧
  (let Rk := bagAdd (v2BagOfOptPtr ngPfx) rest
   HeapReach H (rcSupp Rk) lparams ∧ HeapReach H (rcSupp Rk) indType ∧
   HeapReach H (rcSupp Rk) indName ∧ HeapReach H (rcSupp Rk) origTy ∧
   HeapReach H (rcSupp Rk) ctors) ∧
  V2IndObsEnvTableAligned m envData lkenv ∧
  lctxOk H lctxN lh Δ ∧
  (let Rown := bagAdd (v2BagOfArrPrefix i.toNat par)
    (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))
   v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN
    (bagAdd (v2BagOfOptPtr cur) (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown))
    (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
      (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i
        (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
         cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
         cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
         cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
         cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
         v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F)))
    m)

private theorem v2Obs_checkTypeLoop_param {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx :
      BitVec 64}
    {lvls rnm : BitVec 64}
    {isNz0 isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 : BitVec 32}
    {ta seen0 added0 idx0 min0 : List (BitVec 64)} {envData : LkDecodeEnvData} {pfxNm : LkName}
    {rest : Bag} {lps : List LkName} {lkIt : LkInductiveType}
    {okInd : List Nat → Prop} {okV : List LkName → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {lctxOk : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop}
    {F : Mem 64 → Prop} {Γc : Env}
    {k : Nat} {ngIdx lh ln cur i nidx sh sn : BitVec 64} {hs te : BitVec 32}
    {par : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap} {td : LkDecodeTcStateData}
    {lctxN lctxNSav : List (BitVec 64)} {Δ : VLCtx} {un : LkName} {domE bdE : LkExpr}
    {bi : LkBinderInfo} {domV bdV : VExpr}
    {parFids : List LkName} {parDomEs : List LkExpr} {params indices : List VExpr} {m : Mem 64}
    (hCal : V2IndObsStage1Callees InBound budSub env oc lkenv rt pool lps okInd okV invH lctxOk Γc)
    (hst192 : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16)
    (hRnmNe : rnm ≠ 0#64) (hLvlsNe : lvls ≠ 0#64)
    (hUlt : i.ult nparams = true)
    (hTrDom : TrExprS env lkenv lps Δ domE domV)
    (hTrBd : TrExprS env lkenv lps (Δ.pushLam none domV) bdE bdV)
    (hPiDecomp : ∀ us, us.length = lps.length → okInd us →
      let v := fun j => us.getD j 0
      (∃ uA, InBound (uA.eval v) ∧
        HasTypeCastB InBound budSub env oc lps.length v Δ.toVCtx domV (.sort uA)) ∧
      (∃ uB, HasTypeCastB InBound budSub env oc lps.length v (domV :: Δ.toVCtx) bdV (.sort uB)))
    (hSt : v2ObsLoopState InBound budSub env oc lkenv rt pool st envRaw stRaw lparams nparams
      indType indName origTy ctors nctors ngPfx lvls rnm isNz0 isImp0 isK0 hasPrj0 hasEta0
      hasLE0 isRec0 ta seen0 added0 idx0 min0 envData pfxNm rest lps lkIt okInd lctxOk F (k + 1)
      ngIdx lh ln cur i nidx sh hs te par H ext td lctxN lctxNSav Δ (.forallE un domE bdE bi)
      (.forallE domV bdV) parFids parDomEs params indices m)
    (ih : ∀ {ngIdx' lh' ln' cur' i' nidx' sh' sn' hs' te' par' H' ext' td' lctxN' lctxNSav'
        Δ' curE' curV' parFids' parDomEs' params' indices' m'},
      v2ObsLoopState InBound budSub env oc lkenv rt pool st envRaw stRaw lparams nparams
        indType indName origTy ctors nctors ngPfx lvls rnm isNz0 isImp0 isK0 hasPrj0 hasEta0
        hasLE0 isRec0 ta seen0 added0 idx0 min0 envData pfxNm rest lps lkIt okInd lctxOk F k
        ngIdx' lh' ln' cur' i' nidx' sh' hs' te' par' H' ext' td' lctxN' lctxNSav' Δ' curE' curV'
        parFids' parDomEs' params' indices' m' →
      v2IndCheckTypeLoop Γc st rt
        (v2IndCheckTypeTail Γc st rt
          (v2ObsStage1TargetPost InBound budSub env oc lkenv rt pool st lps lkIt okInd))
        k cur' i' nidx' sh' sn' hs' m') :
    let Q := v2ObsStage1TargetPost InBound budSub env oc lkenv rt pool st lps lkIt okInd
    v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, cur, ()) (fun pfv m3 =>
      if pfv = 0#64 then v2IndCheckTypeTail Γc st rt Q cur i nidx sh sn hs 15#32 m3
      else v2Wr64 (st + 272#64 + i * 8#64) pfv (fun m4 =>
        v2Wr64 (st + 208#64) (i + 1#64) (fun m5 =>
          v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m6 =>
            v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, pfv, ())
              (fun inst m7 =>
                v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m8 =>
                  if inst = 0#64 then v2IndCheckTypeTail Γc st rt Q 0#64 i nidx sh sn hs 15#32 m8
                  else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ())
                    (fun cur' m9 =>
                      v2Call Γc "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m10 =>
                        if cur' = 0#64 then
                          v2Rd32 (st + 164#64) (fun te' =>
                            v2IndCheckTypeTail Γc st rt Q 0#64 i nidx sh sn hs te') m10
                        else v2IndCheckTypeLoop Γc st rt (v2IndCheckTypeTail Γc st rt Q)
                          k cur' (i + 1#64) nidx sh sn hs m10) m9) m8) m7) m6) m5) m4) m3) m := by
  have hCal' := hCal
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hDec,
    _, _, _, _, hLctxMono, _, _⟩ := hCal'
  obtain ⟨hk, hngB, hiLe, hniLe, hparL, hParLen, hIdxLen, hPfLen, hPdLen, hPfNd, hCtxEq,
    hIdxZero, hParPhase, hCurLive, hCurLc, hCurPiS, _, hCurNe, hCurV0, _, hTeleAll, hSavLctx,
    hFrN, hNdN, _, _, hParFvars, hLps, hIndT, hIndNm, hOrig, hCtors, hPfx, hRnm, hLvls,
    hRkeepReach, hAl, hLctx, hPre⟩ := hSt
  let Q := v2ObsStage1TargetPost InBound budSub env oc lkenv rt pool st lps lkIt okInd
  let Rown := bagAdd (v2BagOfArrPrefix i.toNat par)
    (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))
  let Frest := cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
    cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
    cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
    cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
    cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
    v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
  let Flp (ngV iV : BitVec 64) (parV : List (BitVec 64)) :=
    v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngV 0#64 parV ta
      (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 iV Frest)
  have hiLt : i.toNat < nparams.toNat := by
    simpa [BitVec.ult, decide_eq_true_eq] using hUlt
  have hhs0 : hs = 0#32 := hParPhase hiLt
  obtain ⟨hSavEq, hNi0, hIdxNil, hΔEq⟩ := hIdxZero hhs0
  subst hhs0; subst lctxNSav; subst hNi0; subst hIdxNil
  simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hPre hSavLctx
  let Rrest0 := bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix i.toNat par)
    (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls) rest)))
  have hPreMk : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest0)
      (sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
         cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
         cell64 (st + 216#64) 0#64 ⋆ array64 (st + 272#64) par ⋆
         array64 (st + 2096#64) ta ⋆
         v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i Frest)) m := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hPre
    have hEqB : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest0))) =
        bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr cur) Rown))) := by
      funext q; simp only [Rrest0, Rown, bagAdd]; omega
    refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, hEqB ▸ a9, ?_, ?_, ?_⟩
    · exact v2Obs_extSplit_dom_eq a10 fun q mx hmx h1 => h1 mx (by
        unfold v2IndTcOuterMem at hmx ⊢; unfold v2IndPosExtraMem; fperm hmx)
    · exact fun q c hq mx hmx => a11 q c hq mx (by
        unfold v2IndTcSliceMem v2IndTcOuterMem at hmx ⊢; unfold v2IndPosExtraMem; fperm hmx)
    · unfold v2IndTcSliceMem v2IndTcOuterMem at a12 ⊢
      unfold v2IndPosExtraMem at a12; fperm a12
  have hCurR0 : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag Rrest0))) cur :=
    TwoZoneReach.root (by
      simp only [Rrest0, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
      simp only [bagSingle, ↓reduceIte]; omega)
  refine v2Call1_mono (v2Obs_mkLocalFor_val_step (A := domV) hCal hst192 (by omega) hPfx
    hCurLive hCurR0 hLctx hFrN hNdN hPreMk)
    fun pfv m3 ⟨H1, lh1, ln1, ngIdx1, lctxN1, hLe01, hNg1, hFr1, hNd1, hPre1, hfv0, hfvNe⟩ => ?_
  by_cases hpfv0 : pfv = 0#64
  · rw [ite_eq_left hpfv0]
    have hPre1' : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te H1 ext envData td lctxN1
        (bagAdd (v2BagOfOptPtr cur) (if (0#32 : BitVec 32) ≠ 0#32 then
          bagAdd (v2BagOfOptPtr sh) Rown else Rown))
        (Flp ngIdx1 i par) m3 := by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hPre1
      subst hpfv0
      have hEqB : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh1)
          (bagAdd (v2BagOfOptPtr cur) (if (0#32 : BitVec 32) ≠ 0#32 then
            bagAdd (v2BagOfOptPtr sh) Rown else Rown)))) =
          bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh1)
            (bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfOptPtr ngPfx) Rrest0)))) := by
        funext q; simp only [Rrest0, Rown, bagAdd, v2BagOfOptPtr, ne_eq, not_true_eq_false,
          ↓reduceIte, bagEmpty]; omega
      refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, hEqB ▸ a9, ?_, ?_, ?_⟩
      · exact v2Obs_extSplit_dom_eq a10 fun q mx hmx h1 => h1 mx (by
          unfold Flp v2IndTcOuterMem v2IndPosExtraMem at hmx
          unfold v2IndTcOuterMem; fperm hmx)
      · exact fun q c hq mx hmx => a11 q c hq mx (by
          unfold Flp v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hmx
          unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hmx)
      · unfold v2IndTcSliceMem v2IndTcOuterMem at a12 ⊢
        unfold Flp v2IndPosExtraMem; fperm a12
    exact v2Obs_checkTypeTail_err (Q := Q) (i := i) (sn := sn) (nidx := 0#64) hDec
      (by decide : (15#32 : BitVec 32) ≠ 0#32) (fun _ h0 => absurd h0 (by decide)) hPre1'
  · rw [ite_eq_right hpfv0]
    obtain ⟨fid, hFvL1, hLctxN1Eq, hFvMem1, hTyDom1, hFreshDom, hFresh, hLctx1⟩ := hfvNe hpfv0
    have hiPar : i.toNat < par.length := by omega
    obtain ⟨Rarr, hArr1, hArr2⟩ :=
      v2Obs_array64_split_idx par (st + 272#64) i.toNat hiPar pfv
    have hOffEq : st + 272#64 + i * 8#64 =
        st + 272#64 + BitVec.ofNat 64 (i.toNat * 8) := rfl
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hPre1
    have hm3Wr1 : (cell64 (st + 272#64 + i * 8#64) (par[i.toNat]'hiPar) ⋆
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
         td.mem (H1, ext) stRaw rt pool envRaw ⋆ envData.mem (H1, ext) envRaw ⋆
         cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
         sfLocalCtxMem (st + 168#64) lh1 ln1 pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
         sfNameGenMem (st + 192#64) ngPfx ngIdx1 ⋆ cell64 (st + 8#64) pool ⋆
         cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
         cell64 (st + 104#64) 0#64 ⋆ cell64 (st + 216#64) 0#64 ⋆ Rarr ⋆
         array64 (st + 2096#64) ta ⋆
         v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i Frest)) m3 := by
      unfold v2IndTcSliceMem v2IndTcOuterMem at a12; rw [hArr1, ← hOffEq] at a12; fperm a12
    refine ⟨par[i.toNat]'hiPar, _, hm3Wr1, fun m4 hm4 => ?_⟩
    have hm4Wr2 : (cell64 (st + 208#64) i ⋆
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
         td.mem (H1, ext) stRaw rt pool envRaw ⋆ envData.mem (H1, ext) envRaw ⋆
         cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
         sfLocalCtxMem (st + 168#64) lh1 ln1 pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
         sfNameGenMem (st + 192#64) ngPfx ngIdx1 ⋆ cell64 (st + 8#64) pool ⋆
         cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
         cell64 (st + 104#64) 0#64 ⋆ cell64 (st + 216#64) 0#64 ⋆
         array64 (st + 272#64) (par.set i.toNat pfv) ⋆ array64 (st + 2096#64) ta ⋆
         cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆
         cell64 (st + 96#64) lvls ⋆ cell64 (st + 112#64) 0#64 ⋆
         cell64 (st + 128#64) rnm ⋆ cell (t := i32) (st + 136#64) isNz0 ⋆ Frest)) m4 := by
      unfold v2CtExtraMem at hm4; rw [hArr2, ← hOffEq]; fperm hm4
    refine ⟨i, _, hm4Wr2, fun m5 hm5 => ?_⟩
    let par1 := par.set i.toNat pfv
    let i1 := i + 1#64
    have hi1Nat : i1.toNat = i.toNat + 1 := by
      dsimp only [i1]; rw [BitVec.toNat_add]; simp; omega
    let Rown1 := bagAdd (v2BagOfArrPrefix i1.toNat par1)
      (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))
    have hPre5 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te H1 ext envData td lctxN1
        (bagAdd (v2BagOfOptPtr cur) Rown1) (Flp ngIdx1 i1 par1) m5 := by
      have hEqB : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh1)
          (bagAdd (v2BagOfOptPtr cur) Rown1))) =
          bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh1)
            (bagAdd (v2BagOfOptPtr pfv) (bagAdd (v2BagOfOptPtr ngPfx) Rrest0)))) := by
        funext q; simp only [Rown1, par1, hi1Nat, v2_bagOfArrPrefix_set_append hiPar,
          Rrest0, bagAdd]; omega
      have hSp5 : v2ExtFramedSplit ext 0#64 stRaw envRaw envData td
          (v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 te (Flp ngIdx1 i1 par1)) :=
        v2Obs_extSplit_dom_eq a10 fun q mx hmx h1 =>
          v2Obs_cell64_dom_eq (st + 272#64 + i * 8#64) (par[i.toNat]'hiPar) pfv
            (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
              cell (t := i32) (st + 164#64) te ⋆ sfLocalCtxMem (st + 168#64) lh1 ln1 pool ⋆
              sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
              sfNameGenMem (st + 192#64) ngPfx ngIdx1 ⋆ cell64 (st + 8#64) pool ⋆
              cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
              cell64 (st + 104#64) 0#64 ⋆ cell64 (st + 216#64) 0#64 ⋆ Rarr ⋆
              array64 (st + 2096#64) ta ⋆
              v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i1 Frest) mx
            (by unfold Flp v2IndTcOuterMem v2IndPosExtraMem at hmx
                rw [hArr2, ← hOffEq] at hmx; fperm hmx) fun mA hmA =>
            v2Obs_cell64_dom_eq (st + 208#64) i i1
              (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
                cell (t := i32) (st + 164#64) te ⋆
                sfLocalCtxMem (st + 168#64) lh1 ln1 pool ⋆
                sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                sfNameGenMem (st + 192#64) ngPfx ngIdx1 ⋆ cell64 (st + 8#64) pool ⋆
                cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
                cell64 (st + 104#64) 0#64 ⋆ cell64 (st + 216#64) 0#64 ⋆
                array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
                cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆
                cell64 (st + 96#64) lvls ⋆ cell64 (st + 112#64) 0#64 ⋆
                cell64 (st + 128#64) rnm ⋆ cell (t := i32) (st + 136#64) isNz0 ⋆ Frest) mA
              (by unfold v2CtExtraMem at hmA; rw [hArr1, ← hOffEq]; fperm hmA)
              fun mB hmB => h1 mB (by unfold v2IndTcOuterMem v2CtExtraMem; fperm hmB)
      refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, hEqB ▸ a9, hSp5,
        fun q c hq mx hmx => v2ExtFramed_of_split (H := H1) (rt := rt) (pool := pool)
          hSp5 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
        by unfold Flp v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem
           fperm hm5⟩
    have hCurL1 : LiveExprIn H1 cur (.forallE un domE bdE bi) :=
      liveExprIn_mono_on hLe01 (heapClosed_reach H _)
        (TwoZoneReach.root (by
          simp only [Rrest0, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
          simp only [bagSingle, ↓reduceIte]; omega)) hCurLive
    have hFvR1 : HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr cur) Rown1))))) pfv :=
      TwoZoneReach.root (by
        have hpos : 0 < v2BagOfArrPrefix i1.toNat par1 pfv := by
          rw [hi1Nat, v2_bagOfArrPrefix_set_append hiPar]; simp only [bagAdd, v2BagOfOptPtr]
          rw [ite_eq_right hpfv0]; simp only [bagSingle, ↓reduceIte]; omega
        simp only [Rown1, rcSupp, bagAdd]; omega)
    refine v2Obs_loop_open_whnf (decFv := false) hCal hCurL1 hCurPiS hCurLc hCurNe hTrBd
      (fun us hlen hok => (hPiDecomp us hlen hok).2) hFvL1 hpfv0 hFvR1 hFresh
      hPre5
      (fun H3 m8 hP3 => v2Obs_checkTypeTail_err (Q := Q) (i := i) (sn := sn) (nidx := 0#64)
        hDec (by decide : (15#32 : BitVec 32) ≠ 0#32)
        (fun _ h0 => absurd h0 (by decide)) (by
          have hEq : bagAdd (v2BagOfOptPtr 0#64)
              (if (0#32 : BitVec 32) ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown1
               else Rown1) = Rown1 := by
            funext q; simp only [bagAdd, v2BagOfOptPtr, ne_eq, not_true_eq_false,
              ↓reduceIte, bagEmpty]; omega
          rw [hEq]; exact hP3))
      (fun te' H5 ext4 td4 m10 hteNe hP5 =>
        v2Obs_checkTypeTail_err (Q := Q) (i := i) (sn := sn) (nidx := 0#64)
          hDec hteNe (fun _ h0 => absurd h0 hteNe) (by
            have hEq : bagAdd (v2BagOfOptPtr 0#64)
                (if (0#32 : BitVec 32) ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown1
                 else Rown1) = Rown1 := by
              funext q; simp only [bagAdd, v2BagOfOptPtr, ne_eq, not_true_eq_false,
                ↓reduceIte, bagEmpty]; omega
            rw [hEq]; exact hP5))
      (fun cur' te' H5 ext4 td4 m10 hc'Ne hLe15 hCur'L hCur'Lc hCur'PiS hCur'Tr
          hCur'Ty hPre10 => ?_)
    have hLe05R : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag
        (bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
          (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) H H5 :=
      LkHeapLeOn.trans
        (hLe01.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [Rrest0, rcSupp, bagAdd] at hq ⊢; omega) hp)
        (hLe15.anti fun p hp => heapReach_mono_roots
          (fun q hq => by
            simp only [par1, hi1Nat, v2_bagOfArrPrefix_set_append hiPar, rcSupp,
              bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H _)
            (hLe01.anti fun p' hp' => heapReach_mono_roots
              (fun q hq => by simp only [Rrest0, rcSupp, bagAdd] at hq ⊢; omega) hp')
            (fun _ hq => TwoZoneReach.root hq) p hp))
    have hLe05Rk : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest))) H H5 :=
      hLe05R.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
    have hAl10 : V2IndObsEnvTableAligned m10 envData lkenv := by
      obtain ⟨_, _, _, hEnv0, _, _, _, _, hInv0, _, _, hm0⟩ := hPre
      obtain ⟨_, _, _, _, _, _, _, _, hInv10, _, _, hm10⟩ := hPre10
      have hInv0S : v2HeapInv H (bagAdd envData.bag (bagAdd td.bag
          (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur) Rown)))) := by
        have hEq : bagAdd envData.bag (bagAdd td.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr cur) Rown))) =
            bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr cur) Rown))) := by
          funext q; simp only [bagAdd]; omega
        exact hEq ▸ hInv0
      have hInv10S : v2HeapInv H5 (bagAdd envData.bag (bagAdd td4.bag
          (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr cur') Rown1)))) := by
        have hEq : bagAdd envData.bag (bagAdd td4.bag (bagAdd (v2BagOfOptPtr lh1)
            (bagAdd (v2BagOfOptPtr cur') Rown1))) =
            bagAdd td4.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh1)
              (bagAdd (v2BagOfOptPtr cur') Rown1))) := by
          funext q; simp only [bagAdd]; omega
        exact hEq ▸ hInv10
      exact v2Obs_envTableAligned_of_leOn hEnv0
        (hLe05R.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
        hInv0S hInv10S
        (by unfold v2IndTcSliceMem at hm0; fperm hm0)
        (by unfold v2IndTcSliceMem at hm10; fperm hm10) hAl
    have hLctx10 : lctxOk H5 lctxN1 lh1 (Δ.pushLam (some fid) domV) := by
      cases a8 with
      | nil =>
        have h1 : HeapReach H1 (rcSupp (bagAdd envData.bag
            (bagAdd (v2BagOfOptPtr 1#64) Rown1))) 1#64 :=
          TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr,
              show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte, bagSingle]; omega)
        exact hLctxMono hLe15 (heapClosed_reach H1 _) h1 hLctx1
      | cons _ hc _ _ =>
        have h1 : HeapReach H1 (rcSupp (bagAdd envData.bag
            (bagAdd (v2BagOfOptPtr lh1) Rown1))) lh1 :=
          TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
            simp only [bagSingle, ↓reduceIte]; omega)
        exact hLctxMono hLe15 (heapClosed_reach H1 _) h1 hLctx1
    have hLh1R := v2Obs_s1_lctx_lhR a8
      (R := bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh1) Rown1))
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
    have hWf5 : LkHeapWf H5 := hPre10.2.2.2.2.2.2.2.2.1.1.1
    have hFr10 : v2ObsLctxFreshAt pfxNm ngIdx1 H5 lctxN1 :=
      v2ObsLctxFreshAt_mono hLe15 hWf5 a8 hLh1R (Nat.le_refl _) hFr1
    have hNd10 : v2ObsLctxNoDup H5 lctxN1 :=
      v2ObsLctxNoDup_mono hLe15 hWf5 a8 hLh1R hNd1
    have hPfNd1 : (parFids ++ [fid]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hPfNd, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
        fun x hx y hy hxy => ?_⟩
      simp only [List.mem_singleton] at hy; subst hy; subst hxy
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      have hTyJ := (hParFvars j (by omega) (by omega) hj (by omega) (by omega)).2.2.1
      exact hFreshDom _ _ hTyJ rfl
    have hParFvars10 := v2Obs_s1_param_fvars_step hiPar hi1Nat hParLen hPfLen hPdLen
      hLctxN1Eq hΔEq hSavLctx a8 hLe01 hLe15 hLe05R
      (by have hpos : 0 < v2BagOfArrPrefix i1.toNat par1 pfv := by
            rw [hi1Nat, v2_bagOfArrPrefix_set_append hiPar]
            simp only [bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hpfv0]
            simp only [bagSingle, ↓reduceIte]; omega
          simp only [bagAdd]; omega)
      hFvL1 hFvMem1 hTyDom1 hTrDom hParFvars
    have hNg1B : ngIdx1.toNat + 5000000 + (nparams.toNat - i1.toNat) +
        (16 - (0#64 : BitVec 64).toNat) ≤ 0xFFFFFFFF := by
      rcases hNg1 with rfl | rfl
      · omega
      · have hadd : (ngIdx + 1#64).toNat = ngIdx.toNat + 1 := by
          rw [BitVec.toNat_add]; simp; omega
        omega
    have hTele10 : ∀ us, us.length = lps.length → okInd us →
        let v := fun j => us.getD j 0
        V2IndObsTeleWFCastB InBound budSub env oc lps.length v [] (params ++ [domV]) ∧
        V2IndObsTeleWFCastB InBound budSub env oc lps.length v (params ++ [domV]).reverse
          [] := fun us hlen hok => by
      refine ⟨?_, trivial⟩
      have ⟨uA, hBuA, hTyA⟩ := (hPiDecomp us hlen hok).1
      rw [hCtxEq, List.reverse_nil, List.nil_append] at hTyA
      exact v2Obs_teleWFCastB_append (hTeleAll us hlen hok).1 hBuA
        (by simpa [List.append_nil] using hTyA)
    have hCurV0Next : TrExprS env lkenv lps .empty lkIt.type
        (VExpr.foralls ((params ++ [domV]) ++ []) bdV) := by
      rw [List.append_nil, v2Obs_foralls_snoc_w]
      simpa only [List.append_nil] using hCurV0
    have hΔNext : Δ.pushLam (some fid) domV =
        ⟨((parFids ++ [fid]).zip (params ++ [domV])).reverse.map
          fun p => (some p.1, .vlam p.2)⟩ := by
      rw [hΔEq, List.zip_append (by omega), List.zip_cons_cons, List.zip_nil_right,
        List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons]
      rfl
    obtain ⟨hLpsN, hIndTN, hIndNmN, hOrigN, hCtorsN, hPfxN, hRkN⟩ :=
      v2Obs_s1_lift_keep hLe05Rk hLps hIndT hIndNm hOrig hCtors hPfx hRkeepReach
    exact ih (ngIdx' := ngIdx1) (lh' := lh1) (ln' := ln1) (cur' := cur')
      (i' := i1) (nidx' := 0#64) (sh' := sh) (sn' := sn) (hs' := 0#32) (te' := te')
      (par' := par1) (H' := H5) (ext' := ext4) (td' := td4) (lctxN' := lctxN1)
      (lctxNSav' := lctxN1) (Δ' := Δ.pushLam (some fid) domV)
      (curE' := bdE.instantiatePure 0 [.fvar fid] false) (curV' := bdV)
      (parFids' := parFids ++ [fid]) (parDomEs' := parDomEs ++ [domE])
      (params' := params ++ [domV]) (indices' := []) (m' := m10)
      ⟨by omega, hNg1B, by omega, by decide, by simp [par1, hparL],
       by simp [hi1Nat, hParLen], rfl, by simp [hPfLen], by simp [hPdLen], hPfNd1,
       by rw [VLCtx.toVCtx, VLCtx.pushLam, vLCtxToVCtx]; change domV :: Δ.toVCtx = _; rw [hCtxEq]
          simp,
       fun _ => ⟨rfl, rfl, rfl, hΔNext⟩, fun _ => rfl, hCur'L, hCur'Lc, hCur'PiS, hCur'Tr, hc'Ne,
       hCurV0Next, fun us hlen hok => hCur'Ty us hlen hok, hTele10,
       by simp only [ne_eq, not_true_eq_false, ↓reduceIte]; exact hPre10.2.2.2.2.2.2.2.1,
       hFr10, hNd10, hFr10, hNd10, hParFvars10,
       hLpsN, hIndTN, hIndNmN, hOrigN, hCtorsN, hPfxN,
       liveNameIn_mono_on hLe05R (heapClosed_reach H _) (TwoZoneReach.root (by
         simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hRnmNe]
         simp only [bagSingle, ↓reduceIte]; omega)) hRnm,
       v2Obs_listRealizes_monoOn_s1 (P := fun H p u => LiveLevelIn H u p)
         hLe05R (heapClosed_reach H _)
         (fun _ _ hS hl => liveLevelIn_mono_on hLe05R (heapClosed_reach H _) hS hl)
         (TwoZoneReach.root (by
           simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLvlsNe]
           simp only [bagSingle, ↓reduceIte]; omega)) hLvls,
       hRkN, hAl10, hLctx10,
       by dsimp only; rw [ite_eq_right (by decide : ¬ ((0#32 : BitVec 32) ≠ 0#32))]; exact hPre10⟩

private theorem v2Obs_checkTypeLoop_idx {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx :
      BitVec 64}
    {lvls rnm : BitVec 64}
    {isNz0 isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 : BitVec 32}
    {ta seen0 added0 idx0 min0 : List (BitVec 64)} {envData : LkDecodeEnvData} {pfxNm : LkName}
    {rest : Bag} {lps : List LkName} {lkIt : LkInductiveType}
    {okInd : List Nat → Prop} {okV : List LkName → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {lctxOk : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop}
    {F : Mem 64 → Prop} {Γc : Env}
    {k : Nat} {ngIdx lh ln cur i nidx sh sh1 sn1 : BitVec 64} {hs hs1 te : BitVec 32}
    {par : List (BitVec 64)} {H Hs : LkHeapMap} {ext : AllocMap} {td : LkDecodeTcStateData}
    {lctxN lctxNSav : List (BitVec 64)} {Δ : VLCtx} {un : LkName} {domE bdE : LkExpr}
    {bi : LkBinderInfo} {domV bdV : VExpr}
    {parFids : List LkName} {parDomEs : List LkExpr} {params indices : List VExpr}
    {m ms : Mem 64}
    (hCal : V2IndObsStage1Callees InBound budSub env oc lkenv rt pool lps okInd okV invH lctxOk Γc)
    (hst192 : st + 192#64 ≠ 0#64) (hRnmNe : rnm ≠ 0#64) (hLvlsNe : lvls ≠ 0#64)
    (hiEq : i = nparams) (hhs1 : hs1 ≠ 0#32)
    (hTrBd : TrExprS env lkenv lps (Δ.pushLam none domV) bdE bdV)
    (hPiDecomp : ∀ us, us.length = lps.length → okInd us →
      let v := fun j => us.getD j 0
      (∃ uA, InBound (uA.eval v) ∧
        HasTypeCastB InBound budSub env oc lps.length v Δ.toVCtx domV (.sort uA)) ∧
      (∃ uB, HasTypeCastB InBound budSub env oc lps.length v (domV :: Δ.toVCtx) bdV (.sort uB)))
    (hSt : v2ObsLoopState InBound budSub env oc lkenv rt pool st envRaw stRaw lparams nparams
      indType indName origTy ctors nctors ngPfx lvls rnm isNz0 isImp0 isK0 hasPrj0 hasEta0
      hasLE0 isRec0 ta seen0 added0 idx0 min0 envData pfxNm rest lps lkIt okInd lctxOk F (k + 1)
      ngIdx lh ln cur i nidx sh hs te par H ext td lctxN lctxNSav Δ (.forallE un domE bdE bi)
      (.forallE domV bdV) parFids parDomEs params indices m)
    (hLe0s : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur)
        (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
            (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
         else bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
          (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))))) H Hs)
    (hSavS : LiveLctxChainMemSafe Hs lctxNSav sh1)
    (hPreS : v2IndTcPre st rt pool envRaw stRaw lh ln te Hs ext envData td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh1)
        (bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
          (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
        (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
           cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
           cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
           cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
           cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
           v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F)))
      ms)
    (hAlS : V2IndObsEnvTableAligned ms envData lkenv)
    (ih : ∀ {ngIdx' lh' ln' cur' i' nidx' sh' sn' hs' te' par' H' ext' td' lctxN' lctxNSav'
        Δ' curE' curV' parFids' parDomEs' params' indices' m'},
      v2ObsLoopState InBound budSub env oc lkenv rt pool st envRaw stRaw lparams nparams
        indType indName origTy ctors nctors ngPfx lvls rnm isNz0 isImp0 isK0 hasPrj0 hasEta0
        hasLE0 isRec0 ta seen0 added0 idx0 min0 envData pfxNm rest lps lkIt okInd lctxOk F k
        ngIdx' lh' ln' cur' i' nidx' sh' hs' te' par' H' ext' td' lctxN' lctxNSav' Δ' curE' curV'
        parFids' parDomEs' params' indices' m' →
      v2IndCheckTypeLoop Γc st rt
        (v2IndCheckTypeTail Γc st rt
          (v2ObsStage1TargetPost InBound budSub env oc lkenv rt pool st lps lkIt okInd))
        k cur' i' nidx' sh' sn' hs' m') :
    let Q := v2ObsStage1TargetPost InBound budSub env oc lkenv rt pool st lps lkIt okInd
    (if ¬ (nidx.ult 16#64 = true) then
      v2IndCheckTypeTail Γc st rt Q cur i nidx sh1 sn1 hs1 13#32 ms
     else v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, cur, ())
      (fun lfv m4 =>
        if lfv = 0#64 then v2IndCheckTypeTail Γc st rt Q cur i nidx sh1 sn1 hs1 15#32 m4
        else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m5 =>
          v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, lfv, ())
            (fun inst m6 =>
              v2Call Γc "lk_dec" [i64, i64] [i32] (rt, lfv, ()) (fun _ m7 =>
                v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m8 =>
                  if inst = 0#64 then v2IndCheckTypeTail Γc st rt Q 0#64 i nidx sh1 sn1 hs1 15#32 m8
                  else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ())
                    (fun cur' m9 =>
                      v2Call Γc "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m10 =>
                        if cur' = 0#64 then
                          v2Rd32 (st + 164#64) (fun te' =>
                            v2IndCheckTypeTail Γc st rt Q 0#64 i nidx sh1 sn1 hs1 te') m10
                        else v2IndCheckTypeLoop Γc st rt (v2IndCheckTypeTail Γc st rt Q)
                          k cur' i (nidx + 1#64) sh1 sn1 hs1 m10) m9) m8) m7) m6) m5) m4) ms) := by
  have hCal' := hCal
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hDec,
    _, _, _, _, hLctxMono, _, _⟩ := hCal'
  obtain ⟨hk, hngB, hiLe, _, hparL, hParLen, hIdxLen, hPfLen, hPdLen, hPfNd, hCtxEq, _, _,
    hCurLive, hCurLc, hCurPiS, _, hCurNe, hCurV0, _, hTeleAll, hSavLctx, hFrN, hNdN, hFrSav,
    hNdSav, hParFvars, hLps, hIndT, hIndNm, hOrig, hCtors, hPfx, hRnm, hLvls, hRkeepReach,
    _, hLctx, hPre⟩ := hSt
  let Q := v2ObsStage1TargetPost InBound budSub env oc lkenv rt pool st lps lkIt okInd
  let Rown := bagAdd (v2BagOfArrPrefix i.toNat par)
    (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))
  let Frest := cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
    cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
    cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
    cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
    cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
    v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
  let Flp (ngV iV : BitVec 64) (parV : List (BitVec 64)) :=
    v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngV 0#64 parV ta
      (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 iV Frest)
  by_cases hni16 : ¬ (nidx.ult 16#64 = true)
  · rw [ite_eq_left hni16]
    exact v2Obs_checkTypeTail_err (Q := Q) (i := i) (sn := sn1) (nidx := nidx) hDec
      (by decide : (13#32 : BitVec 32) ≠ 0#32) (fun _ h0 => absurd h0 (by decide))
      (by simpa only [ite_eq_left hhs1] using hPreS)
  · rw [ite_eq_right hni16]
    have hniLt : nidx.toNat < 16 := by
      have h := Classical.not_not.mp hni16
      simpa [BitVec.ult, decide_eq_true_eq] using h
    let RrestS := bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh1)
      (bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
        (bagAdd (v2BagOfOptPtr lvls) rest))))
    have hPreMk : v2IndTcPre st rt pool envRaw stRaw lh ln te Hs ext envData td lctxN
        (bagAdd (v2BagOfOptPtr ngPfx) RrestS)
        (sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆
          (cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
           cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
           cell64 (st + 216#64) 0#64 ⋆ array64 (st + 272#64) par ⋆
           array64 (st + 2096#64) ta ⋆
           v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i Frest)) ms := by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hPreS
      have hEqB : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) RrestS))) =
          bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh1) Rown)))) := by
        funext q; simp only [RrestS, Rown, bagAdd]; omega
      refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, hEqB ▸ a9, ?_, ?_, ?_⟩
      · exact v2Obs_extSplit_dom_eq a10 fun q mx hmx h1 => h1 mx (by
          unfold v2IndTcOuterMem at hmx ⊢; unfold v2IndPosExtraMem; fperm hmx)
      · exact fun q c hq mx hmx => a11 q c hq mx (by
          unfold v2IndTcSliceMem v2IndTcOuterMem at hmx ⊢
          unfold v2IndPosExtraMem; fperm hmx)
      · unfold v2IndTcSliceMem v2IndTcOuterMem at a12 ⊢
        unfold v2IndPosExtraMem at a12; fperm a12
    have hPfxS : LiveNameIn Hs ngPfx pfxNm :=
      liveNameIn_mono_on hLe0s (heapClosed_reach H _) (by
        have hNe : ngPfx ≠ 0#64 := by
          cases pfxNm with
          | anonymous => rw [hPfx]; decide
          | str _ _ => rcases hPfx with ⟨_, _, hc, _, _⟩; exact hc.1
          | num _ _ => rcases hPfx with ⟨_, _, hc, _, _⟩; exact hc.1
        exact TwoZoneReach.root (by
          by_cases hhs : hs ≠ 0#32
          · rw [ite_eq_left hhs]; simp only [rcSupp, bagAdd, v2BagOfOptPtr]
            rw [ite_eq_right hNe]; simp only [bagSingle, ↓reduceIte]; omega
          · rw [ite_eq_right hhs]; simp only [rcSupp, bagAdd, v2BagOfOptPtr]
            rw [ite_eq_right hNe]; simp only [bagSingle, ↓reduceIte]; omega)) hPfx
    have hCurS : LiveExprIn Hs cur (.forallE un domE bdE bi) :=
      liveExprIn_mono_on hLe0s (heapClosed_reach H _) (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
        simp only [bagSingle, ↓reduceIte]; omega)) hCurLive
    have hCurRS : HeapReach Hs (rcSupp (bagAdd td.bag (bagAdd envData.bag RrestS))) cur :=
      TwoZoneReach.root (by
        simp only [RrestS, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
        simp only [bagSingle, ↓reduceIte]; omega)
    have hLctxS : lctxOk Hs lctxN lh Δ := by
      cases hPre.2.2.2.2.2.2.2.1 with
      | nil =>
        have h1 : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
            (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr cur)
              (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown))))))
            1#64 :=
          TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr,
              show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte, bagSingle]; omega)
        exact hLctxMono hLe0s (heapClosed_reach H _) h1 hLctx
      | cons _ hc _ _ =>
        have h1 : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
            (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur)
              (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown)))))) lh :=
          TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
            simp only [bagSingle, ↓reduceIte]; omega)
        exact hLctxMono hLe0s (heapClosed_reach H _) h1 hLctx
    have hLh0R : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur)
          (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown)))))) lh := fun hne => by
      cases hPre.2.2.2.2.2.2.2.1 with
      | nil => exact absurd rfl hne
      | cons _ hc _ _ =>
        exact TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
          simp only [bagSingle, ↓reduceIte]; omega)
    have hWfS : LkHeapWf Hs := hPreS.2.2.2.2.2.2.2.2.1.1.1
    have hFrNS : v2ObsLctxFreshAt pfxNm ngIdx Hs lctxN :=
      v2ObsLctxFreshAt_mono hLe0s hWfS hPre.2.2.2.2.2.2.2.1 hLh0R (Nat.le_refl _) hFrN
    have hNdNS : v2ObsLctxNoDup Hs lctxN :=
      v2ObsLctxNoDup_mono hLe0s hWfS hPre.2.2.2.2.2.2.2.1 hLh0R hNdN
    refine v2Call1_mono (v2Obs_mkLocalFor_val_step (A := domV) hCal hst192 (by omega) hPfxS
      hCurS hCurRS hLctxS hFrNS hNdNS hPreMk)
      fun lfv m4 ⟨H1, lh1, ln1, ngIdx1, lctxN1, hLeS1, hNg1, hFr1, hNd1, hPre1, hfv0, hfvNe⟩ => ?_
    by_cases hlfv0 : lfv = 0#64
    · rw [ite_eq_left hlfv0]
      have hPre1' : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te H1 ext envData td lctxN1
          (bagAdd (v2BagOfOptPtr cur) (if hs1 ≠ 0#32 then
            bagAdd (v2BagOfOptPtr sh1) Rown else Rown))
          (Flp ngIdx1 i par) m4 := by
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hPre1
        subst hlfv0
        have hEqB : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh1)
            (bagAdd (v2BagOfOptPtr cur) (if hs1 ≠ 0#32 then
              bagAdd (v2BagOfOptPtr sh1) Rown else Rown)))) =
            bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh1)
              (bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfOptPtr ngPfx) RrestS)))) := by
          funext q; rw [ite_eq_left hhs1]
          simp only [RrestS, Rown, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
        refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, hEqB ▸ a9, ?_, ?_, ?_⟩
        · exact v2Obs_extSplit_dom_eq a10 fun q mx hmx h1 => h1 mx (by
            unfold Flp v2IndTcOuterMem v2IndPosExtraMem at hmx
            unfold v2IndTcOuterMem; fperm hmx)
        · exact fun q c hq mx hmx => a11 q c hq mx (by
            unfold Flp v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hmx
            unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hmx)
        · unfold v2IndTcSliceMem v2IndTcOuterMem at a12 ⊢
          unfold Flp v2IndPosExtraMem; fperm a12
      exact v2Obs_checkTypeTail_err (Q := Q) (i := i) (sn := sn1) (nidx := nidx) hDec
        (by decide : (15#32 : BitVec 32) ≠ 0#32)
        (fun _ h0 => absurd h0 (by decide)) hPre1'
    · rw [ite_eq_right hlfv0]
      obtain ⟨fid, hFvL1, _, _, _, _, hFresh, hLctx1⟩ := hfvNe hlfv0
      have hPre1' : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te H1 ext envData td lctxN1
          (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr lfv)
            (bagAdd (v2BagOfOptPtr sh1) Rown))) (Flp ngIdx1 i par) m4 := by
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hPre1
        have hEqB : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh1)
            (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr lfv)
              (bagAdd (v2BagOfOptPtr sh1) Rown))))) =
            bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh1)
              (bagAdd (v2BagOfOptPtr lfv) (bagAdd (v2BagOfOptPtr ngPfx) RrestS)))) := by
          funext q; simp only [RrestS, Rown, bagAdd]; omega
        refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, hEqB ▸ a9, ?_, ?_, ?_⟩
        · exact v2Obs_extSplit_dom_eq a10 fun q mx hmx h1 => h1 mx (by
            unfold Flp v2IndTcOuterMem v2IndPosExtraMem at hmx
            unfold v2IndTcOuterMem; fperm hmx)
        · exact fun q c hq mx hmx => a11 q c hq mx (by
            unfold Flp v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hmx
            unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hmx)
        · unfold v2IndTcSliceMem v2IndTcOuterMem at a12 ⊢
          unfold Flp v2IndPosExtraMem; fperm a12
      have hCurL1 : LiveExprIn H1 cur (.forallE un domE bdE bi) :=
        liveExprIn_mono_on hLeS1 (heapClosed_reach Hs _) (TwoZoneReach.root (by
          simp only [RrestS, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
          simp only [bagSingle, ↓reduceIte]; omega)) hCurS
      have hFvR1 : HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd envData.bag
          (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr cur)
            (bagAdd (v2BagOfOptPtr lfv) (bagAdd (v2BagOfOptPtr sh1) Rown))))))) lfv :=
        TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hlfv0]
          simp only [bagSingle, ↓reduceIte]; omega)
      refine v2Obs_loop_open_whnf (decFv := true) hCal hCurL1 hCurPiS hCurLc hCurNe hTrBd
        (fun us hlen hok => (hPiDecomp us hlen hok).2) hFvL1 hlfv0 hFvR1 hFresh
        hPre1'
        (fun H3 m8 hP3 => v2Obs_checkTypeTail_err (Q := Q) (i := i) (sn := sn1)
          (nidx := nidx) hDec (by decide : (15#32 : BitVec 32) ≠ 0#32)
          (fun _ h0 => absurd h0 (by decide)) (by
            have hEq : bagAdd (v2BagOfOptPtr 0#64) (if hs1 ≠ 0#32 then
                bagAdd (v2BagOfOptPtr sh1) Rown else Rown) =
                bagAdd (v2BagOfOptPtr sh1) Rown := by
              funext q; rw [ite_eq_left hhs1]
              simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
            exact hEq.symm ▸ hP3))
        (fun te' H5 ext4 td4 m10 hteNe hP5 =>
          v2Obs_checkTypeTail_err (Q := Q) (i := i) (sn := sn1) (nidx := nidx)
            hDec hteNe (fun _ h0 => absurd h0 hteNe) (by
              have hEq : bagAdd (v2BagOfOptPtr 0#64) (if hs1 ≠ 0#32 then
                  bagAdd (v2BagOfOptPtr sh1) Rown else Rown) =
                  bagAdd (v2BagOfOptPtr sh1) Rown := by
                funext q; rw [ite_eq_left hhs1]
                simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
              exact hEq.symm ▸ hP5))
        (fun cur' te' H5 ext4 td4 m10 hc'Ne hLe15 hCur'L hCur'Lc hCur'PiS hCur'Tr
            hCur'Ty hPre10 => ?_)
      have hLeS5 : LkHeapLeOn (HeapReach Hs (rcSupp (bagAdd envData.bag
          (bagAdd (v2BagOfOptPtr sh1) Rown)))) Hs H5 :=
        LkHeapLeOn.trans
          (hLeS1.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [RrestS, Rown, rcSupp, bagAdd] at hq ⊢; omega) hp)
          (hLe15.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach Hs _)
              (hLeS1.anti fun p' hp' => heapReach_mono_roots
                (fun q hq => by simp only [RrestS, Rown, rcSupp, bagAdd] at hq ⊢; omega)
                hp')
              (fun _ hq => TwoZoneReach.root hq) p hp))
      have hLe05R : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag Rown))) H H5 :=
        LkHeapLeOn.trans
          (hLe0s.anti fun p hp => heapReach_mono_roots
            (fun q hq => by
              by_cases hhs : hs ≠ 0#32
              · rw [ite_eq_left hhs]; simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega
              · rw [ite_eq_right hhs]; simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega)
            hp)
          (hLeS5.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H _)
              (hLe0s.anti fun p' hp' => heapReach_mono_roots
                (fun q hq => by
                  by_cases hhs : hs ≠ 0#32
                  · rw [ite_eq_left hhs]; simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega
                  · rw [ite_eq_right hhs]; simp only [Rown, rcSupp, bagAdd] at hq ⊢
                    omega) hp')
              (fun _ hq => TwoZoneReach.root hq) p hp))
      have hLe05Rk : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest))) H H5 :=
        hLe05R.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega) hp
      have hAl10 : V2IndObsEnvTableAligned m10 envData lkenv := by
        obtain ⟨_, _, _, hEnvS, _, _, _, _, hInvS, _, _, hmS⟩ := hPreS
        obtain ⟨_, _, _, _, _, _, _, _, hInv10, _, _, hm10⟩ := hPre10
        have hSw : ∀ (a b c : Bag), bagAdd a (bagAdd b c) = bagAdd b (bagAdd a c) := fun a b c => by
          funext q; simp only [bagAdd]; omega
        exact v2Obs_envTableAligned_of_leOn hEnvS
          (hLeS5.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
          (hSw _ _ _ ▸ hInvS) (hSw _ _ _ ▸ hInv10)
          (by unfold v2IndTcSliceMem at hmS; fperm hmS)
          (by unfold v2IndTcSliceMem at hm10; fperm hm10) hAlS
      have hLctx10 : lctxOk H5 lctxN1 lh1 (Δ.pushLam (some fid) domV) := by
        cases hPre1'.2.2.2.2.2.2.2.1 with
        | nil =>
          have h1 : HeapReach H1 (rcSupp (bagAdd envData.bag
              (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr sh1) Rown)))) 1#64 :=
            TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr,
                show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte, bagSingle]; omega)
          exact hLctxMono hLe15 (heapClosed_reach H1 _) h1 hLctx1
        | cons _ hc _ _ =>
          have h1 : HeapReach H1 (rcSupp (bagAdd envData.bag
              (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr sh1) Rown)))) lh1 :=
            TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
              simp only [bagSingle, ↓reduceIte]; omega)
          exact hLctxMono hLe15 (heapClosed_reach H1 _) h1 hLctx1
      have hSav10 : LiveLctxChainMemSafe H5 lctxNSav sh1 := by
        cases hSavS with
        | nil => exact .nil
        | cons hnin hc hEnt hRest =>
          have hS : HeapReach Hs (rcSupp (bagAdd envData.bag
              (bagAdd (v2BagOfOptPtr sh1) Rown))) sh1 :=
            TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
              simp only [bagSingle, ↓reduceIte]; omega)
          exact liveLctxChainMemSafe_mono_on hLeS5 (heapClosed_reach Hs _) hS
            (.cons hnin hc hEnt hRest)
      have hNgLe1 : ngIdx.toNat ≤ ngIdx1.toNat := by
        rcases hNg1 with rfl | rfl
        · exact Nat.le_refl _
        · rw [BitVec.toNat_add]; simp; omega
      have hLh1R := v2Obs_s1_lctx_lhR hPre1'.2.2.2.2.2.2.2.1
        (R := bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr sh1) Rown)))
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      have hWf5 : LkHeapWf H5 := hPre10.2.2.2.2.2.2.2.2.1.1.1
      have hFr10 : v2ObsLctxFreshAt pfxNm ngIdx1 H5 lctxN1 :=
        v2ObsLctxFreshAt_mono hLe15 hWf5 hPre1'.2.2.2.2.2.2.2.1 hLh1R (Nat.le_refl _) hFr1
      have hNd10 : v2ObsLctxNoDup H5 lctxN1 :=
        v2ObsLctxNoDup_mono hLe15 hWf5 hPre1'.2.2.2.2.2.2.2.1 hLh1R hNd1
      have hSavShR := v2Obs_s1_lctx_lhR hSavS
        (R := bagAdd envData.bag (bagAdd (v2BagOfOptPtr sh1) Rown))
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      have hSav0R : (if hs ≠ 0#32 then sh else lh) ≠ 1#64 →
          HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr cur) (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown
              else Rown)))))) (if hs ≠ 0#32 then sh else lh) :=
        v2Obs_s1_lctx_lhR hSavLctx fun q hq => by
          by_cases hhs : hs ≠ 0#32
          · rw [ite_eq_left hhs] at hq ⊢; simp only [rcSupp, bagAdd] at hq ⊢; omega
          · rw [ite_eq_right hhs] at hq ⊢; simp only [rcSupp, bagAdd] at hq ⊢; omega
      have hFrSav10 : v2ObsLctxFreshAt pfxNm ngIdx1 H5 lctxNSav :=
        v2ObsLctxFreshAt_mono hLeS5 hWf5 hSavS hSavShR hNgLe1
          (v2ObsLctxFreshAt_mono hLe0s hWfS hSavLctx hSav0R (Nat.le_refl _) hFrSav)
      have hNdSav10 : v2ObsLctxNoDup H5 lctxNSav :=
        v2ObsLctxNoDup_mono hLeS5 hWf5 hSavS hSavShR
          (v2ObsLctxNoDup_mono hLe0s hWfS hSavLctx hSav0R hNdSav)
      have hParFvars10 : ∀ j (_hj : j < i.toNat) (hjl : j < par.length)
          (hjf : j < parFids.length) (hjd : j < parDomEs.length) (hjp : j < params.length),
          LiveExprIn H5 (par[j]'hjl) (.fvar (parFids[j]'hjf)) ∧
          v2FvarInLctx H5 lctxNSav (parFids[j]'hjf) ∧
          v2ObsLctxFvarTy H5 lctxNSav (parFids[j]'hjf) (parDomEs[j]'hjd) ∧
          TrExprS env lkenv lps
            ⟨((parFids.take j).zip (params.take j)).reverse.map (fun p => (some p.1, .vlam p.2))⟩
            (parDomEs[j]'hjd) (params[j]'hjp) := by
        intro j hj hjl hjf hjd hjp
        obtain ⟨hfv', hmem', hty', htr'⟩ := hParFvars j hj hjl hjf hjd hjp
        have hR' : HeapReach H (rcSupp (bagAdd envData.bag Rown)) (par[j]'hjl) :=
          TwoZoneReach.root (by
            have hpos := v2Obs_bagOfArrPrefix_pos hj hjl (v2Obs_liveExpr_ctor_s1 hfv').1
            simp only [Rown, rcSupp, bagAdd]; omega)
        exact ⟨liveExprIn_mono_on hLe05R (heapClosed_reach H _) hR' hfv',
          v2FvarInLctx_mono hLeS5 hSavS hSavShR (v2FvarInLctx_mono hLe0s hSavLctx hSav0R hmem'),
          v2ObsLctxFvarTy_mono hLeS5 hSavS hSavShR
            (v2ObsLctxFvarTy_mono hLe0s hSavLctx hSav0R hty'), htr'⟩
      have hni1Nat : (nidx + 1#64).toNat = nidx.toNat + 1 := by
        rw [BitVec.toNat_add]; simp; omega
      have hNg1B : ngIdx1.toNat + 5000000 + (nparams.toNat - i.toNat) +
          (16 - (nidx + 1#64).toNat) ≤ 0xFFFFFFFF := by
        rcases hNg1 with rfl | rfl
        · omega
        · have hadd : (ngIdx + 1#64).toNat = ngIdx.toNat + 1 := by
            rw [BitVec.toNat_add]; simp; omega
          omega
      have hTele10 : ∀ us, us.length = lps.length → okInd us →
          let v := fun j => us.getD j 0
          V2IndObsTeleWFCastB InBound budSub env oc lps.length v [] params ∧
          V2IndObsTeleWFCastB InBound budSub env oc lps.length v params.reverse
            (indices ++ [domV]) := fun us hlen hok => by
        refine ⟨(hTeleAll us hlen hok).1, ?_⟩
        have ⟨uA, hBuA, hTyA⟩ := (hPiDecomp us hlen hok).1
        rw [hCtxEq] at hTyA
        exact v2Obs_teleWFCastB_append (hTeleAll us hlen hok).2 hBuA hTyA
      have hCurV0Next : TrExprS env lkenv lps .empty lkIt.type
          (VExpr.foralls (params ++ (indices ++ [domV])) bdV) := by
        rw [← List.append_assoc, v2Obs_foralls_snoc_w]; exact hCurV0
      obtain ⟨hLpsN, hIndTN, hIndNmN, hOrigN, hCtorsN, hPfxN, hRkN⟩ :=
        v2Obs_s1_lift_keep hLe05Rk hLps hIndT hIndNm hOrig hCtors hPfx hRkeepReach
      exact ih (ngIdx' := ngIdx1) (lh' := lh1) (ln' := ln1) (cur' := cur')
        (i' := i) (nidx' := nidx + 1#64) (sh' := sh1) (sn' := sn1) (hs' := hs1) (te' := te')
        (par' := par) (H' := H5) (ext' := ext4) (td' := td4) (lctxN' := lctxN1)
        (lctxNSav' := lctxNSav) (Δ' := Δ.pushLam (some fid) domV)
        (curE' := bdE.instantiatePure 0 [.fvar fid] false) (curV' := bdV)
        (parFids' := parFids) (parDomEs' := parDomEs)
        (params' := params) (indices' := indices ++ [domV]) (m' := m10)
        ⟨by rw [hni1Nat]; omega, hNg1B, hiLe, by rw [hni1Nat]; omega, hparL, hParLen,
         by simp [hni1Nat, hIdxLen], hPfLen, hPdLen, hPfNd,
         by rw [VLCtx.toVCtx, VLCtx.pushLam, vLCtxToVCtx]; change domV :: Δ.toVCtx = _; rw [hCtxEq]
            simp,
         fun h0 => absurd h0 hhs1, fun hlt => by have := congrArg BitVec.toNat hiEq; omega,
         hCur'L, hCur'Lc, hCur'PiS, hCur'Tr, hc'Ne, hCurV0Next,
         fun us hlen hok => hCur'Ty us hlen hok, hTele10,
         by rwa [ite_eq_left hhs1], hFr10, hNd10, hFrSav10, hNdSav10, hParFvars10,
         hLpsN, hIndTN, hIndNmN, hOrigN, hCtorsN, hPfxN,
         liveNameIn_mono_on hLe05R (heapClosed_reach H _) (TwoZoneReach.root (by
           simp only [Rown, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hRnmNe]
           simp only [bagSingle, ↓reduceIte]; omega)) hRnm,
         v2Obs_listRealizes_monoOn_s1 (P := fun H p u => LiveLevelIn H u p)
           hLe05R (heapClosed_reach H _)
           (fun _ _ hS hl => liveLevelIn_mono_on hLe05R (heapClosed_reach H _) hS hl)
           (TwoZoneReach.root (by
             simp only [Rown, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLvlsNe]
             simp only [bagSingle, ↓reduceIte]; omega)) hLvls,
         hRkN, hAl10, hLctx10, by dsimp only; rw [ite_eq_left hhs1]; exact hPre10⟩

private theorem v2Obs_checkTypeLoop_walk {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx :
      BitVec 64}
    {lvls rnm : BitVec 64}
    {isNz0 isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 : BitVec 32}
    {ta seen0 added0 idx0 min0 : List (BitVec 64)} {envData : LkDecodeEnvData} {pfxNm : LkName}
    {rest : Bag} {lps : List LkName} {lkIt : LkInductiveType}
    {okInd : List Nat → Prop} {okV : List LkName → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {lctxOk : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop}
    {F : Mem 64 → Prop} {Γc : Env}
    (hCal : V2IndObsStage1Callees InBound budSub env oc lkenv rt pool lps okInd okV invH lctxOk Γc)
    (hLpsNd : lps.Nodup) (hPiSort : v2ObsIsPiSort lkIt.type = true)
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64)
    (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hncEq : nctors.toNat = lkIt.ctors.length)
    (hncLe : lkIt.ctors.length ≤ 64) (htaL : ta.length = 32)
    (hseenL : seen0.length = 64) (haddL : added0.length = 68)
    (hidxL : idx0.length = 16) (hminL : min0.length = 64)
    (hFr1 : lkenv.find? lkIt.name = none)
    (hFr2 : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none)
    (hHook : V2IndObsHookGuard env lkenv lps nparams.toNat lkIt)
    (hRnmNe : rnm ≠ 0#64) (hLvlsNe : lvls ≠ 0#64) :
    ∀ (k : Nat) {ngIdx lh ln cur i nidx sh sn : BitVec 64} {hs te : BitVec 32}
      {par : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap} {td : LkDecodeTcStateData}
      {lctxN lctxNSav : List (BitVec 64)} {Δ : VLCtx} {curE : LkExpr} {curV : VExpr}
      {parFids : List LkName} {parDomEs : List LkExpr} {params indices : List VExpr} {m : Mem 64},
      v2ObsLoopState InBound budSub env oc lkenv rt pool st envRaw stRaw lparams nparams
        indType indName origTy ctors nctors ngPfx lvls rnm isNz0 isImp0 isK0 hasPrj0 hasEta0
        hasLE0 isRec0 ta seen0 added0 idx0 min0 envData pfxNm rest lps lkIt okInd lctxOk F k
        ngIdx lh ln cur i nidx sh hs te par H ext td lctxN lctxNSav Δ curE curV
        parFids parDomEs params indices m →
      v2IndCheckTypeLoop Γc st rt
        (v2IndCheckTypeTail Γc st rt
          (v2ObsStage1TargetPost InBound budSub env oc lkenv rt pool st lps lkIt okInd))
        k cur i nidx sh sn hs m := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hSt; have := hSt.1; omega
  | succ k ih =>
    intro ngIdx lh ln cur i nidx sh sn hs te par H ext td lctxN lctxNSav
      Δ curE curV parFids parDomEs params indices m hSt
    have hCal' := hCal
    obtain ⟨_, _, ⟨_, _, hTcAll⟩, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hObjTag, _, _, _, hInc, _, _, _, _, _, _, _, _⟩ := hCal'
    have hSt_ := hSt
    obtain ⟨hk, hngB, hiLe, hniLe, hparL, hParLen, hIdxLen, hPfLen, hPdLen, hPfNd, hCtxEq,
      hIdxZero, hParPhase, hCurLive, hCurLc, hCurPiS, hCurTr, hCurNe, hCurV0, hCurTy, hTeleAll,
      hSavLctx, _, _, hFrSav, hNdSav, hParFvars, hLps, hIndT, hIndNm, hOrig, hCtors, hPfx,
      hRnm, hLvls, hRkeepReach, hAl, hLctx, hPre⟩ := hSt_
    let Rown := bagAdd (v2BagOfArrPrefix i.toNat par)
      (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))
    let Frest := cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
      cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
      cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
      cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
      cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
      v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
    let Flp (ngV iV : BitVec 64) (parV : List (BitVec 64)) :=
      v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngV 0#64 parV ta
        (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 iV Frest)
    have hLh : LkLiveHeapInv rt H m := by
      obtain ⟨_, _, _, _, _, _, _, _, hInv, _, _, hm⟩ := hPre
      exact lkTwoZoneExt_to_liveHeapInv (by fperm hm) hInv.1.2.2.2.2.2.1
    unfold v2IndCheckTypeLoop
    refine v2Call1_mono (v2Obs_obj_tag_liveExpr hObjTag hLh hCurLive)
      fun tag m1 ⟨hm1Eq, hTag7⟩ => ?_
    cases hm1Eq
    by_cases ht7 : tag = 7#32
    · rw [ite_eq_left ht7]
      obtain ⟨un, domE, bdE, bi, rfl⟩ := hTag7.mp ht7
      cases hCurTr with
      | forallE hTrDom hTrBd =>
        rename_i domV bdV
        have hPiDecomp : ∀ us, us.length = lps.length → okInd us →
            let v := fun j => us.getD j 0
            (∃ uA, InBound (uA.eval v) ∧
              HasTypeCastB InBound budSub env oc lps.length v Δ.toVCtx domV (.sort uA)) ∧
            (∃ uB, HasTypeCastB InBound budSub env oc lps.length v (domV :: Δ.toVCtx) bdV
              (.sort uB)) := fun us hlen hok => by
          obtain ⟨A, hA⟩ := hCurTy us hlen hok
          obtain ⟨h1, uB, _, h2⟩ := v2Obs_teleWFCastB_pi_step (hTcAll us hlen hok).1 hA
          exact ⟨h1, uB, h2⟩
        have hmNp : (cell64 (st + 48#64) nparams ⋆
            (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
             td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw ⋆
             cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
             sfLocalCtxMem (st + 168#64) lh ln pool ⋆
             sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
             cell64 (st + 8#64) pool ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
             sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ cell64 (st + 216#64) 0#64 ⋆
             array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
             v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i Frest)) m := by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hm⟩ := hPre
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; fperm hm
        refine ⟨nparams, _, hmNp, ?_⟩
        dsimp only
        by_cases hUlt : i.ult nparams = true
        · rw [ite_eq_left hUlt]
          exact v2Obs_checkTypeLoop_param hCal hst192 hnpLe hRnmNe hLvlsNe hUlt hTrDom hTrBd
            hPiDecomp hSt ih
        · rw [ite_eq_right hUlt]
          have hiEq : i = nparams := BitVec.eq_of_toNat_eq (by
            have : ¬ i.toNat < nparams.toNat := by simpa [BitVec.ult, decide_eq_true_eq] using hUlt
            omega)
          by_cases hhs0 : hs = 0#32
          · rw [ite_eq_left hhs0]
            subst hhs0
            obtain ⟨hSavEq, _, _, _⟩ := hIdxZero rfl
            subst lctxNSav
            simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hPre hSavLctx
            obtain ⟨hrt0, hCtx0, hLctx0, hEnv0, hTc0, hAr0, hNg0, hLctxC0, hInv0, hSp0, hFr0,
              hm0⟩ := hPre
            have hmSp : (cell64 (st + 168#64) lh ⋆ cell64 (st + 176#64) ln ⋆
                (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
                 td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw ⋆
                 cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
                 cell64 (st + 184#64) pool ⋆
                 sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                 Flp ngIdx i par)) m := by
              unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm0
              rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hm0
              unfold Flp; fperm hm0
            refine ⟨lh, _, by fperm hmSp, ⟨ln, _, by fperm hmSp, ?_⟩⟩
            dsimp only
            have hLhObj : LkLiveObjAtH H lh := by
              cases hLctxC0 with
              | nil => exact Or.inr (Or.inl (by decide))
              | cons _ hc _ _ =>
                rcases hc with ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩
                · exact Or.inr (Or.inr ⟨o, ho⟩)
                · cases hp
            have hLhReach : lh = 0#64 ∨ isTaggedScalar lh = true ∨
                HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
                  (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur) Rown))))) lh := by
              cases hLctxC0 with
              | nil => exact Or.inr (Or.inl (by decide))
              | cons _ hc _ _ =>
                exact Or.inr (Or.inr (TwoZoneReach.root (by
                  simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
                  simp only [bagSingle, ↓reduceIte]; omega)))
            refine v2Call_mono (v2Obs_call0_of_has hInc
              (v2HeapInv_inc hInv0 hLhObj hLhReach hm0
                (fun ms hle0s hInvS hms => And.intro hle0s (And.intro hInvS hms))))
              fun _ ms ⟨hle0s, hInvS, hms⟩ => ?_
            have hle0sOn : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
                (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur) Rown))))))
                H (H.incAtN lh 1) := hle0s.anti fun _ _ => trivial
            have hLhNe : lh ≠ 0#64 := by
              cases hLctxC0 with
              | nil => decide
              | cons _ hc _ _ => exact hc.1
            have hInvS' : v2HeapInv (H.incAtN lh 1) (bagAdd td.bag (bagAdd envData.bag
                (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur)
                  (bagAdd (v2BagOfOptPtr lh) Rown))))) := by
              have hEq : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
                  (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr lh) Rown)))) =
                  rcAdd1 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
                    (bagAdd (v2BagOfOptPtr cur) Rown)))) lh := by
                funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLhNe]
                simp only [bagSingle]; split <;> omega
              exact hEq ▸ hInvS
            have hPreS : v2IndTcPre st rt pool envRaw stRaw lh ln te (H.incAtN lh 1) ext envData td
                lctxN (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr lh) Rown))
                (Flp ngIdx i par) ms :=
              v2Obs_tcPre_of_heapStep_s1
                ⟨hrt0, hCtx0, hLctx0, hEnv0, hTc0, hAr0, hNg0, hLctxC0, hInv0, hSp0, hFr0, hm0⟩
                (hle0sOn.anti fun p hp => heapReach_mono_roots
                  (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hInvS' hms
            have hAlS : V2IndObsEnvTableAligned ms envData lkenv := by
              obtain ⟨_, _, _, _, _, _, _, _, hInvS1, _, _, hmS1⟩ := hPreS
              have hInv0S : v2HeapInv H (bagAdd envData.bag (bagAdd td.bag
                  (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur) Rown)))) := by
                have hEq : bagAdd envData.bag (bagAdd td.bag (bagAdd (v2BagOfOptPtr lh)
                    (bagAdd (v2BagOfOptPtr cur) Rown))) =
                    bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
                      (bagAdd (v2BagOfOptPtr cur) Rown))) := by funext q; simp only [bagAdd]; omega
                exact hEq ▸ hInv0
              have hInvSS : v2HeapInv (H.incAtN lh 1) (bagAdd envData.bag (bagAdd td.bag
                  (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur)
                    (bagAdd (v2BagOfOptPtr lh) Rown))))) := by
                have hEq : bagAdd envData.bag (bagAdd td.bag (bagAdd (v2BagOfOptPtr lh)
                    (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr lh) Rown)))) =
                    bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
                      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr lh) Rown)))) := by
                  funext q; simp only [bagAdd]; omega
                exact hEq ▸ hInvS1
              exact v2Obs_envTableAligned_of_leOn hEnv0
                (hle0sOn.anti fun p hp => heapReach_mono_roots
                  (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                hInv0S hInvSS (by unfold v2IndTcSliceMem at hm0; fperm hm0)
                (by unfold v2IndTcSliceMem at hmS1; fperm hmS1) hAl
            exact v2Obs_checkTypeLoop_idx hCal hst192 hRnmNe hLvlsNe hiEq (by decide) hTrBd
              hPiDecomp hSt (by
                rw [ite_eq_right (by decide : ¬ ((0#32 : BitVec 32) ≠ 0#32))]; exact hle0sOn)
              hPreS.2.2.2.2.2.2.2.1 hPreS hAlS ih
          · rw [ite_eq_right hhs0]
            exact v2Obs_checkTypeLoop_idx hCal hst192 hRnmNe hLvlsNe hiEq hhs0 hTrBd hPiDecomp
              hSt (LkHeapLeOn.refl _ H) (by rwa [ite_eq_left hhs0] at hSavLctx)
              (by dsimp only at hPre; rwa [ite_eq_left hhs0] at hPre) hAl ih
    · rw [ite_eq_right ht7]
      have hSort : ∃ u0, curE = .sort u0 := by
        cases curE with
        | sort u0 => exact ⟨u0, rfl⟩
        | forallE un d b bi => exact False.elim (ht7 (hTag7.mpr ⟨un, d, b, bi, rfl⟩))
        | bvar _ | fvar _ | mvar _ | const _ _ | app _ _ | lam _ _ _ _
        | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => cases hCurPiS
      obtain ⟨u0, rfl⟩ := hSort
      let Δpar : VLCtx := ⟨(parFids.zip params).reverse.map fun p => (some p.1, .vlam p.2)⟩
      exact v2Obs_checkTypeTail_ok (Δpar := Δpar) hCal hLpsNd hPiSort hst192 hst2352 hst2480
        hnpLe hncEq hncLe hniLe hparL htaL hseenL haddL hidxL hminL (by omega) hFr1 hFr2 hHook
        hParLen hIdxLen (by omega) (v2Obs_parCtx_toVCtx parFids params hPfLen)
        (fun k hk hkf => by
          have h := v2Obs_parCtx_lookupFVar parFids params hPfLen hPfNd k hkf
          simpa only [Δpar, hPfLen, hParLen] using h)
        (fun e he => by rcases List.mem_map.mp he with ⟨_, _, rfl⟩; trivial)
        hCurLive hCurTr hCurNe hCurV0 hCurTy hTeleAll hSavLctx
        (fun j hj hjl hjf =>
          let ⟨h1, h2, _, _⟩ := hParFvars j hj hjl hjf (by omega) (by omega); ⟨h1, h2⟩)
        ⟨parFids, parDomEs, hPfLen, hPdLen, hPfNd, fun j hj hjl hjf hjd =>
          let ⟨h1, _, h3, h4⟩ := hParFvars j (by omega) hjl hjf hjd hj; ⟨h1, h3, h4⟩⟩
        hFrSav hNdSav hLps hIndT hIndNm hOrig hCtors hPfx hRnm hRnmNe hLvls hLvlsNe
        hRkeepReach hAl hPre

/-! ## 4. Full Compiled `v2IndCheckTypeSpec` Walk & Stage-1 Extraction Theorems -/

private theorem v2Obs_checkType_steps7_10 {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx ngIdx0 :
      BitVec 64}
    {rnm : BitVec 64}
    {isNz0 isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 tmpErr0 : BitVec 32}
    {params0 ta seen0 added0 idx0 min0 : List (BitVec 64)} {H0 H2 : LkHeapMap} {ext0 : AllocMap}
    {envData : LkDecodeEnvData} {td0 : LkDecodeTcStateData} {pfxNm : LkName} {rest : Bag}
    {lps : List LkName} {lkIt : LkInductiveType}
    {okInd : List Nat → Prop} {okV : List LkName → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {lctxOk : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop}
    {F : Mem 64 → Prop} {m0 m5 : Mem 64} {Γc : Env}
    (hCal : V2IndObsStage1Callees InBound budSub env oc lkenv rt pool lps okInd okV invH lctxOk Γc)
    (hLvlsB : ∀ us, us.length = lps.length → okInd us →
      LkExprLevelsBound InBound budSub env lps (fun i => us.getD i 0) lkIt.type)
    (hLpsNd : lps.Nodup) (hPiSort : v2ObsIsPiSort lkIt.type = true)
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64)
    (hst2480 : st + 2480#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16)
    (hncEq : nctors.toNat = lkIt.ctors.length) (hncLe : lkIt.ctors.length ≤ 64)
    (hparL : params0.length = 16) (htaL : ta.length = 32)
    (hseenL : seen0.length = 64) (haddL : added0.length = 68)
    (hidxL : idx0.length = 16) (hminL : min0.length = 64)
    (hngB0 : ngIdx0.toNat + 5000032 ≤ 0xFFFFFFFF)
    (hFr1 : lkenv.find? lkIt.name = none)
    (hFr2 : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none)
    (hHook : V2IndObsHookGuard env lkenv lps nparams.toNat lkIt)
    (hrnm0 : rnm ≠ 0#64)
    (hLps0 : LiveLpsIn H0 lparams lps)
    (hIndT0 : LkInductiveType.Realizes H0 LkPersistMap.empty lkIt indType)
    (hIndNm0 : LiveNameIn H0 indName lkIt.name) (hOrig0 : LiveExprIn H0 origTy lkIt.type)
    (hCtors0 : LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
      lkIt.ctors ctors)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hRkeep0 : let Rk := bagAdd (v2BagOfOptPtr ngPfx) rest
      HeapReach H0 (rcSupp Rk) lparams ∧ HeapReach H0 (rcSupp Rk) indType ∧
      HeapReach H0 (rcSupp Rk) indName ∧ HeapReach H0 (rcSupp Rk) origTy ∧
      HeapReach H0 (rcSupp Rk) ctors)
    (hRnmL2 : LiveNameIn H2 rnm (LkName.str lkIt.name "rec".toUTF8.toList))
    (hOrig2 : LiveExprIn H2 origTy lkIt.type) (hOrigLc : lkExprLC lkIt.type)
    (hLe02 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd td0.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H0 H2)
    (hEnv0 : sfSafeEnvInv (H0, ext0) envRaw envData)
    (hInv0 : v2HeapInv H0 (bagAdd td0.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))))
    (hm0 : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw 1#64 0#64 tmpErr0 H0 ext0 envData td0
        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx0 0#64 params0 ta
          (v2CtExtraMem st lparams origTy 0#64 0#64 0#64 isNz0 0#64
            (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
             cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
             cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
             cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
             cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
             v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F))))
      m0)
    (hAl0 : V2IndObsEnvTableAligned m0 envData lkenv)
    (hPre5 : v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 tmpErr0 H2 ext0 envData td0 []
      (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx0 0#64 params0 ta
        (v2CtExtraMem st lparams origTy 0#64 0#64 rnm isNz0 0#64
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
           cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
           cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
           cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
           cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
           v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F)))
      m5) :
    let Q := v2ObsStage1TargetPost InBound budSub env oc lkenv rt pool st lps lkIt okInd
    v2Rd64 (st + 72#64) (fun oty3 =>
      v2Rd64 (st + 40#64) (fun lps0 =>
        v2Call1 Γc "lk_v2_ind_tc_check" [i64, i64, i64] i64 (st, oty3, lps0, ()) fun chk m8 =>
          if chk = 0#64 then v2Rd32 (st + 164#64) (fun te => Q (te, ())) m8
          else v2Call Γc "lk_dec" [i64, i64] [i32] (rt, chk, ()) (fun _ m9 =>
            v2Rd64 (st + 40#64) (fun lps1 =>
              v2Call1 Γc "lk_level_lparams_to_levels" [i64, i64] i64 (rt, lps1, ())
                fun lvls m10 =>
                  if lvls = 0#64 then Q (15#32, ()) m10
                  else v2Wr64 (st + 96#64) lvls (fun m11 =>
                    v2Rd64 (st + 72#64) (fun oty4 =>
                      v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, oty4, ())
                        fun cur0 m12 =>
                          if cur0 = 0#64 then v2Rd32 (st + 164#64) (fun te => Q (te, ())) m12
                          else ∃ k, v2IndCheckTypeLoop Γc st rt (v2IndCheckTypeTail Γc st rt Q)
                            k cur0 0#64 0#64 0#64 0#64 0#32 m12) m11) m10) m9) m8)) m5 := by
  have hCal' := hCal
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hLpsToLvls,
    _, _, hMkL, _, _, hDec, _, _, _, hLctxEmpty, _, _, _⟩ := hCal'
  let Frest := cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
    cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
    cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
    cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
    cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
    v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
  let Fst (lvV rnV : BitVec 64) :=
    v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx0 0#64 params0 ta
      (v2CtExtraMem st lparams origTy lvV 0#64 rnV isNz0 0#64 Frest)
  have hrt0 := hPre5.1; have hCtx0 := hPre5.2.1; have hLctx0 := hPre5.2.2.1
  have hm5Oty : (cell64 (st + 72#64) origTy ⋆
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext0 ⋆
       td0.mem (H2, ext0) stRaw rt pool envRaw ⋆ envData.mem (H2, ext0) envRaw ⋆
       cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) tmpErr0 ⋆
       sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆
       sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
       cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
       cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
       sfNameGenMem (st + 192#64) ngPfx ngIdx0 ⋆ cell64 (st + 216#64) 0#64 ⋆
       array64 (st + 272#64) params0 ⋆ array64 (st + 2096#64) ta ⋆
       cell64 (st + 40#64) lparams ⋆ cell64 (st + 96#64) 0#64 ⋆
       cell64 (st + 112#64) 0#64 ⋆ cell64 (st + 128#64) rnm ⋆
       cell (t := i32) (st + 136#64) isNz0 ⋆ cell64 (st + 208#64) 0#64 ⋆ Frest)) m5 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hm5⟩ := hPre5
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm5; fperm hm5
  -- Step 7: `lk_v2_ind_tc_check(st, origTy, lparams)` via `v2Obs_indTcCheck_step`!
  refine ⟨origTy, _, hm5Oty, ⟨lparams, _, by fperm hm5Oty, ?_⟩⟩
  dsimp only
  have hLe02Rk : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest))) H0 H2 :=
    hLe02.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
  have hLps2 : LiveLpsIn H2 lparams lps :=
    liveLpsIn_mono_on hLe02Rk (heapClosed_reach H0 _) hRkeep0.1 hLps0
  have hLpsR2 : HeapReach H2 (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
      (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) lparams :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe02Rk
        (fun _ hq => TwoZoneReach.root hq) lparams hRkeep0.1)
  have hOrigR2' : HeapReach H2 (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
      (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) origTy :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe02Rk
        (fun _ hq => TwoZoneReach.root hq) origTy hRkeep0.2.2.2.1)
  refine v2Call1_mono (v2Obs_indTcCheck_step hCal hPre5 (hLctxEmpty H2) hOrig2 hOrigR2'
    hLps2 hLpsR2 hLvlsB) fun chk m8 ⟨te8, H8, ext8, td8, hPost8, hchk0, hchkNe⟩ => ?_
  by_cases hchk : chk = 0#64
  · rw [ite_eq_left hchk]
    have hte8Ne : te8 ≠ 0#32 := hchk0 hchk
    have hPre8 := v2Obs_tcPost_to_tcPre hrt0 hCtx0 hLctx0 hPost8
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hm8⟩ := hPre8
    have hm8Te : (cell (t := i32) (st + 164#64) te8 ⋆
        (LkTwoZoneExtInv rt H8 LkPersistMap.empty ext8 ⋆
         td8.mem (H8, ext8) stRaw rt pool envRaw ⋆ envData.mem (H8, ext8) envRaw ⋆
         cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
         sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
         Fst 0#64 rnm)) m8 := by
      unfold v2IndTcSliceMem v2IndTcOuterMem at hm8; fperm hm8
    exact ⟨te8, _, hm8Te, fun h0 => absurd h0 hte8Ne⟩
  · rw [ite_eq_right hchk]
    obtain ⟨_, _, origTyV, hOrigTr, hOrigTyAll⟩ := hchkNe hchk
    have hPre8 := v2Obs_tcPost_to_tcPre hrt0 hCtx0 hLctx0 hPost8
    have hPre8_ := hPre8
    obtain ⟨_, _, _, _, _, _, _, _, hInv8, _, hFr8, hm8⟩ := hPre8_
    -- Step 8: `lk_dec(rt, chk)` -> `lk_level_lparams_to_levels(rt, lparams)`.
    have hInv8D : v2HeapInv H8 (rcAdd1 (bagAdd td8.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr rnm)
          (bagAdd (v2BagOfOptPtr ngPfx) rest))))) chk) := by
      have hEq : rcAdd1 (bagAdd td8.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
          (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) chk =
          bagAdd td8.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
            (bagAdd (v2BagOfOptPtr chk) (bagAdd (v2BagOfOptPtr rnm)
              (bagAdd (v2BagOfOptPtr ngPfx) rest))))) := by
        funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hchk]
        simp only [bagSingle]; split <;> omega
      exact hEq ▸ hInv8
    refine ⟨_, hDec (rt, chk, ()) m8 _ _ (v2HeapInv_dec hFr8 hInv8D hm8
      fun _ H9 m9 hle89 _ hInv9 hm9 => ?_), fun _ _ h => h⟩
    have hPre9 : v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 te8 H9 ext8 envData td8
        [] (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))
        (Fst 0#64 rnm) m9 :=
      v2Obs_tcPre_of_heapStep_s1 hPre8
        (hle89.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hInv9 hm9
    have hPre9_ := hPre9
    obtain ⟨_, _, _, _, _, _, _, _, hInv9', _, hFr9, hm9'⟩ := hPre9_
    have hLe29 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr rnm)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H2 H9 :=
      LkHeapLeOn.trans hPost8.1.2
        (hle89.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hPost8.1.2
            (fun _ hq => TwoZoneReach.root hq) p hp))
    have hLps9 : LiveLpsIn H9 lparams lps :=
      liveLpsIn_mono_on hLe29 (heapClosed_reach H2 _) hLpsR2 hLps2
    have hLpsR9 : HeapReach H9 (rcSupp (bagAdd td8.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr rnm)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) lparams :=
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe29
          (fun _ hq => TwoZoneReach.root hq) lparams hLpsR2)
    have hm9Lps : (cell64 (st + 40#64) lparams ⋆
        (LkTwoZoneExtInv rt H9 LkPersistMap.empty ext8 ⋆
         td8.mem (H9, ext8) stRaw rt pool envRaw ⋆ envData.mem (H9, ext8) envRaw ⋆
         cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te8 ⋆
         sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
         cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
         cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
         sfNameGenMem (st + 192#64) ngPfx ngIdx0 ⋆ cell64 (st + 216#64) 0#64 ⋆
         array64 (st + 272#64) params0 ⋆ array64 (st + 2096#64) ta ⋆
         cell64 (st + 72#64) origTy ⋆ cell64 (st + 96#64) 0#64 ⋆
         cell64 (st + 112#64) 0#64 ⋆ cell64 (st + 128#64) rnm ⋆
         cell (t := i32) (st + 136#64) isNz0 ⋆ cell64 (st + 208#64) 0#64 ⋆ Frest))
        m9 := by
      unfold Fst v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm9'
      fperm hm9'
    refine ⟨lparams, _, hm9Lps, ?_⟩
    dsimp only
    refine v2Call1_mono (v2Obs_call1_of_has
      (k := fun lvls m10 => ∃ H10,
        LkHeapLeOn (HeapReach H9 (rcSupp (bagAdd td8.bag (bagAdd envData.bag
          (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr rnm)
            (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) H9 H10 ∧
        v2HeapInv H10 (if lvls = 0#64 then
          bagAdd td8.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
            (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
          else rcAdd1 (bagAdd td8.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
            (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) lvls) ∧
        (lvls ≠ 0#64 → LiveLevelsIn H10 lvls (lps.map LkLevel.param)) ∧
        (LkTwoZoneExtInv rt H10 LkPersistMap.empty ext8 ⋆
         v2IndTcSliceMem st rt pool envRaw stRaw 1#64 0#64 te8 H9 ext8 envData td8
           (Fst 0#64 rnm)) m10)
      hLpsToLvls ⟨H9, ext8, _, lps, _, hInv9', hFr9, hLps9, hLpsR9, hm9',
        fun lvls H10 m10 hle910 hInv10 hLvlsL hm10 =>
          ⟨H10, hle910, hInv10, hLvlsL, hm10⟩⟩)
      fun lvls m10 ⟨H10, hle910, hInv10, hLvlsL, hm10⟩ => ?_
    by_cases hlvls0 : lvls = 0#64
    · rw [ite_eq_left hlvls0]; intro h0; exact absurd h0 (by decide)
    · rw [ite_eq_right hlvls0]
      have hInv10' : v2HeapInv H10 (bagAdd td8.bag (bagAdd envData.bag
          (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr rnm)
            (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) := by
        rw [ite_eq_right hlvls0] at hInv10
        have hEq : bagAdd td8.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
            (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
              (bagAdd (v2BagOfOptPtr ngPfx) rest))))) =
            rcAdd1 (bagAdd td8.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
              (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))
              lvls := by
          funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hlvls0]
          simp only [bagSingle]; split <;> omega
        exact hEq ▸ hInv10
      have hPre10 : v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 te8 H10 ext8 envData
          td8 [] (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
            (bagAdd (v2BagOfOptPtr ngPfx) rest))) (Fst 0#64 rnm) m10 :=
        v2Obs_tcPre_of_heapStep_s1 hPre9
          (hle910.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hInv10' hm10
      -- Write `st->levels = lvls` at `st + 96#64`.
      have hm10Wr : (cell64 (st + 96#64) 0#64 ⋆
          (LkTwoZoneExtInv rt H10 LkPersistMap.empty ext8 ⋆
           td8.mem (H10, ext8) stRaw rt pool envRaw ⋆ envData.mem (H10, ext8) envRaw ⋆
           cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
           cell (t := i32) (st + 164#64) te8 ⋆
           sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆
           sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
           cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
           cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
           sfNameGenMem (st + 192#64) ngPfx ngIdx0 ⋆ cell64 (st + 216#64) 0#64 ⋆
           array64 (st + 272#64) params0 ⋆ array64 (st + 2096#64) ta ⋆
           cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆
           cell64 (st + 112#64) 0#64 ⋆ cell64 (st + 128#64) rnm ⋆
           cell (t := i32) (st + 136#64) isNz0 ⋆ cell64 (st + 208#64) 0#64 ⋆
           Frest)) m10 := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hm10'⟩ := hPre10
        unfold Fst v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem
          at hm10'
        fperm hm10'
      refine ⟨0#64, _, hm10Wr, fun m11 hm11 => ?_⟩
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, hSp10, _, _⟩ := hPre10
      have hSp11 : v2ExtFramedSplit ext8 0#64 stRaw envRaw envData td8
          (v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 te8 (Fst lvls rnm)) :=
        v2Obs_extSplit_dom_eq hSp10 fun q mx hmx h1 =>
          v2Obs_cell64_dom_eq (st + 96#64) 0#64 lvls
            (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
              cell (t := i32) (st + 164#64) te8 ⋆
              sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆
              sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
              cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
              cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
              sfNameGenMem (st + 192#64) ngPfx ngIdx0 ⋆ cell64 (st + 216#64) 0#64 ⋆
              array64 (st + 272#64) params0 ⋆ array64 (st + 2096#64) ta ⋆
              cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆
              cell64 (st + 112#64) 0#64 ⋆ cell64 (st + 128#64) rnm ⋆
              cell (t := i32) (st + 136#64) isNz0 ⋆ cell64 (st + 208#64) 0#64 ⋆
              Frest) mx
            (by unfold Fst v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hmx
                fperm hmx) fun mA hmA => h1 mA (by
              unfold Fst v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm hmA)
      have hPre11 : v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 te8 H10 ext8 envData
          td8 [] (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
            (bagAdd (v2BagOfOptPtr ngPfx) rest))) (Fst lvls rnm) m11 :=
        ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, hSp11,
          fun q c hq mx hmx => v2ExtFramed_of_split (H := H10) (rt := rt)
            (pool := pool) hSp11 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
          by unfold Fst v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem
             fperm hm11⟩
      -- Step 9: `lk_v2_ind_tc_whnf(st, origTy)` -> `cur0` (easy-tag fast path on `v2ObsIsPiSort`).
      refine ⟨origTy, _, by fperm hm11, ?_⟩
      dsimp only
      have hLe210 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd envData.bag
          (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr rnm)
            (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H2 H10 :=
        LkHeapLeOn.trans hLe29
          (hle910.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe29
              (fun _ hq => TwoZoneReach.root hq) p hp))
      have hOrig10 : LiveExprIn H10 origTy lkIt.type :=
        liveExprIn_mono_on hLe210 (heapClosed_reach H2 _) hOrigR2' hOrig2
      have hOrigR10 : HeapReach H10 (rcSupp (bagAdd envData.bag
          (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr rnm)
            (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))
          origTy :=
        heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe210
            (fun _ hq => TwoZoneReach.root hq) origTy hOrigR2')
      refine v2Call1_mono (v2Obs_call1_of_has
        (k := fun cur0 m12 => ∃ te12 H12 ext12 td12,
          v2IndTcPost st rt pool envRaw stRaw 1#64 0#64 cur0 te12 H10 H12 ext8 ext12 envData td12 []
            (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
              (bagAdd (v2BagOfOptPtr ngPfx) rest))) (Fst lvls rnm) m12 ∧
          (cur0 = 0#64 → te12 ≠ 0#32) ∧
          (cur0 ≠ 0#64 → te12 = 0#32 ∧ cur0 = origTy ∧ LiveExprIn H12 cur0 lkIt.type))
        hMkL.2.2.1 ⟨envRaw, stRaw, 1#64, 0#64, te8, H10, ext8, envData, td8, [], _, lkIt.type,
          Fst lvls rnm, hPre11, hOrig10, hPiSort, hOrigR10,
          fun cur0 te12 H12 ext12 td12 m12 hPost12 hc0 hcNe =>
            ⟨te12, H12, ext12, td12, hPost12, hc0, hcNe⟩⟩)
        fun cur0 m12 ⟨te12, H12, ext12, td12, hPost12, hc0, hcNe⟩ => ?_
      by_cases hcur0 : cur0 = 0#64
      · rw [ite_eq_left hcur0]
        have hte12Ne : te12 ≠ 0#32 := hc0 hcur0
        have hPre12 := v2Obs_tcPost_to_tcPre hrt0 hCtx0 hLctx0 hPost12
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hm12⟩ := hPre12
        have hm12Te : (cell (t := i32) (st + 164#64) te12 ⋆
            (LkTwoZoneExtInv rt H12 LkPersistMap.empty ext12 ⋆
             td12.mem (H12, ext12) stRaw rt pool envRaw ⋆
             envData.mem (H12, ext12) envRaw ⋆
             cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
             sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆
             sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
             Fst lvls rnm)) m12 := by
          unfold v2IndTcSliceMem v2IndTcOuterMem at hm12; fperm hm12
        exact ⟨te12, _, hm12Te, fun h0 => absurd h0 hte12Ne⟩
      · rw [ite_eq_right hcur0]
        obtain ⟨_, _, hCur0L⟩ := hcNe hcur0
        have hPre12 := v2Obs_tcPost_to_tcPre hrt0 hCtx0 hLctx0 hPost12
        have hLe212 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd envData.bag
            (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr rnm)
              (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H2 H12 :=
          LkHeapLeOn.trans hLe210
            (hPost12.1.2.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe210
                (fun _ hq => TwoZoneReach.root hq) p hp))
        have hLe012Rk : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)))
            H0 H12 :=
          LkHeapLeOn.trans hLe02Rk
            (hLe212.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe02Rk
                (fun _ hq => TwoZoneReach.root hq) p hp))
        have hAl12 : V2IndObsEnvTableAligned m12 envData lkenv := by
          obtain ⟨_, _, _, _, _, _, _, _, hInv12, _, _, hm12⟩ := hPre12
          have hSw : ∀ (a b c : Bag), bagAdd a (bagAdd b c) = bagAdd b (bagAdd a c) :=
            fun a b c => by funext q; simp only [bagAdd]; omega
          have hLe012Env : LkHeapLeOn (HeapReach H0 (rcSupp envData.bag)) H0 H12 :=
            LkHeapLeOn.trans
              (hLe02.anti fun p hp => heapReach_mono_roots
                (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
              (hLe212.anti fun p hp => heapReach_mono_roots
                (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                (heapReach_mono_leOn_sub (heapClosed_reach H0 _)
                  (hLe02.anti fun p' hp' => heapReach_mono_roots
                    (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp')
                  (fun _ hq => TwoZoneReach.root hq) p hp))
          exact v2Obs_envTableAligned_of_leOn hEnv0 hLe012Env
            (hSw _ _ _ ▸ hInv0) (hSw _ _ _ ▸ hInv12)
            (by unfold v2IndTcSliceMem at hm0; fperm hm0)
            (by unfold v2IndTcSliceMem at hm12; fperm hm12) hAl0
        have hPre12' : v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 te12 H12 ext12
            envData td12 [] (bagAdd (v2BagOfOptPtr cur0)
              (if (0#32 : BitVec 32) ≠ 0#32 then bagAdd (v2BagOfOptPtr 0#64)
                (bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat params0)
                  (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
                    (bagAdd (v2BagOfOptPtr ngPfx) rest))))
               else bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat params0)
                (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
                  (bagAdd (v2BagOfOptPtr ngPfx) rest)))))
            (Fst lvls rnm) m12 := by
          have hEq : bagAdd (v2BagOfOptPtr cur0) (bagAdd (v2BagOfOptPtr rnm)
              (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest))) =
              bagAdd (v2BagOfOptPtr cur0) (if (0#32 : BitVec 32) ≠ 0#32 then
                bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat
                  params0) (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
                    (bagAdd (v2BagOfOptPtr ngPfx) rest))))
               else bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat params0)
                (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
                  (bagAdd (v2BagOfOptPtr ngPfx) rest)))) := by
            funext q
            simp only [ne_eq, not_true_eq_false, ↓reduceIte, BitVec.toNat_ofNat,
              Nat.reducePow, Nat.zero_mod, v2BagOfArrPrefix, bagAdd, bagEmpty]; omega
          exact hEq ▸ hPre12
        -- Step 10: bounded `v2IndCheckTypeLoop` with `k = nparams.toNat + 16 + 1 ≤ 33`.
        obtain ⟨hLps12, hIndT12, hIndNm12, hOrig12, hCtors12, hPfx12, hRk12⟩ :=
          v2Obs_s1_lift_keep hLe012Rk hLps0 hIndT0 hIndNm0 hOrig0 hCtors0 hPfx0 hRkeep0
        refine ⟨nparams.toNat + 16 + 1, ?_⟩
        exact v2Obs_checkTypeLoop_walk hCal hLpsNd hPiSort hst192 hst2352 hst2480 hnpLe hncEq
          hncLe htaL hseenL haddL hidxL hminL hFr1 hFr2 hHook hrnm0 hlvls0
          (nparams.toNat + 16 + 1)
          (ngIdx := ngIdx0) (lh := 1#64) (ln := 0#64) (cur := cur0) (i := 0#64)
          (nidx := 0#64) (sh := 0#64) (sn := 0#64) (hs := 0#32) (te := te12)
          (par := params0) (H := H12) (ext := ext12) (td := td12) (lctxN := [])
          (lctxNSav := []) (Δ := .empty) (curE := lkIt.type) (curV := origTyV)
          (parFids := []) (parDomEs := []) (params := []) (indices := []) (m := m12)
          ⟨by simp, by simp; omega, by simp, by decide, hparL, rfl, rfl, rfl, rfl,
           List.nodup_nil, rfl,
           fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => rfl,
           hCur0L, hOrigLc, hPiSort, hOrigTr, hcur0, hOrigTr, hOrigTyAll,
           fun _ _ _ => ⟨trivial, trivial⟩,
           by simp only [ne_eq, not_true_eq_false, ↓reduceIte]; exact .nil,
           (fun _ h => nomatch h), (fun _ h => nomatch h),
           (fun _ h => nomatch h), (fun _ h => nomatch h),
           (fun _ hj _ _ _ _ => False.elim (by simp at hj)),
           hLps12, hIndT12, hIndNm12, hOrig12, hCtors12, hPfx12,
           liveNameIn_mono_on hLe212 (heapClosed_reach H2 _) (TwoZoneReach.root (by
             simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hrnm0]
             simp only [bagSingle, ↓reduceIte]; omega)) hRnmL2,
           v2Obs_listRealizes_monoOn_s1 (P := fun H p u => LiveLevelIn H u p)
             hPost12.1.2 (heapClosed_reach H10 _)
             (fun _ _ hS hl => liveLevelIn_mono_on hPost12.1.2 (heapClosed_reach H10 _) hS hl)
             (TwoZoneReach.root (by
               simp only [bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hlvls0]
               simp only [bagSingle, ↓reduceIte]; omega)) (hLvlsL hlvls0),
           hRk12, hAl12, hLctxEmpty H12, hPre12'⟩

private theorem v2Obs_checkType_walk {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st : BitVec 64} {lps : List LkName} {lkIt : LkInductiveType}
    {okInd : List Nat → Prop} {okV : List LkName → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {lctxOk : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop}
    {m0 : Mem 64} {Γc : Env}
    (hCal : V2IndObsStage1Callees InBound budSub env oc lkenv rt pool lps okInd okV invH lctxOk Γc)
    (hLvlsB : ∀ us, us.length = lps.length → okInd us →
      LkExprLevelsBound InBound budSub env lps (fun i => us.getD i 0) lkIt.type)
    (hSt0 : V2IndObsSt0 env lkenv rt pool st lps lkIt m0) :
    v2IndCheckTypeSpec Γc (st, ()) m0
      (v2ObsStage1TargetPost InBound budSub env oc lkenv rt pool st lps lkIt okInd)
      (fun _ _ _ _ => False) := by
  have hCal' := hCal
  obtain ⟨_, _, _, _, _, hEnvCont, _, hMkRec, hChkStr, hLoose, hNoMF,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hCal'
  obtain ⟨hLpsNd, hPiSort, envRaw, stRaw, lparams, nparams, indType, indName, origTy, ctors, nctors,
    ngPfx, ngIdx0, isNz0, isImp0, isK0, hasPrj0, hasEta0, hasLE0, isRec0, tmpErr0,
    params0, ta, seen0, added0, idx0, min0, H0, ext0, envData, td0, pfxNm, rest, F,
    hst192, hst2352, hst2480, hnpLe, hncEq, hncLe, hparL, htaL, hseenL, haddL, hidxL, hminL, hngB0,
    hLps0, hLpsR0, hIndT0, hIndTR0, hIndNm0, hIndNmR0, hUpIndNm0,
    hOrig0, hOrigR0, hCtors0, hCtorsR0, hPfx0, hPre0, hAl0, hHook⟩ := hSt0
  let Frest := cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
    cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
    cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
    cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
    cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
    v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
  let Fst (lvV rnV : BitVec 64) :=
    v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx0 0#64 params0 ta
      (v2CtExtraMem st lparams origTy lvV 0#64 rnV isNz0 0#64 Frest)
  have hPre0_ := hPre0
  obtain ⟨hrt0, hCtx0, hLctx0, hEnv0, hTc0, hAr0, hNg0, hLctxC0, hInv0, hSp0, hFr0, hm0⟩ := hPre0_
  have hRkeep0 : let Rk := bagAdd (v2BagOfOptPtr ngPfx) rest
      HeapReach H0 (rcSupp Rk) lparams ∧ HeapReach H0 (rcSupp Rk) indType ∧
      HeapReach H0 (rcSupp Rk) indName ∧ HeapReach H0 (rcSupp Rk) origTy ∧
      HeapReach H0 (rcSupp Rk) ctors :=
    ⟨hLpsR0, hIndTR0,
     heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hIndNmR0,
     hOrigR0, hCtorsR0⟩
  unfold v2IndCheckTypeSpec
  have hm0Rd : (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
      cell64 (st + 64#64) indName ⋆
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
       td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ envData.mem (H0, ext0) envRaw ⋆
       cell (t := i32) (st + 164#64) tmpErr0 ⋆ sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆
       sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
       cell64 (st + 48#64) nparams ⋆ cell64 (st + 104#64) 0#64 ⋆
       sfNameGenMem (st + 192#64) ngPfx ngIdx0 ⋆ cell64 (st + 216#64) 0#64 ⋆
       array64 (st + 272#64) params0 ⋆ array64 (st + 2096#64) ta ⋆
       v2CtExtraMem st lparams origTy 0#64 0#64 0#64 isNz0 0#64 Frest)) m0 := by
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0; fperm hm0
  refine ⟨rt, _, by fperm hm0Rd, ⟨pool, _, by fperm hm0Rd,
    ⟨envRaw, _, by fperm hm0Rd, ⟨indName, _, by fperm hm0Rd, ?_⟩⟩⟩⟩
  dsimp only
  -- Step 1: `lk_env_contains(pool, envRaw, indName)` -> `lkenv.find? lkIt.name = none`.
  refine v2Call1_mono (v2Obs_call1_of_has
    (k := fun c0 m1 => m1 = m0 ∧ (c0 = 0#32 → lkenv.find? lkIt.name = none))
    hEnvCont (v2Obs_env_contains_aligned hEnv0 (by unfold v2IndTcSliceMem at hm0; fperm hm0)
      hUpIndNm0 hAl0)) fun c0 m1 ⟨hm1Eq, hFr1Of⟩ => ?_
  cases hm1Eq
  by_cases hc0 : c0 ≠ 0#32
  · rw [ite_eq_left hc0]; intro h0; exact absurd h0 (by decide)
  · rw [ite_eq_right hc0]
    have hFr1 : lkenv.find? lkIt.name = none := hFr1Of (Classical.not_not.mp hc0)
    -- Step 2: `lk_mk_rec_name(rt, indName)` -> `rnm`.
    refine ⟨indName, _, by fperm hm0Rd, ?_⟩
    dsimp only
    have hIndNmRall0 : HeapReach H0 (rcSupp (bagAdd td0.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) indName :=
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hIndNmR0
    refine v2Call1_mono (hMkRec m0 H0 ext0 _ indName lkIt.name _ hInv0 hFr0 hIndNm0 hIndNmRall0 hm0)
      fun rnm m2 hRnmPost => ?_
    by_cases hrnm0 : rnm = 0#64
    · rw [ite_eq_left hrnm0]; intro h0; exact absurd h0 (by decide)
    · rw [ite_eq_right hrnm0]
      obtain ⟨H2, hSub02, hInv2, hRnmL2, hm2⟩ := hRnmPost hrnm0
      have hLe02 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd td0.bag (bagAdd envData.bag
          (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H0 H2 :=
        hSub02.anti fun _ _ => trivial
      have hInv2' : v2HeapInv H2 (bagAdd td0.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
          (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) := by
        have hEq : bagAdd td0.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
            (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest)))) =
            rcAdd1 (bagAdd td0.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
              (bagAdd (v2BagOfOptPtr ngPfx) rest)))) rnm := by
          funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hrnm0]
          simp only [bagSingle]; split <;> omega
        exact hEq ▸ hInv2
      have hPre2 : v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 tmpErr0 H2 ext0 envData td0 []
          (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest)) (Fst 0#64 0#64) m2 :=
        v2Obs_tcPre_of_heapStep_s1 hPre0
          (hLe02.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hInv2' hm2
      -- Write `st->rec_name = rnm` at `st + 128#64`.
      have hm2Wr : (cell64 (st + 128#64) 0#64 ⋆
          (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext0 ⋆
           td0.mem (H2, ext0) stRaw rt pool envRaw ⋆ envData.mem (H2, ext0) envRaw ⋆
           cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) tmpErr0 ⋆
           sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆
           sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
           cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
           cell64 (st + 104#64) 0#64 ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx0 ⋆
           cell64 (st + 216#64) 0#64 ⋆ array64 (st + 272#64) params0 ⋆
           array64 (st + 2096#64) ta ⋆ cell64 (st + 40#64) lparams ⋆
           cell64 (st + 72#64) origTy ⋆ cell64 (st + 96#64) 0#64 ⋆
           cell64 (st + 112#64) 0#64 ⋆ cell (t := i32) (st + 136#64) isNz0 ⋆
           cell64 (st + 208#64) 0#64 ⋆ Frest)) m2 := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hm2'⟩ := hPre2
        unfold Fst v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm2'
        fperm hm2'
      refine ⟨0#64, _, hm2Wr, fun m3 hm3 => ?_⟩
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, hSp2, _, _⟩ := hPre2
      have hSp3 : v2ExtFramedSplit ext0 0#64 stRaw envRaw envData td0
          (v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 tmpErr0 (Fst 0#64 rnm)) :=
        v2Obs_extSplit_dom_eq hSp2 fun q mx hmx h1 =>
          v2Obs_cell64_dom_eq (st + 128#64) 0#64 rnm
            (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
              cell (t := i32) (st + 164#64) tmpErr0 ⋆ sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆
              sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
              cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
              cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
              sfNameGenMem (st + 192#64) ngPfx ngIdx0 ⋆ cell64 (st + 216#64) 0#64 ⋆
              array64 (st + 272#64) params0 ⋆ array64 (st + 2096#64) ta ⋆
              cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆
              cell64 (st + 96#64) 0#64 ⋆ cell64 (st + 112#64) 0#64 ⋆
              cell (t := i32) (st + 136#64) isNz0 ⋆ cell64 (st + 208#64) 0#64 ⋆ Frest) mx
            (by unfold Fst v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hmx; fperm hmx)
            fun mA hmA => h1 mA (by
              unfold Fst v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm hmA)
      have hPre3 : v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 tmpErr0 H2 ext0 envData td0 []
          (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest)) (Fst 0#64 rnm) m3 :=
        ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, hSp3,
          fun q c hq mx hmx => v2ExtFramed_of_split (H := H2) (rt := rt) (pool := pool)
            hSp3 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
          by unfold Fst v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm hm3⟩
      have hAl3 : V2IndObsEnvTableAligned m3 envData lkenv := by
        obtain ⟨_, _, _, _, _, _, _, _, hInv3, _, _, hm3'⟩ := hPre3
        have hInv0S : v2HeapInv H0 (bagAdd envData.bag (bagAdd td0.bag
            (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr ngPfx) rest)))) := by
          have hEq : bagAdd envData.bag (bagAdd td0.bag (bagAdd (v2BagOfOptPtr 1#64)
              (bagAdd (v2BagOfOptPtr ngPfx) rest))) =
              bagAdd td0.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
                (bagAdd (v2BagOfOptPtr ngPfx) rest))) := by funext q; simp only [bagAdd]; omega
          exact hEq ▸ hInv0
        have hInv3S : v2HeapInv H2 (bagAdd envData.bag (bagAdd td0.bag
            (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr rnm)
              (bagAdd (v2BagOfOptPtr ngPfx) rest))))) := by
          have hEq : bagAdd envData.bag (bagAdd td0.bag (bagAdd (v2BagOfOptPtr 1#64)
              (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest)))) =
              bagAdd td0.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
                (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest)))) := by
            funext q; simp only [bagAdd]; omega
          exact hEq ▸ hInv3
        exact v2Obs_envTableAligned_of_leOn hEnv0
          (hLe02.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
          hInv0S hInv3S (by unfold v2IndTcSliceMem at hm0; fperm hm0)
          (by unfold v2IndTcSliceMem at hm3'; fperm hm3') hAl0
      -- Step 3: `lk_env_contains(pool, envRaw, rnm)` -> `lkenv.find? (mkRec) = none`.
      refine ⟨pool, _, by fperm hm3, ⟨envRaw, _, by fperm hm3, ?_⟩⟩
      dsimp only
      have hUpRnm3 : UpNameAt m3 rnm (LkName.str lkIt.name "rec".toUTF8.toList) := by
        obtain ⟨_, _, _, _, _, _, _, _, hInv3, _, _, hm3'⟩ := hPre3
        exact v2Obs_upNameAt_of_twoZone hInv3 (by fperm hm3') hRnmL2 (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hrnm0]
          simp only [bagSingle, ↓reduceIte]; omega))
      refine v2Call1_mono (v2Obs_call1_of_has
        (k := fun c1 m4 => m4 = m3 ∧
          (c1 = 0#32 → lkenv.find? (LkName.str lkIt.name "rec".toUTF8.toList) = none))
        hEnvCont (v2Obs_env_contains_aligned hPre3.2.2.2.1
          (by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hm3'⟩ := hPre3
              unfold v2IndTcSliceMem at hm3'
              exact (by fperm hm3' : (envData.mem (H2, ext0) envRaw ⋆
                (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext0 ⋆
                 td0.mem (H2, ext0) stRaw rt pool envRaw ⋆
                 v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 tmpErr0 (Fst 0#64 rnm))) m3))
          hUpRnm3 hAl3)) fun c1 m4 ⟨hm4Eq, hFr2Of⟩ => ?_
      cases hm4Eq
      by_cases hc1 : c1 ≠ 0#32
      · rw [ite_eq_left hc1]; intro h0; exact absurd h0 (by decide)
      · rw [ite_eq_right hc1]
        have hFr2 : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none := by
          rw [← lkMkRecName_eq_vNameMkRec]; exact hFr2Of (Classical.not_not.mp hc1)
        -- Step 4: `lk_expr_check_structural(rt, origTy)`.
        refine ⟨origTy, _, by fperm hm3, ?_⟩
        dsimp only
        have hOrig2 : LiveExprIn H2 origTy lkIt.type :=
          liveExprIn_mono_on hLe02 (heapClosed_reach H0 _)
            (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
              hOrigR0) hOrig0
        have hOrigR2 : HeapReach H2 (rcSupp (bagAdd td0.bag (bagAdd envData.bag
            (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr rnm)
              (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) origTy :=
          heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe02
              (fun _ hq => TwoZoneReach.root hq) origTy
              (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                hOrigR0))
        have hPre3_ := hPre3
        obtain ⟨_, _, _, _, _, _, _, _, hInv3, _, hFr3, hm3'⟩ := hPre3_
        refine v2Call1_mono (v2Obs_call1_of_has
          (k := fun _ m5 => (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext0 ⋆
            v2IndTcSliceMem st rt pool envRaw stRaw 1#64 0#64 tmpErr0 H2 ext0 envData td0
              (Fst 0#64 rnm)) m5)
          hChkStr ⟨H2, ext0, _, lkIt.type, _, hInv3, hOrig2, hOrigR2, hFr3, hm3',
            fun _ _ hm5 => hm5⟩) fun sr m5 hm5 => ?_
        by_cases hsr : sr ≠ 0#32
        · rw [ite_eq_left hsr]; intro h0; by_cases h15 : sr = 15#32 <;> simp [h15] at h0
        · rw [ite_eq_right hsr]
          have hPre5 : v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 tmpErr0 H2 ext0 envData td0 []
              (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest)) (Fst 0#64 rnm)
              m5 := by
            obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, _⟩ := hPre3
            exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, hm5⟩
          -- Step 5: `lk_expr_has_loose_bvars(origTy)` -> `lkExprLC lkIt.type`.
          have hm5Oty : (cell64 (st + 72#64) origTy ⋆
              (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext0 ⋆
               td0.mem (H2, ext0) stRaw rt pool envRaw ⋆ envData.mem (H2, ext0) envRaw ⋆
               cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) tmpErr0 ⋆
               sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆
               sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
               cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
               cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
               sfNameGenMem (st + 192#64) ngPfx ngIdx0 ⋆ cell64 (st + 216#64) 0#64 ⋆
               array64 (st + 272#64) params0 ⋆ array64 (st + 2096#64) ta ⋆
               cell64 (st + 40#64) lparams ⋆ cell64 (st + 96#64) 0#64 ⋆
               cell64 (st + 112#64) 0#64 ⋆ cell64 (st + 128#64) rnm ⋆
               cell (t := i32) (st + 136#64) isNz0 ⋆ cell64 (st + 208#64) 0#64 ⋆ Frest)) m5 := by
            unfold Fst v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm5
            fperm hm5
          refine ⟨origTy, _, hm5Oty, ?_⟩
          dsimp only
          have hLh5 : LkLiveHeapInv rt H2 m5 :=
            lkTwoZoneExt_to_liveHeapInv (by fperm hm5) hInv3.1.2.2.2.2.2.1
          obtain ⟨hdrO, RO, hmO⟩ := v2_liveExpr_objDataAt hLh5 hOrig2
          refine v2Call1_mono (v2Obs_call1_of_has
            (k := fun lb m6 => m6 = m5 ∧ (lb = 0#32 → lkDataLooseBVarRange lkIt.type.data = 0))
            hLoose ⟨hdrO, lkIt.type.data, RO, hmO, rfl, fun h0 => by
              by_cases hz : lkDataLooseBVarRange lkIt.type.data = 0
              · exact hz
              · rw [ite_eq_left hz] at h0; exact absurd h0 (by decide)⟩)
            fun lb m6 ⟨hm6Eq, hLb0⟩ => ?_
          cases hm6Eq
          by_cases hlb : lb ≠ 0#32
          · rw [ite_eq_left hlb]; intro h0; exact absurd h0 (by decide)
          · rw [ite_eq_right hlb]
            have hOrigLc : lkExprLC lkIt.type :=
              lkExprLC_of_live_data_zero hOrig2 (hLb0 (Classical.not_not.mp hlb))
            -- Step 6: `lk_v2_ind_check_no_mvar_fvar(origTy)`.
            refine ⟨origTy, _, hm5Oty, ?_⟩
            dsimp only
            refine v2Call1_mono (v2Obs_call1_of_has (k := fun _ m7 => m7 = m5) hNoMF
              ⟨rt, H2, lkIt.type, hLh5, hOrig2, fun _ _ => rfl⟩) fun nf m7 hm7Eq => ?_
            cases hm7Eq
            by_cases hnf : nf ≠ 0#32
            · rw [ite_eq_left hnf]; intro h0; exact absurd h0 hnf
            · rw [ite_eq_right hnf]
              exact v2Obs_checkType_steps7_10 hCal hLvlsB hLpsNd hPiSort hst192 hst2352 hst2480
                hnpLe hncEq hncLe hparL htaL hseenL haddL hidxL hminL hngB0 hFr1 hFr2 hHook hrnm0
                hLps0 hIndT0 hIndNm0 hOrig0 hCtors0 hPfx0 hRkeep0 hRnmL2 hOrig2 hOrigLc hLe02 hEnv0
                hInv0 hm0 hAl0 hPre5

public section

/-- **Stage 1 (`lk_v2_ind_check_type`) compiled observation extraction (`HasTypeCastB` form)** —
ZERO `hSpecTriv` and ZERO `V2IndObsStage1TcRun`: steps every operation of `v2IndCheckTypeSpec`
from `V2IndObsSt0` and conjoins with the caller's `Q0` via `v2ObsEnvConj`, delivering BOTH
`v2Stage1CheckOkCastB` and full Stage-3-ready `V2IndObsSt1`. -/
theorem v2Obs_stage1_check_type_castB {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st : BitVec 64} {lps : List LkName} {lkIt : LkInductiveType}
    {okInd : List Nat → Prop} {okV : List LkName → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {lctxOk : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop}
    {m0 : Mem 64} {Q0 : Post [i32]} {Γc : Env}
    (hCal : V2IndObsStage1Callees InBound budSub env oc lkenv rt pool lps okInd okV invH lctxOk Γc)
    (hLvlsB : ∀ us, us.length = lps.length → okInd us →
      LkExprLevelsBound InBound budSub env lps (fun i => us.getD i 0) lkIt.type)
    (hSt0 : V2IndObsSt0 env lkenv rt pool st lps lkIt m0)
    (hQ0 : Γc "lk_v2_ind_check_type" [i64] [i32] (st, ()) m0 Q0 (fun _ _ _ _ => False)) :
    Γc "lk_v2_ind_check_type" [i64] [i32] (st, ()) m0
      (fun r m1 => Q0 r m1 ∧ (r.1 = 0#32 →
        ∃ params indices resLvl,
          v2Stage1CheckOkCastB InBound budSub env oc lkenv lps lkIt params indices resLvl okInd ∧
          V2IndObsSt1 env lkenv rt pool st lps lkIt params indices resLvl okInd m1))
      (fun _ _ _ _ => False) := by
  have hConj : v2ObsEnvConj Γc := v2ObsEnvAll_to_conj hCal.1 hCal.2.1
  have hChk : Γc "lk_v2_ind_check_type" [i64] [i32] (st, ()) m0
      (v2ObsStage1TargetPost InBound budSub env oc lkenv rt pool st lps lkIt okInd)
      (fun _ _ _ _ => False) :=
    hCal.2.2.2.1 (st, ()) m0 _ _ (v2Obs_checkType_walk hCal hLvlsB hSt0)
  exact hConj hQ0 hChk

/-- **Stage 1 (`lk_v2_ind_check_type`) compiled observation extraction matching `v2IndStagesObs.1`
directly** — ZERO `hSpecTriv` and ZERO `V2IndObsStage1TcRun`: lifts `v2Stage1CheckOkCastB` to
`v2Stage1CheckOk` via `v2Stage1CheckOkCastB_to_checkOk`. -/
theorem v2Obs_stage1_check_type {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st : BitVec 64} {lps : List LkName} {lkIt : LkInductiveType}
    {okInd : List Nat → Prop} {okV : List LkName → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {lctxOk : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop}
    {m0 : Mem 64} {Q0 : Post [i32]} {Γc : Env}
    (hCal : V2IndObsStage1Callees InBound budSub env oc lkenv rt pool lps okInd okV invH lctxOk Γc)
    (hLvlsB : ∀ us, us.length = lps.length → okInd us →
      LkExprLevelsBound InBound budSub env lps (fun i => us.getD i 0) lkIt.type)
    (hCast : ∀ us, us.length = lps.length → okInd us →
      let v := fun i => us.getD i 0
      ∀ {Γ A u}, InBound (u.eval v) →
        HasTypeCastB InBound budSub env oc lps.length v Γ A (.sort u) →
        HasTypeB InBound budSub env lps.length v Γ A (.sort u))
    (hSt0 : V2IndObsSt0 env lkenv rt pool st lps lkIt m0)
    (hQ0 : Γc "lk_v2_ind_check_type" [i64] [i32] (st, ()) m0 Q0 (fun _ _ _ _ => False)) :
    Γc "lk_v2_ind_check_type" [i64] [i32] (st, ()) m0
      (fun r m1 => Q0 r m1 ∧ (r.1 = 0#32 →
        ∃ params indices resLvl okInd',
          v2Stage1CheckOk InBound budSub env lkenv lps lkIt params indices resLvl okInd' ∧
          V2IndObsSt1 env lkenv rt pool st lps lkIt params indices resLvl okInd' m1))
      (fun _ _ _ _ => False) := by
  refine hCal.1 _ _ _ _ _ _ _ _ (fun r m1 ⟨hq0, hok⟩ => ⟨hq0, fun h0 => ?_⟩)
    (v2Obs_stage1_check_type_castB hCal hLvlsB hSt0 hQ0)
  obtain ⟨params, indices, resLvl, hS1, hSt1⟩ := hok h0
  exact ⟨params, indices, resLvl, okInd, v2Stage1CheckOkCastB_to_checkOk hCast hS1, hSt1⟩

end

#assert_std3 v2Obs_stage1_check_type_castB
#assert_std3 v2Obs_stage1_check_type

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage1Walk
